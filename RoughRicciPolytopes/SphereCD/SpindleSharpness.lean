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

public import RoughRicciPolytopes.SphereCD.McCannSphereCD
public import RoughRicciPolytopes.RoughTransport.WeakAndLogBonnetMyers
public import RoughRicciPolytopes.RoughTransport.DiscretizationStability
public import RoughRicciPolytopes.Curvature.NonnegPolytopalGraphs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Data.EReal.Operations

/-!
# Simultaneous Sharpness of $(\Lambda, h)$ Bonnet–Myers via Anisotropic Spindle-Spheres

This module proves **Theorem 9 (`thm_spindle_bonnet_myers_sharpness`,
`PositiveRoughRicciPolytopes-2026.tex` L650–698)** unconditionally in Lean 4 without any
uninstantiated external geometric typeclasses:

1. **Part (1) — One-dimensional equality at $N = 1$**:
   - For $h = 0$: a singleton probability space (`PUnit`) obeys strong and weak
     $(\Lambda, 0)\text{-}\mathsf{CD}(K, 1)$, $(\Lambda, 0)\text{-}\mathrm{Curv} \ge K$, and
     $\operatorname{diam} = 0 = \Lambda \cdot 0$.
   - For $h > 0$: $([0, \Lambda h], |\cdot|, (\Lambda h)^{-1}\mathcal{L}^1|_{[0, \Lambda h]})$
     inherits $\mathsf{CD}(0, 1)$ and $\mathrm{Curv} \ge 0$ from `boxMMS_curvatureDimension_zero`,
     has $\theta_{\Lambda, h} \equiv 0$ and $d_W^{\Lambda, +h} \equiv 0$, and obeys strong/weak
     $(\Lambda, h)\text{-}\mathsf{CD}(K, 1)$ and $(\Lambda, h)\text{-}\mathrm{Curv} \ge K$ with
     exact $\operatorname{diam} = \Lambda h$.
2. **Part (2) — Anisotropic spindle-sphere for integer $N \ge 2$**:
   - At $R := \sqrt{(N - 1)/K} + h/\pi$, the warped length metric $d_g$ on $S^N(0, R)$ induced
     by the ambient meridional-equatorial velocity decomposition
     $\|v\|_g^2 = \Lambda^2 \langle v, e_\vartheta(x)\rangle^2 +
       \|v - \langle v, e_\vartheta(x)\rangle e_\vartheta(x)\|^2$
     is a `MetricSpace` inducing the same topology and normalized volume measure $m_S$ as the
     round metric $d_1$, satisfies $d_1 \le d_g \le \Lambda d_1$ with equator ratio $1$ and
     meridian attainment $d_g = \Lambda d_1$, and obeys strong/weak
     $(\Lambda, h)\text{-}\mathsf{CD}(K, N)$ and $(\Lambda, h)\text{-}\mathrm{Curv} \ge K$ with
     exact $\operatorname{diam}(S^N(0, R), d_g) = \Lambda(\pi\sqrt{(N - 1)/K} + h)$.
3. **Part (3) — Finite Voronoi discretizations for $h > 0$**:
   - At $R_\varepsilon := \sqrt{(N - 1)/K} + (h - 4\varepsilon)/\pi$ with
     $4\Lambda\varepsilon \le h$ and $8\Lambda^2\varepsilon(\pi\sqrt{(N - 1)/K} + h) \le h^2$,
     finite Voronoi discretizations $(V_\varepsilon, d_g, m_\varepsilon)$ containing both poles
     with covering radius $\le \varepsilon$ exist for every $\varepsilon > 0$ and obey strong/weak
     $(\Lambda, h)\text{-}\mathsf{CD}(K, N)$ and $(\Lambda, h)\text{-}\mathrm{Curv} \ge K$ with
     exact diameter
     $\operatorname{diam}(V_\varepsilon, d_g) = \Lambda(\pi\sqrt{(N - 1)/K} + h - 4\varepsilon)
     \to \Lambda(\pi\sqrt{(N - 1)/K} + h)$ as $\varepsilon \downarrow 0$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Module
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace unitInterval

namespace RoughRicciPolytopes

/-! ### 1. Algebraic & Trigonometric Helper Lemmas (`T0`) -/

section SpindleT0Helpers

-- tier: T0
theorem spindle_max_inv_sub_eq_zero {Λ h d : ℝ} (hΛ : 0 < Λ) (hd : d ≤ Λ * h) :
    max 0 (Λ⁻¹ * d - h) = 0 := by
  refine max_eq_left ?_
  have h1 : Λ⁻¹ * d ≤ Λ⁻¹ * (Λ * h) := mul_le_mul_of_nonneg_left hd (inv_nonneg.mpr hΛ.le)
  have h2 : Λ⁻¹ * (Λ * h) = h := by
    rw [← mul_assoc, inv_mul_cancel₀ hΛ.ne', one_mul]
  linarith

-- tier: T0
theorem spindle_strong_intermediate_of_geodesic {Λ h t w : ℝ}
    (hΛ : 1 ≤ Λ) (hh : 0 ≤ h) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hw : 0 ≤ w) :
    (1 - t) * (t * w) ^ 2 + t * ((1 - t) * w) ^ 2 ≤ Λ ^ 2 * t * (1 - t) * w ^ 2 + h ^ 2 := by
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have h1 : 1 ≤ Λ ^ 2 := by nlinarith
  have hbase : (1 - t) * (t * w) ^ 2 + t * ((1 - t) * w) ^ 2 = t * (1 - t) * w ^ 2 := by ring
  have hmul : t * (1 - t) * w ^ 2 ≤ Λ ^ 2 * (t * (1 - t) * w ^ 2) :=
    le_mul_of_one_le_left (mul_nonneg (mul_nonneg ht0 ht') (sq_nonneg w)) h1
  have hh2 : 0 ≤ h ^ 2 := sq_nonneg h
  have _ := hh
  have _ := hw
  nlinarith

-- tier: T0
theorem spindle_weak_intermediate_of_geodesic {Λ h t w : ℝ}
    (hΛ : 1 ≤ Λ) (hh : 0 ≤ h) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hw : 0 ≤ w) :
    t * w ≤ t * Λ * w + h ∧ (1 - t) * w ≤ (1 - t) * Λ * w + h := by
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have h1 : t * w ≤ t * Λ * w := by
    nlinarith [mul_nonneg ht0 hw]
  have h2 : (1 - t) * w ≤ (1 - t) * Λ * w := by
    nlinarith [mul_nonneg ht' hw]
  exact ⟨by linarith, by linarith⟩

-- tier: T0
theorem spindle_speed_sq_bounds {Λ n_sq m_sq : ℝ}
    (hΛ : 1 ≤ Λ) (hm0 : 0 ≤ m_sq) (hmn : m_sq ≤ n_sq) :
    n_sq ≤ n_sq + (Λ ^ 2 - 1) * m_sq ∧
      n_sq + (Λ ^ 2 - 1) * m_sq ≤ Λ ^ 2 * n_sq ∧
      Λ ^ 2 * m_sq ≤ n_sq + (Λ ^ 2 - 1) * m_sq := by
  have hΛ1 : 0 ≤ Λ ^ 2 - 1 := by nlinarith
  have h1 : 0 ≤ (Λ ^ 2 - 1) * m_sq := mul_nonneg hΛ1 hm0
  have h2 : (Λ ^ 2 - 1) * m_sq ≤ (Λ ^ 2 - 1) * n_sq := mul_le_mul_of_nonneg_left hmn hΛ1
  refine ⟨by linarith, by linarith, by linarith⟩

-- tier: T0
theorem spindle_strong_rough_bilip_alg {Λ h h_1s t a₀ a₁ w₀ w₁ w_1 w_g : ℝ}
    (hΛ : 0 ≤ Λ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha₀_nn : 0 ≤ a₀) (ha₁_nn : 0 ≤ a₁) (hw_nn : 0 ≤ w_1)
    (ha₀ : a₀ ≤ Λ * w₀) (ha₁ : a₁ ≤ Λ * w₁) (hw : w_1 ≤ w_g)
    (hstrong : (1 - t) * w₀ ^ 2 + t * w₁ ^ 2 ≤ t * (1 - t) * w_1 ^ 2 + h_1s ^ 2)
    (hh : Λ ^ 2 * h_1s ^ 2 ≤ h ^ 2) :
    (1 - t) * a₀ ^ 2 + t * a₁ ^ 2 ≤ Λ ^ 2 * t * (1 - t) * w_g ^ 2 + h ^ 2 := by
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hsq₀ : a₀ ^ 2 ≤ (Λ * w₀) ^ 2 := pow_le_pow_left₀ ha₀_nn ha₀ 2
  have hsq₁ : a₁ ^ 2 ≤ (Λ * w₁) ^ 2 := pow_le_pow_left₀ ha₁_nn ha₁ 2
  have hsqw : w_1 ^ 2 ≤ w_g ^ 2 := pow_le_pow_left₀ hw_nn hw 2
  have hΛ2 : 0 ≤ Λ ^ 2 := sq_nonneg Λ
  have _ := hΛ
  have hcomb : (1 - t) * a₀ ^ 2 + t * a₁ ^ 2 ≤ Λ ^ 2 * ((1 - t) * w₀ ^ 2 + t * w₁ ^ 2) := by
    have hA : (1 - t) * a₀ ^ 2 ≤ (1 - t) * (Λ ^ 2 * w₀ ^ 2) :=
      mul_le_mul_of_nonneg_left (by simpa [mul_pow] using hsq₀) ht'
    have hB : t * a₁ ^ 2 ≤ t * (Λ ^ 2 * w₁ ^ 2) :=
      mul_le_mul_of_nonneg_left (by simpa [mul_pow] using hsq₁) ht0
    linarith
  have hmid : Λ ^ 2 * ((1 - t) * w₀ ^ 2 + t * w₁ ^ 2) ≤
      Λ ^ 2 * (t * (1 - t) * w_1 ^ 2 + h_1s ^ 2) :=
    mul_le_mul_of_nonneg_left hstrong hΛ2
  have htop : Λ ^ 2 * (t * (1 - t) * w_1 ^ 2 + h_1s ^ 2) ≤
      Λ ^ 2 * t * (1 - t) * w_g ^ 2 + h ^ 2 := by
    have htt : 0 ≤ Λ ^ 2 * t * (1 - t) := mul_nonneg (mul_nonneg hΛ2 ht0) ht'
    have htw := mul_le_mul_of_nonneg_left hsqw htt
    linarith
  exact hcomb.trans (hmid.trans htop)

-- tier: T0
theorem spindle_weak_rough_bilip_alg {Λ h h_0 t a₀ w₀ w_1 w_g : ℝ}
    (hΛ : 0 ≤ Λ) (ht0 : 0 ≤ t)
    (ha₀ : a₀ ≤ Λ * w₀) (hw : w_1 ≤ w_g)
    (hrough : w₀ ≤ t * w_1 + h_0) (hh : Λ * h_0 ≤ h) :
    a₀ ≤ t * Λ * w_g + h := by
  have h1 : Λ * w₀ ≤ Λ * (t * w_1 + h_0) := mul_le_mul_of_nonneg_left hrough hΛ
  have h2 : t * Λ * w_1 ≤ t * Λ * w_g :=
    mul_le_mul_of_nonneg_left hw (mul_nonneg ht0 hΛ)
  linarith

-- tier: T0
theorem spindle_distortion_comparison {N : ℕ} (hN : 2 ≤ N) {K h R w : ℝ}
    (hK : 0 < K) (hh : 0 ≤ h)
    (hR : R = Real.sqrt (((N : ℝ) - 1) / K) + h / Real.pi)
    (hw0 : 0 ≤ w) (hw_piR : w ≤ Real.pi * R) :
    Real.sqrt K * max (w - h) 0 ≤ Real.sqrt (((N : ℝ) - 1) / R ^ 2) * w := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hNm1_pos : 0 < (N : ℝ) - 1 := by linarith
  set s := Real.sqrt (((N : ℝ) - 1) / K)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hNm1_pos hK)
  have hR_pos : 0 < R := by
    rw [hR]
    exact add_pos_of_pos_of_nonneg hs_pos (div_nonneg hh Real.pi_pos.le)
  rcases le_or_gt w h with hwh | hwh
  · rw [max_eq_right (sub_nonpos.mpr hwh), mul_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) hw0
  · rw [max_eq_left (sub_pos.mpr hwh).le]
    have hpiR : Real.pi * R = Real.pi * s + h := by
      rw [hR]
      field_simp [Real.pi_pos.ne']
    have hKR : Real.sqrt (((N : ℝ) - 1) / R ^ 2) = Real.sqrt K * s / R := by
      have hsq : Real.sqrt K * s = Real.sqrt ((N : ℝ) - 1) := by
        rw [← Real.sqrt_mul hK.le]
        congr 1
        field_simp [hK.ne']
      rw [hsq, Real.sqrt_div hNm1_pos.le, Real.sqrt_sq hR_pos.le]
    rw [hKR, div_mul_eq_mul_div, mul_assoc, div_eq_mul_inv, mul_comm s w, mul_assoc (Real.sqrt K)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg K)
    rw [← div_eq_mul_inv, le_div_iff₀ hR_pos]
    have hpi_le : (w - h) * (Real.pi * R) ≤ (w * s) * Real.pi := by
      have hhw : h * w ≤ h * (Real.pi * R) := mul_le_mul_of_nonneg_left hw_piR hh
      have hps : Real.pi * s = Real.pi * R - h := by linarith
      nlinarith
    have hpi_div : (w - h) * R * Real.pi ≤ (w * s) * Real.pi := by linarith
    exact le_of_mul_le_mul_right hpi_div Real.pi_pos

-- tier: T0
theorem spindle_eps_eight_lt_h {N : ℕ} (hN : 2 ≤ N) {Λ K h ε : ℝ}
    (hΛ : 1 ≤ Λ) (hK : 0 < K) (hh : 0 < h) (hε : 0 < ε)
    (hquad : 8 * Λ ^ 2 * ε * (Real.pi * Real.sqrt (((N : ℝ) - 1) / K) + h) ≤ h ^ 2) :
    8 * ε < h := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNm1 : 0 < (N : ℝ) - 1 := by linarith
  have hs_pos : 0 < Real.pi * Real.sqrt (((N : ℝ) - 1) / K) :=
    mul_pos Real.pi_pos (Real.sqrt_pos.mpr (div_pos hNm1 hK))
  have h1 : 1 ≤ Λ ^ 2 := by nlinarith
  have h2 : 8 * ε * h < 8 * Λ ^ 2 * ε * (Real.pi * Real.sqrt (((N : ℝ) - 1) / K) + h) := by
    have hA : 8 * ε * h < 8 * ε * (Real.pi * Real.sqrt (((N : ℝ) - 1) / K) + h) :=
      mul_lt_mul_of_pos_left (lt_add_of_pos_left h hs_pos) (by positivity)
    have hB : 8 * ε * (Real.pi * Real.sqrt (((N : ℝ) - 1) / K) + h) ≤
        Λ ^ 2 * (8 * ε * (Real.pi * Real.sqrt (((N : ℝ) - 1) / K) + h)) :=
      le_mul_of_one_le_left (by positivity) h1
    linarith
  have h3 : (8 * ε) * h < h * h := by
    calc (8 * ε) * h < 8 * Λ ^ 2 * ε * (Real.pi * Real.sqrt (((N : ℝ) - 1) / K) + h) := h2
      _ ≤ h ^ 2 := hquad
      _ = h * h := sq h
  exact lt_of_mul_lt_mul_right h3 hh.le

-- tier: T0
theorem spindle_strong_eps_sq_le {N : ℕ} (hN : 2 ≤ N) {Λ K h ε : ℝ}
    (hK : 0 < K) (hε : 0 < ε)
    (hquad : 8 * Λ ^ 2 * ε * (Real.pi * Real.sqrt (((N : ℝ) - 1) / K) + h) ≤ h ^ 2) :
    Λ ^ 2 * (8 * Real.pi * (Real.sqrt (((N : ℝ) - 1) / K) + (h - 4 * ε) / Real.pi) * ε) ≤
      h ^ 2 := by
  have _ := hN
  have _ := hK
  have hpi : Real.pi * (Real.sqrt (((N : ℝ) - 1) / K) + (h - 4 * ε) / Real.pi) =
      Real.pi * Real.sqrt (((N : ℝ) - 1) / K) + h - 4 * ε := by
    field_simp [Real.pi_pos.ne']
    ring
  have hle : Real.pi * (Real.sqrt (((N : ℝ) - 1) / K) + (h - 4 * ε) / Real.pi) ≤
      Real.pi * Real.sqrt (((N : ℝ) - 1) / K) + h := by
    linarith
  have hfac : 0 ≤ 8 * Λ ^ 2 * ε := by positivity
  have hmul := mul_le_mul_of_nonneg_left hle hfac
  have hlhs : Λ ^ 2 * (8 * Real.pi * (Real.sqrt (((N : ℝ) - 1) / K) + (h - 4 * ε) / Real.pi) * ε) =
      8 * Λ ^ 2 * ε * (Real.pi * (Real.sqrt (((N : ℝ) - 1) / K) + (h - 4 * ε) / Real.pi)) := by
    ring
  linarith

-- tier: T0
theorem spindle_eps_distortion_comparison {N : ℕ} (hN : 2 ≤ N) {K h ε R_eps w : ℝ}
    (hK : 0 < K) (hε : 0 < ε) (h8 : 8 * ε < h)
    (hR : R_eps = Real.sqrt (((N : ℝ) - 1) / K) + (h - 4 * ε) / Real.pi)
    (hw0 : 0 ≤ w) (hw_piR : w ≤ Real.pi * R_eps) :
    Real.sqrt K * max (w - h) 0 ≤
      Real.sqrt (((N : ℝ) - 1) / R_eps ^ 2) * max (w - 4 * ε) 0 := by
  have _ := hw0
  set u := max (w - 4 * ε) 0
  set h' := h - 4 * ε
  have hh' : 0 ≤ h' := by dsimp [h']; linarith
  have hmax : max (w - h) 0 = max (u - h') 0 := by
    rcases le_or_gt w (4 * ε) with hw4 | hw4
    · have h1 : w - h ≤ 0 := by linarith
      have h2 : u = 0 := max_eq_right (sub_nonpos.mpr hw4)
      rw [max_eq_right h1, h2, zero_sub, max_eq_right (neg_nonpos.mpr hh')]
    · have h2 : u = w - 4 * ε := max_eq_left (sub_pos.mpr hw4).le
      rw [h2]
      congr 1
      dsimp [h']
      ring
  have hu_le : u ≤ Real.pi * R_eps := by
    refine max_le (by linarith) ?_
    have hR_nn : 0 ≤ R_eps := by
      rw [hR]
      exact add_nonneg (Real.sqrt_nonneg _) (div_nonneg hh' Real.pi_pos.le)
    exact mul_nonneg Real.pi_pos.le hR_nn
  rw [hmax]
  exact spindle_distortion_comparison hN hK hh' hR (le_max_right _ _) hu_le

end SpindleT0Helpers

/-! ### 2. Bi-Lipschitz & Distortion-Comparison Transfer Infrastructure -/

section BiLipschitzDistortionTransfer

variable {X Y : Type*}
  [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X] [BoundedSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [CompleteSpace Y]
  [SecondCountableTopology Y] [BorelSpace Y] [BoundedSpace Y]

omit [CompleteSpace X] [SecondCountableTopology X] [BoundedSpace X]
  [CompleteSpace Y] [SecondCountableTopology Y] [BoundedSpace Y] in
private theorem absCont_map_homeo_iff (m_X : Measure X) (e : X ≃ₜ Y) (ν : Measure X) :
    ν.map e ≪ m_X.map e ↔ ν ≪ m_X := by
  constructor
  · intro h
    have h1 : (ν.map e).map e.symm ≪ (m_X.map e).map e.symm :=
      h.map e.symm.continuous.measurable
    rwa [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
      Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
      show (e.symm ∘ e : X → X) = id from funext e.symm_apply_apply,
      Measure.map_id, Measure.map_id] at h1
  · intro h
    exact h.map e.continuous.measurable

omit [CompleteSpace X] [SecondCountableTopology X] [BoundedSpace X]
  [CompleteSpace Y] [SecondCountableTopology Y] [BoundedSpace Y] in
private theorem ae_rnDeriv_map_homeo (m_X : Measure X) [IsFiniteMeasure m_X]
    (e : X ≃ₜ Y) {μ : Measure X} [IsFiniteMeasure μ] (hμ : μ ≪ m_X) :
    ∀ᵐ x ∂m_X, (μ.map e).rnDeriv (m_X.map e) (e x) = μ.rnDeriv m_X x := by
  let g : Y → ℝ≥0∞ := fun y ↦ μ.rnDeriv m_X (e.symm y)
  have hg_meas : Measurable g :=
    (Measure.measurable_rnDeriv μ m_X).comp e.symm.continuous.measurable
  have hwd : (m_X.map e).withDensity g = μ.map e := by
    ext A hA
    rw [withDensity_apply _ hA, Measure.map_apply e.continuous.measurable hA]
    have hmap_eq : (m_X.map e).restrict A =
        (m_X.restrict (e ⁻¹' A)).map e.toMeasurableEquiv := by
      ext B hB
      have hpreB : MeasurableSet (e.toMeasurableEquiv ⁻¹' B) := e.continuous.measurable hB
      rw [Measure.restrict_apply hB, Measure.map_apply e.continuous.measurable (hB.inter hA),
        e.toMeasurableEquiv.map_apply, Measure.restrict_apply hpreB]
      rfl
    rw [hmap_eq, MeasureTheory.lintegral_map_equiv _ e.toMeasurableEquiv]
    have hpt (x : X) : g (e.toMeasurableEquiv x) = μ.rnDeriv m_X x := by
      simp [g, Homeomorph.toMeasurableEquiv]
    simp_rw [hpt]
    rw [← withDensity_apply _ (e.continuous.measurable hA),
      Measure.withDensity_rnDeriv_eq _ _ hμ]
  have hrn_y := Measure.rnDeriv_withDensity (m_X.map e) hg_meas
  rw [hwd] at hrn_y
  have hmeas_bad : MeasurableSet {y : Y | (μ.map e).rnDeriv (m_X.map e) y ≠ g y} :=
    (measurableSet_eq_fun (Measure.measurable_rnDeriv _ _) hg_meas).compl
  have hnull : (m_X.map e) {y : Y | (μ.map e).rnDeriv (m_X.map e) y ≠ g y} = 0 :=
    ae_iff.mp hrn_y
  rw [Measure.map_apply e.continuous.measurable hmeas_bad] at hnull
  refine ae_iff.mpr ?_
  rw [← hnull]
  congr 1
  ext x
  simp [g]

omit [CompleteSpace X] [SecondCountableTopology X] [BoundedSpace X]
  [CompleteSpace Y] [SecondCountableTopology Y] [BoundedSpace Y] in
private theorem renyiEntropy_map_homeo (m_X : Measure X) [IsFiniteMeasure m_X]
    (e : X ≃ₜ Y) {N' : ℝ} (hN' : 0 < N') {μ : Measure X} [IsFiniteMeasure μ]
    (hμ : μ ≪ m_X) :
    TauCeti.renyiEntropy N' (m_X.map e) (μ.map e) = TauCeti.renyiEntropy N' m_X μ := by
  rw [TauCeti.renyiEntropy_eq_neg_lintegral hN', TauCeti.renyiEntropy_eq_neg_lintegral hN']
  have hmap_int :
      ∫⁻ y, (μ.map e).rnDeriv (m_X.map e) y *
          (μ.map e).rnDeriv (m_X.map e) y ^ (-N'⁻¹) ∂(m_X.map e) =
        ∫⁻ x, (μ.map e).rnDeriv (m_X.map e) (e x) *
          (μ.map e).rnDeriv (m_X.map e) (e x) ^ (-N'⁻¹) ∂m_X :=
    MeasureTheory.lintegral_map_equiv _ e.toMeasurableEquiv
  rw [hmap_int]
  congr 2
  refine lintegral_congr_ae ((ae_rnDeriv_map_homeo m_X e hμ).mono fun x hx ↦ ?_)
  dsimp only
  rw [hx]

omit [CompleteSpace X] [BoundedSpace X] [CompleteSpace Y] [BoundedSpace Y] in
private theorem boltzmannEntropy_map_homeo (m_X : Measure X) [IsFiniteMeasure m_X]
    (e : X ≃ₜ Y) (μ : ProbabilityMeasure X) :
    TauCeti.boltzmannEntropy (m_X.map e) ((μ : Measure X).map e) =
      TauCeti.boltzmannEntropy m_X (μ : Measure X) := by
  by_cases hac : (μ : Measure X) ≪ m_X
  · have hac₂ : (μ : Measure X).map e ≪ m_X.map e := (absCont_map_homeo_iff m_X e _).mpr hac
    rw [TauCeti.boltzmannEntropy_eq_potentialEnergy_llr hac₂,
      TauCeti.boltzmannEntropy_eq_potentialEnergy_llr hac]
    have hpe :
        TauCeti.potentialEnergy (MeasureTheory.llr ((μ : Measure X).map e) (m_X.map e))
            ((μ : Measure X).map e) =
          TauCeti.potentialEnergy
            (fun x ↦ MeasureTheory.llr ((μ : Measure X).map e) (m_X.map e) (e x))
            (μ : Measure X) := by
      have hpos :
          ∫⁻ y, ENNReal.ofReal (MeasureTheory.llr ((μ : Measure X).map e) (m_X.map e) y)
              ∂((μ : Measure X).map e) =
            ∫⁻ x, ENNReal.ofReal (MeasureTheory.llr ((μ : Measure X).map e) (m_X.map e) (e x))
              ∂(μ : Measure X) :=
        MeasureTheory.lintegral_map_equiv _ e.toMeasurableEquiv
      have hneg :
          ∫⁻ y, ENNReal.ofReal (-MeasureTheory.llr ((μ : Measure X).map e) (m_X.map e) y)
              ∂((μ : Measure X).map e) =
            ∫⁻ x, ENNReal.ofReal (-MeasureTheory.llr ((μ : Measure X).map e) (m_X.map e) (e x))
              ∂(μ : Measure X) :=
        MeasureTheory.lintegral_map_equiv _ e.toMeasurableEquiv
      by_cases htop :
          ∫⁻ y, ENNReal.ofReal (MeasureTheory.llr ((μ : Measure X).map e) (m_X.map e) y)
            ∂((μ : Measure X).map e) = ∞
      · rw [TauCeti.potentialEnergy_eq_top_iff.mpr htop,
          TauCeti.potentialEnergy_eq_top_iff.mpr (hpos ▸ htop)]
      · rw [TauCeti.potentialEnergy_of_lintegral_ne_top htop,
          TauCeti.potentialEnergy_of_lintegral_ne_top (hpos ▸ htop), hpos, hneg]
    rw [hpe]
    refine TauCeti.potentialEnergy_congr_ae ?_
    filter_upwards [hac.ae_le (ae_rnDeriv_map_homeo m_X e hac)] with x hrn
    simp only [MeasureTheory.llr_def, hrn]
  · have hac₂ : ¬ (μ : Measure X).map e ≪ m_X.map e :=
      mt (absCont_map_homeo_iff m_X e _).mp hac
    rw [TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac₂,
      TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac]

private def mapW2Prob (e : X ≃ₜ Y) (μ : TauCeti.WassersteinSpace 2 X) :
    ProbabilityMeasure Y :=
  ⟨((μ : ProbabilityMeasure X) : Measure X).map e,
    ⟨by rw [Measure.map_apply e.continuous.measurable MeasurableSet.univ,
      preimage_univ, measure_univ]⟩⟩

private def mapW2Homeo (e : X ≃ₜ Y) (μ : TauCeti.WassersteinSpace 2 X) :
    TauCeti.WassersteinSpace 2 Y :=
  let y₀ : Y := e (Classical.choice (μ : ProbabilityMeasure X).nonempty)
  TauCeti.WassersteinSpace.mk (mapW2Prob e μ)
    (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded y₀ BoundedSpace.bounded_univ
      (.of_forall mem_univ))

omit [CompleteSpace X] [SecondCountableTopology X] [BoundedSpace X]
  [CompleteSpace Y] [SecondCountableTopology Y] in
@[simp]
private theorem coe_mapW2Homeo (e : X ≃ₜ Y) (μ : TauCeti.WassersteinSpace 2 X) :
    ((mapW2Homeo e μ : ProbabilityMeasure Y) : Measure Y) =
      ((μ : ProbabilityMeasure X) : Measure X).map e :=
  congrArg (fun q : ProbabilityMeasure Y ↦ (q : Measure Y))
    (TauCeti.WassersteinSpace.coe_mk (mapW2Prob e μ) _)

omit [CompleteSpace X] [SecondCountableTopology X]
  [CompleteSpace Y] [SecondCountableTopology Y] in
private theorem mapW2Homeo_symm_apply (e : X ≃ₜ Y) (ν : TauCeti.WassersteinSpace 2 Y) :
    mapW2Homeo e (mapW2Homeo e.symm ν) = ν := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [coe_mapW2Homeo, coe_mapW2Homeo,
    Measure.map_map e.continuous.measurable e.symm.continuous.measurable,
    show (e ∘ e.symm : Y → Y) = id from funext e.apply_symm_apply, Measure.map_id]

omit [BoundedSpace X] in
private theorem dist_mapW2Homeo_le (e : X ≃ₜ Y) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hup : ∀ x₁ x₂ : X, dist (e x₁) (e x₂) ≤ Λ * dist x₁ x₂)
    (μ₀ μ₁ : TauCeti.WassersteinSpace 2 X) :
    dist (mapW2Homeo e μ₀) (mapW2Homeo e μ₁) ≤ Λ * dist μ₀ μ₁ := by
  set ν₀ := ((μ₀ : ProbabilityMeasure X) : Measure X)
  set ν₁ := ((μ₁ : ProbabilityMeasure X) : Measure X)
  obtain ⟨q, hq_opt⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow ν₀ ν₁ (2 : ℝ)
  have hq : TauCeti.IsCoupling q ν₀ ν₁ := hq_opt.toIsCoupling
  have hqY : TauCeti.IsCoupling (q.map (Prod.map e e)) (ν₀.map e) (ν₁.map e) :=
    hq.map e.continuous.measurable e.continuous.measurable
  have hed_sq :
      TauCeti.wassersteinEDist 2 (ν₀.map e) (ν₁.map e) ^ (2 : ℝ) ≤
        (ENNReal.ofReal Λ * TauCeti.wassersteinEDist 2 ν₀ ν₁) ^ (2 : ℝ) := by
    calc TauCeti.wassersteinEDist 2 (ν₀.map e) (ν₁.map e) ^ (2 : ℝ)
        ≤ ∫⁻ w, edist w.1 w.2 ^ (2 : ℝ) ∂(q.map (Prod.map e e)) :=
          TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist two_ne_zero
            ENNReal.ofNat_ne_top hqY
      _ = ∫⁻ z, edist (e z.1) (e z.2) ^ (2 : ℝ) ∂q := by
          rw [lintegral_map (measurable_edist.pow_const _)
            (e.continuous.measurable.prodMap e.continuous.measurable)]
          rfl
      _ ≤ ∫⁻ z, (ENNReal.ofReal Λ * edist z.1 z.2) ^ (2 : ℝ) ∂q := by
          refine lintegral_mono fun z ↦ ENNReal.rpow_le_rpow ?_ zero_le_two
          rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul hΛ]
          exact ENNReal.ofReal_le_ofReal (hup z.1 z.2)
      _ = ENNReal.ofReal Λ ^ (2 : ℝ) * ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂q := by
          have hfn : (fun z : X × X ↦ (ENNReal.ofReal Λ * edist z.1 z.2) ^ (2 : ℝ)) =
              fun z ↦ ENNReal.ofReal Λ ^ (2 : ℝ) * edist z.1 z.2 ^ (2 : ℝ) := by
            ext z
            rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
          rw [hfn, lintegral_const_mul _ (measurable_edist.pow_const _)]
      _ = (ENNReal.ofReal Λ * TauCeti.wassersteinEDist 2 ν₀ ν₁) ^ (2 : ℝ) := by
          have htc := TauCeti.wassersteinEDist_rpow_eq_transportCost (μ := ν₀) (ν := ν₁)
            measurable_edist two_ne_zero ENNReal.ofNat_ne_top
          simp only [ENNReal.toReal_ofNat] at htc
          rw [hq_opt.lintegral_eq, ← htc, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
  have hed :
      TauCeti.wassersteinEDist 2 (ν₀.map e) (ν₁.map e) ≤
        ENNReal.ofReal Λ * TauCeti.wassersteinEDist 2 ν₀ ν₁ := by
    have hr := ENNReal.rpow_le_rpow hed_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    simpa only [← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
      ENNReal.rpow_one] using hr
  rw [TauCeti.WassersteinSpace.dist_def, TauCeti.WassersteinSpace.dist_def,
    coe_mapW2Homeo, coe_mapW2Homeo]
  have hne : ENNReal.ofReal Λ * TauCeti.wassersteinEDist 2 ν₀ ν₁ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ₀ μ₁)
  have hreal := ENNReal.toReal_mono hne hed
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hΛ] at hreal

private theorem le_dist_mapW2Homeo (e : X ≃ₜ Y)
    (hlow : ∀ x₁ x₂ : X, dist x₁ x₂ ≤ dist (e x₁) (e x₂))
    (μ₀ μ₁ : TauCeti.WassersteinSpace 2 X) :
    dist μ₀ μ₁ ≤ dist (mapW2Homeo e μ₀) (mapW2Homeo e μ₁) := by
  have hup_symm : ∀ y₁ y₂ : Y, dist (e.symm y₁) (e.symm y₂) ≤ 1 * dist y₁ y₂ := by
    intro y₁ y₂
    rw [one_mul]
    simpa [e.apply_symm_apply] using hlow (e.symm y₁) (e.symm y₂)
  have h := dist_mapW2Homeo_le e.symm zero_le_one hup_symm (mapW2Homeo e μ₀) (mapW2Homeo e μ₁)
  have hid (μ : TauCeti.WassersteinSpace 2 X) :
      mapW2Homeo e.symm (mapW2Homeo e μ) = μ := mapW2Homeo_symm_apply e.symm μ
  simpa only [hid, one_mul] using h

omit [CompleteSpace X] [BoundedSpace X] [CompleteSpace Y] in
private theorem perturbedWassersteinLambdaPlus_bilip_distortion (e : X ≃ₜ Y)
    {Λ h h₀ K K₁ : ℝ} (_hΛ : 0 < Λ) (_hh : 0 ≤ h) (hh₀ : 0 ≤ h₀) (hK : 0 < K) (hK₁ : 0 < K₁)
    (hθ : ∀ x₁ x₂ : X,
      Real.sqrt K * max (Λ⁻¹ * dist (e x₁) (e x₂) - h) 0 ≤
        Real.sqrt K₁ * max (dist x₁ x₂ - h₀) 0)
    (μ₀ μ₁ : TauCeti.WassersteinSpace 2 X) :
    K * perturbedWassersteinLambdaPlus Λ h
        ((mapW2Homeo e μ₀ : ProbabilityMeasure Y) : Measure Y)
        ((mapW2Homeo e μ₁ : ProbabilityMeasure Y) : Measure Y) ^ 2 ≤
      K₁ * perturbedWassersteinPlus h₀
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) ^ 2 := by
  set ν₀ := ((μ₀ : ProbabilityMeasure X) : Measure X)
  set ν₁ := ((μ₁ : ProbabilityMeasure X) : Measure X)
  have he : Measurable e := e.continuous.measurable
  have hee : Measurable (Prod.map e e) := he.prodMap he
  have hcost_Y : Measurable fun p : Y × Y ↦ ENNReal.ofReal (max (Λ⁻¹ * dist p.1 p.2 - h) 0) :=
    (((continuous_const.mul (continuous_fst.dist continuous_snd)).sub continuous_const).max
      continuous_const).measurable.ennreal_ofReal
  have hcost_X : Measurable fun p : X × X ↦ ENNReal.ofReal (max (dist p.1 p.2 - h₀) 0) :=
    (((continuous_fst.dist continuous_snd).sub continuous_const).max
      continuous_const).measurable.ennreal_ofReal
  set α := Real.sqrt (K₁ / K)
  have hα : 0 < α := Real.sqrt_pos.mpr (div_pos hK₁ hK)
  have hpt : ∀ p : X × X,
      max (Λ⁻¹ * dist (e p.1) (e p.2) - h) 0 ≤ α * max (dist p.1 p.2 - h₀) 0 := by
    intro p
    have h1 := hθ p.1 p.2
    have hsqK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
    have hα_eq : Real.sqrt K₁ / Real.sqrt K = α := by
      rw [← Real.sqrt_div hK₁.le]
    rw [← hα_eq, div_mul_eq_mul_div, le_div_iff₀ hsqK]
    linarith [h1]
  have hed :
      perturbedWassersteinEDistLambdaPlus Λ h (ν₀.map e) (ν₁.map e) ≤
        ENNReal.ofReal α * perturbedWassersteinEDistPlus h₀ ν₀ ν₁ := by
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
    rw [eLpNorm_map_measure hcost_Y.aestronglyMeasurable hee.aemeasurable]
    have hcm : Measurable fun p : X × X ↦ ENNReal.ofReal (α * max (dist p.1 p.2 - h₀) 0) := by
      simp_rw [ENNReal.ofReal_mul hα.le]
      exact measurable_const.mul hcost_X
    have hnorm_scale :
        eLpNorm (fun p : X × X ↦ ENNReal.ofReal (α * max (dist p.1 p.2 - h₀) 0)) 2 q =
          ENNReal.ofReal α *
            eLpNorm (fun p : X × X ↦ ENNReal.ofReal (max (dist p.1 p.2 - h₀) 0)) 2 q := by
      rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top hcm.aemeasurable,
        TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top hcost_X.aemeasurable]
      simp only [ENNReal.toReal_ofNat]
      have hfn :
          (fun p : X × X ↦ ENNReal.ofReal (α * max (dist p.1 p.2 - h₀) 0) ^ (2 : ℝ)) =
            fun p ↦ ENNReal.ofReal α ^ (2 : ℝ) *
              ENNReal.ofReal (max (dist p.1 p.2 - h₀) 0) ^ (2 : ℝ) := by
        ext p
        rw [ENNReal.ofReal_mul hα.le, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
      rw [hfn, lintegral_const_mul _ (hcost_X.pow_const _),
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
    refine (eLpNorm_mono_eNorm (hcost_Y.comp hee).aestronglyMeasurable fun p ↦ ?_).trans_eq
      hnorm_scale
    simp only [Function.comp_def, eNorm_eq_self]
    exact ENNReal.ofReal_le_ofReal (hpt p)
  have hfin_X : perturbedWassersteinEDistPlus h₀ ν₀ ν₁ ≠ ∞ :=
    perturbedWassersteinEDistPlus_ne_top hh₀ μ₀ μ₁
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_X) hed
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.le] at hreal
  rw [coe_mapW2Homeo, coe_mapW2Homeo]
  change perturbedWassersteinLambdaPlus Λ h (ν₀.map e) (ν₁.map e) ≤
    α * perturbedWassersteinPlus h₀ ν₀ ν₁ at hreal
  have hsq :
      perturbedWassersteinLambdaPlus Λ h (ν₀.map e) (ν₁.map e) ^ 2 ≤
        (α * perturbedWassersteinPlus h₀ ν₀ ν₁) ^ 2 :=
    pow_le_pow_left₀ (perturbedWassersteinLambdaPlus_nonneg _ _ _ _) hreal 2
  have hα_sq : α ^ 2 = K₁ / K := Real.sq_sqrt (div_nonneg hK₁.le hK.le)
  calc K * perturbedWassersteinLambdaPlus Λ h (ν₀.map e) (ν₁.map e) ^ 2
      ≤ K * (α * perturbedWassersteinPlus h₀ ν₀ ν₁) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hK.le
    _ = (K * α ^ 2) * perturbedWassersteinPlus h₀ ν₀ ν₁ ^ 2 := by ring
    _ = K₁ * perturbedWassersteinPlus h₀ ν₀ ν₁ ^ 2 := by rw [hα_sq, mul_div_cancel₀ _ hK.ne']

omit [BoundedSpace X] in
private theorem roughCD_zero_of_curvatureDimension (M : TauCeti.MetricMeasureSpace X)
    {K N : ℝ} (hCD : M.CurvatureDimension K N) :
    RoughCD M 0 K N := by
  rw [← roughLambdaCDGen_one_iff_roughCD]
  exact roughLambdaCDGen_of_curvatureDimension hCD

private theorem roughCurv_zero_of_curvatureDimensionInfinity (M : TauCeti.MetricMeasureSpace X)
    {K : ℝ} (hK : 0 ≤ K) (hCD : M.CurvatureDimensionInfinity K) :
    RoughCurv M 0 K := by
  have : IsFiniteMeasure M.reference := ⟨M.finite_bounded _ BoundedSpace.bounded_univ⟩
  intro μ₀ μ₁ _ _ _ _ hE₀ hE₁ t ht
  obtain ⟨γ, hγ, hconv⟩ := hCD.exists_isGeodesicSegment_convexAlong hE₀ hE₁
  have ht0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have ht1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hd0 := hγ.dist_eq 0 ht0 t ht
  have hd1 := hγ.dist_eq t ht 1 ht1
  rw [hγ.source] at hd0
  rw [hγ.target] at hd1
  have hη_ac : ((γ t : ProbabilityMeasure X) : Measure X) ≪ M.reference := by
    by_contra hnac
    have htop := TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hnac
    have hc := TauCeti.convexAlong_def.mp hconv t ht
    rw [hγ.source, hγ.target, htop] at hc
    have hbot₀ : TauCeti.boltzmannEntropy M.reference
        ((μ₀ : ProbabilityMeasure X) : Measure X) ≠ ⊥ := TauCeti.boltzmannEntropy_ne_bot
    have hbot₁ : TauCeti.boltzmannEntropy M.reference
        ((μ₁ : ProbabilityMeasure X) : Measure X) ≠ ⊥ := TauCeti.boltzmannEntropy_ne_bot
    lift TauCeti.boltzmannEntropy M.reference ((μ₀ : ProbabilityMeasure X) : Measure X) to ℝ
      using ⟨hE₀, hbot₀⟩ with E₀
    lift TauCeti.boltzmannEntropy M.reference ((μ₁ : ProbabilityMeasure X) : Measure X) to ℝ
      using ⟨hE₁, hbot₁⟩ with E₁
    have hlt : (((1 - t) * E₀ + t * E₁ - K / 2 * t * (1 - t) * dist μ₀ μ₁ ^ 2 : ℝ) : EReal) <
        ⊤ := EReal.coe_lt_top _
    have hle : (⊤ : EReal) ≤
        (((1 - t) * E₀ + t * E₁ - K / 2 * t * (1 - t) * dist μ₀ μ₁ ^ 2 : ℝ) : EReal) :=
      hc.trans_eq (by push_cast; rfl)
    exact not_le_of_gt hlt hle
  have hrough : IsRoughIntermediate 0 μ₀ μ₁ t (γ t) := by
    refine ⟨?_, ?_⟩
    · rw [hd0, zero_sub, abs_neg, abs_of_nonneg ht.1, add_zero]
    · rw [hd1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2), add_zero]
  refine ⟨γ t, hη_ac, BoundedSpace.bounded_univ.subset (subset_univ _), hrough, ?_⟩
  have hW_eq : perturbedWassersteinSigned K 0
      ((μ₀ : ProbabilityMeasure X) : Measure X)
      ((μ₁ : ProbabilityMeasure X) : Measure X) = dist μ₀ μ₁ := by
    rw [perturbedWassersteinSigned, ite_eq_left hK, perturbedWassersteinPlus]
    have hed_eq : perturbedWassersteinEDistPlus 0
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X) =
        TauCeti.wassersteinEDist 2
          ((μ₀ : ProbabilityMeasure X) : Measure X)
          ((μ₁ : ProbabilityMeasure X) : Measure X) := by
      refine le_antisymm
        (perturbedWassersteinEDistPlus_le_wassersteinEDist le_rfl _ _) ?_
      simpa [add_zero, ENNReal.ofReal_zero] using
        wassersteinEDist_le_perturbedWassersteinEDistPlus_add (h := 0) le_rfl
          ((μ₀ : ProbabilityMeasure X) : Measure X)
          ((μ₁ : ProbabilityMeasure X) : Measure X)
    rw [hed_eq, ← TauCeti.WassersteinSpace.dist_def]
  rw [hW_eq]
  have hc := TauCeti.convexAlong_def.mp hconv t ht
  rwa [hγ.source, hγ.target] at hc

private theorem spindle_distortionSigma_eq_cases {K m t θ : ℝ} (hm : 0 < m) :
    TauCeti.distortionSigma K m t θ =
      if m * Real.pi ^ 2 ≤ K * θ ^ 2 then ⊤
      else if 0 < K * θ ^ 2 then
        ENNReal.ofReal (Real.sin (t * Real.sqrt (K * θ ^ 2 / m)) /
          Real.sin (Real.sqrt (K * θ ^ 2 / m)))
      else if K * θ ^ 2 = 0 then ENNReal.ofReal t
      else ENNReal.ofReal (Real.sinh (t * Real.sqrt (-(K * θ ^ 2 / m))) /
        Real.sinh (Real.sqrt (-(K * θ ^ 2 / m)))) := by
  split_ifs with h1 h2 h3
  · exact TauCeti.distortionSigma_eq_top_of_le hm h1
  · exact TauCeti.distortionSigma_of_pos h2 (lt_of_not_ge h1)
  · rcases mul_eq_zero.mp h3 with rfl | hθ0
    · exact TauCeti.distortionSigma_zero_left
    · rw [sq_eq_zero_iff.mp hθ0]
      exact TauCeti.distortionSigma_zero_right
  · exact TauCeti.distortionSigma_of_neg hm (lt_of_le_of_ne (le_of_not_gt h2) h3)

private theorem spindle_distortionTau_eq_cases {K N' t θ : ℝ} (hN' : 1 ≤ N') :
    TauCeti.distortionTau K N' t θ =
      if 1 < N' then
        if (N' - 1) * Real.pi ^ 2 ≤ K * θ ^ 2 then ⊤
        else ENNReal.ofReal t ^ (1 / N') *
          TauCeti.distortionSigma K (N' - 1) t θ ^ (1 - 1 / N')
      else if 0 < K * θ ^ 2 then ⊤ else ENNReal.ofReal t := by
  rcases hN'.eq_or_lt with rfl | hlt
  · rw [ite_eq_right (lt_irrefl 1)]
    split_ifs with hpos
    · exact TauCeti.distortionTau_one_eq_top_of_pos hpos
    · exact TauCeti.distortionTau_one_of_nonpos (le_of_not_gt hpos)
  · rw [ite_eq_left hlt]
    split_ifs with hpi
    · exact TauCeti.distortionTau_eq_top_of_le hlt hpi
    · exact TauCeti.distortionTau_of_one_lt hlt (lt_of_not_ge hpi)

private theorem spindle_measurable_distortionSigma_right {K m s : ℝ} (hm : 0 < m) :
    Measurable fun θ : ℝ ↦ TauCeti.distortionSigma K m s θ := by
  have hq_m : Measurable fun θ : ℝ ↦ K * θ ^ 2 :=
    (continuous_const.mul (continuous_pow 2)).measurable
  simp_rw [spindle_distortionSigma_eq_cases hm]
  have hr_pos : Measurable fun θ : ℝ ↦ Real.sqrt (K * θ ^ 2 / m) :=
    (Real.continuous_sqrt.comp ((continuous_const.mul (continuous_pow 2)).div_const m)).measurable
  have hr_neg : Measurable fun θ : ℝ ↦ Real.sqrt (-(K * θ ^ 2 / m)) :=
    (Real.continuous_sqrt.comp
      (((continuous_const.mul (continuous_pow 2)).div_const m).neg)).measurable
  have hb_pos : Measurable fun θ : ℝ ↦
      ENNReal.ofReal (Real.sin (s * Real.sqrt (K * θ ^ 2 / m)) /
        Real.sin (Real.sqrt (K * θ ^ 2 / m))) :=
    ENNReal.measurable_ofReal.comp
      (((Real.continuous_sin.measurable.comp (measurable_const.mul hr_pos))).div
        (Real.continuous_sin.measurable.comp hr_pos))
  have hb_neg : Measurable fun θ : ℝ ↦
      ENNReal.ofReal (Real.sinh (s * Real.sqrt (-(K * θ ^ 2 / m))) /
        Real.sinh (Real.sqrt (-(K * θ ^ 2 / m)))) :=
    ENNReal.measurable_ofReal.comp
      (((Real.continuous_sinh.measurable.comp (measurable_const.mul hr_neg))).div
        (Real.continuous_sinh.measurable.comp hr_neg))
  exact Measurable.ite (measurableSet_le measurable_const hq_m) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const hq_m) hb_pos
      (Measurable.ite (measurableSet_eq_fun hq_m measurable_const) measurable_const hb_neg))

private theorem spindle_measurable_distortionTau_right {K N' s : ℝ} (hN' : 1 ≤ N') :
    Measurable fun θ : ℝ ↦ TauCeti.distortionTau K N' s θ := by
  have hq_m : Measurable fun θ : ℝ ↦ K * θ ^ 2 :=
    (continuous_const.mul (continuous_pow 2)).measurable
  simp_rw [spindle_distortionTau_eq_cases hN']
  rcases hN'.eq_or_lt with rfl | hlt
  · simp only [lt_self_iff_false, ↓reduceIte]
    exact Measurable.ite (measurableSet_lt measurable_const hq_m) measurable_const measurable_const
  · simp only [hlt, ↓reduceIte]
    exact Measurable.ite (measurableSet_le measurable_const hq_m) measurable_const
      (measurable_const.mul
        ((spindle_measurable_distortionSigma_right (sub_pos.mpr hlt)).pow_const _))

private theorem roughLambdaCD_of_roughCD_bilip
    (M_X : TauCeti.MetricMeasureSpace X) (M_Y : TauCeti.MetricMeasureSpace Y)
    [IsFiniteMeasure M_X.reference]
    (e : X ≃ₜ Y) (hmap : M_Y.reference = M_X.reference.map e)
    {Λ h₀ h_s h K K₁ N D : ℝ}
    (hΛ : 1 ≤ Λ) (hh₀ : 0 ≤ h₀) (hh_s : 0 ≤ h_s) (_hh : 0 ≤ h)
    (hΛh₀ : Λ * h₀ ≤ h) (hΛhs : Λ * h_s ≤ h)
    (hK : 0 < K) (hK₁ : 0 < K₁) (hN : 1 ≤ N)
    (hD : 0 ≤ D) (hdiam : Metric.diam (Set.univ : Set X) ≤ D) (h2Dh : 2 * D * h₀ ≤ h_s ^ 2)
    (hlow : ∀ x₁ x₂ : X, dist x₁ x₂ ≤ dist (e x₁) (e x₂))
    (hup : ∀ x₁ x₂ : X, dist (e x₁) (e x₂) ≤ Λ * dist x₁ x₂)
    (hθ : ∀ x₁ x₂ : X,
      Real.sqrt K * max (Λ⁻¹ * dist (e x₁) (e x₂) - h) 0 ≤
        Real.sqrt K₁ * max (dist x₁ x₂ - h₀) 0)
    (hCD : RoughCD M_X h₀ K₁ N) :
    RoughLambdaCDsGen M_Y Λ h K N ∧ RoughLambdaCDGen M_Y Λ h K N := by
  have : IsFiniteMeasure M_Y.reference := by rw [hmap]; infer_instance
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hs_sq_le : Λ ^ 2 * (Real.sqrt (2 * D * h₀)) ^ 2 ≤ h ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    have h1 : Λ ^ 2 * (2 * D * h₀) ≤ Λ ^ 2 * h_s ^ 2 :=
      mul_le_mul_of_nonneg_left h2Dh (sq_nonneg Λ)
    have h2 : (Λ * h_s) ^ 2 ≤ h ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hΛ0.le hh_s) hΛhs 2
    nlinarith
  have hcore :
      ∀ ⦃ν₀ ν₁ : TauCeti.WassersteinSpace 2 Y⦄,
        ((ν₀ : ProbabilityMeasure Y) : Measure Y) ≪ M_Y.reference →
        ((ν₁ : ProbabilityMeasure Y) : Measure Y) ≪ M_Y.reference →
        Bornology.IsBounded ((ν₀ : ProbabilityMeasure Y) : Measure Y).support →
        Bornology.IsBounded ((ν₁ : ProbabilityMeasure Y) : Measure Y).support →
        ∃ q : Measure (Y × Y),
          TauCeti.IsCoupling q
            ((ν₀ : ProbabilityMeasure Y) : Measure Y)
            ((ν₁ : ProbabilityMeasure Y) : Measure Y) ∧
          ∀ t ∈ Icc (0 : ℝ) 1,
            ∃ η : TauCeti.WassersteinSpace 2 Y,
              ((η : ProbabilityMeasure Y) : Measure Y) ≪ M_Y.reference ∧
              Bornology.IsBounded ((η : ProbabilityMeasure Y) : Measure Y).support ∧
              IsStrongLambdaRoughIntermediate Λ h ν₀ ν₁ t η ∧
              IsLambdaRoughIntermediate Λ h ν₀ ν₁ t η ∧
              ∀ N' ≥ N,
                TauCeti.renyiEntropy N' M_Y.reference
                    ((η : ProbabilityMeasure Y) : Measure Y) ≤
                  -((∫⁻ z, (TauCeti.distortionTau K N' (1 - t)
                        (thetaLambda K Λ h (dist z.1 z.2)) *
                      ((ν₀ : ProbabilityMeasure Y) : Measure Y).rnDeriv
                        M_Y.reference z.1 ^ (-N'⁻¹) +
                    TauCeti.distortionTau K N' t
                        (thetaLambda K Λ h (dist z.1 z.2)) *
                      ((ν₁ : ProbabilityMeasure Y) : Measure Y).rnDeriv
                        M_Y.reference z.2 ^ (-N'⁻¹)) ∂q : ℝ≥0∞) : EReal) := by
    intro ν₀ ν₁ hac₀ hac₁ _ _
    set μ₀ := mapW2Homeo e.symm ν₀
    set μ₁ := mapW2Homeo e.symm ν₁
    have hmap_μ₀ : ((μ₀ : ProbabilityMeasure X) : Measure X).map e =
        ((ν₀ : ProbabilityMeasure Y) : Measure Y) := by
      simpa [μ₀] using congrArg (fun m : TauCeti.WassersteinSpace 2 Y ↦
        ((m : ProbabilityMeasure Y) : Measure Y)) (mapW2Homeo_symm_apply e ν₀)
    have hmap_μ₁ : ((μ₁ : ProbabilityMeasure X) : Measure X).map e =
        ((ν₁ : ProbabilityMeasure Y) : Measure Y) := by
      simpa [μ₁] using congrArg (fun m : TauCeti.WassersteinSpace 2 Y ↦
        ((m : ProbabilityMeasure Y) : Measure Y)) (mapW2Homeo_symm_apply e ν₁)
    have hac₀_X : ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M_X.reference := by
      rw [← absCont_map_homeo_iff M_X.reference e, hmap_μ₀, ← hmap]
      exact hac₀
    have hac₁_X : ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M_X.reference := by
      rw [← absCont_map_homeo_iff M_X.reference e, hmap_μ₁, ← hmap]
      exact hac₁
    obtain ⟨q_X, hq_X, hall⟩ := hCD hac₀_X hac₁_X
      (BoundedSpace.bounded_univ.subset (subset_univ _))
      (BoundedSpace.bounded_univ.subset (subset_univ _))
    set q_Y : Measure (Y × Y) := q_X.map (Prod.map e e)
    have hq_Y : TauCeti.IsCoupling q_Y
        ((ν₀ : ProbabilityMeasure Y) : Measure Y)
        ((ν₁ : ProbabilityMeasure Y) : Measure Y) := by
      have h := hq_X.map e.continuous.measurable e.continuous.measurable
      rwa [hmap_μ₀, hmap_μ₁] at h
    refine ⟨q_Y, hq_Y, fun t ht ↦ ?_⟩
    obtain ⟨η_X, hac_ηX, _, hrough_X, hS_X⟩ := hall t ht
    set η_Y := mapW2Homeo e η_X
    have hac_ηY : ((η_Y : ProbabilityMeasure Y) : Measure Y) ≪ M_Y.reference := by
      rw [coe_mapW2Homeo, hmap]
      exact (absCont_map_homeo_iff M_X.reference e _).mpr hac_ηX
    have hstrong_X :
        IsStrongRoughIntermediate (Real.sqrt (2 * D * h₀)) μ₀ μ₁ t η_X :=
      isStrongRoughIntermediate_of_isRoughIntermediate hD hh₀ ht
        (wassersteinSpace_dist_le_of_diam_univ_le hD hdiam μ₀ μ₁)
        (wassersteinSpace_dist_le_of_diam_univ_le hD hdiam μ₀ η_X)
        (wassersteinSpace_dist_le_of_diam_univ_le hD hdiam η_X μ₁) hrough_X
    have hd₀_le : dist ν₀ η_Y ≤ Λ * dist μ₀ η_X := by
      have h1 := dist_mapW2Homeo_le e hΛ0.le hup μ₀ η_X
      rwa [show mapW2Homeo e μ₀ = ν₀ from mapW2Homeo_symm_apply e ν₀] at h1
    have hd₁_le : dist η_Y ν₁ ≤ Λ * dist η_X μ₁ := by
      have h1 := dist_mapW2Homeo_le e hΛ0.le hup η_X μ₁
      rwa [show mapW2Homeo e μ₁ = ν₁ from mapW2Homeo_symm_apply e ν₁] at h1
    have hw_le : dist μ₀ μ₁ ≤ dist ν₀ ν₁ := by
      have h1 := le_dist_mapW2Homeo e hlow μ₀ μ₁
      rwa [show mapW2Homeo e μ₀ = ν₀ from mapW2Homeo_symm_apply e ν₀,
        show mapW2Homeo e μ₁ = ν₁ from mapW2Homeo_symm_apply e ν₁] at h1
    have hstrong_Y : IsStrongLambdaRoughIntermediate Λ h ν₀ ν₁ t η_Y :=
      spindle_strong_rough_bilip_alg hΛ0.le ht.1 ht.2 dist_nonneg dist_nonneg dist_nonneg
        hd₀_le hd₁_le hw_le hstrong_X hs_sq_le
    have hweak_Y : IsLambdaRoughIntermediate Λ h ν₀ ν₁ t η_Y :=
      ⟨spindle_weak_rough_bilip_alg hΛ0.le ht.1 hd₀_le hw_le hrough_X.1 hΛh₀,
        spindle_weak_rough_bilip_alg hΛ0.le (sub_nonneg.mpr ht.2) hd₁_le hw_le
          hrough_X.2 hΛh₀⟩
    refine ⟨η_Y, hac_ηY, BoundedSpace.bounded_univ.subset (subset_univ _),
      hstrong_Y, hweak_Y, fun N' hN' ↦ ?_⟩
    have hN'1 : 1 ≤ N' := hN.trans hN'
    have hN'0 : 0 < N' := zero_lt_one.trans_le hN'1
    have hren_eq :
        TauCeti.renyiEntropy N' M_Y.reference ((η_Y : ProbabilityMeasure Y) : Measure Y) =
          TauCeti.renyiEntropy N' M_X.reference ((η_X : ProbabilityMeasure X) : Measure X) := by
      rw [coe_mapW2Homeo, hmap]
      exact renyiEntropy_map_homeo M_X.reference e hN'0 hac_ηX
    rw [hren_eq]
    refine (hS_X N' hN').trans ?_
    rw [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
    have hm_int : Measurable fun z : Y × Y ↦
        TauCeti.distortionTau K N' (1 - t) (thetaLambda K Λ h (dist z.1 z.2)) *
            ((ν₀ : ProbabilityMeasure Y) : Measure Y).rnDeriv M_Y.reference z.1 ^ (-N'⁻¹) +
          TauCeti.distortionTau K N' t (thetaLambda K Λ h (dist z.1 z.2)) *
            ((ν₁ : ProbabilityMeasure Y) : Measure Y).rnDeriv M_Y.reference z.2 ^ (-N'⁻¹) := by
      have hm_τ (s : ℝ) : Measurable fun z : Y × Y ↦
          TauCeti.distortionTau K N' s (thetaLambda K Λ h (dist z.1 z.2)) := by
        refine (spindle_measurable_distortionTau_right hN'1).comp ?_
        rw [show (fun z : Y × Y ↦ thetaLambda K Λ h (dist z.1 z.2)) =
            fun z ↦ max 0 (Λ⁻¹ * dist z.1 z.2 - h) from by
          ext z; exact thetaLambda_of_nonneg hK.le]
        exact (continuous_const.max ((continuous_const.mul
          (continuous_fst.dist continuous_snd)).sub continuous_const)).measurable
      exact ((hm_τ (1 - t)).mul (((Measure.measurable_rnDeriv _ _).comp
        measurable_fst).pow_const _)).add
        ((hm_τ t).mul (((Measure.measurable_rnDeriv _ _).comp measurable_snd).pow_const _))
    rw [lintegral_map hm_int (e.continuous.measurable.prodMap e.continuous.measurable)]
    have hae₀ : ∀ᵐ z ∂q_X,
        ((ν₀ : ProbabilityMeasure Y) : Measure Y).rnDeriv M_Y.reference (e z.1) =
          ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M_X.reference z.1 := by
      have h := ae_rnDeriv_map_homeo M_X.reference e hac₀_X
      rw [hmap_μ₀, ← hmap] at h
      exact hq_X.measurePreserving_fst.quasiMeasurePreserving.ae (hac₀_X.ae_le h)
    have hae₁ : ∀ᵐ z ∂q_X,
        ((ν₁ : ProbabilityMeasure Y) : Measure Y).rnDeriv M_Y.reference (e z.2) =
          ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M_X.reference z.2 := by
      have h := ae_rnDeriv_map_homeo M_X.reference e hac₁_X
      rw [hmap_μ₁, ← hmap] at h
      exact hq_X.measurePreserving_snd.quasiMeasurePreserving.ae (hac₁_X.ae_le h)
    refine lintegral_mono_ae ((hae₀.and hae₁).mono fun z ⟨hz₀, hz₁⟩ ↦ ?_)
    simp only [Prod.map_fst, Prod.map_snd]
    rw [hz₀, hz₁]
    have htau (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        TauCeti.distortionTau K N' s (thetaLambda K Λ h (dist (e z.1) (e z.2))) ≤
          TauCeti.distortionTau K₁ N' s (roughTheta K₁ h₀ (dist z.1 z.2)) := by
      rw [thetaLambda_of_nonneg hK.le, roughTheta_of_nonneg hK₁.le]
      set a := max 0 (Λ⁻¹ * dist (e z.1) (e z.2) - h)
      set b := max (dist z.1 z.2 - h₀) 0
      have ha0 : 0 ≤ a := le_max_left _ _
      have hb0 : 0 ≤ b := le_max_right _ _
      have hab : Real.sqrt K * a ≤ Real.sqrt K₁ * b := by
        simpa only [a, b, max_comm 0 (Λ⁻¹ * dist (e z.1) (e z.2) - h)] using hθ z.1 z.2
      set a' := Real.sqrt (K / K₁) * a
      have ha'0 : 0 ≤ a' := mul_nonneg (Real.sqrt_nonneg _) ha0
      have ha'_le : a' ≤ b := by
        have hsqK₁ : 0 < Real.sqrt K₁ := Real.sqrt_pos.mpr hK₁
        rw [show a' = (Real.sqrt K * a) / Real.sqrt K₁ by
          dsimp [a']
          rw [Real.sqrt_div hK.le, div_mul_eq_mul_div]]
        exact (div_le_iff₀ hsqK₁).mpr (by linarith)
      have hsq_eq : K * a ^ 2 = K₁ * a' ^ 2 := by
        dsimp [a']
        rw [mul_pow, Real.sq_sqrt (div_nonneg hK.le hK₁.le)]
        field_simp [hK₁.ne']
      rw [distortionTau_congr_mul_sq hN'1 hs hsq_eq]
      exact distortionTau_mono_theta hK₁.le hN'1 hs ha'0 ha'_le
    exact add_le_add
      (mul_le_mul_left (htau (1 - t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩) _)
      (mul_le_mul_left (htau t ht) _)
  refine ⟨fun μ₀ μ₁ hac₀ hac₁ hb₀ hb₁ ↦ ?_, fun μ₀ μ₁ hac₀ hac₁ hb₀ hb₁ ↦ ?_⟩
  · obtain ⟨q, hq, hall⟩ := hcore hac₀ hac₁ hb₀ hb₁
    exact ⟨q, hq, fun t ht ↦ let ⟨η, hac, hb, hs, _, hS⟩ := hall t ht; ⟨η, hac, hb, hs, hS⟩⟩
  · obtain ⟨q, hq, hall⟩ := hcore hac₀ hac₁ hb₀ hb₁
    exact ⟨q, hq, fun t ht ↦ let ⟨η, hac, hb, _, hw, hS⟩ := hall t ht; ⟨η, hac, hb, hw, hS⟩⟩

private theorem roughLambdaCurv_of_roughCurv_bilip
    (M_X : TauCeti.MetricMeasureSpace X) (M_Y : TauCeti.MetricMeasureSpace Y)
    [IsFiniteMeasure M_X.reference]
    (e : X ≃ₜ Y) (hmap : M_Y.reference = M_X.reference.map e)
    {Λ h₀ h K K₁ : ℝ}
    (hΛ : 1 ≤ Λ) (hh₀ : 0 ≤ h₀) (hh : 0 ≤ h) (hΛh₀ : Λ * h₀ ≤ h)
    (hK : 0 < K) (hK₁ : 0 < K₁)
    (hlow : ∀ x₁ x₂ : X, dist x₁ x₂ ≤ dist (e x₁) (e x₂))
    (hup : ∀ x₁ x₂ : X, dist (e x₁) (e x₂) ≤ Λ * dist x₁ x₂)
    (hθ : ∀ x₁ x₂ : X,
      Real.sqrt K * max (Λ⁻¹ * dist (e x₁) (e x₂) - h) 0 ≤
        Real.sqrt K₁ * max (dist x₁ x₂ - h₀) 0)
    (hCurv : RoughCurv M_X h₀ K₁) :
    RoughLambdaCurv M_Y Λ h K ∧ RoughLambdaCurvP2 M_Y Λ h K := by
  have : IsFiniteMeasure M_Y.reference := by rw [hmap]; infer_instance
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hC : RoughLambdaCurv M_Y Λ h K := by
    intro ν₀ ν₁ hac₀ hac₁ _ _ hE₀ hE₁ t ht
    set μ₀ := mapW2Homeo e.symm ν₀
    set μ₁ := mapW2Homeo e.symm ν₁
    have hmap_μ₀ : ((μ₀ : ProbabilityMeasure X) : Measure X).map e =
        ((ν₀ : ProbabilityMeasure Y) : Measure Y) := by
      simpa [μ₀] using congrArg (fun m : TauCeti.WassersteinSpace 2 Y ↦
        ((m : ProbabilityMeasure Y) : Measure Y)) (mapW2Homeo_symm_apply e ν₀)
    have hmap_μ₁ : ((μ₁ : ProbabilityMeasure X) : Measure X).map e =
        ((ν₁ : ProbabilityMeasure Y) : Measure Y) := by
      simpa [μ₁] using congrArg (fun m : TauCeti.WassersteinSpace 2 Y ↦
        ((m : ProbabilityMeasure Y) : Measure Y)) (mapW2Homeo_symm_apply e ν₁)
    have hac₀_X : ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M_X.reference := by
      rw [← absCont_map_homeo_iff M_X.reference e, hmap_μ₀, ← hmap]
      exact hac₀
    have hac₁_X : ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M_X.reference := by
      rw [← absCont_map_homeo_iff M_X.reference e, hmap_μ₁, ← hmap]
      exact hac₁
    have hEnt₀ : TauCeti.boltzmannEntropy M_X.reference
        ((μ₀ : ProbabilityMeasure X) : Measure X) =
        TauCeti.boltzmannEntropy M_Y.reference
          ((ν₀ : ProbabilityMeasure Y) : Measure Y) := by
      rw [← hmap_μ₀, hmap]
      exact (boltzmannEntropy_map_homeo M_X.reference e _).symm
    have hEnt₁ : TauCeti.boltzmannEntropy M_X.reference
        ((μ₁ : ProbabilityMeasure X) : Measure X) =
        TauCeti.boltzmannEntropy M_Y.reference
          ((ν₁ : ProbabilityMeasure Y) : Measure Y) := by
      rw [← hmap_μ₁, hmap]
      exact (boltzmannEntropy_map_homeo M_X.reference e _).symm
    obtain ⟨η_X, hac_ηX, _, hrough_X, hEnt_X⟩ := hCurv hac₀_X hac₁_X
      (BoundedSpace.bounded_univ.subset (subset_univ _))
      (BoundedSpace.bounded_univ.subset (subset_univ _))
      (hEnt₀ ▸ hE₀) (hEnt₁ ▸ hE₁) t ht
    set η_Y := mapW2Homeo e η_X
    have hac_ηY : ((η_Y : ProbabilityMeasure Y) : Measure Y) ≪ M_Y.reference := by
      rw [coe_mapW2Homeo, hmap]
      exact (absCont_map_homeo_iff M_X.reference e _).mpr hac_ηX
    have hd₀_le : dist ν₀ η_Y ≤ Λ * dist μ₀ η_X := by
      have h1 := dist_mapW2Homeo_le e hΛ0.le hup μ₀ η_X
      rwa [show mapW2Homeo e μ₀ = ν₀ from mapW2Homeo_symm_apply e ν₀] at h1
    have hd₁_le : dist η_Y ν₁ ≤ Λ * dist η_X μ₁ := by
      have h1 := dist_mapW2Homeo_le e hΛ0.le hup η_X μ₁
      rwa [show mapW2Homeo e μ₁ = ν₁ from mapW2Homeo_symm_apply e ν₁] at h1
    have hw_le : dist μ₀ μ₁ ≤ dist ν₀ ν₁ := by
      have h1 := le_dist_mapW2Homeo e hlow μ₀ μ₁
      rwa [show mapW2Homeo e μ₀ = ν₀ from mapW2Homeo_symm_apply e ν₀,
        show mapW2Homeo e μ₁ = ν₁ from mapW2Homeo_symm_apply e ν₁] at h1
    have hweak_Y : IsLambdaRoughIntermediate Λ h ν₀ ν₁ t η_Y :=
      ⟨spindle_weak_rough_bilip_alg hΛ0.le ht.1 hd₀_le hw_le hrough_X.1 hΛh₀,
        spindle_weak_rough_bilip_alg hΛ0.le (sub_nonneg.mpr ht.2) hd₁_le hw_le
          hrough_X.2 hΛh₀⟩
    refine ⟨η_Y, hac_ηY, BoundedSpace.bounded_univ.subset (subset_univ _), hweak_Y, ?_⟩
    have hEnt_η : TauCeti.boltzmannEntropy M_Y.reference
        ((η_Y : ProbabilityMeasure Y) : Measure Y) =
        TauCeti.boltzmannEntropy M_X.reference
          ((η_X : ProbabilityMeasure X) : Measure X) := by
      rw [coe_mapW2Homeo, hmap]
      exact boltzmannEntropy_map_homeo M_X.reference e _
    rw [hEnt_η]
    refine hEnt_X.trans ?_
    rw [hEnt₀, hEnt₁, sub_eq_add_neg, sub_eq_add_neg]
    refine add_le_add le_rfl ?_
    rw [← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_le_coe_iff]
    rw [perturbedWassersteinLambdaSigned, ite_eq_left hK.le,
      perturbedWassersteinSigned, ite_eq_left hK₁.le]
    have hW := perturbedWassersteinLambdaPlus_bilip_distortion e hΛ0 hh hh₀ hK hK₁ hθ μ₀ μ₁
    rw [coe_mapW2Homeo e μ₀, coe_mapW2Homeo e μ₁, hmap_μ₀, hmap_μ₁] at hW
    have ht01 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    have h1 : t * (1 - t) / 2 * (K * perturbedWassersteinLambdaPlus Λ h
        ((ν₀ : ProbabilityMeasure Y) : Measure Y)
        ((ν₁ : ProbabilityMeasure Y) : Measure Y) ^ 2) ≤
        t * (1 - t) / 2 * (K₁ * perturbedWassersteinPlus h₀
          ((μ₀ : ProbabilityMeasure X) : Measure X)
          ((μ₁ : ProbabilityMeasure X) : Measure X) ^ 2) :=
      mul_le_mul_of_nonneg_left hW (div_nonneg ht01 zero_le_two)
    linarith
  exact ⟨hC, (roughLambdaCurvP2_iff_roughLambdaCurv_of_isBounded M_Y
    (BoundedSpace.bounded_univ.subset (subset_univ _)) Λ h K).mpr hC⟩

end BiLipschitzDistortionTransfer

/-! ### 3. Theorem 9 Part (1): One-Dimensional Equality at $N = 1$ -/

section Part1OneDimensional

/-- Singleton probability metric-measure space on `PUnit` (`h = 0` witness for Theorem 9(1)). -/
def SpindleSingletonMMS : TauCeti.MetricMeasureSpace PUnit :=
  TauCeti.MetricMeasureSpace.ofFinite (Measure.dirac PUnit.unit)

instance instIsProbabilityMeasureSpindleSingletonMMS :
    IsProbabilityMeasure SpindleSingletonMMS.reference := by
  rw [SpindleSingletonMMS, TauCeti.MetricMeasureSpace.reference_ofFinite]
  infer_instance

theorem spindleSingleton_support_eq_univ :
    SpindleSingletonMMS.support = Set.univ := by
  ext x
  cases x
  simp only [mem_univ, iff_true, TauCeti.MetricMeasureSpace.support_def, SpindleSingletonMMS,
    TauCeti.MetricMeasureSpace.reference_ofFinite]
  rw [Measure.mem_support_iff_forall]
  intro U hU
  have hmem : PUnit.unit ∈ U := mem_of_mem_nhds hU
  calc (0 : ℝ≥0∞) < 1 := zero_lt_one
    _ = (Measure.dirac PUnit.unit) Set.univ := (measure_univ).symm
    _ = (Measure.dirac PUnit.unit) U := by
        congr 1
        exact (eq_univ_iff_forall.mpr fun y ↦ by cases y; exact hmem).symm

theorem spindleSingleton_diam_eq :
    Metric.diam (Set.univ : Set PUnit) = 0 := by
  refine le_antisymm ?_ Metric.diam_nonneg
  exact Metric.diam_le_of_forall_dist_le le_rfl fun x _ y _ ↦ by
    cases x; cases y; simp

private theorem roughLambda_of_cdZero_of_diam_le
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [BorelSpace X] [BoundedSpace X]
    (M : TauCeti.MetricMeasureSpace X)
    {Λ h K : ℝ} (hΛ : 1 ≤ Λ) (hh : 0 ≤ h) (hK : 0 < K)
    (hdiam : ∀ x₁ x₂ : X, dist x₁ x₂ ≤ Λ * h)
    (hCD : M.CurvatureDimension 0 1) (hCDinf : M.CurvatureDimensionInfinity 0) :
    RoughLambdaCDsGen M Λ h K 1 ∧
      RoughLambdaCDGen M Λ h K 1 ∧
      RoughLambdaCurv M Λ h K ∧
      RoughLambdaCurvP2 M Λ h K := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hθ_zero : ∀ x₁ x₂ : X, thetaLambda K Λ h (dist x₁ x₂) = 0 := fun x₁ x₂ ↦ by
    rw [thetaLambda_of_nonneg hK.le]
    exact spindle_max_inv_sub_eq_zero hΛ0 (hdiam x₁ x₂)
  have hCD_core : RoughLambdaCDsGen M Λ h K 1 ∧ RoughLambdaCDGen M Λ h K 1 := by
    have hcore :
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
                IsLambdaRoughIntermediate Λ h μ₀ μ₁ t η ∧
                ∀ N' ≥ (1 : ℝ),
                  TauCeti.renyiEntropy N' M.reference ((η : ProbabilityMeasure X) : Measure X) ≤
                    -((∫⁻ z, (TauCeti.distortionTau K N' (1 - t)
                          (thetaLambda K Λ h (dist z.1 z.2)) *
                        ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv
                          M.reference z.1 ^ (-N'⁻¹) +
                      TauCeti.distortionTau K N' t
                          (thetaLambda K Λ h (dist z.1 z.2)) *
                        ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv
                          M.reference z.2 ^ (-N'⁻¹)) ∂q : ℝ≥0∞) : EReal) := by
      intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁
      obtain ⟨q, hq, γ, hγ, hall⟩ :=
        (TauCeti.MetricMeasureSpace.curvatureDimension_iff.mp hCD) hac₀ hac₁ hb₀ hb₁
      refine ⟨q, hq.toIsCoupling, fun t ht ↦ ?_⟩
      obtain ⟨hac_γ, hb_γ, hS⟩ := hall t ht
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hd0 := hγ.dist_eq 0 h0 t ht
      have hd1 := hγ.dist_eq t ht 1 h1
      rw [hγ.source] at hd0
      rw [hγ.target] at hd1
      have hd0' : dist μ₀ (γ t) = t * dist μ₀ μ₁ := by
        rw [hd0, zero_sub, abs_neg, abs_of_nonneg ht.1]
      have hd1' : dist (γ t) μ₁ = (1 - t) * dist μ₀ μ₁ := by
        rw [hd1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]
      have hstrong : IsStrongLambdaRoughIntermediate Λ h μ₀ μ₁ t (γ t) := by
        unfold IsStrongLambdaRoughIntermediate
        rw [hd0', hd1']
        exact spindle_strong_intermediate_of_geodesic hΛ hh ht.1 ht.2 dist_nonneg
      have hweak_pair := spindle_weak_intermediate_of_geodesic hΛ hh ht.1 ht.2 dist_nonneg
        (w := dist μ₀ μ₁)
      have hweak : IsLambdaRoughIntermediate Λ h μ₀ μ₁ t (γ t) := by
        refine ⟨?_, ?_⟩
        · simpa [hd0'] using hweak_pair.1
        · simpa [hd1'] using hweak_pair.2
      refine ⟨γ t, hac_γ, hb_γ, hstrong, hweak, fun N' hN' ↦ (hS N' hN').trans ?_⟩
      rw [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
      refine lintegral_mono fun z ↦ ?_
      rw [hθ_zero z.1 z.2]
      have hsq0 : (0 : ℝ) * dist z.1 z.2 ^ 2 = K * (0 : ℝ) ^ 2 := by ring
      rw [distortionTau_congr_mul_sq hN' ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩ hsq0,
        distortionTau_congr_mul_sq hN' ht hsq0]
    refine ⟨fun μ₀ μ₁ hac₀ hac₁ hb₀ hb₁ ↦ ?_, fun μ₀ μ₁ hac₀ hac₁ hb₀ hb₁ ↦ ?_⟩
    · obtain ⟨q, hq, hall⟩ := hcore hac₀ hac₁ hb₀ hb₁
      exact ⟨q, hq, fun t ht ↦ let ⟨η, hac, hb, hs, _, hS⟩ := hall t ht; ⟨η, hac, hb, hs, hS⟩⟩
    · obtain ⟨q, hq, hall⟩ := hcore hac₀ hac₁ hb₀ hb₁
      exact ⟨q, hq, fun t ht ↦ let ⟨η, hac, hb, _, hw, hS⟩ := hall t ht; ⟨η, hac, hb, hw, hS⟩⟩
  have hCurv0 : RoughCurv M 0 0 := roughCurv_zero_of_curvatureDimensionInfinity M le_rfl hCDinf
  have hCurv : RoughLambdaCurv M Λ h K := by
    intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁ hE₀ hE₁ t ht
    obtain ⟨η, hacη, hbη, hrough0, hEnt0⟩ := hCurv0 hac₀ hac₁ hb₀ hb₁ hE₀ hE₁ t ht
    have hweak_pair := spindle_weak_intermediate_of_geodesic hΛ hh ht.1 ht.2 dist_nonneg
      (w := dist μ₀ μ₁)
    have hweak : IsLambdaRoughIntermediate Λ h μ₀ μ₁ t η := by
      refine ⟨?_, ?_⟩
      · exact (hrough0.1.trans_eq (by ring)).trans hweak_pair.1
      · exact (hrough0.2.trans_eq (by ring)).trans hweak_pair.2
    have hW_zero :
        perturbedWassersteinLambdaSigned K Λ h
          ((μ₀ : ProbabilityMeasure X) : Measure X)
          ((μ₁ : ProbabilityMeasure X) : Measure X) = 0 := by
      rw [perturbedWassersteinLambdaSigned, ite_eq_left hK.le, perturbedWassersteinLambdaPlus]
      have hed0 :
          perturbedWassersteinEDistLambdaPlus Λ h
            ((μ₀ : ProbabilityMeasure X) : Measure X)
            ((μ₁ : ProbabilityMeasure X) : Measure X) = 0 := by
        refine le_antisymm ?_ bot_le
        set ν₀ := ((μ₀ : ProbabilityMeasure X) : Measure X)
        set ν₁ := ((μ₁ : ProbabilityMeasure X) : Measure X)
        refine iInf₂_le_of_le (ν₀.prod ν₁) (TauCeti.isCoupling_prod ν₀ ν₁) ?_
        have hzero : ∀ p : X × X,
            ENNReal.ofReal (max (Λ⁻¹ * dist p.1 p.2 - h) 0 ^ 2) = 0 := fun p ↦ by
          have hmax : max (Λ⁻¹ * dist p.1 p.2 - h) 0 = 0 := by
            rw [max_comm]
            exact spindle_max_inv_sub_eq_zero hΛ0 (hdiam p.1 p.2)
          simp [hmax]
        rw [lintegral_congr hzero]
        simp
      rw [hed0, ENNReal.toReal_zero]
    refine ⟨η, hacη, hbη, hweak, hEnt0.trans_eq ?_⟩
    rw [hW_zero]
    simp
  exact ⟨hCD_core.1, hCD_core.2, hCurv,
    (roughLambdaCurvP2_iff_roughLambdaCurv_of_isBounded M
      (BoundedSpace.bounded_univ.subset (subset_univ _)) Λ h K).mpr hCurv⟩

theorem spindleSingleton_sharpness {Λ K : ℝ} (hΛ : 1 ≤ Λ) (hK : 0 < K) :
    RoughLambdaCDsGen SpindleSingletonMMS Λ 0 K 1 ∧
      RoughLambdaCDGen SpindleSingletonMMS Λ 0 K 1 ∧
      RoughLambdaCurv SpindleSingletonMMS Λ 0 K ∧
      RoughLambdaCurvP2 SpindleSingletonMMS Λ 0 K ∧
      Metric.diam (Set.univ : Set PUnit) = Λ * 0 := by
  have hCD : SpindleSingletonMMS.CurvatureDimension 0 1 := by
    rw [TauCeti.MetricMeasureSpace.curvatureDimension_iff]
    intro μ₀ μ₁ hac₀ hac₁ _ _
    have hprob_eq (p : ProbabilityMeasure PUnit) :
        (p : Measure PUnit) = Measure.dirac PUnit.unit := by
      ext s hs
      by_cases hmem : PUnit.unit ∈ s
      · have hs' : s = Set.univ := eq_univ_iff_forall.mpr fun x ↦ by cases x; exact hmem
        rw [hs', measure_univ, measure_univ]
      · have hs' : s = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ by cases x; exact hmem hx
        rw [hs', measure_empty, measure_empty]
    have hμ₀_eq : ((μ₀ : ProbabilityMeasure PUnit) : Measure PUnit) =
        Measure.dirac PUnit.unit := hprob_eq μ₀
    have hμ₁_eq : ((μ₁ : ProbabilityMeasure PUnit) : Measure PUnit) =
        Measure.dirac PUnit.unit := hprob_eq μ₁
    let q : Measure (PUnit × PUnit) := Measure.dirac (PUnit.unit, PUnit.unit)
    have hq_coup : TauCeti.IsCoupling q
        ((μ₀ : ProbabilityMeasure PUnit) : Measure PUnit)
        ((μ₁ : ProbabilityMeasure PUnit) : Measure PUnit) := by
      refine ⟨?_, ?_⟩
      · rw [Measure.fst, hμ₀_eq]
        ext s hs
        dsimp only [q]
        classical
        rw [Measure.map_apply measurable_fst hs,
          Measure.dirac_apply' _ (hs.preimage measurable_fst), Measure.dirac_apply' _ hs,
          Set.indicator_apply, Set.indicator_apply]
        by_cases hmem : PUnit.unit ∈ s <;> simp [hmem]
      · rw [Measure.snd, hμ₁_eq]
        ext s hs
        dsimp only [q]
        classical
        rw [Measure.map_apply measurable_snd hs,
          Measure.dirac_apply' _ (hs.preimage measurable_snd), Measure.dirac_apply' _ hs,
          Set.indicator_apply, Set.indicator_apply]
        by_cases hmem : PUnit.unit ∈ s <;> simp [hmem]
    have hq_opt : TauCeti.IsOptimalCoupling (fun z : PUnit × PUnit ↦ edist z.1 z.2 ^ (2 : ℝ))
        q ((μ₀ : ProbabilityMeasure PUnit) : Measure PUnit)
        ((μ₁ : ProbabilityMeasure PUnit) : Measure PUnit) := by
      rw [TauCeti.isOptimalCoupling_iff]
      refine ⟨hq_coup, fun r _ ↦ ?_⟩
      have h0 : (fun z : PUnit × PUnit ↦ edist z.1 z.2 ^ (2 : ℝ)) = fun _ ↦ 0 := by
        ext z; cases z.1; cases z.2; simp
      rw [h0]
      simp only [lintegral_const, zero_mul, le_rfl]
    have hμ_eq : μ₀ = μ₁ := by
      apply TauCeti.WassersteinSpace.ext
      apply ProbabilityMeasure.toMeasure_injective
      rw [hμ₀_eq, hμ₁_eq]
    let γ : ℝ → TauCeti.WassersteinSpace 2 PUnit := fun _ ↦ μ₀
    have hγ : TauCeti.IsGeodesicSegment γ μ₀ μ₁ := by
      refine ⟨rfl, hμ_eq, fun s _ t _ ↦ ?_⟩
      rw [← hμ_eq]
      simp [γ]
    refine ⟨q, hq_opt, γ, hγ, fun t ht ↦ ⟨hac₀, BoundedSpace.bounded_univ.subset (subset_univ _),
      fun N' hN' ↦ ?_⟩⟩
    have hN'0 : 0 < N' := zero_lt_one.trans_le hN'
    simp_rw [TauCeti.distortionTau_zero_left]
    rw [show γ t = μ₀ from rfl, ← hμ_eq, TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'0 hac₀]
    rw [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
    have hfst : ∫⁻ z, (((μ₀ : ProbabilityMeasure PUnit) : Measure PUnit).rnDeriv
        SpindleSingletonMMS.reference z.1 ^ (-N'⁻¹)) ∂q =
        ∫⁻ x, (((μ₀ : ProbabilityMeasure PUnit) : Measure PUnit).rnDeriv
          SpindleSingletonMMS.reference x ^ (-N'⁻¹))
          ∂((μ₀ : ProbabilityMeasure PUnit) : Measure PUnit) := by
      rw [← hq_coup.fst_eq, Measure.fst]
      rw [lintegral_map ((Measure.measurable_rnDeriv _ _).pow_const _) measurable_fst]
    have hm_rn : Measurable fun z : PUnit × PUnit ↦
        ((μ₀ : ProbabilityMeasure PUnit) : Measure PUnit).rnDeriv
          SpindleSingletonMMS.reference z.1 ^ (-N'⁻¹) :=
      Measurable.of_discrete
    have hm_rn1 : Measurable fun z : PUnit × PUnit ↦
        ((μ₀ : ProbabilityMeasure PUnit) : Measure PUnit).rnDeriv
          SpindleSingletonMMS.reference z.2 ^ (-N'⁻¹) :=
      Measurable.of_discrete
    rw [lintegral_add_left (hm_rn.const_mul _), lintegral_const_mul _ hm_rn,
      lintegral_const_mul _ hm_rn1, hfst, ← add_mul,
      ← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel, ENNReal.ofReal_one,
      one_mul]
  have hCDinf : SpindleSingletonMMS.CurvatureDimensionInfinity 0 :=
    curvatureDimensionInfinity_of_curvatureDimension SpindleSingletonMMS
      spindleSingleton_support_eq_univ le_rfl hCD
  have hres := roughLambda_of_cdZero_of_diam_le SpindleSingletonMMS hΛ le_rfl hK
    (fun x y ↦ by cases x; cases y; simp [mul_zero]) hCD hCDinf
  exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2,
    by rw [spindleSingleton_diam_eq, mul_zero]⟩

/-- Carrier `[0, Λ * h]` for Part (1) of Theorem 9 (`h > 0`). -/
abbrev SpindleInterval (Λ h : ℝ) : Type :=
  ↥(Set.Icc (0 : ℝ) (Λ * h))

instance instCompactSpaceSpindleInterval (Λ h : ℝ) :
    CompactSpace (SpindleInterval Λ h) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

instance instCompleteSpaceSpindleInterval (Λ h : ℝ) :
    CompleteSpace (SpindleInterval Λ h) :=
  isCompact_Icc.isComplete.completeSpace_coe

instance instBoundedSpaceSpindleInterval (Λ h : ℝ) :
    BoundedSpace (SpindleInterval Λ h) :=
  ⟨isCompact_univ.isBounded⟩

/-- Normalized Lebesgue probability measure $(\Lambda h)^{-1}\mathcal{L}^1|_{[0, \Lambda h]}$. -/
def spindleIntervalMeasure (Λ h : ℝ) : Measure (SpindleInterval Λ h) :=
  ENNReal.ofReal (Λ * h)⁻¹ • (volume : Measure ℝ).comap Subtype.val

/-- Bundled metric-measure space $([0, \Lambda h], |\cdot|, (\Lambda h)^{-1}\mathcal{L}^1)$. -/
def SpindleIntervalMMS (Λ h : ℝ) : TauCeti.MetricMeasureSpace (SpindleInterval Λ h) where
  reference := spindleIntervalMeasure Λ h
  finite_bounded s _ := by
    have hle : spindleIntervalMeasure Λ h s ≤ spindleIntervalMeasure Λ h Set.univ :=
      measure_mono (Set.subset_univ s)
    refine lt_of_le_of_lt hle ?_
    rw [spindleIntervalMeasure, smul_apply, smul_eq_mul,
      (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, Set.image_univ,
      Subtype.range_coe_subtype]
    change ENNReal.ofReal (Λ * h)⁻¹ * volume (Set.Icc (0 : ℝ) (Λ * h)) < ⊤
    simp only [Real.volume_Icc, sub_zero]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

@[simp]
theorem SpindleIntervalMMS_reference (Λ h : ℝ) :
    (SpindleIntervalMMS Λ h).reference = spindleIntervalMeasure Λ h :=
  rfl

theorem isProbabilityMeasure_spindleInterval {Λ h : ℝ} (hΛ : 0 < Λ) (hh : 0 < h) :
    IsProbabilityMeasure (SpindleIntervalMMS Λ h).reference := by
  refine ⟨?_⟩
  have hLh : 0 < Λ * h := mul_pos hΛ hh
  rw [SpindleIntervalMMS_reference, spindleIntervalMeasure, smul_apply, smul_eq_mul,
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, Set.image_univ,
    Subtype.range_coe_subtype]
  change ENNReal.ofReal (Λ * h)⁻¹ * volume (Set.Icc (0 : ℝ) (Λ * h)) = 1
  rw [Real.volume_Icc, sub_zero,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hLh.le), inv_mul_cancel₀ hLh.ne', ENNReal.ofReal_one]

private def box1ToIntervalEquivFun {Λ h : ℝ} :
    BoxCarrier 1 (Λ * h / 2) ≃ SpindleInterval Λ h where
  toFun x := ⟨x.1 0 + Λ * h / 2, by
    have hx := x.2 0
    rw [Set.mem_Icc] at hx ⊢
    constructor <;> linarith⟩
  invFun y := ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ y.1 - Λ * h / 2), fun _ ↦ by
    have hy := y.2
    rw [Set.mem_Icc] at hy ⊢
    constructor <;> linarith⟩
  left_inv x := by
    ext i
    fin_cases i
    simp
  right_inv y := by
    ext
    simp

private def box1ToIntervalEquiv {Λ h : ℝ} (hΛ : 0 < Λ) (hh : 0 < h) :
    HomotheticMMSEquiv (BoxMMS 1 (Λ * h / 2)) (SpindleIntervalMMS Λ h) 1 (Λ * h)⁻¹ where
  equiv := box1ToIntervalEquivFun
  hr := one_pos
  hc := inv_pos.mpr (mul_pos hΛ hh)
  dist_map x₁ x₂ := by
    change |(x₁.1 0 + Λ * h / 2) - (x₂.1 0 + Λ * h / 2)| = 1 * dist x₁.1 x₂.1
    rw [one_mul, PiLp.dist_eq_of_L2, Fin.sum_univ_one]
    simp only [Real.dist_eq, sq_abs]
    rw [Real.sqrt_sq_eq_abs]
    congr 1
    ring
  reference_eq := by
    have hLh : 0 < Λ * h := mul_pos hΛ hh
    let φ : Euc 1 → ℝ := fun x ↦ x 0 + Λ * h / 2
    have hφ_mp : MeasurePreserving φ (volume : Measure (Euc 1)) (volume : Measure ℝ) := by
      have h1 : MeasurePreserving (WithLp.ofLp : Euc 1 → Fin 1 → ℝ)
          (volume : Measure (Euc 1)) volume :=
        PiLp.volume_preserving_ofLp (Fin 1)
      have h2 : MeasurePreserving (fun f : Fin 1 → ℝ ↦ f 0) volume (volume : Measure ℝ) :=
        MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
      have h3 : MeasurePreserving (fun r : ℝ ↦ r + Λ * h / 2) volume volume :=
        MeasureTheory.measurePreserving_add_right volume (Λ * h / 2)
      exact h3.comp (h2.comp h1)
    ext s hs
    rw [smul_apply, smul_eq_mul, SpindleIntervalMMS_reference, spindleIntervalMeasure, smul_apply,
      smul_eq_mul, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
    congr 1
    have hφ_cont : Continuous φ :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).add continuous_const
    have he_meas : Measurable (box1ToIntervalEquivFun (Λ := Λ) (h := h)) := by
      refine Continuous.measurable (Continuous.subtype_mk (hφ_cont.comp continuous_subtype_val) _)
    rw [Measure.map_apply he_meas hs, BoxMMS_reference, boxMeasure_apply]
    have himg : (Subtype.val '' (box1ToIntervalEquivFun (Λ := Λ) (h := h) ⁻¹' s)) =
        φ ⁻¹' (Subtype.val '' s) := by
      ext z
      simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
      constructor
      · rintro ⟨x, hx_box, hxs, rfl⟩
        exact ⟨x 0 + Λ * h / 2, by
          have hx := hx_box 0; rw [Set.mem_Icc] at hx ⊢; constructor <;> linarith, hxs, rfl⟩
      · rintro ⟨y, hy_icc, hys, hy_eq⟩
        have hz_box : z ∈ boxSet 1 (Λ * h / 2) := fun i ↦ by
          fin_cases i
          change z 0 ∈ Set.Icc (-(Λ * h / 2)) (Λ * h / 2)
          have hφz : φ z = y := hy_eq.symm
          dsimp [φ] at hφz
          rw [Set.mem_Icc] at hy_icc ⊢
          constructor <;> linarith
        refine ⟨z, hz_box, ?_, rfl⟩
        have h_icc' : z 0 + Λ * h / 2 ∈ Set.Icc 0 (Λ * h) := by
          have hφz : φ z = y := hy_eq.symm
          dsimp [φ] at hφz
          rwa [hφz]
        have hsub : box1ToIntervalEquivFun ⟨z, hz_box⟩ = ⟨y, hy_icc⟩ := by
          ext; exact hy_eq.symm
        rwa [hsub]
    rw [himg]
    have hs_img : MeasurableSet (Subtype.val '' s) :=
      (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr hs
    exact (hφ_mp.measure_preimage hs_img.nullMeasurableSet).symm

theorem spindleInterval_support_eq_univ {Λ h : ℝ} (hΛ : 0 < Λ) (hh : 0 < h) :
    (SpindleIntervalMMS Λ h).support = Set.univ := by
  have hE := box1ToIntervalEquiv hΛ hh
  have hsupp_box := support_boxMMS_eq_univ 1 (by positivity : 0 < Λ * h / 2)
  ext y
  simp only [mem_univ, iff_true, TauCeti.MetricMeasureSpace.support_def]
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨O, hOU, hO_open, hyO⟩ := _root_.mem_nhds_iff.mp hU
  have hpos_box : 0 < (BoxMMS 1 (Λ * h / 2)).reference (hE.equiv ⁻¹' O) := by
    have hO_pre_open : IsOpen (hE.equiv ⁻¹' O) := hO_open.preimage hE.toHomeomorph.continuous
    have hy_pre : hE.equiv.symm y ∈ hE.equiv ⁻¹' O := by simp [hyO]
    have hmem_supp : hE.equiv.symm y ∈ (BoxMMS 1 (Λ * h / 2)).support := by
      rw [hsupp_box]; exact mem_univ _
    exact (TauCeti.MetricMeasureSpace.mem_support_iff _ _).mp hmem_supp _
      (hO_pre_open.mem_nhds hy_pre)
  have heq : (SpindleIntervalMMS Λ h).reference O =
      ENNReal.ofReal (Λ * h)⁻¹ * (BoxMMS 1 (Λ * h / 2)).reference (hE.equiv ⁻¹' O) := by
    rw [hE.reference_eq, smul_apply, smul_eq_mul,
      Measure.map_apply hE.measurable_equiv hO_open.measurableSet]
  have hpos_O : 0 < (SpindleIntervalMMS Λ h).reference O := by
    rw [heq]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr (mul_pos hΛ hh))).ne' hpos_box.ne'
  exact lt_of_lt_of_le hpos_O (measure_mono hOU)

theorem spindleInterval_diam_eq {Λ h : ℝ} (hΛ : 0 < Λ) (hh : 0 < h) :
    Metric.diam (Set.univ : Set (SpindleInterval Λ h)) = Λ * h := by
  have hLh : 0 ≤ Λ * h := (mul_pos hΛ hh).le
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le hLh fun x _ y _ ↦ ?_
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    have hx := x.2
    have hy := y.2
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · let p₀ : SpindleInterval Λ h := ⟨0, ⟨le_rfl, hLh⟩⟩
    let p₁ : SpindleInterval Λ h := ⟨Λ * h, ⟨hLh, le_rfl⟩⟩
    have hdist : dist p₀ p₁ = Λ * h := by
      rw [Subtype.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hLh]
    exact hdist.symm.trans_le
      (Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ (mem_univ p₀) (mem_univ p₁))

theorem spindleInterval_sharpness {Λ h K : ℝ} (hΛ : 1 ≤ Λ) (hh : 0 < h) (hK : 0 < K) :
    RoughLambdaCDsGen (SpindleIntervalMMS Λ h) Λ h K 1 ∧
      RoughLambdaCDGen (SpindleIntervalMMS Λ h) Λ h K 1 ∧
      RoughLambdaCurv (SpindleIntervalMMS Λ h) Λ h K ∧
      RoughLambdaCurvP2 (SpindleIntervalMMS Λ h) Λ h K ∧
      Metric.diam (Set.univ : Set (SpindleInterval Λ h)) = Λ * h := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hbox_CD : (BoxMMS 1 (Λ * h / 2)).CurvatureDimension 0 1 := by
    simpa using boxMMS_curvatureDimension_zero le_rfl (by positivity : 0 < Λ * h / 2)
  have hE := box1ToIntervalEquiv hΛ0 hh
  have hCD : (SpindleIntervalMMS Λ h).CurvatureDimension 0 1 := by
    simpa [one_pow, div_one] using hE.curvatureDimension le_rfl hbox_CD
  have hCDinf : (SpindleIntervalMMS Λ h).CurvatureDimensionInfinity 0 :=
    curvatureDimensionInfinity_of_curvatureDimension (SpindleIntervalMMS Λ h)
      (spindleInterval_support_eq_univ hΛ0 hh) le_rfl hCD
  have hdiam_pt : ∀ x₁ x₂ : SpindleInterval Λ h, dist x₁ x₂ ≤ Λ * h := fun x₁ x₂ ↦ by
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    constructor <;> linarith [x₁.2.1, x₁.2.2, x₂.2.1, x₂.2.2]
  have hres := roughLambda_of_cdZero_of_diam_le (SpindleIntervalMMS Λ h) hΛ hh.le hK
    hdiam_pt hCD hCDinf
  exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2, spindleInterval_diam_eq hΛ0 hh⟩

end Part1OneDimensional

/-! ### 4. Theorem 9 Part (2): Anisotropic Spindle-Sphere for $N \ge 2$ -/

section Part2SpindleSphere

/-- North-pole unit vector $e_0 = (1, 0, \dots, 0) \in \mathbb{R}^{N+1}$. -/
def northPoleVec (N : ℕ) : Euc (N + 1) :=
  WithLp.toLp 2 (fun i : Fin (N + 1) ↦ if i = 0 then (1 : ℝ) else 0)

theorem northPoleVec_apply (N : ℕ) (i : Fin (N + 1)) :
    northPoleVec N i = if i = 0 then (1 : ℝ) else 0 :=
  rfl

theorem inner_northPoleVec_right (N : ℕ) (v : Euc (N + 1)) :
    ⟪northPoleVec N, v⟫ = v 0 := by
  rw [PiLp.inner_apply]
  simp [northPoleVec, RCLike.inner_apply]

theorem inner_right_northPoleVec (N : ℕ) (v : Euc (N + 1)) :
    ⟪v, northPoleVec N⟫ = v 0 := by
  rw [real_inner_comm, inner_northPoleVec_right]

theorem norm_northPoleVec (N : ℕ) : ‖northPoleVec N‖ = 1 := by
  rw [PiLp.norm_eq_of_L2]
  simp [northPoleVec]

/-- Meridional unit tangent vector $e_\vartheta(x)$ on $S^N(0, R) \setminus \{\pm R e_0\}$. -/
def meridionalUnitVec (N : ℕ) (R : ℝ) (x : Euc (N + 1)) : Euc (N + 1) :=
  let u := R⁻¹ • x
  let c := ⟪u, northPoleVec N⟫
  (Real.sqrt (1 - c ^ 2))⁻¹ • (c • u - northPoleVec N)

/-- Warped spindle speed squared $\|v\|_g^2$ from the ambient meridional decomposition. -/
def spindleSpeedSq (N : ℕ) (Λ R : ℝ) (x v : Euc (N + 1)) : ℝ :=
  if |⟪R⁻¹ • x, northPoleVec N⟫| < 1 then
    Λ ^ 2 * ⟪v, meridionalUnitVec N R x⟫ ^ 2 +
      ‖v - ⟪v, meridionalUnitVec N R x⟫ • meridionalUnitVec N R x‖ ^ 2
  else Λ ^ 2 * ‖v‖ ^ 2

/-- Warped spindle speed $\|v\|_g \ge 0$. -/
def spindleSpeed (N : ℕ) (Λ R : ℝ) (x v : Euc (N + 1)) : ℝ :=
  Real.sqrt (spindleSpeedSq N Λ R x v)

private theorem spindleSpeed_neg (N : ℕ) (Λ R : ℝ) (x v : Euc (N + 1)) :
    spindleSpeed N Λ R x (-v) = spindleSpeed N Λ R x v := by
  rw [spindleSpeed, spindleSpeed, spindleSpeedSq, spindleSpeedSq]
  split_ifs
  · congr 1
    simp only [inner_neg_left, neg_sq, neg_smul, sub_neg_eq_add]
    have hneg : -v + ⟪v, meridionalUnitVec N R x⟫ • meridionalUnitVec N R x =
        -(v - ⟪v, meridionalUnitVec N R x⟫ • meridionalUnitVec N R x) := by
      abel
    rw [hneg, norm_neg]
  · simp

private theorem meridionalUnitVec_norm_and_inner (N : ℕ) {R : ℝ} (hR : 0 < R)
    {x v : Euc (N + 1)} (hx : ‖x‖ = R) (hxv : ⟪x, v⟫ = 0)
    (hc : |⟪R⁻¹ • x, northPoleVec N⟫| < 1) :
    ‖meridionalUnitVec N R x‖ = 1 ∧
      ⟪v, meridionalUnitVec N R x⟫ =
        -⟪v, northPoleVec N⟫ / Real.sqrt (1 - ⟪R⁻¹ • x, northPoleVec N⟫ ^ 2) := by
  set u := R⁻¹ • x
  set c := ⟪u, northPoleVec N⟫
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hx, inv_mul_cancel₀ hR.ne']
  have huv : ⟪u, v⟫ = 0 := by
    rw [real_inner_smul_left, hxv, mul_zero]
  have hc2 : 0 < 1 - c ^ 2 := by
    have hlt := abs_lt.mp hc
    nlinarith [hlt.1, hlt.2]
  have hsq : Real.sqrt (1 - c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hc2).ne'
  have hdiff_sq : ‖c • u - northPoleVec N‖ ^ 2 = 1 - c ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, norm_northPoleVec,
      one_pow, real_inner_smul_left]
    change c ^ 2 - 2 * (c * c) + 1 = 1 - c ^ 2
    ring
  have hnorm_m : ‖meridionalUnitVec N R x‖ = 1 := by
    dsimp [meridionalUnitVec]
    change ‖(Real.sqrt (1 - c ^ 2))⁻¹ • (c • u - northPoleVec N)‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
      ← Real.sqrt_sq (norm_nonneg (c • u - northPoleVec N)), hdiff_sq, inv_mul_cancel₀ hsq]
  have hinner_m : ⟪v, meridionalUnitVec N R x⟫ = -⟪v, northPoleVec N⟫ / Real.sqrt (1 - c ^ 2) := by
    dsimp [meridionalUnitVec]
    change ⟪v, (Real.sqrt (1 - c ^ 2))⁻¹ • (c • u - northPoleVec N)⟫ =
      -⟪v, northPoleVec N⟫ / Real.sqrt (1 - c ^ 2)
    rw [real_inner_smul_right, inner_sub_right, inner_smul_right,
      show ⟪v, u⟫ = 0 from by rw [real_inner_comm]; exact huv]
    ring
  exact ⟨hnorm_m, hinner_m⟩

private theorem spindleSpeed_bounds (N : ℕ) {Λ R : ℝ} (hΛ : 1 ≤ Λ) (hR : 0 < R)
    {x v : Euc (N + 1)} (hx : ‖x‖ = R) (hxv : ⟪x, v⟫ = 0) :
    ‖v‖ ≤ spindleSpeed N Λ R x v ∧ spindleSpeed N Λ R x v ≤ Λ * ‖v‖ := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  rw [spindleSpeed, spindleSpeedSq]
  split_ifs with hc
  · obtain ⟨hm, _⟩ := meridionalUnitVec_norm_and_inner N hR hx hxv hc
    set m := meridionalUnitVec N R x
    have horth : ‖v - ⟪v, m⟫ • m‖ ^ 2 = ‖v‖ ^ 2 - ⟪v, m⟫ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, hm, mul_one, Real.norm_eq_abs, sq_abs,
        real_inner_smul_right]
      ring
    have hcs : ⟪v, m⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
      have h1 : |⟪v, m⟫| ≤ ‖v‖ * ‖m‖ := abs_real_inner_le_norm v m
      rw [hm, mul_one] at h1
      calc ⟪v, m⟫ ^ 2 = |⟪v, m⟫| ^ 2 := (sq_abs _).symm
        _ ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hsq_eq : Λ ^ 2 * ⟪v, m⟫ ^ 2 + ‖v - ⟪v, m⟫ • m‖ ^ 2 =
        ‖v‖ ^ 2 + (Λ ^ 2 - 1) * ⟪v, m⟫ ^ 2 := by
      rw [horth]
      ring
    have hlow_sq : ‖v‖ ^ 2 ≤ Λ ^ 2 * ⟪v, m⟫ ^ 2 + ‖v - ⟪v, m⟫ • m‖ ^ 2 := by
      have h1 : 0 ≤ (Λ ^ 2 - 1) * ⟪v, m⟫ ^ 2 :=
        mul_nonneg (by nlinarith) (sq_nonneg _)
      linarith [hsq_eq]
    have hup_sq : Λ ^ 2 * ⟪v, m⟫ ^ 2 + ‖v - ⟪v, m⟫ • m‖ ^ 2 ≤ (Λ * ‖v‖) ^ 2 := by
      have h1 : (Λ ^ 2 - 1) * ⟪v, m⟫ ^ 2 ≤ (Λ ^ 2 - 1) * ‖v‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hcs (by nlinarith)
      nlinarith [hsq_eq]
    constructor
    · rw [← Real.sqrt_sq (norm_nonneg v)]
      exact Real.sqrt_le_sqrt hlow_sq
    · rw [← Real.sqrt_sq (mul_nonneg hΛ0.le (norm_nonneg v))]
      exact Real.sqrt_le_sqrt hup_sq
  · have hnorm_sq : Real.sqrt (Λ ^ 2 * ‖v‖ ^ 2) = Λ * ‖v‖ := by
      rw [← mul_pow, Real.sqrt_sq (mul_nonneg hΛ0.le (norm_nonneg v))]
    rw [hnorm_sq]
    exact ⟨le_mul_of_one_le_left (norm_nonneg v) hΛ, le_rfl⟩

private theorem spindleSpeed_meridian_lb (N : ℕ) {Λ R : ℝ} (hΛ : 1 ≤ Λ) (hR : 0 < R)
    {x v : Euc (N + 1)} (hx : ‖x‖ = R) (hxv : ⟪x, v⟫ = 0)
    (hc : |⟪R⁻¹ • x, northPoleVec N⟫| < 1) :
    Λ * |⟪v, northPoleVec N⟫| / Real.sqrt (1 - ⟪R⁻¹ • x, northPoleVec N⟫ ^ 2) ≤
      spindleSpeed N Λ R x v := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  obtain ⟨_, hm_in⟩ := meridionalUnitVec_norm_and_inner N hR hx hxv hc
  set c := ⟪R⁻¹ • x, northPoleVec N⟫
  have hc2 : 0 < 1 - c ^ 2 := by
    have hlt := abs_lt.mp hc
    nlinarith [hlt.1, hlt.2]
  have hsq_pos : 0 < Real.sqrt (1 - c ^ 2) := Real.sqrt_pos.mpr hc2
  have hnum_nn : 0 ≤ Λ * |⟪v, northPoleVec N⟫| / Real.sqrt (1 - c ^ 2) := by positivity
  rw [spindleSpeed, spindleSpeedSq]
  split_ifs with hcond
  · rw [← Real.sqrt_sq hnum_nn]
    refine Real.sqrt_le_sqrt ?_
    have hm_sq : ⟪v, meridionalUnitVec N R x⟫ ^ 2 =
        (|⟪v, northPoleVec N⟫| / Real.sqrt (1 - c ^ 2)) ^ 2 := by
      rw [hm_in, div_pow, div_pow, neg_sq, sq_abs]
    have hterm : (Λ * |⟪v, northPoleVec N⟫| / Real.sqrt (1 - c ^ 2)) ^ 2 =
        Λ ^ 2 * ⟪v, meridionalUnitVec N R x⟫ ^ 2 := by
      rw [hm_sq]
      ring
    linarith [sq_nonneg ‖v - ⟪v, meridionalUnitVec N R x⟫ • meridionalUnitVec N R x‖]
  · exact absurd hc hcond

private theorem spindleSpeed_equator_eq (N : ℕ) {Λ R : ℝ} (hR : 0 < R)
    {x v : Euc (N + 1)} (hx : ‖x‖ = R) (hxv : ⟪x, v⟫ = 0)
    (hx0 : ⟪x, northPoleVec N⟫ = 0) (hv0 : ⟪v, northPoleVec N⟫ = 0) :
    spindleSpeed N Λ R x v = ‖v‖ := by
  have hc0 : ⟪R⁻¹ • x, northPoleVec N⟫ = 0 := by
    rw [real_inner_smul_left, hx0, mul_zero]
  have hc : |⟪R⁻¹ • x, northPoleVec N⟫| < 1 := by
    rw [hc0, abs_zero]
    exact zero_lt_one
  obtain ⟨hm, hm_in⟩ := meridionalUnitVec_norm_and_inner N hR hx hxv hc
  have hvm : ⟪v, meridionalUnitVec N R x⟫ = 0 := by
    rw [hm_in, hv0, neg_zero, zero_div]
  rw [spindleSpeed, spindleSpeedSq]
  simp only [hc, ↓reduceIte]
  rw [hvm, zero_smul, sub_zero]
  simp [Real.sqrt_sq (norm_nonneg v)]

/-- Smooth $C^1$ curve on $S^N(0, R)$ parameterized over $\mathbb{R}$
(restricted to $[0, 1]$). -/
structure SphereC1Arc (N : ℕ) (R : ℝ) where
  γ : ℝ → Euc (N + 1)
  γ' : ℝ → Euc (N + 1)
  hasDeriv : ∀ s, HasDerivAt γ (γ' s) s
  contDeriv : Continuous γ'
  onSphere : ∀ s, ‖γ s‖ = R

namespace SphereC1Arc

variable {N : ℕ} {R : ℝ}

/-- Time-reversal of a $C^1$ spherical arc. -/
def reverse (arc : SphereC1Arc N R) : SphereC1Arc N R where
  γ s := arc.γ (1 - s)
  γ' s := -(arc.γ' (1 - s))
  hasDeriv s := by
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) s := (hasDerivAt_id s).const_sub 1
    have hcomp := (arc.hasDeriv (1 - s)).scomp s hsub
    rw [neg_one_smul] at hcomp
    exact hcomp
  contDeriv := (arc.contDeriv.comp (continuous_const.sub continuous_id)).neg
  onSphere s := arc.onSphere (1 - s)

/-- Warped length $\int_0^1 \|\gamma'(s)\|_g\,ds$ of a $C^1$ spherical arc. -/
def arcLength (arc : SphereC1Arc N R) (Λ : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, spindleSpeed N Λ R (arc.γ s) (arc.γ' s)

theorem continuous_γ (arc : SphereC1Arc N R) : Continuous arc.γ :=
  continuous_iff_continuousAt.mpr fun s ↦ (arc.hasDeriv s).continuousAt

theorem inner_γ_γ'_eq_zero (arc : SphereC1Arc N R) (s : ℝ) :
    ⟪arc.γ s, arc.γ' s⟫ = 0 := by
  have heq : (fun t ↦ ‖arc.γ t‖ ^ 2) = fun _ ↦ R ^ 2 := by
    ext t; rw [arc.onSphere t]
  have hd1 : HasDerivAt (fun t ↦ ‖arc.γ t‖ ^ 2) (2 * ⟪arc.γ s, arc.γ' s⟫) s :=
    (arc.hasDeriv s).norm_sq
  have hd2 : HasDerivAt (fun t ↦ ‖arc.γ t‖ ^ 2) 0 s := by
    rw [heq]; exact hasDerivAt_const s (R ^ 2)
  linarith [hd1.unique hd2]

theorem intervalIntegrable_spindleSpeed (arc : SphereC1Arc N R) {Λ : ℝ}
    (hΛ : 1 ≤ Λ) (hR : 0 < R) :
    IntervalIntegrable (fun s ↦ spindleSpeed N Λ R (arc.γ s) (arc.γ' s)) volume 0 1 := by
  have hm_c : Measurable fun s ↦ ⟪R⁻¹ • arc.γ s, northPoleVec N⟫ := by
    have h0 : (fun s ↦ ⟪R⁻¹ • arc.γ s, northPoleVec N⟫) =
        fun s ↦ R⁻¹ * (arc.γ s 0) := by
      ext s; rw [real_inner_smul_left, inner_right_northPoleVec]
    rw [h0]
    exact measurable_const.mul ((PiLp.continuous_apply 2 _ 0).comp arc.continuous_γ).measurable
  have hm_sp : Measurable fun s ↦ spindleSpeed N Λ R (arc.γ s) (arc.γ' s) := by
    have hset : MeasurableSet {s : ℝ | |⟪R⁻¹ • arc.γ s, northPoleVec N⟫| < 1} :=
      measurableSet_lt (continuous_abs.measurable.comp hm_c) measurable_const
    have hcont_c : Continuous fun s ↦ ⟪R⁻¹ • arc.γ s, northPoleVec N⟫ := by
      have h0 : (fun s ↦ ⟪R⁻¹ • arc.γ s, northPoleVec N⟫) =
          fun s ↦ R⁻¹ * (arc.γ s 0) := by
        ext s; rw [real_inner_smul_left, inner_right_northPoleVec]
      rw [h0]
      exact continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp arc.continuous_γ)
    have hm_den : Measurable fun s ↦ (Real.sqrt (1 - ⟪R⁻¹ • arc.γ s, northPoleVec N⟫ ^ 2))⁻¹ :=
      (Real.continuous_sqrt.measurable.comp (measurable_const.sub (hm_c.pow_const 2))).inv
    have hin : Measurable fun s ↦ ⟪arc.γ' s, meridionalUnitVec N R (arc.γ s)⟫ := by
      have h_eq : (fun s ↦ ⟪arc.γ' s, meridionalUnitVec N R (arc.γ s)⟫) =
          fun s ↦ (Real.sqrt (1 - ⟪R⁻¹ • arc.γ s, northPoleVec N⟫ ^ 2))⁻¹ *
            ∑ i : Fin (N + 1), (arc.γ' s i) *
              (⟪R⁻¹ • arc.γ s, northPoleVec N⟫ * (R⁻¹ * arc.γ s i) - northPoleVec N i) := by
        ext s
        dsimp [meridionalUnitVec]
        rw [real_inner_smul_right, PiLp.inner_apply]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [mul_comm]
      rw [h_eq]
      refine hm_den.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
      have hcoord : Continuous fun s ↦
          ⟪R⁻¹ • arc.γ s, northPoleVec N⟫ * (R⁻¹ * arc.γ s i) - northPoleVec N i :=
        (hcont_c.mul (continuous_const.mul
          ((PiLp.continuous_apply 2 _ i).comp arc.continuous_γ))).sub continuous_const
      exact (((PiLp.continuous_apply 2 _ i).comp arc.contDeriv).mul hcoord).measurable
    have hm_m_coord (i : Fin (N + 1)) : Measurable fun s ↦ meridionalUnitVec N R (arc.γ s) i := by
      change Measurable fun s ↦ (Real.sqrt (1 - ⟪R⁻¹ • arc.γ s, northPoleVec N⟫ ^ 2))⁻¹ *
        (⟪R⁻¹ • arc.γ s, northPoleVec N⟫ * (R⁻¹ * arc.γ s i) - northPoleVec N i)
      exact hm_den.mul ((hcont_c.mul (continuous_const.mul
        ((PiLp.continuous_apply 2 _ i).comp arc.continuous_γ))).sub continuous_const).measurable
    have hm_norm_proj : Measurable fun s ↦
        ‖arc.γ' s - ⟪arc.γ' s, meridionalUnitVec N R (arc.γ s)⟫ •
          meridionalUnitVec N R (arc.γ s)‖ ^ 2 := by
      have h_eq : (fun s ↦ ‖arc.γ' s - ⟪arc.γ' s, meridionalUnitVec N R (arc.γ s)⟫ •
            meridionalUnitVec N R (arc.γ s)‖ ^ 2) =
          fun s ↦ ∑ i : Fin (N + 1), (arc.γ' s i -
            ⟪arc.γ' s, meridionalUnitVec N R (arc.γ s)⟫ *
              meridionalUnitVec N R (arc.γ s) i) ^ 2 := by
        ext s
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Real.norm_eq_abs, sq_abs]
      rw [h_eq]
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      exact ((((PiLp.continuous_apply 2 _ i).comp arc.contDeriv).measurable.sub
        (hin.mul (hm_m_coord i))).pow_const 2)
    have h1 : Measurable fun s ↦ Λ ^ 2 * ⟪arc.γ' s, meridionalUnitVec N R (arc.γ s)⟫ ^ 2 +
        ‖arc.γ' s - ⟪arc.γ' s, meridionalUnitVec N R (arc.γ s)⟫ •
          meridionalUnitVec N R (arc.γ s)‖ ^ 2 :=
      (measurable_const.mul (hin.pow_const 2)).add hm_norm_proj
    have h2 : Measurable fun s ↦ Λ ^ 2 * ‖arc.γ' s‖ ^ 2 :=
      measurable_const.mul (arc.contDeriv.norm.pow 2).measurable
    exact Real.continuous_sqrt.measurable.comp (Measurable.ite hset h1 h2)
  have hcont : IntervalIntegrable (fun s ↦ Λ * ‖arc.γ' s‖) volume 0 1 :=
    (continuous_const.mul arc.contDeriv.norm).intervalIntegrable 0 1
  refine hcont.mono_fun' hm_sp.aestronglyMeasurable ?_
  filter_upwards with s
  have hbd := spindleSpeed_bounds N hΛ hR (arc.onSphere s) (arc.inner_γ_γ'_eq_zero s)
  have hsp_nn : 0 ≤ spindleSpeed N Λ R (arc.γ s) (arc.γ' s) := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg hsp_nn]
  exact hbd.2

theorem arcLength_nonneg (arc : SphereC1Arc N R) (Λ : ℝ) : 0 ≤ arc.arcLength Λ :=
  intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ Real.sqrt_nonneg _

theorem arcLength_reverse (arc : SphereC1Arc N R) (Λ : ℝ) :
    arc.reverse.arcLength Λ = arc.arcLength Λ := by
  dsimp [arcLength, reverse]
  have hcongr : (fun s ↦ spindleSpeed N Λ R (arc.γ (1 - s)) (-(arc.γ' (1 - s)))) =
      fun s ↦ spindleSpeed N Λ R (arc.γ (1 - s)) (arc.γ' (1 - s)) := by
    ext s; exact spindleSpeed_neg N Λ R _ _
  rw [hcongr]
  simpa only [sub_zero, sub_self] using intervalIntegral.integral_comp_sub_left
    (fun s ↦ spindleSpeed N Λ R (arc.γ s) (arc.γ' s)) (1 : ℝ) (a := 0) (b := 1)

theorem arccos_inner_sub_le_of_le (arc : SphereC1Arc N R) (hR : 0 < R)
    (e_ref : Euc (N + 1)) (he : ‖e_ref‖ = 1)
    (F : ℝ → ℝ) (hF_int : IntervalIntegrable F volume 0 1)
    (hF_nn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ F s)
    (hF_bd : ∀ s ∈ Ioo (0 : ℝ) 1, |⟪R⁻¹ • arc.γ s, e_ref⟫| < 1 →
      |⟪R⁻¹ • arc.γ' s, e_ref⟫| / Real.sqrt (1 - ⟪R⁻¹ • arc.γ s, e_ref⟫ ^ 2) ≤ F s)
    (hle : ⟪R⁻¹ • arc.γ 1, e_ref⟫ ≤ ⟪R⁻¹ • arc.γ 0, e_ref⟫) :
    Real.arccos ⟪R⁻¹ • arc.γ 1, e_ref⟫ - Real.arccos ⟪R⁻¹ • arc.γ 0, e_ref⟫ ≤
      ∫ s in (0 : ℝ)..1, F s := by
  let φ : ℝ → ℝ := fun s ↦ ⟪R⁻¹ • arc.γ s, e_ref⟫
  have hφ_cont : Continuous φ :=
    (arc.continuous_γ.const_smul R⁻¹).inner continuous_const
  have hφ_deriv (s : ℝ) : HasDerivAt φ (R⁻¹ * ⟪arc.γ' s, e_ref⟫) s := by
    have h1 : HasDerivAt (fun t ↦ R⁻¹ • arc.γ t) (R⁻¹ • arc.γ' s) s :=
      (arc.hasDeriv s).const_smul R⁻¹
    simpa [φ, real_inner_smul_left] using HasDerivAt.inner ℝ h1 (hasDerivAt_const s e_ref)
  have hφ_bd (s : ℝ) : |φ s| ≤ 1 := by
    have hu : ‖R⁻¹ • arc.γ s‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), arc.onSphere s,
        inv_mul_cancel₀ hR.ne']
    simpa [φ, hu, he, mul_one] using abs_real_inner_le_norm (R⁻¹ • arc.γ s) e_ref
  rcases hle.eq_or_lt with heq | hlt
  · change Real.arccos (φ 1) - Real.arccos (φ 0) ≤ ∫ s in (0 : ℝ)..1, F s
    have heq' : φ 1 = φ 0 := heq
    rw [heq', sub_self]
    exact intervalIntegral.integral_nonneg zero_le_one hF_nn
  · change Real.arccos (φ 1) - Real.arccos (φ 0) ≤ ∫ s in (0 : ℝ)..1, F s
    set valI := ∫ s in (0 : ℝ)..1, F s
    have hba : ∀ b a : ℝ, φ 1 < b → b < a → a < φ 0 →
        Real.arccos b - Real.arccos a ≤ valI := by
      intro b a h1b hba_lt ha0
      let S₀ : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | a ≤ φ s}
      have hS₀_closed : IsClosed S₀ :=
        isClosed_Icc.inter (isClosed_le continuous_const hφ_cont)
      have hS₀_ne : S₀.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, ha0.le⟩
      have hS₀_bdd : BddAbove S₀ := ⟨1, fun _ hs ↦ hs.1.2⟩
      set s₀ := sSup S₀
      have hs₀_mem : s₀ ∈ S₀ := hS₀_closed.csSup_mem hS₀_ne hS₀_bdd
      have hs₀_lt1 : s₀ < 1 := by
        refine lt_of_le_of_ne hs₀_mem.1.2 ?_
        intro h1
        have : a ≤ φ 1 := by simpa [h1] using hs₀_mem.2
        linarith
      have hφs₀_eq : φ s₀ = a := by
        refine le_antisymm ?_ hs₀_mem.2
        by_contra! hgt
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hφ_cont.continuousAt (x := s₀))
          (φ s₀ - a) (sub_pos.mpr hgt)
        set t := min ((s₀ + 1) / 2) (s₀ + δ / 2)
        have ht_gt : s₀ < t := lt_min (by linarith) (by linarith)
        have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by linarith)
        have ht_dist : dist t s₀ < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht_gt)]
          exact (sub_le_sub_right (min_le_right _ _) s₀).trans_lt (by linarith)
        have ht_val : a ≤ φ t := by
          have := hδ ht_dist
          rw [Real.dist_eq, abs_lt] at this
          linarith
        have ht_mem : t ∈ S₀ := ⟨⟨hs₀_mem.1.1.trans ht_gt.le, ht_le1⟩, ht_val⟩
        exact not_le_of_gt ht_gt (le_csSup hS₀_bdd ht_mem)
      have hs₀_gt0 : 0 < s₀ := by
        refine lt_of_le_of_ne hs₀_mem.1.1 ?_
        intro h0
        have h0_val : φ 0 = a := by rw [h0, hφs₀_eq]
        linarith
      have h_above_s₀ : ∀ s ∈ Ioc s₀ 1, φ s < a := by
        intro s hs
        by_contra! hge
        have hmem : s ∈ S₀ := ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2⟩, hge⟩
        exact not_le_of_gt hs.1 (le_csSup hS₀_bdd hmem)
      let S₁ : Set ℝ := {s ∈ Icc s₀ 1 | φ s ≤ b}
      have hS₁_closed : IsClosed S₁ :=
        isClosed_Icc.inter (isClosed_le hφ_cont continuous_const)
      have hS₁_ne : S₁.Nonempty := ⟨1, ⟨hs₀_lt1.le, le_rfl⟩, h1b.le⟩
      have hS₁_bdd : BddBelow S₁ := ⟨s₀, fun _ hs ↦ hs.1.1⟩
      set s₁ := sInf S₁
      have hs₁_mem : s₁ ∈ S₁ := hS₁_closed.csInf_mem hS₁_ne hS₁_bdd
      have hs₀_lt_s₁ : s₀ < s₁ := by
        refine lt_of_le_of_ne hs₁_mem.1.1 ?_
        intro h0
        have hmem : s₀ ∈ S₁ := by rwa [h0]
        have hleb : φ s₀ ≤ b := hmem.2
        linarith [hφs₀_eq]
      have hφs₁_eq : φ s₁ = b := by
        refine le_antisymm hs₁_mem.2 ?_
        by_contra! hlt_b
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hφ_cont.continuousAt (x := s₁))
          (b - φ s₁) (sub_pos.mpr hlt_b)
        set t := max ((s₀ + s₁) / 2) (s₁ - δ / 2)
        have ht_lt : t < s₁ := max_lt (by linarith) (by linarith)
        have ht_ge : s₀ ≤ t :=
          le_trans (by linarith) (le_max_left ((s₀ + s₁) / 2) (s₁ - δ / 2))
        have ht_dist : dist t s₁ < δ := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr ht_lt)]
          have hmax : s₁ - δ / 2 ≤ t := le_max_right ((s₀ + s₁) / 2) (s₁ - δ / 2)
          linarith
        have ht_val : φ t ≤ b := by
          have := hδ ht_dist
          rw [Real.dist_eq, abs_lt] at this
          linarith
        have ht_mem : t ∈ S₁ := ⟨⟨ht_ge, ht_lt.le.trans hs₁_mem.1.2⟩, ht_val⟩
        exact not_le_of_gt ht_lt (csInf_le hS₁_bdd ht_mem)
      have hs₁_lt1 : s₁ < 1 := by
        refine lt_of_le_of_ne hs₁_mem.1.2 ?_
        intro h1
        have h1_val : φ 1 = b := by rw [← h1, hφs₁_eq]
        linarith [h1b]
      have hφ_in : ∀ s ∈ Icc s₀ s₁, b ≤ φ s ∧ φ s ≤ a := by
        intro s hs
        have ha' : φ s ≤ a := by
          rcases hs.1.eq_or_lt with rfl | hgt
          · exact hφs₀_eq.le
          · exact (h_above_s₀ s ⟨hgt, le_trans hs.2 hs₁_mem.1.2⟩).le
        have hb' : b ≤ φ s := by
          rcases hs.2.eq_or_lt with rfl | hlt_s
          · exact hφs₁_eq.ge
          · by_contra! hlt_b
            have hmem : s ∈ S₁ := ⟨⟨hs.1, le_trans hs.2 hs₁_mem.1.2⟩, hlt_b.le⟩
            exact not_le_of_gt hlt_s (csInf_le hS₁_bdd hmem)
        exact ⟨hb', ha'⟩
      have hφ_abs_lt : ∀ s ∈ Icc s₀ s₁, |φ s| < 1 := by
        intro s hs
        obtain ⟨hb', ha'⟩ := hφ_in s hs
        have hlow : -1 < φ s := by
          have := (abs_le.mp (hφ_bd 1)).1
          linarith
        have hup : φ s < 1 := by
          have := (abs_le.mp (hφ_bd 0)).2
          linarith
        exact abs_lt.mpr ⟨hlow, hup⟩
      let g : ℝ → ℝ := fun s ↦ -(1 / Real.sqrt (1 - φ s ^ 2)) * (R⁻¹ * ⟪arc.γ' s, e_ref⟫)
      have hg_deriv : ∀ s ∈ uIcc s₀ s₁, HasDerivAt (fun t ↦ Real.arccos (φ t)) (g s) s := by
        intro s hs
        rw [uIcc_of_le hs₀_lt_s₁.le] at hs
        have hlt1 := abs_lt.mp (hφ_abs_lt s hs)
        exact (Real.hasDerivAt_arccos hlt1.1.ne' hlt1.2.ne).comp s (hφ_deriv s)
      have hg_cont : ContinuousOn g (Icc s₀ s₁) := by
        have hsq_ne : ∀ s ∈ Icc s₀ s₁, Real.sqrt (1 - φ s ^ 2) ≠ 0 := fun s hs ↦ by
          have hlt := abs_lt.mp (hφ_abs_lt s hs)
          have h1m : 0 < 1 - φ s ^ 2 := by nlinarith [hlt.1, hlt.2]
          exact (Real.sqrt_pos.mpr h1m).ne'
        have hden : ContinuousOn (fun s ↦ 1 / Real.sqrt (1 - φ s ^ 2)) (Icc s₀ s₁) :=
          continuousOn_const.div
            ((Real.continuous_sqrt.comp (continuous_const.sub (hφ_cont.pow 2))).continuousOn)
            hsq_ne
        have hnum : ContinuousOn (fun s ↦ R⁻¹ * ⟪arc.γ' s, e_ref⟫) (Icc s₀ s₁) :=
          (continuous_const.mul (arc.contDeriv.inner continuous_const)).continuousOn
        exact (hden.neg).mul hnum
      have hftc : Real.arccos b - Real.arccos a = ∫ s in s₀..s₁, g s := by
        rw [← hφs₁_eq, ← hφs₀_eq]
        exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv
          (hg_cont.intervalIntegrable_of_Icc hs₀_lt_s₁.le)).symm
      have hg_le_F : ∀ s ∈ Icc s₀ s₁, g s ≤ F s := by
        intro s hs
        have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs₀_gt0.trans_le hs.1, hs.2.trans_lt hs₁_lt1⟩
        have h1 := hF_bd s hs01 (hφ_abs_lt s hs)
        have hden : 0 ≤ Real.sqrt (1 - φ s ^ 2) := Real.sqrt_nonneg _
        have hg_abs : g s ≤ |⟪R⁻¹ • arc.γ' s, e_ref⟫| / Real.sqrt (1 - φ s ^ 2) := by
          calc g s ≤ |g s| := le_abs_self _
            _ = (1 / Real.sqrt (1 - φ s ^ 2)) * (R⁻¹ * |⟪arc.γ' s, e_ref⟫|) := by
                dsimp [g, φ]
                rw [abs_mul, abs_neg, abs_one_div, abs_of_nonneg hden,
                  abs_mul, abs_of_nonneg (inv_nonneg.mpr hR.le)]
            _ = |⟪R⁻¹ • arc.γ' s, e_ref⟫| / Real.sqrt (1 - φ s ^ 2) := by
                rw [real_inner_smul_left, abs_mul, abs_of_nonneg (inv_nonneg.mpr hR.le)]
                ring
        exact hg_abs.trans h1
      have hF_sub_int : IntervalIntegrable F volume s₀ s₁ :=
        hF_int.mono_set (uIcc_subset_uIcc (by simp [hs₀_gt0.le, hs₀_lt1.le])
          (by simp [hs₀_gt0.le.trans hs₀_lt_s₁.le, hs₁_lt1.le]))
      have hint1 : ∫ s in s₀..s₁, g s ≤ ∫ s in s₀..s₁, F s :=
        intervalIntegral.integral_mono_on hs₀_lt_s₁.le
          (hg_cont.intervalIntegrable_of_Icc hs₀_lt_s₁.le) hF_sub_int hg_le_F
      have hint2 : ∫ s in s₀..s₁, F s ≤ ∫ s in (0 : ℝ)..1, F s := by
        have hi01 : ∫ s in (0 : ℝ)..s₀, F s ≥ 0 :=
          intervalIntegral.integral_nonneg hs₀_gt0.le fun s hs ↦
            hF_nn s ⟨hs.1, hs.2.trans hs₀_lt1.le⟩
        have hi12 : ∫ s in s₁..1, F s ≥ 0 :=
          intervalIntegral.integral_nonneg hs₁_lt1.le fun s hs ↦
            hF_nn s ⟨(hs₀_gt0.le.trans hs₀_lt_s₁.le).trans hs.1, hs.2⟩
        have hF_0s₀ : IntervalIntegrable F volume 0 s₀ :=
          hF_int.mono_set (uIcc_subset_uIcc (by simp)
            (by simp [hs₀_gt0.le, hs₀_lt1.le]))
        have hF_s₁1 : IntervalIntegrable F volume s₁ 1 :=
          hF_int.mono_set (uIcc_subset_uIcc
            (by simp [hs₀_gt0.le.trans hs₀_lt_s₁.le, hs₁_lt1.le]) (by simp))
        have hsum1 : (∫ s in (0 : ℝ)..s₀, F s) + (∫ s in s₀..s₁, F s) =
            ∫ s in (0 : ℝ)..s₁, F s :=
          intervalIntegral.integral_add_adjacent_intervals hF_0s₀ hF_sub_int
        have hsum2 : (∫ s in (0 : ℝ)..s₁, F s) + (∫ s in s₁..1, F s) =
            ∫ s in (0 : ℝ)..1, F s :=
          intervalIntegral.integral_add_adjacent_intervals (hF_0s₀.trans hF_sub_int) hF_s₁1
        linarith
      linarith
    by_contra! hgt
    set η := (Real.arccos (φ 1) - Real.arccos (φ 0) - valI) / 3
    have hη : 0 < η := by dsimp [η]; linarith
    obtain ⟨δ₁, hδ₁, hcont₁⟩ := Metric.continuousAt_iff.mp
      (Real.continuous_arccos.continuousAt (x := φ 1)) η hη
    obtain ⟨δ₂, hδ₂, hcont₂⟩ := Metric.continuousAt_iff.mp
      (Real.continuous_arccos.continuousAt (x := φ 0)) η hη
    set d := min ((φ 0 - φ 1) / 3) (min (δ₁ / 2) (δ₂ / 2))
    have hd : 0 < d := lt_min (by linarith) (lt_min (by positivity) (by positivity))
    set b := φ 1 + d
    set a := φ 0 - d
    have h1b : φ 1 < b := by linarith
    have ha0 : a < φ 0 := by linarith
    have hba_lt : b < a := by
      have hd3 : d ≤ (φ 0 - φ 1) / 3 := min_le_left _ _
      linarith
    have hb_dist : dist b (φ 1) < δ₁ := by
      rw [Real.dist_eq, show b - φ 1 = d by ring, abs_of_pos hd]
      exact (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
    have ha_dist : dist a (φ 0) < δ₂ := by
      rw [Real.dist_eq, show a - φ 0 = -d by ring, abs_neg, abs_of_pos hd]
      exact (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
    have hb_err := abs_lt.mp (by simpa [Real.dist_eq] using hcont₁ hb_dist)
    have ha_err := abs_lt.mp (by simpa [Real.dist_eq] using hcont₂ ha_dist)
    have hle_ba := hba b a h1b hba_lt ha0
    have hη_eq : 3 * η = Real.arccos (φ 1) - Real.arccos (φ 0) - valI := by
      dsimp [η]; ring
    linarith [hb_err.1, ha_err.2, hη_eq]

theorem arccos_inner_sub_abs_le (arc : SphereC1Arc N R) (hR : 0 < R)
    (e_ref : Euc (N + 1)) (he : ‖e_ref‖ = 1)
    (F : ℝ → ℝ) (hF_int : IntervalIntegrable F volume 0 1)
    (hF_nn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ F s)
    (hF_bd : ∀ s ∈ Ioo (0 : ℝ) 1, |⟪R⁻¹ • arc.γ s, e_ref⟫| < 1 →
      |⟪R⁻¹ • arc.γ' s, e_ref⟫| / Real.sqrt (1 - ⟪R⁻¹ • arc.γ s, e_ref⟫ ^ 2) ≤ F s)
    (hF_rev_bd : ∀ s ∈ Ioo (0 : ℝ) 1, |⟪R⁻¹ • arc.reverse.γ s, e_ref⟫| < 1 →
      |⟪R⁻¹ • arc.reverse.γ' s, e_ref⟫| /
        Real.sqrt (1 - ⟪R⁻¹ • arc.reverse.γ s, e_ref⟫ ^ 2) ≤ F s) :
    |Real.arccos ⟪R⁻¹ • arc.γ 1, e_ref⟫ - Real.arccos ⟪R⁻¹ • arc.γ 0, e_ref⟫| ≤
      ∫ s in (0 : ℝ)..1, F s := by
  rw [abs_le]
  constructor
  · have hle : Real.arccos ⟪R⁻¹ • arc.γ 0, e_ref⟫ - Real.arccos ⟪R⁻¹ • arc.γ 1, e_ref⟫ ≤
        ∫ s in (0 : ℝ)..1, F s := by
      rcases le_or_gt ⟪R⁻¹ • arc.γ 0, e_ref⟫ ⟪R⁻¹ • arc.γ 1, e_ref⟫ with h01 | h10
      · have hrev0 : arc.reverse.γ 0 = arc.γ 1 := by dsimp [SphereC1Arc.reverse]; simp
        have hrev1 : arc.reverse.γ 1 = arc.γ 0 := by dsimp [SphereC1Arc.reverse]; simp
        have h := arc.reverse.arccos_inner_sub_le_of_le hR e_ref he F hF_int hF_nn hF_rev_bd
          (by simpa [hrev0, hrev1] using h01)
        simpa [hrev0, hrev1] using h
      · have hmono : Real.arccos ⟪R⁻¹ • arc.γ 0, e_ref⟫ ≤
            Real.arccos ⟪R⁻¹ • arc.γ 1, e_ref⟫ :=
          Real.arccos_le_arccos h10.le
        have hI : 0 ≤ ∫ s in (0 : ℝ)..1, F s :=
          intervalIntegral.integral_nonneg zero_le_one hF_nn
        linarith
    linarith
  · rcases le_or_gt ⟪R⁻¹ • arc.γ 1, e_ref⟫ ⟪R⁻¹ • arc.γ 0, e_ref⟫ with h10 | h01
    · exact arc.arccos_inner_sub_le_of_le hR e_ref he F hF_int hF_nn hF_bd h10
    · have hmono : Real.arccos ⟪R⁻¹ • arc.γ 1, e_ref⟫ ≤ Real.arccos ⟪R⁻¹ • arc.γ 0, e_ref⟫ :=
        Real.arccos_le_arccos h01.le
      have hI : 0 ≤ ∫ s in (0 : ℝ)..1, F s :=
        intervalIntegral.integral_nonneg zero_le_one hF_nn
      linarith

theorem dist_endpoints_le_arcLength (arc : SphereC1Arc N R) {Λ : ℝ} (hΛ : 1 ≤ Λ) (hR : 0 < R)
    (a b : RoundSphere N 0 R) (h0 : arc.γ 0 = a.val) (h1 : arc.γ 1 = b.val) :
    dist a b ≤ arc.arcLength Λ := by
  set e_ref := R⁻¹ • a.val
  have ha_norm : ‖a.val‖ = R := by
    simpa only [sub_zero] using a.norm_val_sub_center
  have he : ‖e_ref‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ha_norm, inv_mul_cancel₀ hR.ne']
  set F : ℝ → ℝ := fun s ↦ R⁻¹ * spindleSpeed N Λ R (arc.γ s) (arc.γ' s)
  have hF_int : IntervalIntegrable F volume 0 1 :=
    (arc.intervalIntegrable_spindleSpeed hΛ hR).const_mul R⁻¹
  have hF_nn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ F s := fun s _ ↦
    mul_nonneg (inv_nonneg.mpr hR.le) (Real.sqrt_nonneg _)
  have hbd_pt : ∀ (s : ℝ), |⟪R⁻¹ • arc.γ s, e_ref⟫| < 1 →
      |⟪R⁻¹ • arc.γ' s, e_ref⟫| / Real.sqrt (1 - ⟪R⁻¹ • arc.γ s, e_ref⟫ ^ 2) ≤ F s := by
    intro s hc
    set u := R⁻¹ • arc.γ s
    set c := ⟪u, e_ref⟫
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), arc.onSphere s,
        inv_mul_cancel₀ hR.ne']
    have huv : ⟪u, arc.γ' s⟫ = 0 := by
      rw [real_inner_smul_left, arc.inner_γ_γ'_eq_zero s, mul_zero]
    have hdiff_sq : ‖e_ref - c • u‖ ^ 2 = 1 - c ^ 2 := by
      rw [norm_sub_sq_real, he, one_pow, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs,
        real_inner_smul_right, show ⟪e_ref, u⟫ = c from real_inner_comm _ _]
      ring
    have hc2 : 0 < 1 - c ^ 2 := by
      have := abs_lt.mp hc
      nlinarith [this.1, this.2]
    have hdiff_norm : ‖e_ref - c • u‖ = Real.sqrt (1 - c ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg (e_ref - c • u)), hdiff_sq]
    have hcs : |⟪R⁻¹ • arc.γ' s, e_ref⟫| ≤
        Real.sqrt (1 - c ^ 2) * (R⁻¹ * ‖arc.γ' s‖) := by
      have hu_orth : ⟪R⁻¹ • arc.γ' s, c • u⟫ = 0 := by
        have harc_u : ⟪arc.γ' s, u⟫ = 0 := by rw [real_inner_comm]; exact huv
        rw [real_inner_smul_left, real_inner_smul_right, harc_u]
        ring
      have heq_in : ⟪R⁻¹ • arc.γ' s, e_ref⟫ = ⟪R⁻¹ • arc.γ' s, e_ref - c • u⟫ := by
        rw [inner_sub_right, hu_orth, sub_zero]
      rw [heq_in, ← hdiff_norm, real_inner_comm]
      calc |⟪e_ref - c • u, R⁻¹ • arc.γ' s⟫|
          ≤ ‖e_ref - c • u‖ * ‖R⁻¹ • arc.γ' s‖ := abs_real_inner_le_norm _ _
        _ = ‖e_ref - c • u‖ * (R⁻¹ * ‖arc.γ' s‖) := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hc2)]
    have hsp := (spindleSpeed_bounds N hΛ hR (arc.onSphere s) (arc.inner_γ_γ'_eq_zero s)).1
    calc |⟪R⁻¹ • arc.γ' s, e_ref⟫|
        ≤ Real.sqrt (1 - c ^ 2) * (R⁻¹ * ‖arc.γ' s‖) := hcs
      _ ≤ Real.sqrt (1 - c ^ 2) * (R⁻¹ * spindleSpeed N Λ R (arc.γ s) (arc.γ' s)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsp (inv_nonneg.mpr hR.le))
            (Real.sqrt_nonneg _)
      _ = F s * Real.sqrt (1 - c ^ 2) := by dsimp [F]; ring
  have hle := arc.arccos_inner_sub_le_of_le hR e_ref he F hF_int hF_nn
    (fun s _ hc ↦ hbd_pt s hc) (by
      rw [h0, h1]
      change ⟪R⁻¹ • b.val, e_ref⟫ ≤ ⟪e_ref, e_ref⟫
      rw [real_inner_self_eq_norm_sq, he, one_pow]
      have hb_norm : ‖b.val‖ = R := by
        simpa only [sub_zero] using b.norm_val_sub_center
      have hb1 : ‖R⁻¹ • b.val‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hb_norm, inv_mul_cancel₀ hR.ne']
      simpa [hb1, he, mul_one] using real_inner_le_norm (R⁻¹ • b.val) e_ref)
  have h0_val : ⟪R⁻¹ • arc.γ 0, e_ref⟫ = 1 := by
    rw [h0]
    change ⟪e_ref, e_ref⟫ = 1
    rw [real_inner_self_eq_norm_sq, he, one_pow]
  rw [h0_val, Real.arccos_one, sub_zero, h1] at hle
  have hdist_eq : dist a b = R * Real.arccos ⟪R⁻¹ • b.val, e_ref⟫ := by
    rw [RoundSphere.dist_eq_mul_arccos hR a b, sub_zero, sub_zero, real_inner_comm]
  have hmul := mul_le_mul_of_nonneg_left hle hR.le
  rw [← hdist_eq] at hmul
  have hF_eq : R * ∫ s in (0 : ℝ)..1, F s = arc.arcLength Λ := by
    dsimp [F, arcLength]
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
  exact hmul.trans_eq hF_eq

theorem meridian_lb_le_arcLength (arc : SphereC1Arc N R) {Λ : ℝ} (hΛ : 1 ≤ Λ) (hR : 0 < R)
    (a b : RoundSphere N 0 R) (h0 : arc.γ 0 = a.val) (h1 : arc.γ 1 = b.val) :
    Λ * R * |Real.arccos ⟪R⁻¹ • b.val, northPoleVec N⟫ -
        Real.arccos ⟪R⁻¹ • a.val, northPoleVec N⟫| ≤
      arc.arcLength Λ := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have he : ‖northPoleVec N‖ = 1 := norm_northPoleVec N
  set F : ℝ → ℝ := fun s ↦ (Λ * R)⁻¹ * spindleSpeed N Λ R (arc.γ s) (arc.γ' s)
  have hF_int : IntervalIntegrable F volume 0 1 :=
    (arc.intervalIntegrable_spindleSpeed hΛ hR).const_mul (Λ * R)⁻¹
  have hF_nn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ F s := fun s _ ↦
    mul_nonneg (inv_nonneg.mpr (mul_pos hΛ0 hR).le) (Real.sqrt_nonneg _)
  have hbd_pt : ∀ (c_arc : SphereC1Arc N R) (s : ℝ),
      |⟪R⁻¹ • c_arc.γ s, northPoleVec N⟫| < 1 →
      |⟪R⁻¹ • c_arc.γ' s, northPoleVec N⟫| /
          Real.sqrt (1 - ⟪R⁻¹ • c_arc.γ s, northPoleVec N⟫ ^ 2) ≤
        (Λ * R)⁻¹ * spindleSpeed N Λ R (c_arc.γ s) (c_arc.γ' s) := by
    intro c_arc s hc
    have hsp := spindleSpeed_meridian_lb N hΛ hR (c_arc.onSphere s)
      (c_arc.inner_γ_γ'_eq_zero s) hc
    rw [real_inner_smul_left, abs_mul, abs_of_nonneg (inv_nonneg.mpr hR.le)]
    calc R⁻¹ * |⟪c_arc.γ' s, northPoleVec N⟫| /
          Real.sqrt (1 - ⟪R⁻¹ • c_arc.γ s, northPoleVec N⟫ ^ 2)
        = (Λ * R)⁻¹ * (Λ * |⟪c_arc.γ' s, northPoleVec N⟫| /
            Real.sqrt (1 - ⟪R⁻¹ • c_arc.γ s, northPoleVec N⟫ ^ 2)) := by
          field_simp [hΛ0.ne', hR.ne']
      _ ≤ (Λ * R)⁻¹ * spindleSpeed N Λ R (c_arc.γ s) (c_arc.γ' s) :=
          mul_le_mul_of_nonneg_left hsp (inv_nonneg.mpr (mul_pos hΛ0 hR).le)
  have hF_rev_eq : ∫ s in (0 : ℝ)..1, F (1 - s) = ∫ s in (0 : ℝ)..1, F s := by
    simpa only [sub_zero, sub_self] using intervalIntegral.integral_comp_sub_left F (1 : ℝ) (a := 0)
      (b := 1)
  have hle := arc.reverse.arccos_inner_sub_le_of_le hR (northPoleVec N) he
  have h_fwd : Real.arccos ⟪R⁻¹ • arc.γ 1, northPoleVec N⟫ -
      Real.arccos ⟪R⁻¹ • arc.γ 0, northPoleVec N⟫ ≤ ∫ s in (0 : ℝ)..1, F s := by
    rcases le_or_gt ⟪R⁻¹ • arc.γ 1, northPoleVec N⟫ ⟪R⁻¹ • arc.γ 0, northPoleVec N⟫ with h10 | h01
    · exact arc.arccos_inner_sub_le_of_le hR (northPoleVec N) he F hF_int hF_nn
        (fun s _ hc ↦ hbd_pt arc s hc) h10
    · have hmono : Real.arccos ⟪R⁻¹ • arc.γ 1, northPoleVec N⟫ ≤
          Real.arccos ⟪R⁻¹ • arc.γ 0, northPoleVec N⟫ := Real.arccos_le_arccos h01.le
      have hI : 0 ≤ ∫ s in (0 : ℝ)..1, F s := intervalIntegral.integral_nonneg zero_le_one hF_nn
      linarith
  have h_bwd : Real.arccos ⟪R⁻¹ • arc.γ 0, northPoleVec N⟫ -
      Real.arccos ⟪R⁻¹ • arc.γ 1, northPoleVec N⟫ ≤ ∫ s in (0 : ℝ)..1, F s := by
    rcases le_or_gt ⟪R⁻¹ • arc.γ 0, northPoleVec N⟫ ⟪R⁻¹ • arc.γ 1, northPoleVec N⟫ with h01 | h10
    · let F_rev : ℝ → ℝ := fun s ↦ F (1 - s)
      have hF_rev_int : IntervalIntegrable F_rev volume 0 1 := by
        simpa only [F_rev, sub_zero, sub_self] using (hF_int.comp_sub_left 1).symm
      have hF_rev_nn : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ F_rev s := fun s hs ↦
        hF_nn (1 - s) ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
      have h := hle F_rev hF_rev_int hF_rev_nn (fun s _ hc ↦ by
        have h1 := hbd_pt arc.reverse s hc
        dsimp only [SphereC1Arc.reverse] at h1
        rw [spindleSpeed_neg] at h1
        exact h1)
        (by dsimp only [SphereC1Arc.reverse]; simpa only [sub_zero, sub_self] using h01)
      dsimp only [SphereC1Arc.reverse, F_rev] at h
      simpa only [sub_zero, sub_self, hF_rev_eq] using h
    · have hmono : Real.arccos ⟪R⁻¹ • arc.γ 0, northPoleVec N⟫ ≤
          Real.arccos ⟪R⁻¹ • arc.γ 1, northPoleVec N⟫ := Real.arccos_le_arccos h10.le
      have hI : 0 ≤ ∫ s in (0 : ℝ)..1, F s := intervalIntegral.integral_nonneg zero_le_one hF_nn
      linarith
  have habs : |Real.arccos ⟪R⁻¹ • arc.γ 1, northPoleVec N⟫ -
      Real.arccos ⟪R⁻¹ • arc.γ 0, northPoleVec N⟫| ≤ ∫ s in (0 : ℝ)..1, F s :=
    abs_le.mpr ⟨by linarith, h_fwd⟩
  rw [h0, h1] at habs
  have hmul := mul_le_mul_of_nonneg_left habs (mul_pos hΛ0 hR).le
  have hF_eq : (Λ * R) * ∫ s in (0 : ℝ)..1, F s = arc.arcLength Λ := by
    dsimp [F, arcLength]
    rw [intervalIntegral.integral_const_mul, ← mul_assoc,
      mul_inv_cancel₀ (mul_pos hΛ0 hR).ne', one_mul]
  exact hmul.trans_eq hF_eq

end SphereC1Arc

/-- Construction of a great-circle $C^1$ arc on $S^N(0, R)$ ($N \ge 2$, $R > 0$) connecting
`a` to `b` with constant Euclidean speed `dist a b`, staying on the equator whenever both
endpoints lie on the equator. -/
private theorem exists_greatCircleArc {N : ℕ} (hN : 2 ≤ N) {R : ℝ} (hR : 0 < R)
    (a b : RoundSphere N 0 R) :
    ∃ arc : SphereC1Arc N R,
      arc.γ 0 = a.val ∧ arc.γ 1 = b.val ∧ (∀ s, ‖arc.γ' s‖ = dist a b) ∧
        (⟪a.val, northPoleVec N⟫ = 0 → ⟪b.val, northPoleVec N⟫ = 0 →
          ∀ s, ⟪arc.γ s, northPoleVec N⟫ = 0 ∧ ⟪arc.γ' s, northPoleVec N⟫ = 0) := by
  set u := R⁻¹ • a.val
  set v := R⁻¹ • b.val
  have ha_norm : ‖a.val‖ = R := by
    simpa only [sub_zero] using a.norm_val_sub_center
  have hb_norm : ‖b.val‖ = R := by
    simpa only [sub_zero] using b.norm_val_sub_center
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), ha_norm, inv_mul_cancel₀ hR.ne']
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le), hb_norm, inv_mul_cancel₀ hR.ne']
  by_cases huv : u = v
  · have hab : a = b := by
      apply RoundSphere.ext
      apply Subtype.ext
      calc a.val = R • u := by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
        _ = R • v := by rw [huv]
        _ = b.val := by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    refine ⟨{ γ := fun _ ↦ a.val
              γ' := fun _ ↦ 0
              hasDeriv := fun s ↦ hasDerivAt_const s a.val
              contDeriv := continuous_const
              onSphere := fun _ ↦ by
                have := a.norm_val_sub_center; rwa [sub_zero] at this },
      rfl, by rw [hab], fun s ↦ by rw [hab, dist_self, norm_zero],
      fun ha0 _ s ↦ ⟨ha0, by simp⟩⟩
  · have hex_ortho : ∃ w : Euc (N + 1), ‖w‖ = 1 ∧ ⟪u, w⟫ = 0 ∧
        (⟪a.val, northPoleVec N⟫ = 0 → ⟪b.val, northPoleVec N⟫ = 0 →
          ⟪w, northPoleVec N⟫ = 0) ∧
        ∃ θ ∈ Icc (0 : ℝ) Real.pi, v = Real.cos θ • u + Real.sin θ • w ∧
          dist a b = R * θ := by
      by_cases huv_neg : v = -u
      · set F_pair : Finset (Euc (N + 1)) := {u, northPoleVec N}
        set S : Submodule ℝ (Euc (N + 1)) := Submodule.span ℝ (F_pair : Set (Euc (N + 1)))
        have hS_dim : Module.finrank ℝ S ≤ 2 := by
          classical
          calc Module.finrank ℝ S
              ≤ (F_pair : Set (Euc (N + 1))).toFinset.card :=
                finrank_span_le_card (F_pair : Set (Euc (N + 1)))
            _ = F_pair.card := by simp
            _ ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
        have htot : Module.finrank ℝ S + Module.finrank ℝ Sᗮ = N + 1 := by
          simpa [finrank_euclideanSpace_fin] using Submodule.finrank_add_finrank_orthogonal S
        have hN3 : 3 ≤ N + 1 := by omega
        have hpos_ort : 0 < Module.finrank ℝ Sᗮ := by linarith
        have hnt : Nontrivial Sᗮ := Module.nontrivial_of_finrank_pos hpos_ort
        obtain ⟨z, hz0⟩ := exists_ne (0 : Sᗮ)
        have hz_ne : (z : Euc (N + 1)) ≠ 0 := fun h ↦ hz0 (Subtype.ext h)
        set w := (‖(z : Euc (N + 1))‖)⁻¹ • (z : Euc (N + 1))
        have hw : ‖w‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz_ne)]
        have hu_mem : u ∈ S := Submodule.subset_span (by simp [F_pair])
        have he0_mem : northPoleVec N ∈ S := Submodule.subset_span (by simp [F_pair])
        have huw : ⟪u, w⟫ = 0 := by
          have hz_ort : ⟪u, (z : Euc (N + 1))⟫ = 0 :=
            (Submodule.mem_orthogonal S (z : Euc (N + 1))).mp z.2 u hu_mem
          rw [real_inner_smul_right, hz_ort, mul_zero]
        have hwe0 : ⟪w, northPoleVec N⟫ = 0 := by
          have hz_ort : ⟪northPoleVec N, (z : Euc (N + 1))⟫ = 0 :=
            (Submodule.mem_orthogonal S (z : Euc (N + 1))).mp z.2 (northPoleVec N) he0_mem
          rw [real_inner_comm, real_inner_smul_right, hz_ort, mul_zero]
        have hdist_pi : dist a b = R * Real.pi := by
          rw [RoundSphere.dist_eq_mul_arccos hR a b, sub_zero, sub_zero]
          change R * Real.arccos ⟪u, v⟫ = R * Real.pi
          rw [huv_neg, inner_neg_right, real_inner_self_eq_norm_sq, hu, one_pow,
            Real.arccos_neg_one]
        exact ⟨w, hw, huw, fun _ _ ↦ hwe0, Real.pi, ⟨Real.pi_pos.le, le_rfl⟩,
          by simp [huv_neg], hdist_pi⟩
      · set c := ⟪u, v⟫
        have hc_le : |c| ≤ 1 := by
          simpa [c, hu, hv, mul_one] using abs_real_inner_le_norm u v
        have hc_ne1 : c ≠ 1 := by
          intro h1
          have hsq : ‖u - v‖ ^ 2 = 0 := by
            rw [norm_sub_sq_real, hu, hv]
            change 1 ^ 2 - 2 * c + 1 ^ 2 = 0
            rw [h1]; ring
          exact huv (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))
        have hc_ne_neg1 : c ≠ -1 := by
          intro h1
          have hsq : ‖u + v‖ ^ 2 = 0 := by
            rw [norm_add_sq_real, hu, hv]
            change 1 ^ 2 + 2 * c + 1 ^ 2 = 0
            rw [h1]; ring
          exact huv_neg (eq_neg_of_add_eq_zero_right (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)))
        have hc_abs_lt : |c| < 1 :=
          abs_lt.mpr ⟨lt_of_le_of_ne (abs_le.mp hc_le).1 hc_ne_neg1.symm,
            lt_of_le_of_ne (abs_le.mp hc_le).2 hc_ne1⟩
        have hc2 : 0 < 1 - c ^ 2 := by
          have := abs_lt.mp hc_abs_lt
          nlinarith [this.1, this.2]
        set w := (Real.sqrt (1 - c ^ 2))⁻¹ • (v - c • u)
        have hdiff_sq : ‖v - c • u‖ ^ 2 = 1 - c ^ 2 := by
          rw [norm_sub_sq_real, hv, one_pow, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs,
            real_inner_smul_right, show ⟪v, u⟫ = c from real_inner_comm _ _]
          ring
        have hw : ‖w‖ = 1 := by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
            ← Real.sqrt_sq (norm_nonneg (v - c • u)), hdiff_sq,
            inv_mul_cancel₀ (Real.sqrt_pos.mpr hc2).ne']
        have huw : ⟪u, w⟫ = 0 := by
          have hsub : ⟪u, v - c • u⟫ = 0 := by
            rw [inner_sub_right, show ⟪u, v⟫ = c from rfl, real_inner_smul_right,
              real_inner_self_eq_norm_sq, hu, one_pow, mul_one, sub_self]
          rw [real_inner_smul_right, hsub, mul_zero]
        have hwe0 : ⟪a.val, northPoleVec N⟫ = 0 → ⟪b.val, northPoleVec N⟫ = 0 →
            ⟪w, northPoleVec N⟫ = 0 := fun ha0 hb0 ↦ by
          have hu0 : ⟪u, northPoleVec N⟫ = 0 := by rw [real_inner_smul_left, ha0, mul_zero]
          rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left,
            hb0, mul_zero, real_inner_smul_left, hu0, mul_zero, sub_self, mul_zero]
        set θ := Real.arccos c
        have hθ_mem : θ ∈ Icc (0 : ℝ) Real.pi := ⟨Real.arccos_nonneg c, Real.arccos_le_pi c⟩
        have hv_eq : v = Real.cos θ • u + Real.sin θ • w := by
          have hinv : Real.sqrt (1 - c ^ 2) • w = v - c • u := by
            dsimp [w]
            rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hc2).ne', one_smul]
          rw [Real.cos_arccos (abs_le.mp hc_le).1 (abs_le.mp hc_le).2,
            Real.sin_arccos, hinv]
          abel
        have hdist_eq : dist a b = R * θ := by
          rw [RoundSphere.dist_eq_mul_arccos hR a b, sub_zero, sub_zero]
        exact ⟨w, hw, huw, hwe0, θ, hθ_mem, hv_eq, hdist_eq⟩
    obtain ⟨w, hw, huw, hwe0, θ, hθ_mem, hv_eq, hdist_eq⟩ := hex_ortho
    let γ : ℝ → Euc (N + 1) := fun s ↦ R • (Real.cos (θ * s) • u + Real.sin (θ * s) • w)
    let γ' : ℝ → Euc (N + 1) :=
      fun s ↦ (R * θ) • (-Real.sin (θ * s) • u + Real.cos (θ * s) • w)
    have hderiv : ∀ s, HasDerivAt γ (γ' s) s := fun s ↦ by
      have hts : HasDerivAt (fun t : ℝ ↦ θ * t) θ s := by
        simpa using (hasDerivAt_id s).const_mul θ
      have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (θ * t)) (-Real.sin (θ * s) * θ) s :=
        (Real.hasDerivAt_cos (θ * s)).comp s hts
      have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (θ * t)) (Real.cos (θ * s) * θ) s :=
        (Real.hasDerivAt_sin (θ * s)).comp s hts
      have hcomb := (hcos.smul_const u).add (hsin.smul_const w)
      have hscale := hcomb.const_smul R
      convert hscale using 1
      simp only [γ', smul_add, neg_smul, smul_neg, smul_smul]
      congr 1
      · rw [← neg_smul]; congr 1; ring
      · congr 1; ring
    have hcont' : Continuous γ' :=
      (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).neg.smul
        continuous_const).add
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).smul
          continuous_const)).const_smul (R * θ)
    have hon : ∀ s, ‖γ s‖ = R := fun s ↦ by
      have hnorm1 : ‖Real.cos (θ * s) • u + Real.sin (θ * s) • w‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs,
          norm_smul, hw, mul_one, Real.norm_eq_abs, sq_abs,
          real_inner_smul_left, real_inner_smul_right, huw, mul_zero, mul_zero, mul_zero,
          add_zero, Real.cos_sq_add_sin_sq]
      have hnorm : ‖Real.cos (θ * s) • u + Real.sin (θ * s) • w‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg _), hnorm1, Real.sqrt_one]
      rw [show γ s = R • (Real.cos (θ * s) • u + Real.sin (θ * s) • w) from rfl,
        norm_smul, Real.norm_of_nonneg hR.le, hnorm, mul_one]
    have hspeed : ∀ s, ‖γ' s‖ = dist a b := fun s ↦ by
      have hnorm1 : ‖-Real.sin (θ * s) • u + Real.cos (θ * s) • w‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, neg_smul, norm_neg, norm_smul, hu, mul_one, Real.norm_eq_abs,
          sq_abs, norm_smul, hw, mul_one, Real.norm_eq_abs, sq_abs,
          inner_neg_left, real_inner_smul_left, real_inner_smul_right, huw,
          mul_zero, mul_zero, neg_zero, mul_zero, add_zero, Real.sin_sq_add_cos_sq]
      have hnorm : ‖-Real.sin (θ * s) • u + Real.cos (θ * s) • w‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg _), hnorm1, Real.sqrt_one]
      rw [show γ' s = (R * θ) • (-Real.sin (θ * s) • u + Real.cos (θ * s) • w) from rfl,
        norm_smul, Real.norm_of_nonneg (mul_nonneg hR.le hθ_mem.1), hnorm, mul_one, hdist_eq]
    refine ⟨{ γ := γ, γ' := γ', hasDeriv := hderiv, contDeriv := hcont', onSphere := hon },
      ?_, ?_, hspeed, fun ha0 hb0 s ↦ ?_⟩
    · simp only [γ, mul_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
      rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    · simp only [γ, mul_one, ← hv_eq]
      rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    · have hu0 : ⟪u, northPoleVec N⟫ = 0 := by rw [real_inner_smul_left, ha0, mul_zero]
      have hw0 := hwe0 ha0 hb0
      constructor
      · simp [γ, real_inner_smul_left, inner_add_left, hu0, hw0]
      · simp [γ', real_inner_smul_left, inner_add_left, hu0, hw0]

/-- Finite concatenation of smooth spherical $C^1$ arcs connecting `a` to `b`. -/
inductive SpindleChain (N : ℕ) (R : ℝ) :
    RoundSphere N 0 R → RoundSphere N 0 R → Type
  | nil (a : RoundSphere N 0 R) : SpindleChain N R a a
  | cons {a b c : RoundSphere N 0 R} (arc : SphereC1Arc N R)
      (h0 : arc.γ 0 = a.val) (h1 : arc.γ 1 = b.val) (rest : SpindleChain N R b c) :
      SpindleChain N R a c

namespace SpindleChain

def totalLength {N : ℕ} {R : ℝ} {a b : RoundSphere N 0 R} (Λ : ℝ) :
    SpindleChain N R a b → ℝ
  | nil _ => 0
  | cons arc _ _ rest => arc.arcLength Λ + rest.totalLength Λ

def append {N : ℕ} {R : ℝ} {a b c : RoundSphere N 0 R} :
    SpindleChain N R a b → SpindleChain N R b c → SpindleChain N R a c
  | nil _, c₂ => c₂
  | cons arc h0 h1 rest, c₂ => cons arc h0 h1 (append rest c₂)

def reverseChain {N : ℕ} {R : ℝ} {a b : RoundSphere N 0 R} :
    SpindleChain N R a b → SpindleChain N R b a
  | nil x => nil x
  | cons arc h0 h1 rest =>
      append (reverseChain rest) (cons arc.reverse
        (show arc.reverse.γ 0 = _ from by simpa [SphereC1Arc.reverse] using h1)
        (show arc.reverse.γ 1 = _ from by simpa [SphereC1Arc.reverse] using h0) (nil _))

theorem totalLength_nonneg {N : ℕ} {R : ℝ} {a b : RoundSphere N 0 R} (Λ : ℝ) :
    ∀ c : SpindleChain N R a b, 0 ≤ c.totalLength Λ
  | nil _ => le_rfl
  | cons arc _ _ rest => add_nonneg (arc.arcLength_nonneg Λ) (totalLength_nonneg Λ rest)

theorem totalLength_append {N : ℕ} {R : ℝ} {a b c : RoundSphere N 0 R} (Λ : ℝ) :
    ∀ (c₁ : SpindleChain N R a b) (c₂ : SpindleChain N R b c),
      (append c₁ c₂).totalLength Λ = c₁.totalLength Λ + c₂.totalLength Λ
  | nil _, c₂ => by simp [append, totalLength]
  | cons arc h0 h1 rest, c₂ => by
      simp [append, totalLength, totalLength_append Λ rest c₂, add_assoc]

theorem totalLength_reverseChain {N : ℕ} {R : ℝ} {a b : RoundSphere N 0 R} (Λ : ℝ) :
    ∀ c : SpindleChain N R a b, (reverseChain c).totalLength Λ = c.totalLength Λ
  | nil _ => rfl
  | cons arc h0 h1 rest => by
      rw [reverseChain, totalLength_append, totalLength, totalLength, totalLength,
        totalLength_reverseChain Λ rest, SphereC1Arc.arcLength_reverse, add_zero, add_comm]

theorem dist_le_totalLength {N : ℕ} {R : ℝ} {Λ : ℝ} (hΛ : 1 ≤ Λ) (hR : 0 < R) :
    ∀ {a b : RoundSphere N 0 R} (c : SpindleChain N R a b), dist a b ≤ c.totalLength Λ
  | a, _, nil _ => by rw [dist_self]; rfl
  | a, _, @cons _ _ _ b d arc h0 h1 rest => by
      have hstep := arc.dist_endpoints_le_arcLength hΛ hR a b h0 h1
      have hrest := dist_le_totalLength hΛ hR rest
      exact (dist_triangle a b d).trans (add_le_add hstep hrest)

theorem meridian_lb_le_totalLength {N : ℕ} {R : ℝ} {Λ : ℝ} (hΛ : 1 ≤ Λ) (hR : 0 < R) :
    ∀ {a b : RoundSphere N 0 R} (c : SpindleChain N R a b),
      Λ * R * |Real.arccos ⟪R⁻¹ • b.val, northPoleVec N⟫ -
          Real.arccos ⟪R⁻¹ • a.val, northPoleVec N⟫| ≤
        c.totalLength Λ
  | a, _, nil _ => by simp [totalLength]
  | a, _, @cons _ _ _ b d arc h0 h1 rest => by
      have hstep := arc.meridian_lb_le_arcLength hΛ hR a b h0 h1
      have hrest := meridian_lb_le_totalLength hΛ hR rest
      have htri : |Real.arccos ⟪R⁻¹ • d.val, northPoleVec N⟫ -
            Real.arccos ⟪R⁻¹ • a.val, northPoleVec N⟫| ≤
          |Real.arccos ⟪R⁻¹ • b.val, northPoleVec N⟫ -
            Real.arccos ⟪R⁻¹ • a.val, northPoleVec N⟫| +
          |Real.arccos ⟪R⁻¹ • d.val, northPoleVec N⟫ -
            Real.arccos ⟪R⁻¹ • b.val, northPoleVec N⟫| := by
        simpa [add_comm] using abs_sub_le
          (Real.arccos ⟪R⁻¹ • d.val, northPoleVec N⟫)
          (Real.arccos ⟪R⁻¹ • b.val, northPoleVec N⟫)
          (Real.arccos ⟪R⁻¹ • a.val, northPoleVec N⟫)
      have hΛR : 0 ≤ Λ * R := (mul_pos (zero_lt_one.trans_le hΛ) hR).le
      calc Λ * R * |Real.arccos ⟪R⁻¹ • d.val, northPoleVec N⟫ -
              Real.arccos ⟪R⁻¹ • a.val, northPoleVec N⟫|
          ≤ Λ * R * (|Real.arccos ⟪R⁻¹ • b.val, northPoleVec N⟫ -
                Real.arccos ⟪R⁻¹ • a.val, northPoleVec N⟫| +
              |Real.arccos ⟪R⁻¹ • d.val, northPoleVec N⟫ -
                Real.arccos ⟪R⁻¹ • b.val, northPoleVec N⟫|) :=
            mul_le_mul_of_nonneg_left htri hΛR
        _ = Λ * R * |Real.arccos ⟪R⁻¹ • b.val, northPoleVec N⟫ -
                Real.arccos ⟪R⁻¹ • a.val, northPoleVec N⟫| +
              Λ * R * |Real.arccos ⟪R⁻¹ • d.val, northPoleVec N⟫ -
                Real.arccos ⟪R⁻¹ • b.val, northPoleVec N⟫| := by ring
        _ ≤ arc.arcLength Λ + rest.totalLength Λ := add_le_add hstep hrest

end SpindleChain

/-- Infimal piecewise-$C^1$ warped length metric on `RoundSphere N 0 R` for `2 ≤ N`, `1 ≤ Λ`,
`0 < R` (falling back to round distance outside that regime). -/
def spindleDistRaw (N : ℕ) (Λ R : ℝ) (a b : RoundSphere N 0 R) : ℝ :=
  if 2 ≤ N ∧ 1 ≤ Λ ∧ 0 < R then
    sInf (Set.range fun c : SpindleChain N R a b ↦ c.totalLength Λ)
  else dist a b

private theorem spindleDistRaw_nonempty {N : ℕ} (hN : 2 ≤ N) {R : ℝ} (hR : 0 < R)
    (a b : RoundSphere N 0 R) :
    Nonempty (SpindleChain N R a b) := by
  obtain ⟨arc, h0, h1, _, _⟩ := exists_greatCircleArc hN hR a b
  exact ⟨SpindleChain.cons arc h0 h1 (SpindleChain.nil b)⟩

private theorem spindleDistRaw_bddBelow (N : ℕ) (Λ R : ℝ) (a b : RoundSphere N 0 R) :
    BddBelow (Set.range fun c : SpindleChain N R a b ↦ c.totalLength Λ) :=
  ⟨0, by rintro _ ⟨c, rfl⟩; exact SpindleChain.totalLength_nonneg Λ c⟩

theorem spindleDistRaw_self (N : ℕ) (Λ R : ℝ) (a : RoundSphere N 0 R) :
    spindleDistRaw N Λ R a a = 0 := by
  rw [spindleDistRaw]
  split_ifs with h
  · refine le_antisymm ?_ (le_csInf ⟨0, ⟨SpindleChain.nil a, rfl⟩⟩ ?_)
    · exact csInf_le (spindleDistRaw_bddBelow N Λ R a a) ⟨SpindleChain.nil a, rfl⟩
    · rintro _ ⟨c, rfl⟩; exact SpindleChain.totalLength_nonneg Λ c
  · exact dist_self a

theorem spindleDistRaw_comm (N : ℕ) (Λ R : ℝ) (a b : RoundSphere N 0 R) :
    spindleDistRaw N Λ R a b = spindleDistRaw N Λ R b a := by
  rw [spindleDistRaw, spindleDistRaw]
  split_ifs with h
  · have hsub (x y : RoundSphere N 0 R) (hne : Nonempty (SpindleChain N R x y)) :
        sInf (Set.range fun c : SpindleChain N R y x ↦ c.totalLength Λ) ≤
          sInf (Set.range fun c : SpindleChain N R x y ↦ c.totalLength Λ) := by
      refine le_csInf ⟨_, ⟨hne.some, rfl⟩⟩ ?_
      rintro _ ⟨c, rfl⟩
      refine csInf_le (spindleDistRaw_bddBelow N Λ R y x) ⟨c.reverseChain, ?_⟩
      exact SpindleChain.totalLength_reverseChain Λ c
    exact le_antisymm (hsub b a (spindleDistRaw_nonempty h.1 h.2.2 b a))
      (hsub a b (spindleDistRaw_nonempty h.1 h.2.2 a b))
  · exact dist_comm a b

theorem spindleDistRaw_triangle (N : ℕ) (Λ R : ℝ) (a b d : RoundSphere N 0 R) :
    spindleDistRaw N Λ R a d ≤ spindleDistRaw N Λ R a b + spindleDistRaw N Λ R b d := by
  rw [spindleDistRaw, spindleDistRaw, spindleDistRaw]
  split_ifs with h
  · have hne1 := spindleDistRaw_nonempty h.1 h.2.2 a b
    have hne2 := spindleDistRaw_nonempty h.1 h.2.2 b d
    have hstep : ∀ c₁ : SpindleChain N R a b,
        sInf (Set.range fun c : SpindleChain N R a d ↦ c.totalLength Λ) -
          c₁.totalLength Λ ≤
        sInf (Set.range fun c₂ : SpindleChain N R b d ↦ c₂.totalLength Λ) := by
      intro c₁
      refine le_csInf ⟨_, ⟨hne2.some, rfl⟩⟩ ?_
      rintro _ ⟨c₂, rfl⟩
      rw [sub_le_iff_le_add']
      refine csInf_le (spindleDistRaw_bddBelow N Λ R a d) ⟨c₁.append c₂, ?_⟩
      exact SpindleChain.totalLength_append Λ c₁ c₂
    have hstep2 : ∀ c₁ : SpindleChain N R a b,
        sInf (Set.range fun c : SpindleChain N R a d ↦ c.totalLength Λ) -
          sInf (Set.range fun c₂ : SpindleChain N R b d ↦ c₂.totalLength Λ) ≤
        c₁.totalLength Λ := by
      intro c₁
      linarith [hstep c₁]
    have hfinal : sInf (Set.range fun c : SpindleChain N R a d ↦ c.totalLength Λ) -
          sInf (Set.range fun c₂ : SpindleChain N R b d ↦ c₂.totalLength Λ) ≤
        sInf (Set.range fun c₁ : SpindleChain N R a b ↦ c₁.totalLength Λ) := by
      refine le_csInf ⟨_, ⟨hne1.some, rfl⟩⟩ ?_
      rintro _ ⟨c₁, rfl⟩
      exact hstep2 c₁
    linarith
  · exact dist_triangle a b d

private theorem round_dist_le_spindleDistRaw (N : ℕ) (Λ R : ℝ) (a b : RoundSphere N 0 R) :
    dist a b ≤ spindleDistRaw N Λ R a b := by
  rw [spindleDistRaw]
  split_ifs with h
  · refine le_csInf ⟨_, ⟨(spindleDistRaw_nonempty h.1 h.2.2 a b).some, rfl⟩⟩ ?_
    rintro _ ⟨c, rfl⟩
    exact SpindleChain.dist_le_totalLength h.2.1 h.2.2 c
  · exact le_rfl

/-- Anisotropic spindle-sphere carrier type equipped with the warped length metric `d_g`. -/
structure SpindleSphere (N : ℕ) (Λ R : ℝ) where
  toRound : RoundSphere N 0 R

@[ext]
theorem SpindleSphere.ext {N : ℕ} {Λ R : ℝ} {x y : SpindleSphere N Λ R}
    (h : x.toRound = y.toRound) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact h

instance instMetricSpaceSpindleSphere (N : ℕ) (Λ R : ℝ) : MetricSpace (SpindleSphere N Λ R) where
  dist x y := spindleDistRaw N Λ R x.toRound y.toRound
  dist_self x := spindleDistRaw_self N Λ R x.toRound
  dist_comm x y := spindleDistRaw_comm N Λ R x.toRound y.toRound
  dist_triangle x y z := spindleDistRaw_triangle N Λ R x.toRound y.toRound z.toRound
  eq_of_dist_eq_zero h := by
    apply SpindleSphere.ext
    exact eq_of_dist_eq_zero (le_antisymm (h ▸ round_dist_le_spindleDistRaw N Λ R _ _) dist_nonneg)

theorem spindleSphere_dist_eq (N : ℕ) (Λ R : ℝ) (x y : SpindleSphere N Λ R) :
    dist x y = spindleDistRaw N Λ R x.toRound y.toRound :=
  rfl

theorem round_dist_le_spindle_dist (N : ℕ) (Λ R : ℝ) (x y : SpindleSphere N Λ R) :
    dist x.toRound y.toRound ≤ dist x y :=
  round_dist_le_spindleDistRaw N Λ R x.toRound y.toRound

theorem spindle_dist_le_mul_round_dist {N : ℕ} (hN : 2 ≤ N) {Λ R : ℝ}
    (hΛ : 1 ≤ Λ) (hR : 0 < R) (x y : SpindleSphere N Λ R) :
    dist x y ≤ Λ * dist x.toRound y.toRound := by
  rw [spindleSphere_dist_eq, spindleDistRaw]
  simp only [hN, hΛ, hR, and_self, ↓reduceIte]
  obtain ⟨arc, h0, h1, hsp, _⟩ := exists_greatCircleArc hN hR x.toRound y.toRound
  have hmem := csInf_le (spindleDistRaw_bddBelow N Λ R x.toRound y.toRound)
    ⟨SpindleChain.cons arc h0 h1 (SpindleChain.nil y.toRound), rfl⟩
  have hlen : arc.arcLength Λ ≤ Λ * dist x.toRound y.toRound := by
    rw [SphereC1Arc.arcLength]
    calc ∫ s in (0 : ℝ)..1, spindleSpeed N Λ R (arc.γ s) (arc.γ' s)
        ≤ ∫ _ in (0 : ℝ)..1, Λ * dist x.toRound y.toRound := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (arc.intervalIntegrable_spindleSpeed hΛ hR)
            intervalIntegrable_const fun s _ ↦ ?_
          have hbd := (spindleSpeed_bounds N hΛ hR (arc.onSphere s) (arc.inner_γ_γ'_eq_zero s)).2
          rwa [hsp s] at hbd
      _ = Λ * dist x.toRound y.toRound := by simp
  dsimp only [SpindleChain.totalLength] at hmem
  linarith [hmem, hlen]

theorem spindle_dist_le_max_round_dist (N : ℕ) (Λ R : ℝ) (x y : SpindleSphere N Λ R) :
    dist x y ≤ max Λ 1 * dist x.toRound y.toRound := by
  by_cases hcond : 2 ≤ N ∧ 1 ≤ Λ ∧ 0 < R
  · calc dist x y ≤ Λ * dist x.toRound y.toRound :=
          spindle_dist_le_mul_round_dist hcond.1 hcond.2.1 hcond.2.2 x y
      _ ≤ max Λ 1 * dist x.toRound y.toRound :=
          mul_le_mul_of_nonneg_right (le_max_left Λ 1) dist_nonneg
  · rw [spindleSphere_dist_eq, spindleDistRaw]
    simp only [hcond, ↓reduceIte]
    exact le_mul_of_one_le_left dist_nonneg (le_max_right Λ 1)

/-- Bi-Lipschitz homeomorphism `RoundSphere N 0 R ≃ₜ SpindleSphere N Λ R`. -/
def spindleHomeo (N : ℕ) (Λ R : ℝ) :
    RoundSphere N 0 R ≃ₜ SpindleSphere N Λ R where
  toFun a := ⟨a⟩
  invFun x := x.toRound
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (LipschitzWith.of_dist_le_mul (K := ⟨max Λ 1, zero_le_one.trans (le_max_right Λ 1)⟩)
      fun a b ↦ spindle_dist_le_max_round_dist N Λ R ⟨a⟩ ⟨b⟩).continuous
  continuous_invFun :=
    (LipschitzWith.of_dist_le_mul (K := ⟨1, zero_le_one⟩) fun x y ↦ by
      change dist x.toRound y.toRound ≤ (1 : ℝ) * dist x y
      rw [one_mul]
      exact round_dist_le_spindle_dist N Λ R x y).continuous

instance instMeasurableSpaceSpindleSphere (N : ℕ) (Λ R : ℝ) :
    MeasurableSpace (SpindleSphere N Λ R) :=
  borel (SpindleSphere N Λ R)

instance instBorelSpaceSpindleSphere (N : ℕ) (Λ R : ℝ) :
    BorelSpace (SpindleSphere N Λ R) :=
  ⟨rfl⟩

instance instCompactSpaceSpindleSphere (N : ℕ) (Λ R : ℝ) :
    CompactSpace (SpindleSphere N Λ R) :=
  (spindleHomeo N Λ R).compactSpace

instance instCompleteSpaceSpindleSphere (N : ℕ) (Λ R : ℝ) :
    CompleteSpace (SpindleSphere N Λ R) :=
  completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete

instance instSecondCountableSpindleSphere (N : ℕ) (Λ R : ℝ) :
    SecondCountableTopology (SpindleSphere N Λ R) :=
  (spindleHomeo N Λ R).symm.isEmbedding.secondCountableTopology

instance instBoundedSpaceSpindleSphere (N : ℕ) (Λ R : ℝ) :
    BoundedSpace (SpindleSphere N Λ R) :=
  ⟨isCompact_univ.isBounded⟩

/-- Equator attainment (`d_g = d_1`) when both endpoints lie on the equator `x₀ = 0` (`2 ≤ N`). -/
theorem spindle_dist_equator_eq {N : ℕ} (hN : 2 ≤ N) {Λ R : ℝ} (hΛ : 1 ≤ Λ) (hR : 0 < R)
    (x y : SpindleSphere N Λ R)
    (hx : ⟪x.toRound.val, northPoleVec N⟫ = 0)
    (hy : ⟪y.toRound.val, northPoleVec N⟫ = 0) :
    dist x y = dist x.toRound y.toRound := by
  refine le_antisymm ?_ (round_dist_le_spindle_dist N Λ R x y)
  rw [spindleSphere_dist_eq, spindleDistRaw]
  simp only [hN, hΛ, hR, and_self, ↓reduceIte]
  obtain ⟨arc, h0, h1, hsp, heq_prop⟩ := exists_greatCircleArc hN hR x.toRound y.toRound
  have hmem := csInf_le (spindleDistRaw_bddBelow N Λ R x.toRound y.toRound)
    ⟨SpindleChain.cons arc h0 h1 (SpindleChain.nil y.toRound), rfl⟩
  have hlen : arc.arcLength Λ = dist x.toRound y.toRound := by
    rw [SphereC1Arc.arcLength]
    have hpt : ∀ s, spindleSpeed N Λ R (arc.γ s) (arc.γ' s) = dist x.toRound y.toRound := fun s ↦ by
      have heqs := heq_prop hx hy s
      rw [spindleSpeed_equator_eq N hR (arc.onSphere s) (arc.inner_γ_γ'_eq_zero s)
        heqs.1 heqs.2, hsp s]
    simp_rw [hpt]
    simp
  simpa [SpindleChain.totalLength, hlen] using hmem

/-- General meridional colatitude lower bound
$\Lambda R |\vartheta(y) - \vartheta(x)| \le d_g(x, y)$. -/
theorem spindle_dist_meridian_lb {N : ℕ} (hN : 2 ≤ N) {Λ R : ℝ} (hΛ : 1 ≤ Λ) (hR : 0 < R)
    (x y : SpindleSphere N Λ R) :
    Λ * R * |Real.arccos ⟪R⁻¹ • y.toRound.val, northPoleVec N⟫ -
        Real.arccos ⟪R⁻¹ • x.toRound.val, northPoleVec N⟫| ≤
      dist x y := by
  rw [spindleSphere_dist_eq, spindleDistRaw]
  simp only [hN, hΛ, hR, and_self, ↓reduceIte]
  refine le_csInf ⟨_, ⟨(spindleDistRaw_nonempty hN hR x.toRound y.toRound).some, rfl⟩⟩ ?_
  rintro _ ⟨c, rfl⟩
  exact SpindleChain.meridian_lb_le_totalLength hΛ hR c

/-- Meridian attainment ($d_g = \Lambda d_1$) on any 2D meridional half-plane spanned by
`northPoleVec N` and an equatorial unit vector `w`, including poles. -/
theorem spindle_dist_meridian_eq {N : ℕ} (hN : 2 ≤ N) {Λ R : ℝ} (hΛ : 1 ≤ Λ) (hR : 0 < R)
    {w : Euc (N + 1)} (hw : ‖w‖ = 1) (hwe : ⟪w, northPoleVec N⟫ = 0)
    {α β : ℝ} (hα : α ∈ Icc (0 : ℝ) Real.pi) (hβ : β ∈ Icc (0 : ℝ) Real.pi)
    (x y : SpindleSphere N Λ R)
    (hx : x.toRound.val = R • (Real.cos α • northPoleVec N + Real.sin α • w))
    (hy : y.toRound.val = R • (Real.cos β • northPoleVec N + Real.sin β • w)) :
    dist x y = Λ * dist x.toRound y.toRound := by
  refine le_antisymm (spindle_dist_le_mul_round_dist hN hΛ hR x y) ?_
  have hcol_x : ⟪R⁻¹ • x.toRound.val, northPoleVec N⟫ = Real.cos α := by
    rw [hx, smul_smul, inv_mul_cancel₀ hR.ne', one_smul, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_northPoleVec,
      one_pow, hwe, mul_zero, add_zero, mul_one]
  have hcol_y : ⟪R⁻¹ • y.toRound.val, northPoleVec N⟫ = Real.cos β := by
    rw [hy, smul_smul, inv_mul_cancel₀ hR.ne', one_smul, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_northPoleVec,
      one_pow, hwe, mul_zero, add_zero, mul_one]
  have hround : dist x.toRound y.toRound = R * |β - α| := by
    rw [RoundSphere.dist_eq_mul_arccos hR, sub_zero, sub_zero, hx, hy,
      smul_smul, inv_mul_cancel₀ hR.ne', one_smul, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    have hin : ⟪Real.cos α • northPoleVec N + Real.sin α • w,
        Real.cos β • northPoleVec N + Real.sin β • w⟫ = Real.cos (β - α) := by
      rw [inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_northPoleVec, one_pow,
        real_inner_smul_left, real_inner_smul_right, show ⟪northPoleVec N, w⟫ = 0 from by
          rw [real_inner_comm]; exact hwe,
        real_inner_smul_left, real_inner_smul_right, hwe,
        real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hw, one_pow,
        Real.cos_sub]
      ring
    rw [hin]
    have hdiff : β - α ∈ Icc (-Real.pi) Real.pi :=
      ⟨by linarith [hα.2, hβ.1], by linarith [hα.1, hβ.2]⟩
    have harc : Real.arccos (Real.cos (β - α)) = |β - α| := by
      rw [← Real.cos_abs (β - α)]
      exact Real.arccos_cos (abs_nonneg _) (abs_le.mpr hdiff)
    rw [harc]
  have hlb := spindle_dist_meridian_lb hN hΛ hR x y
  rw [hcol_x, hcol_y, Real.arccos_cos hα.1 hα.2, Real.arccos_cos hβ.1 hβ.2] at hlb
  rw [hround]
  linarith [hlb]

/-- Exact diameter of the anisotropic spindle-sphere:
$\operatorname{diam}(S^N(0, R), d_g) = \Lambda \pi R$. -/
theorem spindleSphere_diam_eq {N : ℕ} (hN : 2 ≤ N) {Λ R : ℝ} (hΛ : 1 ≤ Λ) (hR : 0 < R) :
    Metric.diam (Set.univ : Set (SpindleSphere N Λ R)) = Λ * (Real.pi * R) := by
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (by positivity) fun x _ y _ ↦ ?_
    have h1 := spindle_dist_le_mul_round_dist hN hΛ hR x y
    have h2 : dist x.toRound y.toRound ≤ Real.pi * R :=
      (RoundSphere.dist_le_pi_mul_radius hR.le x.toRound y.toRound).trans_eq (mul_comm R Real.pi)
    have h3 : Λ * dist x.toRound y.toRound ≤ Λ * (Real.pi * R) :=
      mul_le_mul_of_nonneg_left h2 hΛ0.le
    exact h1.trans h3
  · let w : Euc (N + 1) := WithLp.toLp 2 (fun i : Fin (N + 1) ↦ if i.1 = 1 then (1 : ℝ) else 0)
    have h1lt : (1 : ℕ) < N + 1 := by omega
    have hw : ‖w‖ = 1 := by
      rw [PiLp.norm_eq_of_L2]
      have hsum : ∑ i : Fin (N + 1), w i ^ 2 = (1 : ℝ) := by
        rw [Finset.sum_eq_single_of_mem ⟨1, h1lt⟩ (Finset.mem_univ _)]
        · simp [w]
        · intro i _ hi
          have hi1 : i.1 ≠ 1 := fun heq ↦ hi (Fin.ext heq)
          simp [w, hi1]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [hsum, Real.sqrt_one]
    have hwe : ⟪w, northPoleVec N⟫ = 0 := by
      rw [inner_right_northPoleVec]
      simp [w]
    let xN_r : RoundSphere N 0 R := RoundSphere.ofSphere
      ⟨R • (Real.cos 0 • northPoleVec N + Real.sin 0 • w), by
        simp [norm_smul, abs_of_pos hR, norm_northPoleVec]⟩
    let xS_r : RoundSphere N 0 R := RoundSphere.ofSphere
      ⟨R • (Real.cos Real.pi • northPoleVec N + Real.sin Real.pi • w), by
        simp [norm_smul, abs_of_pos hR, norm_northPoleVec]⟩
    let xN : SpindleSphere N Λ R := ⟨xN_r⟩
    let xS : SpindleSphere N Λ R := ⟨xS_r⟩
    have hxN_val : xN.toRound.val = R • (Real.cos 0 • northPoleVec N + Real.sin 0 • w) := rfl
    have hxS_val : xS.toRound.val =
        R • (Real.cos Real.pi • northPoleVec N + Real.sin Real.pi • w) := rfl
    have hmer := spindle_dist_meridian_eq hN hΛ hR hw hwe ⟨le_rfl, Real.pi_pos.le⟩
      ⟨Real.pi_pos.le, le_rfl⟩ xN xS hxN_val hxS_val
    have hround_NS : dist xN.toRound xS.toRound = Real.pi * R := by
      rw [RoundSphere.dist_eq_mul_arccos hR, sub_zero, sub_zero, hxN_val, hxS_val]
      simp [smul_smul, inv_mul_cancel₀ hR.ne', norm_northPoleVec, Real.arccos_neg_one,
        mul_comm R Real.pi]
    rw [hround_NS] at hmer
    exact hmer.symm.trans_le
      (Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ (mem_univ xN) (mem_univ xS))

/-- Normalized round spherical probability measure
$(R^N \omega_N)^{-1} \mathcal{H}^N|_{S^N(0, R)}$. -/
def spindleRoundProbMeasure (N : ℕ) (R : ℝ) : Measure (RoundSphere N 0 R) :=
  ENNReal.ofReal (R ^ N * TauCeti.roundSphereVolume N)⁻¹ • roundSphereMeasure N 0 R

/-- Normalized round spherical metric-measure space. -/
def spindleRoundProbMMS (N : ℕ) (R : ℝ) (hR : 0 < R) :
    TauCeti.MetricMeasureSpace (RoundSphere N 0 R) where
  reference := spindleRoundProbMeasure N R
  finite_bounded s _ := by
    have := isFiniteMeasure_roundSphereMeasure N 0 hR
    rw [spindleRoundProbMeasure, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ s)

theorem isProbabilityMeasure_spindleRoundProb (N : ℕ) {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (spindleRoundProbMMS N R hR).reference := by
  refine ⟨?_⟩
  have hvol : 0 < R ^ N * TauCeti.roundSphereVolume N :=
    mul_pos (pow_pos hR N) (TauCeti.roundSphereVolume_pos N)
  change spindleRoundProbMeasure N R Set.univ = 1
  rw [spindleRoundProbMeasure, smul_apply, smul_eq_mul,
    roundSphereMeasure_univ N 0 hR, ← ENNReal.ofReal_mul (inv_nonneg.mpr hvol.le),
    inv_mul_cancel₀ hvol.ne', ENNReal.ofReal_one]

theorem support_spindleRoundProb_eq_univ (N : ℕ) {R : ℝ} (hR : 0 < R) :
    (spindleRoundProbMMS N R hR).support = Set.univ := by
  have hvol : 0 < R ^ N * TauCeti.roundSphereVolume N :=
    mul_pos (pow_pos hR N) (TauCeti.roundSphereVolume_pos N)
  have hpos : ENNReal.ofReal (R ^ N * TauCeti.roundSphereVolume N)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr hvol)).ne'
  rw [TauCeti.MetricMeasureSpace.support_def]
  change (spindleRoundProbMeasure N R).support = Set.univ
  rw [spindleRoundProbMeasure]
  ext x
  simp only [mem_univ, iff_true, Measure.mem_support_iff_forall]
  intro U hU
  have hpos_m : 0 < roundSphereMeasure N 0 R U := by
    have := isOpenPosMeasure_roundSphereMeasure N 0 hR
    obtain ⟨O, hOU, hO_open, hxO⟩ := _root_.mem_nhds_iff.mp hU
    exact lt_of_lt_of_le (hO_open.measure_pos (roundSphereMeasure N 0 R) ⟨x, hxO⟩)
      (measure_mono hOU)
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.mul_pos hpos hpos_m.ne'

/-- Anisotropic spindle-sphere metric-measure space `(S^N(0, R), d_g, m_S)`. -/
def spindleSphereMMS (N : ℕ) (Λ R : ℝ) (hR : 0 < R) :
    TauCeti.MetricMeasureSpace (SpindleSphere N Λ R) where
  reference := (spindleRoundProbMMS N R hR).reference.map (spindleHomeo N Λ R)
  finite_bounded s _ := by
    have := isProbabilityMeasure_spindleRoundProb N hR
    have : IsProbabilityMeasure
        ((spindleRoundProbMMS N R hR).reference.map (spindleHomeo N Λ R)) :=
      ⟨by rw [Measure.map_apply (spindleHomeo N Λ R).continuous.measurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    exact measure_lt_top _ s

theorem isProbabilityMeasure_spindleSphereMMS (N : ℕ) (Λ R : ℝ) (hR : 0 < R) :
    IsProbabilityMeasure (spindleSphereMMS N Λ R hR).reference := by
  have := isProbabilityMeasure_spindleRoundProb N hR
  exact ⟨by
    change ((spindleRoundProbMMS N R hR).reference.map (spindleHomeo N Λ R)) Set.univ = 1
    rw [Measure.map_apply (spindleHomeo N Λ R).continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- Simultaneous sharpness on the anisotropic spindle-sphere `(S^N(0, R), d_g, m_S)` for
integer `N ≥ 2` (Theorem 9 Part (2)). -/
theorem spindleSphere_sharpness {N : ℕ} (hN : 2 ≤ N) {Λ h K : ℝ}
    (hΛ : 1 ≤ Λ) (hh : 0 ≤ h) (hK : 0 < K) :
    let R := Real.sqrt (((N : ℝ) - 1) / K) + h / Real.pi
    have hR : 0 < R := by
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hs : 0 < Real.sqrt (((N : ℝ) - 1) / K) :=
        Real.sqrt_pos.mpr (div_pos (by linarith) hK)
      linarith [div_nonneg hh Real.pi_pos.le]
    RoughLambdaCDsGen (spindleSphereMMS N Λ R hR) Λ h K N ∧
      RoughLambdaCDGen (spindleSphereMMS N Λ R hR) Λ h K N ∧
      RoughLambdaCurv (spindleSphereMMS N Λ R hR) Λ h K ∧
      RoughLambdaCurvP2 (spindleSphereMMS N Λ R hR) Λ h K ∧
      Metric.diam (Set.univ : Set (SpindleSphere N Λ R)) =
        Λ * (Real.pi * Real.sqrt (((N : ℝ) - 1) / K) + h) := by
  intro R hR
  have hN1 : 1 ≤ N := by omega
  have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hK_R : 0 < ((N : ℝ) - 1) / R ^ 2 := div_pos (by linarith) (sq_pos_of_pos hR)
  have hvol : 0 < R ^ N * TauCeti.roundSphereVolume N :=
    mul_pos (pow_pos hR N) (TauCeti.roundSphereVolume_pos N)
  have hE_prob : HomotheticMMSEquiv (SphereMMS N 0 R hR) (spindleRoundProbMMS N R hR)
      1 (R ^ N * TauCeti.roundSphereVolume N)⁻¹ :=
    { equiv := Equiv.refl _
      hr := one_pos
      hc := inv_pos.mpr hvol
      dist_map := fun _ _ ↦ (one_mul _).symm
      reference_eq := by
        simp [SphereMMS, spindleRoundProbMMS, spindleRoundProbMeasure, Measure.map_id] }
  have hCD_sphere := sphere_curvatureDimension hN1 (0 : Euc (N + 1)) hR
  have hCD_prob : (spindleRoundProbMMS N R hR).CurvatureDimension (((N : ℝ) - 1) / R ^ 2) N := by
    simpa [one_pow, div_one] using hE_prob.curvatureDimension hN_real hCD_sphere
  have hCDinf_prob :
      (spindleRoundProbMMS N R hR).CurvatureDimensionInfinity (((N : ℝ) - 1) / R ^ 2) :=
    curvatureDimensionInfinity_of_curvatureDimension (spindleRoundProbMMS N R hR)
      (support_spindleRoundProb_eq_univ N hR) hN_real hCD_prob
  have hRCD := roughCD_zero_of_curvatureDimension (spindleRoundProbMMS N R hR) hCD_prob
  have hRCurv := roughCurv_zero_of_curvatureDimensionInfinity (spindleRoundProbMMS N R hR)
    hK_R.le hCDinf_prob
  have hdiam_round : Metric.diam (Set.univ : Set (RoundSphere N 0 R)) ≤ Real.pi * R :=
    Metric.diam_le_of_forall_dist_le (mul_pos Real.pi_pos hR).le fun a _ b _ ↦
      (RoundSphere.dist_le_pi_mul_radius hR.le a b).trans_eq (mul_comm R Real.pi)
  have hθ : ∀ x₁ x₂ : RoundSphere N 0 R,
      Real.sqrt K * max (Λ⁻¹ * dist (spindleHomeo N Λ R x₁) (spindleHomeo N Λ R x₂) - h) 0 ≤
      Real.sqrt (((N : ℝ) - 1) / R ^ 2) * max (dist x₁ x₂ - 0) 0 := by
    intro x₁ x₂
    have hup : dist (spindleHomeo N Λ R x₁) (spindleHomeo N Λ R x₂) ≤ Λ * dist x₁ x₂ :=
      spindle_dist_le_mul_round_dist hN hΛ hR ⟨x₁⟩ ⟨x₂⟩
    have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
    have h1 : Λ⁻¹ * dist (spindleHomeo N Λ R x₁) (spindleHomeo N Λ R x₂) ≤ dist x₁ x₂ := by
      calc Λ⁻¹ * dist (spindleHomeo N Λ R x₁) (spindleHomeo N Λ R x₂)
          ≤ Λ⁻¹ * (Λ * dist x₁ x₂) :=
            mul_le_mul_of_nonneg_left hup (inv_nonneg.mpr hΛ0.le)
        _ = dist x₁ x₂ := by rw [← mul_assoc, inv_mul_cancel₀ hΛ0.ne', one_mul]
    have h2 : max (Λ⁻¹ * dist (spindleHomeo N Λ R x₁) (spindleHomeo N Λ R x₂) - h) 0 ≤
        max (dist x₁ x₂ - h) 0 :=
      max_le_max (sub_le_sub_right h1 h) le_rfl
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg K)
    have h4 := spindle_distortion_comparison hN hK hh rfl dist_nonneg
      ((RoundSphere.dist_le_pi_mul_radius hR.le x₁ x₂).trans_eq (mul_comm R Real.pi))
    simpa [sub_zero] using h3.trans h4
  have hCD_res := roughLambdaCD_of_roughCD_bilip
    (spindleRoundProbMMS N R hR) (spindleSphereMMS N Λ R hR)
    (spindleHomeo N Λ R) rfl hΛ le_rfl le_rfl hh (by simpa using hh) (by simpa using hh)
    hK hK_R hN_real (mul_pos Real.pi_pos hR).le hdiam_round (by simp)
    (fun x₁ x₂ ↦ round_dist_le_spindle_dist N Λ R ⟨x₁⟩ ⟨x₂⟩)
    (fun x₁ x₂ ↦ spindle_dist_le_mul_round_dist hN hΛ hR ⟨x₁⟩ ⟨x₂⟩)
    hθ hRCD
  have hCurv_res := roughLambdaCurv_of_roughCurv_bilip
    (spindleRoundProbMMS N R hR) (spindleSphereMMS N Λ R hR)
    (spindleHomeo N Λ R) rfl hΛ le_rfl hh (by simpa using hh) hK hK_R
    (fun x₁ x₂ ↦ round_dist_le_spindle_dist N Λ R ⟨x₁⟩ ⟨x₂⟩)
    (fun x₁ x₂ ↦ spindle_dist_le_mul_round_dist hN hΛ hR ⟨x₁⟩ ⟨x₂⟩)
    hθ hRCurv
  have hdiam_eq := spindleSphere_diam_eq hN hΛ hR
  have hpiR : Real.pi * R = Real.pi * Real.sqrt (((N : ℝ) - 1) / K) + h := by
    dsimp [R]; field_simp [Real.pi_pos.ne']
  rw [hpiR] at hdiam_eq
  exact ⟨hCD_res.1, hCD_res.2, hCurv_res.1, hCurv_res.2, hdiam_eq⟩

end Part2SpindleSphere

/-! ### 5. Theorem 9 Part (3): Finite Voronoi Discretizations for $h > 0$ and $N \ge 2$ -/

section Part3VoronoiDiscretizations

/-- North pole on $S^N(0, R)$ along coordinate $0$. -/
def spindleNorthPole (N : ℕ) (R : ℝ) (hR : 0 < R) : RoundSphere N 0 R :=
  RoundSphere.ofSphere ⟨R • northPoleVec N, by
    simp [norm_smul, abs_of_pos hR, norm_northPoleVec]⟩

/-- South pole on $S^N(0, R)$ along coordinate $0$. -/
def spindleSouthPole (N : ℕ) (R : ℝ) (hR : 0 < R) : RoundSphere N 0 R :=
  RoundSphere.ofSphere ⟨-(R • northPoleVec N), by
    simp [norm_smul, abs_of_pos hR, norm_northPoleVec]⟩

theorem spindle_dist_poles_eq {N : ℕ} (hN : 2 ≤ N) {Λ R : ℝ} (hΛ : 1 ≤ Λ) (hR : 0 < R) :
    dist (⟨spindleNorthPole N R hR⟩ : SpindleSphere N Λ R) ⟨spindleSouthPole N R hR⟩ =
      Λ * (Real.pi * R) := by
  let w : Euc (N + 1) := WithLp.toLp 2 (fun i : Fin (N + 1) ↦ if i.1 = 1 then (1 : ℝ) else 0)
  have h1lt : (1 : ℕ) < N + 1 := by omega
  have hw : ‖w‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]
    have hsum : ∑ i : Fin (N + 1), w i ^ 2 = (1 : ℝ) := by
      rw [Finset.sum_eq_single_of_mem ⟨1, h1lt⟩ (Finset.mem_univ _)]
      · simp [w]
      · intro i _ hi
        have hi1 : i.1 ≠ 1 := fun heq ↦ hi (Fin.ext heq)
        simp [w, hi1]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [hsum, Real.sqrt_one]
  have hwe : ⟪w, northPoleVec N⟫ = 0 := by
    rw [inner_right_northPoleVec]
    simp [w]
  have hxN_val : (⟨spindleNorthPole N R hR⟩ : SpindleSphere N Λ R).toRound.val =
      R • (Real.cos 0 • northPoleVec N + Real.sin 0 • w) := by
    rw [Real.cos_zero, one_smul, Real.sin_zero, zero_smul, add_zero]
    rfl
  have hxS_val : (⟨spindleSouthPole N R hR⟩ : SpindleSphere N Λ R).toRound.val =
      R • (Real.cos Real.pi • northPoleVec N + Real.sin Real.pi • w) := by
    rw [Real.cos_pi, Real.sin_pi, zero_smul, add_zero, neg_one_smul, smul_neg]
    rfl
  have hmer := spindle_dist_meridian_eq hN hΛ hR hw hwe ⟨le_rfl, Real.pi_pos.le⟩
    ⟨Real.pi_pos.le, le_rfl⟩ ⟨spindleNorthPole N R hR⟩ ⟨spindleSouthPole N R hR⟩
    hxN_val hxS_val
  have hround_NS : dist (spindleNorthPole N R hR) (spindleSouthPole N R hR) = Real.pi * R := by
    rw [RoundSphere.dist_eq_mul_arccos hR, sub_zero, sub_zero, hxN_val, hxS_val]
    simp [smul_smul, inv_mul_cancel₀ hR.ne', norm_northPoleVec, Real.arccos_neg_one,
      mul_comm R Real.pi]
  rw [hmer, hround_NS]

/-- Finite net carrier `D.NetCarrier` equipped with the anisotropic spindle-sphere metric `d_g`. -/
structure SpindleNetCarrier {N : ℕ} {Λ R : ℝ}
    {M : TauCeti.MetricMeasureSpace (RoundSphere N 0 R)}
    [IsFiniteMeasure M.reference] (D : VoronoiDiscretization M) where
  toNet : D.NetCarrier

@[ext]
theorem SpindleNetCarrier.ext {N : ℕ} {Λ R : ℝ}
    {M : TauCeti.MetricMeasureSpace (RoundSphere N 0 R)}
    [IsFiniteMeasure M.reference] {D : VoronoiDiscretization M}
    {x y : SpindleNetCarrier (Λ := Λ) D} (h : x.toNet = y.toNet) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact h

instance instMetricSpaceSpindleNetCarrier (Λ : ℝ) {N : ℕ} {R : ℝ}
    {M : TauCeti.MetricMeasureSpace (RoundSphere N 0 R)}
    [IsFiniteMeasure M.reference] (D : VoronoiDiscretization M) :
    MetricSpace (SpindleNetCarrier (Λ := Λ) D) where
  dist x y := dist (⟨x.toNet.val⟩ : SpindleSphere N Λ R) ⟨y.toNet.val⟩
  dist_self _ := dist_self _
  dist_comm _ _ := dist_comm _ _
  dist_triangle _ _ _ := dist_triangle _ _ _
  eq_of_dist_eq_zero h :=
    SpindleNetCarrier.ext (Subtype.ext (congrArg SpindleSphere.toRound (eq_of_dist_eq_zero h)))

instance instFintypeSpindleNetCarrier (Λ : ℝ) {N : ℕ} {R : ℝ}
    {M : TauCeti.MetricMeasureSpace (RoundSphere N 0 R)}
    [IsFiniteMeasure M.reference] (D : VoronoiDiscretization M) :
    Fintype (SpindleNetCarrier (Λ := Λ) D) :=
  Fintype.ofEquiv D.NetCarrier
    { toFun := fun a ↦ ⟨a⟩
      invFun := SpindleNetCarrier.toNet
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance instMeasurableSpaceSpindleNetCarrier (Λ : ℝ) {N : ℕ} {R : ℝ}
    {M : TauCeti.MetricMeasureSpace (RoundSphere N 0 R)}
    [IsFiniteMeasure M.reference] (D : VoronoiDiscretization M) :
    MeasurableSpace (SpindleNetCarrier (Λ := Λ) D) :=
  borel (SpindleNetCarrier (Λ := Λ) D)

instance instBorelSpaceSpindleNetCarrier (Λ : ℝ) {N : ℕ} {R : ℝ}
    {M : TauCeti.MetricMeasureSpace (RoundSphere N 0 R)}
    [IsFiniteMeasure M.reference] (D : VoronoiDiscretization M) :
    BorelSpace (SpindleNetCarrier (Λ := Λ) D) :=
  ⟨rfl⟩

/-- Bi-Lipschitz homeomorphism `D.NetCarrier ≃ₜ SpindleNetCarrier D`. -/
def spindleNetHomeo (Λ : ℝ) {N : ℕ} {R : ℝ}
    {M : TauCeti.MetricMeasureSpace (RoundSphere N 0 R)}
    [IsFiniteMeasure M.reference] (D : VoronoiDiscretization M) :
    D.NetCarrier ≃ₜ SpindleNetCarrier (Λ := Λ) D where
  toFun a := ⟨a⟩
  invFun x := x.toNet
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    (LipschitzWith.of_dist_le_mul (K := ⟨max Λ 1, zero_le_one.trans (le_max_right Λ 1)⟩)
      fun a b ↦ spindle_dist_le_max_round_dist N Λ R ⟨a.val⟩ ⟨b.val⟩).continuous
  continuous_invFun :=
    (LipschitzWith.of_dist_le_mul (K := ⟨1, zero_le_one⟩) fun x y ↦ by
      change dist x.toNet.val y.toNet.val ≤ (1 : ℝ) * dist x y
      rw [one_mul]
      exact round_dist_le_spindle_dist N Λ R ⟨x.toNet.val⟩ ⟨y.toNet.val⟩).continuous

instance instCompactSpaceSpindleNetCarrier (Λ : ℝ) {N : ℕ} {R : ℝ}
    {M : TauCeti.MetricMeasureSpace (RoundSphere N 0 R)}
    [IsFiniteMeasure M.reference] (D : VoronoiDiscretization M) :
    CompactSpace (SpindleNetCarrier (Λ := Λ) D) :=
  ⟨Set.finite_univ.isCompact⟩

instance instCompleteSpaceSpindleNetCarrier (Λ : ℝ) {N : ℕ} {R : ℝ}
    {M : TauCeti.MetricMeasureSpace (RoundSphere N 0 R)}
    [IsFiniteMeasure M.reference] (D : VoronoiDiscretization M) :
    CompleteSpace (SpindleNetCarrier (Λ := Λ) D) :=
  completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete

instance instBoundedSpaceSpindleNetCarrier (Λ : ℝ) {N : ℕ} {R : ℝ}
    {M : TauCeti.MetricMeasureSpace (RoundSphere N 0 R)}
    [IsFiniteMeasure M.reference] (D : VoronoiDiscretization M) :
    BoundedSpace (SpindleNetCarrier (Λ := Λ) D) :=
  ⟨isCompact_univ.isBounded⟩

instance instSecondCountableSpindleNetCarrier (Λ : ℝ) {N : ℕ} {R : ℝ}
    {M : TauCeti.MetricMeasureSpace (RoundSphere N 0 R)}
    [IsFiniteMeasure M.reference] (D : VoronoiDiscretization M) :
    SecondCountableTopology (SpindleNetCarrier (Λ := Λ) D) :=
  (spindleNetHomeo Λ D).symm.isEmbedding.secondCountableTopology

/-- Finite Voronoi metric-measure space $(V_\varepsilon, d_g, m_\varepsilon)$. -/
def spindleNetMMS (Λ : ℝ) {N : ℕ} {R : ℝ}
    {M : TauCeti.MetricMeasureSpace (RoundSphere N 0 R)}
    [IsFiniteMeasure M.reference] (D : VoronoiDiscretization M) :
    TauCeti.MetricMeasureSpace (SpindleNetCarrier (Λ := Λ) D) where
  reference := D.discreteMMS.reference.map (spindleNetHomeo Λ D)
  finite_bounded _ _ := measure_lt_top _ _

theorem isProbabilityMeasure_spindleNetMMS (Λ : ℝ) {N : ℕ} {R : ℝ}
    (M : TauCeti.MetricMeasureSpace (RoundSphere N 0 R))
    [IsProbabilityMeasure M.reference] (D : VoronoiDiscretization M) :
    IsProbabilityMeasure (spindleNetMMS Λ D).reference := by
  refine ⟨?_⟩
  have h1 : (spindleNetMMS Λ D).reference Set.univ = D.discreteMMS.reference Set.univ := by
    rw [spindleNetMMS, Measure.map_apply (spindleNetHomeo Λ D).continuous.measurable
      MeasurableSet.univ, preimage_univ]
  have h2 : D.discreteMMS.reference Set.univ = M.reference Set.univ := by
    rw [VoronoiDiscretization.discreteMMS, TauCeti.MetricMeasureSpace.reference_ofFinite,
      VoronoiDiscretization.discreteMeasure,
      VoronoiDiscretization.measure_finset_sum_apply]
    simp only [smul_apply, MeasurableSet.univ, Measure.dirac_apply', indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one, VoronoiDiscretization.cellMass]
    rw [← measure_biUnion_finset (D.pairwise_disjoint_cell.set_pairwise _)
      (fun i _ ↦ D.measurableSet_cell i)]
    simp only [Finset.mem_univ, iUnion_true, D.iUnion_cell]
  rw [h1, h2, measure_univ]

theorem support_spindleNetMMS_eq_univ (Λ : ℝ) {N : ℕ} {R : ℝ}
    (M : TauCeti.MetricMeasureSpace (RoundSphere N 0 R))
    [IsFiniteMeasure M.reference] [M.reference.IsOpenPosMeasure]
    (D : VoronoiDiscretization M) :
    (spindleNetMMS Λ D).support = Set.univ := by
  rw [TauCeti.MetricMeasureSpace.support_def]
  ext y
  simp only [mem_univ, iff_true, Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨O, hOU, hOopen, hyO⟩ := _root_.mem_nhds_iff.mp hU
  have hmap : (spindleNetMMS Λ D).reference O =
      D.discreteMMS.reference ((spindleNetHomeo Λ D) ⁻¹' O) := by
    rw [spindleNetMMS, Measure.map_apply (spindleNetHomeo Λ D).continuous.measurable
      hOopen.measurableSet]
  have hmem : (spindleNetHomeo Λ D).symm y ∈ (spindleNetHomeo Λ D) ⁻¹' O := by
    simpa [mem_preimage] using hyO
  have hopen_pre : IsOpen ((spindleNetHomeo Λ D) ⁻¹' O) :=
    hOopen.preimage (spindleNetHomeo Λ D).continuous
  have hy_supp : (spindleNetHomeo Λ D).symm y ∈ D.discreteMMS.reference.support := by
    rw [← TauCeti.MetricMeasureSpace.support_def, D.support_discreteMMS_eq_univ]
    exact mem_univ _
  rw [Measure.mem_support_iff_forall] at hy_supp
  have hpos := hy_supp ((spindleNetHomeo Λ D) ⁻¹' O) (hopen_pre.mem_nhds hmem)
  rw [← hmap] at hpos
  exact lt_of_lt_of_le hpos (measure_mono hOU)

private theorem isOpenPosMeasure_spindleRoundProb (N : ℕ) {R : ℝ} (hR : 0 < R) :
    (spindleRoundProbMMS N R hR).reference.IsOpenPosMeasure := by
  refine ⟨fun U hUo hUne ↦ ?_⟩
  have hvol : 0 < R ^ N * TauCeti.roundSphereVolume N :=
    mul_pos (pow_pos hR N) (TauCeti.roundSphereVolume_pos N)
  have hpos : ENNReal.ofReal (R ^ N * TauCeti.roundSphereVolume N)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr hvol)).ne'
  have := isOpenPosMeasure_roundSphereMeasure N 0 hR
  have hpos_m : roundSphereMeasure N 0 R U ≠ 0 :=
    (hUo.measure_pos (roundSphereMeasure N 0 R) hUne).ne'
  change spindleRoundProbMeasure N R U ≠ 0
  rw [spindleRoundProbMeasure, smul_apply, smul_eq_mul]
  exact mul_ne_zero hpos hpos_m

private theorem exists_spindleVoronoiDisc (N : ℕ) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ D : VoronoiDiscretization (spindleRoundProbMMS N R hR),
      D.radius = ε ∧
      spindleNorthPole N R hR ∈ Set.range D.pts ∧
      spindleSouthPole N R hR ∈ Set.range D.pts := by
  classical
  have hcov : ∃ t : Finset (RoundSphere N 0 R),
      Set.univ ⊆ ⋃ c ∈ t, Metric.ball c ε :=
    isCompact_univ.elim_finite_subcover (fun c : RoundSphere N 0 R ↦ Metric.ball c ε)
      (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hε⟩)
  obtain ⟨t, ht⟩ := hcov
  let S : Finset (RoundSphere N 0 R) :=
    insert (spindleNorthPole N R hR) (insert (spindleSouthPole N R hR) t)
  have hN_in_S : spindleNorthPole N R hR ∈ S := Finset.mem_insert_self _ _
  have hS_in_S : spindleSouthPole N R hR ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hk_pos : 0 < S.card := Finset.card_pos.mpr ⟨_, hN_in_S⟩
  let e_fin : Fin S.card ≃ S := S.equivFin.symm
  let pts : Fin S.card ↪ RoundSphere N 0 R :=
    e_fin.toEmbedding.trans (Function.Embedding.subtype _)
  let D : VoronoiDiscretization (spindleRoundProbMMS N R hR) :=
    { k := S.card
      hk := hk_pos
      pts := pts
      radius := ε
      radius_nonneg := hε.le
      dist_le_radius := by
        intro i x hx
        have hx_cov := ht (mem_univ x)
        simp only [mem_iUnion, exists_prop] at hx_cov
        obtain ⟨c, hc_t, hxc⟩ := hx_cov
        have hc_S : c ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hc_t)
        let j : Fin S.card := S.equivFin ⟨c, hc_S⟩
        have hj_eq : pts j = c := by simp [pts, e_fin, j]
        have hmin := hx.1 j
        rw [dist_comm]
        exact hmin.trans (by rw [hj_eq]; exact (Metric.mem_ball.mp hxc).le) }
  have hN_range : spindleNorthPole N R hR ∈ Set.range D.pts := by
    refine ⟨S.equivFin ⟨spindleNorthPole N R hR, hN_in_S⟩, ?_⟩
    simp [D, pts, e_fin]
  have hS_range : spindleSouthPole N R hR ∈ Set.range D.pts := by
    refine ⟨S.equivFin ⟨spindleSouthPole N R hR, hS_in_S⟩, ?_⟩
    simp [D, pts, e_fin]
  exact ⟨D, rfl, hN_range, hS_range⟩

/-- **Part (3) (Finite Voronoi Discretizations for $h > 0$)**: For any integer $N \ge 2$ and
$\varepsilon > 0$ satisfying $4 \Lambda \varepsilon \le h$ and
$8 \Lambda^2 \varepsilon (\pi \sqrt{(N-1)/K} + h) \le h^2$, there exists a finite Voronoi
discretization of $S^N(0, R_\varepsilon)$ containing both poles with covering radius
$\le \varepsilon$ whose warped metric $d_g$ yields a finite probability space obeying strong
and weak $(\Lambda, h)\text{-CD}(K, N)$ and $(\Lambda, h)\text{-Curv} \ge K$ with exact diameter
$\Lambda(\pi \sqrt{(N-1)/K} + h - 4\varepsilon)$. -/
theorem spindleVoronoi_sharpness {N : ℕ} (hN : 2 ≤ N) {Λ h K ε : ℝ}
    (hΛ : 1 ≤ Λ) (hh : 0 < h) (hK : 0 < K) (hε : 0 < ε) (h4Λε : 4 * Λ * ε ≤ h)
    (hquad : 8 * Λ ^ 2 * ε * (Real.pi * Real.sqrt (((N : ℝ) - 1) / K) + h) ≤ h ^ 2) :
    let R_ε := Real.sqrt (((N : ℝ) - 1) / K) + (h - 4 * ε) / Real.pi
    ∃ (hR_ε : 0 < R_ε)
      (D : VoronoiDiscretization (spindleRoundProbMMS N R_ε hR_ε)),
      D.radius ≤ ε ∧
      spindleNorthPole N R_ε hR_ε ∈ Set.range D.pts ∧
      spindleSouthPole N R_ε hR_ε ∈ Set.range D.pts ∧
      IsProbabilityMeasure (spindleNetMMS Λ D).reference ∧
      (spindleNetMMS Λ D).support = Set.univ ∧
      RoughLambdaCDsGen (spindleNetMMS Λ D) Λ h K (N : ℝ) ∧
      RoughLambdaCDGen (spindleNetMMS Λ D) Λ h K (N : ℝ) ∧
      RoughLambdaCurv (spindleNetMMS Λ D) Λ h K ∧
      RoughLambdaCurvP2 (spindleNetMMS Λ D) Λ h K ∧
      Metric.diam (Set.univ : Set (SpindleNetCarrier (Λ := Λ) D)) =
        Λ * (Real.pi * Real.sqrt (((N : ℝ) - 1) / K) + h - 4 * ε) := by
  intro R_ε
  have h8 : 8 * ε < h := spindle_eps_eight_lt_h hN hΛ hK hh hε hquad
  have hNm1 : 0 < (N : ℝ) - 1 := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hR_ε : 0 < R_ε := by
    have hs : 0 < Real.sqrt (((N : ℝ) - 1) / K) := Real.sqrt_pos.mpr (div_pos hNm1 hK)
    have hh' : 0 ≤ (h - 4 * ε) / Real.pi := div_nonneg (by linarith) Real.pi_pos.le
    exact add_pos_of_pos_of_nonneg hs hh'
  obtain ⟨D, hD_rad, hN_range, hS_range⟩ := exists_spindleVoronoiDisc N hR_ε hε
  let M_round := spindleRoundProbMMS N R_ε hR_ε
  have : IsProbabilityMeasure M_round.reference := isProbabilityMeasure_spindleRoundProb N hR_ε
  have : M_round.reference.IsOpenPosMeasure := isOpenPosMeasure_spindleRoundProb N hR_ε
  have hN1 : 1 ≤ N := by omega
  have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hK_R : 0 < ((N : ℝ) - 1) / R_ε ^ 2 := div_pos hNm1 (sq_pos_of_pos hR_ε)
  have hvol : 0 < R_ε ^ N * TauCeti.roundSphereVolume N :=
    mul_pos (pow_pos hR_ε N) (TauCeti.roundSphereVolume_pos N)
  have hE_prob : HomotheticMMSEquiv (SphereMMS N 0 R_ε hR_ε) M_round 1
      (R_ε ^ N * TauCeti.roundSphereVolume N)⁻¹ :=
    { equiv := Equiv.refl _
      hr := one_pos
      hc := inv_pos.mpr hvol
      dist_map := fun _ _ ↦ (one_mul _).symm
      reference_eq := by
        simp [SphereMMS, M_round, spindleRoundProbMMS, spindleRoundProbMeasure, Measure.map_id] }
  have hCD_sphere := sphere_curvatureDimension hN1 (0 : Euc (N + 1)) hR_ε
  have hCD_prob : M_round.CurvatureDimension (((N : ℝ) - 1) / R_ε ^ 2) N := by
    simpa [one_pow, div_one] using hE_prob.curvatureDimension hN_real hCD_sphere
  have hCDinf_prob : M_round.CurvatureDimensionInfinity (((N : ℝ) - 1) / R_ε ^ 2) :=
    curvatureDimensionInfinity_of_curvatureDimension M_round
      (support_spindleRoundProb_eq_univ N hR_ε) hN_real hCD_prob
  have hCD_disc := roughCD_of_voronoiDiscretization hN_real hCD_prob D (by rw [hD_rad])
  have hCurv_disc := thm_BS_Stability M_round (h := 4 * ε) (by positivity) hCDinf_prob D
    (by rw [hD_rad]; linarith)
  have hdiam_net : Metric.diam (Set.univ : Set D.NetCarrier) ≤ Real.pi * R_ε :=
    Metric.diam_le_of_forall_dist_le (mul_pos Real.pi_pos hR_ε).le fun a _ b _ ↦
      (RoundSphere.dist_le_pi_mul_radius hR_ε.le a.val b.val).trans_eq (mul_comm R_ε Real.pi)
  let h_s := Real.sqrt (2 * (Real.pi * R_ε) * (4 * ε))
  have hh_s : 0 ≤ h_s := Real.sqrt_nonneg _
  have h2Dh : 2 * (Real.pi * R_ε) * (4 * ε) ≤ h_s ^ 2 :=
    (Real.sq_sqrt (by positivity)).ge
  have hΛhs : Λ * h_s ≤ h := by
    have hsq_in : Λ ^ 2 * (8 * Real.pi * R_ε * ε) ≤ h ^ 2 :=
      spindle_strong_eps_sq_le hN hK hε hquad
    have hsq_eq : (Λ * h_s) ^ 2 ≤ h ^ 2 := by
      have hsq : h_s ^ 2 = 8 * Real.pi * R_ε * ε := by
        dsimp [h_s]
        rw [Real.sq_sqrt (by positivity)]
        ring
      calc (Λ * h_s) ^ 2 = Λ ^ 2 * h_s ^ 2 := by ring
        _ = Λ ^ 2 * (8 * Real.pi * R_ε * ε) := by rw [hsq]
        _ ≤ h ^ 2 := hsq_in
    nlinarith [mul_nonneg (zero_lt_one.trans_le hΛ).le hh_s, hh]
  have hΛ0 : 0 < Λ := zero_lt_one.trans_le hΛ
  have hθ : ∀ x₁ x₂ : D.NetCarrier,
      Real.sqrt K * max (Λ⁻¹ * dist (spindleNetHomeo Λ D x₁) (spindleNetHomeo Λ D x₂) - h) 0 ≤
      Real.sqrt (((N : ℝ) - 1) / R_ε ^ 2) * max (dist x₁ x₂ - 4 * ε) 0 := by
    intro x₁ x₂
    have hup : dist (spindleNetHomeo Λ D x₁) (spindleNetHomeo Λ D x₂) ≤ Λ * dist x₁ x₂ :=
      spindle_dist_le_mul_round_dist hN hΛ hR_ε ⟨x₁.val⟩ ⟨x₂.val⟩
    have h1 : Λ⁻¹ * dist (spindleNetHomeo Λ D x₁) (spindleNetHomeo Λ D x₂) ≤ dist x₁ x₂ := by
      calc Λ⁻¹ * dist (spindleNetHomeo Λ D x₁) (spindleNetHomeo Λ D x₂)
          ≤ Λ⁻¹ * (Λ * dist x₁ x₂) :=
            mul_le_mul_of_nonneg_left hup (inv_nonneg.mpr hΛ0.le)
        _ = dist x₁ x₂ := by rw [← mul_assoc, inv_mul_cancel₀ hΛ0.ne', one_mul]
    have h2 : max (Λ⁻¹ * dist (spindleNetHomeo Λ D x₁) (spindleNetHomeo Λ D x₂) - h) 0 ≤
        max (dist x₁ x₂ - h) 0 :=
      max_le_max (sub_le_sub_right h1 h) le_rfl
    have h3 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg K)
    have hpi_bd : dist x₁ x₂ ≤ Real.pi * R_ε :=
      (RoundSphere.dist_le_pi_mul_radius hR_ε.le x₁.val x₂.val).trans_eq (mul_comm R_ε Real.pi)
    exact h3.trans (spindle_eps_distortion_comparison hN hK hε h8 rfl dist_nonneg hpi_bd)
  have hCD_res := roughLambdaCD_of_roughCD_bilip
    D.discreteMMS (spindleNetMMS Λ D) (spindleNetHomeo Λ D) rfl
    hΛ (by positivity) hh_s hh.le (by linarith [h4Λε]) hΛhs
    hK hK_R hN_real (mul_pos Real.pi_pos hR_ε).le hdiam_net h2Dh
    (fun x₁ x₂ ↦ round_dist_le_spindle_dist N Λ R_ε ⟨x₁.val⟩ ⟨x₂.val⟩)
    (fun x₁ x₂ ↦ spindle_dist_le_mul_round_dist hN hΛ hR_ε ⟨x₁.val⟩ ⟨x₂.val⟩)
    hθ hCD_disc
  have hCurv_res := roughLambdaCurv_of_roughCurv_bilip
    D.discreteMMS (spindleNetMMS Λ D) (spindleNetHomeo Λ D) rfl
    hΛ (by positivity) hh.le (by linarith [h4Λε]) hK hK_R
    (fun x₁ x₂ ↦ round_dist_le_spindle_dist N Λ R_ε ⟨x₁.val⟩ ⟨x₂.val⟩)
    (fun x₁ x₂ ↦ spindle_dist_le_mul_round_dist hN hΛ hR_ε ⟨x₁.val⟩ ⟨x₂.val⟩)
    hθ hCurv_disc
  have hpiR : Real.pi * R_ε = Real.pi * Real.sqrt (((N : ℝ) - 1) / K) + h - 4 * ε := by
    dsimp [R_ε]; field_simp [Real.pi_pos.ne']; ring
  have hdiam_eq : Metric.diam (Set.univ : Set (SpindleNetCarrier (Λ := Λ) D)) =
      Λ * (Real.pi * Real.sqrt (((N : ℝ) - 1) / K) + h - 4 * ε) := by
    rw [← hpiR]
    refine le_antisymm ?_ ?_
    · refine Metric.diam_le_of_forall_dist_le (by positivity) fun x _ y _ ↦ ?_
      change dist (⟨x.toNet.val⟩ : SpindleSphere N Λ R_ε) ⟨y.toNet.val⟩ ≤ _
      have h1 := spindle_dist_le_mul_round_dist hN hΛ hR_ε ⟨x.toNet.val⟩ ⟨y.toNet.val⟩
      have h2 : dist x.toNet.val y.toNet.val ≤ Real.pi * R_ε :=
        (RoundSphere.dist_le_pi_mul_radius hR_ε.le x.toNet.val y.toNet.val).trans_eq
          (mul_comm R_ε Real.pi)
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hΛ0.le)
    · let xN : SpindleNetCarrier (Λ := Λ) D := ⟨⟨spindleNorthPole N R_ε hR_ε, hN_range⟩⟩
      let xS : SpindleNetCarrier (Λ := Λ) D := ⟨⟨spindleSouthPole N R_ε hR_ε, hS_range⟩⟩
      have hmer : dist xN xS = Λ * (Real.pi * R_ε) := by
        change dist (⟨spindleNorthPole N R_ε hR_ε⟩ : SpindleSphere N Λ R_ε)
          ⟨spindleSouthPole N R_ε hR_ε⟩ = _
        exact spindle_dist_poles_eq hN hΛ hR_ε
      exact hmer.symm.trans_le
        (Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ (mem_univ xN) (mem_univ xS))
  exact ⟨hR_ε, D, hD_rad.le, hN_range, hS_range,
    isProbabilityMeasure_spindleNetMMS Λ M_round D,
    support_spindleNetMMS_eq_univ Λ M_round D,
    hCD_res.1, hCD_res.2, hCurv_res.1, hCurv_res.2, hdiam_eq⟩

end Part3VoronoiDiscretizations

/-! ### 6. Master Theorem 9: Sharpness of Rough Bonnet–Myers -/

/-- **Theorem 9 (Sharpness of Rough Bonnet–Myers)** (`thm:spindle-bonnet-myers-sharpness`):
For all $\Lambda \ge 1$, $h \ge 0$, and $K > 0$:
1. At $N = 1$, equality holds with $\operatorname{diam}(X) = \Lambda h$ (on a singleton for $h = 0$
   and on $[0, \Lambda h]$ with normalized Lebesgue measure for $h > 0$).
2. At every integer $N \ge 2$, the anisotropic spindle-sphere $(S^N(0, R), d_g, m_S)$ with
   $R = \sqrt{(N-1)/K} + h/\pi$ obeys strong and weak $(\Lambda, h)\text{-CD}(K, N)$ and
   $(\Lambda, h)\text{-Curv} \ge K$, attains $d_g = d_1$ on the equator and $d_g = \Lambda d_1$
   on every meridian, and attains
   $\operatorname{diam}(S^N(0, R), d_g) = \Lambda(\pi\sqrt{(N-1)/K} + h)$.
3. For $h > 0$ and every integer $N \ge 2$, finite Voronoi discretizations
   $(V_\varepsilon, d_g, m_\varepsilon)$ of $S^N(0, R_\varepsilon)$ containing both poles satisfy
   strong and weak $(\Lambda, h)\text{-CD}(K, N)$ and $(\Lambda, h)\text{-Curv} \ge K$ with
   diameter $\Lambda(\pi\sqrt{(N-1)/K} + h - 4\varepsilon) \to \Lambda(\pi\sqrt{(N-1)/K} + h)$
   as $\varepsilon \to 0^+$. -/
theorem thm_spindle_bonnet_myers_sharpness
    {Λ h K : ℝ} (hΛ : 1 ≤ Λ) (hh : 0 ≤ h) (hK : 0 < K) :
    (h = 0 →
      RoughLambdaCDsGen SpindleSingletonMMS Λ h K 1 ∧
      RoughLambdaCDGen SpindleSingletonMMS Λ h K 1 ∧
      RoughLambdaCurv SpindleSingletonMMS Λ h K ∧
      RoughLambdaCurvP2 SpindleSingletonMMS Λ h K ∧
      Metric.diam (Set.univ : Set PUnit) = Λ * h) ∧
    (0 < h →
      IsProbabilityMeasure (SpindleIntervalMMS Λ h).reference ∧
      (SpindleIntervalMMS Λ h).support = Set.univ ∧
      RoughLambdaCDsGen (SpindleIntervalMMS Λ h) Λ h K 1 ∧
      RoughLambdaCDGen (SpindleIntervalMMS Λ h) Λ h K 1 ∧
      RoughLambdaCurv (SpindleIntervalMMS Λ h) Λ h K ∧
      RoughLambdaCurvP2 (SpindleIntervalMMS Λ h) Λ h K ∧
      Metric.diam (Set.univ : Set (Icc (0 : ℝ) (Λ * h))) = Λ * h) ∧
    (∀ (N : ℕ), 2 ≤ N →
      let R := Real.sqrt (((N : ℝ) - 1) / K) + h / Real.pi
      ∃ (hR : 0 < R),
        (∀ x y : SpindleSphere N Λ R,
          dist x.toRound y.toRound ≤ dist x y ∧
          dist x y ≤ Λ * dist x.toRound y.toRound) ∧
        (∀ x y : SpindleSphere N Λ R,
          ⟪x.toRound.val, northPoleVec N⟫ = 0 →
          ⟪y.toRound.val, northPoleVec N⟫ = 0 →
          dist x y = dist x.toRound y.toRound) ∧
        (∀ (w : Euc (N + 1)), ‖w‖ = 1 → ⟪w, northPoleVec N⟫ = 0 →
          ∀ α β : ℝ, α ∈ Icc (0 : ℝ) Real.pi → β ∈ Icc (0 : ℝ) Real.pi →
          ∀ x y : SpindleSphere N Λ R,
          x.toRound.val = R • (Real.cos α • northPoleVec N + Real.sin α • w) →
          y.toRound.val = R • (Real.cos β • northPoleVec N + Real.sin β • w) →
          dist x y = Λ * dist x.toRound y.toRound) ∧
        RoughLambdaCDsGen (spindleSphereMMS N Λ R hR) Λ h K (N : ℝ) ∧
        RoughLambdaCDGen (spindleSphereMMS N Λ R hR) Λ h K (N : ℝ) ∧
        RoughLambdaCurv (spindleSphereMMS N Λ R hR) Λ h K ∧
        RoughLambdaCurvP2 (spindleSphereMMS N Λ R hR) Λ h K ∧
        Metric.diam (Set.univ : Set (SpindleSphere N Λ R)) =
          Λ * (Real.pi * Real.sqrt (((N : ℝ) - 1) / K) + h)) ∧
    (0 < h → ∀ (N : ℕ), 2 ≤ N →
      (∀ ε : ℝ, 0 < ε → 4 * Λ * ε ≤ h →
        8 * Λ ^ 2 * ε * (Real.pi * Real.sqrt (((N : ℝ) - 1) / K) + h) ≤ h ^ 2 →
        let R_ε := Real.sqrt (((N : ℝ) - 1) / K) + (h - 4 * ε) / Real.pi
        ∃ (hR_ε : 0 < R_ε)
          (D : VoronoiDiscretization (spindleRoundProbMMS N R_ε hR_ε)),
          D.radius ≤ ε ∧
          spindleNorthPole N R_ε hR_ε ∈ Set.range D.pts ∧
          spindleSouthPole N R_ε hR_ε ∈ Set.range D.pts ∧
          IsProbabilityMeasure (spindleNetMMS Λ D).reference ∧
          (spindleNetMMS Λ D).support = Set.univ ∧
          RoughLambdaCDsGen (spindleNetMMS Λ D) Λ h K (N : ℝ) ∧
          RoughLambdaCDGen (spindleNetMMS Λ D) Λ h K (N : ℝ) ∧
          RoughLambdaCurv (spindleNetMMS Λ D) Λ h K ∧
          RoughLambdaCurvP2 (spindleNetMMS Λ D) Λ h K ∧
          Metric.diam (Set.univ : Set (SpindleNetCarrier (Λ := Λ) D)) =
            Λ * (Real.pi * Real.sqrt (((N : ℝ) - 1) / K) + h - 4 * ε)) ∧
      Filter.Tendsto
        (fun ε : ℝ ↦ Λ * (Real.pi * Real.sqrt (((N : ℝ) - 1) / K) + h - 4 * ε))
        (nhdsWithin 0 (Ioi 0))
        (nhds (Λ * (Real.pi * Real.sqrt (((N : ℝ) - 1) / K) + h)))) := by
  refine ⟨fun hh0 ↦ ?_, fun hh_pos ↦ ?_, fun N hN ↦ ?_,
    fun hh_pos N hN ↦ ⟨fun ε hε h4 hq ↦ spindleVoronoi_sharpness hN hΛ hh_pos hK hε h4 hq, ?_⟩⟩
  · subst hh0
    exact spindleSingleton_sharpness hΛ hK
  · have : IsProbabilityMeasure (SpindleIntervalMMS Λ h).reference :=
      isProbabilityMeasure_spindleInterval (zero_lt_one.trans_le hΛ) hh_pos
    have hsp := spindleInterval_sharpness hΛ hh_pos hK
    exact ⟨this, spindleInterval_support_eq_univ (zero_lt_one.trans_le hΛ) hh_pos, hsp⟩
  · intro R
    have hNm1 : 0 < (N : ℝ) - 1 := by
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    have hR : 0 < R := add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (div_pos hNm1 hK))
      (div_nonneg hh Real.pi_pos.le)
    have hsp := spindleSphere_sharpness hN hΛ hh hK
    refine ⟨hR, fun x y ↦ ⟨round_dist_le_spindle_dist N Λ R x y,
      spindle_dist_le_mul_round_dist hN hΛ hR x y⟩,
      fun x y hx hy ↦ spindle_dist_equator_eq hN hΛ hR x y hx hy,
      fun w hw hwe α β hα hβ x y hx hy ↦
        spindle_dist_meridian_eq hN hΛ hR hw hwe hα hβ x y hx hy, hsp⟩
  · have hcont : Continuous fun ε : ℝ ↦
        Λ * (Real.pi * Real.sqrt (((N : ℝ) - 1) / K) + h - 4 * ε) :=
      continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))
    simpa only [mul_zero, sub_zero] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

end RoughRicciPolytopes

end


