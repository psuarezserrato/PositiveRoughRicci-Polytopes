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

public import RoughRicciPolytopes.BoundaryRoughCD.GnomonicHemisphereCD
public import RoughRicciPolytopes.RoughTransport.V7AuditCompletions
public import RoughRicciPolytopes.Spectral.HypercubeSpectralLoss
public import RoughRicciPolytopes.SphereCD.CircleCD
import RoughRicciPolytopes.Curvature.NonnegPolytopalGraphs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Quantile.Geodesic
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Distributions.Gaussian.Quantile
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.MeasureTheory.OptimalTransport.Gluing
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.BoltzmannEntropy
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.DisplacementConvexity
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Transfer and Local-to-Global Bonnet–Myers No-Go Results (Remarks 4 & 5)

This module formalizes Remarks 4 and 5 of `PositiveRoughRicciPolytopes-2026.tex` (L1143–1185):

1. **Remark 4 (`rem_transfer_bonnet_myers_nogo`)**:
   - Universal $\alpha$-cancellation under continuum $\mathsf{CD}(K_1, N)$ and bi-Lipschitz
     rough transfer;
   - Radial and gnomonic comparison against the Cauchy planar-slice combinatorial bound
     $\pi \varsigma R_{\mathrm{out}} / \ell_{\min}$;
   - Planar $C^2$ support-function ODE $h_\Gamma'' + h_\Gamma \le \kappa_0^{-1} \implies
     h_\Gamma \le \kappa_0^{-1}$ ($R_{\mathrm{out}}(\Sigma) \le \kappa_0^{-1}$);
   - Flat-facet Sturm stability $K(\Sigma_n) \to 0$ on approximations of polytope boundaries.
2. **Remark 5 (`rem_local_to_global_nogo`)**:
   - $1\mathrm{D}$ Gaussian quantile Talagrand transfer $d_W(\nu, m_B)^2 \le (4/\pi) R^2
     \operatorname{Ent}(\nu \mid m_B)$ on $B = [-R, R]$ ($R \ge h/2 > 0$);
   - Positive $h\text{-}\mathrm{Curv} \ge \pi h^2 / (16 R^4)$ and strong
     $h\text{-}\mathsf{CD}^s(3 h^6 / (16384 \pi R^8), N)$ ($N \ge 2$) on $B = [-R, R]$;
   - Unbounded-diameter local positive rough curvature on $S^1(0, R_{\mathrm{big}})$, long
     cycles $C_n$ ($h > 2$), and explicit convex $3$-polytopal prisms $P_L \subset \mathbb{R}^3$
     ($G(P_L) \cong C_4 \times \{0, \dots, L\}$, $\Delta(P_L) = L + 2 \to \infty$) carrying
     uniform local $(\sqrt{2}, h)\text{-}\mathrm{Curv}$ independently of $L$;
   - Universal phase transition $\Lambda h < 1 \implies K \le 0$ on connected unweighted finite
     graphs $(V, d_G, m_{\mathrm{unif}})$ ($|V| \ge 2$).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter AffineSubspace
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Topology

namespace RoughRicciPolytopes

/-! ### 1. Algebraic Helper Lemmas (`T0`) -/

-- tier: T0
theorem nogo_alpha_cancel_eq {α β K₁ h₁ N : ℝ} (hα : 0 < α) (hK₁ : 0 < K₁) (hN : 1 < N) :
    (β / α) * (Real.pi * Real.sqrt ((N - 1) / (K₁ / α ^ 2)) + β * h₁) =
      β * Real.pi * Real.sqrt ((N - 1) / K₁) + (β ^ 2 / α) * h₁ := by
  let _ := hK₁
  have hN1 : 0 < N - 1 := sub_pos.mpr hN
  have hsq : Real.sqrt ((N - 1) / (K₁ / α ^ 2)) = α * Real.sqrt ((N - 1) / K₁) := by
    rw [div_div_eq_mul_div, mul_comm (N - 1) (α ^ 2), mul_div_assoc,
      Real.sqrt_mul (sq_nonneg α), Real.sqrt_sq hα.le]
  rw [hsq]
  have hα_ne : α ≠ 0 := hα.ne'
  field_simp [hα_ne, hK₁.ne', hN1.ne']

-- tier: T0
theorem nogo_interval_curv_alg {h R t E₀ E₁ dW : ℝ}
    (hh : 0 < h) (hR : h / 2 ≤ R) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁)
    (hdW : dW ^ 2 ≤ 8 / Real.pi * R ^ 2 * (E₀ + E₁)) :
    let α := h ^ 2 / (4 * R ^ 2)
    let K := Real.pi * h ^ 2 / (16 * R ^ 4)
    0 < α ∧ α ≤ 1 ∧ 2 * R * Real.sqrt α = h ∧
      (1 - α) * ((1 - t) * E₀ + t * E₁) ≤
        (1 - t) * E₀ + t * E₁ - K / 2 * t * (1 - t) * dW ^ 2 := by
  have hR_pos : 0 < R := by linarith
  have hα_pos : 0 < h ^ 2 / (4 * R ^ 2) := by positivity
  have hα_le : h ^ 2 / (4 * R ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith
  have hsqrt : 2 * R * Real.sqrt (h ^ 2 / (4 * R ^ 2)) = h := by
    have hdiv : h ^ 2 / (4 * R ^ 2) = (h / (2 * R)) ^ 2 := by ring
    rw [hdiv, Real.sqrt_sq (by positivity)]
    field_simp [hR_pos.ne']
  refine ⟨hα_pos, hα_le, hsqrt, ?_⟩
  have hmin1 : t * (1 - t) ≤ 1 - t := by
    have h0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    nlinarith
  have hmin2 : t * (1 - t) ≤ t := by nlinarith
  have hcomb : t * (1 - t) * (E₀ + E₁) ≤ (1 - t) * E₀ + t * E₁ := by
    have h1 := mul_le_mul_of_nonneg_right hmin1 hE₀
    have h2 := mul_le_mul_of_nonneg_right hmin2 hE₁
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hK_le : Real.pi * h ^ 2 / (16 * R ^ 4) / 2 * t * (1 - t) * dW ^ 2 ≤
      h ^ 2 / (4 * R ^ 2) * ((1 - t) * E₀ + t * E₁) := by
    have h1 : Real.pi * h ^ 2 / (16 * R ^ 4) / 2 * t * (1 - t) * dW ^ 2 ≤
        Real.pi * h ^ 2 / (16 * R ^ 4) / 2 * t * (1 - t) *
          (8 / Real.pi * R ^ 2 * (E₀ + E₁)) := by
      gcongr
    have heq : Real.pi * h ^ 2 / (16 * R ^ 4) / 2 * t * (1 - t) *
        (8 / Real.pi * R ^ 2 * (E₀ + E₁)) =
        h ^ 2 / (4 * R ^ 2) * (t * (1 - t) * (E₀ + E₁)) := by
      field_simp [hpi.ne', hR_pos.ne']
      ring
    rw [heq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hcomb hα_pos.le)
  linarith

-- tier: T0
theorem nogo_strong_cd_coeff_eq {h R N' t : ℝ} (hh : 0 < h) (hR : 0 < R) (hN' : 0 < N') :
    2 * ((Real.pi / (3 * N')) * (3 * h ^ 6 / (16384 * Real.pi * R ^ 8)) * (2 * R) ^ 2) *
        t * (1 - t) =
      (h ^ 4 / (64 * R ^ 4)) * (h ^ 2 / (32 * R ^ 2 * N')) * t * (1 - t) := by
  field_simp
  ring

-- tier: T0
theorem nogo_phase_transition_alg {Λ h K C_V : ℝ}
    (hΛ : 1 ≤ Λ) (hh : 0 ≤ h) (hΛh : Λ * h < 1) (hC : 0 ≤ C_V)
    (hle : ∀ ε : ℝ, 0 < ε → ε < 1 →
      0 ≤ C_V * ε ^ 2 - (K / Λ ^ 2 / 8) * (Λ⁻¹ - h) ^ 2 * ε) :
    K ≤ 0 := by
  have _ := hh
  have hΛ_pos : 0 < Λ := zero_lt_one.trans_le hΛ
  have hgap_pos : 0 < Λ⁻¹ - h := by
    rw [sub_pos, inv_eq_one_div, lt_div_iff₀' hΛ_pos]
    exact hΛh
  have hcoef_pos : 0 < (Λ⁻¹ - h) ^ 2 / Λ ^ 2 / 8 := by positivity
  by_contra hK_gt
  push Not at hK_gt
  set A := (K / Λ ^ 2 / 8) * (Λ⁻¹ - h) ^ 2
  have hA_pos : 0 < A := by
    have : A = K * ((Λ⁻¹ - h) ^ 2 / Λ ^ 2 / 8) := by ring
    rw [this]
    exact mul_pos hK_gt hcoef_pos
  set ε := min (1 / 2) (A / (2 * (C_V + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hA_pos (by linarith))
  have hε_lt1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hε_le : ε ≤ A / (2 * (C_V + 1)) := min_le_right _ _
  have h1 := hle ε hε_pos hε_lt1
  have hCε : C_V * ε ≤ A / 2 := by
    have : C_V * ε ≤ (C_V + 1) * ε := by nlinarith
    have : (C_V + 1) * ε ≤ (C_V + 1) * (A / (2 * (C_V + 1))) :=
      mul_le_mul_of_nonneg_left hε_le (by linarith)
    have hden : C_V + 1 ≠ 0 := by linarith
    have : (C_V + 1) * (A / (2 * (C_V + 1))) = A / 2 := by field_simp [hden]
    linarith
  have h2 : C_V * ε ^ 2 ≤ (A / 2) * ε := by
    calc C_V * ε ^ 2 = (C_V * ε) * ε := by ring
      _ ≤ (A / 2) * ε := mul_le_mul_of_nonneg_right hCε hε_pos.le
  linarith [mul_pos hA_pos hε_pos]

/-! ### 2. Remark 4 (`rem_transfer_bonnet_myers_nogo`): Transfer No-Go & Support ODE -/

section TransferNoGo

/-- **Remark 4 Part (1)**: under continuum $\mathsf{CD}(K_1, N)$ and bi-Lipschitz $(\alpha, \beta)$
rough transfer (`K₂ = K₁ / α²`, `Λ = β / α`, `h₂ = β * h₁`), `α` cancels identically in the
Bonnet–Myers leading term while the additive defect inflates by `β² h₁ / α > 0`, making transferred
rough Bonnet–Myers strictly weaker than `β * diam(M₁)`. -/
-- tier: T1
theorem rem_nogo_alpha_cancel
    {X₁ : Type*} [MetricSpace X₁] [MeasurableSpace X₁] [CompleteSpace X₁]
    [SecondCountableTopology X₁] [BorelSpace X₁]
    (M₁ : TauCeti.MetricMeasureSpace X₁)
    {K₁ N α β h₁ : ℝ} (hK₁ : 0 < K₁) (hN : 1 < N)
    (hα : 0 < α) (hαβ : α ≤ β) (hh₁ : 0 < h₁)
    (hCD₁ : M₁.CurvatureDimension K₁ N) :
    let Λ := β / α
    let K₂ := K₁ / α ^ 2
    let h₂ := β * h₁
    Λ * (Real.pi * Real.sqrt ((N - 1) / K₂) + h₂) =
      β * Real.pi * Real.sqrt ((N - 1) / K₁) + (β ^ 2 / α) * h₁ ∧
    Metric.diam M₁.support ≤ Real.pi * Real.sqrt ((N - 1) / K₁) ∧
    β * Metric.diam M₁.support < Λ * (Real.pi * Real.sqrt ((N - 1) / K₂) + h₂) := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hid := nogo_alpha_cancel_eq (α := α) (β := β) (K₁ := K₁) (h₁ := h₁) (N := N) hα hK₁ hN
  have hdiam : Metric.diam M₁.support ≤ Real.pi * Real.sqrt ((N - 1) / K₁) :=
    hCD₁.diam_support_le hK₁ hN.le
  have hdef : 0 < (β ^ 2 / α) * h₁ := by positivity
  refine ⟨hid, hdiam, ?_⟩
  rw [hid]
  have hmul : β * Metric.diam M₁.support ≤ β * (Real.pi * Real.sqrt ((N - 1) / K₁)) :=
    mul_le_mul_of_nonneg_left hdiam hβ.le
  linarith

/-- **Remark 4 Part (2)**: Cauchy's planar-slice bound `π ς R_out / ℓ_min` dominates `P.combDiam`,
is improved over the radial-sphere leading term by `R_out / r_in ≥ 1`, and is half of the
inradius-free gnomonic leading term `2 * (π ς R_out / ℓ_min)`. -/
-- tier: T1
theorem rem_nogo_cauchy_comparison {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {r_in R_out ρ : ℝ}
    (hr : 0 < r_in) (hrR : r_in ≤ R_out)
    (_h_in : Metric.closedBall p₀ r_in ⊆ P.carrier)
    (h_out : P.carrier ⊆ Metric.closedBall p₀ R_out)
    (hρ : 0 < ρ) :
    let ς := boundaryStretchFactor P
    let ℓ_min := minEdgeLength P
    let C_cauchy := Real.pi * ς * R_out / ℓ_min
    let C_rad := Real.pi * ς * R_out ^ 2 / (r_in * ℓ_min)
    let Λ_GS := posGraphLambdaScale P r_in R_out
    let h_G0S := posGraphWeakScale P hd hp₀ r_in R_out hρ
    let Λ_gn := gnomonicGraphLambdaScale P
    let h_G0gn := gnomonicGraphWeakScale P hd p₀ R_out
    (P.combDiam : ℝ) ≤ C_cauchy ∧
    C_cauchy ≤ C_rad ∧
    C_cauchy < C_rad + Λ_GS * h_G0S ∧
    Λ_gn * (Real.pi * R_out / maxEdgeLength P) = 2 * C_cauchy ∧
    C_cauchy < 2 * C_cauchy + Λ_gn * h_G0gn := by
  dsimp only
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hR_pos : 0 < R_out := hr.trans_le hrR
  have hlmin_pos : 0 < minEdgeLength P := minEdgeLength_pos P hd1
  have hlmax_pos : 0 < maxEdgeLength P := maxEdgeLength_pos P hd1
  have hς_ge1 : 1 ≤ boundaryStretchFactor P := one_le_boundaryStretchFactor P hd2
  have hς_pos : 0 < boundaryStretchFactor P := zero_lt_one.trans_le hς_ge1
  have hcauchy_bd : (P.combDiam : ℝ) ≤
      Real.pi * boundaryStretchFactor P * R_out / minEdgeLength P := by
    have h1 := lem_comb_vs_vertexBoundaryDiam P hd2
    have h2 : vertexBoundaryDiam P (by omega) ≤ boundaryDiam P :=
      vertexBoundaryDiam_le_boundaryDiam P (by omega)
    have h3 : boundaryDiam P ≤ Real.pi * R_out :=
      lem_cauchy_planar_slice_diam hd P p₀ hR_pos h_out
    have hmul : minEdgeLength P * (P.combDiam : ℝ) ≤
        boundaryStretchFactor P * (Real.pi * R_out) :=
      h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) hς_pos.le)
    rw [le_div_iff₀ hlmin_pos]
    linarith [mul_comm (minEdgeLength P) (P.combDiam : ℝ)]
  have hrad_ge : Real.pi * boundaryStretchFactor P * R_out / minEdgeLength P ≤
      Real.pi * boundaryStretchFactor P * R_out ^ 2 / (r_in * minEdgeLength P) := by
    have h1 : Real.pi * boundaryStretchFactor P * R_out / minEdgeLength P =
        (Real.pi * boundaryStretchFactor P * R_out / minEdgeLength P) * 1 := (mul_one _).symm
    have h2 : Real.pi * boundaryStretchFactor P * R_out ^ 2 / (r_in * minEdgeLength P) =
        (Real.pi * boundaryStretchFactor P * R_out / minEdgeLength P) * (R_out / r_in) := by
      field_simp [hlmin_pos.ne', hr.ne']
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left ((one_le_div hr).mpr hrR) (by positivity)
  have hRS_pos : 0 < sphericalVoronoiRadius P hd hp₀ hρ :=
    sphericalVoronoiRadius_pos P hd hp₀ hρ
  have hΛ_pos : 0 < posGraphLambdaScale P r_in R_out := by
    dsimp [posGraphLambdaScale]
    positivity
  have hh_pos : 0 < posGraphWeakScale P hd hp₀ r_in R_out hρ := by
    dsimp [posGraphWeakScale]
    positivity
  have hgn_eq : gnomonicGraphLambdaScale P * (Real.pi * R_out / maxEdgeLength P) =
      2 * (Real.pi * boundaryStretchFactor P * R_out / minEdgeLength P) := by
    dsimp [gnomonicGraphLambdaScale]
    field_simp [hlmax_pos.ne', hlmin_pos.ne']
  have hgn_R_pos : 0 < gnomonicVoronoiRadius P (by omega) p₀ R_out :=
    gnomonicVoronoiRadius_pos P hd2 p₀ hR_pos
  have hΛgn_pos : 0 < gnomonicGraphLambdaScale P := by
    dsimp [gnomonicGraphLambdaScale]
    positivity
  have hhgn_pos : 0 < gnomonicGraphWeakScale P hd p₀ R_out := by
    dsimp [gnomonicGraphWeakScale]
    exact div_pos (mul_pos (mul_pos (by norm_num) hς_pos) hgn_R_pos) hlmin_pos
  have hC_pos : 0 < Real.pi * boundaryStretchFactor P * R_out / minEdgeLength P := by
    positivity
  refine ⟨hcauchy_bd, hrad_ge, by linarith [mul_pos hΛ_pos hh_pos], hgn_eq,
    by linarith [mul_pos hΛgn_pos hhgn_pos]⟩

/-- Helper for `rem_nogo_planar_support_ode`: right-half support inequality on `[0, π/2]`. -/
-- tier: T1
private theorem support_ode_right_half {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    {g g' g'' : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 (Real.pi / 2)))
    (hg'_cont : ContinuousOn g' (Icc 0 (Real.pi / 2)))
    (hg1 : ∀ φ ∈ Ico 0 (Real.pi / 2), HasDerivAt g (g' φ) φ)
    (hg2 : ∀ φ ∈ Ico 0 (Real.pi / 2), HasDerivAt g' (g'' φ) φ)
    (hg0 : g 0 = 0) (hg'0 : g' 0 = 0)
    (hODE : ∀ φ ∈ Ico 0 (Real.pi / 2), g'' φ + g φ ≤ 0) :
    ∀ φ ∈ Icc 0 (Real.pi / 2), g φ ≤ 0 := by
  let _ := hκ₀
  let W : ℝ → ℝ := fun φ ↦ g' φ * Real.cos φ + g φ * Real.sin φ
  have hW_cont : ContinuousOn W (Icc 0 (Real.pi / 2)) :=
    (hg'_cont.mul Real.continuous_cos.continuousOn).add
      (hg_cont.mul Real.continuous_sin.continuousOn)
  have hW_deriv : ∀ φ ∈ Ico 0 (Real.pi / 2),
      HasDerivWithinAt W ((g'' φ + g φ) * Real.cos φ) (Ico 0 (Real.pi / 2)) φ := by
    intro φ hφ
    have h1 := ((hg2 φ hφ).mul (Real.hasDerivAt_cos φ)).add
      ((hg1 φ hφ).mul (Real.hasDerivAt_sin φ))
    have heq : g'' φ * Real.cos φ + g' φ * -Real.sin φ + (g' φ * Real.sin φ + g φ * Real.cos φ) =
        (g'' φ + g φ) * Real.cos φ := by ring
    rw [heq] at h1
    exact h1.hasDerivWithinAt
  have hW_anti : AntitoneOn W (Ico 0 (Real.pi / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 (Real.pi / 2))
      (hW_cont.mono Ico_subset_Icc_self)
      (fun φ hφ ↦ (hW_deriv φ (interior_subset hφ)).mono interior_subset) fun φ hφ ↦ ?_
    have hφ' : φ ∈ Ico 0 (Real.pi / 2) := interior_subset hφ
    have hcos_nn : 0 ≤ Real.cos φ :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ'.1, Real.pi_pos], hφ'.2.le⟩
    exact mul_nonpos_of_nonpos_of_nonneg (hODE φ hφ') hcos_nn
  have hW_nonpos : ∀ φ ∈ Ico 0 (Real.pi / 2), W φ ≤ 0 := by
    intro φ hφ
    have h0mem : (0 : ℝ) ∈ Ico 0 (Real.pi / 2) := ⟨le_rfl, half_pos Real.pi_pos⟩
    have hle := hW_anti h0mem hφ hφ.1
    have hW0 : W 0 = 0 := by simp [W, hg0, hg'0]
    linarith
  let Q : ℝ → ℝ := fun φ ↦ g φ / Real.cos φ
  have hcos_pos : ∀ φ ∈ Ico 0 (Real.pi / 2), 0 < Real.cos φ := fun φ hφ ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  have hQ_cont : ContinuousOn Q (Ico 0 (Real.pi / 2)) :=
    (hg_cont.mono Ico_subset_Icc_self).div
      Real.continuous_cos.continuousOn fun φ hφ ↦ (hcos_pos φ hφ).ne'
  have hQ_deriv : ∀ φ ∈ Ico 0 (Real.pi / 2),
      HasDerivWithinAt Q (W φ / Real.cos φ ^ 2) (Ico 0 (Real.pi / 2)) φ := by
    intro φ hφ
    have h1 := (hg1 φ hφ).div (Real.hasDerivAt_cos φ) (hcos_pos φ hφ).ne'
    have heq : (g' φ * Real.cos φ - g φ * -Real.sin φ) / Real.cos φ ^ 2 =
        W φ / Real.cos φ ^ 2 := by
      dsimp [W]; ring
    rw [heq] at h1
    exact h1.hasDerivWithinAt
  have hQ_anti : AntitoneOn Q (Ico 0 (Real.pi / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 (Real.pi / 2))
      hQ_cont (fun φ hφ ↦ (hQ_deriv φ (interior_subset hφ)).mono interior_subset)
      fun φ hφ ↦ div_nonpos_of_nonpos_of_nonneg (hW_nonpos φ (interior_subset hφ)) (sq_nonneg _)
  have hg_ico : ∀ φ ∈ Ico 0 (Real.pi / 2), g φ ≤ 0 := by
    intro φ hφ
    have h0mem : (0 : ℝ) ∈ Ico 0 (Real.pi / 2) := ⟨le_rfl, half_pos Real.pi_pos⟩
    have hQ0 : Q 0 = 0 := by simp [Q, hg0]
    have hQ_le : Q φ ≤ 0 := hQ0 ▸ hQ_anti h0mem hφ hφ.1
    have hmul := mul_nonpos_of_nonpos_of_nonneg hQ_le (hcos_pos φ hφ).le
    have hdiv : Q φ * Real.cos φ = g φ := div_mul_cancel₀ _ (hcos_pos φ hφ).ne'
    linarith
  intro φ hφ
  rcases hφ.2.eq_or_lt with rfl | hlt
  · have hcl : Real.pi / 2 ∈ closure (Ico (0 : ℝ) (Real.pi / 2)) := by
      rw [closure_Ico (half_pos Real.pi_pos).ne]
      exact ⟨(half_pos Real.pi_pos).le, le_rfl⟩
    have : (𝓝[Ico (0 : ℝ) (Real.pi / 2)] (Real.pi / 2)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp hcl
    have hlim : Tendsto g (𝓝[Ico (0 : ℝ) (Real.pi / 2)] (Real.pi / 2)) (𝓝 (g (Real.pi / 2))) :=
      (hg_cont.continuousWithinAt ⟨(half_pos Real.pi_pos).le, le_rfl⟩).mono Ico_subset_Icc_self
    exact le_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun _ hy ↦ hg_ico _ hy)
  · exact hg_ico φ ⟨hφ.1, hlt⟩

/-- **Remark 4 Part (3)**: Planar $C^2$ support-function ODE (`L1154–1156`): if
`h_Γ(π/2) = κ₀⁻¹`, `h_Γ'(π/2) = 0`, and `h_Γ'' + h_Γ ≤ κ₀⁻¹` on `[0, π]`, then `h_Γ ≤ κ₀⁻¹` on
`[0, π]` (yielding `R_out(Σ) ≤ 1/κ₀`). -/
-- tier: T1
theorem rem_nogo_planar_support_ode {κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    {h_Γ h_Γ' h_Γ'' : ℝ → ℝ}
    (hh_cont : ContinuousOn h_Γ (Icc 0 Real.pi))
    (hh'_cont : ContinuousOn h_Γ' (Icc 0 Real.pi))
    (hh1 : ∀ θ ∈ Ioo 0 Real.pi, HasDerivAt h_Γ (h_Γ' θ) θ)
    (hh2 : ∀ θ ∈ Ioo 0 Real.pi, HasDerivAt h_Γ' (h_Γ'' θ) θ)
    (hval : h_Γ (Real.pi / 2) = κ₀⁻¹)
    (hder : h_Γ' (Real.pi / 2) = 0)
    (hODE : ∀ θ ∈ Ioo 0 Real.pi, h_Γ'' θ + h_Γ θ ≤ κ₀⁻¹) :
    ∀ θ ∈ Icc 0 Real.pi, h_Γ θ ≤ κ₀⁻¹ := by
  have hpi2_Ioo : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨half_pos Real.pi_pos, by linarith [Real.pi_pos]⟩
  have hshift_R : ∀ φ ∈ Icc 0 (Real.pi / 2), h_Γ (Real.pi / 2 + φ) - κ₀⁻¹ ≤ 0 := by
    let g := fun φ ↦ h_Γ (Real.pi / 2 + φ) - κ₀⁻¹
    let g' := fun φ ↦ h_Γ' (Real.pi / 2 + φ)
    let g'' := fun φ ↦ h_Γ'' (Real.pi / 2 + φ)
    refine support_ode_right_half hκ₀ (g := g) (g' := g') (g'' := g'') ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact (hh_cont.comp (by fun_prop : ContinuousOn (fun φ : ℝ ↦ Real.pi / 2 + φ)
          (Icc 0 (Real.pi / 2)))
        (fun φ hφ ↦ ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2]⟩)).sub continuousOn_const
    · exact hh'_cont.comp (by fun_prop : ContinuousOn (fun φ : ℝ ↦ Real.pi / 2 + φ)
          (Icc 0 (Real.pi / 2)))
        (fun φ hφ ↦ ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2]⟩)
    · intro φ hφ
      have h_lin : HasDerivAt (fun x : ℝ ↦ Real.pi / 2 + x) 1 φ := by
        simpa using (hasDerivAt_id φ).const_add (Real.pi / 2)
      have h1 := ((hh1 (Real.pi / 2 + φ) ⟨by linarith [hφ.1, Real.pi_pos],
        by linarith [hφ.2]⟩).comp φ h_lin).sub_const κ₀⁻¹
      rw [mul_one] at h1
      exact h1
    · intro φ hφ
      have h_lin : HasDerivAt (fun x : ℝ ↦ Real.pi / 2 + x) 1 φ := by
        simpa using (hasDerivAt_id φ).const_add (Real.pi / 2)
      have h2 := (hh2 (Real.pi / 2 + φ) ⟨by linarith [hφ.1, Real.pi_pos],
        by linarith [hφ.2]⟩).comp φ h_lin
      rw [mul_one] at h2
      exact h2
    · simp [g, hval]
    · simp [g', hder]
    · intro φ hφ
      have h := hODE (Real.pi / 2 + φ) ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2]⟩
      dsimp [g, g'']
      linarith
  have hshift_L : ∀ φ ∈ Icc 0 (Real.pi / 2), h_Γ (Real.pi / 2 - φ) - κ₀⁻¹ ≤ 0 := by
    let g := fun φ ↦ h_Γ (Real.pi / 2 - φ) - κ₀⁻¹
    let g' := fun φ ↦ -h_Γ' (Real.pi / 2 - φ)
    let g'' := fun φ ↦ h_Γ'' (Real.pi / 2 - φ)
    refine support_ode_right_half hκ₀ (g := g) (g' := g') (g'' := g'') ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · exact (hh_cont.comp (by fun_prop : ContinuousOn (fun φ : ℝ ↦ Real.pi / 2 - φ)
          (Icc 0 (Real.pi / 2)))
        (fun φ hφ ↦ ⟨by linarith [hφ.2], by linarith [hφ.1, Real.pi_pos]⟩)).sub continuousOn_const
    · exact (hh'_cont.comp (by fun_prop : ContinuousOn (fun φ : ℝ ↦ Real.pi / 2 - φ)
          (Icc 0 (Real.pi / 2)))
        (fun φ hφ ↦ ⟨by linarith [hφ.2], by linarith [hφ.1, Real.pi_pos]⟩)).neg
    · intro φ hφ
      have h_lin : HasDerivAt (fun x : ℝ ↦ Real.pi / 2 - x) (-1) φ := by
        simpa using (hasDerivAt_id φ).const_sub (Real.pi / 2)
      have h1 := ((hh1 (Real.pi / 2 - φ) ⟨by linarith [hφ.2],
        by linarith [hφ.1, Real.pi_pos]⟩).comp φ h_lin).sub_const κ₀⁻¹
      rw [mul_neg_one] at h1
      exact h1
    · intro φ hφ
      have h_lin : HasDerivAt (fun x : ℝ ↦ Real.pi / 2 - x) (-1) φ := by
        simpa using (hasDerivAt_id φ).const_sub (Real.pi / 2)
      have h2 := ((hh2 (Real.pi / 2 - φ) ⟨by linarith [hφ.2],
        by linarith [hφ.1, Real.pi_pos]⟩).comp φ h_lin).neg
      rw [mul_neg_one, neg_neg] at h2
      exact h2
    · simp [g, hval]
    · simp [g', hder]
    · intro φ hφ
      have h := hODE (Real.pi / 2 - φ) ⟨by linarith [hφ.2], by linarith [hφ.1, Real.pi_pos]⟩
      dsimp [g, g'']
      linarith
  intro θ hθ
  rcases le_or_gt θ (Real.pi / 2) with hle | hgt
  · have h := hshift_L (Real.pi / 2 - θ) ⟨by linarith, by linarith [hθ.1]⟩
    have heq : Real.pi / 2 - (Real.pi / 2 - θ) = θ := by ring
    rw [heq] at h
    linarith
  · have h := hshift_R (θ - Real.pi / 2) ⟨by linarith, by linarith [hθ.2]⟩
    have heq : Real.pi / 2 + (θ - Real.pi / 2) = θ := by ring
    rw [heq] at h
    linarith

/-- Elementary Jensen-style pointwise entropy inequality: for `0 < c` and `0 ≤ r`,
`r * Real.log c + (r - c) ≤ r * Real.log r`. -/
-- tier: T1
private theorem mul_log_ge_tangent {r c : ℝ} (hr : 0 ≤ r) (hc : 0 < c) :
    r * Real.log c + (r - c) ≤ r * Real.log r := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [hc.le]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hc hr_pos)
    rw [Real.log_div hc.ne' hr_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hr_pos.le
    have heq1 : r * (Real.log c - Real.log r) = r * Real.log c - r * Real.log r := by ring
    have heq2 : r * (c / r - 1) = c - r := by field_simp [hr_pos.ne']
    rw [heq1, heq2] at hmul
    linarith

/-- Lower bound on Boltzmann entropy for any probability measure `η ≪ m` supported inside a
measurable set `B` (`η Bᶜ = 0`) of finite positive `m`-measure:
`(-Real.log (m B).toReal : EReal) ≤ TauCeti.boltzmannEntropy m η`. -/
-- tier: T1
private theorem neg_log_le_boltzmannEntropy_of_compl_zero
    {X : Type*} [MeasurableSpace X] {m η : Measure X}
    [IsProbabilityMeasure m] [IsProbabilityMeasure η]
    (hac : η ≪ m) {B : Set X} (hBm : MeasurableSet B) (hB_pos : 0 < m B)
    (hcompl : η Bᶜ = 0) :
    ((-Real.log (m B).toReal : ℝ) : EReal) ≤ TauCeti.boltzmannEntropy m η := by
  by_cases htop : TauCeti.boltzmannEntropy m η = ⊤
  · rw [htop]; exact le_top
  have hbot : TauCeti.boltzmannEntropy m η ≠ ⊥ := TauCeti.boltzmannEntropy_ne_bot
  have hint : Integrable (fun x ↦ (η.rnDeriv m x).toReal * Real.log (η.rnDeriv m x).toReal) m :=
    (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hac).mpr ⟨htop, hbot⟩
  rw [TauCeti.boltzmannEntropy_of_integrable hac hint, EReal.coe_le_coe_iff]
  have hmB_pos : 0 < (m B).toReal := ENNReal.toReal_pos hB_pos.ne' (measure_ne_top _ _)
  let g : X → ℝ := fun x ↦ (η.rnDeriv m x).toReal
  have hg_int : Integrable g m := Measure.integrable_toReal_rnDeriv
  have hBc_zero : η.rnDeriv m =ᵐ[m.restrict Bᶜ] 0 := by
    refine (lintegral_eq_zero_iff (Measure.measurable_rnDeriv η m)).mp ?_
    rw [Measure.setLIntegral_rnDeriv hac Bᶜ, hcompl]
  have hg_Bc : g =ᵐ[m.restrict Bᶜ] 0 :=
    hBc_zero.mono fun x hx ↦ by simp [g, hx]
  have hg_Bc_int : ∫ x in Bᶜ, g x ∂m = 0 := by
    rw [integral_congr_ae hg_Bc]
    simp
  have hg_B_int : ∫ x in B, g x ∂m = 1 := by
    have hsplit := integral_add_compl hBm hg_int
    have htot : ∫ x, g x ∂m = 1 := by
      change ∫ x, (η.rnDeriv m x).toReal ∂m = 1
      rw [integral_toReal (Measure.measurable_rnDeriv η m).aemeasurable
        (Measure.rnDeriv_lt_top η m), Measure.lintegral_rnDeriv hac, measure_univ,
        ENNReal.toReal_one]
    linarith [hg_Bc_int]
  have hf_Bc : (fun x ↦ g x * Real.log (g x)) =ᵐ[m.restrict Bᶜ] 0 :=
    hg_Bc.mono fun x hx ↦ by simp [hx]
  have hf_Bc_int : ∫ x in Bᶜ, g x * Real.log (g x) ∂m = 0 := by
    rw [integral_congr_ae hf_Bc]
    simp
  have hsplit_f := integral_add_compl hBm hint
  change ∫ x, g x * Real.log (g x) ∂m ≥ -Real.log (m B).toReal
  have hB_le : -Real.log (m B).toReal ≤ ∫ x in B, g x * Real.log (g x) ∂m := by
    set c : ℝ := (m B).toReal⁻¹
    have hc_pos : 0 < c := inv_pos.mpr hmB_pos
    have hrhs_int : IntegrableOn (fun x ↦ g x * Real.log c + (g x - c)) B m :=
      (hg_int.integrableOn.mul_const _).add (hg_int.integrableOn.sub (integrableOn_const))
    have hmono := setIntegral_mono hrhs_int hint.integrableOn fun x ↦
      mul_log_ge_tangent ENNReal.toReal_nonneg hc_pos
    have hrhs_eq : ∫ x in B, (g x * Real.log c + (g x - c)) ∂m = -Real.log (m B).toReal := by
      have hadd_int : ∫ x in B, (g x * Real.log c + (g x - c)) ∂m =
          (∫ x in B, g x * Real.log c ∂m) + ∫ x in B, (g x - c) ∂m :=
        integral_add (hg_int.integrableOn.mul_const _)
          (hg_int.integrableOn.sub integrableOn_const)
      rw [hadd_int, integral_mul_const, integral_sub hg_int.integrableOn integrableOn_const,
        setIntegral_const, smul_eq_mul, hg_B_int, one_mul, show m.real B = (m B).toReal from rfl,
        mul_inv_cancel₀ hmB_pos.ne', Real.log_inv]
      ring
    linarith
  linarith [hsplit_f, hf_Bc_int]

/-- Shared optimal-coupling `L²` norm bound on `BoundaryPoint P` (`dist μ₀ μ₁ ≤ L / 2` implies
`∫ ‖π₁(t).val - π₂(t).val‖² ≤ L² / 4` along a 3-way gluing). -/
-- tier: T2
private theorem boundary_coupling_norm_sq_le {d : ℕ} {P : ConvexPolytope d}
    {X_π : Type*} [TopologicalSpace X_π] [MeasurableSpace X_π] [OpensMeasurableSpace X_π]
    {π : Measure X_π} [IsProbabilityMeasure π]
    {proj : X_π → BoundaryPoint P × BoundaryPoint P} (hproj : Measurable proj)
    {μ₀ μ₁ : TauCeti.WassersteinSpace 2 (BoundaryPoint P)}
    {q : Measure (BoundaryPoint P × BoundaryPoint P)} [IsProbabilityMeasure q]
    (hπ_push : π.map proj = q)
    (hq : TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ)) q
      ((μ₀ : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P))
      ((μ₁ : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P)))
    (hval_cont : Continuous (fun z : BoundaryPoint P ↦ z.val))
    {D_bd : ℝ} (hD_fin : ∀ x y : BoundaryPoint P, dist x y ≤ 2 * D_bd)
    {L : ℝ} (hL_pos : 0 < L) (hdist : dist μ₀ μ₁ ≤ L / 2)
    {f₁ f₂ : X_π → BoundaryPoint P} (hf_eq : ∀ t, proj t = (f₁ t, f₂ t))
    (hf₁_cont : Continuous f₁) (hf₂_cont : Continuous f₂) :
    ∫ t, ‖(f₁ t).val - (f₂ t).val‖ ^ 2 ∂π ≤ L ^ 2 / 4 := by
  let _ := hL_pos
  obtain ⟨_, hopt⟩ := (TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist
    two_ne_zero ENNReal.ofNat_ne_top).1 (by simpa using hq)
  have hfin : TauCeti.wassersteinEDist 2
      ((μ₀ : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P))
      ((μ₁ : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P)) ≠ ⊤ :=
    TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ₀ μ₁
  have hW_sq : dist μ₀ μ₁ ^ 2 ≤ L ^ 2 / 4 := by
    have h1 : dist μ₀ μ₁ ^ 2 ≤ (L / 2) ^ 2 := pow_le_pow_left₀ dist_nonneg hdist 2
    linarith
  have hlin_eq : ∫ x, dist x.1 x.2 ^ 2 ∂q = dist μ₀ μ₁ ^ 2 := by
    have hpow := congrArg (· ^ (2 : ℝ)) hopt
    rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top
      measurable_edist.aemeasurable] at hpow
    simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at hpow
    have h1 : ∫⁻ x, ENNReal.ofReal (dist x.1 x.2 ^ 2) ∂q =
        ENNReal.ofReal (dist μ₀ μ₁ ^ 2) := by
      rw [TauCeti.WassersteinSpace.dist_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hfin, ← ENNReal.rpow_two]
      refine Eq.trans ?_ hpow
      refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two]
    have hint_q : Integrable (fun x : BoundaryPoint P × BoundaryPoint P ↦ dist x.1 x.2 ^ 2) q :=
      Integrable.of_bound (continuous_dist.pow 2).aestronglyMeasurable ((2 * D_bd) ^ 2)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ dist_nonneg (hD_fin x.1 x.2) 2)
    have h2 : ∫ x, dist x.1 x.2 ^ 2 ∂q = (∫⁻ x, ENNReal.ofReal (dist x.1 x.2 ^ 2) ∂q).toReal := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint_q (ae_of_all _ fun _ ↦ sq_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
    rw [h2, h1, ENNReal.toReal_ofReal (sq_nonneg _)]
  have hcomp_le : ∫ t, ‖(f₁ t).val - (f₂ t).val‖ ^ 2 ∂π ≤ ∫ t, dist (f₁ t) (f₂ t) ^ 2 ∂π := by
    refine integral_mono ?_ ?_ fun t ↦ ?_
    · exact Integrable.of_bound
        (((hval_cont.comp hf₁_cont).sub (hval_cont.comp hf₂_cont)).norm.pow 2).aestronglyMeasurable
        ((2 * D_bd) ^ 2) (ae_of_all _ fun t ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((BoundaryPoint.dist_le_boundaryDist (f₁ t) (f₂ t)).trans (hD_fin (f₁ t) (f₂ t))) 2)
    · exact Integrable.of_bound ((hf₁_cont.dist hf₂_cont).pow 2).aestronglyMeasurable
        ((2 * D_bd) ^ 2) (ae_of_all _ fun t ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ dist_nonneg (hD_fin (f₁ t) (f₂ t)) 2)
    · exact pow_le_pow_left₀ (norm_nonneg _) (BoundaryPoint.dist_le_boundaryDist (f₁ t) (f₂ t)) 2
  have hπ_int : ∫ t, dist (f₁ t) (f₂ t) ^ 2 ∂π = ∫ x, dist x.1 x.2 ^ 2 ∂q := by
    have hfun : (fun t ↦ dist (f₁ t) (f₂ t) ^ 2) = fun t ↦ dist (proj t).1 (proj t).2 ^ 2 := by
      ext t; rw [hf_eq]
    have hmap : ∫ x : BoundaryPoint P × BoundaryPoint P, dist x.1 x.2 ^ 2 ∂Measure.map proj π =
        ∫ t, dist (proj t).1 (proj t).2 ^ 2 ∂π :=
      integral_map hproj.aemeasurable
        (f := fun x : BoundaryPoint P × BoundaryPoint P ↦ dist x.1 x.2 ^ 2)
        (continuous_dist.pow 2).aestronglyMeasurable
    rw [hfun, ← hπ_push, hmap]
  linarith

/-- Midpoint-concentration contradiction extracted from `boundaryPolytopeMMS_not_pos_curv_and_cd`
to keep the local tactic context small and fast. -/
-- tier: T2
private theorem boundaryPolytopeMMS_mid_contradiction {d : ℕ} (P : ConvexPolytope d)
    (x_init : BoundaryPoint P) (F : P.Facet) (p₀ c₀ c₁ : Euc d) (u : Euc d) (hu_norm : ‖u‖ = 1)
    {L r : ℝ} (hL_pos : 0 < L)
    (hc₀_def : c₀ = p₀ - (L / 2) • u) (hc₁_def : c₁ = p₀ + (L / 2) • u)
    (m : Measure (BoundaryPoint P)) [IsProbabilityMeasure m]
    (B₀ B₁ B_mid : Set (BoundaryPoint P))
    (hB₀_eq : B₀ = {z : BoundaryPoint P | z.val ∈ F.carrier ∧ ‖z.val - c₀‖ < r})
    (hB₁_eq : B₁ = {z : BoundaryPoint P | z.val ∈ F.carrier ∧ ‖z.val - c₁‖ < r})
    (hBmid_eq : B_mid = {z : BoundaryPoint P | z.val ∈ F.carrier ∧ ‖z.val - p₀‖ < r})
    (hB₀_m : MeasurableSet B₀) (hB₁_m : MeasurableSet B₁) (hBmid_m : MeasurableSet B_mid)
    (hB₀_ne : m B₀ ≠ 0) (hB₁_ne : m B₁ ≠ 0) (hBmid_pos : 0 < m B_mid)
    (hB₀_eq_mid : m B₀ = m B_mid) (hB₁_eq_mid : m B₁ = m B_mid)
    (μ₀ μ₁ : TauCeti.WassersteinSpace 2 (BoundaryPoint P))
    (hμ₀_coe : ((μ₀ : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P)) = m[|B₀])
    (hμ₁_coe : ((μ₁ : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P)) = m[|B₁])
    (T_shift : BoundaryPoint P → BoundaryPoint P) (hT_meas : Measurable T_shift)
    (hT_shift_val : ∀ z ∈ B₀, (T_shift z).val = z.val + L • u)
    (hμ₁_eq_map : ((μ₁ : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P)) =
      ((μ₀ : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P)).map T_shift)
    (hdist01_le : dist μ₀ μ₁ ≤ L) (hdist01_pos : 0 < dist μ₀ μ₁)
    (hval_cont : Continuous (fun z : BoundaryPoint P ↦ z.val))
    (η : TauCeti.WassersteinSpace 2 (BoundaryPoint P))
    (hacη : ((η : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P)) ≪ m)
    (hL0 : dist μ₀ η ≤ (1 / 2 : ℝ) * dist μ₀ μ₁)
    (hL1 : dist η μ₁ ≤ (1 / 2 : ℝ) * dist μ₀ μ₁)
    {K : ℝ} (hK : 0 < K)
    (hEnt_le :
      TauCeti.boltzmannEntropy m
          ((η : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P)) ≤
        ((1 / 2 : ℝ) : EReal) *
          TauCeti.boltzmannEntropy m
            ((μ₀ : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P)) +
        ((1 / 2 : ℝ) : EReal) *
          TauCeti.boltzmannEntropy m
            ((μ₁ : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P)) -
        ((K / 8 * dist μ₀ μ₁ ^ 2 : ℝ) : EReal)) :
    False := by
  let ν₀ := ((μ₀ : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P))
  let ν₁ := ((μ₁ : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P))
  let ν_m := ((η : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P))
  obtain ⟨q₀, hq₀⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow (p := 2) ν₀ ν_m
  obtain ⟨q₁, hq₁⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow (p := 2) ν_m ν₁
  have hglue_eq : q₀.snd = q₁.fst := by rw [hq₀.toIsCoupling.snd_eq, hq₁.toIsCoupling.fst_eq]
  have : IsProbabilityMeasure q₀ := hq₀.toIsCoupling.isProbabilityMeasure
  have : IsProbabilityMeasure q₁ := hq₁.toIsCoupling.isProbabilityMeasure
  obtain ⟨π, hπ₀, hπ₁⟩ := MeasureTheory.Measure.exists_glue_of_standardBorel_right q₀ q₁ hglue_eq
  have : IsProbabilityMeasure π := ⟨by
    have h1 := measure_univ (μ := q₀)
    rw [← hπ₀, Measure.map_apply (measurable_id.prodMap measurable_fst) MeasurableSet.univ,
      preimage_univ] at h1
    exact h1⟩
  have hm_proj₀ : Measurable (fun t : BoundaryPoint P × BoundaryPoint P × BoundaryPoint P ↦
      (t.1, t.2.1)) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hm_proj₁ : Measurable (fun t : BoundaryPoint P × BoundaryPoint P × BoundaryPoint P ↦
      t.2) := measurable_snd
  have hπ_fst : π.map (fun t ↦ t.1) = ν₀ := by
    have hcomp : (fun t : BoundaryPoint P × BoundaryPoint P × BoundaryPoint P ↦ t.1) =
        Prod.fst ∘ Prod.map id Prod.fst := rfl
    rw [hcomp, ← Measure.map_map measurable_fst (measurable_id.prodMap measurable_fst), hπ₀]
    exact hq₀.toIsCoupling.fst_eq
  have hπ_mid : π.map (fun t ↦ t.2.1) = ν_m := by
    have hcomp : (fun t : BoundaryPoint P × BoundaryPoint P × BoundaryPoint P ↦ t.2.1) =
        Prod.snd ∘ Prod.map id Prod.fst := rfl
    rw [hcomp, ← Measure.map_map measurable_snd (measurable_id.prodMap measurable_fst), hπ₀]
    exact hq₀.toIsCoupling.snd_eq
  have hπ_snd : π.map (fun t ↦ t.2.2) = ν₁ := by
    have hcomp : (fun t : BoundaryPoint P × BoundaryPoint P × BoundaryPoint P ↦ t.2.2) =
        Prod.snd ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map measurable_snd measurable_snd]
    change π.snd.map Prod.snd = ν₁
    rw [hπ₁]
    exact hq₁.toIsCoupling.snd_eq
  obtain ⟨D_bd, hD_bd_sub⟩ := (Metric.isBounded_iff_subset_closedBall x_init).mp
    BoundedSpace.bounded_univ
  have hD_bd_nn : 0 ≤ D_bd :=
    dist_nonneg.trans (Metric.mem_closedBall.mp (hD_bd_sub (mem_univ x_init)))
  have hD_fin : ∀ x y : BoundaryPoint P, dist x y ≤ 2 * D_bd := fun x y ↦ by
    have hx : dist x x_init ≤ D_bd := Metric.mem_closedBall.mp (hD_bd_sub (mem_univ x))
    have hy : dist y x_init ≤ D_bd := Metric.mem_closedBall.mp (hD_bd_sub (mem_univ y))
    linarith [dist_triangle_right x y x_init]
  let R_bd : ℝ := ‖x_init.val‖ + D_bd
  have hval_bd : ∀ z : BoundaryPoint P, ‖z.val‖ ≤ R_bd := fun z ↦ by
    have h1 : ‖z.val - x_init.val‖ ≤ dist z x_init := by
      rw [← dist_eq_norm]; exact BoundaryPoint.dist_le_boundaryDist z x_init
    have hz : dist z x_init ≤ D_bd := Metric.mem_closedBall.mp (hD_bd_sub (mem_univ z))
    have htri := norm_add_le (z.val - x_init.val) x_init.val
    rw [sub_add_cancel] at htri
    linarith [h1, hz, htri]
  have hI0_le : ∫ t, ‖t.1.val - t.2.1.val‖ ^ 2 ∂π ≤ L ^ 2 / 4 :=
    boundary_coupling_norm_sq_le hm_proj₀ hπ₀ hq₀ hval_cont hD_fin hL_pos
      (hL0.trans (by linarith)) (fun _ ↦ rfl) continuous_fst (continuous_fst.comp continuous_snd)
  have hI1_le : ∫ t, ‖t.2.1.val - t.2.2.val‖ ^ 2 ∂π ≤ L ^ 2 / 4 :=
    boundary_coupling_norm_sq_le hm_proj₁ hπ₁ hq₁ hval_cont hD_fin hL_pos
      (hL1.trans (by linarith)) (fun _ ↦ rfl) (continuous_fst.comp continuous_snd)
      (continuous_snd.comp continuous_snd)
  have hc_lin : Continuous (fun z : BoundaryPoint P ↦ ⟪u, z.val⟫) :=
    continuous_const.inner hval_cont
  have hi_base : Integrable (fun z : BoundaryPoint P ↦ ⟪u, z.val⟫) ν₀ :=
    Integrable.of_bound hc_lin.aestronglyMeasurable R_bd (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm u z.val).trans (by rw [hu_norm, one_mul]; exact hval_bd z))
  have hmean_diff : ∫ t, ⟪u, t.2.2.val - t.1.val⟫ ∂π = L := by
    have hi1 : Integrable (fun t : BoundaryPoint P × BoundaryPoint P × BoundaryPoint P ↦
        ⟪u, t.2.2.val⟫) π :=
      Integrable.of_bound (hc_lin.comp (continuous_snd.comp continuous_snd)).aestronglyMeasurable
        R_bd (ae_of_all _ fun t ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm u t.2.2.val).trans (by
            rw [hu_norm, one_mul]; exact hval_bd t.2.2))
    have hi0 : Integrable (fun t : BoundaryPoint P × BoundaryPoint P × BoundaryPoint P ↦
        ⟪u, t.1.val⟫) π :=
      Integrable.of_bound (hc_lin.comp continuous_fst).aestronglyMeasurable
        R_bd (ae_of_all _ fun t ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm u t.1.val).trans (by
            rw [hu_norm, one_mul]; exact hval_bd t.1))
    have heq : (fun t : BoundaryPoint P × BoundaryPoint P × BoundaryPoint P ↦
        ⟪u, t.2.2.val - t.1.val⟫) = fun t ↦ ⟪u, t.2.2.val⟫ - ⟪u, t.1.val⟫ :=
      funext fun t ↦ inner_sub_right _ _ _
    rw [heq, integral_sub hi1 hi0]
    have h1 : ∫ t, ⟪u, t.2.2.val⟫ ∂π = ∫ y, ⟪u, y.val⟫ ∂ν₁ := by
      have hm22 : Measurable (fun t : BoundaryPoint P × BoundaryPoint P × BoundaryPoint P ↦
          t.2.2) := measurable_snd.comp measurable_snd
      rw [← hπ_snd, integral_map hm22.aemeasurable hc_lin.aestronglyMeasurable]
    have h0 : ∫ t, ⟪u, t.1.val⟫ ∂π = ∫ x, ⟪u, x.val⟫ ∂ν₀ := by
      have hm1 : Measurable (fun t : BoundaryPoint P × BoundaryPoint P × BoundaryPoint P ↦
          t.1) := measurable_fst
      rw [← hπ_fst, integral_map hm1.aemeasurable hc_lin.aestronglyMeasurable]
    have hshift_int : ∫ y, ⟪u, y.val⟫ ∂ν₁ = L + ∫ x, ⟪u, x.val⟫ ∂ν₀ := by
      have hν₁' : ν₁ = ν₀.map T_shift := hμ₁_eq_map
      rw [hν₁', integral_map hT_meas.aemeasurable hc_lin.aestronglyMeasurable]
      have hae₀ : ∀ᵐ x ∂ν₀, x ∈ B₀ := by dsimp [ν₀]; rw [hμ₀_coe]; exact ae_cond_mem hB₀_m
      have hcongr : (fun x ↦ ⟪u, (T_shift x).val⟫) =ᵐ[ν₀] fun x ↦ L + ⟪u, x.val⟫ := by
        filter_upwards [hae₀] with x hx
        rw [hT_shift_val x hx, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
          hu_norm, one_pow, mul_one, add_comm]
      rw [integral_congr_ae hcongr, integral_add (integrable_const L) hi_base]
      simp only [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
        one_mul]
    linarith
  have hI01_ge : L ^ 2 ≤ ∫ t, ‖t.1.val - t.2.2.val‖ ^ 2 ∂π := by
    have hpt : ∀ t : BoundaryPoint P × BoundaryPoint P × BoundaryPoint P,
        ⟪u, t.2.2.val - t.1.val⟫ ^ 2 ≤ ‖t.1.val - t.2.2.val‖ ^ 2 := fun t ↦ by
      have hcs := abs_real_inner_le_norm u (t.2.2.val - t.1.val)
      rw [hu_norm, one_mul, norm_sub_rev] at hcs
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hcs 2
    have hc_diff : Continuous (fun t : BoundaryPoint P × BoundaryPoint P × BoundaryPoint P ↦
        ⟪u, t.2.2.val - t.1.val⟫) :=
      continuous_const.inner ((hval_cont.comp (continuous_snd.comp continuous_snd)).sub
        (hval_cont.comp continuous_fst))
    have hi_f : Integrable (fun t : BoundaryPoint P × BoundaryPoint P × BoundaryPoint P ↦
        ⟪u, t.2.2.val - t.1.val⟫) π :=
      Integrable.of_bound hc_diff.aestronglyMeasurable (2 * R_bd) (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs]
        refine (abs_real_inner_le_norm u _).trans ?_
        rw [hu_norm, one_mul]
        exact (norm_sub_le _ _).trans (by linarith [hval_bd t.2.2, hval_bd t.1]))
    have hi_sq : Integrable (fun t : BoundaryPoint P × BoundaryPoint P × BoundaryPoint P ↦
        ⟪u, t.2.2.val - t.1.val⟫ ^ 2) π :=
      Integrable.of_bound (hc_diff.pow 2).aestronglyMeasurable ((2 * R_bd) ^ 2)
        (ae_of_all _ fun t ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have h1 : |⟪u, t.2.2.val - t.1.val⟫| ≤ 2 * R_bd := by
            refine (abs_real_inner_le_norm u _).trans ?_
            rw [hu_norm, one_mul]
            exact (norm_sub_le _ _).trans (by linarith [hval_bd t.2.2, hval_bd t.1])
          exact pow_le_pow_left₀ (abs_nonneg _) h1 2)
    have hi_norm_sq : Integrable (fun t : BoundaryPoint P × BoundaryPoint P × BoundaryPoint P ↦
        ‖t.1.val - t.2.2.val‖ ^ 2) π :=
      Integrable.of_bound
        (((hval_cont.comp continuous_fst).sub
          (hval_cont.comp (continuous_snd.comp continuous_snd))).norm.pow 2).aestronglyMeasurable
        ((2 * R_bd) ^ 2) (ae_of_all _ fun t ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sub_le _ _).trans (by linarith [hval_bd t.1, hval_bd t.2.2])) 2)
    have hvar_nn : 0 ≤ ∫ t : BoundaryPoint P × BoundaryPoint P × BoundaryPoint P,
        (⟪u, t.2.2.val - t.1.val⟫ - L) ^ 2 ∂π :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ t : BoundaryPoint P × BoundaryPoint P × BoundaryPoint P,
        (⟪u, t.2.2.val - t.1.val⟫ - L) ^ 2 ∂π =
        ∫ t, ⟪u, t.2.2.val - t.1.val⟫ ^ 2 ∂π - L ^ 2 := by
      have hfun : (fun t : BoundaryPoint P × BoundaryPoint P × BoundaryPoint P ↦
          (⟪u, t.2.2.val - t.1.val⟫ - L) ^ 2) =
          (fun t ↦ ⟪u, t.2.2.val - t.1.val⟫ ^ 2 - (2 * L) * ⟪u, t.2.2.val - t.1.val⟫) +
            (fun _ ↦ L ^ 2) := by
        ext t; dsimp; ring
      have hsub_int : ∫ t, (⟪u, t.2.2.val - t.1.val⟫ ^ 2 - (2 * L) * ⟪u, t.2.2.val - t.1.val⟫) ∂π =
          (∫ t, ⟪u, t.2.2.val - t.1.val⟫ ^ 2 ∂π) - (2 * L) * ∫ t, ⟪u, t.2.2.val - t.1.val⟫ ∂π := by
        rw [integral_sub hi_sq (hi_f.const_mul _), integral_const_mul]
      have hadd_fun : (fun t : BoundaryPoint P × BoundaryPoint P × BoundaryPoint P ↦
            ⟪u, t.2.2.val - t.1.val⟫ ^ 2 - (2 * L) * ⟪u, t.2.2.val - t.1.val⟫) + (fun _ ↦ L ^ 2) =
          fun t ↦ (⟪u, t.2.2.val - t.1.val⟫ ^ 2 - (2 * L) * ⟪u, t.2.2.val - t.1.val⟫) + L ^ 2 := rfl
      have hadd_int : ∫ t,
            ((⟪u, t.2.2.val - t.1.val⟫ ^ 2 - (2 * L) * ⟪u, t.2.2.val - t.1.val⟫) + L ^ 2) ∂π =
          (∫ t, (⟪u, t.2.2.val - t.1.val⟫ ^ 2 - (2 * L) * ⟪u, t.2.2.val - t.1.val⟫) ∂π) +
            ∫ _ : BoundaryPoint P × BoundaryPoint P × BoundaryPoint P, L ^ 2 ∂π :=
        integral_add (hi_sq.sub (hi_f.const_mul _)) (integrable_const _)
      rw [hfun, hadd_fun, hadd_int, hsub_int, hmean_diff]
      simp only [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
        one_mul]
      ring
    have hsq_le : L ^ 2 ≤ ∫ t, ⟪u, t.2.2.val - t.1.val⟫ ^ 2 ∂π := by linarith
    exact hsq_le.trans (integral_mono hi_sq hi_norm_sq hpt)
  have hc_mid : Continuous (fun t : BoundaryPoint P × BoundaryPoint P × BoundaryPoint P ↦
      t.2.1.val - (1 / 2 : ℝ) • (t.1.val + t.2.2.val)) :=
    (hval_cont.comp (continuous_fst.comp continuous_snd)).sub
      (((hval_cont.comp continuous_fst).add
        (hval_cont.comp (continuous_snd.comp continuous_snd))).const_smul (1 / 2 : ℝ))
  have hi_mid : Integrable (fun t : BoundaryPoint P × BoundaryPoint P × BoundaryPoint P ↦
      ‖t.2.1.val - (1 / 2 : ℝ) • (t.1.val + t.2.2.val)‖ ^ 2) π :=
    Integrable.of_bound (hc_mid.norm.pow 2).aestronglyMeasurable ((2 * R_bd) ^ 2)
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hn : ‖t.2.1.val - (1 / 2 : ℝ) • (t.1.val + t.2.2.val)‖ ≤ 2 * R_bd := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          have ha : ‖t.1.val + t.2.2.val‖ ≤ 2 * R_bd := by
            linarith [norm_add_le t.1.val t.2.2.val, hval_bd t.1, hval_bd t.2.2]
          linarith [hval_bd t.2.1, ha]
        exact pow_le_pow_left₀ (norm_nonneg _) hn 2)
  have hmid_zero : ∫ t : BoundaryPoint P × BoundaryPoint P × BoundaryPoint P,
      ‖t.2.1.val - (1 / 2 : ℝ) • (t.1.val + t.2.2.val)‖ ^ 2 ∂π = 0 := by
    have hi_0 : Integrable (fun t : BoundaryPoint P × BoundaryPoint P × BoundaryPoint P ↦
        ‖t.1.val - t.2.1.val‖ ^ 2) π :=
      Integrable.of_bound
        (((hval_cont.comp continuous_fst).sub
          (hval_cont.comp (continuous_fst.comp continuous_snd))).norm.pow 2).aestronglyMeasurable
        ((2 * R_bd) ^ 2) (ae_of_all _ fun t ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sub_le _ _).trans (by linarith [hval_bd t.1, hval_bd t.2.1])) 2)
    have hi_1 : Integrable (fun t : BoundaryPoint P × BoundaryPoint P × BoundaryPoint P ↦
        ‖t.2.1.val - t.2.2.val‖ ^ 2) π :=
      Integrable.of_bound
        (((hval_cont.comp (continuous_fst.comp continuous_snd)).sub
          (hval_cont.comp (continuous_snd.comp continuous_snd))).norm.pow 2).aestronglyMeasurable
        ((2 * R_bd) ^ 2) (ae_of_all _ fun t ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sub_le _ _).trans (by linarith [hval_bd t.2.1, hval_bd t.2.2])) 2)
    have hi_01 : Integrable (fun t : BoundaryPoint P × BoundaryPoint P × BoundaryPoint P ↦
        ‖t.1.val - t.2.2.val‖ ^ 2) π :=
      Integrable.of_bound
        (((hval_cont.comp continuous_fst).sub
          (hval_cont.comp (continuous_snd.comp continuous_snd))).norm.pow 2).aestronglyMeasurable
        ((2 * R_bd) ^ 2) (ae_of_all _ fun t ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((norm_sub_le _ _).trans (by linarith [hval_bd t.1, hval_bd t.2.2])) 2)
    have hpar : ∀ t : BoundaryPoint P × BoundaryPoint P × BoundaryPoint P,
        (2 : ℝ) * ‖t.2.1.val - (1 / 2 : ℝ) • (t.1.val + t.2.2.val)‖ ^ 2 =
          ‖t.1.val - t.2.1.val‖ ^ 2 + ‖t.2.1.val - t.2.2.val‖ ^ 2 -
            (1 / 2 : ℝ) * ‖t.1.val - t.2.2.val‖ ^ 2 := fun t ↦ by
      have hv : (2 : ℝ) • (t.2.1.val - (1 / 2 : ℝ) • (t.1.val + t.2.2.val)) =
          (t.2.1.val - t.1.val) + (t.2.1.val - t.2.2.val) := by module
      have h1 := parallelogram_law_with_norm ℝ (t.2.1.val - t.1.val) (t.2.1.val - t.2.2.val)
      have h2 : (t.2.1.val - t.1.val) - (t.2.1.val - t.2.2.val) = t.2.2.val - t.1.val := by abel
      rw [← hv, h2, norm_smul, Real.norm_of_nonneg zero_le_two,
        norm_sub_rev t.2.1.val t.1.val, norm_sub_rev t.2.2.val t.1.val] at h1
      linarith
    have hpar_int : 2 * ∫ t, ‖t.2.1.val - (1 / 2 : ℝ) • (t.1.val + t.2.2.val)‖ ^ 2 ∂π =
        ∫ t, ‖t.1.val - t.2.1.val‖ ^ 2 ∂π + ∫ t, ‖t.2.1.val - t.2.2.val‖ ^ 2 ∂π -
          (1 / 2 : ℝ) * ∫ t, ‖t.1.val - t.2.2.val‖ ^ 2 ∂π := by
      rw [← integral_const_mul, integral_congr_ae (ae_of_all _ hpar)]
      calc ∫ t, (‖t.1.val - t.2.1.val‖ ^ 2 + ‖t.2.1.val - t.2.2.val‖ ^ 2 -
            (1 / 2 : ℝ) * ‖t.1.val - t.2.2.val‖ ^ 2) ∂π
          = (∫ t, (‖t.1.val - t.2.1.val‖ ^ 2 + ‖t.2.1.val - t.2.2.val‖ ^ 2) ∂π) -
              ∫ t, (1 / 2 : ℝ) * ‖t.1.val - t.2.2.val‖ ^ 2 ∂π :=
            integral_sub (hi_0.add hi_1) (hi_01.const_mul _)
        _ = (∫ t, ‖t.1.val - t.2.1.val‖ ^ 2 ∂π + ∫ t, ‖t.2.1.val - t.2.2.val‖ ^ 2 ∂π) -
              (1 / 2 : ℝ) * ∫ t, ‖t.1.val - t.2.2.val‖ ^ 2 ∂π := by
            rw [integral_add hi_0 hi_1, integral_const_mul]
    have hge0 : 0 ≤ ∫ t, ‖t.2.1.val - (1 / 2 : ℝ) • (t.1.val + t.2.2.val)‖ ^ 2 ∂π :=
      integral_nonneg fun _ ↦ sq_nonneg _
    linarith
  have hae_mid_eq : ∀ᵐ t ∂π, t.2.1.val = (1 / 2 : ℝ) • (t.1.val + t.2.2.val) := by
    have h0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hi_mid).mp hmid_zero
    filter_upwards [h0] with t ht
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ht))
  have hae_x : ∀ᵐ t ∂π, t.1 ∈ B₀ := by
    have hae0 : ∀ᵐ x ∂ν₀, x ∈ B₀ := by dsimp [ν₀]; rw [hμ₀_coe]; exact ae_cond_mem hB₀_m
    rw [← hπ_fst] at hae0
    exact ae_of_ae_map measurable_fst.aemeasurable hae0
  have hae_y : ∀ᵐ t ∂π, t.2.2 ∈ B₁ := by
    have hae1 : ∀ᵐ y ∂ν₁, y ∈ B₁ := by dsimp [ν₁]; rw [hμ₁_coe]; exact ae_cond_mem hB₁_m
    rw [← hπ_snd] at hae1
    exact ae_of_ae_map (measurable_snd.comp measurable_snd).aemeasurable hae1
  have hae_z_Bmid : ∀ᵐ t ∂π, t.2.1 ∈ B_mid := by
    filter_upwards [hae_mid_eq, hae_x, hae_y] with t hteq hx hy
    rw [hB₀_eq] at hx
    rw [hB₁_eq] at hy
    rw [hBmid_eq]
    refine ⟨?_, ?_⟩
    · rw [hteq, smul_add]
      exact F.convex hx.1 hy.1 (by norm_num) (by norm_num) (by norm_num)
    · rw [hteq]
      have hsub : (1 / 2 : ℝ) • (t.1.val + t.2.2.val) - p₀ =
          (1 / 2 : ℝ) • (t.1.val - c₀) + (1 / 2 : ℝ) • (t.2.2.val - c₁) := by
        rw [hc₀_def, hc₁_def]; module
      rw [hsub]
      calc ‖(1 / 2 : ℝ) • (t.1.val - c₀) + (1 / 2 : ℝ) • (t.2.2.val - c₁)‖
          ≤ ‖(1 / 2 : ℝ) • (t.1.val - c₀)‖ + ‖(1 / 2 : ℝ) • (t.2.2.val - c₁)‖ :=
            norm_add_le _ _
        _ = (1 / 2 : ℝ) * ‖t.1.val - c₀‖ + (1 / 2 : ℝ) * ‖t.2.2.val - c₁‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        _ < (1 / 2 : ℝ) * r + (1 / 2 : ℝ) * r := by linarith [hx.2, hy.2]
        _ = r := by ring
  have hη_compl : ν_m B_midᶜ = 0 := by
    have hm_mid : Measurable (fun t : BoundaryPoint P × BoundaryPoint P × BoundaryPoint P ↦
      t.2.1) :=
      measurable_fst.comp measurable_snd
    rw [← hπ_mid, Measure.map_apply hm_mid hBmid_m.compl]
    exact ae_iff.mp (hae_z_Bmid.mono fun _ ht ↦ ht)
  have hEnt_mid := neg_log_le_boltzmannEntropy_of_compl_zero hacη hBmid_m hBmid_pos hη_compl
  have hE₀ : TauCeti.boltzmannEntropy m ν₀ = ((-Real.log (m B₀).toReal : ℝ) : EReal) := by
    rw [show ν₀ = m[|B₀] from hμ₀_coe]
    exact boltzmannEntropy_cond m hB₀_m hB₀_ne
  have hE₁ : TauCeti.boltzmannEntropy m ν₁ = ((-Real.log (m B₁).toReal : ℝ) : EReal) := by
    rw [show ν₁ = m[|B₁] from hμ₁_coe]
    exact boltzmannEntropy_cond m hB₁_m hB₁_ne
  rw [hE₀, hE₁, hB₀_eq_mid, hB₁_eq_mid] at hEnt_le
  have hsum_ent : ((-Real.log (m B_mid).toReal : ℝ) : EReal) ≤
      ((-Real.log (m B_mid).toReal - K / 8 * dist μ₀ μ₁ ^ 2 : ℝ) : EReal) := by
    refine hEnt_mid.trans (hEnt_le.trans_eq ?_)
    norm_cast
    ring
  rw [EReal.coe_le_coe_iff] at hsum_ent
  have hpen : 0 < K / 8 * dist μ₀ μ₁ ^ 2 := by positivity
  linarith

/-- Abstract `CD(K, ∞)` midpoint step extracted to avoid unfolding `BoundaryPolytopeMMS` during
`IsGeodesicSegment` / `ConvexAlong` unification. -/
-- tier: T2
private theorem boundaryPolytopeMMS_cd_step {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X]
    (M : TauCeti.MetricMeasureSpace X) [IsProbabilityMeasure M.reference]
    {K : ℝ} (hK : 0 < K) (hCD_inf : M.CurvatureDimensionInfinity K)
    {μ₀ μ₁ : TauCeti.WassersteinSpace 2 X}
    (hE₀_nt : TauCeti.boltzmannEntropy M.reference
      ((μ₀ : ProbabilityMeasure X) : Measure X) ≠ ⊤)
    (hE₁_nt : TauCeti.boltzmannEntropy M.reference
      ((μ₁ : ProbabilityMeasure X) : Measure X) ≠ ⊤)
    (hmid : ∀ η : TauCeti.WassersteinSpace 2 X,
      ((η : ProbabilityMeasure X) : Measure X) ≪ M.reference →
      dist μ₀ η ≤ (1 / 2 : ℝ) * dist μ₀ μ₁ →
      dist η μ₁ ≤ (1 / 2 : ℝ) * dist μ₀ μ₁ →
      ∀ K' : ℝ, 0 < K' →
      ¬ (TauCeti.boltzmannEntropy M.reference ((η : ProbabilityMeasure X) : Measure X) ≤
          ((1 / 2 : ℝ) : EReal) *
            TauCeti.boltzmannEntropy M.reference ((μ₀ : ProbabilityMeasure X) : Measure X) +
          ((1 / 2 : ℝ) : EReal) *
            TauCeti.boltzmannEntropy M.reference ((μ₁ : ProbabilityMeasure X) : Measure X) -
          ((K' / 8 * dist μ₀ μ₁ ^ 2 : ℝ) : EReal))) :
    False := by
  obtain ⟨γ, hγ_geod, hγ_conv⟩ := hCD_inf.exists_isGeodesicSegment_convexAlong hE₀_nt hE₁_nt
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hL0 : dist μ₀ (γ (1 / 2)) ≤ (1 / 2 : ℝ) * dist μ₀ μ₁ := by
    have hd0 := hγ_geod.dist_eq 0 ⟨le_rfl, zero_le_one⟩ (1 / 2) ht
    rw [hγ_geod.source] at hd0
    have habs : |(0 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
    rw [hd0, habs]
  have hL1 : dist (γ (1 / 2)) μ₁ ≤ (1 / 2 : ℝ) * dist μ₀ μ₁ := by
    have hd1 := hγ_geod.dist_eq (1 / 2) ht 1 ⟨zero_le_one, le_rfl⟩
    rw [hγ_geod.target] at hd1
    have habs : |(1 / 2 : ℝ) - 1| = 1 / 2 := by norm_num
    rw [hd1, habs]
  have hEnt := (TauCeti.convexAlong_def.mp hγ_conv) (1 / 2) ht
  rw [hγ_geod.source, hγ_geod.target] at hEnt
  have hEnt' : TauCeti.boltzmannEntropy M.reference
      ((γ (1 / 2) : ProbabilityMeasure X) : Measure X) ≤
      ((1 / 2 : ℝ) : EReal) * TauCeti.boltzmannEntropy M.reference
        ((μ₀ : ProbabilityMeasure X) : Measure X) +
      ((1 / 2 : ℝ) : EReal) * TauCeti.boltzmannEntropy M.reference
        ((μ₁ : ProbabilityMeasure X) : Measure X) -
      ((K / 8 * dist μ₀ μ₁ ^ 2 : ℝ) : EReal) := by
    refine hEnt.trans_eq ?_
    have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have heq : K / 2 * (1 / 2 : ℝ) * (1 / 2 : ℝ) * dist μ₀ μ₁ ^ 2 =
        K / 8 * dist μ₀ μ₁ ^ 2 := by ring
    rw [hhalf, heq]
  have hacη : ((γ (1 / 2) : ProbabilityMeasure X) : Measure X) ≪ M.reference := by
    by_contra hnac
    have htop := TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hnac
    rw [htop] at hEnt'
    have hbot₀ := TauCeti.boltzmannEntropy_ne_bot (m := M.reference)
      (μ := ((μ₀ : ProbabilityMeasure X) : Measure X))
    have hbot₁ := TauCeti.boltzmannEntropy_ne_bot (m := M.reference)
      (μ := ((μ₁ : ProbabilityMeasure X) : Measure X))
    rw [← EReal.coe_toReal hE₀_nt hbot₀, ← EReal.coe_toReal hE₁_nt hbot₁] at hEnt'
    have hlt : (((1 / 2 : ℝ) * (TauCeti.boltzmannEntropy M.reference
          ((μ₀ : ProbabilityMeasure X) : Measure X)).toReal +
        (1 / 2 : ℝ) * (TauCeti.boltzmannEntropy M.reference
          ((μ₁ : ProbabilityMeasure X) : Measure X)).toReal -
        K / 8 * dist μ₀ μ₁ ^ 2 : ℝ) : EReal) < ⊤ := EReal.coe_lt_top _
    have hle : (⊤ : EReal) ≤ (((1 / 2 : ℝ) * (TauCeti.boltzmannEntropy M.reference
          ((μ₀ : ProbabilityMeasure X) : Measure X)).toReal +
        (1 / 2 : ℝ) * (TauCeti.boltzmannEntropy M.reference
          ((μ₁ : ProbabilityMeasure X) : Measure X)).toReal -
        K / 8 * dist μ₀ μ₁ ^ 2 : ℝ) : EReal) := by
      refine hEnt'.trans_eq ?_; push_cast; rfl
    exact (not_le_of_gt hlt) hle
  exact hmid (γ (1 / 2)) hacη hL0 hL1 K hK hEnt'

/-- Helper: for any full-dimensional convex $d$-polytope (`3 ≤ d`), picking a flat ball inside a
facet interior yields equal-mass conditional laws `μ₀, μ₁` whose `0`-rough midpoint (or `W₂`
geodesic midpoint) is forced onto the midpoint ball `B_mid` of equal measure, refuting positive
`RoughCurv 0 K` and `CurvatureDimension K N` for every `K > 0`, `N ≥ 1`. -/
-- tier: T2
theorem boundaryPolytopeMMS_not_pos_curv_and_cd {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) :
    (∀ K : ℝ, 0 < K → ¬ RoughCurv (BoundaryPolytopeMMS P) 0 K) ∧
    (∀ K N : ℝ, 0 < K → 1 ≤ N → ¬ (BoundaryPolytopeMMS P).CurvatureDimension K N) := by
  classical
  have hd2 : 2 ≤ d := by omega
  obtain ⟨x_init⟩ := BoundaryPoint.nonempty P (by omega)
  have hx_fr := x_init.mem_frontier
  rw [P.frontier_eq_biUnion_facets] at hx_fr
  obtain ⟨F, _, hxF⟩ := Set.mem_iUnion₂.mp hx_fr
  set A : AffineSubspace ℝ (Euc d) := affineSpan ℝ F.carrier
  have hA_ne : Nonempty A := ⟨⟨x_init.val, subset_affineSpan ℝ F.carrier hxF⟩⟩
  obtain ⟨p₀, hp₀_int⟩ := (intrinsicInterior_nonempty F.convex).mpr F.nonempty
  have hp₀_mem : p₀ ∈ F.carrier := intrinsicInterior_subset hp₀_int
  obtain ⟨p₀A, hp₀A_nhds, hp₀A_eq⟩ := hp₀_int
  have hopen_pre : ((↑) : A → Euc d) ⁻¹' F.carrier ∈ 𝓝 p₀A :=
    mem_interior_iff_mem_nhds.mp hp₀A_nhds
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp hopen_pre
  have hdim : Module.finrank ℝ A.direction = d - 1 := by
    rw [direction_affineSpan]
    have := F.finrank_add_one
    omega
  have hfin_pos : 0 < Module.finrank ℝ A.direction := by omega
  have : Nontrivial A.direction :=
    Module.finrank_pos_iff.mp hfin_pos
  obtain ⟨v_nz, hv_nz⟩ := exists_ne (0 : A.direction)
  let u : A.direction := (‖v_nz‖⁻¹) • v_nz
  have hu_norm : ‖(u : Euc d)‖ = 1 := by
    have hv_pos : 0 < ‖v_nz‖ := norm_pos_iff.mpr hv_nz
    change ‖(‖v_nz‖⁻¹) • (v_nz : Euc d)‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos]
    exact inv_mul_cancel₀ hv_pos.ne'
  let L : ℝ := ρ / 2
  let r : ℝ := ρ / 8
  have hL_pos : 0 < L := by dsimp [L]; linarith
  have hr_pos : 0 < r := by dsimp [r]; linarith
  let c₀ : Euc d := p₀ - (L / 2) • (u : Euc d)
  let c₁ : Euc d := p₀ + (L / 2) • (u : Euc d)
  let B_of : Euc d → Set (BoundaryPoint P) := fun c ↦
    {z : BoundaryPoint P | z.val ∈ F.carrier ∧ ‖z.val - c‖ < r}
  let B₀ := B_of c₀
  let B₁ := B_of c₁
  let B_mid := B_of p₀
  have hval_cont : Continuous (fun z : BoundaryPoint P ↦ z.val) :=
    (BoundaryPoint.lipschitzWith_one_val P).continuous
  have hB_meas (c : Euc d) : MeasurableSet (B_of c) := by
    have h1 : IsClosed {z : BoundaryPoint P | z.val ∈ F.carrier} :=
      F.isClosed.preimage hval_cont
    have h2 : IsOpen {z : BoundaryPoint P | ‖z.val - c‖ < r} :=
      isOpen_lt (hval_cont.sub continuous_const).norm continuous_const
    exact h1.measurableSet.inter h2.measurableSet
  let shiftVec : A.direction := (L / 2) • u
  have hball_F : ∀ {c : Euc d} {w : Euc d}, (c = c₀ ∨ c = c₁ ∨ c = p₀) →
      w ∈ A → ‖w - c‖ < r → w ∈ F.carrier := by
    intro c w hc hwA hwr
    have hw_dist : ‖w - p₀‖ < ρ := by
      rcases hc with rfl | rfl | rfl
      · have hsub : w - p₀ = (w - c₀) - (L / 2) • (u : Euc d) := by dsimp [c₀]; abel
        rw [hsub]
        calc ‖(w - c₀) - (L / 2) • (u : Euc d)‖
            ≤ ‖w - c₀‖ + ‖(L / 2) • (u : Euc d)‖ := norm_sub_le _ _
          _ = ‖w - c₀‖ + (L / 2) * ‖(u : Euc d)‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hL_pos)]
          _ < r + L / 2 := by rw [hu_norm, mul_one]; linarith
          _ = (3 / 8 : ℝ) * ρ := by dsimp [r, L]; ring
          _ < ρ := by linarith
      · have hsub : w - p₀ = (w - c₁) + (L / 2) • (u : Euc d) := by dsimp [c₁]; abel
        rw [hsub]
        calc ‖(w - c₁) + (L / 2) • (u : Euc d)‖
            ≤ ‖w - c₁‖ + ‖(L / 2) • (u : Euc d)‖ := norm_add_le _ _
          _ = ‖w - c₁‖ + (L / 2) * ‖(u : Euc d)‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hL_pos)]
          _ < r + L / 2 := by rw [hu_norm, mul_one]; linarith
          _ = (3 / 8 : ℝ) * ρ := by dsimp [r, L]; ring
          _ < ρ := by linarith
      · dsimp [r] at hwr; linarith
    exact hρ_sub (show (⟨w, hwA⟩ : A) ∈ Metric.ball p₀A ρ from Metric.mem_ball.mpr (by
      rw [Subtype.dist_eq, hp₀A_eq, dist_eq_norm]
      exact hw_dist))
  let m := (BoundaryPolytopeMMS P).reference
  have hm_eq_area : m = boundaryMeasure P := reference_boundaryPolytopeMMS P
  have hB_trans_mass (S : Set (BoundaryPoint P)) (c : Euc d) (hc_aff : c ∈ A)
      (hc : c = c₀ ∨ c = c₁ ∨ c = p₀) :
      m (B_of c ∩ S) = (boundaryArea P)⁻¹ * (volume : Measure A.direction)
        {v : A.direction | ‖(v : Euc d) - (c - p₀)‖ < r ∧
          ∃ z ∈ S, z.val = ((v +ᵥ p₀A : A) : Euc d)} := by
    have hsubF : B_of c ∩ S ⊆ facetSet P F := fun z hz ↦ hz.1.1
    rw [hm_eq_area, boundaryMeasure, smul_apply, smul_eq_mul,
      boundaryHausdorffMeasure_facet_subset_eq_euc P hd2 F hsubF]
    have hinter : (BoundaryPoint.val '' (B_of c ∩ S)) ∩ (A : Set (Euc d)) =
        BoundaryPoint.val '' (B_of c ∩ S) :=
      inter_eq_left.mpr fun w ⟨z, hz, hw⟩ ↦ hw ▸ subset_affineSpan ℝ F.carrier hz.1.1
    rw [← hdim, ← hinter, ← AffineSubspace.volume_preimage_coe_vadd A p₀A]
    congr 2
    ext v
    simp only [mem_preimage, mem_image, mem_inter_iff, mem_ofPred_eq, B_of]
    constructor
    · rintro ⟨z, ⟨⟨hzF, hzr⟩, hzS⟩, hzv⟩
      have hsub : ((v +ᵥ p₀A : A) : Euc d) - c = (v : Euc d) - (c - p₀) := by
        change (v : Euc d) + (p₀A : Euc d) - c = (v : Euc d) - (c - p₀)
        rw [hp₀A_eq]; abel
      rw [hzv, hsub] at hzr
      exact ⟨hzr, z, hzS, hzv⟩
    · rintro ⟨hvr, z, hzS, hzv⟩
      have hzvA : ((v +ᵥ p₀A : A) : Euc d) ∈ A := (v +ᵥ p₀A).2
      have hnorm : ‖((v +ᵥ p₀A : A) : Euc d) - c‖ < r := by
        change ‖(v : Euc d) + (p₀A : Euc d) - c‖ < r
        rw [hp₀A_eq]
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hvr
      have hzF : z.val ∈ F.carrier := hzv.symm ▸ hball_F hc hzvA hnorm
      exact ⟨z, ⟨⟨hzF, hzv.symm ▸ hnorm⟩, hzS⟩, hzv⟩
  have hc₀_aff : c₀ ∈ A := by
    have hp₀_aff : p₀ ∈ A := hp₀A_eq ▸ p₀A.2
    have hsm : (-(L / 2) • (u : Euc d)) ∈ A.direction :=
      Submodule.smul_mem _ _ u.2
    simpa [c₀, vadd_eq_add, add_comm, sub_eq_add_neg, neg_smul] using
      AffineSubspace.vadd_mem_of_mem_direction hsm hp₀_aff
  have hc₁_aff : c₁ ∈ A := by
    have hp₀_aff : p₀ ∈ A := hp₀A_eq ▸ p₀A.2
    have hsm : ((L / 2) • (u : Euc d)) ∈ A.direction :=
      Submodule.smul_mem _ _ u.2
    simpa [c₁, vadd_eq_add, add_comm] using
      AffineSubspace.vadd_mem_of_mem_direction hsm hp₀_aff
  have hp₀_aff : p₀ ∈ A := hp₀A_eq ▸ p₀A.2
  have hB_mass_eq (c : Euc d) (hc_aff : c ∈ A) (hc : c = c₀ ∨ c = c₁ ∨ c = p₀) :
      m (B_of c) = (boundaryArea P)⁻¹ * (volume : Measure A.direction) (Metric.ball 0 r) := by
    have hinter : B_of c = B_of c ∩ Set.univ := (inter_univ _).symm
    rw [hinter, hB_trans_mass Set.univ c hc_aff hc]
    congr 1
    let d_dir : A.direction := ⟨c - p₀, by
      rw [← hp₀A_eq]
      exact AffineSubspace.vsub_mem_direction hc_aff p₀A.2⟩
    have hset : {v : A.direction | ‖(v : Euc d) - (c - p₀)‖ < r ∧
        ∃ z ∈ (Set.univ : Set (BoundaryPoint P)), z.val = ((v +ᵥ p₀A : A) : Euc d)} =
        (fun v : A.direction ↦ v - d_dir) ⁻¹' Metric.ball 0 r := by
      ext v
      simp only [mem_ofPred_eq, mem_preimage, Metric.mem_ball, dist_zero_right]
      constructor
      · rintro ⟨hv, _⟩
        simpa [d_dir, Subtype.dist_eq, dist_eq_norm] using hv
      · intro hv
        have hnorm : ‖(v : Euc d) - (c - p₀)‖ < r := by
          simpa [d_dir, Subtype.dist_eq, dist_eq_norm] using hv
        have hnorm' : ‖((v +ᵥ p₀A : A) : Euc d) - c‖ < r := by
          change ‖(v : Euc d) + (p₀A : Euc d) - c‖ < r
          rw [hp₀A_eq]
          simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hnorm
        have hvF : ((v +ᵥ p₀A : A) : Euc d) ∈ F.carrier := hball_F hc (v +ᵥ p₀A).2 hnorm'
        exact ⟨hnorm, ⟨_, F.subset_frontier hvF⟩, mem_univ _, rfl⟩
    rw [hset, show (fun v : A.direction ↦ v - d_dir) = (fun v : A.direction ↦ v + (-d_dir)) from
      funext (fun _ ↦ sub_eq_add_neg _ _), measure_preimage_add_right]
  have hB₀_eq_mid : m B₀ = m B_mid := by
    rw [hB_mass_eq c₀ hc₀_aff (Or.inl rfl), hB_mass_eq p₀ hp₀_aff (Or.inr (Or.inr rfl))]
  have hB₁_eq_mid : m B₁ = m B_mid := by
    rw [hB_mass_eq c₁ hc₁_aff (Or.inr (Or.inl rfl)), hB_mass_eq p₀ hp₀_aff (Or.inr (Or.inr rfl))]
  have hB_mid_pos : 0 < m B_mid := by
    rw [hB_mass_eq p₀ hp₀_aff (Or.inr (Or.inr rfl))]
    exact ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (boundaryArea_lt_top P hd2).ne)
      (Metric.measure_ball_pos volume 0 hr_pos).ne'
  have hB₀_pos : 0 < m B₀ := hB₀_eq_mid ▸ hB_mid_pos
  have hB₁_pos : 0 < m B₁ := hB₁_eq_mid ▸ hB_mid_pos
  have hB₀_ne : m B₀ ≠ 0 := hB₀_pos.ne'
  have hB₁_ne : m B₁ ≠ 0 := hB₁_pos.ne'
  have hB_mid_ne : m B_mid ≠ 0 := hB_mid_pos.ne'
  have : IsProbabilityMeasure m := by
    rw [hm_eq_area]; exact isProbabilityMeasure_boundaryMeasure P hd2
  obtain ⟨μ₀, hμ₀_coe, hμ₀_bdd, hμ₀_ac⟩ := TauCeti.WassersteinSpace.exists_coe_eq_cond
    (p := 2) (hB_meas c₀) (BoundedSpace.bounded_univ.subset (subset_univ _))
    hB₀_ne (measure_ne_top m _)
  obtain ⟨μ₁, hμ₁_coe, hμ₁_bdd, hμ₁_ac⟩ := TauCeti.WassersteinSpace.exists_coe_eq_cond
    (p := 2) (hB_meas c₁) (BoundedSpace.bounded_univ.subset (subset_univ _))
    hB₁_ne (measure_ne_top m _)
  let T_shift : BoundaryPoint P → BoundaryPoint P := fun z ↦
    if hz : z ∈ B₀ then
      ⟨z.val + L • (u : Euc d), by
        have hzp0 : z.val ∈ A := subset_affineSpan ℝ F.carrier hz.1
        have haddA : z.val + L • (u : Euc d) ∈ A := by
          have hsm : L • (u : Euc d) ∈ A.direction := Submodule.smul_mem _ L u.2
          simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hsm hzp0
        have hnorm : ‖z.val + L • (u : Euc d) - c₁‖ < r := by
          have heq : z.val + L • (u : Euc d) - c₁ = z.val - c₀ := by
            dsimp [c₀, c₁]
            rw [show L • (u : Euc d) = (L / 2) • (u : Euc d) + (L / 2) • (u : Euc d) by
              rw [← add_smul]; norm_num]
            abel
          rw [heq]
          exact hz.2
        exact F.subset_frontier (hball_F (Or.inr (Or.inl rfl)) haddA hnorm)⟩
    else z
  have hT_meas : Measurable T_shift := by
    let f : BoundaryPoint P → ↥(frontier P.carrier) := fun z ↦
      if hz : z ∈ B₀ then
        ⟨z.val + L • (u : Euc d), by
          have hzp0 : z.val ∈ A := subset_affineSpan ℝ F.carrier hz.1
          have haddA : z.val + L • (u : Euc d) ∈ A := by
            have hsm : L • (u : Euc d) ∈ A.direction := Submodule.smul_mem _ L u.2
            simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hsm hzp0
          have hnorm : ‖z.val + L • (u : Euc d) - c₁‖ < r := by
            have heq : z.val + L • (u : Euc d) - c₁ = z.val - c₀ := by
              dsimp [c₀, c₁]
              rw [show L • (u : Euc d) = (L / 2) • (u : Euc d) + (L / 2) • (u : Euc d) by
                rw [← add_smul]; norm_num]
              abel
            rw [heq]; exact hz.2
          exact F.subset_frontier (hball_F (Or.inr (Or.inl rfl)) haddA hnorm)⟩
      else z.toFrontier
    have hf_val : Measurable (fun z : BoundaryPoint P ↦ (f z : Euc d)) := by
      have hval_meas : Measurable (fun z : BoundaryPoint P ↦ z.val) := hval_cont.measurable
      have h_ite : Measurable (fun z : BoundaryPoint P ↦
          if z ∈ B₀ then z.val + L • (u : Euc d) else z.val) :=
        Measurable.ite (hB_meas c₀) (hval_meas.add_const _) hval_meas
      have h_eq : (fun z : BoundaryPoint P ↦ (f z : Euc d)) =
          fun z ↦ if z ∈ B₀ then z.val + L • (u : Euc d) else z.val := by
        ext z; by_cases hz : z ∈ B₀ <;> simp [f, hz, BoundaryPoint.toFrontier]
      rw [h_eq]
      exact h_ite
    have hf_meas : Measurable f := hf_val.subtype_mk
    have hof_cont : Continuous (BoundaryPoint.ofFrontier : ↥(frontier P.carrier) →
      BoundaryPoint P) :=
      (BoundaryPoint.lipschitzWith_ofFrontier P hd2).continuous
    have hT_eq : T_shift = BoundaryPoint.ofFrontier ∘ f := by
      ext z
      by_cases hz : z ∈ B₀ <;> simp [T_shift, f, hz, BoundaryPoint.ofFrontier,
        BoundaryPoint.toFrontier]
    rw [hT_eq]
    exact hof_cont.measurable.comp hf_meas
  have hμ₁_eq_map : ((μ₁ : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P)) =
      ((μ₀ : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P)).map T_shift := by
    rw [hμ₀_coe, hμ₁_coe]
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply hT_meas hS, cond_apply (hB_meas c₁), cond_apply (hB_meas c₀),
      hB₀_eq_mid, hB₁_eq_mid]
    congr 1
    have hpre_eq : B₀ ∩ T_shift ⁻¹' S =
        B₀ ∩ {z : BoundaryPoint P | z ∈ B₀ ∧
          ∃ w ∈ B₁ ∩ S, w.val = z.val + L • (u : Euc d)} := by
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
      constructor
      · rintro ⟨hz₀, hzS⟩
        have heq : (T_shift z).val = z.val + L • (u : Euc d) := by simp [T_shift, hz₀]
        refine ⟨hz₀, hz₀, T_shift z, ⟨⟨?_, ?_⟩, hzS⟩, heq⟩
        · have hzp0 : z.val ∈ A := subset_affineSpan ℝ F.carrier hz₀.1
          have haddA : z.val + L • (u : Euc d) ∈ A := by
            simpa [vadd_eq_add, add_comm] using
              AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ L u.2) hzp0
          have hnorm : ‖z.val + L • (u : Euc d) - c₁‖ < r := by
            have hsub : z.val + L • (u : Euc d) - c₁ = z.val - c₀ := by
              dsimp [c₀, c₁]
              rw [show L • (u : Euc d) = (L / 2) • (u : Euc d) + (L / 2) • (u : Euc d) by
                rw [← add_smul]; norm_num]
              abel
            rw [hsub]; exact hz₀.2
          exact heq ▸ hball_F (Or.inr (Or.inl rfl)) haddA hnorm
        · rw [heq]
          have hsub : z.val + L • (u : Euc d) - c₁ = z.val - c₀ := by
            dsimp [c₀, c₁]
            rw [show L • (u : Euc d) = (L / 2) • (u : Euc d) + (L / 2) • (u : Euc d) by
              rw [← add_smul]; norm_num]
            abel
          rw [hsub]; exact hz₀.2
      · rintro ⟨hz₀, _, w, ⟨hwB, hwS⟩, hwval⟩
        have heqw : T_shift z = w := BoundaryPoint.ext (by simp [T_shift, hz₀, hwval])
        exact ⟨hz₀, heqw ▸ hwS⟩
    have hL_trans : m (B₀ ∩ T_shift ⁻¹' S) = m (B₁ ∩ S) := by
      rw [hB_trans_mass (T_shift ⁻¹' S) c₀ hc₀_aff (Or.inl rfl),
        hB_trans_mass S c₁ hc₁_aff (Or.inr (Or.inl rfl))]
      congr 1
      let sh : A.direction := L • u
      have hset : {v : A.direction | ‖(v : Euc d) - (c₀ - p₀)‖ < r ∧
          ∃ z ∈ T_shift ⁻¹' S, z.val = ((v +ᵥ p₀A : A) : Euc d)} =
          (fun v : A.direction ↦ v + sh) ⁻¹'
            {v : A.direction | ‖(v : Euc d) - (c₁ - p₀)‖ < r ∧
              ∃ w ∈ S, w.val = ((v +ᵥ p₀A : A) : Euc d)} := by
        ext v
        simp only [mem_ofPred_eq, mem_preimage]
        have hsub_c : ((v + sh : A.direction) : Euc d) - (c₁ - p₀) = (v : Euc d) - (c₀ - p₀) := by
          change (v : Euc d) + L • (u : Euc d) - (c₁ - p₀) = (v : Euc d) - (c₀ - p₀)
          dsimp [c₀, c₁]
          rw [show L • (u : Euc d) = (L / 2) • (u : Euc d) + (L / 2) • (u : Euc d) by
            rw [← add_smul]; norm_num]
          abel
        constructor
        · rintro ⟨hvr, z, hzS, hzv⟩
          refine ⟨hsub_c ▸ hvr, T_shift z, hzS, ?_⟩
          have hzB₀ : z ∈ B₀ := by
            refine ⟨hball_F (Or.inl rfl) (hzv ▸ (v +ᵥ p₀A).2) ?_, ?_⟩
            · rw [hzv]; change ‖(v : Euc d) + (p₀A : Euc d) - c₀‖ < r
              rw [hp₀A_eq]
              simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hvr
            · rw [hzv]; change ‖(v : Euc d) + (p₀A : Euc d) - c₀‖ < r
              rw [hp₀A_eq]
              simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hvr
          change (T_shift z).val = (((v + sh : A.direction) +ᵥ p₀A : A) : Euc d)
          simp only [T_shift, hzB₀, ↓reduceDIte]
          rw [hzv]
          change ((v +ᵥ p₀A : A) : Euc d) + L • (u : Euc d) =
            (v : Euc d) + L • (u : Euc d) + (p₀A : Euc d)
          change (v : Euc d) + (p₀A : Euc d) + L • (u : Euc d) = _
          abel
        · rintro ⟨hvr, w, hwS, hwv⟩
          have hvr' : ‖(v : Euc d) - (c₀ - p₀)‖ < r := by rwa [← hsub_c]
          have hvF : ((v +ᵥ p₀A : A) : Euc d) ∈ F.carrier :=
            hball_F (Or.inl rfl) (v +ᵥ p₀A).2 (by
              change ‖(v : Euc d) + (p₀A : Euc d) - c₀‖ < r
              rw [hp₀A_eq]
              simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hvr')
          let z : BoundaryPoint P := ⟨((v +ᵥ p₀A : A) : Euc d), F.subset_frontier hvF⟩
          have hzB₀ : z ∈ B₀ := ⟨hvF, by
            change ‖(v : Euc d) + (p₀A : Euc d) - c₀‖ < r
            rw [hp₀A_eq]
            simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hvr'⟩
          have hTz_w : T_shift z = w := BoundaryPoint.ext (by
            simp only [T_shift, hzB₀, ↓reduceDIte]
            rw [hwv]
            change ((v +ᵥ p₀A : A) : Euc d) + L • (u : Euc d) =
              (v : Euc d) + L • (u : Euc d) + (p₀A : Euc d)
            change (v : Euc d) + (p₀A : Euc d) + L • (u : Euc d) = _
            abel)
          exact ⟨hvr', z, hTz_w ▸ hwS, rfl⟩
      rw [hset, measure_preimage_add_right]
    exact hL_trans.symm
  have hdist01_le : dist μ₀ μ₁ ≤ L := by
    let ν₀ := ((μ₀ : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P))
    let ν₁ := ((μ₁ : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P))
    let q_tr : Measure (BoundaryPoint P × BoundaryPoint P) :=
      ν₀.map (fun z ↦ (z, T_shift z))
    have hm_pair : Measurable (fun z : BoundaryPoint P ↦ (z, T_shift z)) :=
      measurable_id.prodMk hT_meas
    have hq_tr : TauCeti.IsCoupling q_tr ν₀ ν₁ := by
      refine ⟨?_, ?_⟩
      · change (ν₀.map (fun z : BoundaryPoint P ↦ (z, T_shift z))).map Prod.fst = ν₀
        rw [Measure.map_map measurable_fst hm_pair]
        exact Measure.map_id
      · change (ν₀.map (fun z : BoundaryPoint P ↦ (z, T_shift z))).map Prod.snd = ν₁
        rw [Measure.map_map measurable_snd hm_pair]
        exact hμ₁_eq_map.symm
    have hW : TauCeti.wassersteinEDist 2 ν₀ ν₁ ^ (2 : ℝ) ≤
        ∫⁻ p, edist p.1 p.2 ^ (2 : ℝ) ∂q_tr := by
      have hle := TauCeti.wassersteinEDist_le hq_tr 2
      have hpow := ENNReal.rpow_le_rpow hle zero_le_two
      refine hpow.trans_eq ?_
      rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top
        measurable_edist.aemeasurable]
      simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_mul]
      rw [inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    have hle_L : ∫⁻ p, edist p.1 p.2 ^ (2 : ℝ) ∂q_tr ≤ ENNReal.ofReal (L ^ 2) := by
      rw [lintegral_map ((measurable_edist).pow_const _) hm_pair]
      have hae₀ : ∀ᵐ z ∂ν₀, z ∈ B₀ := by dsimp [ν₀]; rw [hμ₀_coe]; exact ae_cond_mem (hB_meas c₀)
      calc ∫⁻ z, edist z (T_shift z) ^ (2 : ℝ) ∂ν₀
          ≤ ∫⁻ _, ENNReal.ofReal (L ^ 2) ∂ν₀ := by
            refine lintegral_mono_ae (hae₀.mono fun z hz ↦ ?_)
            have hTzB₁ : (T_shift z).val ∈ F.carrier := by
              have heq : (T_shift z).val = z.val + L • (u : Euc d) := by
                simp only [T_shift, hz, ↓reduceDIte]
              rw [heq]
              have hzp0 : z.val ∈ A := subset_affineSpan ℝ F.carrier hz.1
              have haddA : z.val + L • (u : Euc d) ∈ A := by
                simpa [vadd_eq_add, add_comm] using
                  AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ L u.2) hzp0
              have hsub : z.val + L • (u : Euc d) - c₁ = z.val - c₀ := by
                dsimp [c₀, c₁]
                rw [show L • (u : Euc d) = (L / 2) • (u : Euc d) + (L / 2) • (u : Euc d) by
                  rw [← add_smul]; norm_num]
                abel
              exact hball_F (Or.inr (Or.inl rfl)) haddA (hsub ▸ hz.2)
            have hdist_eq : dist z (T_shift z) = L := by
              rw [facet_segment_boundaryDist_eq_norm P hd2 F hz.1 hTzB₁]
              have heq : (T_shift z).val = z.val + L • (u : Euc d) := by simp [T_shift, hz]
              rw [heq, show z.val - (z.val + L • (u : Euc d)) = -(L • (u : Euc d)) by abel,
                norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hL_pos, hu_norm, mul_one]
            rw [edist_dist, hdist_eq, ENNReal.ofReal_rpow_of_nonneg hL_pos.le zero_le_two,
              Real.rpow_two]
        _ = ENNReal.ofReal (L ^ 2) := by simp
    have hsq : dist μ₀ μ₁ ^ 2 ≤ L ^ 2 := by
      have h1 : TauCeti.wassersteinEDist 2 ν₀ ν₁ ^ (2 : ℝ) ≤ ENNReal.ofReal (L ^ 2) :=
        hW.trans hle_L
      have hfin : TauCeti.wassersteinEDist 2 ν₀ ν₁ ≠ ⊤ :=
        TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ₀ μ₁
      have h1' : ENNReal.ofReal (dist μ₀ μ₁) ^ 2 ≤ ENNReal.ofReal (L ^ 2) := by
        simpa [TauCeti.WassersteinSpace.dist_def, ENNReal.ofReal_toReal hfin, ENNReal.rpow_two,
          ν₀, ν₁] using h1
      rw [← ENNReal.ofReal_pow dist_nonneg 2] at h1'
      exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg L)).mp h1'
    exact (abs_le_of_sq_le_sq' hsq hL_pos.le).2
  have hdist01_pos : 0 < dist μ₀ μ₁ := by
    by_contra h0
    have heq0 : dist μ₀ μ₁ = 0 := le_antisymm (not_lt.mp h0) dist_nonneg
    have hμeq : μ₀ = μ₁ := dist_eq_zero.mp heq0
    have hmeas_eq : ((μ₀ : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P)) =
        ((μ₁ : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P)) :=
      congrArg (fun x : TauCeti.WassersteinSpace 2 (BoundaryPoint P) ↦
        ((x : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P))) hμeq
    have hae0 : ∀ᵐ z ∂((μ₀ : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P)),
        z ∈ B₀ := hμ₀_coe ▸ ae_cond_mem (hB_meas c₀)
    have hae1 : ∀ᵐ z ∂((μ₀ : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P)),
        z ∈ B₁ := hmeas_eq ▸ (hμ₁_coe ▸ ae_cond_mem (hB_meas c₁))
    obtain ⟨z, hz₀, hz₁⟩ := (hae0.and hae1).exists
    have hnorm_c : dist c₀ c₁ = L := by
      rw [dist_eq_norm, show c₀ - c₁ = -(L • (u : Euc d)) by
        dsimp [c₀, c₁]
        rw [show L • (u : Euc d) = (L / 2) • (u : Euc d) + (L / 2) • (u : Euc d) by
          rw [← add_smul]; norm_num]
        abel, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hL_pos, hu_norm, mul_one]
    have hd0 : dist z.val c₀ < r := by simpa [dist_eq_norm] using hz₀.2
    have hd1 : dist z.val c₁ < r := by simpa [dist_eq_norm] using hz₁.2
    have htri' : dist c₀ c₁ ≤ dist z.val c₀ + dist z.val c₁ := by
      simpa [dist_comm] using dist_triangle c₀ z.val c₁
    have h2r : 2 * r < L := by dsimp [r, L]; linarith
    linarith
  have hmid_contradiction : ∀ η : TauCeti.WassersteinSpace 2 (BoundaryPoint P),
      ((η : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P)) ≪ m →
      dist μ₀ η ≤ (1 / 2 : ℝ) * dist μ₀ μ₁ →
      dist η μ₁ ≤ (1 / 2 : ℝ) * dist μ₀ μ₁ →
      ∀ K : ℝ, 0 < K →
      ¬ (TauCeti.boltzmannEntropy m ((η : ProbabilityMeasure (BoundaryPoint P)) : Measure
        (BoundaryPoint P)) ≤
          ((1 / 2 : ℝ) : EReal) *
            TauCeti.boltzmannEntropy m ((μ₀ : ProbabilityMeasure (BoundaryPoint P)) : Measure
            (BoundaryPoint P)) +
          ((1 / 2 : ℝ) : EReal) *
            TauCeti.boltzmannEntropy m ((μ₁ : ProbabilityMeasure (BoundaryPoint P)) : Measure
            (BoundaryPoint P)) -
          ((K / 8 * dist μ₀ μ₁ ^ 2 : ℝ) : EReal)) := fun η hacη hL0 hL1 K hK hEnt_le ↦
    boundaryPolytopeMMS_mid_contradiction P x_init F p₀ c₀ c₁ (u : Euc d) hu_norm hL_pos
      rfl rfl m B₀ B₁ B_mid rfl rfl rfl (hB_meas c₀) (hB_meas c₁) (hB_meas p₀)
      hB₀_ne hB₁_ne hB_mid_pos hB₀_eq_mid hB₁_eq_mid μ₀ μ₁ hμ₀_coe hμ₁_coe
      T_shift hT_meas (fun z hz ↦ by simp only [T_shift, hz, ↓reduceDIte])
      hμ₁_eq_map hdist01_le hdist01_pos hval_cont η hacη hL0 hL1 hK hEnt_le
  refine ⟨fun K hK hCurv ↦ ?_, fun K N hK hN hCD ↦ ?_⟩
  · have hE₀_nt : TauCeti.boltzmannEntropy m
        ((μ₀ : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P)) ≠ ⊤ := by
      rw [hμ₀_coe, boltzmannEntropy_cond m (hB_meas c₀) hB₀_ne]
      exact EReal.coe_ne_top _
    have hE₁_nt : TauCeti.boltzmannEntropy m
        ((μ₁ : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P)) ≠ ⊤ := by
      rw [hμ₁_coe, boltzmannEntropy_cond m (hB_meas c₁) hB₁_ne]
      exact EReal.coe_ne_top _
    obtain ⟨η, hacη, _, ⟨hL0, hL1⟩, hEnt⟩ := hCurv hμ₀_ac hμ₁_ac hμ₀_bdd hμ₁_bdd hE₀_nt hE₁_nt
      (1 / 2) ⟨by norm_num, by norm_num⟩
    have hh0 : perturbedWassersteinSigned K 0
        ((μ₀ : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P))
        ((μ₁ : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P)) = dist μ₀ μ₁ := by
      simp only [perturbedWassersteinSigned, hK.le, ↓reduceIte]
      exact le_antisymm (perturbedWassersteinPlus_le le_rfl μ₀ μ₁)
        (by simpa using le_perturbedWassersteinPlus_add le_rfl μ₀ μ₁)
    rw [hh0, show (BoundaryPolytopeMMS P).reference = m from rfl] at hEnt
    have hL0' : dist μ₀ η ≤ (1 / 2 : ℝ) * dist μ₀ μ₁ := by linarith
    have hL1' : dist η μ₁ ≤ (1 / 2 : ℝ) * dist μ₀ μ₁ := by linarith
    have hEnt' : TauCeti.boltzmannEntropy m
        ((η : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P)) ≤
        ((1 / 2 : ℝ) : EReal) * TauCeti.boltzmannEntropy m
          ((μ₀ : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P)) +
        ((1 / 2 : ℝ) : EReal) * TauCeti.boltzmannEntropy m
          ((μ₁ : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P)) -
        ((K / 8 * dist μ₀ μ₁ ^ 2 : ℝ) : EReal) := by
      refine hEnt.trans_eq ?_
      have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      have heq : K / 2 * (1 / 2 : ℝ) * (1 / 2 : ℝ) * dist μ₀ μ₁ ^ 2 =
          K / 8 * dist μ₀ μ₁ ^ 2 := by ring
      rw [hhalf, heq]
    exact hmid_contradiction η hacη hL0' hL1' K hK hEnt'
  · have hCD_inf : (BoundaryPolytopeMMS P).CurvatureDimensionInfinity K :=
      curvatureDimensionInfinity_of_curvatureDimension (BoundaryPolytopeMMS P)
        (support_boundaryPolytopeMMS_eq_univ P hd2) hN hCD
    have : IsProbabilityMeasure (BoundaryPolytopeMMS P).reference := by
      change IsProbabilityMeasure m; infer_instance
    have hE₀_nt : TauCeti.boltzmannEntropy (BoundaryPolytopeMMS P).reference
        ((μ₀ : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P)) ≠ ⊤ := by
      change TauCeti.boltzmannEntropy m
        ((μ₀ : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P)) ≠ ⊤
      rw [hμ₀_coe, boltzmannEntropy_cond m (hB_meas c₀) hB₀_ne]
      exact EReal.coe_ne_top _
    have hE₁_nt : TauCeti.boltzmannEntropy (BoundaryPolytopeMMS P).reference
        ((μ₁ : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P)) ≠ ⊤ := by
      change TauCeti.boltzmannEntropy m
        ((μ₁ : ProbabilityMeasure (BoundaryPoint P)) : Measure (BoundaryPoint P)) ≠ ⊤
      rw [hμ₁_coe, boltzmannEntropy_cond m (hB_meas c₁) hB₁_ne]
      exact EReal.coe_ne_top _
    exact boundaryPolytopeMMS_cd_step (BoundaryPolytopeMMS P) hK hCD_inf hE₀_nt hE₁_nt
      hmid_contradiction

/-- **Remark 4 (`rem_transfer_bonnet_myers_nogo`, `PositiveRoughRicciPolytopes-2026.tex`
L1143–1159)**:
1. Universal `α`-cancellation under continuum `CurvatureDimension` + bi-Lipschitz transfer;
2. Radial and gnomonic combinatorial Bonnet–Myers dominance over Cauchy's planar-slice bound
   `π ς R_out / ℓ_min`;
3. Planar $C^2$ support-function ODE `h_Γ'' + h_Γ ≤ κ₀⁻¹ ⇒ h_Γ ≤ κ₀⁻¹` (`R_out(Σ) ≤ 1/κ₀`);
4. Flat-facet collapse (`¬ RoughCurv (BoundaryPolytopeMMS P) 0 K` and
   `¬ (BoundaryPolytopeMMS P).CurvatureDimension K N` for `K > 0, N ≥ 1`) and Sturm limit
   stability (`K_n → K` with `h_n → 0` forces `K ≤ 0` on approximations of `∂P`). -/
-- tier: T2
theorem rem_transfer_bonnet_myers_nogo :
    (∀ {X₁ : Type*} [MetricSpace X₁] [MeasurableSpace X₁] [CompleteSpace X₁]
        [SecondCountableTopology X₁] [BorelSpace X₁]
        (M₁ : TauCeti.MetricMeasureSpace X₁) {K₁ N α β h₁ : ℝ},
        0 < K₁ → 1 < N → 0 < α → α ≤ β → 0 < h₁ → M₁.CurvatureDimension K₁ N →
        (β / α) * (Real.pi * Real.sqrt ((N - 1) / (K₁ / α ^ 2)) + β * h₁) =
          β * Real.pi * Real.sqrt ((N - 1) / K₁) + (β ^ 2 / α) * h₁ ∧
        Metric.diam M₁.support ≤ Real.pi * Real.sqrt ((N - 1) / K₁) ∧
        β * Metric.diam M₁.support <
          (β / α) * (Real.pi * Real.sqrt ((N - 1) / (K₁ / α ^ 2)) + β * h₁)) ∧
    (∀ {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier)
        {r_in R_out ρ : ℝ}, 0 < r_in → r_in ≤ R_out →
        Metric.closedBall p₀ r_in ⊆ P.carrier → P.carrier ⊆ Metric.closedBall p₀ R_out →
        (hρ : 0 < ρ) →
        (P.combDiam : ℝ) ≤ Real.pi * boundaryStretchFactor P * R_out / minEdgeLength P ∧
        Real.pi * boundaryStretchFactor P * R_out / minEdgeLength P <
          Real.pi * boundaryStretchFactor P * R_out ^ 2 / (r_in * minEdgeLength P) +
            posGraphLambdaScale P r_in R_out * posGraphWeakScale P hd hp₀ r_in R_out hρ ∧
        gnomonicGraphLambdaScale P * (Real.pi * R_out / maxEdgeLength P) =
          2 * (Real.pi * boundaryStretchFactor P * R_out / minEdgeLength P)) ∧
    (∀ {κ₀ : ℝ}, 0 < κ₀ → ∀ {h_Γ h_Γ' h_Γ'' : ℝ → ℝ},
        ContinuousOn h_Γ (Icc 0 Real.pi) → ContinuousOn h_Γ' (Icc 0 Real.pi) →
        (∀ θ ∈ Ioo 0 Real.pi, HasDerivAt h_Γ (h_Γ' θ) θ) →
        (∀ θ ∈ Ioo 0 Real.pi, HasDerivAt h_Γ' (h_Γ'' θ) θ) →
        h_Γ (Real.pi / 2) = κ₀⁻¹ → h_Γ' (Real.pi / 2) = 0 →
        (∀ θ ∈ Ioo 0 Real.pi, h_Γ'' θ + h_Γ θ ≤ κ₀⁻¹) →
        ∀ θ ∈ Icc 0 Real.pi, h_Γ θ ≤ κ₀⁻¹) ∧
    (∀ {d : ℕ} (P : ConvexPolytope d), 3 ≤ d →
        (∀ K : ℝ, 0 < K → ¬ RoughCurv (BoundaryPolytopeMMS P) 0 K) ∧
        (∀ K N : ℝ, 0 < K → 1 ≤ N → ¬ (BoundaryPolytopeMMS P).CurvatureDimension K N) ∧
        (∀ {X : ℕ → Type*} [∀ n, MetricSpace (X n)] [∀ n, CompactSpace (X n)]
            [∀ n, MeasurableSpace (X n)] [∀ n, BorelSpace (X n)]
            (M_n : (n : ℕ) → TauCeti.MetricMeasureSpace (X n))
            [∀ n, IsProbabilityMeasure (M_n n).reference]
            {h_n K_n : ℕ → ℝ} {K : ℝ},
            (∀ n, 0 ≤ h_n n) →
            Tendsto (fun n ↦ TauCeti.sturmEDist 2 (M_n n).reference
              (BoundaryPolytopeMMS P).reference) atTop (𝓝 0) →
            Tendsto h_n atTop (𝓝 0) → Tendsto K_n atTop (𝓝 K) →
            (∀ n, RoughCurv (M_n n) (h_n n) (K_n n)) → K ≤ 0)) := by
  refine ⟨rem_nogo_alpha_cancel,
    fun {d} P hd {p₀} hp₀ {r_in R_out ρ} _hr _hrR _h_in h_out hρ ↦ ?_,
    rem_nogo_planar_support_ode,
    fun {d} P hd ↦ ?_⟩
  · obtain ⟨h1, _, h3, h4, _⟩ :=
      rem_nogo_cauchy_comparison P hd hp₀ _hr _hrR _h_in h_out hρ
    exact ⟨h1, h3, h4⟩
  · obtain ⟨hnoC, hnoCD⟩ := boundaryPolytopeMMS_not_pos_curv_and_cd P hd
    refine ⟨hnoC, hnoCD, fun {X_n} _ _ _ _ M_n _ {h_n K_n K} hh_nn hD hh hK hcurv ↦ ?_⟩
    by_contra hK_pos
    push Not at hK_pos
    have : IsProbabilityMeasure (BoundaryPolytopeMMS P).reference := by
      rw [reference_boundaryPolytopeMMS]; exact isProbabilityMeasure_boundaryMeasure P (by omega)
    exact hnoC K hK_pos (thm_BS_sturm_limit_stability_roughCurv M_n (BoundaryPolytopeMMS P)
      hh_nn hD hh hK hcurv)

end TransferNoGo


/-! ### 3. Flat Interval `IntervalMMS`, 1D Gaussian Quantile Talagrand, `h-Curv`, and `h-CD^s` -/

section FlatIntervalRoughCD

/-- Carrier type `[-R, R] ⊂ ℝ` equipped with the subspace Euclidean metric. -/
abbrev IntervalCarrier (R : ℝ) : Type :=
  {x : ℝ // x ∈ Icc (-R) R}

/-- Normalized Lebesgue probability measure `(2 R)⁻¹ (volume ⌞ [-R, R])` on `[-R, R]`. -/
def intervalMeasure (R : ℝ) : Measure (IntervalCarrier R) :=
  ((ENNReal.ofReal (2 * R))⁻¹ • volume.restrict (Icc (-R) R)).comap Subtype.val

instance intervalMeasure_isFiniteMeasure (R : ℝ) : IsFiniteMeasure (intervalMeasure R) := by
  refine ⟨?_⟩
  have hemb : MeasurableEmbedding (Subtype.val : IntervalCarrier R → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  dsimp only [intervalMeasure]
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ hs ↦ hemb.measurableSet_image.mpr hs) _ MeasurableSet.univ,
    Set.image_univ, Subtype.range_coe_subtype, smul_apply, smul_eq_mul,
    show {x : ℝ | x ∈ Icc (-R) R} = Icc (-R) R from rfl,
    Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]
  rcases le_or_gt R 0 with hR | hR
  · have hsub : R - -R ≤ 0 := by linarith
    rw [ENNReal.ofReal_of_nonpos hsub, mul_zero]
    exact ENNReal.zero_lt_top
  · rw [show R - -R = 2 * R by ring, ENNReal.inv_mul_cancel
      (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top]
    exact ENNReal.one_lt_top

/-- Bundled flat-interval metric-measure space $([-R, R], |\cdot|, m_B)$. -/
def IntervalMMS (R : ℝ) : TauCeti.MetricMeasureSpace (IntervalCarrier R) :=
  TauCeti.MetricMeasureSpace.ofFinite (intervalMeasure R)

theorem intervalMeasure_isProbability {R : ℝ} (hR : 0 < R) :
    IsProbabilityMeasure (intervalMeasure R) := by
  refine ⟨?_⟩
  have hemb : MeasurableEmbedding (Subtype.val : IntervalCarrier R → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  dsimp only [intervalMeasure]
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ hs ↦ hemb.measurableSet_image.mpr hs) _ MeasurableSet.univ,
    Set.image_univ, Subtype.range_coe_subtype, smul_apply, smul_eq_mul,
    show {x : ℝ | x ∈ Icc (-R) R} = Icc (-R) R from rfl,
    Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc,
    show R - -R = 2 * R by ring]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top

theorem intervalMMS_support_eq_univ {R : ℝ} (hR : 0 < R) :
    (IntervalMMS R).support = Set.univ := by
  ext x
  simp only [TauCeti.MetricMeasureSpace.mem_support_iff, mem_univ, iff_true, IntervalMMS]
  rw [TauCeti.MetricMeasureSpace.reference_ofFinite]
  intro U hU
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  have hemb : MeasurableEmbedding (Subtype.val : IntervalCarrier R → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  dsimp only [intervalMeasure]
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ hs ↦ hemb.measurableSet_image.mpr hs) _ measurableSet_ball,
    smul_apply, smul_eq_mul]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) ?_
  have himg : Subtype.val '' Metric.ball x r = Metric.ball (x : ℝ) r ∩ Icc (-R) R := by
    ext y; simp [Metric.mem_ball]
  rw [himg, Measure.restrict_apply (measurableSet_ball.inter measurableSet_Icc),
    Set.inter_assoc, Set.inter_self]
  have hx_cl : (x : ℝ) ∈ closure (Ioo (-R) R) := by
    rw [closure_Ioo (by linarith : (-R : ℝ) ≠ R)]; exact x.2
  obtain ⟨z, hz_ball, hz_Ioo⟩ := Metric.mem_closure_iff.mp hx_cl r hr
  have hopen : IsOpen (Metric.ball (x : ℝ) r ∩ Ioo (-R) R) :=
    Metric.isOpen_ball.inter isOpen_Ioo
  have hne : (Metric.ball (x : ℝ) r ∩ Ioo (-R) R).Nonempty :=
    ⟨z, ⟨by simpa [Metric.mem_ball, dist_comm] using hz_Ioo, hz_ball⟩⟩
  exact ((hopen.measure_pos volume hne).trans_le
    (measure_mono (Set.inter_subset_inter_right _ Ioo_subset_Icc_self))).ne'

theorem diam_intervalCarrier_le {R : ℝ} (hR : 0 < R) :
    Metric.diam (Set.univ : Set (IntervalCarrier R)) ≤ 2 * R := by
  refine Metric.diam_le_of_forall_dist_le (by linarith) fun x _ y _ ↦ ?_
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  exact ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩

/-- Squared `L²(0,1)` quantile identity for `1D` Wasserstein distance on `[-R, R]`: along the
quantile geodesic `γ t`, `∫ x^2 d(γ t) = (1-t) ∫ x^2 dμ₀ + t ∫ x^2 dμ₁ - t(1-t) W₂(μ₀, μ₁)^2`. -/
-- tier: T1
private theorem integral_sq_quantileBarycenter_eq
    (μ₀ μ₁ : TauCeti.WassersteinSpace 2 ℝ)
    (hb₀ : ∃ B₀ : ℝ, ∀ᵐ x ∂((μ₀ : ProbabilityMeasure ℝ) : Measure ℝ), |x| ≤ B₀)
    (hb₁ : ∃ B₁ : ℝ, ∀ᵐ x ∂((μ₁ : ProbabilityMeasure ℝ) : Measure ℝ), |x| ≤ B₁)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let ν₀ := ((μ₀ : ProbabilityMeasure ℝ) : Measure ℝ)
    let ν₁ := ((μ₁ : ProbabilityMeasure ℝ) : Measure ℝ)
    let γt := TauCeti.quantileBarycenter ![(1 - t).toNNReal, t.toNNReal] ![ν₀, ν₁]
    ∫ x, x ^ 2 ∂γt = (1 - t) * ∫ x, x ^ 2 ∂ν₀ + t * ∫ x, x ^ 2 ∂ν₁ -
      t * (1 - t) * dist μ₀ μ₁ ^ 2 := by
  dsimp only
  set ν₀ := ((μ₀ : ProbabilityMeasure ℝ) : Measure ℝ)
  set ν₁ := ((μ₁ : ProbabilityMeasure ℝ) : Measure ℝ)
  obtain ⟨B₀, hB₀⟩ := hb₀
  obtain ⟨B₁, hB₁⟩ := hb₁
  have hQ_bd (ν : Measure ℝ) [IsProbabilityMeasure ν] (B : ℝ)
      (hB : ∀ᵐ x ∂ν, |x| ≤ B) :
      ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), |ν.quantile u| ≤ B := by
    have hmap := Measure.map_quantile_volume_Ioo ν
    rw [← hmap] at hB
    exact ae_of_ae_map (Measure.measurable_quantile ν).aemeasurable hB
  have hQ₀_bd := hQ_bd ν₀ B₀ hB₀
  have hQ₁_bd := hQ_bd ν₁ B₁ hB₁
  have hB_nn : 0 ≤ max B₀ B₁ := le_max_of_le_left (by
    obtain ⟨x, hx⟩ := hB₀.exists; exact (abs_nonneg _).trans hx)
  set M := max B₀ B₁
  have hQ_int_sq (ν : Measure ℝ) [IsProbabilityMeasure ν]
      (hB : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), |ν.quantile u| ≤ M) :
      Integrable (fun u ↦ ν.quantile u ^ 2) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine Integrable.of_bound
      ((Measure.measurable_quantile ν).pow_const 2).aestronglyMeasurable (M ^ 2) ?_
    filter_upwards [hB] with u hu
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hQ₀_bd' : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), |ν₀.quantile u| ≤ M :=
    hQ₀_bd.mono fun _ h ↦ h.trans (le_max_left _ _)
  have hQ₁_bd' : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), |ν₁.quantile u| ≤ M :=
    hQ₁_bd.mono fun _ h ↦ h.trans (le_max_right _ _)
  have hi0 := hQ_int_sq ν₀ hQ₀_bd'
  have hi1 := hQ_int_sq ν₁ hQ₁_bd'
  have hid_sq (ν : Measure ℝ) [IsProbabilityMeasure ν]
      (hB : ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), |ν.quantile u| ≤ M) :
      ∫ x, x ^ 2 ∂ν = ∫ u, ν.quantile u ^ 2 ∂(volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hmap := Measure.map_quantile_volume_Ioo ν
    conv_lhs => rw [← hmap]
    refine integral_map (Measure.measurable_quantile ν).aemeasurable ?_
    have hi_ν : Integrable (fun x : ℝ ↦ x ^ 2) ((volume.restrict (Ioo (0 : ℝ) 1)).map ν.quantile) :=
      by
      rw [hmap]
      refine Integrable.of_bound (by fun_prop) (M ^ 2) ?_
      rw [← hmap]
      have hae : ∀ᵐ x ∂((volume.restrict (Ioo (0 : ℝ) 1)).map ν.quantile), |x| ≤ M :=
        (ae_map_iff (Measure.measurable_quantile ν).aemeasurable
          (measurableSet_le continuous_abs.measurable measurable_const)).mpr hB
      filter_upwards [hae] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    exact hi_ν.aestronglyMeasurable
  have hW_eq : dist μ₀ μ₁ ^ 2 =
      ∫ u, (ν₀.quantile u - ν₁.quantile u) ^ 2 ∂(volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hrpow := TauCeti.wassersteinEDist_rpow_eq_lintegral_rpow_enorm_quantile_sub
      (p := 2) one_le_two ν₀ ν₁
    have hfin : TauCeti.wassersteinEDist 2 ν₀ ν₁ ≠ ⊤ :=
      TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ₀ μ₁
    have h_lhs : TauCeti.wassersteinEDist 2 ν₀ ν₁ ^ (2 : ℝ) =
        ENNReal.ofReal (dist μ₀ μ₁ ^ 2) := by
      rw [TauCeti.WassersteinSpace.dist_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal hfin, ENNReal.rpow_two]
    rw [ENNReal.toReal_ofNat] at hrpow
    rw [h_lhs] at hrpow
    have hlint : ∫⁻ u in Ioo (0 : ℝ) 1, ‖ν₀.quantile u - ν₁.quantile u‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (∫ u, (ν₀.quantile u -
          ν₁.quantile u) ^ 2 ∂(volume.restrict (Ioo (0 : ℝ) 1))) := by
      have hi_diff : Integrable (fun u ↦ (ν₀.quantile u - ν₁.quantile u) ^ 2)
          (volume.restrict (Ioo (0 : ℝ) 1)) := by
        refine Integrable.of_bound
          (((Measure.measurable_quantile ν₀).sub (Measure.measurable_quantile ν₁)).pow_const
            2).aestronglyMeasurable ((2 * M) ^ 2) ?_
        filter_upwards [hQ₀_bd', hQ₁_bd'] with u hu0 hu1
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (by linarith)) 2
      calc ∫⁻ u in Ioo (0 : ℝ) 1, ‖ν₀.quantile u - ν₁.quantile u‖ₑ ^ (2 : ℝ)
          = ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal ((ν₀.quantile u - ν₁.quantile u) ^ 2) := by
            refine lintegral_congr_ae (ae_of_all _ fun u ↦ ?_)
            dsimp only
            rw [Real.eNorm_eq_ofReal_abs,
              ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]
        _ = ENNReal.ofReal (∫ u, (ν₀.quantile u - ν₁.quantile u) ^ 2
              ∂(volume.restrict (Ioo (0 : ℝ) 1))) :=
            (ofReal_integral_eq_lintegral_ofReal hi_diff (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
    rw [hlint] at hrpow
    exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _)).mp hrpow
  have hgt_map : TauCeti.quantileBarycenter ![(1 - t).toNNReal, t.toNNReal] ![ν₀, ν₁] =
      (volume.restrict (Ioo (0 : ℝ) 1)).map
        (fun u ↦ (1 - t) * ν₀.quantile u + t * ν₁.quantile u) := by
    rw [TauCeti.quantileBarycenter_def]
    congr 1
    ext u
    simp [Fin.sum_univ_two, Real.coe_toNNReal _ (sub_nonneg.mpr ht.2),
      Real.coe_toNNReal _ ht.1]
  have hi_mix : Integrable (fun u ↦ ((1 - t) * ν₀.quantile u + t * ν₁.quantile u) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine Integrable.of_bound
      ((((Measure.measurable_quantile ν₀).const_mul (1 - t)).add
        ((Measure.measurable_quantile ν₁).const_mul t)).pow_const 2).aestronglyMeasurable
      (M ^ 2) ?_
    filter_upwards [hQ₀_bd', hQ₁_bd'] with u hu0 hu1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have habs : |(1 - t) * ν₀.quantile u + t * ν₁.quantile u| ≤ M := by
      calc |(1 - t) * ν₀.quantile u + t * ν₁.quantile u|
          ≤ |(1 - t) * ν₀.quantile u| + |t * ν₁.quantile u| := abs_add_le _ _
        _ = (1 - t) * |ν₀.quantile u| + t * |ν₁.quantile u| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
        _ ≤ (1 - t) * M + t * M := add_le_add
            (mul_le_mul_of_nonneg_left hu0 (sub_nonneg.mpr ht.2))
            (mul_le_mul_of_nonneg_left hu1 ht.1)
        _ = M := by ring
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hgt_int : ∫ x, x ^ 2 ∂TauCeti.quantileBarycenter ![(1 - t).toNNReal, t.toNNReal] ![ν₀, ν₁] =
      ∫ u, ((1 - t) * ν₀.quantile u + t * ν₁.quantile u) ^ 2 ∂(volume.restrict (Ioo (0 : ℝ) 1)) :=
        by
    rw [hgt_map]
    exact integral_map
      ((((Measure.measurable_quantile ν₀).const_mul (1 - t)).add
        ((Measure.measurable_quantile ν₁).const_mul t))).aemeasurable
      (by fun_prop)
  have hid_alg : (fun u : ℝ ↦ ((1 - t) * ν₀.quantile u + t * ν₁.quantile u) ^ 2) =
      fun u ↦ (1 - t) * ν₀.quantile u ^ 2 + t * ν₁.quantile u ^ 2 -
        t * (1 - t) * (ν₀.quantile u - ν₁.quantile u) ^ 2 := by
    ext u; ring
  have hi_diff : Integrable (fun u ↦ (ν₀.quantile u - ν₁.quantile u) ^ 2)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine Integrable.of_bound
      (((Measure.measurable_quantile ν₀).sub (Measure.measurable_quantile ν₁)).pow_const
        2).aestronglyMeasurable ((2 * M) ^ 2) ?_
    filter_upwards [hQ₀_bd', hQ₁_bd'] with u hu0 hu1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) 2
  have hint1 : Integrable (fun u ↦ (1 - t) * ν₀.quantile u ^ 2 + t * ν₁.quantile u ^ 2)
      (volume.restrict (Ioo (0 : ℝ) 1)) := (hi0.const_mul (1 - t)).add (hi1.const_mul t)
  rw [hgt_int, hid_alg]
  change ∫ u, ((1 - t) * ν₀.quantile u ^ 2 + t * ν₁.quantile u ^ 2) -
      t * (1 - t) * (ν₀.quantile u - ν₁.quantile u) ^ 2 ∂(volume.restrict (Ioo (0 : ℝ) 1)) = _
  rw [integral_sub hint1 (hi_diff.const_mul _)]
  change (∫ u, (1 - t) * ν₀.quantile u ^ 2 + t * ν₁.quantile u ^ 2
      ∂(volume.restrict (Ioo (0 : ℝ) 1))) -
      ∫ u, t * (1 - t) * (ν₀.quantile u - ν₁.quantile u) ^ 2
        ∂(volume.restrict (Ioo (0 : ℝ) 1)) = _
  rw [integral_add (hi0.const_mul (1 - t)) (hi1.const_mul t),
    integral_const_mul, integral_const_mul, integral_const_mul,
    hid_sq ν₀ hQ₀_bd', hid_sq ν₁ hQ₁_bd', hW_eq]

/-- Restricting `volume` to a measurable set `S` carrying full `ν`-measure preserves
Boltzmann entropy. -/
-- tier: T2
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

/-- Truncated 1D standard Gaussian Talagrand inequality on `[-L, L]` (`0 < L`):
`d_W(μ̃, m_L)^2 ≤ 2 * Ent(μ̃ | m_L)` for all `μ̃ ≪ m_L`. -/
-- tier: T2
private theorem truncatedStdGaussian_talagrand {L : ℝ} (hL : 0 < L)
    (μ_tilde : TauCeti.WassersteinSpace 2 (IntervalCarrier L)) :
    let S_L : Set ℝ := Icc (-L) L
    let m_tilde : Measure ℝ := (volume.restrict S_L).tilted (fun x ↦ -(1 / 2 * x ^ 2))
    let m_L : Measure (IntervalCarrier L) := m_tilde.comap Subtype.val
    ((μ_tilde : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L)) ≪ m_L →
    TauCeti.boltzmannEntropy m_L
      ((μ_tilde : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L)) ≠ ⊤ →
    TauCeti.wassersteinEDist 2
        ((μ_tilde : ProbabilityMeasure (IntervalCarrier L)) :
          Measure (IntervalCarrier L)) m_L ^ (2 : ℝ) ≤
      ENNReal.ofReal (2 * (TauCeti.boltzmannEntropy m_L
        ((μ_tilde : ProbabilityMeasure (IntervalCarrier L)) :
          Measure (IntervalCarrier L))).toReal) := by
  dsimp only
  set S_L : Set ℝ := Icc (-L) L
  set m_tilde : Measure ℝ := (volume.restrict S_L).tilted (fun x ↦ -(1 / 2 * x ^ 2))
  set m_L : Measure (IntervalCarrier L) := m_tilde.comap Subtype.val
  intro hac hE_nt
  have hS_meas : MeasurableSet S_L := measurableSet_Icc
  have hemb : MeasurableEmbedding (Subtype.val : IntervalCarrier L → ℝ) :=
    MeasurableEmbedding.subtype_coe hS_meas
  have hf_int_S : Integrable (fun x : ℝ ↦ Real.exp (-(1 / 2 * x ^ 2))) (volume.restrict S_L) :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
  have hf_Z_pos : 0 < ∫ x : ℝ, Real.exp (-(1 / 2 * x ^ 2)) ∂(volume.restrict S_L) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hf_int_S]
    have hsup : Function.support (fun x : ℝ ↦ Real.exp (-(1 / 2 * x ^ 2))) = Set.univ := by
      ext x; simp [(Real.exp_pos _).ne']
    rw [hsup, Set.univ_inter, Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  have hmtilde_compl : m_tilde S_Lᶜ = 0 := by
    dsimp only [m_tilde]
    rw [Measure.tilted, withDensity_apply _ hS_meas.compl]
    change ∫⁻ x, ENNReal.ofReal (Real.exp (-(1 / 2 * x ^ 2)) /
      ∫ x, Real.exp (-(1 / 2 *
        x ^ 2)) ∂volume.restrict S_L) ∂((volume.restrict S_L).restrict S_Lᶜ) = 0
    rw [Measure.restrict_restrict hS_meas.compl, Set.compl_inter_self, Measure.restrict_empty,
      lintegral_zero_measure]
  have : NeZero (volume.restrict S_L) := ⟨by
    have hvol : 0 < (volume.restrict S_L) Set.univ := by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    exact fun h ↦ hvol.ne' (by simp [h])⟩
  have : IsProbabilityMeasure m_tilde := MeasureTheory.isProbabilityMeasure_tilted hf_int_S
  have : IsProbabilityMeasure m_L := ⟨by
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs ↦ hemb.measurableSet_image.mpr hs) _ MeasurableSet.univ,
      Set.image_univ, Subtype.range_coe_subtype]
    have hsp := measure_add_measure_compl hS_meas (μ := m_tilde)
    rw [hmtilde_compl, add_zero, measure_univ] at hsp
    exact hsp⟩
  have hm_L_map : m_L.map Subtype.val = m_tilde := by
    refine Measure.ext fun T hT ↦ ?_
    rw [Measure.map_apply measurable_subtype_coe hT]
    change (m_tilde.comap Subtype.val) (Subtype.val ⁻¹' T) = m_tilde T
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs ↦ hemb.measurableSet_image.mpr hs) _ (measurable_subtype_coe hT)]
    have himg : (Subtype.val : IntervalCarrier L → ℝ) ''
        ((Subtype.val : IntervalCarrier L → ℝ) ⁻¹' T) = T ∩ S_L := by
      ext y; simp [S_L, and_comm]
    rw [himg]
    have h1 : m_tilde T ≤ m_tilde (T ∩ S_L) := by
      calc m_tilde T ≤ m_tilde ((T ∩ S_L) ∪ S_Lᶜ) :=
            measure_mono fun y hy ↦ by by_cases hyS : y ∈ S_L <;> tauto
        _ ≤ m_tilde (T ∩ S_L) + m_tilde S_Lᶜ := measure_union_le _ _
        _ = m_tilde (T ∩ S_L) := by rw [hmtilde_compl, add_zero]
    exact le_antisymm (measure_mono Set.inter_subset_left) h1
  let pushW (μ : TauCeti.WassersteinSpace 2 (IntervalCarrier L)) : TauCeti.WassersteinSpace 2 ℝ :=
    TauCeti.WassersteinSpace.mk ((μ : ProbabilityMeasure (IntervalCarrier L)).map Subtype.val)
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded (0 : ℝ) (Metric.isBounded_Icc (-L) L) (by
        rw [ProbabilityMeasure.toMeasure_map]
        have hmap_compl :
            (Measure.map Subtype.val ((μ : ProbabilityMeasure (IntervalCarrier L)) :
              Measure (IntervalCarrier L))) S_Lᶜ = 0 := by
          rw [Measure.map_apply measurable_subtype_coe hS_meas.compl]
          have : Subtype.val ⁻¹' S_Lᶜ = (∅ : Set (IntervalCarrier L)) := by ext y; simp
          simp [this]
        filter_upwards [ae_iff.mpr hmap_compl] with y hy
        exact hy))
  let μ_ref : TauCeti.WassersteinSpace 2 (IntervalCarrier L) :=
    TauCeti.WassersteinSpace.mk m_L.toProbabilityMeasure
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded ⟨0, ⟨by linarith, by linarith⟩⟩
        (BoundedSpace.bounded_univ) (.of_forall mem_univ))
  have hμ_ref_coe : ((μ_ref : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L))
    = m_L := by
    simp [μ_ref]
  have hpush_coe (μ : TauCeti.WassersteinSpace 2 (IntervalCarrier L)) :
      ((pushW μ : ProbabilityMeasure ℝ) : Measure ℝ) =
        ((μ : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L)).map Subtype.val
          := by
    simp [pushW]
  have hpush_dist (μ₁ μ₂ : TauCeti.WassersteinSpace 2 (IntervalCarrier L)) :
      dist (pushW μ₁) (pushW μ₂) = dist μ₁ μ₂ := by
    rw [TauCeti.WassersteinSpace.dist_def, TauCeti.WassersteinSpace.dist_def,
      hpush_coe, hpush_coe, TauCeti.wassersteinEDist_map_eq hemb isometry_subtype_coe _ _]
  have hpush_compl (μ : TauCeti.WassersteinSpace 2 (IntervalCarrier L)) :
      ((pushW μ : ProbabilityMeasure ℝ) : Measure ℝ) S_Lᶜ = 0 := by
    rw [hpush_coe, Measure.map_apply measurable_subtype_coe hS_meas.compl]
    have : Subtype.val ⁻¹' S_Lᶜ = (∅ : Set (IntervalCarrier L)) := by ext y; simp
    simp [this]
  have hEnt_push (μ : TauCeti.WassersteinSpace 2 (IntervalCarrier L)) :
      TauCeti.boltzmannEntropy m_tilde ((pushW μ : ProbabilityMeasure ℝ) : Measure ℝ) =
        TauCeti.boltzmannEntropy m_L
          ((μ : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L)) := by
    have hac_iff : ((pushW μ : ProbabilityMeasure ℝ) : Measure ℝ) ≪ m_tilde ↔
        ((μ : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L)) ≪ m_L := by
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
    by_cases hac_μ : ((μ : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L)) ≪
      m_L
    · let g : IntervalCarrier L → ℝ≥0 := fun x ↦
        (((μ : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L)).rnDeriv
          m_L x).toNNReal
      have hg_meas : Measurable g := (Measure.measurable_rnDeriv _ _).ennreal_toNNReal
      have hg_ae : (fun x ↦ (g x : ℝ≥0∞)) =ᵐ[m_L]
          ((μ : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L)).rnDeriv
            m_L := by
        filter_upwards [Measure.rnDeriv_lt_top
          ((μ : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L)) m_L]
          with x hx
        simpa [g] using ENNReal.coe_toNNReal hx.ne
      have hμ_wd : m_L.withDensity (fun x ↦ (g x : ℝ≥0∞)) =
          ((μ : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L)) := by
        rw [withDensity_congr_ae hg_ae, Measure.withDensity_rnDeriv_eq _ m_L hac_μ]
      let g' : ℝ → ℝ≥0 := fun y ↦ if hy : y ∈ S_L then g ⟨y, hy⟩ else 0
      have hg'_meas : Measurable g' := by
        have hg'_eq : g' = Function.extend (Subtype.val : IntervalCarrier L → ℝ) g
            (fun _ : ℝ ↦ (0 : ℝ≥0)) := by
          ext y
          by_cases hy : y ∈ S_L
          · simpa [g', hy] using
              (hemb.injective.extend_apply g (fun _ : ℝ ↦ (0 : ℝ≥0)) ⟨y, hy⟩).symm
          · have hnr : y ∉ Set.range (Subtype.val : IntervalCarrier L → ℝ) := by
              simpa [Subtype.range_coe_subtype, S_L] using hy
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
        by_cases hx : (x : ℝ) ∈ T <;> simp [hx, g']
      have hE_L : TauCeti.boltzmannEntropy m_L
          ((μ : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L)) =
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
        simp [g']
      have hneg : ∫⁻ y, ENNReal.ofReal (-((g' y : ℝ) * Real.log (g' y))) ∂m_tilde =
          ∫⁻ x, ENNReal.ofReal (-((g x : ℝ) * Real.log (g x))) ∂m_L := by
        have hm_neg : Measurable (fun y : ℝ ↦ -((g' y : ℝ) * Real.log (g' y))) := hg'_real_meas.neg
        rw [← hm_L_map, lintegral_map hm_neg.ennreal_ofReal measurable_subtype_coe]
        refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
        simp [g']
      by_cases htop : ∫⁻ x, ENNReal.ofReal ((g x : ℝ) * Real.log (g x)) ∂m_L = ∞
      · rw [TauCeti.potentialEnergy_eq_top_iff.mpr (hpos.trans htop),
          TauCeti.potentialEnergy_eq_top_iff.mpr htop]
      · rw [TauCeti.potentialEnergy_of_lintegral_ne_top (hpos ▸ htop),
          TauCeti.potentialEnergy_of_lintegral_ne_top htop, hpos, hneg]
    · have hnac' := mt hac_iff.mp hac_μ
      rw [TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac_μ,
        TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hnac']
  have hEnt_tilted (ν : TauCeti.WassersteinSpace 2 ℝ)
      (hν_compl : ((ν : ProbabilityMeasure ℝ) : Measure ℝ) S_Lᶜ = 0) :
      TauCeti.boltzmannEntropy m_tilde ((ν : ProbabilityMeasure ℝ) : Measure ℝ) =
        TauCeti.boltzmannEntropy volume ((ν : ProbabilityMeasure ℝ) : Measure ℝ) +
          ((1 / 2 * ∫ x : ℝ, x ^ 2 ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ) : ℝ) : EReal) +
          ((Real.log (∫ x : ℝ, Real.exp (-(1 / 2 * x ^ 2)) ∂volume.restrict S_L) : ℝ) : EReal) := by
    have : IsFiniteMeasure ((ν : ProbabilityMeasure ℝ) : Measure ℝ) := inferInstance
    have hf_ν' : Integrable (fun x : ℝ ↦ -(1 / 2 * x ^ 2))
        ((ν : ProbabilityMeasure ℝ) : Measure ℝ) :=
      Integrable.of_mem_Icc (-(1 / 2 * L ^ 2)) 0 (by fun_prop)
        ((ae_iff.mpr hν_compl).mono fun x hx ↦ by
          have hx' : x ∈ S_L := hx
          have hxsq : x ^ 2 ≤ L ^ 2 :=
            sq_le_sq.mpr (by simpa [abs_le, abs_of_pos hL] using show -L ≤ x ∧ x ≤ L from hx')
          constructor <;> nlinarith)
    have htilt := TauCeti.boltzmannEntropy_tilted (m := volume.restrict S_L)
      (μ := ((ν : ProbabilityMeasure ℝ) : Measure ℝ)) hf_int_S hf_ν'
    have hrestrict : TauCeti.boltzmannEntropy (volume.restrict S_L)
        ((ν : ProbabilityMeasure ℝ) : Measure ℝ) =
        TauCeti.boltzmannEntropy volume ((ν : ProbabilityMeasure ℝ) : Measure ℝ) :=
      boltzmannEntropy_restrict_eq_of_compl_eq_zero hS_meas hν_compl
    rw [htilt, hrestrict]
    have hnorm : ((ν : ProbabilityMeasure ℝ) : Measure ℝ).real Set.univ = 1 := by simp
    have hint_eq : ∫ x : ℝ, -(1 / 2 * x ^ 2) ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ) =
        -(1 / 2 * ∫ x : ℝ, x ^ 2 ∂((ν : ProbabilityMeasure ℝ) : Measure ℝ)) := by
      rw [integral_neg, integral_const_mul]
    rw [hnorm, one_mul, hint_eq]
    push_cast
    ring_nf
    simp [sub_eq_add_neg]
  set M_L : TauCeti.MetricMeasureSpace (IntervalCarrier L) :=
    TauCeti.MetricMeasureSpace.ofFinite m_L
  have hpush_inj : Function.Injective pushW := by
    intro a b hab
    have h0 : dist a b = 0 := by rw [← hpush_dist a b, hab, dist_self]
    exact dist_eq_zero.mp h0
  have hCurvP2 : RoughCurvP2 M_L 0 1 := by
    intro η₀ η₁ h0ac h1ac h0E h1E t ht
    set ν₀ := pushW η₀
    set ν₁ := pushW η₁
    rw [TauCeti.MetricMeasureSpace.reference_ofFinite] at h0E h1E
    have hE₀_tilde : TauCeti.boltzmannEntropy m_tilde ((ν₀ : ProbabilityMeasure ℝ) : Measure ℝ) ≠ ⊤
      :=
      (hEnt_push η₀).symm ▸ h0E
    have hE₁_tilde : TauCeti.boltzmannEntropy m_tilde ((ν₁ : ProbabilityMeasure ℝ) : Measure ℝ) ≠ ⊤
      :=
      (hEnt_push η₁).symm ▸ h1E
    have hE₀_vol : TauCeti.boltzmannEntropy volume ((ν₀ : ProbabilityMeasure ℝ) : Measure ℝ) ≠ ⊤ ∧
        TauCeti.boltzmannEntropy volume ((ν₀ : ProbabilityMeasure ℝ) : Measure ℝ) ≠ ⊥ := by
      have hS_ne_bot := TauCeti.boltzmannEntropy_ne_bot (m := volume.restrict S_L)
        (μ := ((ν₀ : ProbabilityMeasure ℝ) : Measure ℝ))
      rw [boltzmannEntropy_restrict_eq_of_compl_eq_zero hS_meas (hpush_compl η₀)] at hS_ne_bot
      refine ⟨?_, hS_ne_bot⟩
      intro htop
      rw [hEnt_tilted ν₀ (hpush_compl η₀), htop, EReal.top_add_coe, EReal.top_add_coe] at hE₀_tilde
      exact hE₀_tilde rfl
    have hE₁_vol : TauCeti.boltzmannEntropy volume ((ν₁ : ProbabilityMeasure ℝ) : Measure ℝ) ≠ ⊤ ∧
        TauCeti.boltzmannEntropy volume ((ν₁ : ProbabilityMeasure ℝ) : Measure ℝ) ≠ ⊥ := by
      have hS_ne_bot := TauCeti.boltzmannEntropy_ne_bot (m := volume.restrict S_L)
        (μ := ((ν₁ : ProbabilityMeasure ℝ) : Measure ℝ))
      rw [boltzmannEntropy_restrict_eq_of_compl_eq_zero hS_meas (hpush_compl η₁)] at hS_ne_bot
      refine ⟨?_, hS_ne_bot⟩
      intro htop
      rw [hEnt_tilted ν₁ (hpush_compl η₁), htop, EReal.top_add_coe, EReal.top_add_coe] at hE₁_tilde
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
    have hbar : ((γ t : ProbabilityMeasure ℝ) : Measure ℝ) =
        TauCeti.quantileBarycenter ![(1 - t).toNNReal, t.toNNReal]
          ![((ν₀ : ProbabilityMeasure ℝ) : Measure ℝ),
            ((ν₁ : ProbabilityMeasure ℝ) : Measure ℝ)] :=
      (TauCeti.WassersteinSpace.isGeodesicSegment_iff_coe_eq_quantileBarycenter
        (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top).mp hγ_geod t ht
    have hγt_compl : ((γ t : ProbabilityMeasure ℝ) : Measure ℝ) S_Lᶜ = 0 := by
      rw [hbar, TauCeti.quantileBarycenter_def]
      have hmeas_sum : Measurable fun s : ℝ ↦
          ∑ i : Fin 2, (↑(![(1 - t).toNNReal, t.toNNReal] i) : ℝ) *
            (![((ν₀ : ProbabilityMeasure ℝ) : Measure ℝ),
              ((ν₁ : ProbabilityMeasure ℝ) : Measure ℝ)] i).quantile s :=
        Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_const.mul (Measure.measurable_quantile _)
      rw [Measure.map_apply hmeas_sum hS_meas.compl]
      have hq0 : volume.restrict (Ioo 0 1)
          {s : ℝ | ((ν₀ : ProbabilityMeasure ℝ) : Measure ℝ).quantile s ∉ S_L} = 0 := by
        have hmap := Measure.map_quantile_volume_Ioo ((ν₀ : ProbabilityMeasure ℝ) : Measure ℝ)
        have hsub := hpush_compl η₀
        rwa [← hmap, Measure.map_apply (Measure.measurable_quantile _) hS_meas.compl] at hsub
      have hq1 : volume.restrict (Ioo 0 1)
          {s : ℝ | ((ν₁ : ProbabilityMeasure ℝ) : Measure ℝ).quantile s ∉ S_L} = 0 := by
        have hmap := Measure.map_quantile_volume_Ioo ((ν₁ : ProbabilityMeasure ℝ) : Measure ℝ)
        have hsub := hpush_compl η₁
        rwa [← hmap, Measure.map_apply (Measure.measurable_quantile _) hS_meas.compl] at hsub
      refine measure_mono_null ?_ (measure_union_null hq0 hq1)
      intro s hs
      by_contra hmem
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hmem
      apply hs
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hconv : Convex ℝ S_L := convex_Icc (-L) L
      have hw0' : (0 : ℝ) ≤ ((1 - t).toNNReal : ℝ) := NNReal.coe_nonneg _
      have hw1' : (0 : ℝ) ≤ (t.toNNReal : ℝ) := NNReal.coe_nonneg _
      have hwsum' : ((1 - t).toNNReal : ℝ) + (t.toNNReal : ℝ) = 1 := by
        rw [Real.coe_toNNReal _ (sub_nonneg.mpr ht.2), Real.coe_toNNReal _ ht.1]
        ring
      exact hconv hmem.1 hmem.2 hw0' hw1' hwsum'
    let p_η : ProbabilityMeasure (IntervalCarrier L) :=
      ⟨((γ t : ProbabilityMeasure ℝ) : Measure ℝ).comap Subtype.val, by
        refine ⟨?_⟩
        rw [Measure.comap_apply Subtype.val Subtype.val_injective
          (fun _ hs ↦ hemb.measurableSet_image.mpr hs) _ MeasurableSet.univ,
          Set.image_univ, Subtype.range_coe_subtype]
        have huniv := measure_univ (μ := ((γ t : ProbabilityMeasure ℝ) : Measure ℝ))
        have hsplit := measure_add_measure_compl hS_meas
          (μ := ((γ t : ProbabilityMeasure ℝ) : Measure ℝ))
        rw [hγt_compl, add_zero] at hsplit
        exact hsplit.trans huniv⟩
    let η : TauCeti.WassersteinSpace 2 (IntervalCarrier L) :=
      TauCeti.WassersteinSpace.mk p_η
        (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded ⟨0, ⟨by linarith, by linarith⟩⟩
          BoundedSpace.bounded_univ (.of_forall mem_univ))
    have hη_push : pushW η = γ t := by
      refine TauCeti.WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective ?_)
      rw [hpush_coe]
      have hcoe_pull : ((η : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L))
        =
          ((γ t : ProbabilityMeasure ℝ) : Measure ℝ).comap Subtype.val :=
        (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans
          (ProbabilityMeasure.coe_mk _ _)
      rw [hcoe_pull]
      refine Measure.ext fun T hT ↦ ?_
      rw [Measure.map_apply measurable_subtype_coe hT,
        Measure.comap_apply Subtype.val Subtype.val_injective
          (fun _ hs ↦ hemb.measurableSet_image.mpr hs) _ (measurable_subtype_coe hT)]
      have himg : (Subtype.val : IntervalCarrier L → ℝ) ''
          ((Subtype.val : IntervalCarrier L → ℝ) ⁻¹' T) = T ∩ S_L := by
        ext y; simp [S_L, and_comm]
      rw [himg]
      have h1 : ((γ t : ProbabilityMeasure ℝ) : Measure ℝ) T ≤
          ((γ t : ProbabilityMeasure ℝ) : Measure ℝ) (T ∩ S_L) := by
        calc ((γ t : ProbabilityMeasure ℝ) : Measure ℝ) T
            ≤ ((γ t : ProbabilityMeasure ℝ) : Measure ℝ) ((T ∩ S_L) ∪ S_Lᶜ) :=
              measure_mono fun y hy ↦ by by_cases hyS : y ∈ S_L <;> tauto
          _ ≤ ((γ t : ProbabilityMeasure ℝ) : Measure ℝ) (T ∩ S_L) +
                ((γ t : ProbabilityMeasure ℝ) : Measure ℝ) S_Lᶜ := measure_union_le _ _
          _ = ((γ t : ProbabilityMeasure ℝ) : Measure ℝ) (T ∩ S_L) := by rw [hγt_compl, add_zero]
      exact le_antisymm (measure_mono Set.inter_subset_left) h1
    have hEnt_ineq :
        TauCeti.boltzmannEntropy M_L.reference
            ((η : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L)) ≤
          ((1 - t : ℝ) : EReal) * TauCeti.boltzmannEntropy M_L.reference
              ((η₀ : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L)) +
            ((t : ℝ) : EReal) * TauCeti.boltzmannEntropy M_L.reference
              ((η₁ : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L)) -
            ((1 / 2 * t * (1 - t) *
              (perturbedWassersteinSigned 1 0
                ((η₀ : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L))
                ((η₁ : ProbabilityMeasure (IntervalCarrier L)) :
                  Measure (IntervalCarrier L))) ^ 2 : ℝ) : EReal) := by
      have h_ps : perturbedWassersteinSigned 1 0
          ((η₀ : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L))
          ((η₁ : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L)) =
          dist η₀ η₁ := by
        simp only [perturbedWassersteinSigned, zero_le_one, ↓reduceIte]
        exact le_antisymm (perturbedWassersteinPlus_le le_rfl η₀ η₁)
          (by simpa using le_perturbedWassersteinPlus_add le_rfl η₀ η₁)
      rw [h_ps, TauCeti.MetricMeasureSpace.reference_ofFinite,
        ← hEnt_push η, hη_push, hEnt_tilted (γ t) hγt_compl,
        ← hEnt_push η₀, ← hEnt_push η₁, hEnt_tilted ν₀ (hpush_compl η₀),
        hEnt_tilted ν₁ (hpush_compl η₁), ← hpush_dist η₀ η₁]
      have hγ_ent := TauCeti.convexAlong_def.mp hγ_conv t ht
      rw [hγ_geod.source, hγ_geod.target] at hγ_ent
      simp only [← TauCeti.boltzmannEntropy_def] at hγ_ent
      have hzero : (0 / 2 * t * (1 - t) * dist ν₀ ν₁ ^ 2 : ℝ) = 0 := by ring
      rw [hzero, EReal.coe_zero, sub_zero] at hγ_ent
      have hb_bd (μ : TauCeti.WassersteinSpace 2 (IntervalCarrier L)) :
          ∃ B : ℝ, ∀ᵐ x ∂((pushW μ : ProbabilityMeasure ℝ) : Measure ℝ), |x| ≤ B :=
        ⟨L, (ae_iff.mpr (hpush_compl μ)).mono fun x hx ↦
          abs_le.mpr (show -L ≤ x ∧ x ≤ L from hx)⟩
      have hdist_sq := integral_sq_quantileBarycenter_eq ν₀ ν₁ (hb_bd η₀) (hb_bd η₁) ht
      dsimp only at hdist_sq
      rw [← hbar] at hdist_sq
      have hmoment_eq :
          ((1 / 2 * ∫ x : ℝ, x ^ 2 ∂((γ t : ProbabilityMeasure ℝ) : Measure ℝ) : ℝ) : EReal) =
            (((1 - t) : ℝ) : EReal) *
              ((1 / 2 * ∫ x : ℝ, x ^ 2 ∂((ν₀ : ProbabilityMeasure ℝ) : Measure ℝ) : ℝ) : EReal) +
            ((t : ℝ) : EReal) *
              ((1 / 2 * ∫ x : ℝ, x ^ 2 ∂((ν₁ : ProbabilityMeasure ℝ) : Measure ℝ) : ℝ) : EReal) -
            ((1 / 2 * t * (1 - t) * dist ν₀ ν₁ ^ 2 : ℝ) : EReal) := by
        norm_cast
        rw [hdist_sq]
        ring
      rw [hmoment_eq]
      by_cases hbot :
          TauCeti.boltzmannEntropy volume ((γ t : ProbabilityMeasure ℝ) : Measure ℝ) = ⊥
      · rw [hbot, EReal.bot_add, EReal.bot_add]
        exact bot_le
      · have htop_vol : TauCeti.boltzmannEntropy volume
            ((γ t : ProbabilityMeasure ℝ) : Measure ℝ) ≠ ⊤ := by
          intro htop
          rw [htop] at hγ_ent
          rw [← EReal.coe_toReal hE₀_vol.1 hE₀_vol.2,
            ← EReal.coe_toReal hE₁_vol.1 hE₁_vol.2] at hγ_ent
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
            refine hγ_ent.trans_eq ?_; push_cast; rfl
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
          refine hγ_ent.trans_eq ?_; push_cast; rfl
        have hZ_real :
            (1 - t) * Real.log (∫ x : ℝ, Real.exp (-(1 / 2 * x ^ 2)) ∂volume.restrict S_L) +
              t * Real.log (∫ x : ℝ, Real.exp (-(1 / 2 * x ^ 2)) ∂volume.restrict S_L) =
              Real.log (∫ x : ℝ, Real.exp (-(1 / 2 * x ^ 2)) ∂volume.restrict S_L) := by ring
        norm_cast
        linarith [hγ_real, hZ_real]
    have hE_η_nt : TauCeti.boltzmannEntropy M_L.reference
        ((η : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L)) ≠ ⊤ := by
      have h0b := TauCeti.boltzmannEntropy_ne_bot (m := m_L)
        (μ := ((η₀ : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L)))
      have h1b := TauCeti.boltzmannEntropy_ne_bot (m := m_L)
        (μ := ((η₁ : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L)))
      rw [TauCeti.MetricMeasureSpace.reference_ofFinite] at hEnt_ineq ⊢
      rw [← EReal.coe_toReal h0E h0b, ← EReal.coe_toReal h1E h1b] at hEnt_ineq
      intro htop
      rw [htop] at hEnt_ineq
      have hlt : (((1 - t) * (TauCeti.boltzmannEntropy m_L
          ((η₀ : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L))).toReal +
          t * (TauCeti.boltzmannEntropy m_L
            ((η₁ : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L))).toReal -
          1 / 2 * t * (1 - t) *
            (perturbedWassersteinSigned 1 0
              ((η₀ : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L))
              ((η₁ : ProbabilityMeasure (IntervalCarrier L)) :
                Measure (IntervalCarrier L))) ^ 2 : ℝ) : EReal) < ⊤ :=
        EReal.coe_lt_top _
      have hle' : (⊤ : EReal) ≤
          (((1 - t) * (TauCeti.boltzmannEntropy m_L
            ((η₀ : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L))).toReal +
            t * (TauCeti.boltzmannEntropy m_L
              ((η₁ : ProbabilityMeasure (IntervalCarrier L)) :
                Measure (IntervalCarrier L))).toReal -
            1 / 2 * t * (1 - t) *
              (perturbedWassersteinSigned 1 0
                ((η₀ : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L))
                ((η₁ : ProbabilityMeasure (IntervalCarrier L)) :
                  Measure (IntervalCarrier L))) ^ 2 : ℝ) : EReal) := by
        refine hEnt_ineq.trans_eq ?_; push_cast; rfl
      exact (not_le_of_gt hlt) hle'
    have hac_η : ((η : ProbabilityMeasure (IntervalCarrier L)) :
        Measure (IntervalCarrier L)) ≪ M_L.reference := by
      by_contra h
      exact hE_η_nt (TauCeti.boltzmannEntropy_of_not_absolutelyContinuous h)
    have hmid : IsRoughIntermediate 0 η₀ η₁ t η := by
      have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
      have hd0 := hγ_geod.dist_eq 0 h0 t ht
      have hd1 := hγ_geod.dist_eq t ht 1 h1
      rw [hγ_geod.source] at hd0
      rw [hγ_geod.target] at hd1
      refine ⟨?_, ?_⟩
      · rw [← hpush_dist, hη_push, hd0, ← hpush_dist η₀ η₁, zero_sub, abs_neg,
          abs_of_nonneg ht.1, add_zero]
      · rw [← hpush_dist, hη_push, hd1, ← hpush_dist η₀ η₁, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr ht.2), add_zero]
    exact ⟨η, hac_η, hmid, hEnt_ineq⟩
  have hm2 : TauCeti.HasFiniteMoment 2 M_L.reference := by
    rw [TauCeti.MetricMeasureSpace.reference_ofFinite]
    exact TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded ⟨0, ⟨by linarith, by linarith⟩⟩
      BoundedSpace.bounded_univ (.of_forall mem_univ)
  have : IsProbabilityMeasure M_L.reference := by
    rw [TauCeti.MetricMeasureSpace.reference_ofFinite]
    infer_instance
  have hT := thm_BS_rough_talagrand_p2 M_L hm2 one_pos hCurvP2 μ_tilde
    (by simpa [M_L] using hac) (by simpa [M_L] using hE_nt)
  have hW_eq : perturbedWassersteinPlus 0
      ((μ_tilde : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L))
      M_L.reference = dist μ_tilde μ_ref := by
    have hm_ref : ((μ_ref : ProbabilityMeasure (IntervalCarrier L)) :
        Measure (IntervalCarrier L)) = M_L.reference := by
      rw [TauCeti.MetricMeasureSpace.reference_ofFinite]; exact hμ_ref_coe
    rw [← hm_ref]
    exact le_antisymm (perturbedWassersteinPlus_le le_rfl μ_tilde μ_ref)
      (by simpa using le_perturbedWassersteinPlus_add le_rfl μ_tilde μ_ref)
  rw [hW_eq, div_one] at hT
  have hsq : dist μ_tilde μ_ref ^ 2 ≤ 2 * (TauCeti.boltzmannEntropy m_L
      ((μ_tilde : ProbabilityMeasure (IntervalCarrier L)) :
        Measure (IntervalCarrier L))).toReal := by
    have hE_nn : 0 ≤ 2 * (TauCeti.boltzmannEntropy m_L
        ((μ_tilde : ProbabilityMeasure (IntervalCarrier L)) :
          Measure (IntervalCarrier L))).toReal := by
      have h0 :=
        neg_log_le_boltzmannEntropy_of_compl_zero hac MeasurableSet.univ (by simp) (by simp)
      simp only [measure_univ, ENNReal.toReal_one, Real.log_one, neg_zero, EReal.coe_zero] at h0
      have hbot := TauCeti.boltzmannEntropy_ne_bot (m := m_L)
        (μ := ((μ_tilde : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L)))
      rw [← EReal.coe_toReal hE_nt hbot, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h0
      linarith
    rw [TauCeti.MetricMeasureSpace.reference_ofFinite] at hT
    calc dist μ_tilde μ_ref ^ 2
        ≤ Real.sqrt (2 * (TauCeti.boltzmannEntropy m_L
            ((μ_tilde : ProbabilityMeasure (IntervalCarrier L)) :
              Measure (IntervalCarrier L))).toReal) ^ 2 :=
          pow_le_pow_left₀ dist_nonneg hT 2
      _ = 2 * (TauCeti.boltzmannEntropy m_L
            ((μ_tilde : ProbabilityMeasure (IntervalCarrier L)) :
              Measure (IntervalCarrier L))).toReal :=
          Real.sq_sqrt hE_nn
  have hed_eq : TauCeti.wassersteinEDist 2
      ((μ_tilde : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L)) m_L =
      ENNReal.ofReal (dist μ_tilde μ_ref) := by
    have hne : TauCeti.wassersteinEDist 2
        ((μ_tilde : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L))
        ((μ_ref : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L)) ≠ ⊤ :=
      TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ_tilde μ_ref
    rw [← hμ_ref_coe, TauCeti.WassersteinSpace.dist_def, ENNReal.ofReal_toReal hne]
  rw [hed_eq]
  simp only [ENNReal.rpow_two, ← ENNReal.ofReal_pow (dist_nonneg (x := μ_tilde) (y := μ_ref)) 2]
  exact ENNReal.ofReal_le_ofReal hsq

/-- Helper: cutoff quantile transfer at `L > 0` yielding
`d_W(ν, m_R)^2 ≤ (8 R^2 / Z_L^2) Ent(ν | m_R)` where `Z_L = ∫_{-L}^L exp(-x^2/2) dx`. -/
-- tier: T2
private theorem intervalMMS_quantile_talagrand_cutoff {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    (ν : TauCeti.WassersteinSpace 2 (IntervalCarrier R))
    (hac : ((ν : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) ≪
      (IntervalMMS R).reference)
    (hE_nt : TauCeti.boltzmannEntropy (IntervalMMS R).reference
      ((ν : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) ≠ ⊤) :
    let Z_L : ℝ := ∫ x in (-L)..L, Real.exp (-(1 / 2 * x ^ 2))
    TauCeti.wassersteinEDist 2
        ((ν : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))
        (IntervalMMS R).reference ^ (2 : ℝ) ≤
      ENNReal.ofReal ((8 * R ^ 2 / Z_L ^ 2) *
        (TauCeti.boltzmannEntropy (IntervalMMS R).reference
          ((ν : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))).toReal) :=
            by
  dsimp only
  set S_L : Set ℝ := Icc (-L) L
  set S_R : Set ℝ := Icc (-R) R
  set g : ℝ → ℝ := fun x ↦ Real.exp (-(1 / 2 * x ^ 2))
  set Z_L : ℝ := ∫ x in (-L)..L, g x
  have hg_cont : Continuous g := by fun_prop
  have hg_pos : ∀ x : ℝ, 0 < g x := fun x ↦ Real.exp_pos _
  have hg_le_one : ∀ x : ℝ, g x ≤ 1 := fun x ↦ by
    dsimp [g]; rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg x]
  have hZ_eq_set : Z_L = ∫ x in S_L, g x := by
    dsimp [Z_L]
    rw [intervalIntegral.integral_of_le (by linarith), Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hZ_pos : 0 < Z_L := by
    rw [hZ_eq_set, setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun x ↦ (hg_pos x).le)
      hg_cont.continuousOn.integrableOn_Icc]
    have hsup : Function.support g = Set.univ := by ext x; simp [(hg_pos x).ne']
    rw [hsup, Set.univ_inter, Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  let F_L : ℝ → ℝ := fun z ↦ (∫ x in (-L)..z, g x) / Z_L
  let T_raw : ℝ → ℝ := fun z ↦ 2 * R * F_L z - R
  have hT_deriv (z : ℝ) : HasDerivAt T_raw (2 * R * g z / Z_L) z := by
    have hF_int := intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable (-L) z)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
    have hF : HasDerivAt F_L (g z / Z_L) z := hF_int.div_const Z_L
    have hT' : HasDerivAt (fun x ↦ 2 * R * F_L x - R) (2 * R * (g z / Z_L)) z :=
      (hF.const_mul (2 * R)).sub_const R
    simpa [T_raw, mul_div_assoc] using hT'
  have hT_cont : Continuous T_raw := continuous_iff_continuousAt.mpr fun z ↦
    (hT_deriv z).continuousAt
  have hT_smono : StrictMono T_raw :=
    strictMono_of_deriv_pos fun z ↦ by
      rw [(hT_deriv z).deriv]
      exact div_pos (mul_pos (by linarith) (hg_pos z)) hZ_pos
  let K_lip : ℝ≥0 := ⟨2 * R / Z_L, by positivity⟩
  have hT_lip_raw : LipschitzWith K_lip T_raw := by
    refine lipschitzWith_of_nnNorm_deriv_le (fun z ↦ (hT_deriv z).differentiableAt) fun z ↦ ?_
    rw [(hT_deriv z).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg (by positivity)]
    change 2 * R * g z / Z_L ≤ 2 * R / Z_L
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by linarith) (hg_le_one z)) hZ_pos.le
  have hT_negL : T_raw (-L) = -R := by
    dsimp [T_raw, F_L]
    simp [intervalIntegral.integral_same]
  have hT_L : T_raw L = R := by
    dsimp [T_raw, F_L]
    change 2 * R * (Z_L / Z_L) - R = R
    rw [div_self hZ_pos.ne']
    ring
  have hT_mem_R : ∀ z : IntervalCarrier L, T_raw z.1 ∈ S_R := fun z ↦
    ⟨hT_negL ▸ hT_smono.monotone z.2.1, hT_L ▸ hT_smono.monotone z.2.2⟩
  let T_L : IntervalCarrier L → IntervalCarrier R := fun z ↦ ⟨T_raw z.1, hT_mem_R z⟩
  have hT_L_lip : LipschitzWith K_lip T_L := by
    intro x y
    simpa [edist_dist, Subtype.dist_eq] using hT_lip_raw x.1 y.1
  have hT_L_cont : Continuous T_L := hT_L_lip.continuous
  have hT_L_bij : Function.Bijective T_L := by
    refine ⟨fun a b hab ↦ Subtype.ext (hT_smono.injective (congrArg Subtype.val hab)), fun y ↦ ?_⟩
    have hIvt : S_R ⊆ T_raw '' S_L := by
      rw [show S_R = Icc (T_raw (-L)) (T_raw L) by simp [S_R, hT_negL, hT_L]]
      exact intermediate_value_Icc (by linarith : -L ≤ L) hT_cont.continuousOn
    obtain ⟨a, haS, haT⟩ := hIvt y.2
    exact ⟨⟨a, haS⟩, Subtype.ext haT⟩
  have : CompactSpace (IntervalCarrier L) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc (a := -L) (b := L))
  let e_L : IntervalCarrier L ≃ₜ IntervalCarrier R :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective T_L hT_L_bij) hT_L_cont
  have he_L_eq : ∀ z : IntervalCarrier L, e_L z = T_L z := fun _ ↦ rfl
  let m_tilde : Measure ℝ := (volume.restrict S_L).tilted (fun x ↦ -(1 / 2 * x ^ 2))
  let m_L : Measure (IntervalCarrier L) := m_tilde.comap Subtype.val
  let m_R : Measure (IntervalCarrier R) := intervalMeasure R
  have hS_L_meas : MeasurableSet S_L := measurableSet_Icc
  have hS_R_meas : MeasurableSet S_R := measurableSet_Icc
  have hemb_L : MeasurableEmbedding (Subtype.val : IntervalCarrier L → ℝ) :=
    MeasurableEmbedding.subtype_coe hS_L_meas
  have hemb_R : MeasurableEmbedding (Subtype.val : IntervalCarrier R → ℝ) :=
    MeasurableEmbedding.subtype_coe hS_R_meas
  have hg_int_L : Integrable g (volume.restrict S_L) := hg_cont.continuousOn.integrableOn_Icc
  have : NeZero (volume.restrict S_L) := ⟨by
    have hvol : 0 < (volume.restrict S_L) Set.univ := by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    exact fun h ↦ hvol.ne' (by simp [h])⟩
  have : IsProbabilityMeasure m_tilde := MeasureTheory.isProbabilityMeasure_tilted hg_int_L
  have hmtilde_compl : m_tilde S_Lᶜ = 0 := by
    dsimp only [m_tilde]
    rw [Measure.tilted, withDensity_apply _ hS_L_meas.compl]
    change ∫⁻ x, ENNReal.ofReal (g x / ∫ y, g y ∂volume.restrict S_L)
      ∂((volume.restrict S_L).restrict S_Lᶜ) = 0
    rw [Measure.restrict_restrict hS_L_meas.compl, Set.compl_inter_self, Measure.restrict_empty,
      lintegral_zero_measure]
  have : IsProbabilityMeasure m_L := ⟨by
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs ↦ hemb_L.measurableSet_image.mpr hs) _ MeasurableSet.univ,
      Set.image_univ, Subtype.range_coe_subtype]
    have hsp := measure_add_measure_compl hS_L_meas (μ := m_tilde)
    rw [hmtilde_compl, add_zero, measure_univ] at hsp
    exact hsp⟩
  have : IsProbabilityMeasure m_R := intervalMeasure_isProbability hR
  have hm_L_map_val : m_L.map Subtype.val = m_tilde := by
    refine Measure.ext fun T hT ↦ ?_
    rw [Measure.map_apply measurable_subtype_coe hT]
    change (m_tilde.comap Subtype.val) (Subtype.val ⁻¹' T) = m_tilde T
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs ↦ hemb_L.measurableSet_image.mpr hs) _ (measurable_subtype_coe hT)]
    have himg : (Subtype.val : IntervalCarrier L → ℝ) ''
        ((Subtype.val : IntervalCarrier L → ℝ) ⁻¹' T) = T ∩ S_L := by
      ext y; simp [S_L, and_comm]
    rw [himg]
    have h1 : m_tilde T ≤ m_tilde (T ∩ S_L) := by
      calc m_tilde T ≤ m_tilde ((T ∩ S_L) ∪ S_Lᶜ) :=
            measure_mono fun y hy ↦ by by_cases hyS : y ∈ S_L <;> tauto
        _ ≤ m_tilde (T ∩ S_L) + m_tilde S_Lᶜ := measure_union_le _ _
        _ = m_tilde (T ∩ S_L) := by rw [hmtilde_compl, add_zero]
    exact le_antisymm (measure_mono Set.inter_subset_left) h1
  have hm_L_push : m_L.map (e_L : IntervalCarrier L → IntervalCarrier R) = m_R := by
    have hval_eq : (m_L.map (e_L : IntervalCarrier L → IntervalCarrier R)).map Subtype.val =
        m_R.map Subtype.val := by
      refine Measure.ext_of_Iic _ _ fun b ↦ ?_
      have hLHS_eq : (m_L.map (e_L : IntervalCarrier L → IntervalCarrier R)).map Subtype.val
          (Iic b) = m_tilde (S_L ∩ T_raw ⁻¹' Iic b) := by
        rw [Measure.map_map measurable_subtype_coe e_L.continuous.measurable,
          Measure.map_apply (measurable_subtype_coe.comp e_L.continuous.measurable)
            measurableSet_Iic,
          ← hm_L_map_val, Measure.map_apply measurable_subtype_coe
            (hS_L_meas.inter (measurableSet_Iic.preimage hT_cont.measurable))]
        congr 1; ext z; simp [he_L_eq, T_L]
      have hRHS_eq : m_R.map Subtype.val (Iic b) =
          (ENNReal.ofReal (2 * R))⁻¹ * volume (S_R ∩ Iic b) := by
        rw [Measure.map_apply measurable_subtype_coe measurableSet_Iic]
        dsimp [m_R, intervalMeasure]
        have himg : (Subtype.val : IntervalCarrier R → ℝ) ''
            (Subtype.val ⁻¹' Iic b) = S_R ∩ Iic b := by
          ext y; simp [S_R, and_comm]
        rw [Measure.comap_apply Subtype.val Subtype.val_injective
          (fun _ hs ↦ hemb_R.measurableSet_image.mpr hs) _
          (measurable_subtype_coe measurableSet_Iic),
          smul_apply, smul_eq_mul, himg,
          Measure.restrict_apply (hS_R_meas.inter measurableSet_Iic)]
        congr 2; ext x
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1⟩⟩
      rw [hLHS_eq, hRHS_eq]
      rcases lt_or_ge b (-R) with hb_lt | hb_ge
      · have hL_emp : S_L ∩ T_raw ⁻¹' Iic b = ∅ := by
          ext x; refine ⟨fun ⟨hxL, hxb⟩ ↦ ?_, False.elim⟩
          have hxb' : T_raw x ≤ b := hxb
          have : -R ≤ T_raw x := hT_negL ▸ hT_smono.monotone hxL.1
          linarith
        have hR_emp : S_R ∩ Iic b = ∅ := by
          ext x; refine ⟨fun ⟨hxR, hxb⟩ ↦ ?_, False.elim⟩
          exact absurd hxR.1 (not_le_of_gt (lt_of_le_of_lt hxb hb_lt))
        simp [hL_emp, hR_emp]
      · rcases le_or_gt R b with hb_top | hb_ltR
        · have hL_sub : S_L ∩ T_raw ⁻¹' Iic b = S_L := by
            ext x; refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, ?_⟩⟩
            exact (hT_L ▸ hT_smono.monotone hx.2).trans hb_top
          have hR_sub : S_R ∩ Iic b = S_R := by
            ext x; refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, hx.2.trans hb_top⟩⟩
          rw [hL_sub, hR_sub]
          have hL_one : m_tilde S_L = 1 := by
            have hsp := measure_add_measure_compl hS_L_meas (μ := m_tilde)
            rw [hmtilde_compl, add_zero, measure_univ] at hsp
            exact hsp
          have hR_one : (ENNReal.ofReal (2 * R))⁻¹ * volume S_R = 1 := by
            rw [show S_R = Icc (-R) R from rfl, Real.volume_Icc, show R - -R = 2 * R by ring]
            exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by linarith)).ne'
              ENNReal.ofReal_ne_top
          rw [hL_one, hR_one]
        · have hb_mem : b ∈ S_R := ⟨hb_ge, hb_ltR.le⟩
          obtain ⟨a, ha_eq⟩ := hT_L_bij.surjective ⟨b, hb_mem⟩
          have hb_eq : T_raw a.1 = b := congrArg Subtype.val ha_eq
          rw [← hb_eq]
          have hT_sub_eq : S_L ∩ T_raw ⁻¹' Iic (T_raw a.1) = Icc (-L) a.1 := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, S_L, Set.mem_Icc,
              hT_smono.le_iff_le]
            exact ⟨fun ⟨hx, hxa⟩ ↦ ⟨hx.1, hxa⟩, fun ⟨hx1, hxa⟩ ↦ ⟨⟨hx1, hxa.trans a.2.2⟩, hxa⟩⟩
          have hR_sub_eq : S_R ∩ Iic (T_raw a.1) = Icc (-R) (T_raw a.1) := by
            ext x; simp only [Set.mem_inter_iff, S_R, Set.mem_Icc, Set.mem_Iic]
            have hleR : T_raw a.1 ≤ R := by linarith
            exact ⟨fun ⟨hx, hxb⟩ ↦ ⟨hx.1, hxb⟩, fun ⟨hx1, hxb⟩ ↦ ⟨⟨hx1, hxb.trans hleR⟩, hxb⟩⟩
          rw [hT_sub_eq, hR_sub_eq, Real.volume_Icc,
            show T_raw a.1 - -R = (2 * R) * F_L a.1 by dsimp [T_raw]; ring,
            ENNReal.ofReal_mul (by linarith : 0 ≤ 2 * R), ← mul_assoc,
            ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top,
            one_mul]
          dsimp only [m_tilde]
          rw [Measure.tilted, withDensity_apply _ measurableSet_Icc,
            show (volume.restrict S_L).restrict (Icc (-L) a.1) = volume.restrict (Icc (-L) a.1) by
              rw [Measure.restrict_restrict measurableSet_Icc,
                Set.inter_eq_self_of_subset_left (Icc_subset_Icc_right a.2.2)]]
          have hdens : ∫⁻ x in Icc (-L) a.1,
              ENNReal.ofReal (g x / ∫ y, g y ∂volume.restrict S_L) ∂volume =
              ENNReal.ofReal ((∫ x in (-L)..a.1, g x) / Z_L) := by
            have hIcc : ∫⁻ x in Icc (-L) a.1,
                ENNReal.ofReal (g x / ∫ y, g y ∂volume.restrict S_L) ∂volume =
                ENNReal.ofReal (∫ x in Icc (-L) a.1, (g x / Z_L) ∂volume) := by
              rw [← hZ_eq_set]
              refine (ofReal_integral_eq_lintegral_ofReal
                (hg_cont.continuousOn.integrableOn_Icc.div_const Z_L)
                (ae_of_all _ fun x ↦ div_nonneg (hg_pos x).le hZ_pos.le)).symm
            rw [hIcc, integral_div, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
              ← intervalIntegral.integral_of_le a.2.1]
          dsimp [F_L]
          exact hdens
    exact hemb_R.map_injective hval_eq
  let e_meas : IntervalCarrier L ≃ᵐ IntervalCarrier R := e_L.toMeasurableEquiv
  let e_inv : IntervalCarrier R ≃ᵐ IntervalCarrier L := e_meas.symm
  let ν_m : Measure (IntervalCarrier R) :=
    ((ν : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))
  have hm_L_map_inv : m_R.map e_inv = m_L := by
    rw [← hm_L_push]
    change (m_L.map e_meas).map e_meas.symm = m_L
    rw [Measure.map_map e_inv.measurable e_meas.measurable]
    simp [e_inv]
  let ν_L_prob : ProbabilityMeasure (IntervalCarrier L) :=
    ⟨ν_m.map e_inv, ⟨by rw [Measure.map_apply e_inv.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩⟩
  have hν_L_coe : (ν_L_prob : Measure (IntervalCarrier L)) = ν_m.map e_inv := rfl
  let ν_L : TauCeti.WassersteinSpace 2 (IntervalCarrier L) :=
    TauCeti.WassersteinSpace.mk ν_L_prob
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded ⟨0, ⟨by linarith, by linarith⟩⟩
        BoundedSpace.bounded_univ (.of_forall mem_univ))
  have hν_L_m : ((ν_L : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L)) =
      ν_m.map e_inv :=
    (congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)).trans hν_L_coe
  have hν_map_L : ((ν_L : ProbabilityMeasure (IntervalCarrier L)) :
      Measure (IntervalCarrier L)).map e_L = ν_m := by
    rw [hν_L_m]
    change (ν_m.map e_meas.symm).map e_meas = ν_m
    rw [Measure.map_map e_meas.measurable e_meas.symm.measurable]
    simp
  have hm_R_eq : (IntervalMMS R).reference = m_R := by
    dsimp [IntervalMMS, m_R]
    exact TauCeti.MetricMeasureSpace.reference_ofFinite _
  have hac' : ν_m ≪ m_R := hm_R_eq ▸ hac
  have hac_L : ((ν_L : ProbabilityMeasure (IntervalCarrier L)) :
      Measure (IntervalCarrier L)) ≪ m_L := by
    rw [hν_L_m, ← hm_L_map_inv]
    exact hac'.map e_inv.measurable
  have hEnt_eq : TauCeti.boltzmannEntropy m_L
      ((ν_L : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L)) =
      TauCeti.boltzmannEntropy m_R ν_m := by
    have : IsFiniteMeasure m_R := inferInstance
    have : IsFiniteMeasure ν_m := inferInstance
    have : IsFiniteMeasure m_L := inferInstance
    have : IsFiniteMeasure ((ν_L : ProbabilityMeasure (IntervalCarrier L)) :
        Measure (IntervalCarrier L)) := inferInstance
    have hrn : ∀ᵐ x ∂m_L, ((ν_L : ProbabilityMeasure (IntervalCarrier L)) :
          Measure (IntervalCarrier L)).rnDeriv m_L x =
        ν_m.rnDeriv m_R (e_L x) := by
      have hwith : ((ν_L : ProbabilityMeasure (IntervalCarrier L)) :
          Measure (IntervalCarrier L)) =
          m_L.withDensity (fun x ↦ ν_m.rnDeriv m_R (e_L x)) := by
        refine e_meas.measurableEmbedding.map_injective ?_
        change ((ν_L : ProbabilityMeasure (IntervalCarrier L)) :
            Measure (IntervalCarrier L)).map e_L =
          (m_L.withDensity (fun x ↦ ν_m.rnDeriv m_R (e_L x))).map e_L
        rw [hν_map_L]
        have hmap_wd : (m_L.withDensity (fun x ↦ ν_m.rnDeriv m_R (e_L x))).map e_L =
            m_R.withDensity (ν_m.rnDeriv m_R) := by
          refine Measure.ext fun s hs ↦ ?_
          rw [Measure.map_apply e_L.continuous.measurable hs,
            withDensity_apply _ (e_L.continuous.measurable hs),
            withDensity_apply _ hs, ← hm_L_push,
            setLIntegral_map hs (Measure.measurable_rnDeriv _ _) e_L.continuous.measurable]
        rw [hmap_wd]
        exact (Measure.withDensity_rnDeriv_eq ν_m m_R hac').symm
      have hm_dense : Measurable (fun x ↦ ν_m.rnDeriv m_R (e_L x)) :=
        (Measure.measurable_rnDeriv _ _).comp e_L.continuous.measurable
      exact hwith ▸ Measure.rnDeriv_withDensity m_L hm_dense
    rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous hac_L,
      TauCeti.boltzmannEntropy_of_absolutelyContinuous hac']
    have hpos : ∫⁻ x, ENNReal.ofReal
        ((((ν_L : ProbabilityMeasure (IntervalCarrier L)) :
          Measure (IntervalCarrier L)).rnDeriv m_L x).toReal *
          Real.log (((ν_L : ProbabilityMeasure (IntervalCarrier L)) :
            Measure (IntervalCarrier L)).rnDeriv m_L x).toReal) ∂m_L =
        ∫⁻ y, ENNReal.ofReal
          ((ν_m.rnDeriv m_R y).toReal * Real.log (ν_m.rnDeriv m_R y).toReal)
          ∂m_R := by
      have hmR_push_pos : ∫⁻ y, ENNReal.ofReal
            ((ν_m.rnDeriv m_R y).toReal * Real.log (ν_m.rnDeriv m_R y).toReal) ∂m_R =
          ∫⁻ y, ENNReal.ofReal
            ((ν_m.rnDeriv m_R y).toReal * Real.log (ν_m.rnDeriv m_R y).toReal)
            ∂(m_L.map e_L) :=
        congrArg (fun μ ↦ ∫⁻ y, ENNReal.ofReal
          ((ν_m.rnDeriv m_R y).toReal * Real.log (ν_m.rnDeriv m_R y).toReal) ∂μ)
          hm_L_push.symm
      rw [hmR_push_pos, lintegral_map (by fun_prop) e_L.continuous.measurable]
      refine lintegral_congr_ae (hrn.mono fun x hx ↦ ?_)
      simp [hx]
    have hneg : ∫⁻ x, ENNReal.ofReal
        (-((((ν_L : ProbabilityMeasure (IntervalCarrier L)) :
          Measure (IntervalCarrier L)).rnDeriv m_L x).toReal *
          Real.log (((ν_L : ProbabilityMeasure (IntervalCarrier L)) :
            Measure (IntervalCarrier L)).rnDeriv m_L x).toReal)) ∂m_L =
        ∫⁻ y, ENNReal.ofReal
          (-((ν_m.rnDeriv m_R y).toReal * Real.log (ν_m.rnDeriv m_R y).toReal))
          ∂m_R := by
      have hmR_push_neg : ∫⁻ y, ENNReal.ofReal
            (-((ν_m.rnDeriv m_R y).toReal * Real.log (ν_m.rnDeriv m_R y).toReal)) ∂m_R =
          ∫⁻ y, ENNReal.ofReal
            (-((ν_m.rnDeriv m_R y).toReal * Real.log (ν_m.rnDeriv m_R y).toReal))
            ∂(m_L.map e_L) :=
        congrArg (fun μ ↦ ∫⁻ y, ENNReal.ofReal
          (-((ν_m.rnDeriv m_R y).toReal * Real.log (ν_m.rnDeriv m_R y).toReal)) ∂μ)
          hm_L_push.symm
      rw [hmR_push_neg, lintegral_map (by fun_prop) e_L.continuous.measurable]
      refine lintegral_congr_ae (hrn.mono fun x hx ↦ ?_)
      simp [hx]
    by_cases htop : ∫⁻ y, ENNReal.ofReal
        ((ν_m.rnDeriv m_R y).toReal * Real.log (ν_m.rnDeriv m_R y).toReal)
        ∂m_R = ∞
    · rw [TauCeti.potentialEnergy_eq_top_iff.mpr (hpos.trans htop),
        TauCeti.potentialEnergy_eq_top_iff.mpr htop]
    · rw [TauCeti.potentialEnergy_of_lintegral_ne_top (hpos ▸ htop),
        TauCeti.potentialEnergy_of_lintegral_ne_top htop, hpos, hneg]
  have hE_L_nt : TauCeti.boltzmannEntropy m_L
      ((ν_L : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L)) ≠ ⊤ := by
    rw [hEnt_eq, ← hm_R_eq]; exact hE_nt
  have hTal_L := truncatedStdGaussian_talagrand hL ν_L hac_L hE_L_nt
  have he_L_lip : LipschitzWith K_lip (e_L : IntervalCarrier L → IntervalCarrier R) :=
    fun x y ↦ by simpa [he_L_eq] using hT_L_lip x y
  have hW_push := TauCeti.wassersteinEDist_map_le_mul (p := 2) measurable_edist
    e_L.continuous.measurable he_L_lip
    ((ν_L : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L)) m_L
  have hW_sq : TauCeti.wassersteinEDist 2 ν_m m_R ^ (2 : ℝ) ≤
      ENNReal.ofReal ((2 * R / Z_L) ^ 2) *
        TauCeti.wassersteinEDist 2
          ((ν_L : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L)) m_L ^
          (2 : ℝ) := by
    have hK_coe : ((K_lip : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (2 * R / Z_L) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
      congr 1
    have h1 : TauCeti.wassersteinEDist 2 ν_m m_R ≤
        ENNReal.ofReal (2 * R / Z_L) * TauCeti.wassersteinEDist 2
          ((ν_L : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L)) m_L := by
      simpa [hν_map_L, hm_L_push, hK_coe] using hW_push
    have h2 := ENNReal.rpow_le_rpow h1 zero_le_two
    refine h2.trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two, Real.rpow_two]
  rw [← hm_R_eq] at hW_sq
  refine hW_sq.trans ?_
  calc ENNReal.ofReal ((2 * R / Z_L) ^ 2) *
        TauCeti.wassersteinEDist 2
          ((ν_L : ProbabilityMeasure (IntervalCarrier L)) : Measure (IntervalCarrier L)) m_L ^
          (2 : ℝ)
      ≤ ENNReal.ofReal ((2 * R / Z_L) ^ 2) *
          ENNReal.ofReal (2 * (TauCeti.boltzmannEntropy m_L
            ((ν_L : ProbabilityMeasure (IntervalCarrier L)) :
              Measure (IntervalCarrier L))).toReal) :=
        mul_le_mul_of_nonneg_left hTal_L bot_le
    _ = ENNReal.ofReal ((8 * R ^ 2 / Z_L ^ 2) *
          (TauCeti.boltzmannEntropy m_R ν_m).toReal) := by
        rw [hEnt_eq, ← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1; ring
    _ = ENNReal.ofReal ((8 * R ^ 2 / Z_L ^ 2) *
          (TauCeti.boltzmannEntropy (IntervalMMS R).reference ν_m).toReal) := by
        rw [← hm_R_eq]

/-- **1D Gaussian quantile Talagrand transfer on `[-R, R]` (`0 < R`)**:
`d_W(ν, m_B)^2 ≤ (4 / π) R^2 Ent(ν | m_B)` for all `ν ≪ m_B`. -/
-- tier: T2
theorem intervalMMS_quantile_talagrand {R : ℝ} (hR : 0 < R)
    (ν : TauCeti.WassersteinSpace 2 (IntervalCarrier R))
    (hac : ((ν : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) ≪
      (IntervalMMS R).reference)
    (hE_nt : TauCeti.boltzmannEntropy (IntervalMMS R).reference
      ((ν : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) ≠ ⊤) :
    TauCeti.wassersteinEDist 2
        ((ν : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))
        (IntervalMMS R).reference ^ (2 : ℝ) ≤
      ENNReal.ofReal ((4 / Real.pi) * R ^ 2 *
        (TauCeti.boltzmannEntropy (IntervalMMS R).reference
          ((ν : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))).toReal) :=
            by
  let Z : ℕ → ℝ := fun n ↦ ∫ x in (-((n : ℝ) + 1))..((n : ℝ) + 1), Real.exp (-(1 / 2 * x ^ 2))
  have hZ_lim : Tendsto Z atTop (𝓝 (Real.sqrt (2 * Real.pi))) := by
    have hint_g : Integrable (fun x : ℝ ↦ Real.exp (-(1 / 2 * x ^ 2))) volume := by
      simpa [neg_mul] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    have hgauss : ∫ x : ℝ, Real.exp (-(1 / 2 * x ^ 2)) = Real.sqrt (2 * Real.pi) := by
      have h1 := integral_gaussian (1 / 2 : ℝ)
      have h2 : Real.sqrt Real.pi * Real.sqrt 2 = Real.sqrt (2 * Real.pi) := by
        rw [← Real.sqrt_mul Real.pi_pos.le]; ring_nf
      simpa [neg_mul, h2] using h1
    rw [← hgauss]
    have hZ_lim_fn : Tendsto (fun n : ℕ ↦
        ∫ x : ℝ, (Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1)).indicator
          (fun y ↦ Real.exp (-(1 / 2 * y ^ 2))) x ∂volume) atTop
        (𝓝 (∫ x : ℝ, Real.exp (-(1 / 2 * x ^ 2)) ∂volume)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ Real.exp (-(1 / 2 * x ^ 2)))
        (fun n ↦ (by fun_prop : Measurable fun y ↦ Real.exp (-(1 / 2 * y ^ 2))).indicator
          measurableSet_Ioc |>.aestronglyMeasurable)
        hint_g
        (fun n ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦
            (Real.exp_pos _).le) _)]
          exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ (Real.exp_pos _).le))
        (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' <| by
          obtain ⟨N, hN⟩ := exists_nat_gt |x|
          refine Filter.eventually_atTop.mpr ⟨N, fun (n : ℕ) hn ↦ ?_⟩
          have hxn : x ∈ Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1) := by
            have hlt : |x| < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
            obtain ⟨h1, h2⟩ := abs_lt.mp hlt
            exact ⟨h1, h2.le⟩
          exact (Set.indicator_of_mem hxn (fun y ↦ Real.exp (-(1 / 2 * y ^ 2)))).symm)
    refine hZ_lim_fn.congr fun n ↦ ?_
    dsimp [Z]
    rw [intervalIntegral.integral_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n]),
      integral_indicator measurableSet_Ioc]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hcoeff_lim : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal ((8 * R ^ 2 / Z n ^ 2) *
        (TauCeti.boltzmannEntropy (IntervalMMS R).reference
          ((ν : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))).toReal))
      atTop
      (𝓝 (ENNReal.ofReal ((4 / Real.pi) * R ^ 2 *
        (TauCeti.boltzmannEntropy (IntervalMMS R).reference
          ((ν : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))).toReal))) :=
            by
    refine ENNReal.tendsto_ofReal ?_
    have hlim_sq : Tendsto (fun n : ℕ ↦ (8 * R ^ 2 / Z n ^ 2) *
        (TauCeti.boltzmannEntropy (IntervalMMS R).reference
          ((ν : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))).toReal)
        atTop (𝓝 ((8 * R ^ 2 / Real.sqrt (2 * Real.pi) ^ 2) *
          (TauCeti.boltzmannEntropy (IntervalMMS R).reference
            ((ν : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))).toReal))
              := by
      refine Tendsto.mul_const _ (Tendsto.div tendsto_const_nhds
        (hZ_lim.pow 2) (pow_ne_zero 2 hsqrt_pos.ne'))
    have hsq_eq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    have hnum_eq : (8 * R ^ 2 / Real.sqrt (2 * Real.pi) ^ 2) = (4 / Real.pi) * R ^ 2 := by
      rw [hsq_eq]; field_simp; ring
    rwa [hnum_eq] at hlim_sq
  refine ge_of_tendsto hcoeff_lim (Eventually.of_forall fun n ↦ ?_)
  have hcut := intervalMMS_quantile_talagrand_cutoff (L := (n : ℝ) + 1) hR
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) ν hac hE_nt
  dsimp only [Z]
  dsimp only at hcut
  exact hcut

/-- Scalar scaling invariance of `CurvatureDimension 0 N` (`0 < c < ∞`): used to transfer
`(BoxMMS 1 R).CurvatureDimension 0 1` to `(IntervalMMS R).CurvatureDimension 0 1`. -/
-- tier: T1
private theorem curvatureDimension_zero_smul_right {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X]
    (M : TauCeti.MetricMeasureSpace X) [IsFiniteMeasure M.reference] {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ∞) {N : ℝ} (hN : 1 ≤ N) (hCD : M.CurvatureDimension 0 N) :
    let M' : TauCeti.MetricMeasureSpace X :=
      ⟨c • M.reference, fun _ hs ↦ ENNReal.mul_lt_top hctop.lt_top (M.finite_bounded _ hs)⟩
    M'.CurvatureDimension 0 N := by
  dsimp only
  rw [TauCeti.MetricMeasureSpace.curvatureDimension_iff]
  intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁
  set M' : TauCeti.MetricMeasureSpace X :=
    ⟨c • M.reference, fun _ hs ↦ ENNReal.mul_lt_top hctop.lt_top (M.finite_bounded _ hs)⟩
  have : IsFiniteMeasure M'.reference := ⟨by
    dsimp [M']; rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hctop.lt_top (measure_lt_top M.reference _)⟩
  have hm_ac : M'.reference ≪ M.reference := Measure.smul_absolutelyContinuous
  have hm_ac' : M.reference ≪ M'.reference := by
    intro A hA
    have hsm : (c • M.reference) A = 0 := hA
    rw [smul_apply, smul_eq_mul, mul_eq_zero] at hsm
    exact hsm.resolve_left hc0
  have h₀ : ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M.reference := hac₀.trans hm_ac
  have h₁ : ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M.reference := hac₁.trans hm_ac
  obtain ⟨q, hq, γ, hγ_geod, hγ_props⟩ :=
    (TauCeti.MetricMeasureSpace.curvatureDimension_iff.mp hCD) h₀ h₁ hb₀ hb₁
  refine ⟨q, hq, γ, hγ_geod, fun t ht ↦ ?_⟩
  obtain ⟨hγ_ac, hγ_bdd, hS⟩ := hγ_props t ht
  refine ⟨hγ_ac.trans hm_ac', hγ_bdd, fun N' hN' ↦ ?_⟩
  have hN'_pos : 0 < N' := zero_lt_one.trans_le (hN.trans hN')
  have hrenyi_smul (ν : Measure X) [IsProbabilityMeasure ν] (hν : ν ≪ M.reference) :
      TauCeti.renyiEntropy N' M'.reference ν =
        ((c ^ N'⁻¹ : ℝ≥0∞) : EReal) * TauCeti.renyiEntropy N' M.reference ν := by
    have : ν.HaveLebesgueDecomposition M.reference :=
      Measure.haveLebesgueDecomposition_of_sigmaFinite ν M.reference
    have : ν.HaveLebesgueDecomposition M'.reference :=
      Measure.haveLebesgueDecomposition_of_sigmaFinite ν M'.reference
    rw [TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'_pos hν,
      TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'_pos (hν.trans hm_ac')]
    have hrn : ∀ᵐ x ∂ν, ν.rnDeriv M'.reference x = c⁻¹ * ν.rnDeriv M.reference x := by
      have h1 : M'.reference.withDensity (fun x ↦ c⁻¹ * ν.rnDeriv M.reference x) = ν := by
        refine Measure.ext fun s hs ↦ ?_
        dsimp [M']
        rw [withDensity_apply _ hs, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
          lintegral_const_mul _ (Measure.measurable_rnDeriv _ _), ← mul_assoc,
          ENNReal.mul_inv_cancel hc0 hctop, one_mul, ← withDensity_apply _ hs]
        exact congrArg (fun μ ↦ μ s) (Measure.withDensity_rnDeriv_eq ν M.reference hν)
      have h_wd : (M'.reference.withDensity (fun x ↦ c⁻¹ * ν.rnDeriv M.reference x)).rnDeriv
          M'.reference =ᵐ[M'.reference] fun x ↦ c⁻¹ * ν.rnDeriv M.reference x :=
        Measure.rnDeriv_withDensity M'.reference
          ((Measure.measurable_rnDeriv ν M.reference).const_mul c⁻¹)
      exact ae_iff.mpr ((hν.trans hm_ac')
        (ae_iff.mp (Filter.EventuallyEq.eventually (by simpa [h1] using h_wd))))
    have hint_eq : ∫⁻ x, ν.rnDeriv M'.reference x ^ (-N'⁻¹) ∂ν =
        c ^ N'⁻¹ * ∫⁻ x, ν.rnDeriv M.reference x ^ (-N'⁻¹) ∂ν := by
      rw [← lintegral_const_mul _ ((Measure.measurable_rnDeriv ν M.reference).pow_const _)]
      refine lintegral_congr_ae (hrn.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx, ENNReal.mul_rpow_eq_ite]
      simp [hc0, hctop, ENNReal.inv_rpow, ENNReal.rpow_neg]
    rw [hint_eq, EReal.coe_ennreal_mul, mul_neg]
  have hS' := hS N' hN'
  have hzero_rhs : -((∫⁻ z, (TauCeti.distortionTau 0 N' (1 - t) (dist z.1 z.2) *
          ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.1 ^ (-N'⁻¹) +
        TauCeti.distortionTau 0 N' t (dist z.1 z.2) *
          ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M.reference z.2 ^ (-N'⁻¹)) ∂q :
        ℝ≥0∞) : EReal) =
      ((1 - t : ℝ) : EReal) * TauCeti.renyiEntropy N' M.reference
          ((μ₀ : ProbabilityMeasure X) : Measure X) +
        ((t : ℝ) : EReal) * TauCeti.renyiEntropy N' M.reference
          ((μ₁ : ProbabilityMeasure X) : Measure X) := by
    have : ((μ₀ : ProbabilityMeasure X) : Measure X).HaveLebesgueDecomposition M.reference :=
      Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
    have : ((μ₁ : ProbabilityMeasure X) : Measure X).HaveLebesgueDecomposition M.reference :=
      Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
    have hl := lintegral_distortionTau_zero_eq (m := M.reference) hq.toIsCoupling 0 N' t
    simp_rw [TauCeti.distortionTau_zero_left] at hl ⊢
    rw [TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'_pos h₀,
      TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'_pos h₁, hl,
      EReal.neg_coe_ennreal_ofReal_mul_add_ofReal_mul (sub_nonneg.mpr ht.2) ht.1]
  have hzero_rhs' : -((∫⁻ z, (TauCeti.distortionTau 0 N' (1 - t) (dist z.1 z.2) *
          ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M'.reference z.1 ^ (-N'⁻¹) +
        TauCeti.distortionTau 0 N' t (dist z.1 z.2) *
          ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M'.reference z.2 ^ (-N'⁻¹)) ∂q :
        ℝ≥0∞) : EReal) =
      ((1 - t : ℝ) : EReal) * TauCeti.renyiEntropy N' M'.reference
          ((μ₀ : ProbabilityMeasure X) : Measure X) +
        ((t : ℝ) : EReal) * TauCeti.renyiEntropy N' M'.reference
          ((μ₁ : ProbabilityMeasure X) : Measure X) := by
    have : ((μ₀ : ProbabilityMeasure X) : Measure X).HaveLebesgueDecomposition M'.reference :=
      Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
    have : ((μ₁ : ProbabilityMeasure X) : Measure X).HaveLebesgueDecomposition M'.reference :=
      Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
    have hl := lintegral_distortionTau_zero_eq (m := M'.reference) hq.toIsCoupling 0 N' t
    simp_rw [TauCeti.distortionTau_zero_left] at hl ⊢
    rw [TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'_pos hac₀,
      TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'_pos hac₁, hl,
      EReal.neg_coe_ennreal_ofReal_mul_add_ofReal_mul (sub_nonneg.mpr ht.2) ht.1]
  rw [hzero_rhs']
  have hcomb : TauCeti.renyiEntropy N' M.reference ((γ t : ProbabilityMeasure X) : Measure X) ≤
      ((1 - t : ℝ) : EReal) * TauCeti.renyiEntropy N' M.reference
          ((μ₀ : ProbabilityMeasure X) : Measure X) +
        ((t : ℝ) : EReal) * TauCeti.renyiEntropy N' M.reference
          ((μ₁ : ProbabilityMeasure X) : Measure X) :=
    hS'.trans_eq hzero_rhs
  rw [hrenyi_smul _ hγ_ac, hrenyi_smul _ h₀, hrenyi_smul _ h₁]
  have hc_pow_pos : (0 : EReal) ≤ ((c ^ N'⁻¹ : ℝ≥0∞) : EReal) := by positivity
  calc ((c ^ N'⁻¹ : ℝ≥0∞) : EReal) *
        TauCeti.renyiEntropy N' M.reference ((γ t : ProbabilityMeasure X) : Measure X)
      ≤ ((c ^ N'⁻¹ : ℝ≥0∞) : EReal) *
          (((1 - t : ℝ) : EReal) * TauCeti.renyiEntropy N' M.reference
              ((μ₀ : ProbabilityMeasure X) : Measure X) +
            ((t : ℝ) : EReal) * TauCeti.renyiEntropy N' M.reference
              ((μ₁ : ProbabilityMeasure X) : Measure X)) :=
        mul_le_mul_of_nonneg_left hcomb hc_pow_pos
    _ = ((1 - t : ℝ) : EReal) * (((c ^ N'⁻¹ : ℝ≥0∞) : EReal) *
            TauCeti.renyiEntropy N' M.reference ((μ₀ : ProbabilityMeasure X) : Measure X)) +
          ((t : ℝ) : EReal) * (((c ^ N'⁻¹ : ℝ≥0∞) : EReal) *
            TauCeti.renyiEntropy N' M.reference ((μ₁ : ProbabilityMeasure X) : Measure X)) := by
        have hbot₀ : TauCeti.renyiEntropy N' M.reference
            ((μ₀ : ProbabilityMeasure X) : Measure X) ≠ ⊥ :=
          TauCeti.renyiEntropy_ne_bot_of_measure_compl_eq_zero (hN.trans hN')
            Measure.measure_compl_support (M.finite_bounded _ hb₀).ne
        have hbot₁ : TauCeti.renyiEntropy N' M.reference
            ((μ₁ : ProbabilityMeasure X) : Measure X) ≠ ⊥ :=
          TauCeti.renyiEntropy_ne_bot_of_measure_compl_eq_zero (hN.trans hN')
            Measure.measure_compl_support (M.finite_bounded _ hb₁).ne
        have htop₀ := TauCeti.renyiEntropy_ne_top (N := N') (m := M.reference)
          (μ := ((μ₀ : ProbabilityMeasure X) : Measure X))
        have htop₁ := TauCeti.renyiEntropy_ne_top (N := N') (m := M.reference)
          (μ := ((μ₁ : ProbabilityMeasure X) : Measure X))
        have hctop' : (c ^ N'⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.rpow_ne_top_of_ne_zero hc0 hctop
        rw [← EReal.coe_toReal htop₀ hbot₀, ← EReal.coe_toReal htop₁ hbot₁,
          ← EReal.coe_ennreal_toReal hctop']
        norm_cast; ring

/-- The flat interval `IntervalMMS R` (`0 < R`) satisfies Sturm's `CurvatureDimension 0 1`
(transferred from `(BoxMMS 1 R).CurvatureDimension 0 1`). -/
-- tier: T2
theorem intervalMMS_cd_zero_one {R : ℝ} (hR : 0 < R) :
    (IntervalMMS R).CurvatureDimension 0 1 := by
  have hBox : (BoxMMS 1 R).CurvatureDimension 0 1 := by
    simpa using boxMMS_curvatureDimension_zero (m := 1) (by decide) hR
  have hc0 : (ENNReal.ofReal (2 * R))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hctop : (ENNReal.ofReal (2 * R))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hBox_fin : IsFiniteMeasure (BoxMMS 1 R).reference := ⟨by
    exact (BoxMMS 1 R).finite_bounded Set.univ BoundedSpace.bounded_univ⟩
  have hBox_norm := curvatureDimension_zero_smul_right (BoxMMS 1 R) hc0 hctop le_rfl hBox
  let e : BoxCarrier 1 R ≃ᵢ IntervalCarrier R :=
    { toFun := fun x ↦ ⟨x.1 0, x.2 0⟩
      invFun := fun y ↦ ⟨WithLp.toLp 2 (fun _ ↦ y.1), fun _ ↦ y.2⟩
      left_inv := fun x ↦ Subtype.ext (by ext i; fin_cases i; rfl)
      right_inv := fun _ ↦ rfl
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
        rw [Subtype.dist_eq, Subtype.dist_eq, PiLp.dist_eq_of_L2, Fin.sum_univ_one]
        simp [Real.dist_eq, Real.sqrt_sq_eq_abs] }
  have he_map : ((ENNReal.ofReal (2 * R))⁻¹ • boxMeasure 1 R).map e = intervalMeasure R := by
    have hm_e : (boxMeasure 1 R).map e =
        (volume.restrict (Icc (-R) R)).comap (Subtype.val : IntervalCarrier R → ℝ) := by
      have hemb_I : MeasurableEmbedding (Subtype.val : IntervalCarrier R → ℝ) :=
        MeasurableEmbedding.subtype_coe measurableSet_Icc
      refine hemb_I.map_injective ?_
      have hcomp : (Subtype.val : IntervalCarrier R → ℝ) ∘ e =
          (fun x : Euc 1 ↦ x 0) ∘ Subtype.val := rfl
      rw [Measure.map_map measurable_subtype_coe e.continuous.measurable, hcomp,
        ← Measure.map_map (by fun_prop : Measurable fun x : Euc 1 ↦ x 0) measurable_subtype_coe,
        map_subtype_boxMeasure]
      have hm1_pres : MeasurePreserving (fun x : Euc 1 ↦ x 0) volume volume :=
        (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
          (PiLp.volume_preserving_ofLp (Fin 1))
      have hpre : (fun x : Euc 1 ↦ x 0) ⁻¹' Icc (-R) R = boxSet 1 R := by
        ext x; simp [boxSet, Fin.forall_fin_one]
      have heq_map : (volume.restrict (boxSet 1 R)).map (fun x : Euc 1 ↦ x 0) =
          volume.restrict (Icc (-R) R) := by
        refine Measure.ext fun T hT ↦ ?_
        rw [Measure.map_apply (by fun_prop) hT,
          Measure.restrict_apply ((by fun_prop : Measurable fun x : Euc 1 ↦ x 0) hT),
          Measure.restrict_apply hT, ← hpre, ← Set.preimage_inter,
          ← hm1_pres.measure_preimage (hT.inter measurableSet_Icc).nullMeasurableSet]
      rw [heq_map, hemb_I.map_comap, Subtype.range_coe_subtype, Set.ofPred_mem_eq,
        Measure.restrict_restrict measurableSet_Icc, Set.inter_self]
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply e.continuous.measurable hs, smul_apply, smul_eq_mul,
      ← Measure.map_apply e.continuous.measurable hs, hm_e]
    dsimp [intervalMeasure]
    rw [Measure.comap_smul]
    rfl
  have hm_R_ref : (IntervalMMS R).reference = intervalMeasure R := by
    dsimp [IntervalMMS]
    exact TauCeti.MetricMeasureSpace.reference_ofFinite _
  rw [TauCeti.MetricMeasureSpace.curvatureDimension_iff, hm_R_ref]
  intro μ₀ μ₁ hac₀ hac₁ _ _
  let em : BoxCarrier 1 R ≃ᵐ IntervalCarrier R := e.toHomeomorph.toMeasurableEquiv
  have hem_iso : Isometry em := e.isometry
  let eW := TauCeti.WassersteinSpace.mapIsometryEquiv (p := 2) em hem_iso
  -- Map endpoints back to `BoxCarrier 1 R`, run `hBox_norm`, map forward.
  let e_inv : IntervalCarrier R ≃ᵢ BoxCarrier 1 R := e.symm
  have he_inv_map : (intervalMeasure R).map e_inv =
      (ENNReal.ofReal (2 * R))⁻¹ • boxMeasure 1 R := by
    rw [← he_map, Measure.map_map e_inv.continuous.measurable e.continuous.measurable,
      show (e_inv : IntervalCarrier R → BoxCarrier 1 R) ∘ e = id from
        funext fun x ↦ e.symm_apply_apply x,
      Measure.map_id]
  have hprob₀_B : IsProbabilityMeasure
      (((μ₀ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)).map e_inv) :=
    ⟨by rw [Measure.map_apply e_inv.continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hprob₁_B : IsProbabilityMeasure
      (((μ₁ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)).map e_inv) :=
    ⟨by rw [Measure.map_apply e_inv.continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  let ν₀_B_prob : ProbabilityMeasure (BoxCarrier 1 R) :=
    ⟨((μ₀ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)).map e_inv,
      hprob₀_B⟩
  let ν₁_B_prob : ProbabilityMeasure (BoxCarrier 1 R) :=
    ⟨((μ₁ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)).map e_inv,
      hprob₁_B⟩
  let ν₀_B : TauCeti.WassersteinSpace 2 (BoxCarrier 1 R) :=
    TauCeti.WassersteinSpace.mk ν₀_B_prob
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded
        ⟨0, fun _ ↦ by simp only [PiLp.zero_apply]; constructor <;> linarith⟩
        BoundedSpace.bounded_univ (.of_forall mem_univ))
  let ν₁_B : TauCeti.WassersteinSpace 2 (BoxCarrier 1 R) :=
    TauCeti.WassersteinSpace.mk ν₁_B_prob
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded
        ⟨0, fun _ ↦ by simp only [PiLp.zero_apply]; constructor <;> linarith⟩
        BoundedSpace.bounded_univ (.of_forall mem_univ))
  have hac₀_B : ((ν₀_B : ProbabilityMeasure (BoxCarrier 1 R)) : Measure (BoxCarrier 1 R)) ≪
      (ENNReal.ofReal (2 * R))⁻¹ • boxMeasure 1 R := by
    rw [congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk ν₀_B_prob _),
      ← he_inv_map]
    exact hac₀.map e_inv.continuous.measurable
  have hac₁_B : ((ν₁_B : ProbabilityMeasure (BoxCarrier 1 R)) : Measure (BoxCarrier 1 R)) ≪
      (ENNReal.ofReal (2 * R))⁻¹ • boxMeasure 1 R := by
    rw [congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk ν₁_B_prob _),
      ← he_inv_map]
    exact hac₁.map e_inv.continuous.measurable
  dsimp only at hBox_norm
  rw [TauCeti.MetricMeasureSpace.curvatureDimension_iff] at hBox_norm
  obtain ⟨q_B, hq_B, γ_B, hγ_geod, hγ_props⟩ :=
    hBox_norm hac₀_B hac₁_B
      (BoundedSpace.bounded_univ.subset (Set.subset_univ _))
      (BoundedSpace.bounded_univ.subset (Set.subset_univ _))
  have he_edist : ∀ x y : BoxCarrier 1 R, edist (e x) (e y) = edist x y := e.isometry
  have hν₀_map : ((ν₀_B : ProbabilityMeasure (BoxCarrier 1 R)) :
      Measure (BoxCarrier 1 R)).map e =
      ((μ₀ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) := by
    rw [congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk ν₀_B_prob _)]
    change (((μ₀ : ProbabilityMeasure (IntervalCarrier R)) :
      Measure (IntervalCarrier R)).map e_inv).map e = _
    rw [Measure.map_map e.continuous.measurable e_inv.continuous.measurable,
      show (e : BoxCarrier 1 R → IntervalCarrier R) ∘ e_inv = id from
        funext fun y ↦ e.apply_symm_apply y,
      Measure.map_id]
  have hν₁_map : ((ν₁_B : ProbabilityMeasure (BoxCarrier 1 R)) :
      Measure (BoxCarrier 1 R)).map e =
      ((μ₁ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) := by
    rw [congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk ν₁_B_prob _)]
    change (((μ₁ : ProbabilityMeasure (IntervalCarrier R)) :
      Measure (IntervalCarrier R)).map e_inv).map e = _
    rw [Measure.map_map e.continuous.measurable e_inv.continuous.measurable,
      show (e : BoxCarrier 1 R → IntervalCarrier R) ∘ e_inv = id from
        funext fun y ↦ e.apply_symm_apply y,
      Measure.map_id]
  have hq_opt : TauCeti.IsOptimalCoupling (fun z ↦ edist z.1 z.2 ^ (2 : ℝ))
      (q_B.map (Prod.map e e))
      ((μ₀ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))
      ((μ₁ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) := by
    obtain ⟨hc_B, hopt_B⟩ := (TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist
      two_ne_zero ENNReal.ofNat_ne_top).1 (by simpa using hq_B)
    have hc_I : TauCeti.IsCoupling (q_B.map (Prod.map e e))
        ((μ₀ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))
        ((μ₁ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) := by
      refine ⟨?_, ?_⟩
      · rw [Measure.fst, Measure.map_map measurable_fst
            (e.continuous.measurable.prodMap e.continuous.measurable),
          show Prod.fst ∘ Prod.map e e = e ∘ Prod.fst from rfl,
          ← Measure.map_map e.continuous.measurable measurable_fst,
          show q_B.map Prod.fst = _ from hc_B.fst_eq, hν₀_map]
      · rw [Measure.snd, Measure.map_map measurable_snd
            (e.continuous.measurable.prodMap e.continuous.measurable),
          show Prod.snd ∘ Prod.map e e = e ∘ Prod.snd from rfl,
          ← Measure.map_map e.continuous.measurable measurable_snd,
          show q_B.map Prod.snd = _ from hc_B.snd_eq, hν₁_map]
    refine (TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist
      two_ne_zero ENNReal.ofNat_ne_top).2 ⟨hc_I, ?_⟩
    have hl_eq : eLpNorm (fun z : IntervalCarrier R × IntervalCarrier R ↦ edist z.1 z.2) 2
        (q_B.map (Prod.map e e)) =
        eLpNorm (fun z : BoxCarrier 1 R × BoxCarrier 1 R ↦ edist z.1 z.2) 2 q_B := by
      rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top
          measurable_edist.aemeasurable,
        TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top
          measurable_edist.aemeasurable,
        lintegral_map (measurable_edist.pow_const _)
          (e.continuous.measurable.prodMap e.continuous.measurable)]
      congr 1; refine lintegral_congr fun z ↦ ?_; simp [he_edist]
    have hw_eq : TauCeti.wassersteinEDist 2
        ((ν₀_B : ProbabilityMeasure (BoxCarrier 1 R)) : Measure (BoxCarrier 1 R))
        ((ν₁_B : ProbabilityMeasure (BoxCarrier 1 R)) : Measure (BoxCarrier 1 R)) =
        TauCeti.wassersteinEDist 2
          ((μ₀ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))
          ((μ₁ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) := by
      rw [← hν₀_map, ← hν₁_map]
      exact (TauCeti.wassersteinEDist_map_eq e.toHomeomorph.measurableEmbedding e.isometry
        ((ν₀_B : ProbabilityMeasure (BoxCarrier 1 R)) : Measure (BoxCarrier 1 R))
        ((ν₁_B : ProbabilityMeasure (BoxCarrier 1 R)) : Measure (BoxCarrier 1 R))).symm
    rw [hl_eq, hopt_B, hw_eq]
  have hgeod_I : TauCeti.IsGeodesicSegment (fun t ↦ eW (γ_B t)) μ₀ μ₁ := by
    have heW_iso : Isometry eW := eW.isometry
    have h0_eq : eW ν₀_B = μ₀ := by
      dsimp only [eW]
      rw [TauCeti.WassersteinSpace.mapIsometryEquiv_apply em hem_iso]
      apply TauCeti.WassersteinSpace.ext
      rw [TauCeti.WassersteinSpace.coe_map]
      apply ProbabilityMeasure.toMeasure_injective
      simpa [ProbabilityMeasure.toMeasure_map, em] using hν₀_map
    have h1_eq : eW ν₁_B = μ₁ := by
      dsimp only [eW]
      rw [TauCeti.WassersteinSpace.mapIsometryEquiv_apply em hem_iso]
      apply TauCeti.WassersteinSpace.ext
      rw [TauCeti.WassersteinSpace.coe_map]
      apply ProbabilityMeasure.toMeasure_injective
      simpa [ProbabilityMeasure.toMeasure_map, em] using hν₁_map
    refine ⟨?_, ?_, ?_⟩
    · rw [hγ_geod.source, h0_eq]
    · rw [hγ_geod.target, h1_eq]
    · intro s hs t ht
      rw [heW_iso.dist_eq, hγ_geod.dist_eq s hs t ht, ← heW_iso.dist_eq, h0_eq, h1_eq]
  refine ⟨q_B.map (Prod.map e e), hq_opt, fun t ↦ eW (γ_B t), hgeod_I, fun t ht ↦ ?_⟩
  obtain ⟨hγ_ac, _, hS_B⟩ := hγ_props t ht
  have hγ_coe : ((eW (γ_B t) : ProbabilityMeasure (IntervalCarrier R)) :
      Measure (IntervalCarrier R)) =
      ((γ_B t : ProbabilityMeasure (BoxCarrier 1 R)) : Measure (BoxCarrier 1 R)).map e := by
    dsimp only [eW]
    rw [TauCeti.WassersteinSpace.mapIsometryEquiv_apply em hem_iso,
      TauCeti.WassersteinSpace.coe_map,
      ProbabilityMeasure.toMeasure_map]
    rfl
  have hm_I_ac : ((eW (γ_B t) : ProbabilityMeasure (IntervalCarrier R)) :
      Measure (IntervalCarrier R)) ≪ intervalMeasure R := by
    rw [hγ_coe, ← he_map]
    exact Measure.AbsolutelyContinuous.map hγ_ac e.continuous.measurable
  refine ⟨hm_I_ac, BoundedSpace.bounded_univ.subset (Set.subset_univ _), fun N' hN' ↦ ?_⟩
  have hN'_pos : 0 < N' := zero_lt_one.trans_le hN'
  let m_B : Measure (BoxCarrier 1 R) := (ENNReal.ofReal (2 * R))⁻¹ • boxMeasure 1 R
  let m_R : Measure (IntervalCarrier R) := intervalMeasure R
  have : IsFiniteMeasure (boxMeasure 1 R) :=
    ⟨(BoxMMS 1 R).finite_bounded Set.univ BoundedSpace.bounded_univ⟩
  have : IsFiniteMeasure m_B := ⟨by
    dsimp [m_B]; rw [smul_apply, smul_eq_mul]
    have hinv_top : (ENNReal.ofReal (2 * R))⁻¹ ≠ ⊤ :=
      ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    exact ENNReal.mul_lt_top hinv_top.lt_top (measure_lt_top _ _)⟩
  have hrenyi_map (ν : Measure (BoxCarrier 1 R)) [IsProbabilityMeasure ν] (hν : ν ≪ m_B) :
      TauCeti.renyiEntropy N' m_R (ν.map e) = TauCeti.renyiEntropy N' m_B ν := by
    have : IsFiniteMeasure (ν.map e) := inferInstance
    have : (ν.map e).HaveLebesgueDecomposition m_R :=
      Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
    have : ν.HaveLebesgueDecomposition m_B :=
      Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
    have hν_e : ν.map e ≪ m_R := by
      dsimp [m_R]; rw [← he_map]; exact Measure.AbsolutelyContinuous.map hν e.continuous.measurable
    rw [TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'_pos hν_e,
      TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'_pos hν]
    have hrn : ∀ᵐ x ∂m_B, (ν.map e).rnDeriv m_R (e x) = ν.rnDeriv m_B x := by
      have hwith : ν.map e = m_R.withDensity (fun y ↦ ν.rnDeriv m_B (e.symm y)) := by
        refine e.toHomeomorph.toMeasurableEquiv.symm.measurableEmbedding.map_injective ?_
        change (ν.map e).map e.symm =
          (m_R.withDensity (fun y ↦ ν.rnDeriv m_B (e.symm y))).map e.symm
        rw [Measure.map_map e.symm.continuous.measurable e.continuous.measurable,
          show (e.symm : IntervalCarrier R → BoxCarrier 1 R) ∘ e = id from
            funext fun x ↦ e.symm_apply_apply x,
          Measure.map_id]
        have hmap_wd : (m_R.withDensity (fun y ↦ ν.rnDeriv m_B (e.symm y))).map e.symm =
            m_B.withDensity (ν.rnDeriv m_B) := by
          refine Measure.ext fun s hs ↦ ?_
          rw [Measure.map_apply e.symm.continuous.measurable hs,
            withDensity_apply _ (e.symm.continuous.measurable hs),
            withDensity_apply _ hs]
          have h_lint : ∫⁻ a in e.symm ⁻¹' s, ν.rnDeriv m_B (e.symm a) ∂m_R =
              ∫⁻ a in s, ν.rnDeriv m_B a ∂(m_R.map e.symm) :=
            (setLIntegral_map hs (Measure.measurable_rnDeriv _ _)
              e.symm.continuous.measurable).symm
          rw [h_lint]
          dsimp only [m_R, m_B]
          rw [he_inv_map]
        rw [hmap_wd]
        exact (Measure.withDensity_rnDeriv_eq ν m_B hν).symm
      have h_wd : (m_R.withDensity (fun y ↦ ν.rnDeriv m_B (e.symm y))).rnDeriv m_R =ᵐ[m_R]
          fun y ↦ ν.rnDeriv m_B (e.symm y) :=
        Measure.rnDeriv_withDensity m_R
          ((Measure.measurable_rnDeriv _ _).comp e.symm.continuous.measurable)
      rw [← hwith] at h_wd
      have h_pre : ∀ᵐ x ∂(m_R.map e.symm), (ν.map e).rnDeriv m_R (e x) = ν.rnDeriv m_B x := by
        refine (ae_map_iff e.symm.continuous.measurable.aemeasurable ?_).mpr ?_
        · exact measurableSet_eq_fun
            ((Measure.measurable_rnDeriv _ _).comp e.continuous.measurable)
            (Measure.measurable_rnDeriv _ _)
        · filter_upwards [h_wd] with y hy
          simpa using hy
      dsimp only [m_R, m_B] at h_pre ⊢
      rwa [he_inv_map] at h_pre
    have hrn_ν : ∀ᵐ x ∂ν, (ν.map e).rnDeriv m_R (e x) = ν.rnDeriv m_B x := hν hrn
    rw [lintegral_map ((Measure.measurable_rnDeriv _ _).pow_const _) e.continuous.measurable]
    congr 2
    exact lintegral_congr_ae (hrn_ν.mono fun x hx ↦ by simp [hx])
  have hS_I : TauCeti.renyiEntropy N' m_R ((eW (γ_B t) : ProbabilityMeasure (IntervalCarrier R)) :
      Measure (IntervalCarrier R)) ≤
      ((1 - t : ℝ) : EReal) * TauCeti.renyiEntropy N' m_R
        ((μ₀ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) +
      ((t : ℝ) : EReal) * TauCeti.renyiEntropy N' m_R
        ((μ₁ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) := by
    rw [hγ_coe, hrenyi_map _ hγ_ac, ← hν₀_map, ← hν₁_map, hrenyi_map _ hac₀_B,
      hrenyi_map _ hac₁_B]
    have hS_B' := hS_B N' hN'
    have hzero : -((∫⁻ z, (TauCeti.distortionTau 0 N' (1 - t) (dist z.1 z.2) *
            ((ν₀_B : ProbabilityMeasure (BoxCarrier 1 R)) :
              Measure (BoxCarrier 1 R)).rnDeriv m_B z.1 ^ (-N'⁻¹) +
          TauCeti.distortionTau 0 N' t (dist z.1 z.2) *
            ((ν₁_B : ProbabilityMeasure (BoxCarrier 1 R)) :
              Measure (BoxCarrier 1 R)).rnDeriv m_B z.2 ^ (-N'⁻¹)) ∂q_B : ℝ≥0∞) : EReal) =
        ((1 - t : ℝ) : EReal) * TauCeti.renyiEntropy N' m_B
          ((ν₀_B : ProbabilityMeasure (BoxCarrier 1 R)) : Measure (BoxCarrier 1 R)) +
        ((t : ℝ) : EReal) * TauCeti.renyiEntropy N' m_B
          ((ν₁_B : ProbabilityMeasure (BoxCarrier 1 R)) : Measure (BoxCarrier 1 R)) := by
      have : ((ν₀_B : ProbabilityMeasure (BoxCarrier 1 R)) :
          Measure (BoxCarrier 1 R)).HaveLebesgueDecomposition m_B :=
        Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
      have : ((ν₁_B : ProbabilityMeasure (BoxCarrier 1 R)) :
          Measure (BoxCarrier 1 R)).HaveLebesgueDecomposition m_B :=
        Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
      obtain ⟨hc_B, _⟩ := (TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist
        two_ne_zero ENNReal.ofNat_ne_top).1 (by simpa using hq_B)
      have hl := lintegral_distortionTau_zero_eq (m := m_B) hc_B 0 N' t
      simp_rw [TauCeti.distortionTau_zero_left] at hl ⊢
      rw [TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'_pos hac₀_B,
        TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'_pos hac₁_B, hl,
        EReal.neg_coe_ennreal_ofReal_mul_add_ofReal_mul (sub_nonneg.mpr ht.2) ht.1]
    exact hS_B'.trans_eq hzero
  have hzero_I : -((∫⁻ z, (TauCeti.distortionTau 0 N' (1 - t) (dist z.1 z.2) *
          ((μ₀ : ProbabilityMeasure (IntervalCarrier R)) :
            Measure (IntervalCarrier R)).rnDeriv m_R z.1 ^ (-N'⁻¹) +
        TauCeti.distortionTau 0 N' t (dist z.1 z.2) *
          ((μ₁ : ProbabilityMeasure (IntervalCarrier R)) :
            Measure (IntervalCarrier R)).rnDeriv m_R z.2 ^ (-N'⁻¹))
        ∂(q_B.map (Prod.map e e)) : ℝ≥0∞) : EReal) =
      ((1 - t : ℝ) : EReal) * TauCeti.renyiEntropy N' m_R
        ((μ₀ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) +
      ((t : ℝ) : EReal) * TauCeti.renyiEntropy N' m_R
        ((μ₁ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) := by
    have : ((μ₀ : ProbabilityMeasure (IntervalCarrier R)) :
        Measure (IntervalCarrier R)).HaveLebesgueDecomposition m_R :=
      Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
    have : ((μ₁ : ProbabilityMeasure (IntervalCarrier R)) :
        Measure (IntervalCarrier R)).HaveLebesgueDecomposition m_R :=
      Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
    obtain ⟨hc_I, _⟩ := (TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist
      two_ne_zero ENNReal.ofNat_ne_top).1 hq_opt
    have hl := lintegral_distortionTau_zero_eq (m := m_R) hc_I 0 N' t
    simp_rw [TauCeti.distortionTau_zero_left] at hl ⊢
    rw [TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'_pos hac₀,
      TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'_pos hac₁, hl,
      EReal.neg_coe_ennreal_ofReal_mul_add_ofReal_mul (sub_nonneg.mpr ht.2) ht.1]
  exact hS_I.trans_eq hzero_I.symm

/-- The flat interval `IntervalMMS R` (`0 < R`) satisfies `CurvatureDimensionInfinity 0`. -/
-- tier: T2
theorem intervalMMS_curvatureDimensionInfinity_zero {R : ℝ} (hR : 0 < R) :
    (IntervalMMS R).CurvatureDimensionInfinity 0 :=
  curvatureDimensionInfinity_of_curvatureDimension (IntervalMMS R)
    (intervalMMS_support_eq_univ hR) le_rfl (intervalMMS_cd_zero_one hR)

/-- Helper: mixture coupling bound `dist μ₀ ((1 - α) μ₀ + α μ₁) ≤ √α * diam_bound` on any
bounded space. -/
-- tier: T2
private theorem dist_mix_le_sqrt_mul_diam {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X]
    (μ₀ μ₁ : TauCeti.WassersteinSpace 2 X) {D : ℝ} (hD_nn : 0 ≤ D)
    (hD : ∀ x y : X, dist x y ≤ D) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (μ_mix : TauCeti.WassersteinSpace 2 X)
    (hμ_coe : ((μ_mix : ProbabilityMeasure X) : Measure X) =
      ENNReal.ofReal (1 - α) • ((μ₀ : ProbabilityMeasure X) : Measure X) +
      ENNReal.ofReal α • ((μ₁ : ProbabilityMeasure X) : Measure X)) :
    dist μ₀ μ_mix ≤ Real.sqrt α * D := by
  let ν₀ := ((μ₀ : ProbabilityMeasure X) : Measure X)
  let ν₁ := ((μ₁ : ProbabilityMeasure X) : Measure X)
  let q_mix : Measure (X × X) :=
    ENNReal.ofReal (1 - α) • ν₀.map (fun x ↦ (x, x)) + ENNReal.ofReal α • (ν₀.prod ν₁)
  have hq : TauCeti.IsCoupling q_mix ν₀ ((μ_mix : ProbabilityMeasure X) : Measure X) := by
    refine ⟨?_, ?_⟩
    · refine Measure.ext fun s hs ↦ ?_
      have hdiag_meas : Measurable (fun x : X ↦ (x, x)) := measurable_id.prodMk measurable_id
      rw [Measure.fst, Measure.map_apply measurable_fst hs]
      dsimp only [q_mix]
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.map_apply hdiag_meas (measurable_fst hs),
        show (fun x : X ↦ (x, x)) ⁻¹' (Prod.fst ⁻¹' s) = s from rfl,
        show Prod.fst ⁻¹' s = s ×ˢ Set.univ by ext ⟨a, b⟩; simp,
        Measure.prod_prod, measure_univ, mul_one,
        ← add_mul, ← ENNReal.ofReal_add (sub_nonneg.mpr hα.2) hα.1, sub_add_cancel,
        ENNReal.ofReal_one, one_mul]
    · refine Measure.ext fun s hs ↦ ?_
      have hdiag_meas : Measurable (fun x : X ↦ (x, x)) := measurable_id.prodMk measurable_id
      rw [Measure.snd, Measure.map_apply measurable_snd hs, hμ_coe]
      dsimp only [q_mix]
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.map_apply hdiag_meas (measurable_snd hs),
        show (fun x : X ↦ (x, x)) ⁻¹' (Prod.snd ⁻¹' s) = s from rfl,
        show Prod.snd ⁻¹' s = Set.univ ×ˢ s by ext ⟨a, b⟩; simp,
        Measure.prod_prod, measure_univ, one_mul]
  have hW : TauCeti.wassersteinEDist 2 ν₀ ((μ_mix : ProbabilityMeasure X) : Measure X) ≤
      (∫⁻ p, edist p.1 p.2 ^ (2 : ℝ) ∂q_mix) ^ (1 / 2 : ℝ) := by
    have hle := TauCeti.wassersteinEDist_le hq 2
    refine hle.trans_eq ?_
    rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top
      measurable_edist.aemeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
  have hint_le : ∫⁻ p, edist p.1 p.2 ^ (2 : ℝ) ∂q_mix ≤ ENNReal.ofReal (α * D ^ 2) := by
    dsimp [q_mix]
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
    simp only [smul_eq_mul]
    rw [lintegral_map (measurable_edist.pow_const _) (by fun_prop : Measurable fun x : X ↦ (x, x))]
    have hdiag : ∫⁻ x : X, edist x x ^ (2 : ℝ) ∂ν₀ = 0 := by
      simp [edist_self, ENNReal.zero_rpow_of_pos zero_lt_two]
    have hprod : ∫⁻ p : X × X, edist p.1 p.2 ^ (2 : ℝ) ∂(ν₀.prod ν₁) ≤ ENNReal.ofReal (D ^ 2) := by
      calc ∫⁻ p : X × X, edist p.1 p.2 ^ (2 : ℝ) ∂(ν₀.prod ν₁)
          ≤ ∫⁻ _, ENNReal.ofReal (D ^ 2) ∂(ν₀.prod ν₁) := by
            refine lintegral_mono fun p ↦ ?_
            rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg (hD p.1 p.2) 2)
        _ = ENNReal.ofReal (D ^ 2) := by simp
    rw [hdiag, mul_zero, zero_add, ENNReal.ofReal_mul hα.1]
    exact mul_le_mul_of_nonneg_left hprod bot_le
  have hW_ed : TauCeti.wassersteinEDist 2 ν₀ ((μ_mix : ProbabilityMeasure X) : Measure X) ≤
      ENNReal.ofReal (Real.sqrt α * D) := by
    refine hW.trans ((ENNReal.rpow_le_rpow hint_le (by positivity)).trans_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hα.1 (sq_nonneg D)) (by positivity)]
    congr 1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul hα.1, Real.sqrt_sq hD_nn]
  have hed_le : edist μ₀ μ_mix ≤ ENNReal.ofReal (Real.sqrt α * D) := by
    rw [TauCeti.WassersteinSpace.edist_def]
    exact hW_ed
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _) hD_nn)).mp
    (edist_dist μ₀ μ_mix ▸ hed_le)

/-- Convexity of Boltzmann entropy under two-point mixtures `(1 - α) μ₀ + α μ₁` (`α ∈ [0, 1]`)
relative to any finite probability reference `m`. -/
-- tier: T2
private theorem boltzmannEntropy_mix_le {X : Type*} [MeasurableSpace X]
    (m : Measure X) [IsProbabilityMeasure m] {μ₀ μ₁ μ_mix : Measure X}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ_mix]
    (hac₀ : μ₀ ≪ m) (hac₁ : μ₁ ≪ m)
    (hE₀ : TauCeti.boltzmannEntropy m μ₀ ≠ ⊤) (hE₁ : TauCeti.boltzmannEntropy m μ₁ ≠ ⊤)
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (h_mix : μ_mix = ENNReal.ofReal (1 - α) • μ₀ + ENNReal.ofReal α • μ₁) :
    TauCeti.boltzmannEntropy m μ_mix ≤
      ((1 - α : ℝ) : EReal) * TauCeti.boltzmannEntropy m μ₀ +
        ((α : ℝ) : EReal) * TauCeti.boltzmannEntropy m μ₁ := by
  have hac_mix : μ_mix ≪ m := by
    rw [h_mix]
    exact (hac₀.smul_left _).add_left (hac₁.smul_left _)
  let ρ₀ : X → ℝ := fun x ↦ (μ₀.rnDeriv m x).toReal
  let ρ₁ : X → ℝ := fun x ↦ (μ₁.rnDeriv m x).toReal
  let ρ_m : X → ℝ := fun x ↦ (1 - α) * ρ₀ x + α * ρ₁ x
  have hρ₀_nn : ∀ x, 0 ≤ ρ₀ x := fun _ ↦ ENNReal.toReal_nonneg
  have hρ₁_nn : ∀ x, 0 ≤ ρ₁ x := fun _ ↦ ENNReal.toReal_nonneg
  have hρm_eq : ∀ᵐ x ∂m, μ_mix.rnDeriv m x = ENNReal.ofReal (ρ_m x) := by
    let f_e : X → ℝ≥0∞ :=
      fun x ↦ ENNReal.ofReal (1 - α) * μ₀.rnDeriv m x + ENNReal.ofReal α * μ₁.rnDeriv m x
    have hf_ae : (fun x ↦ ENNReal.ofReal (ρ_m x)) =ᵐ[m] f_e := by
      filter_upwards [Measure.rnDeriv_lt_top μ₀ m, Measure.rnDeriv_lt_top μ₁ m] with x h0 h1
      dsimp [f_e, ρ_m, ρ₀, ρ₁]
      rw [ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hα.2) ENNReal.toReal_nonneg)
          (mul_nonneg hα.1 ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul (sub_nonneg.mpr hα.2), ENNReal.ofReal_mul hα.1,
        ENNReal.ofReal_toReal h0.ne, ENNReal.ofReal_toReal h1.ne]
    have hwd_fe : m.withDensity f_e = μ_mix := by
      rw [h_mix]
      refine Measure.ext fun s hs ↦ ?_
      rw [withDensity_apply _ hs, add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul]
      dsimp only [f_e]
      rw [lintegral_add_left ((Measure.measurable_rnDeriv _ _).const_mul _),
        lintegral_const_mul _ (Measure.measurable_rnDeriv _ _),
        lintegral_const_mul _ (Measure.measurable_rnDeriv _ _),
        ← withDensity_apply _ hs, ← withDensity_apply _ hs,
        Measure.withDensity_rnDeriv_eq μ₀ m hac₀,
        Measure.withDensity_rnDeriv_eq μ₁ m hac₁]
    have hwd : m.withDensity (fun x ↦ ENNReal.ofReal (ρ_m x)) = μ_mix :=
      (withDensity_congr_ae hf_ae).trans hwd_fe
    have hm_rm : Measurable (fun x ↦ ENNReal.ofReal (ρ_m x)) := by fun_prop
    exact hwd ▸ Measure.rnDeriv_withDensity m hm_rm
  have hml_lb : ∀ r : ℝ, 0 ≤ r → -Real.exp (-1) ≤ r * Real.log r := fun r hr ↦ by
    have h1 := mul_log_ge_tangent hr (Real.exp_pos (-1))
    rw [Real.log_exp] at h1
    linarith
  have hint_of_ent {ν : Measure X} [IsProbabilityMeasure ν] (hν : ν ≪ m)
      (hE : TauCeti.boltzmannEntropy m ν ≠ ⊤) :
      Integrable (fun x ↦ (ν.rnDeriv m x).toReal * Real.log (ν.rnDeriv m x).toReal) m ∧
        TauCeti.boltzmannEntropy m ν =
          ((∫ x, (ν.rnDeriv m x).toReal * Real.log (ν.rnDeriv m x).toReal ∂m : ℝ) : EReal) := by
    have hint := (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hν).mpr
      ⟨hE, TauCeti.boltzmannEntropy_ne_bot⟩
    exact ⟨hint, TauCeti.boltzmannEntropy_of_integrable hν hint⟩
  obtain ⟨hint₀, hE₀_eq⟩ := hint_of_ent hac₀ hE₀
  obtain ⟨hint₁, hE₁_eq⟩ := hint_of_ent hac₁ hE₁
  let φ_m : X → ℝ := fun x ↦ ρ_m x * Real.log (ρ_m x)
  have hpt : ∀ x : X, φ_m x ≤ (1 - α) * (ρ₀ x * Real.log (ρ₀ x)) +
      α * (ρ₁ x * Real.log (ρ₁ x)) := fun x ↦ by
    rcases (add_nonneg (mul_nonneg (sub_nonneg.mpr hα.2) (hρ₀_nn x))
        (mul_nonneg hα.1 (hρ₁_nn x))).eq_or_lt with hc0 | hc_pos
    · have h1 : (1 - α) * ρ₀ x = 0 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hα.2) (hρ₀_nn x), mul_nonneg hα.1 (hρ₁_nn x)]
      have h2 : α * ρ₁ x = 0 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hα.2) (hρ₀_nn x), mul_nonneg hα.1 (hρ₁_nn x)]
      have hc_eq : ρ_m x = 0 := by dsimp [ρ_m]; linarith
      dsimp [φ_m]; rw [hc_eq, zero_mul]
      have ha0 : (1 - α) * (ρ₀ x * Real.log (ρ₀ x)) = 0 := by
        rcases mul_eq_zero.mp h1 with h | h
        · rw [h, zero_mul]
        · rw [h, zero_mul, mul_zero]
      have hb0 : α * (ρ₁ x * Real.log (ρ₁ x)) = 0 := by
        rcases mul_eq_zero.mp h2 with h | h
        · rw [h, zero_mul]
        · rw [h, zero_mul, mul_zero]
      linarith
    · have ht₀ := mul_log_ge_tangent (hρ₀_nn x) hc_pos
      have ht₁ := mul_log_ge_tangent (hρ₁_nn x) hc_pos
      have hm₀ := mul_le_mul_of_nonneg_left ht₀ (sub_nonneg.mpr hα.2)
      have hm₁ := mul_le_mul_of_nonneg_left ht₁ hα.1
      dsimp [φ_m, ρ_m] at hc_pos ⊢
      nlinarith
  have hφm_int : Integrable φ_m m := by
    let rhs : X → ℝ := fun x ↦ (1 - α) * (ρ₀ x * Real.log (ρ₀ x)) +
      α * (ρ₁ x * Real.log (ρ₁ x))
    have hrhs_int : Integrable rhs m := (hint₀.const_mul _).add (hint₁.const_mul _)
    have hdom_int : Integrable (fun x ↦ Real.exp (-1) + |rhs x|) m :=
      (integrable_const (Real.exp (-1))).add hrhs_int.norm
    refine hdom_int.mono (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    have hnn_m : 0 ≤ ρ_m x := add_nonneg (mul_nonneg (sub_nonneg.mpr hα.2) (hρ₀_nn x))
      (mul_nonneg hα.1 (hρ₁_nn x))
    have hlb : -Real.exp (-1) ≤ φ_m x := hml_lb (ρ_m x) hnn_m
    have hub : φ_m x ≤ rhs x := hpt x
    have hnn_rhs : 0 ≤ Real.exp (-1) + |rhs x| := by positivity
    rw [Real.norm_eq_abs, abs_le, Real.norm_eq_abs, abs_of_nonneg hnn_rhs]
    exact ⟨by linarith [abs_nonneg (rhs x)], by linarith [le_abs_self (rhs x), Real.exp_pos (-1)]⟩
  have hEm_nt : TauCeti.boltzmannEntropy m μ_mix ≠ ⊤ := by
    intro htop
    rw [TauCeti.boltzmannEntropy_eq_top_iff] at htop
    have h_pos_top : ∫⁻ x, ENNReal.ofReal
        ((μ_mix.rnDeriv m x).toReal * Real.log (μ_mix.rnDeriv m x).toReal) ∂m = ∞ :=
      htop hac_mix
    have hpos_eq : ∫⁻ x, ENNReal.ofReal
        ((μ_mix.rnDeriv m x).toReal * Real.log (μ_mix.rnDeriv m x).toReal) ∂m =
        ∫⁻ x, ENNReal.ofReal (φ_m x) ∂m := by
      refine lintegral_congr_ae (hρm_eq.mono fun x hx ↦ ?_)
      have hnn : 0 ≤ ρ_m x := add_nonneg (mul_nonneg (sub_nonneg.mpr hα.2) (hρ₀_nn x))
        (mul_nonneg hα.1 (hρ₁_nn x))
      simp [hx, ENNReal.toReal_ofReal hnn, φ_m]
    have hpos_fin : ∫⁻ x, ENNReal.ofReal (φ_m x) ∂m ≠ ∞ := by
      have hcongr : ∫⁻ x, ENNReal.ofReal (max (φ_m x) 0) ∂m =
          ∫⁻ x, ENNReal.ofReal (φ_m x) ∂m := by
        refine lintegral_congr fun x ↦ ?_
        rcases le_total 0 (φ_m x) with hx | hx
        · rw [max_eq_left hx]
        · rw [max_eq_right hx, ENNReal.ofReal_of_nonpos hx, ENNReal.ofReal_zero]
      rw [← hcongr, ← ofReal_integral_eq_lintegral_ofReal hφm_int.pos_part
        (ae_of_all _ fun _ ↦ le_max_right _ _)]
      exact ENNReal.ofReal_ne_top
    exact hpos_fin (hpos_eq.symm.trans h_pos_top)
  obtain ⟨_, hEm_eq⟩ := hint_of_ent hac_mix hEm_nt
  have hInt_m_eq : ∫ x, (μ_mix.rnDeriv m x).toReal * Real.log (μ_mix.rnDeriv m x).toReal ∂m =
      ∫ x, φ_m x ∂m := by
    refine integral_congr_ae (hρm_eq.mono fun x hx ↦ ?_)
    have hnn : 0 ≤ ρ_m x := add_nonneg (mul_nonneg (sub_nonneg.mpr hα.2) (hρ₀_nn x))
      (mul_nonneg hα.1 (hρ₁_nn x))
    simp [hx, ENNReal.toReal_ofReal hnn, φ_m]
  rw [hEm_eq, hE₀_eq, hE₁_eq, hInt_m_eq]
  have hmono_int : ∫ x, φ_m x ∂m ≤
      (1 - α) * ∫ x, ρ₀ x * Real.log (ρ₀ x) ∂m + α * ∫ x, ρ₁ x * Real.log (ρ₁ x) ∂m := by
    calc ∫ x, φ_m x ∂m
        ≤ ∫ x, ((1 - α) * (ρ₀ x * Real.log (ρ₀ x)) + α * (ρ₁ x * Real.log (ρ₁ x))) ∂m :=
          integral_mono hφm_int ((hint₀.const_mul _).add (hint₁.const_mul _)) hpt
      _ = (1 - α) * ∫ x, ρ₀ x * Real.log (ρ₀ x) ∂m + α * ∫ x, ρ₁ x * Real.log (ρ₁ x) ∂m := by
          dsimp only [ρ₀, ρ₁]
          rw [← integral_const_mul, ← integral_const_mul,
            ← integral_add (hint₀.const_mul _) (hint₁.const_mul _)]
  norm_cast

/-- Concavity of Rényi entropy `S_{N'}(· | m)` (`1 < N'`) under two-point mixtures
`(1 - α) μ₀ + α μ₁` (`α ∈ [0, 1]`). -/
-- tier: T2
private theorem renyiEntropy_mix_le {X : Type*} [MeasurableSpace X]
    (m : Measure X) [IsProbabilityMeasure m] {μ₀ μ₁ μ_mix : Measure X}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ_mix]
    (hac₀ : μ₀ ≪ m) (hac₁ : μ₁ ≪ m) {N' : ℝ} (hN' : 1 < N')
    {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (h_mix : μ_mix = ENNReal.ofReal (1 - α) • μ₀ + ENNReal.ofReal α • μ₁) :
    TauCeti.renyiEntropy N' m μ_mix ≤
      ((1 - α : ℝ) : EReal) * TauCeti.renyiEntropy N' m μ₀ +
        ((α : ℝ) : EReal) * TauCeti.renyiEntropy N' m μ₁ := by
  have hN'_pos : 0 < N' := zero_lt_one.trans hN'
  have hp_pos : 0 < 1 - N'⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hN')
  have hp_le1 : 1 - N'⁻¹ ≤ 1 := sub_le_self 1 (by positivity)
  have hac_mix : μ_mix ≪ m := by
    rw [h_mix]; exact (hac₀.smul_left _).add_left (hac₁.smul_left _)
  have : μ₀.HaveLebesgueDecomposition m := Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  have : μ₁.HaveLebesgueDecomposition m := Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  have : μ_mix.HaveLebesgueDecomposition m := Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  let ρ₀ : X → ℝ := fun x ↦ (μ₀.rnDeriv m x).toReal
  let ρ₁ : X → ℝ := fun x ↦ (μ₁.rnDeriv m x).toReal
  let ρ_m : X → ℝ := fun x ↦ (1 - α) * ρ₀ x + α * ρ₁ x
  have hρm_eq : ∀ᵐ x ∂m, μ_mix.rnDeriv m x = ENNReal.ofReal (ρ_m x) := by
    let f_e : X → ℝ≥0∞ :=
      fun x ↦ ENNReal.ofReal (1 - α) * μ₀.rnDeriv m x + ENNReal.ofReal α * μ₁.rnDeriv m x
    have hf_ae : (fun x ↦ ENNReal.ofReal (ρ_m x)) =ᵐ[m] f_e := by
      filter_upwards [Measure.rnDeriv_lt_top μ₀ m, Measure.rnDeriv_lt_top μ₁ m] with x h0 h1
      dsimp [f_e, ρ_m, ρ₀, ρ₁]
      rw [ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hα.2) ENNReal.toReal_nonneg)
          (mul_nonneg hα.1 ENNReal.toReal_nonneg),
        ENNReal.ofReal_mul (sub_nonneg.mpr hα.2), ENNReal.ofReal_mul hα.1,
        ENNReal.ofReal_toReal h0.ne, ENNReal.ofReal_toReal h1.ne]
    have hwd_fe : m.withDensity f_e = μ_mix := by
      rw [h_mix]
      refine Measure.ext fun s hs ↦ ?_
      rw [withDensity_apply _ hs, add_apply, smul_apply, smul_apply,
        smul_eq_mul, smul_eq_mul]
      dsimp only [f_e]
      rw [lintegral_add_left ((Measure.measurable_rnDeriv _ _).const_mul _),
        lintegral_const_mul _ (Measure.measurable_rnDeriv _ _),
        lintegral_const_mul _ (Measure.measurable_rnDeriv _ _),
        ← withDensity_apply _ hs, ← withDensity_apply _ hs,
        Measure.withDensity_rnDeriv_eq μ₀ m hac₀,
        Measure.withDensity_rnDeriv_eq μ₁ m hac₁]
    exact ((withDensity_congr_ae hf_ae).trans hwd_fe) ▸ Measure.rnDeriv_withDensity m (by fun_prop)
  have hS_eq {ν : Measure X} [IsProbabilityMeasure ν] (hν : ν ≪ m) :
      TauCeti.renyiEntropy N' m ν = -((∫⁻ x, ν.rnDeriv m x ^ (1 - N'⁻¹) ∂m : ℝ≥0∞) : EReal) := by
    rw [TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'_pos hν]
    congr 2
    have hwd : ν = m.withDensity (ν.rnDeriv m) := (Measure.withDensity_rnDeriv_eq ν m hν).symm
    have h_int : ∫⁻ x, ν.rnDeriv m x ^ (-N'⁻¹) ∂ν =
        ∫⁻ x, ν.rnDeriv m x * ν.rnDeriv m x ^ (-N'⁻¹) ∂m := by
      calc ∫⁻ x, ν.rnDeriv m x ^ (-N'⁻¹) ∂ν
          = ∫⁻ x, ν.rnDeriv m x ^ (-N'⁻¹) ∂(m.withDensity (ν.rnDeriv m)) := by rw [← hwd]
        _ = ∫⁻ x, ν.rnDeriv m x * ν.rnDeriv m x ^ (-N'⁻¹) ∂m :=
            lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv _ _)
              ((Measure.measurable_rnDeriv _ _).pow_const _)
    rw [h_int]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top ν m] with x hx
    rcases eq_or_ne (ν.rnDeriv m x) 0 with h0 | hne
    · simp [h0, ENNReal.zero_rpow_of_pos hp_pos]
    · have hpow1 : ν.rnDeriv m x ^ (1 : ℝ) * ν.rnDeriv m x ^ (-N'⁻¹) =
          ν.rnDeriv m x ^ (1 - N'⁻¹) := by
        rw [← ENNReal.rpow_add _ _ hne hx.ne, sub_eq_add_neg]
      simpa [ENNReal.rpow_one] using hpow1
  have hconc_rpow : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      (1 - α) * a ^ (1 - N'⁻¹) + α * b ^ (1 - N'⁻¹) ≤
        ((1 - α) * a + α * b) ^ (1 - N'⁻¹) := by
    intro a b ha hb
    set p : ℝ := 1 - N'⁻¹
    rcases (add_nonneg (mul_nonneg (sub_nonneg.mpr hα.2) ha) (mul_nonneg hα.1 hb)).eq_or_lt
      with hc0 | hc_pos
    · have h1 : (1 - α) * a = 0 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hα.2) ha, mul_nonneg hα.1 hb]
      have h2 : α * b = 0 := by nlinarith [mul_nonneg (sub_nonneg.mpr hα.2) ha, mul_nonneg hα.1 hb]
      have ha0 : (1 - α) * a ^ p = 0 := by
        rcases mul_eq_zero.mp h1 with h | h <;> simp [h, Real.zero_rpow hp_pos.ne']
      have hb0 : α * b ^ p = 0 := by
        rcases mul_eq_zero.mp h2 with h | h <;> simp [h, Real.zero_rpow hp_pos.ne']
      have hc_eq : (1 - α) * a + α * b = 0 := by linarith
      rw [ha0, hb0, hc_eq, zero_add, Real.zero_rpow hp_pos.ne']
    · set c : ℝ := (1 - α) * a + α * b
      have htang (y : ℝ) (hy : 0 ≤ y) : y ^ p ≤ p * c ^ (p - 1) * y + (1 - p) * c ^ p := by
        have hgm := Real.geom_mean_le_arith_mean2_weighted hp_pos.le (sub_nonneg.mpr hp_le1)
          (div_nonneg hy hc_pos.le) zero_le_one (add_sub_cancel p 1)
        simp only [Real.one_rpow, mul_one, Real.div_rpow hy hc_pos.le] at hgm
        have hcp : 0 < c ^ p := Real.rpow_pos_of_pos hc_pos p
        have hmul := mul_le_mul_of_nonneg_right hgm hcp.le
        rw [div_mul_cancel₀ _ hcp.ne'] at hmul
        refine hmul.trans_eq ?_
        have hcp1 : c ^ (p - 1) = c ^ p / c := Real.rpow_sub_one hc_pos.ne' p
        rw [hcp1]; ring
      have h1 := mul_le_mul_of_nonneg_left (htang a ha) (sub_nonneg.mpr hα.2)
      have h2 := mul_le_mul_of_nonneg_left (htang b hb) hα.1
      have hsum : (1 - α) * (p * c ^ (p - 1) * a + (1 - p) * c ^ p) +
          α * (p * c ^ (p - 1) * b + (1 - p) * c ^ p) = c ^ p := by
        have hcdef : (1 - α) * a + α * b = c := rfl
        calc (1 - α) * (p * c ^ (p - 1) * a + (1 - p) * c ^ p) +
              α * (p * c ^ (p - 1) * b + (1 - p) * c ^ p)
            = p * c ^ (p - 1) * ((1 - α) * a + α * b) + (1 - p) * c ^ p := by ring
          _ = p * c ^ (p - 1) * c + (1 - p) * c ^ p := by rw [hcdef]
          _ = p * c ^ p + (1 - p) * c ^ p := by
                rw [mul_assoc, ← Real.rpow_add_one hc_pos.ne', sub_add_cancel]
          _ = c ^ p := by ring
      linarith
  rw [hS_eq hac_mix, hS_eq hac₀, hS_eq hac₁]
  have hle_lint : ENNReal.ofReal (1 - α) * ∫⁻ x, μ₀.rnDeriv m x ^ (1 - N'⁻¹) ∂m +
      ENNReal.ofReal α * ∫⁻ x, μ₁.rnDeriv m x ^ (1 - N'⁻¹) ∂m ≤
      ∫⁻ x, μ_mix.rnDeriv m x ^ (1 - N'⁻¹) ∂m := by
    rw [← lintegral_const_mul _ ((Measure.measurable_rnDeriv _ _).pow_const _),
      ← lintegral_const_mul _ ((Measure.measurable_rnDeriv _ _).pow_const _),
      ← lintegral_add_left ((Measure.measurable_rnDeriv _ _).pow_const _ |>.const_mul _)]
    refine lintegral_mono_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top μ₀ m, Measure.rnDeriv_lt_top μ₁ m, hρm_eq] with
      x h0 h1 hm
    rw [hm, ← ENNReal.ofReal_toReal h0.ne, ← ENNReal.ofReal_toReal h1.ne,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_pos.le,
      ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_pos.le,
      ENNReal.ofReal_rpow_of_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr hα.2)
        ENNReal.toReal_nonneg) (mul_nonneg hα.1 ENNReal.toReal_nonneg)) hp_pos.le,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hα.2), ← ENNReal.ofReal_mul hα.1,
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hα.2) (Real.rpow_nonneg ENNReal.toReal_nonneg
        _))
        (mul_nonneg hα.1 (Real.rpow_nonneg ENNReal.toReal_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (hconc_rpow _ _ ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hle_er := EReal.coe_ennreal_le_coe_ennreal_iff.mpr hle_lint
  rw [← EReal.neg_le_neg_iff] at hle_er
  refine hle_er.trans_eq ?_
  rw [← EReal.neg_coe_ennreal_ofReal_mul_add_ofReal_mul (sub_nonneg.mpr hα.2) hα.1]

/-- **Flat-interval `h-Curv` lower bound (`rem_local_to_global_nogo`, L1164–1168)**:
for `h > 0` and `R ≥ h / 2`, `RoughCurv (IntervalMMS R) h (π * h^2 / (16 * R^4))`. -/
-- tier: T2
theorem intervalMMS_roughCurv_pos {h R : ℝ} (hh : 0 < h) (hR : h / 2 ≤ R) :
    RoughCurv (IntervalMMS R) h (Real.pi * h ^ 2 / (16 * R ^ 4)) := by
  have hR_pos : 0 < R := by linarith
  have : IsProbabilityMeasure (IntervalMMS R).reference := by
    rw [IntervalMMS, TauCeti.MetricMeasureSpace.reference_ofFinite]
    exact intervalMeasure_isProbability hR_pos
  have hCDinf := intervalMMS_curvatureDimensionInfinity_zero hR_pos
  set α : ℝ := h ^ 2 / (4 * R ^ 2)
  set K : ℝ := Real.pi * h ^ 2 / (16 * R ^ 4)
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 := by
    dsimp [α]
    rw [div_le_one (by positivity)]
    nlinarith
  have hK_pos : 0 < K := by positivity
  intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁ hE₀_nt hE₁_nt t ht
  obtain ⟨γ, hγ_geod, hγ_conv⟩ := hCDinf.exists_isGeodesicSegment_convexAlong hE₀_nt hE₁_nt
  let m := (IntervalMMS R).reference
  let ν_geo := ((γ t : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))
  let η_m : Measure (IntervalCarrier R) := ENNReal.ofReal (1 - α) • ν_geo + ENNReal.ofReal α • m
  have hprob_η : IsProbabilityMeasure η_m := by
    refine ⟨?_⟩
    simp only [η_m, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hα_le) hα_pos.le, sub_add_cancel, ENNReal.ofReal_one]
  let η_prob : ProbabilityMeasure (IntervalCarrier R) := ⟨η_m, hprob_η⟩
  let η : TauCeti.WassersteinSpace 2 (IntervalCarrier R) :=
    TauCeti.WassersteinSpace.mk η_prob
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded ⟨0, ⟨by linarith, by linarith⟩⟩
        BoundedSpace.bounded_univ (.of_forall mem_univ))
  have hη_coe : ((η : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) =
    η_m :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk η_prob _)
  have hγ_ent := (TauCeti.convexAlong_def.mp hγ_conv) t ht
  rw [hγ_geod.source, hγ_geod.target, zero_div, zero_mul, zero_mul, zero_mul,
    EReal.coe_zero, sub_zero] at hγ_ent
  have hγ_ent_nt : TauCeti.boltzmannEntropy m ν_geo ≠ ⊤ := by
    have hbot₀ := TauCeti.boltzmannEntropy_ne_bot (m := m)
      (μ := ((μ₀ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)))
    have hbot₁ := TauCeti.boltzmannEntropy_ne_bot (m := m)
      (μ := ((μ₁ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)))
    rw [← EReal.coe_toReal hE₀_nt hbot₀, ← EReal.coe_toReal hE₁_nt hbot₁] at hγ_ent
    intro htop
    rw [htop] at hγ_ent
    have hlt : (((1 - t) * (TauCeti.boltzmannEntropy m
          ((μ₀ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))).toReal +
        t * (TauCeti.boltzmannEntropy m
          ((μ₁ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))).toReal :
        ℝ) : EReal) < ⊤ := EReal.coe_lt_top _
    have hle' : (⊤ : EReal) ≤ _ := hγ_ent.trans_eq (by push_cast; rfl)
    exact (not_le_of_gt hlt) hle'
  have hγ_ac : ν_geo ≪ m := by
    by_contra h
    exact hγ_ent_nt (TauCeti.boltzmannEntropy_of_not_absolutelyContinuous h)
  let m_prob : ProbabilityMeasure (IntervalCarrier R) := ⟨m, inferInstance⟩
  let μ_ref : TauCeti.WassersteinSpace 2 (IntervalCarrier R) :=
    TauCeti.WassersteinSpace.mk m_prob
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded ⟨0, ⟨by linarith, by linarith⟩⟩
        BoundedSpace.bounded_univ (.of_forall mem_univ))
  have hD_pt : ∀ x y : IntervalCarrier R, dist x y ≤ 2 * R := fun x y ↦ by
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    exact ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩
  have hdist_mix : dist (γ t) η ≤ h := by
    have hη_coe' : ((η : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) =
        ENNReal.ofReal (1 - α) •
          ((γ t : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) +
        ENNReal.ofReal α •
          ((μ_ref : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) :=
      hη_coe.trans (by
        have hμ_ref_coe : ((μ_ref : ProbabilityMeasure (IntervalCarrier R)) :
            Measure (IntervalCarrier R)) = m :=
          congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk m_prob _)
        rw [hμ_ref_coe])
    have h1 :=
      dist_mix_le_sqrt_mul_diam (γ t) μ_ref (by linarith) hD_pt ⟨hα_pos.le, hα_le⟩ η hη_coe'
    have hsqrt_eq : Real.sqrt α * (2 * R) = h := by
      dsimp [α]
      rw [Real.sqrt_div (sq_nonneg h), Real.sqrt_sq hh.le,
        show (4 : ℝ) * R ^ 2 = (2 * R) ^ 2 by ring, Real.sqrt_sq (by linarith)]
      field_simp
    rwa [hsqrt_eq] at h1
  have hrough : IsRoughIntermediate h μ₀ μ₁ t η := by
    have hd0 := hγ_geod.dist_eq 0 ⟨le_rfl, zero_le_one⟩ t ht
    have hd1 := hγ_geod.dist_eq t ht 1 ⟨zero_le_one, le_rfl⟩
    rw [hγ_geod.source] at hd0
    rw [hγ_geod.target] at hd1
    have h0_eq : dist μ₀ (γ t) = t * dist μ₀ μ₁ := by
      simpa [TauCeti.WassersteinSpace.dist_def, zero_sub, abs_neg, abs_of_nonneg ht.1] using hd0
    have h1_eq : dist (γ t) μ₁ = (1 - t) * dist μ₀ μ₁ := by
      simpa [TauCeti.WassersteinSpace.dist_def, abs_of_nonpos (sub_nonpos.mpr ht.2)] using hd1
    exact ⟨(dist_triangle μ₀ (γ t) η).trans (by linarith),
      (dist_triangle η (γ t) μ₁).trans (by rw [dist_comm η (γ t)]; linarith)⟩
  have hac_η : ((η : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) ≪ m :=
    by
    rw [hη_coe]; exact (hγ_ac.smul_left _).add_left (Measure.AbsolutelyContinuous.rfl.smul_left _)
  refine ⟨η, hac_η, BoundedSpace.bounded_univ.subset (Set.subset_univ _), hrough, ?_⟩
  have hEm_zero : TauCeti.boltzmannEntropy m m = 0 := by
    have h1 := boltzmannEntropy_cond m MeasurableSet.univ (by simp)
    simpa only [ProbabilityTheory.cond_univ, measure_univ, ENNReal.toReal_one, Real.log_one,
      neg_zero, EReal.coe_zero] using h1
  have hEnt_mix := boltzmannEntropy_mix_le m hγ_ac Measure.AbsolutelyContinuous.rfl hγ_ent_nt
    (by rw [hEm_zero]; exact EReal.zero_ne_top) ⟨hα_pos.le, hα_le⟩ hη_coe
  rw [hEm_zero, mul_zero, add_zero] at hEnt_mix
  have hE₀_nn : 0 ≤ (TauCeti.boltzmannEntropy m
      ((μ₀ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))).toReal := by
    have h0 := neg_log_le_boltzmannEntropy_of_compl_zero hac₀ MeasurableSet.univ (by simp) (by simp)
    simp only [measure_univ, ENNReal.toReal_one, Real.log_one, neg_zero, EReal.coe_zero] at h0
    have hbot := TauCeti.boltzmannEntropy_ne_bot (m := m)
      (μ := ((μ₀ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)))
    rwa [← EReal.coe_toReal hE₀_nt hbot, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h0
  have hE₁_nn : 0 ≤ (TauCeti.boltzmannEntropy m
      ((μ₁ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))).toReal := by
    have h0 := neg_log_le_boltzmannEntropy_of_compl_zero hac₁ MeasurableSet.univ (by simp) (by simp)
    simp only [measure_univ, ENNReal.toReal_one, Real.log_one, neg_zero, EReal.coe_zero] at h0
    have hbot := TauCeti.boltzmannEntropy_ne_bot (m := m)
      (μ := ((μ₁ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)))
    rwa [← EReal.coe_toReal hE₁_nt hbot, ← EReal.coe_zero, EReal.coe_le_coe_iff] at h0
  have hTal₀ := intervalMMS_quantile_talagrand hR_pos μ₀ hac₀ hE₀_nt
  have hTal₁ := intervalMMS_quantile_talagrand hR_pos μ₁ hac₁ hE₁_nt
  have hW_sq (ν : TauCeti.WassersteinSpace 2 (IntervalCarrier R))
      (hEnn : 0 ≤ (TauCeti.boltzmannEntropy m
        ((ν : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))).toReal)
      (hT : TauCeti.wassersteinEDist 2
          ((ν : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) m ^ (2 : ℝ) ≤
        ENNReal.ofReal ((4 / Real.pi) * R ^ 2 * (TauCeti.boltzmannEntropy m
          ((ν : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))).toReal)) :
      dist ν μ_ref ^ 2 ≤ (4 / Real.pi) * R ^ 2 * (TauCeti.boltzmannEntropy m
        ((ν : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))).toReal := by
    have hfin : TauCeti.wassersteinEDist 2
        ((ν : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))
        ((μ_ref : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) ≠ ⊤ :=
      TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist ν μ_ref
    rw [TauCeti.WassersteinSpace.dist_def]
    have hμ_ref_coe : ((μ_ref : ProbabilityMeasure (IntervalCarrier R)) :
        Measure (IntervalCarrier R)) = m :=
      congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk m_prob _)
    have h1 : ENNReal.ofReal (TauCeti.wassersteinEDist 2
          ((ν : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))
          ((μ_ref : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))).toReal ^
          (2 : ℝ) ≤
        ENNReal.ofReal ((4 / Real.pi) * R ^ 2 * (TauCeti.boltzmannEntropy m
          ((ν : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))).toReal) :=
            by
      rw [ENNReal.ofReal_toReal hfin, hμ_ref_coe]
      exact hT
    rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg zero_le_two, Real.rpow_two] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hEnn)).mp h1
  have hW0_sq := hW_sq μ₀ hE₀_nn hTal₀
  have hW1_sq := hW_sq μ₁ hE₁_nn hTal₁
  have hW_plus_le : perturbedWassersteinSigned K h
      ((μ₀ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))
      ((μ₁ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) ≤ dist μ₀ μ₁ :=
        by
    rw [perturbedWassersteinSigned, ite_eq_left hK_pos.le]
    exact perturbedWassersteinPlus_le hh.le μ₀ μ₁
  have hW_plus_nn : 0 ≤ perturbedWassersteinSigned K h
      ((μ₀ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))
      ((μ₁ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) := by
    rw [perturbedWassersteinSigned, ite_eq_left hK_pos.le]
    exact ENNReal.toReal_nonneg
  have hdist_sq : dist μ₀ μ₁ ^ 2 ≤
      (8 / Real.pi) * R ^ 2 * ((TauCeti.boltzmannEntropy m
          ((μ₀ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))).toReal +
        (TauCeti.boltzmannEntropy m
          ((μ₁ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))).toReal) :=
            by
    have htri : dist μ₀ μ₁ ≤ dist μ₀ μ_ref + dist μ₁ μ_ref := by
      simpa [dist_comm μ₁ μ_ref] using dist_triangle μ₀ μ_ref μ₁
    have hsq1 : dist μ₀ μ₁ ^ 2 ≤ (dist μ₀ μ_ref + dist μ₁ μ_ref) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg htri 2
    have hsq2 : (dist μ₀ μ_ref + dist μ₁ μ_ref) ^ 2 ≤ 2 * (dist μ₀ μ_ref ^ 2 + dist μ₁ μ_ref ^ 2) :=
      by
      nlinarith [sq_nonneg (dist μ₀ μ_ref - dist μ₁ μ_ref)]
    have h_pi : 2 * ((4 / Real.pi) * R ^ 2 * (TauCeti.boltzmannEntropy m
          ((μ₀ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))).toReal +
        (4 / Real.pi) * R ^ 2 * (TauCeti.boltzmannEntropy m
          ((μ₁ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))).toReal) =
        (8 / Real.pi) * R ^ 2 * ((TauCeti.boltzmannEntropy m
          ((μ₀ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))).toReal +
        (TauCeti.boltzmannEntropy m
          ((μ₁ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))).toReal) :=
            by
      ring
    linarith [hsq1, hsq2, hW0_sq, hW1_sq, h_pi]
  have hE_comb_nn : 0 ≤ (1 - t) * (TauCeti.boltzmannEntropy m
        ((μ₀ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))).toReal +
      t * (TauCeti.boltzmannEntropy m
        ((μ₁ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))).toReal :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hE₀_nn) (mul_nonneg ht.1 hE₁_nn)
  have hcomb_ge_t : t * (1 - t) * ((TauCeti.boltzmannEntropy m
        ((μ₀ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))).toReal +
      (TauCeti.boltzmannEntropy m
        ((μ₁ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))).toReal) ≤
      (1 - t) * (TauCeti.boltzmannEntropy m
        ((μ₀ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))).toReal +
      t * (TauCeti.boltzmannEntropy m
        ((μ₁ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))).toReal := by
    have ht1' : t * (1 - t) ≤ 1 - t := by nlinarith [ht.1, ht.2]
    have ht2' : t * (1 - t) ≤ t := by nlinarith [ht.1, ht.2]
    calc t * (1 - t) * ((TauCeti.boltzmannEntropy m _).toReal +
      (TauCeti.boltzmannEntropy m _).toReal)
        = t * (1 - t) * (TauCeti.boltzmannEntropy m _).toReal +
          t * (1 - t) * (TauCeti.boltzmannEntropy m _).toReal := by ring
      _ ≤ (1 - t) * (TauCeti.boltzmannEntropy m _).toReal +
          t * (TauCeti.boltzmannEntropy m _).toReal :=
          add_le_add (mul_le_mul_of_nonneg_right ht1' hE₀_nn)
            (mul_le_mul_of_nonneg_right ht2' hE₁_nn)
  have hdeficit : K / 2 * t * (1 - t) *
      (perturbedWassersteinSigned K h
        ((μ₀ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))
        ((μ₁ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))) ^ 2 ≤
      α * ((1 - t) * (TauCeti.boltzmannEntropy m
          ((μ₀ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))).toReal +
        t * (TauCeti.boltzmannEntropy m
          ((μ₁ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))).toReal) :=
            by
    have hwp_sq : (perturbedWassersteinSigned K h
        ((μ₀ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))
        ((μ₁ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))) ^ 2 ≤
        dist μ₀ μ₁ ^ 2 := pow_le_pow_left₀ hW_plus_nn hW_plus_le 2
    have hcoeff : K / 2 * ((8 / Real.pi) * R ^ 2) = α := by
      dsimp [K, α]; field_simp; ring
    have htt_nn : 0 ≤ K / 2 * (t * (1 - t)) :=
      mul_nonneg (by positivity) (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
    calc K / 2 * t * (1 - t) * (perturbedWassersteinSigned K h _ _) ^ 2
        = K / 2 * (t * (1 - t)) * (perturbedWassersteinSigned K h _ _) ^ 2 := by ring
      _ ≤ K / 2 * (t * (1 - t)) * dist μ₀ μ₁ ^ 2 :=
          mul_le_mul_of_nonneg_left hwp_sq htt_nn
      _ ≤ K / 2 * (t * (1 - t)) * ((8 / Real.pi) * R ^ 2 * ((TauCeti.boltzmannEntropy m _).toReal +
            (TauCeti.boltzmannEntropy m _).toReal)) :=
          mul_le_mul_of_nonneg_left hdist_sq htt_nn
      _ = α * (t * (1 - t) * ((TauCeti.boltzmannEntropy m _).toReal +
            (TauCeti.boltzmannEntropy m _).toReal)) := by
          rw [← hcoeff]; ring
      _ ≤ α * ((1 - t) * (TauCeti.boltzmannEntropy m _).toReal +
            t * (TauCeti.boltzmannEntropy m _).toReal) :=
          mul_le_mul_of_nonneg_left hcomb_ge_t hα_pos.le
  have hbot₀ := TauCeti.boltzmannEntropy_ne_bot (m := m)
    (μ := ((μ₀ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)))
  have hbot₁ := TauCeti.boltzmannEntropy_ne_bot (m := m)
    (μ := ((μ₁ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)))
  have hbot_g := TauCeti.boltzmannEntropy_ne_bot (m := m) (μ := ν_geo)
  have hEnt_mix' : TauCeti.boltzmannEntropy m
        ((η : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) ≤
      ((1 - α : ℝ) : EReal) * (((1 - t : ℝ) : EReal) * TauCeti.boltzmannEntropy m
          ((μ₀ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) +
        ((t : ℝ) : EReal) * TauCeti.boltzmannEntropy m
          ((μ₁ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))) := by
    have hγ_ent' : TauCeti.boltzmannEntropy m ν_geo ≤
        ((1 - t : ℝ) : EReal) * TauCeti.boltzmannEntropy m
            ((μ₀ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) +
          ((t : ℝ) : EReal) * TauCeti.boltzmannEntropy m
            ((μ₁ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) := hγ_ent
    exact hEnt_mix.trans
      (mul_le_mul_of_nonneg_left hγ_ent' (EReal.coe_nonneg.mpr (sub_nonneg.mpr hα_le)))
  refine hEnt_mix'.trans ?_
  rw [← EReal.coe_toReal hE₀_nt hbot₀, ← EReal.coe_toReal hE₁_nt hbot₁]
  norm_cast
  linarith

/-- Helper: distortion excess bound for `K > 0`, `1 < N'`, `s ∈ [0, 1]`, and
`K θ^2 / (N' - 1) ≤ (π / 2)^2`:
`distortionTau K N' s θ ≤ ENNReal.ofReal (s + 1 / (2 * N') * s * (1 - s) * K * θ ^ 2)`. -/
-- tier: T2
private theorem distortionTau_sub_le_half_div_N {K N' s θ : ℝ} (hK : 0 < K) (hN' : 1 < N')
    (hs : s ∈ Icc (0 : ℝ) 1) (hsmall : K * θ ^ 2 / (N' - 1) ≤ (Real.pi / 2) ^ 2) :
    TauCeti.distortionTau K N' s θ ≤
      ENNReal.ofReal (s + 1 / (2 * N') * s * (1 - s) * K * θ ^ 2) := by
  have hN'_pos : 0 < N' := zero_lt_one.trans hN'
  have hN'1_pos : 0 < N' - 1 := sub_pos.mpr hN'
  rcases eq_or_lt_of_le (sq_nonneg θ) with hθ0 | hθ_pos
  · have hθz : θ = 0 := sq_eq_zero_iff.mp hθ0.symm
    subst hθz
    rw [TauCeti.distortionTau_zero_right]
    ring_nf
    exact le_rfl
  · have hπ : K * θ ^ 2 < (N' - 1) * Real.pi ^ 2 := by
      have h1 := (div_le_iff₀ hN'1_pos).mp hsmall
      nlinarith [sq_pos_iff.mpr Real.pi_pos.ne']
    rw [TauCeti.distortionTau_of_one_lt hN' hπ]
    set ω : ℝ := Real.sqrt (K * θ ^ 2 / (N' - 1))
    have hD_pos : 0 < K * θ ^ 2 / (N' - 1) := div_pos (mul_pos hK hθ_pos) hN'1_pos
    have hω_pos : 0 < ω := Real.sqrt_pos.mpr hD_pos
    have hω_le : ω ≤ Real.pi / 2 := Real.sqrt_le_iff.mpr ⟨by positivity, hsmall⟩
    have hsin_pos : 0 < Real.sin ω :=
      Real.sin_pos_of_pos_of_lt_pi hω_pos (hω_le.trans_lt (by linarith [Real.pi_pos]))
    have hsig_eq : TauCeti.distortionSigma K (N' - 1) s θ =
        ENNReal.ofReal (Real.sin (s * ω) / Real.sin ω) := by
      have hD_lt : K * θ ^ 2 < (N' - 1) * Real.pi ^ 2 := hπ
      have hD_pos' : 0 < K * θ ^ 2 := mul_pos hK hθ_pos
      simpa [ω, div_eq_mul_inv] using TauCeti.distortionSigma_of_pos (t := s) hD_pos' hD_lt
    have hsin_convex_gap : Real.sin (s * ω) - s * Real.sin ω ≤
        (1 / 2 : ℝ) * s * (1 - s) * ω ^ 2 * Real.sin ω := by
      let φ : ℝ → ℝ := fun u ↦
        Real.sin (u * ω) - u * Real.sin ω - (1 / 2 : ℝ) * ω ^ 2 * Real.sin ω * u * (1 - u)
      let φ' : ℝ → ℝ := fun u ↦
        ω * Real.cos (u * ω) - Real.sin ω - (1 / 2 : ℝ) * ω ^ 2 * Real.sin ω * (1 - 2 * u)
      let φ'' : ℝ → ℝ := fun u ↦
        ω ^ 2 * (Real.sin ω - Real.sin (u * ω))
      have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (φ' u) u := fun u ↦ by
        have h1 : HasDerivAt (fun x ↦ Real.sin (x * ω)) (ω * Real.cos (u * ω)) u := by
          simpa [mul_comm] using ((hasDerivAt_id u).mul_const ω).sin
        have h2 : HasDerivAt (fun x ↦ x * Real.sin ω) (Real.sin ω) u := by
          simpa using (hasDerivAt_id u).mul_const (Real.sin ω)
        have h3 : HasDerivAt (fun x ↦ (1 / 2 : ℝ) * ω ^ 2 * Real.sin ω * x * (1 - x))
            ((1 / 2 : ℝ) * ω ^ 2 * Real.sin ω * (1 - 2 * u)) u := by
          have hlin : (fun x : ℝ ↦ (1 / 2 : ℝ) * ω ^ 2 * Real.sin ω * x * (1 - x)) =
              fun x ↦ ((1 / 2 : ℝ) * ω ^ 2 * Real.sin ω) * (x - x ^ 2) := by
            ext x; ring
          rw [hlin]
          have hd := ((hasDerivAt_id u).sub ((hasDerivAt_pow 2 u))).const_mul
            ((1 / 2 : ℝ) * ω ^ 2 * Real.sin ω)
          refine hd.congr_deriv ?_; ring
        exact (h1.sub h2).sub h3
      have hφ'_deriv : ∀ u : ℝ, HasDerivAt φ' (φ'' u) u := fun u ↦ by
        have h1 : HasDerivAt (fun x ↦ ω * Real.cos (x * ω)) (-(ω ^ 2 * Real.sin (u * ω))) u := by
          have hd := (((hasDerivAt_id u).mul_const ω).cos).const_mul ω
          refine hd.congr_deriv ?_; simp only [id_eq]; ring
        have h2 : HasDerivAt (fun _ : ℝ ↦ Real.sin ω) 0 u := hasDerivAt_const u _
        have h3 : HasDerivAt (fun x ↦ (1 / 2 : ℝ) * ω ^ 2 * Real.sin ω * (1 - 2 * x))
            (-(ω ^ 2 * Real.sin ω)) u := by
          have hd := ((hasDerivAt_const u 1).sub ((hasDerivAt_id u).const_mul 2)).const_mul
            ((1 / 2 : ℝ) * ω ^ 2 * Real.sin ω)
          refine hd.congr_deriv ?_; ring
        exact ((h1.sub h2).sub h3).congr_deriv (by dsimp [φ'']; ring)
      have hconv : ConvexOn ℝ (Icc 0 1) φ := by
        have hder_fun : deriv φ = φ' := funext fun v ↦ (hφ_deriv v).deriv
        refine convexOn_of_deriv2_nonneg (convex_Icc 0 1)
          (by fun_prop : ContinuousOn φ (Icc 0 1))
          (fun u _ ↦ (hφ_deriv u).differentiableAt.differentiableWithinAt)
          (fun u _ ↦ (hder_fun ▸ (hφ'_deriv u).differentiableAt).differentiableWithinAt)
          (fun u hu ↦ ?_)
        rw [interior_Icc] at hu
        have hder2 : deriv^[2] φ u = φ'' u := by
          change deriv (deriv φ) u = φ'' u
          rw [hder_fun]
          exact (hφ'_deriv u).deriv
        rw [hder2]
        dsimp [φ'']
        refine mul_nonneg (sq_nonneg ω) (sub_nonneg.mpr ?_)
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by nlinarith [hu.1, hω_pos]) hω_le (by nlinarith [hu.2, hω_pos])
      have hφ0 : φ 0 = 0 := by simp [φ]
      have hφ1 : φ 1 = 0 := by simp [φ]
      have hle0 := hconv.2 (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1)
        (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Icc 0 1) (sub_nonneg.mpr hs.2) hs.1
        (sub_add_cancel 1 s)
      have hpt_eq : (1 - s) • (0 : ℝ) + s • (1 : ℝ) = s := by simp
      rw [hpt_eq, hφ0, hφ1, smul_zero, smul_zero, add_zero] at hle0
      dsimp [φ] at hle0
      linarith
    have hratio_le : Real.sin (s * ω) / Real.sin ω ≤ s + (1 / 2 : ℝ) * s * (1 - s) * ω ^ 2 := by
      rw [div_le_iff₀ hsin_pos]
      linarith
    have hratio_nn : 0 ≤ Real.sin (s * ω) / Real.sin ω :=
      div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hs.1 hω_pos.le)
        (by nlinarith [hs.2, hω_le, Real.pi_pos])) hsin_pos.le
    have hgm : s ^ (1 / N') * (Real.sin (s * ω) / Real.sin ω) ^ (1 - 1 / N') ≤
        (1 / N') * s + (1 - 1 / N') * (Real.sin (s * ω) / Real.sin ω) := by
      exact Real.geom_mean_le_arith_mean2_weighted (one_div_nonneg.mpr hN'_pos.le)
        (sub_nonneg.mpr ((div_le_one hN'_pos).mpr hN'.le)) hs.1 hratio_nn (add_sub_cancel _ _)
    have hω_sq : ω ^ 2 = K * θ ^ 2 / (N' - 1) := Real.sq_sqrt hD_pos.le
    have hlin_ub : (1 / N') * s + (1 - 1 / N') * (Real.sin (s * ω) / Real.sin ω) ≤
        s + 1 / (2 * N') * s * (1 - s) * K * θ ^ 2 := by
      have h1 : (1 - 1 / N') * (Real.sin (s * ω) / Real.sin ω) ≤
          (1 - 1 / N') * (s + (1 / 2 : ℝ) * s * (1 - s) * ω ^ 2) :=
        mul_le_mul_of_nonneg_left hratio_le (sub_nonneg.mpr ((div_le_one hN'_pos).mpr hN'.le))
      have h2 : (1 - 1 / N') * ω ^ 2 = K * θ ^ 2 / N' := by
        rw [hω_sq]
        have hsub : (1 - 1 / N') = (N' - 1) / N' := by field_simp
        rw [hsub]
        field_simp
      calc (1 / N') * s + (1 - 1 / N') * (Real.sin (s * ω) / Real.sin ω)
          ≤ (1 / N') * s + (1 - 1 / N') * (s + (1 / 2 : ℝ) * s * (1 - s) * ω ^ 2) := by linarith
        _ = s + (1 / 2 : ℝ) * s * (1 - s) * ((1 - 1 / N') * ω ^ 2) := by ring
        _ = s + (1 / 2 : ℝ) * s * (1 - s) * (K * θ ^ 2 / N') := by rw [h2]
        _ = s + 1 / (2 * N') * s * (1 - s) * K * θ ^ 2 := by ring
    rw [hsig_eq, ENNReal.ofReal_rpow_of_nonneg hs.1 (one_div_nonneg.mpr hN'_pos.le),
      ENNReal.ofReal_rpow_of_nonneg hratio_nn (sub_nonneg.mpr ((div_le_one hN'_pos).mpr hN'.le)),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.1 _)]
    exact ENNReal.ofReal_le_ofReal (hgm.trans hlin_ub)

/-- Helper: `1D` monotone quantile coupling gap bounded by total variation distances:
`∀ᵐ z ∂q, |z.1 - z.2| ≤ 2 * R * (δ₀ + δ₁)` where `δ_i = (1/2) ∫ |ρ_i - 1| dm_B`. -/
-- tier: T2
private theorem intervalMMS_quantile_gap_le_tv {R : ℝ} (hR : 0 < R)
    (ν₀ ν₁ : Measure (IntervalCarrier R)) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hac₀ : ν₀ ≪ (IntervalMMS R).reference) (hac₁ : ν₁ ≪ (IntervalMMS R).reference) :
    let m := (IntervalMMS R).reference
    let δ₀ : ℝ := (1 / 2 : ℝ) * ∫ x, |(ν₀.rnDeriv m x).toReal - 1| ∂m
    let δ₁ : ℝ := (1 / 2 : ℝ) * ∫ x, |(ν₁.rnDeriv m x).toReal - 1| ∂m
    let _q_R : Measure (ℝ × ℝ) := (ν₀.map Subtype.val).quantileCoupling (ν₁.map Subtype.val)
    ∃ q : Measure (IntervalCarrier R × IntervalCarrier R),
      TauCeti.IsCoupling q ν₀ ν₁ ∧
      ∀ᵐ z ∂q, dist z.1 z.2 ≤ 2 * R * (δ₀ + δ₁) := by
  dsimp only
  set m := (IntervalMMS R).reference
  set δ₀ : ℝ := (1 / 2 : ℝ) * ∫ x, |(ν₀.rnDeriv m x).toReal - 1| ∂m
  set δ₁ : ℝ := (1 / 2 : ℝ) * ∫ x, |(ν₁.rnDeriv m x).toReal - 1| ∂m
  let μ₀_R : Measure ℝ := ν₀.map Subtype.val
  let μ₁_R : Measure ℝ := ν₁.map Subtype.val
  let m_R : Measure ℝ := m.map Subtype.val
  have : IsProbabilityMeasure m := by
    dsimp [m, IntervalMMS]; rw [TauCeti.MetricMeasureSpace.reference_ofFinite]
    exact intervalMeasure_isProbability hR
  have : IsProbabilityMeasure μ₀_R :=
    ⟨by rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
    measure_univ]⟩
  have : IsProbabilityMeasure μ₁_R :=
    ⟨by rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
    measure_univ]⟩
  have : IsProbabilityMeasure m_R :=
    ⟨by rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, preimage_univ,
    measure_univ]⟩
  have hcdf_gap (ν : Measure (IntervalCarrier R)) [IsProbabilityMeasure ν] (hν : ν ≪ m) :
      let δ := (1 / 2 : ℝ) * ∫ x, |(ν.rnDeriv m x).toReal - 1| ∂m
      ∀ b : ℝ, |(ν.map Subtype.val (Iic b)).toReal - (m_R (Iic b)).toReal| ≤ δ := by
    intro δ b
    let S_b : Set (IntervalCarrier R) := Subtype.val ⁻¹' Iic b
    have hS_b : MeasurableSet S_b := measurable_subtype_coe measurableSet_Iic
    let ρ : IntervalCarrier R → ℝ := fun x ↦ (ν.rnDeriv m x).toReal
    have hρ_int : Integrable ρ m := by
      have : ν.HaveLebesgueDecomposition m := Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
      exact Measure.integrable_toReal_rnDeriv
    have hρ_one : ∫ x, (ρ x - 1) ∂m = 0 := by
      have hν1 : ∫ x, ρ x ∂m = 1 := by
        have hwd := Measure.withDensity_rnDeriv_eq ν m hν
        have h_lint : ∫⁻ x, ν.rnDeriv m x ∂m = 1 := by
          rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hwd, measure_univ]
        have h_eq : ENNReal.ofReal (∫ x, ρ x ∂m) = ∫⁻ x, ν.rnDeriv m x ∂m := by
          rw [ofReal_integral_eq_lintegral_ofReal hρ_int (ae_of_all _ fun _ ↦
            ENNReal.toReal_nonneg)]
          refine lintegral_congr_ae ?_
          filter_upwards [Measure.rnDeriv_lt_top ν m] with x hx
          simp [ρ, ENNReal.ofReal_toReal hx.ne]
        rw [h_lint] at h_eq
        have hnn : 0 ≤ ∫ x, ρ x ∂m := integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
        have h2 := congrArg ENNReal.toReal h_eq
        rwa [ENNReal.toReal_ofReal hnn, ENNReal.toReal_one] at h2
      rw [integral_sub hρ_int (integrable_const 1), hν1, integral_const, smul_eq_mul,
        Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul, sub_self]
    have hS_diff : (ν.map Subtype.val (Iic b)).toReal - (m_R (Iic b)).toReal =
        ∫ x in S_b, (ρ x - 1) ∂m := by
      dsimp [m_R]
      rw [Measure.map_apply measurable_subtype_coe measurableSet_Iic,
        Measure.map_apply measurable_subtype_coe measurableSet_Iic,
        ← Measure.withDensity_rnDeriv_eq ν m hν, withDensity_apply _ hS_b]
      have h_eq : ENNReal.ofReal (∫ x in S_b, ρ x ∂m) = ∫⁻ x in S_b, ν.rnDeriv m x ∂m := by
        rw [ofReal_integral_eq_lintegral_ofReal hρ_int.integrableOn
          (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (Measure.rnDeriv_lt_top ν m)] with x hx
        simp [ρ, ENNReal.ofReal_toReal hx.ne]
      have hm_eq : (m S_b).toReal = ∫ x in S_b, (1 : ℝ) ∂m := by
        simp [smul_eq_mul, Measure.real_def]
      rw [← h_eq, ENNReal.toReal_ofReal (setIntegral_nonneg hS_b fun _ _ ↦ ENNReal.toReal_nonneg),
        hm_eq, ← integral_sub hρ_int.integrableOn integrableOn_const]
    have hSc_diff : -((ν.map Subtype.val (Iic b)).toReal - (m_R (Iic b)).toReal) =
        ∫ x in S_bᶜ, (ρ x - 1) ∂m := by
      have hsp := integral_add_compl hS_b (hρ_int.sub (integrable_const 1))
      rw [show (ρ - fun _ ↦ (1 : ℝ)) = fun x ↦ ρ x - 1 from rfl, hρ_one] at hsp
      linarith
    have h1 : |∫ x in S_b, (ρ x - 1) ∂m| ≤ ∫ x in S_b, |ρ x - 1| ∂m :=
      abs_integral_le_integral_abs
    have h2 : |∫ x in S_bᶜ, (ρ x - 1) ∂m| ≤ ∫ x in S_bᶜ, |ρ x - 1| ∂m :=
      abs_integral_le_integral_abs
    have hsum : (∫ x in S_b, |ρ x - 1| ∂m) + ∫ x in S_bᶜ, |ρ x - 1| ∂m = ∫ x, |ρ x - 1| ∂m :=
      integral_add_compl hS_b (hρ_int.sub (integrable_const 1)).abs
    have h_abs_eq : |∫ x in S_b, (ρ x - 1) ∂m| = |∫ x in S_bᶜ, (ρ x - 1) ∂m| := by
      rw [← hS_diff, ← hSc_diff, abs_neg]
    dsimp [δ]
    rw [hS_diff]
    linarith
  have hm_R_Icc : ∀ x ∈ Icc (-R) R, (m_R (Iic x)).toReal = (x + R) / (2 * R) := fun x hx ↦ by
    have hemb_R : MeasurableEmbedding (Subtype.val : IntervalCarrier R → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    dsimp [m_R, m, IntervalMMS]
    rw [TauCeti.MetricMeasureSpace.reference_ofFinite]
    dsimp [intervalMeasure]
    have himg : (Subtype.val : IntervalCarrier R → ℝ) '' (Subtype.val ⁻¹' Iic x) =
        Icc (-R) R ∩ Iic x := by ext y; simp [and_comm]
    have hinter : Icc (-R) R ∩ Iic x = Icc (-R) x := by
      ext y; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hx.2⟩, h2⟩⟩
    rw [Measure.map_apply measurable_subtype_coe measurableSet_Iic,
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun _ hs ↦ hemb_R.measurableSet_image.mpr hs) _ (measurable_subtype_coe measurableSet_Iic),
      smul_apply, smul_eq_mul, himg,
      Measure.restrict_apply (measurableSet_Icc.inter measurableSet_Iic),
      show (Icc (-R) R ∩ Iic x) ∩ Icc (-R) R = Icc (-R) x by
        rw [Set.inter_comm (Icc (-R) R ∩ Iic x), ← Set.inter_assoc, Set.inter_self, hinter],
      Real.volume_Icc, show x - -R = x + R by ring,
      ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith [hx.1])]
    ring
  have hnull (ν : Measure (IntervalCarrier R)) (hν : ν ≪ m) :
      NullSingletonClass (ν.map Subtype.val) := ⟨fun x ↦ by
    rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton x)]
    refine hν ?_
    have hemb_R : MeasurableEmbedding (Subtype.val : IntervalCarrier R → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    dsimp [m, IntervalMMS]
    rw [TauCeti.MetricMeasureSpace.reference_ofFinite]
    dsimp [intervalMeasure]
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
        (fun _ hs ↦ hemb_R.measurableSet_image.mpr hs) _
        (measurable_subtype_coe (measurableSet_singleton x)),
      smul_apply, smul_eq_mul,
      Measure.restrict_apply (hemb_R.measurableSet_image.mpr
        (measurable_subtype_coe (measurableSet_singleton x)))]
    have hvol0 : volume (((Subtype.val : IntervalCarrier R → ℝ) ''
        ((Subtype.val : IntervalCarrier R → ℝ) ⁻¹' {x})) ∩ Icc (-R) R) = 0 := by
      refine measure_mono_null (Set.inter_subset_left.trans (Set.image_preimage_subset _ _)) ?_
      exact (Real.volume_singleton : (volume : Measure ℝ) {x} = 0)
    rw [hvol0, mul_zero]⟩
  have := hnull ν₀ hac₀
  have := hnull ν₁ hac₁
  let clampR : ℝ → IntervalCarrier R := fun x ↦
    ⟨max (-R) (min R x), ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩
  have hm_clamp : Measurable clampR := by fun_prop
  let q_R : Measure (ℝ × ℝ) := μ₀_R.quantileCoupling μ₁_R
  let q : Measure (IntervalCarrier R × IntervalCarrier R) := q_R.map (Prod.map clampR clampR)
  have hq_coup : TauCeti.IsCoupling q ν₀ ν₁ := by
    have hqR := Measure.isCoupling_quantileCoupling μ₀_R μ₁_R
    have hemb_R : MeasurableEmbedding (Subtype.val : IntervalCarrier R → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    have hclamp_id (ν : Measure (IntervalCarrier R)) : (ν.map Subtype.val).map clampR = ν := by
      rw [Measure.map_map hm_clamp measurable_subtype_coe]
      have hce : clampR ∘ (Subtype.val : IntervalCarrier R → ℝ) = id := by
        ext x; exact clamp_eq_self_of_mem_Icc x.2
      rw [hce, Measure.map_id]
    refine ⟨?_, ?_⟩
    · dsimp only [q]
      rw [Measure.fst, Measure.map_map measurable_fst (hm_clamp.prodMap hm_clamp),
        show Prod.fst ∘ Prod.map clampR clampR = clampR ∘ Prod.fst from rfl,
        ← Measure.map_map hm_clamp measurable_fst,
        show q_R.map Prod.fst = μ₀_R from hqR.fst_eq]
      exact hclamp_id ν₀
    · dsimp only [q]
      rw [Measure.snd, Measure.map_map measurable_snd (hm_clamp.prodMap hm_clamp),
        show Prod.snd ∘ Prod.map clampR clampR = clampR ∘ Prod.snd from rfl,
        ← Measure.map_map hm_clamp measurable_snd,
        show q_R.map Prod.snd = μ₁_R from hqR.snd_eq]
      exact hclamp_id ν₁
  have hmem_Icc (ν : Measure (IntervalCarrier R)) [IsProbabilityMeasure ν] (u : ℝ)
      (hu0 : 0 < u) (hu1 : u < 1) : (ν.map Subtype.val).quantile u ∈ Icc (-R) R := by
    have hcdf_top : (ν.map Subtype.val (Iic R)).toReal = 1 := by
      rw [Measure.map_apply measurable_subtype_coe measurableSet_Iic]
      have hsub : (Subtype.val : IntervalCarrier R → ℝ) ⁻¹' Iic R = Set.univ := by
        ext y; simp [y.2.2]
      rw [hsub, measure_univ, ENNReal.toReal_one]
    have hcdf_bot : ∀ x < -R, (ν.map Subtype.val (Iic x)).toReal = 0 := fun x hx ↦ by
      rw [Measure.map_apply measurable_subtype_coe measurableSet_Iic]
      have hsub : (Subtype.val : IntervalCarrier R → ℝ) ⁻¹' Iic x = ∅ := by
        ext y; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false]
        linarith [y.2.1]
      simp [hsub]
    constructor
    · by_contra hlt
      push Not at hlt
      have hle := Measure.le_cdf_quantile (ν.map Subtype.val) hu1
      rw [ProbabilityTheory.cdf_eq_real, show (Measure.map Subtype.val ν).real (Iic _) =
        ((Measure.map Subtype.val ν) (Iic _)).toReal from rfl, hcdf_bot _ hlt] at hle
      linarith
    · exact (Measure.quantile_le_iff (ν.map Subtype.val) hu0 hu1).mpr
        (by rw [ProbabilityTheory.cdf_eq_real, show (Measure.map Subtype.val ν).real (Iic R) =
          ((Measure.map Subtype.val ν) (Iic R)).toReal from rfl, hcdf_top]; exact hu1.le)
  refine ⟨q, hq_coup, ?_⟩
  dsimp only [q, q_R]
  rw [Measure.quantileCoupling_def,
    Measure.map_map (hm_clamp.prodMap hm_clamp) (by fun_prop)]
  refine (ae_map_iff (by fun_prop)
    (measurableSet_le measurable_dist measurable_const)).2 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hx0_mem : μ₀_R.quantile u ∈ Icc (-R) R := hmem_Icc ν₀ u hu.1 hu.2
  have hx1_mem : μ₁_R.quantile u ∈ Icc (-R) R := hmem_Icc ν₁ u hu.1 hu.2
  have hcdf0_eq : (μ₀_R (Iic (μ₀_R.quantile u))).toReal = u := by
    rw [← show (ProbabilityTheory.cdf μ₀_R (μ₀_R.quantile u)) =
      (μ₀_R (Iic (μ₀_R.quantile u))).toReal from ProbabilityTheory.cdf_eq_real _ _]
    exact Measure.cdf_quantile_of_noAtoms μ₀_R hu.1 hu.2
  have hcdf1_eq : (μ₁_R (Iic (μ₁_R.quantile u))).toReal = u := by
    rw [← show (ProbabilityTheory.cdf μ₁_R (μ₁_R.quantile u)) =
      (μ₁_R (Iic (μ₁_R.quantile u))).toReal from ProbabilityTheory.cdf_eq_real _ _]
    exact Measure.cdf_quantile_of_noAtoms μ₁_R hu.1 hu.2
  have hgap0 : |(μ₀_R.quantile u + R) / (2 * R) - u| ≤ δ₀ := by
    have hgap := hcdf_gap ν₀ hac₀ (μ₀_R.quantile u)
    rw [hm_R_Icc _ hx0_mem] at hgap
    have hgap' : |(μ₀_R.quantile u + R) / (2 * R) - (μ₀_R (Iic (μ₀_R.quantile u))).toReal| ≤ δ₀ :=
      by
      rwa [abs_sub_comm]
    rwa [hcdf0_eq] at hgap'
  have hgap1 : |(μ₁_R.quantile u + R) / (2 * R) - u| ≤ δ₁ := by
    have hgap := hcdf_gap ν₁ hac₁ (μ₁_R.quantile u)
    rw [hm_R_Icc _ hx1_mem] at hgap
    have hgap' : |(μ₁_R.quantile u + R) / (2 * R) - (μ₁_R (Iic (μ₁_R.quantile u))).toReal| ≤ δ₁ :=
      by
      rwa [abs_sub_comm]
    rwa [hcdf1_eq] at hgap'
  have hdiff_div : |(μ₀_R.quantile u - μ₁_R.quantile u) / (2 * R)| ≤ δ₀ + δ₁ := by
    have heq : (μ₀_R.quantile u - μ₁_R.quantile u) / (2 * R) =
        ((μ₀_R.quantile u + R) / (2 * R) - u) - ((μ₁_R.quantile u + R) / (2 * R) - u) := by
      ring
    rw [heq]
    exact (abs_sub _ _).trans (add_le_add hgap0 hgap1)
  have hdist_u : dist (clampR (μ₀_R.quantile u)) (clampR (μ₁_R.quantile u)) =
      |μ₀_R.quantile u - μ₁_R.quantile u| := by
    rw [Subtype.dist_eq, Real.dist_eq]
    dsimp only [clampR]
    rw [clamp_eq_self_of_mem_Icc hx0_mem, clamp_eq_self_of_mem_Icc hx1_mem]
  change dist (clampR (μ₀_R.quantile u)) (clampR (μ₁_R.quantile u)) ≤ 2 * R * (δ₀ + δ₁)
  rw [hdist_u]
  rw [abs_div, abs_of_pos (by linarith : 0 < 2 * R), div_le_iff₀ (by linarith : 0 < 2 * R)]
    at hdiff_div
  linarith

/-- Helper: Cauchy–Schwarz + Hölder estimate on `[-R, R]`:
for `ν = ρ m` (`[IsProbabilityMeasure ν]`, `ν ≪ m`) with `δ = (1/2) ∫ |ρ - 1| dm` and `N' ≥ 2`,
`1 + S_{N'}(ν | m) ≥ δ ^ 2 / N'`. -/
-- tier: T2
private theorem intervalMMS_one_add_renyi_ge_tv_sq {X : Type*} [MeasurableSpace X]
    (m ν : Measure X) [IsProbabilityMeasure m] [IsProbabilityMeasure ν] (hν : ν ≪ m)
    {N' : ℝ} (hN' : 2 ≤ N') :
    let δ : ℝ := (1 / 2 : ℝ) * ∫ x, |(ν.rnDeriv m x).toReal - 1| ∂m
    ((δ ^ 2 / N' : ℝ) : EReal) ≤ 1 + TauCeti.renyiEntropy N' m ν := by
  intro δ
  have hN'_gt1 : 1 < N' := by linarith
  have hN'_pos : 0 < N' := by linarith
  have hp_pos : 0 < 1 - N'⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hN'_gt1)
  have : ν.HaveLebesgueDecomposition m := Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
  let ρ : X → ℝ := fun x ↦ (ν.rnDeriv m x).toReal
  have hρ_nn : ∀ x, 0 ≤ ρ x := fun _ ↦ ENNReal.toReal_nonneg
  have hρ_int : Integrable ρ m := Measure.integrable_toReal_rnDeriv
  have hρ_one : ∫ x, ρ x ∂m = 1 := by
    have hwd := Measure.withDensity_rnDeriv_eq ν m hν
    have h_lint : ∫⁻ x, ν.rnDeriv m x ∂m = 1 := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hwd, measure_univ]
    have h_eq : ENNReal.ofReal (∫ x, ρ x ∂m) = ∫⁻ x, ν.rnDeriv m x ∂m := by
      rw [ofReal_integral_eq_lintegral_ofReal hρ_int (ae_of_all _ hρ_nn)]
      refine lintegral_congr_ae ?_
      filter_upwards [Measure.rnDeriv_lt_top ν m] with x hx
      simp [ρ, ENNReal.ofReal_toReal hx.ne]
    rw [h_lint] at h_eq
    have hnn : 0 ≤ ∫ x, ρ x ∂m := integral_nonneg fun _ ↦ ENNReal.toReal_nonneg
    have h2 := congrArg ENNReal.toReal h_eq
    rwa [ENNReal.toReal_ofReal hnn, ENNReal.toReal_one] at h2
  let s : X → ℝ := fun x ↦ Real.sqrt (ρ x)
  have hs_nn : ∀ x, 0 ≤ s x := fun _ ↦ Real.sqrt_nonneg _
  have hs_sq : ∀ x, s x ^ 2 = ρ x := fun x ↦ Real.sq_sqrt (hρ_nn x)
  have hs_int : Integrable s m := by
    have hdom : Integrable (fun x ↦ ρ x + 1) m := hρ_int.add (integrable_const 1)
    refine hdom.mono (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hs_nn x), Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hρ_nn x])]
    nlinarith [sq_nonneg (s x - 1), hs_sq x]
  let a : ℝ := ∫ x, s x ∂m
  have ha_nn : 0 ≤ a := integral_nonneg hs_nn
  have ha_pos : 0 < a := by
    rcases ha_nn.eq_or_lt with ha0 | hpos
    · exfalso
      have hs0 : ∀ᵐ x ∂m, s x = 0 :=
        (integral_eq_zero_iff_of_nonneg hs_nn hs_int).mp ha0.symm
      have hρ0 : ∀ᵐ x ∂m, ρ x = 0 := hs0.mono fun x hx ↦ by rw [← hs_sq x, hx]; norm_num
      have hInt0 : ∫ x, ρ x ∂m = 0 := integral_eq_zero_of_ae hρ0
      linarith
    · exact hpos
  have ha_le1 : a ≤ 1 := by
    have hle_pt : ∀ x : X, s x ≤ (1 / 2 : ℝ) * ρ x + 1 / 2 := fun x ↦ by
      nlinarith [sq_nonneg (s x - 1), hs_sq x]
    have hi : ∫ x, s x ∂m ≤ (1 / 2 : ℝ) * 1 + 1 / 2 := by
      have h_rhs : ∫ x, ((1 / 2 : ℝ) * ρ x + 1 / 2) ∂m = (1 / 2 : ℝ) * 1 + 1 / 2 := by
        rw [integral_add (hρ_int.const_mul (1 / 2 : ℝ)) (integrable_const (1 / 2 : ℝ)),
          integral_const_mul, hρ_one, integral_const, smul_eq_mul, Measure.real_def,
          measure_univ, ENNReal.toReal_one, one_mul]
      rw [← h_rhs]
      exact integral_mono hs_int ((hρ_int.const_mul _).add (integrable_const _)) hle_pt
    linarith
  -- Cauchy–Schwarz via quadratic discriminant `0 ≤ ∫ (f - t₀ * g)^2`.
  have hCS : (∫ x, |ρ x - 1| ∂m) ^ 2 ≤ 8 * (1 - a) := by
    let f : X → ℝ := fun x ↦ |s x - 1|
    let g : X → ℝ := fun x ↦ s x + 1
    have hf_int : Integrable f m := by
      have hdom : Integrable (fun x ↦ s x + 1) m := hs_int.add (integrable_const 1)
      refine hdom.mono (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      have hnn_s : 0 ≤ s x + 1 := by linarith [hs_nn x]
      rw [Real.norm_eq_abs, abs_abs, Real.norm_eq_abs, abs_of_nonneg hnn_s, abs_le]
      constructor <;> linarith [hs_nn x]
    have hg_int : Integrable g m := hs_int.add (integrable_const 1)
    have hf2_int : Integrable (fun x ↦ f x ^ 2) m := by
      have hfun : (fun x ↦ f x ^ 2) = fun x ↦ ρ x - 2 * s x + 1 := by
        ext x; dsimp [f]; rw [sq_abs]; nlinarith [hs_sq x]
      rw [hfun]; exact (hρ_int.sub (hs_int.const_mul 2)).add (integrable_const 1)
    have hg2_int : Integrable (fun x ↦ g x ^ 2) m := by
      have hfun : (fun x ↦ g x ^ 2) = fun x ↦ ρ x + 2 * s x + 1 := by
        ext x; dsimp [g]; nlinarith [hs_sq x]
      rw [hfun]; exact (hρ_int.add (hs_int.const_mul 2)).add (integrable_const 1)
    have hfg_int : Integrable (fun x ↦ f x * g x) m := by
      have hprod_eq : (fun x ↦ f x * g x) = fun x ↦ |ρ x - 1| := by
        ext x; dsimp [f, g]
        rw [← abs_of_nonneg (by linarith [hs_nn x] : 0 ≤ s x + 1), ← abs_mul]
        congr 1; nlinarith [hs_sq x]
      rw [hprod_eq]; exact (hρ_int.sub (integrable_const 1)).abs
    have hf2_eq : ∫ x, f x ^ 2 ∂m = 2 - 2 * a := by
      have hfun : (fun x ↦ f x ^ 2) = fun x ↦ ρ x - 2 * s x + 1 := by
        ext x; dsimp [f]; rw [sq_abs]; nlinarith [hs_sq x]
      have h1 : ∫ x, (ρ x - 2 * s x) ∂m = 1 - 2 * a := by
        rw [integral_sub hρ_int (hs_int.const_mul 2), integral_const_mul, hρ_one]
      have h2 : ∫ x, (ρ x - 2 * s x + 1) ∂m = ∫ x, (ρ x - 2 * s x) ∂m + ∫ _ : X, (1 : ℝ) ∂m :=
        integral_add (hρ_int.sub (hs_int.const_mul 2)) (integrable_const 1)
      rw [hfun, h2, h1, integral_const, smul_eq_mul, Measure.real_def, measure_univ,
        ENNReal.toReal_one, one_mul]
      ring
    have hg2_eq : ∫ x, g x ^ 2 ∂m = 2 + 2 * a := by
      have hfun : (fun x ↦ g x ^ 2) = fun x ↦ ρ x + 2 * s x + 1 := by
        ext x; dsimp [g]; nlinarith [hs_sq x]
      have h1 : ∫ x, (ρ x + 2 * s x) ∂m = 1 + 2 * a := by
        rw [integral_add hρ_int (hs_int.const_mul 2), integral_const_mul, hρ_one]
      have h2 : ∫ x, (ρ x + 2 * s x + 1) ∂m = ∫ x, (ρ x + 2 * s x) ∂m + ∫ _ : X, (1 : ℝ) ∂m :=
        integral_add (hρ_int.add (hs_int.const_mul 2)) (integrable_const 1)
      rw [hfun, h2, h1, integral_const, smul_eq_mul, Measure.real_def, measure_univ,
        ENNReal.toReal_one, one_mul]
      ring
    have hcs_sq : (∫ x, f x * g x ∂m) ^ 2 ≤ (∫ x, f x ^ 2 ∂m) * ∫ x, g x ^ 2 ∂m := by
      let B : ℝ := ∫ x, g x ^ 2 ∂m
      have hB_pos : 0 < B := by dsimp [B]; rw [hg2_eq]; linarith
      let t₀ : ℝ := (∫ x, f x * g x ∂m) / B
      have hq_nn : 0 ≤ ∫ x, (f x - t₀ * g x) ^ 2 ∂m := integral_nonneg fun _ ↦ sq_nonneg _
      have hq_exp : ∫ x, (f x - t₀ * g x) ^ 2 ∂m =
          (∫ x, f x ^ 2 ∂m) - 2 * t₀ * (∫ x, f x * g x ∂m) + t₀ ^ 2 * B := by
        have hfun : (fun x ↦ (f x - t₀ * g x) ^ 2) =
            fun x ↦ (f x ^ 2 - 2 * t₀ * (f x * g x)) + t₀ ^ 2 * g x ^ 2 := by
          ext x; ring
        have h1 : ∫ x, ((f x ^ 2 - 2 * t₀ * (f x * g x)) + t₀ ^ 2 * g x ^ 2) ∂m =
            ∫ x, (f x ^ 2 - 2 * t₀ * (f x * g x)) ∂m + ∫ x, t₀ ^ 2 * g x ^ 2 ∂m :=
          integral_add (hf2_int.sub (hfg_int.const_mul _)) (hg2_int.const_mul _)
        have h2 : ∫ x, (f x ^ 2 - 2 * t₀ * (f x * g x)) ∂m =
            (∫ x, f x ^ 2 ∂m) - ∫ x, 2 * t₀ * (f x * g x) ∂m :=
          integral_sub hf2_int (hfg_int.const_mul _)
        rw [hfun, h1, h2, integral_const_mul, integral_const_mul]
      have hmul : B * ((∫ x, f x ^ 2 ∂m) - 2 * t₀ * (∫ x, f x * g x ∂m) + t₀ ^ 2 * B) =
          (∫ x, f x ^ 2 ∂m) * B - (∫ x, f x * g x ∂m) ^ 2 := by
        dsimp [t₀]; field_simp; ring
      have h_bnn : 0 ≤ B * ((∫ x, f x ^ 2 ∂m) - 2 * t₀ * (∫ x, f x * g x ∂m) + t₀ ^ 2 * B) :=
        mul_nonneg hB_pos.le (hq_exp ▸ hq_nn)
      linarith
    have hprod_eq : (fun x ↦ |ρ x - 1|) = fun x ↦ f x * g x := by
      ext x; dsimp [f, g]
      rw [← abs_of_nonneg (by linarith [hs_nn x] : 0 ≤ s x + 1), ← abs_mul]
      congr 1; nlinarith [hs_sq x]
    rw [← hprod_eq, hf2_eq, hg2_eq] at hcs_sq
    nlinarith
  have h_one_sub_a : δ ^ 2 / 2 ≤ 1 - a := by
    dsimp [δ] at hCS ⊢
    nlinarith
  -- Bound `∫ ρ^{1 - 1/N'} dm ≤ a^{2/N'} ≤ 1 - (2/N')(1 - a) ≤ 1 - δ^2 / N'`.
  let p_h : ℝ := 2 / N'
  have hph_pos : 0 < p_h := div_pos zero_lt_two hN'_pos
  have hph_le1 : p_h ≤ 1 := (div_le_one hN'_pos).mpr hN'
  have hpow_pt : ∀ x : X, ρ x ^ (1 - N'⁻¹) / a ^ p_h ≤
      p_h * (s x / a) + (1 - p_h) * ρ x := fun x ↦ by
    have hgm := Real.geom_mean_le_arith_mean2_weighted hph_pos.le (sub_nonneg.mpr hph_le1)
      (div_nonneg (hs_nn x) ha_pos.le) (hρ_nn x) (add_sub_cancel p_h 1)
    refine le_trans ?_ hgm
    have h_eq : (s x / a) ^ p_h * ρ x ^ (1 - p_h) = ρ x ^ (1 - N'⁻¹) / a ^ p_h := by
      rw [Real.div_rpow (hs_nn x) ha_pos.le]
      have hs_pow : s x ^ p_h = ρ x ^ (p_h / 2) := by
        dsimp [s]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hρ_nn x)]; ring_nf
      rw [hs_pow, div_mul_eq_mul_div]
      congr 1
      rcases eq_or_lt_of_le (hρ_nn x) with h0 | hpos
      · rw [← h0, Real.zero_rpow (div_ne_zero hph_pos.ne' two_ne_zero), zero_mul,
          Real.zero_rpow hp_pos.ne']
      · rw [← Real.rpow_add hpos]
        congr 1; dsimp [p_h]; field_simp; ring
    rw [h_eq]
  have hpow_int : Integrable (fun x ↦ ρ x ^ (1 - N'⁻¹)) m := by
    have hdom : Integrable (fun x ↦ ρ x + 1) m := hρ_int.add (integrable_const 1)
    refine hdom.mono (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hρ_nn x) _), Real.norm_eq_abs,
      abs_of_nonneg (by linarith [hρ_nn x])]
    rcases le_total (ρ x) 1 with hle1 | hge1
    · linarith [Real.rpow_le_one (hρ_nn x) hle1 hp_pos.le, hρ_nn x]
    · have : ρ x ^ (1 - N'⁻¹) ≤ ρ x :=
        Real.rpow_le_self_of_one_le hge1 (sub_le_self 1 (by positivity))
      linarith
  have hint_le : (∫ x, ρ x ^ (1 - N'⁻¹) ∂m) / a ^ p_h ≤ 1 := by
    have hi := integral_mono (hpow_int.div_const _)
      (((hs_int.div_const a).const_mul p_h).add (hρ_int.const_mul (1 - p_h))) hpow_pt
    change (∫ x, ρ x ^ (1 - N'⁻¹) / a ^ p_h ∂m) ≤
      ∫ x, (p_h * (s x / a) + (1 - p_h) * ρ x) ∂m at hi
    rw [integral_div, integral_add ((hs_int.div_const a).const_mul p_h)
      (hρ_int.const_mul (1 - p_h)), integral_const_mul, integral_const_mul, integral_div,
      div_self ha_pos.ne', hρ_one, mul_one, mul_one, add_sub_cancel] at hi
    exact hi
  have ha_pow_le : a ^ p_h ≤ 1 - p_h * (1 - a) := by
    have hgm := Real.geom_mean_le_arith_mean2_weighted hph_pos.le (sub_nonneg.mpr hph_le1)
      ha_nn zero_le_one (add_sub_cancel p_h 1)
    simp only [Real.one_rpow, mul_one] at hgm
    linarith
  have hrho_pow_ub : ∫ x, ρ x ^ (1 - N'⁻¹) ∂m ≤ 1 - δ ^ 2 / N' := by
    have hap : 0 < a ^ p_h := Real.rpow_pos_of_pos ha_pos p_h
    have h1 := (div_le_one hap).mp hint_le
    have h2 : δ ^ 2 / N' ≤ p_h * (1 - a) := by
      have hm := mul_le_mul_of_nonneg_left h_one_sub_a (by positivity : 0 ≤ p_h)
      refine le_trans ?_ hm
      dsimp [p_h]; field_simp; ring_nf; rfl
    linarith
  have hS_eq : TauCeti.renyiEntropy N' m ν = -((ENNReal.ofReal (∫ x, ρ x ^ (1 - N'⁻¹) ∂m) :
      ℝ≥0∞) : EReal) := by
    rw [TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'_pos hν]
    congr 2
    rw [ofReal_integral_eq_lintegral_ofReal hpow_int
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (hρ_nn _) _)]
    have hwd : ν = m.withDensity (ν.rnDeriv m) := (Measure.withDensity_rnDeriv_eq ν m hν).symm
    have h_int : ∫⁻ x, ν.rnDeriv m x ^ (-N'⁻¹) ∂ν =
        ∫⁻ x, ν.rnDeriv m x * ν.rnDeriv m x ^ (-N'⁻¹) ∂m := by
      calc ∫⁻ x, ν.rnDeriv m x ^ (-N'⁻¹) ∂ν
          = ∫⁻ x, ν.rnDeriv m x ^ (-N'⁻¹) ∂(m.withDensity (ν.rnDeriv m)) := by rw [← hwd]
        _ = ∫⁻ x, ν.rnDeriv m x * ν.rnDeriv m x ^ (-N'⁻¹) ∂m :=
            lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv _ _)
              ((Measure.measurable_rnDeriv _ _).pow_const _)
    rw [h_int]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top ν m] with x hx
    rcases eq_or_ne (ν.rnDeriv m x) 0 with h0 | hne
    · rw [h0, zero_mul]
      have hρ0 : ρ x = 0 := by simp [ρ, h0]
      rw [hρ0, Real.zero_rpow hp_pos.ne', ENNReal.ofReal_zero]
    · have hρ_pos : 0 < ρ x := ENNReal.toReal_pos hne hx.ne
      rw [← ENNReal.ofReal_toReal hx.ne]
      rw [ENNReal.ofReal_rpow_of_pos (p := -N'⁻¹) hρ_pos,
        ← ENNReal.ofReal_mul hρ_pos.le,
        show (1 : ℝ) - N'⁻¹ = 1 + (-N'⁻¹) by ring, Real.rpow_add hρ_pos, Real.rpow_one]
  rw [hS_eq, EReal.coe_ennreal_ofReal,
    max_eq_left (integral_nonneg fun _ ↦ Real.rpow_nonneg (hρ_nn _) _)]
  norm_cast
  linarith

/-- Purely real arithmetic closure for `intervalMMS_strong_roughCD_pos`. -/
-- tier: T0
private lemma intervalMMS_strong_roughCD_alg {h R N' t s₀ s₁ : ℝ}
    (hh : 0 < h) (hR : 0 < R) (hN' : 2 ≤ N') (ht : t ∈ Icc (0 : ℝ) 1)
    (h_tv : t * (1 - t) * (h ^ 2 / (16 * R ^ 2 * N')) ≤
      (1 - t) * (1 + s₀) + t * (1 + s₁)) :
    let α := h ^ 4 / (64 * R ^ 4)
    let K_loc := 3 * h ^ 6 / (16384 * Real.pi * R ^ 8)
    let ε_k := 1 / (2 * N') * t * (1 - t) * K_loc * (2 * R) ^ 2
    (1 - α) * ((1 - t) * s₀ + t * s₁) + α * (-1 : ℝ) ≤
      (1 - t) * s₀ + t * s₁ - 2 * ε_k := by
  intro α K_loc ε_k
  have hα_nn : 0 ≤ α := by dsimp [α]; positivity
  have h_alg : 2 * ε_k ≤ α * (t * (1 - t) * (h ^ 2 / (16 * R ^ 2 * N'))) := by
    dsimp [ε_k, K_loc, α]
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have h1 : 3 / (4096 * Real.pi) ≤ 1 / 1024 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc 2 * (1 / (2 * N') * t * (1 - t) * (3 * h ^ 6 / (16384 * Real.pi * R ^ 8)) * (2 * R) ^ 2)
        = (3 / (4096 * Real.pi)) * (t * (1 - t) * h ^ 6 / (R ^ 6 * N')) := by field_simp; ring
      _ ≤ (1 / 1024) * (t * (1 - t) * h ^ 6 / (R ^ 6 * N')) :=
          mul_le_mul_of_nonneg_right h1
            (div_nonneg (mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (by positivity))
              (by positivity))
      _ = h ^ 4 / (64 * R ^ 4) * (t * (1 - t) * (h ^ 2 / (16 * R ^ 2 * N'))) := by ring
  have h_scaled : α * (t * (1 - t) * (h ^ 2 / (16 * R ^ 2 * N'))) ≤
      α * ((1 - t) * (1 + s₀) + t * (1 + s₁)) :=
    mul_le_mul_of_nonneg_left h_tv hα_nn
  have h_rhs_lin : (1 - α) * ((1 - t) * s₀ + t * s₁) + α * (-1 : ℝ) =
      ((1 - t) * s₀ + t * s₁) - α * ((1 - t) * (1 + s₀) + t * (1 + s₁)) := by ring
  linarith [h_scaled, h_alg, h_rhs_lin]

/-- **Flat-interval strong `h-CD^s` lower bound (`rem_local_to_global_nogo`, L1169–1174)**:
for `h > 0`, `R ≥ h / 2`, and `N ≥ 2`, `RoughCDs (IntervalMMS R) h (3 * h^6 / (16384 * π * R^8))
N`. -/
-- tier: T2
theorem intervalMMS_strong_roughCD_pos {h R N : ℝ} (hh : 0 < h) (hR : h / 2 ≤ R) (hN : 2 ≤ N) :
    RoughCDs (IntervalMMS R) h (3 * h ^ 6 / (16384 * Real.pi * R ^ 8)) N := by
  have hR_pos : 0 < R := by linarith
  have : IsProbabilityMeasure (IntervalMMS R).reference := by
    rw [IntervalMMS, TauCeti.MetricMeasureSpace.reference_ofFinite]
    exact intervalMeasure_isProbability hR_pos
  let m := (IntervalMMS R).reference
  have hprob_m : IsProbabilityMeasure m := this
  have hCD := intervalMMS_cd_zero_one hR_pos
  set α : ℝ := h ^ 4 / (64 * R ^ 4)
  set K_loc : ℝ := 3 * h ^ 6 / (16384 * Real.pi * R ^ 8)
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 / 4 := by
    dsimp [α]
    have hh2R : h ^ 4 ≤ (2 * R) ^ 4 := pow_le_pow_left₀ hh.le (by linarith) 4
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hα_le1 : α ≤ 1 := hα_le.trans (by norm_num)
  have hK_pos : 0 < K_loc := by positivity
  intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁
  let ν₀ := ((μ₀ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))
  let ν₁ := ((μ₁ : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))
  obtain ⟨q, hq_coup, hq_gap⟩ := intervalMMS_quantile_gap_le_tv hR_pos ν₀ ν₁ hac₀ hac₁
  obtain ⟨q_geo, hq_geo, γ, hγ_geod, hγ_props⟩ :=
    (TauCeti.MetricMeasureSpace.curvatureDimension_iff.mp hCD) hac₀ hac₁ hb₀ hb₁
  refine ⟨q, hq_coup, fun t ht ↦ ?_⟩
  let ν_geo := ((γ t : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))
  obtain ⟨hγ_ac, _, hS_geo⟩ := hγ_props t ht
  let η_m : Measure (IntervalCarrier R) := ENNReal.ofReal (1 - α) • ν_geo + ENNReal.ofReal α • m
  have hprob_η : IsProbabilityMeasure η_m := by
    refine ⟨?_⟩
    simp only [η_m, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hα_le1) hα_pos.le, sub_add_cancel, ENNReal.ofReal_one]
  let η_prob : ProbabilityMeasure (IntervalCarrier R) := ⟨η_m, hprob_η⟩
  let η : TauCeti.WassersteinSpace 2 (IntervalCarrier R) :=
    TauCeti.WassersteinSpace.mk η_prob
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded ⟨0, ⟨by linarith, by linarith⟩⟩
        BoundedSpace.bounded_univ (.of_forall mem_univ))
  have hη_coe : ((η : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) =
    η_m :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk η_prob _)
  let m_prob : ProbabilityMeasure (IntervalCarrier R) := ⟨m, hprob_m⟩
  let μ_ref : TauCeti.WassersteinSpace 2 (IntervalCarrier R) :=
    TauCeti.WassersteinSpace.mk m_prob
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded ⟨0, ⟨by linarith, by linarith⟩⟩
        BoundedSpace.bounded_univ (.of_forall mem_univ))
  have hD_pt : ∀ x y : IntervalCarrier R, dist x y ≤ 2 * R := fun x y ↦ by
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    exact ⟨by linarith [x.2.1, y.2.2], by linarith [x.2.2, y.2.1]⟩
  have hdist_mix : dist (γ t) η ≤ h ^ 2 / (4 * R) := by
    have hη_coe' : ((η : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) =
        ENNReal.ofReal (1 - α) •
          ((γ t : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) +
        ENNReal.ofReal α •
          ((μ_ref : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) :=
      hη_coe.trans (by
        have hμ_ref_coe : ((μ_ref : ProbabilityMeasure (IntervalCarrier R)) :
            Measure (IntervalCarrier R)) = m :=
          congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk m_prob _)
        rw [hμ_ref_coe])
    have h1 :=
      dist_mix_le_sqrt_mul_diam (γ t) μ_ref (by linarith) hD_pt ⟨hα_pos.le, hα_le1⟩ η hη_coe'
    have hsqrt_eq : Real.sqrt α * (2 * R) = h ^ 2 / (4 * R) := by
      dsimp [α]
      rw [show h ^ 4 / (64 * R ^ 4) = (h ^ 2 / (8 * R ^ 2)) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
      field_simp; ring
    rwa [hsqrt_eq] at h1
  have hdiam01 : dist μ₀ μ₁ ≤ 2 * R := by
    let q_ind := ν₀.prod ν₁
    have hq_ind : TauCeti.IsCoupling q_ind ν₀ ν₁ := TauCeti.isCoupling_prod ν₀ ν₁
    have hW : TauCeti.wassersteinEDist 2 ν₀ ν₁ ≤
        (∫⁻ p, edist p.1 p.2 ^ (2 : ℝ) ∂q_ind) ^ (1 / 2 : ℝ) := by
      have hle := TauCeti.wassersteinEDist_le hq_ind 2
      refine hle.trans_eq ?_
      rw [TauCeti.eLpNorm_eq_lintegral_rpow two_ne_zero ENNReal.ofNat_ne_top
        measurable_edist.aemeasurable]
      simp only [ENNReal.toReal_ofNat, one_div]
    have hle : ∫⁻ p : IntervalCarrier R × IntervalCarrier R, edist p.1 p.2 ^ (2 : ℝ) ∂q_ind ≤
        ENNReal.ofReal ((2 * R) ^ 2) := by
      calc ∫⁻ p, edist p.1 p.2 ^ (2 : ℝ) ∂q_ind
          ≤ ∫⁻ _, ENNReal.ofReal ((2 * R) ^ 2) ∂q_ind := lintegral_mono fun p ↦ by
              rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two]
              exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg (hD_pt p.1 p.2) 2)
        _ = ENNReal.ofReal ((2 * R) ^ 2) := by simp
    have hW_ed : TauCeti.wassersteinEDist 2 ν₀ ν₁ ≤ ENNReal.ofReal (2 * R) := by
      refine hW.trans ((ENNReal.rpow_le_rpow hle (by positivity)).trans_eq ?_)
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
        ← Real.sqrt_eq_rpow, Real.sqrt_sq (by linarith)]
    have hed_le : edist μ₀ μ₁ ≤ ENNReal.ofReal (2 * R) := by
      rw [TauCeti.WassersteinSpace.edist_def]
      exact hW_ed
    exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp (edist_dist μ₀ μ₁ ▸ hed_le)
  have hstrong : IsStrongRoughIntermediate h μ₀ μ₁ t η := by
    have hd0 := hγ_geod.dist_eq 0 ⟨le_rfl, zero_le_one⟩ t ht
    have hd1 := hγ_geod.dist_eq t ht 1 ⟨zero_le_one, le_rfl⟩
    rw [hγ_geod.source] at hd0
    rw [hγ_geod.target] at hd1
    have h0_eq : dist μ₀ (γ t) = t * dist μ₀ μ₁ := by
      simpa [TauCeti.WassersteinSpace.dist_def, zero_sub, abs_neg, abs_of_nonneg ht.1] using hd0
    have h1_eq : dist (γ t) μ₁ = (1 - t) * dist μ₀ μ₁ := by
      simpa [TauCeti.WassersteinSpace.dist_def, abs_of_nonpos (sub_nonpos.mpr ht.2)] using hd1
    set ε := h ^ 2 / (4 * R)
    have ht0 : dist μ₀ η ≤ t * dist μ₀ μ₁ + ε :=
      (dist_triangle μ₀ (γ t) η).trans (by linarith)
    have ht1 : dist η μ₁ ≤ (1 - t) * dist μ₀ μ₁ + ε :=
      (dist_triangle η (γ t) μ₁).trans (by rw [dist_comm η (γ t)]; linarith)
    have hsq0 : dist μ₀ η ^ 2 ≤ (t * dist μ₀ μ₁ + ε) ^ 2 := pow_le_pow_left₀ dist_nonneg ht0 2
    have hsq1 : dist η μ₁ ^ 2 ≤ ((1 - t) * dist μ₀ μ₁ + ε) ^ 2 := pow_le_pow_left₀ dist_nonneg ht1 2
    have hlin : (1 - t) * (t * dist μ₀ μ₁ + ε) ^ 2 + t * ((1 - t) * dist μ₀ μ₁ + ε) ^ 2 =
        t * (1 - t) * dist μ₀ μ₁ ^ 2 + 4 * ε * t * (1 - t) * dist μ₀ μ₁ + ε ^ 2 := by ring
    have h4t : 4 * t * (1 - t) ≤ 1 := by nlinarith [sq_nonneg (2 * t - 1)]
    have hprod_bd : 4 * ε * t * (1 - t) * dist μ₀ μ₁ ≤ h ^ 2 / 2 := by
      have h1 : (4 * t * (1 - t)) * dist μ₀ μ₁ ≤ 1 * (2 * R) :=
        mul_le_mul h4t hdiam01 dist_nonneg zero_le_one
      have h2 : ε * ((4 * t * (1 - t)) * dist μ₀ μ₁) ≤ ε * (2 * R) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h3 : ε * (2 * R) = h ^ 2 / 2 := by dsimp [ε]; field_simp; ring
      rw [mul_left_comm] at h2
      linarith
    have heps_bd : ε ^ 2 ≤ h ^ 2 / 4 := by
      dsimp [ε]
      have hsub : h ^ 2 / (4 * R ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      calc (h ^ 2 / (4 * R)) ^ 2 = (h ^ 2 / 4) * (h ^ 2 / (4 * R ^ 2)) := by ring
        _ ≤ (h ^ 2 / 4) * 1 := mul_le_mul_of_nonneg_left hsub (by positivity)
        _ = h ^ 2 / 4 := mul_one _
    dsimp [IsStrongRoughIntermediate]
    calc (1 - t) * dist μ₀ η ^ 2 + t * dist η μ₁ ^ 2
        ≤ (1 - t) * (t * dist μ₀ μ₁ + ε) ^ 2 + t * ((1 - t) * dist μ₀ μ₁ + ε) ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hsq0 (sub_nonneg.mpr ht.2))
            (mul_le_mul_of_nonneg_left hsq1 ht.1)
      _ = t * (1 - t) * dist μ₀ μ₁ ^ 2 + 4 * ε * t * (1 - t) * dist μ₀ μ₁ + ε ^ 2 := hlin
      _ ≤ t * (1 - t) * dist μ₀ μ₁ ^ 2 + h ^ 2 / 2 + h ^ 2 / 4 :=
          add_le_add (add_le_add le_rfl hprod_bd) heps_bd
      _ ≤ t * (1 - t) * dist μ₀ μ₁ ^ 2 + h ^ 2 := by linarith [sq_nonneg h]
  have hac_η : ((η : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) ≪ m :=
    by
    rw [hη_coe]; exact (hγ_ac.smul_left _).add_left (Measure.AbsolutelyContinuous.rfl.smul_left _)
  refine ⟨η, hac_η, BoundedSpace.bounded_univ.subset (Set.subset_univ _), hstrong, fun N' hN' ↦ ?_⟩
  have hN'2 : 2 ≤ N' := hN.trans hN'
  have hN'_gt1 : 1 < N' := by linarith
  have hN'_pos : 0 < N' := by linarith
  have hSm_eq : TauCeti.renyiEntropy N' m m = (-1 : EReal) := by
    have h1 := TauCeti.renyiEntropy_smul_restrict (N := N') (m := m) MeasurableSet.univ (by simp)
      (measure_ne_top m _)
    simpa [Measure.restrict_univ, measure_univ] using h1
  have hS_mix : TauCeti.renyiEntropy N' m
        ((η : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) ≤
      ((1 - α : ℝ) : EReal) * (((1 - t : ℝ) : EReal) * TauCeti.renyiEntropy N' m ν₀ +
        ((t : ℝ) : EReal) * TauCeti.renyiEntropy N' m ν₁) +
      ((α : ℝ) : EReal) * (-1 : EReal) := by
    have hm1 := renyiEntropy_mix_le m hγ_ac Measure.AbsolutelyContinuous.rfl hN'_gt1
      ⟨hα_pos.le, hα_le1⟩ hη_coe
    rw [hSm_eq] at hm1
    have hS0 := hS_geo N' (by linarith)
    have hl := lintegral_distortionTau_zero_eq (m := m) hq_geo.toIsCoupling 0 N' t
    simp_rw [TauCeti.distortionTau_zero_left] at hl
    have hzero : -((∫⁻ z, (TauCeti.distortionTau 0 N' (1 - t) (dist z.1 z.2) *
            ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
          TauCeti.distortionTau 0 N' t (dist z.1 z.2) *
            ν₁.rnDeriv m z.2 ^ (-N'⁻¹)) ∂q_geo : ℝ≥0∞) : EReal) =
        ((1 - t : ℝ) : EReal) * TauCeti.renyiEntropy N' m ν₀ +
        ((t : ℝ) : EReal) * TauCeti.renyiEntropy N' m ν₁ := by
      have : ν₀.HaveLebesgueDecomposition m := Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
      have : ν₁.HaveLebesgueDecomposition m := Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
      simp_rw [TauCeti.distortionTau_zero_left]
      rw [hl, TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'_pos hac₀,
        TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'_pos hac₁,
        EReal.neg_coe_ennreal_ofReal_mul_add_ofReal_mul (sub_nonneg.mpr ht.2) ht.1]
    have hS0' : TauCeti.renyiEntropy N' m ν_geo ≤
        -((∫⁻ z, (TauCeti.distortionTau 0 N' (1 - t) (dist z.1 z.2) *
            ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
          TauCeti.distortionTau 0 N' t (dist z.1 z.2) *
            ν₁.rnDeriv m z.2 ^ (-N'⁻¹)) ∂q_geo : ℝ≥0∞) : EReal) := hS0
    have hm1' : ((1 - α : ℝ) : EReal) * TauCeti.renyiEntropy N' m ν_geo +
          ((α : ℝ) : EReal) * (-1 : EReal) ≤
        ((1 - α : ℝ) : EReal) * (((1 - t : ℝ) : EReal) * TauCeti.renyiEntropy N' m ν₀ +
          ((t : ℝ) : EReal) * TauCeti.renyiEntropy N' m ν₁) +
          ((α : ℝ) : EReal) * (-1 : EReal) :=
      add_le_add (mul_le_mul_of_nonneg_left (hS0'.trans_eq hzero)
        (EReal.coe_nonneg.mpr (sub_nonneg.mpr hα_le1))) le_rfl
    exact hm1.trans hm1'
  have hS_lb (ν : Measure (IntervalCarrier R)) [IsProbabilityMeasure ν] :
      (-1 : EReal) ≤ TauCeti.renyiEntropy N' m ν := by
    have h1 := TauCeti.neg_rpow_mul_rpow_le_renyiEntropy (N := N') (m := m) (μ := ν)
      (by linarith) (A := Set.univ) (by simp)
    simpa [measure_univ] using h1
  have hS₀_nt : TauCeti.renyiEntropy N' m ν₀ ≠ ⊤ ∧ TauCeti.renyiEntropy N' m ν₀ ≠ ⊥ :=
    ⟨TauCeti.renyiEntropy_ne_top, TauCeti.renyiEntropy_ne_bot (by linarith)⟩
  have hS₁_nt : TauCeti.renyiEntropy N' m ν₁ ≠ ⊤ ∧ TauCeti.renyiEntropy N' m ν₁ ≠ ⊥ :=
    ⟨TauCeti.renyiEntropy_ne_top, TauCeti.renyiEntropy_ne_bot (by linarith)⟩
  set δ₀ : ℝ := (1 / 2 : ℝ) * ∫ x, |(ν₀.rnDeriv m x).toReal - 1| ∂m
  set δ₁ : ℝ := (1 / 2 : ℝ) * ∫ x, |(ν₁.rnDeriv m x).toReal - 1| ∂m
  by_cases hcase : δ₀ + δ₁ ≤ h / (2 * R)
  · have hae_zero : ∀ᵐ z ∂q, roughTheta K_loc h (dist z.1 z.2) = 0 := by
      filter_upwards [hq_gap] with z hz
      have hle_h : dist z.1 z.2 ≤ h := hz.trans (by
        have := mul_le_mul_of_nonneg_left hcase (by linarith : 0 ≤ 2 * R)
        rwa [mul_div_cancel₀ _ (by linarith : (2 * R) ≠ 0)] at this)
      simp [roughTheta, hK_pos.le, hle_h]
    have hRHS_eq : -((∫⁻ z, (TauCeti.distortionTau K_loc N' (1 -
      t) (roughTheta K_loc h (dist z.1 z.2)) *
            ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
          TauCeti.distortionTau K_loc N' t (roughTheta K_loc h (dist z.1 z.2)) *
            ν₁.rnDeriv m z.2 ^ (-N'⁻¹)) ∂q : ℝ≥0∞) : EReal) =
        ((1 - t : ℝ) : EReal) * TauCeti.renyiEntropy N' m ν₀ +
        ((t : ℝ) : EReal) * TauCeti.renyiEntropy N' m ν₁ := by
      have : ν₀.HaveLebesgueDecomposition m := Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
      have : ν₁.HaveLebesgueDecomposition m := Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
      have hl_eq : (∫⁻ z, (TauCeti.distortionTau K_loc N' (1 -
        t) (roughTheta K_loc h (dist z.1 z.2)) *
              ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
            TauCeti.distortionTau K_loc N' t (roughTheta K_loc h (dist z.1 z.2)) *
              ν₁.rnDeriv m z.2 ^ (-N'⁻¹)) ∂q) =
          ∫⁻ z, (ENNReal.ofReal (1 - t) * ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
            ENNReal.ofReal t * ν₁.rnDeriv m z.2 ^ (-N'⁻¹)) ∂q := by
        refine lintegral_congr_ae (hae_zero.mono fun z hz ↦ ?_)
        simp [hz]
      have hl := lintegral_distortionTau_zero_eq (m := m) hq_coup 0 N' t
      simp_rw [TauCeti.distortionTau_zero_left] at hl
      rw [hl_eq, hl, TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'_pos hac₀,
        TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'_pos hac₁,
        EReal.neg_coe_ennreal_ofReal_mul_add_ofReal_mul (sub_nonneg.mpr ht.2) ht.1]
    rw [hRHS_eq]
    have hS_mix_case : ((1 - α : ℝ) : EReal) * (((1 -
      t : ℝ) : EReal) * TauCeti.renyiEntropy N' m ν₀ +
          ((t : ℝ) : EReal) * TauCeti.renyiEntropy N' m ν₁) +
          ((α : ℝ) : EReal) * ((-1 : ℝ) : EReal) ≤
        ((1 - t : ℝ) : EReal) * TauCeti.renyiEntropy N' m ν₀ +
          ((t : ℝ) : EReal) * TauCeti.renyiEntropy N' m ν₁ := by
      have hs0_ge := hS_lb ν₀
      have hs1_ge := hS_lb ν₁
      rw [← EReal.coe_toReal hS₀_nt.1 hS₀_nt.2, show (-1 : EReal) = ((-1 : ℝ) : EReal) from rfl,
        EReal.coe_le_coe_iff] at hs0_ge
      rw [← EReal.coe_toReal hS₁_nt.1 hS₁_nt.2, show (-1 : EReal) = ((-1 : ℝ) : EReal) from rfl,
        EReal.coe_le_coe_iff] at hs1_ge
      have hlhs : ((1 - α : ℝ) : EReal) * (((1 - t : ℝ) : EReal) *
            ((TauCeti.renyiEntropy N' m ν₀).toReal : EReal) +
            ((t : ℝ) : EReal) * ((TauCeti.renyiEntropy N' m ν₁).toReal : EReal)) +
            ((α : ℝ) : EReal) * ((-1 : ℝ) : EReal) =
          (((1 - α) * ((1 - t) * (TauCeti.renyiEntropy N' m ν₀).toReal +
            t * (TauCeti.renyiEntropy N' m ν₁).toReal) + α * (-1 : ℝ) : ℝ) : EReal) := by
        push_cast; rfl
      have hrhs : ((1 - t : ℝ) : EReal) * ((TauCeti.renyiEntropy N' m ν₀).toReal : EReal) +
            ((t : ℝ) : EReal) * ((TauCeti.renyiEntropy N' m ν₁).toReal : EReal) =
          (((1 - t) * (TauCeti.renyiEntropy N' m ν₀).toReal +
            t * (TauCeti.renyiEntropy N' m ν₁).toReal : ℝ) : EReal) := by
        push_cast; rfl
      rw [← EReal.coe_toReal hS₀_nt.1 hS₀_nt.2, ← EReal.coe_toReal hS₁_nt.1 hS₁_nt.2,
        hlhs, hrhs, EReal.coe_le_coe_iff]
      have h_id : (1 - α) * ((1 - t) * (TauCeti.renyiEntropy N' m ν₀).toReal +
            t * (TauCeti.renyiEntropy N' m ν₁).toReal) + α * (-1 : ℝ) =
          ((1 - t) * (TauCeti.renyiEntropy N' m ν₀).toReal +
            t * (TauCeti.renyiEntropy N' m ν₁).toReal) -
          α * ((1 - t) * (1 + (TauCeti.renyiEntropy N' m ν₀).toReal) +
            t * (1 + (TauCeti.renyiEntropy N' m ν₁).toReal)) := by ring
      have h_nn : 0 ≤ α * ((1 - t) * (1 + (TauCeti.renyiEntropy N' m ν₀).toReal) +
            t * (1 + (TauCeti.renyiEntropy N' m ν₁).toReal)) :=
        mul_nonneg hα_pos.le (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (by linarith))
          (mul_nonneg ht.1 (by linarith)))
      linarith [h_id, h_nn]
    exact hS_mix.trans hS_mix_case
  · push Not at hcase
    have h_one_tv' : t * (1 - t) * (h ^ 2 / (16 * R ^ 2 * N')) ≤
        (1 - t) * (1 + (TauCeti.renyiEntropy N' m ν₀).toReal) +
          t * (1 + (TauCeti.renyiEntropy N' m ν₁).toReal) := by
      have h0_tv := intervalMMS_one_add_renyi_ge_tv_sq m ν₀ hac₀ hN'2
      have h1_tv := intervalMMS_one_add_renyi_ge_tv_sq m ν₁ hac₁ hN'2
      rw [← EReal.coe_toReal hS₀_nt.1 hS₀_nt.2, ← EReal.coe_one, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at h0_tv
      rw [← EReal.coe_toReal hS₁_nt.1 hS₁_nt.2, ← EReal.coe_one, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at h1_tv
      have h0_nn : 0 ≤ 1 + (TauCeti.renyiEntropy N' m ν₀).toReal :=
        le_trans (by positivity) h0_tv
      have h1_nn : 0 ≤ 1 + (TauCeti.renyiEntropy N' m ν₁).toReal :=
        le_trans (by positivity) h1_tv
      rcases le_or_gt (h / (4 * R)) δ₀ with hδ₀ | hδ₀_lt
      · have h_ge : h ^ 2 / (16 * R ^ 2 * N') ≤ δ₀ ^ 2 / N' := by
          have : (h / (4 * R)) ^ 2 ≤ δ₀ ^ 2 := pow_le_pow_left₀ (by positivity) hδ₀ 2
          calc h ^ 2 / (16 * R ^ 2 * N') = (h / (4 * R)) ^ 2 / N' := by ring
            _ ≤ δ₀ ^ 2 / N' := div_le_div_of_nonneg_right this hN'_pos.le
        have ht_le : t * (1 - t) ≤ 1 - t := by nlinarith [ht.1, ht.2]
        calc t * (1 - t) * (h ^ 2 / (16 * R ^ 2 * N'))
            ≤ (1 - t) * (h ^ 2 / (16 * R ^ 2 * N')) :=
              mul_le_mul_of_nonneg_right ht_le (by positivity)
          _ ≤ (1 - t) * (1 + (TauCeti.renyiEntropy N' m ν₀).toReal) :=
              mul_le_mul_of_nonneg_left (h_ge.trans h0_tv) (sub_nonneg.mpr ht.2)
          _ ≤ _ := le_add_of_nonneg_right (mul_nonneg ht.1 h1_nn)
      · have h_half : h / (2 * R) = h / (4 * R) + h / (4 * R) := by ring
        have hδ₁ : h / (4 * R) ≤ δ₁ := by linarith [hcase, h_half, hδ₀_lt]
        have h_ge : h ^ 2 / (16 * R ^ 2 * N') ≤ δ₁ ^ 2 / N' := by
          have : (h / (4 * R)) ^ 2 ≤ δ₁ ^ 2 := pow_le_pow_left₀ (by positivity) hδ₁ 2
          calc h ^ 2 / (16 * R ^ 2 * N') = (h / (4 * R)) ^ 2 / N' := by ring
            _ ≤ δ₁ ^ 2 / N' := div_le_div_of_nonneg_right this hN'_pos.le
        have ht_le : t * (1 - t) ≤ t := by nlinarith [ht.1, ht.2]
        calc t * (1 - t) * (h ^ 2 / (16 * R ^ 2 * N'))
            ≤ t * (h ^ 2 / (16 * R ^ 2 * N')) :=
              mul_le_mul_of_nonneg_right ht_le (by positivity)
          _ ≤ t * (1 + (TauCeti.renyiEntropy N' m ν₁).toReal) :=
              mul_le_mul_of_nonneg_left (h_ge.trans h1_tv) ht.1
          _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr ht.2) h0_nn)
    have hθ_bd : ∀ z : IntervalCarrier R × IntervalCarrier R,
        roughTheta K_loc h (dist z.1 z.2) ≤ 2 * R := fun z ↦ by
      simp only [roughTheta, ite_eq_left hK_pos.le]
      exact max_le (by linarith [hD_pt z.1 z.2]) (by linarith)
    have hθ_nn : ∀ z : IntervalCarrier R × IntervalCarrier R,
        0 ≤ roughTheta K_loc h (dist z.1 z.2) := fun z ↦ by
      simp only [roughTheta, ite_eq_left hK_pos.le]; exact le_max_right _ _
    have hsmall : ∀ z : IntervalCarrier R × IntervalCarrier R,
        K_loc * roughTheta K_loc h (dist z.1 z.2) ^ 2 / (N' - 1) ≤ (Real.pi / 2) ^ 2 := fun z ↦ by
      have h1 : K_loc * roughTheta K_loc h (dist z.1 z.2) ^ 2 ≤ K_loc * (2 * R) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hθ_nn z) (hθ_bd z) 2) hK_pos.le
      have h2 : K_loc * (2 * R) ^ 2 / (N' - 1) ≤ K_loc * (2 * R) ^ 2 :=
        div_le_self (by positivity) (by linarith)
      have h3 : K_loc * (2 * R) ^ 2 ≤ (Real.pi / 2) ^ 2 := by
        dsimp [K_loc]
        have hh2R : h ^ 6 ≤ (2 * R) ^ 6 := pow_le_pow_left₀ hh.le (by linarith) 6
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        calc 3 * h ^ 6 / (16384 * Real.pi * R ^ 8) * (2 * R) ^ 2
            ≤ 3 * (2 * R) ^ 6 / (16384 * Real.pi * R ^ 8) * (2 * R) ^ 2 := by gcongr
          _ = 3 / (64 * Real.pi) := by field_simp; ring
          _ ≤ 3 / (64 * 3) := by gcongr
          _ ≤ (3 / 2) ^ 2 := by norm_num
          _ ≤ (Real.pi / 2) ^ 2 := by gcongr
      exact (div_le_div_of_nonneg_right h1 (by linarith)).trans (h2.trans h3)
    set ε_k : ℝ := 1 / (2 * N') * t * (1 - t) * K_loc * (2 * R) ^ 2
    have hτ_ub (z : IntervalCarrier R × IntervalCarrier R) :
        TauCeti.distortionTau K_loc N' (1 - t) (roughTheta K_loc h (dist z.1 z.2)) ≤
            ENNReal.ofReal ((1 - t) + ε_k) ∧
          TauCeti.distortionTau K_loc N' t (roughTheta K_loc h (dist z.1 z.2)) ≤
            ENNReal.ofReal (t + ε_k) := by
      have hsq_le : roughTheta K_loc h (dist z.1 z.2) ^ 2 ≤ (2 * R) ^ 2 :=
        pow_le_pow_left₀ (hθ_nn z) (hθ_bd z) 2
      constructor
      · refine (distortionTau_sub_le_half_div_N hK_pos hN'_gt1 ⟨sub_nonneg.mpr ht.2, sub_le_self _
      ht.1⟩
          (hsmall z)).trans (ENNReal.ofReal_le_ofReal ?_)
        have hmul : 1 / (2 * N') * (1 - t) * (1 - (1 - t)) * K_loc *
            roughTheta K_loc h (dist z.1 z.2) ^ 2 ≤ ε_k := by
          dsimp [ε_k]
          rw [show 1 - (1 - t) = t by ring,
            show 1 / (2 * N') * (1 - t) * t * K_loc = 1 / (2 * N') * t * (1 - t) * K_loc by ring]
          exact mul_le_mul_of_nonneg_left hsq_le (by positivity [ht.1, sub_nonneg.mpr ht.2])
        linarith
      · refine (distortionTau_sub_le_half_div_N hK_pos hN'_gt1 ht (hsmall z)).trans
          (ENNReal.ofReal_le_ofReal ?_)
        have hmul : 1 / (2 * N') * t * (1 - t) * K_loc *
            roughTheta K_loc h (dist z.1 z.2) ^ 2 ≤ ε_k := by
          dsimp [ε_k]
          exact mul_le_mul_of_nonneg_left hsq_le (by positivity [ht.1, sub_nonneg.mpr ht.2])
        linarith
    have hrpow_le_one (ν : Measure (IntervalCarrier R)) [IsProbabilityMeasure ν] (hν : ν ≪ m) :
        ∫⁻ x, ν.rnDeriv m x ^ (-N'⁻¹) ∂ν ≤ 1 := by
      have h1 : -((∫⁻ x, ν.rnDeriv m x ^ (-N'⁻¹) ∂ν : ℝ≥0∞) : EReal) =
          TauCeti.renyiEntropy N' m ν :=
        (TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'_pos hν).symm
      have h2 := hS_lb ν
      rw [← h1, show (-1 : EReal) = -((1 : ℝ≥0∞) : EReal) from rfl,
        EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff] at h2
      exact h2
    have hRHS_ub : ∫⁻ z, (TauCeti.distortionTau K_loc N' (1 -
      t) (roughTheta K_loc h (dist z.1 z.2)) *
            ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
          TauCeti.distortionTau K_loc N' t (roughTheta K_loc h (dist z.1 z.2)) *
            ν₁.rnDeriv m z.2 ^ (-N'⁻¹)) ∂q ≤
        (∫⁻ z, (ENNReal.ofReal (1 - t) * ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
            ENNReal.ofReal t * ν₁.rnDeriv m z.2 ^ (-N'⁻¹)) ∂q) +
          ENNReal.ofReal (2 * ε_k) := by
      have hpt_le : ∀ z : IntervalCarrier R × IntervalCarrier R,
          TauCeti.distortionTau K_loc N' (1 - t) (roughTheta K_loc h (dist z.1 z.2)) *
              ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
            TauCeti.distortionTau K_loc N' t (roughTheta K_loc h (dist z.1 z.2)) *
              ν₁.rnDeriv m z.2 ^ (-N'⁻¹) ≤
          (ENNReal.ofReal (1 - t) * ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
            ENNReal.ofReal t * ν₁.rnDeriv m z.2 ^ (-N'⁻¹)) +
          (ENNReal.ofReal ε_k * ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
            ENNReal.ofReal ε_k * ν₁.rnDeriv m z.2 ^ (-N'⁻¹)) := fun z ↦ by
        have hε_nn : 0 ≤ ε_k := by dsimp [ε_k]; positivity [ht.1, ht.2]
        have h1 : TauCeti.distortionTau K_loc N' (1 - t) (roughTheta K_loc h (dist z.1 z.2)) ≤
            ENNReal.ofReal (1 - t) + ENNReal.ofReal ε_k :=
          (hτ_ub z).1.trans_eq (ENNReal.ofReal_add (sub_nonneg.mpr ht.2) hε_nn)
        have h2 : TauCeti.distortionTau K_loc N' t (roughTheta K_loc h (dist z.1 z.2)) ≤
            ENNReal.ofReal t + ENNReal.ofReal ε_k :=
          (hτ_ub z).2.trans_eq (ENNReal.ofReal_add ht.1 hε_nn)
        calc _ ≤ (ENNReal.ofReal (1 - t) + ENNReal.ofReal ε_k) * ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
              (ENNReal.ofReal t + ENNReal.ofReal ε_k) * ν₁.rnDeriv m z.2 ^ (-N'⁻¹) :=
                add_le_add (mul_le_mul_of_nonneg_right h1 bot_le)
                  (mul_le_mul_of_nonneg_right h2 bot_le)
          _ = _ := by ring
      have hlint_eps : ∫⁻ z, (ENNReal.ofReal ε_k * ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
            ENNReal.ofReal ε_k * ν₁.rnDeriv m z.2 ^ (-N'⁻¹)) ∂q ≤ ENNReal.ofReal (2 * ε_k) := by
        let f₀ : IntervalCarrier R × IntervalCarrier R → ℝ≥0∞ :=
          fun w ↦ ENNReal.ofReal ε_k * ν₀.rnDeriv m w.1 ^ (-N'⁻¹)
        let f₁ : IntervalCarrier R × IntervalCarrier R → ℝ≥0∞ :=
          fun w ↦ ENNReal.ofReal ε_k * ν₁.rnDeriv m w.2 ^ (-N'⁻¹)
        have hf₀ : Measurable f₀ :=
          ((Measure.measurable_rnDeriv ν₀ m).comp measurable_fst |>.pow_const _).const_mul _
        have h0_eq : ∫⁻ z, f₀ z ∂q = ENNReal.ofReal ε_k * ∫⁻ x, ν₀.rnDeriv m x ^ (-N'⁻¹) ∂ν₀ := by
          calc ∫⁻ z, f₀ z ∂q
              = ENNReal.ofReal ε_k * ∫⁻ z, ν₀.rnDeriv m z.1 ^ (-N'⁻¹) ∂q :=
                lintegral_const_mul _
                  (Measurable.pow_const ((Measure.measurable_rnDeriv ν₀ m).comp measurable_fst) _)
            _ = ENNReal.ofReal ε_k * ∫⁻ x, ν₀.rnDeriv m x ^ (-N'⁻¹) ∂q.fst := by
                congr 1
                exact (lintegral_map ((Measure.measurable_rnDeriv ν₀ m).pow_const _)
                  measurable_fst).symm
            _ = ENNReal.ofReal ε_k * ∫⁻ x, ν₀.rnDeriv m x ^ (-N'⁻¹) ∂ν₀ := by rw [hq_coup.fst_eq]
        have h1_eq : ∫⁻ z, f₁ z ∂q = ENNReal.ofReal ε_k * ∫⁻ y, ν₁.rnDeriv m y ^ (-N'⁻¹) ∂ν₁ := by
          calc ∫⁻ z, f₁ z ∂q
              = ENNReal.ofReal ε_k * ∫⁻ z, ν₁.rnDeriv m z.2 ^ (-N'⁻¹) ∂q :=
                lintegral_const_mul _
                  (Measurable.pow_const ((Measure.measurable_rnDeriv ν₁ m).comp measurable_snd) _)
            _ = ENNReal.ofReal ε_k * ∫⁻ y, ν₁.rnDeriv m y ^ (-N'⁻¹) ∂q.snd := by
                congr 1
                exact (lintegral_map ((Measure.measurable_rnDeriv ν₁ m).pow_const _)
                  measurable_snd).symm
            _ = ENNReal.ofReal ε_k * ∫⁻ y, ν₁.rnDeriv m y ^ (-N'⁻¹) ∂ν₁ := by rw [hq_coup.snd_eq]
        calc ∫⁻ z, (ENNReal.ofReal ε_k * ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
              ENNReal.ofReal ε_k * ν₁.rnDeriv m z.2 ^ (-N'⁻¹)) ∂q
            = ∫⁻ z, (f₀ + f₁) z ∂q := rfl
          _ = ∫⁻ z, f₀ z ∂q + ∫⁻ z, f₁ z ∂q := lintegral_add_left hf₀ f₁
          _ = ENNReal.ofReal ε_k * ∫⁻ x, ν₀.rnDeriv m x ^ (-N'⁻¹) ∂ν₀ +
                ENNReal.ofReal ε_k * ∫⁻ y, ν₁.rnDeriv m y ^ (-N'⁻¹) ∂ν₁ := by
              rw [h0_eq, h1_eq]
          _ ≤ ENNReal.ofReal ε_k * 1 + ENNReal.ofReal ε_k * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left (hrpow_le_one ν₀ hac₀) bot_le)
                (mul_le_mul_of_nonneg_left (hrpow_le_one ν₁ hac₁) bot_le)
          _ = ENNReal.ofReal (2 * ε_k) := by
              rw [mul_one, two_mul, ENNReal.ofReal_add (by dsimp [ε_k]; positivity [ht.1, ht.2])
                (by dsimp [ε_k]; positivity [ht.1, ht.2])]
      calc ∫⁻ z, _ ∂q
          ≤ ∫⁻ z, ((ENNReal.ofReal (1 - t) * ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
              ENNReal.ofReal t * ν₁.rnDeriv m z.2 ^ (-N'⁻¹)) +
              (ENNReal.ofReal ε_k * ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
              ENNReal.ofReal ε_k * ν₁.rnDeriv m z.2 ^ (-N'⁻¹))) ∂q := lintegral_mono hpt_le
        _ = (∫⁻ z, (ENNReal.ofReal (1 - t) * ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
              ENNReal.ofReal t * ν₁.rnDeriv m z.2 ^ (-N'⁻¹)) ∂q) +
            ∫⁻ z, (ENNReal.ofReal ε_k * ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
              ENNReal.ofReal ε_k * ν₁.rnDeriv m z.2 ^ (-N'⁻¹)) ∂q :=
            lintegral_add_left (by fun_prop) _
        _ ≤ _ := add_le_add le_rfl hlint_eps
    have hRHS_er : (((1 - t : ℝ) : EReal) * TauCeti.renyiEntropy N' m ν₀ +
          ((t : ℝ) : EReal) * TauCeti.renyiEntropy N' m ν₁ - ((2 * ε_k : ℝ) : EReal)) ≤
        -((∫⁻ z, (TauCeti.distortionTau K_loc N' (1 - t) (roughTheta K_loc h (dist z.1 z.2)) *
            ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
          TauCeti.distortionTau K_loc N' t (roughTheta K_loc h (dist z.1 z.2)) *
            ν₁.rnDeriv m z.2 ^ (-N'⁻¹)) ∂q : ℝ≥0∞) : EReal) := by
      have : ν₀.HaveLebesgueDecomposition m := Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
      have : ν₁.HaveLebesgueDecomposition m := Measure.haveLebesgueDecomposition_of_sigmaFinite _ _
      have h0 := EReal.neg_le_neg_iff.mpr (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hRHS_ub)
      have h_lin : -((∫⁻ z, (ENNReal.ofReal (1 - t) * ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
              ENNReal.ofReal t * ν₁.rnDeriv m z.2 ^ (-N'⁻¹)) ∂q : ℝ≥0∞) : EReal) =
          ((1 - t : ℝ) : EReal) * TauCeti.renyiEntropy N' m ν₀ +
          ((t : ℝ) : EReal) * TauCeti.renyiEntropy N' m ν₁ := by
        have hl := lintegral_distortionTau_zero_eq (m := m) hq_coup 0 N' t
        simp_rw [TauCeti.distortionTau_zero_left] at hl
        rw [hl, TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'_pos hac₀,
          TauCeti.renyiEntropy_eq_neg_lintegral_rpow_neg hN'_pos hac₁,
          EReal.neg_coe_ennreal_ofReal_mul_add_ofReal_mul (sub_nonneg.mpr ht.2) ht.1]
      refine le_trans ?_ h0
      rw [EReal.coe_ennreal_add, EReal.coe_ennreal_ofReal,
        max_eq_left (by dsimp [ε_k]; positivity [ht.1, ht.2]),
        EReal.neg_add (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _)), h_lin]
    have h_alg_real : ((1 - α : ℝ) : EReal) * (((1 - t : ℝ) : EReal) *
          ((TauCeti.renyiEntropy N' m ν₀).toReal : EReal) +
          ((t : ℝ) : EReal) * ((TauCeti.renyiEntropy N' m ν₁).toReal : EReal)) +
          ((α : ℝ) : EReal) * ((-1 : ℝ) : EReal) ≤
        ((1 - t : ℝ) : EReal) * ((TauCeti.renyiEntropy N' m ν₀).toReal : EReal) +
          ((t : ℝ) : EReal) * ((TauCeti.renyiEntropy N' m ν₁).toReal : EReal) -
          ((2 * ε_k : ℝ) : EReal) := by
      have hlhs : ((1 - α : ℝ) : EReal) * (((1 - t : ℝ) : EReal) *
            ((TauCeti.renyiEntropy N' m ν₀).toReal : EReal) +
            ((t : ℝ) : EReal) * ((TauCeti.renyiEntropy N' m ν₁).toReal : EReal)) +
            ((α : ℝ) : EReal) * ((-1 : ℝ) : EReal) =
          (((1 - α) * ((1 - t) * (TauCeti.renyiEntropy N' m ν₀).toReal +
            t * (TauCeti.renyiEntropy N' m ν₁).toReal) + α * (-1 : ℝ) : ℝ) : EReal) := by
        push_cast; rfl
      have hrhs : ((1 - t : ℝ) : EReal) * ((TauCeti.renyiEntropy N' m ν₀).toReal : EReal) +
            ((t : ℝ) : EReal) * ((TauCeti.renyiEntropy N' m ν₁).toReal : EReal) -
            ((2 * ε_k : ℝ) : EReal) =
          (((1 - t) * (TauCeti.renyiEntropy N' m ν₀).toReal +
            t * (TauCeti.renyiEntropy N' m ν₁).toReal - 2 * ε_k : ℝ) : EReal) := by
        push_cast; rfl
      rw [hlhs, hrhs, EReal.coe_le_coe_iff]
      exact intervalMMS_strong_roughCD_alg hh hR_pos hN'2 ht h_one_tv'
    have hS_mix' : TauCeti.renyiEntropy N' m
          ((η : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) ≤
        ((1 - α : ℝ) : EReal) * (((1 - t : ℝ) : EReal) *
          ((TauCeti.renyiEntropy N' m ν₀).toReal : EReal) +
          ((t : ℝ) : EReal) * ((TauCeti.renyiEntropy N' m ν₁).toReal : EReal)) +
          ((α : ℝ) : EReal) * ((-1 : ℝ) : EReal) := by
      rw [EReal.coe_toReal hS₀_nt.1 hS₀_nt.2, EReal.coe_toReal hS₁_nt.1 hS₁_nt.2]
      exact hS_mix
    have h_alg_er : ((1 - α : ℝ) : EReal) * (((1 - t : ℝ) : EReal) *
          ((TauCeti.renyiEntropy N' m ν₀).toReal : EReal) +
          ((t : ℝ) : EReal) * ((TauCeti.renyiEntropy N' m ν₁).toReal : EReal)) +
          ((α : ℝ) : EReal) * ((-1 : ℝ) : EReal) ≤
        ((1 - t : ℝ) : EReal) * TauCeti.renyiEntropy N' m ν₀ +
          ((t : ℝ) : EReal) * TauCeti.renyiEntropy N' m ν₁ - ((2 * ε_k : ℝ) : EReal) := by
      rw [← EReal.coe_toReal hS₀_nt.1 hS₀_nt.2, ← EReal.coe_toReal hS₁_nt.1 hS₁_nt.2]
      exact h_alg_real
    have hRHS_m : -((∫⁻ z, (TauCeti.distortionTau K_loc N' (1 -
      t) (roughTheta K_loc h (dist z.1 z.2)) *
            ν₀.rnDeriv m z.1 ^ (-N'⁻¹) +
          TauCeti.distortionTau K_loc N' t (roughTheta K_loc h (dist z.1 z.2)) *
            ν₁.rnDeriv m z.2 ^ (-N'⁻¹)) ∂q : ℝ≥0∞) : EReal) =
        -((∫⁻ z, (TauCeti.distortionTau K_loc N' (1 - t) (roughTheta K_loc h (dist z.1 z.2)) *
            ((μ₀ : ProbabilityMeasure (IntervalCarrier R)) :
              Measure (IntervalCarrier R)).rnDeriv (IntervalMMS R).reference z.1 ^ (-N'⁻¹) +
          TauCeti.distortionTau K_loc N' t (roughTheta K_loc h (dist z.1 z.2)) *
            ((μ₁ : ProbabilityMeasure (IntervalCarrier R)) :
              Measure (IntervalCarrier R)).rnDeriv (IntervalMMS R).reference z.2 ^ (-N'⁻¹))
          ∂q : ℝ≥0∞) : EReal) := rfl
    exact hS_mix'.trans (h_alg_er.trans (hRHS_er.trans_eq hRHS_m))

end FlatIntervalRoughCD

section LocalUnboundedExamples

open scoped Pointwise

/-! ### 4. Isometry Transfer, Circle Balls, Cycle Graphs, and `P_L` Prisms (Remark 5) -/

/-- Exact transport of `RoughCurv` across a measure-preserving isometry `e : X ≃ᵢ Y`. -/
-- tier: T2
theorem roughCurv_of_isometryEquiv {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
    [BorelSpace Y]
    {M₁ : TauCeti.MetricMeasureSpace X} {M₂ : TauCeti.MetricMeasureSpace Y}
    (e : X ≃ᵢ Y) (hmap : M₁.reference.map e = M₂.reference)
    {h K : ℝ} (hcurv : RoughCurv M₁ h K) : RoughCurv M₂ h K := by
  let E : HomotheticMMSEquiv M₁ M₂ 1 1 :=
    { equiv := e.toEquiv
      hr := one_pos
      hc := one_pos
      dist_map := fun x₁ x₂ ↦ by simp [e.dist_eq]
      reference_eq := by simpa using hmap.symm }
  let eProd := E.toMeasurableEquiv.prodCongr E.toMeasurableEquiv
  have hW_eq (μ₀ μ₁ : Measure X) :
      perturbedWassersteinSigned K h (μ₀.map E.equiv) (μ₁.map E.equiv) =
        perturbedWassersteinSigned K h μ₀ μ₁ := by
    have hplus : perturbedWassersteinEDistPlus h (μ₀.map E.equiv) (μ₁.map E.equiv) =
        perturbedWassersteinEDistPlus h μ₀ μ₁ := by
      apply le_antisymm
      · refine le_iInf₂ fun q hq ↦ ?_
        have hc : TauCeti.IsCoupling (q.map eProd) (μ₀.map E.equiv) (μ₁.map E.equiv) := by
          refine ⟨?_, ?_⟩
          · rw [Measure.fst, Measure.map_map measurable_fst eProd.measurable]
            exact (Measure.map_map E.measurable_equiv measurable_fst).symm.trans
              (congrArg (Measure.map E.equiv) hq.fst_eq)
          · rw [Measure.snd, Measure.map_map measurable_snd eProd.measurable]
            exact (Measure.map_map E.measurable_equiv measurable_snd).symm.trans
              (congrArg (Measure.map E.equiv) hq.snd_eq)
        refine (iInf₂_le (q.map eProd) hc).trans_eq ?_
        rw [MeasureTheory.lintegral_map_equiv _ eProd]
        congr 1; refine lintegral_congr fun z ↦ ?_
        have hd : dist (eProd z).1 (eProd z).2 = dist z.1 z.2 := by
          change dist (e z.1) (e z.2) = dist z.1 z.2
          exact e.dist_eq z.1 z.2
        simp [hd]
      · refine le_iInf₂ fun q' hq' ↦ ?_
        have hc : TauCeti.IsCoupling (q'.map eProd.symm) μ₀ μ₁ := by
          have hfst_s : (Prod.fst ∘ eProd.symm : Y × Y → X) = E.equiv.symm ∘ Prod.fst := rfl
          have hsnd_s : (Prod.snd ∘ eProd.symm : Y × Y → X) = E.equiv.symm ∘ Prod.snd := rfl
          have hid : (E.equiv.symm ∘ E.equiv : X → X) = id := funext E.equiv.symm_apply_apply
          refine ⟨?_, ?_⟩
          · rw [Measure.fst, Measure.map_map measurable_fst eProd.symm.measurable, hfst_s,
              ← Measure.map_map E.measurable_equiv_symm measurable_fst, ← Measure.fst, hq'.fst_eq,
              Measure.map_map E.measurable_equiv_symm E.measurable_equiv, hid, Measure.map_id]
          · rw [Measure.snd, Measure.map_map measurable_snd eProd.symm.measurable, hsnd_s,
              ← Measure.map_map E.measurable_equiv_symm measurable_snd, ← Measure.snd, hq'.snd_eq,
              Measure.map_map E.measurable_equiv_symm E.measurable_equiv, hid, Measure.map_id]
        refine (iInf₂_le (q'.map eProd.symm) hc).trans_eq ?_
        rw [MeasureTheory.lintegral_map_equiv _ eProd.symm]
        congr 1; refine lintegral_congr fun w ↦ ?_
        have hd : dist (eProd.symm w).1 (eProd.symm w).2 = dist w.1 w.2 := by
          change dist (e.symm w.1) (e.symm w.2) = dist w.1 w.2
          exact e.symm.dist_eq w.1 w.2
        simp [hd]
    have hminus : perturbedWassersteinEDistMinus h (μ₀.map E.equiv) (μ₁.map E.equiv) =
        perturbedWassersteinEDistMinus h μ₀ μ₁ := by
      apply le_antisymm
      · refine le_iInf₂ fun q hq ↦ ?_
        have hc : TauCeti.IsCoupling (q.map eProd) (μ₀.map E.equiv) (μ₁.map E.equiv) := by
          refine ⟨?_, ?_⟩
          · rw [Measure.fst, Measure.map_map measurable_fst eProd.measurable]
            exact (Measure.map_map E.measurable_equiv measurable_fst).symm.trans
              (congrArg (Measure.map E.equiv) hq.fst_eq)
          · rw [Measure.snd, Measure.map_map measurable_snd eProd.measurable]
            exact (Measure.map_map E.measurable_equiv measurable_snd).symm.trans
              (congrArg (Measure.map E.equiv) hq.snd_eq)
        refine (iInf₂_le (q.map eProd) hc).trans_eq ?_
        rw [MeasureTheory.lintegral_map_equiv _ eProd]
        congr 1; refine lintegral_congr fun z ↦ ?_
        have hd : dist (eProd z).1 (eProd z).2 = dist z.1 z.2 := by
          change dist (e z.1) (e z.2) = dist z.1 z.2
          exact e.dist_eq z.1 z.2
        simp [hd]
      · refine le_iInf₂ fun q' hq' ↦ ?_
        have hc : TauCeti.IsCoupling (q'.map eProd.symm) μ₀ μ₁ := by
          have hfst_s : (Prod.fst ∘ eProd.symm : Y × Y → X) = E.equiv.symm ∘ Prod.fst := rfl
          have hsnd_s : (Prod.snd ∘ eProd.symm : Y × Y → X) = E.equiv.symm ∘ Prod.snd := rfl
          have hid : (E.equiv.symm ∘ E.equiv : X → X) = id := funext E.equiv.symm_apply_apply
          refine ⟨?_, ?_⟩
          · rw [Measure.fst, Measure.map_map measurable_fst eProd.symm.measurable, hfst_s,
              ← Measure.map_map E.measurable_equiv_symm measurable_fst, ← Measure.fst, hq'.fst_eq,
              Measure.map_map E.measurable_equiv_symm E.measurable_equiv, hid, Measure.map_id]
          · rw [Measure.snd, Measure.map_map measurable_snd eProd.symm.measurable, hsnd_s,
              ← Measure.map_map E.measurable_equiv_symm measurable_snd, ← Measure.snd, hq'.snd_eq,
              Measure.map_map E.measurable_equiv_symm E.measurable_equiv, hid, Measure.map_id]
        refine (iInf₂_le (q'.map eProd.symm) hc).trans_eq ?_
        rw [MeasureTheory.lintegral_map_equiv _ eProd.symm]
        congr 1; refine lintegral_congr fun w ↦ ?_
        have hd : dist (eProd.symm w).1 (eProd.symm w).2 = dist w.1 w.2 := by
          change dist (e.symm w.1) (e.symm w.2) = dist w.1 w.2
          exact e.symm.dist_eq w.1 w.2
        simp [hd]
    unfold perturbedWassersteinSigned perturbedWassersteinPlus perturbedWassersteinMinus
    rw [hplus, hminus]
  intro ν₀ ν₁ hac₀ hac₁ hb₀ hb₁ hE₀ hE₁ t ht
  let μ₀ := E.symm.mapW2 ν₀
  let μ₁ := E.symm.mapW2 ν₁
  have hmap₀ : ((E.mapW2 μ₀ : ProbabilityMeasure Y) : Measure Y) =
      ((ν₀ : ProbabilityMeasure Y) : Measure Y) := by
    rw [E.coe_mapW2, E.symm.coe_mapW2, E.symm_equiv,
      Measure.map_map E.measurable_equiv E.measurable_equiv_symm]
    have hid : (E.equiv ∘ E.equiv.symm : Y → Y) = id := funext E.equiv.apply_symm_apply
    rw [hid, Measure.map_id]
  have hmap₁ : ((E.mapW2 μ₁ : ProbabilityMeasure Y) : Measure Y) =
      ((ν₁ : ProbabilityMeasure Y) : Measure Y) := by
    rw [E.coe_mapW2, E.symm.coe_mapW2, E.symm_equiv,
      Measure.map_map E.measurable_equiv E.measurable_equiv_symm]
    have hid : (E.equiv ∘ E.equiv.symm : Y → Y) = id := funext E.equiv.apply_symm_apply
    rw [hid, Measure.map_id]
  have hμ₀_map : ((μ₀ : ProbabilityMeasure X) : Measure X).map E.equiv =
      ((ν₀ : ProbabilityMeasure Y) : Measure Y) := by
    simpa [E.coe_mapW2] using hmap₀
  have hμ₁_map : ((μ₁ : ProbabilityMeasure X) : Measure X).map E.equiv =
      ((ν₁ : ProbabilityMeasure Y) : Measure Y) := by
    simpa [E.coe_mapW2] using hmap₁
  have hac_μ₀ : ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M₁.reference :=
    E.absCont_map_iff.mp (hμ₀_map.symm ▸ hac₀)
  have hac_μ₁ : ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M₁.reference :=
    E.absCont_map_iff.mp (hμ₁_map.symm ▸ hac₁)
  have hb_μ₀ : Bornology.IsBounded ((μ₀ : ProbabilityMeasure X) : Measure X).support := by
    refine E.isBounded_image_iff.mp ?_
    rwa [← E.support_map, hμ₀_map]
  have hb_μ₁ : Bornology.IsBounded ((μ₁ : ProbabilityMeasure X) : Measure X).support := by
    refine E.isBounded_image_iff.mp ?_
    rwa [← E.support_map, hμ₁_map]
  have hEnt₀ : TauCeti.boltzmannEntropy M₁.reference ((μ₀ : ProbabilityMeasure X) : Measure X) =
      TauCeti.boltzmannEntropy M₂.reference ((ν₀ : ProbabilityMeasure Y) : Measure Y) := by
    have hprob : E.mapProb (μ₀ : ProbabilityMeasure X) = ν₀ :=
      ProbabilityMeasure.toMeasure_injective (by rw [E.coe_mapProb, hμ₀_map])
    have h := E.boltzmannEntropy_map (μ₀ : ProbabilityMeasure X)
    rw [Real.log_one, EReal.coe_zero, sub_zero, hprob] at h
    exact h.symm
  have hEnt₁ : TauCeti.boltzmannEntropy M₁.reference ((μ₁ : ProbabilityMeasure X) : Measure X) =
      TauCeti.boltzmannEntropy M₂.reference ((ν₁ : ProbabilityMeasure Y) : Measure Y) := by
    have hprob : E.mapProb (μ₁ : ProbabilityMeasure X) = ν₁ :=
      ProbabilityMeasure.toMeasure_injective (by rw [E.coe_mapProb, hμ₁_map])
    have h := E.boltzmannEntropy_map (μ₁ : ProbabilityMeasure X)
    rw [Real.log_one, EReal.coe_zero, sub_zero, hprob] at h
    exact h.symm
  obtain ⟨η, hac_η, hb_η, hrough_η, hconv_η⟩ :=
    hcurv hac_μ₀ hac_μ₁ hb_μ₀ hb_μ₁ (hEnt₀ ▸ hE₀) (hEnt₁ ▸ hE₁) t ht
  refine ⟨E.mapW2 η, ?_, ?_, ?_, ?_⟩
  · rw [E.coe_mapW2]; exact E.absCont_map_iff.mpr hac_η
  · rw [E.coe_mapW2, E.support_map]; exact E.isBounded_image_iff.mpr hb_η
  · have hν₀_w : E.mapW2 μ₀ = ν₀ := by
      apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective; exact hmap₀
    have hν₁_w : E.mapW2 μ₁ = ν₁ := by
      apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective; exact hmap₁
    rw [← hν₀_w, ← hν₁_w]
    refine ⟨?_, ?_⟩
    · rw [E.dist_mapW2, one_mul, E.dist_mapW2, one_mul]; exact hrough_η.1
    · rw [E.dist_mapW2, one_mul, E.dist_mapW2, one_mul]; exact hrough_η.2
  · have hEnt_η : TauCeti.boltzmannEntropy M₂.reference
        ((E.mapW2 η : ProbabilityMeasure Y) : Measure Y) =
        TauCeti.boltzmannEntropy M₁.reference ((η : ProbabilityMeasure X) : Measure X) := by
      have h := E.boltzmannEntropy_map (η : ProbabilityMeasure X)
      rw [Real.log_one, EReal.coe_zero, sub_zero] at h
      simpa [E.coe_mapW2, E.coe_mapProb] using h
    rw [hEnt_η, ← hEnt₀, ← hEnt₁, ← hμ₀_map, ← hμ₁_map, hW_eq]
    exact hconv_η

/-- Exact transport of strong `RoughCDs` across a measure-preserving isometry `e : X ≃ᵢ Y`
when `0 < N`. -/
-- tier: T2
theorem roughCDs_of_isometryEquiv {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
    [BorelSpace Y]
    {M₁ : TauCeti.MetricMeasureSpace X} {M₂ : TauCeti.MetricMeasureSpace Y}
    (e : X ≃ᵢ Y) (hmap : M₁.reference.map e = M₂.reference)
    {h K N : ℝ} (hN : 0 < N) (hCD : RoughCDs M₁ h K N) : RoughCDs M₂ h K N := by
  let E : HomotheticMMSEquiv M₁ M₂ 1 1 :=
    { equiv := e.toEquiv
      hr := one_pos
      hc := one_pos
      dist_map := fun x₁ x₂ ↦ by simp [e.dist_eq]
      reference_eq := by simpa using hmap.symm }
  let eProd := E.toMeasurableEquiv.prodCongr E.toMeasurableEquiv
  intro ν₀ ν₁ hac₀ hac₁ hb₀ hb₁
  let μ₀ := E.symm.mapW2 ν₀
  let μ₁ := E.symm.mapW2 ν₁
  have hmap₀ : ((E.mapW2 μ₀ : ProbabilityMeasure Y) : Measure Y) =
      ((ν₀ : ProbabilityMeasure Y) : Measure Y) := by
    rw [E.coe_mapW2, E.symm.coe_mapW2, E.symm_equiv,
      Measure.map_map E.measurable_equiv E.measurable_equiv_symm]
    have hid : (E.equiv ∘ E.equiv.symm : Y → Y) = id := funext E.equiv.apply_symm_apply
    rw [hid, Measure.map_id]
  have hmap₁ : ((E.mapW2 μ₁ : ProbabilityMeasure Y) : Measure Y) =
      ((ν₁ : ProbabilityMeasure Y) : Measure Y) := by
    rw [E.coe_mapW2, E.symm.coe_mapW2, E.symm_equiv,
      Measure.map_map E.measurable_equiv E.measurable_equiv_symm]
    have hid : (E.equiv ∘ E.equiv.symm : Y → Y) = id := funext E.equiv.apply_symm_apply
    rw [hid, Measure.map_id]
  have hμ₀_map : ((μ₀ : ProbabilityMeasure X) : Measure X).map E.equiv =
      ((ν₀ : ProbabilityMeasure Y) : Measure Y) := by
    simpa [E.coe_mapW2] using hmap₀
  have hμ₁_map : ((μ₁ : ProbabilityMeasure X) : Measure X).map E.equiv =
      ((ν₁ : ProbabilityMeasure Y) : Measure Y) := by
    simpa [E.coe_mapW2] using hmap₁
  have hac_μ₀ : ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M₁.reference :=
    E.absCont_map_iff.mp (hμ₀_map.symm ▸ hac₀)
  have hac_μ₁ : ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M₁.reference :=
    E.absCont_map_iff.mp (hμ₁_map.symm ▸ hac₁)
  have hb_μ₀ : Bornology.IsBounded ((μ₀ : ProbabilityMeasure X) : Measure X).support := by
    refine E.isBounded_image_iff.mp ?_
    rwa [← E.support_map, hμ₀_map]
  have hb_μ₁ : Bornology.IsBounded ((μ₁ : ProbabilityMeasure X) : Measure X).support := by
    refine E.isBounded_image_iff.mp ?_
    rwa [← E.support_map, hμ₁_map]
  obtain ⟨q, hq, hpath⟩ := hCD hac_μ₀ hac_μ₁ hb_μ₀ hb_μ₁
  have hqY : TauCeti.IsCoupling (q.map eProd)
      ((ν₀ : ProbabilityMeasure Y) : Measure Y)
      ((ν₁ : ProbabilityMeasure Y) : Measure Y) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst eProd.measurable]
      exact (Measure.map_map E.measurable_equiv measurable_fst).symm.trans
        (congrArg (Measure.map E.equiv) hq.fst_eq |>.trans hμ₀_map)
    · rw [Measure.snd, Measure.map_map measurable_snd eProd.measurable]
      exact (Measure.map_map E.measurable_equiv measurable_snd).symm.trans
        (congrArg (Measure.map E.equiv) hq.snd_eq |>.trans hμ₁_map)
  refine ⟨q.map eProd, hqY, fun t ht ↦ ?_⟩
  obtain ⟨η, hac_η, hb_η, hstrong, hren⟩ := hpath t ht
  refine ⟨E.mapW2 η, ?_, ?_, ?_, fun N' hN' ↦ ?_⟩
  · rw [E.coe_mapW2]; exact E.absCont_map_iff.mpr hac_η
  · rw [E.coe_mapW2, E.support_map]; exact E.isBounded_image_iff.mpr hb_η
  · have hν₀_w : E.mapW2 μ₀ = ν₀ := by
      apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective; exact hmap₀
    have hν₁_w : E.mapW2 μ₁ = ν₁ := by
      apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective; exact hmap₁
    rw [← hν₀_w, ← hν₁_w]
    refine (le_trans ?_ hstrong).trans_eq ?_
    · rw [E.dist_mapW2, one_mul, E.dist_mapW2, one_mul]
    · rw [E.dist_mapW2, one_mul]
  · have hN'_pos : 0 < N' := lt_of_lt_of_le hN hN'
    have hRen_eq : TauCeti.renyiEntropy N' M₂.reference
        ((E.mapW2 η : ProbabilityMeasure Y) : Measure Y) =
        TauCeti.renyiEntropy N' M₁.reference ((η : ProbabilityMeasure X) : Measure X) := by
      rw [E.coe_mapW2, E.renyiEntropy_map hN'_pos hac_η, Real.one_rpow, ENNReal.ofReal_one]
      change (1 : EReal) *
        TauCeti.renyiEntropy N' M₁.reference ((η : ProbabilityMeasure X) : Measure X) =
        TauCeti.renyiEntropy N' M₁.reference ((η : ProbabilityMeasure X) : Measure X)
      rw [one_mul]
    rw [hRen_eq]
    refine (hren N' hN').trans_eq ?_
    congr 2
    rw [MeasureTheory.lintegral_map_equiv _ eProd]
    have hqmp0 : QuasiMeasurePreserving Prod.fst q M₁.reference :=
      ⟨measurable_fst.aemeasurable, by rw [← Measure.fst, hq.fst_eq]; exact hac_μ₀⟩
    have hqmp1 : QuasiMeasurePreserving Prod.snd q M₁.reference :=
      ⟨measurable_snd.aemeasurable, by rw [← Measure.snd, hq.snd_eq]; exact hac_μ₁⟩
    have hae0 : ∀ᵐ z : X × X ∂q,
        ((ν₀ : ProbabilityMeasure Y) : Measure Y).rnDeriv M₂.reference (E.equiv z.1) =
          ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.1 := by
      filter_upwards [hqmp0.ae (E.ae_rnDeriv_map hac_μ₀)] with z hz
      simpa [hμ₀_map, inv_one, ENNReal.ofReal_one, one_mul] using hz
    have hae1 : ∀ᵐ z : X × X ∂q,
        ((ν₁ : ProbabilityMeasure Y) : Measure Y).rnDeriv M₂.reference (E.equiv z.2) =
          ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.2 := by
      filter_upwards [hqmp1.ae (E.ae_rnDeriv_map hac_μ₁)] with z hz
      simpa [hμ₁_map, inv_one, ENNReal.ofReal_one, one_mul] using hz
    refine lintegral_congr_ae ?_
    filter_upwards [hae0, hae1] with z hz0 hz1
    have h1 : (eProd z).1 = E.equiv z.1 := rfl
    have h2 : (eProd z).2 = E.equiv z.2 := rfl
    rw [h1, h2, show dist (E.equiv z.1) (E.equiv z.2) = dist z.1 z.2 from e.dist_eq z.1 z.2,
      hz0, hz1]

/-- Carrier subtype for the closed geodesic ball `B(c₀, R_loc) ⊆ S^1(0, R_big)`. -/
abbrev CircleBallCarrier (R_big R_loc : ℝ) (hR_big : 0 < R_big) : Type :=
  ↥(Metric.closedBall (RoundSphere.scaleEquiv 1 0 hR_big (circleParam 0)) R_loc)

/-- Normalized spherical arc-length measure on `CircleBallCarrier R_big R_loc hR_big`. -/
def circleBallMeasure (R_big R_loc : ℝ) (hR_big : 0 < R_big) :
    Measure (CircleBallCarrier R_big R_loc hR_big) :=
  ((ENNReal.ofReal (2 * R_loc))⁻¹ •
    (roundSphereMeasure 1 0 R_big).restrict
      (Metric.closedBall (RoundSphere.scaleEquiv 1 0 hR_big (circleParam 0)) R_loc)).comap
    Subtype.val

lemma circleBallMeasure_isFiniteMeasure (R_big R_loc : ℝ) (hR_big : 0 < R_big)
    (hR_loc : 0 < R_loc) : IsFiniteMeasure (circleBallMeasure R_big R_loc hR_big) := by
  refine ⟨?_⟩
  have hm : MeasurableSet
      (Metric.closedBall (RoundSphere.scaleEquiv 1 0 hR_big (circleParam 0)) R_loc) :=
    Metric.isClosed_closedBall.measurableSet
  have hemb : MeasurableEmbedding (Subtype.val : CircleBallCarrier R_big R_loc hR_big →
      RoundSphere 1 0 R_big) := MeasurableEmbedding.subtype_coe hm
  dsimp only [circleBallMeasure]
  rw [Measure.comap_apply Subtype.val Subtype.val_injective
    (fun _ hs ↦ hemb.measurableSet_image.mpr hs) _ MeasurableSet.univ,
    Set.image_univ, Subtype.range_coe_subtype, smul_apply, smul_eq_mul]
  have hinv : (ENNReal.ofReal (2 * R_loc))⁻¹ < ∞ :=
    ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (by linarith [hR_loc]))
  have hfin_sp : (roundSphereMeasure 1 0 R_big) Set.univ < ∞ := by
    rw [roundSphereMeasure_univ 1 0 hR_big]
    exact ENNReal.ofReal_lt_top
  exact ENNReal.mul_lt_top hinv
    (lt_of_le_of_lt (Measure.restrict_apply_le _ _) ((measure_mono (Set.subset_univ _)).trans_lt
    hfin_sp))

/-- Metric-measure space on the closed ball `B(c₀, R_loc) ⊆ S^1(0, R_big)`. -/
def CircleBallMMS (R_big R_loc : ℝ) (hR_big : 0 < R_big) (hR_loc : 0 < R_loc) :
    TauCeti.MetricMeasureSpace (CircleBallCarrier R_big R_loc hR_big) :=
  haveI : IsFiniteMeasure (circleBallMeasure R_big R_loc hR_big) :=
    circleBallMeasure_isFiniteMeasure R_big R_loc hR_big hR_loc
  TauCeti.MetricMeasureSpace.ofFinite (circleBallMeasure R_big R_loc hR_big)

/-- Local positive `h-Curv` and strong `h-CD^s` on arbitrarily large flat circle balls
`B(c₀, R_loc) ⊆ S^1(0, R_big)` while `diam(S^1(0, R_big)) = π R_big → ∞`. -/
-- tier: T2
theorem circleBall_local_pos_curv {h R_loc R_big N : ℝ}
    (hh : 0 < h) (hR_loc : h / 2 ≤ R_loc) (hR_big : 2 * R_loc < Real.pi * R_big) (hN : 2 ≤ N) :
    have hR_loc_pos : 0 < R_loc := by linarith
    have hR_big_pos : 0 < R_big := by
      have : 0 < Real.pi * R_big := by linarith
      exact pos_of_mul_pos_right this Real.pi_pos.le
    RoughCurv (CircleBallMMS R_big R_loc hR_big_pos hR_loc_pos) h
        (Real.pi * h ^ 2 / (16 * R_loc ^ 4)) ∧
      RoughCDs (CircleBallMMS R_big R_loc hR_big_pos hR_loc_pos) h
        (3 * h ^ 6 / (16384 * Real.pi * R_loc ^ 8)) N ∧
      Metric.diam (Set.univ : Set (RoundSphere 1 0 R_big)) = Real.pi * R_big := by
  have hR_loc_pos : 0 < R_loc := by linarith
  have hR_big_pos : 0 < R_big := by
    have : 0 < Real.pi * R_big := by linarith
    exact pos_of_mul_pos_right this Real.pi_pos.le
  let c₀ : RoundSphere 1 0 R_big := RoundSphere.scaleEquiv 1 0 hR_big_pos (circleParam 0)
  have hmem_ball (x : IntervalCarrier R_loc) :
      RoundSphere.scaleEquiv 1 0 hR_big_pos (circleParam (x.1 / R_big)) ∈
        Metric.closedBall c₀ R_loc := by
    rw [Metric.mem_closedBall, dist_comm]
    dsimp only [c₀]
    rw [RoundSphere.dist_scaleEquiv hR_big_pos]
    have hangle : |0 - x.1 / R_big| ≤ Real.pi := by
      rw [zero_sub, abs_neg, abs_div, abs_of_pos hR_big_pos, div_le_iff₀ hR_big_pos]
      have hx : |x.1| ≤ R_loc := abs_le.mpr x.2
      nlinarith
    rw [dist_circleParam_eq_abs hangle, zero_sub, abs_neg, abs_div, abs_of_pos hR_big_pos,
      mul_div_cancel₀ _ hR_big_pos.ne']
    exact abs_le.mpr x.2
  have hmem_Icc (y : CircleBallCarrier R_big R_loc hR_big_pos) :
      R_big * circleUnwrap (-Real.pi) ((RoundSphere.scaleEquiv 1 0 hR_big_pos).symm y.1) ∈
        Icc (-R_loc) R_loc := by
    set u := (RoundSphere.scaleEquiv 1 0 hR_big_pos).symm y.1
    set θ := circleUnwrap (-Real.pi) u
    have hθI := circleUnwrap_mem_Ico (-Real.pi) u
    have hθpi : |0 - θ| ≤ Real.pi := by
      rw [zero_sub, abs_neg, abs_le]
      exact ⟨hθI.1, by linarith [hθI.2]⟩
    have hy_dist : dist c₀ y.1 ≤ R_loc := by
      simpa [Metric.mem_closedBall, dist_comm] using Metric.mem_closedBall.mp y.2
    have hscale_y : RoundSphere.scaleEquiv 1 0 hR_big_pos u = y.1 :=
      (RoundSphere.scaleEquiv 1 0 hR_big_pos).apply_symm_apply y.1
    rw [← hscale_y, show c₀ = RoundSphere.scaleEquiv 1 0 hR_big_pos (circleParam 0) from rfl,
      RoundSphere.dist_scaleEquiv hR_big_pos, ← circleParam_circleUnwrap (-Real.pi) u,
      dist_circleParam_eq_abs hθpi, zero_sub, abs_neg] at hy_dist
    have hmul : R_big * |θ| ≤ R_loc := hy_dist
    rw [← abs_of_pos hR_big_pos, ← abs_mul, abs_le] at hmul
    exact hmul
  let e : IntervalCarrier R_loc ≃ᵢ CircleBallCarrier R_big R_loc hR_big_pos :=
    { toFun := fun x ↦ ⟨RoundSphere.scaleEquiv 1 0 hR_big_pos (circleParam (x.1 / R_big)),
        hmem_ball x⟩
      invFun := fun y ↦ ⟨R_big * circleUnwrap (-Real.pi)
        ((RoundSphere.scaleEquiv 1 0 hR_big_pos).symm y.1), hmem_Icc y⟩
      left_inv := fun x ↦ by
        ext
        simp only [Equiv.symm_apply_apply]
        have hI : x.1 / R_big ∈ Ico (-Real.pi) (-Real.pi + 2 * Real.pi) := by
          have hx : |x.1| ≤ R_loc := abs_le.mpr x.2
          have hlt : |x.1 / R_big| < Real.pi := by
            rw [abs_div, abs_of_pos hR_big_pos, div_lt_iff₀ hR_big_pos]
            nlinarith
          have habs := abs_lt.mp hlt
          exact ⟨habs.1.le, by linarith [habs.2]⟩
        rw [circleUnwrap_circleParam hI, mul_div_cancel₀ _ hR_big_pos.ne']
      right_inv := fun y ↦ by
        ext1; change RoundSphere.scaleEquiv 1 0 hR_big_pos
          (circleParam (R_big * circleUnwrap (-Real.pi)
            ((RoundSphere.scaleEquiv 1 0 hR_big_pos).symm y.1) / R_big)) = y.1
        rw [mul_div_cancel_left₀ _ hR_big_pos.ne', circleParam_circleUnwrap,
          Equiv.apply_symm_apply]
      isometry_toFun := Isometry.of_dist_eq fun x₁ x₂ ↦ by
        change dist (RoundSphere.scaleEquiv 1 0 hR_big_pos (circleParam (x₁.1 / R_big)))
          (RoundSphere.scaleEquiv 1 0 hR_big_pos (circleParam (x₂.1 / R_big))) = dist x₁ x₂
        rw [RoundSphere.dist_scaleEquiv hR_big_pos]
        have hdiff : |x₁.1 / R_big - x₂.1 / R_big| ≤ Real.pi := by
          have h1 : |x₁.1| ≤ R_loc := abs_le.mpr x₁.2
          have h2 : |x₂.1| ≤ R_loc := abs_le.mpr x₂.2
          rw [← sub_div, abs_div, abs_of_pos hR_big_pos, div_le_iff₀ hR_big_pos]
          nlinarith [abs_sub x₁.1 x₂.1]
        rw [dist_circleParam_eq_abs hdiff, ← sub_div, abs_div, abs_of_pos hR_big_pos,
          mul_div_cancel₀ _ hR_big_pos.ne']
        rfl }
  have : IsFiniteMeasure (circleBallMeasure R_big R_loc hR_big_pos) :=
    circleBallMeasure_isFiniteMeasure R_big R_loc hR_big_pos hR_loc_pos
  have hmap : (IntervalMMS R_loc).reference.map e =
      (CircleBallMMS R_big R_loc hR_big_pos hR_loc_pos).reference := by
    rw [IntervalMMS, CircleBallMMS, TauCeti.MetricMeasureSpace.reference_ofFinite,
      TauCeti.MetricMeasureSpace.reference_ofFinite]
    have hm_ball : MeasurableSet (Metric.closedBall c₀ R_loc) :=
      Metric.isClosed_closedBall.measurableSet
    have hemb_ball : MeasurableEmbedding (Subtype.val : CircleBallCarrier R_big R_loc hR_big_pos →
        RoundSphere 1 0 R_big) := MeasurableEmbedding.subtype_coe hm_ball
    have hemb_Icc : MeasurableEmbedding (Subtype.val : IntervalCarrier R_loc → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    ext A hA
    rw [Measure.map_apply e.continuous.measurable hA]
    dsimp only [intervalMeasure, circleBallMeasure]
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
        (fun _ hs ↦ hemb_Icc.measurableSet_image.mpr hs) _ (e.continuous.measurable hA),
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun _ hs ↦ hemb_ball.measurableSet_image.mpr hs) _ hA,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    congr 1
    rw [Measure.restrict_apply (hemb_ball.measurableSet_image.mpr hA),
      Measure.restrict_apply (hemb_Icc.measurableSet_image.mpr (e.continuous.measurable hA)),
      roundSphereMeasure_eq_smul_map 1 0 hR_big_pos, smul_apply, smul_eq_mul]
    have hscale_meas : Measurable (RoundSphere.scaleHomeomorph 1 0 hR_big_pos) :=
      (RoundSphere.scaleHomeomorph 1 0 hR_big_pos).continuous.measurable
    have hpre_scale : (RoundSphere.scaleHomeomorph 1 0 hR_big_pos) ⁻¹'
        (Subtype.val '' A ∩ Metric.closedBall c₀ R_loc) =
        circleParam '' ((fun t : ℝ ↦ t / R_big) ''
          (Subtype.val '' (e ⁻¹' A) ∩ Icc (-R_loc) R_loc)) := by
      ext u
      simp only [mem_preimage, mem_inter_iff, mem_image]
      constructor
      · rintro ⟨⟨⟨b, hb_ball⟩, hbA, hbu⟩, _⟩
        let y : CircleBallCarrier R_big R_loc hR_big_pos := ⟨b, hb_ball⟩
        let x : IntervalCarrier R_loc := e.symm y
        have hxy : e x = y := e.apply_symm_apply y
        have hu_eq : u = circleParam (x.1 / R_big) := by
          apply (RoundSphere.scaleEquiv 1 0 hR_big_pos).injective
          change RoundSphere.scaleEquiv 1 0 hR_big_pos u = (e x).1
          rw [hxy]; exact hbu.symm
        have hxA : x ∈ e ⁻¹' A := by simpa [x, hxy] using hbA
        exact ⟨x.1 / R_big, ⟨x.1, ⟨⟨x, hxA, rfl⟩, x.2⟩, rfl⟩, hu_eq.symm⟩
      · rintro ⟨_, ⟨t, ⟨⟨x, hxA, hxt⟩, ht_loc2⟩, rfl⟩, rfl⟩
        have hx_eq : x = ⟨t, ht_loc2⟩ := Subtype.ext hxt
        rw [hx_eq] at hxA
        exact ⟨⟨e ⟨t, ht_loc2⟩, hxA, rfl⟩, (e ⟨t, ht_loc2⟩).2⟩
    rw [Measure.map_apply hscale_meas ((hemb_ball.measurableSet_image.mpr hA).inter hm_ball),
      hpre_scale, ← map_circleParam_restrict_Ico (-Real.pi),
      Measure.map_apply continuous_circleParam.measurable]
    · have hsub_Ico : circleParam ⁻¹'
          (circleParam '' ((fun t : ℝ ↦ t / R_big) ''
            (Subtype.val '' (e ⁻¹' A) ∩ Icc (-R_loc) R_loc))) ∩
          Ico (-Real.pi) (-Real.pi + 2 * Real.pi) =
          (fun t : ℝ ↦ t / R_big) '' (Subtype.val '' (e ⁻¹' A) ∩ Icc (-R_loc) R_loc) := by
        ext θ
        simp only [mem_inter_iff, mem_preimage, mem_image]
        constructor
        · rintro ⟨⟨_, ⟨t, ⟨ht, rfl⟩⟩, hcp⟩, hθI⟩
          have htI : t / R_big ∈ Ico (-Real.pi) (-Real.pi + 2 * Real.pi) := by
            have h1 : |t| ≤ R_loc := abs_le.mpr ht.2
            have hlt : |t / R_big| < Real.pi := by
              rw [abs_div, abs_of_pos hR_big_pos, div_lt_iff₀ hR_big_pos]; nlinarith
            exact ⟨(abs_lt.mp hlt).1.le, by linarith [(abs_lt.mp hlt).2]⟩
          have heq : t / R_big = θ := by
            rw [← circleUnwrap_circleParam htI, ← circleUnwrap_circleParam hθI, hcp]
          rw [← heq]
          exact ⟨t, ht, rfl⟩
        · rintro ⟨t, ht, rfl⟩
          have htI : t / R_big ∈ Ico (-Real.pi) (-Real.pi + 2 * Real.pi) := by
            have h1 : |t| ≤ R_loc := abs_le.mpr ht.2
            have hlt : |t / R_big| < Real.pi := by
              rw [abs_div, abs_of_pos hR_big_pos, div_lt_iff₀ hR_big_pos]; nlinarith
            exact ⟨(abs_lt.mp hlt).1.le, by linarith [(abs_lt.mp hlt).2]⟩
          exact ⟨⟨t / R_big, ⟨t, ht, rfl⟩, rfl⟩, htI⟩
      rw [Measure.restrict_apply
          (by rw [← hpre_scale]; exact ((hemb_ball.measurableSet_image.mpr hA).inter
            hm_ball).preimage hscale_meas |>.preimage continuous_circleParam.measurable),
        hsub_Ico]
      set S := Subtype.val '' (e ⁻¹' A) ∩ Icc (-R_loc) R_loc
      have hvol_scale : volume ((fun t : ℝ ↦ t / R_big) '' S) =
          ENNReal.ofReal R_big⁻¹ * volume S := by
        have hpre : (fun u : ℝ ↦ R_big * u) ⁻¹' S = (fun t : ℝ ↦ t / R_big) '' S := by
          ext u
          simp only [mem_preimage, mem_image]
          constructor
          · intro hu
            exact ⟨R_big * u, hu, mul_div_cancel_left₀ u hR_big_pos.ne'⟩
          · rintro ⟨t, ht, rfl⟩
            rwa [mul_div_cancel₀ t hR_big_pos.ne']
        rw [← hpre, Real.volume_preimage_mul_left hR_big_pos.ne',
          abs_of_pos (inv_pos.mpr hR_big_pos)]
      rw [hvol_scale, pow_one, ← mul_assoc, ← ENNReal.ofReal_mul hR_big_pos.le,
        mul_inv_cancel₀ hR_big_pos.ne', ENNReal.ofReal_one, one_mul]
    · rw [← hpre_scale]
      exact ((hemb_ball.measurableSet_image.mpr hA).inter hm_ball).preimage hscale_meas
  refine ⟨roughCurv_of_isometryEquiv e hmap (intervalMMS_roughCurv_pos hh hR_loc),
    roughCDs_of_isometryEquiv e hmap (by linarith) (intervalMMS_strong_roughCD_pos hh hR_loc hN),
      ?_⟩
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le (by positivity) fun x _ y _ ↦ ?_
    have hd := RoundSphere.dist_le_pi_mul_radius hR_big_pos.le x y
    linarith [hd]
  · let p₀ := RoundSphere.scaleEquiv 1 0 hR_big_pos (circleParam 0)
    let p₁ := RoundSphere.scaleEquiv 1 0 hR_big_pos (circleParam Real.pi)
    have hd : dist p₀ p₁ = Real.pi * R_big := by
      dsimp only [p₀, p₁]
      rw [RoundSphere.dist_scaleEquiv hR_big_pos,
        dist_circleParam_eq_abs (by simp), zero_sub, abs_neg,
        abs_of_pos Real.pi_pos, mul_comm]
    rw [← hd]
    exact Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ (mem_univ p₀) (mem_univ p₁)

-- tier: T1
private lemma measure_eq_sum_indicator {Z : Type*} [Fintype Z] [MeasurableSpace Z]
    [MeasurableSingletonClass Z] (μ : Measure Z) (s : Set Z) :
    μ s = ∑ z : Z, Set.indicator s (fun w ↦ μ {w}) z := by
  classical
  have hsub : (⋃ z ∈ Finset.univ.filter (· ∈ s), ({z} : Set Z)) = s := by
    ext z; simp
  have hdisj : PairwiseDisjoint (Finset.univ.filter (· ∈ s)) (fun z : Z ↦ ({z} : Set Z)) :=
    fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h
  have hsum := measure_biUnion_finset (μ := μ) hdisj (fun _ _ ↦ measurableSet_singleton _)
  rw [hsub] at hsum
  rw [hsum, ← Finset.sum_indicator_subset _ (Finset.filter_subset _ _)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp [Set.indicator]

-- tier: T1
private lemma lintegral_finset_sum_loc {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hf' : ∀ j ∈ s, Measurable (f j) := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [lintegral_add_left (hf i (Finset.mem_insert_self i s)), ih hf']

-- tier: T1
private lemma lintegral_finset_sum_measure_loc {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    (∫⁻ x, f x ∂(∑ i ∈ s, μ i)) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, lintegral_add_measure, ih, Finset.sum_insert hi]

/-- Transfer `RoughCurv M h₁ K` (`0 ≤ K`, `0 ≤ h₁`) across a measurable partition `A : Y → Set X`
with `c_lift + c_push + h₁ ≤ h₀` into `RoughCurv (ofFinite m_Y) h₀ K`. -/
-- tier: T2
theorem roughCurv_of_roughCurv_partition {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [BorelSpace X]
    [Fintype Y] [Nonempty Y] [MetricSpace Y] [CompleteSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] [BorelSpace Y]
    (M : TauCeti.MetricMeasureSpace X) [IsFiniteMeasure M.reference]
    {K h₁ c_lift c_push h₀ : ℝ} (hK : 0 ≤ K) (hh₁ : 0 ≤ h₁)
    (hcurv : RoughCurv M h₁ K)
    (A : Y → Set X) (hAm : ∀ y, MeasurableSet (A y))
    (hAd : Pairwise (Function.onFun Disjoint A)) (hAu : (⋃ y, A y) = Set.univ)
    (hApos : ∀ y, 0 < M.reference (A y))
    (hc_lift : 0 ≤ c_lift) (hc_push : 0 ≤ c_push) (hh₀ : c_lift + c_push + h₁ ≤ h₀)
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
  have hY_bdd : Bornology.IsBounded (Set.univ : Set Y) :=
    (Set.finite_univ : (Set.univ : Set Y).Finite).isBounded
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  obtain ⟨x₀, _⟩ := nonempty_of_measure_ne_zero (hApos y₀).ne'
  have hX_bdd : Bornology.IsBounded (Set.univ : Set X) := by
    obtain ⟨y₁⟩ := ‹Nonempty Y›
    have hY_diam : ∀ y : Y, dist y y₁ ≤ Metric.diam (Set.univ : Set Y) := fun y ↦
      Metric.dist_le_diam_of_mem hY_bdd (mem_univ y) (mem_univ y₁)
    obtain ⟨x₁, hx₁⟩ := nonempty_of_measure_ne_zero (hApos y₁).ne'
    refine Metric.isBounded_iff.mpr ⟨2 * (Metric.diam (Set.univ : Set Y) + c_lift),
      fun a _ b _ ↦ ?_⟩
    have ha := hlift_dist (Φ a) y₁ a (partProj_mem hAu a) x₁ hx₁
    have hb := hlift_dist (Φ b) y₁ b (partProj_mem hAu b) x₁ hx₁
    have hda := hY_diam (Φ a)
    have hdb := hY_diam (Φ b)
    exact (dist_triangle_right a b x₁).trans (by linarith)
  have hmY_single (y : Y) : m_Y {y} = m (A y) := by
    classical
    simp only [m_Y, VoronoiDiscretization.measure_finset_sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply]
    rw [Finset.sum_eq_single y (fun y' _ hy' ↦ by simp [hy'.symm])
      (fun hy ↦ (hy (Finset.mem_univ y)).elim)]
    simp
  have hlift_apply (ν : Measure Y) (y : Y) : liftMeasure m A ν (A y) = ν {y} := by
    rw [liftMeasure, withDensity_apply _ (hAm y)]
    have hcongr : EqOn (liftDensity m A ν) (fun _ ↦ ν {y} / m (A y)) (A y) := by
      intro x hx
      classical
      unfold liftDensity
      rw [Finset.sum_eq_single y (fun y' _ hy' ↦ Set.indicator_of_notMem
          (Set.disjoint_left.mp (hAd hy'.symm) hx) _)
        (fun hy ↦ (hy (Finset.mem_univ y)).elim)]
      exact Set.indicator_of_mem hx _
    rw [setLIntegral_congr_fun (hAm y) hcongr, setLIntegral_const,
      ENNReal.div_mul_cancel (hApos y).ne' (measure_ne_top m (A y))]
  have hmap_lift (ν : Measure Y) : (liftMeasure m A ν).map Φ = ν := by
    classical
    ext s hs
    rw [Measure.map_apply hΦ hs]
    have hpre : Φ ⁻¹' s = ⋃ y ∈ Finset.univ.filter (· ∈ s), A y := by
      ext x; simp only [mem_preimage, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx; exact ⟨Φ x, hx, partProj_mem hAu x⟩
      · rintro ⟨y, hy, hxy⟩
        have hfeq : Φ x = y := partProj_eq_of_mem hAd hAu hxy
        change Φ x ∈ s
        rwa [hfeq]
    have hdisj_A : PairwiseDisjoint (Finset.univ.filter (· ∈ s)) A :=
      fun _ _ _ _ h ↦ hAd h
    rw [hpre, measure_biUnion_finset hdisj_A (fun y _ ↦ hAm y),
      measure_eq_sum_indicator ν s, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    split_ifs with hy
    · rw [hlift_apply ν y, Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
  have hprob_lift (ν : Measure Y) [IsProbabilityMeasure ν] :
      IsProbabilityMeasure (liftMeasure m A ν) := by
    refine ⟨?_⟩
    have hu := congrArg (· Set.univ) (hmap_lift ν)
    rw [Measure.map_apply hΦ MeasurableSet.univ, preimage_univ, measure_univ (μ := ν)] at hu
    exact hu
  have hEnt_lift (ν : Measure Y) [IsProbabilityMeasure ν] :
      TauCeti.boltzmannEntropy m (liftMeasure m A ν) = TauCeti.boltzmannEntropy m_Y ν := by
    classical
    have hac_X : liftMeasure m A ν ≪ m := withDensity_absolutelyContinuous m _
    have hac_Y : ν ≪ m_Y := fun s hs0 ↦ by
      rw [measure_eq_sum_indicator ν s]; refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases hy : y ∈ s
      · rw [Set.indicator_of_mem hy]
        have h0 : m_Y {y} = 0 := le_antisymm
          ((measure_mono (Set.singleton_subset_iff.mpr hy)).trans_eq hs0) zero_le
        rw [hmY_single y] at h0; exact ((hApos y).ne' h0).elim
      · exact Set.indicator_of_notMem hy _
    have hrn_Y (y : Y) : ν.rnDeriv m_Y y = ν {y} / m_Y {y} := by
      have hwd := congrArg (· {y}) (Measure.withDensity_rnDeriv_eq ν m_Y hac_Y)
      rw [withDensity_apply _ (measurableSet_singleton y), Measure.restrict_singleton,
        lintegral_smul_measure, lintegral_dirac' _ (Measure.measurable_rnDeriv _ _),
        smul_eq_mul] at hwd
      have h1 : m_Y {y} ≠ 0 := hmY_single y ▸ (hApos y).ne'
      have h2 : m_Y {y} ≠ ∞ := hmY_single y ▸ measure_ne_top m _
      calc ν.rnDeriv m_Y y
          = (m_Y {y})⁻¹ * (m_Y {y} * ν.rnDeriv m_Y y) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel h1 h2, one_mul]
        _ = ν {y} / m_Y {y} := by rw [← hwd, div_eq_mul_inv, mul_comm]
    have hrn : (liftMeasure m A ν).rnDeriv m =ᵐ[m] fun x ↦ ν.rnDeriv m_Y (Φ x) := by
      have hm_d : Measurable (liftDensity m A ν) :=
        Finset.measurable_sum Finset.univ fun y _ ↦ measurable_const.indicator (hAm y)
      filter_upwards [Measure.rnDeriv_withDensity₀ m hm_d.aemeasurable] with x hx
      rw [liftMeasure, hx]
      have hmem := partProj_mem hAu x
      have hd_eq : liftDensity m A ν x = ν {Φ x} / m (A (Φ x)) := by
        classical
        unfold liftDensity
        rw [Finset.sum_eq_single (Φ x) (fun y' _ hy' ↦ Set.indicator_of_notMem
            (Set.disjoint_left.mp (hAd hy'.symm) hmem) _)
          (fun hy ↦ (hy (Finset.mem_univ _)).elim)]
        exact Set.indicator_of_mem hmem _
      rw [hd_eq, hrn_Y (Φ x), hmY_single (Φ x)]
    have hm_map : m.map Φ = m_Y := map_partProj_eq_sum_smul_dirac m hAm hAd hAu
    rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous hac_X,
      TauCeti.boltzmannEntropy_of_absolutelyContinuous hac_Y]
    let g_pos : Y → ℝ≥0∞ := fun y ↦
      ENNReal.ofReal ((ν.rnDeriv m_Y y).toReal * Real.log (ν.rnDeriv m_Y y).toReal)
    let g_neg : Y → ℝ≥0∞ := fun y ↦
      ENNReal.ofReal (-((ν.rnDeriv m_Y y).toReal * Real.log (ν.rnDeriv m_Y y).toReal))
    have hg_pos : Measurable g_pos := by have := Measure.measurable_rnDeriv ν m_Y; fun_prop
    have hg_neg : Measurable g_neg := by have := Measure.measurable_rnDeriv ν m_Y; fun_prop
    have hpos : ∫⁻ x, ENNReal.ofReal
        (((liftMeasure m A ν).rnDeriv m x).toReal *
          Real.log ((liftMeasure m A ν).rnDeriv m x).toReal) ∂m = ∫⁻ y, g_pos y ∂m_Y := by
      calc _ = ∫⁻ x, g_pos (Φ x) ∂m :=
            lintegral_congr_ae (hrn.mono fun x hx ↦ by dsimp only [g_pos]; rw [hx])
        _ = ∫⁻ y, g_pos y ∂(m.map Φ) := (lintegral_map hg_pos hΦ).symm
        _ = ∫⁻ y, g_pos y ∂m_Y := by rw [hm_map]
    have hneg : ∫⁻ x, ENNReal.ofReal
        (-(((liftMeasure m A ν).rnDeriv m x).toReal *
          Real.log ((liftMeasure m A ν).rnDeriv m x).toReal)) ∂m = ∫⁻ y, g_neg y ∂m_Y := by
      calc _ = ∫⁻ x, g_neg (Φ x) ∂m :=
            lintegral_congr_ae (hrn.mono fun x hx ↦ by dsimp only [g_neg]; rw [hx])
        _ = ∫⁻ y, g_neg y ∂(m.map Φ) := (lintegral_map hg_neg hΦ).symm
        _ = ∫⁻ y, g_neg y ∂m_Y := by rw [hm_map]
    by_cases htop : ∫⁻ y, ENNReal.ofReal
        ((ν.rnDeriv m_Y y).toReal * Real.log (ν.rnDeriv m_Y y).toReal) ∂m_Y = ∞
    · rw [TauCeti.potentialEnergy_eq_top_iff.mpr (hpos.trans htop),
        TauCeti.potentialEnergy_eq_top_iff.mpr htop]
    · rw [TauCeti.potentialEnergy_of_lintegral_ne_top (hpos ▸ htop),
        TauCeti.potentialEnergy_of_lintegral_ne_top htop, hpos, hneg]
  have hW_lift (ν₀ ν₁ : Measure Y) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] :
      TauCeti.wassersteinEDist 2 (liftMeasure m A ν₀) (liftMeasure m A ν₁) ≤
        TauCeti.wassersteinEDist 2 ν₀ ν₁ + ENNReal.ofReal c_lift := by
    rw [← tsub_le_iff_right]
    refine TauCeti.le_wassersteinEDist fun q_Y hq_Y ↦ tsub_le_iff_right.mpr ?_
    let q_X : Measure (X × X) := liftCoupling m A q_Y
    have hq_X : TauCeti.IsCoupling q_X (liftMeasure m A ν₀) (liftMeasure m A ν₁) := by
      have h_fst_unit (y : Y) : ((m (A y))⁻¹ • m.restrict (A y)) Set.univ = 1 := by
        rw [smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
          ENNReal.inv_mul_cancel (hApos y).ne' (measure_ne_top m (A y))]
      have h_qX_eq : q_X = ∑ p : Y × Y, q_Y {p} •
          (((m (A p.1))⁻¹ • m.restrict (A p.1)).prod ((m (A p.2))⁻¹ • m.restrict (A p.2))) := by
        ext S hS; rfl
      refine ⟨?_, ?_⟩
      · ext s hs
        rw [Measure.fst_apply hs, h_qX_eq, VoronoiDiscretization.measure_finset_sum_apply]
        simp_rw [← Set.prod_univ]
        have hterm (p : Y × Y) :
            (q_Y {p} • (((m (A p.1))⁻¹ • m.restrict (A p.1)).prod
              ((m (A p.2))⁻¹ • m.restrict (A p.2)))) (s ×ˢ Set.univ) =
            q_Y {p} * ((m (A p.1))⁻¹ * m (s ∩ A p.1)) := by
          rw [smul_apply, smul_eq_mul, Measure.prod_prod, h_fst_unit p.2, mul_one,
            smul_apply, smul_eq_mul, Measure.restrict_apply hs]
        rw [Finset.sum_congr rfl fun p _ ↦ hterm p]
        have hlift_s : liftMeasure m A ν₀ s =
            ∑ y : Y, ν₀ {y} * ((m (A y))⁻¹ * m (s ∩ A y)) := by
          rw [liftMeasure, withDensity_apply _ hs]
          unfold liftDensity
          rw [lintegral_finset_sum_loc (m.restrict s) Finset.univ _
            (fun y _ ↦ measurable_const.indicator (hAm y))]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [lintegral_indicator (hAm y), lintegral_const, Measure.restrict_restrict (hAm y),
            Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Set.inter_comm (A y) s,
            div_eq_mul_inv, mul_comm (ν₀ {y}) _, mul_assoc, mul_left_comm]
        rw [hlift_s, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
        dsimp only
        rw [← Finset.sum_mul]; congr 1
        have hfst := congrArg (· {y₁}) hq_Y.fst_eq
        rw [Measure.fst_apply (measurableSet_singleton y₁), ← Set.prod_univ] at hfst
        rw [← hfst, measure_eq_sum_indicator q_Y ({y₁} ×ˢ Set.univ), Fintype.sum_prod_type]
        symm
        rw [Finset.sum_eq_single y₁
          (fun x _ hx ↦ Finset.sum_eq_zero fun y₂ _ ↦ Set.indicator_of_notMem (by simp [hx]) _)
          (fun hy ↦ (hy (Finset.mem_univ _)).elim)]
        exact Finset.sum_congr rfl fun y₂ _ ↦ Set.indicator_of_mem (by simp) _
      · ext s hs
        rw [Measure.snd_apply hs, h_qX_eq, VoronoiDiscretization.measure_finset_sum_apply]
        simp_rw [← Set.univ_prod]
        have hterm (p : Y × Y) :
            (q_Y {p} • (((m (A p.1))⁻¹ • m.restrict (A p.1)).prod
              ((m (A p.2))⁻¹ • m.restrict (A p.2)))) (Set.univ ×ˢ s) =
            q_Y {p} * ((m (A p.2))⁻¹ * m (s ∩ A p.2)) := by
          rw [smul_apply, smul_eq_mul, Measure.prod_prod, h_fst_unit p.1, one_mul,
            smul_apply, smul_eq_mul, Measure.restrict_apply hs]
        rw [Finset.sum_congr rfl fun p _ ↦ hterm p]
        have hlift_s : liftMeasure m A ν₁ s =
            ∑ y : Y, ν₁ {y} * ((m (A y))⁻¹ * m (s ∩ A y)) := by
          rw [liftMeasure, withDensity_apply _ hs]
          unfold liftDensity
          rw [lintegral_finset_sum_loc (m.restrict s) Finset.univ _
            (fun y _ ↦ measurable_const.indicator (hAm y))]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [lintegral_indicator (hAm y), lintegral_const, Measure.restrict_restrict (hAm y),
            Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Set.inter_comm (A y) s,
            div_eq_mul_inv, mul_comm (ν₁ {y}) _, mul_assoc, mul_left_comm]
        rw [hlift_s, Fintype.sum_prod_type, Finset.sum_comm]
        refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
        dsimp only
        rw [← Finset.sum_mul]; congr 1
        have hsnd := congrArg (· {y₂}) hq_Y.snd_eq
        rw [Measure.snd_apply (measurableSet_singleton y₂), ← Set.univ_prod] at hsnd
        rw [← hsnd, measure_eq_sum_indicator q_Y (Set.univ ×ˢ {y₂}),
          Fintype.sum_prod_type, Finset.sum_comm]
        symm
        rw [Finset.sum_eq_single y₂
          (fun x _ hx ↦ Finset.sum_eq_zero fun y₁ _ ↦ Set.indicator_of_notMem (by simp [hx]) _)
          (fun hy ↦ (hy (Finset.mem_univ _)).elim)]
        exact Finset.sum_congr rfl fun y₁ _ ↦ Set.indicator_of_mem (by simp) _
    have hmap_qX : q_X.map (Prod.map Φ Φ) = q_Y := by
      classical
      have h_fst_unit (y : Y) : ((m (A y))⁻¹ • m.restrict (A y)) (A y) = 1 := by
        rw [smul_apply, smul_eq_mul, Measure.restrict_apply (hAm y), Set.inter_self,
          ENNReal.inv_mul_cancel (hApos y).ne' (measure_ne_top m (A y))]
      ext s hs
      rw [Measure.map_apply (hΦ.prodMap hΦ) hs]
      change (∑ p : Y × Y, q_Y {p} •
          (((m (A p.1))⁻¹ • m.restrict (A p.1)).prod ((m (A p.2))⁻¹ • m.restrict (A p.2))))
          (Prod.map Φ Φ ⁻¹' s) = q_Y s
      rw [VoronoiDiscretization.measure_finset_sum_apply, measure_eq_sum_indicator q_Y s]
      have hterm (p : Y × Y) :
          (q_Y {p} • (((m (A p.1))⁻¹ • m.restrict (A p.1)).prod
            ((m (A p.2))⁻¹ • m.restrict (A p.2)))) (Prod.map Φ Φ ⁻¹' s) =
          Set.indicator s (fun w ↦ q_Y {w}) p := by
        rw [smul_apply, smul_eq_mul]
        have hnorm : (((m (A p.1))⁻¹ • m.restrict (A p.1)).prod
            ((m (A p.2))⁻¹ • m.restrict (A p.2))) (A p.1 ×ˢ A p.2)ᶜ = 0 := by
          rw [Set.compl_prod_eq_union]
          refine measure_union_null ?_ ?_
          · rw [Measure.prod_prod, smul_apply, smul_eq_mul, Measure.restrict_apply (hAm p.1).compl,
              Set.compl_inter_self, measure_empty, mul_zero, zero_mul]
          · simp only [Measure.prod_prod, smul_apply, smul_eq_mul,
              Measure.restrict_apply (hAm p.2).compl, Set.compl_inter_self, measure_empty,
              mul_zero]
        have hinter : (Prod.map Φ Φ ⁻¹' s) ∩ (A p.1 ×ˢ A p.2) =
            if p ∈ s then A p.1 ×ˢ A p.2 else ∅ := by
          split_ifs with hp
          · ext ⟨x₁, x₂⟩
            simp only [mem_inter_iff, mem_preimage, Prod.map_apply, Set.mem_prod,
              and_iff_right_iff_imp]
            intro ⟨hx₁, hx₂⟩
            dsimp only [Φ]
            rw [partProj_eq_of_mem hAd hAu hx₁, partProj_eq_of_mem hAd hAu hx₂]
            exact hp
          · ext ⟨x₁, x₂⟩
            simp only [mem_inter_iff, mem_preimage, Prod.map_apply, Set.mem_prod,
              mem_empty_iff_false, iff_false, not_and]
            intro hx₁ hx₂ hx₃
            dsimp only [Φ] at hx₁
            rw [partProj_eq_of_mem hAd hAu hx₂, partProj_eq_of_mem hAd hAu hx₃] at hx₁
            exact hp hx₁
        have heq_set := measure_inter_add_sdiff
          (μ := ((m (A p.1))⁻¹ • m.restrict (A p.1)).prod ((m (A p.2))⁻¹ • m.restrict (A p.2)))
          (Prod.map Φ Φ ⁻¹' s) ((hAm p.1).prod (hAm p.2))
        have hdiff0 : (((m (A p.1))⁻¹ • m.restrict (A p.1)).prod
            ((m (A p.2))⁻¹ • m.restrict (A p.2))) (Prod.map Φ Φ ⁻¹' s \ A p.1 ×ˢ A p.2) = 0 :=
          measure_mono_null (fun _ hx ↦ hx.2) hnorm
        rw [← heq_set, hdiff0, add_zero, hinter]
        split_ifs with hp
        · rw [Measure.prod_prod, h_fst_unit p.1, h_fst_unit p.2, mul_one, mul_one,
            Set.indicator_of_mem hp]
        · simp [Set.indicator_of_notMem hp]
      exact Finset.sum_congr rfl fun p _ ↦ hterm p
    have : IsProbabilityMeasure q_X := hq_X.isProbabilityMeasure
    have hconst : eLpNorm (fun _ : X × X ↦ ENNReal.ofReal c_lift) 2 q_X = ENNReal.ofReal c_lift :=
      by
      rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero q_X)]; simp
    calc TauCeti.wassersteinEDist 2 (liftMeasure m A ν₀) (liftMeasure m A ν₁)
        ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) 2 q_X :=
          TauCeti.wassersteinEDist_le hq_X 2
      _ ≤ eLpNorm (fun z : X × X ↦ edist (Φ z.1) (Φ z.2) + ENNReal.ofReal c_lift) 2 q_X := by
          refine eLpNorm_mono_eNorm measurable_edist.aestronglyMeasurable fun z ↦ ?_
          simp only [edist_dist, ← ENNReal.ofReal_add dist_nonneg hc_lift]
          exact ENNReal.ofReal_le_ofReal
            (hlift_dist (Φ z.1) (Φ z.2) z.1 (partProj_mem hAu z.1) z.2 (partProj_mem hAu z.2))
      _ ≤ eLpNorm (fun z : X × X ↦ edist (Φ z.1) (Φ z.2)) 2 q_X +
            eLpNorm (fun _ : X × X ↦ ENNReal.ofReal c_lift) 2 q_X := eLpNorm_add_le one_le_two
      _ = eLpNorm (fun p : Y × Y ↦ edist p.1 p.2) 2 (q_X.map (Prod.map Φ Φ)) +
            ENNReal.ofReal c_lift := by
          rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable
            (hΦ.prodMap hΦ).aemeasurable, hconst]
          rfl
      _ = eLpNorm (fun p : Y × Y ↦ edist p.1 p.2) 2 q_Y + ENNReal.ofReal c_lift := by
          rw [hmap_qX]
  have hpush_W (α β : TauCeti.WassersteinSpace 2 X) (α_Y β_Y : TauCeti.WassersteinSpace 2 Y)
      (hα : ((α : ProbabilityMeasure X) : Measure X).map Φ = ((α_Y : ProbabilityMeasure Y) :
      Measure Y))
      (hβ : ((β : ProbabilityMeasure X) : Measure X).map Φ = ((β_Y : ProbabilityMeasure Y) :
      Measure Y)) :
      dist α_Y β_Y ≤ dist α β + c_push := by
    rw [TauCeti.WassersteinSpace.dist_def, TauCeti.WassersteinSpace.dist_def, ← hα, ← hβ]
    have hW := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist α β
    have hed : TauCeti.wassersteinEDist 2
        (((α : ProbabilityMeasure X) : Measure X).map Φ)
        (((β : ProbabilityMeasure X) : Measure X).map Φ) ≤
        TauCeti.wassersteinEDist 2 ((α : ProbabilityMeasure X) : Measure X)
          ((β : ProbabilityMeasure X) : Measure X) + ENNReal.ofReal c_push := by
      rw [← tsub_le_iff_right]
      refine TauCeti.le_wassersteinEDist fun π hπ ↦ tsub_le_iff_right.mpr ?_
      have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
      have hconst : eLpNorm (fun _ : X × X ↦ ENNReal.ofReal c_push) 2 π =
          ENNReal.ofReal c_push := by
        rw [eLpNorm_const _ two_ne_zero (IsProbabilityMeasure.ne_zero π)]; simp
      calc TauCeti.wassersteinEDist 2
            (((α : ProbabilityMeasure X) : Measure X).map Φ)
            (((β : ProbabilityMeasure X) : Measure X).map Φ)
          ≤ eLpNorm (fun p : Y × Y ↦ edist p.1 p.2) 2 (π.map (Prod.map Φ Φ)) :=
            TauCeti.wassersteinEDist_le (hπ.map hΦ hΦ) 2
        _ = eLpNorm (fun z : X × X ↦ edist (Φ z.1) (Φ z.2)) 2 π := by
            rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable
              (hΦ.prodMap hΦ).aemeasurable]; rfl
        _ ≤ eLpNorm (fun z : X × X ↦ edist z.1 z.2) 2 π + ENNReal.ofReal c_push := by
            rw [← hconst]
            refine (eLpNorm_mono_eNorm
              (measurable_edist.comp (hΦ.prodMap hΦ)).aestronglyMeasurable fun z ↦ ?_).trans
              (eLpNorm_add_le one_le_two)
            simp only [eNorm_eq_self, Pi.add_apply, edist_dist]
            rw [← ENNReal.ofReal_add dist_nonneg hc_push]
            exact ENNReal.ofReal_le_ofReal
              (hpush_dist (Φ z.1) (Φ z.2) z.1 (partProj_mem hAu z.1) z.2 (partProj_mem hAu z.2))
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hW, ENNReal.ofReal_ne_top⟩) hed
    rwa [ENNReal.toReal_add hW ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc_push] at hle
  intro μ₀ μ₁ _ _ _ _ hE₀ hE₁ t ht
  have : IsProbabilityMeasure (liftMeasure m A ((μ₀ : ProbabilityMeasure Y) : Measure Y)) :=
    hprob_lift _
  have : IsProbabilityMeasure (liftMeasure m A ((μ₁ : ProbabilityMeasure Y) : Measure Y)) :=
    hprob_lift _
  let p0_X : ProbabilityMeasure X :=
    (liftMeasure m A ((μ₀ : ProbabilityMeasure Y) : Measure Y)).toProbabilityMeasure
  let p1_X : ProbabilityMeasure X :=
    (liftMeasure m A ((μ₁ : ProbabilityMeasure Y) : Measure Y)).toProbabilityMeasure
  let μ0_X : TauCeti.WassersteinSpace 2 X := TauCeti.WassersteinSpace.mk p0_X
    (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ hX_bdd (.of_forall mem_univ))
  let μ1_X : TauCeti.WassersteinSpace 2 X := TauCeti.WassersteinSpace.mk p1_X
    (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ hX_bdd (.of_forall mem_univ))
  have hμ0_coe : ((μ0_X : ProbabilityMeasure X) : Measure X) =
      liftMeasure m A ((μ₀ : ProbabilityMeasure Y) : Measure Y) := by simp [μ0_X, p0_X]
  have hμ1_coe : ((μ1_X : ProbabilityMeasure X) : Measure X) =
      liftMeasure m A ((μ₁ : ProbabilityMeasure Y) : Measure Y) := by simp [μ1_X, p1_X]
  have hac_0 : ((μ0_X : ProbabilityMeasure X) : Measure X) ≪ m :=
    hμ0_coe ▸ withDensity_absolutelyContinuous m _
  have hac_1 : ((μ1_X : ProbabilityMeasure X) : Measure X) ≪ m :=
    hμ1_coe ▸ withDensity_absolutelyContinuous m _
  have hEnt0 : TauCeti.boltzmannEntropy m ((μ0_X : ProbabilityMeasure X) : Measure X) =
      TauCeti.boltzmannEntropy M_Y.reference ((μ₀ : ProbabilityMeasure Y) : Measure Y) := by
    rw [hμ0_coe, TauCeti.MetricMeasureSpace.reference_ofFinite]; exact hEnt_lift _
  have hEnt1 : TauCeti.boltzmannEntropy m ((μ1_X : ProbabilityMeasure X) : Measure X) =
      TauCeti.boltzmannEntropy M_Y.reference ((μ₁ : ProbabilityMeasure Y) : Measure Y) := by
    rw [hμ1_coe, TauCeti.MetricMeasureSpace.reference_ofFinite]; exact hEnt_lift _
  have hdist_lift : dist μ0_X μ1_X ≤ dist μ₀ μ₁ + c_lift := by
    rw [TauCeti.WassersteinSpace.dist_def, TauCeti.WassersteinSpace.dist_def, hμ0_coe, hμ1_coe]
    have hW := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ₀ μ₁
    have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hW, ENNReal.ofReal_ne_top⟩)
      (hW_lift ((μ₀ : ProbabilityMeasure Y) : Measure Y) ((μ₁ : ProbabilityMeasure Y) : Measure Y))
    rwa [ENNReal.toReal_add hW ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hc_lift] at hle
  obtain ⟨γ_X, hac_γX, _hb_γX, hrough_X, hconv_X⟩ :=
    hcurv hac_0 hac_1 (hX_bdd.subset (subset_univ _)) (hX_bdd.subset (subset_univ _))
      (hEnt0 ▸ hE₀) (hEnt1 ▸ hE₁) t ht
  have hmap_μ₀ : ((μ0_X : ProbabilityMeasure X) : Measure X).map Φ =
      ((μ₀ : ProbabilityMeasure Y) : Measure Y) := by rw [hμ0_coe]; exact hmap_lift _
  have hmap_μ₁ : ((μ1_X : ProbabilityMeasure X) : Measure X).map Φ =
      ((μ₁ : ProbabilityMeasure Y) : Measure Y) := by rw [hμ1_coe]; exact hmap_lift _
  let p_η : ProbabilityMeasure Y :=
    (((γ_X : ProbabilityMeasure X) : Measure X).map Φ).toProbabilityMeasure
  let η : TauCeti.WassersteinSpace 2 Y := TauCeti.WassersteinSpace.mk p_η
    (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded y₀ hY_bdd (.of_forall mem_univ))
  have hη_coe : ((η : ProbabilityMeasure Y) : Measure Y) =
      ((γ_X : ProbabilityMeasure X) : Measure X).map Φ := by simp [η, p_η]
  have hac_η : ((η : ProbabilityMeasure Y) : Measure Y) ≪ M_Y.reference := fun s hs0 ↦ by
    classical
    rw [measure_eq_sum_indicator _ s]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hy : y ∈ s
    · rw [Set.indicator_of_mem hy]
      have h0 : M_Y.reference {y} = 0 := le_antisymm
        ((measure_mono (Set.singleton_subset_iff.mpr hy)).trans_eq hs0) zero_le
      rw [TauCeti.MetricMeasureSpace.reference_ofFinite, hmY_single y] at h0
      exact ((hApos y).ne' h0).elim
    · exact Set.indicator_of_notMem hy _
  have hrough_Y : IsRoughIntermediate h₀ μ₀ μ₁ t η := by
    refine ⟨?_, ?_⟩
    · have h1 := hpush_W μ0_X γ_X μ₀ η hmap_μ₀ hη_coe.symm
      nlinarith [ht.1, ht.2, hrough_X.1, hdist_lift, hh₀, h1]
    · have h2 := hpush_W γ_X μ1_X η μ₁ hη_coe.symm hmap_μ₁
      have ht'₀ : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      nlinarith [ht.1, ht.2, hrough_X.2, hdist_lift, hh₀, h2]
  refine ⟨η, hac_η, hY_bdd.subset (subset_univ _), hrough_Y, ?_⟩
  have hE_push : TauCeti.boltzmannEntropy M_Y.reference ((η : ProbabilityMeasure Y) : Measure Y) ≤
      TauCeti.boltzmannEntropy m ((γ_X : ProbabilityMeasure X) : Measure X) := by
    rw [hη_coe, TauCeti.MetricMeasureSpace.reference_ofFinite]
    dsimp only [m_Y]
    rw [← map_partProj_eq_sum_smul_dirac m hAm hAd hAu]
    exact boltzmannEntropy_map_le m ((γ_X : ProbabilityMeasure X) : Measure X) hΦ
  have hW_plus_le : perturbedWassersteinPlus h₀
      ((μ₀ : ProbabilityMeasure Y) : Measure Y) ((μ₁ : ProbabilityMeasure Y) : Measure Y) ≤
      perturbedWassersteinPlus h₁
        ((μ0_X : ProbabilityMeasure X) : Measure X)
        ((μ1_X : ProbabilityMeasure X) : Measure X) := by
    have hed : perturbedWassersteinEDistPlus h₀
        ((μ₀ : ProbabilityMeasure Y) : Measure Y) ((μ₁ : ProbabilityMeasure Y) : Measure Y) ≤
        perturbedWassersteinEDistPlus h₁
          ((μ0_X : ProbabilityMeasure X) : Measure X)
          ((μ1_X : ProbabilityMeasure X) : Measure X) := by
      refine le_iInf₂ fun q hq ↦ ?_
      have hc : TauCeti.IsCoupling (q.map (Prod.map Φ Φ))
          ((μ₀ : ProbabilityMeasure Y) : Measure Y)
          ((μ₁ : ProbabilityMeasure Y) : Measure Y) := by
        simpa [hmap_μ₀, hmap_μ₁] using hq.map hΦ hΦ
      refine (iInf₂_le (q.map (Prod.map Φ Φ)) hc).trans ?_
      have hcost_m : Measurable fun p : Y × Y ↦ ENNReal.ofReal ((max (dist p.1 p.2 - h₀) 0) ^ 2) :=
        by fun_prop
      rw [lintegral_map hcost_m (hΦ.prodMap hΦ)]
      have hpt : ∀ z : X × X,
          ENNReal.ofReal ((max (dist (Φ z.1) (Φ z.2) - h₀) 0) ^ 2) ≤
            ENNReal.ofReal ((max (dist z.1 z.2 - h₁) 0) ^ 2) := fun z ↦ by
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _) ?_ 2)
        refine max_le ?_ (le_max_right _ _)
        have hd := hpush_dist (Φ z.1) (Φ z.2) z.1 (partProj_mem hAu z.1) z.2 (partProj_mem hAu z.2)
        exact le_trans (by linarith) (le_max_left _ _)
      exact ENNReal.rpow_le_rpow (lintegral_mono hpt) (by positivity)
    have hne : perturbedWassersteinEDistPlus h₁
        ((μ0_X : ProbabilityMeasure X) : Measure X)
        ((μ1_X : ProbabilityMeasure X) : Measure X) ≠ ⊤ := by
      have hfin_X : (∫⁻ z : X × X, ENNReal.ofReal ((max (dist z.1 z.2 - h₁) 0) ^ 2)
          ∂(((μ0_X : ProbabilityMeasure X) : Measure X).prod
            ((μ1_X : ProbabilityMeasure X) : Measure X))) ^ (1 / 2 : ℝ) < ⊤ := by
        obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp hX_bdd
        refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
        have hbd_lint : ∫⁻ z : X × X, ENNReal.ofReal ((max (dist z.1 z.2 - h₁) 0) ^ 2)
            ∂(((μ0_X : ProbabilityMeasure X) : Measure X).prod
              ((μ1_X : ProbabilityMeasure X) : Measure X)) ≤
            ENNReal.ofReal ((max D 0) ^ 2) * 1 := by
          rw [← measure_univ (μ := (((μ0_X : ProbabilityMeasure X) : Measure X).prod
              ((μ1_X : ProbabilityMeasure X) : Measure X))), ← setLIntegral_const Set.univ,
            ← setLIntegral_univ]
          refine lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal
            (pow_le_pow_left₀ (le_max_right _ _)
              (max_le (by linarith [hD (mem_univ z.1) (mem_univ z.2), le_max_left D 0])
                (le_max_right _ _)) 2)
        exact (hbd_lint.trans_lt (by simp [ENNReal.ofReal_lt_top])).ne
      exact ne_top_of_le_ne_top hfin_X.ne
        (iInf₂_le _ ⟨Measure.fst_prod, Measure.snd_prod⟩)
    exact ENNReal.toReal_mono hne hed
  have hquad_le : (K / 2 * t * (1 - t) *
      (perturbedWassersteinSigned K h₀
        ((μ₀ : ProbabilityMeasure Y) : Measure Y)
        ((μ₁ : ProbabilityMeasure Y) : Measure Y)) ^ 2 : ℝ) ≤
      (K / 2 * t * (1 - t) *
        (perturbedWassersteinSigned K h₁
          ((μ0_X : ProbabilityMeasure X) : Measure X)
          ((μ1_X : ProbabilityMeasure X) : Measure X)) ^ 2 : ℝ) := by
    simp only [perturbedWassersteinSigned]
    split_ifs
    · refine mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ENNReal.toReal_nonneg hW_plus_le 2) ?_
      exact mul_nonneg (mul_nonneg (div_nonneg hK zero_le_two) ht.1) (sub_nonneg.mpr ht.2)
  calc TauCeti.boltzmannEntropy M_Y.reference ((η : ProbabilityMeasure Y) : Measure Y)
      ≤ TauCeti.boltzmannEntropy m ((γ_X : ProbabilityMeasure X) : Measure X) := hE_push
    _ ≤ (1 - t : EReal) * TauCeti.boltzmannEntropy m ((μ0_X : ProbabilityMeasure X) : Measure X) +
          (t : EReal) * TauCeti.boltzmannEntropy m ((μ1_X : ProbabilityMeasure X) : Measure X) -
          ((K / 2 * t * (1 - t) * (perturbedWassersteinSigned K h₁
            ((μ0_X : ProbabilityMeasure X) : Measure X)
            ((μ1_X : ProbabilityMeasure X) : Measure X)) ^ 2 : ℝ) : EReal) := hconv_X
    _ ≤ (1 - t : EReal) * TauCeti.boltzmannEntropy M_Y.reference
            ((μ₀ : ProbabilityMeasure Y) : Measure Y) +
          (t : EReal) * TauCeti.boltzmannEntropy M_Y.reference
            ((μ₁ : ProbabilityMeasure Y) : Measure Y) -
          ((K / 2 * t * (1 - t) * (perturbedWassersteinSigned K h₀
            ((μ₀ : ProbabilityMeasure Y) : Measure Y)
            ((μ₁ : ProbabilityMeasure Y) : Measure Y)) ^ 2 : ℝ) : EReal) := by
        rw [hEnt0, hEnt1]
        exact EReal.sub_le_sub le_rfl (EReal.coe_le_coe_iff.mpr hquad_le)

/-- Discretizing `IntervalMMS R` (`R = (k : ℝ) / 2`, `k ≥ 1`) onto `Y = Fin k` equipped with any
metric `dist i j = |(i : ℝ) - (j : ℝ)|` yields uniform positive `RoughCurv`. -/
-- tier: T2
theorem intervalUniformPartition_roughCurv {Y : Type*}
    [Fintype Y] [Nonempty Y] [MetricSpace Y] [CompleteSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] [BorelSpace Y]
    {k : ℕ} (hk : 1 ≤ k) (eY : Y ≃ Fin k)
    (hdist : ∀ y₁ y₂ : Y, dist y₁ y₂ = |((eY y₁ : ℕ) : ℝ) - ((eY y₂ : ℕ) : ℝ)|)
    {c_lift c_push h : ℝ} (hc_lift : 1 ≤ c_lift) (hc_push : 1 ≤ c_push)
    (hh : c_lift + c_push < h) :
    let R : ℝ := (k : ℝ) / 2
    let h₁ : ℝ := min (h - c_lift - c_push) (2 * R)
    let K_loc : ℝ := Real.pi * h₁ ^ 2 / (16 * R ^ 4)
    let m_Y : Measure Y := ∑ _y : Y, (ENNReal.ofReal (k : ℝ))⁻¹ • Measure.dirac _y
    have : IsFiniteMeasure m_Y := ⟨by
      rw [VoronoiDiscretization.measure_finset_sum_apply]
      exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.mul_lt_top
        (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (Nat.cast_pos.mpr hk))) (by simp)⟩
    RoughCurv (TauCeti.MetricMeasureSpace.ofFinite m_Y) h K_loc := by
  intro R h₁ K_loc m_Y _
  have : NeZero k := ⟨by omega⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hR_pos : 0 < R := by positivity
  have hh₁_pos : 0 < h₁ := lt_min (by linarith) (by positivity)
  have hR_ge : h₁ / 2 ≤ R := by linarith [min_le_right (h - c_lift - c_push) (2 * R)]
  have hK_nn : 0 ≤ K_loc := by positivity
  have : IsProbabilityMeasure (IntervalMMS R).reference := by
    rw [IntervalMMS, TauCeti.MetricMeasureSpace.reference_ofFinite]
    exact intervalMeasure_isProbability hR_pos
  let cell (y : Y) : Set (IntervalCarrier R) :=
    let i := (eY y : ℕ)
    Subtype.val ⁻¹' (if i + 1 =
      k then Icc (-R + (i : ℝ)) R else Ico (-R + (i : ℝ)) (-R + (i : ℝ) + 1))
  have hAm (y : Y) : MeasurableSet (cell y) := by
    dsimp only [cell]
    split_ifs <;> [exact measurableSet_Icc.preimage continuous_subtype_val.measurable;
      exact measurableSet_Ico.preimage continuous_subtype_val.measurable]
  have hAd : Pairwise (Function.onFun Disjoint cell) := by
    intro y₁ y₂ hy
    dsimp only [Function.onFun, cell]
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    have hne : (eY y₁ : ℕ) ≠ (eY y₂ : ℕ) := fun h ↦ hy (eY.injective (Fin.ext h))
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk₁ : (eY y₁ : ℕ) + 1 ≠ k := by omega
      rw [mem_preimage] at hx₁
      split_ifs at hx₁ with hbad
      · exact absurd hbad hk₁
      · have hx₂_lb : -R + ((eY y₂ : ℕ) : ℝ) ≤ x.1 := by
          rw [mem_preimage] at hx₂
          split_ifs at hx₂ <;> exact hx₂.1
        have hle : ((eY y₁ : ℕ) + 1 : ℝ) ≤ ((eY y₂ : ℕ) : ℝ) := by exact_mod_cast hlt
        linarith [hx₁.2]
    · have hk₂ : (eY y₂ : ℕ) + 1 ≠ k := by omega
      rw [mem_preimage] at hx₂
      split_ifs at hx₂ with hbad
      · exact absurd hbad hk₂
      · have hx₁_lb : -R + ((eY y₁ : ℕ) : ℝ) ≤ x.1 := by
          rw [mem_preimage] at hx₁
          split_ifs at hx₁ <;> exact hx₁.1
        have hle : ((eY y₂ : ℕ) + 1 : ℝ) ≤ ((eY y₁ : ℕ) : ℝ) := by exact_mod_cast hgt
        linarith [hx₂.2]
  have hAu : (⋃ y : Y, cell y) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    have hx_nn : 0 ≤ x.1 + R := by linarith [x.2.1]
    have hx_le : x.1 + R ≤ k := by
      have : x.1 ≤ R := x.2.2
      dsimp only [R] at this ⊢; linarith
    let i_nat := min (Nat.floor (x.1 + R)) (k - 1)
    have hi_lt : i_nat < k := lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hk Nat.zero_lt_one)
    refine ⟨eY.symm ⟨i_nat, hi_lt⟩, ?_⟩
    dsimp only [cell]
    rw [Equiv.apply_symm_apply, mem_preimage]
    split_ifs with htop
    · refine ⟨?_, x.2.2⟩
      have hfl : (i_nat : ℝ) ≤ x.1 + R :=
        (Nat.cast_le.mpr (Nat.min_le_left _ _)).trans (Nat.floor_le hx_nn)
      linarith
    · refine ⟨?_, ?_⟩
      · have hfl : (i_nat : ℝ) ≤ x.1 + R :=
          (Nat.cast_le.mpr (Nat.min_le_left _ _)).trans (Nat.floor_le hx_nn)
        linarith
      · have hmin : Nat.floor (x.1 + R) < k - 1 := by
          by_contra hge
          have hge' : k - 1 ≤ Nat.floor (x.1 + R) := le_of_not_gt hge
          have heq : i_nat = k - 1 := Nat.min_eq_right hge'
          change i_nat + 1 ≠ k at htop
          omega
        have heq_fl : i_nat = Nat.floor (x.1 + R) := Nat.min_eq_left hmin.le
        change x.1 < -R + (i_nat : ℝ) + 1
        rw [heq_fl]
        have hlt_fl := Nat.lt_floor_add_one (x.1 + R)
        linarith
  have hmass (y : Y) : (IntervalMMS R).reference (cell y) = (ENNReal.ofReal (k : ℝ))⁻¹ := by
    have hemb : MeasurableEmbedding (Subtype.val : IntervalCarrier R → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    rw [IntervalMMS, TauCeti.MetricMeasureSpace.reference_ofFinite]
    dsimp only [intervalMeasure]
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs ↦ hemb.measurableSet_image.mpr hs) _ (hAm y),
      smul_apply, smul_eq_mul, Measure.restrict_apply (hemb.measurableSet_image.mpr (hAm y))]
    have hvol_cell : volume (Subtype.val '' cell y ∩ Icc (-R) R) = 1 := by
      have hi_lt : (eY y : ℕ) < k := (eY y).2
      by_cases htop : (eY y : ℕ) + 1 = k
      · have himg : Subtype.val '' cell y ∩ Icc (-R) R = Icc (-R + ((eY y : ℕ) : ℝ)) R := by
          ext t
          simp only [cell, htop, ↓reduceIte, mem_inter_iff, mem_image, mem_preimage,
            Subtype.exists, exists_and_right, exists_eq_right]
          constructor
          · rintro ⟨⟨ht_cc, ht⟩, _⟩; exact ht
          · intro ht
            have hcc : t ∈ Icc (-R) R :=
              ⟨by linarith [ht.1, show (0 : ℝ) ≤ (eY y : ℕ) from Nat.cast_nonneg _], ht.2⟩
            exact ⟨⟨hcc, ht⟩, hcc⟩
        have hlen : R - (-R + ((eY y : ℕ) : ℝ)) = 1 := by
          have hcast : ((eY y : ℕ) : ℝ) + 1 = k := by exact_mod_cast htop
          dsimp only [R]; linarith
        rw [himg, Real.volume_Icc, hlen, ENNReal.ofReal_one]
      · have himg : Subtype.val '' cell y ∩ Icc (-R) R =
            Ico (-R + ((eY y : ℕ) : ℝ)) (-R + ((eY y : ℕ) : ℝ) + 1) := by
          have hle_R : -R + ((eY y : ℕ) : ℝ) + 1 ≤ R := by
            have hcast : ((eY y : ℕ) : ℝ) + 1 ≤ k := by exact_mod_cast hi_lt
            dsimp only [R]; linarith
          ext t
          simp only [cell, htop, ↓reduceIte, mem_inter_iff, mem_image, mem_preimage,
            Subtype.exists, exists_and_right, exists_eq_right]
          constructor
          · rintro ⟨⟨ht_cc, ht⟩, _⟩; exact ht
          · intro ht
            have hy_nn : (0 : ℝ) ≤ (eY y : ℕ) := Nat.cast_nonneg _
            have hcc : t ∈ Icc (-R) R :=
              ⟨by linarith [ht.1], ht.2.le.trans hle_R⟩
            exact ⟨⟨hcc, ht⟩, hcc⟩
        rw [himg, Real.volume_Ico, show (-R + ((eY y : ℕ) : ℝ) + 1) - (-R + ((eY y : ℕ) : ℝ)) =
          1 by ring,
          ENNReal.ofReal_one]
    rw [hvol_cell, mul_one, show 2 * R = (k : ℝ) by dsimp only [R]; ring]
  have hcell_bounds (y : Y) {x : IntervalCarrier R} (hx : x ∈ cell y) :
      -R + ((eY y : ℕ) : ℝ) ≤ x.1 ∧ x.1 ≤ -R + ((eY y : ℕ) : ℝ) + 1 := by
    dsimp only [cell] at hx
    rw [mem_preimage] at hx
    split_ifs at hx with htop
    · have hk_eq : -R + ((eY y : ℕ) : ℝ) + 1 = R := by
        have hcast : ((eY y : ℕ) : ℝ) + 1 = k := by exact_mod_cast htop
        dsimp only [R]; linarith
      exact ⟨hx.1, hx.2.trans hk_eq.symm.le⟩
    · exact ⟨hx.1, hx.2.le⟩
  have hlift_dist (y₁ y₂ : Y) (x₁ : IntervalCarrier R) (hx₁ : x₁ ∈ cell y₁)
      (x₂ : IntervalCarrier R) (hx₂ : x₂ ∈ cell y₂) : dist x₁ x₂ ≤ dist y₁ y₂ + c_lift := by
    have hb₁ := hcell_bounds y₁ hx₁
    have hb₂ := hcell_bounds y₂ hx₂
    rw [Subtype.dist_eq, Real.dist_eq, hdist y₁ y₂]
    have habs : |x₁.1 - x₂.1| ≤ |((eY y₁ : ℕ) : ℝ) - ((eY y₂ : ℕ) : ℝ)| + 1 := by
      have hsub := abs_le.mp (le_rfl : |((eY y₁ : ℕ) : ℝ) - ((eY y₂ : ℕ) : ℝ)| ≤ _)
      rw [abs_le]
      constructor <;> linarith [hb₁.1, hb₁.2, hb₂.1, hb₂.2, hsub.1, hsub.2]
    linarith
  have hpush_dist (y₁ y₂ : Y) (x₁ : IntervalCarrier R) (hx₁ : x₁ ∈ cell y₁)
      (x₂ : IntervalCarrier R) (hx₂ : x₂ ∈ cell y₂) : dist y₁ y₂ ≤ dist x₁ x₂ + c_push := by
    have hb₁ := hcell_bounds y₁ hx₁
    have hb₂ := hcell_bounds y₂ hx₂
    rw [Subtype.dist_eq, Real.dist_eq, hdist y₁ y₂]
    have habs : |((eY y₁ : ℕ) : ℝ) - ((eY y₂ : ℕ) : ℝ)| ≤ |x₁.1 - x₂.1| + 1 := by
      have hsub := abs_le.mp (le_rfl : |x₁.1 - x₂.1| ≤ _)
      rw [abs_le]
      constructor <;> linarith [hb₁.1, hb₁.2, hb₂.1, hb₂.2, hsub.1, hsub.2]
    linarith
  have hh₁_le : h₁ ≤ h - c_lift - c_push := min_le_left _ _
  have hpart := roughCurv_of_roughCurv_partition (IntervalMMS R) (c_lift := c_lift)
    (c_push := c_push) (h₀ := h) hK_nn hh₁_pos.le
    (intervalMMS_roughCurv_pos hh₁_pos hR_ge) cell hAm hAd hAu
    (fun y ↦ by rw [hmass y]; exact ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top |>.bot_lt)
    (by linarith [hc_lift]) (by linarith [hc_push])
    (by linarith [hh₁_le])
    hlift_dist hpush_dist
  simpa only [hmass] using hpart

/-- Unweighted cycle graph $C_n$ on `Fin n` (`u` adjacent to `u ± 1 mod n`). -/
def CycleGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u.1 ≠ v.1 ∧ ((u.1 + 1) % n = v.1 ∨ (v.1 + 1) % n = u.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- `CycleGraph n` is connected whenever `3 ≤ n`. -/
-- tier: T2
theorem cycleGraph_connected {n : ℕ} (hn : 3 ≤ n) : (CycleGraph n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hwalk : ∀ (u : Fin n) (k : ℕ),
      ∃ w : (CycleGraph n).Walk u ⟨(u.1 + k) % n, Nat.mod_lt _ (by omega)⟩, w.length = k := by
    intro u k
    induction k with
    | zero =>
      refine ⟨(SimpleGraph.Walk.nil).copy rfl (Fin.ext (by simp [Nat.mod_eq_of_lt u.2])),
        by simp⟩
    | succ k ih =>
      obtain ⟨w, hw⟩ := ih
      let x : Fin n := ⟨(u.1 + k) % n, Nat.mod_lt _ (by omega)⟩
      let y : Fin n := ⟨(u.1 + (k + 1)) % n, Nat.mod_lt _ (by omega)⟩
      have hx1 : (x.1 + 1) % n = y.1 := by
        dsimp only [x, y]
        rw [← add_assoc, Nat.mod_add_mod]
      have hadj : (CycleGraph n).Adj x y := by
        refine ⟨?_, Or.inl hx1⟩
        intro hxy
        have hx := x.2
        rw [hxy] at hx1
        have hbad : (y.1 + 1) % n = y.1 := hx1
        have hy := y.2
        rcases eq_or_lt_of_le (show y.1 + 1 ≤ n by omega) with heq | hlt
        · rw [heq, Nat.mod_self] at hbad; omega
        · rw [Nat.mod_eq_of_lt hlt] at hbad; omega
      exact ⟨w.concat hadj, by simp [hw]⟩
  refine ⟨fun u v ↦ ?_⟩
  have hlt : v.1 < n := v.2
  obtain ⟨w, _⟩ := hwalk u ((n - u.1 + v.1) % n)
  refine ⟨w.copy rfl (Fin.ext ?_)⟩
  have hmod : (u.1 + (n - u.1 + v.1) % n) % n = v.1 := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show u.1 + (n - u.1 + v.1) = n + v.1 by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
  exact hmod

/-- Exact geodesic graph distance on `CycleGraph n` (`3 ≤ n`):
`dist(u, v) = min ((v - u) mod n) ((u - v) mod n)`. -/
-- tier: T2
theorem cycleGraph_dist_eq {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    (CycleGraph n).dist u v = min ((n - u.1 + v.1) % n) ((n - v.1 + u.1) % n) := by
  let d (a b : Fin n) : ℕ := (n - a.1 + b.1) % n
  let cdist (a b : Fin n) : ℕ := min (d a b) (d b a)
  have hd_lt : ∀ a b : Fin n, d a b < n := fun a b ↦ Nat.mod_lt _ (by omega)
  have hd_zero_iff : ∀ a b : Fin n, d a b = 0 ↔ a.1 = b.1 := by
    intro a b
    have ha := a.2; have hb := b.2
    dsimp only [d]
    constructor
    · intro h0
      have hdiv : n ∣ n - a.1 + b.1 := Nat.dvd_of_mod_eq_zero h0
      rcases hdiv with ⟨q, hq⟩
      have hpos : 0 < n - a.1 + b.1 := by omega
      have hlt : n - a.1 + b.1 < 2 * n := by omega
      rcases (by omega : q = 0 ∨ q = 1 ∨ 2 ≤ q) with rfl | rfl | hq2
      · omega
      · omega
      · nlinarith
    · intro heq; rw [heq, show n - b.1 + b.1 = n by omega, Nat.mod_self]
  have hd_succ_left : ∀ {a b c : Fin n}, (a.1 + 1) % n = b.1 → d a c = (d b c + 1) % n := by
    intro a b c hab
    have ha := a.2; have hb := b.2; have hc := c.2
    dsimp only [d]
    have hmod_step : ((n - b.1 + c.1) % n + 1) % n = (n - b.1 + c.1 + 1) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod_step, ← hab]
    rcases eq_or_lt_of_le (show a.1 + 1 ≤ n by omega) with hlast | hlt
    · have h0 : (a.1 + 1) % n = 0 := by rw [hlast, Nat.mod_self]
      rw [h0, Nat.sub_zero, show n + c.1 + 1 = n + (n - a.1 + c.1) by omega, Nat.add_mod_left]
    · rw [Nat.mod_eq_of_lt hlt, show n - a.1 + c.1 = n - (a.1 + 1) + c.1 + 1 by omega]
  have hd_succ_right : ∀ {a b c : Fin n}, (a.1 + 1) % n = b.1 → d c b = (d c a + 1) % n := by
    intro a b c hab
    have ha := a.2; have hb := b.2; have hc := c.2
    dsimp only [d]
    have hmod_step : ((n - c.1 + a.1) % n + 1) % n = (n - c.1 + a.1 + 1) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod_step, ← hab]
    rcases eq_or_lt_of_le (show a.1 + 1 ≤ n by omega) with hlast | hlt
    · have h0 : (a.1 + 1) % n = 0 := by rw [hlast, Nat.mod_self]
      rw [h0, add_zero, show n - c.1 + a.1 + 1 = n + (n - c.1) by omega, Nat.add_mod_left]
    · rw [Nat.mod_eq_of_lt hlt, Nat.add_assoc]
  have hone : ∀ {a b c : Fin n}, (a.1 + 1) % n = b.1 → cdist a c ≤ cdist b c + 1 := by
    intro a b c hab
    have hL := hd_succ_left (c := c) hab
    have hR := hd_succ_right (c := c) hab
    dsimp only [cdist]
    by_cases hle : d b c ≤ d c b
    · rw [min_eq_left hle]
      exact (min_le_left _ _).trans (by rw [hL]; exact Nat.mod_le _ n)
    · have hlt : d c b < d b c := lt_of_not_ge hle
      rw [min_eq_right hlt.le]
      rcases Nat.eq_zero_or_pos (d c b) with hc0 | hcpos
      · have hbc : c.1 = b.1 := (hd_zero_iff c b).mp hc0
        have hba : (a.1 + 1) % n = c.1 := hab.trans hbc.symm
        have hac1 : d a c = 1 := by
          have ha := a.2; have hc := c.2
          dsimp only [d]
          rw [← hba]
          rcases eq_or_lt_of_le (show a.1 + 1 ≤ n by omega) with hlast | hlt'
          · rw [hlast, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.mod_eq_of_lt hlt', show n - a.1 + (a.1 + 1) = n + 1 by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        exact (min_le_left _ _).trans (by rw [hac1]; omega)
      · have hca_lt : d c a + 1 < n := by
          have h1 := hd_lt c a
          by_contra hge
          have heq : d c a + 1 = n := by omega
          rw [heq, Nat.mod_self] at hR
          omega
        rw [Nat.mod_eq_of_lt hca_lt] at hR
        exact (min_le_right _ _).trans (by omega)
  have hrev : ∀ {a b c : Fin n}, (b.1 + 1) % n = a.1 → cdist a c ≤ cdist b c + 1 := by
    intro a b c hba
    have hL := hd_succ_right (c := c) hba
    have hR := hd_succ_left (c := c) hba
    dsimp only [cdist]
    by_cases hle : d c b ≤ d b c
    · rw [min_eq_right hle]
      exact (min_le_right _ _).trans (by rw [hL]; exact Nat.mod_le _ n)
    · have hlt : d b c < d c b := lt_of_not_ge hle
      rw [min_eq_left hlt.le]
      rcases Nat.eq_zero_or_pos (d b c) with hb0 | hbpos
      · have hbc : b.1 = c.1 := (hd_zero_iff b c).mp hb0
        have hca : (c.1 + 1) % n = a.1 := hbc ▸ hba
        have hca1 : d c a = 1 := by
          have hc := c.2; have ha := a.2
          dsimp only [d]
          rw [← hca]
          rcases eq_or_lt_of_le (show c.1 + 1 ≤ n by omega) with hlast | hlt'
          · rw [hlast, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [Nat.mod_eq_of_lt hlt', show n - c.1 + (c.1 + 1) = n + 1 by omega,
              Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        exact (min_le_right _ _).trans (by rw [hca1]; omega)
      · have hac_lt : d a c + 1 < n := by
          have h1 := hd_lt a c
          by_contra hge
          have heq : d a c + 1 = n := by omega
          rw [heq, Nat.mod_self] at hR
          omega
        rw [Nat.mod_eq_of_lt hac_lt] at hR
        exact (min_le_left _ _).trans (by omega)
  have hlb : ∀ {a b : Fin n} (w : (CycleGraph n).Walk a b), cdist a b ≤ w.length := by
    intro a b w
    induction w with
    | nil =>
      simp [cdist, (hd_zero_iff _ _).mpr rfl]
    | @cons a c b hadj _ ih =>
      rcases hadj.2 with h1 | h2
      · exact (hone (c := b) h1).trans (by simp [ih])
      · exact (hrev (c := b) h2).trans (by simp [ih])
  have hwalk : ∀ (a : Fin n) (k : ℕ),
      ∃ w : (CycleGraph n).Walk a ⟨(a.1 + k) % n, Nat.mod_lt _ (by omega)⟩, w.length = k := by
    intro a k
    induction k with
    | zero =>
      refine ⟨(SimpleGraph.Walk.nil).copy rfl (Fin.ext (by simp [Nat.mod_eq_of_lt a.2])),
        by simp⟩
    | succ k ih =>
      obtain ⟨w, hw⟩ := ih
      let x : Fin n := ⟨(a.1 + k) % n, Nat.mod_lt _ (by omega)⟩
      let y : Fin n := ⟨(a.1 + (k + 1)) % n, Nat.mod_lt _ (by omega)⟩
      have hx1 : (x.1 + 1) % n = y.1 := by
        dsimp only [x, y]; rw [← add_assoc, Nat.mod_add_mod]
      have hadj : (CycleGraph n).Adj x y := by
        refine ⟨?_, Or.inl hx1⟩
        intro hxy
        rw [hxy] at hx1
        have hy := y.2
        rcases eq_or_lt_of_le (show y.1 + 1 ≤ n by omega) with heq | hlt
        · rw [heq, Nat.mod_self] at hx1; omega
        · rw [Nat.mod_eq_of_lt hlt] at hx1; omega
      exact ⟨w.concat hadj, by simp [hw]⟩
  apply le_antisymm
  · refine le_min ?_ ?_
    · obtain ⟨w, hw⟩ := hwalk u (d u v)
      have hmod : (u.1 + d u v) % n = v.1 := by
        have hv := v.2
        dsimp only [d]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show u.1 + (n - u.1 + v.1) = n + v.1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hv]
      let hw' : (CycleGraph n).Walk u v := w.copy rfl (Fin.ext hmod)
      have hlen : hw'.length = d u v := (SimpleGraph.Walk.length_copy w rfl (Fin.ext hmod)).trans hw
      exact (SimpleGraph.dist_le hw').trans_eq hlen
    · obtain ⟨w, hw⟩ := hwalk v (d v u)
      have hmod : (v.1 + d v u) % n = u.1 := by
        have hu := u.2
        dsimp only [d]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show v.1 + (n - v.1 + u.1) = n + u.1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hu]
      let hw' : (CycleGraph n).Walk u v := (w.copy rfl (Fin.ext hmod)).reverse
      have hlen : hw'.length = d v u :=
        (SimpleGraph.Walk.length_reverse _).trans
          ((SimpleGraph.Walk.length_copy w rfl (Fin.ext hmod)).trans hw)
      exact (SimpleGraph.dist_le hw').trans_eq hlen
  · obtain ⟨w, hw⟩ := (cycleGraph_connected hn).exists_walk_length_eq_dist u v
    exact hw ▸ hlb w

/-- The diameter of `CycleGraph n` grows linearly: `n / 2 ≤ diam(C_n)` for all `3 ≤ n`. -/
-- tier: T2
theorem cycleGraph_diam_ge {n : ℕ} (hn : 3 ≤ n) : n / 2 ≤ (CycleGraph n).diam := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hed : (CycleGraph n).ediam ≠ ⊤ :=
    SimpleGraph.connected_iff_ediam_ne_top.mp (cycleGraph_connected hn)
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨n / 2, by omega⟩
  have h1 : (n - u.1 + v.1) % n = n / 2 := by
    simp [u, v, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : n / 2 < n)]
  have h2 : n / 2 ≤ (n - v.1 + u.1) % n := by
    simp only [u, v, add_zero]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hd : (CycleGraph n).dist u v = n / 2 := by
    rw [cycleGraph_dist_eq hn, h1]
    exact min_eq_left h2
  exact hd ▸ SimpleGraph.dist_le_diam hed

/-- Vertex type of an isometric arc slab `{0, ..., 2m} ⊂ C_n` (`1 ≤ m`, `4m ≤ n`) endowed with the
restricted `CycleGraph n` shortest-path metric. -/
@[ext]
structure CycleSlabVertex (n m : ℕ) (_hm : 1 ≤ m) (_hn : 4 * m ≤ n) : Type where
  val : Fin (2 * m + 1)

instance (n m : ℕ) (hm : 1 ≤ m) (hn : 4 * m ≤ n) : DecidableEq (CycleSlabVertex n m hm hn) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) CycleSlabVertex.ext_iff.symm

def cycleSlabVertexEquiv (n m : ℕ) (hm : 1 ≤ m) (hn : 4 * m ≤ n) :
    CycleSlabVertex n m hm hn ≃ Fin (2 * m + 1) :=
  ⟨fun v ↦ v.val, fun i ↦ ⟨i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance (n m : ℕ) (hm : 1 ≤ m) (hn : 4 * m ≤ n) : Fintype (CycleSlabVertex n m hm hn) :=
  Fintype.ofEquiv (Fin (2 * m + 1)) (cycleSlabVertexEquiv n m hm hn).symm

instance (n m : ℕ) (hm : 1 ≤ m) (hn : 4 * m ≤ n) : Nonempty (CycleSlabVertex n m hm hn) :=
  ⟨⟨0⟩⟩

/-- Restricted graph distance on `CycleSlabVertex n m hm hn` coming from `(CycleGraph n).dist`. -/
noncomputable instance instMetricSpaceCycleSlabVertex
    (n m : ℕ) (hm : 1 ≤ m) (hn : 4 * m ≤ n) :
    MetricSpace (CycleSlabVertex n m hm hn) where
  dist i j := ((CycleGraph n).dist ⟨i.val.1, by omega⟩ ⟨j.val.1, by omega⟩ : ℝ)
  dist_self i := by simp
  dist_comm i j := by simp [SimpleGraph.dist_comm]
  dist_triangle i j k := by
    exact_mod_cast (cycleGraph_connected (by omega : 3 ≤ n)).dist_triangle
      (u := (⟨i.val.1, by omega⟩ : Fin n)) (v := ⟨j.val.1, by omega⟩) (w := ⟨k.val.1, by omega⟩)
  eq_of_dist_eq_zero {i j} h0 := by
    have h0' : (CycleGraph n).dist ⟨i.val.1, by omega⟩ ⟨j.val.1, by omega⟩ = 0 := by
      exact_mod_cast h0
    obtain ⟨w, hw⟩ := (cycleGraph_connected (by omega : 3 ≤ n)).exists_walk_length_eq_dist
      (⟨i.val.1, by omega⟩ : Fin n) ⟨j.val.1, by omega⟩
    have hlen0 : ∀ {a b : Fin n} (p : (CycleGraph n).Walk a b), p.length = 0 → a = b := by
      intro a b p hp; cases p with | nil => rfl | cons _ _ => simp at hp
    have hval_eq : (⟨i.val.1, by omega⟩ : Fin n).1 = (⟨j.val.1, by omega⟩ : Fin n).1 :=
      congrArg Fin.val (hlen0 w (hw.trans h0'))
    exact CycleSlabVertex.ext (Fin.ext hval_eq)

instance instMeasurableSpaceCycleSlabVertex (n m : ℕ) (hm : 1 ≤ m) (hn : 4 * m ≤ n) :
    MeasurableSpace (CycleSlabVertex n m hm hn) :=
  borel (CycleSlabVertex n m hm hn)

instance instBorelSpaceCycleSlabVertex (n m : ℕ) (hm : 1 ≤ m) (hn : 4 * m ≤ n) :
    BorelSpace (CycleSlabVertex n m hm hn) :=
  ⟨rfl⟩

instance instDiscreteTopologyCycleSlabVertex (n m : ℕ) (hm : 1 ≤ m) (hn : 4 * m ≤ n) :
    DiscreteTopology (CycleSlabVertex n m hm hn) :=
  Finite.instDiscreteTopology

instance instCompactSpaceCycleSlabVertex (n m : ℕ) (hm : 1 ≤ m) (hn : 4 * m ≤ n) :
    CompactSpace (CycleSlabVertex n m hm hn) :=
  ⟨(Set.toFinite (Set.univ : Set (CycleSlabVertex n m hm hn))).isCompact⟩

instance instCompleteSpaceCycleSlabVertex (n m : ℕ) (hm : 1 ≤ m) (hn : 4 * m ≤ n) :
    CompleteSpace (CycleSlabVertex n m hm hn) :=
  completeSpace_of_isComplete_univ isCompact_univ.isComplete

instance instSecondCountableCycleSlabVertex (n m : ℕ) (hm : 1 ≤ m) (hn : 4 * m ≤ n) :
    SecondCountableTopology (CycleSlabVertex n m hm hn) :=
  let _ : TopologicalSpace.SeparableSpace (CycleSlabVertex n m hm hn) :=
    ⟨⟨Set.univ, Set.to_countable Set.univ, dense_univ⟩⟩
  UniformSpace.secondCountable_of_separable _

/-- Metric identification on `CycleSlabVertex`: for `4m ≤ n`, the cycle distance agrees with
`|(i.val : ℕ) - (j.val : ℕ)|`. -/
-- tier: T2
theorem cycleSlab_dist_eq_abs {n m : ℕ} (hm : 1 ≤ m) (hn : 4 * m ≤ n)
    (i j : CycleSlabVertex n m hm hn) :
    dist i j = |((i.val : ℕ) : ℝ) - ((j.val : ℕ) : ℝ)| := by
  change ((CycleGraph n).dist ⟨i.val.1, by omega⟩ ⟨j.val.1, by omega⟩ : ℝ) = _
  rw [cycleGraph_dist_eq (by omega : 3 ≤ n)]
  have hi : i.val.1 < 2 * m + 1 := i.val.2
  have hj : j.val.1 < 2 * m + 1 := j.val.2
  rcases le_or_gt i.val.1 j.val.1 with hij | hji
  · have hvu : (n - i.val.1 + j.val.1) % n = j.val.1 - i.val.1 := by
      rw [show n - i.val.1 + j.val.1 = n + (j.val.1 - i.val.1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
    have huv : j.val.1 - i.val.1 ≤ (n - j.val.1 + i.val.1) % n := by
      rcases eq_or_lt_of_le hij with heq | hlt
      · simp [heq]
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [hvu, min_eq_left huv]
    have hcast : ((j.val.1 - i.val.1 : ℕ) : ℝ) = (j.val.1 : ℝ) - (i.val.1 : ℝ) := by
      rw [Nat.cast_sub hij]
    rw [hcast, abs_of_nonpos (by linarith [show (i.val.1 : ℝ) ≤ j.val.1 from Nat.cast_le.mpr hij])]
    ring
  · have huv : (n - j.val.1 + i.val.1) % n = i.val.1 - j.val.1 := by
      rw [show n - j.val.1 + i.val.1 = n + (i.val.1 - j.val.1) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
    have hvu : i.val.1 - j.val.1 ≤ (n - i.val.1 + j.val.1) % n := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [huv, min_eq_right hvu]
    have hcast : ((i.val.1 - j.val.1 : ℕ) : ℝ) = (i.val.1 : ℝ) - (j.val.1 : ℝ) := by
      rw [Nat.cast_sub hji.le]
    rw [hcast,
      abs_of_nonneg (by linarith [show (j.val.1 : ℝ) ≤ i.val.1 from Nat.cast_le.mpr hji.le])]

/-- Local positive `h-Curv` (`h > 2`) on the isometric `CycleSlabVertex` (`m` fixed, `n ≥ 4m`)
with positive lower curvature bound `K_cyc` independent of `n`, while `diam(C_n) ≥ n / 2 → ∞`. -/
-- tier: T2
theorem cycleGraph_local_pos_curv {n m : ℕ} (hm : 1 ≤ m) (hn : 4 * m ≤ n)
    {h : ℝ} (hh : 2 < h) :
    let k := 2 * m + 1
    let R : ℝ := (k : ℝ) / 2
    let h₁ : ℝ := min (h - 2) (2 * R)
    let K_cyc : ℝ := Real.pi * h₁ ^ 2 / (16 * R ^ 4)
    let m_slab : Measure (CycleSlabVertex n m hm hn) :=
      ∑ y : CycleSlabVertex n m hm hn, (ENNReal.ofReal (k : ℝ))⁻¹ • Measure.dirac y
    have : IsFiniteMeasure m_slab := ⟨by
      rw [VoronoiDiscretization.measure_finset_sum_apply]
      exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.mul_lt_top
        (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (Nat.cast_pos.mpr (by omega)))) (by simp)⟩
    0 < K_cyc ∧
      RoughCurv (TauCeti.MetricMeasureSpace.ofFinite m_slab) h K_cyc ∧
      n / 2 ≤ (CycleGraph n).diam := by
  intro k R h₁ K_cyc m_slab _
  have hk_pos : (0 : ℝ) < k := by positivity
  have hR_pos : 0 < R := by positivity
  have hh₁_pos : 0 < h₁ := lt_min (by linarith) (by positivity)
  have hK_pos : 0 < K_cyc := by positivity
  refine ⟨hK_pos, ?_, cycleGraph_diam_ge (by omega : 3 ≤ n)⟩
  have hcurv := intervalUniformPartition_roughCurv
    (Y := CycleSlabVertex n m hm hn) (hk := (by omega : 1 ≤ k))
    (cycleSlabVertexEquiv n m hm hn) (fun y₁ y₂ ↦ cycleSlab_dist_eq_abs hm hn y₁ y₂)
    (c_lift := 1) (c_push := 1) (h := h) le_rfl le_rfl (by linarith : (1 : ℝ) + 1 < h)
  have heq_h1 : min (h - 1 - 1) (2 * R) = h₁ := by congr 1; ring
  have heq_K : Real.pi * (min (h - 1 - 1) (2 * R)) ^ 2 / (16 * R ^ 4) = K_cyc := by
    rw [heq_h1]
  rw [← heq_K]
  exact hcurv

/-! #### 4C. Explicit Convex $3$-Polytopal Prisms $P_L \subset \mathbb{R}^3$ (`G(P_L) ≅ C_4 × {0,
..., L}`) -/

/-- Combinatorial prism graph `C_4 × {0, ..., L}` on `Bool × Bool × Fin (L + 1)`. -/
def PrismGraph (L : ℕ) : SimpleGraph (Bool × Bool × Fin (L + 1)) where
  Adj u v :=
    (u.2.2 = v.2.2 ∧ (u.1 ≠ v.1 ↔ u.2.1 = v.2.1)) ∨
    (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ (u.2.2.1 + 1 = v.2.2.1 ∨ v.2.2.1 + 1 = u.2.2.1))
  symm := ⟨fun u v h ↦ by
    rcases h with ⟨hj, hσ⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨hj.symm, by
        constructor <;> intro heq <;>
        [exact (hσ.mp heq.symm).symm; exact (hσ.mpr heq.symm).symm]⟩
    · exact Or.inr ⟨h1.symm, h2.symm, h3.symm⟩⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨_, hσ⟩ | ⟨_, _, h3⟩
    · have : u.1 ≠ u.1 := hσ.mpr rfl
      exact this rfl
    · omega⟩

/-- Exact shortest-path distance on `PrismGraph L` equals Hamming distance on `C_4` plus
`|j₁ - j₂|` on `{0, ..., L}`. -/
-- tier: T2
theorem prismGraph_dist_eq (L : ℕ) (u v : Bool × Bool × Fin (L + 1)) :
    (PrismGraph L).dist u v =
      (if u.1 = v.1 then 0 else 1) + (if u.2.1 = v.2.1 then 0 else 1) +
        (max u.2.2.1 v.2.2.1 - min u.2.2.1 v.2.2.1) := by
  let pdist (a b : Bool × Bool × Fin (L + 1)) : ℕ :=
    (if a.1 = b.1 then 0 else 1) + (if a.2.1 = b.2.1 then 0 else 1) +
      (max a.2.2.1 b.2.2.1 - min a.2.2.1 b.2.2.1)
  have hstep : ∀ {a b c : Bool × Bool × Fin (L + 1)},
      (PrismGraph L).Adj a c → pdist a b ≤ pdist c b + 1 := by
    intro a b c hac
    dsimp only [pdist]
    rcases hac with ⟨hj, hσ⟩ | ⟨h1, h2, h3⟩
    · rw [hj]
      by_cases h1 : a.1 = c.1
      · have h2 : a.2.1 ≠ c.2.1 := fun heq ↦ absurd h1 (hσ.mpr heq)
        cases ha1 : a.1 <;> cases hc1 : c.1 <;> cases hb1 : b.1 <;>
          cases ha2 : a.2.1 <;> cases hc2 : c.2.1 <;> cases hb2 : b.2.1 <;>
          simp_all <;> omega
      · have h2 : a.2.1 = c.2.1 := hσ.mp h1
        cases ha1 : a.1 <;> cases hc1 : c.1 <;> cases hb1 : b.1 <;>
          cases ha2 : a.2.1 <;> cases hc2 : c.2.1 <;> cases hb2 : b.2.1 <;>
          simp_all <;> omega
    · rw [h1, h2]
      omega
  have hlb : ∀ {a b : Bool × Bool × Fin (L + 1)} (w : (PrismGraph L).Walk a b),
      pdist a b ≤ w.length := by
    intro a b w
    induction w with
    | nil => simp [pdist]
    | @cons a c b hac _ ih => exact (hstep hac).trans (by simp [ih])
  have hpath_j : ∀ (σ₀ σ₁ : Bool) (j₀ k : ℕ) (hj0 : j₀ + k ≤ L),
      ∃ w : (PrismGraph L).Walk (σ₀, σ₁, ⟨j₀, by omega⟩) (σ₀, σ₁, ⟨j₀ + k, by omega⟩),
        w.length = k := by
    intro σ₀ σ₁ j₀ k hj0
    induction k with
    | zero => exact ⟨SimpleGraph.Walk.nil, rfl⟩
    | succ k ih =>
      obtain ⟨w, hw⟩ := ih (by omega)
      have hadj : (PrismGraph L).Adj (σ₀, σ₁, ⟨j₀ + k, by omega⟩)
          (σ₀, σ₁, ⟨j₀ + (k + 1), by omega⟩) :=
        Or.inr ⟨rfl, rfl, Or.inl (by dsimp; omega)⟩
      exact ⟨w.concat hadj, by simp [hw]⟩
  have hbuild_j : ∀ (σ₀ σ₁ : Bool) (j₁ j₂ : Fin (L + 1)),
      ∃ w : (PrismGraph L).Walk (σ₀, σ₁, j₁) (σ₀, σ₁, j₂),
        w.length = max j₁.1 j₂.1 - min j₁.1 j₂.1 := by
    intro σ₀ σ₁ j₁ j₂
    rcases le_or_gt j₁.1 j₂.1 with hij | hji
    · obtain ⟨w, hw⟩ := hpath_j σ₀ σ₁ j₁.1 (j₂.1 - j₁.1) (by omega)
      have h1 : (σ₀, σ₁, ⟨j₁.1, by omega⟩) = (σ₀, σ₁, j₁) := by
        ext <;> rfl
      have h2 : (σ₀, σ₁, ⟨j₁.1 + (j₂.1 - j₁.1), by omega⟩) = (σ₀, σ₁, j₂) := by
        ext; simp; simp; simp [Nat.add_sub_of_le hij]
      let w' := w.copy h1 h2
      have hlen : w'.length = max j₁.1 j₂.1 - min j₁.1 j₂.1 := by
        simpa [w', max_eq_right hij, min_eq_left hij] using hw
      exact ⟨w', hlen⟩
    · obtain ⟨w, hw⟩ := hpath_j σ₀ σ₁ j₂.1 (j₁.1 - j₂.1) (by omega)
      have h1 : (σ₀, σ₁, ⟨j₂.1, by omega⟩) = (σ₀, σ₁, j₂) := by
        ext <;> rfl
      have h2 : (σ₀, σ₁, ⟨j₂.1 + (j₁.1 - j₂.1), by omega⟩) = (σ₀, σ₁, j₁) := by
        ext; simp; simp; simp [Nat.add_sub_of_le hji.le]
      let w' := (w.copy h1 h2).reverse
      have hlen : w'.length = max j₁.1 j₂.1 - min j₁.1 j₂.1 := by
        simpa [w', max_eq_left hji.le, min_eq_right hji.le] using hw
      exact ⟨w', hlen⟩
  have hbuild : ∀ (a b : Bool × Bool × Fin (L + 1)),
      ∃ w : (PrismGraph L).Walk a b, w.length = pdist a b := by
    intro ⟨a1, a2, aj⟩ ⟨b1, b2, bj⟩
    obtain ⟨wj, hwj⟩ := hbuild_j b1 b2 aj bj
    have hw1 : ∃ w : (PrismGraph L).Walk (a1, a2, aj) (b1, a2, aj),
        w.length = (if a1 = b1 then 0 else 1) := by
      by_cases h : a1 = b1
      · subst h; exact ⟨SimpleGraph.Walk.nil, by simp⟩
      · have hadj : (PrismGraph L).Adj (a1, a2, aj) (b1, a2, aj) :=
          Or.inl ⟨rfl, iff_of_true h rfl⟩
        exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, by simp [h]⟩
    have hw2 : ∃ w : (PrismGraph L).Walk (b1, a2, aj) (b1, b2, aj),
        w.length = (if a2 = b2 then 0 else 1) := by
      by_cases h : a2 = b2
      · subst h; exact ⟨SimpleGraph.Walk.nil, by simp⟩
      · have hadj : (PrismGraph L).Adj (b1, a2, aj) (b1, b2, aj) :=
          Or.inl ⟨rfl, iff_of_false (not_not.mpr rfl) h⟩
        exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, by simp [h]⟩
    obtain ⟨w1, hw1'⟩ := hw1
    obtain ⟨w2, hw2'⟩ := hw2
    refine ⟨(w1.append w2).append wj, ?_⟩
    simp [SimpleGraph.Walk.length_append, hw1', hw2', hwj, pdist]
  apply le_antisymm
  · obtain ⟨w, hw⟩ := hbuild u v
    exact (SimpleGraph.dist_le w).trans_eq hw
  · have hconn : (PrismGraph L).Connected := by
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨(false, false, 0), fun x ↦ ?_⟩
      obtain ⟨w, _⟩ := hbuild (false, false, 0) x
      exact ⟨w⟩
    obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist u v
    exact hw ▸ hlb w

/-- The prism graph `PrismGraph L` is connected with exact diameter `L + 2`. -/
-- tier: T2
theorem prismGraph_connected_and_diam (L : ℕ) :
    (PrismGraph L).Connected ∧ (PrismGraph L).diam = L + 2 := by
  have hconn : (PrismGraph L).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨(false, false, 0), fun ⟨x1, x2, xj⟩ ↦ ?_⟩
    have hpath : ∀ (σ₀ σ₁ : Bool) (k : ℕ) (hk : k ≤ L),
        (PrismGraph L).Reachable (σ₀, σ₁, ⟨0, by omega⟩) (σ₀, σ₁, ⟨k, by omega⟩) := by
      intro σ₀ σ₁ k hk
      induction k with
      | zero => exact SimpleGraph.Reachable.rfl
      | succ k ih =>
        exact (ih (by omega)).trans
          (SimpleGraph.Adj.reachable (Or.inr ⟨rfl, rfl, Or.inl rfl⟩))
    have h0 : (PrismGraph L).Reachable (false, false, 0) (x1, false, 0) := by
      cases x1
      · exact SimpleGraph.Reachable.rfl
      · have hadj : (PrismGraph L).Adj (false, false, 0) (true, false, 0) :=
          Or.inl ⟨rfl, iff_of_true Bool.false_ne_true rfl⟩
        exact SimpleGraph.Adj.reachable hadj
    have h1 : (PrismGraph L).Reachable (x1, false, 0) (x1, x2, 0) := by
      cases x2
      · exact SimpleGraph.Reachable.rfl
      · have hadj : (PrismGraph L).Adj (x1, false, 0) (x1, true, 0) :=
          Or.inl ⟨rfl, iff_of_false (not_not.mpr rfl) Bool.false_ne_true⟩
        exact SimpleGraph.Adj.reachable hadj
    have h2 : (PrismGraph L).Reachable (x1, x2, 0) (x1, x2, xj) := by
      have hp := hpath x1 x2 xj.1 (Nat.le_of_lt_succ xj.2)
      have heq0 : (⟨0, by omega⟩ : Fin (L + 1)) = 0 := rfl
      have heqj : (⟨xj.1, by omega⟩ : Fin (L + 1)) = xj := Fin.ext rfl
      rwa [heq0, heqj] at hp
    exact (h0.trans h1).trans h2
  refine ⟨hconn, ?_⟩
  have hed : (PrismGraph L).ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hconn
  apply le_antisymm
  · obtain ⟨u, v, huv⟩ := (PrismGraph L).exists_dist_eq_diam
    rw [← huv, prismGraph_dist_eq]
    have h1 : (if u.1 = v.1 then 0 else 1) ≤ 1 := by split_ifs <;> omega
    have h2 : (if u.2.1 = v.2.1 then 0 else 1) ≤ 1 := by split_ifs <;> omega
    have h3 : max u.2.2.1 v.2.2.1 - min u.2.2.1 v.2.2.1 ≤ L := by omega
    omega
  · let u0 : Bool × Bool × Fin (L + 1) := (false, false, ⟨0, by omega⟩)
    let uL : Bool × Bool × Fin (L + 1) := (true, true, ⟨L, by omega⟩)
    have hd : (PrismGraph L).dist u0 uL = L + 2 := by
      rw [prismGraph_dist_eq]
      simp [u0, uL]; omega
    exact hd ▸ SimpleGraph.dist_le_diam hed

/-- Radius profile `r_L(j) = 1 + j * (L - j) / (8 * (L + 1)^2)` making every intermediate
layer `0 < j < L` strictly extreme in `P_L`. -/
def prismRadius (L : ℕ) (j : Fin (L + 1)) : ℝ :=
  1 + (j.1 : ℝ) * ((L : ℝ) - j.1) / (8 * ((L : ℝ) + 1) ^ 2)

-- tier: T0
lemma prismRadius_bounds (L : ℕ) (j : Fin (L + 1)) :
    1 ≤ prismRadius L j ∧ prismRadius L j ≤ 33 / 32 := by
  dsimp only [prismRadius]
  have hj_le : (j.1 : ℝ) ≤ L := Nat.cast_le.mpr (Nat.le_of_lt_succ j.2)
  have hj_nn : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
  have hL_nn : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hden : 0 < 8 * ((L : ℝ) + 1) ^ 2 := by positivity
  have hnum_nn : 0 ≤ (j.1 : ℝ) * ((L : ℝ) - j.1) := mul_nonneg hj_nn (sub_nonneg.mpr hj_le)
  refine ⟨le_add_of_nonneg_right (div_nonneg hnum_nn hden.le), ?_⟩
  have h4 : 4 * ((j.1 : ℝ) * ((L : ℝ) - j.1)) ≤ (L : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (2 * (j.1 : ℝ) - L)]
  have hden2 : (L : ℝ) ^ 2 < ((L : ℝ) + 1) ^ 2 := by nlinarith
  have hfrac : (j.1 : ℝ) * ((L : ℝ) - j.1) / (8 * ((L : ℝ) + 1) ^ 2) ≤ 1 / 32 := by
    rw [div_le_iff₀ hden]
    nlinarith
  linarith

/-- Explicit coordinate realization in `ℝ^3` of the prism vertex `(σ₀, σ₁, j)`. -/
def prismCoord (L : ℕ) (σ₀ σ₁ : Bool) (j : Fin (L + 1)) : Euc 3 :=
  WithLp.toLp 2
    ![(if σ₀ then (1 : ℝ) else -1) * prismRadius L j,
      (if σ₁ then (1 : ℝ) else -1) * prismRadius L j,
      (j.1 : ℝ)]

@[simp] lemma prismCoord_zero (L : ℕ) (σ₀ σ₁ : Bool) (j : Fin (L + 1)) :
    prismCoord L σ₀ σ₁ j 0 = (if σ₀ then (1 : ℝ) else -1) * prismRadius L j := rfl

@[simp] lemma prismCoord_one (L : ℕ) (σ₀ σ₁ : Bool) (j : Fin (L + 1)) :
    prismCoord L σ₀ σ₁ j 1 = (if σ₁ then (1 : ℝ) else -1) * prismRadius L j := rfl

@[simp] lemma prismCoord_two (L : ℕ) (σ₀ σ₁ : Bool) (j : Fin (L + 1)) :
    prismCoord L σ₀ σ₁ j 2 = (j.1 : ℝ) := rfl

lemma prismCoord_injective (L : ℕ) :
    Function.Injective (fun p : Bool × Bool × Fin (L + 1) ↦ prismCoord L p.1 p.2.1 p.2.2) := by
  rintro ⟨a1, a2, aj⟩ ⟨b1, b2, bj⟩ h
  have h0 : (prismCoord L a1 a2 aj) 0 = (prismCoord L b1 b2 bj) 0 := congrArg (· 0) h
  have h1 : (prismCoord L a1 a2 aj) 1 = (prismCoord L b1 b2 bj) 1 := congrArg (· 1) h
  have h2 : (prismCoord L a1 a2 aj) 2 = (prismCoord L b1 b2 bj) 2 := congrArg (· 2) h
  have hj : aj = bj := Fin.ext (by
    have : (aj.1 : ℝ) = bj.1 := h2
    exact_mod_cast this)
  subst hj
  have hr : 0 < prismRadius L aj := lt_of_lt_of_le zero_lt_one (prismRadius_bounds L aj).1
  have ha1 : a1 = b1 := by
    cases ha1' : a1 <;> cases hb1' : b1 <;>
      simp only [ha1', hb1', prismCoord_zero, Bool.false_eq_true, ↓reduceIte] at h0 <;>
      first | rfl | linarith [hr]
  have ha2 : a2 = b2 := by
    cases ha2' : a2 <;> cases hb2' : b2 <;>
      simp only [ha2', hb2', prismCoord_one, Bool.false_eq_true, ↓reduceIte] at h1 <;>
      first | rfl | linarith [hr]
  exact Prod.ext ha1 (Prod.ext ha2 rfl)

private lemma isExposed_pair_of_strictMaxOn_pts {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (pts : Finset E)
    {u v : E} (hu : u ∈ pts) (hv : v ∈ pts) (φ : E →L[ℝ] ℝ) (M : ℝ)
    (hφu : φ u = M) (hφv : φ v = M)
    (hstrict : ∀ p ∈ pts, p ≠ u → p ≠ v → φ p < M) :
    IsExposed ℝ (convexHull ℝ (pts : Set E)) (segment ℝ u v) := by
  intro _
  refine ⟨φ, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hx
    rw [segment_eq_image] at hx
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hx
    refine ⟨(convex_convexHull ℝ (pts : Set E)).segment_subset
        (subset_convexHull ℝ _ hu) (subset_convexHull ℝ _ hv) ?_, fun z hz ↦ ?_⟩
    · rw [segment_eq_image]; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
    · have hz_le : ∀ p ∈ (pts : Set E),
          φ.toLinearMap.toAffineMap p ≤ AffineMap.const ℝ E M p := by
        intro p hp
        by_cases hpu : p = u
        · subst hpu; exact hφu.le
        · by_cases hpv : p = v
          · subst hpv; exact hφv.le
          · exact (hstrict p (Finset.mem_coe.mp hp) hpu hpv).le
      have hzx : φ z ≤ M := TauCeti.le_of_forall_le_of_mem_convexHull
        (a := φ.toLinearMap.toAffineMap) (b := AffineMap.const ℝ E M) hz_le hz
      have hmap' : φ ((1 - t) • u + t • v) = M := by
        simp only [map_add, map_smul, smul_eq_mul, hφu, hφv]
        ring
      dsimp only
      rw [hmap']; exact hzx
  · rintro ⟨hx, hmax⟩
    obtain ⟨ι, hfin, z, w, hzS, _, hwpos, hwsum, hwx⟩ :=
      eq_pos_convex_span_of_mem_convexHull hx
    let _ : Fintype ι := hfin
    have hu_mem : u ∈ convexHull ℝ (pts : Set E) := subset_convexHull ℝ _ hu
    have hMu : M ≤ φ x := by simpa [hφu] using hmax u hu_mem
    have hle : ∀ i : ι, φ (z i) ≤ M := by
      intro i
      have hi : z i ∈ pts := Finset.mem_coe.mp (hzS ⟨i, rfl⟩)
      by_cases h1 : z i = u
      · rw [h1, hφu]
      · by_cases h2 : z i = v
        · rw [h2, hφv]
        · exact (hstrict (z i) hi h1 h2).le
    have heq_sum : ∑ i : ι, w i * (M - φ (z i)) = 0 := by
      have hφx : φ x = ∑ i : ι, w i * φ (z i) := by
        rw [← hwx, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [map_smul, smul_eq_mul]
      have hM_sum : M = ∑ i : ι, w i * M := by rw [← Finset.sum_mul, hwsum, one_mul]
      have hdiff : ∑ i : ι, w i * (M - φ (z i)) = (∑ i : ι, w i * M) - φ x := by
        rw [hφx, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [← hM_sum] at hdiff
      have hsum_nn : 0 ≤ ∑ i : ι, w i * (M - φ (z i)) :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hwpos i).le (sub_nonneg.mpr (hle i))
      linarith
    have hall_uv : ∀ i : ι, z i = u ∨ z i = v := by
      intro i
      have hnonneg : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ w j * (M - φ (z j)) := fun j _ ↦
        mul_nonneg (hwpos j).le (sub_nonneg.mpr (hle j))
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp heq_sum i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hzero with hw0 | hM0
      · exact absurd hw0 (hwpos i).ne'
      · have hφzi : φ (z i) = M := by linarith
        by_contra hnot
        push Not at hnot
        exact absurd hφzi (hstrict (z i) (Finset.mem_coe.mp (hzS ⟨i, rfl⟩)) hnot.1 hnot.2).ne
    classical
    by_cases huv : u = v
    · subst huv
      have hz_eq : ∀ i : ι, z i = u := fun i ↦ (hall_uv i).elim id id
      have hx_eq : x = u := by
        rw [← hwx]
        calc ∑ i : ι, w i • z i = ∑ i : ι, w i • u :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hz_eq i]
          _ = (∑ i : ι, w i) • u := (Finset.sum_smul).symm
          _ = u := by rw [hwsum, one_smul]
      rw [hx_eq]
      exact left_mem_segment ℝ u u
    · let S_u : Finset ι := Finset.univ.filter (fun i ↦ z i = u)
      let S_v : Finset ι := Finset.univ.filter (fun i ↦ z i = v)
      have hdisj : Disjoint S_u S_v := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ huv (h1 ▸ h2)
      have hunion : S_u ∪ S_v = Finset.univ := by
        ext i
        simp only [S_u, S_v, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun _ ↦ trivial, fun _ ↦ hall_uv i⟩
      let t_v : ℝ := ∑ i ∈ S_v, w i
      have ht_sum : (∑ i ∈ S_u, w i) + t_v = 1 := by
        rw [← Finset.sum_union hdisj, hunion, hwsum]
      have ht0 : 0 ≤ t_v := Finset.sum_nonneg fun i _ ↦ (hwpos i).le
      have ht1 : t_v ≤ 1 := by
        have : 0 ≤ ∑ i ∈ S_u, w i := Finset.sum_nonneg fun i _ ↦ (hwpos i).le
        linarith
      have hx_eq : x = (1 - t_v) • u + t_v • v := by
        rw [← hwx, ← hunion, Finset.sum_union hdisj]
        have h1 : ∑ i ∈ S_u, w i • z i = (∑ i ∈ S_u, w i) • u := by
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [(Finset.mem_filter.mp hi).2]
        have h2 : ∑ i ∈ S_v, w i • z i = t_v • v := by
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [(Finset.mem_filter.mp hi).2]
        rw [h1, h2, show ∑ i ∈ S_u, w i = 1 - t_v by linarith]
      rw [segment_eq_image]
      exact ⟨t_v, ⟨ht0, ht1⟩, by simpa [AffineMap.lineMap_apply_module] using hx_eq.symm⟩

/-- Explicit convex $3$-polytopal prism $P_L \subset \mathbb{R}^3$ (`L ≥ 1`) realizing
$G(P_L) \cong C_4 \times \{0, \dots, L\}$ unconditionally. -/
def prismPolytope3 (L : ℕ) (hL : 1 ≤ L) : ConvexPolytope 3 where
  pts := Finset.univ.image (fun p : Bool × Bool × Fin (L + 1) ↦ prismCoord L p.1 p.2.1 p.2.2)
  carrier := convexHull ℝ
    ((Finset.univ.image (fun p : Bool × Bool × Fin (L + 1) ↦ prismCoord L p.1 p.2.1 p.2.2) :
      Finset (Euc 3)) : Set (Euc 3))
  carrier_eq_convexHull := rfl
  interior_nonempty := by
    let c : Euc 3 := WithLp.toLp 2 fun i : Fin 3 ↦ if i = 2 then (L : ℝ) / 2 else 0
    refine ⟨c, mem_interior_iff_mem_nhds.mpr
      (Metric.mem_nhds_iff.mpr ⟨1 / 4, by norm_num, fun x hx ↦ ?_⟩)⟩
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hx_coord (k : Fin 3) : |x k - c k| < 1 / 4 :=
      (PiLp.norm_apply_le (x - c) k).trans_lt hx
    have hx0 : |x 0| ≤ 1 := by
      have h0 := hx_coord 0
      have hc0 : c 0 = 0 := rfl
      rw [hc0, sub_zero] at h0
      linarith [(abs_lt.mp h0).1, (abs_lt.mp h0).2, le_abs_self (x 0), neg_le_abs (x 0)]
    have hx1 : |x 1| ≤ 1 := by
      have h1 := hx_coord 1
      have hc1 : c 1 = 0 := rfl
      rw [hc1, sub_zero] at h1
      linarith [(abs_lt.mp h1).1, (abs_lt.mp h1).2, le_abs_self (x 1), neg_le_abs (x 1)]
    have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr hL
    have hx2_nn : 0 ≤ x 2 := by
      have h2 := hx_coord 2
      have hc2 : c 2 = (L : ℝ) / 2 := rfl
      rw [hc2] at h2
      linarith [(abs_lt.mp h2).1]
    have hx2_le : x 2 ≤ L := by
      have h2 := hx_coord 2
      have hc2 : c 2 = (L : ℝ) / 2 := rfl
      rw [hc2] at h2
      linarith [(abs_lt.mp h2).2]
    let j₀ : Fin (L + 1) := ⟨0, by omega⟩
    let jL : Fin (L + 1) := ⟨L, by omega⟩
    have hr0 : prismRadius L j₀ = 1 := by simp [prismRadius, j₀]
    have hrL : prismRadius L jL = 1 := by simp [prismRadius, jL]
    let corner : Bool × Bool × Bool → Euc 3 := fun p ↦
      prismCoord L p.1 p.2.1 (if p.2.2 then jL else j₀)
    let w : Bool × Bool × Bool → ℝ := fun p ↦
      ((1 + (if p.1 then (1 : ℝ) else -1) * x 0) / 2) *
      ((1 + (if p.2.1 then (1 : ℝ) else -1) * x 1) / 2) *
      (if p.2.2 then x 2 / L else 1 - x 2 / L)
    have hw_nn (p : Bool × Bool × Bool) : 0 ≤ w p := by
      have h0b : 0 ≤ (1 + (if p.1 then (1 : ℝ) else -1) * x 0) / 2 := by
        obtain ⟨hx0l, hx0u⟩ := abs_le.mp hx0
        cases p.1 <;> simp <;> linarith
      have h1b : 0 ≤ (1 + (if p.2.1 then (1 : ℝ) else -1) * x 1) / 2 := by
        obtain ⟨hx1l, hx1u⟩ := abs_le.mp hx1
        cases p.2.1 <;> simp <;> linarith
      have h2b : 0 ≤ if p.2.2 then x 2 / L else 1 - x 2 / L := by
        have ht0 : 0 ≤ x 2 / (L : ℝ) := div_nonneg hx2_nn (by linarith)
        have ht1 : x 2 / (L : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hx2_le
        split_ifs <;> linarith
      exact mul_nonneg (mul_nonneg h0b h1b) h2b
    have hw_sum : ∑ p : Bool × Bool × Bool, w p = 1 := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, w, Bool.false_eq_true, ↓reduceIte]
      ring
    have hx_eq : Finset.univ.centerMass w corner = x := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
      ext k
      simp only [PiLp.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
        Fintype.sum_bool, PiLp.add_apply, w, corner, Bool.false_eq_true, ↓reduceIte]
      fin_cases k <;> dsimp only
      · simp [prismCoord_zero, hr0, hrL]; ring
      · simp [prismCoord_one, hr0, hrL]; ring
      · simp [prismCoord_two, j₀, jL]
        have hL0 : (L : ℝ) ≠ 0 := by linarith
        field_simp [hL0]
        ring
    rw [← hx_eq]
    refine Finset.centerMass_mem_convexHull Finset.univ (fun p _ ↦ hw_nn p) (by linarith)
      fun p _ ↦ Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(p.1, p.2.1, if p.2.2 then jL else j₀),
        Finset.mem_univ _, rfl⟩)

lemma prismPolytope3_pts_eq (L : ℕ) (hL : 1 ≤ L) :
    (prismPolytope3 L hL).pts =
      Finset.univ.image (fun p : Bool × Bool × Fin (L + 1) ↦ prismCoord L p.1 p.2.1 p.2.2) :=
  rfl

lemma prism_exposed_horizontal_or_vertex (L : ℕ) (hL : 1 ≤ L)
    (σ₀ σ₁ : Bool) (j₀ : Fin (L + 1)) (u v : Bool × Bool × Fin (L + 1))
    (hu : u = (σ₀, σ₁, j₀)) (hv : v = (σ₀, σ₁, j₀) ∨ v = (!σ₀, σ₁, j₀) ∨ v = (σ₀, !σ₁, j₀)) :
    IsExposed ℝ (prismPolytope3 L hL).carrier
      (segment ℝ (prismCoord L u.1 u.2.1 u.2.2) (prismCoord L v.1 v.2.1 v.2.2)) := by
  subst hu
  let c : ℝ := 1 / (8 * ((L : ℝ) + 1) ^ 2)
  have hc : 0 < c := by positivity
  have hquad (j : Fin (L + 1)) :
      prismRadius L j - (c * L - 2 * c * j₀.1) * (j.1 : ℝ) =
        prismRadius L j₀ - (c * L - 2 * c * j₀.1) * j₀.1 - c * ((j.1 : ℝ) - j₀.1) ^ 2 := by
    simp only [prismRadius, c]; ring
  have hslope_bd : |c * L - 2 * c * j₀.1| * (L : ℝ) ≤ 1 / 8 := by
    have hj_nn : (0 : ℝ) ≤ j₀.1 := Nat.cast_nonneg _
    have hj_le : (j₀.1 : ℝ) ≤ L := Nat.cast_le.mpr (Nat.le_of_lt_succ j₀.2)
    have hL_nn : (0 : ℝ) ≤ L := Nat.cast_nonneg _
    have habs : |c * L - 2 * c * j₀.1| ≤ c * L := by
      rw [abs_le]
      constructor <;> nlinarith
    have h1 : (L : ℝ) ^ 2 ≤ ((L : ℝ) + 1) ^ 2 := by nlinarith
    calc |c * L - 2 * c * j₀.1| * L
        ≤ (c * L) * L := mul_le_mul_of_nonneg_right habs hL_nn
      _ = (L : ℝ) ^ 2 / (8 * ((L : ℝ) + 1) ^ 2) := by dsimp only [c]; ring
      _ ≤ ((L : ℝ) + 1) ^ 2 / (8 * ((L : ℝ) + 1) ^ 2) := by
          exact div_le_div_of_nonneg_right h1 (by positivity)
      _ = 1 / 8 := by
          have hpos : ((L : ℝ) + 1) ^ 2 ≠ 0 := by positivity
          field_simp [hpos]
  let s0 : ℝ := if σ₀ then 1 else -1
  let s1 : ℝ := if σ₁ then 1 else -1
  rcases hv with rfl | rfl | rfl
  · let w : Euc 3 := WithLp.toLp 2 ![s0, s1, -2 * (c * L - 2 * c * j₀.1)]
    let φ := innerSL ℝ w
    let M := 2 * prismRadius L j₀ - 2 * (c * L - 2 * c * j₀.1) * j₀.1
    have hval (p : Bool × Bool × Fin (L + 1)) :
        φ (prismCoord L p.1 p.2.1 p.2.2) =
          (s0 * (if p.1 then 1 else -1) + s1 * (if p.2.1 then 1 else -1)) * prismRadius L p.2.2 -
            2 * (c * L - 2 * c * j₀.1) * p.2.2.1 := by
      simp only [φ, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
        RCLike.conj_to_real, Fin.sum_univ_three]
      change (prismCoord L p.1 p.2.1 p.2.2 0) * s0 +
          (prismCoord L p.1 p.2.1 p.2.2 1) * s1 +
          (prismCoord L p.1 p.2.1 p.2.2 2) * (-2 * (c * L - 2 * c * j₀.1)) = _
      simp only [prismCoord_zero, prismCoord_one, prismCoord_two]
      ring
    refine isExposed_pair_of_strictMaxOn_pts (prismPolytope3 L hL).pts
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)) φ M
      (by rw [hval]; cases σ₀ <;> cases σ₁ <;> simp [s0, s1] <;> ring)
      (by rw [hval]; cases σ₀ <;> cases σ₁ <;> simp [s0, s1] <;> ring)
      fun q hq hqu _ ↦ ?_
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
    rw [hval]
    by_cases hp12 : p.1 = σ₀ ∧ p.2.1 = σ₁
    · rcases hp12 with ⟨rfl, rfl⟩
      have hj_ne : p.2.2 ≠ j₀ := fun hj ↦ hqu (by rw [hj])
      have hs : s0 * (if p.1 then 1 else -1) + s1 * (if p.2.1 then 1 else -1) = 2 := by
        dsimp only [s0, s1]; cases p.1 <;> cases p.2.1 <;> norm_num
      rw [hs]
      have hq' := hquad p.2.2
      have hsq : 0 < ((p.2.2.1 : ℝ) - j₀.1) ^ 2 := by
        refine sq_pos_of_ne_zero (sub_ne_zero.mpr fun heq ↦ hj_ne (Fin.ext (by exact_mod_cast heq)))
      nlinarith [mul_pos hc hsq]
    · have hs_le : s0 * (if p.1 then 1 else -1) + s1 * (if p.2.1 then 1 else -1) ≤ 0 := by
        dsimp only [s0, s1]
        cases hp1 : p.1 <;> cases hp2 : p.2.1 <;> cases hσ0 : σ₀ <;> cases hσ1 : σ₁ <;>
          simp_all
      have hrad_j : 1 ≤ prismRadius L p.2.2 := (prismRadius_bounds L p.2.2).1
      have hrad_0 : 1 ≤ prismRadius L j₀ := (prismRadius_bounds L j₀).1
      have hdiff_j : |(p.2.2.1 : ℝ) - j₀.1| ≤ L := by
        have hp_le : (p.2.2.1 : ℝ) ≤ L := Nat.cast_le.mpr (Nat.le_of_lt_succ p.2.2.2)
        have hj_le : (j₀.1 : ℝ) ≤ L := Nat.cast_le.mpr (Nat.le_of_lt_succ j₀.2)
        rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ p.2.2.1 from Nat.cast_nonneg _,
          show (0 : ℝ) ≤ j₀.1 from Nat.cast_nonneg _]
      have hterm1 : (s0 * (if p.1 then 1 else -1) + s1 * (if p.2.1 then 1 else -1)) *
          prismRadius L p.2.2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hs_le (by linarith)
      have hterm2 : |2 * (c * L - 2 * c * j₀.1) * ((p.2.2.1 : ℝ) - j₀.1)| ≤ 1 / 4 := by
        have h1 : |2 * (c * L - 2 * c * j₀.1) * ((p.2.2.1 : ℝ) - j₀.1)| =
            2 * (|c * L - 2 * c * j₀.1| * |(p.2.2.1 : ℝ) - j₀.1|) := by
          rw [abs_mul, abs_mul, abs_of_pos zero_lt_two, mul_assoc]
        have h2 : |c * L - 2 * c * j₀.1| * |(p.2.2.1 : ℝ) - j₀.1| ≤
            |c * L - 2 * c * j₀.1| * L := mul_le_mul_of_nonneg_left hdiff_j (abs_nonneg _)
        linarith [h1, h2, hslope_bd]
      linarith [(abs_le.mp hterm2).1, (abs_le.mp hterm2).2]
  · let w : Euc 3 := WithLp.toLp 2 ![0, s1, -(c * L - 2 * c * j₀.1)]
    let φ := innerSL ℝ w
    let M := prismRadius L j₀ - (c * L - 2 * c * j₀.1) * j₀.1
    have hval (p : Bool × Bool × Fin (L + 1)) :
        φ (prismCoord L p.1 p.2.1 p.2.2) =
          (s1 * (if p.2.1 then 1 else -1)) * prismRadius L p.2.2 -
            (c * L - 2 * c * j₀.1) * p.2.2.1 := by
      simp only [φ, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
        RCLike.conj_to_real, Fin.sum_univ_three]
      change (prismCoord L p.1 p.2.1 p.2.2 0) * 0 +
          (prismCoord L p.1 p.2.1 p.2.2 1) * s1 +
          (prismCoord L p.1 p.2.1 p.2.2 2) * (-(c * L - 2 * c * j₀.1)) = _
      simp only [prismCoord_one, prismCoord_two]
      ring
    refine isExposed_pair_of_strictMaxOn_pts (prismPolytope3 L hL).pts
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)) φ M
      (by rw [hval]; cases σ₁ <;> simp [s1] <;> ring)
      (by rw [hval]; cases σ₁ <;> simp [s1] <;> ring)
      fun q hq hqu hqv ↦ ?_
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
    rw [hval]
    by_cases hp1 : p.2.1 = σ₁
    · have hj_ne : p.2.2 ≠ j₀ := by
        intro hj
        rcases Bool.eq_or_eq_not p.1 σ₀ with h0 | h0
        · exact hqu (by rw [h0, hp1, hj])
        · exact hqv (by rw [h0, hp1, hj])
      have hs : s1 * (if p.2.1 then 1 else -1) = 1 := by
        dsimp only [s1]; rw [hp1]; cases σ₁ <;> norm_num
      rw [hs, one_mul]
      have hq' := hquad p.2.2
      have hsq : 0 < ((p.2.2.1 : ℝ) - j₀.1) ^ 2 :=
        sq_pos_of_ne_zero (sub_ne_zero.mpr fun heq ↦ hj_ne (Fin.ext (by exact_mod_cast heq)))
      nlinarith [mul_pos hc hsq]
    · have hs : s1 * (if p.2.1 then 1 else -1) = -1 := by
        dsimp only [s1]
        cases hp2 : p.2.1 <;> cases hσ1 : σ₁ <;> simp_all
      rw [hs]
      have hrad_j : 1 ≤ prismRadius L p.2.2 := (prismRadius_bounds L p.2.2).1
      have hrad_0 : 1 ≤ prismRadius L j₀ := (prismRadius_bounds L j₀).1
      have hdiff_j : |(p.2.2.1 : ℝ) - j₀.1| ≤ L := by
        have hp_le : (p.2.2.1 : ℝ) ≤ L := Nat.cast_le.mpr (Nat.le_of_lt_succ p.2.2.2)
        have hj_le : (j₀.1 : ℝ) ≤ L := Nat.cast_le.mpr (Nat.le_of_lt_succ j₀.2)
        rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ p.2.2.1 from Nat.cast_nonneg _,
          show (0 : ℝ) ≤ j₀.1 from Nat.cast_nonneg _]
      have hterm2 : |(c * L - 2 * c * j₀.1) * ((p.2.2.1 : ℝ) - j₀.1)| ≤ 1 / 8 :=
        (by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hdiff_j (abs_nonneg _)).trans hslope_bd)
      linarith [(abs_le.mp hterm2).1, (abs_le.mp hterm2).2]
  · let w : Euc 3 := WithLp.toLp 2 ![s0, 0, -(c * L - 2 * c * j₀.1)]
    let φ := innerSL ℝ w
    let M := prismRadius L j₀ - (c * L - 2 * c * j₀.1) * j₀.1
    have hval (p : Bool × Bool × Fin (L + 1)) :
        φ (prismCoord L p.1 p.2.1 p.2.2) =
          (s0 * (if p.1 then 1 else -1)) * prismRadius L p.2.2 -
            (c * L - 2 * c * j₀.1) * p.2.2.1 := by
      simp only [φ, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
        RCLike.conj_to_real, Fin.sum_univ_three]
      change (prismCoord L p.1 p.2.1 p.2.2 0) * s0 +
          (prismCoord L p.1 p.2.1 p.2.2 1) * 0 +
          (prismCoord L p.1 p.2.1 p.2.2 2) * (-(c * L - 2 * c * j₀.1)) = _
      simp only [prismCoord_zero, prismCoord_two]
      ring
    refine isExposed_pair_of_strictMaxOn_pts (prismPolytope3 L hL).pts
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (Finset.mem_image_of_mem _ (Finset.mem_univ _)) φ M
      (by rw [hval]; cases σ₀ <;> simp [s0] <;> ring)
      (by rw [hval]; cases σ₀ <;> simp [s0] <;> ring)
      fun q hq hqu hqv ↦ ?_
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
    rw [hval]
    by_cases hp0 : p.1 = σ₀
    · have hj_ne : p.2.2 ≠ j₀ := by
        intro hj
        rcases Bool.eq_or_eq_not p.2.1 σ₁ with h1 | h1
        · exact hqu (by rw [hp0, h1, hj])
        · exact hqv (by rw [hp0, h1, hj])
      have hs : s0 * (if p.1 then 1 else -1) = 1 := by
        dsimp only [s0]; rw [hp0]; cases σ₀ <;> norm_num
      rw [hs, one_mul]
      have hq' := hquad p.2.2
      have hsq : 0 < ((p.2.2.1 : ℝ) - j₀.1) ^ 2 :=
        sq_pos_of_ne_zero (sub_ne_zero.mpr fun heq ↦ hj_ne (Fin.ext (by exact_mod_cast heq)))
      nlinarith [mul_pos hc hsq]
    · have hs : s0 * (if p.1 then 1 else -1) = -1 := by
        dsimp only [s0]
        cases hp1 : p.1 <;> cases hσ0 : σ₀ <;> simp_all
      rw [hs]
      have hrad_j : 1 ≤ prismRadius L p.2.2 := (prismRadius_bounds L p.2.2).1
      have hrad_0 : 1 ≤ prismRadius L j₀ := (prismRadius_bounds L j₀).1
      have hdiff_j : |(p.2.2.1 : ℝ) - j₀.1| ≤ L := by
        have hp_le : (p.2.2.1 : ℝ) ≤ L := Nat.cast_le.mpr (Nat.le_of_lt_succ p.2.2.2)
        have hj_le : (j₀.1 : ℝ) ≤ L := Nat.cast_le.mpr (Nat.le_of_lt_succ j₀.2)
        rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ p.2.2.1 from Nat.cast_nonneg _,
          show (0 : ℝ) ≤ j₀.1 from Nat.cast_nonneg _]
      have hterm2 : |(c * L - 2 * c * j₀.1) * ((p.2.2.1 : ℝ) - j₀.1)| ≤ 1 / 8 :=
        (by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hdiff_j (abs_nonneg _)).trans hslope_bd)
      linarith [(abs_le.mp hterm2).1, (abs_le.mp hterm2).2]

lemma prism_exposed_vertical (L : ℕ) (hL : 1 ≤ L)
    (σ₀ σ₁ : Bool) {j₀ j₁ : Fin (L + 1)} (hj : j₀.1 + 1 = j₁.1) :
    IsExposed ℝ (prismPolytope3 L hL).carrier
      (segment ℝ (prismCoord L σ₀ σ₁ j₀) (prismCoord L σ₀ σ₁ j₁)) := by
  let c : ℝ := 1 / (8 * ((L : ℝ) + 1) ^ 2)
  have hc : 0 < c := by positivity
  let slope : ℝ := 2 * (c * L - 2 * c * ((j₀.1 : ℝ) + 1 / 2))
  let s0 : ℝ := if σ₀ then 1 else -1
  let s1 : ℝ := if σ₁ then 1 else -1
  let w : Euc 3 := WithLp.toLp 2 ![s0, s1, -slope]
  let φ := innerSL ℝ w
  let M := 2 * prismRadius L j₀ - slope * j₀.1
  have hquad (j : Fin (L + 1)) :
      2 * prismRadius L j - slope * j.1 =
        M - 2 * c * (((j.1 : ℝ) - ((j₀.1 : ℝ) + 1 / 2)) ^ 2 - 1 / 4) := by
    simp only [M, slope, prismRadius, c]
    ring
  have hval (b1 b2 : Bool) (bj : Fin (L + 1)) :
      φ (prismCoord L b1 b2 bj) =
        (s0 * (if b1 then 1 else -1) + s1 * (if b2 then 1 else -1)) * prismRadius L bj -
          slope * bj.1 := by
    simp only [φ, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
      RCLike.conj_to_real, Fin.sum_univ_three]
    change (prismCoord L b1 b2 bj 0) * s0 +
        (prismCoord L b1 b2 bj 1) * s1 +
        (prismCoord L b1 b2 bj 2) * (-slope) = _
    simp only [prismCoord_zero, prismCoord_one, prismCoord_two]
    ring
  have hM0 : φ (prismCoord L σ₀ σ₁ j₀) = M := by
    rw [hval σ₀ σ₁ j₀]
    have hs : s0 * (if σ₀ then 1 else -1) + s1 * (if σ₁ then 1 else -1) = 2 := by
      cases σ₀ <;> cases σ₁ <;> simp [s0, s1] <;> norm_num
    rw [hs]
  have hM1 : φ (prismCoord L σ₀ σ₁ j₁) = M := by
    rw [hval σ₀ σ₁ j₁]
    have hs : s0 * (if σ₀ then 1 else -1) + s1 * (if σ₁ then 1 else -1) = 2 := by
      cases σ₀ <;> cases σ₁ <;> simp [s0, s1] <;> norm_num
    rw [hs, hquad j₁, show (j₁.1 : ℝ) = (j₀.1 : ℝ) + 1 by exact_mod_cast hj.symm]
    ring
  refine isExposed_pair_of_strictMaxOn_pts (prismPolytope3 L hL).pts
    (prismPolytope3_pts_eq L hL ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (σ₀, σ₁, j₀)))
    (prismPolytope3_pts_eq L hL ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (σ₀, σ₁, j₁)))
    φ M hM0 hM1 fun q hq hqu hqv ↦ ?_
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
  rw [hval p.1 p.2.1 p.2.2]
  by_cases hp12 : p.1 = σ₀ ∧ p.2.1 = σ₁
  · rcases hp12 with ⟨rfl, rfl⟩
    have hj_ne0 : p.2.2.1 ≠ j₀.1 := fun heq ↦ hqu (by rw [Fin.ext heq])
    have hj_ne1 : p.2.2.1 ≠ j₁.1 := fun heq ↦ hqv (by rw [Fin.ext heq])
    have hs : s0 * (if p.1 then 1 else -1) + s1 * (if p.2.1 then 1 else -1) = 2 := by
      dsimp only [s0, s1]; cases hp1 : p.1 <;> cases hp2 : p.2.1 <;> norm_num
    rw [hs, hquad p.2.2]
    have hgt : 1 / 4 < ((p.2.2.1 : ℝ) - ((j₀.1 : ℝ) + 1 / 2)) ^ 2 := by
      have h1 : p.2.2.1 + 1 ≤ j₀.1 ∨ j₀.1 + 2 ≤ p.2.2.1 := by omega
      rcases h1 with hlt | hgt'
      · have hle : (p.2.2.1 : ℝ) + 1 ≤ j₀.1 := by exact_mod_cast hlt
        nlinarith
      · have hge : (j₀.1 : ℝ) + 2 ≤ p.2.2.1 := by exact_mod_cast hgt'
        nlinarith
    nlinarith [mul_pos hc (sub_pos.mpr hgt)]
  · have hs_le : s0 * (if p.1 then 1 else -1) + s1 * (if p.2.1 then 1 else -1) ≤ 0 := by
      dsimp only [s0, s1]
      cases hp1 : p.1 <;> cases hp2 : p.2.1 <;> cases hσ0 : σ₀ <;> cases hσ1 : σ₁ <;>
        simp [hp1, hp2, hσ0, hσ1] at hp12 ⊢
    have hrad_j : 1 ≤ prismRadius L p.2.2 := (prismRadius_bounds L p.2.2).1
    have hrad_0 : 1 ≤ prismRadius L j₀ := (prismRadius_bounds L j₀).1
    have hslope_bd : |slope| * (L : ℝ) ≤ 1 / 4 := by
      have hj_nn : (0 : ℝ) ≤ j₀.1 := Nat.cast_nonneg _
      have hj1_le : (j₀.1 : ℝ) + 1 ≤ L := by exact_mod_cast (hj ▸ Nat.le_of_lt_succ j₁.2)
      have hL_nn : (0 : ℝ) ≤ L := Nat.cast_nonneg _
      have habs : |c * L - 2 * c * ((j₀.1 : ℝ) + 1 / 2)| ≤ c * L := by
        rw [abs_le]; constructor <;> nlinarith
      have h1 : (L : ℝ) ^ 2 ≤ ((L : ℝ) + 1) ^ 2 := by nlinarith
      calc |slope| * L
          = 2 * (|c * L - 2 * c * ((j₀.1 : ℝ) + 1 / 2)| * L) := by
            simp only [slope, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2), mul_assoc]
        _ ≤ 2 * (c * L * L) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right habs hL_nn) zero_le_two
        _ = (L : ℝ) ^ 2 / (4 * ((L : ℝ) + 1) ^ 2) := by
            have hpos : ((L : ℝ) + 1) ^ 2 ≠ 0 := by positivity
            dsimp only [c]; field_simp [hpos]; ring
        _ ≤ ((L : ℝ) + 1) ^ 2 / (4 * ((L : ℝ) + 1) ^ 2) :=
            div_le_div_of_nonneg_right h1 (by positivity)
        _ = 1 / 4 := by
            have hpos : ((L : ℝ) + 1) ^ 2 ≠ 0 := by positivity
            field_simp [hpos]
    have hdiff_j : |(p.2.2.1 : ℝ) - j₀.1| ≤ L := by
      have hp_le : (p.2.2.1 : ℝ) ≤ L := Nat.cast_le.mpr (Nat.le_of_lt_succ p.2.2.2)
      have hj_le : (j₀.1 : ℝ) ≤ L := Nat.cast_le.mpr (Nat.le_of_lt_succ j₀.2)
      rw [abs_le]; constructor <;> linarith [show (0 : ℝ) ≤ p.2.2.1 from Nat.cast_nonneg _,
        show (0 : ℝ) ≤ j₀.1 from Nat.cast_nonneg _]
    have hterm1 : (s0 * (if p.1 then 1 else -1) + s1 * (if p.2.1 then 1 else -1)) *
        prismRadius L p.2.2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hs_le (by linarith)
    have hterm2 : |slope * ((p.2.2.1 : ℝ) - j₀.1)| ≤ 1 / 4 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hdiff_j (abs_nonneg _)).trans hslope_bd
    linarith [(abs_le.mp hterm2).1, (abs_le.mp hterm2).2]

/-- Canonical bijection `(Bool × Bool × Fin (L + 1)) ≃ (prismPolytope3 L hL).Vertex`. -/
def prismVertexEquiv (L : ℕ) (hL : 1 ≤ L) :
    (Bool × Bool × Fin (L + 1)) ≃ (prismPolytope3 L hL).Vertex :=
  Equiv.ofBijective
    (fun p ↦ ⟨prismCoord L p.1 p.2.1 p.2.2, by
      have hexp := (prism_exposed_horizontal_or_vertex L hL
        p.1 p.2.1 p.2.2 p p rfl (Or.inl rfl)).isExtreme
      rw [segment_same] at hexp
      exact isExtreme_singleton.mp hexp⟩)
    ⟨fun _ _ h ↦ prismCoord_injective L (congrArg Subtype.val h),
     fun v ↦ by
       have hsub : (prismPolytope3 L hL).vertices ⊆ ((prismPolytope3 L hL).pts : Set (Euc 3)) := by
         rw [ConvexPolytope.vertices, (prismPolytope3 L hL).carrier_eq_convexHull]
         exact extremePoints_convexHull_subset
       obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (hsub v.2)
       exact ⟨p, Subtype.ext hp⟩⟩

/-- Exact $1$-skeleton graph isomorphism `(prismPolytope3 L hL).oneSkeleton ≃g PrismGraph L`. -/
-- tier: T2
def prismPolytope3_oneSkeleton_iso (L : ℕ) (hL : 1 ≤ L) :
    (prismPolytope3 L hL).oneSkeleton ≃g PrismGraph L where
  toEquiv := (prismVertexEquiv L hL).symm
  map_rel_iff' := by
    intro u v
    let pu := (prismVertexEquiv L hL).symm u
    let pv := (prismVertexEquiv L hL).symm v
    have hu : u = prismVertexEquiv L hL pu := ((prismVertexEquiv L hL).apply_symm_apply u).symm
    have hv : v = prismVertexEquiv L hL pv := ((prismVertexEquiv L hL).apply_symm_apply v).symm
    change (PrismGraph L).Adj pu pv ↔ (prismPolytope3 L hL).oneSkeleton.Adj u v
    rw [hu, hv]
    constructor
    · intro hadj
      refine ⟨fun h ↦ hadj.ne ((prismVertexEquiv L hL).injective h), ?_⟩
      change IsExposed ℝ (prismPolytope3 L hL).carrier
        (segment ℝ (prismCoord L pu.1 pu.2.1 pu.2.2) (prismCoord L pv.1 pv.2.1 pv.2.2))
      rcases hadj with ⟨hj, hσ⟩ | ⟨h1, h2, h3⟩
      · by_cases h1 : pu.1 = pv.1
        · have h2_ne : pu.2.1 ≠ pv.2.1 := fun heq ↦ (hσ.mpr heq) h1
          have h2 : pv.2.1 = !pu.2.1 := by
            cases hpu : pu.2.1 <;> cases hpv : pv.2.1 <;>
              first | rfl | exact absurd (hpu.trans hpv.symm) h2_ne
          exact prism_exposed_horizontal_or_vertex L hL pu.1 pu.2.1 pu.2.2 pu pv
            rfl (Or.inr (Or.inr (Prod.ext h1.symm (Prod.ext h2 hj.symm))))
        · have h2 : pv.2.1 = pu.2.1 := (hσ.mp h1).symm
          have h1' : pv.1 = !pu.1 := by
            cases hpu : pu.1 <;> cases hpv : pv.1 <;>
              first | rfl | exact absurd (hpu.trans hpv.symm) h1
          exact prism_exposed_horizontal_or_vertex L hL pu.1 pu.2.1 pu.2.2 pu pv
            rfl (Or.inr (Or.inl (Prod.ext h1' (Prod.ext h2 hj.symm))))
      · rcases h3 with hj | hj
        · rw [← Prod.mk.eta (p := pu), ← Prod.mk.eta (p := pv), h1, h2]
          exact prism_exposed_vertical L hL pv.1 pv.2.1 hj
        · rw [← Prod.mk.eta (p := pu), ← Prod.mk.eta (p := pv), h1, h2, segment_symm]
          exact prism_exposed_vertical L hL pv.1 pv.2.1 hj
    · rintro ⟨hne, hexp⟩
      by_contra hnot
      have hpu_ne_pv : pu ≠ pv := fun heq ↦ hne (congrArg (prismVertexEquiv L hL) heq)
      let u_pt := prismCoord L pu.1 pu.2.1 pu.2.2
      let v_pt := prismCoord L pv.1 pv.2.1 pv.2.2
      obtain ⟨l, hl_eq⟩ := hexp ⟨u_pt, left_mem_segment ℝ u_pt v_pt⟩
      have hu_mem_seg : u_pt ∈ {x ∈ (prismPolytope3 L hL).carrier |
          ∀ y ∈ (prismPolytope3 L hL).carrier, l y ≤ l x} :=
        hl_eq ▸ left_mem_segment ℝ u_pt v_pt
      have hv_mem_seg : v_pt ∈ {x ∈ (prismPolytope3 L hL).carrier |
          ∀ y ∈ (prismPolytope3 L hL).carrier, l y ≤ l x} :=
        hl_eq ▸ right_mem_segment ℝ u_pt v_pt
      have hmax_all : ∀ p : Bool × Bool × Fin (L + 1),
          l (prismCoord L p.1 p.2.1 p.2.2) ≤ l u_pt := fun p ↦
        hu_mem_seg.2 _ (subset_convexHull ℝ _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)))
      have hl_uv : l u_pt = l v_pt :=
        le_antisymm (hv_mem_seg.2 u_pt hu_mem_seg.1) (hu_mem_seg.2 v_pt hv_mem_seg.1)
      have hseg_of_eq : ∀ p : Bool × Bool × Fin (L + 1),
          l u_pt ≤ l (prismCoord L p.1 p.2.1 p.2.2) →
            prismCoord L p.1 p.2.1 p.2.2 ∈ segment ℝ u_pt v_pt := by
        intro p hp
        change prismCoord L p.1 p.2.1 p.2.2 ∈
          segment ℝ ↑((prismVertexEquiv L hL) pu) ↑((prismVertexEquiv L hL) pv)
        rw [hl_eq]
        refine ⟨subset_convexHull ℝ _ (Finset.mem_image_of_mem _ (Finset.mem_univ p)),
          fun y hy ↦ (hu_mem_seg.2 y hy).trans hp⟩
      let e₀ : Euc 3 := WithLp.toLp 2 ![1, 0, 0]
      let e₁ : Euc 3 := WithLp.toLp 2 ![0, 1, 0]
      let e₂ : Euc 3 := WithLp.toLp 2 ![0, 0, 1]
      let α : ℝ := l e₀
      let β : ℝ := l e₁
      let γ : ℝ := l e₂
      have hl_coord (b1 b2 : Bool) (bj : Fin (L + 1)) :
          l (prismCoord L b1 b2 bj) =
            (α * (if b1 then 1 else -1) + β * (if b2 then 1 else -1)) *
              prismRadius L bj + γ * (bj.1 : ℝ) := by
        have hdecomp : prismCoord L b1 b2 bj =
            ((if b1 then (1 : ℝ) else -1) * prismRadius L bj) • e₀ +
            ((if b2 then (1 : ℝ) else -1) * prismRadius L bj) • e₁ +
            (bj.1 : ℝ) • e₂ := by
          ext k
          fin_cases k
          · change prismCoord L b1 b2 bj 0 = _ * 1 + _ * 0 + _ * 0
            simp only [prismCoord_zero]; ring
          · change prismCoord L b1 b2 bj 1 = _ * 0 + _ * 1 + _ * 0
            simp only [prismCoord_one]; ring
          · change prismCoord L b1 b2 bj 2 = _ * 0 + _ * 0 + _ * 1
            simp only [prismCoord_two]; ring
        rw [hdecomp, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          smul_eq_mul]
        dsimp only [α, β, γ]
        ring
      let s0 : ℝ := if pu.1 then 1 else -1
      let s1 : ℝ := if pu.2.1 then 1 else -1
      have hrad_u : 0 < prismRadius L pu.2.2 :=
        lt_of_lt_of_le zero_lt_one (prismRadius_bounds L _).1
      have hrad_v : 0 < prismRadius L pv.2.2 :=
        lt_of_lt_of_le zero_lt_one (prismRadius_bounds L _).1
      have hα_nn : 0 ≤ α * s0 := by
        have hle := hmax_all (!pu.1, pu.2.1, pu.2.2)
        change l (prismCoord L (!pu.1) pu.2.1 pu.2.2) ≤ l (prismCoord L pu.1 pu.2.1 pu.2.2) at hle
        rw [hl_coord (!pu.1) pu.2.1 pu.2.2, hl_coord pu.1 pu.2.1 pu.2.2] at hle
        have hdiff : (if !pu.1 then (1 : ℝ) else -1) = -s0 := by
          cases hpu1 : pu.1 <;> simp [s0, hpu1]
        have hs0_eq : (if pu.1 then (1 : ℝ) else -1) = s0 := rfl
        rw [hdiff, hs0_eq] at hle
        have : 0 ≤ 2 * (α * s0) * prismRadius L pu.2.2 := by linarith
        nlinarith [hrad_u]
      have hβ_nn : 0 ≤ β * s1 := by
        have hle := hmax_all (pu.1, !pu.2.1, pu.2.2)
        change l (prismCoord L pu.1 (!pu.2.1) pu.2.2) ≤ l (prismCoord L pu.1 pu.2.1 pu.2.2) at hle
        rw [hl_coord pu.1 (!pu.2.1) pu.2.2, hl_coord pu.1 pu.2.1 pu.2.2] at hle
        have hdiff : (if !pu.2.1 then (1 : ℝ) else -1) = -s1 := by
          cases hpu2 : pu.2.1 <;> simp [s1, hpu2]
        have hs1_eq : (if pu.2.1 then (1 : ℝ) else -1) = s1 := rfl
        rw [hdiff, hs1_eq] at hle
        have : 0 ≤ 2 * (β * s1) * prismRadius L pu.2.2 := by linarith
        nlinarith [hrad_u]
      have hnot_α0 : pu.2.2 ≠ pv.2.2 → α ≠ 0 := by
        intro hj hα0
        have heq : l (prismCoord L (!pu.1) pu.2.1 pu.2.2) = l u_pt := by
          dsimp only [u_pt]
          rw [hl_coord (!pu.1) pu.2.1 pu.2.2, hl_coord pu.1 pu.2.1 pu.2.2, hα0]; simp
        have hm := hseg_of_eq (!pu.1, pu.2.1, pu.2.2) heq.ge
        rw [segment_eq_image] at hm
        obtain ⟨t, ⟨ht0, ht1⟩, ht_eq⟩ := hm
        have h2 := congrArg (· 2) ht_eq
        change (1 - t) * (u_pt 2) + t * (v_pt 2) = prismCoord L (!pu.1) pu.2.1 pu.2.2 2 at h2
        simp only [u_pt, v_pt, prismCoord_two] at h2
        have hj_ne : (pv.2.2.1 : ℝ) - pu.2.2.1 ≠ 0 :=
          sub_ne_zero.mpr fun h ↦ hj (Fin.ext (by exact_mod_cast h)).symm
        have ht0' : t = 0 := by
          have : t * ((pv.2.2.1 : ℝ) - pu.2.2.1) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_right hj_ne
        have h0 := congrArg (· 0) ht_eq
        change (1 - t) * (u_pt 0) + t * (v_pt 0) = prismCoord L (!pu.1) pu.2.1 pu.2.2 0 at h0
        rw [ht0'] at h0
        simp only [u_pt, prismCoord_zero] at h0
        cases hpu1 : pu.1 <;> simp [hpu1] at h0 <;> linarith [hrad_u]
      have hnot_β0 : pu.2.2 ≠ pv.2.2 → β ≠ 0 := by
        intro hj hβ0
        have heq : l (prismCoord L pu.1 (!pu.2.1) pu.2.2) = l u_pt := by
          dsimp only [u_pt]
          rw [hl_coord pu.1 (!pu.2.1) pu.2.2, hl_coord pu.1 pu.2.1 pu.2.2, hβ0]; simp
        have hm := hseg_of_eq (pu.1, !pu.2.1, pu.2.2) heq.ge
        rw [segment_eq_image] at hm
        obtain ⟨t, ⟨ht0, ht1⟩, ht_eq⟩ := hm
        have h2 := congrArg (· 2) ht_eq
        change (1 - t) * (u_pt 2) + t * (v_pt 2) = prismCoord L pu.1 (!pu.2.1) pu.2.2 2 at h2
        simp only [u_pt, v_pt, prismCoord_two] at h2
        have hj_ne : (pv.2.2.1 : ℝ) - pu.2.2.1 ≠ 0 :=
          sub_ne_zero.mpr fun h ↦ hj (Fin.ext (by exact_mod_cast h)).symm
        have ht0' : t = 0 := by
          have : t * ((pv.2.2.1 : ℝ) - pu.2.2.1) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_right hj_ne
        have h1 := congrArg (· 1) ht_eq
        change (1 - t) * (u_pt 1) + t * (v_pt 1) = prismCoord L pu.1 (!pu.2.1) pu.2.2 1 at h1
        rw [ht0'] at h1
        simp only [u_pt, prismCoord_one] at h1
        cases hpu2 : pu.2.1 <;> simp [hpu2] at h1 <;> linarith [hrad_u]
      by_cases h1 : pu.1 = pv.1
      · by_cases h2 : pu.2.1 = pv.2.1
        · have hj_ne : pu.2.2 ≠ pv.2.2 := fun hj ↦
            hpu_ne_pv (Prod.ext h1 (Prod.ext h2 hj))
          have hgap : pu.2.2.1 + 2 ≤ pv.2.2.1 ∨ pv.2.2.1 + 2 ≤ pu.2.2.1 := by
            by_contra hcon
            exact hnot (Or.inr ⟨h1, h2, by omega⟩)
          have hpos_sum : 0 < α * s0 + β * s1 := by
            rcases eq_or_lt_of_le hα_nn with hα0 | hαpos
            · have hs0_ne : s0 ≠ 0 := by cases hpu1 : pu.1 <;> simp [s0, hpu1]
              exact absurd ((mul_eq_zero.mp hα0.symm).resolve_right hs0_ne) (hnot_α0 hj_ne)
            · linarith
          let m_nat := min pu.2.2.1 pv.2.2.1 + 1
          have hm_lt : m_nat < L + 1 := by
            have := pu.2.2.2; have := pv.2.2.2; omega
          let m : Fin (L + 1) := ⟨m_nat, hm_lt⟩
          have hle_m : l (prismCoord L pu.1 pu.2.1 m) ≤ l u_pt := hmax_all (pu.1, pu.2.1, m)
          let t : ℝ := ((m.1 : ℝ) - pu.2.2.1) / ((pv.2.2.1 : ℝ) - pu.2.2.1)
          have ht_pos : 0 < t := by
            rcases hgap with h | h
            · have hm_eq : (m.1 : ℝ) = (pu.2.2.1 : ℝ) + 1 := by
                exact_mod_cast (by simp [m, m_nat]; omega : m.1 = pu.2.2.1 + 1)
              have hlt : (pu.2.2.1 : ℝ) < pv.2.2.1 := by
                exact_mod_cast (by omega : pu.2.2.1 < pv.2.2.1)
              exact div_pos (by linarith) (by linarith)
            · have hm_eq : (m.1 : ℝ) = (pv.2.2.1 : ℝ) + 1 := by
                exact_mod_cast (by simp [m, m_nat]; omega : m.1 = pv.2.2.1 + 1)
              have hlt : (pv.2.2.1 : ℝ) + 2 ≤ pu.2.2.1 := by exact_mod_cast h
              exact div_pos_of_neg_of_neg (by linarith) (by linarith)
          have ht_lt1 : t < 1 := by
            rcases hgap with h | h
            · have hm_eq : (m.1 : ℝ) = (pu.2.2.1 : ℝ) + 1 := by
                exact_mod_cast (by simp [m, m_nat]; omega : m.1 = pu.2.2.1 + 1)
              have hlt : (pu.2.2.1 : ℝ) + 2 ≤ pv.2.2.1 := by exact_mod_cast h
              rw [div_lt_one (by linarith)]; linarith
            · have hm_eq : (m.1 : ℝ) = (pv.2.2.1 : ℝ) + 1 := by
                exact_mod_cast (by simp [m, m_nat]; omega : m.1 = pv.2.2.1 + 1)
              have hlt : (pv.2.2.1 : ℝ) + 2 ≤ pu.2.2.1 := by exact_mod_cast h
              rw [div_lt_one_of_neg (by linarith)]; linarith
          have hconc : (1 - t) * prismRadius L pu.2.2 + t * prismRadius L pv.2.2 <
              prismRadius L m := by
            have hc : (0 : ℝ) < 1 / (8 * ((L : ℝ) + 1) ^ 2) := by positivity
            have ht_eq : (m.1 : ℝ) = (1 - t) * pu.2.2.1 + t * pv.2.2.1 := by
              have hne_j : (pv.2.2.1 : ℝ) - pu.2.2.1 ≠ 0 :=
                sub_ne_zero.mpr fun h ↦ hj_ne (Fin.ext (by exact_mod_cast h)).symm
              dsimp only [t]; field_simp [hne_j]; ring
            have hdiff_rad : prismRadius L m - ((1 - t) * prismRadius L pu.2.2 +
              t * prismRadius L pv.2.2) =
                (1 / (8 * ((L : ℝ) + 1) ^ 2)) * (t * (1 - t) * ((pv.2.2.1 : ℝ) - pu.2.2.1) ^ 2) :=
                  by
              simp only [prismRadius]
              rw [ht_eq]
              ring
            have hsq_pos : 0 < ((pv.2.2.1 : ℝ) - pu.2.2.1) ^ 2 := by
              refine sq_pos_of_ne_zero (sub_ne_zero.mpr fun h ↦
                hj_ne (Fin.ext (by exact_mod_cast h)).symm)
            nlinarith [mul_pos hc (mul_pos (mul_pos ht_pos (sub_pos.mpr ht_lt1)) hsq_pos)]
          have hl_m_gt : l u_pt < l (prismCoord L pu.1 pu.2.1 m) := by
            have ht_eq : (m.1 : ℝ) = (1 - t) * pu.2.2.1 + t * pv.2.2.1 := by
              have hne_j : (pv.2.2.1 : ℝ) - pu.2.2.1 ≠ 0 :=
                sub_ne_zero.mpr fun h ↦ hj_ne (Fin.ext (by exact_mod_cast h)).symm
              dsimp only [t]; field_simp [hne_j]; ring
            have hl_comb : l u_pt = (1 - t) * l u_pt + t * l v_pt := by rw [← hl_uv]; ring
            rw [hl_comb]
            dsimp only [u_pt, v_pt]
            rw [hl_coord pu.1 pu.2.1 pu.2.2, hl_coord pv.1 pv.2.1 pv.2.2,
              hl_coord pu.1 pu.2.1 m, ← h1, ← h2]
            change (1 - t) * ((α * s0 + β * s1) * prismRadius L pu.2.2 + γ * pu.2.2.1) +
                t * ((α * s0 + β * s1) * prismRadius L pv.2.2 + γ * pv.2.2.1) <
              (α * s0 + β * s1) * prismRadius L m + γ * m.1
            rw [ht_eq]
            nlinarith [mul_lt_mul_of_pos_left hconc hpos_sum]
          linarith
        · have hj_ne : pu.2.2 ≠ pv.2.2 := by
            intro hj; exact hnot (Or.inl ⟨hj, ⟨fun hne' ↦ absurd h1 hne', fun heq ↦ absurd heq h2⟩⟩)
          have hβ_neg : 0 ≤ -(β * s1) := by
            have hle : l (prismCoord L pv.1 (!pv.2.1) pv.2.2) ≤ l v_pt :=
              hv_mem_seg.2 _ (subset_convexHull ℝ _
                (Finset.mem_image_of_mem _ (Finset.mem_univ (pv.1, !pv.2.1, pv.2.2))))
            change l (prismCoord L pv.1 (!pv.2.1) pv.2.2) ≤
              l (prismCoord L pv.1 pv.2.1 pv.2.2) at hle
            rw [hl_coord pv.1 (!pv.2.1) pv.2.2, hl_coord pv.1 pv.2.1 pv.2.2] at hle
            have h1' : (if pv.1 then (1 : ℝ) else -1) = s0 := by rw [← h1]
            have h2' : (if pv.2.1 then (1 : ℝ) else -1) = -s1 := by
              cases hpu2 : pu.2.1 <;> cases hpv2 : pv.2.1 <;>
                simp [s1, hpu2, hpv2] at h2 ⊢
            have h2'' : (if !pv.2.1 then (1 : ℝ) else -1) = s1 := by
              cases hpu2 : pu.2.1 <;> cases hpv2 : pv.2.1 <;>
                simp [s1, hpu2, hpv2] at h2 ⊢
            rw [h1', h2', h2''] at hle
            have : 0 ≤ 2 * (-(β * s1)) * prismRadius L pv.2.2 := by linarith
            nlinarith [hrad_v]
          have hβ0 : β = 0 := by
            have hs1_ne : s1 ≠ 0 := by cases hpu2 : pu.2.1 <;> simp [s1, hpu2]
            exact (mul_eq_zero.mp (le_antisymm (neg_nonneg.mp hβ_neg) hβ_nn)).resolve_right hs1_ne
          exact hnot_β0 hj_ne hβ0
      · by_cases h2 : pu.2.1 = pv.2.1
        · have hj_ne : pu.2.2 ≠ pv.2.2 := by
            intro hj; exact hnot (Or.inl ⟨hj, ⟨fun _ ↦ h2, fun _ ↦ h1⟩⟩)
          have hα_neg : 0 ≤ -(α * s0) := by
            have hle : l (prismCoord L (!pv.1) pv.2.1 pv.2.2) ≤ l v_pt :=
              hv_mem_seg.2 _ (subset_convexHull ℝ _
                (Finset.mem_image_of_mem _ (Finset.mem_univ (!pv.1, pv.2.1, pv.2.2))))
            change l (prismCoord L (!pv.1) pv.2.1 pv.2.2) ≤
              l (prismCoord L pv.1 pv.2.1 pv.2.2) at hle
            rw [hl_coord (!pv.1) pv.2.1 pv.2.2, hl_coord pv.1 pv.2.1 pv.2.2] at hle
            have h1' : (if pv.1 then (1 : ℝ) else -1) = -s0 := by
              cases hpu1 : pu.1 <;> cases hpv1 : pv.1 <;>
                simp [s0, hpu1, hpv1] at h1 ⊢
            have h1'' : (if !pv.1 then (1 : ℝ) else -1) = s0 := by
              cases hpu1 : pu.1 <;> cases hpv1 : pv.1 <;>
                simp [s0, hpu1, hpv1] at h1 ⊢
            have h2' : (if pv.2.1 then (1 : ℝ) else -1) = s1 := by rw [← h2]
            rw [h1', h1'', h2'] at hle
            have : 0 ≤ 2 * (-(α * s0)) * prismRadius L pv.2.2 := by linarith
            nlinarith [hrad_v]
          have hα0 : α = 0 := by
            have hs0_ne : s0 ≠ 0 := by cases hpu1 : pu.1 <;> simp [s0, hpu1]
            exact (mul_eq_zero.mp (le_antisymm (neg_nonneg.mp hα_neg) hα_nn)).resolve_right hs0_ne
          exact hnot_α0 hj_ne hα0
        · have hα_neg : 0 ≤ -(α * s0) := by
            have hle : l (prismCoord L (!pv.1) pv.2.1 pv.2.2) ≤ l v_pt :=
              hv_mem_seg.2 _ (subset_convexHull ℝ _
                (Finset.mem_image_of_mem _ (Finset.mem_univ (!pv.1, pv.2.1, pv.2.2))))
            change l (prismCoord L (!pv.1) pv.2.1 pv.2.2) ≤
              l (prismCoord L pv.1 pv.2.1 pv.2.2) at hle
            rw [hl_coord (!pv.1) pv.2.1 pv.2.2, hl_coord pv.1 pv.2.1 pv.2.2] at hle
            have h1' : (if pv.1 then (1 : ℝ) else -1) = -s0 := by
              cases hpu1 : pu.1 <;> cases hpv1 : pv.1 <;>
                simp [s0, hpu1, hpv1] at h1 ⊢
            have h1'' : (if !pv.1 then (1 : ℝ) else -1) = s0 := by
              cases hpu1 : pu.1 <;> cases hpv1 : pv.1 <;>
                simp [s0, hpu1, hpv1] at h1 ⊢
            rw [h1', h1''] at hle
            have : 0 ≤ 2 * (-(α * s0)) * prismRadius L pv.2.2 := by linarith
            nlinarith [hrad_v]
          have hβ_neg : 0 ≤ -(β * s1) := by
            have hle : l (prismCoord L pv.1 (!pv.2.1) pv.2.2) ≤ l v_pt :=
              hv_mem_seg.2 _ (subset_convexHull ℝ _
                (Finset.mem_image_of_mem _ (Finset.mem_univ (pv.1, !pv.2.1, pv.2.2))))
            change l (prismCoord L pv.1 (!pv.2.1) pv.2.2) ≤
              l (prismCoord L pv.1 pv.2.1 pv.2.2) at hle
            rw [hl_coord pv.1 (!pv.2.1) pv.2.2, hl_coord pv.1 pv.2.1 pv.2.2] at hle
            have h2' : (if pv.2.1 then (1 : ℝ) else -1) = -s1 := by
              cases hpu2 : pu.2.1 <;> cases hpv2 : pv.2.1 <;>
                simp [s1, hpu2, hpv2] at h2 ⊢
            have h2'' : (if !pv.2.1 then (1 : ℝ) else -1) = s1 := by
              cases hpu2 : pu.2.1 <;> cases hpv2 : pv.2.1 <;>
                simp [s1, hpu2, hpv2] at h2 ⊢
            rw [h2', h2''] at hle
            have : 0 ≤ 2 * (-(β * s1)) * prismRadius L pv.2.2 := by linarith
            nlinarith [hrad_v]
          have hs0_ne : s0 ≠ 0 := by dsimp only [s0]; split_ifs <;> norm_num
          have hs1_ne : s1 ≠ 0 := by dsimp only [s1]; split_ifs <;> norm_num
          have hα0 : α = 0 :=
            (mul_eq_zero.mp (le_antisymm (neg_nonneg.mp hα_neg) hα_nn)).resolve_right hs0_ne
          have hβ0 : β = 0 :=
            (mul_eq_zero.mp (le_antisymm (neg_nonneg.mp hβ_neg) hβ_nn)).resolve_right hs1_ne
          have heq : l (prismCoord L (!pu.1) pu.2.1 pu.2.2) = l u_pt := by
            dsimp only [u_pt]
            rw [hl_coord (!pu.1) pu.2.1 pu.2.2, hl_coord pu.1 pu.2.1 pu.2.2, hα0, hβ0]; simp
          have hm_seg := hseg_of_eq (!pu.1, pu.2.1, pu.2.2) heq.ge
          rw [segment_eq_image] at hm_seg
          obtain ⟨t, ⟨ht0, ht1⟩, ht_eq⟩ := hm_seg
          have h0 := congrArg (· 0) ht_eq
          have h1c := congrArg (· 1) ht_eq
          change (1 - t) * (u_pt 0) + t * (v_pt 0) = prismCoord L (!pu.1) pu.2.1 pu.2.2 0 at h0
          change (1 - t) * (u_pt 1) + t * (v_pt 1) = prismCoord L (!pu.1) pu.2.1 pu.2.2 1 at h1c
          simp only [u_pt, v_pt, prismCoord_zero, prismCoord_one] at h0 h1c
          have h0_eq : (if !pu.1 then (1 : ℝ) else -1) = -s0 := by
            cases hpu1 : pu.1 <;> simp [s0, hpu1]
          have h0v_eq : (if pv.1 then (1 : ℝ) else -1) = -s0 := by
            cases hpu1 : pu.1 <;> cases hpv1 : pv.1 <;> simp [s0, hpu1, hpv1] at h1 ⊢
          have h1v_eq : (if pv.2.1 then (1 : ℝ) else -1) = -s1 := by
            cases hpu2 : pu.2.1 <;> cases hpv2 : pv.2.1 <;> simp [s1, hpu2, hpv2] at h2 ⊢
          rw [h0_eq, h0v_eq] at h0
          rw [h1v_eq] at h1c
          have h0' : -s0 * prismRadius L pu.2.2 =
              (1 - t) * (s0 * prismRadius L pu.2.2) + t * (-s0 * prismRadius L pv.2.2) := h0.symm
          have h1' : s1 * prismRadius L pu.2.2 =
              (1 - t) * (s1 * prismRadius L pu.2.2) + t * (-s1 * prismRadius L pv.2.2) := h1c.symm
          have h0'' : s0 * ((2 - t) * prismRadius L pu.2.2 - t * prismRadius L pv.2.2) = 0 := by
            linarith
          have h1'' : s1 * (t * (prismRadius L pu.2.2 + prismRadius L pv.2.2)) = 0 := by
            dsimp only [s1] at h1' ⊢; linarith
          have ht_zero : t = 0 := by
            have hsum_pos : prismRadius L pu.2.2 + prismRadius L pv.2.2 ≠ 0 := by linarith
            rcases mul_eq_zero.mp h1'' with hbad | ht'
            · exact absurd hbad hs1_ne
            · exact (mul_eq_zero.mp ht').resolve_right hsum_pos
          rw [ht_zero] at h0''
          have h2u : s0 * (2 * prismRadius L pu.2.2) = 0 := by simpa using h0''
          have hbad : 2 * prismRadius L pu.2.2 = 0 := (mul_eq_zero.mp h2u).resolve_left hs0_ne
          linarith [hrad_u]

/-- Exact vertex cardinality `4 * (L + 1)` and combinatorial diameter `L + 2` of `prismPolytope3 L
hL`. -/
-- tier: T2
theorem prismPolytope3_card_and_diam (L : ℕ) (hL : 1 ≤ L) :
    Fintype.card (prismPolytope3 L hL).Vertex = 4 * (L + 1) ∧
      (prismPolytope3 L hL).combDiam = L + 2 := by
  refine ⟨?_, ?_⟩
  · rw [← Fintype.card_congr (prismVertexEquiv L hL)]
    simp [Fintype.card_prod]
    ring
  · unfold ConvexPolytope.combDiam
    rw [graphIso_diam_eq (prismPolytope3_oneSkeleton_iso L hL)]
    exact (prismGraph_connected_and_diam L).2

/-- Vertex type of an isometric prism slab `C_4 × {0, ..., 2m} ⊂ G(P_L)` (`1 ≤ m`, `2m ≤ L`). -/
@[ext]
structure PrismSlabVertex (L m : ℕ) (_hm : 1 ≤ m) (_hL : 2 * m ≤ L) : Type where
  val : Bool × Bool × Fin (2 * m + 1)

instance (L m : ℕ) (hm : 1 ≤ m) (hL : 2 * m ≤ L) : DecidableEq (PrismSlabVertex L m hm hL) :=
  fun a b ↦ decidable_of_iff (a.val = b.val) PrismSlabVertex.ext_iff.symm

def prismSlabVertexEquiv (L m : ℕ) (hm : 1 ≤ m) (hL : 2 * m ≤ L) :
    PrismSlabVertex L m hm hL ≃ Bool × Bool × Fin (2 * m + 1) :=
  ⟨fun v ↦ v.val, fun i ↦ ⟨i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance (L m : ℕ) (hm : 1 ≤ m) (hL : 2 * m ≤ L) : Fintype (PrismSlabVertex L m hm hL) :=
  Fintype.ofEquiv (Bool × Bool × Fin (2 * m + 1)) (prismSlabVertexEquiv L m hm hL).symm

instance (L m : ℕ) (hm : 1 ≤ m) (hL : 2 * m ≤ L) : Nonempty (PrismSlabVertex L m hm hL) :=
  ⟨⟨(false, false, 0)⟩⟩

def prismSlabEmbed {L m : ℕ} {hm : 1 ≤ m} {hL : 2 * m ≤ L}
    (v : PrismSlabVertex L m hm hL) : (prismPolytope3 L (by omega)).Vertex :=
  prismVertexEquiv L (by omega) (v.val.1, v.val.2.1, ⟨v.val.2.2.1, by omega⟩)

/-- Restricted graph distance on `PrismSlabVertex L m hm hL` induced by `prismPolytope3`'s
$1$-skeleton. -/
noncomputable instance instMetricSpacePrismSlabVertex
    (L m : ℕ) (hm : 1 ≤ m) (hL : 2 * m ≤ L) :
    MetricSpace (PrismSlabVertex L m hm hL) where
  dist u v := ((prismPolytope3 L (by omega)).oneSkeleton.dist
    (prismSlabEmbed u) (prismSlabEmbed v) : ℝ)
  dist_self u := by simp
  dist_comm u v := by simp [SimpleGraph.dist_comm]
  dist_triangle u v w := by
    have hconn : (prismPolytope3 L (by omega)).oneSkeleton.Connected := by
      have hc := (prismGraph_connected_and_diam L).1
      exact (prismPolytope3_oneSkeleton_iso L (by omega)).connected_iff.mpr hc
    exact_mod_cast hconn.dist_triangle (u := prismSlabEmbed u)
      (v := prismSlabEmbed v) (w := prismSlabEmbed w)
  eq_of_dist_eq_zero {u v} h0 := by
    have hconn : (prismPolytope3 L (by omega)).oneSkeleton.Connected :=
      (prismPolytope3_oneSkeleton_iso L (by omega)).connected_iff.mpr
        (prismGraph_connected_and_diam L).1
    have h0' : (prismPolytope3 L (by omega)).oneSkeleton.dist
        (prismSlabEmbed u) (prismSlabEmbed v) = 0 := by exact_mod_cast h0
    obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist (prismSlabEmbed u) (prismSlabEmbed v)
    have hlen0 : ∀ {a b : (prismPolytope3 L (by omega)).Vertex}
        (p : (prismPolytope3 L (by omega)).oneSkeleton.Walk a b), p.length = 0 → a = b := by
      intro a b p hp; cases p with | nil => rfl | cons _ _ => simp at hp
    have heq := hlen0 w (hw.trans h0')
    have heq' := (prismVertexEquiv L (by omega)).injective heq
    have hfst : u.val.1 = v.val.1 :=
      congrArg (fun p : Bool × Bool × Fin (L + 1) ↦ p.1) heq'
    have hsnd : u.val.2.1 = v.val.2.1 :=
      congrArg (fun p : Bool × Bool × Fin (L + 1) ↦ p.2.1) heq'
    have htrd : u.val.2.2.1 = v.val.2.2.1 :=
      congrArg (fun p : Bool × Bool × Fin (L + 1) ↦ p.2.2.1) heq'
    exact PrismSlabVertex.ext (Prod.ext hfst (Prod.ext hsnd (Fin.ext htrd)))

instance instMeasurableSpacePrismSlabVertex (L m : ℕ) (hm : 1 ≤ m) (hL : 2 * m ≤ L) :
    MeasurableSpace (PrismSlabVertex L m hm hL) :=
  borel (PrismSlabVertex L m hm hL)

instance instBorelSpacePrismSlabVertex (L m : ℕ) (hm : 1 ≤ m) (hL : 2 * m ≤ L) :
    BorelSpace (PrismSlabVertex L m hm hL) :=
  ⟨rfl⟩

instance instDiscreteTopologyPrismSlabVertex (L m : ℕ) (hm : 1 ≤ m) (hL : 2 * m ≤ L) :
    DiscreteTopology (PrismSlabVertex L m hm hL) :=
  Finite.instDiscreteTopology

instance instCompactSpacePrismSlabVertex (L m : ℕ) (hm : 1 ≤ m) (hL : 2 * m ≤ L) :
    CompactSpace (PrismSlabVertex L m hm hL) :=
  ⟨(Set.toFinite (Set.univ : Set (PrismSlabVertex L m hm hL))).isCompact⟩

instance instCompleteSpacePrismSlabVertex (L m : ℕ) (hm : 1 ≤ m) (hL : 2 * m ≤ L) :
    CompleteSpace (PrismSlabVertex L m hm hL) :=
  completeSpace_of_isComplete_univ isCompact_univ.isComplete

instance instSecondCountablePrismSlabVertex (L m : ℕ) (hm : 1 ≤ m) (hL : 2 * m ≤ L) :
    SecondCountableTopology (PrismSlabVertex L m hm hL) :=
  let _ : TopologicalSpace.SeparableSpace (PrismSlabVertex L m hm hL) :=
    ⟨⟨Set.univ, Set.to_countable Set.univ, dense_univ⟩⟩
  UniformSpace.secondCountable_of_separable _

/-- Exact `L^1` graph metric formula on `PrismSlabVertex`. -/
-- tier: T2
theorem prismSlab_dist_eq {L m : ℕ} (hm : 1 ≤ m) (hL : 2 * m ≤ L)
    (u v : PrismSlabVertex L m hm hL) :
    dist u v =
      (if u.val.1 = v.val.1 then (0 : ℝ) else 1) +
        (if u.val.2.1 = v.val.2.1 then (0 : ℝ) else 1) +
        |((u.val.2.2.1 : ℝ) - (v.val.2.2.1 : ℝ))| := by
  change ((prismPolytope3 L (by omega)).oneSkeleton.dist
      (prismSlabEmbed u) (prismSlabEmbed v) : ℝ) = _
  have heq : (prismPolytope3 L (by omega)).oneSkeleton.dist (prismSlabEmbed u) (prismSlabEmbed v) =
      (PrismGraph L).dist (u.val.1, u.val.2.1, ⟨u.val.2.2.1, by omega⟩)
        (v.val.1, v.val.2.1, ⟨v.val.2.2.1, by omega⟩) := by
    let φ := prismPolytope3_oneSkeleton_iso L (by omega)
    have h1 : φ (prismSlabEmbed u) = (u.val.1, u.val.2.1, ⟨u.val.2.2.1, by omega⟩) := by
      simp [φ, prismPolytope3_oneSkeleton_iso, prismSlabEmbed]
    have h2 : φ (prismSlabEmbed v) = (v.val.1, v.val.2.1, ⟨v.val.2.2.1, by omega⟩) := by
      simp [φ, prismPolytope3_oneSkeleton_iso, prismSlabEmbed]
    have hconn1 : (prismPolytope3 L (by omega)).oneSkeleton.Connected :=
      φ.connected_iff.mpr (prismGraph_connected_and_diam L).1
    have hconn2 : (PrismGraph L).Connected := (prismGraph_connected_and_diam L).1
    apply le_antisymm
    · obtain ⟨w, hw⟩ := hconn2.exists_walk_length_eq_dist
        (u.val.1, u.val.2.1, ⟨u.val.2.2.1, by omega⟩)
        (v.val.1, v.val.2.1, ⟨v.val.2.2.1, by omega⟩)
      let w0 := w.copy h1.symm h2.symm
      let w' : (prismPolytope3 L (by omega)).oneSkeleton.Walk
          (prismSlabEmbed u) (prismSlabEmbed v) :=
        (w0.map φ.symm.toHom).copy (φ.symm_apply_apply _) (φ.symm_apply_apply _)
      have h' : w'.length = w.length := by simp [w', w0]
      exact (SimpleGraph.dist_le w').trans_eq (h'.trans hw)
    · obtain ⟨w, hw⟩ := hconn1.exists_walk_length_eq_dist (prismSlabEmbed u) (prismSlabEmbed v)
      rw [← h1, ← h2]
      calc (PrismGraph L).dist (φ (prismSlabEmbed u)) (φ (prismSlabEmbed v))
          ≤ (w.map φ.toHom).length := SimpleGraph.dist_le _
        _ = _ := by simp [hw]
  rw [heq, prismGraph_dist_eq]
  push_cast
  have h1 : (if u.val.1 = v.val.1 then (0 : ℝ) else 1) =
      ↑(if u.val.1 = v.val.1 then 0 else 1 : ℕ) := by split_ifs <;> simp
  have h2 : (if u.val.2.1 = v.val.2.1 then (0 : ℝ) else 1) =
      ↑(if u.val.2.1 = v.val.2.1 then 0 else 1 : ℕ) := by split_ifs <;> simp
  have h3 : |((u.val.2.2.1 : ℝ) - (v.val.2.2.1 : ℝ))| =
      ((max u.val.2.2.1 v.val.2.2.1 - min u.val.2.2.1 v.val.2.2.1 : ℕ) : ℝ) := by
    rcases le_or_gt u.val.2.2.1 v.val.2.2.1 with hij | hji
    · rw [max_eq_right hij, min_eq_left hij, Nat.cast_sub hij,
        abs_of_nonpos (by linarith [show (u.val.2.2.1 : ℝ) ≤ v.val.2.2.1 from Nat.cast_le.mpr hij])]
      ring
    · rw [max_eq_left hji.le, min_eq_right hji.le, Nat.cast_sub hji.le,
        abs_of_nonneg (by linarith [show (v.val.2.2.1 : ℝ) ≤
          u.val.2.2.1 from Nat.cast_le.mpr hji.le])]
  rw [h1, h2, h3]

/-- Uniform positive local `(√2, h)-Curv` (`h > 4`) and `(1, h)-Curv` on the isometric slab
`PrismSlabVertex L m hm hL` independently of `L`, while `combDiam (prismPolytope3 L hL) = L + 2 →
∞`. -/
-- tier: T2
theorem prismPolytope3_local_pos_curv {L m : ℕ} (hm : 1 ≤ m) (hL : 2 * m ≤ L)
    {h : ℝ} (hh : 4 < h) :
    let k := 2 * m + 1
    let R : ℝ := (k : ℝ) / 2
    let h₁ : ℝ := min (h - 4) (2 * R)
    let K_prism : ℝ := Real.pi * h₁ ^ 2 / (16 * R ^ 4)
    let m_slab : Measure (PrismSlabVertex L m hm hL) :=
      ∑ y : PrismSlabVertex L m hm hL, (ENNReal.ofReal ((4 * k : ℕ) : ℝ))⁻¹ • Measure.dirac y
    have : IsFiniteMeasure m_slab := ⟨by
      rw [VoronoiDiscretization.measure_finset_sum_apply]
      exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.mul_lt_top
        (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (Nat.cast_pos.mpr (by omega)))) (by simp)⟩
    0 < K_prism ∧
      RoughCurv (TauCeti.MetricMeasureSpace.ofFinite m_slab) h K_prism ∧
      RoughLambdaCurv (TauCeti.MetricMeasureSpace.ofFinite m_slab) (Real.sqrt 2) h K_prism ∧
      (prismPolytope3 L (by omega)).combDiam = L + 2 := by
  intro k R h₁ K_prism m_slab _
  have hk_pos : (0 : ℝ) < k := by positivity
  have hR_pos : 0 < R := by positivity
  have hh₁_pos : 0 < h₁ := lt_min (by linarith) (by positivity)
  have hK_pos : 0 < K_prism := by positivity
  have hR_ge : h₁ / 2 ≤ R := by linarith [min_le_right (h - 4) (2 * R)]
  have h_ivl : RoughCurv (IntervalMMS R) h₁ K_prism :=
    intervalMMS_roughCurv_pos hh₁_pos hR_ge
  let idx (σ₀ σ₁ : Bool) : ℕ := (if σ₀ then 2 else 0) + (if σ₁ then 1 else 0)
  have hidx_inj : ∀ s₀ s₁ t₀ t₁, idx s₀ s₁ = idx t₀ t₁ → s₀ = t₀ ∧ s₁ = t₁ := by
    intro s₀ s₁ t₀ t₁ h; cases s₀ <;> cases s₁ <;> cases t₀ <;> cases t₁ <;> simp_all [idx]
  let cell (y : PrismSlabVertex L m hm hL) : Set (IntervalCarrier R) :=
    let j := (y.val.2.2.1 : ℝ)
    let q := (idx y.val.1 y.val.2.1 : ℝ) / 4
    let q1 := ((idx y.val.1 y.val.2.1 + 1 : ℕ) : ℝ) / 4
    Subtype.val ⁻¹' (if y.val.2.2.1 + 1 = k ∧ idx y.val.1 y.val.2.1 = 3
      then Icc (-R + j + q) R else Ico (-R + j + q) (-R + j + q1))
  have hAm (y : PrismSlabVertex L m hm hL) : MeasurableSet (cell y) := by
    dsimp only [cell]
    split_ifs <;> [exact measurableSet_Icc.preimage continuous_subtype_val.measurable;
      exact measurableSet_Ico.preimage continuous_subtype_val.measurable]
  have hAd : Pairwise (Function.onFun Disjoint cell) := by
    intro y₁ y₂ hy
    dsimp only [Function.onFun, cell]
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    let code (y : PrismSlabVertex L m hm hL) : ℕ := 4 * y.val.2.2.1 + idx y.val.1 y.val.2.1
    have hidx_lt (y : PrismSlabVertex L m hm hL) : idx y.val.1 y.val.2.1 < 4 := by
      cases y.val.1 <;> cases y.val.2.1 <;> simp [idx]
    have hne : code y₁ ≠ code y₂ := by
      intro hc
      have hj : y₁.val.2.2.1 = y₂.val.2.2.1 := by
        have h1 := hidx_lt y₁; have h2 := hidx_lt y₂; dsimp only [code] at hc; omega
      have hi : idx y₁.val.1 y₁.val.2.1 = idx y₂.val.1 y₂.val.2.1 := by
        dsimp only [code] at hc; omega
      obtain ⟨hs0, hs1⟩ := hidx_inj _ _ _ _ hi
      exact hy (PrismSlabVertex.ext (Prod.ext hs0 (Prod.ext hs1 (Fin.ext hj))))
    have hbounds (y : PrismSlabVertex L m hm hL) (hx : x ∈ cell y) :
        -R + (code y : ℝ) / 4 ≤ x.1 ∧
          if code y + 1 = 4 * k then x.1 ≤ R else x.1 < -R + ((code y + 1 : ℕ) : ℝ) / 4 := by
      dsimp only [cell] at hx
      rw [mem_preimage] at hx
      have hcode_eq : (code y : ℝ) / 4 = (y.val.2.2.1 : ℝ) + (idx y.val.1 y.val.2.1 : ℝ) / 4 := by
        dsimp only [code]; push_cast; ring
      have hcode1_eq : ((code y + 1 : ℕ) : ℝ) / 4 =
          (y.val.2.2.1 : ℝ) + ((idx y.val.1 y.val.2.1 + 1 : ℕ) : ℝ) / 4 := by
        dsimp only [code]; push_cast; ring
      have htop_iff : (y.val.2.2.1 + 1 = k ∧ idx y.val.1 y.val.2.1 = 3) ↔ code y + 1 = 4 * k := by
        have h1 := hidx_lt y; have h2 := y.val.2.2.2; dsimp only [code]; omega
      split_ifs at hx with htop
      · have htop' := htop_iff.mp htop
        simp only [htop', ↓reduceIte, hcode_eq]
        exact ⟨by linarith [hx.1], hx.2⟩
      · have htop' : ¬ (code y + 1 = 4 * k) := fun h ↦ htop (htop_iff.mpr h)
        simp only [htop', ↓reduceIte, hcode_eq, hcode1_eq]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hc1 : code y₁ + 1 ≠ 4 * k := by
        have := hidx_lt y₂; have := y₂.val.2.2.2; dsimp only [code] at hlt ⊢; omega
      have hb1 := hbounds y₁ hx₁
      have hb2 := hbounds y₂ hx₂
      simp only [hc1, ↓reduceIte] at hb1
      have hle : ((code y₁ + 1 : ℕ) : ℝ) ≤ (code y₂ : ℝ) := by exact_mod_cast hlt
      linarith [hb1.2, hb2.1]
    · have hc2 : code y₂ + 1 ≠ 4 * k := by
        have := hidx_lt y₁; have := y₁.val.2.2.2; dsimp only [code] at hgt ⊢; omega
      have hb1 := hbounds y₁ hx₁
      have hb2 := hbounds y₂ hx₂
      simp only [hc2, ↓reduceIte] at hb2
      have hle : ((code y₂ + 1 : ℕ) : ℝ) ≤ (code y₁ : ℝ) := by exact_mod_cast hgt
      linarith [hb2.2, hb1.1]
  have hAu : (⋃ y : PrismSlabVertex L m hm hL, cell y) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    have hx_nn : 0 ≤ 4 * (x.1 + R) := by linarith [x.2.1]
    have hx_le : 4 * (x.1 + R) ≤ 4 * k := by
      have : x.1 ≤ R := x.2.2; dsimp only [R] at this ⊢; linarith
    let c_nat := min (Nat.floor (4 * (x.1 + R))) (4 * k - 1)
    have hc_lt : c_nat < 4 * k := lt_of_le_of_lt (Nat.min_le_right _ _) (by omega)
    let j_nat := c_nat / 4
    let q_nat := c_nat % 4
    let s0 : Bool := decide (2 ≤ q_nat)
    let s1 : Bool := decide (q_nat % 2 = 1)
    have hidx_q : idx s0 s1 = q_nat := by
      have : q_nat < 4 := Nat.mod_lt _ (by omega)
      dsimp only [idx, s0, s1]
      interval_cases q_nat <;> decide
    have hj_lt : j_nat < k := by dsimp only [j_nat]; omega
    let y : PrismSlabVertex L m hm hL := ⟨(s0, s1, ⟨j_nat, hj_lt⟩)⟩
    refine ⟨y, ?_⟩
    dsimp only [cell, y]
    rw [mem_preimage, hidx_q]
    have hcj : (c_nat : ℝ) / 4 = (j_nat : ℝ) + (q_nat : ℝ) / 4 := by
      have : c_nat = 4 * j_nat + q_nat := by dsimp only [j_nat, q_nat]; omega
      rw [this]; push_cast; ring
    have hcj1 : ((c_nat + 1 : ℕ) : ℝ) / 4 = (j_nat : ℝ) + ((q_nat + 1 : ℕ) : ℝ) / 4 := by
      have : c_nat = 4 * j_nat + q_nat := by dsimp only [j_nat, q_nat]; omega
      rw [this]; push_cast; ring
    split_ifs with htop
    · refine ⟨?_, x.2.2⟩
      have hfl : (c_nat : ℝ) ≤ 4 * (x.1 + R) :=
        (Nat.cast_le.mpr (Nat.min_le_left _ _)).trans (Nat.floor_le hx_nn)
      linarith
    · refine ⟨?_, ?_⟩
      · have hfl : (c_nat : ℝ) ≤ 4 * (x.1 + R) :=
          (Nat.cast_le.mpr (Nat.min_le_left _ _)).trans (Nat.floor_le hx_nn)
        linarith
      · have hmin : Nat.floor (4 * (x.1 + R)) < 4 * k - 1 := by
          by_contra hge
          have heq : c_nat = 4 * k - 1 := Nat.min_eq_right (le_of_not_gt hge)
          have : j_nat = k - 1 ∧ q_nat = 3 := by dsimp only [j_nat, q_nat]; omega
          exact htop ⟨by omega, this.2⟩
        have heq_fl : c_nat = Nat.floor (4 * (x.1 + R)) := Nat.min_eq_left hmin.le
        have hlt_fl := Nat.lt_floor_add_one (4 * (x.1 + R))
        rw [← heq_fl] at hlt_fl
        have hcj1' : (c_nat : ℝ) + 1 = 4 * ((j_nat : ℝ) + ((q_nat : ℝ) + 1) / 4) := by
          have : c_nat = 4 * j_nat + q_nat := by dsimp only [j_nat, q_nat]; omega
          rw [this]; push_cast; ring
        push_cast
        linarith [hcj1']
  have hmass (y : PrismSlabVertex L m hm hL) :
      (IntervalMMS R).reference (cell y) = (ENNReal.ofReal ((4 * k : ℕ) : ℝ))⁻¹ := by
    have hemb : MeasurableEmbedding (Subtype.val : IntervalCarrier R → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    rw [IntervalMMS, TauCeti.MetricMeasureSpace.reference_ofFinite]
    dsimp only [intervalMeasure]
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs ↦ hemb.measurableSet_image.mpr hs) _ (hAm y),
      smul_apply, smul_eq_mul, Measure.restrict_apply (hemb.measurableSet_image.mpr (hAm y))]
    have hidx_lt : idx y.val.1 y.val.2.1 < 4 := by
      cases y.val.1 <;> cases y.val.2.1 <;> simp [idx]
    have hvol_cell : volume (Subtype.val '' cell y ∩ Icc (-R) R) = ENNReal.ofReal (1 / 4) := by
      by_cases htop : y.val.2.2.1 + 1 = k ∧ idx y.val.1 y.val.2.1 = 3
      · have himg : Subtype.val '' cell y ∩ Icc (-R) R =
            Icc (-R + (y.val.2.2.1 : ℝ) + (idx y.val.1 y.val.2.1 : ℝ) / 4) R := by
          ext t
          simp only [cell, htop, and_self, ↓reduceIte, mem_inter_iff, mem_image, mem_preimage,
            Subtype.exists, exists_and_right, exists_eq_right]
          constructor
          · rintro ⟨⟨_, ht⟩, _⟩; exact ht
          · intro ht
            have hcc : t ∈ Icc (-R) R :=
              ⟨by linarith [ht.1, show (0 : ℝ) ≤ y.val.2.2.1 from Nat.cast_nonneg _,
                show (0 : ℝ) ≤ idx y.val.1 y.val.2.1 from Nat.cast_nonneg _], ht.2⟩
            exact ⟨⟨hcc, ht⟩, hcc⟩
        have hlen : R - (-R + (y.val.2.2.1 : ℝ) + (idx y.val.1 y.val.2.1 : ℝ) / 4) = 1 / 4 := by
          have h1 : (y.val.2.2.1 : ℝ) + 1 = k := by exact_mod_cast htop.1
          have h2 : (idx y.val.1 y.val.2.1 : ℝ) = 3 := by exact_mod_cast htop.2
          dsimp only [R]; linarith
        rw [himg, Real.volume_Icc, hlen]
      · have hle_R : -R + (y.val.2.2.1 : ℝ) + ((idx y.val.1 y.val.2.1 + 1 : ℕ) : ℝ) / 4 ≤ R := by
          have h1 : (y.val.2.2.1 : ℝ) + 1 ≤ k := by exact_mod_cast y.val.2.2.2
          have h2 : ((idx y.val.1 y.val.2.1 + 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hidx_lt
          dsimp only [R]; linarith
        have himg : Subtype.val '' cell y ∩ Icc (-R) R =
            Ico (-R + (y.val.2.2.1 : ℝ) + (idx y.val.1 y.val.2.1 : ℝ) / 4)
              (-R + (y.val.2.2.1 : ℝ) + ((idx y.val.1 y.val.2.1 + 1 : ℕ) : ℝ) / 4) := by
          ext t
          simp only [cell, htop, ↓reduceIte, mem_inter_iff, mem_image, mem_preimage,
            Subtype.exists, exists_and_right, exists_eq_right]
          constructor
          · rintro ⟨⟨_, ht⟩, _⟩; exact ht
          · intro ht
            have hcc : t ∈ Icc (-R) R :=
              ⟨by linarith [ht.1, show (0 : ℝ) ≤ y.val.2.2.1 from Nat.cast_nonneg _,
                show (0 : ℝ) ≤ idx y.val.1 y.val.2.1 from Nat.cast_nonneg _], ht.2.le.trans hle_R⟩
            exact ⟨⟨hcc, ht⟩, hcc⟩
        rw [himg, Real.volume_Ico, show (-R + (y.val.2.2.1 : ℝ) +
          ((idx y.val.1 y.val.2.1 + 1 : ℕ) : ℝ) / 4) -
          (-R + (y.val.2.2.1 : ℝ) + (idx y.val.1 y.val.2.1 : ℝ) / 4) = 1 / 4 by push_cast; ring]
    have hprod : (2 * R)⁻¹ * (1 / 4 : ℝ) = (((4 * k : ℕ) : ℝ))⁻¹ := by
      have hk_ne : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      dsimp only [R]; push_cast; field_simp [hk_ne]
    rw [hvol_cell, ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity), hprod, ENNReal.ofReal_inv_of_pos (by positivity)]
  have hcell_j (y : PrismSlabVertex L m hm hL) {x : IntervalCarrier R} (hx : x ∈ cell y) :
      -R + (y.val.2.2.1 : ℝ) ≤ x.1 ∧ x.1 ≤ -R + (y.val.2.2.1 : ℝ) + 1 := by
    have hidx_lt : idx y.val.1 y.val.2.1 < 4 := by
      cases y.val.1 <;> cases y.val.2.1 <;> simp [idx]
    dsimp only [cell] at hx
    rw [mem_preimage] at hx
    have hq_nn : (0 : ℝ) ≤ (idx y.val.1 y.val.2.1 : ℝ) / 4 := by positivity
    have hq1_le : ((idx y.val.1 y.val.2.1 + 1 : ℕ) : ℝ) / 4 ≤ 1 := by
      have : ((idx y.val.1 y.val.2.1 + 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hidx_lt
      linarith
    split_ifs at hx with htop
    · have hk_eq : -R + (y.val.2.2.1 : ℝ) + 1 = R := by
        have hcast : (y.val.2.2.1 : ℝ) + 1 = k := by exact_mod_cast htop.1
        dsimp only [R]; linarith
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hlift_dist : ∀ y₁ y₂ : PrismSlabVertex L m hm hL,
      ∀ x₁ ∈ cell y₁, ∀ x₂ ∈ cell y₂, dist x₁ x₂ ≤ dist y₁ y₂ + 1 := by
    intro y₁ y₂ x₁ hx₁ x₂ hx₂
    have hb1 := hcell_j y₁ hx₁
    have hb2 := hcell_j y₂ hx₂
    have hdx : dist x₁ x₂ = |x₁.1 - x₂.1| := rfl
    have hj_eq : |x₁.1 - x₂.1| ≤ |(y₁.val.2.2.1 : ℝ) - (y₂.val.2.2.1 : ℝ)| + 1 := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self ((y₁.val.2.2.1 : ℝ) - y₂.val.2.2.1),
        neg_le_abs ((y₁.val.2.2.1 : ℝ) - y₂.val.2.2.1), hb1.1, hb1.2, hb2.1, hb2.2]
    rw [hdx, prismSlab_dist_eq hm hL y₁ y₂]
    have h01 : 0 ≤ (if y₁.val.1 = y₂.val.1 then (0 : ℝ) else 1) := by split_ifs <;> norm_num
    have h02 : 0 ≤ (if y₁.val.2.1 = y₂.val.2.1 then (0 : ℝ) else 1) := by split_ifs <;> norm_num
    linarith
  have hpush_dist : ∀ y₁ y₂ : PrismSlabVertex L m hm hL,
      ∀ x₁ ∈ cell y₁, ∀ x₂ ∈ cell y₂, dist y₁ y₂ ≤ dist x₁ x₂ + 3 := by
    intro y₁ y₂ x₁ hx₁ x₂ hx₂
    have hb1 := hcell_j y₁ hx₁
    have hb2 := hcell_j y₂ hx₂
    have hdx : dist x₁ x₂ = |x₁.1 - x₂.1| := rfl
    have hj_eq : |(y₁.val.2.2.1 : ℝ) - (y₂.val.2.2.1 : ℝ)| ≤ |x₁.1 - x₂.1| + 1 := by
      rw [abs_le]
      constructor <;> linarith [le_abs_self (x₁.1 - x₂.1), neg_le_abs (x₁.1 - x₂.1),
        hb1.1, hb1.2, hb2.1, hb2.2]
    rw [hdx, prismSlab_dist_eq hm hL y₁ y₂]
    have h11 : (if y₁.val.1 = y₂.val.1 then (0 : ℝ) else 1) ≤ 1 := by split_ifs <;> norm_num
    have h12 : (if y₁.val.2.1 = y₂.val.2.1 then (0 : ℝ) else 1) ≤ 1 := by split_ifs <;> norm_num
    linarith
  have hApos : ∀ y : PrismSlabVertex L m hm hL, 0 < (IntervalMMS R).reference (cell y) := by
    intro y; rw [hmass y]
    exact ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top
  have hpart := roughCurv_of_roughCurv_partition (IntervalMMS R) (c_lift := 1) (c_push := 3)
    (h₀ := h) hK_pos.le hh₁_pos.le h_ivl cell hAm hAd hAu hApos zero_le_one (by norm_num)
    (by linarith [min_le_left (h - 4) (2 * R)]) hlift_dist hpush_dist
  have heq_m : (∑ y : PrismSlabVertex L m hm hL,
    (IntervalMMS R).reference (cell y) • Measure.dirac y) =
      m_slab := Finset.sum_congr rfl fun y _ ↦ by rw [hmass y]
  have hpart' : RoughCurv (TauCeti.MetricMeasureSpace.ofFinite m_slab) h K_prism := by
    let : IsFiniteMeasure
        (∑ y : PrismSlabVertex L m hm hL, (IntervalMMS R).reference (cell y) • Measure.dirac y) :=
      ⟨by rw [heq_m]; exact measure_lt_top m_slab Set.univ⟩
    have heq_mms : TauCeti.MetricMeasureSpace.ofFinite
          (∑ y : PrismSlabVertex L m hm hL, (IntervalMMS R).reference (cell y) • Measure.dirac y) =
        TauCeti.MetricMeasureSpace.ofFinite m_slab := by
      congr 1
    dsimp only at hpart
    rwa [heq_mms] at hpart
  have hLambda : RoughLambdaCurv (TauCeti.MetricMeasureSpace.ofFinite m_slab)
      (Real.sqrt 2) h K_prism := by
    intro μ₀ μ₁ hac₀ hac₁ hb₀ hb₁ hE₀ hE₁ t ht
    obtain ⟨η, hacη, hbη, hmid, hent⟩ := hpart' hac₀ hac₁ hb₀ hb₁ hE₀ hE₁ t ht
    refine ⟨η, hacη, hbη, ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        have hW := hmid.1
        have hle : t * dist μ₀ μ₁ ≤ t * Real.sqrt 2 * dist μ₀ μ₁ := by
          calc t * dist μ₀ μ₁ = (t * dist μ₀ μ₁) * 1 := (mul_one _).symm
            _ ≤ (t * dist μ₀ μ₁) * Real.sqrt 2 :=
                mul_le_mul_of_nonneg_left h1 (mul_nonneg ht.1 dist_nonneg)
            _ = t * Real.sqrt 2 * dist μ₀ μ₁ := by ring
        linarith
      · have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
        have hW := hmid.2
        have hle : (1 - t) * dist μ₀ μ₁ ≤ (1 - t) * Real.sqrt 2 * dist μ₀ μ₁ := by
          calc (1 - t) * dist μ₀ μ₁ = ((1 - t) * dist μ₀ μ₁) * 1 := (mul_one _).symm
            _ ≤ ((1 - t) * dist μ₀ μ₁) * Real.sqrt 2 :=
                mul_le_mul_of_nonneg_left h1 (mul_nonneg (sub_nonneg.mpr ht.2) dist_nonneg)
            _ = (1 - t) * Real.sqrt 2 * dist μ₀ μ₁ := by ring
        linarith
    · have hW_le : perturbedWassersteinLambdaSigned K_prism (Real.sqrt 2) h
          ((μ₀ : ProbabilityMeasure (PrismSlabVertex L m hm hL)) :
            Measure (PrismSlabVertex L m hm hL))
          ((μ₁ : ProbabilityMeasure (PrismSlabVertex L m hm hL)) :
            Measure (PrismSlabVertex L m hm hL)) ≤
          perturbedWassersteinSigned K_prism h
            ((μ₀ : ProbabilityMeasure (PrismSlabVertex L m hm hL)) :
              Measure (PrismSlabVertex L m hm hL))
            ((μ₁ : ProbabilityMeasure (PrismSlabVertex L m hm hL)) :
              Measure (PrismSlabVertex L m hm hL)) := by
        simp only [perturbedWassersteinLambdaSigned, perturbedWassersteinSigned]
        split_ifs with hK_neg
        · rw [perturbedWassersteinLambdaPlus, perturbedWassersteinPlus]
          refine ENNReal.toReal_mono (perturbedWassersteinEDistPlus_ne_top (by linarith) μ₀ μ₁) ?_
          refine le_iInf₂ fun q hq ↦ (iInf₂_le q hq).trans ?_
          refine ENNReal.rpow_le_rpow
            (lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal ?_) (by positivity)
          have hsq : 1 ≤ Real.sqrt 2 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
          have hinv : (Real.sqrt 2)⁻¹ ≤ 1 := by
            rw [inv_le_one_iff₀]; right; exact hsq
          exact pow_le_pow_left₀ (le_max_right _ _)
            (max_le_max_right _ (by nlinarith [show 0 ≤ dist p.1 p.2 from dist_nonneg])) 2
        · exact absurd hK_pos.le hK_neg
      have hW_nn : 0 ≤ perturbedWassersteinLambdaSigned K_prism (Real.sqrt 2) h
          ((μ₀ : ProbabilityMeasure (PrismSlabVertex L m hm hL)) :
            Measure (PrismSlabVertex L m hm hL))
          ((μ₁ : ProbabilityMeasure (PrismSlabVertex L m hm hL)) :
            Measure (PrismSlabVertex L m hm hL)) := by
        simp only [perturbedWassersteinLambdaSigned]
        split_ifs with hK_neg
        · rw [perturbedWassersteinLambdaPlus]; exact ENNReal.toReal_nonneg
        · exact absurd hK_pos.le hK_neg
      have hquad : K_prism / 2 * t * (1 - t) *
          (perturbedWassersteinLambdaSigned K_prism (Real.sqrt 2) h
            ((μ₀ : ProbabilityMeasure (PrismSlabVertex L m hm hL)) :
              Measure (PrismSlabVertex L m hm hL))
            ((μ₁ : ProbabilityMeasure (PrismSlabVertex L m hm hL)) :
              Measure (PrismSlabVertex L m hm hL))) ^ 2 ≤
          K_prism / 2 * t * (1 - t) *
            (perturbedWassersteinSigned K_prism h
              ((μ₀ : ProbabilityMeasure (PrismSlabVertex L m hm hL)) :
                Measure (PrismSlabVertex L m hm hL))
              ((μ₁ : ProbabilityMeasure (PrismSlabVertex L m hm hL)) :
                Measure (PrismSlabVertex L m hm hL))) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW_nn hW_le 2)
          (mul_nonneg (mul_nonneg (div_nonneg hK_pos.le zero_le_two) ht.1) (sub_nonneg.mpr ht.2))
      exact hent.trans (EReal.sub_le_sub le_rfl (EReal.coe_le_coe_iff.mpr hquad))
  exact ⟨hK_pos, hpart', hLambda, (prismPolytope3_card_and_diam L (by omega)).2⟩

end LocalUnboundedExamples

section GraphPhaseTransitionAndRemark5

/-! ### 5. Universal `Λ * h < 1 ⇒ K ≤ 0` Graph Phase Transition & Remark 5 Master Bundle -/

/-- **Universal `Λ * h < 1 ⇒ K ≤ 0` Phase Transition (Remark 5, L1181–1182)**:
on any finite unweighted graph `(V, G)` with `2 ≤ |V|` (`dist u v = G.dist u v`) endowed with the
uniform probability measure `m_unif`, testing adjacent near-uniform perturbations
`ν_i^ε = (1 - ε) m_unif + ε δ_{u_i}` forces `K ≤ 0` whenever `1 ≤ Λ`, `0 ≤ h`, and `Λ * h < 1`. -/
-- tier: T2
theorem graph_uniform_phase_transition_nonpos {V : Type*}
    [Fintype V] [DecidableEq V] [MetricSpace V] [CompleteSpace V]
    [SecondCountableTopology V] [MeasurableSpace V] [MeasurableSingletonClass V] [BorelSpace V]
    (G : SimpleGraph V) (hdist : ∀ u v : V, dist u v = (G.dist u v : ℝ))
    (hcard : 2 ≤ Fintype.card V)
    {Λ h K : ℝ} (hΛ : 1 ≤ Λ) (hh : 0 ≤ h) (hΛh : Λ * h < 1) :
    let m_unif : Measure V := ∑ v : V, (ENNReal.ofReal (Fintype.card V : ℝ))⁻¹ • Measure.dirac v
    have : IsFiniteMeasure m_unif := ⟨by
      rw [VoronoiDiscretization.measure_finset_sum_apply]
      exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.mul_lt_top
        (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (by positivity))) (by simp)⟩
    RoughLambdaCurv (TauCeti.MetricMeasureSpace.ofFinite m_unif) Λ h K → K ≤ 0 := by
  intro m_unif _ hcurv
  have hN_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (by omega)
  have hN_ge2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
  have hprob_m : IsProbabilityMeasure m_unif := ⟨by
    rw [VoronoiDiscretization.measure_finset_sum_apply]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ,
      Set.indicator_of_mem]
    change ∑ _v : V, (ENNReal.ofReal (Fintype.card V : ℝ))⁻¹ * 1 = 1
    simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← ENNReal.ofReal_inv_of_pos hN_pos, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_inv_cancel₀ hN_pos.ne', ENNReal.ofReal_one]⟩
  have hm_single (v : V) : m_unif {v} = (ENNReal.ofReal (Fintype.card V : ℝ))⁻¹ := by
    classical
    rw [VoronoiDiscretization.measure_finset_sum_apply, Finset.sum_eq_single v]
    · simp [Measure.dirac_apply' _ (measurableSet_singleton v)]
    · intro w _ hw
      simp [Measure.dirac_apply' _ (measurableSet_singleton v), hw.symm]
    · intro hv; exact (hv (Finset.mem_univ v)).elim
  have hpos_m (v : V) : 0 < m_unif {v} := by
    rw [hm_single v]; exact ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top
  have hm_top (v : V) : m_unif {v} ≠ ∞ := by
    rw [hm_single v]; exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hN_pos).ne'
  obtain ⟨u₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
  have hne_ex : ∃ v : V, v ≠ u₀ := by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ : Finset V) ⊆ {u₀} := fun x _ ↦ Finset.mem_singleton.mpr (hall x)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_singleton u₀).le
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨u₁, hu_ne⟩ := hne_ex
  have hne_u01 : u₀ ≠ u₁ := hu_ne.symm
  by_contra hK_not
  have hK_pos : 0 < K := lt_of_not_ge hK_not
  have hM_bdd : Bornology.IsBounded (Set.univ : Set V) :=
    Set.Finite.isBounded (Set.toFinite _)
  refine absurd hK_pos (not_lt.mpr (nogo_phase_transition_alg hΛ hh hΛh
    (C_V := (Fintype.card V : ℝ) - 1) (by linarith) fun ε hε0 hε1 ↦ ?_))
  let ρ : V → V → ℝ := fun u v ↦ if v = u then 1 + ((Fintype.card V : ℝ) - 1) * ε else 1 - ε
  have hρ_pos (u v : V) : 0 < ρ u v := by
    dsimp only [ρ]; split_ifs <;> nlinarith
  let ν : V → Measure V := fun u ↦ m_unif.withDensity (fun v ↦ ENNReal.ofReal (ρ u v))
  have hν_prob (u : V) : IsProbabilityMeasure (ν u) := ⟨by
    dsimp only [ν]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_finset_sum_measure_loc]
    · have hsum_one : ∑ v : V, (Fintype.card V : ℝ)⁻¹ * ρ u v = 1 := by
        have hsplit : ∑ v : V, (Fintype.card V : ℝ)⁻¹ * ρ u v =
            (Fintype.card V : ℝ)⁻¹ * ∑ v : V, ρ u v := (Finset.mul_sum _ _ _).symm
        rw [hsplit]
        have hsum_ρ : ∑ v : V, ρ u v = (Fintype.card V : ℝ) := by
          classical
          have heq : ∑ v : V, ρ u v =
              (∑ _v : V, (1 - ε)) + (Fintype.card V : ℝ) * ε := by
            calc ∑ v : V, ρ u v = ∑ v : V,
                  ((1 - ε) + if v = u then (Fintype.card V : ℝ) * ε else 0) :=
                  Finset.sum_congr rfl fun v _ ↦ by dsimp only [ρ]; split_ifs <;> ring
              _ = (∑ _v : V, (1 - ε)) +
                    ∑ v : V, (if v = u then (Fintype.card V : ℝ) * ε else 0) :=
                  Finset.sum_add_distrib
              _ = _ := by
                  rw [Finset.sum_ite_eq' Finset.univ u (fun _ ↦ (Fintype.card V : ℝ) * ε)]
                  simp
          rw [heq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        rw [hsum_ρ, inv_mul_cancel₀ hN_pos.ne']
      calc ∑ v : V, ∫⁻ x, ENNReal.ofReal (ρ u x) ∂((ENNReal.ofReal (Fintype.card V : ℝ))⁻¹ •
              Measure.dirac v)
          = ∑ v : V, (ENNReal.ofReal (Fintype.card V : ℝ))⁻¹ * ENNReal.ofReal (ρ u v) := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [lintegral_smul_measure, smul_eq_mul,
                lintegral_dirac' _ (measurable_of_countable _)]
        _ = ∑ v : V, ENNReal.ofReal ((Fintype.card V : ℝ)⁻¹ * ρ u v) := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [← ENNReal.ofReal_inv_of_pos hN_pos, ← ENNReal.ofReal_mul (by positivity)]
        _ = ENNReal.ofReal (∑ v : V, (Fintype.card V : ℝ)⁻¹ * ρ u v) :=
              (ENNReal.ofReal_sum_of_nonneg
                fun v _ ↦ mul_nonneg (by positivity) (hρ_pos u v).le).symm
        _ = 1 := by rw [hsum_one, ENNReal.ofReal_one]⟩
  let : IsProbabilityMeasure (ν u₀) := hν_prob u₀
  let : IsProbabilityMeasure (ν u₁) := hν_prob u₁
  let μ₀ : TauCeti.WassersteinSpace 2 V :=
    TauCeti.WassersteinSpace.mk (ν u₀).toProbabilityMeasure
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded u₀ hM_bdd (.of_forall mem_univ))
  let μ₁ : TauCeti.WassersteinSpace 2 V :=
    TauCeti.WassersteinSpace.mk (ν u₁).toProbabilityMeasure
      (TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded u₀ hM_bdd (.of_forall mem_univ))
  have hμ₀_coe : ((μ₀ : ProbabilityMeasure V) : Measure V) = ν u₀ := by simp [μ₀]
  have hμ₁_coe : ((μ₁ : ProbabilityMeasure V) : Measure V) = ν u₁ := by simp [μ₁]
  have hac (u : V) : ν u ≪ m_unif := withDensity_absolutelyContinuous _ _
  have hEnt_ub (u : V) :
      TauCeti.boltzmannEntropy m_unif (ν u) ≤
        ((((Fintype.card V : ℝ) - 1) * ε ^ 2 : ℝ) : EReal) ∧
      TauCeti.boltzmannEntropy m_unif (ν u) ≠ ⊤ := by
    have hrn : (ν u).rnDeriv m_unif =ᵐ[m_unif] fun v ↦ ENNReal.ofReal (ρ u v) :=
      Measure.rnDeriv_withDensity₀ m_unif (measurable_of_countable _).aemeasurable
    rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous (hac u)]
    let f (v : V) : ℝ := ρ u v * Real.log (ρ u v)
    have hf_sum : ∑ v : V, (Fintype.card V : ℝ)⁻¹ * f v ≤ ((Fintype.card V : ℝ) - 1) * ε ^ 2 := by
      have hsplit : ∑ v : V, (Fintype.card V : ℝ)⁻¹ * f v =
          (Fintype.card V : ℝ)⁻¹ * (f u + ∑ v ∈ Finset.univ.erase u, f v) := by
        rw [← Finset.mul_sum, Finset.add_sum_erase Finset.univ f (Finset.mem_univ u)]
      have hfu : f u ≤ ((Fintype.card V : ℝ) - 1) * ε + ((Fintype.card V : ℝ) - 1) ^ 2 * ε ^ 2 := by
        dsimp only [f, ρ]
        simp only [↓reduceIte]
        have hlog :=
          Real.log_le_sub_one_of_pos (by nlinarith : 0 < 1 + ((Fintype.card V : ℝ) - 1) * ε)
        have hnn : 0 ≤ 1 + ((Fintype.card V : ℝ) - 1) * ε := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hlog hnn]
      have hfv (v : V) (hv : v ∈ Finset.univ.erase u) : f v ≤ -ε + ε ^ 2 := by
        have hne : v ≠ u := (Finset.mem_erase.mp hv).1
        dsimp only [f, ρ]
        simp only [hne, ↓reduceIte]
        have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - ε)
        have hnn : 0 ≤ 1 - ε := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hlog hnn]
      have hsum_erase : ∑ v ∈ Finset.univ.erase u, f v ≤
          ((Fintype.card V : ℝ) - 1) * (-ε + ε ^ 2) := by
        have hcard_er : (Finset.univ.erase u : Finset V).card = Fintype.card V - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
        calc ∑ v ∈ Finset.univ.erase u, f v
            ≤ ∑ _v ∈ Finset.univ.erase u, (-ε + ε ^ 2) := Finset.sum_le_sum hfv
          _ = ((Fintype.card V - 1 : ℕ) : ℝ) * (-ε + ε ^ 2) := by
              rw [Finset.sum_const, hcard_er, nsmul_eq_mul]
          _ = ((Fintype.card V : ℝ) - 1) * (-ε + ε ^ 2) := by
              rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
      rw [hsplit]
      have htot : f u + ∑ v ∈ Finset.univ.erase u, f v ≤
          (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * ε ^ 2 := by nlinarith
      calc (Fintype.card V : ℝ)⁻¹ * (f u + ∑ v ∈ Finset.univ.erase u, f v)
          ≤ (Fintype.card V : ℝ)⁻¹ * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * ε ^ 2) :=
            mul_le_mul_of_nonneg_left htot (by positivity)
        _ = ((Fintype.card V : ℝ) - 1) * ε ^ 2 := by field_simp [hN_pos.ne']
    have hl_pos : ∫⁻ x, ENNReal.ofReal (((ν u).rnDeriv m_unif x).toReal *
          Real.log ((ν u).rnDeriv m_unif x).toReal) ∂m_unif =
        ENNReal.ofReal (∑ v : V, (Fintype.card V : ℝ)⁻¹ * max (f v) 0) := by
      rw [lintegral_congr_ae (hrn.mono fun v hv ↦ by
        rw [hv, ENNReal.toReal_ofReal (hρ_pos u v).le])]
      rw [lintegral_finset_sum_measure_loc]
      simp only [lintegral_smul_measure, smul_eq_mul,
        lintegral_dirac' _ (measurable_of_countable _)]
      have hterm : ∑ v : V, (ENNReal.ofReal (Fintype.card V : ℝ))⁻¹ * ENNReal.ofReal (f v) =
          ∑ v : V, ENNReal.ofReal ((Fintype.card V : ℝ)⁻¹ * max (f v) 0) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← ENNReal.ofReal_inv_of_pos hN_pos, ← ENNReal.ofReal_mul (by positivity)]
        rcases le_total (f v) 0 with hfv | hfv
        · rw [max_eq_right hfv, mul_zero, ENNReal.ofReal_zero,
            ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hfv)]
        · rw [max_eq_left hfv]
      rw [hterm]
      exact (ENNReal.ofReal_sum_of_nonneg
        fun v _ ↦ mul_nonneg (by positivity) (le_max_right _ _)).symm
    have hl_neg : ∫⁻ x, ENNReal.ofReal (-(((ν u).rnDeriv m_unif x).toReal *
          Real.log ((ν u).rnDeriv m_unif x).toReal)) ∂m_unif =
        ENNReal.ofReal (∑ v : V, (Fintype.card V : ℝ)⁻¹ * max (-(f v)) 0) := by
      rw [lintegral_congr_ae (hrn.mono fun v hv ↦ by
        rw [hv, ENNReal.toReal_ofReal (hρ_pos u v).le])]
      rw [lintegral_finset_sum_measure_loc]
      simp only [lintegral_smul_measure, smul_eq_mul,
        lintegral_dirac' _ (measurable_of_countable _)]
      have hterm : ∑ v : V, (ENNReal.ofReal (Fintype.card V : ℝ))⁻¹ * ENNReal.ofReal (-(f v)) =
          ∑ v : V, ENNReal.ofReal ((Fintype.card V : ℝ)⁻¹ * max (-(f v)) 0) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← ENNReal.ofReal_inv_of_pos hN_pos, ← ENNReal.ofReal_mul (by positivity)]
        rcases le_total (-(f v)) 0 with hfv | hfv
        · rw [max_eq_right hfv, mul_zero, ENNReal.ofReal_zero,
            ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hfv)]
        · rw [max_eq_left hfv]
      rw [hterm]
      exact (ENNReal.ofReal_sum_of_nonneg
        fun v _ ↦ mul_nonneg (by positivity) (le_max_right _ _)).symm
    have hpe_ne_top : ∫⁻ x, ENNReal.ofReal (((ν u).rnDeriv m_unif x).toReal *
        Real.log ((ν u).rnDeriv m_unif x).toReal) ∂m_unif ≠ ∞ := by
      rw [hl_pos]; exact ENNReal.ofReal_ne_top
    rw [TauCeti.potentialEnergy_of_lintegral_ne_top hpe_ne_top, hl_pos, hl_neg]
    have hdiff_eq : (ENNReal.ofReal (∑ v : V, (Fintype.card V : ℝ)⁻¹ * max (f v) 0)).toReal -
        (ENNReal.ofReal (∑ v : V, (Fintype.card V : ℝ)⁻¹ * max (-(f v)) 0)).toReal =
        ∑ v : V, (Fintype.card V : ℝ)⁻¹ * f v := by
      rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun v _ ↦
        mul_nonneg (by positivity) (le_max_right _ _)),
        ENNReal.toReal_ofReal (Finset.sum_nonneg fun v _ ↦
          mul_nonneg (by positivity) (le_max_right _ _)),
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      have hmax_sub : max (f v) 0 - max (-(f v)) 0 = f v := by
        rcases le_total (f v) 0 with hfv | hfv <;> simp [hfv]
      rw [← mul_sub, hmax_sub]
    rw [← EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top,
      ← EReal.coe_ennreal_toReal ENNReal.ofReal_ne_top, ← EReal.coe_sub, hdiff_eq]
    exact ⟨EReal.coe_le_coe_iff.mpr hf_sum, EReal.coe_ne_top _⟩
  have hW_lb : (Λ⁻¹ - h) ^ 2 * ε ≤
      (perturbedWassersteinLambdaSigned K Λ h (ν u₀) (ν u₁)) ^ 2 := by
    have hpos_c : 0 < Λ⁻¹ - h := by
      have h1 : h < Λ⁻¹ := by
        rw [inv_eq_one_div, lt_div_iff₀ (by positivity)]
        linarith
      linarith
    have hed_lb : ENNReal.ofReal ((Λ⁻¹ - h) * Real.sqrt ε) ≤
        perturbedWassersteinEDistLambdaPlus Λ h (ν u₀) (ν u₁) := by
      refine le_iInf₂ fun q hq ↦ ?_
      have hq_u0_univ : q ({u₀} ×ˢ Set.univ) = ENNReal.ofReal ((1 - ε) / Fintype.card V + ε) := by
        have h1 := congrArg (· {u₀}) hq.fst_eq
        rw [Measure.fst_apply (measurableSet_singleton u₀), ← Set.prod_univ] at h1
        rw [h1]
        dsimp only [ν]
        rw [withDensity_apply _ (measurableSet_singleton u₀), Measure.restrict_singleton,
          lintegral_smul_measure, smul_eq_mul,
          lintegral_dirac' _ (measurable_of_countable _),
          hm_single u₀, ← ENNReal.ofReal_inv_of_pos hN_pos,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [ρ]; simp only [↓reduceIte]; field_simp [hN_pos.ne']; ring
      have hq_univ_u0 : q (Set.univ ×ˢ {u₀}) = ENNReal.ofReal ((1 - ε) / Fintype.card V) := by
        have h1 := congrArg (· {u₀}) hq.snd_eq
        rw [Measure.snd_apply (measurableSet_singleton u₀), ← Set.univ_prod] at h1
        rw [h1]
        dsimp only [ν]
        rw [withDensity_apply _ (measurableSet_singleton u₀), Measure.restrict_singleton,
          lintegral_smul_measure, smul_eq_mul,
          lintegral_dirac' _ (measurable_of_countable _),
          hm_single u₀, ← ENNReal.ofReal_inv_of_pos hN_pos,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; dsimp only [ρ]; simp only [hne_u01, ↓reduceIte]; ring
      let S : Set (V × V) := ({u₀} : Set V) ×ˢ ({u₀}ᶜ : Set V)
      have hS_meas : MeasurableSet S :=
        (measurableSet_singleton u₀).prod (measurableSet_singleton u₀).compl
      have hdiag_le : q ({u₀} ×ˢ {u₀}) ≤ ENNReal.ofReal ((1 - ε) / Fintype.card V) := by
        rw [← hq_univ_u0]
        exact measure_mono (Set.prod_mono_left (Set.subset_univ _))
      have hunion_eq : ({u₀} : Set V) ×ˢ Set.univ = S ∪ ({u₀} ×ˢ {u₀}) := by
        ext ⟨a, b⟩; simp [S]; tauto
      have hdisj : Disjoint S ({u₀} ×ˢ {u₀}) := Set.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ h1.2 h2.2
      have hadd_eq : q ({u₀} ×ˢ Set.univ) = q S + q ({u₀} ×ˢ {u₀}) := by
        rw [hunion_eq,
          measure_union hdisj ((measurableSet_singleton u₀).prod (measurableSet_singleton u₀))]
      have hqS_ge : ENNReal.ofReal ε ≤ q S := by
        have hsum_le : ENNReal.ofReal ((1 - ε) / Fintype.card V + ε) ≤
            q S + ENNReal.ofReal ((1 - ε) / Fintype.card V) := by
          calc ENNReal.ofReal ((1 - ε) / Fintype.card V + ε) = q ({u₀} ×ˢ Set.univ) :=
            hq_u0_univ.symm
            _ = q S + q ({u₀} ×ˢ {u₀}) := hadd_eq
            _ ≤ q S + ENNReal.ofReal ((1 - ε) / Fintype.card V) := add_le_add le_rfl hdiag_le
        have hle_eq : ENNReal.ofReal ε + ENNReal.ofReal ((1 - ε) / Fintype.card V) =
            ENNReal.ofReal ((1 - ε) / Fintype.card V + ε) := by
          rw [← ENNReal.ofReal_add hε0.le (by positivity), add_comm]
        rw [← hle_eq] at hsum_le
        exact ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top hsum_le
      have hcost_S : ∀ p ∈ S, ENNReal.ofReal ((Λ⁻¹ - h) ^ 2) ≤
          ENNReal.ofReal ((max (Λ⁻¹ * dist p.1 p.2 - h) 0) ^ 2) := by
        rintro ⟨a, b⟩ ⟨ha, hb⟩
        have ha' : a = u₀ := Set.mem_singleton_iff.mp ha
        have hb' : b ≠ u₀ := hb
        have hdist1 : (1 : ℝ) ≤ dist a b := by
          rw [ha', hdist u₀ b]
          have hne_g : G.dist u₀ b ≠ 0 := by
            intro h0
            have hd0 : dist u₀ b = 0 := by rw [hdist u₀ b, h0, Nat.cast_zero]
            exact hb' (eq_of_dist_eq_zero hd0).symm
          exact_mod_cast Nat.pos_of_ne_zero hne_g
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hpos_c.le ?_ 2)
        exact le_trans (by nlinarith [show 0 < Λ⁻¹ by positivity]) (le_max_left _ _)
      have hlint_ge : ENNReal.ofReal ((Λ⁻¹ - h) ^ 2 * ε) ≤
          ∫⁻ p, ENNReal.ofReal ((max (Λ⁻¹ * dist p.1 p.2 - h) 0) ^ 2) ∂q := by
        calc ENNReal.ofReal ((Λ⁻¹ - h) ^ 2 * ε)
            = ENNReal.ofReal ((Λ⁻¹ - h) ^ 2) * ENNReal.ofReal ε :=
              ENNReal.ofReal_mul (sq_nonneg _)
          _ ≤ ENNReal.ofReal ((Λ⁻¹ - h) ^ 2) * q S :=
            mul_le_mul_of_nonneg_left hqS_ge (by positivity)
          _ = ∫⁻ _ in S, ENNReal.ofReal ((Λ⁻¹ - h) ^ 2) ∂q := by rw [setLIntegral_const]
          _ ≤ ∫⁻ p in S, ENNReal.ofReal ((max (Λ⁻¹ * dist p.1 p.2 - h) 0) ^ 2) ∂q :=
              setLIntegral_mono' hS_meas hcost_S
          _ ≤ ∫⁻ p, ENNReal.ofReal ((max (Λ⁻¹ * dist p.1 p.2 - h) 0) ^ 2) ∂q :=
              setLIntegral_le_lintegral _ _
      have hrpow : ENNReal.ofReal (((Λ⁻¹ - h) ^ 2 * ε) ^ (1 / 2 : ℝ)) =
          (ENNReal.ofReal ((Λ⁻¹ - h) ^ 2 * ε)) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity)]
        norm_num
      calc ENNReal.ofReal ((Λ⁻¹ - h) * Real.sqrt ε)
          = ENNReal.ofReal (((Λ⁻¹ - h) ^ 2 * ε) ^ (1 / 2 : ℝ)) := by
              congr 1
              rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos_c.le]
        _ = (ENNReal.ofReal ((Λ⁻¹ - h) ^ 2 * ε)) ^ (1 / 2 : ℝ) := hrpow
        _ ≤ (∫⁻ p, ENNReal.ofReal ((max (Λ⁻¹ * dist p.1 p.2 - h) 0) ^ 2) ∂q) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hlint_ge (by positivity)
    simp only [perturbedWassersteinLambdaSigned]
    split_ifs with hK_neg
    · rw [perturbedWassersteinLambdaPlus]
      have hne_top := perturbedWassersteinEDistLambdaPlus_ne_top (by positivity) hh μ₀ μ₁
      rw [hμ₀_coe, hμ₁_coe] at hne_top
      have htoReal := ENNReal.toReal_mono hne_top hed_lb
      rw [ENNReal.toReal_ofReal (mul_nonneg hpos_c.le (Real.sqrt_nonneg ε))] at htoReal
      have hsq := pow_le_pow_left₀ (mul_nonneg hpos_c.le (Real.sqrt_nonneg ε)) htoReal 2
      rwa [mul_pow, Real.sq_sqrt hε0.le] at hsq
    · exact absurd hK_pos.le hK_neg
  obtain ⟨η, -, -, -, hconv⟩ := hcurv
    (by rw [TauCeti.MetricMeasureSpace.reference_ofFinite, hμ₀_coe]; exact hac u₀)
    (by rw [TauCeti.MetricMeasureSpace.reference_ofFinite, hμ₁_coe]; exact hac u₁)
    (hM_bdd.subset (Set.subset_univ _)) (hM_bdd.subset (Set.subset_univ _))
    (by rw [TauCeti.MetricMeasureSpace.reference_ofFinite, hμ₀_coe]; exact (hEnt_ub u₀).2)
    (by rw [TauCeti.MetricMeasureSpace.reference_ofFinite, hμ₁_coe]; exact (hEnt_ub u₁).2)
    (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [TauCeti.MetricMeasureSpace.reference_ofFinite, hμ₀_coe, hμ₁_coe] at hconv
  have hη_nn : (0 : EReal) ≤
    TauCeti.boltzmannEntropy m_unif ((η : ProbabilityMeasure V) : Measure V) :=
    boltzmannEntropy_nonneg_of_isProbabilityMeasure m_unif _
  have hE0_nn : (0 : EReal) ≤ TauCeti.boltzmannEntropy m_unif (ν u₀) :=
    boltzmannEntropy_nonneg_of_isProbabilityMeasure m_unif _
  have hE1_nn : (0 : EReal) ≤ TauCeti.boltzmannEntropy m_unif (ν u₁) :=
    boltzmannEntropy_nonneg_of_isProbabilityMeasure m_unif _
  have hE0_coe : ((TauCeti.boltzmannEntropy m_unif (ν u₀)).toReal : EReal) =
      TauCeti.boltzmannEntropy m_unif (ν u₀) :=
    EReal.coe_toReal (hEnt_ub u₀).2 (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hE0_nn))
  have hE1_coe : ((TauCeti.boltzmannEntropy m_unif (ν u₁)).toReal : EReal) =
      TauCeti.boltzmannEntropy m_unif (ν u₁) :=
    EReal.coe_toReal (hEnt_ub u₁).2 (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) hE1_nn))
  have hE0 : (TauCeti.boltzmannEntropy m_unif (ν u₀)).toReal ≤ ((Fintype.card V : ℝ) - 1) * ε ^ 2 :=
    EReal.coe_le_coe_iff.mp (hE0_coe.symm ▸ (hEnt_ub u₀).1)
  have hE1 : (TauCeti.boltzmannEntropy m_unif (ν u₁)).toReal ≤ ((Fintype.card V : ℝ) - 1) * ε ^ 2 :=
    EReal.coe_le_coe_iff.mp (hE1_coe.symm ▸ (hEnt_ub u₁).1)
  have hRHS : ((1 - (1 / 2 : ℝ) : ℝ) : EReal) * TauCeti.boltzmannEntropy m_unif (ν u₀) +
      (((1 / 2 : ℝ) : ℝ) : EReal) * TauCeti.boltzmannEntropy m_unif (ν u₁) -
      ((K / 2 * (1 / 2) * (1 - (1 / 2)) *
        (perturbedWassersteinLambdaSigned K Λ h (ν u₀) (ν u₁)) ^ 2 : ℝ) : EReal) ≤
      ((((Fintype.card V : ℝ) - 1) * ε ^ 2 - (K / Λ ^ 2 / 8) * (Λ⁻¹ - h) ^ 2 * ε : ℝ) : EReal) := by
    rw [← hE0_coe, ← hE1_coe, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hΛ2 : 1 ≤ Λ ^ 2 := by nlinarith
    have hKL : K / Λ ^ 2 / 8 ≤ K / 8 := by
      have : K / Λ ^ 2 ≤ K := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
      linarith
    have h1 : (K / Λ ^ 2 / 8) * (Λ⁻¹ - h) ^ 2 * ε ≤ (K / 8) * (Λ⁻¹ - h) ^ 2 * ε :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKL (sq_nonneg _)) hε0.le
    have h2 : (K / 8) * ((Λ⁻¹ - h) ^ 2 * ε) ≤
        (K / 8) * (perturbedWassersteinLambdaSigned K Λ h (ν u₀) (ν u₁)) ^ 2 :=
      mul_le_mul_of_nonneg_left hW_lb (by positivity)
    linarith
  exact EReal.coe_le_coe_iff.mp (hη_nn.trans (hconv.trans hRHS))

/-- **Remark 5 (`rem:local-to-global-nogo`, Paper 2 L1161–1185)**:
comprehensive failure of local-to-global diameter propagation at positive roughness `h > 0`:
1. On flat intervals `B = [-R, R]` (`R ≥ h/2 > 0`), `1D` Gaussian quantile Talagrand transfer holds
   with constant `(4/π) R^2`, yielding uniform positive `RoughCurv ≥ π h^2 / (16 R^4)` and strong
   `RoughCDs ≥ 3 h^6 / (16384 π R^8)` (`N ≥ 2`);
2. On arbitrarily large circles `S^1(0, R_big)` (`2 * R_loc < π * R_big`), `R_loc`-balls satisfy
   the exact same positive `RoughCurv` and `RoughCDs` while `diam(S^1) = π * R_big → ∞`;
3. On long cycle graphs `C_n` (`4m ≤ n`, `2 < h`), isometric `(2m + 1)`-vertex arc slabs satisfy
   positive `RoughCurv` independently of `n` while `n / 2 ≤ diam(C_n) → ∞`;
4. Explicit convex $3$-polytopal prisms `prismPolytope3 L hL ⊂ ℝ^3` (`G(P_L) ≅ C_4 × {0, ..., L}`,
   `combDiam(P_L) = L + 2 → ∞`) carry uniform positive local `(√2, h)-Curv` (`4 < h`) on
   isometric slabs `PrismSlabVertex L m hm hL` independently of `L`;
5. Universal phase transition: on any finite unweighted graph `(V, G)` (`2 ≤ |V|`, uniform
   measure), `1 ≤ Λ`, `0 ≤ h`, `Λ * h < 1`, and `RoughLambdaCurv (ofFinite m_unif) Λ h K` force
   `K ≤ 0`. -/
-- tier: T2
theorem rem_local_to_global_nogo :
    (∀ {h R : ℝ}, 0 < h → h / 2 ≤ R →
      (∀ ν : TauCeti.WassersteinSpace 2 (IntervalCarrier R),
        ((ν : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) ≪
          (IntervalMMS R).reference →
        TauCeti.boltzmannEntropy (IntervalMMS R).reference
          ((ν : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R)) ≠ ⊤ →
        TauCeti.wassersteinEDist 2
            ((ν : ProbabilityMeasure (IntervalCarrier R)) : Measure (IntervalCarrier R))
            (IntervalMMS R).reference ^ (2 : ℝ) ≤
          ENNReal.ofReal ((4 / Real.pi) * R ^ 2 *
            (TauCeti.boltzmannEntropy (IntervalMMS R).reference
              ((ν : ProbabilityMeasure (IntervalCarrier R)) :
                Measure (IntervalCarrier R))).toReal)) ∧
      RoughCurv (IntervalMMS R) h (Real.pi * h ^ 2 / (16 * R ^ 4)) ∧
      (∀ {N : ℝ}, 2 ≤ N →
        RoughCDs (IntervalMMS R) h (3 * h ^ 6 / (16384 * Real.pi * R ^ 8)) N)) ∧
    (∀ {h R_loc R_big N : ℝ} (hh : 0 < h) (hR_loc : h / 2 ≤ R_loc)
        (hR_big : 2 * R_loc < Real.pi * R_big) (hN : 2 ≤ N),
      have hR_loc_pos : 0 < R_loc := by linarith
      have hR_big_pos : 0 < R_big := pos_of_mul_pos_right (by linarith) Real.pi_pos.le
      RoughCurv (CircleBallMMS R_big R_loc hR_big_pos hR_loc_pos) h
        (Real.pi * h ^ 2 / (16 * R_loc ^ 4)) ∧
      RoughCDs (CircleBallMMS R_big R_loc hR_big_pos hR_loc_pos) h
        (3 * h ^ 6 / (16384 * Real.pi * R_loc ^ 8)) N ∧
      Metric.diam (Set.univ : Set (RoundSphere 1 0 R_big)) = Real.pi * R_big) ∧
    (∀ {n m : ℕ} (hm : 1 ≤ m) (hn : 4 * m ≤ n) {h : ℝ} (hh : 2 < h),
      let k := 2 * m + 1
      let R : ℝ := (k : ℝ) / 2
      let h₁ : ℝ := min (h - 2) (2 * R)
      let K_cyc : ℝ := Real.pi * h₁ ^ 2 / (16 * R ^ 4)
      let m_slab : Measure (CycleSlabVertex n m hm hn) :=
        ∑ y : CycleSlabVertex n m hm hn, (ENNReal.ofReal (k : ℝ))⁻¹ • Measure.dirac y
      have : IsFiniteMeasure m_slab := ⟨by
        rw [VoronoiDiscretization.measure_finset_sum_apply]
        exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.mul_lt_top
          (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (Nat.cast_pos.mpr (by omega)))) (by simp)⟩
      0 < K_cyc ∧
        RoughCurv (TauCeti.MetricMeasureSpace.ofFinite m_slab) h K_cyc ∧
        n / 2 ≤ (CycleGraph n).diam) ∧
    (∀ {L m : ℕ} (hm : 1 ≤ m) (hL : 2 * m ≤ L) {h : ℝ} (hh : 4 < h),
      let k := 2 * m + 1
      let R : ℝ := (k : ℝ) / 2
      let h₁ : ℝ := min (h - 4) (2 * R)
      let K_prism : ℝ := Real.pi * h₁ ^ 2 / (16 * R ^ 4)
      let m_slab : Measure (PrismSlabVertex L m hm hL) :=
        ∑ y : PrismSlabVertex L m hm hL, (ENNReal.ofReal ((4 * k : ℕ) : ℝ))⁻¹ • Measure.dirac y
      have : IsFiniteMeasure m_slab := ⟨by
        rw [VoronoiDiscretization.measure_finset_sum_apply]
        exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.mul_lt_top
          (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr (Nat.cast_pos.mpr (by omega)))) (by simp)⟩
      0 < K_prism ∧
        RoughCurv (TauCeti.MetricMeasureSpace.ofFinite m_slab) h K_prism ∧
        RoughLambdaCurv (TauCeti.MetricMeasureSpace.ofFinite m_slab) (Real.sqrt 2) h K_prism ∧
        (prismPolytope3 L (by omega)).combDiam = L + 2) ∧
    (∀ {V : Type} [Fintype V] [DecidableEq V] [MetricSpace V] [CompleteSpace V]
        [SecondCountableTopology V] [MeasurableSpace V] [MeasurableSingletonClass V] [BorelSpace V]
        (G : SimpleGraph V), (∀ u v : V, dist u v = (G.dist u v : ℝ)) →
      ∀ (hcard : 2 ≤ Fintype.card V) {Λ h K : ℝ}, 1 ≤ Λ → 0 ≤ h → Λ * h < 1 →
      let m_unif : Measure V := ∑ v : V, (ENNReal.ofReal (Fintype.card V : ℝ))⁻¹ • Measure.dirac v
      have : IsFiniteMeasure m_unif := ⟨by
        rw [VoronoiDiscretization.measure_finset_sum_apply]
        exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.mul_lt_top
          (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr
            (Nat.cast_pos.mpr (by omega)))) (by simp)⟩
      RoughLambdaCurv (TauCeti.MetricMeasureSpace.ofFinite m_unif) Λ h K → K ≤ 0) :=
  ⟨fun hh hR ↦ ⟨fun ν hac hE_nt ↦ intervalMMS_quantile_talagrand (by linarith) ν hac hE_nt,
      intervalMMS_roughCurv_pos hh hR, fun hN ↦ intervalMMS_strong_roughCD_pos hh hR hN⟩,
    fun hh hR_loc hR_big hN ↦ circleBall_local_pos_curv hh hR_loc hR_big hN,
    fun {_ _} hm hn {_} hh ↦ cycleGraph_local_pos_curv hm hn hh,
    fun {_ _} hm hL {_} hh ↦ prismPolytope3_local_pos_curv hm hL hh,
    fun {_} _ _ _ _ _ _ _ _ G hdist hcard {_ _ _} hΛ hh hΛh hcurv ↦
      graph_uniform_phase_transition_nonpos G hdist hcard hΛ hh hΛh hcurv⟩

end GraphPhaseTransitionAndRemark5

end RoughRicciPolytopes

end





