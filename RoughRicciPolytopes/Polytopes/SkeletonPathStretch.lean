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
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.Nonbranching
public import TauCeti.Topology.MetricSpace.CBBZero
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.Ray
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Corner
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Variation
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.IndexForm.Basic
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Surface
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Surface
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Translate

/-!
# Skeleton Path Metric, Boundary Stretch Factor, and Essential Non-Branching (`W1`)

This module completes the Wave `W1` intrinsic boundary and $1$-skeleton path-stretch interface
matching Section 2.1 (`lem:comb-vs-met-diam`, `thm:boundary-alexandrov-cd`) of
`AlexandrovSpectralPolytopes-2026.tex`:

1. **Boundary-to-Skeleton Stretch Factor & Combinatorial-vs-Path Diameter (`§2.1`)**:
   Re-exports and bundles `boundaryStretchFactor` ($\varsigma_{\partial P}(P) \ge 1$) and
   `lem_comb_vs_euclideanPath_diam`
   ($\ell_{\min} \cdot \Delta(P) \le \operatorname{diam}(V, d_G^{\mathrm{path}})$) from
   `RoughRicciPolytopes.Polytopes.IntrinsicBoundary` at dimension $d \ge 3$.

2. **Alexandrov Nonnegative Curvature (`CBB(0)`), Geodesic Non-Branching, and Essential
   Non-Branching (`thm_boundary_essentiallyNonbranching`)**:
   * Proves Toponogov's comparison theorem (`smoothBoundary_isCBBZeroSpace`:
     `TauCeti.IsCBBZeroSpace (SmoothBoundary P hd β hβ)`) on the smooth positively-curved
     approximating hypersurfaces $M_\beta$ via Kato ambient parallel transport along minimizing
     radial geodesics, second variation of energy (`indexForm`), and the Gauss equation
     ($\operatorname{Sec}_{M_\beta} \ge 0$).
   * Passes $\beta_k \to \infty$ to `BoundaryPoint P` via hinge-comparison inner-product bounds
     and uniform intrinsic metric convergence
     (`exists_tendsto_zero_abs_smoothDist_sub_boundaryDist_le`),
     establishing Buyalo's theorem `thm_boundary_isCBBZeroSpace`
     (`TauCeti.IsCBBZeroSpace (BoundaryPoint P)`).
   * Deduces global geodesic non-branching `thm_boundary_isNonbranchingGeodesics`
     (`(TauCeti.geodesicPaths (BoundaryPoint P)).IsNonbranchingGeodesics`) and unconditional
     essential non-branching `thm_boundary_essentiallyNonbranching`
     (`(BoundaryPolytopeMMS P).EssentiallyNonbranching`) for every `P : ConvexPolytope d` (`3 ≤ d`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Metric Topology Module Bundle CovariantDerivative
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Function Manifold ContDiff

namespace RoughRicciPolytopes

/-! ### 1. Skeleton Path Metric & Boundary Stretch Confirmations (`§2.1`) -/

section SkeletonStretchReexports

/-- V3 `S10` alias $\varsigma_{\partial P}(P)$ for `boundaryStretchFactor P`. -/
abbrev boundaryToSkeletonStretchFactor {d : ℕ} (P : ConvexPolytope d) : ℝ :=
  boundaryStretchFactor P

/-- Bundled V3 `§2.1` specification of `boundaryStretchFactor P` ($\varsigma_{\partial P}(P)$) for
`P : ConvexPolytope d` (`3 ≤ d`). -/
theorem thm_boundaryStretchFactor_spec {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) :
    1 ≤ boundaryStretchFactor P ∧
      (∀ u v : P.Vertex,
        euclideanSkeletonPathDist P u v ≤
          boundaryStretchFactor P *
            dist (vertexBoundaryPoint P (by omega) u) (vertexBoundaryPoint P (by omega) v)) ∧
      Metric.diam (Set.univ : Set (EuclideanSkeletonVertex P)) ≤
        boundaryStretchFactor P * vertexBoundaryDiam P (by omega) :=
  ⟨one_le_boundaryStretchFactor P (by omega),
    euclideanSkeletonPathDist_le_stretch_mul_boundaryDist P (by omega),
    diam_euclideanSkeletonPath_le_stretch_mul_vertexBoundaryDiam P (by omega)⟩

/-- V3 `§2.1` (`lem:comb-vs-met-diam`) specialization of `lem_comb_vs_euclideanPath_diam` to
`3 ≤ d`: $\ell_{\min} \cdot \Delta(P) \le \operatorname{diam}(V, d_G^{\mathrm{path}})$. -/
theorem lem_comb_vs_euclideanPath_diam_of_three_le {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) :
    minEdgeLength P * (P.combDiam : ℝ) ≤
      Metric.diam (Set.univ : Set (EuclideanSkeletonVertex P)) :=
  lem_comb_vs_euclideanPath_diam P (by omega)

end SkeletonStretchReexports

/-! ### 2. Pure Algebraic T0 Helpers for Hinge Comparison -/

-- tier: T0
private theorem cbb_step_numerator_le (r A B dab dar : ℝ)
    (hle : (1 - r) * B ^ 2 + r * dab ^ 2 - r * (1 - r) * A ^ 2 ≤ dar ^ 2) :
    (r * A) ^ 2 + B ^ 2 - dar ^ 2 ≤ r * (A ^ 2 + B ^ 2 - dab ^ 2) := by
  have hid : (r * A) ^ 2 + B ^ 2 - r * (A ^ 2 + B ^ 2 - dab ^ 2) =
      (1 - r) * B ^ 2 + r * dab ^ 2 - r * (1 - r) * A ^ 2 := by
    ring
  linarith

-- tier: T0
private theorem cbb_limit_midpoint_ineq (L rz dxz dyz : ℝ) (hL : 0 < L) (hrz : 0 < rz)
    (h : 0 ≤ (L ^ 2 / 4 + rz ^ 2 - dxz ^ 2) / (L * rz) +
      (L ^ 2 / 4 + rz ^ 2 - dyz ^ 2) / (L * rz)) :
    (dxz ^ 2 + dyz ^ 2) / 2 - L ^ 2 / 4 ≤ rz ^ 2 := by
  have hpos : 0 < L * rz := mul_pos hL hrz
  have hsum : (L ^ 2 / 4 + rz ^ 2 - dxz ^ 2) / (L * rz) +
      (L ^ 2 / 4 + rz ^ 2 - dyz ^ 2) / (L * rz) =
      (L ^ 2 / 2 + 2 * rz ^ 2 - (dxz ^ 2 + dyz ^ 2)) / (L * rz) := by
    field_simp [hpos.ne']
    ring
  rw [hsum, div_nonneg_iff] at h
  rcases h with ⟨hnum, _⟩ | ⟨_, hden⟩
  · linarith
  · linarith

/-! ### 3. Energy Variation & Upper-Support Convexity Helpers on Compact Manifolds -/

section SmoothEnergyAndUpperSupport

private theorem sps_alongCurve_eq_of_curve_eq {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EucN n) M] [IsManifold (𝓡 n) ∞ M]
    {γ₁ γ₂ : ℝ → M} (h : γ₁ = γ₂)
    (cov : CovariantDerivative (𝓡 n) (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x))
    (V₁ : ∀ r, TangentSpace (𝓡 n) (γ₁ r)) (V₂ : ∀ r, TangentSpace (𝓡 n) (γ₂ r))
    (hV : ∀ r, HEq (V₁ r) (V₂ r)) (t : ℝ) :
    HEq (alongCurve cov γ₁ V₁ t) (alongCurve cov γ₂ V₂ t) := by
  subst h
  have hV_eq : V₁ = V₂ := funext fun r ↦ eq_of_heq (hV r)
  subst hV_eq
  exact HEq.rfl

private theorem sps_inner_alongCurve_curve_eq {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EucN n) M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    {γ₁ γ₂ : ℝ → M} (h : γ₁ = γ₂) {t : ℝ}
    {X₁ : TangentSpace (𝓡 n) (γ₁ t)} {X₂ : TangentSpace (𝓡 n) (γ₂ t)} (hX : HEq X₁ X₂) :
    ⟪X₁, TauCeti.Manifold.curveVelocity (𝓡 n) γ₁ t⟫ =
      ⟪X₂, TauCeti.Manifold.curveVelocity (𝓡 n) γ₂ t⟫ := by
  subst h
  cases hX
  rfl

private theorem sps_dist_sq_le_two_mul_sub_mul_energy {n : ℕ} {M : Type*}
    [MetricSpace M] [ChartedSpace (EucN n) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) M]
    {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ c) {a b : ℝ} (hab : a ≤ b) :
    dist (c a) (c b) ^ 2 ≤ 2 * (b - a) * TauCeti.Manifold.energy (𝓡 n) c a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  let _ : IsManifold (𝓡 n) 1 M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  have hc1 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 c (Icc a b) := hc.contMDiffOn.of_le (by simp)
  have hed : edist (c a) (c b) ≤ Manifold.pathELength (𝓡 n) c a b :=
    TauCeti.IsRiemannianManifold.edist_le_pathELength (I := 𝓡 n) hc1 hlt.le
  let spd : ℝ → ℝ := fun t ↦ ‖TauCeti.Manifold.curveVelocity (𝓡 n) c t‖
  have hspd_cont : Continuous spd :=
    continuousOn_univ.mp
      ((hc.contMDiffOn.of_le (by simp)).continuousOn_norm_curveVelocity isOpen_univ)
  have hlen_eq : Manifold.pathELength (𝓡 n) c a b =
      ENNReal.ofReal (∫ t in a..b, spd t) := by
    have hint : IntegrableOn spd (Ioo a b) volume :=
      hspd_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    calc Manifold.pathELength (𝓡 n) c a b
        = ∫⁻ t in Ioo a b, ‖mfderiv 𝓘(ℝ) (𝓡 n) c t (1 : ℝ)‖ₑ :=
          Manifold.pathELength_eq_lintegral_mfderiv_Ioo (I := 𝓡 n)
      _ = ∫⁻ t in Ioo a b, ENNReal.ofReal (spd t) :=
          setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
            simp [spd, TauCeti.Manifold.curveVelocity_apply, ofReal_norm]
      _ = ENNReal.ofReal (∫ t in a..b, spd t) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ norm_nonneg _),
            intervalIntegral.integral_of_le hlt.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [hlen_eq] at hed
  have hint_nonneg : 0 ≤ ∫ t in a..b, spd t :=
    intervalIntegral.integral_nonneg hlt.le fun _ _ ↦ norm_nonneg _
  have hdist_le : dist (c a) (c b) ≤ ∫ t in a..b, spd t := by
    rw [dist_edist]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq
      (ENNReal.toReal_ofReal hint_nonneg)
  have hba_pos : 0 < b - a := sub_pos.mpr hlt
  set L := ∫ t in a..b, spd t
  set μ_avg := L / (b - a)
  have hint_sq : IntervalIntegrable (fun t ↦ spd t ^ 2) volume a b :=
    (hspd_cont.pow 2).intervalIntegrable a b
  have hint_1 : IntervalIntegrable spd volume a b := hspd_cont.intervalIntegrable a b
  have hcs : 0 ≤ ∫ t in a..b, (spd t - μ_avg) ^ 2 :=
    intervalIntegral.integral_nonneg hlt.le fun _ _ ↦ sq_nonneg _
  have hexp_int : ∫ t in a..b, (spd t - μ_avg) ^ 2 =
      (∫ t in a..b, spd t ^ 2) - L ^ 2 / (b - a) := by
    have hfn : (fun t ↦ (spd t - μ_avg) ^ 2) =
        fun t ↦ (spd t ^ 2 - 2 * μ_avg * spd t) + μ_avg ^ 2 :=
      funext fun t ↦ by ring
    rw [hfn, intervalIntegral.integral_add (hint_sq.sub (hint_1.const_mul _))
        intervalIntegrable_const,
      intervalIntegral.integral_sub hint_sq (hint_1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [μ_avg]
    field_simp [hba_pos.ne']
    ring
  rw [hexp_int] at hcs
  have hL_sq : L ^ 2 ≤ 2 * (b - a) * TauCeti.Manifold.energy (𝓡 n) c a b := by
    rw [TauCeti.Manifold.energy_def]
    have hdiv : L ^ 2 / (b - a) ≤ ∫ t in a..b, spd t ^ 2 := sub_nonneg.mp hcs
    have hmul := (div_le_iff₀ hba_pos).mp hdiv
    dsimp only [spd] at hmul
    linarith
  exact (pow_le_pow_left₀ dist_nonneg hdist_le 2).trans hL_sq

private theorem sps_hasDerivAt2_energy_exponentialVariation {n : ℕ} {M : Type*}
    [MetricSpace M] [ChartedSpace (EucN n) M] [CompactSpace M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) M]
    {γ : ℝ → M}
    {W : ∀ t, TangentSpace (𝓡 n) (γ t)}
    (hW : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun t ↦ TotalSpace.mk' (EucN n) (γ t) (W t)))
    (a b : ℝ) :
    let F := TauCeti.Manifold.exponentialVariation (𝓡 n) γ W
    Differentiable ℝ (fun s ↦ TauCeti.Manifold.energy (𝓡 n) (F s) a b) ∧
    HasDerivAt (deriv fun s ↦ TauCeti.Manifold.energy (𝓡 n) (F s) a b)
      (TauCeti.Manifold.indexForm (𝓡 n) γ W W a b) 0 := by
  dsimp only
  let _ : IsManifold (𝓡 n) 1 M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  let _ : IsManifold (𝓡 n) 2 M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡 n) 2 (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)
  have hexp_univ : ∀ p : M, TauCeti.Manifold.expDomain (𝓡 n) M p = univ :=
    fun p ↦ TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := 𝓡 n) p
  have hgeod_univ : ∀ (p : M) (v : TangentSpace (𝓡 n) p),
      TauCeti.Manifold.geodesicInterval (𝓡 n) M p v = univ := fun p v ↦ by
    rw [TauCeti.Manifold.geodesicInterval_eq_preimage_expDomain, hexp_univ p, preimage_univ]
  obtain ⟨F, hF_def⟩ : ∃ F : ℝ → ℝ → M,
      F = TauCeti.Manifold.exponentialVariation (𝓡 n) γ W := ⟨_, rfl⟩
  have hF0 : F 0 = γ := by rw [hF_def]; exact TauCeti.Manifold.exponentialVariation_zero γ W
  have hF_cmd : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ (fun z : ℝ × ℝ ↦ F z.1 z.2) := fun z ↦ by
    rw [hF_def]
    exact TauCeti.Manifold.contMDiffAt_exponentialVariation γ W (hW z.2)
      (by rw [hexp_univ]; exact mem_univ _)
  have hV0_heq : ∀ r, HEq (TauCeti.Manifold.variationField (𝓡 n) F r) (W r) := fun r ↦ by
    rw [hF_def, TauCeti.Manifold.variationField_exponentialVariation]
    exact HEq.rfl
  obtain ⟨G, hG_def⟩ : ∃ G : ℝ × ℝ → ℝ, G = fun z ↦
      ⟪mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 n) (fun w : ℝ × ℝ ↦ F w.1 w.2) z ((0 : ℝ), (1 : ℝ)),
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 n) (fun w : ℝ × ℝ ↦ F w.1 w.2) z ((0 : ℝ), (1 : ℝ))⟫ / 2 :=
    ⟨_, rfl⟩
  have hG_cd : ContDiff ℝ ∞ G := by
    rw [hG_def]
    exact contDiffOn_univ.mp
      ((hF_cmd.contMDiffOn.contDiffOn_inner_mfderiv (by simp) isOpen_univ _ _).div_const 2)
  let G₁ : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ G z ((1 : ℝ), (0 : ℝ))
  have hG₁_cd : ContDiff ℝ ∞ G₁ :=
    (hG_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  let G₂ : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ G₁ z ((1 : ℝ), (0 : ℝ))
  have henergy_eq : ∀ s : ℝ,
      TauCeti.Manifold.energy (𝓡 n) (F s) a b = ∫ t in a..b, G (s, t) := fun s ↦ by
    rw [TauCeti.Manifold.energy_def, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [hG_def]
    dsimp only
    rw [← real_inner_self_eq_norm_sq,
      TauCeti.Manifold.curveVelocity_eq_mfderiv_snd ((hF_cmd (s, t)).mdifferentiableAt (by simp))]
  have hd0_all : ∀ s : ℝ,
      HasDerivAt (fun q ↦ TauCeti.Manifold.energy (𝓡 n) (F q) a b)
        (∫ t in a..b, G₁ (s, t)) s := fun s ↦ by
    rw [funext henergy_eq]
    exact (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ
      (hG_cd.contDiffOn.of_le (by simp)) (subset_univ ({s} ×ˢ uIcc a b))).2
  have henergy_diff : Differentiable ℝ (fun s ↦ TauCeti.Manifold.energy (𝓡 n) (F s) a b) :=
    fun s ↦ (hd0_all s).differentiableAt
  have hderiv_energy_eq : (deriv fun s ↦ TauCeti.Manifold.energy (𝓡 n) (F s) a b) =
      fun s ↦ ∫ t in a..b, G₁ (s, t) :=
    funext fun s ↦ (hd0_all s).deriv
  have hd2_raw := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ
    (hG₁_cd.contDiffOn.of_le (by simp)) (subset_univ ({(0 : ℝ)} ×ˢ uIcc a b))).2
  rw [← hderiv_energy_eq] at hd2_raw
  rw [← hF_def]
  refine ⟨henergy_diff, hd2_raw.congr_deriv ?_⟩
  rw [TauCeti.Manifold.indexForm_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  set cov := leviCivitaConnection (𝓡 n) M
  have hm := isMetricCompatible_leviCivitaConnection (I := 𝓡 n) (M := M)
  let c_t : ℝ → M := fun s ↦ F s t
  let U_t : ∀ s, TangentSpace (𝓡 n) (c_t s) :=
    fun s ↦ TauCeti.Manifold.curveVelocity (𝓡 n) (F s) t
  let V_surf : ∀ s r, TangentSpace (𝓡 n) (F s r) :=
    fun s r ↦ TauCeti.Manifold.curveVelocity (𝓡 n) (fun q ↦ F q r) s
  have hV_surf_cmd : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z : ℝ × ℝ ↦ TotalSpace.mk' (EucN n) (F z.1 z.2) (V_surf z.1 z.2)) :=
    fun z ↦ (hF_cmd z).contMDiffAt_curveVelocity_fst (f := F) (by simp)
  have hU_surf_cmd : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 n).tangent ∞
      (fun z : ℝ × ℝ ↦
        TotalSpace.mk' (EucN n) (F z.1 z.2)
          (TauCeti.Manifold.curveVelocity (𝓡 n) (F z.1) z.2)) :=
    fun z ↦ (hF_cmd z).contMDiffAt_curveVelocity_snd (f := F) (by simp)
  have hU_t_cmd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun s ↦ TotalSpace.mk' (EucN n) (c_t s) (U_t s)) :=
    hU_surf_cmd.comp (contDiff_prodMk_left t).contMDiff
  have hc_t_md (s : ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 n) c_t s :=
    ((hF_cmd.comp (contDiff_prodMk_left t).contMDiff) s).mdifferentiableAt (by simp)
  have hG₁_pt : ∀ s : ℝ, G₁ (s, t) = ⟪alongCurve cov c_t U_t s, U_t s⟫ := fun s ↦ by
    have hd_left : HasDerivAt (fun q ↦ G (q, t)) (G₁ (s, t)) s :=
      show HasDerivAt (G ∘ fun q ↦ (q, t)) ((fderiv ℝ G (s, t)) ((1 : ℝ), (0 : ℝ))) s from
        ((hG_cd.differentiable (by simp) (s, t)).hasFDerivAt).comp_hasDerivAt s
          ((hasDerivAt_id' s).prodMk (hasDerivAt_const s t))
    have hcoord := TauCeti.Manifold.differentiableAt_sectionCoord c_t U_t
      ((hU_t_cmd s).mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt (EucN n) (TangentSpace (𝓡 n)) (c_t s))
    have hd_inner := hm.hasDerivWithinAt_inner_alongCurveWithin
      (s := univ) (hc_t_md s).mdifferentiableWithinAt hcoord.differentiableWithinAt
      hcoord.differentiableWithinAt
    rw [hasDerivWithinAt_univ, alongCurveWithin_univ] at hd_inner
    have hd_half : HasDerivAt (fun q ↦ ⟪U_t q, U_t q⟫ / 2)
        ⟪alongCurve cov c_t U_t s, U_t s⟫ s := by
      refine (hd_inner.div_const 2).congr_deriv ?_
      rw [real_inner_comm (U_t s)]
      ring
    have hfun_eq : (fun q ↦ G (q, t)) = fun q ↦ ⟪U_t q, U_t q⟫ / 2 := funext fun q ↦ by
      rw [hG_def]
      dsimp only [U_t]
      rw [TauCeti.Manifold.curveVelocity_eq_mfderiv_snd ((hF_cmd (q, t)).mdifferentiableAt
        (by simp))]
    rw [hfun_eq] at hd_left
    exact hd_left.unique hd_half
  have hd_G₂_left : HasDerivAt (fun s ↦ G₁ (s, t)) (G₂ ((0 : ℝ), t)) (0 : ℝ) :=
    show HasDerivAt (G₁ ∘ fun s ↦ (s, t))
        ((fderiv ℝ G₁ ((0 : ℝ), t)) ((1 : ℝ), (0 : ℝ))) (0 : ℝ) from
      ((hG₁_cd.differentiable (by simp) ((0 : ℝ), t)).hasFDerivAt).comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t))
  have hDU_cmd : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun s ↦ TotalSpace.mk' (EucN n) (c_t s) (alongCurve cov c_t U_t s)) univ :=
    (TauCeti.Manifold.contMDiff_alongCurve_leviCivitaConnection (I := 𝓡 n) (M := M)
      (n := ∞) (m := ∞) (k := ∞) (by simp) (by simp) hU_t_cmd).contMDiffOn
  have hcoord_DU := TauCeti.Manifold.differentiableAt_sectionCoord c_t (alongCurve cov c_t U_t)
    ((hDU_cmd.contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt (EucN n) (TangentSpace (𝓡 n)) (c_t 0))
  have hcoord_U0 := TauCeti.Manifold.differentiableAt_sectionCoord c_t U_t
    ((hU_t_cmd 0).mdifferentiableAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt (EucN n) (TangentSpace (𝓡 n)) (c_t 0))
  have hd_G₂_right := hm.hasDerivWithinAt_inner_alongCurveWithin (s := univ)
    (hc_t_md 0).mdifferentiableWithinAt hcoord_DU.differentiableWithinAt
    hcoord_U0.differentiableWithinAt
  rw [hasDerivWithinAt_univ, alongCurveWithin_univ, alongCurveWithin_univ] at hd_G₂_right
  rw [funext hG₁_pt] at hd_G₂_left
  have hG₂_eq : G₂ (0, t) =
      ⟪alongCurve cov c_t (alongCurve cov c_t U_t) 0, U_t 0⟫ +
        ⟪alongCurve cov c_t U_t 0, alongCurve cov c_t U_t 0⟫ :=
    hd_G₂_left.unique hd_G₂_right
  have htf : cov.IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).mpr (torsion_leviCivitaConnection_eq_zero (𝓡 n))
  let _ : IsManifold (𝓡 n) (minSmoothness ℝ 2) M :=
    IsManifold.of_le (n := ∞) (by simp)
  have hcomm_s : ∀ s : ℝ,
      alongCurve cov c_t U_t s = alongCurve cov (F s) (V_surf s) t := fun s ↦
    (alongCurve_curveVelocity_comm cov htf
      ((hF_cmd (s, t)).of_le (by rw [minSmoothness_of_isRCLikeNormedField]; simp))).symm
  have hV_surf0_heq : ∀ r, HEq (V_surf 0 r) (W r) := fun r ↦ by
    dsimp only [V_surf]
    rw [← TauCeti.Manifold.variationField_apply]
    exact hV0_heq r
  have hDU_0_heq : HEq (alongCurve cov c_t U_t 0) (alongCurve cov γ W t) := by
    rw [hcomm_s 0]
    exact sps_alongCurve_eq_of_curve_eq hF0 cov (V_surf 0) W hV_surf0_heq t
  have hDDU_0_heq : HEq (alongCurve cov c_t (alongCurve cov c_t U_t) 0)
      (cov.curvatureTensor (γ t) (W t) (TauCeti.Manifold.curveVelocity (𝓡 n) γ t) (W t)) := by
    have hcongr : alongCurve cov c_t (alongCurve cov c_t U_t) 0 =
        alongCurve cov c_t (fun s ↦ alongCurve cov (F s) (V_surf s) t) 0 :=
      alongCurve_congr cov c_t _ (Eventually.of_forall hcomm_s)
    rw [hcongr]
    have hsurf_comm := alongCurve_alongCurve_sub_alongCurve_alongCurve cov (f := F) (W := V_surf)
      (u := 0) (v := t) ((hV_surf_cmd (0, t)).of_le (by simp))
    have htrans_geod : ∀ r : ℝ,
        alongCurve cov (fun q ↦ F q r) (fun q ↦ V_surf q r) 0 = 0 := fun r ↦ by
      dsimp only [V_surf, cov]
      rw [hF_def]
      have hg_r := TauCeti.Manifold.isGeodesicCurveOnFrom_exponentialVariation (I := 𝓡 n) γ W r
      rw [hgeod_univ] at hg_r
      have hacc := hg_r.isGeodesicCurveOn.accelerationWithin_eq_zero 0 (mem_univ 0)
      rwa [accelerationWithin_univ, acceleration_def] at hacc
    have hzero_term : alongCurve cov (F 0)
        (fun r ↦ alongCurve cov (fun q ↦ F q r) (fun q ↦ V_surf q r) 0) t = 0 := by
      rw [funext htrans_geod, ← alongCurveWithin_univ, alongCurveWithin_zero]
    rw [hzero_term, sub_zero] at hsurf_comm
    have hcurv_eq : HEq
        (cov.curvatureTensor (F 0 t) (TauCeti.Manifold.curveVelocity (𝓡 n) c_t 0)
          (TauCeti.Manifold.curveVelocity (𝓡 n) (F 0) t) (V_surf 0 t))
        (cov.curvatureTensor (γ t) (W t)
          (TauCeti.Manifold.curveVelocity (𝓡 n) γ t) (W t)) := by
      have hc_heq : HEq (TauCeti.Manifold.curveVelocity (𝓡 n) c_t 0) (W t) := hV_surf0_heq t
      have hv_heq := hV_surf0_heq t
      dsimp only [c_t] at hc_heq ⊢
      clear * - hF0 hc_heq hv_heq
      revert hc_heq hv_heq
      generalize F 0 = γ₀ at *
      subst hF0
      intro hc_heq hv_heq
      rw [eq_of_heq hc_heq, eq_of_heq hv_heq]
    exact (heq_of_eq hsurf_comm).trans hcurv_eq
  have hinner1 : ⟪alongCurve cov c_t (alongCurve cov c_t U_t) 0, U_t 0⟫ =
      -⟪cov.curvatureTensor (γ t) (W t) (TauCeti.Manifold.curveVelocity (𝓡 n) γ t)
          (TauCeti.Manifold.curveVelocity (𝓡 n) γ t), W t⟫ := by
    have h1 : ⟪alongCurve cov c_t (alongCurve cov c_t U_t) 0, U_t 0⟫ =
        ⟪cov.curvatureTensor (γ t) (W t) (TauCeti.Manifold.curveVelocity (𝓡 n) γ t) (W t),
          TauCeti.Manifold.curveVelocity (𝓡 n) γ t⟫ :=
      sps_inner_alongCurve_curve_eq hF0 hDDU_0_heq
    rw [h1, hm.inner_curvatureTensor_eq_neg, real_inner_comm]
  have hinner2 : ⟪alongCurve cov c_t U_t 0, alongCurve cov c_t U_t 0⟫ =
      ⟪alongCurve cov γ W t, alongCurve cov γ W t⟫ := by
    clear * - hF0 hDU_0_heq
    generalize hX : alongCurve cov c_t U_t 0 = X at *
    have hp : c_t 0 = γ t := congrFun hF0 t
    clear * - hp hDU_0_heq
    revert X
    rw [hp]
    intro X hX
    cases hX
    rfl
  change G₂ ((0 : ℝ), t) = _
  rw [hG₂_eq, hinner1, hinner2, TauCeti.Manifold.indexFormIntegrand_def]
  ring

private theorem sps_convexOn_sub_of_local_upper_support {a b C : ℝ} {h : ℝ → ℝ}
    (hcont : ContinuousOn h (Icc a b))
    (hsupp : ∀ t ∈ Ioo a b, ∃ q : ℝ → ℝ,
      q t = h t ∧ (∀ᶠ s in 𝓝 t, h s ≤ q s) ∧
        (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s) ∧
        ∃ D2 : ℝ, HasDerivAt (deriv q) D2 t ∧ D2 ≤ C) :
    ConvexOn ℝ (Icc a b) (fun t ↦ C * t ^ 2 / 2 - h t) := by
  have hkey : ∀ {x y : ℝ}, x ∈ Icc a b → y ∈ Icc a b → x < y → ∀ {u v : ℝ},
      0 ≤ u → 0 ≤ v → u + v = 1 →
      C * (u * x + v * y) ^ 2 / 2 - h (u * x + v * y) ≤
        u * (C * x ^ 2 / 2 - h x) + v * (C * y ^ 2 / 2 - h y) := by
    intro x y hx hy hlt u v hu hv huv
    suffices ∀ ε : ℝ, 0 < ε →
        (C * (u * x + v * y) ^ 2 / 2 - h (u * x + v * y)) + ε * (u * x + v * y) ^ 2 ≤
          u * ((C * x ^ 2 / 2 - h x) + ε * x ^ 2) +
            v * ((C * y ^ 2 / 2 - h y) + ε * y ^ 2) by
      have hε0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hlim_l : Tendsto (fun ε : ℝ ↦
          (C * (u * x + v * y) ^ 2 / 2 - h (u * x + v * y)) + ε * (u * x + v * y) ^ 2)
          (𝓝[>] 0) (𝓝 (C * (u * x + v * y) ^ 2 / 2 - h (u * x + v * y))) := by
        simpa using tendsto_const_nhds.add (hε0.mul_const ((u * x + v * y) ^ 2))
      have hlim_r : Tendsto (fun ε : ℝ ↦
          u * ((C * x ^ 2 / 2 - h x) + ε * x ^ 2) +
            v * ((C * y ^ 2 / 2 - h y) + ε * y ^ 2))
          (𝓝[>] 0)
          (𝓝 (u * (C * x ^ 2 / 2 - h x) + v * (C * y ^ 2 / 2 - h y))) := by
        have h1 : Tendsto (fun ε : ℝ ↦ u * ((C * x ^ 2 / 2 - h x) + ε * x ^ 2))
            (𝓝[>] 0) (𝓝 (u * (C * x ^ 2 / 2 - h x))) := by
          simpa using (tendsto_const_nhds.add (hε0.mul_const (x ^ 2))).const_mul u
        have h2 : Tendsto (fun ε : ℝ ↦ v * ((C * y ^ 2 / 2 - h y) + ε * y ^ 2))
            (𝓝[>] 0) (𝓝 (v * (C * y ^ 2 / 2 - h y))) := by
          simpa using (tendsto_const_nhds.add (hε0.mul_const (y ^ 2))).const_mul v
        exact h1.add h2
      exact le_of_tendsto_of_tendsto hlim_l hlim_r (eventually_nhdsWithin_of_forall this)
    intro ε hε
    let g : ℝ → ℝ := fun t ↦ (C * t ^ 2 / 2 - h t) + ε * t ^ 2
    let ell : ℝ → ℝ := fun t ↦ g x + ((g y - g x) / (y - x)) * (t - x)
    let diff : ℝ → ℝ := fun t ↦ g t - ell t
    have hdiff_cont : ContinuousOn diff (Icc x y) := by
      have hg_cont : ContinuousOn g (Icc x y) :=
        (((continuousOn_const.mul (continuousOn_id.pow 2)).div_const 2).sub
          (hcont.mono (Icc_subset_Icc hx.1 hy.2))).add
          (continuousOn_const.mul (continuousOn_id.pow 2))
      exact hg_cont.sub (continuousOn_const.add
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)))
    obtain ⟨t_m, ht_m_mem, ht_m_max⟩ :=
      isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlt.le) hdiff_cont
    have hdiff_x : diff x = 0 := by simp [diff, ell]
    have hdiff_y : diff y = 0 := by
      dsimp only [diff, ell]
      field_simp [(sub_pos.mpr hlt).ne']
      ring
    have hmax_le_zero : diff t_m ≤ 0 := by
      by_cases htx : t_m = x
      · rw [htx, hdiff_x]
      by_cases hty : t_m = y
      · rw [hty, hdiff_y]
      exfalso
      have ht_int : t_m ∈ Ioo a b :=
        ⟨hx.1.trans_lt (lt_of_le_of_ne ht_m_mem.1 (Ne.symm htx)),
          (lt_of_le_of_ne ht_m_mem.2 hty).trans_le hy.2⟩
      have ht_xy : Icc x y ∈ 𝓝 t_m :=
        Icc_mem_nhds (lt_of_le_of_ne ht_m_mem.1 (Ne.symm htx)) (lt_of_le_of_ne ht_m_mem.2 hty)
      obtain ⟨q, hqt, hle_q, hev_q1, D2, hd_q2, hq''_le⟩ := hsupp t_m ht_int
      let φ_loc : ℝ → ℝ := fun s ↦ (C * s ^ 2 / 2 - q s) + ε * s ^ 2 - ell s
      have hφ_max : IsLocalMax φ_loc t_m := by
        filter_upwards [hle_q, ht_xy] with s hs_q hs_xy
        have h1 : φ_loc s ≤ diff s := by dsimp only [φ_loc, diff, g]; linarith
        have h2 : diff t_m = φ_loc t_m := by dsimp only [φ_loc, diff, g]; rw [hqt]
        exact h1.trans ((ht_m_max hs_xy).trans_eq h2)
      have hderiv0 : deriv φ_loc t_m = 0 := hφ_max.deriv_eq_zero
      set m_sl := (g y - g x) / (y - x)
      have hev_hasDeriv : ∀ᶠ s in 𝓝 t_m,
          HasDerivAt φ_loc (C * s - deriv q s + 2 * ε * s - m_sl) s := by
        filter_upwards [hev_q1] with s hs_q
        have hd1 : HasDerivAt (fun r ↦ C * r ^ 2 / 2) (C * s) s :=
          (((hasDerivAt_pow 2 s).const_mul C).div_const 2).congr_deriv (by ring)
        have hd2 : HasDerivAt (fun r ↦ ε * r ^ 2) (2 * ε * s) s :=
          ((hasDerivAt_pow 2 s).const_mul ε).congr_deriv (by ring)
        have hd3 : HasDerivAt ell m_sl s :=
          ((hasDerivAt_const s (g x)).add
            (((hasDerivAt_id' s).sub_const x).const_mul m_sl)).congr_deriv (by ring)
        exact ((hd1.sub hs_q.hasDerivAt).add hd2).sub hd3
      have hev_diff1 : ∀ᶠ s in 𝓝 t_m, DifferentiableAt ℝ φ_loc s :=
        hev_hasDeriv.mono fun _ hs ↦ hs.differentiableAt
      have hderiv_φ_ev : deriv φ_loc =ᶠ[𝓝 t_m]
          fun s ↦ C * s - deriv q s + 2 * ε * s - m_sl :=
        hev_hasDeriv.mono fun _ hs ↦ hs.deriv
      have hd_φ2 : HasDerivAt (deriv φ_loc) (C - D2 + 2 * ε) t_m := by
        have hd_rhs : HasDerivAt (fun s ↦ C * s - deriv q s + 2 * ε * s - m_sl)
            (C - D2 + 2 * ε) t_m :=
          ((((hasDerivAt_id' t_m).const_mul C).sub hd_q2).add
            ((hasDerivAt_id' t_m).const_mul (2 * ε))).sub (hasDerivAt_const t_m m_sl)
            |>.congr_deriv (by ring)
        exact hd_rhs.congr_of_eventuallyEq hderiv_φ_ev
      set L := C - D2 + 2 * ε
      have hL_pos : 0 < L := by dsimp only [L]; linarith
      have ho := (hasDerivAt_iff_isLittleO.mp hd_φ2).bound (half_pos hL_pos)
      obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp
        (hev_diff1.and (hφ_max.and ho))
      let s_test := t_m + r / 2
      have hstrict : StrictMonoOn φ_loc (Icc t_m s_test) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc t_m s_test) ?_ fun s hs ↦ ?_
        · intro s hs
          have hmem : s ∈ ball t_m r := by
            rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
            dsimp only [s_test] at hs
            linarith [hs.2]
          exact (hr_ball hmem).1.continuousAt.continuousWithinAt
        · rw [interior_Icc] at hs
          have hmem : s ∈ ball t_m r := by
            rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
            dsimp only [s_test] at hs
            linarith [hs.2]
          have hbound := (hr_ball hmem).2.2
          rw [hderiv0, sub_zero, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (sub_pos.mpr hs.1)] at hbound
          have hlow := (abs_le.mp hbound).1
          nlinarith [sub_pos.mpr hs.1]
      have hlt_val := hstrict ⟨le_rfl, by dsimp [s_test]; linarith⟩
        ⟨by dsimp [s_test]; linarith, le_rfl⟩ (by dsimp [s_test]; linarith)
      have hs_mem : s_test ∈ ball t_m r := by
        rw [mem_ball, Real.dist_eq]
        dsimp only [s_test]
        rw [add_sub_cancel_left, abs_of_pos (half_pos hr_pos)]
        linarith
      linarith [(hr_ball hs_mem).2.1]
    have hpt_mem : u * x + v * y ∈ Icc x y := by
      refine ⟨?_, ?_⟩
      · calc x = (u + v) * x := by rw [huv, one_mul]
          _ ≤ u * x + v * y := by nlinarith [hlt.le]
      · calc u * x + v * y ≤ (u + v) * y := by nlinarith [hlt.le]
          _ = y := by rw [huv, one_mul]
    have hle_tm : diff (u * x + v * y) ≤ 0 := (ht_m_max hpt_mem).trans hmax_le_zero
    have hu_eq : u = 1 - v := eq_sub_of_add_eq huv
    have hell_comb : ell (u * x + v * y) = u * g x + v * g y := by
      dsimp only [ell]
      have hux : u * x + v * y - x = v * (y - x) := by
        rw [hu_eq]
        ring
      have hmul : (g y - g x) / (y - x) * (v * (y - x)) = (g y - g x) * v := by
        field_simp [(sub_pos.mpr hlt).ne']
      rw [hux, hmul, hu_eq]
      ring
    rw [show diff (u * x + v * y) = g (u * x + v * y) - ell (u * x + v * y) from rfl,
      hell_comb] at hle_tm
    dsimp only [g] at hle_tm
    exact sub_nonpos.mp hle_tm
  refine ⟨convex_Icc a b, fun x hx y hy u v hu hv huv ↦ ?_⟩
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · simpa [smul_eq_mul] using hkey hx hy hlt hu hv huv
  · have hcomb : u • x + v • x = x := by rw [← add_smul, huv, one_smul]
    rw [hcomb]
    simp only [smul_eq_mul]
    have hrhs : u * (C * x ^ 2 / 2 - h x) + v * (C * x ^ 2 / 2 - h x) =
        C * x ^ 2 / 2 - h x := by
      calc u * (C * x ^ 2 / 2 - h x) + v * (C * x ^ 2 / 2 - h x)
          = (u + v) * (C * x ^ 2 / 2 - h x) := by ring
        _ = C * x ^ 2 / 2 - h x := by rw [huv, one_mul]
    exact hrhs.ge
  · have hswap := hkey hy hx hgt hv hu (by linarith)
    simpa [smul_eq_mul, add_comm] using hswap

end SmoothEnergyAndUpperSupport

/-! ### 4. Kato Parallel Transport & Toponogov `CBB(0)` on `SmoothBoundary` -/

section SmoothBoundaryCBBZero

private def spsAmbientToTangent {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (β : ℝ) (hβ : smoothBetaThreshold P < β) (x : SmoothBoundary P hd β hβ) (z : Euc d) :
    TangentSpace (𝓡 (d - 1)) x :=
  Riemannian.Tensor.rieszDual (I := 𝓡 (d - 1)) x
    ((innerSL ℝ z).comp (mvfderiv (𝓡 (d - 1)) (smoothBoundaryImmersion P hd β hβ) x))

private theorem mvfderiv_spsAmbientToTangent_of_orth {d : ℕ} (P : ConvexPolytope d)
    (hd : 3 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β)
    (x : SmoothBoundary P hd β hβ) {z : Euc d}
    (horth : ⟪smoothUnitNormal P hd β hβ x, z⟫ = 0) :
    mvfderiv (𝓡 (d - 1)) (smoothBoundaryImmersion P hd β hβ) x
        (spsAmbientToTangent P hd β hβ x z) = z := by
  set f := smoothBoundaryImmersion P hd β hβ
  set ν := smoothUnitNormal P hd β hβ
  set v := spsAmbientToTangent P hd β hβ x z
  set w_amb := mvfderiv (𝓡 (d - 1)) f x v
  have hdiff_orth : ∀ u : TangentSpace (𝓡 (d - 1)) x,
      ⟪w_amb - z, mvfderiv (𝓡 (d - 1)) f x u⟫ = 0 := by
    intro u
    rw [inner_sub_left, ← inner_mvfderiv_smoothBoundaryImmersion P hd β hβ x v u]
    dsimp only [v, spsAmbientToTangent]
    rw [Riemannian.Tensor.inner_rieszDual, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      sub_self]
  have hspan :=
    eq_inner_smul_smoothUnitNormal_of_forall_inner_mvfderiv_eq_zero P hd β hβ x hdiff_orth
  have hν_diff : ⟪ν x, w_amb - z⟫ = 0 := by
    rw [inner_sub_right, inner_smoothUnitNormal_mvfderiv P hd β hβ x v, horth, sub_self]
  rw [hν_diff, zero_smul] at hspan
  exact sub_eq_zero.mp hspan

private theorem contMDiff_spsAmbientToTangent_along {d : ℕ} (P : ConvexPolytope d)
    (hd : 3 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β)
    {σ : ℝ → SmoothBoundary P hd β hβ} (hσ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (d - 1)) ∞ σ)
    {z : ℝ → Euc d} (hz : ContDiff ℝ ∞ z) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 (d - 1)).tangent ∞
      (fun r ↦ TotalSpace.mk' (EucN (d - 1)) (σ r)
        (spsAmbientToTangent P hd β hβ (σ r) (z r))) := by
  intro r₀
  let M := SmoothBoundary P hd β hβ
  let f := smoothBoundaryImmersion P hd β hβ
  have hf_cmd := contMDiff_smoothBoundaryImmersion P hd β hβ
  set b_amb := EuclideanSpace.basisFun (Fin d) ℝ
  have h_eq_mgrad : ∀ (b : Euc d) (x : M),
      spsAmbientToTangent P hd β hβ x b =
        TauCeti.Manifold.mgradient (𝓡 (d - 1)) (fun y ↦ ⟪b, f y⟫) x := by
    intro b x
    apply ext_inner_right ℝ
    intro u
    dsimp only [spsAmbientToTangent]
    rw [Riemannian.Tensor.inner_rieszDual, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      TauCeti.Manifold.inner_mgradient]
    have hcomp := TauCeti.mvfderiv_comp_apply_of_differentiableAt
      (g := f) (φ := innerSL ℝ b) (innerSL ℝ b).differentiableAt
      ((hf_cmd x).mdifferentiableAt (by simp)) u
    rw [(innerSL ℝ b).fderiv, innerSL_apply_apply] at hcomp
    exact hcomp.symm
  have h_each : ∀ k : Fin d,
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 (d - 1)).tangent ∞
        (fun r : ℝ ↦ TotalSpace.mk' (EucN (d - 1)) (σ r)
          (spsAmbientToTangent P hd β hβ (σ r) (b_amb k))) := by
    intro k
    let _ : IsManifold (𝓡 (d - 1)) ((∞ : ℕ∞ω) + 1) M :=
      IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
    have hg_cmd : ContMDiff (𝓡 (d - 1)) 𝓘(ℝ) ∞ (fun y : M ↦ ⟪b_amb k, f y⟫) :=
      (innerSL ℝ (b_amb k)).contDiff.contMDiff.comp hf_cmd
    have hsec : ContMDiff (𝓡 (d - 1)) (𝓡 (d - 1)).tangent ∞
        (fun y : M ↦ TotalSpace.mk' (EucN (d - 1)) y (spsAmbientToTangent P hd β hβ y (b_amb k))) :=
      (TauCeti.Manifold.contMDiff_mgradient (I := 𝓡 (d - 1)) (n := ∞)
        (by simpa using hg_cmd)).congr fun y ↦
          congrArg (TotalSpace.mk' (EucN (d - 1)) y) (h_eq_mgrad (b_amb k) y)
    exact hsec.comp hσ
  have hsum_eq : ∀ r : ℝ, spsAmbientToTangent P hd β hβ (σ r) (z r) =
      ∑ k : Fin d, ⟪b_amb k, z r⟫ • spsAmbientToTangent P hd β hβ (σ r) (b_amb k) := by
    intro r
    apply ext_inner_right ℝ
    intro u
    dsimp only [spsAmbientToTangent]
    rw [Riemannian.Tensor.inner_rieszDual, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      sum_inner]
    conv_lhs => rw [← b_amb.sum_repr' (z r)]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_left, Riemannian.Tensor.inner_rieszDual,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [← contMDiffWithinAt_univ]
  refine (TauCeti.Manifold.contMDiffWithinAt_sectionCoord_iff (F := EucN (d - 1)) σ
    (fun r ↦ spsAmbientToTangent P hd β hβ (σ r) (z r)) (s := univ) (x := σ r₀) (t := r₀)
    (hσ r₀).contMDiffWithinAt (FiberBundle.mem_baseSet_trivializationAt _ _ _)).mp ?_
  have hcoord_sum : TauCeti.Manifold.sectionCoord ℝ (F := EucN (d - 1)) σ
      (fun r ↦ spsAmbientToTangent P hd β hβ (σ r) (z r)) (σ r₀) =
      fun r ↦ ∑ k : Fin d, ⟪b_amb k, z r⟫ •
        TauCeti.Manifold.sectionCoord ℝ (F := EucN (d - 1)) σ
          (fun s ↦ spsAmbientToTangent P hd β hβ (σ s) (b_amb k)) (σ r₀) r := by
    ext1 r
    simp only [TauCeti.Manifold.sectionCoord_apply, hsum_eq r, map_sum, map_smul]
  rw [hcoord_sum, contMDiffWithinAt_univ]
  have hcd_all : ContDiffAt ℝ ∞
      (fun r : ℝ ↦ ∑ k : Fin d, ⟪b_amb k, z r⟫ •
        TauCeti.Manifold.sectionCoord ℝ (F := EucN (d - 1)) σ
          (fun s ↦ spsAmbientToTangent P hd β hβ (σ s) (b_amb k)) (σ r₀) r) r₀ := by
    refine ContDiffAt.sum fun k _ ↦ ?_
    have hc_k : ContDiffAt ℝ ∞ (fun r : ℝ ↦ ⟪b_amb k, z r⟫) r₀ :=
      ((innerSL ℝ (b_amb k)).contDiff.comp hz).contDiffAt
    have hs_k_md : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EucN (d - 1)) ∞
        (TauCeti.Manifold.sectionCoord ℝ (F := EucN (d - 1)) σ
          (fun s ↦ spsAmbientToTangent P hd β hβ (σ s) (b_amb k)) (σ r₀)) univ r₀ :=
      (TauCeti.Manifold.contMDiffWithinAt_sectionCoord_iff (F := EucN (d - 1)) σ _
        (s := univ) (x := σ r₀) (t := r₀)
        (hσ r₀).contMDiffWithinAt (FiberBundle.mem_baseSet_trivializationAt _ _ _)).mpr
        ((h_each k) r₀).contMDiffWithinAt
    rw [contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt] at hs_k_md
    exact hc_k.smul hs_k_md
  exact hcd_all.contMDiffAt

private theorem exists_sps_kato_propagator {d : ℕ} {ν : ℝ → Euc d}
    (hν_cd : ContDiff ℝ ∞ ν) (hν_norm : ∀ t : ℝ, ‖ν t‖ = 1) :
    ∃ U_prop : ℝ → Euc d →L[ℝ] Euc d,
      ContDiff ℝ ∞ U_prop ∧
      U_prop 0 = 1 ∧
      (∀ (z : Euc d) (t : ℝ),
        HasDerivAt (fun s ↦ U_prop s z)
          (⟪ν t, U_prop t z⟫ • deriv ν t - ⟪deriv ν t, U_prop t z⟫ • ν t) t) ∧
      (∀ (z₁ z₂ : Euc d) (t : ℝ), ⟪U_prop t z₁, U_prop t z₂⟫ = ⟪z₁, z₂⟫) ∧
      (∀ t : ℝ, U_prop t (ν 0) = ν t) := by
  let ν' : ℝ → Euc d := deriv ν
  have hν'_eq : ν' = fun t ↦ fderiv ℝ ν t 1 := funext fun t ↦
    (hasFDerivAt_iff_hasDerivAt.mp ((hν_cd.differentiable (by simp) t).hasFDerivAt)).deriv
  have hν'_cd : ContDiff ℝ ∞ ν' := by
    rw [hν'_eq]
    exact (hν_cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hν_orth_deriv : ∀ t : ℝ, ⟪ν t, ν' t⟫ = 0 := by
    intro t
    have hd1 : HasDerivAt (fun s ↦ ⟪ν s, ν s⟫) (⟪ν t, ν' t⟫ + ⟪ν' t, ν t⟫) t :=
      ((hν_cd.differentiable (by simp) t).hasDerivAt).inner ℝ
        ((hν_cd.differentiable (by simp) t).hasDerivAt)
    have hconst : (fun s ↦ ⟪ν s, ν s⟫) = fun _ ↦ (1 : ℝ) := funext fun s ↦ by
      rw [real_inner_self_eq_norm_sq, hν_norm s, one_pow]
    rw [hconst] at hd1
    have h0 := hd1.unique (hasDerivAt_const t (1 : ℝ))
    linarith [real_inner_comm (ν' t) (ν t)]
  let A_op : ℝ → Euc d →L[ℝ] Euc d := fun t ↦
    (innerSL ℝ (ν t)).smulRight (ν' t) - (innerSL ℝ (ν' t)).smulRight (ν t)
  have hA_apply : ∀ (t : ℝ) (z : Euc d),
      A_op t z = ⟪ν t, z⟫ • ν' t - ⟪ν' t, z⟫ • ν t := fun t z ↦ by
    simp [A_op]
  have hA_cd : ContDiff ℝ ∞ A_op := by
    set b_amb := EuclideanSpace.basisFun (Fin d) ℝ
    let E_ij : Fin d → Fin d → (Euc d →L[ℝ] Euc d) :=
      fun i j ↦ (innerSL ℝ (b_amb i)).smulRight (b_amb j)
    have hrank1 : ∀ (u w z : Euc d),
        ⟪u, z⟫ • w =
          ∑ i : Fin d, ∑ j : Fin d, (⟪b_amb i, u⟫ * ⟪b_amb j, w⟫) • (E_ij i j z) := by
      intro u w z
      conv_lhs => rw [← b_amb.sum_repr' u, ← b_amb.sum_repr' w]
      rw [sum_inner, Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_left, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [E_ij]
      rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul, smul_smul]
      ring_nf
    have hA_basis : A_op = fun t ↦ ∑ i : Fin d, ∑ j : Fin d,
        (⟪b_amb i, ν t⟫ * ⟪b_amb j, ν' t⟫ - ⟪b_amb i, ν' t⟫ * ⟪b_amb j, ν t⟫) • E_ij i j := by
      ext t z
      simp only [hA_apply, sum_apply, smul_apply,
        hrank1 (ν t) (ν' t) z, hrank1 (ν' t) (ν t) z, ← Finset.sum_sub_distrib, sub_smul]
    rw [hA_basis]
    refine ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_
    have hc_νi : ContDiff ℝ ∞ (fun t : ℝ ↦ ⟪b_amb i, ν t⟫) :=
      (innerSL ℝ (b_amb i)).contDiff.comp hν_cd
    have hc_νj : ContDiff ℝ ∞ (fun t : ℝ ↦ ⟪b_amb j, ν t⟫) :=
      (innerSL ℝ (b_amb j)).contDiff.comp hν_cd
    have hc_dνi : ContDiff ℝ ∞ (fun t : ℝ ↦ ⟪b_amb i, ν' t⟫) :=
      (innerSL ℝ (b_amb i)).contDiff.comp hν'_cd
    have hc_dνj : ContDiff ℝ ∞ (fun t : ℝ ↦ ⟪b_amb j, ν' t⟫) :=
      (innerSL ℝ (b_amb j)).contDiff.comp hν'_cd
    exact ((hc_νi.mul hc_dνj).sub (hc_dνi.mul hc_νj)).smul contDiff_const
  let U_prop : ℝ → Euc d →L[ℝ] Euc d := TauCeti.dysonSeriesLeft A_op
  have hU_cd : ContDiff ℝ ∞ U_prop := by
    rw [contDiff_infty]
    intro m
    exact (TauCeti.contDiff_dysonSeriesLeft
      (hA_cd.of_le (m := (m : ℕ∞ω)) (by simp))).of_le (by exact_mod_cast Nat.le_succ m)
  have hU_zero : U_prop 0 = 1 := TauCeti.dysonSeriesLeft_zero A_op
  have hU_deriv : ∀ (z : Euc d) (t : ℝ),
      HasDerivAt (fun s ↦ U_prop s z) (A_op t (U_prop t z)) t := fun z t ↦ by
    simpa using (TauCeti.hasDerivAt_dysonSeriesLeft hA_cd.continuous t).clm_apply
      (hasDerivAt_const t z)
  have hU_inner : ∀ (z₁ z₂ : Euc d) (t : ℝ),
      ⟪U_prop t z₁, U_prop t z₂⟫ = ⟪z₁, z₂⟫ := by
    intro z₁ z₂
    have hd0 : ∀ s : ℝ, HasDerivAt (fun r ↦ ⟪U_prop r z₁, U_prop r z₂⟫) 0 s := fun s ↦ by
      refine ((hU_deriv z₁ s).inner ℝ (hU_deriv z₂ s)).congr_deriv ?_
      set u₁ := U_prop s z₁
      set u₂ := U_prop s z₂
      rw [hA_apply, hA_apply, inner_sub_right, inner_sub_left, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm u₁ (ν' s), real_inner_comm u₁ (ν s)]
      ring
    have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hd0 s).differentiableAt)
      fun s ↦ (hd0 s).deriv
    intro t
    exact (hconst t 0).trans (by simp [hU_zero])
  have hU_normal : ∀ t : ℝ, U_prop t (ν 0) = ν t := fun t ↦ by
    symm
    refine TauCeti.eq_dysonSeriesLeft_apply hA_cd.continuous (w := ν) (fun s ↦ ?_) t
    have hd_ν : HasDerivAt ν (ν' s) s := (hν_cd.differentiable (by simp) s).hasDerivAt
    refine hd_ν.congr_deriv ?_
    rw [hA_apply, real_inner_self_eq_norm_sq, hν_norm s, one_pow, one_smul,
      real_inner_comm (ν s) (ν' s), hν_orth_deriv s, zero_smul, sub_zero]
  refine ⟨U_prop, hU_cd, hU_zero, fun z t ↦ ?_, hU_inner, hU_normal⟩
  rw [← hA_apply]
  exact hU_deriv z t

private theorem riemannianExp_eq_of_mvfderiv_eq {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (β : ℝ) (hβ : smoothBetaThreshold P < β) {p q : SmoothBoundary P hd β hβ}
    (hpq : q = p) {u : TangentSpace (𝓡 (d - 1)) q} {v : TangentSpace (𝓡 (d - 1)) p}
    (huv : mvfderiv (𝓡 (d - 1)) (smoothBoundaryImmersion P hd β hβ) q u =
      mvfderiv (𝓡 (d - 1)) (smoothBoundaryImmersion P hd β hβ) p v) (h : ℝ) :
    TauCeti.Manifold.riemannianExp (𝓡 (d - 1)) (SmoothBoundary P hd β hβ) q (h • u) =
      TauCeti.Manifold.riemannianExp (𝓡 (d - 1)) (SmoothBoundary P hd β hβ) p (h • v) := by
  subst hpq
  rw [injective_mvfderiv_smoothBoundaryImmersion P hd β hβ q huv]

/-- Nonnegative curvature tensor pairing $\langle R(w, u) u, w \rangle \ge 0$ everywhere on
`SmoothBoundary P hd β hβ` (from the Gauss equation and positive-semidefiniteness of the second
fundamental form). -/
private theorem inner_curvatureTensor_smoothBoundary_nonneg {d : ℕ} (P : ConvexPolytope d)
    (hd : 3 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β)
    (x : SmoothBoundary P hd β hβ) (w u : TangentSpace (𝓡 (d - 1)) x) :
    0 ≤ ⟪(leviCivitaConnection (𝓡 (d - 1)) (SmoothBoundary P hd β hβ)).curvatureTensor x w u u,
      w⟫ := by
  rw [inner_curvatureTensor_smoothBoundary_eq P hd β hβ x w u]
  have hdet_nn : 0 ≤ (Matrix.gram ℝ ![w, u]).det := by
    rw [Matrix.real_det_gram_fin_two]
    simp only [real_inner_self_eq_norm_sq]
    have hcs := real_inner_mul_inner_self_le w u
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hcs
    linarith
  exact (mul_nonneg (sq_nonneg _) hdet_nn).trans (smoothSecondForm_det_ge_gram P hd β hβ x w u)

/-- Along any smooth curve `σ` on `SmoothBoundary P hd β hβ` starting at `σ 0 = p`, parallel
transport via the Kato ambient unitary propagator followed by linear tapering `(1 - r) • P_field r`
produces a smooth vector field `W` with prescribed initial pushforward at `0`, `W 1 = 0`, and
`indexForm σ W W 0 1 ≤ ‖w₀‖ ^ 2`. -/
private theorem exists_smoothBoundary_tapered_parallel_field {d : ℕ} (P : ConvexPolytope d)
    (hd : 3 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β)
    {p : SmoothBoundary P hd β hβ} {σ : ℝ → SmoothBoundary P hd β hβ}
    (hσ0 : σ 0 = p) (hσ_cmd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (d - 1)) ∞ σ)
    (w₀ : TangentSpace (𝓡 (d - 1)) p) :
    ∃ W : ∀ r : ℝ, TangentSpace (𝓡 (d - 1)) (σ r),
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 (d - 1)).tangent ∞
        (fun r ↦ TotalSpace.mk' (EucN (d - 1)) (σ r) (W r)) ∧
      mvfderiv (𝓡 (d - 1)) (smoothBoundaryImmersion P hd β hβ) (σ 0) (W 0) =
        mvfderiv (𝓡 (d - 1)) (smoothBoundaryImmersion P hd β hβ) p w₀ ∧
      W 1 = 0 ∧
      TauCeti.Manifold.indexForm (𝓡 (d - 1)) σ W W 0 1 ≤ ‖w₀‖ ^ 2 := by
  let M := SmoothBoundary P hd β hβ
  let f := smoothBoundaryImmersion P hd β hβ
  let ν := smoothUnitNormal P hd β hβ
  let ν_σ : ℝ → Euc d := fun r ↦ ν (σ r)
  have hν_cd : ContDiff ℝ ∞ ν_σ :=
    contMDiff_iff_contDiff.mp ((contMDiff_smoothUnitNormal P hd β hβ).comp hσ_cmd)
  have hν_norm : ∀ r : ℝ, ‖ν_σ r‖ = 1 := fun r ↦ norm_smoothUnitNormal P hd β hβ (σ r)
  obtain ⟨U_prop, hU_cd, hU_zero, hU_deriv, hU_inner, hU_normal⟩ :=
    exists_sps_kato_propagator hν_cd hν_norm
  let z₀ : Euc d := mvfderiv (𝓡 (d - 1)) f p w₀
  let z_fn : ℝ → Euc d := fun r ↦ U_prop r z₀
  obtain ⟨P_field, hP_def⟩ : ∃ P_field : ∀ r : ℝ, TangentSpace (𝓡 (d - 1)) (σ r),
      P_field = fun r ↦ spsAmbientToTangent P hd β hβ (σ r) (z_fn r) := ⟨_, rfl⟩
  have hz_orth : ∀ r : ℝ, ⟪ν_σ r, z_fn r⟫ = 0 := by
    intro r
    dsimp only [z_fn, z₀]
    rw [← hU_normal r, hU_inner]
    dsimp only [ν_σ]
    rw [hσ0]
    exact inner_smoothUnitNormal_mvfderiv P hd β hβ p w₀
  have hdf_P : ∀ r : ℝ, mvfderiv (𝓡 (d - 1)) f (σ r) (P_field r) = z_fn r := fun r ↦ by
    rw [hP_def]
    exact mvfderiv_spsAmbientToTangent_of_orth P hd β hβ (σ r) (hz_orth r)
  have hP_cmd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (d - 1)).tangent ∞
      (fun r ↦ TotalSpace.mk' (EucN (d - 1)) (σ r) (P_field r)) := by
    rw [hP_def]
    exact contMDiff_spsAmbientToTangent_along P hd β hβ hσ_cmd (hU_cd.clm_apply contDiff_const)
  set cov := leviCivitaConnection (𝓡 (d - 1)) M
  have hP_par : ∀ r : ℝ, alongCurve cov σ P_field r = 0 := by
    intro r
    apply ext_inner_right ℝ
    intro w
    rw [inner_zero_left]
    have hlc : cov.IsLeviCivitaConnection :=
      isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 (d - 1)) (M := M)
    have hcoord := TauCeti.Manifold.differentiableAt_sectionCoord σ P_field
      ((hP_cmd r).mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt (EucN (d - 1)) (TangentSpace (𝓡 (d - 1))) (σ r))
    have ha : HasDerivAt (fun s ↦ mvfderiv (𝓡 (d - 1)) f (σ s) (P_field s))
        (⟪ν_σ r, z_fn r⟫ • deriv ν_σ r - ⟪deriv ν_σ r, z_fn r⟫ • ν_σ r) r := by
      rw [funext hdf_P]
      exact hU_deriv z₀ r
    have halong_eq : ⟪alongCurve cov σ P_field r, w⟫ =
        ⟪⟪ν_σ r, z_fn r⟫ • deriv ν_σ r - ⟪deriv ν_σ r, z_fn r⟫ • ν_σ r,
          mvfderiv (𝓡 (d - 1)) f (σ r) w⟫ :=
      hlc.inner_alongCurve_eq_inner (I := 𝓡 (d - 1))
        ((contMDiff_smoothBoundaryImmersion P hd β hβ (σ r)).of_le (m := 2) (by simp))
        (inner_mvfderiv_smoothBoundaryImmersion P hd β hβ)
        ((hσ_cmd r).mdifferentiableAt (by simp)) hcoord ha w
    rw [halong_eq, hz_orth r, zero_smul, zero_sub, inner_neg_left, real_inner_smul_left,
      inner_smoothUnitNormal_mvfderiv P hd β hβ (σ r) w, mul_zero, neg_zero]
  have hP_norm_sq : ∀ r : ℝ, ‖P_field r‖ ^ 2 = ‖w₀‖ ^ 2 := by
    intro r
    rw [← real_inner_self_eq_norm_sq, inner_mvfderiv_smoothBoundaryImmersion P hd β hβ,
      hdf_P r]
    dsimp only [z_fn, z₀]
    rw [hU_inner, ← inner_mvfderiv_smoothBoundaryImmersion P hd β hβ p w₀ w₀,
      real_inner_self_eq_norm_sq]
  obtain ⟨W, hW_def⟩ : ∃ W : ∀ r : ℝ, TangentSpace (𝓡 (d - 1)) (σ r),
      W = fun r ↦ (1 - r) • P_field r := ⟨_, rfl⟩
  have hW_cmd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (d - 1)).tangent ∞
      (fun r ↦ TotalSpace.mk' (EucN (d - 1)) (σ r) (W r)) := by
    rw [hW_def]
    exact (contDiff_const.sub contDiff_id).contMDiff.smul_totalSpace hP_cmd
  have hW0_mvd : mvfderiv (𝓡 (d - 1)) f (σ 0) (W 0) = mvfderiv (𝓡 (d - 1)) f p w₀ := by
    rw [hW_def]
    dsimp only
    rw [sub_zero, one_smul, hdf_P 0]
    dsimp only [z_fn, z₀]
    rw [hU_zero]
    rfl
  have hW1_zero : W 1 = 0 := by
    rw [hW_def]
    dsimp only
    rw [sub_self, zero_smul]
  have hDW : ∀ r : ℝ, alongCurve cov σ W r = -P_field r := by
    intro r
    have hP_coord := TauCeti.Manifold.differentiableAt_sectionCoord σ P_field
      ((hP_cmd r).mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt (EucN (d - 1)) (TangentSpace (𝓡 (d - 1))) (σ r))
    have hd_sub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) r :=
      ((hasDerivAt_id' r).const_sub (1 : ℝ)).congr_deriv (by ring)
    rw [hW_def, alongCurve_smul cov σ P_field (fun s : ℝ ↦ 1 - s) hd_sub.differentiableAt hP_coord,
      hd_sub.deriv, hP_par r, smul_zero, add_zero, neg_one_smul]
  have hindex_le : TauCeti.Manifold.indexForm (𝓡 (d - 1)) σ W W 0 1 ≤ ‖w₀‖ ^ 2 := by
    rw [TauCeti.Manifold.indexForm_def]
    have hint : IntervalIntegrable
        (TauCeti.Manifold.indexFormIntegrand (𝓡 (d - 1)) σ W W) volume 0 1 :=
      TauCeti.Manifold.intervalIntegrable_indexFormIntegrand
        (hW_cmd.contMDiffOn.of_le (by simp)) (hW_cmd.contMDiffOn.of_le (by simp))
    have hpt_le : ∀ r ∈ Icc (0 : ℝ) 1,
        TauCeti.Manifold.indexFormIntegrand (𝓡 (d - 1)) σ W W r ≤ ‖w₀‖ ^ 2 := by
      intro r _
      have hnorm_term :
          ⟪alongCurve (leviCivitaConnection (𝓡 (d - 1)) (SmoothBoundary P hd β hβ)) σ W r,
            alongCurve (leviCivitaConnection (𝓡 (d - 1)) (SmoothBoundary P hd β hβ)) σ W r⟫ =
            ‖w₀‖ ^ 2 := by
        rw [hDW r, inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq,
          hP_norm_sq r]
      calc TauCeti.Manifold.indexFormIntegrand (𝓡 (d - 1)) σ W W r
          = ⟪alongCurve (leviCivitaConnection (𝓡 (d - 1)) (SmoothBoundary P hd β hβ)) σ W r,
              alongCurve (leviCivitaConnection (𝓡 (d - 1)) (SmoothBoundary P hd β hβ)) σ W r⟫ -
            ⟪(leviCivitaConnection (𝓡 (d - 1)) (SmoothBoundary P hd β hβ)).curvatureTensor (σ r)
              (W r) (TauCeti.Manifold.curveVelocity (𝓡 (d - 1)) σ r)
              (TauCeti.Manifold.curveVelocity (𝓡 (d - 1)) σ r), W r⟫ :=
            TauCeti.Manifold.indexFormIntegrand_def r
        _ ≤ ⟪alongCurve (leviCivitaConnection (𝓡 (d - 1)) (SmoothBoundary P hd β hβ)) σ W r,
              alongCurve (leviCivitaConnection (𝓡 (d - 1)) (SmoothBoundary P hd β hβ)) σ W r⟫ :=
            sub_le_self _
              (inner_curvatureTensor_smoothBoundary_nonneg P hd β hβ (σ r) (W r)
                (TauCeti.Manifold.curveVelocity (𝓡 (d - 1)) σ r))
        _ = ‖w₀‖ ^ 2 := hnorm_term
    calc ∫ r in (0 : ℝ)..1, TauCeti.Manifold.indexFormIntegrand (𝓡 (d - 1)) σ W W r
        ≤ ∫ _ in (0 : ℝ)..1, ‖w₀‖ ^ 2 :=
          intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const hpt_le
      _ = ‖w₀‖ ^ 2 := by simp
  exact ⟨W, hW_cmd, hW0_mvd, hW1_zero, hindex_le⟩

/-- Smooth local upper support `q` for `s ↦ dist z (γ s) ^ 2 / 2` along a maximal geodesic
`γ = maximalGeodesic M m v` on `SmoothBoundary P hd β hβ` with `q''(t) ≤ ‖v‖ ^ 2`. -/
private theorem exists_smoothBoundary_dist_sq_upper_support {d : ℕ} (P : ConvexPolytope d)
    (hd : 3 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β)
    (m z : SmoothBoundary P hd β hβ) (v : TangentSpace (𝓡 (d - 1)) m) (t : ℝ) :
    let γ := TauCeti.Manifold.maximalGeodesic (𝓡 (d - 1)) (SmoothBoundary P hd β hβ) m v
    ∃ q : ℝ → ℝ,
      q t = dist z (γ t) ^ 2 / 2 ∧
      (∀ᶠ s in 𝓝 t, dist z (γ s) ^ 2 / 2 ≤ q s) ∧
      (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ q s) ∧
      ∃ D2 : ℝ, HasDerivAt (deriv q) D2 t ∧ D2 ≤ ‖v‖ ^ 2 := by
  dsimp only
  let M := SmoothBoundary P hd β hβ
  set γ := TauCeti.Manifold.maximalGeodesic (𝓡 (d - 1)) M m v
  have hexp_univ : ∀ x : M, TauCeti.Manifold.expDomain (𝓡 (d - 1)) M x = univ :=
    fun x ↦ TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := 𝓡 (d - 1)) x
  have hgeod_univ : ∀ (x : M) (u : TangentSpace (𝓡 (d - 1)) x),
      TauCeti.Manifold.geodesicInterval (𝓡 (d - 1)) M x u = univ := fun x u ↦ by
    rw [TauCeti.Manifold.geodesicInterval_eq_preimage_expDomain, hexp_univ x, preimage_univ]
  set p := γ t
  set w₀ : TangentSpace (𝓡 (d - 1)) p := TauCeti.Manifold.curveVelocity (𝓡 (d - 1)) γ t
  have hw₀_norm : ‖w₀‖ = ‖v‖ := by
    have ht_mem : t ∈ TauCeti.Manifold.geodesicInterval (𝓡 (d - 1)) M m v := by simp [hgeod_univ]
    have h1 := TauCeti.Manifold.norm_curveVelocityWithin_maximalGeodesic
      (I := 𝓡 (d - 1)) (M := M) (p := m) (v := v) (t := t) ht_mem
    rwa [hgeod_univ, TauCeti.Manifold.curveVelocityWithin_univ] at h1
  obtain ⟨v_σ, hv_σ_exp, hv_σ_norm⟩ :=
    TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist (hexp_univ p) z
  set σ := TauCeti.Manifold.maximalGeodesic (𝓡 (d - 1)) M p v_σ
  have hσ0 : σ 0 = p := TauCeti.Manifold.maximalGeodesic_zero p v_σ
  have hσ1 : σ 1 = z := by
    dsimp only [σ]
    rw [← TauCeti.Manifold.riemannianExp_def, hv_σ_exp]
  have hσ_cmd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (d - 1)) ∞ σ := fun r ↦ by
    have heq : σ = fun s ↦ TauCeti.Manifold.riemannianExp (𝓡 (d - 1)) M p (s • v_σ) :=
      funext fun s ↦ (TauCeti.Manifold.riemannianExp_smul p v_σ s).symm
    rw [heq]
    exact (TauCeti.Manifold.contMDiffAt_riemannianExp (I := 𝓡 (d - 1)) (M := M)
      (by rw [hexp_univ p]; exact mem_univ (r • v_σ))).comp r
      (contDiff_id.smul contDiff_const).contMDiff.contMDiffAt
  obtain ⟨W, hW_cmd, hW0_mvd, hW1_zero, hindex_le⟩ :=
    exists_smoothBoundary_tapered_parallel_field P hd β hβ hσ0 hσ_cmd w₀
  rw [hw₀_norm] at hindex_le
  obtain ⟨E_var, hE_def⟩ : ∃ E_var : ℝ → ℝ,
      E_var = fun h ↦ TauCeti.Manifold.energy (𝓡 (d - 1))
        (TauCeti.Manifold.exponentialVariation (𝓡 (d - 1)) σ W h) 0 1 := ⟨_, rfl⟩
  obtain ⟨hE_diff, hd2_E⟩ := sps_hasDerivAt2_energy_exponentialVariation hW_cmd 0 1
  rw [← hE_def] at hE_diff hd2_E
  obtain ⟨q, hq_def⟩ : ∃ q : ℝ → ℝ, q = fun s ↦ E_var (s - t) := ⟨_, rfl⟩
  have hqt : q t = dist z (γ t) ^ 2 / 2 := by
    rw [hq_def, hE_def]
    dsimp only
    rw [sub_self, TauCeti.Manifold.exponentialVariation_zero, TauCeti.Manifold.energy_def]
    have hspd : ∀ r : ℝ, ‖TauCeti.Manifold.curveVelocity (𝓡 (d - 1)) σ r‖ ^ 2 =
        dist z p ^ 2 := by
      intro r
      have hr_mem : r ∈ TauCeti.Manifold.geodesicInterval (𝓡 (d - 1)) M p v_σ := by
        simp [hgeod_univ]
      have h1 := TauCeti.Manifold.norm_curveVelocityWithin_maximalGeodesic
        (I := 𝓡 (d - 1)) (M := M) (p := p) (v := v_σ) (t := r) hr_mem
      rw [hgeod_univ, TauCeti.Manifold.curveVelocityWithin_univ, hv_σ_norm, dist_comm] at h1
      rw [h1]
    simp_rw [hspd]
    dsimp only [p]
    simp
  have hle_q : ∀ s : ℝ, dist z (γ s) ^ 2 / 2 ≤ q s := by
    intro s
    set h := s - t
    let F_h := TauCeti.Manifold.exponentialVariation (𝓡 (d - 1)) σ W h
    have hF_h_cmd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (d - 1)) ∞ F_h := fun r ↦
      (TauCeti.Manifold.contMDiffAt_exponentialVariation σ W (hW_cmd r)
        (by rw [hexp_univ]; exact mem_univ _)).comp r
        (contDiff_prodMk_right h).contMDiff.contMDiffAt
    have hcs := sps_dist_sq_le_two_mul_sub_mul_energy hF_h_cmd zero_le_one
    have hF0 : F_h 0 = γ s := by
      dsimp only [F_h]
      rw [TauCeti.Manifold.exponentialVariation_apply,
        riemannianExp_eq_of_mvfderiv_eq P hd β hβ hσ0 hW0_mvd h]
      have ht_mem : t ∈ TauCeti.Manifold.geodesicInterval (𝓡 (d - 1)) M m v := by simp [hgeod_univ]
      have hth_mem : t + h ∈ TauCeti.Manifold.geodesicInterval (𝓡 (d - 1)) M m v := by
        simp [hgeod_univ]
      have hexp_add : TauCeti.Manifold.riemannianExp (𝓡 (d - 1)) M p (h • w₀) = γ (t + h) := by
        dsimp only [p, w₀, γ]
        rw [← TauCeti.Manifold.curveVelocityWithin_univ, ← hgeod_univ m v,
          TauCeti.Manifold.riemannianExp_smul,
          ← TauCeti.Manifold.maximalGeodesic_add ht_mem hth_mem]
      have hth_eq : t + h = s := by dsimp only [h]; ring
      rw [hexp_add, hth_eq]
    have hF1 : F_h 1 = z := by
      dsimp only [F_h]
      rw [TauCeti.Manifold.exponentialVariation_apply, hW1_zero, smul_zero,
        TauCeti.Manifold.riemannianExp_zero, hσ1]
    rw [hF0, hF1, dist_comm (γ s) z, sub_zero, mul_one] at hcs
    rw [hq_def, hE_def]
    dsimp only [h]
    linarith
  have hq_diff : ∀ s : ℝ, DifferentiableAt ℝ q s := fun s ↦ by
    rw [hq_def]
    exact (hE_diff (s - t)).comp s (differentiableAt_id.sub (differentiableAt_const t))
  have hderiv_q : deriv q = fun s ↦ deriv E_var (s - t) := by
    funext s
    have hd_s : HasDerivAt ((E_var) ∘ fun r : ℝ ↦ r - t) (deriv E_var (s - t) * 1) s :=
      ((hE_diff (s - t)).hasDerivAt).comp s ((hasDerivAt_id' s).sub_const t)
    have hq_comp : q = (E_var) ∘ fun r : ℝ ↦ r - t := hq_def
    rw [hq_comp]
    simpa only [mul_one] using hd_s.deriv
  have hd2_q : HasDerivAt (deriv q)
      (TauCeti.Manifold.indexForm (𝓡 (d - 1)) σ W W 0 1) t := by
    rw [hderiv_q]
    have hd0 : HasDerivAt (deriv E_var)
        (TauCeti.Manifold.indexForm (𝓡 (d - 1)) σ W W 0 1) (t - t) := by
      simpa only [sub_self] using hd2_E
    have hd_at : HasDerivAt ((deriv E_var) ∘ fun s : ℝ ↦ s - t)
        (TauCeti.Manifold.indexForm (𝓡 (d - 1)) σ W W 0 1 * 1) t :=
      HasDerivAt.comp (h := fun s : ℝ ↦ s - t) t hd0 ((hasDerivAt_id' t).sub_const t)
    simpa only [Function.comp_def, mul_one] using hd_at
  exact ⟨q, hqt, Eventually.of_forall hle_q, Eventually.of_forall hq_diff, _, hd2_q, hindex_le⟩

/-- **Toponogov `CBB(0)` on `SmoothBoundary P hd β hβ`**:
for every full-dimensional compact convex $d$-polytope $P$ (`3 ≤ d`) and
$\beta > \beta_0(P)$, the smooth positively-curved hypersurface `SmoothBoundary P hd β hβ` is an
Alexandrov space of nonnegative curvature (`TauCeti.IsCBBZeroSpace`). -/
private theorem smoothBoundary_isCBBZeroSpace {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {β : ℝ} (hβ : smoothBetaThreshold P < β) :
    TauCeti.IsCBBZeroSpace (SmoothBoundary P hd β hβ) where
  toIsGeodesicSpace := TauCeti.Manifold.isGeodesicSpace_of_completeSpace (𝓡 (d - 1))
  le_dist_sq_of_dist_eq_half {x y m} hx hy z := by
    let M := SmoothBoundary P hd β hβ
    rcases eq_or_ne x y with rfl | hxy_ne
    · have hxm : x = m := dist_eq_zero.mp (by rw [hx, dist_self, zero_div])
      subst hxm
      simp [dist_self]
    have hL_pos : 0 < dist x y := dist_pos.mpr hxy_ne
    set L := dist x y
    have hexp_univ : ∀ q : M, TauCeti.Manifold.expDomain (𝓡 (d - 1)) M q = univ :=
      fun q ↦ TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := 𝓡 (d - 1)) q
    obtain ⟨v_x, hv_x_exp, hv_x_norm⟩ :=
      TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist (hexp_univ m) x
    obtain ⟨v_y, hv_y_exp, hv_y_norm⟩ :=
      TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist (hexp_univ m) y
    have hv_x_half : ‖v_x‖ = L / 2 := by rw [hv_x_norm, dist_comm, hx]
    have hv_y_half : ‖v_y‖ = L / 2 := by rw [hv_y_norm, hy]
    have hray : SameRay ℝ v_x (-v_y) := by
      by_contra hnot
      have hlt := TauCeti.Manifold.dist_riemannianExp_lt_norm_add_norm
        (by rw [hexp_univ m]; exact mem_univ v_x)
        (by rw [hexp_univ m]; exact mem_univ v_y) hnot
      rw [hv_x_exp, hv_y_exp, hv_x_half, hv_y_half] at hlt
      linarith
    have hv_opp : v_x = -v_y :=
      hray.eq_of_norm_eq (by rw [hv_x_half, norm_neg, hv_y_half])
    set γ := TauCeti.Manifold.maximalGeodesic (𝓡 (d - 1)) M m v_y
    have hγ_neg1 : γ (-1) = x := by
      dsimp only [γ]
      rw [← TauCeti.Manifold.riemannianExp_smul, neg_one_smul, ← hv_opp, hv_x_exp]
    have hγ_0 : γ 0 = m := TauCeti.Manifold.maximalGeodesic_zero m v_y
    have hγ_1 : γ 1 = y := by
      dsimp only [γ]
      rw [← TauCeti.Manifold.riemannianExp_smul, one_smul, hv_y_exp]
    have hγ_cont : Continuous γ := by
      have hγ_cmd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (d - 1)) ∞ γ := fun s ↦ by
        have heq : γ = fun r ↦ TauCeti.Manifold.riemannianExp (𝓡 (d - 1)) M m (r • v_y) :=
          funext fun r ↦ (TauCeti.Manifold.riemannianExp_smul m v_y r).symm
        rw [heq]
        exact (TauCeti.Manifold.contMDiffAt_riemannianExp (I := 𝓡 (d - 1)) (M := M)
          (by rw [hexp_univ m]; exact mem_univ (s • v_y))).comp s
          (contDiff_id.smul contDiff_const).contMDiff.contMDiffAt
      exact hγ_cmd.continuous
    let h_fn : ℝ → ℝ := fun s ↦ dist z (γ s) ^ 2 / 2
    have hh_cont : ContinuousOn h_fn (Icc (-1) 1) :=
      (((continuous_const.dist hγ_cont).pow 2).div_const 2).continuousOn
    have hconv := sps_convexOn_sub_of_local_upper_support (a := -1) (b := 1)
      (C := (L / 2) ^ 2) hh_cont fun t _ ↦ by
        obtain ⟨q, hqt, hle_q, hq_diff, D2, hd_q2, hD2_le⟩ :=
          exists_smoothBoundary_dist_sq_upper_support P hd β hβ m z v_y t
        rw [hv_y_half] at hD2_le
        exact ⟨q, hqt, hle_q, hq_diff, D2, hd_q2, hD2_le⟩
    have hmid := hconv.2 (left_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
      (right_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have h0_comb : (1 / 2 : ℝ) • (-1 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 0 := by norm_num
    rw [h0_comb] at hmid
    simp only [smul_eq_mul, h_fn, hγ_neg1, hγ_0, hγ_1] at hmid
    linarith

end SmoothBoundaryCBBZero

/-! ### 5. Hinge-Cosine Gromov–Hausdorff Limit `M_β → ∂P` & Non-Branching -/

section HingeLimitAndNonbranching

/-- One-leg comparison-cosine monotonicity in a `CBB(0)` space. -/
private theorem cbb_comparison_cosine_step {X : Type*} [MetricSpace X] [TauCeti.IsCBBZeroSpace X]
    {p a b : X} {γ : ℝ → X} (hγ : TauCeti.IsGeodesicSegment γ p a)
    (ha : 0 < dist p a) (hb : 0 < dist p b) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (dist p (γ r) ^ 2 + dist p b ^ 2 - dist (γ r) b ^ 2) / (2 * dist p (γ r) * dist p b) ≤
      (dist p a ^ 2 + dist p b ^ 2 - dist a b ^ 2) / (2 * dist p a * dist p b) := by
  have hr_mem : r ∈ Icc (0 : ℝ) 1 := ⟨hr0.le, hr1⟩
  have hpar : dist p (γ r) = r * dist p a := hγ.dist_source_apply hr_mem
  have hle := hγ.le_dist_sq b hr_mem
  rw [dist_comm b p, dist_comm b a, dist_comm b (γ r)] at hle
  have hnum := cbb_step_numerator_le r (dist p a) (dist p b) (dist a b) (dist (γ r) b) hle
  have hden_pos : 0 < 2 * dist p a * dist p b := by positivity
  calc (dist p (γ r) ^ 2 + dist p b ^ 2 - dist (γ r) b ^ 2) / (2 * dist p (γ r) * dist p b)
      = ((r * dist p a) ^ 2 + dist p b ^ 2 - dist (γ r) b ^ 2) /
          (r * (2 * dist p a * dist p b)) := by
        rw [hpar]
        ring
    _ ≤ (r * (dist p a ^ 2 + dist p b ^ 2 - dist a b ^ 2)) /
          (r * (2 * dist p a * dist p b)) :=
        div_le_div_of_nonneg_right hnum (mul_pos hr0 hden_pos).le
    _ = (dist p a ^ 2 + dist p b ^ 2 - dist a b ^ 2) / (2 * dist p a * dist p b) :=
        mul_div_mul_left _ _ hr0.ne'

/-- On any complete `CBB(0)` Riemannian manifold, the Riemannian inner product of unit radial
directions at `p` toward `a = exp_p v` and `b = exp_p w` is bounded above by the Euclidean
comparison cosine of triangle `(a, p, b)`. -/
private theorem cbb_inner_unit_le_comparison_cosine {n : ℕ} {M : Type*}
    [MetricSpace M] [ChartedSpace (EucN n) M] [CompactSpace M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) M] [TauCeti.IsCBBZeroSpace M]
    (p : M) {v w : TangentSpace (𝓡 n) p}
    (hv_min : ‖v‖ = dist p (TauCeti.Manifold.riemannianExp (𝓡 n) M p v))
    (hw_min : ‖w‖ = dist p (TauCeti.Manifold.riemannianExp (𝓡 n) M p w))
    (hv_pos : 0 < ‖v‖) (hw_pos : 0 < ‖w‖) :
    let a := TauCeti.Manifold.riemannianExp (𝓡 n) M p v
    let b := TauCeti.Manifold.riemannianExp (𝓡 n) M p w
    ⟪‖v‖⁻¹ • v, ‖w‖⁻¹ • w⟫ ≤
      (dist p a ^ 2 + dist p b ^ 2 - dist a b ^ 2) / (2 * dist p a * dist p b) := by
  intro a b
  let _ : IsManifold (𝓡 n) 1 M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  let _ : IsManifold (𝓡 n) 2 M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡 n) 1 (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)
  let _ : IsContMDiffRiemannianBundle (𝓡 n) 2 (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x) :=
    IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)
  set u := ‖v‖⁻¹ • v
  set u' := ‖w‖⁻¹ • w
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm (norm_pos_iff.mp hv_pos)
  have hu'_norm : ‖u'‖ = 1 := norm_smul_inv_norm (norm_pos_iff.mp hw_pos)
  set A := dist p a
  set B := dist p b
  have hvA : ‖v‖ = A := hv_min
  have hwB : ‖w‖ = B := hw_min
  have hA_pos : 0 < A := hvA ▸ hv_pos
  have hB_pos : 0 < B := hwB ▸ hw_pos
  set cos_ab := (A ^ 2 + B ^ 2 - dist a b ^ 2) / (2 * A * B)
  have hγ₁ : TauCeti.IsGeodesicSegment (TauCeti.Manifold.maximalGeodesic (𝓡 n) M p v) p a :=
    TauCeti.Manifold.isGeodesicSegment_maximalGeodesic hv_min.le
  have hγ₂ : TauCeti.IsGeodesicSegment (TauCeti.Manifold.maximalGeodesic (𝓡 n) M p w) p b :=
    TauCeti.Manifold.isGeodesicSegment_maximalGeodesic hw_min.le
  -- Suffices to show `(2 - (‖u' - u‖ + η) ^ 2) / 2 ≤ cos_ab` for every `η > 0`:
  suffices hη_all : ∀ η : ℝ, 0 < η → (2 - (‖u' - u‖ + η) ^ 2) / 2 ≤ cos_ab by
    have hlim : Tendsto (fun η : ℝ ↦ (2 - (‖u' - u‖ + η) ^ 2) / 2) (𝓝[>] 0)
        (𝓝 ((2 - (‖u' - u‖ + 0) ^ 2) / 2)) := by
      have h0 : Tendsto (fun η : ℝ ↦ η) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      exact ((tendsto_const_nhds.sub ((tendsto_const_nhds.add h0).pow 2)).div_const 2)
    have hle0 := le_of_tendsto hlim (eventually_nhdsWithin_of_forall hη_all)
    have hid : (2 - (‖u' - u‖ + 0) ^ 2) / 2 = ⟪u, u'⟫ := by
      rw [add_zero, norm_sub_sq_real, hu_norm, hu'_norm, real_inner_comm u' u]
      ring
    rwa [hid] at hle0
  intro η hη
  have hev := TauCeti.Manifold.eventually_edist_riemannianExp_smul_le (I := 𝓡 n) (M := M)
    p u u' hη
  have hIoc : Ioc (0 : ℝ) (min A B) ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT (lt_min hA_pos hB_pos)
  obtain ⟨t, ht_edist, ht_mem⟩ := (hev.and hIoc).exists
  have ht_pos : 0 < t := ht_mem.1
  have ht_le_A : t ≤ A := ht_mem.2.trans (min_le_left A B)
  have ht_le_B : t ≤ B := ht_mem.2.trans (min_le_right A B)
  have hchord : dist (TauCeti.Manifold.riemannianExp (𝓡 n) M p (t • u))
      (TauCeti.Manifold.riemannianExp (𝓡 n) M p (t • u')) ≤ t * (‖u' - u‖ + η) := by
    rw [dist_edist]
    have hnn : 0 ≤ t * (‖u' - u‖ + η) := mul_nonneg ht_pos.le (by positivity)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht_edist).trans_eq
      (ENNReal.toReal_ofReal hnn)
  set r₁ := t / A
  set r₂ := t / B
  have hr₁_pos : 0 < r₁ := div_pos ht_pos hA_pos
  have hr₁_le1 : r₁ ≤ 1 := (div_le_one hA_pos).mpr ht_le_A
  have hr₂_pos : 0 < r₂ := div_pos ht_pos hB_pos
  have hr₂_le1 : r₂ ≤ 1 := (div_le_one hB_pos).mpr ht_le_B
  have hpt₁ : TauCeti.Manifold.maximalGeodesic (𝓡 n) M p v r₁ =
      TauCeti.Manifold.riemannianExp (𝓡 n) M p (t • u) := by
    rw [← TauCeti.Manifold.riemannianExp_smul]
    congr 1
    dsimp only [r₁, u]
    rw [← hvA, div_eq_mul_inv, mul_smul]
  have hpt₂ : TauCeti.Manifold.maximalGeodesic (𝓡 n) M p w r₂ =
      TauCeti.Manifold.riemannianExp (𝓡 n) M p (t • u') := by
    rw [← TauCeti.Manifold.riemannianExp_smul]
    congr 1
    dsimp only [r₂, u']
    rw [← hwB, div_eq_mul_inv, mul_smul]
  have hd_pt₁ : dist p (TauCeti.Manifold.maximalGeodesic (𝓡 n) M p v r₁) = t := by
    rw [hγ₁.dist_source_apply ⟨hr₁_pos.le, hr₁_le1⟩]
    exact div_mul_cancel₀ t hA_pos.ne'
  have hd_pt₂ : dist p (TauCeti.Manifold.maximalGeodesic (𝓡 n) M p w r₂) = t := by
    rw [hγ₂.dist_source_apply ⟨hr₂_pos.le, hr₂_le1⟩]
    exact div_mul_cancel₀ t hB_pos.ne'
  have hstep1 := cbb_comparison_cosine_step hγ₁ hA_pos hB_pos hr₁_pos hr₁_le1
  have hstep2 := cbb_comparison_cosine_step hγ₂ hB_pos (hd_pt₁ ▸ ht_pos) hr₂_pos hr₂_le1
  have hsymm_mid :
      (dist p b ^ 2 + dist p (TauCeti.Manifold.maximalGeodesic (𝓡 n) M p v r₁) ^ 2 -
          dist b (TauCeti.Manifold.maximalGeodesic (𝓡 n) M p v r₁) ^ 2) /
        (2 * dist p b * dist p (TauCeti.Manifold.maximalGeodesic (𝓡 n) M p v r₁)) =
      (dist p (TauCeti.Manifold.maximalGeodesic (𝓡 n) M p v r₁) ^ 2 + dist p b ^ 2 -
          dist (TauCeti.Manifold.maximalGeodesic (𝓡 n) M p v r₁) b ^ 2) /
        (2 * dist p (TauCeti.Manifold.maximalGeodesic (𝓡 n) M p v r₁) * dist p b) := by
    rw [dist_comm b]
    ring
  have hcomb : (t ^ 2 + t ^ 2 -
        dist (TauCeti.Manifold.riemannianExp (𝓡 n) M p (t • u))
          (TauCeti.Manifold.riemannianExp (𝓡 n) M p (t • u')) ^ 2) /
      (2 * t * t) ≤ cos_ab := by
    have hlhs_eq :
        (dist p (TauCeti.Manifold.maximalGeodesic (𝓡 n) M p w r₂) ^ 2 +
            dist p (TauCeti.Manifold.maximalGeodesic (𝓡 n) M p v r₁) ^ 2 -
            dist (TauCeti.Manifold.maximalGeodesic (𝓡 n) M p w r₂)
              (TauCeti.Manifold.maximalGeodesic (𝓡 n) M p v r₁) ^ 2) /
          (2 * dist p (TauCeti.Manifold.maximalGeodesic (𝓡 n) M p w r₂) *
            dist p (TauCeti.Manifold.maximalGeodesic (𝓡 n) M p v r₁)) =
        (t ^ 2 + t ^ 2 -
          dist (TauCeti.Manifold.riemannianExp (𝓡 n) M p (t • u))
            (TauCeti.Manifold.riemannianExp (𝓡 n) M p (t • u')) ^ 2) /
          (2 * t * t) := by
      rw [hd_pt₁, hd_pt₂, hpt₁, hpt₂, dist_comm]
    rw [← hlhs_eq]
    exact hstep2.trans (hsymm_mid.trans_le hstep1)
  have hchord_sq :
      dist (TauCeti.Manifold.riemannianExp (𝓡 n) M p (t • u))
        (TauCeti.Manifold.riemannianExp (𝓡 n) M p (t • u')) ^ 2 ≤
        t ^ 2 * (‖u' - u‖ + η) ^ 2 := by
    have h1 := pow_le_pow_left₀ dist_nonneg hchord 2
    rwa [mul_pow] at h1
  calc (2 - (‖u' - u‖ + η) ^ 2) / 2
      = (t ^ 2 + t ^ 2 - t ^ 2 * (‖u' - u‖ + η) ^ 2) / (2 * t * t) := by
        field_simp [ht_pos.ne']
        ring
    _ ≤ (t ^ 2 + t ^ 2 -
          dist (TauCeti.Manifold.riemannianExp (𝓡 n) M p (t • u))
            (TauCeti.Manifold.riemannianExp (𝓡 n) M p (t • u')) ^ 2) /
          (2 * t * t) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ cos_ab := hcomb

/-- Three-ray hinge comparison inequality on `SmoothBoundary P hd β hβ`: for any `p` distinct from
`x, y, z`, `-√(2 + 2 * cos_cmp(x, p, y)) ≤ cos_cmp(x, p, z) + cos_cmp(y, p, z)`. -/
private theorem smoothBoundary_three_hinge_cosine_ineq {d : ℕ} (P : ConvexPolytope d)
    (hd : 3 ≤ d) {β : ℝ} (hβ : smoothBetaThreshold P < β)
    {p x y z : SmoothBoundary P hd β hβ}
    (hpx : 0 < dist p x) (hpy : 0 < dist p y) (hpz : 0 < dist p z) :
    -Real.sqrt (2 + 2 * ((dist p x ^ 2 + dist p y ^ 2 - dist x y ^ 2) /
        (2 * dist p x * dist p y))) ≤
      (dist p x ^ 2 + dist p z ^ 2 - dist x z ^ 2) / (2 * dist p x * dist p z) +
        (dist p y ^ 2 + dist p z ^ 2 - dist y z ^ 2) / (2 * dist p y * dist p z) := by
  let _ : TauCeti.IsCBBZeroSpace (SmoothBoundary P hd β hβ) :=
    smoothBoundary_isCBBZeroSpace P hd hβ
  let M := SmoothBoundary P hd β hβ
  have hexp_univ : TauCeti.Manifold.expDomain (𝓡 (d - 1)) M p = univ :=
    TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := 𝓡 (d - 1)) p
  obtain ⟨v_x, hv_x_exp, hv_x_norm⟩ :=
    TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist hexp_univ x
  obtain ⟨v_y, hv_y_exp, hv_y_norm⟩ :=
    TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist hexp_univ y
  obtain ⟨v_z, hv_z_exp, hv_z_norm⟩ :=
    TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist hexp_univ z
  have hvx_pos : 0 < ‖v_x‖ := hv_x_norm.symm ▸ hpx
  have hvy_pos : 0 < ‖v_y‖ := hv_y_norm.symm ▸ hpy
  have hvz_pos : 0 < ‖v_z‖ := hv_z_norm.symm ▸ hpz
  have hc_xy := cbb_inner_unit_le_comparison_cosine p
    (hv_x_exp.symm ▸ hv_x_norm) (hv_y_exp.symm ▸ hv_y_norm) hvx_pos hvy_pos
  have hc_xz := cbb_inner_unit_le_comparison_cosine p
    (hv_x_exp.symm ▸ hv_x_norm) (hv_z_exp.symm ▸ hv_z_norm) hvx_pos hvz_pos
  have hc_yz := cbb_inner_unit_le_comparison_cosine p
    (hv_y_exp.symm ▸ hv_y_norm) (hv_z_exp.symm ▸ hv_z_norm) hvy_pos hvz_pos
  dsimp only at hc_xy hc_xz hc_yz
  rw [hv_x_exp, hv_y_exp] at hc_xy
  rw [hv_x_exp, hv_z_exp] at hc_xz
  rw [hv_y_exp, hv_z_exp] at hc_yz
  set u_x := ‖v_x‖⁻¹ • v_x
  set u_y := ‖v_y‖⁻¹ • v_y
  set u_z := ‖v_z‖⁻¹ • v_z
  have hux_n : ‖u_x‖ = 1 := norm_smul_inv_norm (norm_pos_iff.mp hvx_pos)
  have huy_n : ‖u_y‖ = 1 := norm_smul_inv_norm (norm_pos_iff.mp hvy_pos)
  have huz_n : ‖u_z‖ = 1 := norm_smul_inv_norm (norm_pos_iff.mp hvz_pos)
  have hsum_norm_sq : ‖u_x + u_y‖ ^ 2 = 2 + 2 * ⟪u_x, u_y⟫ := by
    rw [norm_add_sq_real, hux_n, huy_n]
    ring
  have hcs : |⟪u_x + u_y, u_z⟫| ≤ Real.sqrt (2 + 2 * ⟪u_x, u_y⟫) := by
    calc |⟪u_x + u_y, u_z⟫|
        ≤ ‖u_x + u_y‖ * ‖u_z‖ := abs_real_inner_le_norm _ _
      _ = Real.sqrt (‖u_x + u_y‖ ^ 2) * 1 := by
          rw [Real.sqrt_sq (norm_nonneg _), huz_n]
      _ = Real.sqrt (2 + 2 * ⟪u_x, u_y⟫) := by rw [mul_one, hsum_norm_sq]
  have hlow_inner : -Real.sqrt (2 + 2 * ⟪u_x, u_y⟫) ≤ ⟪u_x, u_z⟫ + ⟪u_y, u_z⟫ := by
    have h1 := (abs_le.mp hcs).1
    rwa [inner_add_left] at h1
  have hsqrt_mono : Real.sqrt (2 + 2 * ⟪u_x, u_y⟫) ≤
      Real.sqrt (2 + 2 * ((dist p x ^ 2 + dist p y ^ 2 - dist x y ^ 2) /
        (2 * dist p x * dist p y))) :=
    Real.sqrt_le_sqrt (by linarith)
  linarith

/-- **Buyalo's Theorem (`thm_boundary_isCBBZeroSpace`, `thm:boundary-alexandrov-cd`)**:
for every full-dimensional compact convex $d$-polytope `P` (`3 ≤ d`), the intrinsic boundary metric
space `BoundaryPoint P` is a `CBB(0)` Alexandrov space of curvature at least `0`. -/
theorem thm_boundary_isCBBZeroSpace {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) :
    TauCeti.IsCBBZeroSpace (BoundaryPoint P) where
  toIsGeodesicSpace := (thm_boundary_geodesic_proper P (by omega)).2.2.1
  le_dist_sq_of_dist_eq_half {x y m} hx hy z := by
    have hd2 : 2 ≤ d := by omega
    rcases eq_or_ne x y with rfl | hxy_ne
    · have hxm : x = m := dist_eq_zero.mp (by rw [hx, dist_self, zero_div])
      subst hxm
      simp [dist_self]
    rcases eq_or_ne m z with rfl | hmz_ne
    · rw [dist_comm m x, hx, hy, dist_self]
      have hzero : ((dist x y / 2) ^ 2 + (dist x y / 2) ^ 2) / 2 - dist x y ^ 2 / 4 = 0 := by ring
      linarith
    have hL_pos : 0 < dist x y := dist_pos.mpr hxy_ne
    have hrz_pos : 0 < dist m z := dist_pos.mpr hmz_ne
    let L := dist x y
    let rz := dist m z
    -- Lift `m, x, y, z` along `(polytopeRadialHomeomorph P hd2).symm` and pass `β_k → ∞`:
    let Φ_inv := (polytopeRadialHomeomorph P hd2).symm
    let u_m := Φ_inv m
    let u_x := Φ_inv x
    let u_y := Φ_inv y
    let u_z := Φ_inv z
    obtain ⟨δ_err, hδ_tendsto, _, hδ_bound⟩ :=
      exists_tendsto_zero_abs_smoothDist_sub_boundaryDist_le P hd
    let β_seq : ℕ → ℝ := fun k ↦ smoothBetaThreshold P + (k : ℝ) + 1
    have hβ_gt : ∀ k : ℕ, smoothBetaThreshold P < β_seq k := fun k ↦ by
      dsimp only [β_seq]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hβ_atTop : Tendsto β_seq atTop atTop := by
      have h1 : Tendsto (fun k : ℕ ↦ (smoothBetaThreshold P + 1) + (k : ℝ)) atTop atTop :=
        tendsto_atTop_add_const_left atTop (smoothBetaThreshold P + 1) tendsto_natCast_atTop_atTop
      exact h1.congr fun k ↦ by dsimp only [β_seq]; ring
    have hδ_seq : Tendsto (fun k ↦ δ_err (β_seq k)) atTop (𝓝 0) :=
      hδ_tendsto.comp hβ_atTop
    have htend_pair : ∀ a b : BoundaryPoint P,
        Tendsto (fun k : ℕ ↦ dist (smoothBoundaryMap P hd (β_seq k) (hβ_gt k) (Φ_inv a))
          (smoothBoundaryMap P hd (β_seq k) (hβ_gt k) (Φ_inv b))) atTop (𝓝 (dist a b)) := by
      intro a b
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hδ_seq
      rw [Real.norm_eq_abs]
      simpa only [Φ_inv, Homeomorph.apply_symm_apply] using
        hδ_bound (β_seq k) (hβ_gt k) (Φ_inv a) (Φ_inv b)
    have ht_mx : Tendsto (fun k ↦ dist (smoothBoundaryMap P hd (β_seq k) (hβ_gt k) u_m)
        (smoothBoundaryMap P hd (β_seq k) (hβ_gt k) u_x)) atTop (𝓝 (L / 2)) := by
      simpa only [dist_comm m x, hx] using htend_pair m x
    have ht_my : Tendsto (fun k ↦ dist (smoothBoundaryMap P hd (β_seq k) (hβ_gt k) u_m)
        (smoothBoundaryMap P hd (β_seq k) (hβ_gt k) u_y)) atTop (𝓝 (L / 2)) := by
      simpa only [hy] using htend_pair m y
    have ht_mz : Tendsto (fun k ↦ dist (smoothBoundaryMap P hd (β_seq k) (hβ_gt k) u_m)
        (smoothBoundaryMap P hd (β_seq k) (hβ_gt k) u_z)) atTop (𝓝 rz) :=
      htend_pair m z
    have ht_xy := htend_pair x y
    have ht_xz := htend_pair x z
    have ht_yz := htend_pair y z
    let c_xy : ℕ → ℝ := fun k ↦
      let p_k := smoothBoundaryMap P hd (β_seq k) (hβ_gt k) u_m
      let x_k := smoothBoundaryMap P hd (β_seq k) (hβ_gt k) u_x
      let y_k := smoothBoundaryMap P hd (β_seq k) (hβ_gt k) u_y
      (dist p_k x_k ^ 2 + dist p_k y_k ^ 2 - dist x_k y_k ^ 2) /
        (2 * dist p_k x_k * dist p_k y_k)
    let c_xz : ℕ → ℝ := fun k ↦
      let p_k := smoothBoundaryMap P hd (β_seq k) (hβ_gt k) u_m
      let x_k := smoothBoundaryMap P hd (β_seq k) (hβ_gt k) u_x
      let z_k := smoothBoundaryMap P hd (β_seq k) (hβ_gt k) u_z
      (dist p_k x_k ^ 2 + dist p_k z_k ^ 2 - dist x_k z_k ^ 2) /
        (2 * dist p_k x_k * dist p_k z_k)
    let c_yz : ℕ → ℝ := fun k ↦
      let p_k := smoothBoundaryMap P hd (β_seq k) (hβ_gt k) u_m
      let y_k := smoothBoundaryMap P hd (β_seq k) (hβ_gt k) u_y
      let z_k := smoothBoundaryMap P hd (β_seq k) (hβ_gt k) u_z
      (dist p_k y_k ^ 2 + dist p_k z_k ^ 2 - dist y_k z_k ^ 2) /
        (2 * dist p_k y_k * dist p_k z_k)
    have ht_cxy : Tendsto c_xy atTop (𝓝 (-1)) := by
      have hden_ne : 2 * (L / 2) * (L / 2) ≠ 0 := by positivity
      have hraw := (((ht_mx.pow 2).add (ht_my.pow 2)).sub (ht_xy.pow 2)).div
        ((tendsto_const_nhds.mul ht_mx).mul ht_my) hden_ne
      have hL_ne : L ≠ 0 := hL_pos.ne'
      have hval : ((L / 2) ^ 2 + (L / 2) ^ 2 - dist x y ^ 2) / (2 * (L / 2) * (L / 2)) = -1 := by
        change ((L / 2) ^ 2 + (L / 2) ^ 2 - L ^ 2) / (2 * (L / 2) * (L / 2)) = -1
        field_simp [hL_ne]
        ring
      rwa [hval] at hraw
    have ht_cxz : Tendsto c_xz atTop
        (𝓝 ((L ^ 2 / 4 + rz ^ 2 - dist x z ^ 2) / (L * rz))) := by
      have hden_ne : 2 * (L / 2) * rz ≠ 0 := by positivity
      have hraw := (((ht_mx.pow 2).add (ht_mz.pow 2)).sub (ht_xz.pow 2)).div
        ((tendsto_const_nhds.mul ht_mx).mul ht_mz) hden_ne
      have hval : ((L / 2) ^ 2 + rz ^ 2 - dist x z ^ 2) / (2 * (L / 2) * rz) =
          (L ^ 2 / 4 + rz ^ 2 - dist x z ^ 2) / (L * rz) := by ring
      rwa [hval] at hraw
    have ht_cyz : Tendsto c_yz atTop
        (𝓝 ((L ^ 2 / 4 + rz ^ 2 - dist y z ^ 2) / (L * rz))) := by
      have hden_ne : 2 * (L / 2) * rz ≠ 0 := by positivity
      have hraw := (((ht_my.pow 2).add (ht_mz.pow 2)).sub (ht_yz.pow 2)).div
        ((tendsto_const_nhds.mul ht_my).mul ht_mz) hden_ne
      have hval : ((L / 2) ^ 2 + rz ^ 2 - dist y z ^ 2) / (2 * (L / 2) * rz) =
          (L ^ 2 / 4 + rz ^ 2 - dist y z ^ 2) / (L * rz) := by ring
      rwa [hval] at hraw
    have ht_lhs : Tendsto (fun k ↦ -Real.sqrt (2 + 2 * c_xy k)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ 2 + 2 * c_xy k) atTop (𝓝 (2 + 2 * (-1))) :=
        tendsto_const_nhds.add (ht_cxy.const_mul 2)
      have h2 : (2 : ℝ) + 2 * (-1) = 0 := by ring
      rw [h2] at h1
      simpa using h1.sqrt.neg
    have hev_ineq : ∀ᶠ k in atTop, -Real.sqrt (2 + 2 * c_xy k) ≤ c_xz k + c_yz k := by
      filter_upwards [ht_mx.eventually (lt_mem_nhds (half_pos hL_pos)),
        ht_my.eventually (lt_mem_nhds (half_pos hL_pos)),
        ht_mz.eventually (lt_mem_nhds hrz_pos)] with k hkx hky hkz
      exact smoothBoundary_three_hinge_cosine_ineq P hd (hβ_gt k) hkx hky hkz
    have hlim_ge0 := le_of_tendsto_of_tendsto ht_lhs (ht_cxz.add ht_cyz) hev_ineq
    have hres := cbb_limit_midpoint_ineq L rz (dist x z) (dist y z) hL_pos hrz_pos hlim_ge0
    rwa [dist_comm z x, dist_comm z y, dist_comm z m]

/-- Every `CBB(0)` metric space has globally non-branching constant-speed geodesics. -/
private theorem isNonbranchingGeodesics_of_isCBBZeroSpace {X : Type*} [MetricSpace X]
    [TauCeti.IsCBBZeroSpace X] :
    (TauCeti.geodesicPaths X).IsNonbranchingGeodesics := by
  rw [Set.isNonbranchingGeodesics_iff]
  refine ⟨Subset.rfl, fun γ₁ hγ₁ γ₂ hγ₂ ⟨t₀, ht₀_pos, hagree⟩ ↦ ?_⟩
  have h0 : γ₁ 0 = γ₂ 0 := hagree 0 (unitInterval.nonneg t₀)
  have ht₀_eq : γ₁ t₀ = γ₂ t₀ := hagree t₀ le_rfl
  have hseg₁ := TauCeti.mem_geodesicPaths_iff_isGeodesicSegment.mp hγ₁
  have hseg₂ : TauCeti.IsGeodesicSegment (IccExtend zero_le_one γ₂) (γ₁ 0) (γ₂ 1) := by
    rw [h0]
    exact TauCeti.mem_geodesicPaths_iff_isGeodesicSegment.mp hγ₂
  have heq_right := hseg₁.eqOn_of_apply_eq hseg₂ ⟨ht₀_pos, t₀.2.2⟩
    (by simpa only [IccExtend_val] using ht₀_eq)
  ext s
  rcases le_or_gt s t₀ with hle | hgt
  · exact hagree s hle
  · simpa only [IccExtend_val] using heq_right ⟨hgt.le, s.2.2⟩

/-- **Global Geodesic Non-Branching on Polytope Boundaries**
(`thm_boundary_isNonbranchingGeodesics`): for every full-dimensional compact convex $d$-polytope
`P` (`3 ≤ d`), the full family of constant-speed geodesics
`TauCeti.geodesicPaths (BoundaryPoint P)` is non-branching. -/
theorem thm_boundary_isNonbranchingGeodesics {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) :
    (TauCeti.geodesicPaths (BoundaryPoint P)).IsNonbranchingGeodesics := by
  let _ : TauCeti.IsCBBZeroSpace (BoundaryPoint P) := thm_boundary_isCBBZeroSpace P hd
  exact isNonbranchingGeodesics_of_isCBBZeroSpace

/-- **Essential Non-Branching of Polytope Boundaries (`thm_boundary_essentiallyNonbranching`)**:
for every full-dimensional compact convex $d$-polytope `P` (`3 ≤ d`), the intrinsic boundary
metric-measure space `BoundaryPolytopeMMS P` is unconditionally essentially non-branching in the
sense of Cavalletti–Mondino (`TauCeti.MetricMeasureSpace.EssentiallyNonbranching`). -/
theorem thm_boundary_essentiallyNonbranching {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) :
    (BoundaryPolytopeMMS P).EssentiallyNonbranching :=
  TauCeti.MetricMeasureSpace.essentiallyNonbranching_of_isNonbranchingGeodesics
    (BoundaryPolytopeMMS P) (thm_boundary_isNonbranchingGeodesics P hd)

end HingeLimitAndNonbranching

end RoughRicciPolytopes

end
