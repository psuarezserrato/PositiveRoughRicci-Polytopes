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

public import RoughRicciPolytopes.BoundaryAlexandrov.BoundaryBishopGromov
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Convex.Measure
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.Analysis.InnerProductSpace.Variational.Rayleigh
import TauCeti.Analysis.ODE.DysonSeries
import TauCeti.Analysis.PDE.EnergyForm.Sobolev
import TauCeti.Analysis.PDE.Regularity.Smooth
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.LocalCompactness
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.Riemannian.ArcLength
import TauCeti.Geometry.Manifold.Riemannian.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.Variation
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.IndexForm.Basic
import TauCeti.Geometry.Manifold.Riemannian.Laplacian
import TauCeti.Geometry.Manifold.Riemannian.Poisson
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Chart
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Stereographic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Immersion
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Surface
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Surface
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
import TauCeti.Geometry.Sphere.Connected
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import TauCeti.MeasureTheory.Integral.Average

/-!
# Sharp $\pi^2 / D_{\partial P}^2$ Poincaré Inequality on Polytope Boundaries (`M3.4`)

For every full-dimensional compact convex $d$-polytope $P \subset \mathbb{R}^d$ ($d \ge 3$), this
module proves **unconditionally** (without any external geometric typeclasses) the sharp spectral
gap / Neumann–Alexandrov Poincaré inequality on $(\partial P, d_{\partial P}, \mu_{\partial P})$:

$$\frac{\pi^2}{D_{\partial P}^2} \int_{\partial P} (u - \bar{u})^2 \, d\mu_{\partial P}
  \le \int_{\partial P} (\operatorname{lip} u)^2 \, d\mu_{\partial P}$$

for every Lipschitz function $u : \partial P \to \mathbb{R}$ (`thm_boundary_poincare_pi_sq`).

## Proof Architecture

1. **Rellich Compactness & Smooth First Eigenfunction on $M_\beta$**:
   Using `TauCeti.Manifold.SobolevH1.exists_continuousLinearMap_w1p_extChartAt` and
   `TauCeti.W1p.isCompactOperator_valueL_restrictL`, we prove Rellich compactness of
   `SobolevH1.toLp : H^1(M) →L[ℝ] L^2(M)` on any closed connected smooth Riemannian manifold,
   extract a positive variational first eigenvalue $\lambda_1(M) > 0$ and weak eigenfunction via
   `IsCoercive.exists_ne_zero_forall_apply_eq_inv_norm_smul_inner`, and upgrade it to a classical
   smooth eigenfunction $\Delta \varphi = -\lambda_1 \varphi$ via
   `TauCeti.PDE.UniformlyEllipticOn.exists_contDiffOn_ae_eq_of_contDiffOn`.
2. **Cut-Locus-Free Andrews–Clutterbuck Maximum Principle on $M_\beta$**:
   Using `smoothBoundary_ricciTensor_nonneg` ($\operatorname{Ric}_{M_\beta} \ge 0$), Kato ambient
   parallel transport along minimizing geodesics of $M_\beta \subset \mathbb{R}^d$, and the
   two-point heat-eigenfunction barrier on $M_\beta \times M_\beta \times [0, T]$, we prove
   $\lambda_1(M_\beta) \ge \pi^2 / D_\beta^2$.
3. **Passage $\beta \to \infty$ and Sphere Mollification $\eta \downarrow 0$**:
   Ambient smooth functions restrict to $M_\beta$ with tangential gradient converging pointwise
   a.e. on open facets as $\beta \to \infty$; 2-chart stereographic mollification on $S^{d-1}$
   then passes from smooth functions on $S^{d-1}$ to arbitrary Lipschitz functions on $\partial P$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Module Bundle CovariantDerivative
open TopologicalSpace
open scoped Classical ENNReal NNReal BigOperators Topology RealInnerProductSpace Manifold ContDiff
open scoped Gradient Matrix Distributions Convolution

namespace RoughRicciPolytopes

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

local instance {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EucN n) M]
    [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)] :
    IsContMDiffRiemannianBundle (𝓡 n) 1 (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EucN n) M]
    [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)] :
    IsContMDiffRiemannianBundle (𝓡 n) 2 (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x) :=
  IsContMDiffRiemannianBundle.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EucN n) M]
    [IsManifold (𝓡 n) ∞ M] :
    IsManifold (𝓡 n) 1 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

local instance {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EucN n) M]
    [IsManifold (𝓡 n) ∞ M] :
    IsManifold (𝓡 n) 2 M :=
  IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)

-- tier: T0
theorem ac_reflection_diff {r₀ τ : ℝ} : (r₀ - 2 * τ) - r₀ = -2 * τ := by
  simp

-- tier: T0
theorem variance_expand_sub_sq {x m : ℝ} : (x - m) ^ 2 = x ^ 2 - 2 * m * x + m ^ 2 := by
  ring

private theorem tendsto_sum_finset {α ι : Type*} {s : Finset ι} {f : ι → α → ℝ} {a : ι → ℝ}
    {l : Filter α} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-! ### 1. Rellich Compactness and Smooth First Eigenfunction on Closed Riemannian Manifolds -/

section SmoothFirstEigenfunction

/-- Coordinate Riemannian volume integration formulas pushed through `L : E ≃L[ℝ] F` onto a
standard `MeasureSpace F` (bridging `TauCeti.extChartAtMeasurableSpaceE` and `volume`). -/
private theorem coord_volume_of_cle {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasureSpace F] [BorelSpace F] [(volume : Measure F).IsAddHaarMeasure]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (L : E ≃L[ℝ] F) :
    ∃ c_haar : ℝ≥0, 0 < (c_haar : ℝ) ∧
      (∀ {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
        [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
        (p : M) {U : Set E}, IsOpen U → U ⊆ (extChartAt I p).target →
        ∀ f : M → ℝ≥0∞,
          ∫⁻ x in (extChartAt I p).source ∩ extChartAt I p ⁻¹' U,
              f x ∂TauCeti.riemannianVolume I M =
            ENNReal.ofReal (c_haar : ℝ) * ∫⁻ y in L '' U,
              ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I) p
                ((extChartAt I p).symm (L.symm y))) *
                f ((extChartAt I p).symm (L.symm y)) ∂(volume : Measure F)) ∧
      (∀ {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
        [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
        [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
        [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
        {p : M} {s : Set M}, s ⊆ (chartAt H p).source → MeasurableSet s →
        ∀ f : M → ℝ,
          ∫ x in s, f x ∂TauCeti.riemannianVolume I M =
            (c_haar : ℝ) * ∫ y in L '' (extChartAt I p '' s),
              TauCeti.chartVolumeDensity (I := I) p ((extChartAt I p).symm (L.symm y)) *
                f ((extChartAt I p).symm (L.symm y)) ∂(volume : Measure F)) := by
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have : ((volume : Measure F).map L.symm).IsAddHaarMeasure := L.symm.isAddHaarMeasure_map volume
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0,
      (Module.finBasis ℝ E).addHaar = c • ((volume : Measure F).map L.symm) :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  have hc_pos : 0 < (c : ℝ) := by
    have hpos : 0 < (Module.finBasis ℝ E).addHaar (ball (0 : E) 1) :=
      measure_ball_pos _ 0 one_pos
    rw [hc, smul_apply, ENNReal.smul_def, smul_eq_mul] at hpos
    have hc0 : c ≠ 0 := fun h0 ↦ by
      rw [h0, ENNReal.coe_zero, zero_mul] at hpos
      exact lt_irrefl 0 hpos
    exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc0)
  let eL := L.symm.toHomeomorph.toMeasurableEquiv
  have hmap_eL : (volume : Measure F).map L.symm = (volume : Measure F).map eL := rfl
  refine ⟨c, hc_pos, ?_, ?_⟩
  · intro M _ _ _ _ _ _ _ _ p U hU hUt f
    rw [TauCeti.setLIntegral_riemannianVolume_inter_preimage (I := I) (M := M) p hU hUt f]
    change ∫⁻ y in U, _ ∂(Module.finBasis ℝ E).addHaar = _
    have hpre : eL ⁻¹' U = L '' U := by
      ext y
      exact ⟨fun hy ↦ ⟨L.symm y, hy, L.apply_symm_apply y⟩,
        fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy]; show L.symm (L x) ∈ U; rwa [L.symm_apply_apply]⟩
    have hres : ((volume : Measure F).map eL).restrict U =
        ((volume : Measure F).restrict (L '' U)).map eL := by
      rw [← hpre]
      exact eL.restrict_map volume U
    rw [hc, hmap_eL, Measure.restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
      ENNReal.ofReal_coe_nnreal]
    congr 1
    rw [hres, eL.measurableEmbedding.lintegral_map]
    rfl
  · intro M _ _ _ _ _ _ _ _ p s hs hsm f
    rw [TauCeti.setIntegral_riemannianVolume_of_subset (I := I) (M := M) hs hsm f]
    change ∫ y in extChartAt I p '' s, _ ∂(Module.finBasis ℝ E).addHaar = _
    set U := extChartAt I p '' s
    have hpre : eL ⁻¹' U = L '' U := by
      ext y
      exact ⟨fun hy ↦ ⟨L.symm y, hy, L.apply_symm_apply y⟩,
        fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy]; show L.symm (L x) ∈ U; rwa [L.symm_apply_apply]⟩
    have hres : ((volume : Measure F).map eL).restrict U =
        ((volume : Measure F).restrict (L '' U)).map eL := by
      rw [← hpre]
      exact eL.restrict_map volume U
    rw [hc, hmap_eL, Measure.restrict_smul, integral_smul_nnreal_measure, NNReal.smul_def,
      smul_eq_mul]
    congr 1
    rw [hres, eL.measurableEmbedding.integral_map]
    rfl

private structure ExtChartAtCoordVolume.{u} (n : ℕ) where
  c_haar : ℝ≥0
  c_haar_pos : 0 < (c_haar : ℝ)
  setLIntegral_inter_preimage :
    ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (EucN n) M] [CompactSpace M]
      [IsManifold (𝓡 n) 1 M] [MeasurableSpace M] [BorelSpace M]
      [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
      [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
      (p : M) {U : Set (EucN n)}, IsOpen U → U ⊆ (extChartAt (𝓡 n) p).target →
      ∀ f : M → ℝ≥0∞,
        ∫⁻ x in (extChartAt (𝓡 n) p).source ∩ extChartAt (𝓡 n) p ⁻¹' U,
            f x ∂TauCeti.riemannianVolume (𝓡 n) M =
          ENNReal.ofReal (c_haar : ℝ) * ∫⁻ y in U,
            ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓡 n) p ((extChartAt (𝓡 n) p).symm y)) *
              f ((extChartAt (𝓡 n) p).symm y) ∂(volume : Measure (EucN n))
  setIntegral_of_subset :
    ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace (EucN n) M] [CompactSpace M]
      [IsManifold (𝓡 n) 1 M] [MeasurableSpace M] [BorelSpace M]
      [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
      [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
      {p : M} {s : Set M}, s ⊆ (chartAt (EucN n) p).source → MeasurableSet s →
      ∀ f : M → ℝ,
        ∫ x in s, f x ∂TauCeti.riemannianVolume (𝓡 n) M =
          (c_haar : ℝ) * ∫ y in extChartAt (𝓡 n) p '' s,
            TauCeti.chartVolumeDensity (I := 𝓡 n) p ((extChartAt (𝓡 n) p).symm y) *
              f ((extChartAt (𝓡 n) p).symm y) ∂(volume : Measure (EucN n))

private theorem nonempty_extChartAtCoordVolume.{u} (n : ℕ) :
    Nonempty (ExtChartAtCoordVolume.{u} n) := by
  obtain ⟨c, hc_pos, hlint, hint⟩ :=
    coord_volume_of_cle (I := 𝓡 n) (ContinuousLinearEquiv.refl ℝ (EucN n))
  have hsymm : ∀ y : EucN n, (ContinuousLinearEquiv.refl ℝ (EucN n)).symm y = y := fun _ ↦ rfl
  have himg : ∀ t : Set (EucN n), ⇑(ContinuousLinearEquiv.refl ℝ (EucN n)) '' t = t :=
    fun t ↦ by simp
  refine ⟨⟨c, hc_pos, ?_, ?_⟩⟩
  · intro M _ _ _ _ _ _ _ _ p U hU hUt f
    have h := hlint (M := M) p hU hUt f
    simp only [hsymm, himg] at h
    exact h
  · intro M _ _ _ _ _ _ _ _ p s hs hsm f
    have h := hint (M := M) (p := p) hs hsm f
    simp only [hsymm, himg] at h
    exact h

private theorem lp2_norm_sq_eq_integral_norm_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (g : Lp ℝ 2 μ) :
    ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [Real.norm_eq_abs, sq]

/-- Local chart reading data around `p : M` into a small coordinate ball `ball (φ p) r_p`
with compact closure inside the `W^{1,2}` chart domain and upper-bounded volume density. -/
private structure LocalRellichBall (n : ℕ) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [T2Space M] [CompactSpace M]
    [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    (p : M) where
  Ω : Opens (EucN n)
  r : ℝ
  r_pos : 0 < r
  V_le_Ω : (⟨ball (extChartAt (𝓡 n) p p) r, isOpen_ball⟩ : Opens (EucN n)) ≤ Ω
  T : TauCeti.Manifold.SobolevH1 (𝓡 n) M →L[ℝ] TauCeti.W1p volume Ω 2
  closedBall_sub_Ω : closedBall (extChartAt (𝓡 n) p p) r ⊆ (Ω : Set (EucN n))
  Ω_sub_target : (Ω : Set (EucN n)) ⊆ (extChartAt (𝓡 n) p).target
  density_le : ∀ y ∈ ball (extChartAt (𝓡 n) p p) r,
    TauCeti.chartVolumeDensity (I := 𝓡 n) p ((extChartAt (𝓡 n) p).symm y) ≤
      2 * TauCeti.chartVolumeDensity (I := 𝓡 n) p p
  ofSmooth_ae : ∀ u : C^∞⟮𝓡 n, M; ℝ⟯,
    TauCeti.W1p.value (T (TauCeti.Manifold.SobolevH1.ofSmooth u))
        =ᵐ[volume.restrict (Ω : Set (EucN n))]
      (fun y ↦ u ((extChartAt (𝓡 n) p).symm y)) ∧
    TauCeti.W1p.gradient (T (TauCeti.Manifold.SobolevH1.ofSmooth u))
        =ᵐ[volume.restrict (Ω : Set (EucN n))]
      ∇ fun y ↦ u ((extChartAt (𝓡 n) p).symm y)
  value_ae : ∀ w : TauCeti.Manifold.SobolevH1 (𝓡 n) M,
    TauCeti.W1p.value (T w) =ᵐ[volume.restrict (Ω : Set (EucN n))]
      fun y ↦ TauCeti.Manifold.SobolevH1.toLp w ((extChartAt (𝓡 n) p).symm y)
  compact_op : IsCompactOperator
    (((TauCeti.W1p.valueL (mu := volume)
        (Omega := ⟨ball (extChartAt (𝓡 n) p p) r, isOpen_ball⟩) (p := 2)).comp
      (TauCeti.W1p.restrictL V_le_Ω)).comp T)

private theorem nonempty_localRellichBall (n : ℕ) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [T2Space M] [CompactSpace M]
    [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    (p : M) : Nonempty (LocalRellichBall n p) := by
  obtain ⟨Ω, hpΩ, hΩt, T, hTu, hTw⟩ :=
    TauCeti.Manifold.SobolevH1.exists_continuousLinearMap_w1p_extChartAt (I := 𝓡 n) (M := M) p
      (ContinuousLinearEquiv.refl ℝ (EucN n))
  have hΩt_sub : (Ω : Set (EucN n)) ⊆ (extChartAt (𝓡 n) p).target := fun y hy ↦ hΩt hy
  obtain ⟨_, _, r₁, hr₁, _, hball⟩ :=
    TauCeti.Manifold.exists_ball_norm_fderiv_le_and_chartVolumeDensity_mem_Ioo (I := 𝓡 n) (M := M) p
  set φ := extChartAt (𝓡 n) p
  have hnhds : (Ω : Set (EucN n)) ∩ ball (φ p) r₁ ∈ 𝓝 (φ p) :=
    Filter.inter_mem (Ω.isOpen.mem_nhds hpΩ) (isOpen_ball.mem_nhds (mem_ball_self hr₁))
  obtain ⟨r, hr_pos, hr_sub⟩ := nhds_basis_closedBall.mem_iff.mp hnhds
  have hr_Ω : closedBall (φ p) r ⊆ (Ω : Set (EucN n)) := fun y hy ↦ (hr_sub hy).1
  have hr_b1 : ball (φ p) r ⊆ ball (φ p) r₁ :=
    ball_subset_closedBall.trans fun y hy ↦ (hr_sub hy).2
  let V : Opens (EucN n) := ⟨ball (extChartAt (𝓡 n) p p) r, isOpen_ball⟩
  have hVΩ : V ≤ Ω := fun y hy ↦ hr_Ω (ball_subset_closedBall hy)
  have hVc : IsCompact (closure (V : Set (EucN n))) :=
    (isCompact_closedBall (φ p) r).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have hVO : closure (V : Set (EucN n)) ⊆ (Ω : Set (EucN n)) :=
    closure_ball_subset_closedBall.trans hr_Ω
  have hcomp : IsCompactOperator
      (((TauCeti.W1p.valueL (mu := volume) (Omega := V) (p := 2)).comp
        (TauCeti.W1p.restrictL hVΩ)).comp T) :=
    (TauCeti.W1p.isCompactOperator_valueL_restrictL (mu := volume) (Omega := Ω) (V := V) (p := 2)
      hVc hVO).comp_clm T
  exact ⟨⟨Ω, r, hr_pos, hVΩ, T, hr_Ω, hΩt_sub, fun y hy ↦ (hball y (hr_b1 hy)).2.2.le,
    hTu, hTw, hcomp⟩⟩

/-- In a complete metric space, every sequentially compact subset is compact. -/
private theorem isCompact_of_isSeqCompact_metric {X : Type*} [MetricSpace X] [CompleteSpace X]
    {S : Set X} (hS : IsSeqCompact S) : IsCompact S := by
  have hclosed : IsClosed S := isSeqClosed_iff_isClosed.mp fun u x hu hx ↦ by
    obtain ⟨a, haS, φ, hφ, hφ_lim⟩ := hS hu
    exact tendsto_nhds_unique (hx.comp hφ.tendsto_atTop) hφ_lim ▸ haS
  have htb : TotallyBounded S := by
    rw [Metric.totallyBounded_iff]
    intro ε hε
    by_contra hnot
    push Not at hnot
    have hex : ∀ A : Finset X, ∃ z ∈ S, ∀ y ∈ A, ε ≤ dist z y := by
      intro A
      have hnsub := hnot (A : Set X) A.finite_toSet
      rw [Set.not_subset] at hnsub
      obtain ⟨z, hzS, hz_not⟩ := hnsub
      refine ⟨z, hzS, fun y hy ↦ ?_⟩
      by_contra hlt
      push Not at hlt
      exact hz_not (mem_iUnion₂.mpr ⟨y, hy, hlt⟩)
    choose x_step hx_mem hx_sep using hex
    let seq_set : ℕ → Finset X := fun m ↦
      Nat.rec ∅ (fun _ A ↦ insert (x_step A) A) m
    have hsub_succ : ∀ m : ℕ, seq_set m ⊆ seq_set (m + 1) :=
      fun m ↦ Finset.subset_insert _ _
    have hmono_set : Monotone seq_set := monotone_nat_of_le_succ hsub_succ
    let seq : ℕ → X := fun m ↦ x_step (seq_set m)
    have hseq_mem : ∀ m : ℕ, seq m ∈ S := fun m ↦ hx_mem (seq_set m)
    have hseq_sep : ∀ {n m : ℕ}, n < m → ε ≤ dist (seq m) (seq n) := by
      intro n m hnm
      have hn_in : seq n ∈ seq_set (n + 1) := Finset.mem_insert_self _ _
      exact hx_sep (seq_set m) (seq n) (hmono_set (Nat.succ_le_of_lt hnm) hn_in)
    obtain ⟨a, _, φ, hφ, hφ_lim⟩ := hS hseq_mem
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hφ_lim.cauchySeq ε hε
    have hlt := hN (N + 1) (Nat.le_succ N) N le_rfl
    have hge := hseq_sep (hφ (Nat.lt_succ_self N))
    exact not_lt_of_ge hge hlt
  exact htb.isCompact_of_isClosed hclosed

/-- **Rellich–Kondrachov compactness on `H¹(M)`**: on any closed smooth Riemannian manifold `M`,
`SobolevH1.toLp : SobolevH1 (𝓡 n) M →L[ℝ] Lp ℝ 2 (riemannianVolume (𝓡 n) M)` is a compact
operator. -/
private theorem isCompactOperator_sobolevH1_toLp {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [T2Space M] [CompactSpace M]
    [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)] :
    IsCompactOperator (TauCeti.Manifold.SobolevH1.toLp (I := 𝓡 n) (M := M)) := by
  set dV := TauCeti.riemannianVolume (𝓡 n) M
  obtain ⟨cv⟩ := nonempty_extChartAtCoordVolume n
  let B_loc : ∀ p : M, LocalRellichBall n p := fun p ↦ (nonempty_localRellichBall n p).some
  let V : ∀ p : M, Opens (EucN n) := fun p ↦
    ⟨ball (extChartAt (𝓡 n) p p) (B_loc p).r, isOpen_ball⟩
  let K_op : ∀ p : M,
      TauCeti.Manifold.SobolevH1 (𝓡 n) M →L[ℝ] Lp ℝ 2 (volume.restrict (V p : Set (EucN n))) :=
    fun p ↦ ((TauCeti.W1p.valueL (mu := volume) (Omega := V p) (p := 2)).comp
      (TauCeti.W1p.restrictL (B_loc p).V_le_Ω)).comp (B_loc p).T
  let U_open : M → Set M := fun p ↦ (extChartAt (𝓡 n) p).source ∩ extChartAt (𝓡 n) p ⁻¹' (V p)
  have hU_isOpen : ∀ p : M, IsOpen (U_open p) := fun p ↦
    isOpen_extChartAt_preimage' p isOpen_ball
  have hp_mem : ∀ p : M, p ∈ U_open p := fun p ↦
    ⟨mem_extChartAt_source p, mem_ball_self (B_loc p).r_pos⟩
  obtain ⟨s, -, hs_cov⟩ := isCompact_univ.elim_nhds_subcover U_open
    fun p _ ↦ (hU_isOpen p).mem_nhds (hp_mem p)
  have hK_val_ae : ∀ (p : M) (w : TauCeti.Manifold.SobolevH1 (𝓡 n) M),
      (K_op p w : EucN n → ℝ) =ᵐ[volume.restrict (V p : Set (EucN n))]
        fun y ↦ TauCeti.Manifold.SobolevH1.toLp w ((extChartAt (𝓡 n) p).symm y) := by
    intro p w
    have h0 : K_op p w =
        TauCeti.W1p.value (TauCeti.W1p.restrictL (B_loc p).V_le_Ω ((B_loc p).T w)) := by
      dsimp only [K_op, ContinuousLinearMap.comp_apply]
      exact TauCeti.W1p.valueL_apply _
    rw [h0]
    have h1 := TauCeti.W1p.value_restrictL_ae (B_loc p).V_le_Ω ((B_loc p).T w)
    have h2 := ae_restrict_of_ae_restrict_of_subset
      (SetLike.coe_subset_coe.mpr (B_loc p).V_le_Ω) ((B_loc p).value_ae w)
    exact h1.trans h2
  let C_p : M → ℝ := fun p ↦ 2 * TauCeti.chartVolumeDensity (I := 𝓡 n) p p * (cv.c_haar : ℝ)
  have hC_p_nn : ∀ p : M, 0 ≤ C_p p := fun p ↦ by
    dsimp only [C_p]
    exact mul_nonneg (mul_nonneg zero_le_two (TauCeti.chartVolumeDensity_nonneg p p))
      cv.c_haar_pos.le
  have hnorm_dom : ∀ z : TauCeti.Manifold.SobolevH1 (𝓡 n) M,
      ‖TauCeti.Manifold.SobolevH1.toLp z‖ ^ 2 ≤ ∑ p ∈ s, C_p p * ‖K_op p z‖ ^ 2 := by
    intro z
    set f := TauCeti.Manifold.SobolevH1.toLp z
    have hf_sq_int : Integrable (fun x ↦ ‖f x‖ ^ 2) dV := (Lp.memLp f).norm.integrable_sq
    have hnorm_eq : ‖f‖ ^ 2 = (∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂dV).toReal := by
      rw [lp2_norm_sq_eq_integral_norm_sq f,
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
          hf_sq_int.aestronglyMeasurable]
    have hpiece : ∀ p : M,
        ∫⁻ x in U_open p, ENNReal.ofReal (‖f x‖ ^ 2) ∂dV ≤
          ENNReal.ofReal (C_p p * ‖K_op p z‖ ^ 2) := by
      intro p
      have hVt : (V p : Set (EucN n)) ⊆ (extChartAt (𝓡 n) p).target :=
        (SetLike.coe_subset_coe.mpr (B_loc p).V_le_Ω).trans (B_loc p).Ω_sub_target
      have hle1 : ∫⁻ x in U_open p, ENNReal.ofReal (‖f x‖ ^ 2) ∂dV ≤
          ENNReal.ofReal (cv.c_haar : ℝ) *
            (ENNReal.ofReal (2 * TauCeti.chartVolumeDensity (I := 𝓡 n) p p) *
              ∫⁻ y in V p, ENNReal.ofReal (‖f ((extChartAt (𝓡 n) p).symm y)‖ ^ 2) ∂volume) := by
        change ∫⁻ x in (extChartAt (𝓡 n) p).source ∩
            extChartAt (𝓡 n) p ⁻¹' ball (extChartAt (𝓡 n) p p) (B_loc p).r,
            ENNReal.ofReal (‖f x‖ ^ 2) ∂(TauCeti.riemannianVolume (𝓡 n) M) ≤
          ENNReal.ofReal (cv.c_haar : ℝ) *
            (ENNReal.ofReal (2 * TauCeti.chartVolumeDensity (I := 𝓡 n) p p) *
              ∫⁻ y in ball (extChartAt (𝓡 n) p p) (B_loc p).r,
                ENNReal.ofReal (‖f ((extChartAt (𝓡 n) p).symm y)‖ ^ 2) ∂volume)
        rw [cv.setLIntegral_inter_preimage p isOpen_ball hVt]
        refine mul_le_mul_right (by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_mono' isOpen_ball.measurableSet fun y hy ↦ ?_
          gcongr
          exact (B_loc p).density_le y hy) _
      have hKp_sq : ∫⁻ y in V p, ENNReal.ofReal (‖f ((extChartAt (𝓡 n) p).symm y)‖ ^ 2) ∂volume =
          ENNReal.ofReal (‖K_op p z‖ ^ 2) := by
        have hae_sq : (fun y ↦ ENNReal.ofReal (‖f ((extChartAt (𝓡 n) p).symm y)‖ ^ 2))
            =ᵐ[volume.restrict (V p : Set (EucN n))]
            fun y ↦ ENNReal.ofReal (‖(K_op p z : EucN n → ℝ) y‖ ^ 2) := by
          filter_upwards [hK_val_ae p z] with y hy
          rw [hy]
        rw [lintegral_congr_ae hae_sq,
          ← ofReal_integral_eq_lintegral_ofReal (Lp.memLp (K_op p z)).norm.integrable_sq
            (Eventually.of_forall fun _ ↦ sq_nonneg _),
          ← lp2_norm_sq_eq_integral_norm_sq (K_op p z)]
      rw [hKp_sq] at hle1
      refine hle1.trans_eq ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg zero_le_two (TauCeti.chartVolumeDensity_nonneg p p)),
        ← ENNReal.ofReal_mul cv.c_haar_pos.le]
      dsimp only [C_p]
      ring_nf
    have hbiUnion_le : ∀ t : Finset M,
        ∫⁻ x in ⋃ p ∈ t, U_open p, ENNReal.ofReal (‖f x‖ ^ 2) ∂dV ≤
          ∑ p ∈ t, ∫⁻ x in U_open p, ENNReal.ofReal (‖f x‖ ^ 2) ∂dV := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert q t hq ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert hq]
        exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)
    have hcov_lint : ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂dV ≤
        ∑ p ∈ s, ENNReal.ofReal (C_p p * ‖K_op p z‖ ^ 2) := by
      calc ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ 2) ∂dV
          = ∫⁻ x in univ, ENNReal.ofReal (‖f x‖ ^ 2) ∂dV := (setLIntegral_univ _).symm
        _ ≤ ∫⁻ x in ⋃ p ∈ s, U_open p, ENNReal.ofReal (‖f x‖ ^ 2) ∂dV :=
            lintegral_mono_set hs_cov
        _ ≤ ∑ p ∈ s, ∫⁻ x in U_open p, ENNReal.ofReal (‖f x‖ ^ 2) ∂dV :=
            hbiUnion_le s
        _ ≤ ∑ p ∈ s, ENNReal.ofReal (C_p p * ‖K_op p z‖ ^ 2) :=
            Finset.sum_le_sum fun p _ ↦ hpiece p
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ mul_nonneg (hC_p_nn p) (sq_nonneg _))]
      at hcov_lint
    rw [hnorm_eq]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcov_lint).trans_eq
      (ENNReal.toReal_ofReal (Finset.sum_nonneg fun p _ ↦ mul_nonneg (hC_p_nn p) (sq_nonneg _)))
  refine (isCompactOperator_iff_isCompact_closure_image_closedBall
    (TauCeti.Manifold.SobolevH1.toLp (I := 𝓡 n) (M := M)).toLinearMap zero_lt_one).mpr ?_
  set B₁ := closedBall (0 : TauCeti.Manifold.SobolevH1 (𝓡 n) M) 1
  set S := closure (TauCeti.Manifold.SobolevH1.toLp '' B₁)
  refine isCompact_of_isSeqCompact_metric fun y hy ↦ ?_
  have hex_w : ∀ k : ℕ, ∃ w ∈ B₁,
      dist (TauCeti.Manifold.SobolevH1.toLp w) (y k) < ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    obtain ⟨_, ⟨w, hw, rfl⟩, hd⟩ :=
      Metric.mem_closure_iff.mp (hy k) ((k : ℝ) + 1)⁻¹ (by positivity)
    exact ⟨w, hw, by rwa [dist_comm]⟩
  choose w hw_B₁ hw_dist using hex_w
  let P_set : ∀ i : s, Set (Lp ℝ 2 (volume.restrict (V i.1 : Set (EucN n)))) :=
    fun i ↦ closure (K_op i.1 '' B₁)
  have hP_comp : IsCompact (Set.pi univ P_set) :=
    isCompact_univ_pi fun i ↦
      (isCompactOperator_iff_isCompact_closure_image_closedBall (K_op i.1).toLinearMap
        zero_lt_one).mp (B_loc i.1).compact_op
  obtain ⟨ξ, -, φ_sub, hφ_mono, hφ_lim⟩ :=
    hP_comp.isSeqCompact (x := fun k (i : s) ↦ K_op i.1 (w k))
      fun k i _ ↦ subset_closure ⟨w k, hw_B₁ k, rfl⟩
  rw [tendsto_pi_nhds] at hφ_lim
  -- Consequently `toLp (w (φ_sub k))` is Cauchy in complete `Lp ℝ 2 dV`.
  have hcauchy : CauchySeq (fun k ↦ TauCeti.Manifold.SobolevH1.toLp (w (φ_sub k))) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set C_sum := (∑ p ∈ s, C_p p) + 1
    have hC_sum_pos : 0 < C_sum := by
      have : 0 ≤ ∑ p ∈ s, C_p p := Finset.sum_nonneg fun p _ ↦ hC_p_nn p
      linarith
    set δ := Real.sqrt (ε ^ 2 / (2 * C_sum))
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (by positivity)
    have hcau_i : ∀ i : s, ∃ N : ℕ, ∀ m ≥ N, ∀ l ≥ N,
        dist (K_op i.1 (w (φ_sub m))) (K_op i.1 (w (φ_sub l))) < δ := fun i ↦
      Metric.cauchySeq_iff.mp (hφ_lim i).cauchySeq δ hδ_pos
    choose N_i hN_i using hcau_i
    refine ⟨s.attach.sup N_i, fun m hm l hl ↦ ?_⟩
    have hsq_le : dist (TauCeti.Manifold.SobolevH1.toLp (w (φ_sub m)))
        (TauCeti.Manifold.SobolevH1.toLp (w (φ_sub l))) ^ 2 ≤ ε ^ 2 / 2 := by
      rw [dist_eq_norm, ← map_sub]
      calc ‖TauCeti.Manifold.SobolevH1.toLp (w (φ_sub m) - w (φ_sub l))‖ ^ 2
          ≤ ∑ p ∈ s, C_p p * ‖K_op p (w (φ_sub m) - w (φ_sub l))‖ ^ 2 :=
            hnorm_dom _
        _ = ∑ i ∈ s.attach, C_p i.1 *
              dist (K_op i.1 (w (φ_sub m))) (K_op i.1 (w (φ_sub l))) ^ 2 := by
            rw [← Finset.sum_attach]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_sub, dist_eq_norm]
        _ ≤ ∑ i ∈ s.attach, C_p i.1 * δ ^ 2 := by
            refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hC_p_nn i.1)
            have hNi : N_i i ≤ s.attach.sup N_i := Finset.le_sup hi
            exact pow_le_pow_left₀ dist_nonneg
              (hN_i i m (hNi.trans hm) l (hNi.trans hl)).le 2
        _ = (∑ p ∈ s, C_p p) * (ε ^ 2 / (2 * C_sum)) := by
            rw [← Finset.sum_mul, Finset.sum_attach (f := C_p),
              Real.sq_sqrt (by positivity : 0 ≤ ε ^ 2 / (2 * C_sum))]
        _ ≤ C_sum * (ε ^ 2 / (2 * C_sum)) := by
            gcongr
            dsimp only [C_sum]
            linarith
        _ = ε ^ 2 / 2 := by
            field_simp [hC_sum_pos.ne']
    have hlt_sq : dist (TauCeti.Manifold.SobolevH1.toLp (w (φ_sub m)))
        (TauCeti.Manifold.SobolevH1.toLp (w (φ_sub l))) ^ 2 < ε ^ 2 :=
      hsq_le.trans_lt (by linarith [sq_pos_of_pos hε])
    nlinarith [dist_nonneg (x := TauCeti.Manifold.SobolevH1.toLp (w (φ_sub m)))
      (y := TauCeti.Manifold.SobolevH1.toLp (w (φ_sub l)))]
  obtain ⟨z_lim, hz_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hz_mem : z_lim ∈ S :=
    isClosed_closure.mem_of_tendsto hz_lim
      (Eventually.of_forall fun k ↦ subset_closure ⟨w (φ_sub k), hw_B₁ (φ_sub k), rfl⟩)
  refine ⟨z_lim, hz_mem, φ_sub, hφ_mono, ?_⟩
  -- Since `dist (toLp (w (φ_sub k))) (y (φ_sub k)) < (φ_sub k + 1)⁻¹ → 0`, `y ∘ φ_sub → z_lim`.
  rw [Metric.tendsto_nhds] at hz_lim ⊢
  intro ε hε
  have hinv0 : Tendsto (fun k : ℕ ↦ ((φ_sub k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1
      (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)))
  filter_upwards [hz_lim (ε / 2) (half_pos hε),
    (Metric.tendsto_nhds.mp hinv0) (ε / 2) (half_pos hε)] with k hk1 hk2
  rw [Real.dist_0_eq_abs, abs_of_pos (by positivity)] at hk2
  have hd_wk := hw_dist (φ_sub k)
  calc dist (y (φ_sub k)) z_lim
      ≤ dist (y (φ_sub k)) (TauCeti.Manifold.SobolevH1.toLp (w (φ_sub k))) +
          dist (TauCeti.Manifold.SobolevH1.toLp (w (φ_sub k))) z_lim := dist_triangle _ _ _
    _ < ((φ_sub k : ℝ) + 1)⁻¹ + ε / 2 := by
        rw [dist_comm]
        exact add_lt_add hd_wk hk1
    _ < ε / 2 + ε / 2 := by linarith [hk2]
    _ = ε := add_halves ε

/-- Coordinate matrix `G_std` of the inverse Riemannian Gram matrix in the standard Euclidean
basis `EuclideanSpace.basisFun (Fin n) ℝ` around `p : M`. -/
private def chartStdInvGramMatrix {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)] (p : M) (y : EucN n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ∑ k : Fin (Module.finrank ℝ (EucN n)), ∑ l : Fin (Module.finrank ℝ (EucN n)),
      Riemannian.Tensor.chartInvGramMatrix (I := 𝓡 n) p ((extChartAt (𝓡 n) p).symm y) k l *
        ⟪EuclideanSpace.basisFun (Fin n) ℝ i, Module.finBasis ℝ (EucN n) k⟫ *
        ⟪EuclideanSpace.basisFun (Fin n) ℝ j, Module.finBasis ℝ (EucN n) l⟫

private theorem chartStdInvGramMatrix_apply {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)] (p : M) (y : EucN n) (i j : Fin n) :
    chartStdInvGramMatrix p y i j =
      ∑ k : Fin (Module.finrank ℝ (EucN n)), ∑ l : Fin (Module.finrank ℝ (EucN n)),
        Riemannian.Tensor.chartInvGramMatrix (I := 𝓡 n) p ((extChartAt (𝓡 n) p).symm y) k l *
          ⟪EuclideanSpace.basisFun (Fin n) ℝ i, Module.finBasis ℝ (EucN n) k⟫ *
          ⟪EuclideanSpace.basisFun (Fin n) ℝ j, Module.finBasis ℝ (EucN n) l⟫ :=
  rfl

/-- Pointwise inner product of Riemannian gradients read in `extChartAt` coordinates equals
`matrixBilinearForm (chartStdInvGramMatrix p y)` on the classical Euclidean gradients. -/
private theorem matrixBilinearForm_chartStdInvGramMatrix_eq_inner_mgradient {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    (p : M) {y : EucN n} (hy : y ∈ (extChartAt (𝓡 n) p).target)
    {u ψ : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ u) (hψ : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ ψ) :
    TauCeti.PDE.matrixBilinearForm (chartStdInvGramMatrix p y)
        (∇ (fun z ↦ ψ ((extChartAt (𝓡 n) p).symm z)) y)
        (∇ (fun z ↦ u ((extChartAt (𝓡 n) p).symm z)) y) =
      ⟪TauCeti.Manifold.mgradient (𝓡 n) u ((extChartAt (𝓡 n) p).symm y),
        TauCeti.Manifold.mgradient (𝓡 n) ψ ((extChartAt (𝓡 n) p).symm y)⟫ := by
  set φ := extChartAt (𝓡 n) p
  set x := φ.symm y
  have hx_ext : x ∈ φ.source := φ.map_target hy
  have hx_src : x ∈ (chartAt (EucN n) p).source := by rwa [← extChartAt_source (I := 𝓡 n)]
  have hy_eq : φ x = y := φ.right_inv hy
  set b_mod := Module.finBasis ℝ (EucN n)
  set b_std := EuclideanSpace.basisFun (Fin n) ℝ
  -- Coordinate evaluation of `mvfderiv` on `chartLocalFrame`:
  have hframe_eval : ∀ (f : M → ℝ), ContMDiff (𝓡 n) 𝓘(ℝ) ∞ f →
      ∀ k : Fin (Module.finrank ℝ (EucN n)),
        mvfderiv (𝓡 n) f x (Riemannian.Tensor.chartLocalFrame (I := 𝓡 n) p k x) =
          ⟪∇ (f ∘ φ.symm) y, b_mod k⟫ := by
    intro f hf k
    rw [Riemannian.Tensor.mvfderiv_chartLocalFrame (I := 𝓡 n) p hx_src
      ((hf x).mdifferentiableAt (by simp)) k, hy_eq, ← toDual_gradient,
      InnerProductSpace.toDual_apply_apply]
  -- Expand `⟪mgradient u x, mgradient ψ x⟫` via `rieszDual_eq_sum_chartLocalFrame`:
  let g_inv : Fin (Module.finrank ℝ (EucN n)) → Fin (Module.finrank ℝ (EucN n)) → ℝ :=
    fun k l ↦ Riemannian.Tensor.chartInvGramMatrix (I := 𝓡 n) p x k l
  have hg_inv : ∀ k l, Riemannian.Tensor.chartInvGramMatrix (I := 𝓡 n) p x k l = g_inv k l :=
    fun _ _ ↦ rfl
  have hrhs : ⟪TauCeti.Manifold.mgradient (𝓡 n) u x, TauCeti.Manifold.mgradient (𝓡 n) ψ x⟫ =
      ∑ k, ∑ l, g_inv k l *
        ⟪∇ (ψ ∘ φ.symm) y, b_mod k⟫ * ⟪∇ (u ∘ φ.symm) y, b_mod l⟫ := by
    rw [TauCeti.Manifold.inner_mgradient_right, TauCeti.Manifold.mgradient_def,
      Riemannian.Tensor.rieszDual_eq_sum_chartLocalFrame (I := 𝓡 n) p hx_src, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.sum_mul,
      hframe_eval ψ hψ k]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hframe_eval u hu l, hg_inv]
    ring
  -- Expand `∇ (ψ ∘ φ.symm) y` and `∇ (u ∘ φ.symm) y` in the orthonormal basis `b_std`:
  have hexp_vec : ∀ (w : EucN n) (k : Fin (Module.finrank ℝ (EucN n))),
      ⟪w, b_mod k⟫ = ∑ i : Fin n, w.ofLp i * ⟪b_std i, b_mod k⟫ := by
    intro w k
    conv_lhs => rw [← b_std.sum_repr w]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left]
    rfl
  rw [hrhs, TauCeti.PDE.matrixBilinearForm_apply]
  simp only [Function.comp_def, dotProduct, Matrix.mulVec, chartStdInvGramMatrix_apply,
    show (extChartAt (𝓡 n) p).symm y = x from rfl, hg_inv, Finset.mul_sum, Finset.sum_mul]
  calc ∑ i : Fin n, ∑ j : Fin n, ∑ k, ∑ l,
        (∇ (fun z ↦ ψ (φ.symm z)) y).ofLp i *
          (g_inv k l * ⟪b_std i, b_mod k⟫ * ⟪b_std j, b_mod l⟫ *
            (∇ (fun z ↦ u (φ.symm z)) y).ofLp j)
      = ∑ k, ∑ l, ∑ i : Fin n, ∑ j : Fin n,
          (∇ (fun z ↦ ψ (φ.symm z)) y).ofLp i *
            (g_inv k l * ⟪b_std i, b_mod k⟫ * ⟪b_std j, b_mod l⟫ *
              (∇ (fun z ↦ u (φ.symm z)) y).ofLp j) := by
        conv_lhs =>
          arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        conv_lhs =>
          arg 2; ext i; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
    _ = ∑ k, ∑ l, g_inv k l *
          (∑ i : Fin n, (∇ (fun z ↦ ψ (φ.symm z)) y).ofLp i * ⟪b_std i, b_mod k⟫) *
          (∑ j : Fin n, (∇ (fun z ↦ u (φ.symm z)) y).ofLp j * ⟪b_std j, b_mod l⟫) := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [mul_assoc (g_inv k l), Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ k, ∑ l, g_inv k l *
          ⟪∇ (fun z ↦ ψ (φ.symm z)) y, b_mod k⟫ *
          ⟪∇ (fun z ↦ u (φ.symm z)) y, b_mod l⟫ := by
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hexp_vec _ k, hexp_vec _ l]

private theorem dirichletForm_ofSmooth_sub_smul_one {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [T2Space M] [CompactSpace M]
    [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    (u : C^∞⟮𝓡 n, M; ℝ⟯) (c : ℝ) :
    TauCeti.Manifold.SobolevH1.dirichletForm
        (TauCeti.Manifold.SobolevH1.ofSmooth (u - c • (1 : C^∞⟮𝓡 n, M; ℝ⟯)))
        (TauCeti.Manifold.SobolevH1.ofSmooth (u - c • (1 : C^∞⟮𝓡 n, M; ℝ⟯))) =
      ∫ x, ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2
        ∂TauCeti.riemannianVolume (𝓡 n) M := by
  have h_of : TauCeti.Manifold.SobolevH1.ofSmooth (u - c • (1 : C^∞⟮𝓡 n, M; ℝ⟯)) =
      TauCeti.Manifold.SobolevH1.ofSmooth u -
        c • TauCeti.Manifold.SobolevH1.ofSmooth (1 : C^∞⟮𝓡 n, M; ℝ⟯) := by
    rw [map_sub, map_smul]
  rw [h_of, map_sub, map_smul, TauCeti.Manifold.SobolevH1.dirichletForm_ofSmooth_one,
    smul_zero, sub_zero, TauCeti.Manifold.SobolevH1.dirichletForm_comm, map_sub, map_smul,
    TauCeti.Manifold.SobolevH1.dirichletForm_ofSmooth_one, smul_zero, sub_zero,
    TauCeti.Manifold.SobolevH1.dirichletForm_ofSmooth]
  exact integral_congr_ae (Eventually.of_forall fun x ↦
    real_inner_self_eq_norm_sq (TauCeti.Manifold.mgradient (𝓡 n) u x))

private theorem norm_toLp_ofSmooth_sub_smul_one_sq {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [T2Space M] [CompactSpace M]
    [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    (u : C^∞⟮𝓡 n, M; ℝ⟯) (c : ℝ) :
    ‖TauCeti.Manifold.SobolevH1.toLp
        (TauCeti.Manifold.SobolevH1.ofSmooth (u - c • (1 : C^∞⟮𝓡 n, M; ℝ⟯)))‖ ^ 2 =
      ∫ x, (u x - c) ^ 2 ∂TauCeti.riemannianVolume (𝓡 n) M := by
  rw [← real_inner_self_eq_norm_sq, TauCeti.Manifold.SobolevH1.inner_toLp_ofSmooth]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change (u x - c * 1) * (u x - c * 1) = (u x - c) ^ 2
  ring

private theorem exists_bump_pair_smooth {n : ℕ} (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [T2Space M] [Nontrivial M]
    [IsManifold (𝓡 n) ∞ M] :
    ∃ (g_sm : C^∞⟮𝓡 n, M; ℝ⟯) (p₀ q₀ : M), g_sm p₀ = 1 ∧ g_sm q₀ = 0 := by
  obtain ⟨p₀, q₀, hpq⟩ := exists_pair_ne M
  set φ₀ := extChartAt (𝓡 n) p₀
  have hopen_t : IsOpen (φ₀.target \ (if q₀ ∈ φ₀.source then {φ₀ q₀} else ∅)) := by
    refine (isOpen_extChartAt_target p₀).sdiff ?_
    split_ifs <;> simp
  have hp₀_mem : φ₀ p₀ ∈ φ₀.target \ (if q₀ ∈ φ₀.source then {φ₀ q₀} else ∅) := by
    refine ⟨mem_extChartAt_target p₀, ?_⟩
    split_ifs with hq
    · simp only [mem_singleton_iff]
      exact fun heq ↦ hpq (φ₀.injOn (mem_extChartAt_source p₀) hq heq)
    · simp
  obtain ⟨r_b, hr_b_pos, hr_b_sub⟩ := nhds_basis_closedBall.mem_iff.mp (hopen_t.mem_nhds hp₀_mem)
  let bump : ContDiffBump (φ₀ p₀) := ⟨r_b / 2, r_b, half_pos hr_b_pos, half_lt_self hr_b_pos⟩
  have hts_bump : tsupport bump ⊆ φ₀.target := by
    rw [bump.tsupport_eq]
    exact fun y hy ↦ (hr_b_sub hy).1
  obtain ⟨g_fn, hg_cmd, -, hts_g, hg_eq⟩ :=
    TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq (I := 𝓡 n) (M := M) (n := ∞)
      (c := p₀) bump.contDiff bump.hasCompactSupport hts_bump
  have hg_p₀ : g_fn p₀ = 1 := by
    have h1 := hg_eq (φ₀ p₀) (mem_extChartAt_target p₀)
    rw [φ₀.left_inv (mem_extChartAt_source p₀)] at h1
    rw [h1]
    exact bump.one_of_mem_closedBall (mem_closedBall_self (half_pos hr_b_pos).le)
  have hg_q₀ : g_fn q₀ = 0 := by
    by_contra hne0
    have hq_ts : q₀ ∈ tsupport g_fn := subset_tsupport _ hne0
    obtain ⟨y, hy_ts, hy_eq⟩ := hts_g hq_ts
    rw [bump.tsupport_eq] at hy_ts
    have hy_t : y ∈ φ₀.target := (hr_b_sub hy_ts).1
    have hq_src : q₀ ∈ φ₀.source := hy_eq ▸ φ₀.map_target hy_t
    have hy_φq : y = φ₀ q₀ := by rw [← hy_eq, φ₀.right_inv hy_t]
    have hnot := (hr_b_sub hy_ts).2
    simp [hq_src, hy_φq] at hnot
  exact ⟨⟨g_fn, hg_cmd⟩, p₀, q₀, hg_p₀, hg_q₀⟩

/-- Variational first eigenpair `(λ₁, w₀)` in `SobolevH1 (𝓡 n) M` via Rellich compactness. -/
private structure VariationalFirstEigenpair (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [T2Space M] [CompactSpace M]
    [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)] where
  lam₁ : ℝ
  w₀ : TauCeti.Manifold.SobolevH1 (𝓡 n) M
  lam₁_pos : 0 < lam₁
  w₀_ne : w₀ ≠ 0
  w₀_int0 :
    ∫ x, TauCeti.Manifold.SobolevH1.toLp w₀ x ∂TauCeti.riemannianVolume (𝓡 n) M = 0
  w₀_full :
    ∀ v : TauCeti.Manifold.SobolevH1 (𝓡 n) M,
      TauCeti.Manifold.SobolevH1.dirichletForm w₀ v =
        lam₁ * ⟪TauCeti.Manifold.SobolevH1.toLp w₀, TauCeti.Manifold.SobolevH1.toLp v⟫
  rayleigh_smooth :
    ∀ u : C^∞⟮𝓡 n, M; ℝ⟯,
      lam₁ * ∫ x, (u x - ⨍ y, u y ∂TauCeti.riemannianVolume (𝓡 n) M) ^ 2
          ∂TauCeti.riemannianVolume (𝓡 n) M ≤
        ∫ x, ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂TauCeti.riemannianVolume (𝓡 n) M

private noncomputable def sobolevMeanCLM (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [T2Space M] [CompactSpace M]
    [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)] :
    StrongDual ℝ (TauCeti.Manifold.SobolevH1 (𝓡 n) M) :=
  (innerSL ℝ (TauCeti.Manifold.SobolevH1.toLp
    (TauCeti.Manifold.SobolevH1.ofSmooth (1 : C^∞⟮𝓡 n, M; ℝ⟯)))).comp
    TauCeti.Manifold.SobolevH1.toLp

private theorem sobolevMeanCLM_apply {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [T2Space M] [CompactSpace M]
    [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    (w : TauCeti.Manifold.SobolevH1 (𝓡 n) M) :
    sobolevMeanCLM n M w =
      ∫ x, TauCeti.Manifold.SobolevH1.toLp w x ∂TauCeti.riemannianVolume (𝓡 n) M := by
  unfold sobolevMeanCLM
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm,
    TauCeti.Manifold.SobolevH1.inner_toLp_ofSmooth_right]
  simp

private theorem sobolevMeanCLM_one {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [T2Space M] [CompactSpace M]
    [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)] :
    sobolevMeanCLM n M (TauCeti.Manifold.SobolevH1.ofSmooth (1 : C^∞⟮𝓡 n, M; ℝ⟯)) =
      (TauCeti.riemannianVolume (𝓡 n) M).real univ := by
  rw [sobolevMeanCLM_apply,
    integral_congr_ae (TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq (1 : C^∞⟮𝓡 n, M; ℝ⟯))]
  simp

private noncomputable def sobolevZeroMean (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [T2Space M] [CompactSpace M]
    [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)] :
    Submodule ℝ (TauCeti.Manifold.SobolevH1 (𝓡 n) M) :=
  LinearMap.ker (sobolevMeanCLM n M).toLinearMap

private instance sobolevZeroMean_completeSpace (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [T2Space M] [CompactSpace M]
    [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)] :
    CompleteSpace (sobolevZeroMean n M) :=
  (sobolevMeanCLM n M).isClosed_ker.completeSpace_coe

private noncomputable def sobolevZeroMeanDirichlet (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [T2Space M] [CompactSpace M]
    [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)] :
    sobolevZeroMean n M →L[ℝ] sobolevZeroMean n M →L[ℝ] ℝ :=
  TauCeti.Manifold.SobolevH1.dirichletForm.bilinearComp
    (sobolevZeroMean n M).subtypeL (sobolevZeroMean n M).subtypeL

private noncomputable def sobolevZeroMeanToLp (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [T2Space M] [CompactSpace M]
    [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)] :
    sobolevZeroMean n M →L[ℝ] Lp ℝ 2 (TauCeti.riemannianVolume (𝓡 n) M) :=
  (TauCeti.Manifold.SobolevH1.toLp (I := 𝓡 n) (M := M)).comp (sobolevZeroMean n M).subtypeL

private theorem sobolevZeroMeanDirichlet_isCoercive (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [T2Space M] [CompactSpace M]
    [PreconnectedSpace M] [Nonempty M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)] :
    IsCoercive (sobolevZeroMeanDirichlet n M) := by
  obtain ⟨C_pw, hC_pw0, hC_pw⟩ :=
    TauCeti.Manifold.SobolevH1.exists_norm_toLp_sq_le (I := 𝓡 n) (M := M)
  refine ⟨(C_pw + 1)⁻¹, by positivity, fun v ↦ ?_⟩
  have hv0 : ∫ x, TauCeti.Manifold.SobolevH1.toLp v.1 x
      ∂TauCeti.riemannianVolume (𝓡 n) M = 0 := by
    rw [← sobolevMeanCLM_apply]; exact v.2
  have hpw := hC_pw v.1
  rw [hv0, zero_pow two_ne_zero, mul_zero, add_zero] at hpw
  have hnorm := TauCeti.Manifold.SobolevH1.norm_sq_eq_dirichletForm_add v.1
  have hD_nn := TauCeti.Manifold.SobolevH1.dirichletForm_self_nonneg v.1
  change (C_pw + 1)⁻¹ * ‖v.1‖ * ‖v.1‖ ≤ TauCeti.Manifold.SobolevH1.dirichletForm v.1 v.1
  rw [mul_assoc, ← sq, inv_mul_le_iff₀ (by positivity)]
  nlinarith

private theorem sobolevZeroMeanToLp_ne_zero (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [T2Space M] [CompactSpace M]
    [Nontrivial M] [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)] :
    sobolevZeroMeanToLp n M ≠ 0 := by
  have hvol_pos : 0 < (TauCeti.riemannianVolume (𝓡 n) M).real univ := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
    have hpos : 0 < TauCeti.riemannianVolume (𝓡 n) M univ :=
      isOpen_univ.measure_pos _ ⟨x₀, mem_univ x₀⟩
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ univ)
  obtain ⟨g_sm, p₀, q₀, hg_p₀, hg_q₀⟩ := exists_bump_pair_smooth (n := n) M
  let m_g : ℝ := (∫ x, (g_sm : M → ℝ) x ∂TauCeti.riemannianVolume (𝓡 n) M) /
    (TauCeti.riemannianVolume (𝓡 n) M).real univ
  let h_sm : C^∞⟮𝓡 n, M; ℝ⟯ := g_sm - m_g • (1 : C^∞⟮𝓡 n, M; ℝ⟯)
  have hh_mean : TauCeti.Manifold.SobolevH1.ofSmooth h_sm ∈ sobolevZeroMean n M := by
    change sobolevMeanCLM n M (TauCeti.Manifold.SobolevH1.ofSmooth h_sm) = 0
    rw [show h_sm = g_sm - m_g • (1 : C^∞⟮𝓡 n, M; ℝ⟯) from rfl, map_sub, map_smul, map_sub,
      map_smul, smul_eq_mul, sobolevMeanCLM_one,
      sobolevMeanCLM_apply (TauCeti.Manifold.SobolevH1.ofSmooth g_sm),
      integral_congr_ae (TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq g_sm),
      div_mul_cancel₀ _ hvol_pos.ne', sub_self]
  intro hJ0
  have hJv0 : sobolevZeroMeanToLp n M ⟨TauCeti.Manifold.SobolevH1.ofSmooth h_sm, hh_mean⟩ = 0 := by
    rw [hJ0, zero_apply]
  have hae0 : (h_sm : M → ℝ) =ᵐ[TauCeti.riemannianVolume (𝓡 n) M] 0 :=
    (TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq h_sm).symm.trans
      (hJv0 ▸ Lp.coeFn_zero ℝ 2 _)
  have hfn0 : (h_sm : M → ℝ) = 0 :=
    (map_continuous h_sm).ae_eq_iff_eq _ continuous_zero |>.mp hae0
  have hp_val : g_sm p₀ - m_g * 1 = 0 := congrFun hfn0 p₀
  have hq_val : g_sm q₀ - m_g * 1 = 0 := congrFun hfn0 q₀
  rw [hg_p₀] at hp_val
  rw [hg_q₀] at hq_val
  linarith

private theorem nonempty_variationalFirstEigenpair (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [T2Space M] [CompactSpace M]
    [PreconnectedSpace M] [Nontrivial M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)] :
    Nonempty (VariationalFirstEigenpair n M) := by
  have hvol_pos : 0 < (TauCeti.riemannianVolume (𝓡 n) M).real univ := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
    have hpos : 0 < TauCeti.riemannianVolume (𝓡 n) M univ :=
      isOpen_univ.measure_pos _ ⟨x₀, mem_univ x₀⟩
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ univ)
  have hB_coercive := sobolevZeroMeanDirichlet_isCoercive n M
  have hB_symm : ∀ u v : sobolevZeroMean n M,
      sobolevZeroMeanDirichlet n M u v = sobolevZeroMeanDirichlet n M v u :=
    fun u v ↦ TauCeti.Manifold.SobolevH1.dirichletForm_comm u.1 v.1
  have hJ_comp : IsCompactOperator (sobolevZeroMeanToLp n M) :=
    (isCompactOperator_sobolevH1_toLp (n := n) (M := M)).comp_clm (sobolevZeroMean n M).subtypeL
  have hJ_ne := sobolevZeroMeanToLp_ne_zero n M
  obtain ⟨lam₁, hlam₁_eq⟩ :
      ∃ lam₁ : ℝ, lam₁ = ‖hB_coercive.formSolutionOperator (sobolevZeroMeanToLp n M)‖⁻¹ :=
    ⟨_, rfl⟩
  have hlam₁_pos : 0 < lam₁ := by
    rw [hlam₁_eq]
    exact inv_pos.mpr (norm_pos_iff.mpr (hB_coercive.formSolutionOperator_ne_zero hJ_ne))
  obtain ⟨w₀, hw₀_ne, hw₀_eig⟩ :=
    hB_coercive.exists_ne_zero_forall_apply_eq_inv_norm_smul_inner hJ_comp hB_symm hJ_ne
  rw [← hlam₁_eq] at hw₀_eig
  have hrayleigh_smooth : ∀ u : C^∞⟮𝓡 n, M; ℝ⟯,
      lam₁ * ∫ x, (u x - ⨍ y, u y ∂TauCeti.riemannianVolume (𝓡 n) M) ^ 2
          ∂TauCeti.riemannianVolume (𝓡 n) M ≤
        ∫ x, ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2
          ∂TauCeti.riemannianVolume (𝓡 n) M := by
    intro u
    let m_u := ⨍ y, u y ∂TauCeti.riemannianVolume (𝓡 n) M
    have hu₀_mem : TauCeti.Manifold.SobolevH1.ofSmooth
        (u - m_u • (1 : C^∞⟮𝓡 n, M; ℝ⟯)) ∈ sobolevZeroMean n M := by
      change sobolevMeanCLM n M
        (TauCeti.Manifold.SobolevH1.ofSmooth (u - m_u • (1 : C^∞⟮𝓡 n, M; ℝ⟯))) = 0
      rw [map_sub, map_smul, map_sub, map_smul, smul_eq_mul, sobolevMeanCLM_one,
        sobolevMeanCLM_apply (TauCeti.Manifold.SobolevH1.ofSmooth u),
        integral_congr_ae (TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq u)]
      dsimp only [m_u]
      rw [average_eq, smul_eq_mul, inv_mul_eq_div, div_mul_cancel₀ _ hvol_pos.ne', sub_self]
    have hle := hB_coercive.inv_norm_formSolutionOperator_mul_norm_apply_sq_le
      (sobolevZeroMeanToLp n M) hB_symm ⟨_, hu₀_mem⟩
    rw [← hlam₁_eq] at hle
    exact (congrArg (lam₁ * ·) (norm_toLp_ofSmooth_sub_smul_one_sq u m_u).symm).trans_le
      (hle.trans_eq (dirichletForm_ofSmooth_sub_smul_one u m_u))
  have hw₀_full : ∀ v : TauCeti.Manifold.SobolevH1 (𝓡 n) M,
      TauCeti.Manifold.SobolevH1.dirichletForm w₀.1 v =
        lam₁ * ⟪TauCeti.Manifold.SobolevH1.toLp w₀.1,
          TauCeti.Manifold.SobolevH1.toLp v⟫ := by
    intro v
    let one_H1 := TauCeti.Manifold.SobolevH1.ofSmooth (1 : C^∞⟮𝓡 n, M; ℝ⟯)
    let c_v := sobolevMeanCLM n M v / (TauCeti.riemannianVolume (𝓡 n) M).real univ
    have hv₀_mem : v - c_v • one_H1 ∈ sobolevZeroMean n M := by
      change sobolevMeanCLM n M (v - c_v • one_H1) = 0
      rw [map_sub, map_smul, smul_eq_mul, sobolevMeanCLM_one,
        div_mul_cancel₀ _ hvol_pos.ne', sub_self]
    have heig := hw₀_eig ⟨v - c_v • one_H1, hv₀_mem⟩
    change TauCeti.Manifold.SobolevH1.dirichletForm w₀.1 (v - c_v • one_H1) =
      lam₁ * ⟪TauCeti.Manifold.SobolevH1.toLp w₀.1,
        TauCeti.Manifold.SobolevH1.toLp (v - c_v • one_H1)⟫ at heig
    have hw₀_orth : ⟪TauCeti.Manifold.SobolevH1.toLp w₀.1,
        TauCeti.Manifold.SobolevH1.toLp one_H1⟫ = 0 := by
      have hcomm : ⟪TauCeti.Manifold.SobolevH1.toLp w₀.1,
          TauCeti.Manifold.SobolevH1.toLp one_H1⟫ = sobolevMeanCLM n M w₀.1 := by
        unfold sobolevMeanCLM
        rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, real_inner_comm]
      exact hcomm.trans w₀.2
    rw [map_sub, map_smul, TauCeti.Manifold.SobolevH1.dirichletForm_ofSmooth_one, smul_zero,
      sub_zero, map_sub, map_smul, inner_sub_right, inner_smul_right, hw₀_orth, mul_zero,
      sub_zero] at heig
    exact heig
  have hw₀_ne1 : w₀.1 ≠ 0 := fun h0 ↦ hw₀_ne (Subtype.ext h0)
  have hw₀_int0 : ∫ x, TauCeti.Manifold.SobolevH1.toLp w₀.1 x
      ∂TauCeti.riemannianVolume (𝓡 n) M = 0 := by
    rw [← sobolevMeanCLM_apply]; exact w₀.2
  exact ⟨⟨lam₁, w₀.1, hlam₁_pos, hw₀_ne1, hw₀_int0, hw₀_full, hrayleigh_smooth⟩⟩

private def chartCoordDensity {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    (p : M) (c_haar : ℝ) (y : EucN n) : ℝ :=
  c_haar * TauCeti.chartVolumeDensity (I := 𝓡 n) p ((extChartAt (𝓡 n) p).symm y)

private def ellipticChartMatrix {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    (p : M) (c_haar : ℝ) (y : EucN n) : Matrix (Fin n) (Fin n) ℝ :=
  chartCoordDensity p c_haar y • chartStdInvGramMatrix p y

private def ellipticChartMass {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    (p : M) (c_haar lam₁ : ℝ) (y : EucN n) : ℝ :=
  -lam₁ * chartCoordDensity p c_haar y

/-- Uniform ellipticity and smoothness of the divergence-form Laplace–Beltrami coefficients in a
small coordinate ball around `p : M`. -/
private structure EllipticChartCoeffs (n : ℕ) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EucN n) M]
    [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    (p : M) (r_p c_haar lam₁ : ℝ) where
  a_smooth : ∀ i j : Fin n,
    ContDiffOn ℝ ∞ (fun y ↦ ellipticChartMatrix (n := n) p c_haar y i j)
      (ball (extChartAt (𝓡 n) p p) r_p)
  c_smooth :
    ContDiffOn ℝ ∞ (ellipticChartMass (n := n) p c_haar lam₁)
      (ball (extChartAt (𝓡 n) p p) r_p)
  coeff_memLp :
    MemLp (fun y ↦ TauCeti.PDE.energyIntegrand
        (ellipticChartMatrix (n := n) p c_haar y) ((0 : EucN n → EucN n) y)
        (ellipticChartMass (n := n) p c_haar lam₁ y)) ⊤
      (volume.restrict (ball (extChartAt (𝓡 n) p p) r_p))
  lam_e : ℝ
  Lam_e : ℝ
  elliptic :
    TauCeti.PDE.UniformlyEllipticOn (ball (extChartAt (𝓡 n) p p) r_p)
      (ellipticChartMatrix (n := n) p c_haar) lam_e Lam_e

private theorem uniformlyEllipticOn_of_sphere_bounds {n : ℕ}
    {V K : Set (EucN n)} (hVK : V ⊆ K) {a : EucN n → Matrix (Fin n) (Fin n) ℝ}
    {lam_e Lam_e : ℝ} (hlam_pos : 0 < lam_e) (hlam_le_Lam : lam_e ≤ Lam_e)
    (ha_symm : ∀ y ∈ K, (a y).IsSymm)
    (hmin_on : ∀ y ∈ K, ∀ ξ ∈ Metric.sphere (0 : EucN n) 1,
      lam_e ≤ TauCeti.PDE.matrixBilinearForm (a y) ξ ξ)
    (hmax_on : ∀ y ∈ K, ∀ ξ ∈ Metric.sphere (0 : EucN n) 1,
      TauCeti.PDE.matrixBilinearForm (a y) ξ ξ ≤ Lam_e) :
    TauCeti.PDE.UniformlyEllipticOn V a lam_e Lam_e := by
  have hQ_smul : ∀ (y : EucN n) (c : ℝ) (ζ : EucN n),
      TauCeti.PDE.matrixBilinearForm (a y) (c • ζ) (c • ζ) =
        c ^ 2 * (ζ.ofLp ⬝ᵥ (a y *ᵥ ζ.ofLp)) := fun y c ζ ↦ by
    simp only [TauCeti.PDE.matrixBilinearForm_apply, WithLp.ofLp_smul,
      Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [TauCeti.PDE.uniformlyEllipticOn_iff]
  refine ⟨hlam_pos, hlam_le_Lam, fun y hy ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩
  · rw [Matrix.toQuadraticForm'_apply]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    · have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
      have hξ_sph : ‖ξ‖⁻¹ • ξ ∈ Metric.sphere (0 : EucN n) 1 := by
        rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm hξ
      have h1 := hmin_on y (hVK hy) (‖ξ‖⁻¹ • ξ) hξ_sph
      rw [hQ_smul, inv_pow] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖ξ‖)
      rw [mul_inv_cancel_left₀ (pow_ne_zero 2 hξn.ne'), mul_comm] at hmul
      exact hmul
  · have hyK : y ∈ K := hVK hy
    have hself_le : ∀ ζ : EucN n, 0 ≤ ζ.ofLp ⬝ᵥ (a y *ᵥ ζ.ofLp) ∧
        ζ.ofLp ⬝ᵥ (a y *ᵥ ζ.ofLp) ≤ Lam_e * ‖ζ‖ ^ 2 := by
      intro ζ
      rcases eq_or_ne ζ 0 with rfl | hζ
      · simp
      · have hζn : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
        have hξ_sph : ‖ζ‖⁻¹ • ζ ∈ Metric.sphere (0 : EucN n) 1 := by
          rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm hζ
        have hge := hmin_on y hyK (‖ζ‖⁻¹ • ζ) hξ_sph
        have hle := hmax_on y hyK (‖ζ‖⁻¹ • ζ) hξ_sph
        rw [hQ_smul, inv_pow] at hge hle
        refine ⟨?_, ?_⟩
        · have hm := mul_le_mul_of_nonneg_left (hlam_pos.le.trans hge) (sq_nonneg ‖ζ‖)
          rw [mul_zero, mul_inv_cancel_left₀ (pow_ne_zero 2 hζn.ne')] at hm
          exact hm
        · have hm := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖ζ‖)
          rw [mul_inv_cancel_left₀ (pow_ne_zero 2 hζn.ne'), mul_comm] at hm
          exact hm
    rcases eq_or_ne η 0 with rfl | hη
    · simp
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    have hηn : 0 < ‖η‖ := norm_pos_iff.mpr hη
    have hξn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    set η₁ := ‖η‖⁻¹ • η
    set ξ₁ := ‖ξ‖⁻¹ • ξ
    have hη₁_n : ‖η₁‖ = 1 := norm_smul_inv_norm hη
    have hξ₁_n : ‖ξ₁‖ = 1 := norm_smul_inv_norm hξ
    have hsymm_bil : ∀ v₁ v₂ : EucN n,
        v₁.ofLp ⬝ᵥ (a y *ᵥ v₂.ofLp) = v₂.ofLp ⬝ᵥ (a y *ᵥ v₁.ofLp) := fun v₁ v₂ ↦ by
      rw [← TauCeti.PDE.matrixBilinearForm_apply, ← TauCeti.PDE.matrixBilinearForm_apply]
      have ht := TauCeti.PDE.matrixBilinearForm_transpose_apply (a y) v₂ v₁
      rw [(ha_symm y hyK).eq] at ht
      exact ht.symm
    have hplus : 0 ≤ (η₁ - ξ₁).ofLp ⬝ᵥ (a y *ᵥ (η₁ - ξ₁).ofLp) := (hself_le (η₁ - ξ₁)).1
    have hminus : 0 ≤ (η₁ + ξ₁).ofLp ⬝ᵥ (a y *ᵥ (η₁ + ξ₁).ofLp) := (hself_le (η₁ + ξ₁)).1
    simp only [WithLp.ofLp_sub, WithLp.ofLp_add, sub_dotProduct, dotProduct_sub,
      Matrix.mulVec_sub, add_dotProduct, dotProduct_add, Matrix.mulVec_add,
      hsymm_bil ξ₁ η₁] at hplus hminus
    have hub₁ : η₁.ofLp ⬝ᵥ (a y *ᵥ η₁.ofLp) ≤ Lam_e := by simpa [hη₁_n] using (hself_le η₁).2
    have hub₂ : ξ₁.ofLp ⬝ᵥ (a y *ᵥ ξ₁.ofLp) ≤ Lam_e := by simpa [hξ₁_n] using (hself_le ξ₁).2
    have habs₁ : |η₁.ofLp ⬝ᵥ (a y *ᵥ ξ₁.ofLp)| ≤ Lam_e := abs_le.mpr ⟨by linarith, by linarith⟩
    have hscale : η.ofLp ⬝ᵥ (a y *ᵥ ξ.ofLp) =
        ‖η‖ * ‖ξ‖ * (η₁.ofLp ⬝ᵥ (a y *ᵥ ξ₁.ofLp)) := by
      have h1 : η₁.ofLp ⬝ᵥ (a y *ᵥ ξ₁.ofLp) =
          ‖η‖⁻¹ * (‖ξ‖⁻¹ * (η.ofLp ⬝ᵥ (a y *ᵥ ξ.ofLp))) := by
        dsimp only [η₁, ξ₁]
        simp only [WithLp.ofLp_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
          smul_eq_mul]
        ring
      calc η.ofLp ⬝ᵥ (a y *ᵥ ξ.ofLp)
          = (‖η‖ * ‖η‖⁻¹) * ((‖ξ‖ * ‖ξ‖⁻¹) * (η.ofLp ⬝ᵥ (a y *ᵥ ξ.ofLp))) := by
            rw [mul_inv_cancel₀ hηn.ne', mul_inv_cancel₀ hξn.ne', one_mul, one_mul]
        _ = ‖η‖ * ‖ξ‖ * (η₁.ofLp ⬝ᵥ (a y *ᵥ ξ₁.ofLp)) := by rw [h1]; ring
    rw [hscale, abs_mul, abs_of_pos (mul_pos hηn hξn), mul_comm (‖η‖ * ‖ξ‖), mul_assoc]
    exact mul_le_mul_of_nonneg_right habs₁ (mul_pos hηn hξn).le

private theorem nonempty_ellipticChartCoeffs {n : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EucN n) M]
    [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    (hn : 1 ≤ n) (p : M) {r_p : ℝ} (hr_p_pos : 0 < r_p)
    (hKV_sub_t : closedBall (extChartAt (𝓡 n) p p) r_p ⊆ (extChartAt (𝓡 n) p).target)
    {c_haar : ℝ} (hc_haar_pos : 0 < c_haar) (lam₁ : ℝ) :
    Nonempty (EllipticChartCoeffs n p r_p c_haar lam₁) := by
  let V_p : Opens (EucN n) := ⟨ball (extChartAt (𝓡 n) p p) r_p, isOpen_ball⟩
  set ρ_coord := chartCoordDensity (n := n) p c_haar
  set a_p := ellipticChartMatrix (n := n) p c_haar
  set c_p := ellipticChartMass (n := n) p c_haar lam₁
  set φ := extChartAt (𝓡 n) p
  have hV_sub_t : (V_p : Set (EucN n)) ⊆ φ.target := ball_subset_closedBall.trans hKV_sub_t
  have hρ_cd : ContDiffOn ℝ ∞ ρ_coord φ.target := by
    let _ : IsManifold (𝓡 n) ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
    have h1 : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (TauCeti.chartVolumeDensity (I := 𝓡 n) p)
        (trivializationAt (EucN n) (TangentSpace (𝓡 n)) p).baseSet :=
      TauCeti.contMDiffOn_chartVolumeDensity (I := 𝓡 n) (n := ∞) p
    have hsub_base : MapsTo φ.symm φ.target
        (trivializationAt (EucN n) (TangentSpace (𝓡 n)) p).baseSet := by
      intro y hy
      rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := 𝓡 n)]
      exact φ.map_target hy
    exact contDiffOn_const.mul
      ((h1.comp (contMDiffOn_extChartAt_symm p) hsub_base).contDiffOn)
  have hG_entry_cd : ∀ i j : Fin n,
      ContDiffOn ℝ ∞ (fun y ↦ chartStdInvGramMatrix p y i j) φ.target := by
    intro i j
    let _ : IsManifold (𝓡 n) ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
    dsimp only [chartStdInvGramMatrix, Matrix.of_apply]
    refine ContDiffOn.sum fun k _ ↦ ContDiffOn.sum fun l _ ↦ ?_
    have hinv_md : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞
        (fun x ↦ Riemannian.Tensor.chartInvGramMatrix (I := 𝓡 n) p x k l)
        (trivializationAt (EucN n) (TangentSpace (𝓡 n)) p).baseSet :=
      Riemannian.Tensor.contMDiffOn_chartInvGramMatrix_entry (I := 𝓡 n) (n := ∞) p k l
    have hsub_base : MapsTo φ.symm φ.target
        (trivializationAt (EucN n) (TangentSpace (𝓡 n)) p).baseSet := by
      intro y hy
      rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := 𝓡 n)]
      exact φ.map_target hy
    exact (((hinv_md.comp (contMDiffOn_extChartAt_symm p) hsub_base).contDiffOn).mul
      contDiffOn_const).mul contDiffOn_const
  have ha_smooth : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun y ↦ a_p y i j) V_p := fun i j ↦
    ((hρ_cd.mono hV_sub_t).mul ((hG_entry_cd i j).mono hV_sub_t)).congr fun y _ ↦ by
      simp [a_p, ellipticChartMatrix, ρ_coord]
  have hc_smooth : ContDiffOn ℝ ∞ c_p V_p :=
    contDiffOn_const.mul (hρ_cd.mono hV_sub_t)
  have ha_symm : ∀ y ∈ closedBall (φ p) r_p, (a_p y).IsSymm := by
    intro y hy
    ext i j
    have hx_base : φ.symm y ∈ (trivializationAt (EucN n) (TangentSpace (𝓡 n)) p).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := 𝓡 n)]
      exact φ.map_target (hKV_sub_t hy)
    have hinv_symm : (Riemannian.Tensor.chartInvGramMatrix (I := 𝓡 n) p (φ.symm y)).IsSymm := by
      have hherm :=
        (Riemannian.Tensor.posDef_chartGramMatrix (I := 𝓡 n) p hx_base).inv.isHermitian
      rw [Riemannian.Tensor.chartInvGramMatrix_def]
      ext k l
      simpa using hherm.apply k l
    simp only [Matrix.transpose_apply, a_p, ellipticChartMatrix, Matrix.smul_apply, smul_eq_mul,
      chartStdInvGramMatrix_apply]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hinv_symm.apply l k]
    ring
  let Q_quad : EucN n × EucN n → ℝ :=
    fun z ↦ TauCeti.PDE.matrixBilinearForm (a_p z.1) z.2 z.2
  have hfinset_cont : ∀ {s : Set (EucN n × EucN n)} (t : Finset (Fin n))
      (g : Fin n → EucN n × EucN n → ℝ), (∀ i ∈ t, ContinuousOn (g i) s) →
      ContinuousOn (fun z ↦ ∑ i ∈ t, g i z) s := by
    intro s t g hg
    induction t using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert b t hb ih =>
      simp_rw [Finset.sum_insert hb]
      exact (hg b (Finset.mem_insert_self b t)).add
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
  have hQ_cont : ContinuousOn Q_quad (closedBall (φ p) r_p ×ˢ Metric.sphere (0 : EucN n) 1) := by
    have hform : ∀ z : EucN n × EucN n,
        Q_quad z = ∑ i : Fin n, ∑ j : Fin n, z.2.ofLp i * (a_p z.1 i j * z.2.ofLp j) := by
      intro z
      simp [Q_quad, TauCeti.PDE.matrixBilinearForm_apply, dotProduct, Matrix.mulVec,
        Finset.mul_sum]
    rw [funext hform]
    refine hfinset_cont Finset.univ _ fun i _ ↦ hfinset_cont Finset.univ _ fun j _ ↦ ?_
    have hci : Continuous fun z : EucN n × EucN n ↦ z.2.ofLp i :=
      (PiLp.continuous_apply 2 _ i).comp continuous_snd
    have hcj : Continuous fun z : EucN n × EucN n ↦ z.2.ofLp j :=
      (PiLp.continuous_apply 2 _ j).comp continuous_snd
    have haij : ContinuousOn (fun z : EucN n × EucN n ↦ a_p z.1 i j)
        (closedBall (φ p) r_p ×ˢ Metric.sphere (0 : EucN n) 1) := by
      have h1 : ContinuousOn (fun y ↦ a_p y i j) (closedBall (φ p) r_p) :=
        (((hρ_cd.mono hKV_sub_t).mul ((hG_entry_cd i j).mono hKV_sub_t)).congr
          fun y _ ↦ by simp [a_p, ellipticChartMatrix, ρ_coord]).continuousOn
      exact h1.comp continuous_fst.continuousOn fun z hz ↦ hz.1
    exact hci.continuousOn.mul (haij.mul hcj.continuousOn)
  have hQ_pos_on : ∀ z ∈ closedBall (φ p) r_p ×ˢ Metric.sphere (0 : EucN n) 1,
      0 < Q_quad z := by
    rintro ⟨y, ξ_u⟩ ⟨hy, hξ_u⟩
    have hx_base : φ.symm y ∈ (trivializationAt (EucN n) (TangentSpace (𝓡 n)) p).baseSet := by
      rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source (I := 𝓡 n)]
      exact φ.map_target (hKV_sub_t hy)
    have hρ_pos : 0 < ρ_coord y :=
      mul_pos hc_haar_pos (TauCeti.chartVolumeDensity_pos p hx_base)
    have hpd := (Riemannian.Tensor.posDef_chartGramMatrix (I := 𝓡 n) p hx_base).inv
    set b_mod := Module.finBasis ℝ (EucN n)
    set b_std := EuclideanSpace.basisFun (Fin n) ℝ
    let v_mod : Fin (Module.finrank ℝ (EucN n)) → ℝ := fun k ↦ ⟪ξ_u, b_mod k⟫
    have hv_ne : v_mod ≠ 0 := by
      intro hv0
      have hξ0 : ξ_u = 0 := by
        apply ext_inner_right ℝ
        intro z
        rw [inner_zero_left, ← b_mod.sum_repr z, inner_sum]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hvk : v_mod k = 0 := congrFun hv0 k
        rw [real_inner_smul_right, show ⟪ξ_u, b_mod k⟫ = v_mod k from rfl, hvk, mul_zero]
      rw [mem_sphere_zero_iff_norm, hξ0, norm_zero] at hξ_u
      exact zero_ne_one hξ_u
    let g_inv : Fin (Module.finrank ℝ (EucN n)) → Fin (Module.finrank ℝ (EucN n)) → ℝ :=
      fun k l ↦ Riemannian.Tensor.chartInvGramMatrix (I := 𝓡 n) p (φ.symm y) k l
    have hg_inv : ∀ k l,
        Riemannian.Tensor.chartInvGramMatrix (I := 𝓡 n) p (φ.symm y) k l = g_inv k l :=
      fun _ _ ↦ rfl
    have hquad_eq : Q_quad (y, ξ_u) =
        ρ_coord y * star v_mod ⬝ᵥ
          (Riemannian.Tensor.chartInvGramMatrix (I := 𝓡 n) p (φ.symm y) *ᵥ v_mod) := by
      have hexp : ∀ k, v_mod k = ∑ i : Fin n, ξ_u.ofLp i * ⟪b_std i, b_mod k⟫ := fun k ↦ by
        dsimp only [v_mod]
        conv_lhs => rw [← b_std.sum_repr ξ_u]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_smul_left]
        rfl
      simp only [Q_quad, a_p, ellipticChartMatrix, ρ_coord, TauCeti.PDE.matrixBilinearForm_apply,
        star_trivial]
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      congr 1
      simp only [dotProduct, Matrix.mulVec, chartStdInvGramMatrix_apply,
        show (extChartAt (𝓡 n) p).symm y = φ.symm y from rfl, hg_inv,
        Finset.mul_sum, Finset.sum_mul, hexp]
      conv_lhs =>
        arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      conv_lhs =>
        arg 2; ext i; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hquad_eq, Riemannian.Tensor.chartInvGramMatrix_def]
    exact mul_pos hρ_pos (hpd.dotProduct_mulVec_pos hv_ne)
  let ξ₀ : EucN n := EuclideanSpace.single ⟨0, hn⟩ 1
  have hξ₀_sph : ξ₀ ∈ Metric.sphere (0 : EucN n) 1 := by
    rw [mem_sphere_zero_iff_norm]
    simp [ξ₀]
  let K_prod := closedBall (φ p) r_p ×ˢ Metric.sphere (0 : EucN n) 1
  have hK_prod_comp : IsCompact K_prod :=
    (isCompact_closedBall (φ p) r_p).prod (isCompact_sphere (0 : EucN n) 1)
  have hK_prod_ne : K_prod.Nonempty := ⟨(φ p, ξ₀), mem_closedBall_self hr_p_pos.le, hξ₀_sph⟩
  obtain ⟨z_min, hz_min, hmin_le⟩ := hK_prod_comp.exists_isMinOn hK_prod_ne hQ_cont
  obtain ⟨z_max, hz_max, hmax_ge⟩ := hK_prod_comp.exists_isMaxOn hK_prod_ne hQ_cont
  set lam_e := Q_quad z_min
  set Lam_e := Q_quad z_max
  have hlam_pos : 0 < lam_e := hQ_pos_on z_min hz_min
  have hlam_le_Lam : lam_e ≤ Lam_e := isMinOn_iff.mp hmin_le z_max hz_max
  have helliptic : TauCeti.PDE.UniformlyEllipticOn (V_p : Set (EucN n)) a_p lam_e Lam_e :=
    uniformlyEllipticOn_of_sphere_bounds ball_subset_closedBall hlam_pos hlam_le_Lam ha_symm
      (fun y hy ξ hξ ↦ isMinOn_iff.mp hmin_le (y, ξ) ⟨hy, hξ⟩)
      (fun y hy ξ hξ ↦ isMaxOn_iff.mp hmax_ge (y, ξ) ⟨hy, hξ⟩)
  have hVc : IsCompact (closure (V_p : Set (EucN n))) :=
    (isCompact_closedBall (φ p) r_p).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have hcl_sub : closure (V_p : Set (EucN n)) ⊆ φ.target :=
    closure_ball_subset_closedBall.trans hKV_sub_t
  have ha_cont_cl : ContinuousOn a_p (closure (V_p : Set (EucN n))) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦
      (((hρ_cd.mono hcl_sub).mul ((hG_entry_cd i j).mono hcl_sub)).congr
        fun y _ ↦ by simp [a_p, ellipticChartMatrix, ρ_coord]).continuousOn
  have hc_cont_cl : ContinuousOn c_p (closure (V_p : Set (EucN n))) :=
    (contDiffOn_const.mul (hρ_cd.mono hcl_sub)).continuousOn
  have hcoeff_memLp : MemLp (fun y ↦ TauCeti.PDE.energyIntegrand (a_p y) ((0 : EucN n → EucN n) y)
      (c_p y)) ⊤ (volume.restrict (V_p : Set (EucN n))) :=
    TauCeti.PDE.memLp_energyIntegrand_of_continuousOn hVc ha_cont_cl
      (continuousOn_const : ContinuousOn (0 : EucN n → EucN n) _) hc_cont_cl
  exact ⟨⟨ha_smooth, hc_smooth, hcoeff_memLp, lam_e, Lam_e, helliptic⟩⟩

/-- Interior `C^∞` elliptic regularity of a weak `H¹(M)` eigenfunction in a coordinate ball around
`p : M`. -/
private structure LocalSmoothEigenRep (n : ℕ) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [T2Space M] [CompactSpace M]
    [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    (w₀ : TauCeti.Manifold.SobolevH1 (𝓡 n) M) (p : M) where
  r_p : ℝ
  r_p_pos : 0 < r_p
  g_p : EucN n → ℝ
  ball_sub_target : ball (extChartAt (𝓡 n) p p) r_p ⊆ (extChartAt (𝓡 n) p).target
  g_p_cd : ContDiffOn ℝ ∞ g_p (ball (extChartAt (𝓡 n) p p) r_p)
  toLp_ae_eq :
    (fun y ↦ TauCeti.Manifold.SobolevH1.toLp w₀ ((extChartAt (𝓡 n) p).symm y))
      =ᵐ[volume.restrict (ball (extChartAt (𝓡 n) p p) r_p)] g_p

private theorem chart_energy_integrand_eq (c ρ G lam U P : ℝ) :
    c * (ρ * (G - lam * (P * U))) = c * ρ * G + -lam * (c * ρ) * U * P := by
  ring

private theorem dirichlet_sub_smooth_eq_coord_integral.{u} {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [T2Space M] [CompactSpace M]
    [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    (cv : ExtChartAtCoordVolume.{u} n) (p : M) {r : ℝ}
    (hV_sub_t : ball (extChartAt (𝓡 n) p p) r ⊆ (extChartAt (𝓡 n) p).target)
    (lam₁ : ℝ) (u_sm ψ_sm : C^∞⟮𝓡 n, M; ℝ⟯)
    {K_ψ : Set (EucN n)} (hK_sub_V : K_ψ ⊆ ball (extChartAt (𝓡 n) p p) r)
    (hts_ψM : tsupport (ψ_sm : M → ℝ) ⊆ (extChartAt (𝓡 n) p).symm '' K_ψ) :
    TauCeti.Manifold.SobolevH1.dirichletForm
        (TauCeti.Manifold.SobolevH1.ofSmooth u_sm)
        (TauCeti.Manifold.SobolevH1.ofSmooth ψ_sm) -
      lam₁ * ⟪TauCeti.Manifold.SobolevH1.toLp (TauCeti.Manifold.SobolevH1.ofSmooth ψ_sm),
        TauCeti.Manifold.SobolevH1.toLp (TauCeti.Manifold.SobolevH1.ofSmooth u_sm)⟫ =
      ∫ y in ball (extChartAt (𝓡 n) p p) r,
        (cv.c_haar : ℝ) *
          (TauCeti.chartVolumeDensity (I := 𝓡 n) p ((extChartAt (𝓡 n) p).symm y) *
            (⟪TauCeti.Manifold.mgradient (𝓡 n) u_sm ((extChartAt (𝓡 n) p).symm y),
                TauCeti.Manifold.mgradient (𝓡 n) ψ_sm ((extChartAt (𝓡 n) p).symm y)⟫ -
              lam₁ * (ψ_sm ((extChartAt (𝓡 n) p).symm y) *
                u_sm ((extChartAt (𝓡 n) p).symm y)))) ∂volume := by
  rw [TauCeti.Manifold.SobolevH1.dirichletForm_ofSmooth,
    TauCeti.Manifold.SobolevH1.inner_toLp_ofSmooth]
  let U_chart : Set M :=
    (extChartAt (𝓡 n) p).source ∩ extChartAt (𝓡 n) p ⁻¹' ball (extChartAt (𝓡 n) p p) r
  have hU_sub_src : U_chart ⊆ (chartAt (EucN n) p).source := by
    rw [← extChartAt_source (I := 𝓡 n)]
    exact inter_subset_left
  have hU_meas : MeasurableSet U_chart :=
    (isOpen_extChartAt_preimage' p isOpen_ball).measurableSet
  have himg_U : extChartAt (𝓡 n) p '' U_chart = ball (extChartAt (𝓡 n) p p) r := by
    rw [PartialEquiv.image_source_inter_eq',
      PartialEquiv.target_inter_inv_preimage_preimage, inter_eq_right.2 hV_sub_t]
  let f_M : M → ℝ := fun x ↦
    ⟪TauCeti.Manifold.mgradient (𝓡 n) u_sm x,
      TauCeti.Manifold.mgradient (𝓡 n) ψ_sm x⟫ - lam₁ * (ψ_sm x * u_sm x)
  have hsupp_fM : Function.support f_M ⊆ U_chart := by
    intro x hx
    by_contra hxU
    have hx_not_ts : x ∉ tsupport (ψ_sm : M → ℝ) := by
      intro hts
      obtain ⟨y, hy_ts, rfl⟩ := hts_ψM hts
      have hy_V : y ∈ ball (extChartAt (𝓡 n) p p) r := hK_sub_V hy_ts
      exact hxU ⟨(extChartAt (𝓡 n) p).map_target (hV_sub_t hy_V), by
        rw [mem_preimage, (extChartAt (𝓡 n) p).right_inv (hV_sub_t hy_V)]
        exact hy_V⟩
    have hψ_zero : ψ_sm x = 0 := image_eq_zero_of_notMem_tsupport hx_not_ts
    have hgrad_zero : TauCeti.Manifold.mgradient (𝓡 n) ψ_sm x = 0 := by
      rw [TauCeti.Manifold.mgradient_eq_zero_iff]
      have hev0 : (ψ_sm : M → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx_not_ts
      exact hev0.mvfderiv_eq.trans mvfderiv_zero
    have hfx : f_M x ≠ 0 := Function.mem_support.mp hx
    dsimp only [f_M] at hfx
    rw [hgrad_zero, hψ_zero, inner_zero_right, zero_mul, mul_zero, sub_zero] at hfx
    exact hfx rfl
  have hint_uψ : Integrable (fun x ↦ ψ_sm x * u_sm x) (TauCeti.riemannianVolume (𝓡 n) M) :=
    ((map_continuous ψ_sm).mul (map_continuous u_sm)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_grad : Integrable (fun x ↦
      ⟪TauCeti.Manifold.mgradient (𝓡 n) u_sm x,
        TauCeti.Manifold.mgradient (𝓡 n) ψ_sm x⟫) (TauCeti.riemannianVolume (𝓡 n) M) :=
    (TauCeti.Manifold.continuous_inner_mgradient
      (u_sm.contMDiff.of_le (by simp))
      (ψ_sm.contMDiff.of_le (by simp))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlhs_int : (∫ x, ⟪TauCeti.Manifold.mgradient (𝓡 n) u_sm x,
      TauCeti.Manifold.mgradient (𝓡 n) ψ_sm x⟫ ∂TauCeti.riemannianVolume (𝓡 n) M) -
      lam₁ * ∫ x, ψ_sm x * u_sm x ∂TauCeti.riemannianVolume (𝓡 n) M =
      ∫ x in U_chart, f_M x ∂TauCeti.riemannianVolume (𝓡 n) M := by
    rw [← integral_const_mul, ← integral_sub hint_grad (hint_uψ.const_mul lam₁)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxU ↦
      Function.notMem_support.mp fun h ↦ hxU (hsupp_fM h)).symm
  rw [hlhs_int, cv.setIntegral_of_subset hU_sub_src hU_meas, himg_U, ← integral_const_mul]

private theorem energyFormH1_ofSmooth_eq_coord_integral.{u} {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [T2Space M] [CompactSpace M]
    [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    (cv : ExtChartAtCoordVolume.{u} n) (p : M) (B_p : LocalRellichBall n p)
    (lam₁ : ℝ) (u_sm ψ_sm : C^∞⟮𝓡 n, M; ℝ⟯)
    (ψ : 𝓓(⟨ball (extChartAt (𝓡 n) p p) B_p.r, isOpen_ball⟩, ℝ))
    (hψ_eq : ∀ y ∈ (extChartAt (𝓡 n) p).target,
      ψ_sm ((extChartAt (𝓡 n) p).symm y) = ψ y) :
    TauCeti.PDE.energyFormH1
        (ellipticChartMatrix (n := n) p (cv.c_haar : ℝ)) 0
        (ellipticChartMass (n := n) p (cv.c_haar : ℝ) lam₁)
        (TauCeti.W1p.restrictL B_p.V_le_Ω (B_p.T (TauCeti.Manifold.SobolevH1.ofSmooth u_sm)))
        (TauCeti.W1p.ofTestFunctionₗ volume ⟨ball (extChartAt (𝓡 n) p p) B_p.r, isOpen_ball⟩ 2 ψ) =
      ∫ y in ball (extChartAt (𝓡 n) p p) B_p.r,
        (cv.c_haar : ℝ) *
          (TauCeti.chartVolumeDensity (I := 𝓡 n) p ((extChartAt (𝓡 n) p).symm y) *
            (⟪TauCeti.Manifold.mgradient (𝓡 n) u_sm ((extChartAt (𝓡 n) p).symm y),
                TauCeti.Manifold.mgradient (𝓡 n) ψ_sm ((extChartAt (𝓡 n) p).symm y)⟫ -
              lam₁ * (ψ_sm ((extChartAt (𝓡 n) p).symm y) *
                u_sm ((extChartAt (𝓡 n) p).symm y)))) ∂volume := by
  have hV_sub_t : ball (extChartAt (𝓡 n) p p) B_p.r ⊆ (extChartAt (𝓡 n) p).target :=
    ball_subset_closedBall.trans (B_p.closedBall_sub_Ω.trans B_p.Ω_sub_target)
  rw [TauCeti.PDE.energyFormH1_def]
  have hu_val_ae : TauCeti.W1p.value
      (TauCeti.W1p.restrictL B_p.V_le_Ω (B_p.T (TauCeti.Manifold.SobolevH1.ofSmooth u_sm)))
      =ᵐ[volume.restrict (ball (extChartAt (𝓡 n) p p) B_p.r)]
      fun y ↦ u_sm ((extChartAt (𝓡 n) p).symm y) :=
    (TauCeti.W1p.value_restrictL_ae B_p.V_le_Ω _).trans
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr B_p.V_le_Ω)
        (B_p.ofSmooth_ae u_sm).1)
  have hu_grad_ae : TauCeti.W1p.gradient
      (TauCeti.W1p.restrictL B_p.V_le_Ω (B_p.T (TauCeti.Manifold.SobolevH1.ofSmooth u_sm)))
      =ᵐ[volume.restrict (ball (extChartAt (𝓡 n) p p) B_p.r)]
      ∇ (fun y ↦ u_sm ((extChartAt (𝓡 n) p).symm y)) :=
    (TauCeti.W1p.gradient_restrictL_ae B_p.V_le_Ω _).trans
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr B_p.V_le_Ω)
        (B_p.ofSmooth_ae u_sm).2)
  have hv_val_ae : TauCeti.W1p.value
      (TauCeti.W1p.ofTestFunctionₗ volume ⟨ball (extChartAt (𝓡 n) p p) B_p.r, isOpen_ball⟩ 2 ψ)
      =ᵐ[volume.restrict (ball (extChartAt (𝓡 n) p p) B_p.r)]
      fun y ↦ ψ_sm ((extChartAt (𝓡 n) p).symm y) := by
    rw [TauCeti.W1p.value_ofTestFunctionₗ]
    filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) 2 ψ,
      ae_restrict_mem isOpen_ball.measurableSet] with y hy hyV
    rw [hy]
    exact (hψ_eq y (hV_sub_t hyV)).symm
  have hv_grad_ae : TauCeti.W1p.gradient
      (TauCeti.W1p.ofTestFunctionₗ volume ⟨ball (extChartAt (𝓡 n) p p) B_p.r, isOpen_ball⟩ 2 ψ)
      =ᵐ[volume.restrict (ball (extChartAt (𝓡 n) p p) B_p.r)]
      ∇ (fun y ↦ ψ_sm ((extChartAt (𝓡 n) p).symm y)) := by
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
    filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 ψ,
      ae_restrict_mem isOpen_ball.measurableSet] with y hy hyV
    rw [hy]
    have hev_eq : (ψ : EucN n → ℝ) =ᶠ[𝓝 y] fun z ↦ ψ_sm ((extChartAt (𝓡 n) p).symm z) := by
      filter_upwards [isOpen_ball.mem_nhds hyV] with z hz
      exact (hψ_eq z (hV_sub_t hz)).symm
    exact Filter.EventuallyEq.gradient_eq hev_eq
  refine integral_congr_ae ?_
  filter_upwards [hu_val_ae, hu_grad_ae, hv_val_ae, hv_grad_ae,
    ae_restrict_mem isOpen_ball.measurableSet] with y huv hug hvv hvg hyV
  have hmb : TauCeti.PDE.matrixBilinearForm (chartStdInvGramMatrix p y)
      (∇ (fun z ↦ ψ_sm ((extChartAt (𝓡 n) p).symm z)) y)
      (∇ (fun z ↦ u_sm ((extChartAt (𝓡 n) p).symm z)) y) =
      ⟪TauCeti.Manifold.mgradient (𝓡 n) u_sm ((extChartAt (𝓡 n) p).symm y),
        TauCeti.Manifold.mgradient (𝓡 n) ψ_sm ((extChartAt (𝓡 n) p).symm y)⟫ :=
    matrixBilinearForm_chartStdInvGramMatrix_eq_inner_mgradient p (hV_sub_t hyV)
      u_sm.contMDiff ψ_sm.contMDiff
  simp only [TauCeti.PDE.energyIntegrand_apply, TauCeti.PDE.jetField_apply, huv, hug,
    hvv, hvg, TauCeti.PDE.driftForm_apply, Pi.zero_apply, inner_zero_left, zero_mul,
    add_zero, ellipticChartMatrix, ellipticChartMass, chartCoordDensity,
    TauCeti.PDE.matrixBilinearForm_smul_apply, TauCeti.PDE.massForm_apply, hmb]
  with_reducible exact (chart_energy_integrand_eq _ _ _ _ _ _).symm

private theorem localSmoothEigen_weak_test.{u} {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [T2Space M] [CompactSpace M]
    [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    (cv : ExtChartAtCoordVolume.{u} n) (p : M) (B_p : LocalRellichBall n p)
    {lam₁ : ℝ} {w₀ : TauCeti.Manifold.SobolevH1 (𝓡 n) M}
    (hw₀_full : ∀ v : TauCeti.Manifold.SobolevH1 (𝓡 n) M,
      TauCeti.Manifold.SobolevH1.dirichletForm w₀ v =
        lam₁ * ⟪TauCeti.Manifold.SobolevH1.toLp w₀, TauCeti.Manifold.SobolevH1.toLp v⟫)
    (hmemLp_Vp : MemLp (fun y ↦ TauCeti.PDE.energyIntegrand
        (ellipticChartMatrix (n := n) p (cv.c_haar : ℝ) y) ((0 : EucN n → EucN n) y)
        (ellipticChartMass (n := n) p (cv.c_haar : ℝ) lam₁ y)) ⊤
      ((volume : Measure (EucN n)).restrict (ball (extChartAt (𝓡 n) p p) B_p.r)))
    (ψ : 𝓓(⟨ball (extChartAt (𝓡 n) p p) B_p.r, isOpen_ball⟩, ℝ)) :
    TauCeti.PDE.energyFormH1
      (ellipticChartMatrix (n := n) p (cv.c_haar : ℝ)) 0
      (ellipticChartMass (n := n) p (cv.c_haar : ℝ) lam₁)
      (TauCeti.W1p.restrictL B_p.V_le_Ω (B_p.T w₀))
      (TauCeti.W1p.ofTestFunctionₗ volume ⟨ball (extChartAt (𝓡 n) p p) B_p.r, isOpen_ball⟩ 2 ψ) =
      0 := by
  have hV_sub_t : ball (extChartAt (𝓡 n) p p) B_p.r ⊆ (extChartAt (𝓡 n) p).target :=
    ball_subset_closedBall.trans (B_p.closedBall_sub_Ω.trans B_p.Ω_sub_target)
  have hts_ψ_t : tsupport (ψ : EucN n → ℝ) ⊆ (extChartAt (𝓡 n) p).target :=
    ψ.tsupport_subset.trans hV_sub_t
  obtain ⟨ψ_fn, hψ_cmd, -, hts_ψM, hψ_eq⟩ :=
    TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq (I := 𝓡 n) (M := M) (n := ∞)
      (c := p) ψ.contDiff ψ.hasCompactSupport hts_ψ_t
  obtain ⟨E_bil, hE_bil⟩ :
      ∃ E_bil : TauCeti.W1p volume ⟨ball (extChartAt (𝓡 n) p p) B_p.r, isOpen_ball⟩ 2 →L[ℝ]
          TauCeti.W1p volume ⟨ball (extChartAt (𝓡 n) p p) B_p.r, isOpen_ball⟩ 2 →L[ℝ] ℝ,
        E_bil = TauCeti.PDE.energyFormH1L (mu := volume)
          (Omega := ⟨ball (extChartAt (𝓡 n) p p) B_p.r, isOpen_ball⟩)
          (a := ellipticChartMatrix (n := n) p (cv.c_haar : ℝ)) (b := 0)
          (c := ellipticChartMass (n := n) p (cv.c_haar : ℝ) lam₁) hmemLp_Vp :=
    ⟨_, rfl⟩
  have hE_apply : ∀ u v,
      E_bil u v = TauCeti.PDE.energyFormH1
        (ellipticChartMatrix (n := n) p (cv.c_haar : ℝ)) 0
        (ellipticChartMass (n := n) p (cv.c_haar : ℝ) lam₁) u v := fun u v ↦ by
    rw [hE_bil, TauCeti.PDE.energyFormH1L_apply]
  have hcont_lhs : Continuous (fun w : TauCeti.Manifold.SobolevH1 (𝓡 n) M ↦
      TauCeti.Manifold.SobolevH1.dirichletForm w
          (TauCeti.Manifold.SobolevH1.ofSmooth ⟨ψ_fn, hψ_cmd⟩) -
        lam₁ * ⟪TauCeti.Manifold.SobolevH1.toLp
            (TauCeti.Manifold.SobolevH1.ofSmooth ⟨ψ_fn, hψ_cmd⟩),
          TauCeti.Manifold.SobolevH1.toLp w⟫) :=
    ((ContinuousLinearMap.apply ℝ ℝ
      (TauCeti.Manifold.SobolevH1.ofSmooth ⟨ψ_fn, hψ_cmd⟩)).continuous.comp
      TauCeti.Manifold.SobolevH1.dirichletForm.continuous).sub
      (continuous_const.mul ((innerSL ℝ (TauCeti.Manifold.SobolevH1.toLp
        (TauCeti.Manifold.SobolevH1.ofSmooth ⟨ψ_fn, hψ_cmd⟩))).continuous.comp
        TauCeti.Manifold.SobolevH1.toLp.continuous))
  have hcont_rhs : Continuous (fun w : TauCeti.Manifold.SobolevH1 (𝓡 n) M ↦
      E_bil (TauCeti.W1p.restrictL B_p.V_le_Ω (B_p.T w))
        (TauCeti.W1p.ofTestFunctionₗ volume ⟨ball (extChartAt (𝓡 n) p p) B_p.r, isOpen_ball⟩
          2 ψ)) :=
    (ContinuousLinearMap.apply ℝ ℝ
      (TauCeti.W1p.ofTestFunctionₗ volume ⟨ball (extChartAt (𝓡 n) p p) B_p.r, isOpen_ball⟩
        2 ψ)).continuous.comp
      (E_bil.continuous.comp
        ((TauCeti.W1p.restrictL (mu := volume) (Omega := B_p.Ω)
          (U := ⟨ball (extChartAt (𝓡 n) p p) B_p.r, isOpen_ball⟩) (p := 2)
          B_p.V_le_Ω).continuous.comp B_p.T.continuous))
  have hall : ∀ w : TauCeti.Manifold.SobolevH1 (𝓡 n) M,
      TauCeti.Manifold.SobolevH1.dirichletForm w
          (TauCeti.Manifold.SobolevH1.ofSmooth ⟨ψ_fn, hψ_cmd⟩) -
        lam₁ * ⟪TauCeti.Manifold.SobolevH1.toLp
            (TauCeti.Manifold.SobolevH1.ofSmooth ⟨ψ_fn, hψ_cmd⟩),
          TauCeti.Manifold.SobolevH1.toLp w⟫ =
      E_bil (TauCeti.W1p.restrictL B_p.V_le_Ω (B_p.T w))
        (TauCeti.W1p.ofTestFunctionₗ volume ⟨ball (extChartAt (𝓡 n) p p) B_p.r, isOpen_ball⟩
          2 ψ) := fun w ↦ by
    induction w using TauCeti.Manifold.SobolevH1.induction_on with
    | hp => exact isClosed_eq hcont_lhs hcont_rhs
    | h u_sm =>
      rw [hE_apply]
      exact (dirichlet_sub_smooth_eq_coord_integral cv p hV_sub_t lam₁ u_sm ⟨ψ_fn, hψ_cmd⟩
        ψ.tsupport_subset hts_ψM).trans
        (energyFormH1_ofSmooth_eq_coord_integral cv p B_p lam₁ u_sm ⟨ψ_fn, hψ_cmd⟩ ψ hψ_eq).symm
  have h0 : TauCeti.Manifold.SobolevH1.dirichletForm w₀
        (TauCeti.Manifold.SobolevH1.ofSmooth ⟨ψ_fn, hψ_cmd⟩) -
      lam₁ * ⟪TauCeti.Manifold.SobolevH1.toLp
          (TauCeti.Manifold.SobolevH1.ofSmooth ⟨ψ_fn, hψ_cmd⟩),
        TauCeti.Manifold.SobolevH1.toLp w₀⟫ = 0 := by
    rw [real_inner_comm, hw₀_full (TauCeti.Manifold.SobolevH1.ofSmooth ⟨ψ_fn, hψ_cmd⟩), sub_self]
  rw [← hE_apply]
  exact (hall w₀).symm.trans h0

private theorem nonempty_localSmoothEigenRep.{u} {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [T2Space M] [CompactSpace M]
    [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    (hn : 1 ≤ n) (cv : ExtChartAtCoordVolume.{u} n)
    {lam₁ : ℝ} {w₀ : TauCeti.Manifold.SobolevH1 (𝓡 n) M}
    (hw₀_full : ∀ v : TauCeti.Manifold.SobolevH1 (𝓡 n) M,
      TauCeti.Manifold.SobolevH1.dirichletForm w₀ v =
        lam₁ * ⟪TauCeti.Manifold.SobolevH1.toLp w₀, TauCeti.Manifold.SobolevH1.toLp v⟫)
    (p : M) :
    Nonempty (LocalSmoothEigenRep n w₀ p) := by
  obtain ⟨B_p⟩ := nonempty_localRellichBall n (M := M) p
  let r_p := B_p.r
  have hr_p_pos : 0 < r_p := B_p.r_pos
  let φ := extChartAt (𝓡 n) p
  let V_p : Opens (EucN n) := ⟨ball (φ p) r_p, isOpen_ball⟩
  have hKV_sub_t : closedBall (φ p) r_p ⊆ φ.target := B_p.closedBall_sub_Ω.trans B_p.Ω_sub_target
  have hV_sub_t : (V_p : Set (EucN n)) ⊆ φ.target := ball_subset_closedBall.trans hKV_sub_t
  let a_p := ellipticChartMatrix (n := n) p (cv.c_haar : ℝ)
  let c_p := ellipticChartMass (n := n) p (cv.c_haar : ℝ) lam₁
  obtain ⟨ec⟩ := nonempty_ellipticChartCoeffs (n := n) (M := M) hn p hr_p_pos hKV_sub_t
    cv.c_haar_pos lam₁
  have hmemLp_Vp : MemLp (fun y ↦ TauCeti.PDE.energyIntegrand (a_p y) ((0 : EucN n → EucN n) y)
      (c_p y)) ⊤ ((volume : Measure (EucN n)).restrict (V_p : Set (EucN n))) := ec.coeff_memLp
  let u_loc : TauCeti.W1p volume V_p 2 := TauCeti.W1p.restrictL B_p.V_le_Ω (B_p.T w₀)
  have hweak_w1p0 : ∀ v : TauCeti.W1p0 volume V_p 2,
      TauCeti.PDE.energyFormH1 a_p 0 c_p u_loc (v : TauCeti.W1p volume V_p 2) =
        ∫ y in V_p, (0 : EucN n → ℝ) y *
          TauCeti.W1p.value (v : TauCeti.W1p volume V_p 2) y := by
    intro v
    simp only [Pi.zero_apply, zero_mul, integral_zero]
    let Λ_clm : TauCeti.W1p volume V_p 2 →L[ℝ] ℝ :=
      TauCeti.PDE.energyFormH1L (mu := volume) (Omega := V_p) (a := a_p) (b := 0) (c := c_p)
        hmemLp_Vp u_loc
    have hker_closed : IsClosed {z : TauCeti.W1p volume V_p 2 | Λ_clm z = 0} :=
      isClosed_eq Λ_clm.continuous continuous_const
    have hker_test : ∀ ψ : 𝓓(V_p, ℝ),
        TauCeti.W1p.ofTestFunctionₗ volume V_p 2 ψ ∈
          {z : TauCeti.W1p volume V_p 2 | Λ_clm z = 0} := by
      intro ψ
      change TauCeti.PDE.energyFormH1L (mu := volume) (Omega := V_p) (a := a_p) (b := 0) (c := c_p)
        hmemLp_Vp u_loc (TauCeti.W1p.ofTestFunctionₗ volume V_p 2 ψ) = 0
      rw [TauCeti.PDE.energyFormH1L_apply]
      exact localSmoothEigen_weak_test cv p B_p hw₀_full hmemLp_Vp ψ
    have hmem := TauCeti.w1p0Submodule_subset_of_isClosed hker_closed hker_test v.2
    change TauCeti.PDE.energyFormH1L (mu := volume) (Omega := V_p) (a := a_p) (b := 0) (c := c_p)
      hmemLp_Vp u_loc v.1 = 0 at hmem
    rwa [TauCeti.PDE.energyFormH1L_apply] at hmem
  obtain ⟨g_p, hg_p_cd, hg_p_ae⟩ :=
    ec.elliptic.exists_contDiffOn_ae_eq_of_contDiffOn ec.a_smooth contDiffOn_const ec.c_smooth
      (f := 0) (fun x hx ↦ ⟨V_p, hx, fun k ↦ ⟨0, by
        rw [← TauCeti.Wkp.valueL_apply, map_zero]
        exact Lp.coeFn_zero _ _ _⟩⟩) hweak_w1p0
  have hval_u_loc : (fun y ↦ TauCeti.Manifold.SobolevH1.toLp w₀ (φ.symm y))
      =ᵐ[volume.restrict (V_p : Set (EucN n))] g_p := by
    have h1 := (TauCeti.W1p.value_restrictL_ae B_p.V_le_Ω (B_p.T w₀)).trans
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr B_p.V_le_Ω)
        (B_p.value_ae w₀))
    exact h1.symm.trans hg_p_ae
  exact ⟨⟨r_p, hr_p_pos, g_p, hV_sub_t, hg_p_cd, hval_u_loc⟩⟩

/-- **Existence of a Positive Variational First Eigenvalue and Smooth Eigenfunction**:
on any closed connected nontrivial smooth `n`-dimensional Riemannian manifold `M` (`1 ≤ n`),
there exist `λ₁ > 0` and a smooth nonconstant zero-mean eigenfunction `φ_eig : C^∞⟮𝓡 n, M; ℝ⟯`
such that:
1. `∀ x : M, laplaceBeltrami (𝓡 n) φ_eig x = -λ₁ * φ_eig x`,
2. `∃ x y : M, φ_eig y < φ_eig x`,
3. `∀ u : C^∞⟮𝓡 n, M; ℝ⟯, λ₁ * ∫ x, (u x - ⨍ y, u y ∂dV) ^ 2 ∂dV ≤
     ∫ x, ‖mgradient (𝓡 n) u x‖ ^ 2 ∂dV`. -/
private structure SmoothFirstEigenfunction (n : ℕ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [T2Space M] [CompactSpace M]
    [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)] where
  lam₁ : ℝ
  φ_eig : C^∞⟮𝓡 n, M; ℝ⟯
  lam₁_pos : 0 < lam₁
  eig_eq : ∀ x : M, TauCeti.Manifold.laplaceBeltrami (𝓡 n) φ_eig x = -lam₁ * φ_eig x
  nonconst : ∃ x y : M, φ_eig y < φ_eig x
  rayleigh_smooth :
    ∀ u : C^∞⟮𝓡 n, M; ℝ⟯,
      lam₁ * ∫ x, (u x - ⨍ y, u y ∂TauCeti.riemannianVolume (𝓡 n) M) ^ 2
          ∂TauCeti.riemannianVolume (𝓡 n) M ≤
        ∫ x, ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂TauCeti.riemannianVolume (𝓡 n) M

private theorem nonempty_smoothFirstEigenfunction.{u} {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [T2Space M] [CompactSpace M]
    [PreconnectedSpace M] [Nontrivial M] [IsManifold (𝓡 n) ∞ M]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    (hn : 1 ≤ n) :
    Nonempty (SmoothFirstEigenfunction n M) := by
  set dV := TauCeti.riemannianVolume (𝓡 n) M
  have hvol_pos : 0 < dV.real univ := by
    obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
    have hpos : 0 < dV univ := isOpen_univ.measure_pos dV ⟨x₀, mem_univ x₀⟩
    exact ENNReal.toReal_pos hpos.ne' (measure_ne_top dV univ)
  obtain ⟨ep⟩ := nonempty_variationalFirstEigenpair n M
  rcases ep with ⟨lam₁, w₀, hlam₁_pos, hw₀_ne, hw₀_int0, hw₀_full, hrayleigh_smooth⟩
  obtain ⟨cv⟩ := nonempty_extChartAtCoordVolume.{u} n
  let rep : ∀ p : M, LocalSmoothEigenRep n w₀ p :=
    fun p ↦ (nonempty_localSmoothEigenRep hn cv hw₀_full p).some
  let U_loc : M → Set M := fun p ↦
    (extChartAt (𝓡 n) p).source ∩
      extChartAt (𝓡 n) p ⁻¹' ball (extChartAt (𝓡 n) p p) (rep p).r_p
  have hU_loc_open : ∀ p : M, IsOpen (U_loc p) := fun p ↦
    isOpen_extChartAt_preimage' p isOpen_ball
  have hp_U_loc : ∀ p : M, p ∈ U_loc p := fun p ↦
    ⟨mem_extChartAt_source p, mem_ball_self (rep p).r_p_pos⟩
  let f_loc : M → M → ℝ := fun p x ↦ (rep p).g_p (extChartAt (𝓡 n) p x)
  have hf_loc_cmd : ∀ p : M, ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (f_loc p) (U_loc p) := fun p ↦ by
    have h1 : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (rep p).g_p
        (ball (extChartAt (𝓡 n) p p) (rep p).r_p) :=
      (rep p).g_p_cd.contMDiffOn
    have h2 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (extChartAt (𝓡 n) p) (U_loc p) :=
      (contMDiffOn_extChartAt (I := 𝓡 n) (x := p) (n := ∞)).mono
        (inter_subset_left.trans (by rw [extChartAt_source]))
    exact h1.comp h2 fun _ hx ↦ hx.2
  have hf_loc_ae_dV : ∀ p : M,
      (TauCeti.Manifold.SobolevH1.toLp w₀ : M → ℝ) =ᵐ[dV.restrict (U_loc p)] f_loc p := by
    intro p
    set φ := extChartAt (𝓡 n) p
    set B_p := ball (φ p) (rep p).r_p
    let f_pw : M → ℝ := (U_loc p).piecewise (f_loc p) (fun _ ↦ 0)
    let diff_ind : M → ℝ≥0∞ := fun x ↦
      ENNReal.ofReal |(TauCeti.Manifold.SobolevH1.toLp w₀ : M → ℝ) x - f_pw x|
    have hdiff_meas : Measurable diff_ind := by
      have hm1 : Measurable (TauCeti.Manifold.SobolevH1.toLp w₀ : M → ℝ) :=
        (Lp.stronglyMeasurable _).measurable
      have hm2 : Measurable f_pw :=
        ContinuousOn.measurable_piecewise (hf_loc_cmd p).continuousOn continuousOn_const
          (hU_loc_open p).measurableSet
      exact ENNReal.measurable_ofReal.comp (_root_.continuous_abs.measurable.comp (hm1.sub hm2))
    have hlint0 : ∫⁻ x in U_loc p, diff_ind x ∂dV = 0 := by
      rw [cv.setLIntegral_inter_preimage p isOpen_ball (rep p).ball_sub_target]
      have hae_z : (fun y ↦ ENNReal.ofReal (TauCeti.chartVolumeDensity (I := 𝓡 n) p (φ.symm y)) *
          diff_ind (φ.symm y)) =ᵐ[volume.restrict B_p] 0 := by
        filter_upwards [(rep p).toLp_ae_eq, ae_restrict_mem isOpen_ball.measurableSet]
          with y hy hyB
        have hxU : φ.symm y ∈ U_loc p :=
          ⟨φ.map_target ((rep p).ball_sub_target hyB),
            by rw [mem_preimage, φ.right_inv ((rep p).ball_sub_target hyB)]; exact hyB⟩
        have hfl : f_loc p (φ.symm y) = (rep p).g_p y := by
          dsimp only [f_loc]
          rw [φ.right_inv ((rep p).ball_sub_target hyB)]
        have hy' : (TauCeti.Manifold.SobolevH1.toLp w₀ : M → ℝ) (φ.symm y) = (rep p).g_p y := hy
        simp [diff_ind, f_pw, piecewise_eq_of_mem _ _ _ hxU, hfl, hy']
      rw [lintegral_congr_ae hae_z]
      simp
    have hae_z := (lintegral_eq_zero_iff hdiff_meas).mp hlint0
    filter_upwards [hae_z, ae_restrict_mem (hU_loc_open p).measurableSet] with x hx hxU
    dsimp only [diff_ind, f_pw] at hx
    rw [Pi.zero_apply, piecewise_eq_of_mem _ _ _ hxU, ENNReal.ofReal_eq_zero] at hx
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hx)
  have hf_overlap : ∀ (p q : M) {x : M}, x ∈ U_loc p → x ∈ U_loc q →
      f_loc p x = f_loc q x := by
    intro p q x hxp hxq
    set W := U_loc p ∩ U_loc q
    have hW_open : IsOpen W := (hU_loc_open p).inter (hU_loc_open q)
    have hae_W : f_loc p =ᵐ[dV.restrict W] f_loc q := by
      have hpW := ae_restrict_of_ae_restrict_of_subset (inter_subset_left : W ⊆ U_loc p)
        (hf_loc_ae_dV p)
      have hqW := ae_restrict_of_ae_restrict_of_subset (inter_subset_right : W ⊆ U_loc q)
        (hf_loc_ae_dV q)
      filter_upwards [hpW, hqW] with z hzp hzq using hzp.symm.trans hzq
    by_contra hne
    let D := {z ∈ W | f_loc p z ≠ f_loc q z}
    have hD_open : IsOpen D := by
      have hcp : ContinuousOn (f_loc p) W := (hf_loc_cmd p).continuousOn.mono inter_subset_left
      have hcq : ContinuousOn (f_loc q) W := (hf_loc_cmd q).continuousOn.mono inter_subset_right
      have hD_eq : D = W ∩ (fun z ↦ (f_loc p z, f_loc q z)) ⁻¹' (diagonal ℝ)ᶜ := by
        ext z
        simp [D]
      rw [hD_eq]
      exact (hcp.prodMk hcq).isOpen_inter_preimage hW_open isClosed_diagonal.isOpen_compl
    have hD_pos : 0 < dV D := hD_open.measure_pos dV ⟨x, ⟨hxp, hxq⟩, hne⟩
    have hD_zero : dV D = 0 := by
      have h1 := ae_iff.mp hae_W
      rw [Measure.restrict_apply' hW_open.measurableSet] at h1
      convert h1 using 2
      ext z
      simp [D, and_comm]
    exact hD_pos.ne' hD_zero
  let φ_glued : M → ℝ := fun x ↦ f_loc x x
  have hφ_eq_on : ∀ p : M, ∀ x ∈ U_loc p, φ_glued x = f_loc p x := fun p x hx ↦
    hf_overlap x p (hp_U_loc x) hx
  have hφ_cmd : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ φ_glued := fun p ↦
    (((hf_loc_cmd p).contMDiffAt ((hU_loc_open p).mem_nhds (hp_U_loc p))).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem ((hU_loc_open p).mem_nhds (hp_U_loc p)) (hφ_eq_on p)))
  let φ_eig : C^∞⟮𝓡 n, M; ℝ⟯ := ⟨φ_glued, hφ_cmd⟩
  obtain ⟨t_cov, -, ht_cov⟩ := isCompact_univ.elim_nhds_subcover U_loc
    fun p _ ↦ (hU_loc_open p).mem_nhds (hp_U_loc p)
  have hw₀_ae_φ : (TauCeti.Manifold.SobolevH1.toLp w₀ : M → ℝ) =ᵐ[dV] φ_eig := by
    refine ae_iff.mpr ?_
    let E_bad := {x : M | (TauCeti.Manifold.SobolevH1.toLp w₀ : M → ℝ) x ≠ φ_eig x}
    change dV E_bad = 0
    have hsub : E_bad ⊆ ⋃ p ∈ t_cov, (E_bad ∩ U_loc p) := fun x hx ↦ by
      obtain ⟨p, hp_mem, hxp⟩ := mem_iUnion₂.mp (ht_cov (mem_univ x))
      exact mem_iUnion₂.mpr ⟨p, hp_mem, hx, hxp⟩
    refine measure_mono_null hsub (measure_biUnion_null_iff t_cov.countable_toSet |>.mpr ?_)
    intro p _
    have hae_p :
        (TauCeti.Manifold.SobolevH1.toLp w₀ : M → ℝ) =ᵐ[dV.restrict (U_loc p)] φ_eig := by
      filter_upwards [hf_loc_ae_dV p, ae_restrict_mem (hU_loc_open p).measurableSet] with x hx hxU
      exact hx.trans (hφ_eq_on p x hxU).symm
    have h0 := ae_iff.mp hae_p
    rwa [Measure.restrict_apply' (hU_loc_open p).measurableSet] at h0
  have hw₀_eq_ofSmooth : w₀ = TauCeti.Manifold.SobolevH1.ofSmooth φ_eig := by
    apply TauCeti.Manifold.SobolevH1.toLp_injective (I := 𝓡 n) (M := M)
    exact Lp.ext (hw₀_ae_φ.trans (TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq φ_eig).symm)
  have heig_classical : ∀ x : M,
      TauCeti.Manifold.laplaceBeltrami (𝓡 n) φ_eig x = -lam₁ * φ_eig x := by
    let r_fn : M → ℝ := fun x ↦
      -TauCeti.Manifold.laplaceBeltrami (𝓡 n) φ_eig x - lam₁ * φ_eig x
    have hr_cmd : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ r_fn := by
      have _ : IsManifold (𝓡 n) ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
      have hΔ : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (TauCeti.Manifold.laplaceBeltrami (𝓡 n) φ_eig) :=
        TauCeti.Manifold.contMDiff_laplaceBeltrami (I := 𝓡 n) (n := ∞) (m := ∞) (k := ∞)
          (by simp) (by simp) φ_eig.contMDiff
      exact hΔ.neg.sub (contMDiff_const.mul φ_eig.contMDiff)
    let r_sm : C^∞⟮𝓡 n, M; ℝ⟯ := ⟨r_fn, hr_cmd⟩
    have htest := hw₀_full (TauCeti.Manifold.SobolevH1.ofSmooth r_sm)
    rw [hw₀_eq_ofSmooth, TauCeti.Manifold.SobolevH1.dirichletForm_comm,
      TauCeti.Manifold.SobolevH1.dirichletForm_ofSmooth_right,
      TauCeti.Manifold.SobolevH1.inner_toLp_ofSmooth] at htest
    have hint_r : Integrable (fun x ↦ r_fn x ^ 2) dV :=
      (hr_cmd.continuous.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_eq0 : ∫ x, r_fn x ^ 2 ∂dV = 0 := by
      have h1_eq : (∫ x,
          TauCeti.Manifold.SobolevH1.toLp (TauCeti.Manifold.SobolevH1.ofSmooth r_sm) x *
            -TauCeti.Manifold.laplaceBeltrami (𝓡 n) φ_eig x ∂dV) =
          ∫ x, r_fn x * -TauCeti.Manifold.laplaceBeltrami (𝓡 n) φ_eig x ∂dV := by
        refine integral_congr_ae ?_
        filter_upwards [TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq r_sm] with x hx
        rw [hx]; rfl
      rw [h1_eq] at htest
      have hint_a : Integrable (fun x ↦
          r_fn x * -TauCeti.Manifold.laplaceBeltrami (𝓡 n) φ_eig x) dV :=
        (hr_cmd.continuous.mul (TauCeti.Manifold.continuous_laplaceBeltrami
          (φ_eig.contMDiff.of_le (by simp))).neg).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_b : Integrable (fun x ↦ lam₁ * (φ_eig x * r_fn x)) dV :=
        ((contMDiff_const.mul
          (φ_eig.contMDiff.mul hr_cmd)).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hsub_z : ∫ x, (r_fn x * -TauCeti.Manifold.laplaceBeltrami (𝓡 n) φ_eig x -
          lam₁ * (φ_eig x * r_fn x)) ∂dV = 0 := by
        have h2_eq : ∫ x, lam₁ * (φ_eig x * r_fn x) ∂dV = lam₁ * ∫ x, φ_eig x * r_sm x ∂dV :=
          integral_const_mul lam₁ _
        rw [integral_sub hint_a hint_b, h2_eq]
        exact sub_eq_zero.mpr htest
      refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).trans hsub_z
      dsimp only [r_fn]
      ring
    have hr_eq0 : r_fn = 0 := by
      have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_r).mp hint_eq0
      have hsq0 : (fun x ↦ r_fn x ^ 2) = 0 :=
        (hr_cmd.continuous.pow 2).ae_eq_iff_eq dV continuous_zero |>.mp hae0
      ext x
      exact pow_eq_zero_iff two_ne_zero |>.mp (congrFun hsq0 x)
    intro x
    have hx0 : r_fn x = 0 := congrFun hr_eq0 x
    dsimp only [r_fn] at hx0
    linarith
  have hφ_mean0 : ∫ x, φ_eig x ∂dV = 0 := by
    rw [hw₀_eq_ofSmooth,
      integral_congr_ae (TauCeti.Manifold.SobolevH1.toLp_ofSmooth_ae_eq φ_eig)] at hw₀_int0
    exact hw₀_int0
  have hφ_nonconst : ∃ x y : M, φ_eig y < φ_eig x := by
    have hne0 : ∃ z : M, φ_eig z ≠ 0 := by
      by_contra hall0
      push Not at hall0
      have hφ0 : φ_eig = 0 := by ext z; exact hall0 z
      apply hw₀_ne
      rw [hw₀_eq_ofSmooth, hφ0, map_zero]
    obtain ⟨z₀, hz₀⟩ := hne0
    by_contra hle_all
    push Not at hle_all
    have hconst : ∀ x : M, φ_eig x = φ_eig z₀ := fun x ↦
      le_antisymm (hle_all x z₀) (hle_all z₀ x)
    have hint_c : ∫ x, φ_eig x ∂dV = φ_eig z₀ * dV.real univ := by
      rw [integral_congr_ae (Eventually.of_forall hconst), integral_const, smul_eq_mul, mul_comm]
    rw [hφ_mean0] at hint_c
    exact hz₀ ((mul_eq_zero.mp hint_c.symm).resolve_right hvol_pos.ne')
  exact ⟨⟨lam₁, φ_eig, hlam₁_pos, heig_classical, hφ_nonconst, hrayleigh_smooth⟩⟩

end SmoothFirstEigenfunction

/-! ### 2. Kato Parallel Frame and Andrews–Clutterbuck Sharp Bound on `SmoothBoundary` -/

section SmoothAndrewsClutterbuck

/-- Smooth Riesz tangential projection `Euc d → TangentSpace (𝓡 n) x` for an immersion `f`. -/
private def immersionAmbientToTangent (n : ℕ) {d : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    (f : M → Euc d) (x : M) (z : Euc d) : TangentSpace (𝓡 n) x :=
  Riemannian.Tensor.rieszDual (I := 𝓡 n) x ((innerSL ℝ z).comp (mvfderiv (𝓡 n) f x))

private theorem mvfderiv_immersionAmbientToTangent_of_orth {n d : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    {f ν : M → Euc d}
    (hf_iso : ∀ (x : M) (u v : TangentSpace (𝓡 n) x),
      ⟪mvfderiv (𝓡 n) f x u, mvfderiv (𝓡 n) f x v⟫ = ⟪u, v⟫)
    (hν_orth : ∀ (x : M) (u : TangentSpace (𝓡 n) x), ⟪ν x, mvfderiv (𝓡 n) f x u⟫ = 0)
    (hspan_ν : ∀ (x : M) {w : Euc d},
      (∀ u : TangentSpace (𝓡 n) x, ⟪w, mvfderiv (𝓡 n) f x u⟫ = 0) → w = ⟪ν x, w⟫ • ν x)
    (x : M) {z : Euc d} (horth : ⟪ν x, z⟫ = 0) :
    mvfderiv (𝓡 n) f x (immersionAmbientToTangent n f x z) = z := by
  set v := immersionAmbientToTangent n f x z
  set w_amb := mvfderiv (𝓡 n) f x v
  have hdiff_orth : ∀ u : TangentSpace (𝓡 n) x,
      ⟪w_amb - z, mvfderiv (𝓡 n) f x u⟫ = 0 := by
    intro u
    rw [inner_sub_left, hf_iso x v u]
    dsimp only [v, immersionAmbientToTangent]
    rw [Riemannian.Tensor.inner_rieszDual, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      sub_self]
  have hspan := hspan_ν x hdiff_orth
  have hν_diff : ⟪ν x, w_amb - z⟫ = 0 := by
    rw [inner_sub_right, hν_orth x v, horth, sub_self]
  rw [hν_diff, zero_smul] at hspan
  exact sub_eq_zero.mp hspan

private theorem contMDiff_immersionAmbientToTangent_along {n d : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EucN n) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    {f : M → Euc d} (hf_cmd : ContMDiff (𝓡 n) 𝓘(ℝ, Euc d) ∞ f)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ)
    {z : ℝ → Euc d} (hz : ContDiff ℝ ∞ z) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun t ↦ TotalSpace.mk' (EucN n) (γ t) (immersionAmbientToTangent n f (γ t) (z t))) := by
  intro t₀
  set b_amb := EuclideanSpace.basisFun (Fin d) ℝ
  have h_eq_mgrad : ∀ (b : Euc d) (x : M),
      immersionAmbientToTangent n f x b =
        TauCeti.Manifold.mgradient (𝓡 n) (fun y ↦ ⟪b, f y⟫) x := by
    intro b x
    apply ext_inner_right ℝ
    intro u
    dsimp only [immersionAmbientToTangent]
    rw [Riemannian.Tensor.inner_rieszDual, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      TauCeti.Manifold.inner_mgradient]
    have hcomp := TauCeti.mvfderiv_comp_apply_of_differentiableAt
      (g := f) (φ := innerSL ℝ b) (innerSL ℝ b).differentiableAt
      ((hf_cmd x).mdifferentiableAt (by simp)) u
    rw [(innerSL ℝ b).fderiv, innerSL_apply_apply] at hcomp
    exact hcomp.symm
  have h_each : ∀ k : Fin d,
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
        (fun t : ℝ ↦ TotalSpace.mk' (EucN n) (γ t)
          (immersionAmbientToTangent n f (γ t) (b_amb k))) := by
    intro k
    let _ : IsManifold (𝓡 n) ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
    have hg_cmd : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ (fun y : M ↦ ⟪b_amb k, f y⟫) :=
      (innerSL ℝ (b_amb k)).contDiff.contMDiff.comp hf_cmd
    have hsec : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
        (fun y : M ↦ TotalSpace.mk' (EucN n) y (immersionAmbientToTangent n f y (b_amb k))) := by
      have hm := TauCeti.Manifold.contMDiff_mgradient (I := 𝓡 n) (n := ∞) (by simpa using hg_cmd)
      exact hm.congr fun y ↦ congrArg (TotalSpace.mk' (EucN n) y) (h_eq_mgrad (b_amb k) y)
    exact hsec.comp hγ
  have hsum_eq : ∀ t : ℝ, immersionAmbientToTangent n f (γ t) (z t) =
      ∑ k : Fin d, ⟪b_amb k, z t⟫ • immersionAmbientToTangent n f (γ t) (b_amb k) := by
    intro t
    apply ext_inner_right ℝ
    intro u
    dsimp only [immersionAmbientToTangent]
    rw [Riemannian.Tensor.inner_rieszDual, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      sum_inner]
    conv_lhs => rw [← b_amb.sum_repr' (z t)]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_left, Riemannian.Tensor.inner_rieszDual,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [← contMDiffWithinAt_univ]
  refine (TauCeti.Manifold.contMDiffWithinAt_sectionCoord_iff (F := EucN n) γ
    (fun t ↦ immersionAmbientToTangent n f (γ t) (z t)) (s := univ) (x := γ t₀) (t := t₀)
    (hγ t₀).contMDiffWithinAt (FiberBundle.mem_baseSet_trivializationAt _ _ _)).mp ?_
  have hcoord_sum : TauCeti.Manifold.sectionCoord ℝ (F := EucN n) γ
      (fun t ↦ immersionAmbientToTangent n f (γ t) (z t)) (γ t₀) =
      fun t ↦ ∑ k : Fin d, ⟪b_amb k, z t⟫ •
        TauCeti.Manifold.sectionCoord ℝ (F := EucN n) γ
          (fun s ↦ immersionAmbientToTangent n f (γ s) (b_amb k)) (γ t₀) t := by
    ext1 t
    simp only [TauCeti.Manifold.sectionCoord_apply, hsum_eq t, map_sum, map_smul]
  rw [hcoord_sum, contMDiffWithinAt_univ]
  have hcd_all : ContDiffAt ℝ ∞
      (fun t : ℝ ↦ ∑ k : Fin d, ⟪b_amb k, z t⟫ •
        TauCeti.Manifold.sectionCoord ℝ (F := EucN n) γ
          (fun s ↦ immersionAmbientToTangent n f (γ s) (b_amb k)) (γ t₀) t) t₀ := by
    refine ContDiffAt.sum fun k _ ↦ ?_
    have hc_k : ContDiffAt ℝ ∞ (fun t : ℝ ↦ ⟪b_amb k, z t⟫) t₀ :=
      ((innerSL ℝ (b_amb k)).contDiff.comp hz).contDiffAt
    have hs_k_md : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EucN n) ∞
        (TauCeti.Manifold.sectionCoord ℝ (F := EucN n) γ
          (fun s ↦ immersionAmbientToTangent n f (γ s) (b_amb k)) (γ t₀)) univ t₀ :=
      (TauCeti.Manifold.contMDiffWithinAt_sectionCoord_iff (F := EucN n) γ _
        (s := univ) (x := γ t₀) (t := t₀)
        (hγ t₀).contMDiffWithinAt (FiberBundle.mem_baseSet_trivializationAt _ _ _)).mpr
        ((h_each k) t₀).contMDiffWithinAt
    rw [contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt] at hs_k_md
    exact hc_k.smul hs_k_md
  exact hcd_all.contMDiffAt

/-- Smooth Riesz tangential projection `Euc d → TangentSpace (𝓡 (d - 1)) x` on `SmoothBoundary`. -/
private def smoothAmbientToTangent {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (β : ℝ) (hβ : smoothBetaThreshold P < β) (x : SmoothBoundary P hd β hβ) (z : Euc d) :
    TangentSpace (𝓡 (d - 1)) x :=
  immersionAmbientToTangent (d - 1) (smoothBoundaryImmersion P hd β hβ) x z

/-- When `z ∈ (ℝ ∙ smoothUnitNormal x)ᗮ`, `smoothBoundaryImmersion`'s differential recovers `z`
from `smoothAmbientToTangent x z`. -/
private theorem mvfderiv_smoothAmbientToTangent_of_orth {d : ℕ} (P : ConvexPolytope d)
    (hd : 3 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β)
    (x : SmoothBoundary P hd β hβ) {z : Euc d}
    (horth : ⟪smoothUnitNormal P hd β hβ x, z⟫ = 0) :
    mvfderiv (𝓡 (d - 1)) (smoothBoundaryImmersion P hd β hβ) x
        (smoothAmbientToTangent P hd β hβ x z) = z :=
  mvfderiv_immersionAmbientToTangent_of_orth
    (fun y u v ↦ (inner_mvfderiv_smoothBoundaryImmersion P hd β hβ y u v).symm)
    (inner_smoothUnitNormal_mvfderiv P hd β hβ)
    (fun y {_} hw ↦ eq_inner_smul_smoothUnitNormal_of_forall_inner_mvfderiv_eq_zero P hd β hβ y hw)
    x horth

/-- Pure Euclidean Kato unitary propagator on `Euc d` transporting a unit normal curve `ν`. -/
private theorem exists_kato_unitary_propagator {d : ℕ} {ν : ℝ → Euc d}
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

private structure ParallelONB (n : ℕ) (M : Type*)
    [MetricSpace M] [ChartedSpace (EucN n) M] [CompactSpace M]
    [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) M]
    (hn : 1 ≤ n) (x₀ : M) (v₀ : TangentSpace (𝓡 n) x₀) where
  e : Fin n → ∀ t : ℝ, TangentSpace (𝓡 n) (TauCeti.Manifold.maximalGeodesic (𝓡 n) M x₀ v₀ t)
  e_cmd : ∀ i : Fin n, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
    (fun t ↦ TotalSpace.mk' (EucN n) (TauCeti.Manifold.maximalGeodesic (𝓡 n) M x₀ v₀ t) (e i t))
  e_par : ∀ (i : Fin n) (t : ℝ),
    alongCurve (leviCivitaConnection (𝓡 n) M)
      (TauCeti.Manifold.maximalGeodesic (𝓡 n) M x₀ v₀) (e i) t = 0
  e_on : ∀ t : ℝ, Orthonormal ℝ (fun i : Fin n ↦ e i t)
  e0_vel : ∀ t : ℝ, e ⟨0, hn⟩ t =
    TauCeti.Manifold.curveVelocity (𝓡 n) (TauCeti.Manifold.maximalGeodesic (𝓡 n) M x₀ v₀) t

private theorem nonempty_parallelONB_of_immersion {n d : ℕ} {M : Type*}
    [MetricSpace M] [ChartedSpace (EucN n) M] [CompactSpace M]
    [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) M]
    (hn1 : 1 ≤ n) (hn2 : 2 ≤ n) {f ν : M → Euc d}
    (hf_cmd : ContMDiff (𝓡 n) 𝓘(ℝ, Euc d) ∞ f)
    (hν_cmd : ContMDiff (𝓡 n) 𝓘(ℝ, Euc d) ∞ ν)
    (hν_norm : ∀ x : M, ‖ν x‖ = 1)
    (hf_iso_symm : ∀ (x : M) (u v : TangentSpace (𝓡 n) x),
      ⟪u, v⟫ = ⟪mvfderiv (𝓡 n) f x u, mvfderiv (𝓡 n) f x v⟫)
    (hν_orth : ∀ (x : M) (u : TangentSpace (𝓡 n) x), ⟪ν x, mvfderiv (𝓡 n) f x u⟫ = 0)
    (hspan_ν : ∀ (x : M) {w : Euc d},
      (∀ u : TangentSpace (𝓡 n) x, ⟪w, mvfderiv (𝓡 n) f x u⟫ = 0) → w = ⟪ν x, w⟫ • ν x)
    (hinj : ∀ x : M, Function.Injective (mvfderiv (𝓡 n) f x))
    (x₀ : M) {v₀ : TangentSpace (𝓡 n) x₀} (hv₀ : ‖v₀‖ = 1) :
    Nonempty (ParallelONB n M hn1 x₀ v₀) := by
  set γ := TauCeti.Manifold.maximalGeodesic (𝓡 n) M x₀ v₀
  have hexp_univ : ∀ p : M, TauCeti.Manifold.expDomain (𝓡 n) M p = univ := fun p ↦
    TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := 𝓡 n) p
  have hgeod_univ : TauCeti.Manifold.geodesicInterval (𝓡 n) M x₀ v₀ = univ := by
    rw [TauCeti.Manifold.geodesicInterval_eq_preimage_expDomain, hexp_univ, preimage_univ]
  have hγ_cmd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ := fun t ↦ by
    have heq : γ = fun s ↦ TauCeti.Manifold.riemannianExp (𝓡 n) M x₀ (s • v₀) :=
      funext fun s ↦ (TauCeti.Manifold.riemannianExp_smul x₀ v₀ s).symm
    rw [heq]
    exact (TauCeti.Manifold.contMDiffAt_riemannianExp (by simp [hexp_univ])).comp t
      (contDiff_id.smul contDiff_const).contMDiff.contMDiffAt
  set w₀ : TangentSpace (𝓡 n) (γ 0) := TauCeti.Manifold.curveVelocity (𝓡 n) γ 0
  have hw₀_norm : ‖w₀‖ = 1 := by
    have h1 := TauCeti.Manifold.norm_curveVelocityWithin_maximalGeodesic
      (I := 𝓡 n) (M := M) (p := x₀) (v := v₀) (t := 0) (by simp [hgeod_univ])
    rwa [hgeod_univ, TauCeti.Manifold.curveVelocityWithin_univ, hv₀] at h1
  have hdim0 : Module.finrank ℝ (TangentSpace (𝓡 n) (γ 0)) = n := by
    rw [TauCeti.finrank_tangentSpace (I := 𝓡 n), finrank_euclideanSpace_fin]
  have hdim_orth : Module.finrank ℝ (ℝ ∙ w₀)ᗮ = n - 1 := by
    have hsum := (ℝ ∙ w₀).finrank_add_finrank_orthogonal
    have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw₀_norm; exact zero_ne_one hw₀_norm
    rw [finrank_span_singleton hw₀_ne, hdim0] at hsum
    omega
  let b_rest := (stdOrthonormalBasis ℝ (ℝ ∙ w₀)ᗮ).reindex (finCongr hdim_orth)
  let b₀_fn : Fin n → TangentSpace (𝓡 n) (γ 0) := fun i ↦
    if hi : i.val = 0 then w₀ else (b_rest ⟨i.val - 1, by omega⟩).1
  have hb₀_on : Orthonormal ℝ b₀_fn := by
    rw [orthonormal_iff_ite]
    intro i j
    dsimp only [b₀_fn]
    by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · have hij : i = j := Fin.ext (hi.trans hj.symm)
      simp only [hj, ↓reduceDIte, hij, ↓reduceIte, real_inner_self_eq_norm_sq, hw₀_norm, one_pow]
    · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
      simp only [hi, hj, ↓reduceDIte, hij, ↓reduceIte]
      exact ((ℝ ∙ w₀).mem_orthogonal _).mp (b_rest ⟨j.val - 1, by omega⟩).2 w₀
        (Submodule.mem_span_singleton_self w₀)
    · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
      simp only [hi, hj, ↓reduceDIte, hij, ↓reduceIte]
      rw [real_inner_comm]
      exact ((ℝ ∙ w₀).mem_orthogonal _).mp (b_rest ⟨i.val - 1, by omega⟩).2 w₀
        (Submodule.mem_span_singleton_self w₀)
    · simp only [hi, hj, ↓reduceDIte]
      have hsub := orthonormal_iff_ite.mp b_rest.orthonormal
        ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩
      rw [Submodule.coe_inner] at hsub
      by_cases hij : i = j
      · subst hij; simpa using hsub
      · have hij' : (⟨i.val - 1, by omega⟩ : Fin (n - 1)) ≠ ⟨j.val - 1, by omega⟩ := by
          intro h
          apply hij
          ext
          have := congrArg Fin.val h
          dsimp only at this
          omega
        simpa [hij, hij'] using hsub
  let ν_γ : ℝ → Euc d := fun t ↦ ν (γ t)
  have hν_cd : ContDiff ℝ ∞ ν_γ := contMDiff_iff_contDiff.mp (hν_cmd.comp hγ_cmd)
  have hν_γ_norm : ∀ t : ℝ, ‖ν_γ t‖ = 1 := fun t ↦ hν_norm (γ t)
  obtain ⟨U_prop, hU_cd, hU_zero, hU_deriv, hU_inner, hU_normal⟩ :=
    exists_kato_unitary_propagator hν_cd hν_γ_norm
  let z₀_fn : Fin n → Euc d := fun i ↦ mvfderiv (𝓡 n) f (γ 0) (b₀_fn i)
  let z_fn : Fin n → ℝ → Euc d := fun i t ↦ U_prop t (z₀_fn i)
  let e : Fin n → ∀ t : ℝ, TangentSpace (𝓡 n) (γ t) :=
    fun i t ↦ immersionAmbientToTangent n f (γ t) (z_fn i t)
  have hz_orth : ∀ (i : Fin n) (t : ℝ), ⟪ν_γ t, z_fn i t⟫ = 0 := by
    intro i t
    dsimp only [z_fn]
    rw [← hU_normal t, hU_inner]
    exact hν_orth (γ 0) (b₀_fn i)
  have hdf_e : ∀ (i : Fin n) (t : ℝ), mvfderiv (𝓡 n) f (γ t) (e i t) = z_fn i t :=
    fun i t ↦ mvfderiv_immersionAmbientToTangent_of_orth
      (fun x u v ↦ (hf_iso_symm x u v).symm) hν_orth hspan_ν (γ t) (hz_orth i t)
  have he_cmd : ∀ i : Fin n, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun t ↦ TotalSpace.mk' (EucN n) (γ t) (e i t)) := fun i ↦
    contMDiff_immersionAmbientToTangent_along hf_cmd hγ_cmd (hU_cd.clm_apply contDiff_const)
  have he_par : ∀ (i : Fin n) (t : ℝ),
      alongCurve (leviCivitaConnection (𝓡 n) M) γ (e i) t = 0 := by
    intro i t
    apply ext_inner_right ℝ
    intro w
    rw [inner_zero_left]
    have hlc : (leviCivitaConnection (𝓡 n) M).IsLeviCivitaConnection :=
      isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 n) (M := M)
    have hcoord := TauCeti.Manifold.differentiableAt_sectionCoord γ (e i)
      ((he_cmd i t).mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt (EucN n) (TangentSpace (𝓡 n)) (γ t))
    have ha : HasDerivAt (fun r ↦ mvfderiv (𝓡 n) f (γ r) (e i r))
        (⟪ν_γ t, z_fn i t⟫ • deriv ν_γ t - ⟪deriv ν_γ t, z_fn i t⟫ • ν_γ t) t := by
      rw [funext (hdf_e i)]
      exact hU_deriv (z₀_fn i) t
    have halong_eq : ⟪alongCurve (leviCivitaConnection (𝓡 n) M) γ (e i) t, w⟫ =
        ⟪⟪ν_γ t, z_fn i t⟫ • deriv ν_γ t - ⟪deriv ν_γ t, z_fn i t⟫ • ν_γ t,
          mvfderiv (𝓡 n) f (γ t) w⟫ :=
      hlc.inner_alongCurve_eq_inner (I := 𝓡 n)
        ((hf_cmd (γ t)).of_le (m := 2) (by simp))
        hf_iso_symm
        ((hγ_cmd t).mdifferentiableAt (by simp)) hcoord ha w
    rw [halong_eq, hz_orth i t, zero_smul, zero_sub, inner_neg_left, real_inner_smul_left,
      hν_orth (γ t) w, mul_zero, neg_zero]
  have he_on : ∀ t : ℝ, Orthonormal ℝ (fun i : Fin n ↦ e i t) := by
    intro t
    rw [orthonormal_iff_ite]
    intro i j
    rw [hf_iso_symm (γ t), hdf_e i t, hdf_e j t]
    dsimp only [z_fn, z₀_fn]
    rw [hU_inner, ← hf_iso_symm (γ 0)]
    exact orthonormal_iff_ite.mp hb₀_on i j
  have he0_eq_vel :
      ∀ t : ℝ, e ⟨0, hn1⟩ t = TauCeti.Manifold.curveVelocity (𝓡 n) γ t := by
    intro t
    have hm := isMetricCompatible_leviCivitaConnection (I := 𝓡 n) (M := M)
    have hvel_cmd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
        (fun r ↦ TotalSpace.mk' (EucN n) (γ r)
          (TauCeti.Manifold.curveVelocity (𝓡 n) γ r)) := by
      have hon := hγ_cmd.contMDiffOn.contMDiffOn_curveVelocityLiftWithin (m := ∞) (by simp)
        uniqueDiffOn_univ.uniqueMDiffOn
      have heq : TauCeti.Manifold.curveVelocityLiftWithin (𝓡 n) γ univ =
          fun r ↦ TotalSpace.mk' (EucN n) (γ r)
            (TauCeti.Manifold.curveVelocity (𝓡 n) γ r) := by
        ext1 r
        rw [TauCeti.Manifold.curveVelocityLiftWithin_apply,
          TauCeti.Manifold.curveVelocityWithin_univ]
      rw [heq] at hon
      exact contMDiffOn_univ.mp hon
    have hvel_par : ∀ r : ℝ,
        alongCurve (leviCivitaConnection (𝓡 n) M) γ
          (TauCeti.Manifold.curveVelocity (𝓡 n) γ) r = 0 := by
      intro r
      rw [← acceleration_def, ← accelerationWithin_univ]
      have hg := (TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic
        (I := 𝓡 n) (M := M) x₀ v₀).isGeodesicCurveOn
      rw [hgeod_univ] at hg
      exact hg.accelerationWithin_eq_zero r (mem_univ r)
    have he0_init : e ⟨0, hn1⟩ 0 = TauCeti.Manifold.curveVelocity (𝓡 n) γ 0 := by
      apply hinj (γ 0)
      rw [hdf_e ⟨0, hn1⟩ 0]
      dsimp only [z_fn, z₀_fn, b₀_fn, w₀]
      simp only [↓reduceDIte, hU_zero, one_apply_eq_self]
    exact hm.eq_of_alongCurve_eq_zero isPreconnected_univ
      (fun r _ ↦ ((hγ_cmd r).mdifferentiableAt (by simp)))
      (fun r _ ↦ TauCeti.Manifold.differentiableAt_sectionCoord γ (e ⟨0, hn1⟩)
        (((he_cmd ⟨0, hn1⟩) r).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt _ _ _))
      (fun r _ ↦ TauCeti.Manifold.differentiableAt_sectionCoord γ _
        ((hvel_cmd r).mdifferentiableAt (by simp))
        (FiberBundle.mem_baseSet_trivializationAt _ _ _))
      (fun r _ ↦ he_par ⟨0, hn1⟩ r)
      (fun r _ ↦ hvel_par r)
      (mem_univ 0) (mem_univ t) he0_init
  exact ⟨⟨e, he_cmd, he_par, he_on, he0_eq_vel⟩⟩

/-- **Kato Ambient Parallel Orthonormal Frame along a Unit-Speed Geodesic of `SmoothBoundary`**:
given `x₀ : SmoothBoundary P hd β hβ` and a unit tangent vector `v₀` (`‖v₀‖ = 1`), along the
maximal geodesic `γ = maximalGeodesic (𝓡 (d - 1)) (SmoothBoundary P hd β hβ) x₀ v₀` there exists
a globally `C^∞` parallel tangent frame `e : Fin (d - 1) → ∀ t, TangentSpace (𝓡 (d - 1)) (γ t)`
forming an orthonormal basis at every `t : ℝ` with `e ⟨0, _⟩ t = curveVelocity (𝓡 (d - 1)) γ t`. -/
private theorem exists_parallel_onb_smoothBoundary {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (β : ℝ) (hβ : smoothBetaThreshold P < β)
    (x₀ : SmoothBoundary P hd β hβ) {v₀ : TangentSpace (𝓡 (d - 1)) x₀} (hv₀ : ‖v₀‖ = 1) :
    let M := SmoothBoundary P hd β hβ
    let γ := TauCeti.Manifold.maximalGeodesic (𝓡 (d - 1)) M x₀ v₀
    ∃ e : Fin (d - 1) → ∀ t : ℝ, TangentSpace (𝓡 (d - 1)) (γ t),
      (∀ i : Fin (d - 1), ContMDiff 𝓘(ℝ, ℝ) (𝓡 (d - 1)).tangent ∞
        (fun t ↦ TotalSpace.mk' (EucN (d - 1)) (γ t) (e i t))) ∧
      (∀ (i : Fin (d - 1)) (t : ℝ),
        alongCurve (leviCivitaConnection (𝓡 (d - 1)) M) γ (e i) t = 0) ∧
      (∀ t : ℝ, Orthonormal ℝ (fun i : Fin (d - 1) ↦ e i t)) ∧
      (∀ t : ℝ, e ⟨0, by omega⟩ t = TauCeti.Manifold.curveVelocity (𝓡 (d - 1)) γ t) := by
  intro M _
  obtain ⟨fr⟩ := nonempty_parallelONB_of_immersion (n := d - 1) (M := M) (by omega) (by omega)
    (contMDiff_smoothBoundaryImmersion P hd β hβ)
    (contMDiff_smoothUnitNormal P hd β hβ)
    (norm_smoothUnitNormal P hd β hβ)
    (inner_mvfderiv_smoothBoundaryImmersion P hd β hβ)
    (inner_smoothUnitNormal_mvfderiv P hd β hβ)
    (fun y {_} hw ↦ eq_inner_smul_smoothUnitNormal_of_forall_inner_mvfderiv_eq_zero P hd β hβ y hw)
    (injective_mvfderiv_smoothBoundaryImmersion P hd β hβ)
    x₀ hv₀
  exact ⟨fr.e, fr.e_cmd, fr.e_par, fr.e_on, fr.e0_vel⟩

/-- First and second derivatives of `s ↦ φ (riemannianExp x (s • v))` at `s = 0` on a compact
smooth Riemannian manifold equal `⟪mgradient φ x, v⟫` and `hessian φ x v v`. -/
private theorem hasDerivAt2_comp_riemannianExp_zero {n : ℕ} {M : Type*}
    [MetricSpace M] [ChartedSpace (EucN n) M] [CompactSpace M]
    [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) M]
    {φ : M → ℝ} (hφ : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ φ) (x : M) (v : TangentSpace (𝓡 n) x) :
    let σ := fun s : ℝ ↦ TauCeti.Manifold.riemannianExp (𝓡 n) M x (s • v)
    ContDiff ℝ ∞ (φ ∘ σ) ∧
    HasDerivAt (φ ∘ σ) ⟪TauCeti.Manifold.mgradient (𝓡 n) φ x, v⟫ 0 ∧
    HasDerivAt (deriv (φ ∘ σ)) (TauCeti.Manifold.hessian (𝓡 n) φ x v v) 0 := by
  intro σ
  have hexp_u : ∀ p : M, TauCeti.Manifold.expDomain (𝓡 n) M p = univ := fun p ↦
    TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := 𝓡 n) p
  have hgeod_u : TauCeti.Manifold.geodesicInterval (𝓡 n) M x v = univ := by
    rw [TauCeti.Manifold.geodesicInterval_eq_preimage_expDomain, hexp_u, preimage_univ]
  have hσ_eq_max : σ = TauCeti.Manifold.maximalGeodesic (𝓡 n) M x v :=
    funext fun s ↦ TauCeti.Manifold.riemannianExp_smul x v s
  have hσ_cmd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ σ := fun s ↦
    (TauCeti.Manifold.contMDiffAt_riemannianExp (by simp [hexp_u])).comp s
      (contDiff_id.smul contDiff_const).contMDiff.contMDiffAt
  have hcomp_cd : ContDiff ℝ ∞ (φ ∘ σ) :=
    contMDiff_iff_contDiff.mp (hφ.comp hσ_cmd)
  have hderiv1_all : ∀ s : ℝ,
      HasDerivAt (φ ∘ σ)
        ⟪TauCeti.Manifold.mgradient (𝓡 n) φ (σ s),
          TauCeti.Manifold.curveVelocity (𝓡 n) σ s⟫ s := by
    intro s
    have hd := TauCeti.Manifold.hasDerivAt_comp_curve ((hφ (σ s)).mdifferentiableAt (by simp))
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity ((hσ_cmd s).mdifferentiableAt (by simp)))
    rwa [← TauCeti.Manifold.inner_mgradient] at hd
  have hσ0 : σ 0 = x := by simp [σ]
  have hvel0 : HEq (TauCeti.Manifold.curveVelocity (𝓡 n) σ 0) v := by
    have hv := TauCeti.Manifold.curveVelocity_riemannianExp_smul_zero (I := 𝓡 n) x v
    exact heq_of_eq hv
  have hd1_zero : HasDerivAt (φ ∘ σ) ⟪TauCeti.Manifold.mgradient (𝓡 n) φ x, v⟫ 0 := by
    refine (hderiv1_all 0).congr_deriv ?_
    generalize hq : σ 0 = q at *
    subst hσ0
    rw [eq_of_heq hvel0]
  -- Differentiate `s ↦ ⟪mgradient φ (σ s), curveVelocity σ s⟫` at `s = 0`:
  set cov := leviCivitaConnection (𝓡 n) M
  have hm := isMetricCompatible_leviCivitaConnection (I := 𝓡 n) (M := M)
  have hgrad_sec : ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      (fun y ↦ (⟨y, TauCeti.Manifold.mgradient (𝓡 n) φ y⟩ : TangentBundle (𝓡 n) M)) := by
    let _ : IsManifold (𝓡 n) ((∞ : ℕ∞ω) + 1) M := IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
    exact TauCeti.Manifold.contMDiff_mgradient (I := 𝓡 n) (n := ∞) (by simpa using hφ)
  have hgrad_along : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun s ↦ TotalSpace.mk' (EucN n) (σ s) (TauCeti.Manifold.mgradient (𝓡 n) φ (σ s))) :=
    hgrad_sec.comp hσ_cmd
  have hvel_along : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun s ↦ TotalSpace.mk' (EucN n) (σ s) (TauCeti.Manifold.curveVelocity (𝓡 n) σ s)) := by
    have hon := hσ_cmd.contMDiffOn.contMDiffOn_curveVelocityLiftWithin (m := ∞) (by simp)
      uniqueDiffOn_univ.uniqueMDiffOn
    have heq : TauCeti.Manifold.curveVelocityLiftWithin (𝓡 n) σ univ =
        fun s ↦ TotalSpace.mk' (EucN n) (σ s) (TauCeti.Manifold.curveVelocity (𝓡 n) σ s) := by
      ext1 s
      rw [TauCeti.Manifold.curveVelocityLiftWithin_apply,
        TauCeti.Manifold.curveVelocityWithin_univ]
    rw [heq] at hon
    exact contMDiffOn_univ.mp hon
  have hc1 := TauCeti.Manifold.differentiableAt_sectionCoord σ
    (fun s ↦ TauCeti.Manifold.mgradient (𝓡 n) φ (σ s))
    ((hgrad_along 0).mdifferentiableAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt _ _ _)
  have hc2 := TauCeti.Manifold.differentiableAt_sectionCoord σ
    (TauCeti.Manifold.curveVelocity (𝓡 n) σ)
    ((hvel_along 0).mdifferentiableAt (by simp))
    (FiberBundle.mem_baseSet_trivializationAt _ _ _)
  have hd_inner := hm.hasDerivAt_inner_alongCurve
    ((hσ_cmd 0).mdifferentiableAt (by simp)) hc1 hc2
  have hacc0 : alongCurve cov σ (TauCeti.Manifold.curveVelocity (𝓡 n) σ) 0 = 0 := by
    rw [hσ_eq_max, ← acceleration_def, ← accelerationWithin_univ]
    have hg := (TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic
      (I := 𝓡 n) (M := M) x v).isGeodesicCurveOn
    rw [hgeod_u] at hg
    exact hg.accelerationWithin_eq_zero 0 (mem_univ 0)
  have hpull0 : alongCurve cov σ (fun s ↦ TauCeti.Manifold.mgradient (𝓡 n) φ (σ s)) 0 =
      cov (TauCeti.Manifold.mgradient (𝓡 n) φ) (σ 0)
        (TauCeti.Manifold.curveVelocity (𝓡 n) σ 0) :=
    alongCurve_pullback cov σ (TauCeti.Manifold.mgradient (𝓡 n) φ)
      (TauCeti.Manifold.hasMFDerivAt_curveVelocity ((hσ_cmd 0).mdifferentiableAt (by simp)))
      ((hgrad_sec (σ 0)).mdifferentiableAt (by simp))
  have hderiv_eq : deriv (φ ∘ σ) =
      fun s ↦ ⟪TauCeti.Manifold.mgradient (𝓡 n) φ (σ s),
        TauCeti.Manifold.curveVelocity (𝓡 n) σ s⟫ :=
    funext fun s ↦ (hderiv1_all s).deriv
  refine ⟨hcomp_cd, hd1_zero, ?_⟩
  rw [hderiv_eq]
  refine hd_inner.congr_deriv ?_
  rw [hacc0, inner_zero_right, add_zero, hpull0]
  generalize hq : σ 0 = q at *
  subst hσ0
  rw [eq_of_heq hvel0, TauCeti.Manifold.hessian_def]

/-- Elementary 1D second-derivative test at a local maximum `0`: if `ψ : ℝ → ℝ` is differentiable
near `0`, `ψ ≤ᶠ[𝓝 0] const (ψ 0)`, and `HasDerivAt (deriv ψ) d₂ 0`, then `deriv ψ 0 = 0` and
`d₂ ≤ 0`. -/
private theorem deriv2_nonpos_of_localMax_zero {ψ : ℝ → ℝ} {d₂ : ℝ}
    (hdiff : ∀ᶠ τ in 𝓝 (0 : ℝ), DifferentiableAt ℝ ψ τ)
    (hmax : ∀ᶠ τ in 𝓝 (0 : ℝ), ψ τ ≤ ψ 0)
    (hd2 : HasDerivAt (deriv ψ) d₂ 0) :
    deriv ψ 0 = 0 ∧ d₂ ≤ 0 := by
  have hd1_zero : deriv ψ 0 = 0 := IsLocalMax.deriv_eq_zero hmax
  refine ⟨hd1_zero, ?_⟩
  by_contra hpos
  push Not at hpos
  have hsl : Tendsto (fun τ : ℝ ↦ (deriv ψ τ - deriv ψ 0) / (τ - 0)) (𝓝[>] 0) (𝓝 d₂) := by
    rw [hasDerivAt_iff_tendsto_slope] at hd2
    have hsub : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ := fun x hx ↦
      Set.mem_compl_singleton_iff.mpr (ne_of_gt hx)
    exact (hd2.mono_left (nhdsWithin_mono 0 hsub)).congr fun _ ↦ slope_def_field _ _ _
  have hev_pos : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < deriv ψ τ := by
    filter_upwards [hsl.eventually (lt_mem_nhds hpos), self_mem_nhdsWithin] with τ hτ hτ0
    rw [hd1_zero, sub_zero, sub_zero, div_pos_iff_of_pos_right hτ0] at hτ
    exact hτ
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.mem_nhds_iff.mp (hdiff.and hmax)
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev_pos
  set δ := min r₁ r₂ / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hr₁_pos hr₂_pos)
  have hδ_r₁ : ∀ τ ∈ Icc 0 δ, τ ∈ ball (0 : ℝ) r₁ := fun τ hτ ↦ by
    rw [mem_ball, Real.dist_0_eq_abs, abs_of_nonneg hτ.1]
    exact hτ.2.trans_lt (by dsimp [δ]; linarith [min_le_left r₁ r₂])
  have hcont_Icc : ContinuousOn ψ (Icc 0 δ) := fun τ hτ ↦
    ((hr₁_sub (hδ_r₁ τ hτ)).1).continuousAt.continuousWithinAt
  have hdiff_Ioo : DifferentiableOn ℝ ψ (Ioo 0 δ) := fun τ hτ ↦
    ((hr₁_sub (hδ_r₁ τ ⟨hτ.1.le, hτ.2.le⟩)).1).differentiableWithinAt
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope ψ hδ_pos hcont_Icc hdiff_Ioo
  have hξ_pos : 0 < deriv ψ ξ := by
    apply hr₂_sub
    refine ⟨?_, hξ_mem.1⟩
    rw [mem_ball, Real.dist_0_eq_abs, abs_of_pos hξ_mem.1]
    exact hξ_mem.2.trans (by dsimp [δ]; linarith [min_le_right r₁ r₂])
  rw [hξ_eq, sub_zero, div_pos_iff_of_pos_right hδ_pos] at hξ_pos
  have hle_δ : ψ δ ≤ ψ 0 := (hr₁_sub (hδ_r₁ δ ⟨hδ_pos.le, le_rfl⟩)).2
  linarith

/-- First and second variation of `energy` along `exponentialVariation` on a compact smooth
Riemannian manifold `M`. -/
private theorem hasDerivAt2_energy_expVar_compact {n : ℕ} {M : Type*}
    [MetricSpace M] [ChartedSpace (EucN n) M] [CompactSpace M]
    [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) M]
    {γ : ℝ → M} (hγ : TauCeti.Manifold.IsGeodesicCurveOn (𝓡 n) γ univ)
    {W : ∀ t, TangentSpace (𝓡 n) (γ t)}
    (hW : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun t ↦ TotalSpace.mk' (EucN n) (γ t) (W t)))
    (a b : ℝ) :
    let F := TauCeti.Manifold.exponentialVariation (𝓡 n) γ W
    (∀ᶠ s in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ (fun q ↦ TauCeti.Manifold.energy (𝓡 n) (F q) a b) s) ∧
    HasDerivAt (fun s ↦ TauCeti.Manifold.energy (𝓡 n) (F s) a b)
      (⟪W b, TauCeti.Manifold.curveVelocity (𝓡 n) γ b⟫ -
        ⟪W a, TauCeti.Manifold.curveVelocity (𝓡 n) γ a⟫) 0 ∧
    HasDerivAt (deriv fun s ↦ TauCeti.Manifold.energy (𝓡 n) (F s) a b)
      (TauCeti.Manifold.indexForm (𝓡 n) γ W W a b) 0 := by
  dsimp only
  obtain ⟨F, hF_def⟩ : ∃ F : ℝ → ℝ → M,
      F = TauCeti.Manifold.exponentialVariation (𝓡 n) γ W := ⟨_, rfl⟩
  have hexp_u : ∀ p : M, TauCeti.Manifold.expDomain (𝓡 n) M p = univ := fun p ↦
    TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := 𝓡 n) p
  have hgeod_u : ∀ (p : M) (v : TangentSpace (𝓡 n) p),
      TauCeti.Manifold.geodesicInterval (𝓡 n) M p v = univ := fun p v ↦ by
    rw [TauCeti.Manifold.geodesicInterval_eq_preimage_expDomain, hexp_u, preimage_univ]
  have hF0 : F 0 = γ := by rw [hF_def]; exact TauCeti.Manifold.exponentialVariation_zero γ W
  have hF_cmd : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 n) ∞ (fun z : ℝ × ℝ ↦ F z.1 z.2) := fun z ↦ by
    rw [hF_def]
    exact TauCeti.Manifold.contMDiffAt_exponentialVariation γ W (hW z.2) (by simp [hgeod_u])
  have hev_diff : ∀ᶠ s in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ (fun q ↦ TauCeti.Manifold.energy (𝓡 n) (F q) a b) s :=
    TauCeti.Manifold.eventually_differentiableAt_energy fun t _ ↦ (hF_cmd (0, t)).of_le (by simp)
  have hfirst_raw := TauCeti.Manifold.hasDerivAt_energy (I := 𝓡 n) (F := F) (a := a) (b := b)
    fun t _ ↦ (hF_cmd (0, t)).of_le (by simp)
  have hacc_zero : ∀ t : ℝ, acceleration (leviCivitaConnection (𝓡 n) M) γ t = 0 := fun t ↦ by
    rw [← accelerationWithin_univ]
    exact hγ.accelerationWithin_eq_zero t (mem_univ t)
  have hV0_heq : ∀ r, HEq (TauCeti.Manifold.variationField (𝓡 n) F r) (W r) := fun r ↦ by
    rw [hF_def, TauCeti.Manifold.variationField_exponentialVariation]
    exact HEq.rfl
  have hinner_eq : ∀ {γ₁ γ₂ : ℝ → M} (h : γ₁ = γ₂) {t : ℝ}
      {X₁ : TangentSpace (𝓡 n) (γ₁ t)} {X₂ : TangentSpace (𝓡 n) (γ₂ t)}, HEq X₁ X₂ →
      ⟪X₁, TauCeti.Manifold.curveVelocity (𝓡 n) γ₁ t⟫ =
        ⟪X₂, TauCeti.Manifold.curveVelocity (𝓡 n) γ₂ t⟫ := by
    intro γ₁ γ₂ h t X₁ X₂ hX; subst h; cases hX; rfl
  have hfirst : HasDerivAt (fun s ↦ TauCeti.Manifold.energy (𝓡 n) (F s) a b)
      (⟪W b, TauCeti.Manifold.curveVelocity (𝓡 n) γ b⟫ -
        ⟪W a, TauCeti.Manifold.curveVelocity (𝓡 n) γ a⟫) 0 := by
    refine hfirst_raw.congr_deriv ?_
    have hint0 : ∫ t in a..b, ⟪TauCeti.Manifold.variationField (𝓡 n) F t,
        acceleration (leviCivitaConnection (𝓡 n) M) (F 0) t⟫ = 0 := by
      have hfn0 : (fun t ↦ ⟪TauCeti.Manifold.variationField (𝓡 n) F t,
          acceleration (leviCivitaConnection (𝓡 n) M) (F 0) t⟫) = fun _ ↦ 0 := funext fun t ↦ by
        have hz : acceleration (leviCivitaConnection (𝓡 n) M) (F 0) t = 0 := by
          clear * - hF0 hacc_zero
          revert hF0
          generalize F 0 = γ₀
          rintro rfl
          exact hacc_zero t
        rw [hz, inner_zero_right]
      rw [hfn0, intervalIntegral.integral_zero]
    rw [hint0, sub_zero, hinner_eq hF0 (hV0_heq b), hinner_eq hF0 (hV0_heq a)]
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
  have hderiv_energy_eq : (deriv fun s ↦ TauCeti.Manifold.energy (𝓡 n) (F s) a b) =
      fun s ↦ ∫ t in a..b, G₁ (s, t) := by
    funext s
    have hd_s := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ
      (hG_cd.contDiffOn.of_le (by simp)) (subset_univ ({s} ×ˢ uIcc a b))).2
    rw [funext henergy_eq]
    exact hd_s.deriv
  have hd2_raw := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ
    (hG₁_cd.contDiffOn.of_le (by simp)) (subset_univ ({(0 : ℝ)} ×ˢ uIcc a b))).2
  rw [← hderiv_energy_eq] at hd2_raw
  change (∀ᶠ s in 𝓝 (0 : ℝ),
      DifferentiableAt ℝ (fun q ↦ TauCeti.Manifold.energy (𝓡 n)
        (TauCeti.Manifold.exponentialVariation (𝓡 n) γ W q) a b) s) ∧
    HasDerivAt (fun s ↦ TauCeti.Manifold.energy (𝓡 n)
        (TauCeti.Manifold.exponentialVariation (𝓡 n) γ W s) a b)
      (⟪W b, TauCeti.Manifold.curveVelocity (𝓡 n) γ b⟫ -
        ⟪W a, TauCeti.Manifold.curveVelocity (𝓡 n) γ a⟫) 0 ∧
    HasDerivAt (deriv fun s ↦ TauCeti.Manifold.energy (𝓡 n)
        (TauCeti.Manifold.exponentialVariation (𝓡 n) γ W s) a b)
      (TauCeti.Manifold.indexForm (𝓡 n) γ W W a b) 0
  rw [← hF_def]
  refine ⟨hev_diff, hfirst, hd2_raw.congr_deriv ?_⟩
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
      rw [TauCeti.Manifold.curveVelocity_eq_mfderiv_snd
        ((hF_cmd (q, t)).mdifferentiableAt (by simp))]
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
  have _ : IsManifold (𝓡 n) (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have hcomm_s : ∀ s : ℝ,
      alongCurve cov c_t U_t s = alongCurve cov (F s) (V_surf s) t := fun s ↦
    (alongCurve_curveVelocity_comm cov htf
      ((hF_cmd (s, t)).of_le (by rw [minSmoothness_of_isRCLikeNormedField]; simp))).symm
  have hV_surf0_heq : ∀ r, HEq (V_surf 0 r) (W r) := fun r ↦ by
    dsimp only [V_surf]
    rw [← TauCeti.Manifold.variationField_apply]
    exact hV0_heq r
  have halong_eq : ∀ {γ₁ γ₂ : ℝ → M} (h : γ₁ = γ₂)
      (V₁ : ∀ r, TangentSpace (𝓡 n) (γ₁ r)) (V₂ : ∀ r, TangentSpace (𝓡 n) (γ₂ r)),
      (∀ r, HEq (V₁ r) (V₂ r)) → HEq (alongCurve cov γ₁ V₁ t) (alongCurve cov γ₂ V₂ t) := by
    intro γ₁ γ₂ h V₁ V₂ hV; subst h
    have hv : V₁ = V₂ := funext fun r ↦ eq_of_heq (hV r)
    subst hv; exact HEq.rfl
  have hDU_0_heq : HEq (alongCurve cov c_t U_t 0) (alongCurve cov γ W t) := by
    rw [hcomm_s 0]
    exact halong_eq hF0 (V_surf 0) W hV_surf0_heq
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
      rw [hgeod_u] at hg_r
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
    have h1 := hinner_eq hF0 hDDU_0_heq
    rw [h1, hm.inner_curvatureTensor_eq_neg, real_inner_comm]
  have hinner2 : ⟪alongCurve cov c_t U_t 0, alongCurve cov c_t U_t 0⟫ =
      ⟪alongCurve cov γ W t, alongCurve cov γ W t⟫ := by
    generalize hX : alongCurve cov c_t U_t 0 = X at *
    have hp : c_t 0 = γ t := congrFun hF0 t
    clear * - hp hDU_0_heq
    revert X
    rw [hp]
    intro X hX; cases hX; rfl
  change G₂ ((0 : ℝ), t) = _
  rw [hG₂_eq, hinner1, hinner2, TauCeti.Manifold.indexFormIntegrand_def]
  ring

/-- Cauchy–Schwarz bound `dist (c a) (c b) ^ 2 ≤ 2 * (b - a) * energy c a b` on `M`. -/
private theorem dist_sq_le_two_mul_energy_compact {n : ℕ} {M : Type*}
    [MetricSpace M] [ChartedSpace (EucN n) M]
    [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) M]
    {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ c)
    {a b : ℝ} (hab : a ≤ b) :
    dist (c a) (c b) ^ 2 ≤ 2 * (b - a) * TauCeti.Manifold.energy (𝓡 n) c a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hc1 : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) 1 c (Icc a b) := hc.contMDiffOn.of_le (by simp)
  have hed : edist (c a) (c b) ≤ Manifold.pathELength (𝓡 n) c a b :=
    TauCeti.IsRiemannianManifold.edist_le_pathELength (I := 𝓡 n) hc1 hlt.le
  let spd : ℝ → ℝ := fun t ↦ ‖TauCeti.Manifold.curveVelocity (𝓡 n) c t‖
  have hspd_cont : Continuous spd :=
    continuousOn_univ.mp
      ((hc.contMDiffOn.of_le (by simp)).continuousOn_norm_curveVelocity isOpen_univ)
  have hlen_eq : Manifold.pathELength (𝓡 n) c a b = ENNReal.ofReal (∫ t in a..b, spd t) := by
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
  have hint_nn : 0 ≤ ∫ t in a..b, spd t :=
    intervalIntegral.integral_nonneg hlt.le fun _ _ ↦ norm_nonneg _
  have hdist_le : dist (c a) (c b) ≤ ∫ t in a..b, spd t := by
    rw [dist_edist]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq (ENNReal.toReal_ofReal hint_nn)
  have hba_pos : 0 < b - a := sub_pos.mpr hlt
  set L := ∫ t in a..b, spd t
  set m_s := L / (b - a)
  have hint_sq : IntervalIntegrable (fun t ↦ spd t ^ 2) volume a b :=
    (hspd_cont.pow 2).intervalIntegrable a b
  have hint_1 : IntervalIntegrable spd volume a b := hspd_cont.intervalIntegrable a b
  have hcs : 0 ≤ ∫ t in a..b, (spd t - m_s) ^ 2 :=
    intervalIntegral.integral_nonneg hlt.le fun _ _ ↦ sq_nonneg _
  have hexp_int : ∫ t in a..b, (spd t - m_s) ^ 2 =
      (∫ t in a..b, spd t ^ 2) - L ^ 2 / (b - a) := by
    have hfn : (fun t ↦ (spd t - m_s) ^ 2) =
        fun t ↦ (spd t ^ 2 - 2 * m_s * spd t) + m_s ^ 2 :=
      funext fun t ↦ variance_expand_sub_sq
    rw [hfn, intervalIntegral.integral_add (hint_sq.sub (hint_1.const_mul _))
        intervalIntegrable_const,
      intervalIntegral.integral_sub hint_sq (hint_1.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [m_s]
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

/-- Tangential reflection variation (`i = 0`) in Andrews–Clutterbuck's maximum principle. -/
private theorem ac_tangential_reflection_bound {n : ℕ} {M : Type*}
    [MetricSpace M] [ChartedSpace (EucN n) M] [CompactSpace M]
    [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) M]
    (hn : 1 ≤ n) {D_β δ lam₁ μ_δ C_amp t₀ : ℝ} {φ : C^∞⟮𝓡 n, M; ℝ⟯}
    (hδ_pos : 0 < δ) (_hDδ_pos : 0 < D_β + δ) (hC_amp_pos : 0 < C_amp)
    (h4α_sq : 4 * (Real.pi / (2 * (D_β + δ))) ^ 2 = μ_δ)
    (hΦ_mono : StrictMonoOn (fun r ↦ Real.sin (Real.pi / (2 * (D_β + δ)) * r)) (Icc 0 (D_β + δ)))
    {x₀ y₀ : M} (hr₀_pos : 0 < dist x₀ y₀) (hr₀_le_D : dist x₀ y₀ ≤ D_β)
    (hspatial_max : ∀ x y : M,
      Real.exp (-lam₁ * t₀) * (φ x - φ y) -
        C_amp * Real.exp (-μ_δ * t₀) *
          Real.sin (Real.pi / (2 * (D_β + δ)) * dist x y) ≤
      Real.exp (-lam₁ * t₀) * (φ x₀ - φ y₀) -
        C_amp * Real.exp (-μ_δ * t₀) *
          Real.sin (Real.pi / (2 * (D_β + δ)) * dist x₀ y₀))
    {v₀ : TangentSpace (𝓡 n) x₀} (hv₀_norm : ‖v₀‖ = 1)
    (hγ0 : TauCeti.Manifold.maximalGeodesic (𝓡 n) M x₀ v₀ 0 = x₀)
    (hγr₀ : TauCeti.Manifold.maximalGeodesic (𝓡 n) M x₀ v₀ (dist x₀ y₀) = y₀)
    {e : Fin n → ∀ t : ℝ,
      TangentSpace (𝓡 n) (TauCeti.Manifold.maximalGeodesic (𝓡 n) M x₀ v₀ t)}
    (he0_vel : ∀ t : ℝ, e ⟨0, hn⟩ t =
      TauCeti.Manifold.curveVelocity (𝓡 n)
        (TauCeti.Manifold.maximalGeodesic (𝓡 n) M x₀ v₀) t) :
    let γ := TauCeti.Manifold.maximalGeodesic (𝓡 n) M x₀ v₀
    let r₀ := dist x₀ y₀
    Real.exp (-lam₁ * t₀) *
        (TauCeti.Manifold.hessian (𝓡 n) φ (γ 0) (e ⟨0, hn⟩ 0) (e ⟨0, hn⟩ 0) -
          TauCeti.Manifold.hessian (𝓡 n) φ (γ r₀) (e ⟨0, hn⟩ r₀) (e ⟨0, hn⟩ r₀)) ≤
      -μ_δ * C_amp * Real.exp (-μ_δ * t₀) *
        Real.sin (Real.pi / (2 * (D_β + δ)) * r₀) := by
  intro γ r₀
  set α_freq := Real.pi / (2 * (D_β + δ))
  let Φ : ℝ → ℝ := fun r ↦ Real.sin (α_freq * r)
  have hexp_u : ∀ p : M, TauCeti.Manifold.expDomain (𝓡 n) M p = univ := fun p ↦
    TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := 𝓡 n) p
  have hgeod_u : TauCeti.Manifold.geodesicInterval (𝓡 n) M x₀ v₀ = univ := by
    rw [TauCeti.Manifold.geodesicInterval_eq_preimage_expDomain, hexp_u, preimage_univ]
  let α₀ : ℝ → M := fun τ ↦
    TauCeti.Manifold.riemannianExp (𝓡 n) M (γ 0) (τ • e ⟨0, hn⟩ 0)
  let β₀ : ℝ → M := fun τ ↦
    TauCeti.Manifold.riemannianExp (𝓡 n) M (γ r₀) (τ • (-e ⟨0, hn⟩ r₀))
  have hα₀_eq : ∀ τ : ℝ, α₀ τ = γ τ := fun τ ↦ by
    dsimp only [α₀]
    rw [he0_vel 0]
    have hv0_eq : TauCeti.Manifold.curveVelocity (𝓡 n) γ 0 =
        TauCeti.Manifold.curveVelocityWithin (𝓡 n) γ
          (TauCeti.Manifold.geodesicInterval (𝓡 n) M x₀ v₀) 0 := by
      rw [hgeod_u, TauCeti.Manifold.curveVelocityWithin_univ]
    rw [hv0_eq, TauCeti.Manifold.riemannianExp_smul,
      ← TauCeti.Manifold.maximalGeodesic_add (by simp [hgeod_u]) (by simp [hgeod_u]), zero_add]
  have hβ₀_eq : ∀ τ : ℝ, β₀ τ = γ (r₀ - τ) := fun τ ↦ by
    dsimp only [β₀]
    rw [smul_neg, ← neg_smul, he0_vel r₀]
    have hvr_eq : TauCeti.Manifold.curveVelocity (𝓡 n) γ r₀ =
        TauCeti.Manifold.curveVelocityWithin (𝓡 n) γ
          (TauCeti.Manifold.geodesicInterval (𝓡 n) M x₀ v₀) r₀ := by
      rw [hgeod_u, TauCeti.Manifold.curveVelocityWithin_univ]
    rw [hvr_eq, TauCeti.Manifold.riemannianExp_smul,
      ← TauCeti.Manifold.maximalGeodesic_add (by simp [hgeod_u]) (by simp [hgeod_u]),
      sub_eq_add_neg]
  set τ_rad := min (r₀ / 4) (δ / 4)
  have hτ_rad_pos : 0 < τ_rad := lt_min (by positivity) (by positivity)
  have hdist_refl : ∀ τ : ℝ, |τ| < τ_rad → dist (α₀ τ) (β₀ τ) ≤ r₀ - 2 * τ := by
    intro τ hτ
    have hτ_r : |τ| < r₀ / 4 := hτ.trans_le (min_le_left _ _)
    have hτ_r' := abs_lt.mp hτ_r
    rw [hα₀_eq τ, hβ₀_eq τ]
    have hγ_lip : ∀ s₁ s₂ : ℝ, dist (γ s₁) (γ s₂) ≤ |s₂ - s₁| := by
      intro s₁ s₂
      have hs1 : s₁ ∈ TauCeti.Manifold.geodesicInterval (𝓡 n) M x₀ v₀ := by simp [hgeod_u]
      have hs2 : s₁ + (s₂ - s₁) ∈ TauCeti.Manifold.geodesicInterval (𝓡 n) M x₀ v₀ := by
        simp [hgeod_u]
      have hadd := TauCeti.Manifold.maximalGeodesic_add hs1 hs2
      have h_eq : s₁ + (s₂ - s₁) = s₂ := by ring
      rw [h_eq] at hadd
      have hd_le := TauCeti.Manifold.dist_riemannianExp_le (I := 𝓡 n) (γ s₁)
        ((s₂ - s₁) • TauCeti.Manifold.curveVelocityWithin (𝓡 n) γ
          (TauCeti.Manifold.geodesicInterval (𝓡 n) M x₀ v₀) s₁)
      rw [norm_smul, TauCeti.Manifold.norm_curveVelocityWithin_maximalGeodesic hs1,
        hv₀_norm, mul_one, Real.norm_eq_abs] at hd_le
      change dist (γ s₁) (TauCeti.Manifold.maximalGeodesic (𝓡 n) M x₀ v₀ s₂) ≤ |s₂ - s₁|
      rw [hadd, ← TauCeti.Manifold.riemannianExp_smul]
      exact hd_le
    have hsub_eq : (r₀ - τ) - τ = (r₀ - 2 * τ) := by
      have h := @ac_reflection_diff r₀ τ
      linarith
    calc dist (γ τ) (γ (r₀ - τ)) ≤ |(r₀ - τ) - τ| := hγ_lip τ (r₀ - τ)
      _ = |r₀ - 2 * τ| := by rw [hsub_eq]
      _ = r₀ - 2 * τ := abs_of_pos (by linarith)
  let ψ₀ : ℝ → ℝ := fun τ ↦
    Real.exp (-lam₁ * t₀) * (φ (α₀ τ) - φ (β₀ τ)) -
      C_amp * Real.exp (-μ_δ * t₀) * Φ (r₀ - 2 * τ)
  have hψ₀_max : ∀ᶠ τ in 𝓝 (0 : ℝ), ψ₀ τ ≤ ψ₀ 0 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hτ_rad_pos)] with τ hτ
    rw [mem_ball, Real.dist_0_eq_abs] at hτ
    have hτ_r := abs_lt.mp (hτ.trans_le (min_le_left _ _))
    have hτ_δ := abs_lt.mp (hτ.trans_le (min_le_right _ _))
    have hd_le := hdist_refl τ hτ
    have hΦ_le : Φ (dist (α₀ τ) (β₀ τ)) ≤ Φ (r₀ - 2 * τ) :=
      hΦ_mono.monotoneOn
        ⟨dist_nonneg, hd_le.trans (by linarith)⟩
        ⟨by linarith, by linarith⟩ hd_le
    have h1 : ψ₀ τ ≤ Real.exp (-lam₁ * t₀) * (φ (α₀ τ) - φ (β₀ τ)) -
        C_amp * Real.exp (-μ_δ * t₀) * Φ (dist (α₀ τ) (β₀ τ)) := by
      dsimp only [ψ₀]
      have hpos_c : 0 ≤ C_amp * Real.exp (-μ_δ * t₀) :=
        mul_nonneg hC_amp_pos.le (Real.exp_pos _).le
      nlinarith [mul_le_mul_of_nonneg_left hΦ_le hpos_c]
    have h0_eq : ψ₀ 0 = Real.exp (-lam₁ * t₀) * (φ x₀ - φ y₀) -
        C_amp * Real.exp (-μ_δ * t₀) * Φ (dist x₀ y₀) := by
      dsimp only [ψ₀, α₀, β₀, γ, r₀]
      simp only [zero_smul, TauCeti.Manifold.riemannianExp_zero, hγ0, hγr₀, mul_zero, sub_zero]
    rw [h0_eq]
    exact h1.trans (hspatial_max (α₀ τ) (β₀ τ))
  obtain ⟨hcd_α, _, hd2_α⟩ :=
    hasDerivAt2_comp_riemannianExp_zero φ.contMDiff (γ 0) (e ⟨0, hn⟩ 0)
  obtain ⟨hcd_β, _, hd2_β⟩ :=
    hasDerivAt2_comp_riemannianExp_zero φ.contMDiff (γ r₀) (-e ⟨0, hn⟩ r₀)
  let g_sin : ℝ → ℝ := fun τ ↦ Φ (r₀ - 2 * τ)
  have hg_sin_cd : ContDiff ℝ ∞ g_sin := by dsimp [g_sin, Φ]; fun_prop
  have hg_sin_d1 : ∀ τ : ℝ,
      HasDerivAt g_sin (-2 * α_freq * Real.cos (α_freq * (r₀ - 2 * τ))) τ := fun τ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ α_freq * (r₀ - 2 * s)) (-2 * α_freq) τ := by
      refine (((hasDerivAt_id' τ).const_mul 2).const_sub r₀ |>.const_mul α_freq).congr_deriv ?_
      ring
    exact (Real.hasDerivAt_sin _).comp τ hlin |>.congr_deriv (by ring)
  have hg_sin_d2 : HasDerivAt (deriv g_sin) (-μ_δ * Φ r₀) 0 := by
    rw [funext fun τ ↦ (hg_sin_d1 τ).deriv]
    have hlin : HasDerivAt (fun s : ℝ ↦ α_freq * (r₀ - 2 * s)) (-2 * α_freq) 0 := by
      refine (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_sub r₀ |>.const_mul α_freq
        |>.congr_deriv ?_)
      ring
    have hcos := (Real.hasDerivAt_cos _).comp (0 : ℝ) hlin
    refine (hcos.const_mul (-2 * α_freq)).congr_deriv ?_
    simp only [mul_zero, sub_zero]
    rw [← h4α_sq]
    dsimp only [Φ]
    ring
  have hψ₀_cd : ContDiff ℝ ∞ ψ₀ :=
    (contDiff_const.mul (hcd_α.sub hcd_β)).sub (contDiff_const.mul hg_sin_cd)
  have hψ₀_d1_eq : deriv ψ₀ = fun τ ↦
      Real.exp (-lam₁ * t₀) * (deriv (φ ∘ α₀) τ - deriv (φ ∘ β₀) τ) -
        C_amp * Real.exp (-μ_δ * t₀) * deriv g_sin τ := by
    funext τ
    have ha := (hcd_α.differentiable (by simp) τ).hasDerivAt
    have hb := (hcd_β.differentiable (by simp) τ).hasDerivAt
    have hg := (hg_sin_cd.differentiable (by simp) τ).hasDerivAt
    exact (((ha.sub hb).const_mul _).sub (hg.const_mul _)).deriv
  have hψ₀_d2 : HasDerivAt (deriv ψ₀)
      (Real.exp (-lam₁ * t₀) *
          (TauCeti.Manifold.hessian (𝓡 n) φ (γ 0) (e ⟨0, hn⟩ 0) (e ⟨0, hn⟩ 0) -
            TauCeti.Manifold.hessian (𝓡 n) φ (γ r₀) (-e ⟨0, hn⟩ r₀) (-e ⟨0, hn⟩ r₀)) -
        C_amp * Real.exp (-μ_δ * t₀) * (-μ_δ * Φ r₀)) 0 := by
    rw [hψ₀_d1_eq]
    exact (((hd2_α.sub hd2_β).const_mul _).sub (hg_sin_d2.const_mul _))
  have hhess_neg : TauCeti.Manifold.hessian (𝓡 n) φ (γ r₀)
      (-e ⟨0, hn⟩ r₀) (-e ⟨0, hn⟩ r₀) =
      TauCeti.Manifold.hessian (𝓡 n) φ (γ r₀) (e ⟨0, hn⟩ r₀) (e ⟨0, hn⟩ r₀) := by
    simp [TauCeti.Manifold.hessian_def]
  rw [hhess_neg] at hψ₀_d2
  have hnonpos := (deriv2_nonpos_of_localMax_zero
    (Eventually.of_forall fun τ ↦ hψ₀_cd.differentiable (by simp) τ)
    hψ₀_max hψ₀_d2).2
  linarith

/-- Transverse synchronous variation (`i ≠ 0`) in Andrews–Clutterbuck's maximum principle. -/
private theorem ac_transverse_variation_bound {n : ℕ} {M : Type*}
    [MetricSpace M] [ChartedSpace (EucN n) M] [CompactSpace M]
    [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) M]
    (hn : 1 ≤ n) {D_β δ lam₁ μ_δ C_amp t₀ : ℝ} {φ : C^∞⟮𝓡 n, M; ℝ⟯}
    (hδ_pos : 0 < δ) (hC_amp_pos : 0 < C_amp)
    (hΦ_mono : StrictMonoOn (fun r ↦ Real.sin (Real.pi / (2 * (D_β + δ)) * r)) (Icc 0 (D_β + δ)))
    {x₀ y₀ : M} (hr₀_pos : 0 < dist x₀ y₀) (hr₀_le_D : dist x₀ y₀ ≤ D_β)
    (hspatial_max : ∀ x y : M,
      Real.exp (-lam₁ * t₀) * (φ x - φ y) -
        C_amp * Real.exp (-μ_δ * t₀) *
          Real.sin (Real.pi / (2 * (D_β + δ)) * dist x y) ≤
      Real.exp (-lam₁ * t₀) * (φ x₀ - φ y₀) -
        C_amp * Real.exp (-μ_δ * t₀) *
          Real.sin (Real.pi / (2 * (D_β + δ)) * dist x₀ y₀))
    {v₀ : TangentSpace (𝓡 n) x₀} (hv₀_norm : ‖v₀‖ = 1)
    (hγ_geod : TauCeti.Manifold.IsGeodesicCurveOn (𝓡 n)
      (TauCeti.Manifold.maximalGeodesic (𝓡 n) M x₀ v₀) univ)
    (hγ0 : TauCeti.Manifold.maximalGeodesic (𝓡 n) M x₀ v₀ 0 = x₀)
    (hγr₀ : TauCeti.Manifold.maximalGeodesic (𝓡 n) M x₀ v₀ (dist x₀ y₀) = y₀)
    {e : Fin n → ∀ t : ℝ,
      TangentSpace (𝓡 n) (TauCeti.Manifold.maximalGeodesic (𝓡 n) M x₀ v₀ t)}
    (he_cmd : ∀ i : Fin n, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
      (fun t ↦ TotalSpace.mk' (EucN n)
        (TauCeti.Manifold.maximalGeodesic (𝓡 n) M x₀ v₀ t) (e i t)))
    (he_on : ∀ t : ℝ, Orthonormal ℝ (fun i : Fin n ↦ e i t))
    (he0_vel : ∀ t : ℝ, e ⟨0, hn⟩ t =
      TauCeti.Manifold.curveVelocity (𝓡 n)
        (TauCeti.Manifold.maximalGeodesic (𝓡 n) M x₀ v₀) t)
    {i : Fin n} (hi_ne0 : i ≠ ⟨0, hn⟩) :
    let γ := TauCeti.Manifold.maximalGeodesic (𝓡 n) M x₀ v₀
    let r₀ := dist x₀ y₀
    Real.exp (-lam₁ * t₀) *
        (TauCeti.Manifold.hessian (𝓡 n) φ (γ 0) (e i 0) (e i 0) -
          TauCeti.Manifold.hessian (𝓡 n) φ (γ r₀) (e i r₀) (e i r₀)) ≤
      C_amp * Real.exp (-μ_δ * t₀) *
        (Real.pi / (2 * (D_β + δ)) * Real.cos (Real.pi / (2 * (D_β + δ)) * r₀)) *
        TauCeti.Manifold.indexForm (𝓡 n) γ (e i) (e i) 0 r₀ := by
  intro γ r₀
  set α_freq := Real.pi / (2 * (D_β + δ))
  let Φ : ℝ → ℝ := fun r ↦ Real.sin (α_freq * r)
  have hexp_u : ∀ p : M, TauCeti.Manifold.expDomain (𝓡 n) M p = univ := fun p ↦
    TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := 𝓡 n) p
  have hgeod_for : ∀ (p : M) (v : TangentSpace (𝓡 n) p),
      TauCeti.Manifold.geodesicInterval (𝓡 n) M p v = univ := fun p v ↦ by
    rw [TauCeti.Manifold.geodesicInterval_eq_preimage_expDomain, hexp_u, preimage_univ]
  have hgeod_u : TauCeti.Manifold.geodesicInterval (𝓡 n) M x₀ v₀ = univ := hgeod_for x₀ v₀
  let F_i := TauCeti.Manifold.exponentialVariation (𝓡 n) γ (e i)
  let E_i : ℝ → ℝ := fun τ ↦ TauCeti.Manifold.energy (𝓡 n) (F_i τ) 0 r₀
  obtain ⟨hev_Ei_diff, hd1_Ei, hd2_Ei⟩ := hasDerivAt2_energy_expVar_compact hγ_geod (he_cmd i) 0 r₀
  have horth_end : ∀ s : ℝ, ⟪e i s, TauCeti.Manifold.curveVelocity (𝓡 n) γ s⟫ = 0 := fun s ↦ by
    rw [← he0_vel s]
    simpa [hi_ne0] using orthonormal_iff_ite.mp (he_on s) i ⟨0, hn⟩
  rw [horth_end r₀, horth_end 0, sub_self] at hd1_Ei
  have hEi_0 : E_i 0 = r₀ / 2 := by
    dsimp only [E_i, F_i]
    rw [TauCeti.Manifold.exponentialVariation_zero,
      TauCeti.Manifold.energy_maximalGeodesic (by simp [hgeod_u]) (by simp [hgeod_u])]
    simp [hv₀_norm]
  let L_i : ℝ → ℝ := fun τ ↦ Real.sqrt (2 * r₀ * E_i τ)
  have h2rEi_0 : 2 * r₀ * E_i 0 = r₀ ^ 2 := by rw [hEi_0]; ring
  have hLi_0 : L_i 0 = r₀ := by
    dsimp only [L_i]
    rw [h2rEi_0, Real.sqrt_sq hr₀_pos.le]
  have hEi_cont0 : ContinuousAt E_i 0 := hd1_Ei.continuousAt
  have hev_2rEi_pos : ∀ᶠ τ in 𝓝 (0 : ℝ), (r₀ ^ 2 / 2) < 2 * r₀ * E_i τ := by
    have hc : ContinuousAt (fun τ ↦ 2 * r₀ * E_i τ) 0 := continuousAt_const.mul hEi_cont0
    refine hc.eventually (lt_mem_nhds ?_)
    dsimp only
    rw [h2rEi_0]
    linarith [sq_pos_of_pos hr₀_pos]
  have hev_Li_lt : ∀ᶠ τ in 𝓝 (0 : ℝ), L_i τ < D_β + δ := by
    have hc : ContinuousAt L_i 0 :=
      Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul hEi_cont0)
    refine hc.eventually (gt_mem_nhds ?_)
    rw [hLi_0]
    linarith
  have hdist_le_Li : ∀ τ : ℝ, dist (F_i τ 0) (F_i τ r₀) ≤ L_i τ := by
    intro τ
    have hFi_cmd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ (F_i τ) := fun s ↦
      (TauCeti.Manifold.contMDiffAt_exponentialVariation γ (e i) (he_cmd i s)
        (by simp [hgeod_for])).comp s (contDiff_prodMk_right τ).contMDiff.contMDiffAt
    have hcs := dist_sq_le_two_mul_energy_compact hFi_cmd hr₀_pos.le
    rw [sub_zero] at hcs
    exact Real.le_sqrt_of_sq_le hcs
  have hev_Li_d1 : ∀ᶠ τ in 𝓝 (0 : ℝ),
      HasDerivAt L_i ((2 * r₀ * deriv E_i τ) / (2 * L_i τ)) τ := by
    filter_upwards [hev_Ei_diff, hev_2rEi_pos] with τ hdiff hpos
    have hpos0 : 0 < 2 * r₀ * E_i τ := (by positivity : 0 < r₀ ^ 2 / 2).trans hpos
    exact ((hdiff.hasDerivAt.const_mul (2 * r₀)).sqrt hpos0.ne')
  have hd1_Li : HasDerivAt L_i 0 0 := by
    have hpos0 : 0 < 2 * r₀ * E_i 0 := by rw [h2rEi_0]; positivity
    refine ((hd1_Ei.const_mul (2 * r₀)).sqrt hpos0.ne').congr_deriv ?_
    simp
  have hd2_Li : HasDerivAt (deriv L_i)
      (TauCeti.Manifold.indexForm (𝓡 n) γ (e i) (e i) 0 r₀) 0 := by
    have hderiv_ev : deriv L_i =ᶠ[𝓝 (0 : ℝ)] fun τ ↦ r₀ * deriv E_i τ / L_i τ := by
      filter_upwards [hev_Li_d1] with τ hτ
      rw [hτ.deriv]
      ring
    have hd_quot : HasDerivAt (fun τ ↦ r₀ * deriv E_i τ / L_i τ)
        (TauCeti.Manifold.indexForm (𝓡 n) γ (e i) (e i) 0 r₀) 0 := by
      refine ((hd2_Ei.const_mul r₀).div hd1_Li (hLi_0 ▸ hr₀_pos.ne')).congr_deriv ?_
      dsimp only [γ, E_i, F_i] at *
      rw [hLi_0, mul_zero, sub_zero, sq, mul_div_mul_right _ _ hr₀_pos.ne',
        mul_div_cancel_left₀ _ hr₀_pos.ne']
    exact hd_quot.congr_of_eventuallyEq hderiv_ev
  have hev_ΦLi_d1 : ∀ᶠ τ in 𝓝 (0 : ℝ),
      HasDerivAt (Φ ∘ L_i) (α_freq * Real.cos (α_freq * L_i τ) * deriv L_i τ) τ := by
    filter_upwards [hev_Li_d1] with τ hτ
    have hΦ_d : HasDerivAt Φ (α_freq * Real.cos (α_freq * L_i τ)) (L_i τ) := by
      refine ((Real.hasDerivAt_sin (α_freq * L_i τ)).comp (L_i τ)
        ((hasDerivAt_id' (L_i τ)).const_mul α_freq)).congr_deriv ?_
      ring
    exact hΦ_d.comp τ hτ.differentiableAt.hasDerivAt
  have hd2_ΦLi : HasDerivAt (deriv (Φ ∘ L_i))
      ((α_freq * Real.cos (α_freq * r₀)) *
        TauCeti.Manifold.indexForm (𝓡 n) γ (e i) (e i) 0 r₀) 0 := by
    have hderiv_ev : deriv (Φ ∘ L_i) =ᶠ[𝓝 (0 : ℝ)]
        fun τ ↦ α_freq * Real.cos (α_freq * L_i τ) * deriv L_i τ :=
      hev_ΦLi_d1.mono fun τ hτ ↦ hτ.deriv
    have hcos_d : HasDerivAt (fun τ ↦ α_freq * Real.cos (α_freq * L_i τ)) 0 0 := by
      have h1 := (Real.hasDerivAt_cos (α_freq * L_i 0)).comp (0 : ℝ) (hd1_Li.const_mul α_freq)
      exact (h1.const_mul α_freq).congr_deriv (by simp)
    refine ((hcos_d.mul hd2_Li).congr_deriv ?_).congr_of_eventuallyEq hderiv_ev
    rw [hd1_Li.deriv, hLi_0]
    ring
  let α_i : ℝ → M := fun τ ↦ F_i τ 0
  let β_i : ℝ → M := fun τ ↦ F_i τ r₀
  have hα_i_eq : α_i = fun s ↦ TauCeti.Manifold.riemannianExp (𝓡 n) M (γ 0) (s • e i 0) :=
    funext fun s ↦ TauCeti.Manifold.exponentialVariation_apply γ (e i) s 0
  have hβ_i_eq : β_i = fun s ↦ TauCeti.Manifold.riemannianExp (𝓡 n) M (γ r₀) (s • e i r₀) :=
    funext fun s ↦ TauCeti.Manifold.exponentialVariation_apply γ (e i) s r₀
  let ψ_i : ℝ → ℝ := fun τ ↦
    Real.exp (-lam₁ * t₀) * ((φ ∘ α_i) τ - (φ ∘ β_i) τ) -
      C_amp * Real.exp (-μ_δ * t₀) * (Φ ∘ L_i) τ
  have hψ_i_max : ∀ᶠ τ in 𝓝 (0 : ℝ), ψ_i τ ≤ ψ_i 0 := by
    filter_upwards [hev_Li_lt] with τ hτ_lt
    have hd_le := hdist_le_Li τ
    have hΦ_le : Φ (dist (α_i τ) (β_i τ)) ≤ Φ (L_i τ) :=
      hΦ_mono.monotoneOn ⟨dist_nonneg, hd_le.trans hτ_lt.le⟩
        ⟨Real.sqrt_nonneg _, hτ_lt.le⟩ hd_le
    have h1 : ψ_i τ ≤ Real.exp (-lam₁ * t₀) * (φ (α_i τ) - φ (β_i τ)) -
        C_amp * Real.exp (-μ_δ * t₀) * Φ (dist (α_i τ) (β_i τ)) := by
      dsimp only [ψ_i, Function.comp_apply]
      have hpos_c : 0 ≤ C_amp * Real.exp (-μ_δ * t₀) :=
        mul_nonneg hC_amp_pos.le (Real.exp_pos _).le
      nlinarith [mul_le_mul_of_nonneg_left hΦ_le hpos_c]
    have h0_eq : ψ_i 0 = Real.exp (-lam₁ * t₀) * (φ x₀ - φ y₀) -
        C_amp * Real.exp (-μ_δ * t₀) * Φ (dist x₀ y₀) := by
      rw [show ψ_i 0 = Real.exp (-lam₁ * t₀) * ((φ ∘ α_i) 0 - (φ ∘ β_i) 0) -
        C_amp * Real.exp (-μ_δ * t₀) * Φ (L_i 0) from rfl,
        hLi_0, hα_i_eq, hβ_i_eq]
      dsimp only [Function.comp_apply, γ, r₀]
      rw [zero_smul, zero_smul, TauCeti.Manifold.riemannianExp_zero,
        TauCeti.Manifold.riemannianExp_zero, hγ0, hγr₀]
    rw [h0_eq]
    exact h1.trans (hspatial_max (α_i τ) (β_i τ))
  obtain ⟨hcd_αi, _, hd2_αi⟩ := hasDerivAt2_comp_riemannianExp_zero φ.contMDiff (γ 0) (e i 0)
  obtain ⟨hcd_βi, _, hd2_βi⟩ := hasDerivAt2_comp_riemannianExp_zero φ.contMDiff (γ r₀) (e i r₀)
  rw [← hα_i_eq] at hcd_αi hd2_αi
  rw [← hβ_i_eq] at hcd_βi hd2_βi
  have hev_ψi_diff : ∀ᶠ τ in 𝓝 (0 : ℝ), DifferentiableAt ℝ ψ_i τ := by
    filter_upwards [hev_ΦLi_d1] with τ hτ
    have ha : DifferentiableAt ℝ (φ ∘ α_i) τ := hcd_αi.differentiable (by simp) τ
    have hb : DifferentiableAt ℝ (φ ∘ β_i) τ := hcd_βi.differentiable (by simp) τ
    exact DifferentiableAt.fun_sub (DifferentiableAt.const_mul (DifferentiableAt.fun_sub ha hb) _)
      (DifferentiableAt.const_mul hτ.differentiableAt _)
  have hev_ψi_d1 : deriv ψ_i =ᶠ[𝓝 (0 : ℝ)] fun τ ↦
      Real.exp (-lam₁ * t₀) * (deriv (φ ∘ α_i) τ - deriv (φ ∘ β_i) τ) -
        C_amp * Real.exp (-μ_δ * t₀) * deriv (Φ ∘ L_i) τ := by
    filter_upwards [hev_ΦLi_d1] with τ hτ
    have ha : HasDerivAt (φ ∘ α_i) (deriv (φ ∘ α_i) τ) τ :=
      (hcd_αi.differentiable (by simp) τ).hasDerivAt
    have hb : HasDerivAt (φ ∘ β_i) (deriv (φ ∘ β_i) τ) τ :=
      (hcd_βi.differentiable (by simp) τ).hasDerivAt
    have hd_all : HasDerivAt ψ_i
        (Real.exp (-lam₁ * t₀) * (deriv (φ ∘ α_i) τ - deriv (φ ∘ β_i) τ) -
          C_amp * Real.exp (-μ_δ * t₀) * deriv (Φ ∘ L_i) τ) τ :=
      ((ha.sub hb).const_mul (Real.exp (-lam₁ * t₀))).sub
        (hτ.differentiableAt.hasDerivAt.const_mul (C_amp * Real.exp (-μ_δ * t₀)))
    exact hd_all.deriv
  have hd2_ψi : HasDerivAt (deriv ψ_i)
      (Real.exp (-lam₁ * t₀) *
          (TauCeti.Manifold.hessian (𝓡 n) φ (γ 0) (e i 0) (e i 0) -
            TauCeti.Manifold.hessian (𝓡 n) φ (γ r₀) (e i r₀) (e i r₀)) -
        C_amp * Real.exp (-μ_δ * t₀) *
          ((α_freq * Real.cos (α_freq * r₀)) *
            TauCeti.Manifold.indexForm (𝓡 n) γ (e i) (e i) 0 r₀)) 0 := by
    have hd_rhs : HasDerivAt
        (fun τ ↦ Real.exp (-lam₁ * t₀) * (deriv (φ ∘ α_i) τ - deriv (φ ∘ β_i) τ) -
          C_amp * Real.exp (-μ_δ * t₀) * deriv (Φ ∘ L_i) τ)
        (Real.exp (-lam₁ * t₀) *
            (TauCeti.Manifold.hessian (𝓡 n) φ (γ 0) (e i 0) (e i 0) -
              TauCeti.Manifold.hessian (𝓡 n) φ (γ r₀) (e i r₀) (e i r₀)) -
          C_amp * Real.exp (-μ_δ * t₀) *
            ((α_freq * Real.cos (α_freq * r₀)) *
              TauCeti.Manifold.indexForm (𝓡 n) γ (e i) (e i) 0 r₀)) 0 :=
      ((hd2_αi.sub hd2_βi).const_mul (Real.exp (-lam₁ * t₀))).sub
        (hd2_ΦLi.const_mul (C_amp * Real.exp (-μ_δ * t₀)))
    exact hd_rhs.congr_of_eventuallyEq hev_ψi_d1
  have hnonpos := (deriv2_nonpos_of_localMax_zero hev_ψi_diff hψ_i_max hd2_ψi).2
  linarith

/-- **Cut-Locus-Free Andrews–Clutterbuck Sharp Eigenvalue Bound on Closed Manifolds with
`Ric ≥ 0`**: extracted over abstract `{n : ℕ} {M : Type*}` so `whnf` never unfolds
`SmoothBoundary`. -/
private theorem eigenvalue_ge_pi_sq_div_diam_sq_of_ricci_nonneg {n : ℕ} {M : Type*}
    [MetricSpace M] [ChartedSpace (EucN n) M] [CompactSpace M]
    [IsManifold (𝓡 n) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContinuousRiemannianBundle (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EucN n) (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) M]
    (hn : 1 ≤ n)
    (hframe : ∀ (x₀ : M) {v₀ : TangentSpace (𝓡 n) x₀}, ‖v₀‖ = 1 →
      ∃ e : Fin n → ∀ t : ℝ,
          TangentSpace (𝓡 n) (TauCeti.Manifold.maximalGeodesic (𝓡 n) M x₀ v₀ t),
        (∀ i : Fin n, ContMDiff 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞
          (fun t ↦ TotalSpace.mk' (EucN n)
            (TauCeti.Manifold.maximalGeodesic (𝓡 n) M x₀ v₀ t) (e i t))) ∧
        (∀ (i : Fin n) (t : ℝ),
          alongCurve (leviCivitaConnection (𝓡 n) M)
            (TauCeti.Manifold.maximalGeodesic (𝓡 n) M x₀ v₀) (e i) t = 0) ∧
        (∀ t : ℝ, Orthonormal ℝ (fun i : Fin n ↦ e i t)) ∧
        (∀ t : ℝ, e ⟨0, hn⟩ t =
          TauCeti.Manifold.curveVelocity (𝓡 n)
            (TauCeti.Manifold.maximalGeodesic (𝓡 n) M x₀ v₀) t))
    (hric : ∀ (x : M) (v : TangentSpace (𝓡 n) x),
      0 ≤ (leviCivitaConnection (𝓡 n) M).ricciTensor x v v)
    {lam₁ : ℝ} {φ : C^∞⟮𝓡 n, M; ℝ⟯}
    (_hlam₁ : 0 < lam₁)
    (heig : ∀ x : M, TauCeti.Manifold.laplaceBeltrami (𝓡 n) φ x = -lam₁ * φ x)
    (hnonconst : ∃ x y : M, φ y < φ x) :
    Real.pi ^ 2 / Metric.diam (Set.univ : Set M) ^ 2 ≤ lam₁ := by
  set D_β := Metric.diam (Set.univ : Set M)
  obtain ⟨x_hi, y_lo, hφ_diff_pos⟩ := hnonconst
  have hxy_ne : x_hi ≠ y_lo := fun h ↦ (h ▸ hφ_diff_pos).false
  have hD_pos : 0 < D_β :=
    (dist_pos.mpr hxy_ne).trans_le (dist_le_diam_of_mem isBounded_of_compactSpace
      (mem_univ x_hi) (mem_univ y_lo))
  by_contra hlt_pi
  push Not at hlt_pi
  have hcont_μ : ContinuousAt (fun δ : ℝ ↦ Real.pi ^ 2 / (D_β + δ) ^ 2) 0 := by
    refine ContinuousAt.div continuousAt_const ?_ (by simpa using pow_ne_zero 2 hD_pos.ne')
    exact (continuousAt_const.add continuousAt_id).pow 2
  have hev_μ : ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ), lam₁ < Real.pi ^ 2 / (D_β + δ) ^ 2 :=
    hcont_μ.eventually (lt_mem_nhds (by simpa using hlt_pi))
  obtain ⟨r_δ, hr_δ_pos, hr_δ_lt⟩ := Metric.mem_nhds_iff.mp hev_μ
  set δ := r_δ / 2
  have hδ_pos : 0 < δ := half_pos hr_δ_pos
  have hDδ_pos : 0 < D_β + δ := by linarith
  set μ_δ := Real.pi ^ 2 / (D_β + δ) ^ 2
  have hlam_lt_μ : lam₁ < μ_δ :=
    hr_δ_lt (by rw [mem_ball, Real.dist_0_eq_abs, abs_of_pos hδ_pos]; exact half_lt_self hr_δ_pos)
  have hexp_u : ∀ p : M, TauCeti.Manifold.expDomain (𝓡 n) M p = univ := fun p ↦
    TauCeti.Manifold.expDomain_eq_univ_of_completeSpace (I := 𝓡 n) p
  obtain ⟨L_max, hL_max⟩ := (isCompact_range
    (TauCeti.Manifold.continuous_norm_mgradient (φ.contMDiff.of_le (by simp)))).bddAbove
  set L_lip := max L_max 1
  have hL_lip_pos : 0 < L_lip := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hnorm_grad_le : ∀ z : M, ‖TauCeti.Manifold.mgradient (𝓡 n) φ z‖ ≤ L_lip := fun z ↦
    (hL_max ⟨z, rfl⟩).trans (le_max_left _ _)
  have hφ_lip : ∀ x y : M, φ x - φ y ≤ L_lip * dist x y := by
    intro x y
    obtain ⟨v, hv_exp, hv_norm⟩ :=
      TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist (I := 𝓡 n) (hexp_u y) x
    let σ : ℝ → M := fun s ↦ TauCeti.Manifold.riemannianExp (𝓡 n) M y (s • v)
    have hσ0 : σ 0 = y := by simp [σ]
    have hσ1 : σ 1 = x := by simpa [σ] using hv_exp
    have hσ_max : σ = TauCeti.Manifold.maximalGeodesic (𝓡 n) M y v :=
      funext fun s ↦ TauCeti.Manifold.riemannianExp_smul y v s
    have hgeod_u : TauCeti.Manifold.geodesicInterval (𝓡 n) M y v = univ := by
      rw [TauCeti.Manifold.geodesicInterval_eq_preimage_expDomain, hexp_u, preimage_univ]
    have hσ_cmd : ContMDiff 𝓘(ℝ, ℝ) (𝓡 n) ∞ σ := fun s ↦
      (TauCeti.Manifold.contMDiffAt_riemannianExp (by simp [hexp_u])).comp s
        (contDiff_id.smul contDiff_const).contMDiff.contMDiffAt
    have hd_all : ∀ s : ℝ,
        HasDerivAt (φ ∘ σ)
          ⟪TauCeti.Manifold.mgradient (𝓡 n) φ (σ s),
            TauCeti.Manifold.curveVelocity (𝓡 n) σ s⟫ s := fun s ↦ by
      have hd := TauCeti.Manifold.hasDerivAt_comp_curve ((φ.contMDiff (σ s)).mdifferentiableAt
        (by simp)) (TauCeti.Manifold.hasMFDerivAt_curveVelocity
          ((hσ_cmd s).mdifferentiableAt (by simp)))
      rwa [← TauCeti.Manifold.inner_mgradient] at hd
    have hvel_norm_le : ∀ s : ℝ,
        ‖⟪TauCeti.Manifold.mgradient (𝓡 n) φ (σ s),
            TauCeti.Manifold.curveVelocity (𝓡 n) σ s⟫‖ ≤ L_lip * dist x y := by
      intro s
      have hn_vel : ‖TauCeti.Manifold.curveVelocity (𝓡 n) σ s‖ = dist x y := by
        rw [hσ_max, ← TauCeti.Manifold.curveVelocityWithin_univ, ← hgeod_u,
          TauCeti.Manifold.norm_curveVelocityWithin_maximalGeodesic (by simp [hgeod_u]),
          hv_norm, dist_comm]
      calc ‖⟪TauCeti.Manifold.mgradient (𝓡 n) φ (σ s),
              TauCeti.Manifold.curveVelocity (𝓡 n) σ s⟫‖
          ≤ ‖TauCeti.Manifold.mgradient (𝓡 n) φ (σ s)‖ *
              ‖TauCeti.Manifold.curveVelocity (𝓡 n) σ s‖ := norm_inner_le_norm _ _
        _ ≤ L_lip * dist x y := by
            rw [hn_vel]
            exact mul_le_mul_of_nonneg_right (hnorm_grad_le (σ s)) dist_nonneg
    have hmvt' : ‖(φ ∘ σ) 1 - (φ ∘ σ) 0‖ ≤ L_lip * dist x y :=
      norm_image_sub_le_of_norm_deriv_le_segment_01'
        (fun s _ ↦ (hd_all s).hasDerivWithinAt)
        fun s _ ↦ hvel_norm_le s
    rw [Function.comp_apply, Function.comp_apply, hσ1, hσ0, Real.norm_eq_abs] at hmvt'
    exact (le_abs_self _).trans hmvt'
  set α_freq := Real.pi / (2 * (D_β + δ))
  have hα_pos : 0 < α_freq := by dsimp [α_freq]; positivity
  have h4α_sq : 4 * α_freq ^ 2 = μ_δ := by
    dsimp only [α_freq, μ_δ]
    field_simp [hDδ_pos.ne']
    ring
  let Φ : ℝ → ℝ := fun r ↦ Real.sin (α_freq * r)
  have hΦ_jordan : ∀ r ∈ Icc (0 : ℝ) D_β, r / (D_β + δ) ≤ Φ r := by
    intro r ⟨hr0, hrD⟩
    have hθ0 : 0 ≤ α_freq * r := mul_nonneg hα_pos.le hr0
    have hθ_pi2 : α_freq * r ≤ Real.pi / 2 := by
      dsimp only [α_freq]
      calc Real.pi / (2 * (D_β + δ)) * r
          ≤ Real.pi / (2 * (D_β + δ)) * (D_β + δ) := by
            gcongr; linarith
        _ = Real.pi / 2 := by field_simp [hDδ_pos.ne']
    have hjord := Real.mul_le_sin hθ0 hθ_pi2
    calc r / (D_β + δ) = 2 / Real.pi * (α_freq * r) := by
          dsimp only [α_freq]
          field_simp [Real.pi_pos.ne', hDδ_pos.ne']
      _ ≤ Φ r := hjord
  have hΦ_mono : StrictMonoOn Φ (Icc 0 (D_β + δ)) := by
    intro r₁ hr₁ r₂ hr₂ hlt
    apply Real.sin_lt_sin_of_lt_of_le_pi_div_two
    · linarith [mul_nonneg hα_pos.le hr₁.1, Real.pi_pos]
    · dsimp only [α_freq]
      calc Real.pi / (2 * (D_β + δ)) * r₂
          ≤ Real.pi / (2 * (D_β + δ)) * (D_β + δ) := by gcongr; exact hr₂.2
        _ = Real.pi / 2 := by field_simp [hDδ_pos.ne']
    · exact mul_lt_mul_of_pos_left hlt hα_pos
  set C_amp := L_lip * (D_β + δ) + 1
  have hC_amp_pos : 0 < C_amp := by positivity
  let W_raw : M × M × ℝ → ℝ := fun p ↦
    Real.exp (-lam₁ * p.2.2) * (φ p.1 - φ p.2.1) -
      C_amp * Real.exp (-μ_δ * p.2.2) * Φ (dist p.1 p.2.1)
  have hW_t0 : ∀ x y : M, W_raw (x, y, 0) ≤ 0 := by
    intro x y
    dsimp only [W_raw]
    simp only [mul_zero, Real.exp_zero, one_mul, mul_one]
    have hr_mem : dist x y ∈ Icc (0 : ℝ) D_β :=
      ⟨dist_nonneg, dist_le_diam_of_mem isBounded_of_compactSpace (mem_univ x) (mem_univ y)⟩
    have hj := hΦ_jordan (dist x y) hr_mem
    have hmul_j := mul_le_mul_of_nonneg_left hj hC_amp_pos.le
    have hlip := hφ_lip x y
    have hL_le : L_lip * dist x y ≤ C_amp * (dist x y / (D_β + δ)) := by
      dsimp only [C_amp]
      have h1 : (L_lip * (D_β + δ) + 1) * (dist x y / (D_β + δ)) =
          L_lip * dist x y + dist x y / (D_β + δ) := by
        field_simp [hDδ_pos.ne']
      rw [h1]
      linarith [div_nonneg (dist_nonneg (x := x) (y := y)) hDδ_pos.le]
    linarith
  have hexists_T : ∃ T > 0, 0 < W_raw (x_hi, y_lo, T) := by
    set Δφ := φ x_hi - φ y_lo
    have hΔφ_pos : 0 < Δφ := sub_pos.mpr hφ_diff_pos
    have hgap_pos : 0 < μ_δ - lam₁ := sub_pos.mpr hlam_lt_μ
    have hlim_inf : Tendsto (fun T : ℝ ↦ Real.exp ((μ_δ - lam₁) * T) * Δφ) atTop atTop :=
      Tendsto.atTop_mul_const hΔφ_pos
        (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hgap_pos tendsto_id))
    obtain ⟨T, hT_pos, hT_gt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
      (hlim_inf.eventually_gt_atTop (C_amp * Φ (dist x_hi y_lo)))).exists
    refine ⟨T, hT_pos, ?_⟩
    dsimp only [W_raw]
    have hmul_exp : Real.exp (μ_δ * T) * W_raw (x_hi, y_lo, T) =
        Real.exp ((μ_δ - lam₁) * T) * Δφ - C_amp * Φ (dist x_hi y_lo) := by
      dsimp only [W_raw, Δφ]
      calc Real.exp (μ_δ * T) * (Real.exp (-lam₁ * T) * (φ x_hi - φ y_lo) -
              C_amp * Real.exp (-μ_δ * T) * Φ (dist x_hi y_lo))
          = (Real.exp (μ_δ * T) * Real.exp (-lam₁ * T)) * (φ x_hi - φ y_lo) -
              C_amp * (Real.exp (μ_δ * T) * Real.exp (-μ_δ * T)) * Φ (dist x_hi y_lo) := by ring
        _ = Real.exp ((μ_δ - lam₁) * T) * (φ x_hi - φ y_lo) -
              C_amp * Φ (dist x_hi y_lo) := by
            rw [← Real.exp_add, ← Real.exp_add]
            have h1 : μ_δ * T + -lam₁ * T = (μ_δ - lam₁) * T := by ring
            have h2 : μ_δ * T + -μ_δ * T = 0 := by ring
            rw [h1, h2, Real.exp_zero, mul_one]
    have hpos_prod : 0 < Real.exp (μ_δ * T) * W_raw (x_hi, y_lo, T) := by linarith
    exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hpos_prod
  obtain ⟨T, hT_pos, hWT_pos⟩ := hexists_T
  let W_damp : M × M × ℝ → ℝ := fun p ↦ Real.exp (-p.2.2) * W_raw p
  have hW_damp_cont : Continuous W_damp := by
    dsimp only [W_damp, W_raw, Φ]
    fun_prop
  let K_dom : Set (M × M × ℝ) := univ ×ˢ (univ ×ˢ Icc 0 T)
  have hK_dom_comp : IsCompact K_dom :=
    isCompact_univ.prod (isCompact_univ.prod isCompact_Icc)
  have hK_dom_ne : K_dom.Nonempty :=
    ⟨(x_hi, y_lo, T), mem_univ _, mem_univ _, hT_pos.le, le_rfl⟩
  obtain ⟨⟨x₀, y₀, t₀⟩, hmem_max, hmax_all⟩ :=
    hK_dom_comp.exists_isMaxOn hK_dom_ne hW_damp_cont.continuousOn
  have ht₀_Icc : t₀ ∈ Icc 0 T := hmem_max.2.2
  have hmax_pos : 0 < W_damp (x₀, y₀, t₀) := by
    have hWT_damp : 0 < W_damp (x_hi, y_lo, T) :=
      mul_pos (Real.exp_pos _) hWT_pos
    exact hWT_damp.trans_le
      (hmax_all (show (x_hi, y_lo, T) ∈ K_dom from ⟨mem_univ _, mem_univ _, hT_pos.le, le_rfl⟩))
  have hW0_pos : 0 < W_raw (x₀, y₀, t₀) :=
    (mul_pos_iff_of_pos_left (Real.exp_pos (-t₀))).mp hmax_pos
  have ht₀_pos : 0 < t₀ := by
    rcases ht₀_Icc.1.eq_or_lt with rfl | hpos
    · exfalso; linarith [hW_t0 x₀ y₀]
    · exact hpos
  have hx₀_ne_y₀ : x₀ ≠ y₀ := by
    intro heq
    subst heq
    have h0 : W_raw (x₀, x₀, t₀) = 0 := by simp [W_raw, Φ]
    linarith
  set r₀ := dist x₀ y₀
  have hr₀_pos : 0 < r₀ := dist_pos.mpr hx₀_ne_y₀
  have hr₀_le_D : r₀ ≤ D_β :=
    dist_le_diam_of_mem isBounded_of_compactSpace (mem_univ x₀) (mem_univ y₀)
  have hspatial_max : ∀ x y : M, W_raw (x, y, t₀) ≤ W_raw (x₀, y₀, t₀) := by
    intro x y
    have hle := hmax_all (show (x, y, t₀) ∈ K_dom from ⟨mem_univ x, mem_univ y, ht₀_Icc⟩)
    exact le_of_mul_le_mul_left hle (Real.exp_pos (-t₀))
  have htime_nonneg :
      0 ≤ -W_raw (x₀, y₀, t₀) - lam₁ * Real.exp (-lam₁ * t₀) * (φ x₀ - φ y₀) +
        μ_δ * C_amp * Real.exp (-μ_δ * t₀) * Φ r₀ := by
    let θ : ℝ → ℝ := fun t ↦ W_damp (x₀, y₀, t)
    set dθ_raw := -lam₁ * Real.exp (-lam₁ * t₀) * (φ x₀ - φ y₀) +
      μ_δ * C_amp * Real.exp (-μ_δ * t₀) * Φ r₀
    have hd_raw : HasDerivAt (fun t ↦ W_raw (x₀, y₀, t)) dθ_raw t₀ := by
      dsimp only [W_raw]
      have hd1 : HasDerivAt (fun t ↦ Real.exp (-lam₁ * t) * (φ x₀ - φ y₀))
          ((-lam₁ * Real.exp (-lam₁ * t₀)) * (φ x₀ - φ y₀)) t₀ := by
        refine (((hasDerivAt_id' t₀).const_mul (-lam₁)).exp.mul_const _).congr_deriv ?_
        ring
      have hd2 : HasDerivAt (fun t ↦ C_amp * Real.exp (-μ_δ * t) * Φ r₀)
          (-(μ_δ * C_amp * Real.exp (-μ_δ * t₀) * Φ r₀)) t₀ := by
        have h_e : HasDerivAt (fun t ↦ Real.exp (-μ_δ * t))
            (-μ_δ * Real.exp (-μ_δ * t₀)) t₀ := by
          refine ((hasDerivAt_id' t₀).const_mul (-μ_δ)).exp.congr_deriv ?_
          ring
        refine ((h_e.const_mul C_amp).mul_const (Φ r₀)).congr_deriv ?_
        ring
      exact (hd1.sub hd2).congr_deriv (by dsimp only [dθ_raw]; ring)
    have hd_θ : HasDerivAt θ
        (Real.exp (-t₀) * (-W_raw (x₀, y₀, t₀) + dθ_raw)) t₀ := by
      have h_e : HasDerivAt (fun t ↦ Real.exp (-t)) (-Real.exp (-t₀)) t₀ := by
        refine (hasDerivAt_id' t₀).neg.exp.congr_deriv ?_
        simp
      refine (h_e.mul hd_raw).congr_deriv ?_
      ring
    suffices hderiv_nn : 0 ≤ Real.exp (-t₀) * (-W_raw (x₀, y₀, t₀) + dθ_raw) by
      have h := nonneg_of_mul_nonneg_right hderiv_nn (Real.exp_pos (-t₀))
      dsimp only [dθ_raw] at h
      linarith
    by_contra hneg
    push Not at hneg
    have hsl : Tendsto (fun t : ℝ ↦ (θ t - θ t₀) / (t - t₀)) (𝓝[<] t₀)
        (𝓝 (Real.exp (-t₀) * (-W_raw (x₀, y₀, t₀) + dθ_raw))) := by
      rw [hasDerivAt_iff_tendsto_slope] at hd_θ
      have hsub : Iio t₀ ⊆ {t₀}ᶜ := fun t ht ↦ Set.mem_compl_singleton_iff.mpr (ne_of_lt ht)
      exact (hd_θ.mono_left (nhdsWithin_mono t₀ hsub)).congr fun _ ↦ slope_def_field _ _ _
    have hev_lt : ∀ᶠ t in 𝓝[<] t₀, (θ t - θ t₀) / (t - t₀) < 0 :=
      hsl.eventually (gt_mem_nhds hneg)
    have hev_gt0 : ∀ᶠ t in 𝓝[<] t₀, 0 < t :=
      nhdsWithin_le_nhds (lt_mem_nhds ht₀_pos)
    obtain ⟨t₁, ht₁_lt_slope, ht₁_pos, ht₁_lt_t₀⟩ :=
      (hev_lt.and (hev_gt0.and self_mem_nhdsWithin)).exists
    have hsub_neg : t₁ - t₀ < 0 := sub_neg.mpr ht₁_lt_t₀
    have hnum_pos : 0 < θ t₁ - θ t₀ := by
      by_contra hle
      push Not at hle
      have hnn : 0 ≤ (θ t₁ - θ t₀) / (t₁ - t₀) := div_nonneg_of_nonpos hle hsub_neg.le
      linarith
    have hle_max : θ t₁ ≤ θ t₀ :=
      hmax_all (show (x₀, y₀, t₁) ∈ K_dom from
        ⟨mem_univ x₀, mem_univ y₀, ht₁_pos.le, ht₁_lt_t₀.le.trans ht₀_Icc.2⟩)
    linarith
  obtain ⟨w_min, hw_exp, hw_norm⟩ :=
    TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist (I := 𝓡 n) (hexp_u x₀) y₀
  have hw_min_ne : w_min ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hw_norm
    exact hr₀_pos.ne hw_norm
  set v₀ : TangentSpace (𝓡 n) x₀ := r₀⁻¹ • w_min
  have hv₀_norm : ‖v₀‖ = 1 := by
    dsimp only [v₀, r₀]
    rw [← hw_norm]
    exact norm_smul_inv_norm hw_min_ne
  have hr₀_v₀ : r₀ • v₀ = w_min := smul_inv_smul₀ hr₀_pos.ne' w_min
  set γ := TauCeti.Manifold.maximalGeodesic (𝓡 n) M x₀ v₀
  have hgeod_u : TauCeti.Manifold.geodesicInterval (𝓡 n) M x₀ v₀ = univ := by
    rw [TauCeti.Manifold.geodesicInterval_eq_preimage_expDomain, hexp_u, preimage_univ]
  have hγ_geod : TauCeti.Manifold.IsGeodesicCurveOn (𝓡 n) γ univ := by
    have hg := (TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic
      (I := 𝓡 n) (M := M) x₀ v₀).isGeodesicCurveOn
    rwa [hgeod_u] at hg
  have hγ0 : γ 0 = x₀ := TauCeti.Manifold.maximalGeodesic_zero x₀ v₀
  have hγr₀ : γ r₀ = y₀ := by
    change TauCeti.Manifold.maximalGeodesic (𝓡 n) M x₀ v₀ r₀ = y₀
    rw [← TauCeti.Manifold.riemannianExp_smul x₀ v₀ r₀, hr₀_v₀, hw_exp]
  obtain ⟨e, he_cmd, he_par, he_on, he0_vel⟩ := hframe x₀ hv₀_norm
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let b_onb : ∀ t : ℝ, OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) (γ t)) :=
    fun t ↦ OrthonormalBasis.mk (he_on t)
      ((he_on t).linearIndependent.span_eq_top_of_card_eq_finrank
        (by rw [Fintype.card_fin, TauCeti.finrank_tangentSpace (I := 𝓡 n),
          finrank_euclideanSpace_fin]) |>.ge)
  have hi0_bound :
      Real.exp (-lam₁ * t₀) *
          (TauCeti.Manifold.hessian (𝓡 n) φ (γ 0) (e ⟨0, hn⟩ 0) (e ⟨0, hn⟩ 0) -
            TauCeti.Manifold.hessian (𝓡 n) φ (γ r₀) (e ⟨0, hn⟩ r₀) (e ⟨0, hn⟩ r₀)) ≤
        -μ_δ * C_amp * Real.exp (-μ_δ * t₀) * Φ r₀ :=
    ac_tangential_reflection_bound hn hδ_pos hDδ_pos hC_amp_pos h4α_sq hΦ_mono
      hr₀_pos hr₀_le_D hspatial_max hv₀_norm hγ0 hγr₀ he0_vel
  have hi_orth_bound : ∀ i : Fin n, i ≠ ⟨0, hn⟩ →
      Real.exp (-lam₁ * t₀) *
          (TauCeti.Manifold.hessian (𝓡 n) φ (γ 0) (e i 0) (e i 0) -
            TauCeti.Manifold.hessian (𝓡 n) φ (γ r₀) (e i r₀) (e i r₀)) ≤
        C_amp * Real.exp (-μ_δ * t₀) * (α_freq * Real.cos (α_freq * r₀)) *
          TauCeti.Manifold.indexForm (𝓡 n) γ (e i) (e i) 0 r₀ := fun i hi_ne0 ↦
    ac_transverse_variation_bound hn hδ_pos hC_amp_pos hΦ_mono hr₀_pos hr₀_le_D
      hspatial_max hv₀_norm hγ_geod hγ0 hγr₀ he_cmd he_on he0_vel hi_ne0
  have hcos_nonneg : 0 ≤ α_freq * Real.cos (α_freq * r₀) := by
    refine mul_nonneg hα_pos.le (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩)
    · linarith [mul_pos hα_pos hr₀_pos, Real.pi_pos]
    · dsimp only [α_freq]
      calc Real.pi / (2 * (D_β + δ)) * r₀
          ≤ Real.pi / (2 * (D_β + δ)) * (D_β + δ) := by gcongr; linarith
        _ = Real.pi / 2 := by field_simp [hDδ_pos.ne']
  have hsum_idx_nonpos :
      ∑ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
        TauCeti.Manifold.indexForm (𝓡 n) γ (e i) (e i) 0 r₀ ≤ 0 := by
    have hm_lc := isMetricCompatible_leviCivitaConnection (I := 𝓡 n) (M := M)
    have hi0_idx : TauCeti.Manifold.indexForm (𝓡 n) γ (e ⟨0, hn⟩) (e ⟨0, hn⟩) 0 r₀ = 0 := by
      rw [TauCeti.Manifold.indexForm_def]
      have hfn0 : TauCeti.Manifold.indexFormIntegrand (𝓡 n) γ
          (e ⟨0, hn⟩) (e ⟨0, hn⟩) = fun _ ↦ 0 := funext fun s ↦ by
        rw [TauCeti.Manifold.indexFormIntegrand_def, he_par ⟨0, hn⟩ s, inner_zero_left,
          he0_vel s]
        dsimp only [γ]
        set v_s := TauCeti.Manifold.curveVelocity (𝓡 n)
          (TauCeti.Manifold.maximalGeodesic (𝓡 n) M x₀ v₀) s
        have hskew := hm_lc.inner_curvatureTensor_eq_neg (x :=
          TauCeti.Manifold.maximalGeodesic (𝓡 n) M x₀ v₀ s) v_s v_s v_s v_s
        have hcomm : ⟪v_s, (leviCivitaConnection (𝓡 n) M).curvatureTensor
            (TauCeti.Manifold.maximalGeodesic (𝓡 n) M x₀ v₀ s) v_s v_s v_s⟫ =
          ⟪(leviCivitaConnection (𝓡 n) M).curvatureTensor
            (TauCeti.Manifold.maximalGeodesic (𝓡 n) M x₀ v₀ s) v_s v_s v_s, v_s⟫ :=
          real_inner_comm _ _
        linarith [hskew, hcomm]
      rw [hfn0, intervalIntegral.integral_zero]
    have hsum_all : ∑ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
        TauCeti.Manifold.indexForm (𝓡 n) γ (e i) (e i) 0 r₀ =
        ∑ i : Fin n, TauCeti.Manifold.indexForm (𝓡 n) γ (e i) (e i) 0 r₀ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n)),
        hi0_idx, zero_add]
    rw [hsum_all]
    simp_rw [TauCeti.Manifold.indexForm_def]
    have hint_each : ∀ i : Fin n,
        IntervalIntegrable (TauCeti.Manifold.indexFormIntegrand (𝓡 n) γ (e i) (e i))
          volume 0 r₀ := fun i ↦
      TauCeti.Manifold.intervalIntegrable_indexFormIntegrand
        ((he_cmd i).contMDiffOn.of_le (by simp)) ((he_cmd i).contMDiffOn.of_le (by simp))
    rw [← intervalIntegral.integral_finsetSum fun i _ ↦ hint_each i,
      ← neg_nonneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg hr₀_pos.le fun s _ ↦ ?_
    have hpt_ric : ∑ i : Fin n,
        TauCeti.Manifold.indexFormIntegrand (𝓡 n) γ (e i) (e i) s =
        -(leviCivitaConnection (𝓡 n) M).ricciTensor (γ s)
          (TauCeti.Manifold.curveVelocity (𝓡 n) γ s)
          (TauCeti.Manifold.curveVelocity (𝓡 n) γ s) := by
      rw [(leviCivitaConnection (𝓡 n) M).ricciTensor_eq_sum_inner (γ s) (b_onb s),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hb_i : b_onb s i = e i s := by simp [b_onb]
      rw [hb_i, TauCeti.Manifold.indexFormIntegrand_def, he_par i s, inner_zero_left, zero_sub,
        real_inner_comm]
    rw [hpt_ric, neg_neg]
    exact hric (γ s) (TauCeti.Manifold.curveVelocity (𝓡 n) γ s)
  have hsum_orth :
      ∑ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
        Real.exp (-lam₁ * t₀) *
          (TauCeti.Manifold.hessian (𝓡 n) φ (γ 0) (e i 0) (e i 0) -
            TauCeti.Manifold.hessian (𝓡 n) φ (γ r₀) (e i r₀) (e i r₀)) ≤ 0 := by
    calc ∑ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
          Real.exp (-lam₁ * t₀) *
            (TauCeti.Manifold.hessian (𝓡 n) φ (γ 0) (e i 0) (e i 0) -
              TauCeti.Manifold.hessian (𝓡 n) φ (γ r₀) (e i r₀) (e i r₀))
        ≤ ∑ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
            C_amp * Real.exp (-μ_δ * t₀) * (α_freq * Real.cos (α_freq * r₀)) *
              TauCeti.Manifold.indexForm (𝓡 n) γ (e i) (e i) 0 r₀ :=
          Finset.sum_le_sum fun i hi ↦ hi_orth_bound i (Finset.ne_of_mem_erase hi)
      _ = C_amp * Real.exp (-μ_δ * t₀) * (α_freq * Real.cos (α_freq * r₀)) *
            ∑ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
              TauCeti.Manifold.indexForm (𝓡 n) γ (e i) (e i) 0 r₀ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (mul_nonneg hC_amp_pos.le (Real.exp_pos _).le) hcos_nonneg)
          hsum_idx_nonpos
  have hlap_diff :
      Real.exp (-lam₁ * t₀) *
        (TauCeti.Manifold.laplaceBeltrami (𝓡 n) φ x₀ -
          TauCeti.Manifold.laplaceBeltrami (𝓡 n) φ y₀) ≤
      -μ_δ * C_amp * Real.exp (-μ_δ * t₀) * Φ r₀ := by
    rw [← hγ0, ← hγr₀,
      TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian (𝓡 n) φ (γ 0) (b_onb 0),
      TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian (𝓡 n) φ (γ r₀) (b_onb r₀)]
    have hb_sum : (∑ i : Fin n, TauCeti.Manifold.hessian (𝓡 n) φ (γ 0) (b_onb 0 i) (b_onb 0 i)) -
        (∑ i : Fin n, TauCeti.Manifold.hessian (𝓡 n) φ (γ r₀) (b_onb r₀ i) (b_onb r₀ i)) =
        ∑ i : Fin n, (TauCeti.Manifold.hessian (𝓡 n) φ (γ 0) (e i 0) (e i 0) -
          TauCeti.Manifold.hessian (𝓡 n) φ (γ r₀) (e i r₀) (e i r₀)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [b_onb]
    rw [hb_sum, Finset.mul_sum,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
    linarith [hi0_bound, hsum_orth]
  rw [heig x₀, heig y₀] at hlap_diff
  have hspatial_comb :
      -lam₁ * Real.exp (-lam₁ * t₀) * (φ x₀ - φ y₀) +
        μ_δ * C_amp * Real.exp (-μ_δ * t₀) * Φ r₀ ≤ 0 := by
    linarith
  linarith [htime_nonneg, hW0_pos]

/-- **Cut-Locus-Free Andrews–Clutterbuck Sharp Eigenvalue Bound on `SmoothBoundary`**:
every nonconstant smooth eigenfunction `Δ φ = -λ₁ φ` (`λ₁ > 0`) on `SmoothBoundary P hd β hβ`
satisfies `Real.pi ^ 2 / Metric.diam (Set.univ : Set (SmoothBoundary P hd β hβ)) ^ 2 ≤ λ₁`. -/
private theorem smoothBoundary_eigenvalue_ge_pi_sq_div_diam_sq {d : ℕ} (P : ConvexPolytope d)
    (hd : 3 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β)
    {lam₁ : ℝ} {φ : C^∞⟮𝓡 (d - 1), SmoothBoundary P hd β hβ; ℝ⟯}
    (hlam₁ : 0 < lam₁)
    (heig : ∀ x : SmoothBoundary P hd β hβ,
      TauCeti.Manifold.laplaceBeltrami (𝓡 (d - 1)) φ x = -lam₁ * φ x)
    (hnonconst : ∃ x y : SmoothBoundary P hd β hβ, φ y < φ x) :
    Real.pi ^ 2 / Metric.diam (Set.univ : Set (SmoothBoundary P hd β hβ)) ^ 2 ≤ lam₁ :=
  eigenvalue_ge_pi_sq_div_diam_sq_of_ricci_nonneg (n := d - 1) (M := SmoothBoundary P hd β hβ)
    (by omega)
    (fun x₀ _ hv₀ ↦ exists_parallel_onb_smoothBoundary P hd β hβ x₀ hv₀)
    (smoothBoundary_ricciTensor_nonneg P hd β hβ)
    hlam₁ heig hnonconst

/-- **Sharp `π^2 / D_β^2` Poincaré Inequality on `SmoothBoundary P hd β hβ`**:
for every `P : ConvexPolytope d` (`3 ≤ d`), `smoothBetaThreshold P < β`, and smooth function
`u : C^∞⟮𝓡 (d - 1), SmoothBoundary P hd β hβ; ℝ⟯`,
`(π^2 / D_β^2) * ∫ (u - ū)^2 dμ_β ≤ ∫ ‖∇_{M_β} u‖^2 dμ_β`. -/
private theorem smoothBoundary_poincare_pi_sq {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (β : ℝ) (hβ : smoothBetaThreshold P < β)
    (u : C^∞⟮𝓡 (d - 1), SmoothBoundary P hd β hβ; ℝ⟯) :
    let μ_β := smoothBoundaryMeasure P hd β hβ
    let D_β := Metric.diam (Set.univ : Set (SmoothBoundary P hd β hβ))
    Real.pi ^ 2 / D_β ^ 2 * ∫ x, (u x - ∫ y, u y ∂μ_β) ^ 2 ∂μ_β ≤
      ∫ x, ‖TauCeti.Manifold.mgradient (𝓡 (d - 1)) u x‖ ^ 2 ∂μ_β := by
  intro μ_β D_β
  let M := SmoothBoundary P hd β hβ
  let n := d - 1
  set dV := TauCeti.riemannianVolume (𝓡 n) M
  -- Nontriviality of `SmoothBoundary` (antipodal rays on `SmoothSphere d`):
  have hd_sub1 : 1 ≤ d - 1 := by omega
  let _ : Nontrivial M := by
    let p_plus : SmoothSphere d := defaultSmoothSphere d (by omega)
    have hne : p_plus ≠ -p_plus := ne_neg_of_mem_unit_sphere ℝ p_plus
    exact ⟨⟨smoothBoundaryMap P hd β hβ p_plus, smoothBoundaryMap P hd β hβ (-p_plus),
      fun h ↦ hne (congrArg TauCeti.WithMetric.ofWithMetric h)⟩⟩
  obtain ⟨ef⟩ := nonempty_smoothFirstEigenfunction (n := n) (M := M) hd_sub1
  have hgap : Real.pi ^ 2 / D_β ^ 2 ≤ ef.lam₁ :=
    smoothBoundary_eigenvalue_ge_pi_sq_div_diam_sq P hd β hβ ef.lam₁_pos ef.eig_eq ef.nonconst
  -- Scale from `dV` to `μ_β = ENNReal.ofReal (smoothArea P hd β hβ)⁻¹ • dV`:
  have hA_pos : 0 < smoothArea P hd β hβ := smoothArea_pos P hd β hβ
  have hμ_eq : μ_β = ENNReal.ofReal (smoothArea P hd β hβ)⁻¹ • dV := by
    rw [show μ_β = smoothBoundaryMeasure P hd β hβ from rfl, smoothBoundaryMeasure,
      ENNReal.ofReal_inv_of_pos hA_pos]
  have hdV_univ : dV.real univ = smoothArea P hd β hβ := by
    rw [smoothArea, TauCeti.riemannianTotalVolume_def]
  have hmean_eq : ∫ y, u y ∂μ_β = ⨍ y, u y ∂dV := by
    rw [hμ_eq, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr hA_pos).le,
      average_eq, hdV_univ]
  have hlhs_scale : ∫ x, (u x - ∫ y, u y ∂μ_β) ^ 2 ∂μ_β =
      (smoothArea P hd β hβ)⁻¹ * ∫ x, (u x - ⨍ y, u y ∂dV) ^ 2 ∂dV := by
    rw [hmean_eq, hμ_eq, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr hA_pos).le,
      smul_eq_mul]
  have hrhs_scale : ∫ x, ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂μ_β =
      (smoothArea P hd β hβ)⁻¹ * ∫ x, ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂dV := by
    rw [hμ_eq, integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr hA_pos).le, smul_eq_mul]
  rw [hlhs_scale, hrhs_scale]
  have hvar_nn : 0 ≤ ∫ x, (u x - ⨍ y, u y ∂dV) ^ 2 ∂dV :=
    integral_nonneg fun _ ↦ sq_nonneg _
  calc Real.pi ^ 2 / D_β ^ 2 * ((smoothArea P hd β hβ)⁻¹ * ∫ x, (u x - ⨍ y, u y ∂dV) ^ 2 ∂dV)
      = (smoothArea P hd β hβ)⁻¹ * (Real.pi ^ 2 / D_β ^ 2 * ∫ x, (u x - ⨍ y, u y ∂dV) ^ 2 ∂dV) := by
        ring
    _ ≤ (smoothArea P hd β hβ)⁻¹ * (ef.lam₁ * ∫ x, (u x - ⨍ y, u y ∂dV) ^ 2 ∂dV) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgap hvar_nn)
          (inv_pos.mpr hA_pos).le
    _ ≤ (smoothArea P hd β hβ)⁻¹ * ∫ x, ‖TauCeti.Manifold.mgradient (𝓡 n) u x‖ ^ 2 ∂dV :=
        mul_le_mul_of_nonneg_left (ef.rayleigh_smooth u) (inv_pos.mpr hA_pos).le

end SmoothAndrewsClutterbuck

/-! ### 3. Passage `β → ∞` for Smooth Ambient Functions on `Euc d` -/

section PassageBetaToInfty

/-- For every full-dimensional compact convex `d`-polytope (`3 ≤ d`), the intrinsic boundary
diameter `boundaryDiam P` is strictly positive. -/
theorem boundaryDiam_pos_of_three_le {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) :
    0 < boundaryDiam P := by
  let p_plus : SmoothSphere d := defaultSmoothSphere d (by omega)
  have hne : p_plus ≠ -p_plus := ne_neg_of_mem_unit_sphere ℝ p_plus
  let x₁ := polytopeRadialHomeomorph P (by omega) p_plus
  let x₂ := polytopeRadialHomeomorph P (by omega) (-p_plus)
  have hx_ne : x₁ ≠ x₂ := fun h ↦ hne ((polytopeRadialHomeomorph P (by omega)).injective h)
  rw [boundaryDiam]
  exact (dist_pos.mpr hx_ne).trans_le
    (Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ (mem_univ x₁) (mem_univ x₂))

/-- Squared Riemannian gradient norm of an ambient smooth function `W : Euc d → ℝ` restricted to
`SmoothBoundary P hd β hβ`. -/
private theorem norm_mgradient_comp_smoothBoundaryImmersion_sq {d : ℕ} (P : ConvexPolytope d)
    (hd : 3 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β)
    {W : Euc d → ℝ} (hW : ContDiff ℝ ∞ W) (x : SmoothBoundary P hd β hβ) :
    let u_β : C^∞⟮𝓡 (d - 1), SmoothBoundary P hd β hβ; ℝ⟯ :=
      ⟨W ∘ smoothBoundaryImmersion P hd β hβ,
        hW.contMDiff.comp (contMDiff_smoothBoundaryImmersion P hd β hβ)⟩
    ‖TauCeti.Manifold.mgradient (𝓡 (d - 1)) u_β x‖ ^ 2 =
      ‖∇ W (smoothBoundaryImmersion P hd β hβ x)‖ ^ 2 -
        ⟪smoothUnitNormal P hd β hβ x, ∇ W (smoothBoundaryImmersion P hd β hβ x)⟫ ^ 2 := by
  intro u_β
  let _ : IsManifold (𝓡 (d - 1)) 1 (SmoothBoundary P hd β hβ) :=
    IsManifold.of_le (n := (∞ : ℕ∞ω)) (by simp)
  set f_β := smoothBoundaryImmersion P hd β hβ
  set w := ∇ W (f_β x)
  set ν := smoothUnitNormal P hd β hβ x
  set w_tan := w - ⟪ν, w⟫ • ν
  have hν_norm : ‖ν‖ = 1 := norm_smoothUnitNormal P hd β hβ x
  have horth_wtan : ⟪ν, w_tan⟫ = 0 := by
    dsimp only [w_tan]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one,
      sub_self]
  set v_tan := smoothAmbientToTangent P hd β hβ x w_tan
  have hdf_v : mvfderiv (𝓡 (d - 1)) f_β x v_tan = w_tan :=
    mvfderiv_smoothAmbientToTangent_of_orth P hd β hβ x horth_wtan
  have hmgrad_eq : TauCeti.Manifold.mgradient (𝓡 (d - 1)) u_β x = v_tan := by
    apply ext_inner_right ℝ
    intro u
    rw [TauCeti.Manifold.inner_mgradient]
    have hcomp := TauCeti.mvfderiv_comp_apply_of_differentiableAt
      (g := f_β) (φ := W) (hW.differentiable (by simp) (f_β x))
      ((contMDiff_smoothBoundaryImmersion P hd β hβ x).mdifferentiableAt (by simp)) u
    change mvfderiv (𝓡 (d - 1)) (W ∘ f_β) x u = ⟪v_tan, u⟫
    rw [hcomp, ← toDual_gradient, InnerProductSpace.toDual_apply_apply,
      inner_mvfderiv_smoothBoundaryImmersion P hd β hβ x v_tan u, hdf_v]
    dsimp only [w_tan, w]
    rw [inner_sub_left, real_inner_smul_left,
      inner_smoothUnitNormal_mvfderiv P hd β hβ x u, mul_zero, sub_zero]
  rw [hmgrad_eq, ← real_inner_self_eq_norm_sq,
    inner_mvfderiv_smoothBoundaryImmersion P hd β hβ x v_tan v_tan, hdf_v]
  dsimp only [w_tan]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hν_norm, one_pow,
    real_inner_comm w ν]
  ring

/-- Squared operator norm of `fderiv ℝ (W ∘ facetEmbed P F) v` on the `(d - 1)`-dimensional facet
direction `(facetAffineSpan P F).direction`. -/
private theorem norm_fderiv_comp_facetEmbed_sq {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d)
    {W : Euc d → ℝ} (hW : ContDiff ℝ ∞ W) (F : P.Facet)
    (v : (facetAffineSpan P F).direction) :
    ‖fderiv ℝ (W ∘ facetEmbed P F) v‖ ^ 2 =
      ‖∇ W (facetEmbed P F v)‖ ^ 2 - ⟪facetNormal P F, ∇ W (facetEmbed P F v)⟫ ^ 2 := by
  let A := facetAffineSpan P F
  set u_F := facetNormal P F
  have huF_norm : ‖u_F‖ = 1 := norm_facetNormal P F
  -- Identify `A.direction = (ℝ ∙ u_F)ᗮ`:
  have hdir_eq : A.direction = (ℝ ∙ u_F)ᗮ := by
    obtain ⟨y₀, hy₀⟩ := F.nonempty
    have hy₀_eq := inner_facetNormal_eq_on_facet P F hy₀
    let H : AffineSubspace ℝ (Euc d) := AffineSubspace.mk' y₀ (ℝ ∙ u_F)ᗮ
    have hF_sub_H : F.carrier ⊆ (H : Set (Euc d)) := fun y hy ↦ by
      change y ∈ H
      rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_orthogonal_singleton_iff_inner_right]
      have hy_eq := inner_facetNormal_eq_on_facet P F hy
      have hdiff : y - y₀ = (y - boundaryCenter P) - (y₀ - boundaryCenter P) := by abel
      rw [hdiff, inner_sub_right, hy_eq, hy₀_eq, sub_self]
    have hspan_le : A ≤ H := affineSpan_le.mpr hF_sub_H
    have hdim_F : Module.finrank ℝ A.direction = d - 1 := by
      rw [show A.direction = (affineSpan ℝ F.carrier).direction from rfl, direction_affineSpan]
      have := F.finrank_add_one
      omega
    have hdim_H : Module.finrank ℝ H.direction = d - 1 := by
      rw [AffineSubspace.direction_mk']
      have htot := (ℝ ∙ u_F).finrank_add_finrank_orthogonal
      have hu_ne : u_F ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at huF_norm; exact zero_ne_one huF_norm
      rw [finrank_span_singleton hu_ne, finrank_euclideanSpace_fin] at htot
      omega
    exact (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hspan_le)
      (hdim_F.trans hdim_H.symm)).trans (AffineSubspace.direction_mk' y₀ _)
  have hemb_fderiv : HasFDerivAt (facetEmbed P F) A.direction.subtypeL v :=
    A.direction.subtypeL.hasFDerivAt.add_const (facetBasepoint P F : Euc d)
  have hcomp_fd : HasFDerivAt (W ∘ facetEmbed P F)
      ((fderiv ℝ W (facetEmbed P F v)).comp A.direction.subtypeL) v :=
    ((hW.differentiable (by simp) (facetEmbed P F v)).hasFDerivAt).comp v hemb_fderiv
  set w := ∇ W (facetEmbed P F v)
  set w_tan := w - ⟪u_F, w⟫ • u_F
  have hw_tan_mem : w_tan ∈ A.direction := by
    rw [hdir_eq, Submodule.mem_orthogonal_singleton_iff_inner_right]
    dsimp only [w_tan]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, huF_norm, one_pow, mul_one,
      sub_self]
  let w_sub : A.direction := ⟨w_tan, hw_tan_mem⟩
  have hclm_eq : fderiv ℝ (W ∘ facetEmbed P F) v = innerSL ℝ w_sub := by
    rw [hcomp_fd.fderiv]
    ext z
    have hz_orth : ⟪u_F, (z : Euc d)⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hdir_eq ▸ z.2)
    rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, innerSL_apply_apply,
      Submodule.coe_inner]
    dsimp only [w_sub, w_tan, w]
    rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, inner_sub_left,
      real_inner_smul_left, hz_orth, mul_zero, sub_zero]
  have hnorm_clm : ‖innerSL ℝ w_sub‖ = ‖w_sub‖ := by
    apply le_antisymm
    · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg w_sub) fun z ↦ ?_
      rw [innerSL_apply_apply]
      exact norm_inner_le_norm w_sub z
    · rcases eq_or_ne w_sub 0 with hw0 | hne
      · rw [hw0, norm_zero]
        exact ContinuousLinearMap.opNorm_nonneg _
      · have hu_n : ‖‖w_sub‖⁻¹ • w_sub‖ = 1 := norm_smul_inv_norm hne
        have hle := ContinuousLinearMap.le_opNorm (innerSL ℝ w_sub) (‖w_sub‖⁻¹ • w_sub)
        rw [hu_n, mul_one, innerSL_apply_apply, Submodule.coe_inner,
          Submodule.coe_smul_of_tower, real_inner_smul_right, ← Submodule.coe_inner,
          real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_of_pos (by
            have hpos := norm_pos_iff.mpr hne
            rw [sq, inv_mul_cancel_left₀ hpos.ne']
            exact hpos)] at hle
        have hpos := norm_pos_iff.mpr hne
        rwa [sq, inv_mul_cancel_left₀ hpos.ne'] at hle
  rw [hclm_eq, hnorm_clm, ← Submodule.norm_coe]
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, huF_norm, one_pow,
    real_inner_comm w u_F]
  ring

/-- Reusable `$L^\infty \times L^1$` convergence helper on `SmoothSphere d`: uniformly bounded
a.e.-convergent integrands paired against `smoothProbDensityTotal` converge to their integral
against `polytopeProbDensity`. -/
private theorem tendsto_integral_mul_smoothProbDensity {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {g : ℝ → SmoothSphere d → ℝ} {g_lim : SmoothSphere d → ℝ} {B : ℝ}
    (hB_nn : 0 ≤ B)
    (hg_meas : ∀ᶠ β : ℝ in atTop, AEStronglyMeasurable (g β) (sphereRoundVolume d))
    (hglim_meas : AEStronglyMeasurable g_lim (sphereRoundVolume d))
    (hg_bound : ∀ᶠ β : ℝ in atTop, ∀ᵐ q ∂sphereRoundVolume d, |g β q| ≤ B)
    (hglim_bound : ∀ᵐ q ∂sphereRoundVolume d, |g_lim q| ≤ B)
    (hg_ae : ∀ᵐ q ∂sphereRoundVolume d, Tendsto (fun β : ℝ ↦ g β q) atTop (𝓝 (g_lim q))) :
    Tendsto (fun β : ℝ ↦ ∫ q, g β q * smoothProbDensityTotal P hd β q ∂sphereRoundVolume d)
      atTop (𝓝 (∫ q, g_lim q * polytopeProbDensity P (by omega) q ∂sphereRoundVolume d)) := by
  have hd2 : 2 ≤ d := by omega
  set p_P := polytopeProbDensity P hd2
  have hA_pos : 0 < (boundaryArea P).toReal :=
    ENNReal.toReal_pos (boundaryArea_pos P hd2).ne' (boundaryArea_lt_top P hd2).ne
  set C_P := (boundaryArea P).toReal⁻¹ * (boundaryCircumradius P ^ d / boundaryInradius P)
  have hpP_meas : AEStronglyMeasurable p_P (sphereRoundVolume d) :=
    ((measurable_polytopeJacobian P hd2).const_mul _).aestronglyMeasurable
  have hpP_nn : ∀ q, 0 ≤ p_P q := fun q ↦
    mul_nonneg (inv_nonneg.mpr hA_pos.le) (polytopeJacobian_nonneg P hd2 q)
  have hpP_le : ∀ q, p_P q ≤ C_P := fun q ↦
    mul_le_mul_of_nonneg_left (polytopeJacobian_le P hd2 q) (inv_nonneg.mpr hA_pos.le)
  have hint_pP : Integrable p_P (sphereRoundVolume d) :=
    Integrable.mono' (integrable_const C_P) hpP_meas (Eventually.of_forall fun q ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hpP_nn q)]; exact hpP_le q)
  have hint_glim : Integrable (fun q ↦ g_lim q * p_P q) (sphereRoundVolume d) := by
    refine Integrable.mono' (integrable_const (B * C_P)) (hglim_meas.mul hpP_meas) ?_
    filter_upwards [hglim_bound] with q hq
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpP_nn q)]
    exact mul_le_mul hq (hpP_le q) (hpP_nn q) hB_nn
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hterm1 : Tendsto (fun β : ℝ ↦
      B * ∫ q, |smoothProbDensityTotal P hd β q - p_P q| ∂sphereRoundVolume d) atTop (𝓝 0) := by
    simpa using (tendsto_l1_smoothProbDensity_polytopeProbDensity P hd).const_mul B
  have hterm2 : Tendsto (fun β : ℝ ↦
      ∫ q, |g β q - g_lim q| * p_P q ∂sphereRoundVolume d) atTop (𝓝 0) := by
    have hm : ∀ᶠ β : ℝ in atTop,
        AEStronglyMeasurable (fun q ↦ |g β q - g_lim q| * p_P q) (sphereRoundVolume d) := by
      filter_upwards [hg_meas] with β hβm
      exact ((hβm.sub hglim_meas).norm).mul hpP_meas
    have hb : ∀ᶠ β : ℝ in atTop, ∀ᵐ q ∂sphereRoundVolume d,
        ‖|g β q - g_lim q| * p_P q‖ ≤ (2 * B) * C_P := by
      filter_upwards [hg_bound] with β hβb
      filter_upwards [hβb, hglim_bound] with q hq1 hq2
      rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hpP_nn q)]
      have hdiff : |g β q - g_lim q| ≤ 2 * B :=
        (abs_sub _ _).trans (by linarith)
      exact mul_le_mul hdiff (hpP_le q) (hpP_nn q) (by linarith)
    have hae0 : ∀ᵐ q ∂sphereRoundVolume d,
        Tendsto (fun β : ℝ ↦ |g β q - g_lim q| * p_P q) atTop (𝓝 0) := by
      filter_upwards [hg_ae] with q hq
      simpa using ((hq.sub_const (g_lim q)).abs).mul_const (p_P q)
    simpa using tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ (2 * B) * C_P) hm hb (integrable_const _) hae0
  have hsum0 : Tendsto (fun β : ℝ ↦
      B * (∫ q, |smoothProbDensityTotal P hd β q - p_P q| ∂sphereRoundVolume d) +
        ∫ q, |g β q - g_lim q| * p_P q ∂sphereRoundVolume d) atTop (𝓝 0) := by
    simpa using hterm1.add hterm2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hsum0
  filter_upwards [eventually_gt_atTop (smoothBetaThreshold P), hg_meas, hg_bound] with
    β hβ hβ_meas hβ_bound
  rw [Real.norm_eq_abs]
  have hpβ_cont : Continuous (smoothProbDensity P hd β hβ) :=
    continuous_const.mul (continuous_smoothJacobian P (by omega) hβ)
  have hint_pβ : Integrable (smoothProbDensity P hd β hβ) (sphereRoundVolume d) :=
    hpβ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_gβ : Integrable (fun q ↦ g β q * smoothProbDensityTotal P hd β q)
      (sphereRoundVolume d) := by
    obtain ⟨M_p, hM_p⟩ := (isCompact_range hpβ_cont).bddAbove
    have hM_nn : 0 ≤ max M_p 0 := le_max_right _ _
    refine Integrable.mono' (integrable_const (B * max M_p 0))
      (hβ_meas.mul (by
        have hfn : smoothProbDensityTotal P hd β = smoothProbDensity P hd β hβ :=
          funext fun _ ↦ dite_eq_left hβ
        rw [hfn]
        exact hpβ_cont.aestronglyMeasurable)) ?_
    filter_upwards [hβ_bound] with q hq
    have hp_nn : 0 ≤ smoothProbDensity P hd β hβ q :=
      mul_nonneg (inv_nonneg.mpr (smoothArea_pos P hd β hβ).le)
        (smoothJacobian_pos P (by omega) hβ q).le
    rw [Real.norm_eq_abs, smoothProbDensityTotal, dite_eq_left hβ, abs_mul, abs_of_nonneg hp_nn]
    exact mul_le_mul hq ((hM_p ⟨q, rfl⟩).trans (le_max_left _ _)) hp_nn hB_nn
  have hint_diff1 : Integrable
      (fun q ↦ |smoothProbDensityTotal P hd β q - p_P q|) (sphereRoundVolume d) := by
    have hfn : smoothProbDensityTotal P hd β = smoothProbDensity P hd β hβ :=
      funext fun _ ↦ dite_eq_left hβ
    rw [hfn]
    exact (hint_pβ.sub hint_pP).norm
  have hint_diff2 : Integrable (fun q ↦ |g β q - g_lim q| * p_P q) (sphereRoundVolume d) := by
    refine Integrable.mono' (integrable_const ((2 * B) * C_P))
      (((hβ_meas.sub hglim_meas).norm).mul hpP_meas) ?_
    filter_upwards [hβ_bound, hglim_bound] with q hq1 hq2
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hpP_nn q)]
    exact mul_le_mul ((abs_sub _ _).trans (by linarith)) (hpP_le q) (hpP_nn q) (by linarith)
  rw [← integral_sub hint_gβ hint_glim]
  calc |∫ q, (g β q * smoothProbDensityTotal P hd β q - g_lim q * p_P q) ∂sphereRoundVolume d|
      ≤ ∫ q, |g β q * smoothProbDensityTotal P hd β q - g_lim q * p_P q| ∂sphereRoundVolume d :=
        abs_integral_le_integral_abs
    _ ≤ ∫ q, (B * |smoothProbDensityTotal P hd β q - p_P q| +
          |g β q - g_lim q| * p_P q) ∂sphereRoundVolume d := by
        refine integral_mono_ae (hint_gβ.sub hint_glim).norm
          ((hint_diff1.const_mul B).add hint_diff2) ?_
        filter_upwards [hβ_bound] with q hq
        have hsplit : g β q * smoothProbDensityTotal P hd β q - g_lim q * p_P q =
            g β q * (smoothProbDensityTotal P hd β q - p_P q) +
              (g β q - g_lim q) * p_P q := by ring
        rw [hsplit]
        calc |g β q * (smoothProbDensityTotal P hd β q - p_P q) + (g β q - g_lim q) * p_P q|
            ≤ |g β q * (smoothProbDensityTotal P hd β q - p_P q)| +
                |(g β q - g_lim q) * p_P q| := abs_add_le _ _
          _ = |g β q| * |smoothProbDensityTotal P hd β q - p_P q| +
                |g β q - g_lim q| * p_P q := by
              rw [abs_mul, abs_mul, abs_of_nonneg (hpP_nn q)]
          _ ≤ B * |smoothProbDensityTotal P hd β q - p_P q| +
                |g β q - g_lim q| * p_P q := by gcongr
    _ = B * (∫ q, |smoothProbDensityTotal P hd β q - p_P q| ∂sphereRoundVolume d) +
          ∫ q, |g β q - g_lim q| * p_P q ∂sphereRoundVolume d := by
        rw [integral_add (hint_diff1.const_mul B) hint_diff2, integral_const_mul]

/-- Facet-sum decomposition of lower Lebesgue integrals against `boundaryHausdorffMeasure P`. -/
private theorem lintegral_boundaryHausdorffMeasure_eq_sum_facets_poin {d : ℕ}
    (P : ConvexPolytope d) (hd : 2 ≤ d) {Φ : BoundaryPoint P → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ x, Φ x ∂boundaryHausdorffMeasure P =
      ∑ F ∈ P.facets,
        ∫⁻ v in facetInteriorDomain P F, Φ (facetChartMap P (by omega) F v) ∂volume := by
  have hd1 : 1 ≤ d := by omega
  have hmem_F : ∀ (F : P.Facet) {v : (facetAffineSpan P F).direction},
      v ∈ facetEmbed P F ⁻¹' F.carrier →
      (facetChartMap P hd1 F v).val = facetEmbed P F v ∧
        (facetChartMap P hd1 F v).val ∈ F.carrier := fun F {v} hv ↦ by
    have hfr : facetEmbed P F v ∈ frontier P.carrier := F.subset_frontier hv
    have hval : (facetChartMap P hd1 F v).val = facetEmbed P F v := by
      unfold facetChartMap
      rw [dite_eq_left hfr]
    exact ⟨hval, hval ▸ hv⟩
  have hdist_F : ∀ (F : P.Facet) {v₁ v₂ : (facetAffineSpan P F).direction},
      v₁ ∈ facetEmbed P F ⁻¹' F.carrier → v₂ ∈ facetEmbed P F ⁻¹' F.carrier →
      dist (facetChartMap P hd1 F v₁) (facetChartMap P hd1 F v₂) = ‖v₁ - v₂‖ := by
    intro F v₁ v₂ hv₁ hv₂
    obtain ⟨hval₁, hmem₁⟩ := hmem_F F hv₁
    obtain ⟨hval₂, hmem₂⟩ := hmem_F F hv₂
    rw [facet_segment_boundaryDist_eq_norm P hd F hmem₁ hmem₂, hval₁, hval₂]
    change ‖((v₁ : Euc d) + _) - ((v₂ : Euc d) + _)‖ = ‖v₁ - v₂‖
    rw [add_sub_add_right_eq_sub]
    rfl
  have hsum_lint : ∀ {α ι : Type} [MeasurableSpace α] (s : Finset ι)
      (μ : ι → Measure α) (f : α → ℝ≥0∞),
      ∫⁻ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
    intro α ι _ s μ f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, lintegral_add_measure, ih, Finset.sum_insert ha]
  have hsum_app : ∀ {α ι : Type} [MeasurableSpace α] (s : Finset ι)
      (μ : ι → Measure α) (S : Set α),
      (∑ i ∈ s, μ i) S = ∑ i ∈ s, μ i S := by
    intro α ι _ s μ S
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
  suffices hmeas_eq : boundaryHausdorffMeasure P =
      ∑ F ∈ P.facets,
        (volume.restrict (facetInteriorDomain P F)).map (facetChartMap P hd1 F) by
    have hm_chart : ∀ F : P.Facet,
        AEMeasurable (facetChartMap P hd1 F) (volume.restrict (facetInteriorDomain P F)) := by
      intro F
      have hcont_on : ContinuousOn (facetChartMap P hd1 F) (facetInteriorDomain P F) := by
        refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun v₁ hv₁ v₂ hv₂ ↦ ?_).continuousOn
        rw [NNReal.coe_one, one_mul, dist_eq_norm]
        exact (hdist_F F (interior_subset hv₁.1 : _ ∈ facetEmbed P F ⁻¹' F.carrier)
          (interior_subset hv₂.1 : _ ∈ facetEmbed P F ⁻¹' F.carrier)).le
      exact (hcont_on.aestronglyMeasurable
        (isOpen_facetInteriorDomain P F).measurableSet).aemeasurable
    rw [hmeas_eq, hsum_lint]
    exact Finset.sum_congr rfl fun F _ ↦ lintegral_map' hΦ.aemeasurable (hm_chart F)
  ext S hS
  rw [boundaryHausdorffMeasure_apply_eq_sum_facets P hd S, hsum_app]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  let A := facetAffineSpan P F
  have : Nonempty A := ⟨facetBasepoint P F⟩
  have hdim : Module.finrank ℝ A.direction = d - 1 := by
    rw [show A.direction = (affineSpan ℝ F.carrier).direction from rfl, direction_affineSpan]
    have := F.finrank_add_one
    omega
  have hconv_CF : Convex ℝ (facetEmbed P F ⁻¹' F.carrier) := by
    let φ_aff : A.direction →ᵃ[ℝ] Euc d :=
      A.direction.subtype.toAffineMap + AffineMap.const ℝ A.direction (facetBasepoint P F : Euc d)
    have hfn : facetEmbed P F = φ_aff := funext fun _ ↦ rfl
    rw [hfn]
    exact F.convex.affine_preimage φ_aff
  have hcont_emb : Continuous (facetEmbed P F) := continuous_subtype_val.add continuous_const
  have hrest_eq : (volume : Measure A.direction).restrict (facetInteriorDomain P F) =
      (volume : Measure A.direction).restrict (facetEmbed P F ⁻¹' F.carrier) := by
    have h1 : (volume : Measure A.direction).restrict (interior (facetEmbed P F ⁻¹' F.carrier)) =
        (volume : Measure A.direction).restrict (facetEmbed P F ⁻¹' F.carrier) :=
      (hconv_CF.restrict_eq_restrict_interior volume).symm
    have hridge_null : (volume : Measure A.direction)
        ((interior (facetEmbed P F ⁻¹' F.carrier)) ∩
          ⋃ G ∈ P.facets.erase F, facetEmbed P F ⁻¹' G.carrier) = 0 := by
      rw [inter_iUnion₂]
      refine nonpos_iff_eq_zero.mp ((measure_biUnion_finset_le (P.facets.erase F) _).trans ?_)
      suffices h0 : ∀ G ∈ P.facets.erase F,
          (volume : Measure A.direction)
            (interior (facetEmbed P F ⁻¹' F.carrier) ∩ facetEmbed P F ⁻¹' G.carrier) = 0 by
        exact (Finset.sum_eq_zero h0).le
      intro G hG
      have hne : F ≠ G := (Finset.mem_erase.mp hG).1.symm
      have hsub : interior (facetEmbed P F ⁻¹' F.carrier) ∩ facetEmbed P F ⁻¹' G.carrier ⊆
          facetEmbed P F ⁻¹' (F.carrier ∩ G.carrier) :=
        fun v ⟨hvF, hvG⟩ ↦ ⟨(interior_subset hvF : _ ∈ facetEmbed P F ⁻¹' F.carrier), hvG⟩
      have hvadd := AffineSubspace.volume_preimage_coe_vadd A (facetBasepoint P F)
        (F.carrier ∩ G.carrier)
      have hinter_A : (F.carrier ∩ G.carrier) ∩ (A : Set (Euc d)) = F.carrier ∩ G.carrier :=
        inter_eq_left.mpr (inter_subset_left.trans (subset_affineSpan ℝ F.carrier))
      rw [hinter_A, hdim] at hvadd
      exact measure_mono_null hsub
        (hvadd.trans (facet_inter_euclideanHausdorffMeasure_eq_zero P hd hne))
    have hae_sdiff : (facetInteriorDomain P F : Set A.direction) =ᵐ[volume]
        interior (facetEmbed P F ⁻¹' F.carrier) := by
      unfold facetInteriorDomain
      exact ae_iff.mpr (by
        have hsub : {v : A.direction |
            ¬ (v ∈ interior (facetEmbed P F ⁻¹' F.carrier) \
              ⋃ G ∈ P.facets.erase F, facetEmbed P F ⁻¹' G.carrier ↔
              v ∈ interior (facetEmbed P F ⁻¹' F.carrier))} ⊆
            interior (facetEmbed P F ⁻¹' F.carrier) ∩
              ⋃ G ∈ P.facets.erase F, facetEmbed P F ⁻¹' G.carrier := by
          intro v hv
          by_cases hvI : v ∈ interior (facetEmbed P F ⁻¹' F.carrier)
          · refine ⟨hvI, ?_⟩
            by_contra hvR
            exact hv ⟨fun h ↦ h.1, fun _ ↦ ⟨hvI, hvR⟩⟩
          · exfalso
            exact hv ⟨fun h ↦ absurd h.1 hvI, fun h ↦ absurd h hvI⟩
        exact measure_mono_null hsub hridge_null)
    exact (Measure.restrict_congr_set hae_sdiff).trans h1
  have hcont_on : ContinuousOn (facetChartMap P hd1 F) (facetInteriorDomain P F) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun v₁ hv₁ v₂ hv₂ ↦ ?_).continuousOn
    rw [NNReal.coe_one, one_mul, dist_eq_norm]
    exact (hdist_F F (interior_subset hv₁.1 : _ ∈ facetEmbed P F ⁻¹' F.carrier)
      (interior_subset hv₂.1 : _ ∈ facetEmbed P F ⁻¹' F.carrier)).le
  have hm_chart : AEMeasurable (facetChartMap P hd1 F)
      ((volume : Measure A.direction).restrict (facetInteriorDomain P F)) :=
    (hcont_on.aestronglyMeasurable (isOpen_facetInteriorDomain P F).measurableSet).aemeasurable
  rw [Measure.map_apply₀ hm_chart hS.nullMeasurableSet, hrest_eq,
    Measure.restrict_apply' (F.isClosed.preimage hcont_emb).measurableSet,
    boundaryHausdorffMeasure_facet_subset_eq_euc P hd F inter_subset_right]
  have hvadd := AffineSubspace.volume_preimage_coe_vadd A (facetBasepoint P F)
    (BoundaryPoint.val '' (S ∩ facetSet P F))
  have hinter_A : (BoundaryPoint.val '' (S ∩ facetSet P F)) ∩ (A : Set (Euc d)) =
      BoundaryPoint.val '' (S ∩ facetSet P F) := by
    refine inter_eq_left.mpr ?_
    rintro _ ⟨x, ⟨_, hxF⟩, rfl⟩
    exact subset_affineSpan ℝ F.carrier hxF
  rw [hinter_A, hdim] at hvadd
  rw [← hvadd]
  congr 1
  ext v
  simp only [mem_preimage, mem_image, mem_inter_iff, facetSet, mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨hxS, hxF⟩, hval⟩
    have hvF : v ∈ facetEmbed P F ⁻¹' F.carrier := by
      show (v +ᵥ facetBasepoint P F : Euc d) ∈ F.carrier
      rw [← hval]
      exact hxF
    obtain ⟨hchart_val, _⟩ := hmem_F F hvF
    have hchart_eq : facetChartMap P hd1 F v = x :=
      BoundaryPoint.ext (hchart_val.trans hval.symm)
    exact ⟨hchart_eq ▸ hxS, hvF⟩
  · rintro ⟨hvS, hvF⟩
    obtain ⟨hchart_val, hchart_F⟩ := hmem_F F hvF
    exact ⟨facetChartMap P hd1 F v, ⟨hvS, hchart_F⟩, hchart_val⟩

/-- Almost-everywhere convergence of `smoothBoundaryImmersion` and `smoothUnitNormal` to the
unique facet point and outward normal on `SmoothSphere d` as `β → ∞`. -/
private theorem ae_tendsto_smoothImmersion_and_unitNormal {d : ℕ} (P : ConvexPolytope d)
    (hd : 3 ≤ d) :
    ∀ᵐ q ∂sphereRoundVolume d, ∃ F ∈ P.facets,
      (polytopeRadialHomeomorph P (by omega) q).val ∈ F.carrier ∧
      (∀ G ∈ P.facets.erase F, (polytopeRadialHomeomorph P (by omega) q).val ∉ G.carrier) ∧
      Tendsto (fun β : ℝ ↦ if hβ : smoothBetaThreshold P < β then
          smoothBoundaryImmersion P hd β hβ (smoothBoundaryMap P hd β hβ q)
        else (polytopeRadialHomeomorph P (by omega) q).val)
        atTop (𝓝 (polytopeRadialHomeomorph P (by omega) q).val) ∧
      Tendsto (fun β : ℝ ↦ if hβ : smoothBetaThreshold P < β then
          smoothUnitNormal P hd β hβ (smoothBoundaryMap P hd β hβ q)
        else facetNormal P F)
        atTop (𝓝 (facetNormal P F)) := by
  classical
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  set R_all : Set (SmoothSphere d) :=
    ⋃ (F₁ ∈ P.facets) (F₂ ∈ P.facets.erase F₁),
      {u : SmoothSphere d |
        (polytopeRadialHomeomorph P hd2 u).val ∈ F₁.carrier ∧
          (polytopeRadialHomeomorph P hd2 u).val ∈ F₂.carrier}
  have hcompl_ae : ∀ᵐ q ∂sphereRoundVolume d, q ∉ R_all :=
    compl_mem_ae_iff.mpr (sphereRoundVolume_ridge_eq_zero P hd2)
  refine hcompl_ae.mono fun q hq_notR ↦ ?_
  obtain ⟨F, hF, hqF⟩ := Set.mem_iUnion₂.mp
    (P.frontier_eq_biUnion_facets ▸ (polytopeRadialHomeomorph P hd2 q).2)
  have huniq : ∀ G ∈ P.facets.erase F,
      (polytopeRadialHomeomorph P hd2 q).val ∉ G.carrier := fun G hG hqG ↦
    hq_notR (Set.mem_iUnion₂.mpr ⟨F, hF, Set.mem_iUnion₂.mpr ⟨G, hG, hqF, hqG⟩⟩)
  refine ⟨F, hF, hqF, huniq, ?_, ?_⟩
  · -- Convergence of `f_β(q) → z_P`:
    let r_tot : ℝ → ℝ := fun β ↦
      if hβ : smoothBetaThreshold P < β then smoothRadius P hd1 β hβ q
      else polytopeRadius P hd1 q
    have hr_tendsto : Tendsto r_tot atTop (𝓝 (polytopeRadius P hd1 q)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have h0 : Tendsto (fun β : ℝ ↦ smoothEps P β * boundaryCircumradius P) atTop (𝓝 0) := by
        simpa only [zero_mul] using (smoothEps_tendsto_zero P).mul_const (boundaryCircumradius P)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
      filter_upwards [eventually_gt_atTop (smoothBetaThreshold P)] with β hβ
      rw [Real.norm_eq_abs]
      simpa [r_tot, dite_eq_left hβ] using abs_smoothRadius_sub_polytopeRadius_le P hd2 hβ q
    have hf_lim : Tendsto (fun β : ℝ ↦ boundaryCenter P + r_tot β • eucSuccEquiv d hd1 q.1)
        atTop (𝓝 ((polytopeRadialHomeomorph P hd2 q).val)) := by
      rw [val_polytopeRadialHomeomorph_apply]
      exact tendsto_const_nhds.add (hr_tendsto.smul_const _)
    refine hf_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (smoothBetaThreshold P)] with β hβ
    simp [r_tot, dite_eq_left hβ, smoothBoundaryImmersion, smoothRadialMap, smoothBoundaryMap]
  · -- Convergence of `smoothUnitNormal` to `facetNormal P F`:
    set z_P := (polytopeRadialHomeomorph P hd2 q).val
    set y_P := z_P - boundaryCenter P
    have hy_P_eq : y_P = polytopeRadius P hd1 q • eucSuccEquiv d hd1 q.1 := by
      dsimp only [y_P, z_P]
      rw [val_polytopeRadialHomeomorph_apply, add_sub_cancel_left]
    let r_tot : ℝ → ℝ := fun β ↦
      if hβ : smoothBetaThreshold P < β then smoothRadius P hd1 β hβ q
      else polytopeRadius P hd1 q
    have hr_tendsto : Tendsto r_tot atTop (𝓝 (polytopeRadius P hd1 q)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have h0 : Tendsto (fun β : ℝ ↦ smoothEps P β * boundaryCircumradius P) atTop (𝓝 0) := by
        simpa only [zero_mul] using (smoothEps_tendsto_zero P).mul_const (boundaryCircumradius P)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
      filter_upwards [eventually_gt_atTop (smoothBetaThreshold P)] with β hβ
      rw [Real.norm_eq_abs]
      simpa [r_tot, dite_eq_left hβ] using abs_smoothRadius_sub_polytopeRadius_le P hd2 hβ q
    let y_tot : ℝ → Euc d := fun β ↦ r_tot β • eucSuccEquiv d hd1 q.1
    have hy_tendsto : Tendsto y_tot atTop (𝓝 y_P) := by
      rw [hy_P_eq]
      exact hr_tendsto.smul_const _
    have hwG_tendsto : ∀ G ∈ P.facets.erase F,
        Tendsto (fun β : ℝ ↦ softmaxWeight P β (y_tot β) G) atTop (𝓝 0) := by
      intro G hG_erase
      have hzP_mem : z_P ∈ P.carrier :=
        P.isClosed.frontier_subset (polytopeRadialHomeomorph P hd2 q).2
      have hle_G := inner_facetNormal_le_on_carrier P G hzP_mem
      have hlt_G : ⟪facetNormal P G, y_P⟫ < facetSupport P G :=
        lt_of_le_of_ne hle_G fun heq ↦
          huniq G hG_erase ((mem_facet_iff_inner_eq P G hzP_mem).mpr heq)
      have heq_F : ⟪facetNormal P F, y_P⟫ = facetSupport P F :=
        inner_facetNormal_eq_on_facet P F hqF
      set gap := facetSupport P G - ⟪facetNormal P G, y_P⟫
      have hgap_pos : 0 < gap := sub_pos.mpr hlt_G
      have hdiff_tendsto : Tendsto (fun β : ℝ ↦
          (⟪facetNormal P G, y_tot β⟫ - facetSupport P G) -
            (⟪facetNormal P F, y_tot β⟫ - facetSupport P F)) atTop (𝓝 (-gap)) := by
        have hcG : Tendsto (fun β : ℝ ↦ ⟪facetNormal P G, y_tot β⟫ - facetSupport P G) atTop
            (𝓝 (⟪facetNormal P G, y_P⟫ - facetSupport P G)) :=
          ((continuous_const.inner continuous_id).tendsto y_P |>.comp hy_tendsto).sub_const _
        have hcF : Tendsto (fun β : ℝ ↦ ⟪facetNormal P F, y_tot β⟫ - facetSupport P F) atTop
            (𝓝 (⟪facetNormal P F, y_P⟫ - facetSupport P F)) :=
          ((continuous_const.inner continuous_id).tendsto y_P |>.comp hy_tendsto).sub_const _
        simpa [heq_F, gap] using hcG.sub hcF
      have hev_neg : ∀ᶠ β : ℝ in atTop,
          (⟪facetNormal P G, y_tot β⟫ - facetSupport P G) -
            (⟪facetNormal P F, y_tot β⟫ - facetSupport P F) < -(gap / 2) :=
        hdiff_tendsto.eventually (gt_mem_nhds (by linarith))
      have hexp_zero : Tendsto (fun β : ℝ ↦ Real.exp (-(gap / 2) * β)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          (Tendsto.const_mul_atTop_of_neg (by linarith : -(gap / 2) < 0) tendsto_id)
      refine squeeze_zero' ?_ ?_ hexp_zero
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β _
        exact (softmaxWeight_pos P hd1 β (y_tot β) G).le
      · filter_upwards [eventually_gt_atTop (0 : ℝ), hev_neg] with β hβ0 hlt_half
        unfold softmaxWeight
        have hexpF_pos : 0 < Real.exp (β * (⟪facetNormal P F, y_tot β⟫ - facetSupport P F)) :=
          Real.exp_pos _
        have hsum_ge : Real.exp (β * (⟪facetNormal P F, y_tot β⟫ - facetSupport P F)) ≤
            ∑ H ∈ P.facets, Real.exp (β * (⟪facetNormal P H, y_tot β⟫ - facetSupport P H)) :=
          Finset.single_le_sum
            (f := fun H ↦ Real.exp (β * (⟪facetNormal P H, y_tot β⟫ - facetSupport P H)))
            (fun H _ ↦ (Real.exp_pos _).le) hF
        calc Real.exp (β * (⟪facetNormal P G, y_tot β⟫ - facetSupport P G)) /
                ∑ H ∈ P.facets, Real.exp (β * (⟪facetNormal P H, y_tot β⟫ - facetSupport P H))
            ≤ Real.exp (β * (⟪facetNormal P G, y_tot β⟫ - facetSupport P G)) /
                Real.exp (β * (⟪facetNormal P F, y_tot β⟫ - facetSupport P F)) :=
              div_le_div_of_nonneg_left (Real.exp_pos _).le hexpF_pos hsum_ge
          _ = Real.exp (β * ((⟪facetNormal P G, y_tot β⟫ - facetSupport P G) -
                (⟪facetNormal P F, y_tot β⟫ - facetSupport P F))) := by
              rw [← Real.exp_sub]; congr 1; ring
          _ ≤ Real.exp (-(gap / 2) * β) := Real.exp_le_exp.mpr (by nlinarith)
    have hsum_zero_facets : ∀ {E' : Type} [AddCommMonoid E'] [TopologicalSpace E']
        [ContinuousAdd E'] (s : Finset P.Facet) (g : P.Facet → ℝ → E'),
        (∀ G ∈ s, Tendsto (g G) atTop (𝓝 0)) →
        Tendsto (fun β : ℝ ↦ ∑ G ∈ s, g G β) atTop (𝓝 0) := by
      intro E' _ _ _ s g hg
      induction s using Finset.induction_on with
      | empty => simpa using tendsto_const_nhds
      | @insert a s ha ih =>
        simpa [Finset.sum_insert ha] using
          (hg a (Finset.mem_insert_self a s)).add
            (ih fun G hG ↦ hg G (Finset.mem_insert_of_mem hG))
    have hwF_tendsto : Tendsto (fun β : ℝ ↦ softmaxWeight P β (y_tot β) F) atTop (𝓝 1) := by
      have hsum_erase := hsum_zero_facets (P.facets.erase F)
        (fun G β ↦ softmaxWeight P β (y_tot β) G) hwG_tendsto
      have h1_sub : Tendsto
          (fun β : ℝ ↦ 1 - ∑ G ∈ P.facets.erase F, softmaxWeight P β (y_tot β) G) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub hsum_erase
      refine h1_sub.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with β _
      have htot := sum_softmaxWeight_eq_one P hd1 β (y_tot β)
      rw [← Finset.add_sum_erase _ _ hF] at htot
      linarith
    have hgrad_tendsto : Tendsto (fun β : ℝ ↦ lseGrad P β (y_tot β)) atTop
        (𝓝 (facetNormal P F)) := by
      have hsum_w : Tendsto
          (fun β : ℝ ↦ ∑ G ∈ P.facets, softmaxWeight P β (y_tot β) G • facetNormal P G)
          atTop (𝓝 (facetNormal P F)) := by
        have heq_fn : (fun β : ℝ ↦ ∑ G ∈ P.facets, softmaxWeight P β (y_tot β) G • facetNormal P G)
            = fun β : ℝ ↦ softmaxWeight P β (y_tot β) F • facetNormal P F +
              ∑ G ∈ P.facets.erase F, softmaxWeight P β (y_tot β) G • facetNormal P G :=
          funext fun _ ↦ (Finset.add_sum_erase _ _ hF).symm
        rw [heq_fn]
        have h1 : Tendsto (fun β : ℝ ↦ softmaxWeight P β (y_tot β) F • facetNormal P F)
            atTop (𝓝 ((1 : ℝ) • facetNormal P F)) := hwF_tendsto.smul_const _
        have h2 := hsum_zero_facets (P.facets.erase F)
          (fun G β ↦ softmaxWeight P β (y_tot β) G • facetNormal P G)
          fun G hG ↦ by simpa using (hwG_tendsto G hG).smul_const (facetNormal P G)
        simpa using h1.add h2
      have hreg_zero : Tendsto (fun β : ℝ ↦ (β ^ 2)⁻¹ • y_tot β) atTop (𝓝 0) := by
        have hinv2 : Tendsto (fun β : ℝ ↦ (β ^ 2)⁻¹) atTop (𝓝 (0 : ℝ)) := by
          have : Tendsto (fun β : ℝ ↦ β⁻¹ * β⁻¹) atTop (𝓝 (0 * 0)) :=
            (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
          exact (by simpa using this : Tendsto (fun β : ℝ ↦ β⁻¹ * β⁻¹) atTop (𝓝 0)).congr
            fun β ↦ by rw [sq, mul_inv]
        simpa using hinv2.smul hy_tendsto
      simpa [lseGrad] using hsum_w.add hreg_zero
    have hn_tendsto : Tendsto (fun β : ℝ ↦ ‖lseGrad P β (y_tot β)‖⁻¹ • lseGrad P β (y_tot β))
        atTop (𝓝 (facetNormal P F)) := by
      have hn1 : Tendsto (fun β : ℝ ↦ ‖lseGrad P β (y_tot β)‖) atTop (𝓝 1) := by
        simpa [norm_facetNormal] using hgrad_tendsto.norm
      simpa using (hn1.inv₀ one_ne_zero).smul hgrad_tendsto
    refine hn_tendsto.congr' ?_
    filter_upwards [eventually_gt_atTop (smoothBetaThreshold P)] with β hβ
    simp only [dite_eq_left hβ, smoothUnitNormal, smoothBoundaryImmersion, smoothRadialMap,
      smoothBoundaryMap, TauCeti.WithMetric.ofWithMetric_toWithMetric, add_sub_cancel_left,
      y_tot, r_tot]

/-- **Sharp `π^2 / D_{∂P}^2` Poincaré Inequality on `∂P` for Smooth Ambient Restrictions**:
for every `W : Euc d → ℝ` (`ContDiff ℝ ∞ W`), setting `u_W := fun x : BoundaryPoint P ↦ W x.val`,
`(π^2 / (boundaryDiam P)^2) * ∫ (u_W - ū_W)^2 dμ_P ≤ (boundaryArea P).toReal⁻¹ * ∑ F ∈ P.facets,
∫_{Ω_F} ‖fderiv (u_W ∘ ψ_F)‖^2`. -/
private theorem boundary_poincare_pi_sq_of_ambient_contDiff {d : ℕ} (P : ConvexPolytope d)
    (hd : 3 ≤ d) {W : Euc d → ℝ} (hW : ContDiff ℝ ∞ W) :
    let u_W : BoundaryPoint P → ℝ := fun x ↦ W x.val
    let μ_P := boundaryMeasure P
    Real.pi ^ 2 / (boundaryDiam P) ^ 2 * ∫ x, (u_W x - ∫ y, u_W y ∂μ_P) ^ 2 ∂μ_P ≤
      (boundaryArea P).toReal⁻¹ *
        ∑ F ∈ P.facets,
          ∫ v in facetInteriorDomain P F,
            ‖fderiv ℝ (u_W ∘ facetChartMap P (by omega) F) v‖ ^ 2 ∂volume := by
  intro u_W μ_P
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  -- Compact ambient ball `K_ball` containing both `∂P` and `M_β` (`β > smoothBetaThreshold P`):
  set K_ball := closedBall (boundaryCenter P) (2 * boundaryCircumradius P)
  have hR_pos : 0 < boundaryCircumradius P := boundaryCircumradius_pos P
  have hK_comp : IsCompact K_ball := isCompact_closedBall _ _
  have hP_in_K : ∀ x : BoundaryPoint P, x.val ∈ K_ball := fun x ↦ by
    have h1 := carrier_subset_closedBall_circumradius P (P.isClosed.frontier_subset x.2)
    exact closedBall_subset_closedBall (by linarith) h1
  have hβ_in_K : ∀ {β : ℝ} (hβ : smoothBetaThreshold P < β) (q : SmoothSphere d),
      smoothBoundaryImmersion P hd β hβ (smoothBoundaryMap P hd β hβ q) ∈ K_ball := by
    intro β hβ q
    rw [mem_closedBall, dist_eq_norm]
    have hr_pos := smoothRadius_pos P hd1 hβ q
    have hr_le : smoothRadius P hd1 β hβ q ≤ boundaryCircumradius P :=
      (smoothRadius_mem_Icc_polytopeRadius P hd2 hβ q).2.trans
        (polytopeRadius_le_boundaryCircumradius P hd1 q)
    change ‖boundaryCenter P + smoothRadius P hd1 β hβ q • eucSuccEquiv d hd1 q.1 -
      boundaryCenter P‖ ≤ _
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos,
      smoothSphere_norm_eucSuccEquiv, mul_one]
    linarith
  obtain ⟨M_W0, hM_W0⟩ := (hK_comp.image hW.continuous.norm).bddAbove
  have hgrad_cont : Continuous (fun z : Euc d ↦ ∇ W z) :=
    (InnerProductSpace.toDual ℝ (Euc d)).symm.continuous.comp
      (hW.continuous_fderiv (by simp))
  obtain ⟨M_G0, hM_G0⟩ := (hK_comp.image hgrad_cont.norm).bddAbove
  set M_W := max M_W0 1
  set M_G := max M_G0 1
  have hM_W_pos : 0 < M_W := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hM_G_pos : 0 < M_G := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hW_abs_le : ∀ z ∈ K_ball, |W z| ≤ M_W := fun z hz ↦ by
    rw [← Real.norm_eq_abs]
    exact (hM_W0 ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  have hG_norm_le : ∀ z ∈ K_ball, ‖∇ W z‖ ≤ M_G := fun z hz ↦
    (hM_G0 ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  -- 1. Diameter convergence `Real.pi ^ 2 / D_β ^ 2 → Real.pi ^ 2 / (boundaryDiam P) ^ 2`:
  have hD_pos : 0 < boundaryDiam P := boundaryDiam_pos_of_three_le P hd
  let D_tot : ℝ → ℝ := fun β ↦
    if hβ : smoothBetaThreshold P < β then
      Metric.diam (Set.univ : Set (SmoothBoundary P hd β hβ))
    else boundaryDiam P
  have hD_tendsto : Tendsto D_tot atTop (𝓝 (boundaryDiam P)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have h0 : Tendsto (fun β : ℝ ↦ smoothDistErrorConst P * smoothEps P β) atTop (𝓝 0) := by
      simpa only [mul_zero] using (smoothEps_tendsto_zero P).const_mul (smoothDistErrorConst P)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
    filter_upwards [eventually_gt_atTop (smoothBetaThreshold P)] with β hβ
    rw [Real.norm_eq_abs]
    simpa [D_tot, dite_eq_left hβ] using abs_smoothDiam_sub_boundaryDiam_le P hd hβ
  have hcoef_tendsto : Tendsto (fun β : ℝ ↦ Real.pi ^ 2 / D_tot β ^ 2) atTop
      (𝓝 (Real.pi ^ 2 / (boundaryDiam P) ^ 2)) :=
    tendsto_const_nhds.div (hD_tendsto.pow 2) (pow_ne_zero 2 hD_pos.ne')
  -- 2. Mean and second-moment convergence on `SmoothSphere d`:
  let f_tot : ℝ → SmoothSphere d → Euc d := fun β q ↦
    if hβ : smoothBetaThreshold P < β then
      smoothBoundaryImmersion P hd β hβ (smoothBoundaryMap P hd β hβ q)
    else (polytopeRadialHomeomorph P hd2 q).val
  have hf_tot_cont : ∀ {β : ℝ} (hβ : smoothBetaThreshold P < β), Continuous (f_tot β) := by
    intro β hβ
    have hfn : f_tot β = smoothRadialMap P hd1 β hβ :=
      funext fun q ↦ by simp [f_tot, dite_eq_left hβ, smoothBoundaryImmersion, smoothBoundaryMap]
    rw [hfn]
    exact (contMDiff_smoothRadialMap P hd1 hβ).continuous
  have hf_P_cont : Continuous (fun q : SmoothSphere d ↦ (polytopeRadialHomeomorph P hd2 q).val) :=
    (BoundaryPoint.lipschitzWith_one_val P).continuous.comp
      (polytopeRadialHomeomorph P hd2).continuous
  have hae_imm_norm := ae_tendsto_smoothImmersion_and_unitNormal P hd
  have hmean_tendsto : Tendsto
      (fun β : ℝ ↦ ∫ q, W (f_tot β q) * smoothProbDensityTotal P hd β q ∂sphereRoundVolume d)
      atTop (𝓝 (∫ q, W ((polytopeRadialHomeomorph P hd2 q).val) *
        polytopeProbDensity P hd2 q ∂sphereRoundVolume d)) := by
    refine tendsto_integral_mul_smoothProbDensity P hd hM_W_pos.le ?_
      (hW.continuous.comp hf_P_cont).aestronglyMeasurable ?_
      (Eventually.of_forall fun q ↦ hW_abs_le _ (hP_in_K _)) ?_
    · filter_upwards [eventually_gt_atTop (smoothBetaThreshold P)] with β hβ
      exact (hW.continuous.comp (hf_tot_cont hβ)).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (smoothBetaThreshold P)] with β hβ
      exact Eventually.of_forall fun q ↦ by
        dsimp only [f_tot]; rw [dite_eq_left hβ]; exact hW_abs_le _ (hβ_in_K hβ q)
    · filter_upwards [hae_imm_norm] with q ⟨_, _, _, _, hf_lim, _⟩
      exact (hW.continuous.tendsto _).comp hf_lim
  have hsq_tendsto : Tendsto
      (fun β : ℝ ↦ ∫ q, (W (f_tot β q)) ^ 2 * smoothProbDensityTotal P hd β q ∂sphereRoundVolume d)
      atTop (𝓝 (∫ q, (W ((polytopeRadialHomeomorph P hd2 q).val)) ^ 2 *
        polytopeProbDensity P hd2 q ∂sphereRoundVolume d)) := by
    refine tendsto_integral_mul_smoothProbDensity P hd (sq_nonneg M_W) ?_
      ((hW.continuous.comp hf_P_cont).pow 2).aestronglyMeasurable ?_
      (Eventually.of_forall fun q ↦ by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hW_abs_le _ (hP_in_K _)) 2) ?_
    · filter_upwards [eventually_gt_atTop (smoothBetaThreshold P)] with β hβ
      exact ((hW.continuous.comp (hf_tot_cont hβ)).pow 2).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (smoothBetaThreshold P)] with β hβ
      exact Eventually.of_forall fun q ↦ by
        dsimp only [f_tot]; rw [dite_eq_left hβ, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hW_abs_le _ (hβ_in_K hβ q)) 2
    · filter_upwards [hae_imm_norm] with q ⟨_, _, _, _, hf_lim, _⟩
      exact ((hW.continuous.tendsto _).comp hf_lim).pow 2
  -- 3. Dirichlet energy convergence on `SmoothSphere d`:
  classical
  let S_F_bp : P.Facet → Set (BoundaryPoint P) := fun F ↦
    facetSet P F \ ⋃ G ∈ P.facets.erase F, facetSet P G
  have hSF_meas : ∀ F : P.Facet, MeasurableSet (S_F_bp F) := fun F ↦
    (isClosed_facetSet P F).measurableSet.diff
      (Finset.measurableSet_biUnion _ fun G _ ↦ (isClosed_facetSet P G).measurableSet)
  let Φ_tan : BoundaryPoint P → ℝ := fun x ↦
    ∑ F ∈ P.facets, (S_F_bp F).indicator
      (fun y ↦ ‖∇ W y.val‖ ^ 2 - ⟪facetNormal P F, ∇ W y.val⟫ ^ 2) x
  have hΦ_meas : Measurable Φ_tan := by
    refine Finset.measurable_sum _ fun F _ ↦ Measurable.indicator ?_ (hSF_meas F)
    have hval_m : Measurable (BoundaryPoint.val : BoundaryPoint P → Euc d) :=
      (BoundaryPoint.lipschitzWith_one_val P).continuous.measurable
    have hg_m : Measurable (fun y : BoundaryPoint P ↦ ∇ W y.val) :=
      hgrad_cont.measurable.comp hval_m
    exact (hg_m.norm.pow_const 2).sub
      (((continuous_const.inner continuous_id).measurable.comp hg_m).pow_const 2)
  have hΦ_bounds : ∀ x : BoundaryPoint P, 0 ≤ Φ_tan x ∧ Φ_tan x ≤ M_G ^ 2 := by
    intro x
    by_cases hex : ∃ F ∈ P.facets, x ∈ S_F_bp F
    · obtain ⟨F₀, hF₀, hxF₀⟩ := hex
      have hother : ∀ G ∈ P.facets.erase F₀, x ∉ S_F_bp G := fun G hG hxG ↦
        hxF₀.2 (Set.mem_iUnion₂.mpr ⟨G, hG, hxG.1⟩)
      have hval_eq : Φ_tan x = ‖∇ W x.val‖ ^ 2 - ⟪facetNormal P F₀, ∇ W x.val⟫ ^ 2 := by
        dsimp only [Φ_tan]
        rw [← Finset.add_sum_erase _ _ hF₀, indicator_of_mem hxF₀,
          Finset.sum_eq_zero fun G hG ↦ indicator_of_notMem (hother G hG) _, add_zero]
      rw [hval_eq]
      have hcs : |⟪facetNormal P F₀, ∇ W x.val⟫| ≤ ‖∇ W x.val‖ := by
        calc |⟪facetNormal P F₀, ∇ W x.val⟫|
            ≤ ‖facetNormal P F₀‖ * ‖∇ W x.val‖ := abs_real_inner_le_norm _ _
          _ = ‖∇ W x.val‖ := by rw [norm_facetNormal, one_mul]
      have hsq_le : ⟪facetNormal P F₀, ∇ W x.val⟫ ^ 2 ≤ ‖∇ W x.val‖ ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
      have hnorm_le : ‖∇ W x.val‖ ^ 2 ≤ M_G ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hG_norm_le _ (hP_in_K x)) 2
      exact ⟨sub_nonneg.mpr hsq_le, by linarith [sq_nonneg ⟪facetNormal P F₀, ∇ W x.val⟫]⟩
    · push Not at hex
      have h0 : Φ_tan x = 0 := Finset.sum_eq_zero fun F hF ↦ indicator_of_notMem (hex F hF) _
      rw [h0]
      exact ⟨le_rfl, sq_nonneg M_G⟩
  let g_dir : ℝ → SmoothSphere d → ℝ := fun β q ↦
    if hβ : smoothBetaThreshold P < β then
      let x_β := smoothBoundaryMap P hd β hβ q
      ‖∇ W (smoothBoundaryImmersion P hd β hβ x_β)‖ ^ 2 -
        ⟪smoothUnitNormal P hd β hβ x_β, ∇ W (smoothBoundaryImmersion P hd β hβ x_β)⟫ ^ 2
    else Φ_tan (polytopeRadialHomeomorph P hd2 q)
  let g_dir_lim : SmoothSphere d → ℝ := fun q ↦ Φ_tan (polytopeRadialHomeomorph P hd2 q)
  have hdir_tendsto : Tendsto
      (fun β : ℝ ↦ ∫ q, g_dir β q * smoothProbDensityTotal P hd β q ∂sphereRoundVolume d)
      atTop (𝓝 (∫ q, g_dir_lim q * polytopeProbDensity P hd2 q ∂sphereRoundVolume d)) := by
    refine tendsto_integral_mul_smoothProbDensity P hd (sq_nonneg M_G) ?_
      (hΦ_meas.comp (polytopeRadialHomeomorph P hd2).continuous.measurable).aestronglyMeasurable
      ?_ (Eventually.of_forall fun q ↦ by
        rw [abs_of_nonneg (hΦ_bounds _).1]
        exact (hΦ_bounds _).2) ?_
    · filter_upwards [eventually_gt_atTop (smoothBetaThreshold P)] with β hβ
      have hcont : Continuous (g_dir β) := by
        have hfn : g_dir β = fun q ↦
            ‖∇ W (f_tot β q)‖ ^ 2 -
              ⟪smoothUnitNormal P hd β hβ (smoothBoundaryMap P hd β hβ q),
                ∇ W (f_tot β q)⟫ ^ 2 := funext fun q ↦ by simp [g_dir, f_tot, dite_eq_left hβ]
        rw [hfn]
        have hc_gw : Continuous (fun q ↦ ∇ W (f_tot β q)) := hgrad_cont.comp (hf_tot_cont hβ)
        have hc_nu : Continuous (fun q ↦
            smoothUnitNormal P hd β hβ (smoothBoundaryMap P hd β hβ q)) :=
          (contMDiff_smoothUnitNormal P hd β hβ).continuous.comp
            TauCeti.WithMetric.continuous_toWithMetric
        exact (hc_gw.norm.pow 2).sub ((hc_nu.inner hc_gw).pow 2)
      exact hcont.aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (smoothBetaThreshold P)] with β hβ
      refine Eventually.of_forall fun q ↦ ?_
      dsimp only [g_dir]
      rw [dite_eq_left hβ]
      set x_β := smoothBoundaryMap P hd β hβ q
      set z_β := smoothBoundaryImmersion P hd β hβ x_β
      have hcs : |⟪smoothUnitNormal P hd β hβ x_β, ∇ W z_β⟫| ≤ ‖∇ W z_β‖ := by
        calc |⟪smoothUnitNormal P hd β hβ x_β, ∇ W z_β⟫|
            ≤ ‖smoothUnitNormal P hd β hβ x_β‖ * ‖∇ W z_β‖ := abs_real_inner_le_norm _ _
          _ = ‖∇ W z_β‖ := by rw [norm_smoothUnitNormal, one_mul]
      have hnn : 0 ≤ ‖∇ W z_β‖ ^ 2 - ⟪smoothUnitNormal P hd β hβ x_β, ∇ W z_β⟫ ^ 2 :=
        sub_nonneg.mpr (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcs 2)
      rw [abs_of_nonneg hnn]
      have hle : ‖∇ W z_β‖ ^ 2 ≤ M_G ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hG_norm_le _ (hβ_in_K hβ q)) 2
      linarith [sq_nonneg ⟪smoothUnitNormal P hd β hβ x_β, ∇ W z_β⟫]
    · filter_upwards [hae_imm_norm] with q ⟨F, hF, hqF, huniq, hf_lim, hnu_lim⟩
      have hx_SF : polytopeRadialHomeomorph P hd2 q ∈ S_F_bp F :=
        ⟨hqF, fun hmem ↦ by
          obtain ⟨G, hG, hqG⟩ := Set.mem_iUnion₂.mp hmem
          exact huniq G hG hqG⟩
      have hx_notG : ∀ G ∈ P.facets.erase F, polytopeRadialHomeomorph P hd2 q ∉ S_F_bp G :=
        fun G hG hxG ↦ huniq G hG hxG.1
      have hglim_eq : g_dir_lim q =
          ‖∇ W ((polytopeRadialHomeomorph P hd2 q).val)‖ ^ 2 -
            ⟪facetNormal P F, ∇ W ((polytopeRadialHomeomorph P hd2 q).val)⟫ ^ 2 := by
        dsimp only [g_dir_lim, Φ_tan]
        rw [← Finset.add_sum_erase _ _ hF, indicator_of_mem hx_SF,
          Finset.sum_eq_zero fun G hG ↦ indicator_of_notMem (hx_notG G hG) _, add_zero]
      rw [hglim_eq]
      have hgw_lim : Tendsto (fun β : ℝ ↦ ∇ W (f_tot β q)) atTop
          (𝓝 (∇ W ((polytopeRadialHomeomorph P hd2 q).val))) :=
        (hgrad_cont.tendsto _).comp hf_lim
      set nu_tot : ℝ → Euc d := fun β ↦
        if hβ : smoothBetaThreshold P < β then
          smoothUnitNormal P hd β hβ (smoothBoundaryMap P hd β hβ q)
        else facetNormal P F
      have hin_lim : Tendsto (fun β : ℝ ↦ ⟪nu_tot β, ∇ W (f_tot β q)⟫) atTop
          (𝓝 ⟪facetNormal P F, ∇ W ((polytopeRadialHomeomorph P hd2 q).val)⟫) := by
        have hpol : ∀ a b : Euc d, ⟪a, b⟫ = (‖a + b‖ ^ 2 - ‖a‖ ^ 2 - ‖b‖ ^ 2) / 2 := fun a b ↦ by
          have := norm_add_sq_real a b; linarith
        simp_rw [hpol]
        exact ((((hnu_lim.add hgw_lim).norm.pow 2).sub (hnu_lim.norm.pow 2)).sub
          (hgw_lim.norm.pow 2)).div_const 2
      have hcomb := ((hgw_lim.norm.pow 2).sub (hin_lim.pow 2))
      refine hcomb.congr' ?_
      filter_upwards [eventually_gt_atTop (smoothBetaThreshold P)] with β hβ
      simp [g_dir, f_tot, nu_tot, dite_eq_left hβ]
  -- 4. Identify the `SmoothSphere d` limits with the integrals on `SmoothBoundary` and `∂P`:
  have hint_map_withDensity : ∀ {α : Type} [MeasurableSpace α] {μ : Measure α}
      {p : SmoothSphere d → ℝ} (hp_nn : ∀ q, 0 ≤ p q) (hp_int : Integrable p (sphereRoundVolume d))
      {Ψ : SmoothSphere d → α} (hΨ : MeasurableEmbedding Ψ)
      (hμ : μ = Measure.map Ψ ((sphereRoundVolume d).withDensity fun q ↦ ENNReal.ofReal (p q)))
      {h : α → ℝ} (hh_meas : AEStronglyMeasurable h μ),
      ∫ x, h x ∂μ = ∫ q, h (Ψ q) * p q ∂sphereRoundVolume d := by
    intro α _ μ p hp_nn hp_int Ψ hΨ hμ h hh_meas
    rw [hμ] at hh_meas ⊢
    rw [hΨ.integral_map,
      integral_withDensity_eq_integral_toReal_smul₀ hp_int.1.aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hp_nn q), smul_eq_mul, mul_comm]
  have hpP_nn : ∀ q, 0 ≤ polytopeProbDensity P hd2 q := fun q ↦
    mul_nonneg (inv_nonneg.mpr (ENNReal.toReal_nonneg)) (polytopeJacobian_nonneg P hd2 q)
  have hpP_int : Integrable (polytopeProbDensity P hd2) (sphereRoundVolume d) := by
    refine Integrable.mono'
      (integrable_const ((boundaryArea P).toReal⁻¹ *
        (boundaryCircumradius P ^ d / boundaryInradius P)))
      ((measurable_polytopeJacobian P hd2).const_mul _).aestronglyMeasurable
      (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hpP_nn q)]
    exact mul_le_mul_of_nonneg_left (polytopeJacobian_le P hd2 q)
      (inv_nonneg.mpr ENNReal.toReal_nonneg)
  have huW_cont : Continuous u_W :=
    hW.continuous.comp (BoundaryPoint.lipschitzWith_one_val P).continuous
  have hmeanP_eq : ∫ y, u_W y ∂μ_P =
      ∫ q, W ((polytopeRadialHomeomorph P hd2 q).val) *
        polytopeProbDensity P hd2 q ∂sphereRoundVolume d :=
    hint_map_withDensity hpP_nn hpP_int (polytopeRadialHomeomorph P hd2).measurableEmbedding
      (boundaryMeasure_eq_map_withDensity_polytopeProbDensity P hd2)
      huW_cont.aestronglyMeasurable
  have hsqP_eq : ∫ x, (u_W x) ^ 2 ∂μ_P =
      ∫ q, (W ((polytopeRadialHomeomorph P hd2 q).val)) ^ 2 *
        polytopeProbDensity P hd2 q ∂sphereRoundVolume d :=
    hint_map_withDensity hpP_nn hpP_int (polytopeRadialHomeomorph P hd2).measurableEmbedding
      (boundaryMeasure_eq_map_withDensity_polytopeProbDensity P hd2)
      (huW_cont.pow 2).aestronglyMeasurable
  have hvarP_expand : ∫ x, (u_W x - ∫ y, u_W y ∂μ_P) ^ 2 ∂μ_P =
      (∫ x, (u_W x) ^ 2 ∂μ_P) - (∫ y, u_W y ∂μ_P) ^ 2 := by
    set m := ∫ y, u_W y ∂μ_P
    have hint1 : Integrable u_W μ_P :=
      huW_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun x ↦ (u_W x) ^ 2) μ_P :=
      (huW_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have : IsProbabilityMeasure (boundaryMeasure P) := isProbabilityMeasure_boundaryMeasure P hd2
    have hint1m : Integrable (fun x ↦ 2 * m * u_W x) μ_P := hint1.const_mul (2 * m)
    have hint_sub : Integrable (fun x ↦ (u_W x) ^ 2 - 2 * m * u_W x) μ_P := hint2.sub hint1m
    have hμ_prob : (μ_P univ).toReal = 1 := by
      dsimp only [μ_P]; rw [measure_univ, ENNReal.toReal_one]
    calc ∫ x, (u_W x - m) ^ 2 ∂μ_P
        = ∫ x, (((u_W x) ^ 2 - 2 * m * u_W x) + m ^ 2) ∂μ_P :=
          integral_congr_ae (Eventually.of_forall fun _ ↦ variance_expand_sub_sq)
      _ = (∫ x, (u_W x) ^ 2 ∂μ_P) - (∫ y, u_W y ∂μ_P) ^ 2 := by
          rw [integral_add hint_sub (integrable_const _),
            integral_sub hint2 hint1m, integral_const_mul, integral_const, smul_eq_mul,
            Measure.real_def, hμ_prob, one_mul]
          dsimp only [m]
          ring
  have hlhs_tendsto : Tendsto (fun β : ℝ ↦
      Real.pi ^ 2 / D_tot β ^ 2 *
        ((∫ q, (W (f_tot β q)) ^ 2 * smoothProbDensityTotal P hd β q ∂sphereRoundVolume d) -
          (∫ q, W (f_tot β q) * smoothProbDensityTotal P hd β q ∂sphereRoundVolume d) ^ 2))
      atTop (𝓝 (Real.pi ^ 2 / (boundaryDiam P) ^ 2 *
        ∫ x, (u_W x - ∫ y, u_W y ∂μ_P) ^ 2 ∂μ_P)) := by
    rw [hvarP_expand, hsqP_eq, hmeanP_eq]
    exact hcoef_tendsto.mul (hsq_tendsto.sub (hmean_tendsto.pow 2))
  -- 5. Match `∫ g_dir_lim * p_P` with the facet sum of `∫_{Ω_F} ‖fderiv (u_W ∘ ψ_F)‖^2`:
  have hrhsP_eq : ∫ q, g_dir_lim q * polytopeProbDensity P hd2 q ∂sphereRoundVolume d =
      (boundaryArea P).toReal⁻¹ *
        ∑ F ∈ P.facets,
          ∫ v in facetInteriorDomain P F,
            ‖fderiv ℝ (u_W ∘ facetChartMap P hd1 F) v‖ ^ 2 ∂volume := by
    have h1 : ∫ q, g_dir_lim q * polytopeProbDensity P hd2 q ∂sphereRoundVolume d =
        ∫ x, Φ_tan x ∂μ_P :=
      (hint_map_withDensity hpP_nn hpP_int (polytopeRadialHomeomorph P hd2).measurableEmbedding
        (boundaryMeasure_eq_map_withDensity_polytopeProbDensity P hd2)
        hΦ_meas.aestronglyMeasurable).symm
    rw [h1]
    have hint_Φ : Integrable Φ_tan μ_P :=
      Integrable.mono' (integrable_const (M_G ^ 2)) hΦ_meas.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hΦ_bounds x).1]; exact (hΦ_bounds x).2)
    have hlint_Φ : ∫ x, Φ_tan x ∂μ_P =
        (∫⁻ x, ENNReal.ofReal (Φ_tan x) ∂μ_P).toReal :=
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x ↦ (hΦ_bounds x).1)
        hint_Φ.aestronglyMeasurable
    rw [hlint_Φ, show μ_P = boundaryMeasure P from rfl, boundaryMeasure, lintegral_smul_measure,
      smul_eq_mul, lintegral_boundaryHausdorffMeasure_eq_sum_facets_poin P hd2
        (Φ := fun x ↦ ENNReal.ofReal (Φ_tan x)) (ENNReal.measurable_ofReal.comp hΦ_meas)]
    have hA_ne0 : boundaryArea P ≠ 0 := (boundaryArea_pos P hd2).ne'
    have hA_ne_top : boundaryArea P ≠ ⊤ := (boundaryArea_lt_top P hd2).ne
    have hinv_toReal : ((boundaryArea P)⁻¹).toReal = (boundaryArea P).toReal⁻¹ :=
      ENNReal.toReal_inv (boundaryArea P)
    have hfin_each : ∀ F ∈ P.facets,
        ∫⁻ v in facetInteriorDomain P F,
          ENNReal.ofReal (Φ_tan (facetChartMap P hd1 F v)) ∂volume ≠ ⊤ := by
      intro F _
      set A := facetAffineSpan P F
      have : Nonempty A := ⟨facetBasepoint P F⟩
      have hdim : Module.finrank ℝ A.direction = d - 1 := by
        rw [show A.direction = (affineSpan ℝ F.carrier).direction from rfl, direction_affineSpan]
        have := F.finrank_add_one; omega
      have hsub : facetInteriorDomain P F ⊆ facetEmbed P F ⁻¹' F.carrier :=
        fun v hv ↦ (interior_subset hv.1 : _ ∈ facetEmbed P F ⁻¹' F.carrier)
      have himg_F : BoundaryPoint.val '' facetSet P F = F.carrier := by
        ext y
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨⟨y, F.subset_frontier hy⟩, hy, rfl⟩⟩
      have hvol_lt : (volume : Measure A.direction) (facetInteriorDomain P F) < ⊤ := by
        refine (measure_mono hsub).trans_lt ?_
        have hvadd := AffineSubspace.volume_preimage_coe_vadd A (facetBasepoint P F) F.carrier
        have hinter : F.carrier ∩ (A : Set (Euc d)) = F.carrier :=
          inter_eq_left.mpr (subset_affineSpan ℝ F.carrier)
        rw [hinter, hdim] at hvadd
        rw [show facetEmbed P F ⁻¹' F.carrier =
            (fun v : A.direction ↦ (v +ᵥ facetBasepoint P F : Euc d)) ⁻¹' F.carrier from rfl,
          hvadd, ← himg_F, ← boundaryHausdorffMeasure_facet_subset_eq_euc P hd2 F subset_rfl]
        exact (measure_mono (subset_univ _)).trans_lt (boundaryArea_lt_top P hd2)
      refine ne_of_lt ((setLIntegral_mono' (isOpen_facetInteriorDomain P F).measurableSet
        fun v _ ↦ ENNReal.ofReal_le_ofReal (hΦ_bounds _).2).trans_lt ?_)
      simp only [lintegral_const, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hvol_lt
    rw [ENNReal.toReal_mul, hinv_toReal,
      ENNReal.toReal_sum fun F hF ↦ hfin_each F hF]
    congr 1
    refine Finset.sum_congr rfl fun F hF ↦ ?_
    have hpt_eq : ∀ v ∈ facetInteriorDomain P F,
        Φ_tan (facetChartMap P hd1 F v) =
          ‖fderiv ℝ (u_W ∘ facetChartMap P hd1 F) v‖ ^ 2 := by
      intro v hv
      have hmem_v : facetEmbed P F v ∈ F.carrier :=
        (interior_subset hv.1 : _ ∈ facetEmbed P F ⁻¹' F.carrier)
      have hfr : facetEmbed P F v ∈ frontier P.carrier := F.subset_frontier hmem_v
      have hval_v : (facetChartMap P hd1 F v).val = facetEmbed P F v := by
        unfold facetChartMap; rw [dite_eq_left hfr]
      have hx_SF : facetChartMap P hd1 F v ∈ S_F_bp F := by
        refine ⟨show (facetChartMap P hd1 F v).val ∈ F.carrier by rw [hval_v]; exact hmem_v,
          fun hmem ↦ ?_⟩
        obtain ⟨G, hG, hxG⟩ := Set.mem_iUnion₂.mp hmem
        change (facetChartMap P hd1 F v).val ∈ G.carrier at hxG
        rw [hval_v] at hxG
        exact hv.2 (Set.mem_iUnion₂.mpr ⟨G, hG, hxG⟩)
      have hx_notG : ∀ G ∈ P.facets.erase F, facetChartMap P hd1 F v ∉ S_F_bp G :=
        fun G hG hxG ↦ hv.2 (Set.mem_iUnion₂.mpr ⟨G, hG,
          show facetEmbed P F v ∈ G.carrier by rw [← hval_v]; exact hxG.1⟩)
      have hΦ_v : Φ_tan (facetChartMap P hd1 F v) =
          ‖∇ W (facetEmbed P F v)‖ ^ 2 - ⟪facetNormal P F, ∇ W (facetEmbed P F v)⟫ ^ 2 := by
        dsimp only [Φ_tan]
        rw [← Finset.add_sum_erase _ _ hF, indicator_of_mem hx_SF,
          Finset.sum_eq_zero fun G hG ↦ indicator_of_notMem (hx_notG G hG) _, add_zero, hval_v]
      have hev_fn : u_W ∘ facetChartMap P hd1 F =ᶠ[𝓝 v] W ∘ facetEmbed P F := by
        filter_upwards [(isOpen_facetInteriorDomain P F).mem_nhds hv] with w hw
        have hfr_w : facetEmbed P F w ∈ frontier P.carrier :=
          F.subset_frontier (interior_subset hw.1 : _ ∈ facetEmbed P F ⁻¹' F.carrier)
        dsimp only [Function.comp_apply, u_W, facetChartMap]
        rw [dite_eq_left hfr_w]
      rw [hΦ_v, ← norm_fderiv_comp_facetEmbed_sq P hd2 hW F v, hev_fn.fderiv_eq]
    have hcongr_lint : ∫⁻ v in facetInteriorDomain P F,
          ENNReal.ofReal (Φ_tan (facetChartMap P hd1 F v)) ∂volume =
        ∫⁻ v in facetInteriorDomain P F,
          ENNReal.ofReal (‖fderiv ℝ (u_W ∘ facetChartMap P hd1 F) v‖ ^ 2) ∂volume :=
      setLIntegral_congr_fun (isOpen_facetInteriorDomain P F).measurableSet
        fun v hv ↦ by rw [hpt_eq v hv]
    have hint_fd : IntegrableOn
        (fun v ↦ ‖fderiv ℝ (u_W ∘ facetChartMap P hd1 F) v‖ ^ 2)
        (facetInteriorDomain P F) volume := by
      set A := facetAffineSpan P F
      have : Nonempty A := ⟨facetBasepoint P F⟩
      have hgrad_cont : Continuous (fun v : A.direction ↦ ∇ W (facetEmbed P F v)) :=
        (hW.continuous_gradient (by simp)).comp
          (A.direction.subtypeL.continuous.add continuous_const)
      have hcont_fd : Continuous (fun v : A.direction ↦ ‖fderiv ℝ (W ∘ facetEmbed P F) v‖ ^ 2) := by
        simp_rw [norm_fderiv_comp_facetEmbed_sq P hd2 hW F]
        exact (hgrad_cont.norm.pow 2).sub ((continuous_const.inner hgrad_cont).pow 2)
      have hsub : facetInteriorDomain P F ⊆ facetEmbed P F ⁻¹' F.carrier :=
        fun v hv ↦ (interior_subset hv.1 : _ ∈ facetEmbed P F ⁻¹' F.carrier)
      have himg_F : BoundaryPoint.val '' facetSet P F = F.carrier := by
        ext y
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨⟨y, F.subset_frontier hy⟩, hy, rfl⟩⟩
      have hdim : Module.finrank ℝ A.direction = d - 1 := by
        rw [show A.direction = (affineSpan ℝ F.carrier).direction from rfl, direction_affineSpan]
        have := F.finrank_add_one; omega
      have hvol_lt : (volume : Measure A.direction) (facetInteriorDomain P F) < ⊤ := by
        refine (measure_mono hsub).trans_lt ?_
        have hvadd := AffineSubspace.volume_preimage_coe_vadd A (facetBasepoint P F) F.carrier
        have hinter : F.carrier ∩ (A : Set (Euc d)) = F.carrier :=
          inter_eq_left.mpr (subset_affineSpan ℝ F.carrier)
        rw [hinter, hdim] at hvadd
        rw [show facetEmbed P F ⁻¹' F.carrier =
            (fun v : A.direction ↦ (v +ᵥ facetBasepoint P F : Euc d)) ⁻¹' F.carrier from rfl,
          hvadd, ← himg_F, ← boundaryHausdorffMeasure_facet_subset_eq_euc P hd2 F subset_rfl]
        exact (measure_mono (subset_univ _)).trans_lt (boundaryArea_lt_top P hd2)
      have : Fact ((volume : Measure A.direction) (facetInteriorDomain P F) < ⊤) := ⟨hvol_lt⟩
      have hint_W : IntegrableOn (fun v ↦ ‖fderiv ℝ (W ∘ facetEmbed P F) v‖ ^ 2)
          (facetInteriorDomain P F) volume := by
        refine Integrable.mono' (integrable_const (M_G ^ 2)) hcont_fd.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem (isOpen_facetInteriorDomain P F).measurableSet] with v hv
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
          norm_fderiv_comp_facetEmbed_sq P hd2 hW F v]
        have hz_K : facetEmbed P F v ∈ K_ball := by
          have hz_P : facetEmbed P F v ∈ P.carrier :=
            P.isClosed.frontier_subset
              (F.subset_frontier (interior_subset hv.1 : _ ∈ facetEmbed P F ⁻¹' F.carrier))
          exact closedBall_subset_closedBall (by linarith)
            (carrier_subset_closedBall_circumradius P hz_P)
        have hle := pow_le_pow_left₀ (norm_nonneg _) (hG_norm_le _ hz_K) 2
        linarith [sq_nonneg ⟪facetNormal P F, ∇ W (facetEmbed P F v)⟫]
      refine hint_W.congr_fun (fun v hv ↦ ?_) (isOpen_facetInteriorDomain P F).measurableSet
      dsimp only
      rw [← hpt_eq v hv, norm_fderiv_comp_facetEmbed_sq P hd2 hW F v]
      have hmem_v : facetEmbed P F v ∈ F.carrier :=
        (interior_subset hv.1 : _ ∈ facetEmbed P F ⁻¹' F.carrier)
      have hfr : facetEmbed P F v ∈ frontier P.carrier := F.subset_frontier hmem_v
      have hval_v : (facetChartMap P hd1 F v).val = facetEmbed P F v := by
        unfold facetChartMap; rw [dite_eq_left hfr]
      have hx_SF : facetChartMap P hd1 F v ∈ S_F_bp F := by
        refine ⟨show (facetChartMap P hd1 F v).val ∈ F.carrier by rw [hval_v]; exact hmem_v,
          fun hmem ↦ ?_⟩
        obtain ⟨G, hG, hxG⟩ := Set.mem_iUnion₂.mp hmem
        change (facetChartMap P hd1 F v).val ∈ G.carrier at hxG
        rw [hval_v] at hxG
        exact hv.2 (Set.mem_iUnion₂.mpr ⟨G, hG, hxG⟩)
      have hx_notG : ∀ G ∈ P.facets.erase F, facetChartMap P hd1 F v ∉ S_F_bp G :=
        fun G hG hxG ↦ hv.2 (Set.mem_iUnion₂.mpr ⟨G, hG,
          show facetEmbed P F v ∈ G.carrier by rw [← hval_v]; exact hxG.1⟩)
      dsimp only [Φ_tan]
      rw [← Finset.add_sum_erase _ _ hF, indicator_of_mem hx_SF,
        Finset.sum_eq_zero fun G hG ↦ indicator_of_notMem (hx_notG G hG) _, add_zero, hval_v]
    rw [hcongr_lint, ← integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hint_fd.aestronglyMeasurable]
  -- 6. Apply `smoothBoundary_poincare_pi_sq` for `β > smoothBetaThreshold P` and pass `β → ∞`:
  refine le_of_tendsto_of_tendsto hlhs_tendsto (hrhsP_eq ▸ hdir_tendsto) ?_
  filter_upwards [eventually_gt_atTop (smoothBetaThreshold P)] with β hβ
  let u_β : C^∞⟮𝓡 (d - 1), SmoothBoundary P hd β hβ; ℝ⟯ :=
    ⟨W ∘ smoothBoundaryImmersion P hd β hβ,
      hW.contMDiff.comp (contMDiff_smoothBoundaryImmersion P hd β hβ)⟩
  have hpoin_β := smoothBoundary_poincare_pi_sq P hd β hβ u_β
  set μ_β := smoothBoundaryMeasure P hd β hβ
  have hpβ_nn : ∀ q, 0 ≤ smoothProbDensity P hd β hβ q := fun q ↦
    mul_nonneg (inv_nonneg.mpr (smoothArea_pos P hd β hβ).le)
      (smoothJacobian_pos P hd1 hβ q).le
  have hpβ_int : Integrable (smoothProbDensity P hd β hβ) (sphereRoundVolume d) :=
    (continuous_const.mul (continuous_smoothJacobian P hd1 hβ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hemb_β : MeasurableEmbedding (smoothBoundaryMap P hd β hβ) :=
    TauCeti.WithMetric.measurableEmbedding_toWithMetric (smoothMetric P hd1 β hβ)
  have hmeanβ_eq : ∫ y, u_β y ∂μ_β =
      ∫ q, W (f_tot β q) * smoothProbDensityTotal P hd β q ∂sphereRoundVolume d := by
    rw [hint_map_withDensity hpβ_nn hpβ_int hemb_β
      (smoothBoundaryMeasure_eq_map_withDensity_smoothProbDensity P hd hβ)
      (map_continuous u_β).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    simp [u_β, f_tot, smoothProbDensityTotal, dite_eq_left hβ]
  have hsqβ_eq : ∫ x, (u_β x) ^ 2 ∂μ_β =
      ∫ q, (W (f_tot β q)) ^ 2 * smoothProbDensityTotal P hd β q ∂sphereRoundVolume d := by
    rw [hint_map_withDensity (h := fun x ↦ (u_β x) ^ 2) hpβ_nn hpβ_int hemb_β
      (smoothBoundaryMeasure_eq_map_withDensity_smoothProbDensity P hd hβ)
      ((map_continuous u_β).pow 2).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    simp [u_β, f_tot, smoothProbDensityTotal, dite_eq_left hβ]
  have hvarβ_expand : ∫ x, (u_β x - ∫ y, u_β y ∂μ_β) ^ 2 ∂μ_β =
      (∫ x, (u_β x) ^ 2 ∂μ_β) - (∫ y, u_β y ∂μ_β) ^ 2 := by
    set m := ∫ y, u_β y ∂μ_β
    have hint1 : Integrable u_β μ_β :=
      (map_continuous u_β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun x ↦ (u_β x) ^ 2) μ_β :=
      ((map_continuous u_β).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint1m : Integrable (fun x ↦ 2 * m * u_β x) μ_β := hint1.const_mul (2 * m)
    have hint_sub : Integrable (fun x ↦ (u_β x) ^ 2 - 2 * m * u_β x) μ_β := hint2.sub hint1m
    have hμ_prob : (μ_β univ).toReal = 1 := by
      dsimp only [μ_β]; rw [measure_univ, ENNReal.toReal_one]
    calc ∫ x, (u_β x - m) ^ 2 ∂μ_β
        = ∫ x, (((u_β x) ^ 2 - 2 * m * u_β x) + m ^ 2) ∂μ_β :=
          integral_congr_ae (Eventually.of_forall fun _ ↦ variance_expand_sub_sq)
      _ = (∫ x, (u_β x) ^ 2 ∂μ_β) - (∫ y, u_β y ∂μ_β) ^ 2 := by
          rw [integral_add hint_sub (integrable_const _),
            integral_sub hint2 hint1m, integral_const_mul, integral_const, smul_eq_mul,
            Measure.real_def, hμ_prob, one_mul]
          dsimp only [m]
          ring
  have hrhsβ_eq : ∫ x, ‖TauCeti.Manifold.mgradient (𝓡 (d - 1)) u_β x‖ ^ 2 ∂μ_β =
      ∫ q, g_dir β q * smoothProbDensityTotal P hd β q ∂sphereRoundVolume d := by
    have hcont_mg : Continuous (fun x ↦ ‖TauCeti.Manifold.mgradient (𝓡 (d - 1)) u_β x‖ ^ 2) :=
      (TauCeti.Manifold.continuous_norm_mgradient (u_β.contMDiff.of_le (by simp))).pow 2
    rw [hint_map_withDensity hpβ_nn hpβ_int hemb_β
      (smoothBoundaryMeasure_eq_map_withDensity_smoothProbDensity P hd hβ)
      hcont_mg.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    dsimp only
    rw [norm_mgradient_comp_smoothBoundaryImmersion_sq P hd β hβ hW]
    simp [g_dir, smoothProbDensityTotal, dite_eq_left hβ]
  have hDβ_eq : D_tot β = Metric.diam (Set.univ : Set (SmoothBoundary P hd β hβ)) :=
    dite_eq_left hβ
  rw [hDβ_eq, ← hmeanβ_eq, ← hsqβ_eq, ← hvarβ_expand, ← hrhsβ_eq]
  exact hpoin_β

end PassageBetaToInfty

/-! ### 4. Stereographic Mollification on `SmoothSphere d` and Sharp Poincaré Theorem -/

section StereographicMollificationAndPoincare

/-- Local `C^∞` extension of the radial unit-sphere projection around any `z₀ ≠ boundaryCenter P`
to all of `Euc d` (used to prove smoothness without `Opens` chart unwrapping). -/
private theorem exists_local_contMDiff_radial_sphere {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {z₀ : Euc d} (hz₀ : z₀ ≠ boundaryCenter P) :
    ∃ (r₀ : ℝ) (_ : 0 < r₀) (q_loc : Euc d → SmoothSphere d),
      ContMDiff 𝓘(ℝ, Euc d) (𝓡 (d - 1)) ∞ q_loc ∧
      ∀ z ∈ ball z₀ r₀, ∃ hne : z ≠ boundaryCenter P,
        q_loc z = ⟨(eucSuccEquiv d (by omega)).symm
          (‖z - boundaryCenter P‖⁻¹ • (z - boundaryCenter P)),
          unit_sub_center_mem_smoothSphere P (by omega) hne⟩ := by
  have hd1 : 1 ≤ d := by omega
  set c := boundaryCenter P
  have hnorm_pos : 0 < ‖z₀ - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz₀)
  set r₁ := ‖z₀ - c‖ / 2
  have hr₁_pos : 0 < r₁ := half_pos hnorm_pos
  let η₀ : ContDiffBump z₀ := ⟨r₁ / 2, r₁, half_pos hr₁_pos, half_lt_self hr₁_pos⟩
  let ξ : Euc d → Euc d := fun z ↦ (1 - η₀ z) • (z₀ - c) + η₀ z • (z - c)
  have hξ_cd : ContDiff ℝ ∞ ξ :=
    ((contDiff_const.sub η₀.contDiff).smul contDiff_const).add
      (η₀.contDiff.smul (contDiff_id.sub contDiff_const))
  have hξ_norm_ge : ∀ z : Euc d, r₁ ≤ ‖ξ z‖ := by
    intro z
    have hrewrite : ξ z = (z₀ - c) + η₀ z • (z - z₀) := by
      dsimp only [ξ]
      module
    rw [hrewrite]
    by_cases hz_ball : z ∈ ball z₀ r₁
    · rw [mem_ball, dist_eq_norm] at hz_ball
      have hη_nn : 0 ≤ η₀ z := η₀.nonneg
      have hη_le1 : η₀ z ≤ 1 := η₀.le_one
      have hpert : ‖η₀ z • (z - z₀)‖ ≤ r₁ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hη_nn]
        nlinarith [norm_nonneg (z - z₀)]
      have htri : ‖z₀ - c‖ ≤ ‖(z₀ - c) + η₀ z • (z - z₀)‖ + ‖η₀ z • (z - z₀)‖ := by
        calc ‖z₀ - c‖ = ‖((z₀ - c) + η₀ z • (z - z₀)) - η₀ z • (z - z₀)‖ := by abel_nf
          _ ≤ ‖(z₀ - c) + η₀ z • (z - z₀)‖ + ‖η₀ z • (z - z₀)‖ := norm_sub_le _ _
      dsimp only [r₁] at hpert ⊢
      linarith
    · have hη0 : η₀ z = 0 := by
        apply η₀.zero_of_le_dist
        simpa [mem_ball] using hz_ball
      rw [hη0, zero_smul, add_zero]
      dsimp only [r₁]
      linarith
  have hξ_norm_cd : ContDiff ℝ ∞ (fun z ↦ ‖ξ z‖) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    have hsq_pos : 0 < ‖ξ z‖ ^ 2 := sq_pos_of_pos (hr₁_pos.trans_le (hξ_norm_ge z))
    exact ((Real.contDiffAt_sqrt hsq_pos.ne').comp z
      ((contDiff_norm_sq ℝ).comp hξ_cd).contDiffAt).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (Real.sqrt_sq (norm_nonneg (ξ y))).symm)
  let g_loc : Euc d → Euc ((d - 1) + 1) :=
    fun z ↦ (eucSuccEquiv d hd1).symm (‖ξ z‖⁻¹ • ξ z)
  have hg_cd : ContDiff ℝ ∞ g_loc :=
    (eucSuccEquiv d hd1).symm.toContinuousLinearEquiv.contDiff.comp
      ((ContDiff.inv hξ_norm_cd fun z ↦ (hr₁_pos.trans_le (hξ_norm_ge z)).ne').smul hξ_cd)
  have hg_sph : ∀ z : Euc d, g_loc z ∈ Metric.sphere (0 : Euc ((d - 1) + 1)) 1 := fun z ↦ by
    have hne : ‖ξ z‖ ≠ 0 := (hr₁_pos.trans_le (hξ_norm_ge z)).ne'
    rw [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hne]
  let q_loc : Euc d → SmoothSphere d := Set.codRestrict g_loc _ hg_sph
  have hq_cmd : ContMDiff 𝓘(ℝ, Euc d) (𝓡 (d - 1)) ∞ q_loc :=
    hg_cd.contMDiff.codRestrict_sphere _
  refine ⟨r₁ / 2, half_pos hr₁_pos, q_loc, hq_cmd, fun z hz ↦ ?_⟩
  have hz_ne_c : z ≠ c := by
    rintro rfl
    rw [mem_ball, dist_comm, dist_eq_norm] at hz
    dsimp only [r₁] at hz
    linarith
  refine ⟨hz_ne_c, ?_⟩
  have hη1 : η₀ z = 1 := η₀.one_of_mem_closedBall (ball_subset_closedBall hz)
  have hξ_eq : ξ z = z - c := by
    dsimp only [ξ]
    rw [hη1, sub_self, zero_smul, zero_add, one_smul]
  apply Subtype.ext
  change g_loc z = _
  dsimp only [g_loc]
  rw [hξ_eq]

/-- Smooth radial shell extension of `U : SmoothSphere d → E` (`C^∞`) to `Euc d` agreeing with
`U ∘ (polytopeRadialHomeomorph P _).symm` on all of `BoundaryPoint P`. -/
private theorem exists_ambient_shell_extension {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : ConvexPolytope d) (hd : 3 ≤ d)
    {U : SmoothSphere d → E} (hU : ContMDiff (𝓡 (d - 1)) 𝓘(ℝ, E) ∞ U) :
    ∃ W : Euc d → E, ContDiff ℝ ∞ W ∧
      ∀ x : BoundaryPoint P, W x.val = U ((polytopeRadialHomeomorph P (by omega)).symm x) := by
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  set c := boundaryCenter P
  have hr_in_pos : 0 < boundaryInradius P := boundaryInradius_pos P
  have hR_out_pos : 0 < boundaryCircumradius P := boundaryCircumradius_pos P
  have hr_le_R : boundaryInradius P ≤ boundaryCircumradius P := by
    have h1 := boundaryInradius_le_polytopeRadius P hd1 (defaultSmoothSphere d hd1)
    exact h1.trans (polytopeRadius_le_boundaryCircumradius P hd1 _)
  set r_lo := boundaryInradius P / 4
  set R_hi := 2 * boundaryCircumradius P
  have hr_lo_pos : 0 < r_lo := by dsimp [r_lo]; positivity
  have hR_hi_pos : 0 < R_hi := by dsimp [R_hi]; positivity
  let b_lo : ContDiffBump c := ⟨r_lo / 2, r_lo, half_pos hr_lo_pos, half_lt_self hr_lo_pos⟩
  let b_hi : ContDiffBump c := ⟨R_hi, 2 * R_hi, hR_hi_pos, by linarith⟩
  let χ_shell : Euc d → ℝ := fun z ↦ b_hi z - b_lo z
  have hχ_cd : ContDiff ℝ ∞ χ_shell := b_hi.contDiff.sub b_lo.contDiff
  let q_sph : Euc d → SmoothSphere d := fun z ↦
    if hz : z ≠ c then
      ⟨(eucSuccEquiv d hd1).symm (‖z - c‖⁻¹ • (z - c)),
        unit_sub_center_mem_smoothSphere P hd1 hz⟩
    else defaultSmoothSphere d hd1
  let W : Euc d → E := fun z ↦ χ_shell z • U (q_sph z)
  have hW_cd : ContDiff ℝ ∞ W := by
    rw [contDiff_iff_contDiffAt]
    intro z₀
    by_cases hz₀ : z₀ = c
    · -- On `ball c (r_lo / 2)`, `b_hi = 1` and `b_lo = 1`, so `W = 0`!
      have hev0 : W =ᶠ[𝓝 z₀] 0 := by
        rw [hz₀]
        filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos hr_lo_pos))] with z hz
        have h1 : b_lo z = 1 := b_lo.one_of_mem_closedBall (ball_subset_closedBall hz)
        have hz_R : z ∈ closedBall c R_hi := by
          refine ball_subset_closedBall (ball_subset_ball ?_ hz)
          dsimp only [r_lo, R_hi]
          linarith
        have h2 : b_hi z = 1 := b_hi.one_of_mem_closedBall hz_R
        simp [W, χ_shell, h1, h2]
      exact contDiffAt_const.congr_of_eventuallyEq hev0
    · obtain ⟨r₀, hr₀_pos, q_loc, hq_cmd, hq_eq⟩ :=
        exists_local_contMDiff_radial_sphere P hd hz₀
      have hU_loc : ContDiff ℝ ∞ (fun z ↦ χ_shell z • U (q_loc z)) :=
        hχ_cd.smul (contMDiff_iff_contDiff.mp (hU.comp hq_cmd))
      refine hU_loc.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr₀_pos)] with z hz
      obtain ⟨hz_ne, hq_z⟩ := hq_eq z hz
      dsimp only [W, q_sph]
      rw [dite_eq_left hz_ne, hq_z]
  refine ⟨W, hW_cd, fun x ↦ ?_⟩
  set q := (polytopeRadialHomeomorph P hd2).symm x
  have hx_eq : polytopeRadialHomeomorph P hd2 q = x :=
    (polytopeRadialHomeomorph P hd2).apply_symm_apply x
  have hval : x.val = c + polytopeRadius P hd1 q • eucSuccEquiv d hd1 q.1 := by
    rw [← hx_eq, val_polytopeRadialHomeomorph_apply]
  have hr_q_pos : 0 < polytopeRadius P hd1 q := polytopeRadius_pos P hd1 q
  have hr_q_ge : boundaryInradius P ≤ polytopeRadius P hd1 q :=
    boundaryInradius_le_polytopeRadius P hd1 q
  have hr_q_le : polytopeRadius P hd1 q ≤ boundaryCircumradius P :=
    polytopeRadius_le_boundaryCircumradius P hd1 q
  have hnorm_xc : ‖x.val - c‖ = polytopeRadius P hd1 q := by
    rw [hval, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr_q_pos,
      smoothSphere_norm_eucSuccEquiv, mul_one]
  have hx_ne_c : x.val ≠ c := by
    intro heq
    rw [heq, sub_self, norm_zero] at hnorm_xc
    linarith
  have hblo_0 : b_lo x.val = 0 := by
    apply b_lo.zero_of_le_dist
    rw [dist_eq_norm, hnorm_xc]
    change r_lo ≤ polytopeRadius P hd1 q
    dsimp only [r_lo]
    linarith
  have hbhi_1 : b_hi x.val = 1 := by
    apply b_hi.one_of_mem_closedBall
    rw [mem_closedBall, dist_eq_norm, hnorm_xc]
    change polytopeRadius P hd1 q ≤ R_hi
    dsimp only [R_hi]
    linarith
  have hq_sph_eq : q_sph x.val = q := by
    dsimp only [q_sph]
    rw [dite_eq_left hx_ne_c]
    apply Subtype.ext
    dsimp only
    rw [hnorm_xc, hval, add_sub_cancel_left, inv_smul_smul₀ hr_q_pos.ne',
      LinearIsometryEquiv.symm_apply_apply]
  simp [W, χ_shell, hbhi_1, hblo_0, hq_sph_eq]

/-- Chordal Lipschitz bound for `polytopeRadialHomeomorph` on `SmoothSphere d`. -/
private theorem exists_chordal_lipschitz_polytopeRadialHomeomorph {d : ℕ}
    (P : ConvexPolytope d) (hd : 3 ≤ d) :
    ∃ C_rad : ℝ, 0 < C_rad ∧ ∀ q₁ q₂ : SmoothSphere d,
      dist (polytopeRadialHomeomorph P (by omega) q₁)
        (polytopeRadialHomeomorph P (by omega) q₂) ≤ C_rad * ‖q₁.1 - q₂.1‖ := by
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  have hr_in : 0 < boundaryInradius P := boundaryInradius_pos P
  have hR_out : 0 < boundaryCircumradius P := boundaryCircumradius_pos P
  have hrad_lip_one : ∀ q₁ q₂ : SmoothSphere d,
      polytopeRadius P hd1 q₂ - polytopeRadius P hd1 q₁ ≤
        (boundaryCircumradius P ^ 2 / boundaryInradius P) * ‖q₁.1 - q₂.1‖ := by
    intro q₁ q₂
    set r₁ := polytopeRadius P hd1 q₁
    set r₂ := polytopeRadius P hd1 q₂
    set w₁ := eucSuccEquiv d hd1 q₁.1
    set w₂ := eucSuccEquiv d hd1 q₂.1
    obtain ⟨F₁, _, hx₁F₁⟩ := Set.mem_iUnion₂.mp
      (P.frontier_eq_biUnion_facets ▸ (polytopeRadialHomeomorph P hd2 q₁).2)
    have hx₂_P : (polytopeRadialHomeomorph P hd2 q₂).val ∈ P.carrier :=
      P.isClosed.frontier_subset (polytopeRadialHomeomorph P hd2 q₂).2
    have heq₁ := inner_facetNormal_eq_on_facet P F₁ hx₁F₁
    have hle₂ := inner_facetNormal_le_on_carrier P F₁ hx₂_P
    rw [val_polytopeRadialHomeomorph_apply, add_sub_cancel_left, inner_smul_right] at heq₁ hle₂
    have hr₁_pos : 0 < r₁ := polytopeRadius_pos P hd1 q₁
    have hr₁_le : r₁ ≤ boundaryCircumradius P := polytopeRadius_le_boundaryCircumradius P hd1 q₁
    have hr₂_pos : 0 < r₂ := polytopeRadius_pos P hd1 q₂
    have hr₂_le : r₂ ≤ boundaryCircumradius P := polytopeRadius_le_boundaryCircumradius P hd1 q₂
    have hb₁_ge : boundaryInradius P ≤ facetSupport P F₁ := boundaryInradius_le_facetSupport P F₁
    have huw₁_ge : boundaryInradius P / boundaryCircumradius P ≤ ⟪facetNormal P F₁, w₁⟫ := by
      calc boundaryInradius P / boundaryCircumradius P
          ≤ facetSupport P F₁ / boundaryCircumradius P :=
            div_le_div_of_nonneg_right hb₁_ge hR_out.le
        _ ≤ facetSupport P F₁ / r₁ :=
            div_le_div_of_nonneg_left (hr_in.trans_le hb₁_ge).le hr₁_pos hr₁_le
        _ = ⟪facetNormal P F₁, w₁⟫ := by
            have heq₁' : r₁ * ⟪facetNormal P F₁, w₁⟫ = facetSupport P F₁ := heq₁
            rw [← heq₁', mul_div_cancel_left₀ _ hr₁_pos.ne']
    have hdiff_in : ⟪facetNormal P F₁, w₁⟫ - ⟪facetNormal P F₁, w₂⟫ ≤ ‖q₁.1 - q₂.1‖ := by
      rw [← inner_sub_right]
      calc ⟪facetNormal P F₁, w₁ - w₂⟫
          ≤ |⟪facetNormal P F₁, w₁ - w₂⟫| := le_abs_self _
        _ ≤ ‖facetNormal P F₁‖ * ‖w₁ - w₂‖ := abs_real_inner_le_norm _ _
        _ = ‖q₁.1 - q₂.1‖ := by
            rw [norm_facetNormal, one_mul]
            exact (eucSuccEquiv d hd1).norm_map (q₁.1 - q₂.1)
    by_cases hge : r₁ ≤ r₂
    · have hstep1 : (r₂ - r₁) * (boundaryInradius P / boundaryCircumradius P) ≤
          (r₂ - r₁) * ⟪facetNormal P F₁, w₁⟫ :=
        mul_le_mul_of_nonneg_left huw₁_ge (sub_nonneg.mpr hge)
      have hstep2 : (r₂ - r₁) * ⟪facetNormal P F₁, w₁⟫ ≤
          r₂ * (⟪facetNormal P F₁, w₁⟫ - ⟪facetNormal P F₁, w₂⟫) := by
        nlinarith [heq₁, hle₂]
      have hstep3 : r₂ * (⟪facetNormal P F₁, w₁⟫ - ⟪facetNormal P F₁, w₂⟫) ≤
          boundaryCircumradius P * ‖q₁.1 - q₂.1‖ := by
        calc r₂ * (⟪facetNormal P F₁, w₁⟫ - ⟪facetNormal P F₁, w₂⟫)
            ≤ r₂ * ‖q₁.1 - q₂.1‖ := mul_le_mul_of_nonneg_left hdiff_in hr₂_pos.le
          _ ≤ boundaryCircumradius P * ‖q₁.1 - q₂.1‖ :=
              mul_le_mul_of_nonneg_right hr₂_le (norm_nonneg _)
      have hcomb := hstep1.trans (hstep2.trans hstep3)
      have hpos_q : 0 < boundaryInradius P / boundaryCircumradius P := div_pos hr_in hR_out
      have hdiv := (le_div_iff₀ hpos_q).mpr hcomb
      refine hdiv.trans_eq ?_
      field_simp [hr_in.ne', hR_out.ne']
    · push Not at hge
      have hnn : 0 ≤ (boundaryCircumradius P ^ 2 / boundaryInradius P) * ‖q₁.1 - q₂.1‖ := by
        positivity
      linarith
  set C_val := boundaryCircumradius P ^ 2 / boundaryInradius P + boundaryCircumradius P
  set C_rad := boundaryLipschitzConst P * C_val
  have hC_rad_pos : 0 < C_rad :=
    mul_pos (boundaryLipschitzConst_pos P) (by dsimp [C_val]; positivity)
  refine ⟨C_rad, hC_rad_pos, fun q₁ q₂ ↦ ?_⟩
  have habs_r : |polytopeRadius P hd1 q₁ - polytopeRadius P hd1 q₂| ≤
      (boundaryCircumradius P ^ 2 / boundaryInradius P) * ‖q₁.1 - q₂.1‖ := by
    rw [abs_sub_le_iff]
    refine ⟨hrad_lip_one q₂ q₁ |>.trans_eq (by rw [norm_sub_rev]), hrad_lip_one q₁ q₂⟩
  have hval_diff : ‖(polytopeRadialHomeomorph P hd2 q₁).val -
      (polytopeRadialHomeomorph P hd2 q₂).val‖ ≤ C_val * ‖q₁.1 - q₂.1‖ := by
    rw [val_polytopeRadialHomeomorph_apply, val_polytopeRadialHomeomorph_apply]
    have hsub : (boundaryCenter P + polytopeRadius P hd1 q₁ • eucSuccEquiv d hd1 q₁.1) -
        (boundaryCenter P + polytopeRadius P hd1 q₂ • eucSuccEquiv d hd1 q₂.1) =
        (polytopeRadius P hd1 q₁ - polytopeRadius P hd1 q₂) • eucSuccEquiv d hd1 q₁.1 +
          polytopeRadius P hd1 q₂ •
            (eucSuccEquiv d hd1 q₁.1 - eucSuccEquiv d hd1 q₂.1) := by
      module
    rw [hsub]
    calc ‖(polytopeRadius P hd1 q₁ - polytopeRadius P hd1 q₂) • eucSuccEquiv d hd1 q₁.1 +
            polytopeRadius P hd1 q₂ • (eucSuccEquiv d hd1 q₁.1 - eucSuccEquiv d hd1 q₂.1)‖
        ≤ ‖(polytopeRadius P hd1 q₁ - polytopeRadius P hd1 q₂) • eucSuccEquiv d hd1 q₁.1‖ +
            ‖polytopeRadius P hd1 q₂ • (eucSuccEquiv d hd1 q₁.1 - eucSuccEquiv d hd1 q₂.1)‖ :=
          norm_add_le _ _
      _ = |polytopeRadius P hd1 q₁ - polytopeRadius P hd1 q₂| +
            polytopeRadius P hd1 q₂ * ‖q₁.1 - q₂.1‖ := by
          rw [norm_smul, Real.norm_eq_abs, smoothSphere_norm_eucSuccEquiv, mul_one,
            norm_smul, Real.norm_eq_abs, abs_of_pos (polytopeRadius_pos P hd1 q₂),
            ← map_sub, LinearIsometryEquiv.norm_map]
      _ ≤ (boundaryCircumradius P ^ 2 / boundaryInradius P) * ‖q₁.1 - q₂.1‖ +
            boundaryCircumradius P * ‖q₁.1 - q₂.1‖ :=
          add_le_add habs_r (mul_le_mul_of_nonneg_right
            (polytopeRadius_le_boundaryCircumradius P hd1 q₂) (norm_nonneg _))
      _ = C_val * ‖q₁.1 - q₂.1‖ := by dsimp [C_val]; ring
  calc dist (polytopeRadialHomeomorph P hd2 q₁) (polytopeRadialHomeomorph P hd2 q₂)
      ≤ boundaryLipschitzConst P *
          ‖(polytopeRadialHomeomorph P hd2 q₁).val -
            (polytopeRadialHomeomorph P hd2 q₂).val‖ :=
        BoundaryPoint.boundaryDist_le_lipschitzConst_mul_norm hd2 _ _
    _ ≤ boundaryLipschitzConst P * (C_val * ‖q₁.1 - q₂.1‖) :=
        mul_le_mul_of_nonneg_left hval_diff (boundaryLipschitzConst_pos P).le
    _ = C_rad * ‖q₁.1 - q₂.1‖ := by dsimp [C_rad]; ring

/-- Any function on a normed space that is `L`-Lipschitz on `closedBall 0 (R + 2)` and vanishes
outside `ball 0 R` (`0 < R`) is globally Lipschitz. -/
private theorem exists_lipschitzWith_of_lipschitzOnWith_ball_support {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ} (hR : 0 < R) {L : ℝ≥0} {g : E → ℝ}
    (hg_on : LipschitzOnWith L g (closedBall 0 (R + 2)))
    (hg_supp : ∀ y : E, y ∉ ball 0 R → g y = 0) :
    ∃ K_g : ℝ≥0, LipschitzWith K_g g := by
  have hg0 : g 0 = 0 ∨ 0 ∈ closedBall (0 : E) (R + 2) := Or.inr (mem_closedBall_self (by linarith))
  have hbound : ∀ y : E, |g y| ≤ |g 0| + (L : ℝ) * R := by
    intro y
    by_cases hy : y ∈ ball (0 : E) R
    · have hy_cl : y ∈ closedBall (0 : E) (R + 2) :=
        (ball_subset_ball (by linarith) hy) |> ball_subset_closedBall
      have hd := hg_on.dist_le_mul y hy_cl 0 (mem_closedBall_self (by linarith))
      rw [Real.dist_eq, dist_zero_right] at hd
      rw [mem_ball, dist_zero_right] at hy
      have h1 : |g y| - |g 0| ≤ |g y - g 0| := abs_sub_abs_le_abs_sub _ _
      have h2 : (L : ℝ) * ‖y‖ ≤ (L : ℝ) * R := mul_le_mul_of_nonneg_left hy.le L.coe_nonneg
      linarith
    · rw [hg_supp y hy, abs_zero]
      positivity
  set M_sup := |g 0| + (L : ℝ) * R
  have hM_nn : 0 ≤ M_sup := by dsimp [M_sup]; positivity
  set K_real := max (L : ℝ) (M_sup / 2)
  have hK_nn : 0 ≤ K_real := le_max_of_le_left L.coe_nonneg
  set K_nn : ℝ≥0 := ⟨K_real, hK_nn⟩
  refine ⟨K_nn, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  rw [show (K_nn : ℝ) = K_real from rfl, Real.dist_eq]
  by_cases h1 : y₁ ∈ closedBall (0 : E) (R + 2) <;> by_cases h2 : y₂ ∈ closedBall (0 : E) (R + 2)
  · calc |g y₁ - g y₂| ≤ (L : ℝ) * dist y₁ y₂ := by
          simpa [Real.dist_eq] using hg_on.dist_le_mul y₁ h1 y₂ h2
      _ ≤ K_real * dist y₁ y₂ := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
  · by_cases hb1 : y₁ ∈ ball (0 : E) R
    · have hy₂_out : y₂ ∉ ball (0 : E) R := fun hb2 ↦
        h2 (ball_subset_closedBall (ball_subset_ball (by linarith) hb2))
      rw [hg_supp y₂ hy₂_out, sub_zero]
      rw [mem_ball, dist_zero_right] at hb1
      rw [mem_closedBall, dist_zero_right, not_le] at h2
      have hdist_ge2 : 2 ≤ dist y₁ y₂ := by
        rw [dist_eq_norm]
        have htri : ‖y₂‖ ≤ ‖y₂ - y₁‖ + ‖y₁‖ := by
          calc ‖y₂‖ = ‖(y₂ - y₁) + y₁‖ := by abel_nf
            _ ≤ ‖y₂ - y₁‖ + ‖y₁‖ := norm_add_le _ _
        rw [norm_sub_rev]
        linarith
      calc |g y₁| ≤ M_sup := hbound y₁
        _ = (M_sup / 2) * 2 := by ring
        _ ≤ (M_sup / 2) * dist y₁ y₂ := mul_le_mul_of_nonneg_left hdist_ge2 (by positivity)
        _ ≤ K_real * dist y₁ y₂ := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
    · have hy₂_out : y₂ ∉ ball (0 : E) R := fun hb2 ↦
        h2 (ball_subset_closedBall (ball_subset_ball (by linarith) hb2))
      rw [hg_supp y₁ hb1, hg_supp y₂ hy₂_out, sub_self, abs_zero]
      exact mul_nonneg hK_nn dist_nonneg
  · by_cases hb2 : y₂ ∈ ball (0 : E) R
    · have hy₁_out : y₁ ∉ ball (0 : E) R := fun hb1 ↦
        h1 (ball_subset_closedBall (ball_subset_ball (by linarith) hb1))
      rw [hg_supp y₁ hy₁_out, zero_sub, abs_neg]
      rw [mem_ball, dist_zero_right] at hb2
      rw [mem_closedBall, dist_zero_right, not_le] at h1
      have hdist_ge2 : 2 ≤ dist y₁ y₂ := by
        rw [dist_eq_norm]
        have htri : ‖y₁‖ ≤ ‖y₁ - y₂‖ + ‖y₂‖ := by
          calc ‖y₁‖ = ‖(y₁ - y₂) + y₂‖ := by abel_nf
            _ ≤ ‖y₁ - y₂‖ + ‖y₂‖ := norm_add_le _ _
        linarith
      calc |g y₂| ≤ M_sup := hbound y₂
        _ = (M_sup / 2) * 2 := by ring
        _ ≤ (M_sup / 2) * dist y₁ y₂ := mul_le_mul_of_nonneg_left hdist_ge2 (by positivity)
        _ ≤ K_real * dist y₁ y₂ := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
    · have hy₁_out : y₁ ∉ ball (0 : E) R := fun hb1 ↦
        h1 (ball_subset_closedBall (ball_subset_ball (by linarith) hb1))
      rw [hg_supp y₁ hy₁_out, hg_supp y₂ hb2, sub_self, abs_zero]
      exact mul_nonneg hK_nn dist_nonneg
  · have hy₁_out : y₁ ∉ ball (0 : E) R := fun hb1 ↦
      h1 (ball_subset_closedBall (ball_subset_ball (by linarith) hb1))
    have hy₂_out : y₂ ∉ ball (0 : E) R := fun hb2 ↦
      h2 (ball_subset_closedBall (ball_subset_ball (by linarith) hb2))
    rw [hg_supp y₁ hy₁_out, hg_supp y₂ hy₂_out, sub_self, abs_zero]
    exact mul_nonneg hK_nn dist_nonneg

/-- Smoothness, injective derivative, and null-set pullback for the facet-to-stereographic
coordinate map `Θ_v = stereographic' (d - 1) v_pole ∘ Ψ_P⁻¹ ∘ facetChartMap P _ F`. -/
private theorem facet_stereographic_smooth_and_ae_pullback {d : ℕ} (P : ConvexPolytope d)
    (hd : 3 ≤ d) (F : P.Facet) (v_pole : SmoothSphere d) :
    let A := facetAffineSpan P F
    let ψ_F := facetChartMap P (by omega) F
    let Ψ_P := polytopeRadialHomeomorph P (by omega)
    let e_v := stereographic' (d - 1) v_pole
    let Ω_pole : Set A.direction := {v ∈ facetInteriorDomain P F | Ψ_P.symm (ψ_F v) ≠ v_pole}
    let Θ_v : A.direction → Euc (d - 1) := fun v ↦ e_v (Ψ_P.symm (ψ_F v))
    IsOpen Ω_pole ∧
    (volume : Measure A.direction) (facetInteriorDomain P F \ Ω_pole) = 0 ∧
    ContDiffOn ℝ ∞ Θ_v Ω_pole ∧
    ∀ {p : Euc (d - 1) → Prop}, (∀ᵐ y ∂(volume : Measure (Euc (d - 1))), p y) →
      ∀ᵐ v ∂(volume : Measure A.direction), v ∈ Ω_pole → p (Θ_v v) := by
  intro A ψ_F Ψ_P e_v Ω_pole Θ_v
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  set c := boundaryCenter P
  have hmem_F_of_int : ∀ {w : A.direction}, w ∈ facetInteriorDomain P F →
      facetEmbed P F w ∈ F.carrier :=
    fun hw ↦ (interior_subset hw.1 : _ ∈ facetEmbed P F ⁻¹' F.carrier)
  have hcont_ψ_on : ContinuousOn ψ_F (facetInteriorDomain P F) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun v₁ hv₁ v₂ hv₂ ↦ ?_).continuousOn
    rw [NNReal.coe_one, one_mul, dist_eq_norm]
    have hfr₁ : facetEmbed P F v₁ ∈ frontier P.carrier := F.subset_frontier (hmem_F_of_int hv₁)
    have hfr₂ : facetEmbed P F v₂ ∈ frontier P.carrier := F.subset_frontier (hmem_F_of_int hv₂)
    have hval₁ : (ψ_F v₁).val = facetEmbed P F v₁ := by
      dsimp only [ψ_F, facetChartMap]; rw [dite_eq_left hfr₁]
    have hval₂ : (ψ_F v₂).val = facetEmbed P F v₂ := by
      dsimp only [ψ_F, facetChartMap]; rw [dite_eq_left hfr₂]
    rw [facet_segment_boundaryDist_eq_norm P hd2 F
      (hval₁ ▸ hmem_F_of_int hv₁) (hval₂ ▸ hmem_F_of_int hv₂), hval₁, hval₂]
    change ‖((v₁ : Euc d) + _) - ((v₂ : Euc d) + _)‖ ≤ ‖v₁ - v₂‖
    rw [add_sub_add_right_eq_sub]
    exact le_rfl
  -- 1. `Ω_pole` is open in `A.direction`:
  have hΩ_open : IsOpen Ω_pole :=
    (Ψ_P.symm.continuous.comp_continuousOn hcont_ψ_on).isOpen_inter_preimage
      (isOpen_facetInteriorDomain P F) isOpen_compl_singleton
  -- 2. `ψ_F` is injective on `facetInteriorDomain P F`, so `facetInteriorDomain P F \ Ω_pole` is a
  -- subsingleton (hence `volume`-null since `finrank A.direction = d - 1 ≥ 2 > 0`):
  have hψ_inj : InjOn ψ_F (facetInteriorDomain P F) := by
    intro v₁ hv₁ v₂ hv₂ heq
    have hfr₁ : facetEmbed P F v₁ ∈ frontier P.carrier := F.subset_frontier (hmem_F_of_int hv₁)
    have hfr₂ : facetEmbed P F v₂ ∈ frontier P.carrier := F.subset_frontier (hmem_F_of_int hv₂)
    have hval := congrArg BoundaryPoint.val heq
    dsimp only [ψ_F, facetChartMap] at hval
    rw [dite_eq_left hfr₁, dite_eq_left hfr₂] at hval
    exact Subtype.ext (add_right_cancel hval)
  have hsubsing : (facetInteriorDomain P F \ Ω_pole).Subsingleton := by
    intro v₁ hv₁ v₂ hv₂
    have h1 : Ψ_P.symm (ψ_F v₁) = v_pole := not_not.mp fun hne ↦ hv₁.2 ⟨hv₁.1, hne⟩
    have h2 : Ψ_P.symm (ψ_F v₂) = v_pole := not_not.mp fun hne ↦ hv₂.2 ⟨hv₂.1, hne⟩
    exact hψ_inj hv₁.1 hv₂.1 (Ψ_P.symm.injective (h1.trans h2.symm))
  have hdim_A : Module.finrank ℝ A.direction = d - 1 := by
    rw [show A.direction = (affineSpan ℝ F.carrier).direction from rfl, direction_affineSpan]
    have := F.finrank_add_one; omega
  have h_nontriv_A : Nontrivial A.direction := by
    have hpos : 0 < Module.finrank ℝ A.direction := by omega
    exact Module.finrank_pos_iff.mp hpos
  have hdiff_null : (volume : Measure A.direction) (facetInteriorDomain P F \ Ω_pole) = 0 :=
    hsubsing.measure_zero volume
  -- Helper: on `facetInteriorDomain P F`, `Ψ_P.symm (ψ_F v)` is the radial unit vector of
  -- `facetEmbed P F v - c`:
  have hΨ_inv_eq : ∀ v ∈ facetInteriorDomain P F, ∃ hne : facetEmbed P F v ≠ c,
      Ψ_P.symm (ψ_F v) =
        ⟨(eucSuccEquiv d hd1).symm
          (‖facetEmbed P F v - c‖⁻¹ • (facetEmbed P F v - c)),
          unit_sub_center_mem_smoothSphere P hd1 hne⟩ := by
    intro v hv
    have hfr : facetEmbed P F v ∈ frontier P.carrier := F.subset_frontier (hmem_F_of_int hv)
    have hne_c : facetEmbed P F v ≠ c := fun heq ↦
      (heq ▸ hfr).2 (boundaryCenter_mem_interior P)
    refine ⟨hne_c, ?_⟩
    set q_v : SmoothSphere d :=
      ⟨(eucSuccEquiv d hd1).symm (‖facetEmbed P F v - c‖⁻¹ • (facetEmbed P F v - c)),
        unit_sub_center_mem_smoothSphere P hd1 hne_c⟩
    suffices h_eq : Ψ_P q_v = ψ_F v by
      rw [← h_eq, Ψ_P.symm_apply_apply]
    apply BoundaryPoint.ext
    have hval_ψ : (ψ_F v).val = facetEmbed P F v := by
      dsimp only [ψ_F, facetChartMap]; rw [dite_eq_left hfr]
    rw [hval_ψ, val_polytopeRadialHomeomorph_apply]
    have hr_pos : 0 < ‖facetEmbed P F v - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_c)
    have hw_eq : eucSuccEquiv d hd1 q_v.1 = ‖facetEmbed P F v - c‖⁻¹ • (facetEmbed P F v - c) :=
      LinearIsometryEquiv.apply_symm_apply _ _
    have hsmul : ‖facetEmbed P F v - c‖ • eucSuccEquiv d hd1 q_v.1 = facetEmbed P F v - c := by
      rw [hw_eq, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
    have hr_P_eq : polytopeRadius P hd1 q_v = ‖facetEmbed P F v - c‖ := by
      have h1 := inner_facetNormal_eq_on_facet P F (hmem_F_of_int hv)
      rw [← hsmul, inner_smul_right] at h1
      have huw_pos : 0 < ⟪facetNormal P F, eucSuccEquiv d hd1 q_v.1⟫ := by
        have hb_pos := facetSupport_pos P F
        nlinarith
      have h2 := inner_facetNormal_le_on_carrier P F
        (P.isClosed.frontier_subset (Ψ_P q_v).2)
      rw [val_polytopeRadialHomeomorph_apply, add_sub_cancel_left, inner_smul_right] at h2
      have hle1 : polytopeRadius P hd1 q_v ≤ ‖facetEmbed P F v - c‖ := by
        nlinarith
      obtain ⟨G, _, hqv_G⟩ := Set.mem_iUnion₂.mp (P.frontier_eq_biUnion_facets ▸ (Ψ_P q_v).2)
      have h3 := inner_facetNormal_eq_on_facet P G hqv_G
      rw [val_polytopeRadialHomeomorph_apply, add_sub_cancel_left, inner_smul_right] at h3
      have h4 := inner_facetNormal_le_on_carrier P G (P.isClosed.frontier_subset hfr)
      rw [← hsmul, inner_smul_right] at h4
      have huwG_pos : 0 < ⟪facetNormal P G, eucSuccEquiv d hd1 q_v.1⟫ := by
        have hbG := facetSupport_pos P G
        have hrq := polytopeRadius_pos P hd1 q_v
        nlinarith
      have hle2 : ‖facetEmbed P F v - c‖ ≤ polytopeRadius P hd1 q_v := by
        nlinarith
      exact le_antisymm hle1 hle2
    rw [hr_P_eq, hsmul, add_sub_cancel]
  -- 3. `Θ_v` is `ContDiffOn ℝ ∞` on `Ω_pole`:
  have hΘ_cd : ContDiffOn ℝ ∞ Θ_v Ω_pole := by
    intro v₀ hv₀
    obtain ⟨hne_c, hq_v₀⟩ := hΨ_inv_eq v₀ hv₀.1
    obtain ⟨r₀, hr₀_pos, q_loc, hq_cmd, hq_ball⟩ :=
      exists_local_contMDiff_radial_sphere P hd hne_c
    have hcont_emb : Continuous (facetEmbed P F) := continuous_subtype_val.add continuous_const
    have hchart_md : ContMDiffOn (𝓡 (d - 1)) (𝓡 (d - 1)) ∞ e_v {v_pole}ᶜ := by
      have h := contMDiffOn_of_mem_maximalAtlas
        (TauCeti.stereographic'_mem_maximalAtlas (n := d - 1) (k := ∞) v_pole)
      rwa [stereographic'_source] at h
    have hemb_cmd : ContMDiff 𝓘(ℝ, A.direction) 𝓘(ℝ, Euc d) ∞ (facetEmbed P F) :=
      (A.direction.subtypeL.contDiff.add contDiff_const).contMDiff
    have hqv₀_loc : q_loc (facetEmbed P F v₀) = Ψ_P.symm (ψ_F v₀) :=
      (hq_ball _ (mem_ball_self hr₀_pos)).choose_spec.trans hq_v₀.symm
    have hmem_compl : q_loc (facetEmbed P F v₀) ∈ ({v_pole}ᶜ : Set (SmoothSphere d)) := by
      rw [hqv₀_loc]; exact hv₀.2
    have hcomp_md : ContMDiffAt 𝓘(ℝ, A.direction) (𝓡 (d - 1)) ∞
        (e_v ∘ q_loc ∘ facetEmbed P F) v₀ :=
      (hchart_md.contMDiffAt (isOpen_compl_singleton.mem_nhds hmem_compl)).comp v₀
        ((hq_cmd.comp hemb_cmd).contMDiffAt)
    have hcomp_cd : ContDiffAt ℝ ∞ (e_v ∘ q_loc ∘ facetEmbed P F) v₀ :=
      contMDiffAt_iff_contDiffAt.mp hcomp_md
    refine (hcomp_cd.congr_of_eventuallyEq ?_).contDiffWithinAt
    have hev_ball : ∀ᶠ w in 𝓝 v₀, w ∈ Ω_pole ∧ facetEmbed P F w ∈ ball (facetEmbed P F v₀) r₀ :=
      Filter.inter_mem (hΩ_open.mem_nhds hv₀)
        (hcont_emb.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hr₀_pos)))
    filter_upwards [hev_ball] with w ⟨hwΩ, hwB⟩
    dsimp only [Θ_v, Function.comp_apply]
    rw [(hq_ball _ hwB).choose_spec, (hΨ_inv_eq w hwΩ.1).choose_spec]
  -- 4. Explicit differentiable left-inverse `Ξ_v` near `v₀ ∈ Ω_pole`, giving `Injective`:
  have hΘ_inj_on : InjOn Θ_v Ω_pole := by
    intro v₁ hv₁ v₂ hv₂ heq
    have hq_eq : Ψ_P.symm (ψ_F v₁) = Ψ_P.symm (ψ_F v₂) :=
      e_v.injOn (by simpa [e_v] using hv₁.2) (by simpa [e_v] using hv₂.2) heq
    exact hψ_inj hv₁.1 hv₂.1 (Ψ_P.symm.injective hq_eq)
  have hΘ_fderiv_inj : ∀ v₀ ∈ Ω_pole, Function.Injective (fderiv ℝ Θ_v v₀) := by
    intro v₀ hv₀
    set q₀ := Ψ_P.symm (ψ_F v₀)
    set y₀ := Θ_v v₀
    have hq₀_F : (Ψ_P q₀).val ∈ F.carrier := by
      rw [Ψ_P.apply_symm_apply]
      have hfr : facetEmbed P F v₀ ∈ frontier P.carrier :=
        F.subset_frontier (hmem_F_of_int hv₀.1)
      have hval : (ψ_F v₀).val = facetEmbed P F v₀ := by
        dsimp only [ψ_F, facetChartMap]; rw [dite_eq_left hfr]
      exact hval ▸ hmem_F_of_int hv₀.1
    have huq₀_pos : 0 < ⟪facetNormal P F, eucSuccEquiv d hd1 q₀.1⟫ := by
      have heq := inner_facetNormal_eq_on_facet P F hq₀_F
      rw [val_polytopeRadialHomeomorph_apply P hd2, add_sub_cancel_left, inner_smul_right] at heq
      have hr_pos := polytopeRadius_pos P hd1 q₀
      have hb_pos := facetSupport_pos P F
      nlinarith
    have he_symm_y₀ : e_v.symm y₀ = q₀ := e_v.left_inv (by simpa [e_v] using hv₀.2)
    have hf_v_cmd : ContMDiff 𝓘(ℝ, Euc (d - 1)) (𝓡 (d - 1)) ∞ e_v.symm :=
      (TauCeti.isSmoothEmbedding_stereographic'_symm v_pole).contMDiff
    let w_y : Euc (d - 1) → Euc d := fun y ↦ eucSuccEquiv d hd1 (e_v.symm y).1
    have hw_y_cd : ContDiff ℝ ∞ w_y :=
      (eucSuccEquiv d hd1).toContinuousLinearEquiv.contDiff.comp
        (contMDiff_iff_contDiff.mp ((contMDiff_coe_sphere (n := d - 1) (m := ∞)).comp hf_v_cmd))
    let in_y : Euc (d - 1) → ℝ := fun y ↦ ⟪facetNormal P F, w_y y⟫
    have hin_y_cd : ContDiff ℝ ∞ in_y := (innerSL ℝ (facetNormal P F)).contDiff.comp hw_y_cd
    have hin_y₀_pos : 0 < in_y y₀ := by
      dsimp only [in_y, w_y]
      rwa [he_symm_y₀]
    let ΨF_y : Euc (d - 1) → Euc d := fun y ↦
      c + (facetSupport P F * (in_y y)⁻¹) • w_y y
    have hΨF_y_diff : DifferentiableAt ℝ ΨF_y y₀ := by
      have hin_inv : DifferentiableAt ℝ (fun y ↦ (in_y y)⁻¹) y₀ :=
        ((contDiffAt_inv ℝ hin_y₀_pos.ne' (n := 1)).differentiableAt one_ne_zero).comp y₀
          (hin_y_cd.differentiable (by simp) y₀)
      exact (differentiableAt_const c).add
        (((differentiableAt_const _).mul hin_inv).smul (hw_y_cd.differentiable (by simp) y₀))
    let b_A := stdOrthonormalBasis ℝ A.direction
    let proj_A : Euc d →L[ℝ] A.direction :=
      ∑ i, (innerSL ℝ (b_A i : Euc d)).smulRight (b_A i)
    let Ξ_v : Euc (d - 1) → A.direction :=
      fun y ↦ proj_A (ΨF_y y - (facetBasepoint P F : Euc d))
    have hΞ_diff : DifferentiableAt ℝ Ξ_v y₀ :=
      proj_A.differentiableAt.comp y₀ (hΨF_y_diff.sub (differentiableAt_const _))
    have hΘ_diff : DifferentiableAt ℝ Θ_v v₀ :=
      (hΘ_cd.contDiffAt (hΩ_open.mem_nhds hv₀)).differentiableAt (by simp)
    have hleft_ev : Ξ_v ∘ Θ_v =ᶠ[𝓝 v₀] id := by
      filter_upwards [hΩ_open.mem_nhds hv₀] with w hw
      dsimp only [Function.comp_apply, id_eq, Ξ_v, ΨF_y, Θ_v]
      have hw_pole : e_v.symm (e_v (Ψ_P.symm (ψ_F w))) = Ψ_P.symm (ψ_F w) :=
        e_v.left_inv (by simpa [e_v] using hw.2)
      have hfr_w : facetEmbed P F w ∈ frontier P.carrier :=
        F.subset_frontier (hmem_F_of_int hw.1)
      have hval_w : (ψ_F w).val = facetEmbed P F w := by
        dsimp only [ψ_F, facetChartMap]; rw [dite_eq_left hfr_w]
      set q_w := Ψ_P.symm (ψ_F w)
      have hqw_eq : (Ψ_P q_w).val = facetEmbed P F w := by
        rw [Ψ_P.apply_symm_apply, hval_w]
      have heq_in := inner_facetNormal_eq_on_facet P F (hmem_F_of_int hw.1)
      rw [← hqw_eq, val_polytopeRadialHomeomorph_apply P hd2, add_sub_cancel_left,
        inner_smul_right] at heq_in
      have huqw_pos : 0 < ⟪facetNormal P F, eucSuccEquiv d hd1 q_w.1⟫ := by
        have hr_pos := polytopeRadius_pos P hd1 q_w
        have hb_pos := facetSupport_pos P F
        nlinarith
      have hin_eq : in_y (e_v q_w) = ⟪facetNormal P F, eucSuccEquiv d hd1 q_w.1⟫ := by
        dsimp only [in_y, w_y]; rw [hw_pole]
      have hr_cancel : facetSupport P F * (in_y (e_v q_w))⁻¹ = polytopeRadius P hd1 q_w := by
        rw [hin_eq, ← heq_in]
        field_simp [huqw_pos.ne']
      have hw_y_eq : w_y (e_v q_w) = eucSuccEquiv d hd1 q_w.1 := by
        dsimp only [w_y]; rw [hw_pole]
      rw [hr_cancel, hw_y_eq, ← val_polytopeRadialHomeomorph_apply P hd2, hqw_eq]
      change proj_A (((w : Euc d) + (facetBasepoint P F : Euc d)) -
        (facetBasepoint P F : Euc d)) = w
      rw [add_sub_cancel_right]
      have hproj_app : ∀ z : Euc d, proj_A z = ∑ i, ⟪(b_A i : Euc d), z⟫ • b_A i := fun z ↦ by
        dsimp only [proj_A]
        rw [FunLike.coe_sum, Finset.sum_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by simp
      rw [hproj_app]
      simp_rw [← Submodule.coe_inner, ← b_A.repr_apply_apply]
      exact b_A.sum_repr w
    have hcomp_id : (fderiv ℝ Ξ_v y₀).comp (fderiv ℝ Θ_v v₀) =
        ContinuousLinearMap.id ℝ A.direction := by
      have hfd1 := hΞ_diff.hasFDerivAt.comp v₀ hΘ_diff.hasFDerivAt
      have hfd2 :=
        (ContinuousLinearMap.id ℝ A.direction).hasFDerivAt.congr_of_eventuallyEq hleft_ev
      exact hfd1.unique hfd2
    intro u₁ u₂ hu
    have h := congrArg (fderiv ℝ Ξ_v y₀) hu
    simpa [← ContinuousLinearMap.comp_apply, hcomp_id] using h
  -- 5. Pull back `volume`-null sets via the injective regular area formula:
  refine ⟨hΩ_open, hdiff_null, hΘ_cd, fun {p} hp ↦ ?_⟩
  obtain ⟨N', hN'_sub, hN'_meas, hN'_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hp)
  let Θ_meas : A.direction → Euc (d - 1) := Ω_pole.piecewise Θ_v (fun _ ↦ 0)
  have hΘ_meas : Measurable Θ_meas :=
    ContinuousOn.measurable_piecewise hΘ_cd.continuousOn continuousOn_const hΩ_open.measurableSet
  set E_bad := Ω_pole ∩ Θ_meas ⁻¹' N'
  have hE_meas : MeasurableSet E_bad :=
    hΩ_open.measurableSet.inter (hN'_meas.preimage hΘ_meas)
  have harea := MeasureTheory.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image
    hE_meas (fun v hv ↦ (hΘ_cd.contDiffAt (hΩ_open.mem_nhds hv.1)).differentiableAt (by simp))
    (fun v hv ↦ hΘ_fderiv_inj v hv.1) (hΘ_inj_on.mono inter_subset_left)
  have himg_sub : Θ_v '' E_bad ⊆ N' := by
    rintro _ ⟨v, ⟨hvΩ, hvN⟩, rfl⟩
    simpa only [Θ_meas, piecewise_eq_of_mem _ _ _ hvΩ, mem_preimage] using hvN
  have hdim_euc : Module.finrank ℝ (Euc (d - 1)) = d - 1 := finrank_euclideanSpace_fin
  have hdim_eq : (Module.finrank ℝ A.direction : ℝ) = (Module.finrank ℝ (Euc (d - 1)) : ℝ) := by
    rw [hdim_A, hdim_euc]
  have hμH_N' : (μH[Module.finrank ℝ A.direction] : Measure (Euc (d - 1))) N' = 0 := by
    rw [show (μH[Module.finrank ℝ A.direction] : Measure (Euc (d - 1))) =
      μH[(Module.finrank ℝ (Euc (d - 1)) : ℝ)] by rw [hdim_eq]]
    exact Measure.absolutelyContinuous_isAddHaarMeasure
      (μH[(Module.finrank ℝ (Euc (d - 1)) : ℝ)] : Measure (Euc (d - 1))) volume hN'_zero
  have hμHE_N' : (μHE[Module.finrank ℝ A.direction] : Measure (Euc (d - 1))) N' = 0 := by
    rw [Measure.euclideanHausdorffMeasure_def, smul_apply, hμH_N', smul_zero]
  have harea_zero : ∫⁻ v in E_bad, ENNReal.ofReal (fderiv ℝ Θ_v v).normDet ∂volume = 0 := by
    rw [harea]
    exact measure_mono_null himg_sub hμHE_N'
  have hm_det : Measurable (fun v ↦ ENNReal.ofReal (fderiv ℝ Θ_v v).normDet) :=
    ENNReal.measurable_ofReal.comp
      (ContinuousLinearMap.continuous_normDet.measurable.comp (measurable_fderiv ℝ Θ_v))
  filter_upwards [(ae_restrict_iff' hE_meas).mp ((lintegral_eq_zero_iff hm_det).mp harea_zero)]
    with v hv hv_pole
  by_contra hnp
  have hv_N' : Θ_meas v ∈ N' := by
    dsimp only [Θ_meas]
    rw [piecewise_eq_of_mem _ _ _ hv_pole]
    exact hN'_sub hnp
  have hdet0 : (fderiv ℝ Θ_v v).normDet ≤ 0 :=
    ENNReal.ofReal_eq_zero.mp (hv ⟨hv_pole, hv_N'⟩)
  have hdet_pos : 0 < (fderiv ℝ Θ_v v).normDet :=
    (LinearMap.normDet_nonneg _).lt_of_ne'
      (mt LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp
        (not_not.mpr (LinearMap.ker_eq_bot.mpr (hΘ_fderiv_inj v hv_pole))))
  linarith

/-- Stereographic convolution mollification data of `χ ∘ Ψ_P⁻¹ * u` on `SmoothSphere d \ {v_pole}`
for a smooth cutoff `χ` supported in a compact set `K_χ` missing `v_pole`. -/
private structure SmoothSphereMollificationPiece {d : ℕ} (P : ConvexPolytope d)
    (hd : 3 ≤ d) (χ : SmoothSphere d → ℝ) (u : BoundaryPoint P → ℝ) where
  U_k : ℕ → SmoothSphere d → ℝ
  C_unif : ℝ
  M_grad : ℝ
  C_unif_nn : 0 ≤ C_unif
  M_grad_nn : 0 ≤ M_grad
  U_k_cmd : ∀ k : ℕ, ContMDiff (𝓡 (d - 1)) 𝓘(ℝ) ∞ (U_k k)
  U_k_unif : ∀ (k : ℕ) (x : BoundaryPoint P),
    |U_k k ((polytopeRadialHomeomorph P (by omega)).symm x) -
      χ ((polytopeRadialHomeomorph P (by omega)).symm x) * u x| ≤ C_unif / ((k : ℝ) + 1)
  facet_prop : ∀ F ∈ P.facets,
    (∀ (k : ℕ) (v : (facetAffineSpan P F).direction), v ∈ facetInteriorDomain P F →
      DifferentiableAt ℝ ((fun x ↦ U_k k ((polytopeRadialHomeomorph P (by omega)).symm x)) ∘
          facetChartMap P (by omega) F) v ∧
      ‖fderiv ℝ ((fun x ↦ U_k k ((polytopeRadialHomeomorph P (by omega)).symm x)) ∘
          facetChartMap P (by omega) F) v‖ ≤ M_grad) ∧
    (∀ᵐ v ∂(volume : Measure (facetAffineSpan P F).direction), v ∈ facetInteriorDomain P F →
      DifferentiableAt ℝ
          ((fun x ↦ χ ((polytopeRadialHomeomorph P (by omega)).symm x) * u x) ∘
            facetChartMap P (by omega) F) v ∧
      Tendsto (fun k : ℕ ↦
          fderiv ℝ ((fun x ↦ U_k k ((polytopeRadialHomeomorph P (by omega)).symm x)) ∘
            facetChartMap P (by omega) F) v)
        atTop (𝓝 (fderiv ℝ
          ((fun x ↦ χ ((polytopeRadialHomeomorph P (by omega)).symm x) * u x) ∘
            facetChartMap P (by omega) F) v)))

private theorem nonempty_smoothSphereMollificationPiece {d : ℕ} (P : ConvexPolytope d)
    (hd : 3 ≤ d) (v_pole : SmoothSphere d)
    {χ : SmoothSphere d → ℝ} (hχ : ContMDiff (𝓡 (d - 1)) 𝓘(ℝ) ∞ χ)
    {K_χ : Set (SmoothSphere d)} (hK_comp : IsCompact K_χ) (hK_pole : v_pole ∉ K_χ)
    (hχ_supp : ∀ q : SmoothSphere d, q ∉ K_χ → χ q = 0)
    {u : BoundaryPoint P → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u) :
    Nonempty (SmoothSphereMollificationPiece P hd χ u) := by
  let Ψ_P := polytopeRadialHomeomorph P (by omega)
  let u_χ : BoundaryPoint P → ℝ := fun x ↦ χ (Ψ_P.symm x) * u x
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  set e_v := stereographic' (d - 1) v_pole
  -- 1. Compact image `e_v '' K_χ ⊆ ball 0 R` for some `R ≥ 1`:
  have hK_compl : K_χ ⊆ ({v_pole}ᶜ : Set (SmoothSphere d)) :=
    fun q hq h ↦ hK_pole (mem_singleton_iff.mp h ▸ hq)
  have he_chart_md : ContMDiffOn (𝓡 (d - 1)) (𝓡 (d - 1)) ∞ e_v {v_pole}ᶜ := by
    have h := contMDiffOn_of_mem_maximalAtlas
      (TauCeti.stereographic'_mem_maximalAtlas (n := d - 1) (k := ∞) v_pole)
    rwa [stereographic'_source] at h
  have hcomp_img : IsCompact (e_v '' K_χ) :=
    hK_comp.image_of_continuousOn (he_chart_md.continuousOn.mono hK_compl)
  obtain ⟨R₀, hR₀⟩ := hcomp_img.isBounded.subset_ball (0 : Euc (d - 1))
  set R := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hK_img_ball : e_v '' K_χ ⊆ ball (0 : Euc (d - 1)) R :=
    hR₀.trans (ball_subset_ball (le_max_left _ _))
  -- 2. Pull back `u_χ` to `g : Euc (d - 1) → ℝ` and prove `LipschitzWith K_g g`:
  let χ_e : Euc (d - 1) → ℝ := fun y ↦ χ (e_v.symm y)
  let u_e : Euc (d - 1) → ℝ := fun y ↦ u (Ψ_P (e_v.symm y))
  let g : Euc (d - 1) → ℝ := fun y ↦ χ_e y * u_e y
  have hg_supp : ∀ y : Euc (d - 1), y ∉ ball (0 : Euc (d - 1)) R → g y = 0 := by
    intro y hy
    have hnotK : e_v.symm y ∉ K_χ := by
      intro hmem
      have hy_eq : e_v (e_v.symm y) = y := e_v.right_inv (by simp [e_v])
      exact hy (hK_img_ball ⟨e_v.symm y, hmem, hy_eq⟩)
    simp [g, χ_e, hχ_supp _ hnotK]
  have hχ_e_cd : ContDiff ℝ ∞ χ_e :=
    contMDiff_iff_contDiff.mp
      (hχ.comp (TauCeti.isSmoothEmbedding_stereographic'_symm v_pole).contMDiff)
  set B_R2 := closedBall (0 : Euc (d - 1)) (R + 2)
  obtain ⟨K_χe, hK_χe⟩ :=
    (hχ_e_cd.contDiffOn.of_le (by simp) : ContDiffOn ℝ 1 χ_e B_R2).exists_lipschitzOnWith
      one_ne_zero (convex_closedBall 0 (R + 2)) (isCompact_closedBall 0 (R + 2))
  have hcoe_st_cd : ContDiff ℝ 1
      (((↑) : SmoothSphere d → Euc ((d - 1) + 1)) ∘ e_v.symm) :=
    TauCeti.contDiff_coe_comp_stereographic'_symm v_pole (k := 1)
  obtain ⟨K_st, hK_st⟩ :=
    hcoe_st_cd.contDiffOn.exists_lipschitzOnWith
      one_ne_zero (convex_closedBall 0 (R + 2)) (isCompact_closedBall 0 (R + 2))
  obtain ⟨C_rad, hC_rad_pos, hC_rad⟩ := exists_chordal_lipschitz_polytopeRadialHomeomorph P hd
  let C_rad_nn : ℝ≥0 := ⟨C_rad, hC_rad_pos.le⟩
  set K_ue : ℝ≥0 := K * C_rad_nn * K_st
  have hu_e_lip : LipschitzOnWith K_ue u_e B_R2 := by
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    dsimp only [u_e]
    calc dist (u (Ψ_P (e_v.symm y₁))) (u (Ψ_P (e_v.symm y₂)))
        ≤ (K : ℝ) * dist (Ψ_P (e_v.symm y₁)) (Ψ_P (e_v.symm y₂)) := hu.dist_le_mul _ _
      _ ≤ (K : ℝ) * (C_rad * ‖(e_v.symm y₁).1 - (e_v.symm y₂).1‖) :=
          mul_le_mul_of_nonneg_left (hC_rad _ _) K.coe_nonneg
      _ ≤ (K : ℝ) * (C_rad * ((K_st : ℝ) * dist y₁ y₂)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC_rad_pos.le) K.coe_nonneg
          simpa [dist_eq_norm] using hK_st.dist_le_mul y₁ hy₁ y₂ hy₂
      _ = (K_ue : ℝ) * dist y₁ y₂ := by
          have hcoe_ue : (K_ue : ℝ) = (K : ℝ) * C_rad * (K_st : ℝ) := by
            dsimp only [K_ue, C_rad_nn]
            push_cast
            rfl
          rw [hcoe_ue]
          ring
  obtain ⟨M_χ0, hM_χ0⟩ := ((isCompact_closedBall (0 : Euc (d - 1)) (R + 2)).image
    hχ_e_cd.continuous.norm).bddAbove
  have hu_e_cont : Continuous u_e :=
    hu.continuous.comp (Ψ_P.continuous.comp
      (continuousOn_univ.mp (by simpa [e_v] using e_v.continuousOn_symm)))
  obtain ⟨M_u0, hM_u0⟩ := ((isCompact_closedBall (0 : Euc (d - 1)) (R + 2)).image
    hu_e_cont.norm).bddAbove
  set M_χ := max M_χ0 0
  set M_u := max M_u0 0
  have hM_χ_nn : 0 ≤ M_χ := le_max_right _ _
  have hM_u_nn : 0 ≤ M_u := le_max_right _ _
  set L_g : ℝ≥0 := ⟨(K_χe : ℝ) * M_u + M_χ * (K_ue : ℝ), by positivity⟩
  have hg_on : LipschitzOnWith L_g g B_R2 := by
    refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
    rw [Real.dist_eq]
    change |g y₁ - g y₂| ≤ ((K_χe : ℝ) * M_u + M_χ * (K_ue : ℝ)) * dist y₁ y₂
    have hsplit : g y₁ - g y₂ = (χ_e y₁ - χ_e y₂) * u_e y₁ + χ_e y₂ * (u_e y₁ - u_e y₂) := by
      dsimp only [g]; ring
    have hu₁_le : |u_e y₁| ≤ M_u := by
      rw [← Real.norm_eq_abs]; exact (hM_u0 ⟨y₁, hy₁, rfl⟩).trans (le_max_left _ _)
    have hχ₂_le : |χ_e y₂| ≤ M_χ := by
      rw [← Real.norm_eq_abs]; exact (hM_χ0 ⟨y₂, hy₂, rfl⟩).trans (le_max_left _ _)
    have hd_χ : |χ_e y₁ - χ_e y₂| ≤ (K_χe : ℝ) * dist y₁ y₂ := by
      simpa [Real.dist_eq] using hK_χe.dist_le_mul y₁ hy₁ y₂ hy₂
    have hd_u : |u_e y₁ - u_e y₂| ≤ (K_ue : ℝ) * dist y₁ y₂ := by
      simpa [Real.dist_eq] using hu_e_lip.dist_le_mul y₁ hy₁ y₂ hy₂
    calc |g y₁ - g y₂|
        ≤ |(χ_e y₁ - χ_e y₂) * u_e y₁| + |χ_e y₂ * (u_e y₁ - u_e y₂)| := by
            rw [hsplit]; exact abs_add_le _ _
      _ = |χ_e y₁ - χ_e y₂| * |u_e y₁| + |χ_e y₂| * |u_e y₁ - u_e y₂| := by
            rw [abs_mul, abs_mul]
      _ ≤ ((K_χe : ℝ) * dist y₁ y₂) * M_u + M_χ * ((K_ue : ℝ) * dist y₁ y₂) :=
            add_le_add (mul_le_mul hd_χ hu₁_le (abs_nonneg _) (by positivity))
              (mul_le_mul hχ₂_le hd_u (abs_nonneg _) hM_χ_nn)
      _ = ((K_χe : ℝ) * M_u + M_χ * (K_ue : ℝ)) * dist y₁ y₂ := by ring
  obtain ⟨K_g, hg_lip⟩ := exists_lipschitzWith_of_lipschitzOnWith_ball_support hR_pos hg_on hg_supp
  -- 3. Convolution mollifiers `ρ k` on `Euc (d - 1)`:
  let ρ : ℕ → ContDiffBump (0 : Euc (d - 1)) := fun k ↦
    ⟨1 / (2 * ((k : ℝ) + 1)), 1 / ((k : ℝ) + 1), by positivity, by
      have hk : 0 < (k : ℝ) + 1 := by positivity
      exact div_lt_div_of_pos_left one_pos hk (by linarith)⟩
  let g_k : ℕ → Euc (d - 1) → ℝ := fun k ↦
    (ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  have hg_k_cd : ∀ k : ℕ, ContDiff ℝ ∞ (g_k k) := fun k ↦
    (ρ k).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ k).contDiff_normed hg_lip.continuous.locallyIntegrable
  have hg_k_supp : ∀ (k : ℕ) {y : Euc (d - 1)},
      y ∉ closedBall (0 : Euc (d - 1)) (R + 1) → g_k k y = 0 := by
    intro k y₀ hy₀
    rw [mem_closedBall, dist_zero_right, not_le] at hy₀
    have hgy₀ : g y₀ = 0 := hg_supp y₀ (by rw [mem_ball, dist_zero_right, not_lt]; linarith)
    have hconst : ∀ z ∈ ball y₀ (ρ k).rOut, g z = g y₀ := by
      intro z hz
      rw [hgy₀]
      apply hg_supp
      rw [mem_ball, dist_zero_right, not_lt]
      rw [mem_ball, dist_eq_norm] at hz
      have hrOut_le : (ρ k).rOut ≤ 1 := by
        change 1 / ((k : ℝ) + 1) ≤ 1
        exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      have htri : ‖y₀‖ ≤ ‖y₀ - z‖ + ‖z‖ := by
        calc ‖y₀‖ = ‖(y₀ - z) + z‖ := by abel_nf
          _ ≤ ‖y₀ - z‖ + ‖z‖ := norm_add_le _ _
      rw [norm_sub_rev] at htri
      linarith
    exact ((ρ k).normed_convolution_eq_right hconst).trans hgy₀
  have hg_k_unif : ∀ (k : ℕ) (y : Euc (d - 1)),
      |g_k k y - g y| ≤ (K_g : ℝ) / ((k : ℝ) + 1) := by
    intro k y₀
    rw [← Real.dist_eq, div_eq_mul_one_div]
    refine (ρ k).dist_normed_convolution_le hg_lip.continuous.aestronglyMeasurable fun y hy ↦ ?_
    calc dist (g y) (g y₀) ≤ (K_g : ℝ) * dist y y₀ := hg_lip.dist_le_mul y y₀
      _ ≤ (K_g : ℝ) * (1 / ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (mem_ball.mp hy).le K_g.coe_nonneg
  have hg_k_fderiv_le : ∀ (k : ℕ) (y : Euc (d - 1)), ‖fderiv ℝ (g_k k) y‖ ≤ K_g := fun k y ↦
    ContinuousLinearMap.opNorm_le_bound _ K_g.coe_nonneg
      (hg_lip.norm_fderiv_normed_convolution_apply_le (ρ k) y)
  -- Almost-everywhere `fderiv` convergence on `Euc (d - 1)`:
  have hρ_out : Tendsto (fun k : ℕ ↦ (ρ k).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hρ_ratio : ∀ᶠ k : ℕ in atTop, (ρ k).rOut ≤ 2 * (ρ k).rIn :=
    Eventually.of_forall fun k ↦ by
      change 1 / ((k : ℝ) + 1) ≤ 2 * (1 / (2 * ((k : ℝ) + 1)))
      field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity]
      rfl
  let b_std : Fin (d - 1) → Euc (d - 1) := fun i ↦ EuclideanSpace.single i 1
  have hae_g_fderiv : ∀ᵐ y ∂(volume : Measure (Euc (d - 1))),
      DifferentiableAt ℝ g y ∧
      Tendsto (fun k : ℕ ↦ fderiv ℝ (g_k k) y) atTop (𝓝 (fderiv ℝ g y)) := by
    have hae_coord : ∀ᵐ y ∂(volume : Measure (Euc (d - 1))),
        ∀ i : Fin (d - 1),
          Tendsto (fun k : ℕ ↦ fderiv ℝ (g_k k) y (b_std i)) atTop
            (𝓝 (lineDeriv ℝ g y (b_std i))) :=
      ae_all_iff.mpr fun i ↦
        hg_lip.ae_tendsto_fderiv_normed_convolution_apply hρ_out hρ_ratio (b_std i)
    filter_upwards [hg_lip.ae_differentiableAt, hae_coord] with y hy_diff hy_coord
    refine ⟨hy_diff, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    have hsum0 : Tendsto
        (fun k : ℕ ↦ ∑ i : Fin (d - 1), |fderiv ℝ (g_k k) y (b_std i) - fderiv ℝ g y (b_std i)|)
        atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _i : Fin (d - 1), (0 : ℝ) by simp]
      refine tendsto_sum_finset fun i _ ↦ ?_
      have hi := hy_coord i
      rw [hy_diff.lineDeriv_eq_fderiv] at hi
      simpa only [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hi
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum0
    set L := fderiv ℝ (g_k k) y - fderiv ℝ g y
    refine ContinuousLinearMap.opNorm_le_bound L
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun w ↦ ?_
    have hw_sum : w = ∑ i : Fin (d - 1), w.ofLp i • b_std i := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin (d - 1)) ℝ).sum_repr w]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [EuclideanSpace.basisFun_apply]
      rfl
    have hLw : L w = ∑ i : Fin (d - 1), w.ofLp i * L (b_std i) := by
      conv_lhs => rw [hw_sum]
      simp [map_sum, map_smul, smul_eq_mul]
    rw [Real.norm_eq_abs, hLw]
    calc |∑ i : Fin (d - 1), w.ofLp i * L (b_std i)|
        ≤ ∑ i : Fin (d - 1), |w.ofLp i * L (b_std i)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin (d - 1), |L (b_std i)| * |w.ofLp i| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, mul_comm]
      _ ≤ ∑ i : Fin (d - 1), |L (b_std i)| * ‖w‖ := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w i
      _ = (∑ i : Fin (d - 1), |L (b_std i)|) * ‖w‖ := (Finset.sum_mul _ _ _).symm
  -- 4. Uniform bound on `‖fderiv ℝ Θ_v v‖` on `Ω_in = {v ∈ Ω_pole | Θ_v v ∈ ball 0 (R + 2)}`
  -- via ambient shell extension of `η_stereo (e_v q) • e_v q`:
  let η_st : ContDiffBump (0 : Euc (d - 1)) :=
    ⟨R + 2, R + 3, by linarith, by linarith⟩
  let E_st : SmoothSphere d → Euc (d - 1) := fun q ↦
    if q ≠ v_pole then η_st (e_v q) • e_v q else 0
  have he_symm_cont : Continuous e_v.symm :=
    continuousOn_univ.mp (by simpa [e_v] using e_v.continuousOn_symm)
  have hS3_comp : IsCompact (e_v.symm '' closedBall (0 : Euc (d - 1)) (R + 3)) :=
    (isCompact_closedBall 0 (R + 3)).image he_symm_cont
  have hv_not_S3 : v_pole ∉ e_v.symm '' closedBall (0 : Euc (d - 1)) (R + 3) := by
    rintro ⟨y, -, hy⟩
    have hm := e_v.map_target (show y ∈ e_v.target by simp [e_v])
    rw [hy] at hm
    simp [e_v] at hm
  have hE_st_cmd : ContMDiff (𝓡 (d - 1)) 𝓘(ℝ, Euc (d - 1)) ∞ E_st := by
    intro q₀
    by_cases hq₀ : q₀ = v_pole
    · refine (contMDiffAt_const (c := (0 : Euc (d - 1)))).congr_of_eventuallyEq ?_
      rw [hq₀]
      filter_upwards [hS3_comp.isClosed.isOpen_compl.mem_nhds hv_not_S3] with q hq
      dsimp only [E_st]
      by_cases hqv : q = v_pole
      · simp [hqv]
      · have hnot_cl : e_v q ∉ closedBall (0 : Euc (d - 1)) (R + 3) := fun hmem ↦
          hq ⟨e_v q, hmem, e_v.left_inv (by simpa [e_v] using hqv)⟩
        have hη0 : η_st (e_v q) = 0 := by
          apply η_st.zero_of_le_dist
          change R + 3 ≤ dist (e_v q) 0
          exact le_of_not_ge fun hle ↦ hnot_cl hle
        simp [hqv, hη0]
    · have hfn : ContMDiffAt (𝓡 (d - 1)) 𝓘(ℝ, Euc (d - 1)) ∞
          (fun q ↦ η_st (e_v q) • e_v q) q₀ :=
        (η_st.contDiff.smul contDiff_id).contMDiff.contMDiffAt.comp q₀
          (he_chart_md.contMDiffAt (isOpen_compl_singleton.mem_nhds hq₀))
      refine hfn.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hq₀] with q hq
      have hqv : q ≠ v_pole := hq
      simp [E_st, hqv]
  obtain ⟨W_Θ, hW_Θ_cd, hW_Θ_bdry⟩ := exists_ambient_shell_extension P hd hE_st_cmd
  obtain ⟨M_Θ0, hM_Θ0⟩ := ((isCompact_closedBall (boundaryCenter P)
    (2 * boundaryCircumradius P)).image (hW_Θ_cd.continuous_fderiv (by simp)).norm).bddAbove
  set M_Θ := max M_Θ0 1
  have hM_Θ_nn : 0 ≤ M_Θ := le_trans zero_le_one (le_max_right _ _)
  -- 5. Lift `g_k` to `U_k : ℕ → SmoothSphere d → ℝ`:
  let U_k : ℕ → SmoothSphere d → ℝ := fun k q ↦
    if q ≠ v_pole then g_k k (e_v q) else 0
  have hS1_comp : IsCompact (e_v.symm '' closedBall (0 : Euc (d - 1)) (R + 1)) :=
    (isCompact_closedBall 0 (R + 1)).image he_symm_cont
  have hv_not_S1 : v_pole ∉ e_v.symm '' closedBall (0 : Euc (d - 1)) (R + 1) := by
    rintro ⟨y, -, hy⟩
    have hm := e_v.map_target (show y ∈ e_v.target by simp [e_v])
    rw [hy] at hm
    simp [e_v] at hm
  have hU_k_zero_out : ∀ (k : ℕ) {q : SmoothSphere d},
      q ∉ e_v.symm '' closedBall (0 : Euc (d - 1)) (R + 1) → U_k k q = 0 := by
    intro k q hq
    dsimp only [U_k]
    by_cases hqv : q = v_pole
    · simp [hqv]
    · have hg0 : g_k k (e_v q) = 0 := hg_k_supp k fun hmem ↦
        hq ⟨e_v q, hmem, e_v.left_inv (by simpa [e_v] using hqv)⟩
      simp [hqv, hg0]
  have hU_k_cmd : ∀ k : ℕ, ContMDiff (𝓡 (d - 1)) 𝓘(ℝ) ∞ (U_k k) := by
    intro k q₀
    by_cases hq₀ : q₀ = v_pole
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      rw [hq₀]
      filter_upwards [hS1_comp.isClosed.isOpen_compl.mem_nhds hv_not_S1] with q hq
      exact hU_k_zero_out k hq
    · have hfn : ContMDiffAt (𝓡 (d - 1)) 𝓘(ℝ) ∞ (g_k k ∘ e_v) q₀ :=
        (hg_k_cd k).contMDiff.contMDiffAt.comp q₀
          (he_chart_md.contMDiffAt (isOpen_compl_singleton.mem_nhds hq₀))
      refine hfn.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hq₀] with q hq
      have hqv : q ≠ v_pole := hq
      simp [U_k, hqv]
  -- 6. Uniform convergence on `BoundaryPoint P`:
  have hU_k_unif : ∀ (k : ℕ) (x : BoundaryPoint P),
      |U_k k (Ψ_P.symm x) - u_χ x| ≤ (K_g : ℝ) / ((k : ℝ) + 1) := by
    intro k x
    set q := Ψ_P.symm x
    by_cases hqv : q = v_pole
    · have hχ0 : χ q = 0 := hχ_supp q (hqv ▸ hK_pole)
      have hU0 : U_k k q = 0 := by simp [U_k, hqv]
      dsimp only [u_χ]
      rw [hU0, hχ0, zero_mul, sub_self, abs_zero]
      exact div_nonneg K_g.coe_nonneg (by positivity)
    · have hleft : e_v.symm (e_v q) = q := e_v.left_inv (by simpa [e_v] using hqv)
      have hgx : g (e_v q) = u_χ x := by
        dsimp only [g, χ_e, u_e, u_χ]
        rw [hleft, Ψ_P.apply_symm_apply]
      have hUk : U_k k q = g_k k (e_v q) := by simp [U_k, hqv]
      rw [hUk, ← hgx]
      exact hg_k_unif k (e_v q)
  -- 7. Facet-by-facet derivative bound and a.e. convergence:
  refine ⟨⟨U_k, K_g, (K_g : ℝ) * M_Θ, K_g.coe_nonneg, mul_nonneg K_g.coe_nonneg hM_Θ_nn,
    hU_k_cmd, hU_k_unif, fun F hF ↦ ?_⟩⟩
  set A := facetAffineSpan P F
  set ψ_F := facetChartMap P hd1 F
  set Ω_F := facetInteriorDomain P F
  obtain ⟨hΩ_pole_open, hdiff_pole_null, hΘ_cd, hΘ_ae⟩ :=
    facet_stereographic_smooth_and_ae_pullback P hd F v_pole
  set Ω_pole : Set A.direction := {v ∈ Ω_F | Ψ_P.symm (ψ_F v) ≠ v_pole}
  set Θ_v : A.direction → Euc (d - 1) := fun v ↦ e_v (Ψ_P.symm (ψ_F v))
  have hmem_F_of_int : ∀ {w : A.direction}, w ∈ Ω_F → facetEmbed P F w ∈ F.carrier :=
    fun hw ↦ (interior_subset hw.1 : _ ∈ facetEmbed P F ⁻¹' F.carrier)
  have hcont_ψ_on : ContinuousOn ψ_F Ω_F := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun v₁ hv₁ v₂ hv₂ ↦ ?_).continuousOn
    rw [NNReal.coe_one, one_mul, dist_eq_norm]
    have hfr₁ : facetEmbed P F v₁ ∈ frontier P.carrier := F.subset_frontier (hmem_F_of_int hv₁)
    have hfr₂ : facetEmbed P F v₂ ∈ frontier P.carrier := F.subset_frontier (hmem_F_of_int hv₂)
    have hval₁ : (ψ_F v₁).val = facetEmbed P F v₁ := by
      dsimp only [ψ_F, facetChartMap]; rw [dite_eq_left hfr₁]
    have hval₂ : (ψ_F v₂).val = facetEmbed P F v₂ := by
      dsimp only [ψ_F, facetChartMap]; rw [dite_eq_left hfr₂]
    rw [facet_segment_boundaryDist_eq_norm P hd2 F
      (hval₁ ▸ hmem_F_of_int hv₁) (hval₂ ▸ hmem_F_of_int hv₂), hval₁, hval₂]
    change ‖((v₁ : Euc d) + _) - ((v₂ : Euc d) + _)‖ ≤ ‖v₁ - v₂‖
    rw [add_sub_add_right_eq_sub]
    exact le_rfl
  set Ω_in : Set A.direction := {v ∈ Ω_pole | Θ_v v ∈ ball (0 : Euc (d - 1)) (R + 2)}
  set Ω_out : Set A.direction :=
    {v ∈ Ω_F | Ψ_P.symm (ψ_F v) ∉ e_v.symm '' closedBall (0 : Euc (d - 1)) (R + 1)}
  have hΩ_in_open : IsOpen Ω_in :=
    hΘ_cd.continuousOn.isOpen_inter_preimage hΩ_pole_open isOpen_ball
  have hΩ_out_open : IsOpen Ω_out :=
    (Ψ_P.symm.continuous.comp_continuousOn hcont_ψ_on).isOpen_inter_preimage
      (isOpen_facetInteriorDomain P F) hS1_comp.isClosed.isOpen_compl
  have hcover_Ω : ∀ v ∈ Ω_F, v ∈ Ω_in ∨ v ∈ Ω_out := by
    intro v hv
    by_cases hqv : Ψ_P.symm (ψ_F v) = v_pole
    · exact Or.inr ⟨hv, hqv ▸ hv_not_S1⟩
    · by_cases hb : Θ_v v ∈ ball (0 : Euc (d - 1)) (R + 2)
      · exact Or.inl ⟨⟨hv, hqv⟩, hb⟩
      · refine Or.inr ⟨hv, ?_⟩
        rintro ⟨y, hy_cl, hy_eq⟩
        apply hb
        have hy_e : Θ_v v = y := by
          dsimp only [Θ_v]
          rw [← hy_eq, e_v.right_inv (by simp [e_v])]
        rw [hy_e]
        exact closedBall_subset_ball (by linarith) hy_cl
  -- Bound `‖fderiv ℝ Θ_v v‖ ≤ M_Θ` on `Ω_in`:
  have hΘ_fderiv_le : ∀ v ∈ Ω_in, ‖fderiv ℝ Θ_v v‖ ≤ M_Θ := by
    intro v₀ hv₀
    have hev_W : Θ_v =ᶠ[𝓝 v₀] W_Θ ∘ facetEmbed P F := by
      filter_upwards [hΩ_in_open.mem_nhds hv₀] with w hw
      have hfr_w : facetEmbed P F w ∈ frontier P.carrier :=
        F.subset_frontier (hmem_F_of_int hw.1.1)
      have hval_w : (ψ_F w).val = facetEmbed P F w := by
        dsimp only [ψ_F, facetChartMap]; rw [dite_eq_left hfr_w]
      dsimp only [Function.comp_apply]
      rw [← hval_w, hW_Θ_bdry (ψ_F w)]
      have hE_eq : E_st (Ψ_P.symm (ψ_F w)) = η_st (Θ_v w) • Θ_v w := by
        simp [E_st, Θ_v, hw.1.2]
      rw [hE_eq, η_st.one_of_mem_closedBall (ball_subset_closedBall hw.2), one_smul]
    have hhd_emb : HasFDerivAt (facetEmbed P F) A.direction.subtypeL v₀ :=
      A.direction.subtypeL.hasFDerivAt.add_const (facetBasepoint P F : Euc d)
    have hfd_eq : fderiv ℝ Θ_v v₀ =
        (fderiv ℝ W_Θ (facetEmbed P F v₀)).comp A.direction.subtypeL := by
      have hd_comp := ((hW_Θ_cd.differentiable (by simp))
        (facetEmbed P F v₀)).hasFDerivAt.comp v₀ hhd_emb
      exact (hd_comp.congr_of_eventuallyEq hev_W).fderiv
    have hz_ball : facetEmbed P F v₀ ∈
        closedBall (boundaryCenter P) (2 * boundaryCircumradius P) := by
      have hz_P : facetEmbed P F v₀ ∈ P.carrier :=
        P.isClosed.frontier_subset (F.subset_frontier (hmem_F_of_int hv₀.1.1))
      exact closedBall_subset_closedBall (by linarith [boundaryCircumradius_pos P])
        (carrier_subset_closedBall_circumradius P hz_P)
    have hW_le : ‖fderiv ℝ W_Θ (facetEmbed P F v₀)‖ ≤ M_Θ :=
      (hM_Θ0 ⟨facetEmbed P F v₀, hz_ball, rfl⟩).trans (le_max_left _ _)
    have hsub_le : ‖A.direction.subtypeL‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by simp
    rw [hfd_eq]
    calc ‖(fderiv ℝ W_Θ (facetEmbed P F v₀)).comp A.direction.subtypeL‖
        ≤ ‖fderiv ℝ W_Θ (facetEmbed P F v₀)‖ * ‖A.direction.subtypeL‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ M_Θ * 1 := mul_le_mul hW_le hsub_le
          (ContinuousLinearMap.opNorm_nonneg A.direction.subtypeL) hM_Θ_nn
      _ = M_Θ := mul_one _
  -- Local identities on `Ω_in` and `Ω_out`:
  have heq_on_in : ∀ w ∈ Ω_in,
      (∀ k : ℕ, U_k k (Ψ_P.symm (ψ_F w)) = g_k k (Θ_v w)) ∧
      u_χ (ψ_F w) = g (Θ_v w) := by
    intro w hw
    have hleft : e_v.symm (Θ_v w) = Ψ_P.symm (ψ_F w) :=
      e_v.left_inv (by simpa [e_v] using hw.1.2)
    refine ⟨fun k ↦ by simp [U_k, Θ_v, hw.1.2], ?_⟩
    dsimp only [g, χ_e, u_e, u_χ]
    rw [hleft, Ψ_P.apply_symm_apply]
  have heq_on_out : ∀ w ∈ Ω_out,
      (∀ k : ℕ, U_k k (Ψ_P.symm (ψ_F w)) = 0) ∧ u_χ (ψ_F w) = 0 := by
    intro w hw
    refine ⟨fun k ↦ hU_k_zero_out k hw.2, ?_⟩
    have hnot_K : Ψ_P.symm (ψ_F w) ∉ K_χ := by
      intro hmem
      apply hw.2
      have hqv : Ψ_P.symm (ψ_F w) ≠ v_pole := hK_compl hmem
      refine ⟨e_v (Ψ_P.symm (ψ_F w)), ?_, e_v.left_inv (by simpa [e_v] using hqv)⟩
      exact ball_subset_closedBall
        (ball_subset_ball (by linarith) (hK_img_ball ⟨_, hmem, rfl⟩))
    simp [u_χ, hχ_supp _ hnot_K]
  refine ⟨fun k v hv ↦ ?_, ?_⟩
  · rcases hcover_Ω v hv with hv_in | hv_out
    · have hev_k : ((fun x ↦ U_k k (Ψ_P.symm x)) ∘ ψ_F) =ᶠ[𝓝 v] g_k k ∘ Θ_v := by
        filter_upwards [hΩ_in_open.mem_nhds hv_in] with w hw
        exact (heq_on_in w hw).1 k
      have hΘ_diff : DifferentiableAt ℝ Θ_v v :=
        (hΘ_cd.contDiffAt (hΩ_pole_open.mem_nhds hv_in.1)).differentiableAt (by simp)
      have hhd : HasFDerivAt ((fun x ↦ U_k k (Ψ_P.symm x)) ∘ ψ_F)
          ((fderiv ℝ (g_k k) (Θ_v v)).comp (fderiv ℝ Θ_v v)) v :=
        ((((hg_k_cd k).differentiable (by simp)) (Θ_v v)).hasFDerivAt.comp v
          hΘ_diff.hasFDerivAt).congr_of_eventuallyEq hev_k
      refine ⟨hhd.differentiableAt, ?_⟩
      rw [hhd.fderiv]
      calc ‖(fderiv ℝ (g_k k) (Θ_v v)).comp (fderiv ℝ Θ_v v)‖
          ≤ ‖fderiv ℝ (g_k k) (Θ_v v)‖ * ‖fderiv ℝ Θ_v v‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (K_g : ℝ) * M_Θ :=
            mul_le_mul (hg_k_fderiv_le k (Θ_v v)) (hΘ_fderiv_le v hv_in)
              (norm_nonneg (fderiv ℝ Θ_v v)) K_g.coe_nonneg
    · have hev0 : ((fun x ↦ U_k k (Ψ_P.symm x)) ∘ ψ_F) =ᶠ[𝓝 v] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hΩ_out_open.mem_nhds hv_out] with w hw
        exact (heq_on_out w hw).1 k
      have hhd : HasFDerivAt ((fun x ↦ U_k k (Ψ_P.symm x)) ∘ ψ_F) 0 v :=
        (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) v).congr_of_eventuallyEq hev0
      refine ⟨hhd.differentiableAt, ?_⟩
      rw [hhd.fderiv, ContinuousLinearMap.opNorm_zero]
      exact mul_nonneg K_g.coe_nonneg hM_Θ_nn
  · filter_upwards [hΘ_ae hae_g_fderiv] with v hv_ae hv
    rcases hcover_Ω v hv with hv_in | hv_out
    · obtain ⟨hg_diff_v, hg_lim_v⟩ := hv_ae hv_in.1
      have hΘ_diff : DifferentiableAt ℝ Θ_v v :=
        (hΘ_cd.contDiffAt (hΩ_pole_open.mem_nhds hv_in.1)).differentiableAt (by simp)
      have hev_u : (u_χ ∘ ψ_F) =ᶠ[𝓝 v] g ∘ Θ_v := by
        filter_upwards [hΩ_in_open.mem_nhds hv_in] with w hw
        exact (heq_on_in w hw).2
      have hhd_u : HasFDerivAt (u_χ ∘ ψ_F)
          ((fderiv ℝ g (Θ_v v)).comp (fderiv ℝ Θ_v v)) v :=
        (hg_diff_v.hasFDerivAt.comp v hΘ_diff.hasFDerivAt).congr_of_eventuallyEq hev_u
      refine ⟨hhd_u.differentiableAt, ?_⟩
      change Tendsto (fun k : ℕ ↦ fderiv ℝ ((fun x ↦ U_k k (Ψ_P.symm x)) ∘ ψ_F) v)
        atTop (𝓝 (fderiv ℝ (u_χ ∘ ψ_F) v))
      rw [hhd_u.fderiv]
      have hfd_k_eq : ∀ k : ℕ, fderiv ℝ ((fun x ↦ U_k k (Ψ_P.symm x)) ∘ ψ_F) v =
          (fderiv ℝ (g_k k) (Θ_v v)).comp (fderiv ℝ Θ_v v) := by
        intro k
        have hev_k : ((fun x ↦ U_k k (Ψ_P.symm x)) ∘ ψ_F) =ᶠ[𝓝 v] g_k k ∘ Θ_v := by
          filter_upwards [hΩ_in_open.mem_nhds hv_in] with w hw
          exact (heq_on_in w hw).1 k
        exact (((((hg_k_cd k).differentiable (by simp)) (Θ_v v)).hasFDerivAt.comp v
          hΘ_diff.hasFDerivAt).congr_of_eventuallyEq hev_k).fderiv
      simp_rw [hfd_k_eq]
      exact (((ContinuousLinearMap.compL ℝ A.direction (Euc (d - 1)) ℝ).flip
        (fderiv ℝ Θ_v v)).continuous.tendsto (fderiv ℝ g (Θ_v v))).comp hg_lim_v
    · have hev_u0 : (u_χ ∘ ψ_F) =ᶠ[𝓝 v] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hΩ_out_open.mem_nhds hv_out] with w hw
        exact (heq_on_out w hw).2
      have hhd_u0 : HasFDerivAt (u_χ ∘ ψ_F) 0 v :=
        (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) v).congr_of_eventuallyEq hev_u0
      refine ⟨hhd_u0.differentiableAt, ?_⟩
      change Tendsto (fun k : ℕ ↦ fderiv ℝ ((fun x ↦ U_k k (Ψ_P.symm x)) ∘ ψ_F) v)
        atTop (𝓝 (fderiv ℝ (u_χ ∘ ψ_F) v))
      rw [hhd_u0.fderiv]
      have hfd_k0 : ∀ k : ℕ, fderiv ℝ ((fun x ↦ U_k k (Ψ_P.symm x)) ∘ ψ_F) v = 0 := by
        intro k
        have hev_k0 : ((fun x ↦ U_k k (Ψ_P.symm x)) ∘ ψ_F) =ᶠ[𝓝 v] fun _ ↦ (0 : ℝ) := by
          filter_upwards [hΩ_out_open.mem_nhds hv_out] with w hw
          exact (heq_on_out w hw).1 k
        exact ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) v).congr_of_eventuallyEq hev_k0).fderiv
      simp_rw [hfd_k0]
      exact tendsto_const_nhds

private theorem single_facet_mollified_dirichlet_tendsto_and_ofReal {d : ℕ}
    (P : ConvexPolytope d) (hd : 3 ≤ d) {χ₁ χ₂ : SmoothSphere d → ℝ}
    (hχ_sum : ∀ q : SmoothSphere d, χ₁ q + χ₂ q = 1)
    {u : BoundaryPoint P → ℝ}
    (mp₁ : SmoothSphereMollificationPiece P hd χ₁ u)
    (mp₂ : SmoothSphereMollificationPiece P hd χ₂ u)
    {W_k : ℕ → Euc d → ℝ} (hW_k_cd : ∀ k : ℕ, ContDiff ℝ ∞ (W_k k))
    (hW_k_bdry : ∀ (k : ℕ) (x : BoundaryPoint P),
      W_k k x.val = mp₁.U_k k ((polytopeRadialHomeomorph P (by omega)).symm x) +
        mp₂.U_k k ((polytopeRadialHomeomorph P (by omega)).symm x))
    {F : P.Facet} (hF : F ∈ P.facets) :
    Tendsto (fun k : ℕ ↦
        ∫ v in facetInteriorDomain P F,
          ‖fderiv ℝ ((fun x : BoundaryPoint P ↦ W_k k x.val) ∘
            facetChartMap P (by omega) F) v‖ ^ 2 ∂volume)
      atTop
      (𝓝 (∫ v in facetInteriorDomain P F,
          ‖fderiv ℝ (u ∘ facetChartMap P (by omega) F) v‖ ^ 2 ∂volume)) ∧
    ∫⁻ v in facetInteriorDomain P F,
        ‖fderiv ℝ (u ∘ facetChartMap P (by omega) F) v‖ₑ ^ 2 ∂volume =
      ENNReal.ofReal (∫ v in facetInteriorDomain P F,
        ‖fderiv ℝ (u ∘ facetChartMap P (by omega) F) v‖ ^ 2 ∂volume) := by
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  let A := facetAffineSpan P F
  have : Nonempty A := ⟨facetBasepoint P F⟩
  let Ψ_P := polytopeRadialHomeomorph P hd2
  let ψ_F := facetChartMap P hd1 F
  let Ω_F := facetInteriorDomain P F
  let u_k : ℕ → BoundaryPoint P → ℝ := fun k x ↦ W_k k x.val
  obtain ⟨hU₁_bd, hU₁_ae⟩ := mp₁.facet_prop F hF
  obtain ⟨hU₂_bd, hU₂_ae⟩ := mp₂.facet_prop F hF
  have himg_F : BoundaryPoint.val '' facetSet P F = F.carrier := by
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ⟨⟨y, F.subset_frontier hy⟩, hy, rfl⟩⟩
  have hdim_A : Module.finrank ℝ A.direction = d - 1 := by
    rw [show A.direction = (affineSpan ℝ F.carrier).direction from rfl, direction_affineSpan]
    have := F.finrank_add_one; omega
  have hvol_lt : (volume : Measure A.direction) Ω_F < ⊤ := by
    have hsub : Ω_F ⊆ facetEmbed P F ⁻¹' F.carrier :=
      fun v hv ↦ (interior_subset hv.1 : _ ∈ facetEmbed P F ⁻¹' F.carrier)
    refine (measure_mono hsub).trans_lt ?_
    have hvadd := AffineSubspace.volume_preimage_coe_vadd A (facetBasepoint P F) F.carrier
    have hinter : F.carrier ∩ (A : Set (Euc d)) = F.carrier :=
      inter_eq_left.mpr (subset_affineSpan ℝ F.carrier)
    rw [hinter, hdim_A] at hvadd
    rw [show facetEmbed P F ⁻¹' F.carrier =
        (fun v : A.direction ↦ (v +ᵥ facetBasepoint P F : Euc d)) ⁻¹' F.carrier from rfl,
      hvadd, ← himg_F, ← boundaryHausdorffMeasure_facet_subset_eq_euc P hd2 F subset_rfl]
    exact (measure_mono (subset_univ _)).trans_lt (boundaryArea_lt_top P hd2)
  have : Fact ((volume : Measure A.direction) Ω_F < ⊤) := ⟨hvol_lt⟩
  have hfn_k : ∀ k : ℕ, u_k k ∘ ψ_F =
      ((fun x ↦ mp₁.U_k k (Ψ_P.symm x)) ∘ ψ_F) + ((fun x ↦ mp₂.U_k k (Ψ_P.symm x)) ∘ ψ_F) :=
    fun k ↦ funext fun v ↦ hW_k_bdry k (ψ_F v)
  have hfn_u : u ∘ ψ_F =
      ((fun x ↦ χ₁ (Ψ_P.symm x) * u x) ∘ ψ_F) + ((fun x ↦ χ₂ (Ψ_P.symm x) * u x) ∘ ψ_F) := by
    ext v
    simp only [Pi.add_apply, Function.comp_apply]
    calc u (ψ_F v) = (χ₁ (Ψ_P.symm (ψ_F v)) + χ₂ (Ψ_P.symm (ψ_F v))) * u (ψ_F v) := by
          rw [hχ_sum, one_mul]
      _ = χ₁ (Ψ_P.symm (ψ_F v)) * u (ψ_F v) + χ₂ (Ψ_P.symm (ψ_F v)) * u (ψ_F v) := add_mul _ _ _
  have hmeas_k : ∀ k : ℕ, AEStronglyMeasurable
      (fun v ↦ ‖fderiv ℝ (u_k k ∘ ψ_F) v‖ ^ 2) (volume.restrict Ω_F) := by
    intro k
    have hev_emb : ∀ v ∈ Ω_F, (u_k k ∘ ψ_F) =ᶠ[𝓝 v] W_k k ∘ facetEmbed P F := by
      intro v hv
      filter_upwards [(isOpen_facetInteriorDomain P F).mem_nhds hv] with w hw
      have hfr : facetEmbed P F w ∈ frontier P.carrier :=
        F.subset_frontier (interior_subset hw.1 : _ ∈ facetEmbed P F ⁻¹' F.carrier)
      dsimp only [u_k, ψ_F, facetChartMap, Function.comp_apply]
      rw [dite_eq_left hfr]
    have hW_emb_cd : ContDiff ℝ ∞ (W_k k ∘ facetEmbed P F) :=
      (hW_k_cd k).comp (A.direction.subtypeL.contDiff.add contDiff_const)
    have hgrad_W : Continuous (fun v : A.direction ↦ ∇ (W_k k) (facetEmbed P F v)) :=
      ((hW_k_cd k).continuous_gradient (by simp)).comp
        (A.direction.subtypeL.continuous.add continuous_const)
    have hcont_W :
        Continuous (fun v : A.direction ↦ ‖fderiv ℝ (W_k k ∘ facetEmbed P F) v‖ ^ 2) := by
      simp_rw [norm_fderiv_comp_facetEmbed_sq P hd2 (hW_k_cd k) F]
      exact (hgrad_W.norm.pow 2).sub ((continuous_const.inner hgrad_W).pow 2)
    refine hcont_W.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem (isOpen_facetInteriorDomain P F).measurableSet] with v hv
    have hfd_eq : fderiv ℝ (u_k k ∘ ψ_F) v = fderiv ℝ (W_k k ∘ facetEmbed P F) v :=
      (((hW_emb_cd.differentiable (by simp) v).hasFDerivAt).congr_of_eventuallyEq
        (hev_emb v hv)).fderiv
    rw [hfd_eq]
  have hdom_k : ∀ k : ℕ, ∀ᵐ v ∂(volume.restrict Ω_F),
      ‖‖fderiv ℝ (u_k k ∘ ψ_F) v‖ ^ 2‖ ≤ (mp₁.M_grad + mp₂.M_grad) ^ 2 := by
    intro k
    filter_upwards [ae_restrict_mem (isOpen_facetInteriorDomain P F).measurableSet] with v hv
    obtain ⟨hd₁, hle₁⟩ := hU₁_bd k v hv
    obtain ⟨hd₂, hle₂⟩ := hU₂_bd k v hv
    set D₁ : A.direction →L[ℝ] ℝ := fderiv ℝ ((fun x ↦ mp₁.U_k k (Ψ_P.symm x)) ∘ ψ_F) v
    set D₂ : A.direction →L[ℝ] ℝ := fderiv ℝ ((fun x ↦ mp₂.U_k k (Ψ_P.symm x)) ∘ ψ_F) v
    have hfk : fderiv ℝ (u_k k ∘ ψ_F) v = D₁ + D₂ := by
      rw [hfn_k k]; exact fderiv_add hd₁ hd₂
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hfk]
    have hsum_le : ‖D₁ + D₂‖ ≤ mp₁.M_grad + mp₂.M_grad :=
      (norm_add_le D₁ D₂).trans (add_le_add hle₁ hle₂)
    exact pow_le_pow_left₀ (norm_nonneg (D₁ + D₂)) hsum_le 2
  have hae_lim : ∀ᵐ v ∂(volume.restrict Ω_F),
      Tendsto (fun k : ℕ ↦ ‖fderiv ℝ (u_k k ∘ ψ_F) v‖ ^ 2)
        atTop (𝓝 (‖fderiv ℝ (u ∘ ψ_F) v‖ ^ 2)) := by
    rw [ae_restrict_iff' (isOpen_facetInteriorDomain P F).measurableSet]
    filter_upwards [hU₁_ae, hU₂_ae] with v hv₁ hv₂ hv
    obtain ⟨hdu₁, hlim₁⟩ := hv₁ hv
    obtain ⟨hdu₂, hlim₂⟩ := hv₂ hv
    have hfd_u : fderiv ℝ (u ∘ ψ_F) v =
        fderiv ℝ ((fun x ↦ χ₁ (Ψ_P.symm x) * u x) ∘ ψ_F) v +
          fderiv ℝ ((fun x ↦ χ₂ (Ψ_P.symm x) * u x) ∘ ψ_F) v := by
      rw [hfn_u]; exact fderiv_add hdu₁ hdu₂
    have hfd_k : ∀ k : ℕ, fderiv ℝ (u_k k ∘ ψ_F) v =
        fderiv ℝ ((fun x ↦ mp₁.U_k k (Ψ_P.symm x)) ∘ ψ_F) v +
          fderiv ℝ ((fun x ↦ mp₂.U_k k (Ψ_P.symm x)) ∘ ψ_F) v := fun k ↦ by
      rw [hfn_k k]; exact fderiv_add (hU₁_bd k v hv).1 (hU₂_bd k v hv).1
    have hlim_sum : Tendsto (fun k : ℕ ↦ fderiv ℝ (u_k k ∘ ψ_F) v)
        atTop (𝓝 (fderiv ℝ (u ∘ ψ_F) v)) := by
      simp_rw [hfd_k, hfd_u]
      exact hlim₁.add hlim₂
    let b_A := stdOrthonormalBasis ℝ A.direction
    have hsum_A : Tendsto (fun k : ℕ ↦ ∑ i, |fderiv ℝ (u_k k ∘ ψ_F) v (b_A i) -
        fderiv ℝ (u ∘ ψ_F) v (b_A i)|) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ _i : Fin (Module.finrank ℝ A.direction), (0 : ℝ) by simp]
      refine tendsto_sum_finset fun i _ ↦ ?_
      have hi : Tendsto (fun k : ℕ ↦ fderiv ℝ (u_k k ∘ ψ_F) v (b_A i))
          atTop (𝓝 (fderiv ℝ (u ∘ ψ_F) v (b_A i))) :=
        ((ContinuousLinearMap.apply ℝ ℝ (b_A i)).continuous.tendsto _).comp hlim_sum
      simpa only [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hi
    have hlim_norm : Tendsto (fun k : ℕ ↦ ‖fderiv ℝ (u_k k ∘ ψ_F) v‖)
        atTop (𝓝 ‖fderiv ℝ (u ∘ ψ_F) v‖) := by
      refine tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum_A)
      set Lk : A.direction →L[ℝ] ℝ := fderiv ℝ (u_k k ∘ ψ_F) v
      set Lu : A.direction →L[ℝ] ℝ := fderiv ℝ (u ∘ ψ_F) v
      rw [Real.norm_eq_abs]
      refine (abs_norm_sub_norm_le Lk Lu).trans ?_
      refine ContinuousLinearMap.opNorm_le_bound (Lk - Lu)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun w ↦ ?_
      have hLw : (Lk - Lu) w = ∑ i, (b_A.repr w).ofLp i * (Lk - Lu) (b_A i) := by
        conv_lhs => rw [← b_A.sum_repr w]
        simp [map_sum, map_smul, smul_eq_mul]
      rw [Real.norm_eq_abs, hLw]
      calc |∑ i, (b_A.repr w).ofLp i * (Lk - Lu) (b_A i)|
          ≤ ∑ i, |(b_A.repr w).ofLp i * (Lk - Lu) (b_A i)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, |(Lk - Lu) (b_A i)| * |(b_A.repr w).ofLp i| :=
            Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, mul_comm]
        _ ≤ ∑ i, |(Lk - Lu) (b_A i)| * ‖w‖ := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have h1 : |(b_A.repr w).ofLp i| ≤ ‖b_A.repr w‖ := by
              simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (b_A.repr w) i
            rwa [b_A.repr.norm_map] at h1
        _ = (∑ i, |Lk (b_A i) - Lu (b_A i)|) * ‖w‖ := by
            rw [← Finset.sum_mul]
            rfl
    exact ((continuous_pow 2 : Continuous fun r : ℝ ↦ r ^ 2).tendsto _).comp hlim_norm
  refine ⟨tendsto_integral_of_dominated_convergence (fun _ ↦ (mp₁.M_grad + mp₂.M_grad) ^ 2)
    hmeas_k (integrable_const _) hdom_k hae_lim, ?_⟩
  have haesm_u : AEStronglyMeasurable (fun v ↦ ‖fderiv ℝ (u ∘ ψ_F) v‖ ^ 2)
      (volume.restrict Ω_F) :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas_k hae_lim
  have hint_u : IntegrableOn (fun v ↦ ‖fderiv ℝ (u ∘ ψ_F) v‖ ^ 2) Ω_F volume := by
    refine Integrable.mono' (integrable_const ((mp₁.M_grad + mp₂.M_grad) ^ 2)) haesm_u ?_
    filter_upwards [ae_all_iff.mpr hdom_k, hae_lim] with v hv_dom hv_lim
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine le_of_tendsto' hv_lim fun k ↦ ?_
    have hk := hv_dom k
    rwa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hk
  rw [ofReal_integral_eq_lintegral_ofReal hint_u (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun v ↦ ?_
  rw [← _root_.ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

/-- **Sharp `π^2 / D_{∂P}^2` Poincaré Inequality on Polytope Boundaries (`LipschitzWith` form)**:
for every full-dimensional compact convex `d`-polytope `P` (`3 ≤ d`) and every `K`-Lipschitz
function `u : BoundaryPoint P → ℝ`, setting `ū := ∫ x, u x ∂(boundaryMeasure P)`,
`(π^2 / (boundaryDiam P)^2) * ∫ (u - ū)^2 dμ_P ≤ ∫ (localLipschitzConstant u x)^2 dμ_P`. -/
theorem thm_boundary_poincare_pi_sq_of_lipschitzWith {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {K : ℝ≥0} {u : BoundaryPoint P → ℝ} (hu : LipschitzWith K u) :
    Real.pi ^ 2 / (boundaryDiam P) ^ 2 *
        ∫ x, (u x - ∫ y, u y ∂(boundaryMeasure P)) ^ 2 ∂(boundaryMeasure P) ≤
      ∫ x, ((TauCeti.localLipschitzConstant u x).toReal) ^ 2 ∂(boundaryMeasure P) := by
  have hd2 : 2 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  have : IsProbabilityMeasure (boundaryMeasure P) := isProbabilityMeasure_boundaryMeasure P hd2
  set Ψ_P := polytopeRadialHomeomorph P hd2
  set μ_P := boundaryMeasure P
  -- 1. Two-chart antipodal smooth partition of unity `χ₁ + χ₂ = 1` on `SmoothSphere d`:
  let v₀ : SmoothSphere d := defaultSmoothSphere d hd1
  let b_cut : ContDiffBump (-1 : ℝ) := ⟨1, 3 / 2, one_pos, by norm_num⟩
  let χ₁ : SmoothSphere d → ℝ := fun q ↦ b_cut ⟪v₀.1, q.1⟫
  let χ₂ : SmoothSphere d → ℝ := fun q ↦ 1 - χ₁ q
  have hχ₁_cmd : ContMDiff (𝓡 (d - 1)) 𝓘(ℝ) ∞ χ₁ :=
    (b_cut.contDiff.comp (innerSL ℝ v₀.1).contDiff).contMDiff.comp
      (contMDiff_coe_sphere (n := d - 1) (m := ∞))
  have hχ₂_cmd : ContMDiff (𝓡 (d - 1)) 𝓘(ℝ) ∞ χ₂ := contMDiff_const.sub hχ₁_cmd
  let K₁ : Set (SmoothSphere d) := {q : SmoothSphere d | ⟪v₀.1, q.1⟫ ≤ 3 / 4}
  let K₂ : Set (SmoothSphere d) := {q : SmoothSphere d | -1 / 4 ≤ ⟪v₀.1, q.1⟫}
  have hK₁_comp : IsCompact K₁ :=
    (isClosed_le (continuous_const.inner continuous_subtype_val) continuous_const).isCompact
  have hK₂_comp : IsCompact K₂ :=
    (isClosed_le continuous_const (continuous_const.inner continuous_subtype_val)).isCompact
  have hv₀_norm : ‖v₀.1‖ = 1 := by simp
  have hv₀_not_K₁ : v₀ ∉ K₁ := by
    change ¬ (⟪v₀.1, v₀.1⟫ ≤ 3 / 4)
    rw [real_inner_self_eq_norm_sq, hv₀_norm]
    norm_num
  have hneg_v₀_not_K₂ : -v₀ ∉ K₂ := by
    change ¬ (-1 / 4 ≤ ⟪v₀.1, (-v₀).1⟫)
    have hcoe_neg : (-v₀).1 = -v₀.1 := rfl
    rw [hcoe_neg, inner_neg_right, real_inner_self_eq_norm_sq, hv₀_norm]
    norm_num
  have hχ₁_supp : ∀ q : SmoothSphere d, q ∉ K₁ → χ₁ q = 0 := by
    intro q hq
    change ¬ (⟪v₀.1, q.1⟫ ≤ 3 / 4) at hq
    apply b_cut.zero_of_le_dist
    rw [Real.dist_eq]
    have hge : 3 / 2 ≤ |⟪v₀.1, q.1⟫ - (-1)| := by
      have hpos : 0 ≤ ⟪v₀.1, q.1⟫ - (-1) := by linarith
      rw [abs_of_nonneg hpos]
      linarith
    exact hge
  have hχ₂_supp : ∀ q : SmoothSphere d, q ∉ K₂ → χ₂ q = 0 := by
    intro q hq
    change ¬ (-1 / 4 ≤ ⟪v₀.1, q.1⟫) at hq
    have hq_norm : ‖q.1‖ = 1 := by simp
    have hcs : -1 ≤ ⟪v₀.1, q.1⟫ := by
      have habs : |⟪v₀.1, q.1⟫| ≤ 1 := by
        calc |⟪v₀.1, q.1⟫| ≤ ‖v₀.1‖ * ‖q.1‖ := abs_real_inner_le_norm _ _
          _ = 1 := by rw [hv₀_norm, hq_norm, mul_one]
      linarith [neg_abs_le ⟪v₀.1, q.1⟫, habs]
    have hb1 : b_cut ⟪v₀.1, q.1⟫ = 1 := by
      apply b_cut.one_of_mem_closedBall
      rw [mem_closedBall, Real.dist_eq, abs_of_nonneg (by linarith)]
      change ⟪v₀.1, q.1⟫ - (-1) ≤ 1
      linarith
    simp [χ₂, χ₁, hb1]
  -- 2. Apply `nonempty_smoothSphereMollificationPiece` to `(v₀, χ₁)` and `(-v₀, χ₂)`:
  obtain ⟨mp₁⟩ :=
    nonempty_smoothSphereMollificationPiece P hd v₀ hχ₁_cmd hK₁_comp hv₀_not_K₁ hχ₁_supp hu
  obtain ⟨mp₂⟩ :=
    nonempty_smoothSphereMollificationPiece P hd (-v₀) hχ₂_cmd hK₂_comp hneg_v₀_not_K₂
      hχ₂_supp hu
  let C₁ := mp₁.C_unif
  let C₂ := mp₂.C_unif
  have hC₁_nn := mp₁.C_unif_nn
  have hC₂_nn := mp₂.C_unif_nn
  let U_k : ℕ → SmoothSphere d → ℝ := fun k q ↦ mp₁.U_k k q + mp₂.U_k k q
  have hU_k_cmd : ∀ k : ℕ, ContMDiff (𝓡 (d - 1)) 𝓘(ℝ) ∞ (U_k k) :=
    fun k ↦ (mp₁.U_k_cmd k).add (mp₂.U_k_cmd k)
  choose W_k hW_k_cd hW_k_bdry using fun k ↦ exists_ambient_shell_extension P hd (hU_k_cmd k)
  let u_k : ℕ → BoundaryPoint P → ℝ := fun k x ↦ W_k k x.val
  have hu_k_unif : ∀ (k : ℕ) (x : BoundaryPoint P),
      |u_k k x - u x| ≤ (C₁ + C₂) / ((k : ℝ) + 1) := by
    intro k x
    have hsplit : u_k k x - u x =
        (mp₁.U_k k (Ψ_P.symm x) - χ₁ (Ψ_P.symm x) * u x) +
        (mp₂.U_k k (Ψ_P.symm x) - χ₂ (Ψ_P.symm x) * u x) := by
      change W_k k x.val - u x = _
      rw [hW_k_bdry k x]
      dsimp only [U_k, χ₂]
      ring
    rw [hsplit, add_div]
    exact (abs_add_le _ _).trans (add_le_add (mp₁.U_k_unif k x) (mp₂.U_k_unif k x))
  -- 3. Variance convergence `∫ (u_k - ū_k)^2 dμ_P → ∫ (u - ū)^2 dμ_P` as `k → ∞`:
  obtain ⟨M_u0, hM_u0⟩ := (isCompact_univ.image hu.continuous.norm).bddAbove
  set M_u := max M_u0 0 + C₁ + C₂
  have hM_u_nn : 0 ≤ M_u := by dsimp [M_u]; positivity
  have hu_abs_le : ∀ x : BoundaryPoint P, |u x| ≤ max M_u0 0 := fun x ↦ by
    rw [← Real.norm_eq_abs]
    exact (hM_u0 ⟨x, mem_univ x, rfl⟩).trans (le_max_left _ _)
  have hu_k_abs_le : ∀ (k : ℕ) (x : BoundaryPoint P), |u_k k x| ≤ M_u := by
    intro k x
    have h1 := hu_k_unif k x
    have h2 : (C₁ + C₂) / ((k : ℝ) + 1) ≤ C₁ + C₂ :=
      div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have htri : |u_k k x| - |u x| ≤ |u_k k x - u x| := abs_sub_abs_le_abs_sub _ _
    have h3 := hu_abs_le x
    dsimp only [M_u]
    linarith
  have hu_k_cont : ∀ k : ℕ, Continuous (u_k k) := fun k ↦
    (hW_k_cd k).continuous.comp (BoundaryPoint.lipschitzWith_one_val P).continuous
  have hdiv_tendsto0 : Tendsto (fun k : ℕ ↦ (C₁ + C₂) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
    have h0 := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (C₁ + C₂)
    rw [mul_zero] at h0
    exact h0.congr fun k ↦ (div_eq_mul_one_div _ _).symm
  have hmean_tendsto : Tendsto (fun k : ℕ ↦ ∫ x, u_k k x ∂μ_P) atTop (𝓝 (∫ x, u x ∂μ_P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M_u)
      (fun k ↦ (hu_k_cont k).aestronglyMeasurable) (integrable_const M_u)
      (fun k ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact hu_k_abs_le k x) ?_
    refine Eventually.of_forall fun x ↦ tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by rw [Real.norm_eq_abs]; exact hu_k_unif k x) hdiv_tendsto0
  have hvar_tendsto : Tendsto
      (fun k : ℕ ↦ Real.pi ^ 2 / (boundaryDiam P) ^ 2 *
        ∫ x, (u_k k x - ∫ y, u_k k y ∂μ_P) ^ 2 ∂μ_P)
      atTop
      (𝓝 (Real.pi ^ 2 / (boundaryDiam P) ^ 2 *
        ∫ x, (u x - ∫ y, u y ∂μ_P) ^ 2 ∂μ_P)) := by
    refine Tendsto.const_mul _ ?_
    set M_tot := (2 * M_u) ^ 2
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M_tot)
      (fun k ↦ (((hu_k_cont k).sub continuous_const).pow 2).aestronglyMeasurable)
      (integrable_const M_tot)
      (fun k ↦ Eventually.of_forall fun x ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      have hm_le : |∫ y, u_k k y ∂μ_P| ≤ M_u := by
        calc |∫ y, u_k k y ∂μ_P|
            = ‖∫ y, u_k k y ∂μ_P‖ := (Real.norm_eq_abs _).symm
          _ ≤ M_u * μ_P.real univ :=
              norm_integral_le_of_norm_le_const
                (Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hu_k_abs_le k y)
          _ = M_u := by
              rw [Measure.real_def]
              dsimp only [μ_P]
              rw [measure_univ, ENNReal.toReal_one, mul_one]
      calc |u_k k x - ∫ y, u_k k y ∂μ_P|
          ≤ |u_k k x| + |∫ y, u_k k y ∂μ_P| := abs_sub _ _
        _ ≤ 2 * M_u := by linarith [hu_k_abs_le k x, hm_le]
    · refine Eventually.of_forall fun x ↦ ?_
      have hpt : Tendsto (fun k : ℕ ↦ u_k k x) atTop (𝓝 (u x)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        exact squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun k ↦ by rw [Real.norm_eq_abs]; exact hu_k_unif k x) hdiv_tendsto0
      exact (hpt.sub hmean_tendsto).pow 2
  -- 4. Facet-by-facet Dirichlet convergence and `ofReal` identity:
  have hχ_sum : ∀ q : SmoothSphere d, χ₁ q + χ₂ q = 1 := fun q ↦ by dsimp [χ₂]; ring
  have hfac_both := fun {F : P.Facet} (hF : F ∈ P.facets) ↦
    single_facet_mollified_dirichlet_tendsto_and_ofReal P hd hχ_sum mp₁ mp₂ hW_k_cd hW_k_bdry hF
  have hrhs_tendsto : Tendsto
      (fun k : ℕ ↦ (boundaryArea P).toReal⁻¹ *
        ∑ F ∈ P.facets,
          ∫ v in facetInteriorDomain P F,
            ‖fderiv ℝ (u_k k ∘ facetChartMap P hd1 F) v‖ ^ 2 ∂volume)
      atTop
      (𝓝 ((boundaryArea P).toReal⁻¹ *
        ∑ F ∈ P.facets,
          ∫ v in facetInteriorDomain P F,
            ‖fderiv ℝ (u ∘ facetChartMap P hd1 F) v‖ ^ 2 ∂volume)) :=
    (tendsto_sum_finset fun F hF ↦ (hfac_both hF).1).const_mul _
  -- 5. Pass `k → ∞` in `boundary_poincare_pi_sq_of_ambient_contDiff`:
  have hpoin_sum : Real.pi ^ 2 / (boundaryDiam P) ^ 2 *
      ∫ x, (u x - ∫ y, u y ∂μ_P) ^ 2 ∂μ_P ≤
      (boundaryArea P).toReal⁻¹ *
        ∑ F ∈ P.facets,
          ∫ v in facetInteriorDomain P F,
            ‖fderiv ℝ (u ∘ facetChartMap P hd1 F) v‖ ^ 2 ∂volume :=
    le_of_tendsto_of_tendsto hvar_tendsto hrhs_tendsto
      (Eventually.of_forall fun k ↦ boundary_poincare_pi_sq_of_ambient_contDiff P hd (hW_k_cd k))
  -- 6. Identify the facet-sum Dirichlet form with `∫ (localLipschitzConstant u x).toReal ^ 2 dμ_P`
  -- via `boundary_lintegral_localLipschitzConstant_sq_eq_sum_facets`:
  refine hpoin_sum.trans_eq ?_
  have hslope_le : ∀ x : BoundaryPoint P, TauCeti.localLipschitzConstant u x ≤ K :=
    fun x ↦ hu.localLipschitzConstant_le x
  have hslope_ne_top : ∀ x : BoundaryPoint P, TauCeti.localLipschitzConstant u x ≠ ⊤ :=
    fun x ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top (hslope_le x)
  have hslope_int : Integrable
      (fun x ↦ ((TauCeti.localLipschitzConstant u x).toReal) ^ 2) μ_P := by
    refine Integrable.mono' (integrable_const ((K : ℝ) ^ 2))
      ((hu.continuous.measurable_localLipschitzConstant.ennreal_toReal).pow_const
        2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ 2
    exact (ENNReal.toReal_le_toReal (hslope_ne_top x) ENNReal.coe_ne_top).mpr (hslope_le x)
  have hlhs_lint : ENNReal.ofReal
      (∫ x, ((TauCeti.localLipschitzConstant u x).toReal) ^ 2 ∂μ_P) =
      ∫⁻ x, TauCeti.localLipschitzConstant u x ^ 2 ∂μ_P := by
    rw [ofReal_integral_eq_lintegral_ofReal hslope_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hslope_ne_top x)]
  have hfac_id := boundary_lintegral_localLipschitzConstant_sq_eq_sum_facets P hd2 hu
  have hmul2 := congrArg (fun z : ℝ≥0∞ ↦ z * 2) hfac_id
  simp only [ENNReal.div_mul_cancel two_ne_zero (by norm_num)] at hmul2
  have hfac_ofReal : ∀ F ∈ P.facets,
      ∫⁻ v in facetInteriorDomain P F,
        ‖fderiv ℝ (u ∘ facetChartMap P hd1 F) v‖ₑ ^ 2 ∂volume =
      ENNReal.ofReal
        (∫ v in facetInteriorDomain P F,
          ‖fderiv ℝ (u ∘ facetChartMap P hd1 F) v‖ ^ 2 ∂volume) :=
    fun F hF ↦ (hfac_both hF).2
  have hA_pos : 0 < (boundaryArea P).toReal :=
    ENNReal.toReal_pos (boundaryArea_pos P hd2).ne' (boundaryArea_lt_top P hd2).ne
  have hA_inv : (boundaryArea P)⁻¹ = ENNReal.ofReal (boundaryArea P).toReal⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hA_pos, ENNReal.ofReal_toReal (boundaryArea_lt_top P hd2).ne]
  have hrhs_lint : ENNReal.ofReal
      ((boundaryArea P).toReal⁻¹ *
        ∑ F ∈ P.facets,
          ∫ v in facetInteriorDomain P F,
            ‖fderiv ℝ (u ∘ facetChartMap P hd1 F) v‖ ^ 2 ∂volume) =
      (boundaryArea P)⁻¹ *
        ∑ F ∈ P.facets,
          ∫⁻ v in facetInteriorDomain P F,
            ‖fderiv ℝ (u ∘ facetChartMap P hd1 F) v‖ₑ ^ 2 ∂volume := by
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hA_pos.le), ← hA_inv,
      ENNReal.ofReal_sum_of_nonneg fun F _ ↦ integral_nonneg fun _ ↦ sq_nonneg _]
    congr 1
    exact Finset.sum_congr rfl fun F hF ↦ (hfac_ofReal F hF).symm
  have h_ofReal_eq : ENNReal.ofReal
      ((boundaryArea P).toReal⁻¹ *
        ∑ F ∈ P.facets,
          ∫ v in facetInteriorDomain P F,
            ‖fderiv ℝ (u ∘ facetChartMap P hd1 F) v‖ ^ 2 ∂volume) =
      ENNReal.ofReal (∫ x, ((TauCeti.localLipschitzConstant u x).toReal) ^ 2 ∂μ_P) :=
    hrhs_lint.trans (hmul2.symm.trans hlhs_lint.symm)
  exact (ENNReal.ofReal_eq_ofReal_iff
    (mul_nonneg (inv_nonneg.mpr hA_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))
    (integral_nonneg fun _ ↦ sq_nonneg _)).mp h_ofReal_eq

/-- **Sharp $\pi^2 / D_{\partial P}^2$ Poincaré Inequality on Polytope Boundaries
(`thm_boundary_poincare_pi_sq`, `M3.4`)**:
for every full-dimensional compact convex `d`-polytope `P` (`3 ≤ d`) and every Lipschitz function
`u : BoundaryPoint P → ℝ` (`∃ K, LipschitzWith K u`), setting
`ū := ∫ x, u x ∂(boundaryMeasure P)`,
$$\frac{\pi^2}{D_{\partial P}^2} \int_{\partial P} (u - \bar{u})^2 \, d\mu_{\partial P}
  \le \int_{\partial P} (\operatorname{lip} u)^2 \, d\mu_{\partial P}.$$ -/
theorem thm_boundary_poincare_pi_sq {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {u : BoundaryPoint P → ℝ} (hu : ∃ K : ℝ≥0, LipschitzWith K u) :
    Real.pi ^ 2 / (boundaryDiam P) ^ 2 *
        ∫ x, (u x - ∫ y, u y ∂(boundaryMeasure P)) ^ 2 ∂(boundaryMeasure P) ≤
      ∫ x, ((TauCeti.localLipschitzConstant u x).toReal) ^ 2 ∂(boundaryMeasure P) := by
  obtain ⟨K, hK⟩ := hu
  exact thm_boundary_poincare_pi_sq_of_lipschitzWith P hd hK

/-- **Zero-Mean Sharp $\pi^2 / D_{\partial P}^2$ Poincaré Inequality on Polytope Boundaries**:
when `∫ x, u x ∂(boundaryMeasure P) = 0`,
`(π^2 / (boundaryDiam P)^2) * ∫ u^2 dμ_P ≤ ∫ (localLipschitzConstant u x)^2 dμ_P`. -/
theorem thm_boundary_poincare_pi_sq_zero_mean {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {u : BoundaryPoint P → ℝ} (hu : ∃ K : ℝ≥0, LipschitzWith K u)
    (hmean : ∫ x, u x ∂(boundaryMeasure P) = 0) :
    Real.pi ^ 2 / (boundaryDiam P) ^ 2 * ∫ x, (u x) ^ 2 ∂(boundaryMeasure P) ≤
      ∫ x, ((TauCeti.localLipschitzConstant u x).toReal) ^ 2 ∂(boundaryMeasure P) := by
  have h := thm_boundary_poincare_pi_sq P hd hu
  simpa only [hmean, sub_zero] using h

/-- **`ENNReal` / `lintegral` Form of `thm_boundary_poincare_pi_sq`**:
matching `boundary_lintegral_localLipschitzConstant_sq_eq_sum_facets` and `cheegerEnergy`. -/
theorem thm_boundary_poincare_pi_sq_lintegral {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {u : BoundaryPoint P → ℝ} (hu : ∃ K : ℝ≥0, LipschitzWith K u) :
    ENNReal.ofReal
        (Real.pi ^ 2 / (boundaryDiam P) ^ 2 *
          ∫ x, (u x - ∫ y, u y ∂(boundaryMeasure P)) ^ 2 ∂(boundaryMeasure P)) ≤
      ∫⁻ x, TauCeti.localLipschitzConstant u x ^ 2 ∂(boundaryMeasure P) := by
  obtain ⟨K, hK⟩ := hu
  have hpoin := ENNReal.ofReal_le_ofReal (thm_boundary_poincare_pi_sq_of_lipschitzWith P hd hK)
  refine hpoin.trans_eq ?_
  have hslope_le : ∀ x : BoundaryPoint P, TauCeti.localLipschitzConstant u x ≤ K :=
    fun x ↦ hK.localLipschitzConstant_le x
  have hslope_ne_top : ∀ x : BoundaryPoint P, TauCeti.localLipschitzConstant u x ≠ ⊤ :=
    fun x ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top (hslope_le x)
  have hslope_int : Integrable
      (fun x ↦ ((TauCeti.localLipschitzConstant u x).toReal) ^ 2) (boundaryMeasure P) := by
    refine Integrable.mono' (integrable_const ((K : ℝ) ^ 2))
      ((hK.continuous.measurable_localLipschitzConstant.ennreal_toReal).pow_const
        2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ 2
    exact (ENNReal.toReal_le_toReal (hslope_ne_top x) ENNReal.coe_ne_top).mpr (hslope_le x)
  rw [ofReal_integral_eq_lintegral_ofReal hslope_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  refine lintegral_congr fun x ↦ ?_
  rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hslope_ne_top x)]

end StereographicMollificationAndPoincare

end RoughRicciPolytopes

end
