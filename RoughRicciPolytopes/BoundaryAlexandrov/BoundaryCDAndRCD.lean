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

public import RoughRicciPolytopes.BoundaryAlexandrov.SmoothHypersurfaceCD
public import TauCeti.MeasureTheory.Function.CheegerEnergy.Basic
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.Nonbranching
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.LowerSemicontinuous
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# Continuum `CD(0, d - 1)` and `RCD(0, d - 1)` on Polytope Boundaries (`M3b`)

This module completes Wave 2b (`M3b`) of `MISSION_DIRECTIVE_AlexPolyGraph_2026.md`
(Theorem `thm:boundary-alexandrov-cd` of `RoughRicciAlexPolyGraph-2026.tex`, §2.3):

1. **Smooth-to-Polyhedral Limit ($\beta \to \infty$) for `CD(0, d - 1)` and `CD(0, ∞)`**:
   Passing $\beta_k = \beta_0(P) + k + 1 \to \infty$ from `SmoothBoundaryMMS P hd β_k hβ_k` to
   `BoundaryPolytopeMMS P` via uniform intrinsic metric convergence
   (`abs_smoothDist_sub_boundaryDist_le`), $L^1(S^{d-1})$ probability-density convergence
   (`tendsto_l1_smoothProbDensity_polytopeProbDensity`), compactness of
   `TauCeti.WassersteinSpace 2 (BoundaryPoint P)`, uniform `2 ^ (d - 1)` density tail
   preservation, and variational Young-inequality lower semicontinuity of Rényi entropies at
   $K = 0$ ($\tau_{0, N'}^{(s)}(\theta) = s$), we prove unconditionally:
   * `thm_boundary_curvatureDimension_zero`:
     `(BoundaryPolytopeMMS P).CurvatureDimension 0 ((d : ℝ) - 1)` for every `3 ≤ d`.
   * `thm_boundary_curvatureDimensionInfinity_zero`:
     `(BoundaryPolytopeMMS P).CurvatureDimensionInfinity 0` for every `3 ≤ d`.

2. **Facet-Sum Euclidean Dirichlet Form & Infinitesimal Hilbertianity (`RCD(0, d - 1)`)**:
   Identifying `½ ∫ |D u|² dμ` for every Lipschitz `u : BoundaryPoint P → ℝ` with the facet-sum
   Euclidean Sobolev Dirichlet quadratic form via Rademacher's theorem on open facet interiors
   and the Fréchet–Riesz dual isometry, we prove the parallelogram law
   `InfinitesimallyHilbertian (BoundaryPolytopeMMS P)` (`boundary_infinitesimallyHilbertian`),
   hence `thm_boundary_rcd_zero` and the bundled Theorem 2.2 (`thm_boundary_alexandrov_cd`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Metric Topology
open scoped ENNReal NNReal BigOperators RealInnerProductSpace unitInterval Function Manifold

namespace RoughRicciPolytopes

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### 1. Infinitesimal Hilbertianity and Synthetic `RCD` Definitions -/

/-- A metric-measure space `M` is **infinitesimally Hilbertian** (Ambrosio–Gigli–Savaré 2014)
when its Cheeger energy `TauCeti.cheegerEnergy M.reference` satisfies the parallelogram law on
`Lp ℝ 2 M.reference`. -/
def InfinitesimallyHilbertian {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [BorelSpace X]
    (M : TauCeti.MetricMeasureSpace X) : Prop :=
  ∀ f g : Lp ℝ 2 M.reference,
    TauCeti.cheegerEnergy M.reference (f + g) +
      TauCeti.cheegerEnergy M.reference (f - g) =
    2 * TauCeti.cheegerEnergy M.reference f +
      2 * TauCeti.cheegerEnergy M.reference g

/-- Dimensionless Riemannian curvature-dimension condition `RCD(K, ∞)`:
`M.CurvatureDimensionInfinity K` together with `InfinitesimallyHilbertian M`. -/
def RCDInfinity {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [BorelSpace X]
    (M : TauCeti.MetricMeasureSpace X) (K : ℝ) : Prop :=
  M.CurvatureDimensionInfinity K ∧ InfinitesimallyHilbertian M

/-- Finite-dimensional Riemannian curvature-dimension condition `RCD(K, N)`:
`M.CurvatureDimension K N` together with `InfinitesimallyHilbertian M`. -/
def RCD {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [BorelSpace X]
    (M : TauCeti.MetricMeasureSpace X) (K N : ℝ) : Prop :=
  M.CurvatureDimension K N ∧ InfinitesimallyHilbertian M

/-! ### 2. Compactness of `P₂(X)` on Compact Spaces & Asymptotic Arzelà–Ascoli -/

section WassersteinCompactnessAndDiagonal

/-- On a compact Polish metric space `X`, every probability measure has finite `p`-moment. -/
private theorem hasFiniteMoment_of_compactSpace {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (p : ℝ≥0∞) (hp0 : p ≠ 0) (hp : p ≠ ∞)
    (ν : ProbabilityMeasure X) :
    TauCeti.HasFiniteMoment p (ν : Measure X) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exfalso
    have h1 : (ν : Measure X) Set.univ = 1 := measure_univ
    rw [Set.univ_eq_empty_iff.mpr hX, measure_empty] at h1
    exact zero_ne_one h1
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top hp0 hp x₀]
  obtain ⟨R₀, hR₀⟩ := (isCompact_univ (X := X)).isBounded.subset_closedBall x₀
  set R : ℝ≥0 := ⟨max R₀ 0 + 1, by positivity⟩
  have hlt : ∀ y : X, ¬ (R ≤ nndist x₀ y) := fun y hle ↦ by
    have hy : dist y x₀ ≤ R₀ := mem_closedBall.mp (hR₀ (mem_univ y))
    have hnd : (nndist x₀ y : ℝ) = dist y x₀ := by rw [coe_nndist, dist_comm]
    have hR_le : (R : ℝ) ≤ dist y x₀ := hnd ▸ NNReal.coe_le_coe.mpr hle
    have hR_gt : R₀ < (R : ℝ) := by
      change R₀ < max R₀ 0 + 1
      linarith [le_max_left R₀ 0]
    linarith
  have hempty : {y : X | R < nndist x₀ y} = ∅ :=
    eq_empty_of_forall_notMem fun y hy ↦ hlt y (le_of_lt hy)
  have hbound := TauCeti.lintegral_edist_rpow_le_add (q := p.toReal) ENNReal.toReal_nonneg
    (ν : Measure X) x₀ R
  rw [hempty, Measure.restrict_empty, lintegral_zero_measure, add_zero] at hbound
  exact ne_top_of_le_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.coe_ne_top) hbound

section
open TauCeti.WassersteinSpace

/-- On a nonempty compact Polish metric space `X`, the quadratic Wasserstein space
`TauCeti.WassersteinSpace 2 X` is compact in the `W₂` metric topology. -/
private theorem isCompact_univ_wassersteinSpace_two {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] :
    IsCompact (Set.univ : Set (TauCeti.WassersteinSpace 2 X)) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hiff := isCompact_iff_isClosed_isTightMeasureSet_and_exists_setLIntegral_edist_rpow_le
    (X := X) (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ ∞) x₀ (S := Set.univ)
  rw [hiff]
  refine ⟨isClosed_univ, ?_, ?_⟩
  · rw [MeasureTheory.isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    refine ⟨Set.univ, isCompact_univ, ?_⟩
    rintro _ ⟨μ, -, rfl⟩
    simp [hε.le]
  · intro ε _
    obtain ⟨R₀, hR₀⟩ := (isCompact_univ (X := X)).isBounded.subset_closedBall x₀
    let R : ℝ≥0 := ⟨max R₀ 0 + 1, by positivity⟩
    have hlt : ∀ y : X, nndist x₀ y < R := fun y ↦ by
      rw [← NNReal.coe_lt_coe, coe_nndist, dist_comm]
      have hy : dist y x₀ ≤ R₀ := mem_closedBall.mp (hR₀ (mem_univ y))
      change dist y x₀ < max R₀ 0 + 1
      linarith [le_max_left R₀ 0]
    refine ⟨R, fun μ _ ↦ ?_⟩
    have hempty : {y : X | R ≤ nndist x₀ y} = ∅ :=
      eq_empty_of_forall_notMem fun y hy ↦ (not_le_of_gt (hlt y)) hy
    rw [hempty]
    simp

end

/-- **Asymptotic Arzelà–Ascoli Extraction on `unitInterval`**:
given a sequence of curves `γ_seq : ℕ → unitInterval → W` into a compact metric space `W` satisfying
`dist (γ_seq k s) (γ_seq k t) ≤ |(s : ℝ) - (t : ℝ)| * C + δ k` with `δ k → 0`, some subsequence
`ψ : ℕ → ℕ` converges pointwise at **every** `t : unitInterval` to a `C`-Lipschitz curve
`γ_I : unitInterval → W`. -/
private theorem exists_subseq_pointwise_tendsto_of_asymp_lipschitz {W : Type*} [MetricSpace W]
    [CompactSpace W] (γ_seq : ℕ → unitInterval → W) {C : ℝ} (hC : 0 ≤ C) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0))
    (hlip : ∀ (k : ℕ) (s t : unitInterval),
      dist (γ_seq k s) (γ_seq k t) ≤ |(s : ℝ) - (t : ℝ)| * C + δ k) :
    ∃ (ψ : ℕ → ℕ) (γ_I : unitInterval → W),
      StrictMono ψ ∧
      (∀ t : unitInterval, Tendsto (fun n ↦ γ_seq (ψ n) t) atTop (𝓝 (γ_I t))) ∧
      (∀ s t : unitInterval, dist (γ_I s) (γ_I t) ≤ |(s : ℝ) - (t : ℝ)| * C) := by
  let dseq : ℕ → unitInterval := TopologicalSpace.denseSeq unitInterval
  have hdense : DenseRange dseq := TopologicalSpace.denseRange_denseSeq unitInterval
  obtain ⟨g_dense, -, ψ, hψ, hlim_pi⟩ :=
    (isCompact_univ (X := ℕ → W)).tendsto_subseq (x := fun k m ↦ γ_seq k (dseq m))
      (fun _ ↦ mem_univ _)
  have hlim_m : ∀ m : ℕ, Tendsto (fun n ↦ γ_seq (ψ n) (dseq m)) atTop (𝓝 (g_dense m)) :=
    tendsto_pi_nhds.mp hlim_pi
  have hδ_sub : Tendsto (fun n ↦ δ (ψ n)) atTop (𝓝 0) := hδ.comp hψ.tendsto_atTop
  have hcauchy : ∀ t : unitInterval, CauchySeq (fun n ↦ γ_seq (ψ n) t) := by
    intro t
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let r : ℝ := ε / (8 * (C + 1))
    have hr : 0 < r := by positivity
    have hrC : r * C < ε / 4 := by
      have h1 : r * (C + 1) = ε / 8 := by
        dsimp only [r]
        field_simp [show (C + 1 : ℝ) ≠ 0 by linarith]
      nlinarith
    obtain ⟨m, hm⟩ := Metric.denseRange_iff.mp hdense t r hr
    have hm_abs : |(t : ℝ) - (dseq m : ℝ)| < r := by
      simpa [Subtype.dist_eq, Real.dist_eq] using hm
    have hc_m : CauchySeq (fun n ↦ γ_seq (ψ n) (dseq m)) := (hlim_m m).cauchySeq
    obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.mp hc_m (ε / 4) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hδ_sub (ε / 8) (by positivity)
    refine ⟨max N₁ N₂, fun n₁ hn₁ n₂ hn₂ ↦ ?_⟩
    have hd1 : δ (ψ n₁) < ε / 8 := by
      have := hN₂ n₁ ((le_max_right N₁ N₂).trans hn₁)
      rw [Real.dist_eq, sub_zero] at this
      exact (le_abs_self _).trans_lt this
    have hd2 : δ (ψ n₂) < ε / 8 := by
      have := hN₂ n₂ ((le_max_right N₁ N₂).trans hn₂)
      rw [Real.dist_eq, sub_zero] at this
      exact (le_abs_self _).trans_lt this
    have hb1 : dist (γ_seq (ψ n₁) t) (γ_seq (ψ n₁) (dseq m)) < 3 * ε / 8 := by
      calc dist (γ_seq (ψ n₁) t) (γ_seq (ψ n₁) (dseq m))
          ≤ |(t : ℝ) - (dseq m : ℝ)| * C + δ (ψ n₁) := hlip (ψ n₁) t (dseq m)
        _ ≤ r * C + δ (ψ n₁) :=
            add_le_add (mul_le_mul_of_nonneg_right hm_abs.le hC) le_rfl
        _ < ε / 4 + ε / 8 := add_lt_add hrC hd1
        _ = 3 * ε / 8 := by ring
    have hb2 : dist (γ_seq (ψ n₂) (dseq m)) (γ_seq (ψ n₂) t) < 3 * ε / 8 := by
      rw [dist_comm]
      calc dist (γ_seq (ψ n₂) t) (γ_seq (ψ n₂) (dseq m))
          ≤ |(t : ℝ) - (dseq m : ℝ)| * C + δ (ψ n₂) := hlip (ψ n₂) t (dseq m)
        _ ≤ r * C + δ (ψ n₂) :=
            add_le_add (mul_le_mul_of_nonneg_right hm_abs.le hC) le_rfl
        _ < ε / 4 + ε / 8 := add_lt_add hrC hd2
        _ = 3 * ε / 8 := by ring
    have hmid : dist (γ_seq (ψ n₁) (dseq m)) (γ_seq (ψ n₂) (dseq m)) < ε / 4 :=
      hN₁ n₁ ((le_max_left N₁ N₂).trans hn₁) n₂ ((le_max_left N₁ N₂).trans hn₂)
    calc dist (γ_seq (ψ n₁) t) (γ_seq (ψ n₂) t)
        ≤ dist (γ_seq (ψ n₁) t) (γ_seq (ψ n₁) (dseq m)) +
            dist (γ_seq (ψ n₁) (dseq m)) (γ_seq (ψ n₂) (dseq m)) +
            dist (γ_seq (ψ n₂) (dseq m)) (γ_seq (ψ n₂) t) := dist_triangle4 _ _ _ _
      _ < 3 * ε / 8 + ε / 4 + 3 * ε / 8 := add_lt_add (add_lt_add hb1 hmid) hb2
      _ = ε := by ring
  choose γ_I hγ_I using fun t ↦ cauchySeq_tendsto_of_complete (hcauchy t)
  refine ⟨ψ, γ_I, hψ, hγ_I, fun s t ↦ ?_⟩
  have hdist_lim : Tendsto (fun n ↦ dist (γ_seq (ψ n) s) (γ_seq (ψ n) t)) atTop
      (𝓝 (dist (γ_I s) (γ_I t))) :=
    (hγ_I s).dist (hγ_I t)
  have hrhs_lim : Tendsto (fun n ↦ |(s : ℝ) - (t : ℝ)| * C + δ (ψ n)) atTop
      (𝓝 (|(s : ℝ) - (t : ℝ)| * C)) := by
    simpa using tendsto_const_nhds.add hδ_sub
  exact le_of_tendsto_of_tendsto hdist_lim hrhs_lim
    (Eventually.of_forall fun n ↦ hlip (ψ n) s t)

end WassersteinCompactnessAndDiagonal

/-! ### 3. Spherical Rényi Representation, Hölder Reference Stability & Variational LSC -/

section RenyiLimitHelpers

/-- Pointwise strictly positive lower bound on `polytopeJacobian P hd u` across all of
`SmoothSphere d` (including codimension-2 ridges). -/
private theorem polytopeJacobian_ge_lower_bound {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d)
    (u : SmoothSphere d) :
    boundaryInradius P ^ d / boundaryCircumradius P ≤ polytopeJacobian P hd u := by
  classical
  have hd1 : 1 ≤ d := Nat.one_le_of_lt hd
  obtain ⟨F, hF, huF⟩ := Set.mem_iUnion₂.mp
    (P.frontier_eq_biUnion_facets ▸ (polytopeRadialHomeomorph P hd u).2)
  have hr_ge := boundaryInradius_le_polytopeRadius P hd1 u
  have hb_le := facetSupport_le_boundaryCircumradius P F
  have hb_pos := facetSupport_pos P F
  have hr_in := boundaryInradius_pos P
  have hlow : boundaryInradius P ^ d / boundaryCircumradius P ≤
      polytopeRadius P hd1 u ^ d / facetSupport P F :=
    calc boundaryInradius P ^ d / boundaryCircumradius P
        ≤ boundaryInradius P ^ d / facetSupport P F :=
          div_le_div_of_nonneg_left (pow_nonneg hr_in.le d) hb_pos hb_le
      _ ≤ polytopeRadius P hd1 u ^ d / facetSupport P F :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hr_in.le hr_ge d) hb_pos.le
  refine hlow.trans ?_
  unfold polytopeJacobian
  have hterm : (if (polytopeRadialHomeomorph P hd u).val ∈ F.carrier then
      polytopeRadius P hd1 u ^ d / facetSupport P F else 0) =
      polytopeRadius P hd1 u ^ d / facetSupport P F :=
    ite_eq_left huF
  rw [← hterm]
  exact Finset.le_sup' (f := fun G : P.Facet ↦
    if (polytopeRadialHomeomorph P hd u).val ∈ G.carrier then
      polytopeRadius P hd1 u ^ d / facetSupport P G else 0) hF

/-- Pointwise strictly positive lower bound on `polytopeProbDensity P hd u` across all of
`SmoothSphere d`. -/
private def polytopeProbDensityMin {d : ℕ} (P : ConvexPolytope d) : ℝ :=
  (boundaryArea P).toReal⁻¹ * (boundaryInradius P ^ d / boundaryCircumradius P)

private theorem polytopeProbDensityMin_pos {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d) :
    0 < polytopeProbDensityMin P := by
  have hA_pos : 0 < (boundaryArea P).toReal :=
    ENNReal.toReal_pos (boundaryArea_pos P hd).ne' (boundaryArea_lt_top P hd).ne
  have := boundaryInradius_pos P
  have := boundaryCircumradius_pos P
  unfold polytopeProbDensityMin
  positivity

private theorem polytopeProbDensityMin_le {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d)
    (u : SmoothSphere d) :
    polytopeProbDensityMin P ≤ polytopeProbDensity P hd u := by
  have hA_pos : 0 < (boundaryArea P).toReal :=
    ENNReal.toReal_pos (boundaryArea_pos P hd).ne' (boundaryArea_lt_top P hd).ne
  unfold polytopeProbDensityMin polytopeProbDensity
  exact mul_le_mul_of_nonneg_left (polytopeJacobian_ge_lower_bound P hd u)
    (inv_nonneg.mpr hA_pos.le)

private theorem polytopeProbDensity_pos {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d)
    (u : SmoothSphere d) :
    0 < polytopeProbDensity P hd u :=
  lt_of_lt_of_le (polytopeProbDensityMin_pos P hd) (polytopeProbDensityMin_le P hd u)

private theorem measurable_polytopeProbDensity {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d) :
    Measurable (polytopeProbDensity P hd) :=
  measurable_const.mul (measurable_polytopeJacobian P hd)

private theorem smoothProbDensity_pos {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) (u : SmoothSphere d) :
    0 < smoothProbDensity P hd β hβ u :=
  mul_pos (inv_pos.mpr (smoothArea_pos P hd β hβ))
    (smoothJacobian_pos P (by omega) hβ u)

private theorem measurable_smoothProbDensity {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) :
    Measurable (smoothProbDensity P hd β hβ) :=
  measurable_const.mul (continuous_smoothJacobian P (by omega) hβ).measurable

/-- Given `e : α ≃ᵐ β`, a finite reference `m : Measure α`, a strictly positive measurable weight
`p : α → ℝ` with finite weighted measure `m_p = m.withDensity (ENNReal.ofReal ∘ p)`, and a finite
measure `μ ≪ m` on `α`, the Rényi entropy `S_{N'}(μ.map e | m_p.map e)` (`1 < N'`) equals
`-∫⁻ u, μ.rnDeriv m u ^ (1 - N'⁻¹) * ENNReal.ofReal (p u) ^ (N'⁻¹) ∂m`. -/
private theorem renyiEntropy_map_withDensity_pos {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (e : α ≃ᵐ β) {m μ : Measure α} [IsFiniteMeasure m] [IsFiniteMeasure μ]
    (hac : μ ≪ m) {p : α → ℝ} (hp_meas : Measurable p) (hp_pos : ∀ u, 0 < p u)
    (hm_p : IsFiniteMeasure (m.withDensity fun u ↦ ENNReal.ofReal (p u)))
    {N' : ℝ} (hN' : 1 < N') :
    TauCeti.renyiEntropy N'
      ((m.withDensity fun u ↦ ENNReal.ofReal (p u)).map e) (μ.map e) =
      -((∫⁻ u, μ.rnDeriv m u ^ (1 - N'⁻¹) * ENNReal.ofReal (p u) ^ (N'⁻¹) ∂m : ℝ≥0∞) : EReal) := by
  have hN'0 : 0 < N' := one_pos.trans hN'
  set m_p := m.withDensity fun u ↦ ENNReal.ofReal (p u)
  have : IsFiniteMeasure (m_p.map e) := by
    have := hm_p
    infer_instance
  let f_α : α → ℝ≥0∞ := fun u ↦ μ.rnDeriv m u * (ENNReal.ofReal (p u))⁻¹
  let f_β : β → ℝ≥0∞ := fun y ↦ f_α (e.symm y)
  have hf_α_meas : Measurable f_α :=
    (Measure.measurable_rnDeriv μ m).mul hp_meas.ennreal_ofReal.inv
  have hf_β_meas : Measurable f_β := hf_α_meas.comp e.symm.measurable
  have hμ_eq_mp : μ = m_p.withDensity f_α := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ m hac]
    ext s hs
    rw [withDensity_apply _ hs, withDensity_apply _ hs]
    dsimp only [m_p]
    rw [restrict_withDensity hs,
      lintegral_withDensity_eq_lintegral_mul₀ hp_meas.ennreal_ofReal.aemeasurable
        hf_α_meas.aemeasurable]
    refine setLIntegral_congr_fun hs fun u _ ↦ ?_
    dsimp only [Pi.mul_apply, f_α]
    have hp0 : ENNReal.ofReal (p u) ≠ 0 := (ENNReal.ofReal_pos.mpr (hp_pos u)).ne'
    rw [mul_left_comm, ENNReal.mul_inv_cancel hp0 ENNReal.ofReal_ne_top, mul_one]
  have hmap_wd : μ.map e = (m_p.map e).withDensity f_β := by
    ext B hB
    rw [Measure.map_apply e.measurable hB, withDensity_apply _ hB, hμ_eq_mp,
      withDensity_apply _ (e.measurable hB),
      setLIntegral_map hB hf_β_meas e.measurable]
    refine setLIntegral_congr_fun (e.measurable hB) fun u _ ↦ ?_
    simp [f_β, e.symm_apply_apply u]
  rw [hmap_wd, TauCeti.renyiEntropy_withDensity hf_β_meas.aemeasurable (Or.inl hN'0)]
  congr 2
  rw [lintegral_map (f := fun y ↦ f_β y * f_β y ^ (-N'⁻¹))
    (hf_β_meas.mul (hf_β_meas.pow_const (-N'⁻¹))) e.measurable]
  have hsimp_symm : (fun u ↦ f_β (e u) * f_β (e u) ^ (-N'⁻¹)) =
      fun u ↦ (f_α * fun x ↦ f_α x ^ (-N'⁻¹)) u :=
    funext fun u ↦ by simp [f_β]
  dsimp only [m_p]
  rw [hsimp_symm, lintegral_withDensity_eq_lintegral_mul₀ hp_meas.ennreal_ofReal.aemeasurable
    (hf_α_meas.mul (hf_α_meas.pow_const (-N'⁻¹))).aemeasurable]
  refine lintegral_congr_ae ((μ.rnDeriv_lt_top m).mono fun u hru_lt ↦ ?_)
  set P_u : ℝ≥0∞ := ENNReal.ofReal (p u)
  have hP0 : P_u ≠ 0 := (ENNReal.ofReal_pos.mpr (hp_pos u)).ne'
  have hPtop : P_u ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_pos : 0 < 1 - N'⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hN')
  dsimp only [Pi.mul_apply, f_α]
  rcases eq_or_ne (μ.rnDeriv m u) 0 with hr0 | hr0
  · simp [hr0, ENNReal.zero_rpow_of_pos hq_pos]
  · have hprod0 : μ.rnDeriv m u * P_u⁻¹ ≠ 0 :=
      mul_ne_zero hr0 (ENNReal.inv_ne_zero.mpr hPtop)
    have hprod_top : μ.rnDeriv m u * P_u⁻¹ ≠ ∞ :=
      ENNReal.mul_ne_top hru_lt.ne (ENNReal.inv_ne_top.mpr hP0)
    have hrpow1 : (μ.rnDeriv m u * P_u⁻¹) * (μ.rnDeriv m u * P_u⁻¹) ^ (-N'⁻¹) =
        (μ.rnDeriv m u * P_u⁻¹) ^ (1 - N'⁻¹) := by
      rw [sub_eq_add_neg, ENNReal.rpow_add _ _ hprod0 hprod_top, ENNReal.rpow_one]
    rw [hrpow1, ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, ENNReal.inv_rpow,
      ← ENNReal.rpow_neg]
    calc P_u * (μ.rnDeriv m u ^ (1 - N'⁻¹) * P_u ^ (-(1 - N'⁻¹)))
        = μ.rnDeriv m u ^ (1 - N'⁻¹) * (P_u ^ (1 : ℝ) * P_u ^ (-(1 - N'⁻¹))) := by
          rw [ENNReal.rpow_one]; ring
      _ = μ.rnDeriv m u ^ (1 - N'⁻¹) * P_u ^ (N'⁻¹) := by
          rw [← ENNReal.rpow_add _ _ hP0 hPtop]
          congr 2
          ring

/-- **Hölder Reference-Density Perturbation Bound**:
for any probability measure `μ` on `α`, `1 < N'`, and nonnegative measurable densities
`p₁, p₂ : α → ℝ` with `|p₁ - p₂|` integrable wrt `m`,
`∫⁻ u, μ.rnDeriv m u ^ (1 - N'⁻¹) * ENNReal.ofReal (p₁ u) ^ (N'⁻¹) ∂m ≤`
`∫⁻ u, μ.rnDeriv m u ^ (1 - N'⁻¹) * ENNReal.ofReal (p₂ u) ^ (N'⁻¹) ∂m +`
`ENNReal.ofReal (∫ u, |p₁ u - p₂ u| ∂m) ^ (N'⁻¹)`. -/
private theorem lintegral_rpow_rnDeriv_mul_ofReal_le {α : Type*} [MeasurableSpace α]
    {m μ : Measure α} [IsProbabilityMeasure μ] {p₁ p₂ : α → ℝ}
    (hp₁_meas : Measurable p₁) (hp₂_meas : Measurable p₂)
    (hp₂_nn : ∀ u, 0 ≤ p₂ u)
    (hint_diff : Integrable (fun u ↦ |p₁ u - p₂ u|) m)
    {N' : ℝ} (hN' : 1 < N') :
    ∫⁻ u, μ.rnDeriv m u ^ (1 - N'⁻¹) * ENNReal.ofReal (p₁ u) ^ (N'⁻¹) ∂m ≤
      ∫⁻ u, μ.rnDeriv m u ^ (1 - N'⁻¹) * ENNReal.ofReal (p₂ u) ^ (N'⁻¹) ∂m +
        ENNReal.ofReal (∫ u, |p₁ u - p₂ u| ∂m) ^ (N'⁻¹) := by
  have hN'0 : 0 < N' := one_pos.trans hN'
  have hinv_nn : 0 ≤ N'⁻¹ := inv_nonneg.mpr hN'0.le
  have hinv_le1 : N'⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN'.le
  have hpt : ∀ u, μ.rnDeriv m u ^ (1 - N'⁻¹) * ENNReal.ofReal (p₁ u) ^ (N'⁻¹) ≤
      μ.rnDeriv m u ^ (1 - N'⁻¹) * ENNReal.ofReal (p₂ u) ^ (N'⁻¹) +
        μ.rnDeriv m u ^ (1 - N'⁻¹) * ENNReal.ofReal |p₁ u - p₂ u| ^ (N'⁻¹) := by
    intro u
    rw [← mul_add]
    refine mul_le_mul_right ?_ _
    have hle_real : p₁ u ≤ p₂ u + |p₁ u - p₂ u| := by
      linarith [le_abs_self (p₁ u - p₂ u)]
    calc ENNReal.ofReal (p₁ u) ^ (N'⁻¹)
        ≤ ENNReal.ofReal (p₂ u + |p₁ u - p₂ u|) ^ (N'⁻¹) :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle_real) hinv_nn
      _ = (ENNReal.ofReal (p₂ u) + ENNReal.ofReal |p₁ u - p₂ u|) ^ (N'⁻¹) := by
          rw [ENNReal.ofReal_add (hp₂_nn u) (abs_nonneg _)]
      _ ≤ ENNReal.ofReal (p₂ u) ^ (N'⁻¹) + ENNReal.ofReal |p₁ u - p₂ u| ^ (N'⁻¹) :=
          ENNReal.rpow_add_le_add_rpow _ _ hinv_nn hinv_le1
  have hm1 : Measurable fun u ↦ μ.rnDeriv m u ^ (1 - N'⁻¹) * ENNReal.ofReal (p₂ u) ^ (N'⁻¹) :=
    ((Measure.measurable_rnDeriv μ m).pow_const _).mul
      (hp₂_meas.ennreal_ofReal.pow_const _)
  have hdiff_meas : Measurable fun u ↦ |p₁ u - p₂ u| :=
    continuous_abs.measurable.comp (hp₁_meas.sub hp₂_meas)
  have hpq := (Real.HolderConjugate.conjExponent hN').symm
  set p_exp := N'.conjExponent
  have hp_inv : p_exp⁻¹ = 1 - N'⁻¹ := eq_sub_of_add_eq hpq.inv_add_inv_eq_one
  have hqp : (1 - N'⁻¹) * p_exp = 1 := by rw [← hp_inv, inv_mul_cancel₀ hpq.ne_zero]
  have hholder : ∫⁻ u, μ.rnDeriv m u ^ (1 - N'⁻¹) * ENNReal.ofReal |p₁ u - p₂ u| ^ (N'⁻¹) ∂m ≤
      ENNReal.ofReal (∫ u, |p₁ u - p₂ u| ∂m) ^ (N'⁻¹) := by
    calc ∫⁻ u, μ.rnDeriv m u ^ (1 - N'⁻¹) * ENNReal.ofReal |p₁ u - p₂ u| ^ (N'⁻¹) ∂m
        ≤ (∫⁻ u, (μ.rnDeriv m u ^ (1 - N'⁻¹)) ^ p_exp ∂m) ^ (1 / p_exp) *
            (∫⁻ u, (ENNReal.ofReal |p₁ u - p₂ u| ^ (N'⁻¹)) ^ N' ∂m) ^ (1 / N') :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq m hpq
            ((Measure.measurable_rnDeriv μ m).pow_const _).aemeasurable
            (hdiff_meas.ennreal_ofReal.pow_const _).aemeasurable
      _ = (∫⁻ u, μ.rnDeriv m u ∂m) ^ (1 - N'⁻¹) *
            (∫⁻ u, ENNReal.ofReal |p₁ u - p₂ u| ∂m) ^ (N'⁻¹) := by
          simp only [← ENNReal.rpow_mul, hqp, inv_mul_cancel₀ hN'0.ne', ENNReal.rpow_one,
            one_div, hp_inv]
      _ ≤ 1 * ENNReal.ofReal (∫ u, |p₁ u - p₂ u| ∂m) ^ (N'⁻¹) := by
          have hrn_le1 : ∫⁻ u, μ.rnDeriv m u ∂m ≤ 1 := by
            simpa using (Measure.lintegral_rnDeriv_le (μ := μ) (ν := m))
          have hlint_eq : ∫⁻ u, ENNReal.ofReal |p₁ u - p₂ u| ∂m =
              ENNReal.ofReal (∫ u, |p₁ u - p₂ u| ∂m) :=
            (ofReal_integral_eq_lintegral_ofReal hint_diff
              (Eventually.of_forall fun _ ↦ abs_nonneg _)).symm
          rw [hlint_eq]
          refine mul_le_mul_left ?_ _
          calc (∫⁻ u, μ.rnDeriv m u ∂m) ^ (1 - N'⁻¹)
              ≤ (1 : ℝ≥0∞) ^ (1 - N'⁻¹) :=
                ENNReal.rpow_le_rpow hrn_le1 (sub_pos.mpr (inv_lt_one_of_one_lt₀ hN')).le
            _ = 1 := ENNReal.one_rpow _
      _ = ENNReal.ofReal (∫ u, |p₁ u - p₂ u| ∂m) ^ (N'⁻¹) := one_mul _
  calc ∫⁻ u, μ.rnDeriv m u ^ (1 - N'⁻¹) * ENNReal.ofReal (p₁ u) ^ (N'⁻¹) ∂m
      ≤ ∫⁻ u, (μ.rnDeriv m u ^ (1 - N'⁻¹) * ENNReal.ofReal (p₂ u) ^ (N'⁻¹) +
          μ.rnDeriv m u ^ (1 - N'⁻¹) * ENNReal.ofReal |p₁ u - p₂ u| ^ (N'⁻¹)) ∂m :=
        lintegral_mono hpt
    _ = ∫⁻ u, μ.rnDeriv m u ^ (1 - N'⁻¹) * ENNReal.ofReal (p₂ u) ^ (N'⁻¹) ∂m +
          ∫⁻ u, μ.rnDeriv m u ^ (1 - N'⁻¹) * ENNReal.ofReal |p₁ u - p₂ u| ^ (N'⁻¹) ∂m :=
        lintegral_add_left hm1 _
    _ ≤ ∫⁻ u, μ.rnDeriv m u ^ (1 - N'⁻¹) * ENNReal.ofReal (p₂ u) ^ (N'⁻¹) ∂m +
          ENNReal.ofReal (∫ u, |p₁ u - p₂ u| ∂m) ^ (N'⁻¹) :=
        add_le_add le_rfl hholder

/-- **Fixed-Reference Variational Upper Semicontinuity of `∫⁻ ρ_n ^ (1 - N'⁻¹) ∂μ`**:
on a compact Polish metric space `X` with probability measure `μ`, if `σ_n → ν` narrowly in
`ProbabilityMeasure X`, `(ν : Measure X) ≪ μ`, and `1 < N'`, then
`limsup_n ∫⁻ x, (σ_n : Measure X).rnDeriv μ x ^ (1 - N'⁻¹) ∂μ ≤`
`∫⁻ x, (ν : Measure X).rnDeriv μ x ^ (1 - N'⁻¹) ∂μ`. -/
private theorem limsup_lintegral_rnDeriv_rpow_le_of_tendsto {X : Type*} [MetricSpace X]
    [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν_seq : ℕ → ProbabilityMeasure X}
    {ν : ProbabilityMeasure X} (hlim : Tendsto ν_seq atTop (𝓝 ν))
    (hac : (ν : Measure X) ≪ μ) {N' : ℝ} (hN' : 1 < N') :
    limsup (fun n ↦ ∫⁻ x, (ν_seq n : Measure X).rnDeriv μ x ^ (1 - N'⁻¹) ∂μ) atTop ≤
      ∫⁻ x, (ν : Measure X).rnDeriv μ x ^ (1 - N'⁻¹) ∂μ := by
  set q : ℝ := N'⁻¹
  set p : ℝ := 1 - q
  have hN'0 : 0 < N' := one_pos.trans hN'
  have hq_pos : 0 < q := inv_pos.mpr hN'0
  have hp_pos : 0 < p := sub_pos.mpr (inv_lt_one_of_one_lt₀ hN')
  have hpq : p + q = 1 := sub_add_cancel 1 q
  -- Step 1: Variational Young upper bound for every continuous `w : X → ℝ` with `0 < a ≤ w x`.
  have hyoung_cont : ∀ (w : X → ℝ) {a : ℝ}, Continuous w → 0 < a → (∀ x, a ≤ w x) →
      limsup (fun n ↦ ∫⁻ x, (ν_seq n : Measure X).rnDeriv μ x ^ p ∂μ) atTop ≤
        ENNReal.ofReal (p * ∫ x, w x ∂(ν : Measure X) +
          q * ∫ x, w x ^ (-p / q) ∂μ) := by
    intro w a hw_cont ha_pos hw_ge
    have hw_pos : ∀ x, 0 < w x := fun x ↦ lt_of_lt_of_le ha_pos (hw_ge x)
    let g_pow : X → ℝ := fun x ↦ w x ^ (-p / q)
    have hg_cont : Continuous g_pow :=
      Continuous.rpow_const hw_cont (fun x ↦ Or.inl (hw_pos x).ne')
    let wb : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.mkOfCompact ⟨w, hw_cont⟩
    have hpt_n : ∀ n : ℕ,
        ∫⁻ x, (ν_seq n : Measure X).rnDeriv μ x ^ p ∂μ ≤
          ENNReal.ofReal (p * ∫ x, wb x ∂(ν_seq n : Measure X) +
            q * ∫ x, g_pow x ∂μ) := by
      intro n
      have hae : ∀ᵐ x ∂μ, (ν_seq n : Measure X).rnDeriv μ x ^ p ≤
          ENNReal.ofReal (p * w x) * (ν_seq n : Measure X).rnDeriv μ x +
            ENNReal.ofReal (q * g_pow x) := by
        refine ((ν_seq n : Measure X).rnDeriv_lt_top μ).mono fun x hrn_lt ↦ ?_
        set r := ((ν_seq n : Measure X).rnDeriv μ x).toReal
        have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
        have hr_eq : (ν_seq n : Measure X).rnDeriv μ x = ENNReal.ofReal r :=
          (ENNReal.ofReal_toReal hrn_lt.ne).symm
        have hwx := hw_pos x
        have hy := Real.geom_mean_le_arith_mean2_weighted hp_pos.le hq_pos.le
          (mul_nonneg hr_nn hwx.le) (Real.rpow_nonneg hwx.le (-p / q)) hpq
        have hlhs : (r * w x) ^ p * (w x ^ (-p / q)) ^ q = r ^ p := by
          rw [Real.mul_rpow hr_nn hwx.le, ← Real.rpow_mul hwx.le,
            div_mul_cancel₀ _ hq_pos.ne', mul_assoc, ← Real.rpow_add hwx,
            add_neg_cancel, Real.rpow_zero, mul_one]
        rw [hlhs] at hy
        rw [hr_eq, ENNReal.ofReal_rpow_of_nonneg hr_nn hp_pos.le,
          ← ENNReal.ofReal_mul (mul_nonneg hp_pos.le hwx.le),
          ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hp_pos.le hwx.le) hr_nn)
            (mul_nonneg hq_pos.le (Real.rpow_nonneg hwx.le _))]
        refine ENNReal.ofReal_le_ofReal ?_
        calc r ^ p ≤ p * (r * w x) + q * w x ^ (-p / q) := hy
          _ = p * w x * r + q * g_pow x := by dsimp [g_pow]; ring
      have hint_w_σ : Integrable w (ν_seq n : Measure X) :=
        hw_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_g_μ : Integrable g_pow μ :=
        hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hle_wd : ∫⁻ x, ENNReal.ofReal (p * w x) * (ν_seq n : Measure X).rnDeriv μ x ∂μ ≤
          ∫⁻ x, ENNReal.ofReal (p * w x) ∂(ν_seq n : Measure X) := by
        have h1 : ∫⁻ x, ENNReal.ofReal (p * w x) * (ν_seq n : Measure X).rnDeriv μ x ∂μ =
            ∫⁻ x, ENNReal.ofReal (p * w x) ∂(μ.withDensity ((ν_seq n : Measure X).rnDeriv μ)) := by
          rw [lintegral_withDensity_eq_lintegral_mul₀
            (Measure.measurable_rnDeriv _ _).aemeasurable
            (hw_cont.const_mul p).measurable.ennreal_ofReal.aemeasurable]
          exact lintegral_congr fun _ ↦ mul_comm _ _
        rw [h1]
        exact lintegral_mono' (Measure.withDensity_rnDeriv_le (ν_seq n : Measure X) μ) le_rfl
      calc ∫⁻ x, (ν_seq n : Measure X).rnDeriv μ x ^ p ∂μ
          ≤ ∫⁻ x, (ENNReal.ofReal (p * w x) * (ν_seq n : Measure X).rnDeriv μ x +
              ENNReal.ofReal (q * g_pow x)) ∂μ := lintegral_mono_ae hae
        _ = ∫⁻ x, ENNReal.ofReal (p * w x) * (ν_seq n : Measure X).rnDeriv μ x ∂μ +
              ∫⁻ x, ENNReal.ofReal (q * g_pow x) ∂μ :=
            lintegral_add_left
              ((hw_cont.const_mul p).measurable.ennreal_ofReal.mul
                (Measure.measurable_rnDeriv _ _)) _
        _ ≤ ∫⁻ x, ENNReal.ofReal (p * w x) ∂(ν_seq n : Measure X) +
              ∫⁻ x, ENNReal.ofReal (q * g_pow x) ∂μ :=
            add_le_add hle_wd le_rfl
        _ = ENNReal.ofReal (∫ x, p * w x ∂(ν_seq n : Measure X)) +
              ENNReal.ofReal (∫ x, q * g_pow x ∂μ) := by
            rw [← ofReal_integral_eq_lintegral_ofReal (hint_w_σ.const_mul p)
                (Eventually.of_forall fun x ↦ mul_nonneg hp_pos.le (hw_pos x).le),
              ← ofReal_integral_eq_lintegral_ofReal (hint_g_μ.const_mul q)
                (Eventually.of_forall fun x ↦
                  mul_nonneg hq_pos.le (Real.rpow_nonneg (hw_pos x).le _))]
        _ = ENNReal.ofReal (p * ∫ x, wb x ∂(ν_seq n : Measure X) + q * ∫ x, g_pow x ∂μ) := by
            have hi1 : 0 ≤ ∫ x, p * w x ∂(ν_seq n : Measure X) :=
              integral_nonneg fun x ↦ mul_nonneg hp_pos.le (hw_pos x).le
            have hi2 : 0 ≤ ∫ x, q * g_pow x ∂μ :=
              integral_nonneg fun x ↦ mul_nonneg hq_pos.le (Real.rpow_nonneg (hw_pos x).le _)
            rw [← ENNReal.ofReal_add hi1 hi2, integral_const_mul, integral_const_mul]
            rfl
    have hlim_int : Tendsto (fun n ↦ ∫ x, wb x ∂(ν_seq n : Measure X)) atTop
        (𝓝 (∫ x, wb x ∂(ν : Measure X))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) wb
    have hlim_rhs : Tendsto
        (fun n ↦ ENNReal.ofReal (p * ∫ x, wb x ∂(ν_seq n : Measure X) + q * ∫ x, g_pow x ∂μ))
        atTop (𝓝 (ENNReal.ofReal (p * ∫ x, w x ∂(ν : Measure X) + q * ∫ x, g_pow x ∂μ))) :=
      ENNReal.tendsto_ofReal ((hlim_int.const_mul p).add_const _)
    exact (limsup_le_limsup (Eventually.of_forall hpt_n)).trans hlim_rhs.limsup_eq.le
  -- Step 2: Approximate `w_* = min (max ρ ε) M ^ (-q)` in `L¹(μ + ν)` by clamped continuous maps.
  set ρ : X → ℝ := fun x ↦ ((ν : Measure X).rnDeriv μ x).toReal
  have hρ_meas : Measurable ρ := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hρ_nn : ∀ x, 0 ≤ ρ x := fun _ ↦ ENNReal.toReal_nonneg
  have hρ_int : Integrable ρ μ :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv _ _).aemeasurable
      (Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top (ν : Measure X) univ)).ne
  have hyoung_clamped : ∀ {ε M : ℝ}, 0 < ε → ε ≤ M →
      let ρ_cl := fun x ↦ min (max (ρ x) ε) M
      limsup (fun n ↦ ∫⁻ x, (ν_seq n : Measure X).rnDeriv μ x ^ p ∂μ) atTop ≤
        ENNReal.ofReal (p * ∫ x, ρ_cl x ^ (-q) ∂(ν : Measure X) +
          q * ∫ x, ρ_cl x ^ p ∂μ) := by
    intro ε M hε hεM ρ_cl
    set a : ℝ := M ^ (-q)
    set b : ℝ := ε ^ (-q)
    have hM_pos : 0 < M := lt_of_lt_of_le hε hεM
    have ha_pos : 0 < a := Real.rpow_pos_of_pos hM_pos _
    have hab : a ≤ b := Real.rpow_le_rpow_of_nonpos hε hεM (neg_nonpos.mpr hq_pos.le)
    let w_star : X → ℝ := fun x ↦ ρ_cl x ^ (-q)
    have hw_star_meas : Measurable w_star :=
      ((hρ_meas.max measurable_const).min measurable_const).pow_const (-q)
    have hw_star_mem : ∀ x, w_star x ∈ Icc a b := fun x ↦ by
      have h1 : ε ≤ ρ_cl x := le_min (le_max_right _ _) hεM
      have h2 : ρ_cl x ≤ M := min_le_right _ _
      exact ⟨Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hε h1) h2 (neg_nonpos.mpr hq_pos.le),
        Real.rpow_le_rpow_of_nonpos hε h1 (neg_nonpos.mpr hq_pos.le)⟩
    let μ_tot : Measure X := μ + (ν : Measure X)
    have : IsFiniteMeasure μ_tot := inferInstance
    have hw_star_int : Integrable w_star μ_tot := by
      refine Integrable.mono' (integrable_const b) hw_star_meas.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (lt_of_lt_of_le ha_pos (hw_star_mem x).1)]
      exact (hw_star_mem x).2
    have hcd_pow : ContDiffOn ℝ 1 (fun y : ℝ ↦ y ^ (-p / q)) (Icc a b) := by
      intro y hy
      exact (Real.contDiffAt_rpow_const_of_ne (lt_of_lt_of_le ha_pos hy.1).ne').contDiffWithinAt
    obtain ⟨K_lip, hK_lip⟩ := hcd_pow.exists_lipschitzOnWith one_ne_zero (convex_Icc a b)
      isCompact_Icc
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    let η : ℝ := (δ : ℝ) / (2 * ((K_lip : ℝ) + 1))
    have hη_pos : 0 < η := by
      have : 0 < (δ : ℝ) := δ.coe_pos.mpr hδ
      positivity
    obtain ⟨w_raw, -, hw_l1, hw_raw_cont, -⟩ :=
      hw_star_int.exists_hasCompactSupport_integral_sub_le hη_pos
    let w_apx : X → ℝ := fun x ↦ min (max (w_raw x) a) b
    have hw_apx_cont : Continuous w_apx :=
      (hw_raw_cont.max continuous_const).min continuous_const
    have hw_apx_mem : ∀ x, w_apx x ∈ Icc a b := fun x ↦
      ⟨le_min (le_max_right _ _) hab, min_le_right _ _⟩
    have hw_apx_sub : ∀ x, |w_apx x - w_star x| ≤ |w_raw x - w_star x| := fun x ↦ by
      have hxs := hw_star_mem x
      dsimp only [w_apx]
      rw [abs_le]
      constructor
      · have h1 : w_raw x - w_star x ≤ max (w_raw x) a - w_star x :=
          sub_le_sub_right (le_max_left _ _) _
        by_cases hmb : max (w_raw x) a ≤ b
        · rw [min_eq_left hmb]
          exact (neg_abs_le _).trans h1
        · rw [min_eq_right (le_of_not_ge hmb)]
          linarith [hxs.2, abs_nonneg (w_raw x - w_star x)]
      · by_cases hma : a ≤ w_raw x
        · rw [max_eq_left hma]
          exact (sub_le_sub_right (min_le_left _ _) _).trans (le_abs_self _)
        · rw [max_eq_right (le_of_not_ge hma), min_eq_left hab]
          linarith [hxs.1, abs_nonneg (w_raw x - w_star x)]
    have hstep := hyoung_cont w_apx hw_apx_cont ha_pos (fun x ↦ (hw_apx_mem x).1)
    refine hstep.trans ?_
    have hint_diff_raw : Integrable (fun x ↦ |w_raw x - w_star x|) μ_tot :=
      (hw_raw_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).sub hw_star_int |>.norm
    have hdiff_ν : ∫ x, w_apx x ∂(ν : Measure X) ≤ ∫ x, w_star x ∂(ν : Measure X) + η := by
      have hi1 : Integrable w_apx (ν : Measure X) :=
        hw_apx_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hi2 : Integrable w_star (ν : Measure X) :=
        hw_star_int.mono_measure (Measure.le_add_left le_rfl)
      have hsub_le : ∫ x, (w_apx x - w_star x) ∂(ν : Measure X) ≤ η := by
        calc ∫ x, (w_apx x - w_star x) ∂(ν : Measure X)
            ≤ ∫ x, |w_apx x - w_star x| ∂(ν : Measure X) :=
              integral_mono (hi1.sub hi2) (hi1.sub hi2).norm (fun x ↦ le_abs_self _)
          _ ≤ ∫ x, |w_raw x - w_star x| ∂(ν : Measure X) :=
              integral_mono (hi1.sub hi2).norm
                (hint_diff_raw.mono_measure (Measure.le_add_left le_rfl)) hw_apx_sub
          _ ≤ ∫ x, |w_raw x - w_star x| ∂μ_tot :=
              integral_mono_measure (Measure.le_add_left le_rfl)
                (Eventually.of_forall fun _ ↦ abs_nonneg _) hint_diff_raw
          _ ≤ η := by simpa [Real.norm_eq_abs, abs_sub_comm] using hw_l1
      linarith [integral_sub hi1 hi2]
    have hw_star_pow : ∀ x, w_star x ^ (-p / q) = ρ_cl x ^ p := fun x ↦ by
      have hpos : 0 < ρ_cl x := lt_of_lt_of_le hε (le_min (le_max_right _ _) hεM)
      dsimp only [w_star]
      rw [← Real.rpow_mul hpos.le]
      congr 1
      field_simp [hq_pos.ne']
    have hdiff_μ : ∫ x, w_apx x ^ (-p / q) ∂μ ≤
        ∫ x, ρ_cl x ^ p ∂μ + (K_lip : ℝ) * η := by
      have hi1 : Integrable (fun x ↦ w_apx x ^ (-p / q)) μ :=
        (Continuous.rpow_const hw_apx_cont
          (fun x ↦ Or.inl (lt_of_lt_of_le ha_pos
            (hw_apx_mem x).1).ne')).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hi2_meas : Measurable (fun x ↦ w_star x ^ (-p / q)) := by
        simp_rw [hw_star_pow]
        exact ((hρ_meas.max measurable_const).min measurable_const).pow_const p
      have hi2 : Integrable (fun x ↦ w_star x ^ (-p / q)) μ := by
        refine Integrable.mono' (integrable_const (M ^ p)) hi2_meas.aestronglyMeasurable
          (Eventually.of_forall fun x ↦ ?_)
        have hc_pos : 0 ≤ ρ_cl x :=
          (lt_of_lt_of_le hε (le_min (le_max_right _ _) hεM)).le
        rw [hw_star_pow, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hc_pos p)]
        exact Real.rpow_le_rpow hc_pos (min_le_right _ _) hp_pos.le
      have hlip_pt : ∀ x, w_apx x ^ (-p / q) - w_star x ^ (-p / q) ≤
          (K_lip : ℝ) * |w_raw x - w_star x| := fun x ↦ by
        have h1 := hK_lip.dist_le_mul (w_apx x) (hw_apx_mem x) (w_star x) (hw_star_mem x)
        rw [Real.dist_eq, Real.dist_eq] at h1
        exact (le_abs_self _).trans (h1.trans
          (mul_le_mul_of_nonneg_left (hw_apx_sub x) K_lip.coe_nonneg))
      have hsub_le : ∫ x, (w_apx x ^ (-p / q) - w_star x ^ (-p / q)) ∂μ ≤ (K_lip : ℝ) * η := by
        calc ∫ x, (w_apx x ^ (-p / q) - w_star x ^ (-p / q)) ∂μ
            ≤ ∫ x, (K_lip : ℝ) * |w_raw x - w_star x| ∂μ :=
              integral_mono (hi1.sub hi2)
                ((hint_diff_raw.mono_measure (Measure.le_add_right le_rfl)).const_mul _) hlip_pt
          _ = (K_lip : ℝ) * ∫ x, |w_raw x - w_star x| ∂μ := integral_const_mul _ _
          _ ≤ (K_lip : ℝ) * ∫ x, |w_raw x - w_star x| ∂μ_tot :=
              mul_le_mul_of_nonneg_left
                (integral_mono_measure (Measure.le_add_right le_rfl)
                  (Eventually.of_forall fun _ ↦ abs_nonneg _) hint_diff_raw) K_lip.coe_nonneg
          _ ≤ (K_lip : ℝ) * η :=
              mul_le_mul_of_nonneg_left
                (by simpa [Real.norm_eq_abs, abs_sub_comm] using hw_l1) K_lip.coe_nonneg
      have heq2 : ∫ x, w_star x ^ (-p / q) ∂μ = ∫ x, ρ_cl x ^ p ∂μ :=
        integral_congr_ae (Eventually.of_forall hw_star_pow)
      linarith [integral_sub hi1 hi2]
    have htot_le : p * ∫ x, w_apx x ∂(ν : Measure X) + q * ∫ x, w_apx x ^ (-p / q) ∂μ ≤
        (p * ∫ x, w_star x ∂(ν : Measure X) + q * ∫ x, ρ_cl x ^ p ∂μ) + (δ : ℝ) := by
      have herr : p * η + q * ((K_lip : ℝ) * η) ≤ (δ : ℝ) := by
        have hp1 : p ≤ 1 := by linarith
        have hq1 : q ≤ 1 := by linarith
        have h1 : p * η + q * ((K_lip : ℝ) * η) ≤ (1 + (K_lip : ℝ)) * η :=
          calc p * η + q * ((K_lip : ℝ) * η)
              ≤ 1 * η + 1 * ((K_lip : ℝ) * η) :=
                add_le_add (mul_le_mul_of_nonneg_right hp1 hη_pos.le)
                  (mul_le_mul_of_nonneg_right hq1 (mul_nonneg K_lip.coe_nonneg hη_pos.le))
            _ = (1 + (K_lip : ℝ)) * η := by ring
        have h2 : (1 + (K_lip : ℝ)) * η = (δ : ℝ) / 2 := by
          dsimp only [η]
          field_simp [show ((K_lip : ℝ) + 1) ≠ 0 by positivity]
          ring
        linarith [δ.coe_nonneg]
      nlinarith
    calc ENNReal.ofReal (p * ∫ x, w_apx x ∂(ν : Measure X) + q * ∫ x, w_apx x ^ (-p / q) ∂μ)
        ≤ ENNReal.ofReal
            ((p * ∫ x, w_star x ∂(ν : Measure X) + q * ∫ x, ρ_cl x ^ p ∂μ) + (δ : ℝ)) :=
          ENNReal.ofReal_le_ofReal htot_le
      _ ≤ ENNReal.ofReal (p * ∫ x, w_star x ∂(ν : Measure X) + q * ∫ x, ρ_cl x ^ p ∂μ) + δ := by
          have hnn1 : 0 ≤ p * ∫ x, w_star x ∂(ν : Measure X) + q * ∫ x, ρ_cl x ^ p ∂μ := by
            have hi1 : 0 ≤ ∫ x, w_star x ∂(ν : Measure X) :=
              integral_nonneg fun x ↦ (lt_of_lt_of_le ha_pos (hw_star_mem x).1).le
            have hi2 : 0 ≤ ∫ x, ρ_cl x ^ p ∂μ :=
              integral_nonneg fun x ↦
                Real.rpow_nonneg (lt_of_lt_of_le hε (le_min (le_max_right _ _) hεM)).le p
            positivity
          rw [ENNReal.ofReal_add hnn1 δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  -- Step 3: Pass `M = k + 1 → ∞` at fixed `ε ∈ (0, 1)` via Dominated Convergence, then `ε ↓ 0`.
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hδ_real : 0 < (δ : ℝ) := δ.coe_pos.mpr hδ
  let ε : ℝ := min (1 / 2) (((δ : ℝ) / 2) ^ (p⁻¹))
  have hε_pos : 0 < ε := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hε_p : ε ^ p ≤ (δ : ℝ) / 2 := by
    calc ε ^ p ≤ (((δ : ℝ) / 2) ^ (p⁻¹)) ^ p :=
          Real.rpow_le_rpow hε_pos.le (min_le_right _ _) hp_pos.le
      _ = (δ : ℝ) / 2 := by
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
  let ρ_seq : ℕ → X → ℝ := fun k x ↦ min (max (ρ x) ε) ((k : ℝ) + 1)
  have hM_ge : ∀ k : ℕ, ε ≤ (k : ℝ) + 1 := fun k ↦ by
    have : ε ≤ 1 / 2 := min_le_left _ _
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hν_int_eq : ∀ k : ℕ,
      ∫ x, ρ_seq k x ^ (-q) ∂(ν : Measure X) = ∫ x, ρ_seq k x ^ (-q) * ρ x ∂μ := by
    intro k
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq (ν : Measure X) μ hac]
    rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
      ((ν : Measure X).rnDeriv_lt_top μ) (fun x ↦ ρ_seq k x ^ (-q))]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [ρ]
    rw [smul_eq_mul, mul_comm]
  let F_seq : ℕ → X → ℝ := fun k x ↦ p * (ρ_seq k x ^ (-q) * ρ x) + q * ρ_seq k x ^ p
  let F_lim : X → ℝ := fun x ↦ p * (max (ρ x) ε ^ (-q) * ρ x) + q * max (ρ x) ε ^ p
  have hF_bound : ∀ k x, ‖F_seq k x‖ ≤ p * (ε ^ (-q) * ρ x) + q * (ρ x + 1) := by
    intro k x
    have h1 : ε ≤ ρ_seq k x := le_min (le_max_right _ _) (hM_ge k)
    have h2 : ρ_seq k x ≤ max (ρ x) ε := min_le_left _ _
    have hnn : 0 ≤ F_seq k x := by
      dsimp only [F_seq]
      have := Real.rpow_pos_of_pos (lt_of_lt_of_le hε_pos h1) (-q)
      have := Real.rpow_nonneg (lt_of_lt_of_le hε_pos h1).le p
      have := hρ_nn x
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have ht1 : ρ_seq k x ^ (-q) * ρ x ≤ ε ^ (-q) * ρ x :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hε_pos h1 (neg_nonpos.mpr hq_pos.le)) (hρ_nn x)
    have ht2 : ρ_seq k x ^ p ≤ ρ x + 1 := by
      have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
      have hle_p1 : ρ_seq k x ≤ ρ x + 1 :=
        h2.trans (max_le (by linarith [hρ_nn x]) (by linarith [hρ_nn x]))
      calc ρ_seq k x ^ p ≤ (ρ x + 1) ^ p :=
            Real.rpow_le_rpow (lt_of_lt_of_le hε_pos h1).le hle_p1 hp_pos.le
        _ ≤ (ρ x + 1) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [hρ_nn x]) (by linarith)
        _ = ρ x + 1 := Real.rpow_one _
    dsimp only [F_seq]
    nlinarith
  have hdom_int : Integrable (fun x ↦ p * (ε ^ (-q) * ρ x) + q * (ρ x + 1)) μ :=
    ((hρ_int.const_mul (ε ^ (-q))).const_mul p).add
      ((hρ_int.add (integrable_const 1)).const_mul q)
  have hF_meas : ∀ k, AEStronglyMeasurable (F_seq k) μ := fun k ↦ by
    have hm_cl : Measurable (ρ_seq k) :=
      (hρ_meas.max measurable_const).min measurable_const
    exact (((hm_cl.pow_const (-q)).mul hρ_meas).const_mul p |>.add
      ((hm_cl.pow_const p).const_mul q)).aestronglyMeasurable
  have hF_pt_lim : ∀ x, Tendsto (fun k ↦ F_seq k x) atTop (𝓝 (F_lim x)) := fun x ↦ by
    have hult : ∀ᶠ k : ℕ in atTop, ρ_seq k x = max (ρ x) ε := by
      obtain ⟨K₀, hK₀⟩ := exists_nat_gt (max (ρ x) ε)
      filter_upwards [eventually_ge_atTop K₀] with k hk
      have hle : max (ρ x) ε ≤ (k : ℝ) + 1 := by
        have : (K₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        linarith
      exact min_eq_left hle
    exact tendsto_const_nhds.congr' (hult.mono fun k hk ↦ by simp [F_seq, F_lim, hk])
  have hlim_M : Tendsto (fun k ↦ ∫ x, F_seq k x ∂μ) atTop (𝓝 (∫ x, F_lim x ∂μ)) :=
    tendsto_integral_of_dominated_convergence _ hF_meas hdom_int
      (fun k ↦ Eventually.of_forall (hF_bound k)) (Eventually.of_forall hF_pt_lim)
  have hle_k : ∀ k : ℕ,
      limsup (fun n ↦ ∫⁻ x, (ν_seq n : Measure X).rnDeriv μ x ^ p ∂μ) atTop ≤
        ENNReal.ofReal (∫ x, F_seq k x ∂μ) := by
    intro k
    have hc := hyoung_clamped hε_pos (hM_ge k)
    dsimp only at hc
    rw [hν_int_eq k] at hc
    refine hc.trans_eq ?_
    congr 1
    have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hm_cl : Measurable (ρ_seq k) := (hρ_meas.max measurable_const).min measurable_const
    have hi1 : Integrable (fun x ↦ ρ_seq k x ^ (-q) * ρ x) μ :=
      Integrable.mono' (hρ_int.const_mul (ε ^ (-q)))
        ((hm_cl.pow_const (-q)).mul hρ_meas).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          have h1 : ε ≤ ρ_seq k x := le_min (le_max_right _ _) (hM_ge k)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
            (Real.rpow_pos_of_pos (lt_of_lt_of_le hε_pos h1) _).le (hρ_nn x))]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hε_pos h1 (neg_nonpos.mpr hq_pos.le)) (hρ_nn x))
    have hi2 : Integrable (fun x ↦ ρ_seq k x ^ p) μ :=
      Integrable.mono' (hρ_int.add (integrable_const 1))
        (hm_cl.pow_const p).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by
          have h1 : ε ≤ ρ_seq k x := le_min (le_max_right _ _) (hM_ge k)
          have h2 : ρ_seq k x ≤ ρ x + 1 :=
            (min_le_left _ _).trans (max_le (by linarith [hρ_nn x]) (by linarith [hρ_nn x]))
          rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hε_pos h1).le p)]
          exact (Real.rpow_le_rpow (lt_of_lt_of_le hε_pos h1).le h2 hp_pos.le).trans
            ((Real.rpow_le_rpow_of_exponent_le (by linarith [hρ_nn x]) (by linarith)).trans_eq
              (Real.rpow_one _)))
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi1.const_mul p) (hi2.const_mul q)]
  have hle_Flim : limsup (fun n ↦ ∫⁻ x, (ν_seq n : Measure X).rnDeriv μ x ^ p ∂μ) atTop ≤
      ENNReal.ofReal (∫ x, F_lim x ∂μ) :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (ENNReal.tendsto_ofReal hlim_M)
      (Eventually.of_forall hle_k)
  have hF_lim_pt : ∀ x, F_lim x ≤ ρ x ^ p + ε ^ p := fun x ↦ by
    dsimp only [F_lim]
    by_cases hx : ε ≤ ρ x
    · have hpos : 0 < ρ x := lt_of_lt_of_le hε_pos hx
      rw [max_eq_left hx, mul_comm (ρ x ^ (-q)) (ρ x), ← Real.rpow_one_add' hpos.le
        (by linarith : 1 + (-q) ≠ 0)]
      have hexp : 1 + -q = p := by dsimp [p]; ring
      rw [hexp]
      have hsum : p * ρ x ^ p + q * ρ x ^ p = ρ x ^ p := by linear_combination hpq * (ρ x ^ p)
      linarith [Real.rpow_pos_of_pos hε_pos p]
    · rw [max_eq_right (le_of_not_ge hx)]
      have hlt : ρ x ≤ ε := le_of_not_ge hx
      have hmul : ε ^ (-q) * ρ x ≤ ε ^ p := by
        calc ε ^ (-q) * ρ x ≤ ε ^ (-q) * ε :=
              mul_le_mul_of_nonneg_left hlt (Real.rpow_pos_of_pos hε_pos _).le
          _ = ε ^ (-q + 1) := by
              rw [mul_comm, ← Real.rpow_one_add' hε_pos.le (by linarith : 1 + (-q) ≠ 0), add_comm]
          _ = ε ^ p := by congr 1; dsimp [p]; ring
      have hsum : p * ε ^ p + q * ε ^ p = ε ^ p := by linear_combination hpq * (ε ^ p)
      have hrp_nn : 0 ≤ ρ x ^ p := Real.rpow_nonneg (hρ_nn x) p
      nlinarith
  have hρ_p_int : Integrable (fun x ↦ ρ x ^ p) μ :=
    Integrable.mono' (hρ_int.add (integrable_const 1))
      (hρ_meas.pow_const p).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hρ_nn x) p)]
        exact (Real.rpow_le_rpow (hρ_nn x) (by linarith : ρ x ≤ ρ x + 1) hp_pos.le).trans
          ((Real.rpow_le_rpow_of_exponent_le (by linarith [hρ_nn x]) (by linarith)).trans_eq
            (Real.rpow_one _)))
  have hF_lim_int : Integrable F_lim μ :=
    Integrable.mono' hdom_int
      ((((hρ_meas.max measurable_const).pow_const (-q)).mul hρ_meas |>.const_mul p).add
        (((hρ_meas.max measurable_const).pow_const p).const_mul q)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (by norm_num)
        have hnn : 0 ≤ F_lim x := by
          dsimp only [F_lim]
          have hmx : 0 < max (ρ x) ε := lt_of_lt_of_le hε_pos (le_max_right _ _)
          have := Real.rpow_pos_of_pos hmx (-q)
          have := Real.rpow_nonneg hmx.le p
          have := hρ_nn x
          positivity
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        have ht1 : max (ρ x) ε ^ (-q) * ρ x ≤ ε ^ (-q) * ρ x :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_nonpos hε_pos (le_max_right _ _) (neg_nonpos.mpr hq_pos.le))
            (hρ_nn x)
        have ht2 : max (ρ x) ε ^ p ≤ ρ x + 1 := by
          have hle1 : max (ρ x) ε ≤ ρ x + 1 :=
            max_le (by linarith [hρ_nn x]) (by linarith [hρ_nn x])
          exact (Real.rpow_le_rpow (lt_of_lt_of_le hε_pos (le_max_right _ _)).le hle1
            hp_pos.le).trans
            ((Real.rpow_le_rpow_of_exponent_le (by linarith [hρ_nn x]) (by linarith)).trans_eq
              (Real.rpow_one _))
        dsimp only [F_lim]
        nlinarith)
  have hint_le : ∫ x, F_lim x ∂μ ≤ ∫ x, ρ x ^ p ∂μ + (δ : ℝ) := by
    have h1 := integral_mono hF_lim_int (hρ_p_int.add (integrable_const (ε ^ p))) hF_lim_pt
    dsimp only [Pi.add_apply] at h1
    rw [integral_add hρ_p_int (integrable_const (ε ^ p)), integral_const] at h1
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h1
    linarith
  have hlint_ρ : ENNReal.ofReal (∫ x, ρ x ^ p ∂μ) =
      ∫⁻ x, (ν : Measure X).rnDeriv μ x ^ p ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hρ_p_int
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hρ_nn x) p)]
    refine lintegral_congr_ae (((ν : Measure X).rnDeriv_lt_top μ).mono fun x hrn_lt ↦ ?_)
    dsimp only [ρ]
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_pos.le,
      ENNReal.ofReal_toReal hrn_lt.ne]
  calc limsup (fun n ↦ ∫⁻ x, (ν_seq n : Measure X).rnDeriv μ x ^ p ∂μ) atTop
      ≤ ENNReal.ofReal (∫ x, F_lim x ∂μ) := hle_Flim
    _ ≤ ENNReal.ofReal (∫ x, ρ x ^ p ∂μ + (δ : ℝ)) := ENNReal.ofReal_le_ofReal hint_le
    _ = ENNReal.ofReal (∫ x, ρ x ^ p ∂μ) + δ := by
        rw [ENNReal.ofReal_add (integral_nonneg fun x ↦ Real.rpow_nonneg (hρ_nn x) p)
          δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    _ = ∫⁻ x, (ν : Measure X).rnDeriv μ x ^ p ∂μ + δ := by rw [hlint_ρ]

end RenyiLimitHelpers

/-! ### 4. Continuum `CD(0, d - 1)` and `CD(0, ∞)` on `BoundaryPolytopeMMS P` -/

section BoundaryCurvatureDimension

variable {d : ℕ} (P : ConvexPolytope d)

/-- If `ν ≪ μ` are finite measures and `μ (E k) → 0`, then `ν (E k) → 0`. -/
private theorem tendsto_measure_zero_of_absolutelyContinuous {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hac : ν ≪ μ)
    {E : ℕ → Set α} (hEm : ∀ k, MeasurableSet (E k))
    (hμ : Tendsto (fun k ↦ μ (E k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ν (E k)) atTop (𝓝 0) := by
  have h1 : ∀ k, ν (E k) = ∫⁻ x, (E k).indicator (ν.rnDeriv μ) x ∂μ := fun k ↦ by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν μ hac]
    rw [withDensity_apply _ (hEm k), lintegral_indicator (hEm k)]
  simp_rw [h1]
  refine ENNReal.tendsto_atTop_zero.mpr fun ε hε ↦ ?_
  have hlt_top : ∫⁻ x, ν.rnDeriv μ x ∂μ < ∞ :=
    Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top ν univ)
  have htail : Tendsto (fun M : ℕ ↦ ∫⁻ x in {x | (M : ℝ≥0∞) < ν.rnDeriv μ x},
      ν.rnDeriv μ x ∂μ) atTop (𝓝 0) := by
    have hfn : (fun M : ℕ ↦ ∫⁻ x in {x | (M : ℝ≥0∞) < ν.rnDeriv μ x}, ν.rnDeriv μ x ∂μ) =
        fun M : ℕ ↦ ∫⁻ x, {x | (M : ℝ≥0∞) < ν.rnDeriv μ x}.indicator (ν.rnDeriv μ) x ∂μ :=
      funext fun M ↦ (lintegral_indicator
        (measurableSet_lt measurable_const (Measure.measurable_rnDeriv ν μ)) (ν.rnDeriv μ)).symm
    rw [hfn]
    have hlim0 := tendsto_lintegral_of_dominated_convergence (ν.rnDeriv μ)
      (fun M ↦ ((Measure.measurable_rnDeriv ν μ).indicator
        (measurableSet_lt measurable_const (Measure.measurable_rnDeriv ν μ))))
      (fun M ↦ Eventually.of_forall fun x ↦ indicator_le_self _ _ x) hlt_top.ne
      ((ν.rnDeriv_lt_top μ).mono fun x hx ↦ by
        obtain ⟨M₀, hM₀⟩ := exists_nat_gt (ν.rnDeriv μ x).toReal
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop M₀] with M hM
        have hle : ν.rnDeriv μ x ≤ (M : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_toReal hx.ne]
          have : (ν.rnDeriv μ x).toReal ≤ (M : ℝ) :=
            hM₀.le.trans (Nat.cast_le.mpr hM)
          exact (ENNReal.ofReal_le_ofReal this).trans_eq (ENNReal.ofReal_natCast M)
        exact (indicator_of_notMem (not_lt.mpr hle) _).symm)
    simpa using hlim0
  obtain ⟨M, hM⟩ := ENNReal.tendsto_atTop_zero.mp htail (ε / 2) (ENNReal.half_pos hε.ne')
  have hM_half : ∫⁻ x in {x | (M : ℝ≥0∞) < ν.rnDeriv μ x}, ν.rnDeriv μ x ∂μ ≤ ε / 2 :=
    hM M le_rfl
  obtain ⟨K₀, hK₀⟩ := ENNReal.tendsto_atTop_zero.mp hμ
    ((ε / 2) / ((M : ℝ≥0∞) + 1))
    (ENNReal.div_pos (ENNReal.half_pos hε.ne').ne' (by finiteness))
  refine ⟨K₀, fun k hk ↦ ?_⟩
  have hsplit : ∀ x, (E k).indicator (ν.rnDeriv μ) x ≤
      (M : ℝ≥0∞) * (E k).indicator 1 x +
        {x | (M : ℝ≥0∞) < ν.rnDeriv μ x}.indicator (ν.rnDeriv μ) x := fun x ↦ by
    by_cases hxE : x ∈ E k
    · rw [indicator_of_mem hxE, indicator_of_mem hxE, Pi.one_apply, mul_one]
      by_cases hxM : (M : ℝ≥0∞) < ν.rnDeriv μ x
      · rw [indicator_of_mem hxM]
        exact le_add_left le_rfl
      · rw [indicator_of_notMem hxM, add_zero]
        exact not_lt.mp hxM
    · simp [hxE]
  calc ∫⁻ x, (E k).indicator (ν.rnDeriv μ) x ∂μ
      ≤ ∫⁻ x, ((M : ℝ≥0∞) * (E k).indicator 1 x +
          {x | (M : ℝ≥0∞) < ν.rnDeriv μ x}.indicator (ν.rnDeriv μ) x) ∂μ :=
        lintegral_mono hsplit
    _ = (M : ℝ≥0∞) * μ (E k) +
          ∫⁻ x in {x | (M : ℝ≥0∞) < ν.rnDeriv μ x}, ν.rnDeriv μ x ∂μ := by
        rw [lintegral_add_left ((measurable_one.indicator (hEm k)).const_mul (M : ℝ≥0∞)),
          lintegral_const_mul _ (measurable_one.indicator (hEm k)),
          lintegral_indicator_one (hEm k),
          lintegral_indicator (measurableSet_lt measurable_const (Measure.measurable_rnDeriv ν μ))
            (ν.rnDeriv μ)]
    _ ≤ ε / 2 + ε / 2 := by
        refine add_le_add ?_ hM_half
        calc (M : ℝ≥0∞) * μ (E k)
            ≤ ((M : ℝ≥0∞) + 1) * ((ε / 2) / ((M : ℝ≥0∞) + 1)) :=
              mul_le_mul le_self_add (hK₀ k hk) bot_le (by finiteness)
          _ = ε / 2 :=
              ENNReal.mul_div_cancel (by positivity) (by finiteness)
    _ = ε := ENNReal.add_halves ε

/-- If `a ≤ u n + err n` for all `n`, `err n → 0`, and `limsup u ≤ b`, then `a ≤ b`. -/
private theorem ennreal_le_of_le_add_tendsto_zero_of_limsup_le {a b : ℝ≥0∞}
    {u err : ℕ → ℝ≥0∞} (hle : ∀ n, a ≤ u n + err n) (herr : Tendsto err atTop (𝓝 0))
    (hls : limsup u atTop ≤ b) : a ≤ b := by
  rcases eq_or_ne b ∞ with rfl | hbfin
  · exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
  have hδ_pos : (0 : ℝ≥0∞) < δ := ENNReal.coe_pos.mpr hδ
  obtain ⟨N₀, hN₀⟩ := ENNReal.tendsto_atTop_zero.mp herr (δ / 2) (ENNReal.half_pos hδ_pos.ne')
  have hle_ev : ∀ᶠ n : ℕ in atTop, a ≤ u n + δ / 2 := by
    filter_upwards [eventually_ge_atTop N₀] with n hn
    exact (hle n).trans (add_le_add le_rfl (hN₀ n hn))
  have hls_lt : limsup u atTop < b + δ / 2 :=
    hls.trans_lt (ENNReal.lt_add_right hbfin (ENNReal.half_pos hδ_pos.ne').ne')
  have hbdd : atTop.IsBoundedUnder (· ≤ ·) u := isBoundedUnder_of ⟨∞, fun _ ↦ le_top⟩
  obtain ⟨n, hn_le, hn_lt⟩ := (hle_ev.and (eventually_lt_of_limsup_lt hls_lt hbdd)).exists
  calc a ≤ u n + δ / 2 := hn_le
    _ ≤ (b + δ / 2) + δ / 2 := add_le_add hn_lt.le le_rfl
    _ = b + (δ / 2 + δ / 2) := add_assoc _ _ _
    _ = b + δ := by rw [ENNReal.add_halves]

private def cdBetaSeq (k : ℕ) : ℝ := smoothBetaThreshold P + (k : ℝ) + 1

private theorem cdBetaSeq_gt (k : ℕ) : smoothBetaThreshold P < cdBetaSeq P k :=
  lt_add_of_le_of_pos (le_add_of_nonneg_right (Nat.cast_nonneg k)) zero_lt_one

private theorem tendsto_cdBetaSeq : Tendsto (cdBetaSeq P) atTop atTop :=
  tendsto_atTop_add_const_right _ 1
    (tendsto_atTop_add_const_left _ (smoothBetaThreshold P) tendsto_natCast_atTop_atTop)

private def cdPolytopeEquiv (hd2 : 2 ≤ d) : SmoothSphere d ≃ᵐ BoundaryPoint P :=
  (polytopeRadialHomeomorph P hd2).toMeasurableEquiv

private def cdSmoothEquiv (hd : 3 ≤ d) (hd2 : 2 ≤ d) (k : ℕ) :
    SmoothSphere d ≃ᵐ SmoothBoundary P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) where
  toFun := smoothBoundaryMap P hd (cdBetaSeq P k) (cdBetaSeq_gt P k)
  invFun := TauCeti.WithMetric.ofWithMetric
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    (TauCeti.WithMetric.measurableEmbedding_toWithMetric
      (smoothMetric P (one_le_two.trans hd2) (cdBetaSeq P k) (cdBetaSeq_gt P k))).measurable
  measurable_invFun :=
    (TauCeti.WithMetric.contMDiff_ofWithMetric :
      ContMDiff (𝓡 (d - 1)) (𝓡 (d - 1)) ⊤ _).continuous.measurable

private def cdPhi (hd : 3 ≤ d) (hd2 : 2 ≤ d) (k : ℕ) :
    SmoothBoundary P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) → BoundaryPoint P :=
  fun x ↦ cdPolytopeEquiv P hd2 ((cdSmoothEquiv P hd hd2 k).symm x)

private def cdPhiInv (hd : 3 ≤ d) (hd2 : 2 ≤ d) (k : ℕ) :
    BoundaryPoint P → SmoothBoundary P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) :=
  fun y ↦ cdSmoothEquiv P hd hd2 k ((cdPolytopeEquiv P hd2).symm y)

private theorem measurable_cdPhi (hd : 3 ≤ d) (hd2 : 2 ≤ d) (k : ℕ) :
    Measurable (cdPhi P hd hd2 k) :=
  (cdPolytopeEquiv P hd2).measurable.comp (cdSmoothEquiv P hd hd2 k).symm.measurable

private theorem measurable_cdPhiInv (hd : 3 ≤ d) (hd2 : 2 ≤ d) (k : ℕ) :
    Measurable (cdPhiInv P hd hd2 k) :=
  (cdSmoothEquiv P hd hd2 k).measurable.comp (cdPolytopeEquiv P hd2).symm.measurable

private theorem cdPhiInv_cdPhi (hd : 3 ≤ d) (hd2 : 2 ≤ d) (k : ℕ)
    (x : SmoothBoundary P hd (cdBetaSeq P k) (cdBetaSeq_gt P k)) :
    cdPhiInv P hd hd2 k (cdPhi P hd hd2 k x) = x := by
  simp [cdPhi, cdPhiInv]

private theorem cdPhi_cdPhiInv (hd : 3 ≤ d) (hd2 : 2 ≤ d) (k : ℕ) (y : BoundaryPoint P) :
    cdPhi P hd hd2 k (cdPhiInv P hd hd2 k y) = y := by
  simp [cdPhi, cdPhiInv]

private def cdEndpointPush (hd : 3 ≤ d) (hd2 : 2 ≤ d) (ν : Measure (BoundaryPoint P))
    [IsProbabilityMeasure ν] (k : ℕ) :
    ProbabilityMeasure (SmoothBoundary P hd (cdBetaSeq P k) (cdBetaSeq_gt P k)) :=
  ⟨ν.map (cdPhiInv P hd hd2 k), ⟨by
    rw [Measure.map_apply (measurable_cdPhiInv P hd hd2 k) MeasurableSet.univ, preimage_univ]
    exact measure_univ⟩⟩

private def cdTimeMarginalPush (hd : 3 ≤ d) (hd2 : 2 ≤ d) (k : ℕ)
    (η : Measure C(unitInterval, SmoothBoundary P hd (cdBetaSeq P k) (cdBetaSeq_gt P k)))
    (hη : η Set.univ = 1) (tI : unitInterval) : ProbabilityMeasure (BoundaryPoint P) :=
  ⟨(η.timeMarginal tI).map (cdPhi P hd hd2 k), ⟨by
    have : IsProbabilityMeasure η := ⟨hη⟩
    rw [Measure.map_apply (measurable_cdPhi P hd hd2 k) MeasurableSet.univ, preimage_univ]
    exact measure_univ⟩⟩

private theorem map_symm_absolutelyContinuous_sphereRoundVolume (hd2 : 2 ≤ d)
    {ν : Measure (BoundaryPoint P)} (hac : ν ≪ boundaryMeasure P) :
    ν.map (cdPolytopeEquiv P hd2).symm ≪ sphereRoundVolume d := by
  have hμ_map_symm : (boundaryMeasure P).map (cdPolytopeEquiv P hd2).symm =
      (sphereRoundVolume d).withDensity
        (fun u ↦ ENNReal.ofReal (polytopeProbDensity P hd2 u)) := by
    rw [boundaryMeasure_eq_map_withDensity_polytopeProbDensity P hd2,
      Measure.map_map (cdPolytopeEquiv P hd2).symm.measurable
        (polytopeRadialHomeomorph P hd2).measurable]
    have hid : (cdPolytopeEquiv P hd2).symm ∘ polytopeRadialHomeomorph P hd2 = id :=
      funext fun u ↦ (polytopeRadialHomeomorph P hd2).symm_apply_apply u
    rw [hid, Measure.map_id]
  intro S hS0
  let T := toMeasurable (sphereRoundVolume d) S
  have hTm : MeasurableSet T := measurableSet_toMeasurable _ S
  have hT0 : sphereRoundVolume d T = 0 := by rwa [measure_toMeasurable]
  have hμT0 : ((boundaryMeasure P).map (cdPolytopeEquiv P hd2).symm) T = 0 := by
    rw [hμ_map_symm, withDensity_apply _ hTm]
    simp [Measure.restrict_eq_zero.mpr hT0]
  have hμ_img0 : boundaryMeasure P ((cdPolytopeEquiv P hd2).symm ⁻¹' T) = 0 := by
    rwa [Measure.map_apply (cdPolytopeEquiv P hd2).symm.measurable hTm] at hμT0
  have hνT0 : (ν.map (cdPolytopeEquiv P hd2).symm) T = 0 := by
    rw [Measure.map_apply (cdPolytopeEquiv P hd2).symm.measurable hTm]
    exact hac hμ_img0
  exact measure_mono_null (subset_toMeasurable _ S) hνT0

private theorem tendsto_l1_cdBetaSeq (hd : 3 ≤ d) (hd2 : 2 ≤ d) :
    Tendsto (fun k : ℕ ↦
      ∫ u, |smoothProbDensity P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) u -
        polytopeProbDensity P hd2 u| ∂sphereRoundVolume d) atTop (𝓝 0) := by
  have h := (tendsto_l1_smoothProbDensity_polytopeProbDensity P hd).comp (tendsto_cdBetaSeq P)
  refine h.congr fun k ↦ ?_
  dsimp only [Function.comp_apply]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  simp [smoothProbDensityTotal, dite_eq_left (cdBetaSeq_gt P k)]

/-- **Step A of `CD(0, d - 1)` Stability**: uniform `2 ^ (d - 1)` density-tail preservation across
`M_{β_k}` forces every Wasserstein limit marginal `γ_t` on `BoundaryPoint P` to remain absolutely
continuous with respect to `boundaryMeasure P`. -/
private theorem cd_limit_absolutelyContinuous (hd : 3 ≤ d) (hd2 : 2 ≤ d)
    {ν₀ ν₁ : Measure (BoundaryPoint P)} [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hac₀_raw : ν₀ ≪ boundaryMeasure P) (hac₁_raw : ν₁ ≪ boundaryMeasure P)
    (η_k : ∀ k : ℕ,
      Measure C(unitInterval, SmoothBoundary P hd (cdBetaSeq P k) (cdBetaSeq_gt P k)))
    (hη_univ : ∀ k, η_k k Set.univ = 1)
    (hη_tail : ∀ (k : ℕ)
      (B₀ B₁ : Set (SmoothBoundary P hd (cdBetaSeq P k) (cdBetaSeq_gt P k))) (C_dens : ℝ≥0∞),
      MeasurableSet B₀ → MeasurableSet B₁ →
      (∀ s, MeasurableSet s → s ⊆ B₀ →
        (cdEndpointPush P hd hd2 ν₀ k : Measure _) s ≤
          C_dens * smoothBoundaryMeasure P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) s) →
      (∀ s, MeasurableSet s → s ⊆ B₁ →
        (cdEndpointPush P hd hd2 ν₁ k : Measure _) s ≤
          C_dens * smoothBoundaryMeasure P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) s) →
      ∀ (t : unitInterval) (A : Set (SmoothBoundary P hd (cdBetaSeq P k) (cdBetaSeq_gt P k))),
        MeasurableSet A →
        (η_k k).timeMarginal t A ≤
          (2 : ℝ≥0∞) ^ (d - 1) * C_dens *
            smoothBoundaryMeasure P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) A +
            (cdEndpointPush P hd hd2 ν₀ k : Measure _) B₀ᶜ +
            (cdEndpointPush P hd hd2 ν₁ k : Measure _) B₁ᶜ)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (tI : unitInterval)
    {γ_t : ProbabilityMeasure (BoundaryPoint P)}
    (hnarrow_t : Tendsto
      (fun n ↦ cdTimeMarginalPush P hd hd2 (ψ n) (η_k (ψ n)) (hη_univ (ψ n)) tI)
      atTop (𝓝 γ_t)) :
    (γ_t : Measure (BoundaryPoint P)) ≪ boundaryMeasure P := by
  have : IsProbabilityMeasure (boundaryMeasure P) := isProbabilityMeasure_boundaryMeasure P hd2
  set μ := boundaryMeasure P
  have hμ_eq_map : μ =
      ((sphereRoundVolume d).withDensity fun u ↦
        ENNReal.ofReal (polytopeProbDensity P hd2 u)).map (polytopeRadialHomeomorph P hd2) :=
    boundaryMeasure_eq_map_withDensity_polytopeProbDensity P hd2
  let e_P := cdPolytopeEquiv P hd2
  let e_k := cdSmoothEquiv P hd hd2
  let Φ_k := cdPhi P hd hd2
  let Φ_k_inv := cdPhiInv P hd hd2
  have hΦ_meas : ∀ k, Measurable (Φ_k k) := measurable_cdPhi P hd hd2
  have hΦ_inv_meas : ∀ k, Measurable (Φ_k_inv k) := measurable_cdPhiInv P hd hd2
  let m_k : ∀ k : ℕ, Measure (SmoothBoundary P hd (cdBetaSeq P k) (cdBetaSeq_gt P k)) :=
    fun k ↦ smoothBoundaryMeasure P hd (cdBetaSeq P k) (cdBetaSeq_gt P k)
  have hm_k_eq : ∀ k : ℕ, m_k k =
      ((sphereRoundVolume d).withDensity fun u ↦
        ENNReal.ofReal (smoothProbDensity P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) u)).map
        (e_k k) :=
    fun k ↦ smoothBoundaryMeasure_eq_map_withDensity_smoothProbDensity P hd (cdBetaSeq_gt P k)
  have hl1_β := tendsto_l1_cdBetaSeq P hd hd2
  intro A hμA0
  let A_m := toMeasurable μ A
  have hμAm0 : μ A_m = 0 := by rwa [measure_toMeasurable]
  suffices hγAm0 : (γ_t : Measure (BoundaryPoint P)) A_m = 0 by
    exact measure_mono_null (subset_toMeasurable μ A) hγAm0
  let E_bad : ℕ → Set (SmoothSphere d) := fun k ↦
    {u | 2 * smoothProbDensity P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) u <
      polytopeProbDensity P hd2 u}
  have hE_bad_meas : ∀ k, MeasurableSet (E_bad k) := fun k ↦
    measurableSet_lt (measurable_const.mul (measurable_smoothProbDensity P hd (cdBetaSeq_gt P k)))
      (measurable_polytopeProbDensity P hd2)
  have hvol_Ebad_zero : Tendsto (fun k ↦ sphereRoundVolume d (E_bad k)) atTop (𝓝 0) := by
    set c_P := polytopeProbDensityMin P
    have hc_P_pos : 0 < c_P := polytopeProbDensityMin_pos P hd2
    have hmarkov : ∀ k, sphereRoundVolume d (E_bad k) ≤
        ENNReal.ofReal ((2 / c_P) *
          ∫ u, |smoothProbDensity P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) u -
            polytopeProbDensity P hd2 u| ∂sphereRoundVolume d) := by
      intro k
      have hint_diff : Integrable
          (fun u ↦ |smoothProbDensity P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) u -
            polytopeProbDensity P hd2 u|)
          (sphereRoundVolume d) := by
        have hi1 : Integrable (smoothProbDensity P hd (cdBetaSeq P k) (cdBetaSeq_gt P k))
            (sphereRoundVolume d) :=
          (continuous_const.mul
            (continuous_smoothJacobian P (one_le_two.trans hd2)
              (cdBetaSeq_gt P k))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hi2 : Integrable (polytopeProbDensity P hd2) (sphereRoundVolume d) := by
          refine Integrable.mono'
            (integrable_const ((boundaryArea P).toReal⁻¹ *
              (boundaryCircumradius P ^ d / boundaryInradius P)))
            (measurable_polytopeProbDensity P hd2).aestronglyMeasurable
            (Eventually.of_forall fun u ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_pos (polytopeProbDensity_pos P hd2 u)]
          exact mul_le_mul_of_nonneg_left (polytopeJacobian_le P hd2 u) (by positivity)
        exact (hi1.sub hi2).norm
      have hle_mul : ENNReal.ofReal (c_P / 2) * sphereRoundVolume d (E_bad k) ≤
          ENNReal.ofReal
            (∫ u, |smoothProbDensity P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) u -
              polytopeProbDensity P hd2 u| ∂sphereRoundVolume d) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_diff
          (Eventually.of_forall fun _ ↦ abs_nonneg _)]
        calc ENNReal.ofReal (c_P / 2) * sphereRoundVolume d (E_bad k)
            = ∫⁻ _ in E_bad k, ENNReal.ofReal (c_P / 2) ∂sphereRoundVolume d := by simp
          _ ≤ ∫⁻ u in E_bad k, ENNReal.ofReal
                |smoothProbDensity P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) u -
                  polytopeProbDensity P hd2 u| ∂sphereRoundVolume d := by
              refine setLIntegral_mono' (hE_bad_meas k) fun u (hu : 2 * _ < _) ↦
                ENNReal.ofReal_le_ofReal ?_
              have hc_le := polytopeProbDensityMin_le P hd2 u
              have habs : polytopeProbDensity P hd2 u -
                  smoothProbDensity P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) u ≤
                  |smoothProbDensity P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) u -
                    polytopeProbDensity P hd2 u| := by
                rw [abs_sub_comm]
                exact le_abs_self _
              linarith
          _ ≤ ∫⁻ u, ENNReal.ofReal
                |smoothProbDensity P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) u -
                  polytopeProbDensity P hd2 u| ∂sphereRoundVolume d :=
              setLIntegral_le_lintegral _ _
      rw [ENNReal.ofReal_mul (by positivity)]
      have hinv : ENNReal.ofReal (2 / c_P) * ENNReal.ofReal (c_P / 2) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), div_mul_div_cancel₀ hc_P_pos.ne',
          div_self two_ne_zero, ENNReal.ofReal_one]
      calc sphereRoundVolume d (E_bad k)
          = (ENNReal.ofReal (2 / c_P) * ENNReal.ofReal (c_P / 2)) *
              sphereRoundVolume d (E_bad k) := by rw [hinv, one_mul]
        _ = ENNReal.ofReal (2 / c_P) *
              (ENNReal.ofReal (c_P / 2) * sphereRoundVolume d (E_bad k)) := mul_assoc _ _ _
        _ ≤ ENNReal.ofReal (2 / c_P) * ENNReal.ofReal
              (∫ u, |smoothProbDensity P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) u -
                polytopeProbDensity P hd2 u| ∂sphereRoundVolume d) :=
            mul_le_mul_right hle_mul _
    have hrhs_zero : Tendsto (fun k ↦ ENNReal.ofReal ((2 / c_P) *
        ∫ u, |smoothProbDensity P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) u -
          polytopeProbDensity P hd2 u| ∂sphereRoundVolume d)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (hl1_β.const_mul (2 / c_P))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs_zero
      (fun _ ↦ bot_le) hmarkov
  let F_bad : ℕ → Set (BoundaryPoint P) := fun k ↦ e_P.symm ⁻¹' E_bad k
  have hF_bad_meas : ∀ k, MeasurableSet (F_bad k) := fun k ↦ e_P.symm.measurable (hE_bad_meas k)
  have hμ_Fbad_zero : Tendsto (fun k ↦ μ (F_bad k)) atTop (𝓝 0) := by
    have hmap_apply : ∀ k, μ (F_bad k) = (μ.map e_P.symm) (E_bad k) := fun k ↦
      (Measure.map_apply e_P.symm.measurable (hE_bad_meas k)).symm
    simp_rw [hmap_apply]
    have hμ_symm_ac : μ.map e_P.symm ≪ sphereRoundVolume d :=
      map_symm_absolutelyContinuous_sphereRoundVolume P hd2 Measure.AbsolutelyContinuous.rfl
    have : IsFiniteMeasure (sphereRoundVolume d) := by
      unfold sphereRoundVolume
      infer_instance
    exact tendsto_measure_zero_of_absolutelyContinuous hμ_symm_ac hE_bad_meas hvol_Ebad_zero
  have hν₀_Fbad_zero : Tendsto (fun k ↦ ν₀ (F_bad k)) atTop (𝓝 0) :=
    tendsto_measure_zero_of_absolutelyContinuous hac₀_raw hF_bad_meas hμ_Fbad_zero
  have hν₁_Fbad_zero : Tendsto (fun k ↦ ν₁ (F_bad k)) atTop (𝓝 0) :=
    tendsto_measure_zero_of_absolutelyContinuous hac₁_raw hF_bad_meas hμ_Fbad_zero
  have hmk_tendsto : ∀ (U : Set (BoundaryPoint P)), MeasurableSet U →
      Tendsto (fun k ↦ m_k k (Φ_k k ⁻¹' U)) atTop (𝓝 (μ U)) := by
    intro U hU
    have hmk_U : ∀ k, m_k k (Φ_k k ⁻¹' U) =
        ∫⁻ u in e_P ⁻¹' U,
          ENNReal.ofReal (smoothProbDensity P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) u)
          ∂sphereRoundVolume d := by
      intro k
      have hpre : (e_k k) ⁻¹' (Φ_k k ⁻¹' U) = e_P ⁻¹' U := by
        ext u
        simp [Φ_k, cdPhi, e_k, e_P]
      rw [hm_k_eq k, Measure.map_apply (e_k k).measurable (hU.preimage (hΦ_meas k)),
        withDensity_apply _ ((e_k k).measurable (hU.preimage (hΦ_meas k))), hpre]
    have hμ_U : μ U = ∫⁻ u in e_P ⁻¹' U, ENNReal.ofReal (polytopeProbDensity P hd2 u)
        ∂sphereRoundVolume d := by
      rw [hμ_eq_map,
        Measure.map_apply (polytopeRadialHomeomorph P hd2).measurable hU,
        withDensity_apply _ ((polytopeRadialHomeomorph P hd2).measurable hU)]
      rfl
    simp_rw [hmk_U, hμ_U]
    let S_U := e_P ⁻¹' U
    have hint_β : ∀ k, Integrable (smoothProbDensity P hd (cdBetaSeq P k) (cdBetaSeq_gt P k))
        (sphereRoundVolume d) := fun k ↦
      (continuous_const.mul
        (continuous_smoothJacobian P (one_le_two.trans hd2)
          (cdBetaSeq_gt P k))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_P : Integrable (polytopeProbDensity P hd2) (sphereRoundVolume d) := by
      refine Integrable.mono'
        (integrable_const ((boundaryArea P).toReal⁻¹ *
          (boundaryCircumradius P ^ d / boundaryInradius P)))
        (measurable_polytopeProbDensity P hd2).aestronglyMeasurable
        (Eventually.of_forall fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (polytopeProbDensity_pos P hd2 u)]
      exact mul_le_mul_of_nonneg_left (polytopeJacobian_le P hd2 u) (by positivity)
    have heq_real : ∀ k,
        ∫⁻ u in S_U,
            ENNReal.ofReal (smoothProbDensity P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) u)
            ∂sphereRoundVolume d =
          ENNReal.ofReal (∫ u in S_U,
            smoothProbDensity P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) u
            ∂sphereRoundVolume d) := fun k ↦
      (ofReal_integral_eq_lintegral_ofReal (hint_β k).integrableOn
        (Eventually.of_forall fun u ↦ (smoothProbDensity_pos P hd (cdBetaSeq_gt P k) u).le)).symm
    have heq_P_real : ∫⁻ u in S_U, ENNReal.ofReal (polytopeProbDensity P hd2 u)
          ∂sphereRoundVolume d =
        ENNReal.ofReal (∫ u in S_U, polytopeProbDensity P hd2 u ∂sphereRoundVolume d) :=
      (ofReal_integral_eq_lintegral_ofReal hint_P.integrableOn
        (Eventually.of_forall fun u ↦ (polytopeProbDensity_pos P hd2 u).le)).symm
    change Tendsto
      (fun k ↦ ∫⁻ u in S_U,
        ENNReal.ofReal (smoothProbDensity P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) u)
        ∂sphereRoundVolume d) atTop
      (𝓝 (∫⁻ u in S_U, ENNReal.ofReal (polytopeProbDensity P hd2 u) ∂sphereRoundVolume d))
    simp_rw [heq_real, heq_P_real]
    refine ENNReal.tendsto_ofReal ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hl1_β
    rw [Real.norm_eq_abs, ← integral_sub (hint_β k).integrableOn hint_P.integrableOn]
    exact abs_integral_le_integral_abs.trans
      (setIntegral_le_integral ((hint_β k).sub hint_P).norm
        (Eventually.of_forall fun _ ↦ abs_nonneg _))
  refine nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add fun ε_nn hε_nn _ ↦ ?_)
  rw [zero_add]
  set ε : ℝ≥0∞ := (ε_nn : ℝ≥0∞)
  have hε : 0 < ε := ENNReal.coe_pos.mpr hε_nn
  have htail_ac : ∀ (ν : Measure (BoundaryPoint P)), [IsFiniteMeasure ν] → ν ≪ μ →
      Tendsto (fun M : ℕ ↦ ν {x | (M : ℝ≥0∞) < ν.rnDeriv μ x}) atTop (𝓝 0) := by
    intro ν _ hac_ν
    have hlt_top : ∫⁻ x, ν.rnDeriv μ x ∂μ < ∞ :=
      Measure.lintegral_rnDeriv_le.trans_lt (measure_lt_top ν univ)
    have heq_M : ∀ M : ℕ, ν {x | (M : ℝ≥0∞) < ν.rnDeriv μ x} =
        ∫⁻ x, {x | (M : ℝ≥0∞) < ν.rnDeriv μ x}.indicator (ν.rnDeriv μ) x ∂μ := fun M ↦ by
      let S_M : Set (BoundaryPoint P) := {x | (M : ℝ≥0∞) < ν.rnDeriv μ x}
      have hmM : MeasurableSet S_M :=
        measurableSet_lt measurable_const (Measure.measurable_rnDeriv ν μ)
      show ν S_M = ∫⁻ x, S_M.indicator (ν.rnDeriv μ) x ∂μ
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν μ hac_ν]
      rw [withDensity_apply _ hmM, lintegral_indicator hmM]
    simp_rw [heq_M]
    have hlim0 := tendsto_lintegral_of_dominated_convergence (ν.rnDeriv μ)
      (fun M ↦ (Measure.measurable_rnDeriv ν μ).indicator
        (measurableSet_lt measurable_const (Measure.measurable_rnDeriv ν μ)))
      (fun _ ↦ Eventually.of_forall fun x ↦ indicator_le_self _ _ x) hlt_top.ne
      ((ν.rnDeriv_lt_top μ).mono fun x hx ↦ by
        obtain ⟨M₀, hM₀⟩ := exists_nat_gt (ν.rnDeriv μ x).toReal
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop M₀] with M hM
        have hle : ν.rnDeriv μ x ≤ (M : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_toReal hx.ne]
          exact (ENNReal.ofReal_le_ofReal (hM₀.le.trans (Nat.cast_le.mpr hM))).trans_eq
            (ENNReal.ofReal_natCast M)
        exact (indicator_of_notMem (not_lt.mpr hle) _).symm)
    simpa using hlim0
  obtain ⟨M₀, hM₀⟩ := ENNReal.tendsto_atTop_zero.mp (htail_ac ν₀ hac₀_raw)
    ((ε / 2) / 2) (ENNReal.half_pos (ENNReal.half_pos hε.ne').ne')
  obtain ⟨M₁, hM₁⟩ := ENNReal.tendsto_atTop_zero.mp (htail_ac ν₁ hac₁_raw)
    ((ε / 2) / 2) (ENNReal.half_pos (ENNReal.half_pos hε.ne').ne')
  let M : ℕ := max M₀ M₁
  have hν₀_M : ν₀ {x | (M : ℝ≥0∞) < ν₀.rnDeriv μ x} ≤ (ε / 2) / 2 := hM₀ M (le_max_left _ _)
  have hν₁_M : ν₁ {x | (M : ℝ≥0∞) < ν₁.rnDeriv μ x} ≤ (ε / 2) / 2 := hM₁ M (le_max_right _ _)
  set C_tail : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (d - 1) * (2 * (M : ℝ≥0∞))
  have hC_tail_fin : C_tail ≠ ∞ := by
    dsimp only [C_tail]
    finiteness
  have hη_open_pos : 0 < ((ε / 2) / 2) / (C_tail + 1) :=
    ENNReal.div_pos (ENNReal.half_pos (ENNReal.half_pos hε.ne').ne').ne' (by finiteness)
  obtain ⟨U, hAm_U, hU_open, hμU_lt⟩ :=
    exists_isOpen_lt_of_lt A_m (((ε / 2) / 2) / (C_tail + 1)) (by rw [hμAm0]; exact hη_open_pos)
  have hC_μU : C_tail * μ U ≤ (ε / 2) / 2 := by
    calc C_tail * μ U
        ≤ (C_tail + 1) * (((ε / 2) / 2) / (C_tail + 1)) :=
          mul_le_mul le_self_add hμU_lt.le bot_le (by finiteness)
      _ = (ε / 2) / 2 :=
          ENNReal.mul_div_cancel (by positivity) (by finiteness)
  have hσ_U_bound : ∀ k : ℕ,
      (cdTimeMarginalPush P hd hd2 k (η_k k) (hη_univ k) tI : Measure (BoundaryPoint P)) U ≤
        C_tail * m_k k (Φ_k k ⁻¹' U) +
          (ν₀ {x | (M : ℝ≥0∞) < ν₀.rnDeriv μ x} + ν₀ (F_bad k)) +
          (ν₁ {x | (M : ℝ≥0∞) < ν₁.rnDeriv μ x} + ν₁ (F_bad k)) := by
    intro k
    let S₀ : Set (BoundaryPoint P) := {x | ν₀.rnDeriv μ x ≤ (M : ℝ≥0∞)} \ F_bad k
    let S₁ : Set (BoundaryPoint P) := {x | ν₁.rnDeriv μ x ≤ (M : ℝ≥0∞)} \ F_bad k
    have hS₀_m : MeasurableSet S₀ :=
      (measurableSet_le (Measure.measurable_rnDeriv ν₀ μ) measurable_const).diff (hF_bad_meas k)
    have hS₁_m : MeasurableSet S₁ :=
      (measurableSet_le (Measure.measurable_rnDeriv ν₁ μ) measurable_const).diff (hF_bad_meas k)
    let B₀_k := Φ_k k ⁻¹' S₀
    let B₁_k := Φ_k k ⁻¹' S₁
    have hB₀_m : MeasurableSet B₀_k := hS₀_m.preimage (hΦ_meas k)
    have hB₁_m : MeasurableSet B₁_k := hS₁_m.preimage (hΦ_meas k)
    have hμ_le_2mk : ∀ (s : Set (SmoothBoundary P hd (cdBetaSeq P k) (cdBetaSeq_gt P k))),
        MeasurableSet s → Disjoint (Φ_k_inv k ⁻¹' s) (F_bad k) →
        μ (Φ_k_inv k ⁻¹' s) ≤ 2 * m_k k s := by
      intro s hs hdisj
      let s_P := Φ_k_inv k ⁻¹' s
      have hsP_m : MeasurableSet s_P := hs.preimage (hΦ_inv_meas k)
      have hpre_eq : (e_k k) ⁻¹' s = e_P ⁻¹' s_P := by
        ext u
        simp [s_P, Φ_k_inv, cdPhiInv, e_k, e_P]
      rw [hμ_eq_map,
        Measure.map_apply (polytopeRadialHomeomorph P hd2).measurable hsP_m,
        withDensity_apply _ ((polytopeRadialHomeomorph P hd2).measurable hsP_m),
        hm_k_eq k, Measure.map_apply (e_k k).measurable hs,
        withDensity_apply _ ((e_k k).measurable hs), hpre_eq]
      change ∫⁻ u in e_P ⁻¹' s_P, ENNReal.ofReal (polytopeProbDensity P hd2 u)
          ∂sphereRoundVolume d ≤
        2 * ∫⁻ u in e_P ⁻¹' s_P,
          ENNReal.ofReal (smoothProbDensity P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) u)
          ∂sphereRoundVolume d
      rw [← lintegral_const_mul 2
        (measurable_smoothProbDensity P hd (cdBetaSeq_gt P k)).ennreal_ofReal]
      refine setLIntegral_mono' (e_P.measurable hsP_m) fun u hu ↦ ?_
      have hnot_bad : u ∉ E_bad k := by
        intro hbad
        have hx_sP : e_P u ∈ s_P := hu
        have hx_Fbad : e_P u ∈ F_bad k := by simpa [F_bad] using hbad
        exact Set.disjoint_left.mp hdisj hx_sP hx_Fbad
      have hle_p : polytopeProbDensity P hd2 u ≤
          2 * smoothProbDensity P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) u := not_lt.mp hnot_bad
      calc ENNReal.ofReal (polytopeProbDensity P hd2 u)
          ≤ ENNReal.ofReal (2 * smoothProbDensity P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) u) :=
            ENNReal.ofReal_le_ofReal hle_p
        _ = 2 * ENNReal.ofReal (smoothProbDensity P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) u) := by
            rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    have hdom_i : ∀ (ν : Measure (BoundaryPoint P)) [IsFiniteMeasure ν]
        (μ_i : ProbabilityMeasure (SmoothBoundary P hd (cdBetaSeq P k) (cdBetaSeq_gt P k)))
        (S_i : Set (BoundaryPoint P)),
        ν ≪ μ →
        ((μ_i : ProbabilityMeasure _) : Measure _) = ν.map (Φ_k_inv k) →
        S_i = {x | ν.rnDeriv μ x ≤ (M : ℝ≥0∞)} \ F_bad k →
        ∀ s, MeasurableSet s → s ⊆ Φ_k k ⁻¹' S_i →
          ((μ_i : ProbabilityMeasure _) : Measure _) s ≤ (2 * (M : ℝ≥0∞)) * m_k k s := by
      intro ν _ μ_i S_i hac_ν hμ_map hSi_eq s hs hs_sub
      rw [hμ_map, Measure.map_apply (hΦ_inv_meas k) hs]
      let s_P := Φ_k_inv k ⁻¹' s
      have hsP_m : MeasurableSet s_P := hs.preimage (hΦ_inv_meas k)
      have hsP_sub : s_P ⊆ S_i := by
        intro y hy
        have := hs_sub hy
        simpa [Φ_k, Φ_k_inv, cdPhi_cdPhiInv P hd hd2 k y] using this
      have hdisj : Disjoint s_P (F_bad k) := by
        rw [Set.disjoint_left]
        intro y hy hy_bad
        have hyS := hsP_sub hy
        rw [hSi_eq] at hyS
        exact hyS.2 hy_bad
      have hν_sP : ν s_P ≤ (M : ℝ≥0∞) * μ s_P := by
        conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν μ hac_ν]
        rw [withDensity_apply _ hsP_m]
        calc ∫⁻ x in s_P, ν.rnDeriv μ x ∂μ
            ≤ ∫⁻ _ in s_P, (M : ℝ≥0∞) ∂μ := by
              refine setLIntegral_mono' hsP_m fun y hy ↦ ?_
              have hyS := hsP_sub hy
              rw [hSi_eq] at hyS
              exact hyS.1
          _ = (M : ℝ≥0∞) * μ s_P := by simp
      calc ν s_P ≤ (M : ℝ≥0∞) * μ s_P := hν_sP
        _ ≤ (M : ℝ≥0∞) * (2 * m_k k s) := mul_le_mul_right (hμ_le_2mk s hs hdisj) _
        _ = (2 * (M : ℝ≥0∞)) * m_k k s := by ring
    have hcompl_i : ∀ (ν : Measure (BoundaryPoint P))
        (μ_i : ProbabilityMeasure (SmoothBoundary P hd (cdBetaSeq P k) (cdBetaSeq_gt P k)))
        (S_i : Set (BoundaryPoint P)),
        MeasurableSet S_i →
        ((μ_i : ProbabilityMeasure _) : Measure _) = ν.map (Φ_k_inv k) →
        S_i = {x | ν.rnDeriv μ x ≤ (M : ℝ≥0∞)} \ F_bad k →
        ((μ_i : ProbabilityMeasure _) : Measure _) (Φ_k k ⁻¹' S_i)ᶜ ≤
          ν {x | (M : ℝ≥0∞) < ν.rnDeriv μ x} + ν (F_bad k) := by
      intro ν μ_i S_i hSi_m hμ_map hSi_eq
      rw [hμ_map, Measure.map_apply (hΦ_inv_meas k) (hSi_m.preimage (hΦ_meas k)).compl]
      have hsub : Φ_k_inv k ⁻¹' (Φ_k k ⁻¹' S_i)ᶜ ⊆
          {x | (M : ℝ≥0∞) < ν.rnDeriv μ x} ∪ F_bad k := by
        intro y hy
        have hy_not : y ∉ S_i := by
          simpa [Φ_k, Φ_k_inv, cdPhi_cdPhiInv P hd hd2 k y] using hy
        rw [hSi_eq, Set.mem_sdiff, not_and_or, not_not] at hy_not
        rcases hy_not with hnot_le | hbad
        · change ¬ ν.rnDeriv μ y ≤ (M : ℝ≥0∞) at hnot_le
          exact Or.inl (not_le.mp hnot_le)
        · exact Or.inr hbad
      exact (measure_mono hsub).trans (measure_union_le _ _)
    have htail_U := hη_tail k B₀_k B₁_k (2 * (M : ℝ≥0∞)) hB₀_m hB₁_m
      (hdom_i ν₀ (cdEndpointPush P hd hd2 ν₀ k) S₀ hac₀_raw rfl rfl)
      (hdom_i ν₁ (cdEndpointPush P hd hd2 ν₁ k) S₁ hac₁_raw rfl rfl)
      tI (Φ_k k ⁻¹' U) (hU_open.measurableSet.preimage (hΦ_meas k))
    have hσ_apply :
        (cdTimeMarginalPush P hd hd2 k (η_k k) (hη_univ k) tI : Measure (BoundaryPoint P)) U =
          (η_k k).timeMarginal tI (Φ_k k ⁻¹' U) :=
      Measure.map_apply (hΦ_meas k) hU_open.measurableSet
    rw [hσ_apply]
    refine htail_U.trans (add_le_add (add_le_add le_rfl ?_) ?_)
    · exact hcompl_i ν₀ (cdEndpointPush P hd hd2 ν₀ k) S₀ hS₀_m rfl rfl
    · exact hcompl_i ν₁ (cdEndpointPush P hd hd2 ν₁ k) S₁ hS₁_m rfl rfl
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hnarrow_t hU_open
  have hrhs_lim : Tendsto (fun n ↦
      C_tail * m_k (ψ n) (Φ_k (ψ n) ⁻¹' U) +
        (ν₀ {x | (M : ℝ≥0∞) < ν₀.rnDeriv μ x} + ν₀ (F_bad (ψ n))) +
        (ν₁ {x | (M : ℝ≥0∞) < ν₁.rnDeriv μ x} + ν₁ (F_bad (ψ n))))
      atTop (𝓝 (C_tail * μ U +
        (ν₀ {x | (M : ℝ≥0∞) < ν₀.rnDeriv μ x} + 0) +
        (ν₁ {x | (M : ℝ≥0∞) < ν₁.rnDeriv μ x} + 0))) := by
    have hm1 : Tendsto (fun n ↦ C_tail * m_k (ψ n) (Φ_k (ψ n) ⁻¹' U)) atTop
        (𝓝 (C_tail * μ U)) :=
      ENNReal.Tendsto.const_mul
        ((hmk_tendsto U hU_open.measurableSet).comp hψ.tendsto_atTop) (Or.inr hC_tail_fin)
    have hm2 : Tendsto (fun n ↦ ν₀ {x | (M : ℝ≥0∞) < ν₀.rnDeriv μ x} + ν₀ (F_bad (ψ n)))
        atTop (𝓝 (ν₀ {x | (M : ℝ≥0∞) < ν₀.rnDeriv μ x} + 0)) :=
      tendsto_const_nhds.add (hν₀_Fbad_zero.comp hψ.tendsto_atTop)
    have hm3 : Tendsto (fun n ↦ ν₁ {x | (M : ℝ≥0∞) < ν₁.rnDeriv μ x} + ν₁ (F_bad (ψ n)))
        atTop (𝓝 (ν₁ {x | (M : ℝ≥0∞) < ν₁.rnDeriv μ x} + 0)) :=
      tendsto_const_nhds.add (hν₁_Fbad_zero.comp hψ.tendsto_atTop)
    exact (hm1.add hm2).add hm3
  calc (γ_t : Measure (BoundaryPoint P)) A_m
      ≤ (γ_t : Measure (BoundaryPoint P)) U := measure_mono hAm_U
    _ ≤ liminf
          (fun n ↦ (cdTimeMarginalPush P hd hd2 (ψ n) (η_k (ψ n)) (hη_univ (ψ n)) tI :
            Measure (BoundaryPoint P)) U) atTop := hport
    _ ≤ liminf (fun n ↦ C_tail * m_k (ψ n) (Φ_k (ψ n) ⁻¹' U) +
          (ν₀ {x | (M : ℝ≥0∞) < ν₀.rnDeriv μ x} + ν₀ (F_bad (ψ n))) +
          (ν₁ {x | (M : ℝ≥0∞) < ν₁.rnDeriv μ x} + ν₁ (F_bad (ψ n)))) atTop :=
        liminf_le_liminf (Eventually.of_forall fun n ↦ hσ_U_bound (ψ n))
    _ = C_tail * μ U + ν₀ {x | (M : ℝ≥0∞) < ν₀.rnDeriv μ x} +
          ν₁ {x | (M : ℝ≥0∞) < ν₁.rnDeriv μ x} := by
        simpa only [add_zero] using hrhs_lim.liminf_eq
    _ ≤ (ε / 2) / 2 + (ε / 2) / 2 + (ε / 2) / 2 :=
          add_le_add (add_le_add hC_μU hν₀_M) hν₁_M
    _ ≤ ε := by
        rw [ENNReal.add_halves (ε / 2)]
        calc ε / 2 + (ε / 2) / 2 ≤ ε / 2 + ε / 2 :=
              add_le_add le_rfl ENNReal.half_le_self
          _ = ε := ENNReal.add_halves ε

/-- **Step B of `CD(0, d - 1)` Stability**: Rényi power-integral concavity passes from
`M_{β_{ψ n}}` to the Wasserstein limit marginal `γ_t` on `BoundaryPoint P` for every
`N' ≥ d - 1`. -/
private theorem cd_limit_lintegral_rnDeriv_rpow_ge (hd : 3 ≤ d) (hd2 : 2 ≤ d)
    {ν₀ ν₁ : Measure (BoundaryPoint P)} [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hac₀_raw : ν₀ ≪ boundaryMeasure P) (hac₁_raw : ν₁ ≪ boundaryMeasure P)
    (η_k : ∀ k : ℕ,
      Measure C(unitInterval, SmoothBoundary P hd (cdBetaSeq P k) (cdBetaSeq_gt P k)))
    (hη_univ : ∀ k, η_k k Set.univ = 1)
    (hη_ac : ∀ (k : ℕ) (t : unitInterval),
      (η_k k).timeMarginal t ≪ smoothBoundaryMeasure P hd (cdBetaSeq P k) (cdBetaSeq_gt P k))
    (hη_renyi : ∀ (k : ℕ) (t : unitInterval) (N' : ℝ), (d : ℝ) - 1 ≤ N' →
      TauCeti.renyiEntropy N' (smoothBoundaryMeasure P hd (cdBetaSeq P k) (cdBetaSeq_gt P k))
        ((η_k k).timeMarginal t) ≤
        (1 - (t : ℝ)) *
          TauCeti.renyiEntropy N' (smoothBoundaryMeasure P hd (cdBetaSeq P k) (cdBetaSeq_gt P k))
            (cdEndpointPush P hd hd2 ν₀ k : Measure _) +
        (t : ℝ) *
          TauCeti.renyiEntropy N' (smoothBoundaryMeasure P hd (cdBetaSeq P k) (cdBetaSeq_gt P k))
            (cdEndpointPush P hd hd2 ν₁ k : Measure _))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {t : ℝ} (ht : t ∈ Icc 0 1)
    {γ_t : ProbabilityMeasure (BoundaryPoint P)}
    (hnarrow_t : Tendsto
      (fun n ↦ cdTimeMarginalPush P hd hd2 (ψ n) (η_k (ψ n)) (hη_univ (ψ n)) ⟨t, ht⟩)
      atTop (𝓝 γ_t))
    (hac_γt : (γ_t : Measure (BoundaryPoint P)) ≪ boundaryMeasure P)
    {N' : ℝ} (hN' : (d : ℝ) - 1 ≤ N') :
    ENNReal.ofReal (1 - t) * ∫⁻ x, ν₀.rnDeriv (boundaryMeasure P) x ^ (1 - N'⁻¹)
        ∂boundaryMeasure P +
      ENNReal.ofReal t * ∫⁻ x, ν₁.rnDeriv (boundaryMeasure P) x ^ (1 - N'⁻¹)
        ∂boundaryMeasure P ≤
      ∫⁻ x, (γ_t : Measure (BoundaryPoint P)).rnDeriv (boundaryMeasure P) x ^ (1 - N'⁻¹)
        ∂boundaryMeasure P := by
  have : IsProbabilityMeasure (boundaryMeasure P) := isProbabilityMeasure_boundaryMeasure P hd2
  have hN_gt1 : (1 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hN'_gt1 : 1 < N' := lt_of_lt_of_le hN_gt1 hN'
  have hN'0 : 0 < N' := one_pos.trans hN'_gt1
  set μ := boundaryMeasure P
  have hμ_eq_map : μ =
      ((sphereRoundVolume d).withDensity fun u ↦
        ENNReal.ofReal (polytopeProbDensity P hd2 u)).map (polytopeRadialHomeomorph P hd2) :=
    boundaryMeasure_eq_map_withDensity_polytopeProbDensity P hd2
  let tI : unitInterval := ⟨t, ht⟩
  let e_P := cdPolytopeEquiv P hd2
  let e_k := cdSmoothEquiv P hd hd2
  let Φ_k := cdPhi P hd hd2
  let Φ_k_inv := cdPhiInv P hd hd2
  have hΦ_meas : ∀ k, Measurable (Φ_k k) := measurable_cdPhi P hd hd2
  set lam₀ : Measure (SmoothSphere d) := ν₀.map e_P.symm
  set lam₁ : Measure (SmoothSphere d) := ν₁.map e_P.symm
  have hlam₀_ac : lam₀ ≪ sphereRoundVolume d :=
    map_symm_absolutelyContinuous_sphereRoundVolume P hd2 hac₀_raw
  have hlam₁_ac : lam₁ ≪ sphereRoundVolume d :=
    map_symm_absolutelyContinuous_sphereRoundVolume P hd2 hac₁_raw
  have hμ₀_k_coe : ∀ k,
      (cdEndpointPush P hd hd2 ν₀ k : Measure _) = lam₀.map (e_k k) := fun k ↦ by
    change ν₀.map (Φ_k_inv k) = lam₀.map (e_k k)
    dsimp only [lam₀, Φ_k_inv, cdPhiInv]
    exact (Measure.map_map (e_k k).measurable e_P.symm.measurable).symm
  have hμ₁_k_coe : ∀ k,
      (cdEndpointPush P hd hd2 ν₁ k : Measure _) = lam₁.map (e_k k) := fun k ↦ by
    change ν₁.map (Φ_k_inv k) = lam₁.map (e_k k)
    dsimp only [lam₁, Φ_k_inv, cdPhiInv]
    exact (Measure.map_map (e_k k).measurable e_P.symm.measurable).symm
  let m_k : ∀ k : ℕ, Measure (SmoothBoundary P hd (cdBetaSeq P k) (cdBetaSeq_gt P k)) :=
    fun k ↦ smoothBoundaryMeasure P hd (cdBetaSeq P k) (cdBetaSeq_gt P k)
  have hm_k_eq : ∀ k : ℕ, m_k k =
      ((sphereRoundVolume d).withDensity fun u ↦
        ENNReal.ofReal (smoothProbDensity P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) u)).map
        (e_k k) :=
    fun k ↦ smoothBoundaryMeasure_eq_map_withDensity_smoothProbDensity P hd (cdBetaSeq_gt P k)
  let volS := sphereRoundVolume d
  have : IsFiniteMeasure volS := by unfold volS sphereRoundVolume; infer_instance
  let p_P := polytopeProbDensity P hd2
  let p_k : ℕ → SmoothSphere d → ℝ := fun k ↦
    smoothProbDensity P hd (cdBetaSeq P k) (cdBetaSeq_gt P k)
  have hm_pP_fin : IsFiniteMeasure (volS.withDensity fun u ↦ ENNReal.ofReal (p_P u)) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h1 : μ Set.univ = 1 := measure_univ
    rw [hμ_eq_map, Measure.map_apply (polytopeRadialHomeomorph P hd2).measurable MeasurableSet.univ,
      preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    exact h1.trans_lt ENNReal.one_lt_top
  have hm_pk_fin : ∀ k : ℕ,
      IsFiniteMeasure (volS.withDensity fun u ↦ ENNReal.ofReal (p_k k u)) := fun k ↦ by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have h1 : m_k k Set.univ = 1 := measure_univ
    rw [hm_k_eq k, Measure.map_apply (e_k k).measurable MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
    exact h1.trans_lt ENNReal.one_lt_top
  have hbridge_P : ∀ (ν : Measure (BoundaryPoint P)), [IsProbabilityMeasure ν] → ν ≪ μ →
      ∫⁻ x, ν.rnDeriv μ x ^ (1 - N'⁻¹) ∂μ =
        ∫⁻ u, (ν.map e_P.symm).rnDeriv volS u ^ (1 - N'⁻¹) *
          ENNReal.ofReal (p_P u) ^ (N'⁻¹) ∂volS := by
    intro ν _ hac_ν
    have hlam_ac : ν.map e_P.symm ≪ volS :=
      map_symm_absolutelyContinuous_sphereRoundVolume P hd2 hac_ν
    have hmap_back : (ν.map e_P.symm).map e_P = ν := by
      rw [Measure.map_map e_P.measurable e_P.symm.measurable,
        show (e_P : SmoothSphere d → BoundaryPoint P) ∘ e_P.symm = id from
          funext e_P.apply_symm_apply, Measure.map_id]
    have hμ_eq_eP : μ = (volS.withDensity fun u ↦ ENNReal.ofReal (p_P u)).map e_P :=
      boundaryMeasure_eq_map_withDensity_polytopeProbDensity P hd2
    have hS1 := TauCeti.renyiEntropy_eq_neg_lintegral_rpow (m := μ) (μ := ν) hN'_gt1
    have hS2 := renyiEntropy_map_withDensity_pos e_P hlam_ac
      (measurable_polytopeProbDensity P hd2) (polytopeProbDensity_pos P hd2) hm_pP_fin hN'_gt1
    rw [← hμ_eq_eP, hmap_back] at hS2
    have heq := hS1.symm.trans hS2
    exact EReal.coe_ennreal_injective (neg_injective heq)
  let lam_tk : ℕ → Measure (SmoothSphere d) := fun k ↦
    ((η_k k).timeMarginal tI).map (e_k k).symm
  have hlam_tk_prob : ∀ k, IsProbabilityMeasure (lam_tk k) := fun k ↦ by
    have : IsProbabilityMeasure (η_k k) := ⟨hη_univ k⟩
    dsimp only [lam_tk]
    infer_instance
  have hlam_tk_ac : ∀ k, lam_tk k ≪ volS := fun k ↦ by
    intro S hS0
    let T := toMeasurable volS S
    have hTm : MeasurableSet T := measurableSet_toMeasurable volS S
    have hT0 : volS T = 0 := by rwa [measure_toMeasurable]
    have hmk_0 : m_k k ((e_k k).symm ⁻¹' T) = 0 := by
      rw [hm_k_eq k, Measure.map_apply (e_k k).measurable (hTm.preimage (e_k k).symm.measurable),
        withDensity_apply _ ((e_k k).measurable (hTm.preimage (e_k k).symm.measurable))]
      have hpre : (e_k k) ⁻¹' ((e_k k).symm ⁻¹' T) = T := by
        ext u; simp
      have hT0' : sphereRoundVolume d T = 0 := hT0
      rw [hpre]
      simp [Measure.restrict_eq_zero.mpr hT0']
    have hη_0 : (η_k k).timeMarginal tI ((e_k k).symm ⁻¹' T) = 0 := hη_ac k tI hmk_0
    have hlam_T0 : lam_tk k T = 0 := by
      rwa [Measure.map_apply (e_k k).symm.measurable hTm]
    exact measure_mono_null (subset_toMeasurable volS S) hlam_T0
  let σ_prob : ∀ k, ProbabilityMeasure (BoundaryPoint P) :=
    fun k ↦ cdTimeMarginalPush P hd hd2 k (η_k k) (hη_univ k) tI
  have hσ_ac_μ : ∀ k, (σ_prob k : Measure (BoundaryPoint P)) ≪ μ := fun k ↦ by
    intro S hS0
    let T := toMeasurable μ S
    have hTm : MeasurableSet T := measurableSet_toMeasurable μ S
    have hT0 : μ T = 0 := by rwa [measure_toMeasurable]
    rw [hμ_eq_map,
      Measure.map_apply (polytopeRadialHomeomorph P hd2).measurable hTm,
      withDensity_apply _ ((polytopeRadialHomeomorph P hd2).measurable hTm)] at hT0
    set c_P := polytopeProbDensityMin P
    have hc_pos : 0 < c_P := polytopeProbDensityMin_pos P hd2
    have hle : ENNReal.ofReal c_P * volS (e_P ⁻¹' T) ≤ 0 := by
      calc ENNReal.ofReal c_P * volS (e_P ⁻¹' T)
          = ∫⁻ _ in e_P ⁻¹' T, ENNReal.ofReal c_P ∂volS := by simp
        _ ≤ ∫⁻ u in e_P ⁻¹' T, ENNReal.ofReal (p_P u) ∂volS :=
            setLIntegral_mono' (e_P.measurable hTm) fun u _ ↦
              ENNReal.ofReal_le_ofReal (polytopeProbDensityMin_le P hd2 u)
        _ = 0 := hT0
    have hvol0 : volS (e_P ⁻¹' T) = 0 :=
      (mul_eq_zero.mp (nonpos_iff_eq_zero.mp hle)).resolve_left (ENNReal.ofReal_pos.mpr hc_pos).ne'
    have hlam0 : lam_tk k (e_P ⁻¹' T) = 0 := hlam_tk_ac k hvol0
    have hσ_T0 : (σ_prob k : Measure (BoundaryPoint P)) T = 0 := by
      change (((η_k k).timeMarginal tI).map (Φ_k k)) T = 0
      rw [Measure.map_apply (hΦ_meas k) hTm]
      have hpre : Φ_k k ⁻¹' T = (e_k k).symm ⁻¹' (e_P ⁻¹' T) := rfl
      rw [hpre, ← Measure.map_apply (e_k k).symm.measurable (e_P.measurable hTm)]
      exact hlam0
    exact measure_mono_null (subset_toMeasurable μ S) hσ_T0
  have hl1_β := tendsto_l1_cdBetaSeq P hd hd2
  let err : ℕ → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal (∫ u, |p_k k u - p_P u| ∂volS) ^ (N'⁻¹)
  have herr_zero : Tendsto err atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ ENNReal.ofReal (∫ u, |p_k k u - p_P u| ∂volS)) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hl1_β
    have hrpow := ((ENNReal.continuous_rpow_const (y := N'⁻¹)).tendsto 0).comp h0
    rw [ENNReal.zero_rpow_of_pos (inv_pos.mpr hN'0)] at hrpow
    exact hrpow
  have hint_diff_k : ∀ k, Integrable (fun u ↦ |p_k k u - p_P u|) volS := fun k ↦ by
    have hi1 : Integrable (p_k k) volS :=
      (continuous_const.mul
        (continuous_smoothJacobian P (one_le_two.trans hd2)
          (cdBetaSeq_gt P k))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable p_P volS := by
      refine Integrable.mono'
        (integrable_const ((boundaryArea P).toReal⁻¹ *
          (boundaryCircumradius P ^ d / boundaryInradius P)))
        (measurable_polytopeProbDensity P hd2).aestronglyMeasurable
        (Eventually.of_forall fun u ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (polytopeProbDensity_pos P hd2 u)]
      exact mul_le_mul_of_nonneg_left (polytopeJacobian_le P hd2 u) (by positivity)
    exact (hi1.sub hi2).norm
  have hint_diff_symm : ∀ k, Integrable (fun u ↦ |p_P u - p_k k u|) volS := fun k ↦ by
    simp_rw [abs_sub_comm (p_P _) (p_k k _)]
    exact hint_diff_k k
  have hstep_k : ∀ k : ℕ,
      ENNReal.ofReal (1 - t) * ∫⁻ x, ν₀.rnDeriv μ x ^ (1 - N'⁻¹) ∂μ +
        ENNReal.ofReal t * ∫⁻ x, ν₁.rnDeriv μ x ^ (1 - N'⁻¹) ∂μ ≤
        ∫⁻ x, (σ_prob k : Measure (BoundaryPoint P)).rnDeriv μ x ^ (1 - N'⁻¹) ∂μ +
          2 * err k := by
    intro k
    have : IsProbabilityMeasure (η_k k) := ⟨hη_univ k⟩
    have : IsProbabilityMeasure (lam_tk k) := hlam_tk_prob k
    have hren_k := hη_renyi k tI N' hN'
    have hmap_tk : (lam_tk k).map (e_k k) = (η_k k).timeMarginal tI := by
      dsimp only [lam_tk]
      rw [Measure.map_map (e_k k).measurable (e_k k).symm.measurable,
        show (e_k k : SmoothSphere d → _) ∘ (e_k k).symm = id from funext (e_k k).apply_symm_apply,
        Measure.map_id]
    have hS_tk := renyiEntropy_map_withDensity_pos (e_k k) (hlam_tk_ac k)
      (measurable_smoothProbDensity P hd (cdBetaSeq_gt P k))
      (smoothProbDensity_pos P hd (cdBetaSeq_gt P k)) (hm_pk_fin k) hN'_gt1
    rw [← hm_k_eq k, hmap_tk] at hS_tk
    have hS_0k := renyiEntropy_map_withDensity_pos (e_k k) hlam₀_ac
      (measurable_smoothProbDensity P hd (cdBetaSeq_gt P k))
      (smoothProbDensity_pos P hd (cdBetaSeq_gt P k)) (hm_pk_fin k) hN'_gt1
    rw [← hm_k_eq k, ← hμ₀_k_coe k] at hS_0k
    have hS_1k := renyiEntropy_map_withDensity_pos (e_k k) hlam₁_ac
      (measurable_smoothProbDensity P hd (cdBetaSeq_gt P k))
      (smoothProbDensity_pos P hd (cdBetaSeq_gt P k)) (hm_pk_fin k) hN'_gt1
    rw [← hm_k_eq k, ← hμ₁_k_coe k] at hS_1k
    have h1mt_cast : (1 : EReal) - ((tI : ℝ) : EReal) = ((1 - (tI : ℝ) : ℝ) : EReal) := by
      norm_cast
    rw [hS_tk, hS_0k, hS_1k, h1mt_cast,
      ← EReal.neg_coe_ennreal_ofReal_mul_add_ofReal_mul (sub_nonneg.mpr tI.2.2) tI.2.1,
      EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff] at hren_k
    have hb0 := lintegral_rpow_rnDeriv_mul_ofReal_le (μ := lam₀)
      (measurable_polytopeProbDensity P hd2)
      (measurable_smoothProbDensity P hd (cdBetaSeq_gt P k))
      (fun u ↦ (smoothProbDensity_pos P hd (cdBetaSeq_gt P k) u).le) (hint_diff_symm k) hN'_gt1
    have hb1 := lintegral_rpow_rnDeriv_mul_ofReal_le (μ := lam₁)
      (measurable_polytopeProbDensity P hd2)
      (measurable_smoothProbDensity P hd (cdBetaSeq_gt P k))
      (fun u ↦ (smoothProbDensity_pos P hd (cdBetaSeq_gt P k) u).le) (hint_diff_symm k) hN'_gt1
    have hbt := lintegral_rpow_rnDeriv_mul_ofReal_le (μ := lam_tk k)
      (measurable_smoothProbDensity P hd (cdBetaSeq_gt P k))
      (measurable_polytopeProbDensity P hd2)
      (fun u ↦ (polytopeProbDensity_pos P hd2 u).le) (hint_diff_k k) hN'_gt1
    have herr_symm : ENNReal.ofReal (∫ u, |p_P u - p_k k u| ∂volS) ^ (N'⁻¹) = err k := by
      dsimp only [err]
      congr 2
      exact integral_congr_ae (Eventually.of_forall fun u ↦ abs_sub_comm _ _)
    rw [herr_symm] at hb0 hb1
    have hσ_symm_eq : (σ_prob k : Measure (BoundaryPoint P)).map e_P.symm = lam_tk k := by
      change (((η_k k).timeMarginal tI).map (Φ_k k)).map e_P.symm = lam_tk k
      rw [Measure.map_map e_P.symm.measurable (hΦ_meas k)]
      have hcomp : e_P.symm ∘ Φ_k k = (e_k k).symm :=
        funext fun x ↦ by simp [Φ_k, cdPhi, e_P, e_k]
      rw [hcomp]
    have hIt_eq : ∫⁻ x, (σ_prob k : Measure (BoundaryPoint P)).rnDeriv μ x ^ (1 - N'⁻¹) ∂μ =
        ∫⁻ u, (lam_tk k).rnDeriv volS u ^ (1 - N'⁻¹) * ENNReal.ofReal (p_P u) ^ (N'⁻¹) ∂volS := by
      rw [hbridge_P (σ_prob k : Measure (BoundaryPoint P)) (hσ_ac_μ k), hσ_symm_eq]
    rw [hbridge_P ν₀ hac₀_raw, hbridge_P ν₁ hac₁_raw, hIt_eq]
    have h1mt_add_t : ENNReal.ofReal (1 - t) + ENNReal.ofReal t = 1 := by
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht.2) ht.1, sub_add_cancel, ENNReal.ofReal_one]
    calc ENNReal.ofReal (1 - t) *
            (∫⁻ u, lam₀.rnDeriv volS u ^ (1 - N'⁻¹) * ENNReal.ofReal (p_P u) ^ (N'⁻¹) ∂volS) +
          ENNReal.ofReal t *
            (∫⁻ u, lam₁.rnDeriv volS u ^ (1 - N'⁻¹) * ENNReal.ofReal (p_P u) ^ (N'⁻¹) ∂volS)
        ≤ ENNReal.ofReal (1 - t) *
            ((∫⁻ u, lam₀.rnDeriv volS u ^ (1 - N'⁻¹) * ENNReal.ofReal (p_k k u) ^ (N'⁻¹) ∂volS) +
              err k) +
          ENNReal.ofReal t *
            ((∫⁻ u, lam₁.rnDeriv volS u ^ (1 - N'⁻¹) * ENNReal.ofReal (p_k k u) ^ (N'⁻¹) ∂volS) +
              err k) :=
          add_le_add (mul_le_mul_right hb0 _) (mul_le_mul_right hb1 _)
      _ = (ENNReal.ofReal (1 - t) *
            (∫⁻ u, lam₀.rnDeriv volS u ^ (1 - N'⁻¹) * ENNReal.ofReal (p_k k u) ^ (N'⁻¹) ∂volS) +
          ENNReal.ofReal t *
            (∫⁻ u, lam₁.rnDeriv volS u ^ (1 - N'⁻¹) * ENNReal.ofReal (p_k k u) ^ (N'⁻¹) ∂volS)) +
          (ENNReal.ofReal (1 - t) + ENNReal.ofReal t) * err k := by ring
      _ ≤ (∫⁻ u, (lam_tk k).rnDeriv volS u ^ (1 - N'⁻¹) * ENNReal.ofReal (p_k k u) ^ (N'⁻¹) ∂volS) +
            1 * err k := by
          rw [h1mt_add_t]
          exact add_le_add hren_k le_rfl
      _ ≤ ((∫⁻ u, (lam_tk k).rnDeriv volS u ^ (1 - N'⁻¹) * ENNReal.ofReal (p_P u) ^ (N'⁻¹) ∂volS) +
            err k) + 1 * err k :=
          add_le_add hbt le_rfl
      _ = (∫⁻ u, (lam_tk k).rnDeriv volS u ^ (1 - N'⁻¹) * ENNReal.ofReal (p_P u) ^ (N'⁻¹) ∂volS) +
            2 * err k := by ring
  have h2err_sub : Tendsto (fun n ↦ 2 * err (ψ n)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (herr_zero.comp hψ.tendsto_atTop) (Or.inr (by norm_num))
  have hlsc := limsup_lintegral_rnDeriv_rpow_le_of_tendsto hnarrow_t hac_γt hN'_gt1
  exact ennreal_le_of_le_add_tendsto_zero_of_limsup_le (fun n ↦ hstep_k (ψ n)) h2err_sub hlsc

/-- **Unconditional `CurvatureDimension 0 (d - 1)` on Polytope Boundaries**:
for every full-dimensional compact convex `d`-polytope `P` (`3 ≤ d`), the intrinsic boundary
metric-measure space `BoundaryPolytopeMMS P` satisfies Sturm's `CurvatureDimension 0 ((d : ℝ) - 1)`.
-/
theorem thm_boundary_curvatureDimension_zero (hd : 3 ≤ d) :
    (BoundaryPolytopeMMS P).CurvatureDimension 0 ((d : ℝ) - 1) := by
  have hd2 : 2 ≤ d := by omega
  have hN_gt1 : (1 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have : IsProbabilityMeasure (boundaryMeasure P) := isProbabilityMeasure_boundaryMeasure P hd2
  have : Nonempty (BoundaryPoint P) := BoundaryPoint.nonempty P (by omega)
  have : CompactSpace (TauCeti.WassersteinSpace 2 (BoundaryPoint P)) :=
    isCompact_univ_iff.mp isCompact_univ_wassersteinSpace_two
  rw [TauCeti.MetricMeasureSpace.curvatureDimension_iff]
  intro μ₀ μ₁ hac₀_raw hac₁_raw _ _
  rw [reference_boundaryPolytopeMMS] at hac₀_raw hac₁_raw ⊢
  set μ := boundaryMeasure P
  set ν₀ : Measure (BoundaryPoint P) := ↑(μ₀ : ProbabilityMeasure (BoundaryPoint P))
  set ν₁ : Measure (BoundaryPoint P) := ↑(μ₁ : ProbabilityMeasure (BoundaryPoint P))
  obtain ⟨q, hq⟩ := TauCeti.exists_isOptimalCoupling_edist_rpow ν₀ ν₁ 2
  refine ⟨q, hq, ?_⟩
  let e_P := cdPolytopeEquiv P hd2
  let e_k := cdSmoothEquiv P hd hd2
  let Φ_k := cdPhi P hd hd2
  let Φ_k_inv := cdPhiInv P hd hd2
  have hΦ_meas : ∀ k, Measurable (Φ_k k) := measurable_cdPhi P hd hd2
  have hΦ_inv_meas : ∀ k, Measurable (Φ_k_inv k) := measurable_cdPhiInv P hd hd2
  let δ_dist : ℕ → ℝ := fun k ↦ smoothDistErrorConst P * smoothEps P (cdBetaSeq P k)
  have hδ_dist_nn : ∀ k, 0 ≤ δ_dist k := fun k ↦
    mul_nonneg (le_of_lt (smoothDistErrorConst_pos P))
      (le_of_lt (smoothEps_pos P (one_le_two.trans hd2)
        ((smoothBetaThreshold_pos P).trans (cdBetaSeq_gt P k))))
  have hδ_dist_zero : Tendsto δ_dist atTop (𝓝 0) := by
    simpa [δ_dist, mul_zero] using
      ((smoothEps_tendsto_zero P).comp (tendsto_cdBetaSeq P)).const_mul (smoothDistErrorConst P)
  have hdist_Φ : ∀ k x₁ x₂,
      |dist (Φ_k k x₁) (Φ_k k x₂) - dist x₁ x₂| ≤ δ_dist k := by
    intro k x₁ x₂
    have h := abs_smoothDist_sub_boundaryDist_le P hd (cdBetaSeq_gt P k)
      ((e_k k).symm x₁) ((e_k k).symm x₂)
    rw [abs_sub_comm] at h
    exact h
  have hdist_Φ_inv : ∀ k y₁ y₂,
      dist (Φ_k_inv k y₁) (Φ_k_inv k y₂) ≤ dist y₁ y₂ + δ_dist k := by
    intro k y₁ y₂
    have h := abs_smoothDist_sub_boundaryDist_le P hd (cdBetaSeq_gt P k)
      (e_P.symm y₁) (e_P.symm y₂)
    have hy1 : polytopeRadialHomeomorph P hd2 (e_P.symm y₁) = y₁ :=
      (polytopeRadialHomeomorph P hd2).apply_symm_apply y₁
    have hy2 : polytopeRadialHomeomorph P hd2 (e_P.symm y₂) = y₂ :=
      (polytopeRadialHomeomorph P hd2).apply_symm_apply y₂
    rw [hy1, hy2] at h
    change dist (smoothBoundaryMap P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) (e_P.symm y₁))
      (smoothBoundaryMap P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) (e_P.symm y₂)) ≤
      dist y₁ y₂ + smoothDistErrorConst P * smoothEps P (cdBetaSeq P k)
    linarith [(abs_le.mp h).1, (abs_le.mp h).2]
  set lam₀ : Measure (SmoothSphere d) := ν₀.map e_P.symm
  set lam₁ : Measure (SmoothSphere d) := ν₁.map e_P.symm
  have hlam₀_ac : lam₀ ≪ sphereRoundVolume d :=
    map_symm_absolutelyContinuous_sphereRoundVolume P hd2 hac₀_raw
  have hlam₁_ac : lam₁ ≪ sphereRoundVolume d :=
    map_symm_absolutelyContinuous_sphereRoundVolume P hd2 hac₁_raw
  let m_k : ∀ k : ℕ, Measure (SmoothBoundary P hd (cdBetaSeq P k) (cdBetaSeq_gt P k)) :=
    fun k ↦ smoothBoundaryMeasure P hd (cdBetaSeq P k) (cdBetaSeq_gt P k)
  have hm_k_eq : ∀ k : ℕ, m_k k =
      ((sphereRoundVolume d).withDensity fun u ↦
        ENNReal.ofReal (smoothProbDensity P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) u)).map
        (e_k k) :=
    fun k ↦ smoothBoundaryMeasure_eq_map_withDensity_smoothProbDensity P hd (cdBetaSeq_gt P k)
  let μ₀_k : ∀ k : ℕ, ProbabilityMeasure (SmoothBoundary P hd (cdBetaSeq P k) (cdBetaSeq_gt P k)) :=
    fun k ↦ cdEndpointPush P hd hd2 ν₀ k
  let μ₁_k : ∀ k : ℕ, ProbabilityMeasure (SmoothBoundary P hd (cdBetaSeq P k) (cdBetaSeq_gt P k)) :=
    fun k ↦ cdEndpointPush P hd hd2 ν₁ k
  have hμ₀_k_coe : ∀ k, ((μ₀_k k : ProbabilityMeasure _) : Measure _) = lam₀.map (e_k k) := by
    intro k
    change ν₀.map (Φ_k_inv k) = lam₀.map (e_k k)
    dsimp only [lam₀, Φ_k_inv, cdPhiInv]
    exact (Measure.map_map (e_k k).measurable e_P.symm.measurable).symm
  have hμ₁_k_coe : ∀ k, ((μ₁_k k : ProbabilityMeasure _) : Measure _) = lam₁.map (e_k k) := by
    intro k
    change ν₁.map (Φ_k_inv k) = lam₁.map (e_k k)
    dsimp only [lam₁, Φ_k_inv, cdPhiInv]
    exact (Measure.map_map (e_k k).measurable e_P.symm.measurable).symm
  have hvol_ac_mk : ∀ k : ℕ, (sphereRoundVolume d).map (e_k k) ≪ m_k k := by
    intro k S hS0
    let T := toMeasurable (m_k k) S
    have hTm : MeasurableSet T := measurableSet_toMeasurable _ S
    have hT0 : m_k k T = 0 := by rwa [measure_toMeasurable]
    rw [hm_k_eq k, Measure.map_apply (e_k k).measurable hTm,
      withDensity_apply _ ((e_k k).measurable hTm)] at hT0
    have hc_cont : Continuous (smoothProbDensity P hd (cdBetaSeq P k) (cdBetaSeq_gt P k)) :=
      continuous_const.mul
        (continuous_smoothJacobian P (one_le_two.trans hd2) (cdBetaSeq_gt P k))
    obtain ⟨u_min, -, hu_min⟩ := isCompact_univ.exists_isMinOn
      ⟨defaultSmoothSphere d (by omega), mem_univ _⟩ hc_cont.continuousOn
    set c_min := smoothProbDensity P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) u_min
    have hc_pos : 0 < c_min := smoothProbDensity_pos P hd (cdBetaSeq_gt P k) u_min
    have hle : ENNReal.ofReal c_min * sphereRoundVolume d ((e_k k) ⁻¹' T) ≤ 0 := by
      calc ENNReal.ofReal c_min * sphereRoundVolume d ((e_k k) ⁻¹' T)
          = ∫⁻ _ in (e_k k) ⁻¹' T, ENNReal.ofReal c_min ∂sphereRoundVolume d := by simp
        _ ≤ ∫⁻ u in (e_k k) ⁻¹' T,
              ENNReal.ofReal (smoothProbDensity P hd (cdBetaSeq P k) (cdBetaSeq_gt P k) u)
              ∂sphereRoundVolume d :=
            setLIntegral_mono' ((e_k k).measurable hTm) fun u _ ↦
              ENNReal.ofReal_le_ofReal (hu_min (mem_univ u))
        _ = 0 := hT0
    have hpre0 : sphereRoundVolume d ((e_k k) ⁻¹' T) = 0 :=
      (mul_eq_zero.mp (nonpos_iff_eq_zero.mp hle)).resolve_left (ENNReal.ofReal_pos.mpr hc_pos).ne'
    have himg0 : ((sphereRoundVolume d).map (e_k k)) T = 0 := by
      rwa [Measure.map_apply (e_k k).measurable hTm]
    exact measure_mono_null (subset_toMeasurable _ S) himg0
  have hac₀_k : ∀ k : ℕ, ((μ₀_k k : ProbabilityMeasure _) : Measure _) ≪ m_k k := by
    intro k
    rw [hμ₀_k_coe k]
    exact (Measure.AbsolutelyContinuous.map hlam₀_ac (e_k k).measurable).trans (hvol_ac_mk k)
  have hac₁_k : ∀ k : ℕ, ((μ₁_k k : ProbabilityMeasure _) : Measure _) ≪ m_k k := by
    intro k
    rw [hμ₁_k_coe k]
    exact (Measure.AbsolutelyContinuous.map hlam₁_ac (e_k k).measurable).trans (hvol_ac_mk k)
  choose η_k hη_opt hη_ac hη_renyi hη_tail using fun k ↦
    smoothBoundary_dynamic_plan_zero_with_tail P hd (cdBetaSeq_gt P k) (hac₀_k k) (hac₁_k k)
  have hη_univ : ∀ k, η_k k Set.univ = 1 := fun k ↦ by
    have hfst := (hη_opt k).endpointLaw_isOptimalCoupling.toIsCoupling.fst_eq
    rw [Measure.fst_endpointLaw] at hfst
    have hu := congrArg (fun m ↦ m Set.univ) hfst
    rw [Measure.timeMarginal_apply _ 0 MeasurableSet.univ] at hu
    simpa using hu
  let σ_prob : ℕ → unitInterval → ProbabilityMeasure (BoundaryPoint P) :=
    fun k t ↦ cdTimeMarginalPush P hd hd2 k (η_k k) (hη_univ k) t
  let γ_seq : ℕ → unitInterval → TauCeti.WassersteinSpace 2 (BoundaryPoint P) := fun k t ↦
    TauCeti.WassersteinSpace.mk (σ_prob k t)
      (hasFiniteMoment_of_compactSpace 2 two_ne_zero (by norm_num) (σ_prob k t))
  have hσ_zero : ∀ k, γ_seq k 0 = μ₀ := fun k ↦ by
    apply TauCeti.WassersteinSpace.ext
    dsimp only [γ_seq]
    rw [TauCeti.WassersteinSpace.coe_mk]
    apply ProbabilityMeasure.toMeasure_injective
    have h0 : (η_k k).timeMarginal 0 = (μ₀_k k).toMeasure := by
      rw [← Measure.fst_endpointLaw]
      exact (hη_opt k).endpointLaw_isOptimalCoupling.toIsCoupling.fst_eq
    change (((η_k k).timeMarginal 0).map (Φ_k k)) = ν₀
    rw [h0]
    change ((ν₀.map (Φ_k_inv k)).map (Φ_k k)) = ν₀
    rw [Measure.map_map (hΦ_meas k) (hΦ_inv_meas k)]
    have hid : Φ_k k ∘ Φ_k_inv k = id := funext (cdPhi_cdPhiInv P hd hd2 k)
    rw [hid, Measure.map_id]
  have hσ_one : ∀ k, γ_seq k 1 = μ₁ := fun k ↦ by
    apply TauCeti.WassersteinSpace.ext
    dsimp only [γ_seq]
    rw [TauCeti.WassersteinSpace.coe_mk]
    apply ProbabilityMeasure.toMeasure_injective
    have h1 : (η_k k).timeMarginal 1 = (μ₁_k k).toMeasure := by
      rw [← Measure.snd_endpointLaw]
      exact (hη_opt k).endpointLaw_isOptimalCoupling.toIsCoupling.snd_eq
    change (((η_k k).timeMarginal 1).map (Φ_k k)) = ν₁
    rw [h1]
    change ((ν₁.map (Φ_k_inv k)).map (Φ_k k)) = ν₁
    rw [Measure.map_map (hΦ_meas k) (hΦ_inv_meas k)]
    have hid : Φ_k k ∘ Φ_k_inv k = id := funext (cdPhi_cdPhiInv P hd hd2 k)
    rw [hid, Measure.map_id]
  have hσ_lip : ∀ (k : ℕ) (s t : unitInterval),
      dist (γ_seq k s) (γ_seq k t) ≤ |(s : ℝ) - (t : ℝ)| * dist μ₀ μ₁ + 2 * δ_dist k := by
    intro k s t
    have : IsProbabilityMeasure (η_k k) := ⟨hη_univ k⟩
    have hWk_le : TauCeti.wassersteinEDist 2 (μ₀_k k).toMeasure (μ₁_k k).toMeasure ≤
        ENNReal.ofReal (dist μ₀ μ₁ + δ_dist k) := by
      have hmap_le := TauCeti.wassersteinEDist_map_le_eLpNorm (p := 2)
        hq.toIsCoupling (hΦ_inv_meas k).aestronglyMeasurable
        (hΦ_inv_meas k).aestronglyMeasurable
      change TauCeti.wassersteinEDist 2 (ν₀.map (Φ_k_inv k)) (ν₁.map (Φ_k_inv k)) ≤ _
      refine hmap_le.trans ?_
      have hpt : ∀ z : BoundaryPoint P × BoundaryPoint P,
          edist (Φ_k_inv k z.1) (Φ_k_inv k z.2) ≤
            edist z.1 z.2 + ENNReal.ofReal (δ_dist k) := fun z ↦ by
        rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg (hδ_dist_nn k)]
        exact ENNReal.ofReal_le_ofReal (hdist_Φ_inv k z.1 z.2)
      have : IsProbabilityMeasure q := hq.toIsCoupling.isProbabilityMeasure
      have hm_inv_ed : Measurable fun z : BoundaryPoint P × BoundaryPoint P ↦
          edist (Φ_k_inv k z.1) (Φ_k_inv k z.2) :=
        measurable_edist.comp ((hΦ_inv_meas k).prodMap (hΦ_inv_meas k))
      have htri : eLpNorm (fun z : BoundaryPoint P × BoundaryPoint P ↦
          edist (Φ_k_inv k z.1) (Φ_k_inv k z.2)) 2 q ≤
          eLpNorm (fun z : BoundaryPoint P × BoundaryPoint P ↦ edist z.1 z.2) 2 q +
            eLpNorm (fun _ : BoundaryPoint P × BoundaryPoint P ↦
              ENNReal.ofReal (δ_dist k)) 2 q := by
        refine (eLpNorm_mono_eNorm hm_inv_ed.aestronglyMeasurable fun z ↦ ?_).trans
          (eLpNorm_add_le one_le_two)
        simp only [eNorm_eq_self, Pi.add_apply]
        exact hpt z
      have hq_opt_norm : eLpNorm (fun z : BoundaryPoint P × BoundaryPoint P ↦ edist z.1 z.2) 2 q =
          ENNReal.ofReal (dist μ₀ μ₁) := by
        have hopt := (TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist
          two_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).mp hq
        rw [hopt.2, ← TauCeti.WassersteinSpace.edist_def μ₀ μ₁, edist_dist]
      have hconst_norm : eLpNorm (fun _ : BoundaryPoint P × BoundaryPoint P ↦
          ENNReal.ofReal (δ_dist k)) 2 q = ENNReal.ofReal (δ_dist k) := by
        rw [eLpNorm_const _ two_ne_zero (NeZero.ne q), measure_univ,
          ENNReal.one_rpow, eNorm_eq_self, mul_one]
      rw [hq_opt_norm, hconst_norm, ← ENNReal.ofReal_add dist_nonneg (hδ_dist_nn k)] at htri
      exact htri
    have hcoup_st : TauCeti.IsCoupling ((η_k k).map fun c ↦ (c s, c t))
        ((η_k k).timeMarginal s) ((η_k k).timeMarginal t) :=
      (η_k k).isCoupling_map_timeMarginal s t
    have hWst_le := TauCeti.wassersteinEDist_map_le_eLpNorm (p := 2) hcoup_st
      (hΦ_meas k).aestronglyMeasurable (hΦ_meas k).aestronglyMeasurable
    have hed_le : edist (γ_seq k s) (γ_seq k t) ≤
        ENNReal.ofReal (|(s : ℝ) - (t : ℝ)| * dist μ₀ μ₁ + 2 * δ_dist k) := by
      rw [TauCeti.WassersteinSpace.edist_def, TauCeti.WassersteinSpace.coe_mk,
        TauCeti.WassersteinSpace.coe_mk]
      change TauCeti.wassersteinEDist 2
        (((η_k k).timeMarginal s).map (Φ_k k)) (((η_k k).timeMarginal t).map (Φ_k k)) ≤ _
      refine hWst_le.trans ?_
      have hpull : eLpNorm (fun z ↦ edist (Φ_k k z.1) (Φ_k k z.2)) 2
          ((η_k k).map fun c ↦ (c s, c t)) =
          eLpNorm (fun c ↦ edist (Φ_k k (c s)) (Φ_k k (c t))) 2 (η_k k) :=
        eLpNorm_map_measure
          (measurable_edist.comp ((hΦ_meas k).prodMap (hΦ_meas k))).aestronglyMeasurable
          ((ContinuousMap.measurable_eval s).prodMk (ContinuousMap.measurable_eval t)).aemeasurable
      rw [hpull]
      have hae_geo : ∀ᵐ c ∂(η_k k),
          edist (Φ_k k (c s)) (Φ_k k (c t)) ≤
            ENNReal.ofReal |(s : ℝ) - (t : ℝ)| * edist (c 0) (c 1) +
              ENNReal.ofReal (δ_dist k) := by
        refine (hη_opt k).ae_mem_geodesicPaths.mono fun c hc ↦ ?_
        have hgeo : dist (c s) (c t) = |(s : ℝ) - (t : ℝ)| * dist (c 0) (c 1) :=
          TauCeti.mem_geodesicPaths_iff.mp hc s t
        have hd_phi : dist (Φ_k k (c s)) (Φ_k k (c t)) ≤ dist (c s) (c t) + δ_dist k := by
          linarith [(abs_le.mp (hdist_Φ k (c s) (c t))).2]
        rw [hgeo] at hd_phi
        rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul (abs_nonneg _),
          ← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) dist_nonneg) (hδ_dist_nn k)]
        exact ENNReal.ofReal_le_ofReal hd_phi
      have hm_lhs : Measurable
          fun c : C(unitInterval, SmoothBoundary P hd (cdBetaSeq P k) (cdBetaSeq_gt P k)) ↦
            edist (Φ_k k (c s)) (Φ_k k (c t)) :=
        measurable_edist.comp
          (((hΦ_meas k).comp (ContinuousMap.measurable_eval s)).prodMk
            ((hΦ_meas k).comp (ContinuousMap.measurable_eval t)))
      have hm_end : Measurable
          fun c : C(unitInterval, SmoothBoundary P hd (cdBetaSeq P k) (cdBetaSeq_gt P k)) ↦
            edist (c 0) (c 1) :=
        measurable_edist.comp ContinuousMap.measurable_endpoints
      have htri2 : eLpNorm (fun c ↦ edist (Φ_k k (c s)) (Φ_k k (c t))) 2 (η_k k) ≤
          eLpNorm (fun c ↦ (|(s : ℝ) - (t : ℝ)|.toNNReal : ℝ≥0∞) * edist (c 0) (c 1)) 2 (η_k k) +
            eLpNorm (fun _ ↦ ENNReal.ofReal (δ_dist k)) 2 (η_k k) := by
        refine (eLpNorm_mono_eNorm_ae hm_lhs.aestronglyMeasurable ?_).trans
          (eLpNorm_add_le one_le_two)
        refine hae_geo.mono fun c hc ↦ ?_
        simp only [eNorm_eq_self, Pi.add_apply]
        exact hc
      have hsmul_end : eLpNorm (fun c ↦
          (|(s : ℝ) - (t : ℝ)|.toNNReal : ℝ≥0∞) * edist (c 0) (c 1)) 2 (η_k k) =
          ENNReal.ofReal |(s : ℝ) - (t : ℝ)| *
            TauCeti.wassersteinEDist 2 (μ₀_k k).toMeasure (μ₁_k k).toMeasure := by
        set c_st : ℝ≥0∞ := (|(s : ℝ) - (t : ℝ)|.toNNReal : ℝ≥0∞)
        have hscale_el : eLpNorm (fun c ↦ c_st * edist (c 0) (c 1)) 2 (η_k k) =
            c_st * eLpNorm (fun c ↦ edist (c 0) (c 1)) 2 (η_k k) := by
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero (by norm_num)
              (hm_end.const_mul c_st).aestronglyMeasurable,
            eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero (by norm_num)
              hm_end.aestronglyMeasurable]
          have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
          rw [h2]
          simp only [eNorm_eq_self]
          have hmul_sq : (fun c :
              C(unitInterval, SmoothBoundary P hd (cdBetaSeq P k) (cdBetaSeq_gt P k)) ↦
              (c_st * edist (c 0) (c 1)) ^ (2 : ℝ)) =
              fun c ↦ c_st ^ (2 : ℝ) * edist (c 0) (c 1) ^ (2 : ℝ) :=
            funext fun _ ↦ ENNReal.mul_rpow_of_nonneg _ _ zero_le_two
          rw [hmul_sq, lintegral_const_mul _ (hm_end.pow_const (2 : ℝ)),
            ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel two_ne_zero, ENNReal.rpow_one]
        rw [hscale_el]
        congr 1
        have hep : eLpNorm (fun c ↦ edist (c 0) (c 1)) 2 (η_k k) =
            eLpNorm (fun z ↦ edist z.1 z.2) 2 (η_k k).endpointLaw := by
          rw [Measure.endpointLaw_def]
          exact (eLpNorm_map_measure measurable_edist.aestronglyMeasurable
            ContinuousMap.measurable_endpoints.aemeasurable).symm
        rw [hep, ((TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
          (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).mp (hη_opt k).endpointLaw_isOptimalCoupling).2]
      have hconst2 : eLpNorm (fun _ ↦ ENNReal.ofReal (δ_dist k)) 2 (η_k k) =
          ENNReal.ofReal (δ_dist k) := by
        rw [eLpNorm_const _ two_ne_zero (NeZero.ne (η_k k)), measure_univ,
          ENNReal.one_rpow, eNorm_eq_self, mul_one]
      rw [hsmul_end, hconst2] at htri2
      refine htri2.trans ?_
      have hle_abs : |(s : ℝ) - (t : ℝ)| ≤ 1 := by
        rw [abs_le]
        exact ⟨by linarith [s.2.1, t.2.2], by linarith [s.2.2, t.2.1]⟩
      calc ENNReal.ofReal |(s : ℝ) - (t : ℝ)| *
              TauCeti.wassersteinEDist 2 (μ₀_k k).toMeasure (μ₁_k k).toMeasure +
            ENNReal.ofReal (δ_dist k)
          ≤ ENNReal.ofReal |(s : ℝ) - (t : ℝ)| * ENNReal.ofReal (dist μ₀ μ₁ + δ_dist k) +
              ENNReal.ofReal (δ_dist k) :=
            add_le_add (mul_le_mul_right hWk_le _) le_rfl
        _ = ENNReal.ofReal (|(s : ℝ) - (t : ℝ)| * (dist μ₀ μ₁ + δ_dist k) + δ_dist k) := by
            rw [← ENNReal.ofReal_mul (abs_nonneg _),
              ← ENNReal.ofReal_add
                (mul_nonneg (abs_nonneg _) (add_nonneg dist_nonneg (hδ_dist_nn k)))
                (hδ_dist_nn k)]
        _ ≤ ENNReal.ofReal (|(s : ℝ) - (t : ℝ)| * dist μ₀ μ₁ + 2 * δ_dist k) := by
            refine ENNReal.ofReal_le_ofReal ?_
            nlinarith [hδ_dist_nn k]
    exact (edist_le_ofReal
      (add_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)
        (mul_nonneg zero_le_two (hδ_dist_nn k)))).mp hed_le
  have h2δ_zero : Tendsto (fun k ↦ 2 * δ_dist k) atTop (𝓝 0) := by
    simpa using hδ_dist_zero.const_mul 2
  obtain ⟨ψ, γ_I, hψ, hγ_lim, hγ_lip⟩ :=
    exists_subseq_pointwise_tendsto_of_asymp_lipschitz γ_seq dist_nonneg h2δ_zero hσ_lip
  let γ : ℝ → TauCeti.WassersteinSpace 2 (BoundaryPoint P) := IccExtend zero_le_one γ_I
  have hγ_zero : γ 0 = μ₀ := by
    dsimp only [γ]
    rw [IccExtend_left]
    exact tendsto_nhds_unique (hγ_lim 0) (by simp_rw [hσ_zero]; exact tendsto_const_nhds)
  have hγ_one : γ 1 = μ₁ := by
    dsimp only [γ]
    rw [IccExtend_right]
    exact tendsto_nhds_unique (hγ_lim 1) (by simp_rw [hσ_one]; exact tendsto_const_nhds)
  have hγ_geo : TauCeti.IsGeodesicSegment γ μ₀ μ₁ := by
    refine TauCeti.isGeodesicSegment_of_dist_le hγ_zero hγ_one fun s hs t ht hst ↦ ?_
    dsimp only [γ]
    rw [IccExtend_of_mem _ _ hs, IccExtend_of_mem _ _ ht]
    have hle := hγ_lip ⟨s, hs⟩ ⟨t, ht⟩
    have habs : |(s : ℝ) - (t : ℝ)| = t - s := by
      rw [abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    simpa [habs] using hle
  refine ⟨γ, hγ_geo, fun t ht ↦ ?_⟩
  let tI : unitInterval := ⟨t, ht⟩
  have hγ_t_eq : γ t = γ_I tI := IccExtend_of_mem zero_le_one γ_I ht
  have hnarrow_t : Tendsto (fun n ↦ σ_prob (ψ n) tI) atTop
      (𝓝 (γ t : ProbabilityMeasure (BoundaryPoint P))) := by
    rw [hγ_t_eq]
    have hcomp := (TauCeti.WassersteinSpace.continuous_toProbabilityMeasure.tendsto
      (γ_I tI)).comp (hγ_lim tI)
    refine hcomp.congr fun n ↦ ?_
    dsimp only [Function.comp_apply, γ_seq]
    exact TauCeti.WassersteinSpace.coe_mk _ _
  have hac_γt : ((γ t : ProbabilityMeasure (BoundaryPoint P)) : Measure _) ≪ μ :=
    cd_limit_absolutelyContinuous P hd hd2 hac₀_raw hac₁_raw η_k hη_univ hη_tail hψ tI hnarrow_t
  refine ⟨hac_γt, BoundedSpace.bounded_univ.subset (subset_univ _), fun N' hN' ↦ ?_⟩
  have hN'_gt1 : 1 < N' := lt_of_lt_of_le hN_gt1 hN'
  have hrhs_distorted :
      -((∫⁻ z, (TauCeti.distortionTau 0 N' (1 - t) (dist z.1 z.2) *
          ν₀.rnDeriv μ z.1 ^ (-N'⁻¹) +
        TauCeti.distortionTau 0 N' t (dist z.1 z.2) *
          ν₁.rnDeriv μ z.2 ^ (-N'⁻¹)) ∂q : ℝ≥0∞) : EReal) =
      -((ENNReal.ofReal (1 - t) * ∫⁻ x, ν₀.rnDeriv μ x ^ (1 - N'⁻¹) ∂μ +
        ENNReal.ofReal t * ∫⁻ x, ν₁.rnDeriv μ x ^ (1 - N'⁻¹) ∂μ : ℝ≥0∞) : EReal) := by
    congr 2
    simp_rw [TauCeti.distortionTau_zero_left]
    have hm_r₀ : Measurable fun x ↦ ν₀.rnDeriv μ x ^ (-N'⁻¹) :=
      (Measure.measurable_rnDeriv ν₀ μ).pow_const (-N'⁻¹)
    have hm_r₁ : Measurable fun x ↦ ν₁.rnDeriv μ x ^ (-N'⁻¹) :=
      (Measure.measurable_rnDeriv ν₁ μ).pow_const (-N'⁻¹)
    have hm0 : Measurable fun z : BoundaryPoint P × BoundaryPoint P ↦
        ENNReal.ofReal (1 - t) * ν₀.rnDeriv μ z.1 ^ (-N'⁻¹) :=
      measurable_const.mul (hm_r₀.comp measurable_fst)
    rw [lintegral_add_left hm0,
      lintegral_const_mul _ (f := fun z : BoundaryPoint P × BoundaryPoint P ↦
        ν₀.rnDeriv μ z.1 ^ (-N'⁻¹)) (hm_r₀.comp measurable_fst),
      lintegral_const_mul _ (f := fun z : BoundaryPoint P × BoundaryPoint P ↦
        ν₁.rnDeriv μ z.2 ^ (-N'⁻¹)) (hm_r₁.comp measurable_snd),
      hq.toIsCoupling.lintegral_comp_fst hm_r₀.aemeasurable,
      hq.toIsCoupling.lintegral_comp_snd hm_r₁.aemeasurable,
      ← lintegral_rnDeriv_mul hac₀_raw hm_r₀.aemeasurable,
      ← lintegral_rnDeriv_mul hac₁_raw hm_r₁.aemeasurable]
    have hrpow_eq : ∀ (ν : Measure (BoundaryPoint P)), [SigmaFinite ν] →
        ∫⁻ x, ν.rnDeriv μ x * ν.rnDeriv μ x ^ (-N'⁻¹) ∂μ =
          ∫⁻ x, ν.rnDeriv μ x ^ (1 - N'⁻¹) ∂μ := by
      intro ν _
      have hq_pos : 0 < 1 - N'⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hN'_gt1)
      refine lintegral_congr_ae ((ν.rnDeriv_lt_top μ).mono fun x hx ↦ ?_)
      dsimp only
      rcases eq_or_ne (ν.rnDeriv μ x) 0 with h0 | h0
      · simp [h0, ENNReal.zero_rpow_of_pos hq_pos]
      · rw [sub_eq_add_neg, ENNReal.rpow_add _ _ h0 hx.ne, ENNReal.rpow_one]
    rw [hrpow_eq ν₀, hrpow_eq ν₁]
  rw [hrhs_distorted, TauCeti.renyiEntropy_eq_neg_lintegral_rpow hN'_gt1,
    EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff]
  exact cd_limit_lintegral_rnDeriv_rpow_ge P hd hd2 hac₀_raw hac₁_raw η_k hη_univ hη_ac hη_renyi
    hψ ht hnarrow_t hac_γt hN'

/-- **Unconditional `CurvatureDimensionInfinity 0` on Polytope Boundaries**:
for every full-dimensional compact convex `d`-polytope `P` (`3 ≤ d`), `BoundaryPolytopeMMS P`
satisfies Lott–Sturm–Villani `CurvatureDimensionInfinity 0` ($\operatorname{Curv} \ge 0$). -/
theorem thm_boundary_curvatureDimensionInfinity_zero (hd : 3 ≤ d) :
    (BoundaryPolytopeMMS P).CurvatureDimensionInfinity 0 := by
  have hN_ge : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have : IsFiniteMeasure (BoundaryPolytopeMMS P).reference := by
    rw [reference_boundaryPolytopeMMS]
    infer_instance
  exact curvatureDimensionInfinity_of_curvatureDimension (BoundaryPolytopeMMS P)
    (support_boundaryPolytopeMMS_eq_univ P (by omega)) hN_ge
    (thm_boundary_curvatureDimension_zero P hd)

/-- Alias for `thm_boundary_curvatureDimensionInfinity_zero`. -/
alias thm_boundary_curvatureDimension_inf := thm_boundary_curvatureDimensionInfinity_zero

end BoundaryCurvatureDimension

/-! ### 5. Facet-Sum Euclidean Dirichlet Form, Infinitesimal Hilbertianity & `RCD(0, d - 1)` -/

section FacetDirichletAndRCD

/-- On a finite-dimensional real inner-product space `E`, if `g : E → ℝ` has Fréchet derivative
`L : E →L[ℝ] ℝ` at `v₀`, then `TauCeti.localLipschitzConstant g v₀ = ‖L‖ₑ`. -/
private theorem localLipschitzConstant_eq_eNorm_of_hasFDerivAt {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {g : E → ℝ} {v₀ : E} {L : E →L[ℝ] ℝ} (hL : HasFDerivAt g L v₀) :
    TauCeti.localLipschitzConstant g v₀ = ‖L‖ₑ := by
  apply le_antisymm
  · -- Upper bound `≤ ‖L‖ₑ`:
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hε_pos : 0 < (ε : ℝ) := ε.coe_pos.mpr hε
    have hev := hL.isLittleO.bound hε_pos
    refine TauCeti.localLipschitzConstant_le_of_eventually_le (nhdsWithin_le_nhds (hev.mono ?_))
    intro v hv
    have htri : ‖g v - g v₀‖ ≤ (‖L‖ + (ε : ℝ)) * ‖v - v₀‖ := by
      have hsplit : g v - g v₀ = (g v - g v₀ - L (v - v₀)) + L (v - v₀) := by ring
      calc ‖g v - g v₀‖
          = ‖(g v - g v₀ - L (v - v₀)) + L (v - v₀)‖ := congrArg norm hsplit
        _ ≤ ‖g v - g v₀ - L (v - v₀)‖ + ‖L (v - v₀)‖ := norm_add_le _ _
        _ ≤ (ε : ℝ) * ‖v - v₀‖ + ‖L‖ * ‖v - v₀‖ :=
            add_le_add hv (L.le_opNorm (v - v₀))
        _ = (‖L‖ + (ε : ℝ)) * ‖v - v₀‖ := by ring
    rw [edist_dist, edist_dist, Real.dist_eq, ← Real.norm_eq_abs, dist_eq_norm]
    calc ENNReal.ofReal ‖g v - g v₀‖
        ≤ ENNReal.ofReal ((‖L‖ + (ε : ℝ)) * ‖v - v₀‖) := ENNReal.ofReal_le_ofReal htri
      _ = (ENNReal.ofReal ‖L‖ + ε) * ENNReal.ofReal ‖v - v₀‖ := by
          rw [ENNReal.ofReal_mul (add_nonneg (norm_nonneg L) ε.coe_nonneg),
            ENNReal.ofReal_add (norm_nonneg L) ε.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      _ = (‖L‖ₑ + ε) * ENNReal.ofReal ‖v - v₀‖ := by rw [_root_.ofReal_norm]
  · -- Lower bound `‖L‖ₑ ≤ localLipschitzConstant g v₀` via Fréchet–Riesz dual vector `w`:
    let w : E := (InnerProductSpace.toDual ℝ E).symm L
    have hw_norm : ‖w‖ = ‖L‖ := LinearIsometryEquiv.norm_map _ L
    have hw_inner : ∀ z : E, ⟪w, z⟫ = L z := fun z ↦ InnerProductSpace.toDual_symm_apply
    by_cases hw0 : ‖L‖ = 0
    · simp [← _root_.ofReal_norm, hw0]
    have hL_pos : 0 < ‖L‖ := lt_of_le_of_ne (norm_nonneg L) (Ne.symm hw0)
    have hw_ne : w ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hw_norm
      exact hw0 hw_norm.symm
    let u : E := ‖L‖⁻¹ • w
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hL_pos, hw_norm,
        inv_mul_cancel₀ hL_pos.ne']
    have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; exact zero_ne_one hu_norm
    have hLu : L u = ‖L‖ := by
      rw [← hw_inner u]
      dsimp only [u]
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hw_norm]
      field_simp [hL_pos.ne']
    -- Probe along `v_n = v₀ + (n + 1)⁻¹ • u`:
    let t_seq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    let v_seq : ℕ → E := fun n ↦ v₀ + t_seq n • u
    have ht_pos : ∀ n, 0 < t_seq n := fun n ↦ by dsimp [t_seq]; positivity
    have ht_zero : Tendsto t_seq atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div _
    have hv_tendsto : Tendsto v_seq atTop (𝓝[≠] v₀) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have h0 : Tendsto (fun n ↦ v₀ + t_seq n • u) atTop (𝓝 (v₀ + (0 : ℝ) • u)) :=
          tendsto_const_nhds.add (ht_zero.smul_const u)
        simpa using h0
      · intro heq
        rw [Set.mem_singleton_iff] at heq
        exact smul_ne_zero (ht_pos n).ne' hu_ne (add_left_cancel (heq.trans (add_zero v₀).symm))
    rw [← _root_.ofReal_norm]
    refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
    rcases le_or_gt c 0 with hc0 | hc0
    · exact (nonpos_iff_eq_zero.mp hc0).trans_le bot_le
    have hc_real : c.toReal < ‖L‖ := by
      have hctop : c ≠ ∞ := (lt_trans hc ENNReal.ofReal_lt_top).ne
      exact (ENNReal.ofReal_lt_ofReal_iff hL_pos).mp (by rwa [ENNReal.ofReal_toReal hctop])
    set ε : ℝ := ‖L‖ - c.toReal
    have hε_pos : 0 < ε := sub_pos.mpr hc_real
    have hev := (hv_tendsto.mono_right nhdsWithin_le_nhds).eventually (hL.isLittleO.bound hε_pos)
    have hfreq : ∃ᶠ y in 𝓝[≠] v₀, c ≤ edist (g y) (g v₀) / edist y v₀ := by
      rw [Filter.frequently_iff]
      intro V hV
      obtain ⟨N, hN⟩ := (hev.and (hv_tendsto.eventually hV)).exists
      refine ⟨v_seq N, hN.2, ?_⟩
      have hdiff : v_seq N - v₀ = t_seq N • u := by simp [v_seq]
      have hnorm_sub : ‖v_seq N - v₀‖ = t_seq N := by
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (ht_pos N), hu_norm, mul_one]
      have hL_sub : L (v_seq N - v₀) = t_seq N * ‖L‖ := by
        rw [hdiff, map_smul, hLu, smul_eq_mul]
      have hbd := hN.1
      rw [hnorm_sub] at hbd
      have hlow : c.toReal * t_seq N ≤ |g (v_seq N) - g v₀| := by
        have h1 : t_seq N * ‖L‖ - |g (v_seq N) - g v₀| ≤
            |g (v_seq N) - g v₀ - L (v_seq N - v₀)| := by
          have h2 := abs_sub_abs_le_abs_sub (L (v_seq N - v₀)) (g (v_seq N) - g v₀)
          rw [hL_sub, abs_of_pos (mul_pos (ht_pos N) hL_pos),
            abs_sub_comm (t_seq N * ‖L‖) (g (v_seq N) - g v₀)] at h2
          rw [hL_sub]
          exact h2
        rw [Real.norm_eq_abs] at hbd
        have : c.toReal * t_seq N = t_seq N * ‖L‖ - ε * t_seq N := by
          dsimp only [ε]; ring
        linarith
      have hctop : c ≠ ∞ := (lt_trans hc ENNReal.ofReal_lt_top).ne
      rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm, hnorm_sub,
        ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (ht_pos N)).ne')
          (Or.inl ENNReal.ofReal_ne_top)]
      calc c * ENNReal.ofReal (t_seq N)
          = ENNReal.ofReal c.toReal * ENNReal.ofReal (t_seq N) := by
            rw [ENNReal.ofReal_toReal hctop]
        _ = ENNReal.ofReal (c.toReal * t_seq N) :=
            (ENNReal.ofReal_mul ENNReal.toReal_nonneg).symm
        _ ≤ ENNReal.ofReal |g (v_seq N) - g v₀| := ENNReal.ofReal_le_ofReal hlow
    rw [TauCeti.localLipschitzConstant_def]
    exact le_limsup_of_frequently_le hfreq

private theorem limsup_comp_le_of_tendsto {α β : Type*} {l₁ : Filter α} {l₂ : Filter β}
    {f : α → β} (hf : Tendsto f l₁ l₂) (g : β → ℝ≥0∞) :
    limsup (g ∘ f) l₁ ≤ limsup g l₂ := by
  rw [limsup_eq, limsup_eq]
  exact sInf_le_sInf fun a ha ↦ hf.eventually ha

/-- Local ball-isometry invariance of `TauCeti.localLipschitzConstant`. -/
private theorem localLipschitzConstant_eq_of_local_isometry {X Y : Type*}
    [MetricSpace X] [MetricSpace Y] {u : X → ℝ} {g : Y → ℝ} {ψ : Y → X} {φ : X → Y}
    {v₀ : Y} {r : ℝ} (hr : 0 < r)
    (hV : ∀ w ∈ ball v₀ r, ψ w ∈ ball (ψ v₀) r ∧ φ (ψ w) = w ∧
      dist (ψ w) (ψ v₀) = dist w v₀ ∧ u (ψ w) = g w)
    (hU : ∀ x ∈ ball (ψ v₀) r, φ x ∈ ball v₀ r ∧ ψ (φ x) = x) :
    TauCeti.localLipschitzConstant u (ψ v₀) = TauCeti.localLipschitzConstant g v₀ := by
  set x₀ := ψ v₀
  have hu0 : u x₀ = g v₀ := (hV v₀ (mem_ball_self hr)).2.2.2
  have hψ_tendsto : Tendsto ψ (𝓝[≠] v₀) (𝓝[≠] x₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, ?_⟩
    · filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds v₀ (lt_min hr hε))] with w hw
      rw [(hV w (ball_subset_ball (min_le_left _ _) hw)).2.2.1]
      exact (mem_ball.mp hw).trans_le (min_le_right _ _)
    · filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds v₀ hr), self_mem_nhdsWithin]
        with w hw hne
      simp only [mem_compl_iff, Set.mem_singleton_iff] at hne ⊢
      intro heq
      have hdist0 : dist w v₀ = 0 := by
        rw [← (hV w hw).2.2.1, heq, dist_self]
      exact hne (dist_eq_zero.mp hdist0)
  have hφ_tendsto : Tendsto φ (𝓝[≠] x₀) (𝓝[≠] v₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_, ?_⟩
    · filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds x₀ (lt_min hr hε))] with x hx
      have hx_r : x ∈ ball x₀ r := ball_subset_ball (min_le_left _ _) hx
      obtain ⟨hφ_mem, hψφ⟩ := hU x hx_r
      have hd_eq : dist (φ x) v₀ = dist x x₀ := by
        have := (hV (φ x) hφ_mem).2.2.1
        rw [hψφ] at this
        exact this.symm
      rw [hd_eq]
      exact (mem_ball.mp hx).trans_le (min_le_right _ _)
    · filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds x₀ hr), self_mem_nhdsWithin]
        with x hx hne
      simp only [mem_compl_iff, Set.mem_singleton_iff] at hne ⊢
      intro heq
      obtain ⟨_, hψφ⟩ := hU x hx
      rw [heq] at hψφ
      exact hne hψφ.symm
  apply le_antisymm
  · -- Pull back along `φ`:
    let Q_u : X → ℝ≥0∞ := fun x ↦ edist (u x) (u x₀) / edist x x₀
    let Q_g : Y → ℝ≥0∞ := fun w ↦ edist (g w) (g v₀) / edist w v₀
    have hev_eq : Q_u =ᶠ[𝓝[≠] x₀] (Q_g ∘ φ) := by
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds x₀ hr)] with x hx
      obtain ⟨hφ_mem, hψφ⟩ := hU x hx
      have ⟨_, _, hd_eq, hu_eq⟩ := hV (φ x) hφ_mem
      rw [hψφ] at hd_eq hu_eq
      dsimp only [Q_u, Q_g, Function.comp_apply]
      rw [hu_eq, hu0, edist_dist x x₀, edist_dist (φ x) v₀, hd_eq]
    rw [TauCeti.localLipschitzConstant_def, TauCeti.localLipschitzConstant_def]
    exact (limsup_congr hev_eq).trans_le (limsup_comp_le_of_tendsto hφ_tendsto Q_g)
  · -- Pull back along `ψ`:
    let Q_u : X → ℝ≥0∞ := fun x ↦ edist (u x) (u x₀) / edist x x₀
    let Q_g : Y → ℝ≥0∞ := fun w ↦ edist (g w) (g v₀) / edist w v₀
    have hev_eq : Q_g =ᶠ[𝓝[≠] v₀] (Q_u ∘ ψ) := by
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds v₀ hr)] with w hw
      have ⟨_, _, hd_eq, hu_eq⟩ := hV w hw
      dsimp only [Q_u, Q_g, Function.comp_apply]
      rw [hu_eq, hu0, edist_dist (ψ w) x₀, edist_dist w v₀, hd_eq]
    rw [TauCeti.localLipschitzConstant_def, TauCeti.localLipschitzConstant_def]
    exact (limsup_congr hev_eq).trans_le (limsup_comp_le_of_tendsto hψ_tendsto Q_u)

variable {d : ℕ} (P : ConvexPolytope d)

/-- Chosen affine span `affineSpan ℝ F.carrier` of a facet `F : P.Facet`. -/
def facetAffineSpan (F : P.Facet) : AffineSubspace ℝ (Euc d) :=
  affineSpan ℝ F.carrier

/-- Chosen basepoint inside `facetAffineSpan P F`. -/
def facetBasepoint (F : P.Facet) : facetAffineSpan P F :=
  ⟨F.nonempty.some, subset_affineSpan ℝ F.carrier F.nonempty.some_mem⟩

/-- Isometric affine chart embedding `(facetAffineSpan P F).direction → Euc d`. -/
def facetEmbed (F : P.Facet) (v : (facetAffineSpan P F).direction) : Euc d :=
  (v : Euc d) + (facetBasepoint P F : Euc d)

/-- Open Euclidean facet-interior domain in `(facetAffineSpan P F).direction` (excluding
codimension-2 ridges shared with other facets). -/
def facetInteriorDomain (F : P.Facet) : Set (facetAffineSpan P F).direction :=
  interior (facetEmbed P F ⁻¹' F.carrier) \
    ⋃ G ∈ P.facets.erase F, facetEmbed P F ⁻¹' G.carrier

open scoped Classical in
/-- Map lifting `(facetAffineSpan P F).direction` into `BoundaryPoint P` on `F.carrier`. -/
def facetChartMap (hd : 1 ≤ d) (F : P.Facet) (v : (facetAffineSpan P F).direction) :
    BoundaryPoint P :=
  if hv : facetEmbed P F v ∈ frontier P.carrier then ⟨facetEmbed P F v, hv⟩
  else (BoundaryPoint.nonempty P hd).some

private theorem continuous_facetEmbed (F : P.Facet) : Continuous (facetEmbed P F) :=
  continuous_subtype_val.add continuous_const

theorem isOpen_facetInteriorDomain (F : P.Facet) : IsOpen (facetInteriorDomain P F) := by
  refine isOpen_interior.sdiff ?_
  exact isClosed_biUnion_finset fun G _ ↦ G.isClosed.preimage (continuous_facetEmbed P F)

private theorem facetChartMap_mem_facet (hd : 1 ≤ d) (F : P.Facet)
    {v : (facetAffineSpan P F).direction} (hv : v ∈ facetEmbed P F ⁻¹' F.carrier) :
    (facetChartMap P hd F v).val = facetEmbed P F v ∧
      (facetChartMap P hd F v).val ∈ F.carrier := by
  have hfr : facetEmbed P F v ∈ frontier P.carrier := F.subset_frontier hv
  have hval : (facetChartMap P hd F v).val = facetEmbed P F v := by
    unfold facetChartMap
    rw [dite_eq_left hfr]
  exact ⟨hval, hval ▸ hv⟩

private theorem dist_facetChartMap_eq_norm (hd : 2 ≤ d) (F : P.Facet)
    {v₁ v₂ : (facetAffineSpan P F).direction}
    (hv₁ : v₁ ∈ facetEmbed P F ⁻¹' F.carrier) (hv₂ : v₂ ∈ facetEmbed P F ⁻¹' F.carrier) :
    dist (facetChartMap P (by omega) F v₁) (facetChartMap P (by omega) F v₂) = ‖v₁ - v₂‖ := by
  obtain ⟨hval₁, hmem₁⟩ := facetChartMap_mem_facet P (by omega) F hv₁
  obtain ⟨hval₂, hmem₂⟩ := facetChartMap_mem_facet P (by omega) F hv₂
  rw [facet_segment_boundaryDist_eq_norm P hd F hmem₁ hmem₂, hval₁, hval₂]
  change ‖((v₁ : Euc d) + _) - ((v₂ : Euc d) + _)‖ = ‖v₁ - v₂‖
  rw [add_sub_add_right_eq_sub]
  rfl

private theorem lintegral_finset_sum_measure' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    ∫⁻ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫⁻ x, f x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, lintegral_add_measure, ih, Finset.sum_insert ha]

private theorem finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (S : Set α) :
    (∑ i ∈ s, μ i) S = ∑ i ∈ s, μ i S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

/-- Measure decomposition of `boundaryHausdorffMeasure P` across the open Euclidean domains
`facetInteriorDomain P F` (`2 ≤ d`). -/
private theorem lintegral_boundaryHausdorffMeasure_eq_sum_facets (hd : 2 ≤ d)
    {Φ : BoundaryPoint P → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ x, Φ x ∂boundaryHausdorffMeasure P =
      ∑ F ∈ P.facets,
        ∫⁻ v in facetInteriorDomain P F, Φ (facetChartMap P (by omega) F v) ∂volume := by
  have hd1 : 1 ≤ d := by omega
  -- Prove equality of measures `boundaryHausdorffMeasure P` and the sum of pushforwards:
  suffices hmeas_eq : boundaryHausdorffMeasure P =
      ∑ F ∈ P.facets,
        (volume.restrict (facetInteriorDomain P F)).map (facetChartMap P hd1 F) by
    have hm_chart : ∀ F : P.Facet,
        AEMeasurable (facetChartMap P hd1 F) (volume.restrict (facetInteriorDomain P F)) := by
      intro F
      have hcont_on : ContinuousOn (facetChartMap P hd1 F) (facetInteriorDomain P F) := by
        refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun v₁ hv₁ v₂ hv₂ ↦ ?_).continuousOn
        rw [NNReal.coe_one, one_mul, dist_eq_norm]
        exact (dist_facetChartMap_eq_norm P hd F
          (interior_subset hv₁.1) (interior_subset hv₂.1)).le
      exact hcont_on.aestronglyMeasurable (isOpen_facetInteriorDomain P F).measurableSet
        |>.aemeasurable
    rw [hmeas_eq, lintegral_finset_sum_measure']
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    exact lintegral_map' hΦ.aemeasurable (hm_chart F)
  ext S hS
  rw [boundaryHausdorffMeasure_apply_eq_sum_facets P hd S, finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  set A := facetAffineSpan P F
  have : Nonempty A := ⟨facetBasepoint P F⟩
  have hdim_span : Module.finrank ℝ (affineSpan ℝ F.carrier).direction = d - 1 := by
    rw [direction_affineSpan]
    have := F.finrank_add_one
    omega
  have hdim : Module.finrank ℝ A.direction = d - 1 := hdim_span
  have hconv_CF : Convex ℝ (facetEmbed P F ⁻¹' F.carrier) := by
    let φ_aff : A.direction →ᵃ[ℝ] Euc d :=
      A.direction.subtype.toAffineMap + AffineMap.const ℝ A.direction (facetBasepoint P F : Euc d)
    have hfn : facetEmbed P F = φ_aff := funext fun v ↦ by
      change (v : Euc d) + _ = (v : Euc d) + _
      rfl
    rw [hfn]
    exact F.convex.affine_preimage φ_aff
  -- Wait: for `d = 2`, `d - 1 = 1`; in general `A.direction` is a submodule of finite-dimensional
  -- `Euc d`, so `FiniteDimensional ℝ A.direction` is ALREADY an automatic Mathlib instance!
  -- Show `volume.restrict (facetInteriorDomain P F) = volume.restrict (facetEmbed ⁻¹' F.carrier)`:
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
        fun v ⟨hvF, hvG⟩ ↦ ⟨(interior_subset hvF : v ∈ facetEmbed P F ⁻¹' F.carrier), hvG⟩
      have hvol_inter : (volume : Measure A.direction)
          (facetEmbed P F ⁻¹' (F.carrier ∩ G.carrier)) = 0 := by
        have hvadd := AffineSubspace.volume_preimage_coe_vadd A (facetBasepoint P F)
          (F.carrier ∩ G.carrier)
        have hinter_A : (F.carrier ∩ G.carrier) ∩ (A : Set (Euc d)) = F.carrier ∩ G.carrier :=
          inter_eq_left.mpr (inter_subset_left.trans (subset_affineSpan ℝ F.carrier))
        rw [hinter_A, hdim] at hvadd
        exact hvadd.trans (facet_inter_euclideanHausdorffMeasure_eq_zero P hd hne)
      exact measure_mono_null hsub hvol_inter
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
    exact (dist_facetChartMap_eq_norm P hd F
      (interior_subset hv₁.1) (interior_subset hv₂.1)).le
  have hm_chart : AEMeasurable (facetChartMap P hd1 F)
      ((volume : Measure A.direction).restrict (facetInteriorDomain P F)) :=
    (hcont_on.aestronglyMeasurable (isOpen_facetInteriorDomain P F).measurableSet).aemeasurable
  rw [Measure.map_apply₀ hm_chart hS.nullMeasurableSet, hrest_eq,
    Measure.restrict_apply' (F.isClosed.preimage (continuous_facetEmbed P F)).measurableSet,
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
    have hval_emb : x.val = facetEmbed P F v := hval
    have hvF : v ∈ facetEmbed P F ⁻¹' F.carrier := by
      show facetEmbed P F v ∈ F.carrier
      rw [← hval_emb]
      exact hxF
    obtain ⟨hchart_val, _⟩ := facetChartMap_mem_facet P hd1 F hvF
    have hchart_eq : facetChartMap P hd1 F v = x :=
      BoundaryPoint.ext (hchart_val.trans hval_emb.symm)
    exact ⟨hchart_eq ▸ hxS, hvF⟩
  · rintro ⟨hvS, hvF⟩
    obtain ⟨hchart_val, hchart_F⟩ := facetChartMap_mem_facet P hd1 F hvF
    exact ⟨facetChartMap P hd1 F v, ⟨hvS, hchart_F⟩, hchart_val⟩

/-- **Facet-Sum Euclidean Dirichlet Quadratic Form Identity**:
for every Lipschitz function `u : BoundaryPoint P → ℝ` (`2 ≤ d`),
`½ ∫ |D u|² dμ` equals `(2 * boundaryArea P)⁻¹` times the sum over `F ∈ P.facets` of the
Euclidean Sobolev gradient integral
`∫⁻ v in facetInteriorDomain P F, ‖fderiv ℝ u_F v‖ₑ ^ 2 ∂volume`. -/
theorem boundary_lintegral_localLipschitzConstant_sq_eq_sum_facets (hd : 2 ≤ d)
    {u : BoundaryPoint P → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u) :
    (∫⁻ x, TauCeti.localLipschitzConstant u x ^ 2 ∂boundaryMeasure P) / 2 =
      ((boundaryArea P)⁻¹ *
        ∑ F ∈ P.facets,
          ∫⁻ v in facetInteriorDomain P F,
            ‖fderiv ℝ (u ∘ facetChartMap P (by omega) F) v‖ₑ ^ 2 ∂volume) / 2 := by
  have hd1 : 1 ≤ d := by omega
  have hm_slope : Measurable fun x ↦ TauCeti.localLipschitzConstant u x ^ 2 :=
    hu.continuous.measurable_localLipschitzConstant.pow_const 2
  rw [boundaryMeasure, lintegral_smul_measure, smul_eq_mul,
    lintegral_boundaryHausdorffMeasure_eq_sum_facets P hd hm_slope]
  congr 2
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  set Ω_F := facetInteriorDomain P F
  set ψ_F := facetChartMap P hd1 F
  set u_F := u ∘ ψ_F
  -- `u_F` is `K`-Lipschitz on the open set `Ω_F`, hence differentiable `volume`-a.e. on `Ω_F`!
  have huF_lip : LipschitzOnWith K u_F Ω_F := by
    refine LipschitzOnWith.of_dist_le_mul fun v₁ hv₁ v₂ hv₂ ↦ ?_
    dsimp only [u_F, Function.comp_apply]
    calc dist (u (ψ_F v₁)) (u (ψ_F v₂))
        ≤ (K : ℝ) * dist (ψ_F v₁) (ψ_F v₂) := hu.dist_le_mul _ _
      _ = (K : ℝ) * dist v₁ v₂ := by
          rw [dist_facetChartMap_eq_norm P hd F (interior_subset hv₁.1) (interior_subset hv₂.1),
            dist_eq_norm]
  have hae_diff : ∀ᵐ v ∂(volume : Measure (facetAffineSpan P F).direction),
      v ∈ Ω_F → DifferentiableAt ℝ u_F v :=
    huF_lip.locallyLipschitzOn.ae_differentiableAt_of_mem (isOpen_facetInteriorDomain P F)
  refine setLIntegral_congr_fun_ae (isOpen_facetInteriorDomain P F).measurableSet
    (hae_diff.mono fun v₀ hv₀_diff hv₀ ↦ ?_)
  -- Show `ψ_F` is a local ball isometry at `v₀ ∈ Ω_F`:
  set x₀ := ψ_F v₀
  let U_open : Set (BoundaryPoint P) := (⋃ G ∈ P.facets.erase F, facetSet P G)ᶜ
  have hU_open : IsOpen U_open :=
    (isClosed_biUnion_finset fun G _ ↦ isClosed_facetSet P G).isOpen_compl
  have hx₀_U : x₀ ∈ U_open := by
    obtain ⟨hval₀, _⟩ := facetChartMap_mem_facet P hd1 F (interior_subset hv₀.1)
    simp only [U_open, mem_compl_iff, mem_iUnion, facetSet, mem_ofPred_eq, not_exists]
    intro G hG hxG
    rw [hval₀] at hxG
    exact hv₀.2 (Set.mem_iUnion₂.mpr ⟨G, hG, hxG⟩)
  obtain ⟨r₁, hr₁, hball_U⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀_U
  obtain ⟨r₂, hr₂, hball_Ω⟩ := Metric.isOpen_iff.mp (isOpen_facetInteriorDomain P F) v₀ hv₀
  set r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  -- Inverse map `φ_F : BoundaryPoint P → (facetAffineSpan P F).direction`:
  classical
  let φ_F : BoundaryPoint P → (facetAffineSpan P F).direction := fun x ↦
    if hx : x.val -ᵥ (facetBasepoint P F : Euc d) ∈ (facetAffineSpan P F).direction then
      ⟨x.val -ᵥ (facetBasepoint P F : Euc d), hx⟩
    else 0
  have hU_sub_F : U_open ⊆ facetSet P F := by
    intro x hxU
    have hx_all : x ∈ ⋃ H ∈ P.facets, facetSet P H := by
      rw [biUnion_facetSet_eq_univ P]
      exact mem_univ x
    obtain ⟨H, hH, hxH⟩ := Set.mem_iUnion₂.mp hx_all
    by_cases hHF : H = F
    · exact hHF ▸ hxH
    · exfalso
      exact hxU (Set.mem_iUnion₂.mpr ⟨H, Finset.mem_erase.mpr ⟨hHF, hH⟩, hxH⟩)
  have hloc_V : ∀ w ∈ ball v₀ r, ψ_F w ∈ ball x₀ r ∧ φ_F (ψ_F w) = w ∧
      dist (ψ_F w) x₀ = dist w v₀ ∧ u (ψ_F w) = u_F w := by
    intro w hw
    have hw_Ω : w ∈ Ω_F := hball_Ω (ball_subset_ball (min_le_right _ _) hw)
    have hd_eq : dist (ψ_F w) x₀ = dist w v₀ := by
      rw [dist_facetChartMap_eq_norm P hd F (interior_subset hw_Ω.1) (interior_subset hv₀.1),
        dist_eq_norm]
    obtain ⟨hval_w, _⟩ := facetChartMap_mem_facet P hd1 F (interior_subset hw_Ω.1)
    have hφψ : φ_F (ψ_F w) = w := by
      have hvsub : (ψ_F w).val -ᵥ (facetBasepoint P F : Euc d) = (w : Euc d) := by
        rw [vsub_eq_sub, hval_w]
        exact add_sub_cancel_right _ _
      have hmem_dir : (ψ_F w).val -ᵥ (facetBasepoint P F : Euc d) ∈
          (facetAffineSpan P F).direction := by
        rw [hvsub]; exact w.2
      dsimp only [φ_F]
      rw [dite_eq_left hmem_dir]
      exact Subtype.ext hvsub
    exact ⟨mem_ball.mpr (hd_eq ▸ mem_ball.mp hw), hφψ, hd_eq, rfl⟩
  have hloc_U : ∀ x ∈ ball x₀ r, φ_F x ∈ ball v₀ r ∧ ψ_F (φ_F x) = x := by
    intro x hx
    have hxF : x.val ∈ F.carrier := hU_sub_F (hball_U (ball_subset_ball (min_le_left _ _) hx))
    have hx_aff : x.val ∈ facetAffineSpan P F := subset_affineSpan ℝ F.carrier hxF
    have hvsub_dir : x.val -ᵥ (facetBasepoint P F : Euc d) ∈ (facetAffineSpan P F).direction :=
      AffineSubspace.vsub_mem_direction hx_aff (facetBasepoint P F).2
    have hφ_val : (φ_F x : Euc d) = x.val - (facetBasepoint P F : Euc d) := by
      dsimp only [φ_F]
      rw [dite_eq_left hvsub_dir]
      exact vsub_eq_sub _ _
    have hembed_φ : facetEmbed P F (φ_F x) = x.val := by
      change (φ_F x : Euc d) + (facetBasepoint P F : Euc d) = x.val
      rw [hφ_val, sub_add_cancel]
    have hφ_mem_F : φ_F x ∈ facetEmbed P F ⁻¹' F.carrier := by
      show facetEmbed P F (φ_F x) ∈ F.carrier
      rw [hembed_φ]
      exact hxF
    have hψφ : ψ_F (φ_F x) = x := by
      obtain ⟨hval_φ, _⟩ := facetChartMap_mem_facet P hd1 F hφ_mem_F
      exact BoundaryPoint.ext (hval_φ.trans hembed_φ)
    have hd_φ : dist (φ_F x) v₀ < r := by
      have hd_eq : dist (ψ_F (φ_F x)) x₀ = dist (φ_F x) v₀ := by
        rw [dist_facetChartMap_eq_norm P hd F hφ_mem_F (interior_subset hv₀.1),
          dist_eq_norm]
      rw [← hd_eq, hψφ]
      exact mem_ball.mp hx
    exact ⟨mem_ball.mpr hd_φ, hψφ⟩
  have hslope_eq := localLipschitzConstant_eq_of_local_isometry hr hloc_V hloc_U
  have hfderiv_eq := localLipschitzConstant_eq_eNorm_of_hasFDerivAt (hv₀_diff hv₀).hasFDerivAt
  rw [hslope_eq, hfderiv_eq]

/-- **Parallelogram Law for Lipschitz Energies on `BoundaryPoint P`**:
for any two Lipschitz functions `u, w : BoundaryPoint P → ℝ` (`2 ≤ d`),
`½ ∫ |D(u + w)|² dμ + ½ ∫ |D(u - w)|² dμ = 2 (½ ∫ |D u|² dμ) + 2 (½ ∫ |D w|² dμ)`. -/
private theorem boundary_lipschitz_dirichlet_parallelogram (hd : 2 ≤ d)
    {u w : BoundaryPoint P → ℝ} {Ku Kw : ℝ≥0}
    (hu : LipschitzWith Ku u) (hw : LipschitzWith Kw w) :
    (∫⁻ x, TauCeti.localLipschitzConstant (u + w) x ^ 2 ∂boundaryMeasure P) / 2 +
      (∫⁻ x, TauCeti.localLipschitzConstant (u - w) x ^ 2 ∂boundaryMeasure P) / 2 =
    2 * ((∫⁻ x, TauCeti.localLipschitzConstant u x ^ 2 ∂boundaryMeasure P) / 2) +
      2 * ((∫⁻ x, TauCeti.localLipschitzConstant w x ^ 2 ∂boundaryMeasure P) / 2) := by
  have hd1 : 1 ≤ d := by omega
  have huw_add : LipschitzWith (Ku + Kw) (u + w) := hu.add hw
  have huw_sub : LipschitzWith (Ku + Kw) (u - w) :=
    sub_eq_add_neg u w ▸ hu.add hw.neg
  rw [boundary_lintegral_localLipschitzConstant_sq_eq_sum_facets P hd huw_add,
    boundary_lintegral_localLipschitzConstant_sq_eq_sum_facets P hd huw_sub,
    boundary_lintegral_localLipschitzConstant_sq_eq_sum_facets P hd hu,
    boundary_lintegral_localLipschitzConstant_sq_eq_sum_facets P hd hw]
  -- Pull `/ 2` and `(boundaryArea P)⁻¹` outside and sum facet-by-facet:
  rw [← ENNReal.add_div, ← mul_add, ← Finset.sum_add_distrib,
    ENNReal.mul_div_cancel (by norm_num) (by norm_num),
    ENNReal.mul_div_cancel (by norm_num) (by norm_num),
    ← mul_add, ← Finset.sum_add_distrib]
  have h2_div : ∀ (x : ℝ≥0∞), x / 2 = 2⁻¹ * x := fun x ↦ by
    rw [div_eq_mul_inv, mul_comm]
  rw [h2_div]
  have hinv_2 : 2⁻¹ * ((boundaryArea P)⁻¹ *
      ∑ F ∈ P.facets,
        (∫⁻ v in facetInteriorDomain P F,
            ‖fderiv ℝ ((u + w) ∘ facetChartMap P hd1 F) v‖ₑ ^ 2 ∂volume +
          ∫⁻ v in facetInteriorDomain P F,
            ‖fderiv ℝ ((u - w) ∘ facetChartMap P hd1 F) v‖ₑ ^ 2 ∂volume)) =
      (boundaryArea P)⁻¹ *
      ∑ F ∈ P.facets,
        2⁻¹ * (∫⁻ v in facetInteriorDomain P F,
            ‖fderiv ℝ ((u + w) ∘ facetChartMap P hd1 F) v‖ₑ ^ 2 ∂volume +
          ∫⁻ v in facetInteriorDomain P F,
            ‖fderiv ℝ ((u - w) ∘ facetChartMap P hd1 F) v‖ₑ ^ 2 ∂volume) := by
    rw [← mul_assoc, mul_comm 2⁻¹, mul_assoc, Finset.mul_sum]
  rw [hinv_2]
  congr 1
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  set Ω_F := facetInteriorDomain P F
  set ψ_F := facetChartMap P hd1 F
  set u_F := u ∘ ψ_F
  set w_F := w ∘ ψ_F
  have huF_lip : LipschitzOnWith Ku u_F Ω_F := by
    refine LipschitzOnWith.of_dist_le_mul fun v₁ hv₁ v₂ hv₂ ↦ ?_
    calc dist (u (ψ_F v₁)) (u (ψ_F v₂))
        ≤ (Ku : ℝ) * dist (ψ_F v₁) (ψ_F v₂) := hu.dist_le_mul _ _
      _ = (Ku : ℝ) * dist v₁ v₂ := by
          rw [dist_facetChartMap_eq_norm P hd F (interior_subset hv₁.1) (interior_subset hv₂.1),
            dist_eq_norm]
  have hwF_lip : LipschitzOnWith Kw w_F Ω_F := by
    refine LipschitzOnWith.of_dist_le_mul fun v₁ hv₁ v₂ hv₂ ↦ ?_
    calc dist (w (ψ_F v₁)) (w (ψ_F v₂))
        ≤ (Kw : ℝ) * dist (ψ_F v₁) (ψ_F v₂) := hw.dist_le_mul _ _
      _ = (Kw : ℝ) * dist v₁ v₂ := by
          rw [dist_facetChartMap_eq_norm P hd F (interior_subset hv₁.1) (interior_subset hv₂.1),
            dist_eq_norm]
  have hae_u : ∀ᵐ v ∂(volume : Measure (facetAffineSpan P F).direction),
      v ∈ Ω_F → DifferentiableAt ℝ u_F v :=
    huF_lip.locallyLipschitzOn.ae_differentiableAt_of_mem (isOpen_facetInteriorDomain P F)
  have hae_w : ∀ᵐ v ∂(volume : Measure (facetAffineSpan P F).direction),
      v ∈ Ω_F → DifferentiableAt ℝ w_F v :=
    hwF_lip.locallyLipschitzOn.ae_differentiableAt_of_mem (isOpen_facetInteriorDomain P F)
  -- Measurability of `v ↦ ‖fderiv ℝ g v‖ₑ ^ 2` via McShane extension + `localLipschitzConstant`:
  have haemeas_fderiv : ∀ (g : BoundaryPoint P → ℝ) {Kg : ℝ≥0} (hg : LipschitzWith Kg g),
      AEMeasurable (fun v ↦ ‖fderiv ℝ (g ∘ ψ_F) v‖ₑ ^ 2)
        ((volume : Measure (facetAffineSpan P F).direction).restrict Ω_F) := by
    intro g Kg hg
    have hgF_lip : LipschitzOnWith Kg (g ∘ ψ_F) Ω_F := by
      refine LipschitzOnWith.of_dist_le_mul fun v₁ hv₁ v₂ hv₂ ↦ ?_
      calc dist (g (ψ_F v₁)) (g (ψ_F v₂))
          ≤ (Kg : ℝ) * dist (ψ_F v₁) (ψ_F v₂) := hg.dist_le_mul _ _
        _ = (Kg : ℝ) * dist v₁ v₂ := by
            rw [dist_facetChartMap_eq_norm P hd F (interior_subset hv₁.1) (interior_subset hv₂.1),
              dist_eq_norm]
    obtain ⟨g_ext, hg_ext_lip, hg_ext_eq⟩ := hgF_lip.extend_real
    have hm_ext : Measurable fun v ↦ TauCeti.localLipschitzConstant g_ext v ^ 2 :=
      hg_ext_lip.continuous.measurable_localLipschitzConstant.pow_const 2
    refine hm_ext.aemeasurable.congr ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' (isOpen_facetInteriorDomain P F).measurableSet]
    refine (hgF_lip.locallyLipschitzOn.ae_differentiableAt_of_mem
      (isOpen_facetInteriorDomain P F)).mono fun v hv_diff hv ↦ ?_
    have hev : g_ext =ᶠ[𝓝 v] (g ∘ ψ_F) :=
      eventually_of_mem ((isOpen_facetInteriorDomain P F).mem_nhds hv) fun y hy ↦
        (hg_ext_eq hy).symm
    have hhd_ext : HasFDerivAt g_ext (fderiv ℝ (g ∘ ψ_F) v) v :=
      (hv_diff hv).hasFDerivAt.congr_of_eventuallyEq hev
    rw [localLipschitzConstant_eq_eNorm_of_hasFDerivAt hhd_ext]
  rw [← lintegral_add_left' (haemeas_fderiv (u + w) huw_add),
    ← lintegral_add_left' (haemeas_fderiv u hu)]
  -- Pointwise parallelogram law on `(facetAffineSpan P F).direction →L[ℝ] ℝ`:
  have hpara_ae :
      (fun v ↦ ‖fderiv ℝ ((u + w) ∘ ψ_F) v‖ₑ ^ 2 + ‖fderiv ℝ ((u - w) ∘ ψ_F) v‖ₑ ^ 2) =ᵐ[
        (volume : Measure (facetAffineSpan P F).direction).restrict Ω_F]
      fun v ↦ 2 * (‖fderiv ℝ (u ∘ ψ_F) v‖ₑ ^ 2 + ‖fderiv ℝ (w ∘ ψ_F) v‖ₑ ^ 2) := by
    rw [Filter.EventuallyEq, ae_restrict_iff' (isOpen_facetInteriorDomain P F).measurableSet]
    filter_upwards [hae_u, hae_w] with v hdu hdw hv
    have hadd_fn : (u + w) ∘ ψ_F = u_F + w_F := rfl
    have hsub_fn : (u - w) ∘ ψ_F = u_F - w_F := rfl
    rw [hadd_fn, hsub_fn, fderiv_add (hdu hv) (hdw hv), fderiv_sub (hdu hv) (hdw hv)]
    set L₁ := fderiv ℝ u_F v
    set L₂ := fderiv ℝ w_F v
    let iso := (InnerProductSpace.toDual ℝ (facetAffineSpan P F).direction).symm
    have hp := parallelogram_law_with_norm ℝ (iso L₁) (iso L₂)
    rw [← iso.map_add, ← iso.map_sub, iso.norm_map, iso.norm_map, iso.norm_map, iso.norm_map] at hp
    have hp_sq : ‖L₁ + L₂‖ ^ 2 + ‖L₁ - L₂‖ ^ 2 = 2 * (‖L₁‖ ^ 2 + ‖L₂‖ ^ 2) := by
      linarith [hp]
    simp only [← _root_.ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), hp_sq,
      ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  rw [lintegral_congr_ae hpara_ae,
    lintegral_const_mul' 2 _ (by norm_num), ← mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero (by norm_num), one_mul]

private theorem ennreal_le_liminf_add (u v : ℕ → ℝ≥0∞) :
    liminf u atTop + liminf v atTop ≤ liminf (fun n ↦ u n + v n) atTop := by
  set A := liminf u atTop
  set B := liminf v atTop
  rw [le_liminf_iff]
  intro c hc
  rcases eq_or_ne A 0 with hA0 | hA0
  · rw [hA0, zero_add] at hc
    exact (eventually_lt_of_lt_liminf hc).mono fun n hn ↦ hn.trans_le le_add_self
  rcases eq_or_ne B 0 with hB0 | hB0
  · rw [hB0, add_zero] at hc
    exact (eventually_lt_of_lt_liminf hc).mono fun n hn ↦ hn.trans_le le_self_add
  rcases eq_or_ne A ∞ with hAtop | hAtop
  · have hcA : c < A := hAtop ▸ lt_of_lt_of_le hc le_top
    exact (eventually_lt_of_lt_liminf hcA).mono fun n hn ↦ hn.trans_le le_self_add
  rcases eq_or_ne B ∞ with hBtop | hBtop
  · have hcB : c < B := hBtop ▸ lt_of_lt_of_le hc le_top
    exact (eventually_lt_of_lt_liminf hcB).mono fun n hn ↦ hn.trans_le le_add_self
  have hAB_top : A + B ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hAtop, hBtop⟩
  have hctop : c ≠ ∞ := (lt_of_lt_of_le hc le_top).ne
  have hc_real : c.toReal < A.toReal + B.toReal := by
    rw [← ENNReal.toReal_add hAtop hBtop]
    exact (ENNReal.toReal_lt_toReal hctop hAB_top).mpr hc
  have hA_pos : 0 < A.toReal := ENNReal.toReal_pos hA0 hAtop
  have hB_pos : 0 < B.toReal := ENNReal.toReal_pos hB0 hBtop
  let η : ℝ := min ((A.toReal + B.toReal - c.toReal) / 3) (min (A.toReal / 2) (B.toReal / 2))
  have hη_pos : 0 < η := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have ha_lt : ENNReal.ofReal (A.toReal - η) < A := by
    conv_rhs => rw [← ENNReal.ofReal_toReal hAtop]
    exact (ENNReal.ofReal_lt_ofReal_iff hA_pos).mpr (by linarith)
  have hb_lt : ENNReal.ofReal (B.toReal - η) < B := by
    conv_rhs => rw [← ENNReal.ofReal_toReal hBtop]
    exact (ENNReal.ofReal_lt_ofReal_iff hB_pos).mpr (by linarith)
  filter_upwards [eventually_lt_of_lt_liminf ha_lt, eventually_lt_of_lt_liminf hb_lt]
    with n hna hnb
  have hc_le : c ≤ ENNReal.ofReal (A.toReal - η) + ENNReal.ofReal (B.toReal - η) := by
    have hη1 : η ≤ (A.toReal + B.toReal - c.toReal) / 3 := min_le_left _ _
    have hηA : η ≤ A.toReal / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hηB : η ≤ B.toReal / 2 := (min_le_right _ _).trans (min_le_right _ _)
    rw [← ENNReal.ofReal_toReal hctop,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact lt_of_le_of_lt hc_le (ENNReal.add_lt_add hna hnb)

/-- **Unconditional Infinitesimal Hilbertianity of `BoundaryPolytopeMMS P`**:
for every full-dimensional compact convex `d`-polytope `P` (`2 ≤ d`), the Cheeger energy on
`BoundaryPolytopeMMS P` satisfies the parallelogram law. -/
theorem boundary_infinitesimallyHilbertian (hd : 2 ≤ d) :
    InfinitesimallyHilbertian (BoundaryPolytopeMMS P) := by
  -- First prove `Ch(f + g) + Ch(f - g) ≤ 2 * Ch(f) + 2 * Ch(g)` for all `f, g : Lp ℝ 2 μ`:
  have hle_para : ∀ f g : Lp ℝ 2 (boundaryMeasure P),
      TauCeti.cheegerEnergy (boundaryMeasure P) (f + g) +
        TauCeti.cheegerEnergy (boundaryMeasure P) (f - g) ≤
      2 * TauCeti.cheegerEnergy (boundaryMeasure P) f +
        2 * TauCeti.cheegerEnergy (boundaryMeasure P) g := by
    intro f g
    rcases eq_or_ne (TauCeti.cheegerEnergy (boundaryMeasure P) f) ∞ with hf | hf
    · simp [hf]
    rcases eq_or_ne (TauCeti.cheegerEnergy (boundaryMeasure P) g) ∞ with hg | hg
    · simp [hg]
    obtain ⟨u, hu, hKu, hfu, hEu⟩ := TauCeti.exists_tendsto_cheegerEnergy hf
    obtain ⟨w, hw, hKw, hgw, hEw⟩ := TauCeti.exists_tendsto_cheegerEnergy hg
    have huw_add : ∀ n, MemLp (u n + w n) 2 (boundaryMeasure P) := fun n ↦ (hu n).add (hw n)
    have huw_sub : ∀ n, MemLp (u n - w n) 2 (boundaryMeasure P) := fun n ↦ (hu n).sub (hw n)
    have hK_add : ∀ n, ∃ K, LipschitzWith K (u n + w n) := fun n ↦ by
      obtain ⟨K₁, hK₁⟩ := hKu n
      obtain ⟨K₂, hK₂⟩ := hKw n
      exact ⟨K₁ + K₂, hK₁.add hK₂⟩
    have hK_sub : ∀ n, ∃ K, LipschitzWith K (u n - w n) := fun n ↦ by
      obtain ⟨K₁, hK₁⟩ := hKu n
      obtain ⟨K₂, hK₂⟩ := hKw n
      exact ⟨K₁ + K₂, sub_eq_add_neg (u n) (w n) ▸ hK₁.add hK₂.neg⟩
    have htend_add : Tendsto (fun n ↦ (huw_add n).toLp (u n + w n)) atTop (𝓝 (f + g)) :=
      (hfu.add hgw).congr fun n ↦ (MemLp.toLp_add (hu n) (hw n)).symm
    have htend_sub : Tendsto (fun n ↦ (huw_sub n).toLp (u n - w n)) atTop (𝓝 (f - g)) :=
      (hfu.sub hgw).congr fun n ↦ (MemLp.toLp_sub (hu n) (hw n)).symm
    have hlim_rhs : Tendsto (fun n ↦
        2 * ((∫⁻ x, TauCeti.localLipschitzConstant (u n) x ^ 2 ∂boundaryMeasure P) / 2) +
          2 * ((∫⁻ x, TauCeti.localLipschitzConstant (w n) x ^ 2 ∂boundaryMeasure P) / 2))
        atTop (𝓝 (2 * TauCeti.cheegerEnergy (boundaryMeasure P) f +
          2 * TauCeti.cheegerEnergy (boundaryMeasure P) g)) :=
      (ENNReal.Tendsto.const_mul hEu (Or.inr (by norm_num))).add
        (ENNReal.Tendsto.const_mul hEw (Or.inr (by norm_num)))
    calc TauCeti.cheegerEnergy (boundaryMeasure P) (f + g) +
            TauCeti.cheegerEnergy (boundaryMeasure P) (f - g)
        ≤ liminf (fun n ↦
            (∫⁻ x, TauCeti.localLipschitzConstant (u n + w n) x ^ 2 ∂boundaryMeasure P) / 2)
            atTop +
          liminf (fun n ↦
            (∫⁻ x, TauCeti.localLipschitzConstant (u n - w n) x ^ 2 ∂boundaryMeasure P) / 2)
            atTop :=
          add_le_add (TauCeti.cheegerEnergy_le_liminf hK_add huw_add htend_add)
            (TauCeti.cheegerEnergy_le_liminf hK_sub huw_sub htend_sub)
      _ ≤ liminf (fun n ↦
            (∫⁻ x, TauCeti.localLipschitzConstant (u n + w n) x ^ 2 ∂boundaryMeasure P) / 2 +
            (∫⁻ x, TauCeti.localLipschitzConstant (u n - w n) x ^ 2 ∂boundaryMeasure P) / 2)
            atTop := ennreal_le_liminf_add _ _
      _ = liminf (fun n ↦
            2 * ((∫⁻ x, TauCeti.localLipschitzConstant (u n) x ^ 2 ∂boundaryMeasure P) / 2) +
            2 * ((∫⁻ x, TauCeti.localLipschitzConstant (w n) x ^ 2 ∂boundaryMeasure P) / 2))
            atTop := by
          refine liminf_congr (Eventually.of_forall fun n ↦ ?_)
          obtain ⟨K₁, hK₁⟩ := hKu n
          obtain ⟨K₂, hK₂⟩ := hKw n
          exact boundary_lipschitz_dirichlet_parallelogram P hd hK₁ hK₂
      _ = 2 * TauCeti.cheegerEnergy (boundaryMeasure P) f +
            2 * TauCeti.cheegerEnergy (boundaryMeasure P) g := hlim_rhs.liminf_eq
  -- Deduce equality by substituting `(f + g, f - g)` and canceling `2`:
  unfold InfinitesimallyHilbertian
  rw [reference_boundaryPolytopeMMS]
  intro f g
  refine le_antisymm (hle_para f g) ?_
  have hrev := hle_para (f + g) (f - g)
  have hsum : (f + g) + (f - g) = (2 : ℝ) • f := by module
  have hdiff : (f + g) - (f - g) = (2 : ℝ) • g := by module
  rw [hsum, hdiff, TauCeti.cheegerEnergy_smul, TauCeti.cheegerEnergy_smul] at hrev
  have henorm2 : ‖(2 : ℝ)‖ₑ ^ 2 = 4 := by
    rw [← _root_.ofReal_norm, Real.norm_ofNat]
    norm_num
  have h4 : 4 * TauCeti.cheegerEnergy (boundaryMeasure P) f +
      4 * TauCeti.cheegerEnergy (boundaryMeasure P) g =
      2 * (2 * TauCeti.cheegerEnergy (boundaryMeasure P) f +
        2 * TauCeti.cheegerEnergy (boundaryMeasure P) g) := by ring
  have hrhs2 : 2 * TauCeti.cheegerEnergy (boundaryMeasure P) (f + g) +
      2 * TauCeti.cheegerEnergy (boundaryMeasure P) (f - g) =
      2 * (TauCeti.cheegerEnergy (boundaryMeasure P) (f + g) +
        TauCeti.cheegerEnergy (boundaryMeasure P) (f - g)) := (mul_add 2 _ _).symm
  rw [henorm2, h4, hrhs2] at hrev
  have hmul := mul_le_mul_right hrev (2 : ℝ≥0∞)⁻¹
  rwa [← mul_assoc, ← mul_assoc,
    ENNReal.inv_mul_cancel two_ne_zero (by norm_num), one_mul, one_mul] at hmul

/-- **Unconditional `RCD(0, d - 1)` and `RCD(0, ∞)` on Polytope Boundaries
(`thm_boundary_rcd_zero`)**:
for every full-dimensional compact convex `d`-polytope `P` (`3 ≤ d`), `BoundaryPolytopeMMS P`
satisfies both `RCD (BoundaryPolytopeMMS P) 0 ((d : ℝ) - 1)` and
`RCDInfinity (BoundaryPolytopeMMS P) 0`. -/
theorem thm_boundary_rcd_zero (hd : 3 ≤ d) :
    RCD (BoundaryPolytopeMMS P) 0 ((d : ℝ) - 1) ∧
      RCDInfinity (BoundaryPolytopeMMS P) 0 :=
  ⟨⟨thm_boundary_curvatureDimension_zero P hd,
      boundary_infinitesimallyHilbertian P (Nat.le_trans (Nat.le_succ 2) hd)⟩,
    ⟨thm_boundary_curvatureDimensionInfinity_zero P hd,
      boundary_infinitesimallyHilbertian P (Nat.le_trans (Nat.le_succ 2) hd)⟩⟩

/-- Alias for `thm_boundary_rcd_zero`. -/
alias thm_boundary_RCD_zero := thm_boundary_rcd_zero

/-- **Bundled Theorem 2.2 (`thm_boundary_alexandrov_cd`, `thm:boundary-alexandrov-cd`)**:
for every full-dimensional compact convex `d`-polytope `P` (`3 ≤ d`), the intrinsic boundary
metric-measure space `(BoundaryPoint P, d_∂P, boundaryMeasure P)` (`BoundaryPolytopeMMS P`) is a
proper geodesic length space of full support satisfying `CD(0, d - 1)`, `CD(0, ∞)`
($\operatorname{Curv} \ge 0$), `InfinitesimallyHilbertian`, `RCD(0, d - 1)`, and `RCD(0, ∞)`. -/
theorem thm_boundary_alexandrov_cd (hd : 3 ≤ d) :
    ProperSpace (BoundaryPoint P) ∧
      TauCeti.IsLengthSpace (BoundaryPoint P) ∧
      TauCeti.IsGeodesicSpace (BoundaryPoint P) ∧
      (BoundaryPolytopeMMS P).support = Set.univ ∧
      (BoundaryPolytopeMMS P).CurvatureDimension 0 ((d : ℝ) - 1) ∧
      (BoundaryPolytopeMMS P).CurvatureDimensionInfinity 0 ∧
      InfinitesimallyHilbertian (BoundaryPolytopeMMS P) ∧
      RCD (BoundaryPolytopeMMS P) 0 ((d : ℝ) - 1) ∧
      RCDInfinity (BoundaryPolytopeMMS P) 0 := by
  obtain ⟨hprop, hlen, hgeo, _⟩ := thm_boundary_geodesic_proper P (by omega)
  obtain ⟨hrcd, hrcd_inf⟩ := thm_boundary_rcd_zero P hd
  exact ⟨hprop, hlen, hgeo, support_boundaryPolytopeMMS_eq_univ P (by omega),
    hrcd.1, hrcd_inf.1, hrcd.2, hrcd, hrcd_inf⟩

end FacetDirichletAndRCD

end RoughRicciPolytopes

end

