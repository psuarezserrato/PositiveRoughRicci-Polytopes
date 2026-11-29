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

public import RoughRicciPolytopes.Spectral.PullingTriangulation
public import RoughRicciPolytopes.BoundaryAlexandrov.BoundaryPoincare
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Fourier.Wirtinger
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.Jacobian.Plane
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.EMetricSpace.Lipschitz

/-!
# MainTheorem A: Conforming $P_1$, Delaunay, and $1$-Skeleton Spectral Gaps (`Spectral/TheoremA`)

For every full-dimensional compact convex $d$-polytope $P \subset \mathbb{R}^d$ ($d \ge 3$), this
module formalizes `AlexandrovSpectralPolytopes-2026.tex` §2.2–2.3 (`thm:poincare-spectral-gap`,
`prop:spectral-convergence`, and `rem:orbit-averaging-pulling`) unconditionally:

1. **Continuum, $P_1$, Cotangent, and Graph Spectral Gaps**:
   `continuumSpectralGap P` ($\lambda_1(\partial P) \ge \pi^2 / D_{\partial P}^2$),
   `p1SpectralGap T` ($\lambda_1^{P_1}(\mathcal{T})$), `cotanSpectralGap T`
   ($\lambda_1^{\mathrm{cot}}(\mathcal{T})$), and `graphSpectralGap P c m`
   ($\lambda_1(G(P), c, m)$).
2. **MainTheorem A Parts (1)–(3)**:
   - Lossless conforming $P_1$ Rayleigh–Ritz bound $\lambda_1^{P_1}(\mathcal{T}) \ge
     \lambda_1(\partial P) \ge \pi^2 / D_{\partial P}^2$;
   - Exact global mass-lumping estimate $0 \le \operatorname{Var}_{m_{\mathrm{bar}}}(f) -
     \mathcal{M}^{\mathcal{T}}(f) \le \frac{d-1}{2(d+1)} L_T(\mathcal{T})^2
     \mathcal{E}_{P_1}^{\mathcal{T}}(f)$, lumped cotangent lower bounds, and 3D intrinsic Delaunay
     non-negativity;
   - Strictly positive facet-routed $1$-skeleton conductances `routedConductance P T`
     ($c_{ab}^{\mathcal{T}} > 0$ on every edge $\{a, b\} \in E(P)$), routing load
     `routingLoad P T` ($\nu_{\mathrm{route}}(\mathcal{T}) \ge 1$, $= 1$ when simplicial),
     uniformized Markov kernel `uniformizedWalk P T` ($K_{\mathrm{std}}$), and conditioning bound
     `spectralGapStd P T` ($\gamma(K_{\mathrm{std}})$).
3. **Symmetry Orbit Averaging (`rem_orbit_averaging_pulling`)**:
   $\operatorname{Aut}(P)$-invariant `(orbitAvgConductance, orbitAvgBaryWeight)` with
   $\rho_{\mathrm{sym}} \ge 1$ and $\rho_{\mathrm{sym}} = 1$ under uniform vertex weights.
4. **Refinement Spectral Convergence (`prop_spectral_convergence` & MainTheorem A Part (4))**:
   - Facet-subdividing refinements $\mathcal{T}_k$ ($L_T(\mathcal{T}_k) \to 0$, shape-regular
     $\theta_0 > 0$) satisfy $\lambda_1^{P_1}(\mathcal{T}_k),
     \lambda_1^{\mathrm{cot}}(\mathcal{T}_k) \to \lambda_1(\partial P)$, and
     $(d - 1)\lambda_1(\partial P)$ when asymptotically regular;
   - Inscribed shape-regular simplicial $3$-polytopes $P_k \subset \mathbb{R}^3$ on $S^2$ with
     $L_T(P_k) \to 0$ satisfy $\lambda_1^{P_1}(P_k), \lambda_1^{\mathrm{cot}}(P_k) \to 2$, with
     exact factor $2$ ($c_{uv} = 2 w_{uv}^{\mathrm{cot}}$) on equilateral triangulations and limit
     $4$ along asymptotically equilateral sequences.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Module AffineSubspace intervalIntegral
open scoped Classical ENNReal NNReal BigOperators Topology RealInnerProductSpace Interval Matrix

namespace RoughRicciPolytopes

/-! ### 0. Pre-Proved Algebraic Helper Lemmas (`T0`) -/

-- tier: T0
theorem v3_lumped_cotan_monotone {x y c : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hc : 0 ≤ c) :
    x / (1 + c * x) ≤ y / (1 + c * y) := by
  have hx1 : 0 < 1 + c * x := by nlinarith
  have hy1 : 0 < 1 + c * y := by nlinarith
  rw [div_le_div_iff₀ hx1 hy1]
  nlinarith

-- tier: T0
theorem v3_lumped_cotan_inv_eq {y c : ℝ} (hy : 0 < y) (hc : 0 ≤ c) :
    (1 / y + c)⁻¹ = y / (1 + c * y) := by
  have hy_ne : y ≠ 0 := hy.ne'
  have hden : 0 < 1 + c * y := by nlinarith
  field_simp [hy_ne, hden.ne']

-- tier: T0
theorem orbit_avg_rho_sym_bound {ρ v e : ℝ} (hρ : 1 ≤ ρ) (hve : v ≤ ρ * e) :
    v / ρ ≤ e := by
  have hρ_pos : 0 < ρ := by linarith
  exact (div_le_iff₀ hρ_pos).mpr (by linarith)

-- tier: T0
theorem path_telescoping_sq_two (a b c : ℝ) :
    (a - c) ^ 2 ≤ 2 * ((a - b) ^ 2 + (b - c) ^ 2) := by
  nlinarith [sq_nonneg ((a - b) - (b - c))]

/-! ### 1. Continuum, Conforming $P_1$, Lumped Cotangent, and Graph Rayleigh Quotients -/

section RayleighQuotients

variable {d : ℕ} (P : ConvexPolytope d)

/-- Admissible Rayleigh quotients for the continuum first non-zero Neumann–Alexandrov eigenvalue
$\lambda_1(\partial P, d_{\partial P}, \mu)$ (`AlexandrovSpectralPolytopes-2026.tex` L547–550). -/
def continuumRayleighSet : Set ℝ :=
  {q : ℝ | ∃ u : BoundaryPoint P → ℝ,
    (∃ K : ℝ≥0, LipschitzWith K u) ∧
    ∫ x, u x ∂(boundaryMeasure P) = 0 ∧
    0 < ∫ x, (u x) ^ 2 ∂(boundaryMeasure P) ∧
    q = (∫ x, ((TauCeti.localLipschitzConstant u x).toReal) ^ 2 ∂(boundaryMeasure P)) /
          (∫ x, (u x) ^ 2 ∂(boundaryMeasure P))}

/-- Continuum first non-zero eigenvalue $\lambda_1(\partial P) = \lambda_1(\partial P,
d_{\partial P}, \mu)$ (`AlexandrovSpectralPolytopes-2026.tex` L547–550). -/
def continuumSpectralGap : ℝ :=
  sInf (continuumRayleighSet P)

/-- On `(BoundaryPoint P, boundaryMeasure P)` (`2 ≤ d`), any continuous function taking a non-zero
value at some point has strictly positive $L^2(\mu_{\partial P})$ integral. -/
theorem integral_sq_boundaryMeasure_pos_of_ne_zero (hd : 2 ≤ d) {u : BoundaryPoint P → ℝ}
    (hu : Continuous u) {x₀ : BoundaryPoint P} (hx₀ : u x₀ ≠ 0) :
    0 < ∫ x, (u x) ^ 2 ∂(boundaryMeasure P) := by
  have : (boundaryMeasure P).IsOpenPosMeasure := isOpenPosMeasure_boundaryMeasure P hd
  have : IsProbabilityMeasure (boundaryMeasure P) := isProbabilityMeasure_boundaryMeasure P hd
  set c₀ : ℝ := |u x₀| / 2
  have hc₀_pos : 0 < c₀ := half_pos (abs_pos.mpr hx₀)
  have hopen : IsOpen {x : BoundaryPoint P | c₀ < |u x|} :=
    isOpen_lt continuous_const hu.norm
  have hx₀_mem : x₀ ∈ {x : BoundaryPoint P | c₀ < |u x|} := by
    change |u x₀| / 2 < |u x₀|
    linarith [abs_pos.mpr hx₀]
  let U : Set (BoundaryPoint P) := {x : BoundaryPoint P | c₀ < |u x|}
  have hμU_pos : 0 < (boundaryMeasure P).real U :=
    ENNReal.toReal_pos (hopen.measure_pos (boundaryMeasure P) ⟨x₀, hx₀_mem⟩).ne'
      (measure_ne_top _ _)
  have hint : Integrable (fun x ↦ (u x) ^ 2) (boundaryMeasure P) :=
    (hu.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle_ind : ∀ x : BoundaryPoint P,
      U.indicator (fun _ ↦ c₀ ^ 2) x ≤ (u x) ^ 2 := by
    intro x
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx, ← sq_abs (u x)]
      exact pow_le_pow_left₀ hc₀_pos.le (le_of_lt hx) 2
    · rw [Set.indicator_of_notMem hx]
      exact sq_nonneg _
  have hint_ind : Integrable (U.indicator fun _ : BoundaryPoint P ↦ c₀ ^ 2)
      (boundaryMeasure P) :=
    (integrable_const (c₀ ^ 2)).indicator hopen.measurableSet
  calc 0 < (boundaryMeasure P).real U * c₀ ^ 2 := mul_pos hμU_pos (sq_pos_of_pos hc₀_pos)
    _ = ∫ x, U.indicator (fun _ ↦ c₀ ^ 2) x ∂(boundaryMeasure P) := by
        rw [MeasureTheory.integral_indicator hopen.measurableSet, setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x, (u x) ^ 2 ∂(boundaryMeasure P) :=
        integral_mono hint_ind hint hle_ind

theorem continuumRayleighSet_bddBelow : BddBelow (continuumRayleighSet P) := by
  refine ⟨0, ?_⟩
  rintro q ⟨u, _, _, hu2_pos, rfl⟩
  exact div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) hu2_pos.le

theorem continuumRayleighSet_nonempty (hd : 2 ≤ d) : (continuumRayleighSet P).Nonempty := by
  have hd1 : 1 ≤ d := by omega
  have : IsProbabilityMeasure (boundaryMeasure P) := isProbabilityMeasure_boundaryMeasure P hd
  have hcard : 2 ≤ Fintype.card P.Vertex := P.card_vertex_ge_two hd1
  have : Nontrivial P.Vertex := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne P.Vertex
  let p₀ : BoundaryPoint P := vertexBoundaryPoint P hd1 v₀
  let p₁ : BoundaryPoint P := vertexBoundaryPoint P hd1 v₁
  have hp_ne : p₀ ≠ p₁ := fun h ↦ hne (vertexBoundaryPoint_injective P hd1 h)
  let g : BoundaryPoint P → ℝ := fun x ↦ dist x p₀
  have hg_lip : LipschitzWith 1 g := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    exact abs_dist_sub_le x y p₀
  let m : ℝ := ∫ y, g y ∂(boundaryMeasure P)
  let u : BoundaryPoint P → ℝ := fun x ↦ g x - m
  have hu_lip : LipschitzWith 1 u := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simpa [u, Real.dist_eq] using hg_lip.dist_le_mul x y
  have hg_int : Integrable g (boundaryMeasure P) :=
    hg_lip.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu_mean : ∫ x, u x ∂(boundaryMeasure P) = 0 := by
    dsimp only [u]
    rw [integral_sub hg_int (integrable_const m), MeasureTheory.integral_const, probReal_univ,
      one_smul, sub_self]
  have hu_ne : ∃ x₀ : BoundaryPoint P, u x₀ ≠ 0 := by
    by_cases h0 : u p₀ = 0
    · refine ⟨p₁, fun h1 ↦ ?_⟩
      have hdiff : u p₁ - u p₀ = dist p₁ p₀ := by
        dsimp only [u, g]
        rw [dist_self]
        ring
      rw [h0, h1, sub_self] at hdiff
      exact dist_ne_zero.mpr hp_ne.symm hdiff.symm
    · exact ⟨p₀, h0⟩
  obtain ⟨x₀, hx₀⟩ := hu_ne
  have hu2_pos : 0 < ∫ x, (u x) ^ 2 ∂(boundaryMeasure P) :=
    integral_sq_boundaryMeasure_pos_of_ne_zero P hd hu_lip.continuous hx₀
  exact ⟨_, ⟨u, ⟨1, hu_lip⟩, hu_mean, hu2_pos, rfl⟩⟩

/-- **Continuum Sharp Spectral Gap (`thm_boundary_poincare_pi_sq` consequence)**:
for every `P : ConvexPolytope d` (`3 ≤ d`), $\lambda_1(\partial P) \ge \pi^2 / D_{\partial P}^2$. -/
theorem continuumSpectralGap_ge_pi_sq (P : ConvexPolytope d) (hd : 3 ≤ d) :
    Real.pi ^ 2 / (boundaryDiam P) ^ 2 ≤ continuumSpectralGap P := by
  refine le_csInf (continuumRayleighSet_nonempty P (by omega)) ?_
  rintro q ⟨u, hu_lip, hu_mean, hu2_pos, rfl⟩
  have hpoin := thm_boundary_poincare_pi_sq_zero_mean P hd hu_lip hu_mean
  exact (le_div_iff₀ hu2_pos).mpr hpoin

theorem continuumSpectralGap_pos (P : ConvexPolytope d) (hd : 3 ≤ d) :
    0 < continuumSpectralGap P := by
  have hD : 0 < boundaryDiam P := boundaryDiam_pos P (by omega)
  have hpi : 0 < Real.pi ^ 2 / (boundaryDiam P) ^ 2 :=
    div_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hD)
  exact lt_of_lt_of_le hpi (continuumSpectralGap_ge_pi_sq P hd)

theorem continuumSpectralGap_mul_le {u : BoundaryPoint P → ℝ}
    (hu : ∃ K : ℝ≥0, LipschitzWith K u)
    (hmean : ∫ x, u x ∂(boundaryMeasure P) = 0) :
    continuumSpectralGap P * ∫ x, (u x) ^ 2 ∂(boundaryMeasure P) ≤
      ∫ x, ((TauCeti.localLipschitzConstant u x).toReal) ^ 2 ∂(boundaryMeasure P) := by
  have h2_nn : 0 ≤ ∫ x, (u x) ^ 2 ∂(boundaryMeasure P) := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le h2_nn with h0 | hpos
  · rw [← h0, mul_zero]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  · have hmem : (∫ x, ((TauCeti.localLipschitzConstant u x).toReal) ^ 2 ∂(boundaryMeasure P)) /
        (∫ x, (u x) ^ 2 ∂(boundaryMeasure P)) ∈ continuumRayleighSet P :=
      ⟨u, hu, hmean, hpos, rfl⟩
    have hle := csInf_le (continuumRayleighSet_bddBelow P) hmem
    exact (le_div_iff₀ hpos).mp hle

end RayleighQuotients

section DiscreteFEMGaps

variable {d : ℕ} {P : ConvexPolytope d} (T : IntrinsicDeltaComplex P)

/-- Admissible Rayleigh quotients for the consistent-mass conforming $P_1$ eigenvalue
$\lambda_1^{P_1}(\mathcal{T})$ (`AlexandrovSpectralPolytopes-2026.tex` L570–572). -/
def p1RayleighSet : Set ℝ :=
  {q : ℝ | ∃ f : P.Vertex → ℝ,
    T.baryMean f = 0 ∧ (∃ v : P.Vertex, f v ≠ 0) ∧
    q = T.dirichletEnergyP1 f / T.massForm f}

/-- Consistent-mass conforming $P_1$ first non-zero eigenvalue $\lambda_1^{P_1}(\mathcal{T})$
(`AlexandrovSpectralPolytopes-2026.tex` L570–572). -/
def p1SpectralGap : ℝ :=
  sInf (p1RayleighSet T)

/-- Admissible Rayleigh quotients for the lumped-mass cotangent eigenvalue
$\lambda_1^{\mathrm{cot}}(\mathcal{T})$ (`AlexandrovSpectralPolytopes-2026.tex` L574–576). -/
def cotanRayleighSet : Set ℝ :=
  {q : ℝ | ∃ f : P.Vertex → ℝ,
    0 < T.baryVar f ∧
    q = T.dirichletEnergyP1 f / T.baryVar f}

/-- Lumped-mass cotangent first non-zero eigenvalue $\lambda_1^{\mathrm{cot}}(\mathcal{T})$
(`AlexandrovSpectralPolytopes-2026.tex` L574–576). -/
def cotanSpectralGap : ℝ :=
  sInf (cotanRayleighSet T)

theorem baryVar_eq_sum_sq_of_baryMean_eq_zero {P : ConvexPolytope d}
    (T : IntrinsicDeltaComplex P) {f : P.Vertex → ℝ} (hmean : T.baryMean f = 0) :
    T.baryVar f = ∑ v : P.Vertex, (f v) ^ 2 * T.baryWeight v := by
  unfold IntrinsicDeltaComplex.baryVar
  simp [hmean]

theorem baryVar_pos_of_baryMean_eq_zero_of_ne_zero {f : P.Vertex → ℝ}
    (hmean : T.baryMean f = 0) {v₀ : P.Vertex} (hv₀ : f v₀ ≠ 0) :
    0 < T.baryVar f := by
  rw [baryVar_eq_sum_sq_of_baryMean_eq_zero T hmean]
  have hterm : 0 < (f v₀) ^ 2 * T.baryWeight v₀ :=
    mul_pos (sq_pos_of_ne_zero hv₀) (T.baryWeight_pos v₀)
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (fun v _ ↦ mul_nonneg (sq_nonneg _) (T.baryWeight_pos v).le)
      (Finset.mem_univ v₀))

theorem massForm_pos_of_baryMean_eq_zero_of_ne_zero {P : ConvexPolytope d}
    (T : IntrinsicDeltaComplex P) {f : P.Vertex → ℝ}
    (hmean : T.baryMean f = 0) {v₀ : P.Vertex} (hv₀ : f v₀ ≠ 0) :
    0 < T.massForm f := by
  have hvar_pos := baryVar_pos_of_baryMean_eq_zero_of_ne_zero T hmean hv₀
  have hdiv_pos : 0 < (1 / ((d : ℝ) + 1)) * T.baryVar f := by
    have hd_pos : 0 < (d : ℝ) + 1 := by positivity
    exact mul_pos (one_div_pos.mpr hd_pos) hvar_pos
  rw [baryVar_eq_sum_sq_of_baryMean_eq_zero T hmean] at hdiv_pos
  exact lt_of_lt_of_le hdiv_pos (T.sum_sq_baryWeight_div_le_massForm f)

theorem exists_baryMean_zero_ne_zero :
    ∃ f : P.Vertex → ℝ, T.baryMean f = 0 ∧ ∃ v : P.Vertex, f v ≠ 0 := by
  have hcard : 3 ≤ Fintype.card P.Vertex := P.card_vertex_ge_three T.two_le_dim
  have : Nontrivial P.Vertex := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne P.Vertex
  let g : P.Vertex → ℝ := fun v ↦ if v = v₀ then 1 else 0
  let f : P.Vertex → ℝ := fun v ↦ g v - T.baryMean g
  have hmean : T.baryMean f = 0 := T.baryMean_sub_baryMean g
  refine ⟨f, hmean, ?_⟩
  by_cases h0 : f v₀ = 0
  · refine ⟨v₁, fun h1 ↦ ?_⟩
    have hdiff : f v₀ - f v₁ = 1 := by
      dsimp only [f, g]
      simp [hne.symm]
    rw [h0, h1, sub_self] at hdiff
    exact zero_ne_one hdiff
  · exact ⟨v₀, h0⟩

theorem p1RayleighSet_nonempty : (p1RayleighSet T).Nonempty := by
  obtain ⟨f, hmean, hv⟩ := exists_baryMean_zero_ne_zero T
  exact ⟨_, f, hmean, hv, rfl⟩

theorem p1RayleighSet_bddBelow : BddBelow (p1RayleighSet T) := by
  refine ⟨0, ?_⟩
  rintro q ⟨f, hmean, ⟨v₀, hv₀⟩, rfl⟩
  have hm_pos := massForm_pos_of_baryMean_eq_zero_of_ne_zero T hmean hv₀
  have he_nn : 0 ≤ T.dirichletEnergyP1 f := integral_nonneg fun _ ↦ sq_nonneg _
  exact div_nonneg he_nn hm_pos.le

theorem cotanRayleighSet_nonempty : (cotanRayleighSet T).Nonempty := by
  obtain ⟨f, hmean, ⟨v₀, hv₀⟩⟩ := exists_baryMean_zero_ne_zero T
  exact ⟨_, f, baryVar_pos_of_baryMean_eq_zero_of_ne_zero T hmean hv₀, rfl⟩

theorem cotanRayleighSet_bddBelow : BddBelow (cotanRayleighSet T) := by
  refine ⟨0, ?_⟩
  rintro q ⟨f, hvar_pos, rfl⟩
  have he_nn : 0 ≤ T.dirichletEnergyP1 f := integral_nonneg fun _ ↦ sq_nonneg _
  exact div_nonneg he_nn hvar_pos.le

theorem dirichletEnergyP1_sub_const {P : ConvexPolytope d} (T : IntrinsicDeltaComplex P)
    (f : P.Vertex → ℝ) (c₀ : ℝ) :
    T.dirichletEnergyP1 (fun v ↦ f v - c₀) = T.dirichletEnergyP1 f := by
  rw [T.dirichletEnergyP1_eq_sum_cotanWeight, T.dirichletEnergyP1_eq_sum_cotanWeight]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  ring

/-- **MainTheorem A Part (1) (`eq:thmA-p1`, Lossless Conforming $P_1$ Rayleigh–Ritz Bound)**:
$\lambda_1^{P_1}(\mathcal{T}) \ge \lambda_1(\partial P) \ge \pi^2 / D_{\partial P}^2$. -/
theorem p1SpectralGap_ge_continuumSpectralGap :
    continuumSpectralGap P ≤ p1SpectralGap T := by
  refine le_csInf (p1RayleighSet_nonempty T) ?_
  rintro q ⟨f, hmean, ⟨v₀, hv₀⟩, rfl⟩
  have hlip := (lem_lip_extension_slope_deltaComplex T f).1
  have hint0 : ∫ x, T.deltaComplexExt f x ∂(boundaryMeasure P) = 0 :=
    (T.integral_deltaComplexExt_eq_sum_baryWeight f).trans hmean
  have hm_pos : 0 < ∫ x, (T.deltaComplexExt f x) ^ 2 ∂(boundaryMeasure P) :=
    massForm_pos_of_baryMean_eq_zero_of_ne_zero T hmean hv₀
  have hmem : T.dirichletEnergyP1 f / T.massForm f ∈ continuumRayleighSet P :=
    ⟨T.deltaComplexExt f, ⟨_, hlip⟩, hint0, hm_pos, rfl⟩
  exact csInf_le (continuumRayleighSet_bddBelow P) hmem

theorem p1SpectralGap_ge_pi_sq :
    Real.pi ^ 2 / (boundaryDiam P) ^ 2 ≤ p1SpectralGap T :=
  (continuumSpectralGap_ge_pi_sq P T.three_le_dim).trans (p1SpectralGap_ge_continuumSpectralGap T)

theorem p1SpectralGap_pos : 0 < p1SpectralGap T :=
  lt_of_lt_of_le (continuumSpectralGap_pos P T.three_le_dim)
    (p1SpectralGap_ge_continuumSpectralGap T)

theorem p1SpectralGap_mul_massForm_le {f : P.Vertex → ℝ} (hmean : T.baryMean f = 0) :
    p1SpectralGap T * T.massForm f ≤ T.dirichletEnergyP1 f := by
  by_cases hall : ∀ v : P.Vertex, f v = 0
  · have hf0 : f = 0 := funext hall
    have hmf0 : T.massForm f = 0 := by
      rw [T.massForm_eq_sum_cells]
      have h0 : ∀ c : T.Cell,
          simplexVolume (T.simplex c) *
            ((∑ i : Fin d, (f (T.cellVertex c i)) ^ 2) +
              (∑ i : Fin d, f (T.cellVertex c i)) ^ 2) = 0 :=
        fun c ↦ by simp [hall]
      simp [h0]
    rw [hmf0, mul_zero]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  · push Not at hall
    obtain ⟨v₀, hv₀⟩ := hall
    have hm_pos := massForm_pos_of_baryMean_eq_zero_of_ne_zero T hmean hv₀
    have hmem : T.dirichletEnergyP1 f / T.massForm f ∈ p1RayleighSet T :=
      ⟨f, hmean, ⟨v₀, hv₀⟩, rfl⟩
    exact (le_div_iff₀ hm_pos).mp (csInf_le (p1RayleighSet_bddBelow T) hmem)

/-- **Global Mass-Lumping Estimate (`AlexandrovSpectralPolytopes-2026.tex` L605–608)**:
for every `f : P.Vertex → ℝ` with `T.baryMean f = 0`,
$$0 \le \operatorname{Var}_{m_{\mathrm{bar}}^{\mathcal{T}}}(f) - \mathcal{M}^{\mathcal{T}}(f) \le
  \frac{d - 1}{2(d + 1)}\,L_T(\mathcal{T})^2\,\mathcal{E}_{P_1}^{\mathcal{T}}(f).$$ -/
theorem mass_lumping_deficit_bounds {f : P.Vertex → ℝ} (hmean : T.baryMean f = 0) :
    0 ≤ T.baryVar f - T.massForm f ∧
      T.baryVar f - T.massForm f ≤
        (((d : ℝ) - 1) / (2 * ((d : ℝ) + 1))) * (T.maxEdgeLen) ^ 2 * T.dirichletEnergyP1 f := by
  rw [baryVar_eq_sum_sq_of_baryMean_eq_zero T hmean, T.global_mass_lumping_deficit_eq f]
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by have := T.three_le_dim; omega)
  have hd1_pos : 0 < (d : ℝ) + 1 := by positivity
  have hA_pos : 0 < (boundaryArea P).toReal := T.boundaryArea_toReal_pos
  -- Rewrite `∑ i, ∑ j with i < j, (g i - g j)^2 = (1 / 2) * ∑ i, ∑ j, (g i - g j)^2`:
  have hhalf_sq : ∀ g : Fin d → ℝ,
      (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·), (g i - g j) ^ 2) =
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, (g i - g j) ^ 2 := by
    intro g
    have hlt_gt : (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·), (g i - g j) ^ 2) =
        ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (· < i), (g i - g j) ^ 2 := by
      simp_rw [Finset.sum_filter]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases h : i < j <;> simp [h]
      ring
    have htot : (∑ i : Fin d, ∑ j : Fin d, (g i - g j) ^ 2) =
        (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·), (g i - g j) ^ 2) +
          ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (· < i), (g i - g j) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · have hng : ¬ j < i := not_lt.mpr hlt.le
        simp [hlt, hng]
      · simp
      · have hnl : ¬ i < j := not_lt.mpr hgt.le
        simp [hnl, hgt]
    linarith
  have hrw_form : (1 / ((d : ℝ) * ((d : ℝ) + 1) * (boundaryArea P).toReal)) *
        (∑ c : T.Cell, simplexVolume (T.simplex c) *
          ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·),
            (f (T.cellVertex c i) - f (T.cellVertex c j)) ^ 2) =
      (1 / ((d : ℝ) * ((d : ℝ) + 1))) *
        ∑ c : T.Cell,
          (simplexVolume (T.simplex c) / (boundaryArea P).toReal) *
            ((1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
              (f (T.cellVertex c i) - f (T.cellVertex c j)) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hhalf_sq (fun i ↦ f (T.cellVertex c i))]
    field_simp [hd_pos.ne', hd1_pos.ne', hA_pos.ne']
  rw [hrw_form]
  constructor
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ ↦ ?_)
    refine mul_nonneg (div_nonneg (simplexVolume_pos (T.simplex c)).le hA_pos.le) ?_
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · -- Bound `(g i - g j)^2 ≤ L_T^2 ‖affineExtGrad‖^2` for `i ≠ j` (`0` for `i = j`):
    have hcell_le : ∀ c : T.Cell,
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
            (f (T.cellVertex c i) - f (T.cellVertex c j)) ^ 2 ≤
          ((1 / 2 : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) * (T.maxEdgeLen) ^ 2 *
            ‖affineExtGrad (T.simplex c) (f ∘ T.cellVertex c)‖ ^ 2 := by
      intro c
      set σ := T.simplex c
      set g : Fin d → ℝ := f ∘ T.cellVertex c
      have hpair : ∀ i j : Fin d,
          (g i - g j) ^ 2 ≤
            (if i = j then (0 : ℝ) else 1) *
              ((T.maxEdgeLen) ^ 2 * ‖affineExtGrad σ g‖ ^ 2) := by
        intro i j
        by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ↓reduceIte, one_mul]
          have hdiff : g i - g j = ⟪affineExtGrad σ g, σ.vertex i - σ.vertex j⟫ := by
            have h1 := affineExt_sub_eq_inner σ g (σ.vertex i) (σ.vertex j)
            rwa [affineExt_vertex σ g i, affineExt_vertex σ g j] at h1
          have hedge_le : ‖σ.vertex i - σ.vertex j‖ ≤ T.maxEdgeLen :=
            (norm_vertex_sub_le_maxSimplexEdge σ i j).trans (T.maxSimplexEdge_le_maxEdgeLen c)
          calc (g i - g j) ^ 2
              = ⟪affineExtGrad σ g, σ.vertex i - σ.vertex j⟫ ^ 2 := by rw [hdiff]
            _ ≤ (‖affineExtGrad σ g‖ * ‖σ.vertex i - σ.vertex j‖) ^ 2 := by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
            _ = ‖σ.vertex i - σ.vertex j‖ ^ 2 * ‖affineExtGrad σ g‖ ^ 2 := by ring
            _ ≤ (T.maxEdgeLen) ^ 2 * ‖affineExtGrad σ g‖ ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (norm_nonneg _) hedge_le 2) (sq_nonneg _)
      have hcount : ∑ i : Fin d, ∑ j : Fin d, (if i = j then (0 : ℝ) else 1) =
          (d : ℝ) * ((d : ℝ) - 1) := by
        have hinner : ∀ i : Fin d,
            ∑ j : Fin d, (if i = j then (0 : ℝ) else 1) = (d : ℝ) - 1 := by
          intro i
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [↓reduceIte, zero_add]
          have h1 : ∀ j ∈ Finset.univ.erase i, (if i = j then (0 : ℝ) else 1) = 1 := by
            intro j hj
            have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
            simp [hne]
          rw [Finset.sum_congr rfl h1, Finset.sum_const,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one, Nat.cast_sub T.one_le_dim, Nat.cast_one]
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, (g i - g j) ^ 2
          ≤ (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
              (if i = j then (0 : ℝ) else 1) *
                ((T.maxEdgeLen) ^ 2 * ‖affineExtGrad σ g‖ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair i j) (by positivity)
        _ = (1 / 2 : ℝ) * ((∑ i : Fin d, ∑ j : Fin d, (if i = j then (0 : ℝ) else 1)) *
              ((T.maxEdgeLen) ^ 2 * ‖affineExtGrad σ g‖ ^ 2)) := by
            simp_rw [← Finset.sum_mul]
        _ = ((1 / 2 : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) * (T.maxEdgeLen) ^ 2 *
              ‖affineExtGrad σ g‖ ^ 2 := by
            rw [hcount]
            ring
    have hsum_le : ∑ c : T.Cell,
          (simplexVolume (T.simplex c) / (boundaryArea P).toReal) *
            ((1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
              (f (T.cellVertex c i) - f (T.cellVertex c j)) ^ 2) ≤
        ((1 / 2 : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) * (T.maxEdgeLen) ^ 2 *
          T.dirichletEnergyP1 f := by
      rw [T.dirichletEnergyP1_eq_sum_cells f]
      calc ∑ c : T.Cell,
            (simplexVolume (T.simplex c) / (boundaryArea P).toReal) *
              ((1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
                (f (T.cellVertex c i) - f (T.cellVertex c j)) ^ 2)
          ≤ ∑ c : T.Cell,
              (simplexVolume (T.simplex c) / (boundaryArea P).toReal) *
                (((1 / 2 : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) * (T.maxEdgeLen) ^ 2 *
                  ‖affineExtGrad (T.simplex c) (f ∘ T.cellVertex c)‖ ^ 2) :=
            Finset.sum_le_sum fun c _ ↦
              mul_le_mul_of_nonneg_left (hcell_le c)
                (div_nonneg (simplexVolume_pos (T.simplex c)).le hA_pos.le)
        _ = ((1 / 2 : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) * (T.maxEdgeLen) ^ 2 *
              (((boundaryArea P).toReal)⁻¹ *
                ∑ c : T.Cell, simplexVolume (T.simplex c) *
                  ‖affineExtGrad (T.simplex c) (f ∘ T.cellVertex c)‖ ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            field_simp [hA_pos.ne']
    calc (1 / ((d : ℝ) * ((d : ℝ) + 1))) *
          ∑ c : T.Cell,
            (simplexVolume (T.simplex c) / (boundaryArea P).toReal) *
              ((1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
                (f (T.cellVertex c i) - f (T.cellVertex c j)) ^ 2)
        ≤ (1 / ((d : ℝ) * ((d : ℝ) + 1))) *
            (((1 / 2 : ℝ) * (d : ℝ) * ((d : ℝ) - 1)) * (T.maxEdgeLen) ^ 2 *
              T.dirichletEnergyP1 f) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (((d : ℝ) - 1) / (2 * ((d : ℝ) + 1))) * (T.maxEdgeLen) ^ 2 *
            T.dirichletEnergyP1 f := by
          field_simp [hd_pos.ne', hd1_pos.ne']

/-- **Upper Inequality $\lambda_1^{\mathrm{cot}}(\mathcal{T}) \le \lambda_1^{P_1}(\mathcal{T})$**
(`AlexandrovSpectralPolytopes-2026.tex` L609, L673). -/
theorem cotanSpectralGap_le_p1SpectralGap :
    cotanSpectralGap T ≤ p1SpectralGap T := by
  refine le_csInf (p1RayleighSet_nonempty T) ?_
  rintro q ⟨f, hmean, ⟨v₀, hv₀⟩, rfl⟩
  have hvar_pos := baryVar_pos_of_baryMean_eq_zero_of_ne_zero T hmean hv₀
  have hm_pos := massForm_pos_of_baryMean_eq_zero_of_ne_zero T hmean hv₀
  have hm_le_var : T.massForm f ≤ T.baryVar f := by
    linarith [(mass_lumping_deficit_bounds T hmean).1]
  have hmem : T.dirichletEnergyP1 f / T.baryVar f ∈ cotanRayleighSet T :=
    ⟨f, hvar_pos, rfl⟩
  calc cotanSpectralGap T
      ≤ T.dirichletEnergyP1 f / T.baryVar f := csInf_le (cotanRayleighSet_bddBelow T) hmem
    _ ≤ T.dirichletEnergyP1 f / T.massForm f :=
        div_le_div_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _) hm_pos hm_le_var

/-- **Two-Sided Lumped Cotangent Lower Bound in Terms of $\lambda_1^{P_1}(\mathcal{T})$**
(`AlexandrovSpectralPolytopes-2026.tex` L664, L680–685, L752–754):
$$\lambda_1^{\mathrm{cot}}(\mathcal{T}) \ge \max\!\left\{
  \frac{\lambda_1^{P_1}(\mathcal{T})}{d + 1},\;
  \frac{\lambda_1^{P_1}(\mathcal{T})}{1 + \frac{d - 1}{2(d + 1)} L_T(\mathcal{T})^2
    \lambda_1^{P_1}(\mathcal{T})} \right\}.$$ -/
theorem cotanSpectralGap_ge_p1_max :
    max (p1SpectralGap T / ((d : ℝ) + 1))
        (p1SpectralGap T /
          (1 + (((d : ℝ) - 1) / (2 * ((d : ℝ) + 1))) * (T.maxEdgeLen) ^ 2 * p1SpectralGap T)) ≤
      cotanSpectralGap T := by
  have hd_ge : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast T.three_le_dim
  have hd1_pos : 0 < (d : ℝ) + 1 := by linarith
  set c_L : ℝ := (((d : ℝ) - 1) / (2 * ((d : ℝ) + 1))) * (T.maxEdgeLen) ^ 2
  have hc_L_nn : 0 ≤ c_L := by
    dsimp only [c_L]
    exact mul_nonneg (div_nonneg (by linarith) (by positivity)) (sq_nonneg _)
  have hp1_pos : 0 < p1SpectralGap T := p1SpectralGap_pos T
  refine le_csInf (cotanRayleighSet_nonempty T) ?_
  rintro q ⟨g, hg_var_pos, rfl⟩
  let f : P.Vertex → ℝ := fun v ↦ g v - T.baryMean g
  have hf_mean : T.baryMean f = 0 := T.baryMean_sub_baryMean g
  have hf_var : T.baryVar f = T.baryVar g := T.baryVar_sub_const g (T.baryMean g)
  have hf_var_pos : 0 < T.baryVar f := hf_var.symm ▸ hg_var_pos
  have hf_ne : ∃ v₀ : P.Vertex, f v₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [baryVar_eq_sum_sq_of_baryMean_eq_zero T hf_mean] at hf_var_pos
    simp [hall] at hf_var_pos
  obtain ⟨v₀, hv₀⟩ := hf_ne
  have hf_ener : T.dirichletEnergyP1 f = T.dirichletEnergyP1 g :=
    dirichletEnergyP1_sub_const T g (T.baryMean g)
  rw [← hf_var, ← hf_ener]
  have hm_pos := massForm_pos_of_baryMean_eq_zero_of_ne_zero T hf_mean hv₀
  have hp1_le : p1SpectralGap T * T.massForm f ≤ T.dirichletEnergyP1 f :=
    p1SpectralGap_mul_massForm_le T hf_mean
  have he_pos : 0 < T.dirichletEnergyP1 f :=
    lt_of_lt_of_le (mul_pos hp1_pos hm_pos) hp1_le
  refine max_le ?_ ?_
  · -- First branch: `p1SpectralGap T / (d + 1) ≤ E(f) / Var(f)`
    have hvar_le_mass : T.baryVar f ≤ ((d : ℝ) + 1) * T.massForm f := by
      have h := T.sum_sq_baryWeight_div_le_massForm f
      rw [← baryVar_eq_sum_sq_of_baryMean_eq_zero T hf_mean, one_div_mul_eq_div,
        div_le_iff₀ hd1_pos] at h
      linarith
    rw [div_le_div_iff₀ hd1_pos hf_var_pos]
    calc p1SpectralGap T * T.baryVar f
        ≤ p1SpectralGap T * (((d : ℝ) + 1) * T.massForm f) :=
          mul_le_mul_of_nonneg_left hvar_le_mass hp1_pos.le
      _ = (p1SpectralGap T * T.massForm f) * ((d : ℝ) + 1) := by ring
      _ ≤ T.dirichletEnergyP1 f * ((d : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right hp1_le hd1_pos.le
  · -- Second branch: `(1 / λ_1^{P1} + c_L)⁻¹ ≤ E(f) / Var(f)`
    have hdef_le : T.baryVar f - T.massForm f ≤ c_L * T.dirichletEnergyP1 f :=
      (mass_lumping_deficit_bounds T hf_mean).2
    have hmass_le : T.massForm f ≤ (1 / p1SpectralGap T) * T.dirichletEnergyP1 f := by
      rw [one_div_mul_eq_div, le_div_iff₀' hp1_pos]
      exact hp1_le
    have hvar_le : T.baryVar f ≤ (1 / p1SpectralGap T + c_L) * T.dirichletEnergyP1 f := by
      linarith
    have hpos_sum : 0 < 1 / p1SpectralGap T + c_L :=
      add_pos_of_pos_of_nonneg (one_div_pos.mpr hp1_pos) hc_L_nn
    rw [← v3_lumped_cotan_inv_eq hp1_pos hc_L_nn, inv_eq_one_div,
      div_le_div_iff₀ hpos_sum hf_var_pos]
    linarith

/-- **MainTheorem A Part (2) (`eq:thmA-cot`, Lumped Cotangent Eigenvalue Bounds)**:
both the continuum $\lambda_1(\partial P)$ and explicit $\pi^2 / D_{\partial P}^2$ two-branch lower
bounds hold unconditionally for every `T : IntrinsicDeltaComplex P`. -/
theorem cotanSpectralGap_ge_max :
    max (continuumSpectralGap P / ((d : ℝ) + 1))
        (continuumSpectralGap P /
          (1 + (((d : ℝ) - 1) / (2 * ((d : ℝ) + 1))) *
            (T.maxEdgeLen) ^ 2 * continuumSpectralGap P)) ≤
      cotanSpectralGap T ∧
    max (Real.pi ^ 2 / (((d : ℝ) + 1) * (boundaryDiam P) ^ 2))
        (Real.pi ^ 2 /
          ((boundaryDiam P) ^ 2 +
            (((d : ℝ) - 1) / (2 * ((d : ℝ) + 1))) * Real.pi ^ 2 * (T.maxEdgeLen) ^ 2)) ≤
      max (continuumSpectralGap P / ((d : ℝ) + 1))
        (continuumSpectralGap P /
          (1 + (((d : ℝ) - 1) / (2 * ((d : ℝ) + 1))) *
            (T.maxEdgeLen) ^ 2 * continuumSpectralGap P)) := by
  have hd_ge : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast T.three_le_dim
  have hd1_pos : 0 < (d : ℝ) + 1 := by linarith
  set c_L : ℝ := (((d : ℝ) - 1) / (2 * ((d : ℝ) + 1))) * (T.maxEdgeLen) ^ 2
  have hc_L_nn : 0 ≤ c_L := by
    dsimp only [c_L]
    exact mul_nonneg (div_nonneg (by linarith) (by positivity)) (sq_nonneg _)
  have hD_pos : 0 < boundaryDiam P := boundaryDiam_pos P T.two_le_dim
  have hpi_pos : 0 < Real.pi ^ 2 / (boundaryDiam P) ^ 2 :=
    div_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hD_pos)
  have hcont_pos : 0 < continuumSpectralGap P := continuumSpectralGap_pos P T.three_le_dim
  have hle1 := continuumSpectralGap_ge_pi_sq P T.three_le_dim
  have hle2 := p1SpectralGap_ge_continuumSpectralGap T
  constructor
  · refine (max_le_max ?_ ?_).trans (cotanSpectralGap_ge_p1_max T)
    · exact div_le_div_of_nonneg_right hle2 hd1_pos.le
    · exact v3_lumped_cotan_monotone hcont_pos hle2 hc_L_nn
  · refine max_le_max ?_ ?_
    · calc Real.pi ^ 2 / (((d : ℝ) + 1) * (boundaryDiam P) ^ 2)
          = (Real.pi ^ 2 / (boundaryDiam P) ^ 2) / ((d : ℝ) + 1) := by
              rw [div_div, mul_comm ((d : ℝ) + 1)]
        _ ≤ continuumSpectralGap P / ((d : ℝ) + 1) :=
            div_le_div_of_nonneg_right hle1 hd1_pos.le
    · have hrew : (Real.pi ^ 2 / (boundaryDiam P) ^ 2) /
          (1 + c_L * (Real.pi ^ 2 / (boundaryDiam P) ^ 2)) =
        Real.pi ^ 2 /
          ((boundaryDiam P) ^ 2 +
            (((d : ℝ) - 1) / (2 * ((d : ℝ) + 1))) * Real.pi ^ 2 * (T.maxEdgeLen) ^ 2) := by
        dsimp only [c_L]
        have hD_ne : (boundaryDiam P) ^ 2 ≠ 0 := (sq_pos_of_pos hD_pos).ne'
        field_simp [hD_ne]
      rw [← hrew]
      exact v3_lumped_cotan_monotone hpi_pos hle1 hc_L_nn

theorem cotanSpectralGap_ge_pi_sq_div :
    Real.pi ^ 2 / (((d : ℝ) + 1) * (boundaryDiam P) ^ 2) ≤ cotanSpectralGap T :=
  (le_max_left _ _).trans ((cotanSpectralGap_ge_max T).2.trans (cotanSpectralGap_ge_max T).1)

theorem cotanSpectralGap_pos {P : ConvexPolytope d} (T : IntrinsicDeltaComplex P) :
    0 < cotanSpectralGap T := by
  have hd_ge : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast T.three_le_dim
  have hD_pos : 0 < boundaryDiam P := boundaryDiam_pos P T.two_le_dim
  have hpos : 0 < Real.pi ^ 2 / (((d : ℝ) + 1) * (boundaryDiam P) ^ 2) :=
    div_pos (sq_pos_of_pos Real.pi_pos) (mul_pos (by linarith) (sq_pos_of_pos hD_pos))
  exact lt_of_lt_of_le hpos (cotanSpectralGap_ge_pi_sq_div T)

end DiscreteFEMGaps

section WeightedGraphGap

variable {d : ℕ} (P : ConvexPolytope d)

/-- Weighted $1$-skeleton Dirichlet quadratic form
$\sum_{\{u, v\} \in E(P)} c_{uv}\,(f(u) - f(v))^2 = \frac{1}{2} \sum_{u \in V} \sum_{v \sim u}
c_{uv}\,(f(u) - f(v))^2$ (`AlexandrovSpectralPolytopes-2026.tex` L582). -/
def graphDirichletForm (c : P.Vertex → P.Vertex → ℝ) (f : P.Vertex → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ u : P.Vertex, ∑ v ∈ P.oneSkeleton.neighborFinset u,
    c u v * (f u - f v) ^ 2

/-- Discrete expectation $\mathbb{E}_m[f] := \sum_{v \in V(P)} f(v)\,m(v)$ against vertex weights
`m : P.Vertex → ℝ`. -/
def discreteMean (m f : P.Vertex → ℝ) : ℝ :=
  ∑ v : P.Vertex, f v * m v

/-- Discrete variance
$\operatorname{Var}_m(f) := \sum_{v \in V(P)} (f(v) - \mathbb{E}_m[f])^2\,m(v)$
against vertex weights `m : P.Vertex → ℝ`. -/
def discreteVar (m f : P.Vertex → ℝ) : ℝ :=
  ∑ v : P.Vertex, (f v - discreteMean P m f) ^ 2 * m v

/-- Admissible Rayleigh quotients for the weighted $1$-skeleton Laplacian spectral gap
$\lambda_1(G(P), c, m)$ (`AlexandrovSpectralPolytopes-2026.tex` L580–583). -/
def graphRayleighSet (c : P.Vertex → P.Vertex → ℝ) (m : P.Vertex → ℝ) : Set ℝ :=
  {q : ℝ | ∃ f : P.Vertex → ℝ,
    0 < discreteVar P m f ∧
    q = graphDirichletForm P c f / discreteVar P m f}

/-- Weighted $1$-skeleton spectral gap $\lambda_1(G(P), c, m)$
(`AlexandrovSpectralPolytopes-2026.tex` L580–583). -/
def graphSpectralGap (c : P.Vertex → P.Vertex → ℝ) (m : P.Vertex → ℝ) : ℝ :=
  sInf (graphRayleighSet P c m)

@[simp]
theorem discreteMean_baryWeight (T : IntrinsicDeltaComplex P) (f : P.Vertex → ℝ) :
    discreteMean P T.baryWeight f = T.baryMean f := rfl

@[simp]
theorem discreteVar_baryWeight (T : IntrinsicDeltaComplex P) (f : P.Vertex → ℝ) :
    discreteVar P T.baryWeight f = T.baryVar f := rfl

/-- Variational characterization of discrete variance for any probability weight `m`:
$\operatorname{Var}_m(f) \le \sum_{v \in V(P)} (f(v) - a)^2\,m(v)$ for every constant $a \in
\mathbb{R}$. -/
theorem discreteVar_le_sum_sub_sq {m : P.Vertex → ℝ} (hm_sum : ∑ v : P.Vertex, m v = 1)
    (f : P.Vertex → ℝ) (a : ℝ) :
    discreteVar P m f ≤ ∑ v : P.Vertex, (f v - a) ^ 2 * m v := by
  set μ_f := discreteMean P m f
  have hid : ∑ v : P.Vertex, (f v - a) ^ 2 * m v =
      discreteVar P m f + (μ_f - a) ^ 2 := by
    have hexp : ∀ v : P.Vertex,
        (f v - a) ^ 2 * m v =
          (f v - μ_f) ^ 2 * m v + 2 * (μ_f - a) * (f v * m v - μ_f * m v) +
            (μ_f - a) ^ 2 * m v := fun v ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib]
    have hmid : ∑ v : P.Vertex, 2 * (μ_f - a) * (f v * m v - μ_f * m v) = 0 := by
      simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hm_sum, mul_one]
      dsimp only [μ_f, discreteMean]
      ring
    have hlast : ∑ v : P.Vertex, (μ_f - a) ^ 2 * m v = (μ_f - a) ^ 2 := by
      rw [← Finset.mul_sum, hm_sum, mul_one]
    rw [hmid, add_zero, hlast]
    rfl
  linarith [sq_nonneg (μ_f - a)]

theorem discreteVar_eq_sum_sq_of_mean_zero (P : ConvexPolytope d) {m : P.Vertex → ℝ}
    {f : P.Vertex → ℝ} (h0 : discreteMean P m f = 0) :
    discreteVar P m f = ∑ v : P.Vertex, (f v) ^ 2 * m v := by
  unfold discreteVar
  simp [h0]

theorem discreteVar_sub_const (P : ConvexPolytope d) {m : P.Vertex → ℝ}
    (hm_sum : ∑ v : P.Vertex, m v = 1) (f : P.Vertex → ℝ) (a : ℝ) :
    discreteVar P m (fun v ↦ f v - a) = discreteVar P m f := by
  have hmean : discreteMean P m (fun v ↦ f v - a) = discreteMean P m f - a := by
    unfold discreteMean
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hm_sum, mul_one]
  unfold discreteVar
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [hmean]
  ring

theorem graphDirichletForm_sub_const (P : ConvexPolytope d) (c : P.Vertex → P.Vertex → ℝ)
    (f : P.Vertex → ℝ) (a : ℝ) :
    graphDirichletForm P c (fun v ↦ f v - a) = graphDirichletForm P c f := by
  unfold graphDirichletForm
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  ring

theorem graphRayleighSet_nonempty (hd : 1 ≤ d) (c : P.Vertex → P.Vertex → ℝ)
    {m : P.Vertex → ℝ} (hm_pos : ∀ v, 0 < m v) (hm_sum : ∑ v, m v = 1) :
    (graphRayleighSet P c m).Nonempty := by
  have hcard : 2 ≤ Fintype.card P.Vertex := P.card_vertex_ge_two hd
  have : Nontrivial P.Vertex := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne P.Vertex
  let g : P.Vertex → ℝ := fun v ↦ if v = v₀ then 1 else 0
  let f : P.Vertex → ℝ := fun v ↦ g v - discreteMean P m g
  have hmean0 : discreteMean P m f = 0 := by
    unfold discreteMean
    dsimp only [f]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hm_sum, mul_one]
    exact sub_self _
  have hne_f : ∃ v, f v ≠ 0 := by
    by_cases h0 : f v₀ = 0
    · refine ⟨v₁, fun h1 ↦ ?_⟩
      have hdiff : f v₀ - f v₁ = 1 := by
        dsimp only [f, g]
        simp [hne.symm]
      rw [h0, h1, sub_self] at hdiff
      exact zero_ne_one hdiff
    · exact ⟨v₀, h0⟩
  obtain ⟨v_nz, hv_nz⟩ := hne_f
  have hvar_pos : 0 < discreteVar P m f := by
    rw [discreteVar_eq_sum_sq_of_mean_zero P hmean0]
    exact lt_of_lt_of_le (mul_pos (sq_pos_of_ne_zero hv_nz) (hm_pos v_nz))
      (Finset.single_le_sum (fun v _ ↦ mul_nonneg (sq_nonneg _) (hm_pos v).le)
        (Finset.mem_univ v_nz))
  exact ⟨_, f, hvar_pos, rfl⟩

theorem graphRayleighSet_bddBelow (P : ConvexPolytope d) {c : P.Vertex → P.Vertex → ℝ}
    (hc : ∀ u v, P.oneSkeleton.Adj u v → 0 ≤ c u v) (m : P.Vertex → ℝ) :
    BddBelow (graphRayleighSet P c m) := by
  refine ⟨0, ?_⟩
  rintro q ⟨f, hvar_pos, rfl⟩
  have he_nn : 0 ≤ graphDirichletForm P c f := by
    unfold graphDirichletForm
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v hv ↦ ?_)
    exact mul_nonneg (hc u v ((P.oneSkeleton.mem_neighborFinset u v).mp hv)) (sq_nonneg _)
  exact div_nonneg he_nn hvar_pos.le

theorem graphSpectralGap_mul_var_le {c : P.Vertex → P.Vertex → ℝ}
    (hc : ∀ u v, P.oneSkeleton.Adj u v → 0 ≤ c u v) {m : P.Vertex → ℝ}
    (hm_pos : ∀ v, 0 < m v) (f : P.Vertex → ℝ) :
    graphSpectralGap P c m * discreteVar P m f ≤ graphDirichletForm P c f := by
  have hvar_nn : 0 ≤ discreteVar P m f :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (sq_nonneg _) (hm_pos v).le
  rcases eq_or_lt_of_le hvar_nn with h0 | hpos
  · rw [← h0, mul_zero]
    unfold graphDirichletForm
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v hv ↦ ?_)
    exact mul_nonneg (hc u v ((P.oneSkeleton.mem_neighborFinset u v).mp hv)) (sq_nonneg _)
  · have hmem : graphDirichletForm P c f / discreteVar P m f ∈ graphRayleighSet P c m :=
      ⟨f, hpos, rfl⟩
    exact (le_div_iff₀ hpos).mp (csInf_le (graphRayleighSet_bddBelow P hc m) hmem)

end WeightedGraphGap

/-! ### 2. Facet $1$-Skeleton Routing, `routedConductance`, `routingLoad`, & $K_{\mathrm{std}}$ -/

section FacetRoutingAndPart3

variable {d : ℕ} (P : ConvexPolytope d)

/-- Induced $1$-skeleton $G(F)$ on the vertex set `F.vertices` of a facet `F : P.Facet`. -/
def facetGraph (F : P.Facet) : SimpleGraph F.vertices :=
  P.oneSkeleton.induce (F.vertices : Set P.Vertex)

@[simp]
theorem facetGraph_adj_iff (F : P.Facet) (u v : F.vertices) :
    (facetGraph P F).Adj u v ↔ P.oneSkeleton.Adj u.1 v.1 :=
  Iff.rfl

/-- **Connectivity of Every Facet $1$-Skeleton $G(F)$**: proved unconditionally from the simplex
pivot theorem `P.exists_adj_gt_of_lt F.isExposed`. -/
theorem facetGraph_connected (F : P.Facet) : (facetGraph P F).Connected := by
  have : Nonempty F.vertices := F.vertices_nonempty.to_subtype
  have hwalk_max : ∀ (u : F.vertices) (ℓ : Euc d →L[ℝ] ℝ),
      ∃ w : F.vertices, (∀ v : F.vertices, ℓ v.1.1 ≤ ℓ w.1.1) ∧
        (facetGraph P F).Reachable u w := by
    intro u ℓ
    let countAbove (x : F.vertices) : ℕ :=
      (Finset.univ.filter fun v : F.vertices ↦ ℓ x.1.1 < ℓ v.1.1).card
    suffices hrec : ∀ k : ℕ, ∀ x : F.vertices, countAbove x = k →
        ∃ w : F.vertices, (∀ v : F.vertices, ℓ v.1.1 ≤ ℓ w.1.1) ∧
          (facetGraph P F).Reachable x w from
      hrec (countAbove u) u rfl
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hk
      by_cases hmax : ∀ v : F.vertices, ℓ v.1.1 ≤ ℓ x.1.1
      · exact ⟨x, hmax, SimpleGraph.Reachable.refl x⟩
      · push Not at hmax
        obtain ⟨v, hv⟩ := hmax
        obtain ⟨y, hyF, hadj, hxy⟩ :=
          P.exists_adj_gt_of_lt F.isExposed ((F.mem_vertices_iff x.1).mp x.2) ℓ
            ⟨v.1, (F.mem_vertices_iff v.1).mp v.2, hv⟩
        let yF : F.vertices := ⟨y, (F.mem_vertices_iff y).mpr hyF⟩
        have hadj_F : (facetGraph P F).Adj x yF := hadj
        have hssub : (Finset.univ.filter fun z : F.vertices ↦ ℓ yF.1.1 < ℓ z.1.1) ⊂
            (Finset.univ.filter fun z : F.vertices ↦ ℓ x.1.1 < ℓ z.1.1) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ z, hxy.trans (Finset.mem_filter.mp hz).2⟩, fun heq ↦ ?_⟩
          have hy_in : yF ∈ Finset.univ.filter fun z : F.vertices ↦ ℓ x.1.1 < ℓ z.1.1 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ yF, hxy⟩
          rw [← heq] at hy_in
          exact lt_irrefl _ (Finset.mem_filter.mp hy_in).2
        have hlt_card : countAbove yF < k := hk ▸ Finset.card_lt_card hssub
        obtain ⟨w, hw_max, hr_yw⟩ := ih _ hlt_card yF rfl
        exact ⟨w, hw_max, hadj_F.reachable.trans hr_yw⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  obtain ⟨ℓ, hℓ⟩ := P.isExposed_singleton_vertex v.1 ⟨v.1.1, rfl⟩
  have hv_mem : v.1.1 ∈ {x ∈ P.carrier | ∀ z ∈ P.carrier, ℓ z ≤ ℓ x} := hℓ ▸ rfl
  obtain ⟨w, hw_max, hr_uw⟩ := hwalk_max u ℓ
  have hw_eq : w = v := by
    apply Subtype.ext
    apply Subtype.ext
    have hle1 : ℓ v.1.1 ≤ ℓ w.1.1 := hw_max v
    have hle2 : ℓ w.1.1 ≤ ℓ v.1.1 := hv_mem.2 w.1.1 w.1.2.1
    have heq_ℓ : ℓ w.1.1 = ℓ v.1.1 := le_antisymm hle2 hle1
    have hw_in : w.1.1 ∈ ({v.1.1} : Set (Euc d)) := by
      rw [hℓ]
      exact ⟨w.1.2.1, fun z hz ↦ (hv_mem.2 z hz).trans_eq heq_ℓ.symm⟩
    exact mem_singleton_iff.mp hw_in
  exact hw_eq ▸ hr_uw

/-- Maximum combinatorial facet diameter $\Delta_{\mathrm{facet}}(P) := \max_{F \in \mathcal{F}(P)}
\Delta(G(F))$ (`AlexandrovSpectralPolytopes-2026.tex` L622). -/
def maxFacetCombDiam : ℕ :=
  P.facets.sup fun F ↦ (facetGraph P F).diam

theorem facetGraph_diam_le_maxFacetCombDiam (F : P.Facet) :
    (facetGraph P F).diam ≤ maxFacetCombDiam P :=
  Finset.le_sup (f := fun G : P.Facet ↦ (facetGraph P G).diam) (Finset.mem_univ F)

private theorem facetWalk_reverse_heq_of_length_zero {P : ConvexPolytope d} (F : P.Facet) :
    ∀ {u v : F.vertices} (w : (facetGraph P F).Walk u v),
      w.length = 0 → u = v ∧ HEq w.reverse w
  | _, _, .nil, _ => ⟨rfl, HEq.rfl⟩
  | _, _, .cons _ _, h => absurd h (Nat.succ_ne_zero _)

private theorem oneSkeleton_walk_edges_of_length_one {P : ConvexPolytope d} :
    ∀ {u v : P.Vertex} (w : P.oneSkeleton.Walk u v), w.length = 1 → w.edges = [s(u, v)]
  | _, _, .nil, h => absurd h zero_ne_one
  | _, _, .cons _ .nil, _ => rfl
  | _, _, .cons _ (.cons _ _), h => by simp [SimpleGraph.Walk.length_cons] at h

private theorem oneSkeleton_walk_first_edge_of_ne {P : ConvexPolytope d} :
    ∀ {u v : P.Vertex} (w : P.oneSkeleton.Walk u v), u ≠ v →
      ∃ z : P.Vertex, P.oneSkeleton.Adj u z ∧ s(u, z) ∈ w.edges ∧ 1 ≤ w.length
  | _, _, .nil, h => absurd rfl h
  | _, _, .cons hadj w_rest, _ =>
    ⟨_, hadj, List.mem_cons_self, Nat.le_add_left 1 w_rest.length⟩

/-- Canonical orientation-symmetric shortest path in `facetGraph P F` between `x, y : F.vertices`
(selected via `canonicalVertOrder P` so reversing `(x, y)` reverses the walk). -/
def facetShortestWalk (F : P.Facet) (x y : F.vertices) : (facetGraph P F).Walk x y :=
  if canonicalVertOrder P x.1 ≤ canonicalVertOrder P y.1 then
    ((facetGraph_connected P F x y).exists_path_of_dist).choose
  else
    ((facetGraph_connected P F y x).exists_path_of_dist).choose.reverse

theorem facetShortestWalk_isPath (F : P.Facet) (x y : F.vertices) :
    (facetShortestWalk P F x y).IsPath := by
  unfold facetShortestWalk
  split_ifs with h
  · exact ((facetGraph_connected P F x y).exists_path_of_dist).choose_spec.1
  · exact (((facetGraph_connected P F y x).exists_path_of_dist).choose_spec.1).reverse

theorem facetShortestWalk_length (F : P.Facet) (x y : F.vertices) :
    (facetShortestWalk P F x y).length = (facetGraph P F).dist x y := by
  unfold facetShortestWalk
  split_ifs with h
  · exact ((facetGraph_connected P F x y).exists_path_of_dist).choose_spec.2
  · rw [SimpleGraph.Walk.length_reverse,
      ((facetGraph_connected P F y x).exists_path_of_dist).choose_spec.2,
      SimpleGraph.dist_comm]

theorem facetShortestWalk_length_le_diam (F : P.Facet) (x y : F.vertices) :
    (facetShortestWalk P F x y).length ≤ maxFacetCombDiam P := by
  have : Nonempty F.vertices := F.vertices_nonempty.to_subtype
  rw [facetShortestWalk_length]
  have hediam := SimpleGraph.connected_iff_ediam_ne_top.mp (facetGraph_connected P F)
  exact (SimpleGraph.dist_le_diam hediam).trans (facetGraph_diam_le_maxFacetCombDiam P F)

theorem facetShortestWalk_reverse (F : P.Facet) (x y : F.vertices) :
    facetShortestWalk P F y x = (facetShortestWalk P F x y).reverse := by
  by_cases hxy : x = y
  · subst hxy
    have hlen0 : (facetShortestWalk P F x x).length = 0 := by
      rw [facetShortestWalk_length, SimpleGraph.dist_self]
    exact (eq_of_heq
      (facetWalk_reverse_heq_of_length_zero F (facetShortestWalk P F x x) hlen0).2).symm
  · have hne_ord : canonicalVertOrder P x.1 ≠ canonicalVertOrder P y.1 := fun h ↦
      hxy (Subtype.ext ((canonicalVertOrder P).injective h))
    unfold facetShortestWalk
    by_cases hle : canonicalVertOrder P x.1 ≤ canonicalVertOrder P y.1
    · have hnot : ¬ canonicalVertOrder P y.1 ≤ canonicalVertOrder P x.1 := fun hyx ↦
        hne_ord (le_antisymm hle hyx)
      simp [hle, hnot]
    · have hyx : canonicalVertOrder P y.1 ≤ canonicalVertOrder P x.1 := le_of_not_ge hle
      simp [hle, hyx, SimpleGraph.Walk.reverse_reverse]

/-- Induced graph embedding `facetGraph P F ↪g P.oneSkeleton`. -/
abbrev facetGraphEmbedding (F : P.Facet) : facetGraph P F ↪g P.oneSkeleton :=
  SimpleGraph.Embedding.induce (F.vertices : Set P.Vertex)

/-- Lift of `facetShortestWalk P F x y` to `P.oneSkeleton`. -/
def liftedFacetWalk (F : P.Facet) (x y : F.vertices) : P.oneSkeleton.Walk x.1 y.1 :=
  (facetShortestWalk P F x y).map (facetGraphEmbedding P F).toHom

theorem liftedFacetWalk_isPath (F : P.Facet) (x y : F.vertices) :
    (liftedFacetWalk P F x y).IsPath :=
  (facetShortestWalk_isPath P F x y).map (facetGraphEmbedding P F).injective

theorem liftedFacetWalk_edges_nodup (F : P.Facet) (x y : F.vertices) :
    (liftedFacetWalk P F x y).edges.Nodup :=
  (liftedFacetWalk_isPath P F x y).edges_nodup

theorem liftedFacetWalk_length (F : P.Facet) (x y : F.vertices) :
    (liftedFacetWalk P F x y).length = (facetGraph P F).dist x y :=
  ((facetShortestWalk P F x y).length_map (facetGraphEmbedding P F).toHom).trans
    (facetShortestWalk_length P F x y)

theorem liftedFacetWalk_reverse (F : P.Facet) (x y : F.vertices) :
    liftedFacetWalk P F y x = (liftedFacetWalk P F x y).reverse := by
  rw [liftedFacetWalk, facetShortestWalk_reverse]
  exact (SimpleGraph.Walk.reverse_map (facetGraphEmbedding P F).toHom
    (facetShortestWalk P F x y)).symm

theorem mem_liftedFacetWalk_edges_comm (F : P.Facet) (x y : F.vertices) (e : Sym2 P.Vertex) :
    e ∈ (liftedFacetWalk P F x y).edges ↔ e ∈ (liftedFacetWalk P F y x).edges := by
  rw [liftedFacetWalk_reverse, SimpleGraph.Walk.edges_reverse, List.mem_reverse]

theorem liftedFacetWalk_edges_of_adj (F : P.Facet) {x y : F.vertices}
    (hadj : P.oneSkeleton.Adj x.1 y.1) :
    (liftedFacetWalk P F x y).length = 1 ∧
      (liftedFacetWalk P F x y).edges = [s(x.1, y.1)] := by
  have hadj_F : (facetGraph P F).Adj x y := hadj
  have hlen1 : (liftedFacetWalk P F x y).length = 1 := by
    rw [liftedFacetWalk_length, SimpleGraph.dist_eq_one_iff_adj.mpr hadj_F]
  exact ⟨hlen1, oneSkeleton_walk_edges_of_length_one (liftedFacetWalk P F x y) hlen1⟩

/-- Squared difference $(f(a) - f(b))^2$ lifted to unordered vertex pairs `Sym2 P.Vertex`. -/
def sym2DiffSq {V : Type*} (f : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun a b ↦ (f a - f b) ^ 2, fun a b ↦ by ring⟩

@[simp]
theorem sym2DiffSq_mk {V : Type*} (f : V → ℝ) (a b : V) :
    sym2DiffSq f s(a, b) = (f a - f b) ^ 2 := rfl

/-- **Walk Cauchy–Schwarz Inequality**: along any walk `w : G.Walk u v` on a `SimpleGraph V`,
$(f(u) - f(v))^2 \le |w| \sum_{e \in w.\mathrm{edges}} (\Delta f(e))^2$. -/
theorem walk_diff_sq_le_length_mul_sum_edges {V : Type*} {G : SimpleGraph V} (f : V → ℝ) :
    ∀ {u v : V} (w : G.Walk u v),
      (f u - f v) ^ 2 ≤ (w.length : ℝ) * (w.edges.map (sym2DiffSq f)).sum
  | _, _, .nil => by simp
  | u, v, .cons (v := z) _ w' => by
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.edges_cons, List.map_cons,
      List.sum_cons, sym2DiffSq_mk, Nat.cast_add, Nat.cast_one]
    have hih := walk_diff_sq_le_length_mul_sum_edges f w'
    set L : ℝ := (w'.length : ℝ)
    set S : ℝ := (w'.edges.map (sym2DiffSq f)).sum
    have hS_nn : 0 ≤ S := by
      refine List.sum_nonneg ?_
      intro r hr
      obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
      induction e using Sym2.ind with
      | _ a b => exact sq_nonneg _
    by_cases hL0 : w'.length = 0
    · cases w' with
      | nil =>
        dsimp only [L]
        simp only [SimpleGraph.Walk.length_nil, Nat.cast_zero, zero_add, one_mul]
        linarith
      | cons _ _ => exact absurd hL0 (Nat.succ_ne_zero _)
    · have hL1 : 1 ≤ w'.length := Nat.one_le_iff_ne_zero.mpr hL0
      by_cases hL_eq1 : w'.length = 1
      · -- Length-2 path step wired directly through `path_telescoping_sq_two`:
        have hL_cast : L = 1 := by dsimp [L]; exact_mod_cast hL_eq1
        rw [hL_cast] at hih ⊢
        have hstep := path_telescoping_sq_two (f u) (f z) (f v)
        linarith
      · have hL_pos : 0 < L := by dsimp [L]; exact_mod_cast (Nat.pos_of_ne_zero hL0)
        set a := f u - f z
        set b := f z - f v
        have hab : f u - f v = a + b := by dsimp [a, b]; ring
        rw [hab]
        have hquad : L * (a + b) ^ 2 ≤ L * (L + 1) * a ^ 2 + (L + 1) * b ^ 2 := by
          nlinarith [sq_nonneg (L * a - b)]
        have hb_le : (L + 1) * b ^ 2 ≤ (L + 1) * (L * S) :=
          mul_le_mul_of_nonneg_left hih (by linarith)
        have htot : L * (a + b) ^ 2 ≤ L * ((L + 1) * (a ^ 2 + S)) := by nlinarith
        exact le_of_mul_le_mul_left htot hL_pos

/-- Shortest walk in `P.oneSkeleton` inside `(T.cellFacet c)` between cell vertices `i` and `j` of
`T : PullingTriangulation P`. -/
def cellPairShortestWalk (T : PullingTriangulation P) (c : T.Cell) (i j : Fin d) :
    P.oneSkeleton.Walk (T.cellVertex c i) (T.cellVertex c j) :=
  liftedFacetWalk P (T.cellFacet c)
    ⟨T.cellVertex c i, T.cellVertex_mem_facet c i⟩
    ⟨T.cellVertex c j, T.cellVertex_mem_facet c j⟩

/-- Minimum altitude $a_{\min}(\mathcal{T}) := \min_{\sigma \in \mathcal{T}} \min_{w \in V(\sigma)}
a_w(\sigma) > 0$ across all cells and vertices of `T : IntrinsicDeltaComplex P`
(`AlexandrovSpectralPolytopes-2026.tex` L631). -/
def minSimplexAltitude {P : ConvexPolytope d} (T : IntrinsicDeltaComplex P) : ℝ :=
  (Finset.univ : Finset (T.Cell × Fin d)).inf'
    (by
      obtain ⟨c₀⟩ := T.cell_nonempty
      exact ⟨(c₀, ⟨0, T.one_le_dim⟩), Finset.mem_univ _⟩)
    (fun p ↦ simplexAltitude (T.simplex p.1) p.2)

theorem minSimplexAltitude_pos {P : ConvexPolytope d} (T : IntrinsicDeltaComplex P) :
    0 < minSimplexAltitude T := by
  unfold minSimplexAltitude
  rw [Finset.lt_inf'_iff]
  intro p _
  exact simplexAltitude_pos (T.simplex p.1) T.two_le_dim p.2

theorem minSimplexAltitude_le {P : ConvexPolytope d} (T : IntrinsicDeltaComplex P)
    (c : T.Cell) (i : Fin d) :
    minSimplexAltitude T ≤ simplexAltitude (T.simplex c) i := by
  unfold minSimplexAltitude
  exact Finset.inf'_le (fun p : T.Cell × Fin d ↦ simplexAltitude (T.simplex p.1) p.2)
    (Finset.mem_univ (c, i))

/-- **Facet-Routed $1$-Skeleton Conductances $c_{ab}^{\mathcal{T}}$**
(`eq:routed-conductances`, `AlexandrovSpectralPolytopes-2026.tex` L624–628):
defined on adjacent pairs `P.oneSkeleton.Adj a b` by routing each simplex pair $\{x, y\} \subset
V(\sigma)$ along `cellPairShortestWalk P T c i j`, and `0` off $E(P)$. -/
def routedConductance (T : PullingTriangulation P) (a b : P.Vertex) : ℝ :=
  if P.oneSkeleton.Adj a b then
    ∑ c : T.Cell,
      (simplexVolume (T.simplex c) / ((d : ℝ) * (boundaryArea P).toReal)) *
        (∑ w : Fin d, (simplexAltitude (T.simplex c) w)⁻¹ ^ 2) *
        ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
          if s(a, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges
          then ((cellPairShortestWalk P T c p.1 p.2).length : ℝ)
          else 0
  else 0

@[simp]
theorem routedConductance_self (T : PullingTriangulation P) (a : P.Vertex) :
    routedConductance P T a a = 0 := by
  simp [routedConductance]

theorem routedConductance_of_not_adj (T : PullingTriangulation P) {a b : P.Vertex}
    (h : ¬ P.oneSkeleton.Adj a b) :
    routedConductance P T a b = 0 := by
  simp [routedConductance, h]

theorem routedConductance_symm (T : PullingTriangulation P) (a b : P.Vertex) :
    routedConductance P T a b = routedConductance P T b a := by
  by_cases hadj : P.oneSkeleton.Adj a b
  · have hba : P.oneSkeleton.Adj b a := hadj.symm
    have hsym2 : (s(a, b) : Sym2 P.Vertex) = s(b, a) := Sym2.eq_swap
    simp only [routedConductance, hadj, hba, ↓reduceIte, hsym2]
  · have hba : ¬ P.oneSkeleton.Adj b a := fun h ↦ hadj h.symm
    simp [routedConductance, hadj, hba]

theorem routedConductance_nonneg (T : PullingTriangulation P) (a b : P.Vertex) :
    0 ≤ routedConductance P T a b := by
  unfold routedConductance
  split_ifs with hadj
  · have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr T.one_le_dim
    have hA_pos : 0 < (boundaryArea P).toReal := T.boundaryArea_toReal_pos
    refine Finset.sum_nonneg fun c _ ↦ ?_
    refine mul_nonneg (mul_nonneg ?_ ?_) ?_
    · exact div_nonneg (simplexVolume_pos (T.simplex c)).le (mul_pos hd_pos hA_pos).le
    · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · refine Finset.sum_nonneg fun p _ ↦ ?_
      split_ifs <;> positivity
  · exact le_rfl

/-- **Strict Positivity of `routedConductance` on Every $1$-Skeleton Edge**
(`AlexandrovSpectralPolytopes-2026.tex` L627, L692): proved unconditionally via `T.edge_covered`. -/
theorem routedConductance_pos (T : PullingTriangulation P) {a b : P.Vertex}
    (hadj : P.oneSkeleton.Adj a b) :
    0 < routedConductance P T a b := by
  obtain ⟨c₀, i₀, j₀, hij_ne, hi₀, hj₀⟩ := T.edge_covered hadj
  -- Order `(i₀, j₀)` into `p₀ = (min i₀ j₀, max i₀ j₀)` with `p₀.1 < p₀.2`:
  let p₀ : Fin d × Fin d := if i₀ < j₀ then (i₀, j₀) else (j₀, i₀)
  have hp₀_lt : p₀.1 < p₀.2 := by
    dsimp only [p₀]
    split_ifs with hlt
    · exact hlt
    · exact lt_of_le_of_ne (le_of_not_gt hlt) hij_ne.symm
  have hp₀_mem : p₀ ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, hp₀_lt⟩
  have hadj_p₀ : P.oneSkeleton.Adj (T.cellVertex c₀ p₀.1) (T.cellVertex c₀ p₀.2) := by
    dsimp only [p₀]
    split_ifs with hlt
    · rwa [hi₀, hj₀]
    · rw [hj₀, hi₀]; exact hadj.symm
  have hsym_eq : (s(T.cellVertex c₀ p₀.1, T.cellVertex c₀ p₀.2) : Sym2 P.Vertex) = s(a, b) := by
    dsimp only [p₀]
    split_ifs with hlt
    · rw [hi₀, hj₀]
    · rw [hj₀, hi₀, Sym2.eq_swap]
  obtain ⟨hlen1, hedges1⟩ :=
    liftedFacetWalk_edges_of_adj P (T.cellFacet c₀)
      (x := ⟨T.cellVertex c₀ p₀.1, T.cellVertex_mem_facet c₀ p₀.1⟩)
      (y := ⟨T.cellVertex c₀ p₀.2, T.cellVertex_mem_facet c₀ p₀.2⟩) hadj_p₀
  have hwalk_len : (cellPairShortestWalk P T c₀ p₀.1 p₀.2).length = 1 := hlen1
  have hwalk_mem : s(a, b) ∈ (cellPairShortestWalk P T c₀ p₀.1 p₀.2).edges := by
    change s(a, b) ∈ (liftedFacetWalk P (T.cellFacet c₀) _ _).edges
    rw [hedges1, ← hsym_eq, List.mem_singleton]
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr T.one_le_dim
  have hA_pos : 0 < (boundaryArea P).toReal := T.boundaryArea_toReal_pos
  have halt_pos : 0 < ∑ w : Fin d, (simplexAltitude (T.simplex c₀) w)⁻¹ ^ 2 := by
    let w₀ : Fin d := ⟨0, T.one_le_dim⟩
    have hw₀ : 0 < (simplexAltitude (T.simplex c₀) w₀)⁻¹ ^ 2 :=
      sq_pos_of_pos (inv_pos.mpr (simplexAltitude_pos (T.simplex c₀) T.two_le_dim w₀))
    exact lt_of_lt_of_le hw₀
      (Finset.single_le_sum (f := fun w : Fin d ↦ (simplexAltitude (T.simplex c₀) w)⁻¹ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ w₀))
  have hpath_pos : 0 < ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
      if s(a, b) ∈ (cellPairShortestWalk P T c₀ p.1 p.2).edges
      then ((cellPairShortestWalk P T c₀ p.1 p.2).length : ℝ)
      else 0 := by
    have h1 : (0 : ℝ) < if s(a, b) ∈ (cellPairShortestWalk P T c₀ p₀.1 p₀.2).edges
        then ((cellPairShortestWalk P T c₀ p₀.1 p₀.2).length : ℝ) else 0 := by
      simp [hwalk_mem, hwalk_len]
    refine lt_of_lt_of_le h1 (Finset.single_le_sum
      (f := fun p : Fin d × Fin d ↦
        if s(a, b) ∈ (cellPairShortestWalk P T c₀ p.1 p.2).edges
        then ((cellPairShortestWalk P T c₀ p.1 p.2).length : ℝ) else 0)
      (fun p _ ↦ ?_) hp₀_mem)
    split_ifs <;> positivity
  have hc₀_pos : 0 <
      (simplexVolume (T.simplex c₀) / ((d : ℝ) * (boundaryArea P).toReal)) *
        (∑ w : Fin d, (simplexAltitude (T.simplex c₀) w)⁻¹ ^ 2) *
        ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
          if s(a, b) ∈ (cellPairShortestWalk P T c₀ p.1 p.2).edges
          then ((cellPairShortestWalk P T c₀ p.1 p.2).length : ℝ)
          else 0 :=
    mul_pos
      (mul_pos (div_pos (simplexVolume_pos (T.simplex c₀)) (mul_pos hd_pos hA_pos)) halt_pos)
      hpath_pos
  simp only [routedConductance, hadj, ↓reduceIte]
  refine lt_of_lt_of_le hc₀_pos (Finset.single_le_sum
    (f := fun c : T.Cell ↦
      (simplexVolume (T.simplex c) / ((d : ℝ) * (boundaryArea P).toReal)) *
        (∑ w : Fin d, (simplexAltitude (T.simplex c) w)⁻¹ ^ 2) *
        ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
          if s(a, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges
          then ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) else 0)
    (fun c _ ↦ ?_) (Finset.mem_univ c₀))
  refine mul_nonneg (mul_nonneg ?_ ?_) ?_
  · exact div_nonneg (simplexVolume_pos (T.simplex c)).le (mul_pos hd_pos hA_pos).le
  · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · refine Finset.sum_nonneg fun p _ ↦ ?_
    split_ifs <;> positivity

/-- Every edge `e` in a walk `w` on `P.oneSkeleton` appears exactly twice among ordered adjacent
pairs `(a, b)` (`a ∈ V, b ∈ neighborFinset a`) with `s(a, b) = e`. -/
theorem sum_directed_edges_sym2_indicator (e : Sym2 P.Vertex) (he : e ∈ P.oneSkeleton.edgeSet)
    (g : Sym2 P.Vertex → ℝ) :
    (1 / 2 : ℝ) * ∑ a : P.Vertex, ∑ b ∈ P.oneSkeleton.neighborFinset a,
        (if s(a, b) = e then g s(a, b) else 0) = g e := by
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : P.oneSkeleton.Adj u v := he
    have huv : u ≠ v := hadj.ne
    have hvu : v ≠ u := huv.symm
    -- Convert `∑ a, ∑ b ∈ neighborFinset a` into a product sum over `P.Vertex × P.Vertex`:
    have hprod : (∑ a : P.Vertex, ∑ b ∈ P.oneSkeleton.neighborFinset a,
          if s(a, b) = s(u, v) then g s(a, b) else 0) =
        ∑ q : P.Vertex × P.Vertex,
          if P.oneSkeleton.Adj q.1 q.2 ∧ s(q.1, q.2) = s(u, v) then g s(u, v) else 0 := by
      have hinner : ∀ a : P.Vertex,
          (∑ b ∈ P.oneSkeleton.neighborFinset a,
            if s(a, b) = s(u, v) then g s(a, b) else 0) =
          ∑ b : P.Vertex,
            if P.oneSkeleton.Adj a b ∧ s(a, b) = s(u, v) then g s(u, v) else 0 := by
        intro a
        rw [← Finset.sum_subset (Finset.subset_univ (P.oneSkeleton.neighborFinset a))]
        · refine Finset.sum_congr rfl fun b hb ↦ ?_
          have hadj_ab : P.oneSkeleton.Adj a b :=
            (P.oneSkeleton.mem_neighborFinset a b).mp hb
          by_cases h2 : s(a, b) = s(u, v) <;> simp [hadj_ab, h2]
        · intro b _ hbn
          have hnot_ab : ¬ P.oneSkeleton.Adj a b := fun h ↦
            hbn ((P.oneSkeleton.mem_neighborFinset a b).mpr h)
          simp [hnot_ab]
      simp_rw [hinner]
      rw [← Finset.sum_product', Finset.univ_product_univ]
    rw [hprod]
    let pair_set : Finset (P.Vertex × P.Vertex) := {(u, v), (v, u)}
    have hne_pair : (u, v) ≠ (v, u) := fun h ↦ huv (Prod.mk.inj h).1
    have hnot_mem : (u, v) ∉ ({(v, u)} : Finset (P.Vertex × P.Vertex)) := by simp [hne_pair]
    have hsub : (∑ q : P.Vertex × P.Vertex,
          if P.oneSkeleton.Adj q.1 q.2 ∧ s(q.1, q.2) = s(u, v) then g s(u, v) else 0) =
        ∑ q ∈ pair_set,
          if P.oneSkeleton.Adj q.1 q.2 ∧ s(q.1, q.2) = s(u, v) then g s(u, v) else 0 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hq_not ↦ ?_).symm
      have hnot_eq : s(q.1, q.2) ≠ s(u, v) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hq_not (by simp [pair_set])
        · exact hq_not (by simp [pair_set])
      simp [hnot_eq]
    rw [hsub]
    dsimp only [pair_set]
    rw [Finset.sum_insert hnot_mem, Finset.sum_singleton]
    have hswap : (s(v, u) : Sym2 P.Vertex) = s(u, v) := Sym2.eq_swap
    simp only [hadj, hadj.symm, hswap, and_self, ↓reduceIte]
    ring

/-- **Energy Comparison $\mathcal{E}_{P_1}^{\mathcal{T}}(f) \le
\mathrm{graphDirichletForm}\,P\,(\mathrm{routedConductance}\,P\,T)\,f$**
(`AlexandrovSpectralPolytopes-2026.tex` L690–691): combines `lem_simplex_fem_mass_grad`
(`eq:simplex-altitude-bound`) with walk Cauchy–Schwarz along `cellPairShortestWalk`. -/
theorem dirichletEnergyP1_le_routed_graphDirichletForm (T : PullingTriangulation P)
    (f : P.Vertex → ℝ) :
    T.dirichletEnergyP1 f ≤ graphDirichletForm P (routedConductance P T) f := by
  rw [T.dirichletEnergyP1_eq_sum_cells f]
  have hA_pos : 0 < (boundaryArea P).toReal := T.boundaryArea_toReal_pos
  -- Step 1: Expand `graphDirichletForm P (routedConductance P T) f` cell-by-cell and pair-by-pair:
  have hrhs_eq : graphDirichletForm P (routedConductance P T) f =
      ∑ c : T.Cell,
        (simplexVolume (T.simplex c) / ((d : ℝ) * (boundaryArea P).toReal)) *
          (∑ w : Fin d, (simplexAltitude (T.simplex c) w)⁻¹ ^ 2) *
          ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
            ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) *
              ((cellPairShortestWalk P T c p.1 p.2).edges.map (sym2DiffSq f)).sum := by
    unfold graphDirichletForm
    have hexp_edge : ∀ a : P.Vertex, ∀ b ∈ P.oneSkeleton.neighborFinset a,
        routedConductance P T a b * (f a - f b) ^ 2 =
          ∑ c : T.Cell,
            (simplexVolume (T.simplex c) / ((d : ℝ) * (boundaryArea P).toReal)) *
              (∑ w : Fin d, (simplexAltitude (T.simplex c) w)⁻¹ ^ 2) *
              ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
                if s(a, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges
                then ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) * (f a - f b) ^ 2
                else 0 := by
      intro a b hb
      have hadj : P.oneSkeleton.Adj a b := (P.oneSkeleton.mem_neighborFinset a b).mp hb
      simp only [routedConductance, hadj, ↓reduceIte, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> ring
    have hsum1 : (∑ a : P.Vertex, ∑ b ∈ P.oneSkeleton.neighborFinset a,
          routedConductance P T a b * (f a - f b) ^ 2) =
        ∑ c : T.Cell, ∑ a : P.Vertex, ∑ b ∈ P.oneSkeleton.neighborFinset a,
          (simplexVolume (T.simplex c) / ((d : ℝ) * (boundaryArea P).toReal)) *
            (∑ w : Fin d, (simplexAltitude (T.simplex c) w)⁻¹ ^ 2) *
            ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
              if s(a, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges
              then ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) * (f a - f b) ^ 2
              else 0 := by
      have hcongr : ∀ a : P.Vertex,
          (∑ b ∈ P.oneSkeleton.neighborFinset a, routedConductance P T a b * (f a - f b) ^ 2) =
            ∑ c : T.Cell, ∑ b ∈ P.oneSkeleton.neighborFinset a,
              (simplexVolume (T.simplex c) / ((d : ℝ) * (boundaryArea P).toReal)) *
                (∑ w : Fin d, (simplexAltitude (T.simplex c) w)⁻¹ ^ 2) *
                ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
                  if s(a, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges
                  then ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) * (f a - f b) ^ 2
                  else 0 := fun a ↦ by
        rw [Finset.sum_congr rfl (hexp_edge a), Finset.sum_comm]
      simp_rw [hcongr]
      exact Finset.sum_comm
    rw [hsum1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    set coef : ℝ := (simplexVolume (T.simplex c) / ((d : ℝ) * (boundaryArea P).toReal)) *
      (∑ w : Fin d, (simplexAltitude (T.simplex c) w)⁻¹ ^ 2)
    have hfactor : (1 / 2 : ℝ) *
        (∑ a : P.Vertex, ∑ b ∈ P.oneSkeleton.neighborFinset a,
          coef * ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
            if s(a, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges
            then ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) * (f a - f b) ^ 2
            else 0) =
        coef * ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
          (1 / 2 : ℝ) * ∑ a : P.Vertex, ∑ b ∈ P.oneSkeleton.neighborFinset a,
            if s(a, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges
            then ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) * (f a - f b) ^ 2
            else 0 := by
      simp_rw [← Finset.mul_sum]
      conv_lhs =>
        arg 2; arg 2
        rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm]
      rw [Finset.sum_comm]
      ring
    rw [hfactor]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    set γ := cellPairShortestWalk P T c p.1 p.2
    have hnodup : γ.edges.Nodup :=
      liftedFacetWalk_edges_nodup P (T.cellFacet c) _ _
    -- Rewrite `s(a, b) ∈ γ.edges` as `∑ e ∈ γ.edges.toFinset, if s(a, b) = e ...`:
    have hmem_ind : ∀ a b : P.Vertex,
        (if s(a, b) ∈ γ.edges then (γ.length : ℝ) * (f a - f b) ^ 2 else 0) =
          ∑ e ∈ γ.edges.toFinset,
            if s(a, b) = e then (γ.length : ℝ) * sym2DiffSq f s(a, b) else 0 := by
      intro a b
      by_cases hm : s(a, b) ∈ γ.edges
      · have hm_fin : s(a, b) ∈ γ.edges.toFinset := List.mem_toFinset.mpr hm
        simp only [hm, ↓reduceIte]
        rw [← Finset.add_sum_erase _ _ hm_fin]
        simp only [↓reduceIte]
        have h0 : ∑ e ∈ γ.edges.toFinset.erase s(a, b),
            (if s(a, b) = e then (γ.length : ℝ) * sym2DiffSq f s(a, b) else 0) = 0 := by
          refine Finset.sum_eq_zero fun e he ↦ ?_
          have hne_e : s(a, b) ≠ e := (Finset.mem_erase.mp he).1.symm
          simp [hne_e]
        rw [h0, add_zero, sym2DiffSq_mk]
      · have h0 : ∑ e ∈ γ.edges.toFinset,
            (if s(a, b) = e then (γ.length : ℝ) * sym2DiffSq f s(a, b) else 0) = 0 := by
          refine Finset.sum_eq_zero fun e he ↦ ?_
          have hne_e : s(a, b) ≠ e := fun h ↦ hm (h ▸ List.mem_toFinset.mp he)
          simp [hne_e]
        simp only [hm, ↓reduceIte, h0]
    simp_rw [hmem_ind]
    conv_lhs =>
      arg 2
      rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hedge_eval : ∀ e ∈ γ.edges.toFinset,
        (1 / 2 : ℝ) * ∑ a : P.Vertex, ∑ b ∈ P.oneSkeleton.neighborFinset a,
            (if s(a, b) = e then (γ.length : ℝ) * sym2DiffSq f s(a, b) else 0) =
          (γ.length : ℝ) * sym2DiffSq f e := by
      intro e he
      have he_set : e ∈ P.oneSkeleton.edgeSet :=
        γ.edges_subset_edgeSet (List.mem_toFinset.mp he)
      exact sum_directed_edges_sym2_indicator P e he_set (fun z ↦ (γ.length : ℝ) * sym2DiffSq f z)
    rw [Finset.sum_congr rfl hedge_eval, ← Finset.mul_sum, List.sum_toFinset _ hnodup]
  rw [hrhs_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  -- Step 2: Apply `lem_simplex_fem_mass_grad` (`altitude_stiffness_bound`) + `walk_diff_sq_le`!
  have halt_stiff :=
    (lem_simplex_fem_mass_grad T.two_le_dim (T.simplex c) (f ∘ T.cellVertex c)).2.2.2.2.2.2.2.2.1
  have hpairs_eq : (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·),
        (f (T.cellVertex c i) - f (T.cellVertex c j)) ^ 2) =
      ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
        (f (T.cellVertex c p.1) - f (T.cellVertex c p.2)) ^ 2 := by
    simp_rw [Finset.sum_filter]
    rw [← Finset.sum_product', Finset.univ_product_univ]
  have hpairs_le : (∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
        (f (T.cellVertex c p.1) - f (T.cellVertex c p.2)) ^ 2) ≤
      ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
        ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) *
          ((cellPairShortestWalk P T c p.1 p.2).edges.map (sym2DiffSq f)).sum :=
    Finset.sum_le_sum fun p _ ↦ walk_diff_sq_le_length_mul_sum_edges f
      (cellPairShortestWalk P T c p.1 p.2)
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr T.one_le_dim
  calc ((boundaryArea P).toReal)⁻¹ *
        (simplexVolume (T.simplex c) *
          ‖affineExtGrad (T.simplex c) (f ∘ T.cellVertex c)‖ ^ 2)
      ≤ ((boundaryArea P).toReal)⁻¹ *
          (simplexVolume (T.simplex c) *
            ((∑ w : Fin d, (simplexAltitude (T.simplex c) w)⁻¹ ^ 2) *
              ((1 / (d : ℝ)) *
                ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
                  (f (T.cellVertex c p.1) - f (T.cellVertex c p.2)) ^ 2))) := by
        rw [← hpairs_eq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left halt_stiff (simplexVolume_pos (T.simplex c)).le)
          (inv_nonneg.mpr hA_pos.le)
    _ ≤ ((boundaryArea P).toReal)⁻¹ *
          (simplexVolume (T.simplex c) *
            ((∑ w : Fin d, (simplexAltitude (T.simplex c) w)⁻¹ ^ 2) *
              ((1 / (d : ℝ)) *
                ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
                  ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) *
                    ((cellPairShortestWalk P T c p.1 p.2).edges.map (sym2DiffSq f)).sum))) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpairs_le (by positivity))
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
            (simplexVolume_pos (T.simplex c)).le)
          (inv_nonneg.mpr hA_pos.le)
    _ = (simplexVolume (T.simplex c) / ((d : ℝ) * (boundaryArea P).toReal)) *
          (∑ w : Fin d, (simplexAltitude (T.simplex c) w)⁻¹ ^ 2) *
          ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
            ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) *
              ((cellPairShortestWalk P T c p.1 p.2).edges.map (sym2DiffSq f)).sum := by
        field_simp [hA_pos.ne', hd_pos.ne']

/-- **Spectral Gap Dominance $\lambda_1(G, c^{\mathcal{T}}, m_{\mathrm{bar}}^{\mathcal{T}}) \ge
\lambda_1^{\mathrm{cot}}(\mathcal{T})$** (`AlexandrovSpectralPolytopes-2026.tex` L630, L691). -/
theorem graphSpectralGap_routed_ge_cotanSpectralGap (T : PullingTriangulation P) :
    cotanSpectralGap T.toIntrinsicDeltaComplex ≤
      graphSpectralGap P (routedConductance P T) T.baryWeight := by
  have hne : (graphRayleighSet P (routedConductance P T) T.baryWeight).Nonempty :=
    graphRayleighSet_nonempty P T.one_le_dim (routedConductance P T)
      T.baryWeight_pos T.sum_baryWeight_eq_one
  refine le_csInf hne ?_
  rintro q ⟨f, hvar_pos, rfl⟩
  have hvar_bary : 0 < T.baryVar f := hvar_pos
  have hmem : T.dirichletEnergyP1 f / T.baryVar f ∈ cotanRayleighSet T.toIntrinsicDeltaComplex :=
    ⟨f, hvar_bary, rfl⟩
  calc cotanSpectralGap T.toIntrinsicDeltaComplex
      ≤ T.dirichletEnergyP1 f / T.baryVar f :=
        csInf_le (cotanRayleighSet_bddBelow T.toIntrinsicDeltaComplex) hmem
    _ ≤ graphDirichletForm P (routedConductance P T) f / discreteVar P T.baryWeight f :=
        div_le_div_of_nonneg_right (dirichletEnergyP1_le_routed_graphDirichletForm P T f)
          hvar_pos.le

theorem graphSpectralGap_routed_ge_pi_sq (T : PullingTriangulation P) :
    Real.pi ^ 2 / (((d : ℝ) + 1) * (boundaryDiam P) ^ 2) ≤
      graphSpectralGap P (routedConductance P T) T.baryWeight :=
  (cotanSpectralGap_ge_pi_sq_div T.toIntrinsicDeltaComplex).trans
    (graphSpectralGap_routed_ge_cotanSpectralGap P T)

/-- Vertex-wise numerator of `routingLoad` (`AlexandrovSpectralPolytopes-2026.tex` L633–634). -/
def routingLoadNum (T : PullingTriangulation P) (a : P.Vertex) : ℝ :=
  ∑ b ∈ P.oneSkeleton.neighborFinset a,
    ∑ c : T.Cell,
      simplexVolume (T.simplex c) *
        ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
          if s(a, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges
          then ((cellPairShortestWalk P T c p.1 p.2).length : ℝ)
          else 0

/-- Vertex-wise denominator of `routingLoad` (`AlexandrovSpectralPolytopes-2026.tex` L634):
$(d - 1) \sum_{\sigma \in \mathcal{T} : a \in V(\sigma)} \mathcal{H}^{d-1}(\sigma) =
(d - 1) d \mathcal{H}^{d-1}(\partial P) m_{\mathrm{bar}}^{\mathcal{T}}(\{a\}) > 0$. -/
def routingLoadDen (T : PullingTriangulation P) (a : P.Vertex) : ℝ :=
  ((d : ℝ) - 1) *
    ∑ c ∈ Finset.univ.filter (fun c : T.Cell ↦ ∃ i : Fin d, T.cellVertex c i = a),
      simplexVolume (T.simplex c)

/--Because `T.cellVertex c` is injective on every cell of a `PullingTriangulation`,
`routingLoadDen P T a` equals `((d : ℝ) - 1) * (d : ℝ) * (boundaryArea P).toReal * T.baryWeight a`.
-/
theorem routingLoadDen_eq_baryWeight (T : PullingTriangulation P) (a : P.Vertex) :
    routingLoadDen P T a =
      ((d : ℝ) - 1) * (d : ℝ) * (boundaryArea P).toReal * T.baryWeight a := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr T.one_le_dim
  have hA_pos : 0 < (boundaryArea P).toReal := T.boundaryArea_toReal_pos
  rw [T.baryWeight_eq_sum_cells a]
  unfold routingLoadDen
  -- On each cell `c`, `{i : Fin d | T.cellVertex c i = a}` has card `1` if `∃ i, ...` else `0`!
  have hcell_eq : (∑ c ∈ Finset.univ.filter (fun c : T.Cell ↦ ∃ i : Fin d, T.cellVertex c i = a),
        simplexVolume (T.simplex c)) =
      ∑ c : T.Cell,
        ∑ _i ∈ Finset.univ.filter (fun i : Fin d ↦ T.cellVertex c i = a),
          simplexVolume (T.simplex c) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases hex : ∃ i : Fin d, T.cellVertex c i = a
    · obtain ⟨i₀, hi₀⟩ := hex
      have hex' : ∃ i : Fin d, T.cellVertex c i = a := ⟨i₀, hi₀⟩
      have hsing : Finset.univ.filter (fun i : Fin d ↦ T.cellVertex c i = a) = {i₀} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ T.cellVertex_injective c (h.trans hi₀.symm), fun h ↦ h ▸ hi₀⟩
      simp only [hex', ↓reduceIte, hsing, Finset.sum_singleton]
    · have hemp : Finset.univ.filter (fun i : Fin d ↦ T.cellVertex c i = a) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        exact fun h ↦ hex ⟨i, h⟩
      simp only [hex, ↓reduceIte, hemp, Finset.sum_empty]
  rw [hcell_eq]
  field_simp [hd_pos.ne', hA_pos.ne']

theorem routingLoadDen_pos (P : ConvexPolytope d) (T : PullingTriangulation P) (a : P.Vertex) :
    0 < routingLoadDen P T a := by
  rw [routingLoadDen_eq_baryWeight]
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast T.three_le_dim
  have hd_pos : 0 < (d : ℝ) := by linarith
  have hd1_pos : 0 < (d : ℝ) - 1 := by linarith
  exact mul_pos (mul_pos (mul_pos hd1_pos hd_pos) T.boundaryArea_toReal_pos) (T.baryWeight_pos a)

/-- **Routing Load $\nu_{\mathrm{route}}(\mathcal{T})$**
(`AlexandrovSpectralPolytopes-2026.tex` L633–635). -/
def routingLoad (T : PullingTriangulation P) : ℝ :=
  (Finset.univ : Finset P.Vertex).sup' Finset.univ_nonempty
    (fun a ↦ routingLoadNum P T a / routingLoadDen P T a)

/-- **Universal Lower Bound $\nu_{\mathrm{route}}(\mathcal{T}) \ge 1$**
(`AlexandrovSpectralPolytopes-2026.tex` L634): on every cell `c` containing `a`, each of the
$d - 1$ distinct vertices $y \in V(c) \setminus \{a\}$ initiates a path $\gamma_{ay}$ of length
$\ge 1$ whose first step leaves `a` along an incident $1$-skeleton edge $\{a, b_1\}$. -/
theorem one_le_routingLoad (T : PullingTriangulation P) :
    1 ≤ routingLoad P T := by
  obtain ⟨a₀⟩ := (inferInstance : Nonempty P.Vertex)
  refine le_trans ?_
    (Finset.le_sup' (f := fun a : P.Vertex ↦ routingLoadNum P T a / routingLoadDen P T a)
      (Finset.mem_univ a₀))
  rw [one_le_div (routingLoadDen_pos P T a₀)]
  unfold routingLoadDen routingLoadNum
  -- Interchange `∑ b` and `∑ c` in `routingLoadNum`:
  rw [Finset.sum_comm, Finset.mul_sum]
  have hsub_sum :
      (∑ c ∈ Finset.univ.filter (fun c : T.Cell ↦ ∃ i : Fin d, T.cellVertex c i = a₀),
        ((d : ℝ) - 1) * simplexVolume (T.simplex c)) ≤
      ∑ c ∈ Finset.univ.filter (fun c : T.Cell ↦ ∃ i : Fin d, T.cellVertex c i = a₀),
        ∑ b ∈ P.oneSkeleton.neighborFinset a₀,
          simplexVolume (T.simplex c) *
            ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
              if s(a₀, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges
              then ((cellPairShortestWalk P T c p.1 p.2).length : ℝ)
              else 0 := by
    refine Finset.sum_le_sum fun c hc ↦ ?_
    obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.mp hc).2
    rw [← Finset.mul_sum, mul_comm ((d : ℝ) - 1)]
    refine mul_le_mul_of_nonneg_left ?_ (simplexVolume_pos (T.simplex c)).le
    -- Map each `j ∈ Finset.univ.erase i₀` to the ordered pair `p_of j = (min i₀ j, max i₀ j)`:
    let p_of : Fin d → Fin d × Fin d := fun j ↦ if i₀ < j then (i₀, j) else (j, i₀)
    have hp_inj : Set.InjOn p_of (Finset.univ.erase i₀ : Set (Fin d)) := by
      intro j₁ _ j₂ _ heq
      dsimp only [p_of] at heq
      split_ifs at heq with h1 h2 h2
      · exact (Prod.mk.inj heq).2
      · have hi1 := (Prod.mk.inj heq).1
        have hi2 := (Prod.mk.inj heq).2
        subst hi1; subst hi2
        exact absurd h1 (lt_irrefl _)
      · have hi1 := (Prod.mk.inj heq).1
        have hi2 := (Prod.mk.inj heq).2
        subst hi1; subst hi2
        exact absurd h2 (lt_irrefl _)
      · exact (Prod.mk.inj heq).1
    have hp_mem : ∀ j ∈ Finset.univ.erase i₀,
        p_of j ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2) := by
      intro j hj
      have hne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [p_of]
      split_ifs with hlt
      · exact hlt
      · exact lt_of_le_of_ne (le_of_not_gt hlt) hne
    -- For each `j ∈ erase i₀`, `liftedFacetWalk` from `a₀ = cellVertex c i₀` to `cellVertex c j`
    -- has length `≥ 1`, so its first step `(a₀, b₁)` contributes `≥ 1`!
    have hj_ge1 : ∀ j ∈ Finset.univ.erase i₀,
        (1 : ℝ) ≤ ∑ b ∈ P.oneSkeleton.neighborFinset a₀,
          if s(a₀, b) ∈ (cellPairShortestWalk P T c (p_of j).1 (p_of j).2).edges
          then ((cellPairShortestWalk P T c (p_of j).1 (p_of j).2).length : ℝ)
          else 0 := by
      intro j hj
      have hji : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      have hv_ne : T.cellVertex c i₀ ≠ T.cellVertex c j :=
        (T.cellVertex_injective c).ne hji.symm
      -- Compare `cellPairShortestWalk P T c (p_of j).1 (p_of j).2` with the walk starting at `i₀`:
      let w_ij := cellPairShortestWalk P T c i₀ j
      have hp_cases : p_of j = (i₀, j) ∨ p_of j = (j, i₀) := by
        dsimp only [p_of]; split_ifs <;> simp
      have hw_edges : ∀ e : Sym2 P.Vertex,
          e ∈ (cellPairShortestWalk P T c (p_of j).1 (p_of j).2).edges ↔ e ∈ w_ij.edges := by
        intro e
        rcases hp_cases with hp_eq | hp_eq
        · rw [hp_eq]
        · rw [hp_eq]
          exact mem_liftedFacetWalk_edges_comm P (T.cellFacet c) _ _ e
      have hw_len : (cellPairShortestWalk P T c (p_of j).1 (p_of j).2).length = w_ij.length := by
        rcases hp_cases with hp_eq | hp_eq
        · rw [hp_eq]
        · rw [hp_eq]
          dsimp only [cellPairShortestWalk, w_ij]
          rw [liftedFacetWalk_length, liftedFacetWalk_length, SimpleGraph.dist_comm]
      obtain ⟨b₁, hadj_1, hedge_1, hlen_1⟩ := oneSkeleton_walk_first_edge_of_ne w_ij hv_ne
      have hadj_a₀ : P.oneSkeleton.Adj a₀ b₁ := hi₀ ▸ hadj_1
      have hb₁_mem : b₁ ∈ P.oneSkeleton.neighborFinset a₀ :=
        (P.oneSkeleton.mem_neighborFinset a₀ b₁).mpr hadj_a₀
      have hedge_mem : s(a₀, b₁) ∈ w_ij.edges := hi₀ ▸ hedge_1
      have hedge_p : s(a₀, b₁) ∈ (cellPairShortestWalk P T c (p_of j).1 (p_of j).2).edges :=
        (hw_edges _).mpr hedge_mem
      have hlen_ge1 :
          (1 : ℝ) ≤ ((cellPairShortestWalk P T c (p_of j).1 (p_of j).2).length : ℝ) := by
        rw [hw_len]
        exact_mod_cast hlen_1
      have hterm_ge1 : (1 : ℝ) ≤
          if s(a₀, b₁) ∈ (cellPairShortestWalk P T c (p_of j).1 (p_of j).2).edges
          then ((cellPairShortestWalk P T c (p_of j).1 (p_of j).2).length : ℝ) else 0 := by
        simpa [hedge_p] using hlen_ge1
      refine hterm_ge1.trans (Finset.single_le_sum
        (f := fun b : P.Vertex ↦
          if s(a₀, b) ∈ (cellPairShortestWalk P T c (p_of j).1 (p_of j).2).edges
          then ((cellPairShortestWalk P T c (p_of j).1 (p_of j).2).length : ℝ) else 0)
        (fun b _ ↦ ?_) hb₁_mem)
      split_ifs <;> positivity
    rw [Finset.sum_comm]
    calc (d : ℝ) - 1
        = ∑ _j ∈ Finset.univ.erase i₀, (1 : ℝ) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
              Nat.cast_sub T.one_le_dim, Nat.cast_one]
      _ ≤ ∑ j ∈ Finset.univ.erase i₀,
            ∑ b ∈ P.oneSkeleton.neighborFinset a₀,
              if s(a₀, b) ∈ (cellPairShortestWalk P T c (p_of j).1 (p_of j).2).edges
              then ((cellPairShortestWalk P T c (p_of j).1 (p_of j).2).length : ℝ) else 0 :=
          Finset.sum_le_sum hj_ge1
      _ = ∑ p ∈ (Finset.univ.erase i₀).image p_of,
            ∑ b ∈ P.oneSkeleton.neighborFinset a₀,
              if s(a₀, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges
              then ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) else 0 :=
          (Finset.sum_image
            (f := fun p : Fin d × Fin d ↦ ∑ b ∈ P.oneSkeleton.neighborFinset a₀,
              if s(a₀, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges
              then ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) else 0)
            hp_inj).symm
      _ ≤ ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
            ∑ b ∈ P.oneSkeleton.neighborFinset a₀,
              if s(a₀, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges
              then ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) else 0 := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ ↦ ?_
          · rintro _ hp_img
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp_img
            exact hp_mem j hj
          · refine Finset.sum_nonneg fun _ _ ↦ ?_
            split_ifs <;> positivity
  exact hsub_sum.trans (Finset.sum_le_univ_sum_of_nonneg fun c ↦
    Finset.sum_nonneg fun b _ ↦ mul_nonneg (simplexVolume_pos (T.simplex c)).le
      (Finset.sum_nonneg fun p _ ↦ by split_ifs <;> positivity))

/-- **Exact Simplicial Routing Load Identity (`routingLoad = 1`)**
(`AlexandrovSpectralPolytopes-2026.tex` L641–642, L700): when `IsSimplicialPolytope P` holds,
every pair of distinct vertices in a facet is adjacent in `P.oneSkeleton`, so every routed path has
unit length $1$ and $\nu_{\mathrm{route}}(\mathcal{T}) = 1$. -/
theorem routingLoad_eq_one_of_simplicial (T : PullingTriangulation P)
    (hS : IsSimplicialPolytope P) :
    routingLoad P T = 1 := by
  apply le_antisymm _ (one_le_routingLoad P T)
  unfold routingLoad
  rw [Finset.sup'_le_iff]
  intro a _
  rw [div_le_one (routingLoadDen_pos P T a)]
  unfold routingLoadNum routingLoadDen
  rw [Finset.sum_comm, Finset.mul_sum]
  -- Show cell-by-cell equality!
  have hcell : ∀ c : T.Cell,
      (∑ b ∈ P.oneSkeleton.neighborFinset a,
        simplexVolume (T.simplex c) *
          ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
            if s(a, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges
            then ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) else 0) =
      if ∃ i : Fin d, T.cellVertex c i = a
      then ((d : ℝ) - 1) * simplexVolume (T.simplex c)
      else 0 := by
    intro c
    -- Every `p` with `p.1 < p.2` has `Adj (cellVertex c p.1) (cellVertex c p.2)` by `hS`:
    have hp_walk : ∀ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
        (cellPairShortestWalk P T c p.1 p.2).length = 1 ∧
          (cellPairShortestWalk P T c p.1 p.2).edges =
            [s(T.cellVertex c p.1, T.cellVertex c p.2)] := by
      intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hv_ne : T.cellVertex c p.1 ≠ T.cellVertex c p.2 :=
        (T.cellVertex_injective c).ne hlt.ne
      have hadj_c : P.oneSkeleton.Adj (T.cellVertex c p.1) (T.cellVertex c p.2) :=
        hS.adj_of_mem_facet (T.cellVertex_mem_facet c p.1) (T.cellVertex_mem_facet c p.2) hv_ne
      exact liftedFacetWalk_edges_of_adj P (T.cellFacet c)
        (x := ⟨T.cellVertex c p.1, T.cellVertex_mem_facet c p.1⟩)
        (y := ⟨T.cellVertex c p.2, T.cellVertex_mem_facet c p.2⟩) hadj_c
    rw [← Finset.mul_sum]
    by_cases hex : ∃ i : Fin d, T.cellVertex c i = a
    · obtain ⟨i₀, hi₀⟩ := hex
      have hex' : ∃ i : Fin d, T.cellVertex c i = a := ⟨i₀, hi₀⟩
      simp only [hex', ↓reduceIte]
      rw [mul_comm ((d : ℝ) - 1)]
      congr 1
      rw [Finset.sum_comm]
      -- Simplify each `p` sum over `b ∈ neighborFinset a`:
      have hp_eval : ∀ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
          (∑ b ∈ P.oneSkeleton.neighborFinset a,
            if s(a, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges
            then ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) else 0) =
          if p.1 = i₀ ∨ p.2 = i₀ then 1 else 0 := by
        intro p hp
        obtain ⟨hlen1, hed1⟩ := hp_walk p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        simp_rw [hed1, hlen1, List.mem_singleton, Nat.cast_one]
        by_cases hp_i₀ : p.1 = i₀ ∨ p.2 = i₀
        · simp only [hp_i₀, ↓reduceIte]
          rcases hp_i₀ with hp1 | hp2
          · let b₀ := T.cellVertex c p.2
            have hab₀ : P.oneSkeleton.Adj a b₀ := by
              rw [← hi₀, ← hp1]
              exact hS.adj_of_mem_facet (T.cellVertex_mem_facet c p.1)
                (T.cellVertex_mem_facet c p.2) ((T.cellVertex_injective c).ne hlt.ne)
            have hb₀_mem : b₀ ∈ P.oneSkeleton.neighborFinset a :=
              (P.oneSkeleton.mem_neighborFinset a b₀).mpr hab₀
            rw [← Finset.add_sum_erase _ _ hb₀_mem]
            have h1 : s(a, b₀) = s(T.cellVertex c p.1, T.cellVertex c p.2) := by
              dsimp only [b₀]; rw [hp1, hi₀]
            have hite1 : (if s(a, b₀) = s(T.cellVertex c p.1, T.cellVertex c p.2)
                then (1 : ℝ) else 0) = 1 := by simp [h1]
            rw [hite1]
            have h0 : ∑ b ∈ (P.oneSkeleton.neighborFinset a).erase b₀,
                (if s(a, b) = s(T.cellVertex c p.1, T.cellVertex c p.2)
                 then (1 : ℝ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun b hb ↦ ?_
              have hne_sym : s(a, b) ≠ s(T.cellVertex c p.1, T.cellVertex c p.2) := by
                intro heq
                have hbnb : b ≠ b₀ := (Finset.mem_erase.mp hb).1
                have hab : a ≠ b := ((P.oneSkeleton.mem_neighborFinset a b).mp
                  (Finset.mem_erase.mp hb).2).ne
                rw [← h1] at heq
                rcases Sym2.eq_iff.mp heq with ⟨_, hbb⟩ | ⟨_, hba⟩
                · exact hbnb hbb
                · exact hab hba.symm
              simp [hne_sym]
            rw [h0, add_zero]
          · let b₀ := T.cellVertex c p.1
            have hab₀ : P.oneSkeleton.Adj a b₀ := by
              rw [← hi₀, ← hp2]
              exact (hS.adj_of_mem_facet (T.cellVertex_mem_facet c p.1)
                (T.cellVertex_mem_facet c p.2) ((T.cellVertex_injective c).ne hlt.ne)).symm
            have hb₀_mem : b₀ ∈ P.oneSkeleton.neighborFinset a :=
              (P.oneSkeleton.mem_neighborFinset a b₀).mpr hab₀
            rw [← Finset.add_sum_erase _ _ hb₀_mem]
            have h1 : s(a, b₀) = s(T.cellVertex c p.1, T.cellVertex c p.2) := by
              dsimp only [b₀]; rw [hp2, hi₀, Sym2.eq_swap]
            have hite1 : (if s(a, b₀) = s(T.cellVertex c p.1, T.cellVertex c p.2)
                then (1 : ℝ) else 0) = 1 := by simp [h1]
            rw [hite1]
            have h0 : ∑ b ∈ (P.oneSkeleton.neighborFinset a).erase b₀,
                (if s(a, b) = s(T.cellVertex c p.1, T.cellVertex c p.2)
                 then (1 : ℝ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun b hb ↦ ?_
              have hne_sym : s(a, b) ≠ s(T.cellVertex c p.1, T.cellVertex c p.2) := by
                intro heq
                have hbnb : b ≠ b₀ := (Finset.mem_erase.mp hb).1
                have hab : a ≠ b := ((P.oneSkeleton.mem_neighborFinset a b).mp
                  (Finset.mem_erase.mp hb).2).ne
                rw [← h1] at heq
                rcases Sym2.eq_iff.mp heq with ⟨_, hbb⟩ | ⟨_, hba⟩
                · exact hbnb hbb
                · exact hab hba.symm
              simp [hne_sym]
            rw [h0, add_zero]
        · simp only [hp_i₀, ↓reduceIte]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          have hne_sym : s(a, b) ≠ s(T.cellVertex c p.1, T.cellVertex c p.2) := by
            intro heq
            apply hp_i₀
            rcases Sym2.eq_iff.mp heq with ⟨ha1, _⟩ | ⟨ha2, _⟩
            · exact Or.inl (T.cellVertex_injective c (ha1.symm.trans hi₀.symm))
            · exact Or.inr (T.cellVertex_injective c (ha2.symm.trans hi₀.symm))
          simp [hne_sym]
      rw [Finset.sum_congr rfl hp_eval]
      -- Count `{p : Fin d × Fin d | p.1 < p.2 ∧ (p.1 = i₀ ∨ p.2 = i₀)}` = `d - 1`:
      let p_of : Fin d → Fin d × Fin d := fun j ↦ if i₀ < j then (i₀, j) else (j, i₀)
      have hp_inj : Set.InjOn p_of (Finset.univ.erase i₀ : Set (Fin d)) := by
        intro j₁ _ j₂ _ heq
        dsimp only [p_of] at heq
        split_ifs at heq with h1 h2 h2
        · exact (Prod.mk.inj heq).2
        · have hi1 := (Prod.mk.inj heq).1
          have hi2 := (Prod.mk.inj heq).2
          subst hi1; subst hi2
          exact absurd h1 (lt_irrefl _)
        · have hi1 := (Prod.mk.inj heq).1
          have hi2 := (Prod.mk.inj heq).2
          subst hi1; subst hi2
          exact absurd h2 (lt_irrefl _)
        · exact (Prod.mk.inj heq).1
      have himg_eq : (Finset.univ.erase i₀).image p_of =
          (Finset.univ : Finset (Fin d × Fin d)).filter
            (fun p ↦ p.1 < p.2 ∧ (p.1 = i₀ ∨ p.2 = i₀)) := by
        ext p
        simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_filter, true_and]
        constructor
        · rintro ⟨j, hji, rfl⟩
          dsimp only [p_of]
          split_ifs with hlt
          · exact ⟨hlt, Or.inl rfl⟩
          · exact ⟨lt_of_le_of_ne (le_of_not_gt hlt) hji, Or.inr rfl⟩
        · rintro ⟨hlt, rfl | rfl⟩
          · refine ⟨p.2, hlt.ne', ?_⟩
            dsimp only [p_of]
            simp [hlt]
          · refine ⟨p.1, hlt.ne, ?_⟩
            dsimp only [p_of]
            simp [not_lt.mpr hlt.le]
      rw [← Finset.sum_filter, Finset.filter_filter, ← himg_eq, Finset.sum_image hp_inj,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub T.one_le_dim, Nat.cast_one]
    · simp only [hex, ↓reduceIte]
      have h0 : ∑ b ∈ P.oneSkeleton.neighborFinset a,
          ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
            (if s(a, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges
             then ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun p hp ↦ ?_
        have hnot_mem : s(a, b) ∉ (cellPairShortestWalk P T c p.1 p.2).edges := by
          rw [(hp_walk p hp).2, List.mem_singleton]
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨ha1, _⟩ | ⟨ha2, _⟩
          · exact hex ⟨p.1, ha1.symm⟩
          · exact hex ⟨p.2, ha2.symm⟩
        simp [hnot_mem]
      rw [h0, mul_zero]
  simp_rw [hcell, ← Finset.sum_filter]
  exact le_rfl

/-- General maximum weighted degree ratio $M_{\mathrm{deg}}(G, c, m) := \max_{u \in V}
(\sum_{v \sim u} c_{uv}) / m(u)$ (`AlexandrovSpectralPolytopes-2026.tex` L586). -/
def maxConductanceDegOf (c : P.Vertex → P.Vertex → ℝ) (m : P.Vertex → ℝ) : ℝ :=
  (Finset.univ : Finset P.Vertex).sup' Finset.univ_nonempty
    (fun u ↦ (∑ v ∈ P.oneSkeleton.neighborFinset u, c u v) / m u)

/-- Uniformized reversible Markov kernel $K_{\mathrm{std}}$ associated to `(c, m)` on `G(P)`
(`AlexandrovSpectralPolytopes-2026.tex` L587–590). -/
def uniformizedWalkOf (c : P.Vertex → P.Vertex → ℝ) (m : P.Vertex → ℝ) :
    Matrix P.Vertex P.Vertex ℝ :=
  fun u v ↦
    if u = v then
      1 - ∑ w ∈ P.oneSkeleton.neighborFinset u,
            c u w / (maxConductanceDegOf P c m * m u)
    else if P.oneSkeleton.Adj u v then
      c u v / (maxConductanceDegOf P c m * m u)
    else 0

/-- Spectral gap $\gamma(K_{\mathrm{std}}) := \lambda_1(G(P), c, m) / M_{\mathrm{deg}}(G, c, m)$
(`AlexandrovSpectralPolytopes-2026.tex` L590). -/
def spectralGapStdOf (c : P.Vertex → P.Vertex → ℝ) (m : P.Vertex → ℝ) : ℝ :=
  graphSpectralGap P c m / maxConductanceDegOf P c m

/-- Pulling-triangulation maximum weighted degree ratio $M_{\mathrm{deg}}(P, \mathcal{T})$
(`AlexandrovSpectralPolytopes-2026.tex` L586). -/
def maxConductanceDeg (T : PullingTriangulation P) : ℝ :=
  maxConductanceDegOf P (routedConductance P T) T.baryWeight

/-- Pulling-triangulation uniformized reversible Markov kernel $K_{\mathrm{std}}$
(`AlexandrovSpectralPolytopes-2026.tex` L587–590). -/
def uniformizedWalk (T : PullingTriangulation P) : Matrix P.Vertex P.Vertex ℝ :=
  uniformizedWalkOf P (routedConductance P T) T.baryWeight

/-- Pulling-triangulation Markov spectral gap $\gamma(K_{\mathrm{std}})$
(`AlexandrovSpectralPolytopes-2026.tex` L590). -/
def spectralGapStd (T : PullingTriangulation P) : ℝ :=
  spectralGapStdOf P (routedConductance P T) T.baryWeight

theorem maxConductanceDegOf_pos (hd : 1 ≤ d) {c : P.Vertex → P.Vertex → ℝ}
    (hc_pos : ∀ u v, P.oneSkeleton.Adj u v → 0 < c u v)
    {m : P.Vertex → ℝ} (hm_pos : ∀ u, 0 < m u) :
    0 < maxConductanceDegOf P c m := by
  have hcard : 2 ≤ Fintype.card P.Vertex := P.card_vertex_ge_two hd
  have : Nontrivial P.Vertex := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u₀, v₀, hne⟩ := exists_pair_ne P.Vertex
  have hconn := P.oneSkeleton_connected
  obtain ⟨w⟩ := hconn u₀ v₀
  obtain ⟨z, hadj, _, _⟩ := oneSkeleton_walk_first_edge_of_ne w hne
  have hz_mem : z ∈ P.oneSkeleton.neighborFinset u₀ :=
    (P.oneSkeleton.mem_neighborFinset u₀ z).mpr hadj
  have hsum_pos : 0 < ∑ v ∈ P.oneSkeleton.neighborFinset u₀, c u₀ v :=
    lt_of_lt_of_le (hc_pos u₀ z hadj)
      (Finset.single_le_sum (fun v hv ↦ (hc_pos u₀ v
        ((P.oneSkeleton.mem_neighborFinset u₀ v).mp hv)).le) hz_mem)
  have hterm_pos : 0 < (∑ v ∈ P.oneSkeleton.neighborFinset u₀, c u₀ v) / m u₀ :=
    div_pos hsum_pos (hm_pos u₀)
  exact lt_of_lt_of_le hterm_pos
    (Finset.le_sup' (f := fun u ↦ (∑ v ∈ P.oneSkeleton.neighborFinset u, c u v) / m u)
      (Finset.mem_univ u₀))

theorem maxConductanceDeg_pos (T : PullingTriangulation P) :
    0 < maxConductanceDeg P T :=
  maxConductanceDegOf_pos P T.one_le_dim (fun _ _ h ↦ routedConductance_pos P T h) T.baryWeight_pos

theorem sum_neighborFinset_le_maxConductanceDegOf {c : P.Vertex → P.Vertex → ℝ}
    {m : P.Vertex → ℝ} (hm_pos : ∀ u, 0 < m u) (u : P.Vertex) :
    (∑ v ∈ P.oneSkeleton.neighborFinset u, c u v) ≤ maxConductanceDegOf P c m * m u :=
  (div_le_iff₀ (hm_pos u)).mp
    (Finset.le_sup' (f := fun w ↦ (∑ v ∈ P.oneSkeleton.neighborFinset w, c w v) / m w)
      (Finset.mem_univ u))

theorem uniformizedWalkOf_nonneg (hd : 1 ≤ d) {c : P.Vertex → P.Vertex → ℝ}
    (hc_pos : ∀ u v, P.oneSkeleton.Adj u v → 0 < c u v)
    {m : P.Vertex → ℝ} (hm_pos : ∀ u, 0 < m u) (u v : P.Vertex) :
    0 ≤ uniformizedWalkOf P c m u v := by
  have hM : 0 < maxConductanceDegOf P c m := maxConductanceDegOf_pos P hd hc_pos hm_pos
  have hden : 0 < maxConductanceDegOf P c m * m u := mul_pos hM (hm_pos u)
  unfold uniformizedWalkOf
  split_ifs with huv hadj
  · rw [← Finset.sum_div, sub_nonneg, div_le_one hden]
    exact sum_neighborFinset_le_maxConductanceDegOf P hm_pos u
  · exact div_nonneg (hc_pos u v hadj).le hden.le
  · exact le_rfl

theorem uniformizedWalkOf_row_sum (u : P.Vertex) (c : P.Vertex → P.Vertex → ℝ)
    (m : P.Vertex → ℝ) :
    ∑ v : P.Vertex, uniformizedWalkOf P c m u v = 1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
  have hdiag : uniformizedWalkOf P c m u u =
      1 - ∑ w ∈ P.oneSkeleton.neighborFinset u, c u w / (maxConductanceDegOf P c m * m u) := by
    simp [uniformizedWalkOf]
  have hoff : ∑ v ∈ Finset.univ.erase u, uniformizedWalkOf P c m u v =
      ∑ w ∈ P.oneSkeleton.neighborFinset u, c u w / (maxConductanceDegOf P c m * m u) := by
    have hsub : P.oneSkeleton.neighborFinset u ⊆ Finset.univ.erase u := fun w hw ↦
      Finset.mem_erase.mpr
        ⟨((P.oneSkeleton.mem_neighborFinset u w).mp hw).ne.symm, Finset.mem_univ w⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hadj : P.oneSkeleton.Adj u w := (P.oneSkeleton.mem_neighborFinset u w).mp hw
      have hne : u ≠ w := hadj.ne
      simp [uniformizedWalkOf, hne, hadj]
    · intro w hw hwn
      have hne : u ≠ w := (Finset.mem_erase.mp hw).1.symm
      have hnot_adj : ¬ P.oneSkeleton.Adj u w := fun h ↦
        hwn ((P.oneSkeleton.mem_neighborFinset u w).mpr h)
      simp [uniformizedWalkOf, hne, hnot_adj]
  rw [hdiag, hoff, sub_add_cancel]

theorem uniformizedWalkOf_reversible (hd : 1 ≤ d) {c : P.Vertex → P.Vertex → ℝ}
    (hc_symm : ∀ u v, c u v = c v u) (hc_pos : ∀ u v, P.oneSkeleton.Adj u v → 0 < c u v)
    {m : P.Vertex → ℝ} (hm_pos : ∀ u, 0 < m u) (u v : P.Vertex) :
    m u * uniformizedWalkOf P c m u v = m v * uniformizedWalkOf P c m v u := by
  have hM : 0 < maxConductanceDegOf P c m := maxConductanceDegOf_pos P hd hc_pos hm_pos
  by_cases huv : u = v
  · subst huv; rfl
  · have hvu : v ≠ u := Ne.symm huv
    by_cases hadj : P.oneSkeleton.Adj u v
    · have hadj' : P.oneSkeleton.Adj v u := hadj.symm
      simp only [uniformizedWalkOf, huv, hvu, hadj, hadj', ↓reduceIte]
      have hmu : m u ≠ 0 := (hm_pos u).ne'
      have hmv : m v ≠ 0 := (hm_pos v).ne'
      rw [hc_symm u v]
      field_simp [hM.ne', hmu, hmv]
    · have hadj' : ¬ P.oneSkeleton.Adj v u := fun h ↦ hadj h.symm
      simp [uniformizedWalkOf, huv, hvu, hadj, hadj']

/-- **Degree Ratio Conditioning Bound (`AlexandrovSpectralPolytopes-2026.tex` L636, L693–699)**:
$$M_{\mathrm{deg}}(P, \mathcal{T}) \le \frac{d(d - 1)\,\nu_{\mathrm{route}}(\mathcal{T})}{
  a_{\min}(\mathcal{T})^2}.$$ -/
theorem maxConductanceDeg_le (T : PullingTriangulation P) :
    maxConductanceDeg P T ≤
      (d : ℝ) * ((d : ℝ) - 1) * routingLoad P T /
        (minSimplexAltitude T.toIntrinsicDeltaComplex) ^ 2 := by
  unfold maxConductanceDeg maxConductanceDegOf
  rw [Finset.sup'_le_iff]
  intro a _
  rw [div_le_iff₀ (T.baryWeight_pos a)]
  set a_min := minSimplexAltitude T.toIntrinsicDeltaComplex
  have hamin_pos : 0 < a_min := minSimplexAltitude_pos T.toIntrinsicDeltaComplex
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr T.one_le_dim
  have hA_pos : 0 < (boundaryArea P).toReal := T.boundaryArea_toReal_pos
  -- Bound `∑ w : Fin d, (simplexAltitude σ w)⁻¹ ^ 2 ≤ d / a_min ^ 2` on each cell `c`:
  have halt_sum_le : ∀ c : T.Cell,
      ∑ w : Fin d, (simplexAltitude (T.simplex c) w)⁻¹ ^ 2 ≤ (d : ℝ) / a_min ^ 2 := by
    intro c
    have hw_le : ∀ w : Fin d, (simplexAltitude (T.simplex c) w)⁻¹ ^ 2 ≤ a_min⁻¹ ^ 2 := by
      intro w
      refine pow_le_pow_left₀ (inv_nonneg.mpr
        (simplexAltitude_pos (T.simplex c) T.two_le_dim w).le) ?_ 2
      exact inv_anti₀ hamin_pos (minSimplexAltitude_le T.toIntrinsicDeltaComplex c w)
    calc ∑ w : Fin d, (simplexAltitude (T.simplex c) w)⁻¹ ^ 2
        ≤ ∑ _w : Fin d, a_min⁻¹ ^ 2 := Finset.sum_le_sum fun w _ ↦ hw_le w
      _ = (d : ℝ) / a_min ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
            div_eq_mul_inv]
  -- Sum `routedConductance P T a b` over `b ∈ neighborFinset a`:
  have hsum_b : (∑ b ∈ P.oneSkeleton.neighborFinset a, routedConductance P T a b) ≤
      (1 / ((boundaryArea P).toReal * a_min ^ 2)) * routingLoadNum P T a := by
    unfold routingLoadNum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb ↦ ?_
    have hadj : P.oneSkeleton.Adj a b := (P.oneSkeleton.mem_neighborFinset a b).mp hb
    simp only [routedConductance, hadj, ↓reduceIte]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    set S_p : ℝ := ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
      if s(a, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges
      then ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) else 0
    have hSp_nn : 0 ≤ S_p := by
      dsimp only [S_p]
      refine Finset.sum_nonneg fun _ _ ↦ ?_
      split_ifs <;> positivity
    calc (simplexVolume (T.simplex c) / ((d : ℝ) * (boundaryArea P).toReal)) *
          (∑ w : Fin d, (simplexAltitude (T.simplex c) w)⁻¹ ^ 2) * S_p
        ≤ (simplexVolume (T.simplex c) / ((d : ℝ) * (boundaryArea P).toReal)) *
            ((d : ℝ) / a_min ^ 2) * S_p :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (halt_sum_le c)
              (div_nonneg (simplexVolume_pos (T.simplex c)).le (mul_pos hd_pos hA_pos).le))
            hSp_nn
      _ = (1 / ((boundaryArea P).toReal * a_min ^ 2)) * (simplexVolume (T.simplex c) * S_p) := by
          field_simp [hd_pos.ne', hA_pos.ne', hamin_pos.ne']
  have hnum_le_den : routingLoadNum P T a ≤ routingLoad P T * routingLoadDen P T a :=
    (div_le_iff₀ (routingLoadDen_pos P T a)).mp
      (Finset.le_sup' (f := fun u ↦ routingLoadNum P T u / routingLoadDen P T u)
        (Finset.mem_univ a))
  calc ∑ b ∈ P.oneSkeleton.neighborFinset a, routedConductance P T a b
      ≤ (1 / ((boundaryArea P).toReal * a_min ^ 2)) * routingLoadNum P T a := hsum_b
    _ ≤ (1 / ((boundaryArea P).toReal * a_min ^ 2)) *
          (routingLoad P T * routingLoadDen P T a) :=
        mul_le_mul_of_nonneg_left hnum_le_den (by positivity)
    _ = ((d : ℝ) * ((d : ℝ) - 1) * routingLoad P T / a_min ^ 2) * T.baryWeight a := by
        rw [routingLoadDen_eq_baryWeight]
        field_simp [hA_pos.ne', hamin_pos.ne']

/-- **Markov Conditioning Lower Bound (`eq:gamma-std-conditioning`,
`AlexandrovSpectralPolytopes-2026.tex` L638–640)**:
$$\gamma(K_{\mathrm{std}}) \ge \frac{\pi^2}{(d + 1)\,M_{\mathrm{deg}}(P, \mathcal{T})\,
  D_{\partial P}^2} \ge \frac{\pi^2}{d(d^2 - 1)\,\nu_{\mathrm{route}}(\mathcal{T})}
  \left(\frac{a_{\min}(\mathcal{T})}{D_{\partial P}}\right)^2.$$ -/
theorem spectralGapStd_ge_conditioning (T : PullingTriangulation P) :
    Real.pi ^ 2 / (((d : ℝ) + 1) * maxConductanceDeg P T * (boundaryDiam P) ^ 2) ≤
      spectralGapStd P T ∧
    (Real.pi ^ 2 / ((d : ℝ) * ((d : ℝ) ^ 2 - 1) * routingLoad P T)) *
        (minSimplexAltitude T.toIntrinsicDeltaComplex / boundaryDiam P) ^ 2 ≤
      Real.pi ^ 2 / (((d : ℝ) + 1) * maxConductanceDeg P T * (boundaryDiam P) ^ 2) := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast T.three_le_dim
  have hd1_pos : 0 < (d : ℝ) + 1 := by linarith
  have hd_sub_pos : 0 < (d : ℝ) - 1 := by linarith
  have hM_pos : 0 < maxConductanceDeg P T := maxConductanceDeg_pos P T
  have hD_pos : 0 < boundaryDiam P := boundaryDiam_pos P T.two_le_dim
  have hν_pos : 0 < routingLoad P T := lt_of_lt_of_le one_pos (one_le_routingLoad P T)
  have hamin_pos : 0 < minSimplexAltitude T.toIntrinsicDeltaComplex :=
    minSimplexAltitude_pos T.toIntrinsicDeltaComplex
  constructor
  · unfold spectralGapStd spectralGapStdOf maxConductanceDeg
    have h1 := graphSpectralGap_routed_ge_pi_sq P T
    calc Real.pi ^ 2 / (((d : ℝ) + 1) * maxConductanceDeg P T * (boundaryDiam P) ^ 2)
        = (Real.pi ^ 2 / (((d : ℝ) + 1) * (boundaryDiam P) ^ 2)) / maxConductanceDeg P T := by
            field_simp [hd1_pos.ne', hM_pos.ne', hD_pos.ne']
      _ ≤ graphSpectralGap P (routedConductance P T) T.baryWeight / maxConductanceDeg P T :=
          div_le_div_of_nonneg_right h1 hM_pos.le
  · have hM_le := maxConductanceDeg_le P T
    set a_min := minSimplexAltitude T.toIntrinsicDeltaComplex
    have hrew : (Real.pi ^ 2 / ((d : ℝ) * ((d : ℝ) ^ 2 - 1) * routingLoad P T)) *
          (a_min / boundaryDiam P) ^ 2 =
        Real.pi ^ 2 /
          (((d : ℝ) + 1) * ((d : ℝ) * ((d : ℝ) - 1) * routingLoad P T / a_min ^ 2) *
            (boundaryDiam P) ^ 2) := by
      have hd_sq : (d : ℝ) ^ 2 - 1 = ((d : ℝ) - 1) * ((d : ℝ) + 1) := by ring
      rw [hd_sq]
      field_simp [hd1_pos.ne', hd_sub_pos.ne', hν_pos.ne', hamin_pos.ne', hD_pos.ne',
        (show (d : ℝ) ≠ 0 by linarith)]
    rw [hrew]
    refine div_le_div_of_nonneg_left (sq_nonneg _)
      (mul_pos (mul_pos hd1_pos hM_pos) (sq_pos_of_pos hD_pos)) ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hM_le hd1_pos.le) (sq_nonneg _)

/-- Simplicial specialization of MainTheorem A Part (3) (`AlexandrovSpectralPolytopes-2026.tex`
L641–646). -/
theorem spectralGapStd_simplicial_bounds (T : PullingTriangulation P)
    (hS : IsSimplicialPolytope P) :
    routingLoad P T = 1 ∧
    maxConductanceDeg P T ≤
      (d : ℝ) * ((d : ℝ) - 1) / (minSimplexAltitude T.toIntrinsicDeltaComplex) ^ 2 ∧
    (Real.pi ^ 2 / ((d : ℝ) * ((d : ℝ) ^ 2 - 1))) *
        (minSimplexAltitude T.toIntrinsicDeltaComplex / boundaryDiam P) ^ 2 ≤
      spectralGapStd P T := by
  have hν := routingLoad_eq_one_of_simplicial P T hS
  have hM := maxConductanceDeg_le P T
  have hcond := spectralGapStd_ge_conditioning P T
  rw [hν, mul_one] at hM hcond
  exact ⟨hν, hM, hcond.2.trans hcond.1⟩

end FacetRoutingAndPart3

/-! ### 3. Symmetry Preservation by Orbit Averaging (`rem:orbit-averaging-pulling`) -/

/-- Euclidean symmetry $g \in \operatorname{Aut}(P)$: an ambient affine isometry of `Euc d` mapping
`P.carrier` onto itself (`AlexandrovSpectralPolytopes-2026.tex` L771–772). -/
@[ext]
structure PolytopeSymmetry {d : ℕ} (P : ConvexPolytope d) where
  /-- Ambient Euclidean affine isometry. -/
  iso : Euc d ≃ᵃⁱ[ℝ] Euc d
  /-- Setwise invariance of `P.carrier`. -/
  map_carrier : (iso : Euc d → Euc d) '' P.carrier = P.carrier

namespace PolytopeSymmetry

variable {d : ℕ} {P : ConvexPolytope d}

instance instOne : One (PolytopeSymmetry P) where
  one := ⟨AffineIsometryEquiv.refl ℝ (Euc d), Set.image_id P.carrier⟩

instance instMul : Mul (PolytopeSymmetry P) where
  mul g h :=
    { iso := h.iso.trans g.iso
      map_carrier := by
        change ((g.iso : Euc d → Euc d) ∘ (h.iso : Euc d → Euc d)) '' P.carrier = P.carrier
        rw [Set.image_comp, h.map_carrier, g.map_carrier] }

instance instInv : Inv (PolytopeSymmetry P) where
  inv g :=
    { iso := g.iso.symm
      map_carrier := by
        calc (g.iso.symm : Euc d → Euc d) '' P.carrier
            = (g.iso.symm : Euc d → Euc d) '' ((g.iso : Euc d → Euc d) '' P.carrier) := by
                conv_lhs => rw [← g.map_carrier]
          _ = P.carrier := g.iso.toEquiv.symm_image_image P.carrier }

instance instGroup : Group (PolytopeSymmetry P) where
  mul_assoc _ _ _ := PolytopeSymmetry.ext (AffineIsometryEquiv.ext fun _ ↦ rfl)
  one_mul _ := PolytopeSymmetry.ext (AffineIsometryEquiv.ext fun _ ↦ rfl)
  mul_one _ := PolytopeSymmetry.ext (AffineIsometryEquiv.ext fun _ ↦ rfl)
  inv_mul_cancel g :=
    PolytopeSymmetry.ext (AffineIsometryEquiv.ext fun x ↦ g.iso.symm_apply_apply x)

theorem mem_carrier_iff (g : PolytopeSymmetry P) (x : Euc d) :
    g.iso x ∈ P.carrier ↔ x ∈ P.carrier := by
  constructor
  · intro hx
    have hmem : g.iso.symm (g.iso x) ∈ (g.iso.symm : Euc d → Euc d) '' P.carrier :=
      ⟨g.iso x, hx, rfl⟩
    have hinv_car : (g.iso.symm : Euc d → Euc d) '' P.carrier = P.carrier :=
      (g⁻¹ : PolytopeSymmetry P).map_carrier
    rw [hinv_car, g.iso.symm_apply_apply] at hmem
    exact hmem
  · intro hx
    rw [← g.map_carrier]
    exact ⟨x, hx, rfl⟩

/-- Induced vertex permutation `g.toPerm : P.Vertex ≃ P.Vertex` of an ambient symmetry `g`. -/
def toPerm (g : PolytopeSymmetry P) : Equiv.Perm P.Vertex where
  toFun v :=
    ⟨g.iso v.1, by
      refine ⟨(g.mem_carrier_iff v.1).mpr v.2.1, fun x hx y hy hopen ↦ ?_⟩
      obtain ⟨a, b, ha, hb, hab, heq⟩ := hopen
      have hin_seg : g.iso.symm (g.iso v.1) ∈ openSegment ℝ (g.iso.symm x) (g.iso.symm y) := by
        refine ⟨a, b, ha, hb, hab, ?_⟩
        have hb1 : a = 1 - b := by linarith
        subst hb1
        have hmap := g.iso.symm.toAffineEquiv.toAffineMap.apply_lineMap x y b
        simp only [AffineMap.lineMap_apply_module] at hmap
        rw [heq] at hmap
        exact hmap.symm
      rw [g.iso.symm_apply_apply] at hin_seg
      have hx' : g.iso.symm x ∈ P.carrier := ((g⁻¹ : PolytopeSymmetry P).mem_carrier_iff x).mpr hx
      have hy' : g.iso.symm y ∈ P.carrier := ((g⁻¹ : PolytopeSymmetry P).mem_carrier_iff y).mpr hy
      have heq_v := v.2.2 hx' hy' hin_seg
      simpa using congrArg g.iso heq_v⟩
  invFun v :=
    ⟨g.iso.symm v.1, by
      refine ⟨((g⁻¹ : PolytopeSymmetry P).mem_carrier_iff v.1).mpr v.2.1,
        fun x hx y hy hopen ↦ ?_⟩
      obtain ⟨a, b, ha, hb, hab, heq⟩ := hopen
      have hin_seg : g.iso (g.iso.symm v.1) ∈ openSegment ℝ (g.iso x) (g.iso y) := by
        refine ⟨a, b, ha, hb, hab, ?_⟩
        have hb1 : a = 1 - b := by linarith
        subst hb1
        have hmap := g.iso.toAffineEquiv.toAffineMap.apply_lineMap x y b
        simp only [AffineMap.lineMap_apply_module] at hmap
        rw [heq] at hmap
        exact hmap.symm
      rw [g.iso.apply_symm_apply] at hin_seg
      have hx' : g.iso x ∈ P.carrier := (g.mem_carrier_iff x).mpr hx
      have hy' : g.iso y ∈ P.carrier := (g.mem_carrier_iff y).mpr hy
      have heq_v := v.2.2 hx' hy' hin_seg
      simpa using congrArg g.iso.symm heq_v⟩
  left_inv v := Subtype.ext (g.iso.symm_apply_apply v.1)
  right_inv v := Subtype.ext (g.iso.apply_symm_apply v.1)

@[simp]
theorem toPerm_val (g : PolytopeSymmetry P) (v : P.Vertex) :
    (g.toPerm v).1 = g.iso v.1 := rfl

@[simp]
theorem toPerm_mul (g h : PolytopeSymmetry P) (v : P.Vertex) :
    (g * h).toPerm v = g.toPerm (h.toPerm v) := rfl

theorem toPerm_inv (g : PolytopeSymmetry P) (v : P.Vertex) :
    (g⁻¹).toPerm v = g.toPerm.symm v := rfl

/-- Because `affineSpan ℝ P.carrier = ⊤`, an ambient affine symmetry of `P` is uniquely determined
by its action on `P.Vertex`, making `PolytopeSymmetry P` finite! -/
theorem toPerm_injective : Function.Injective (toPerm (P := P)) := by
  intro g₁ g₂ hperm
  have hon_verts : Set.EqOn (g₁.iso.toAffineEquiv.toAffineMap : Euc d →ᵃ[ℝ] Euc d)
      (g₂.iso.toAffineEquiv.toAffineMap : Euc d →ᵃ[ℝ] Euc d) P.vertices := by
    intro x hx
    exact congrArg Subtype.val (Equiv.congr_fun hperm ⟨x, hx⟩)
  have hon_hull : Set.EqOn (g₁.iso.toAffineEquiv.toAffineMap : Euc d →ᵃ[ℝ] Euc d)
      (g₂.iso.toAffineEquiv.toAffineMap : Euc d →ᵃ[ℝ] Euc d) P.carrier := by
    rw [P.carrier_eq_convexHull_vertices]
    exact (AffineMap.eqOn_affineSpan hon_verts).mono (convexHull_subset_affineSpan P.vertices)
  have hon_top : Set.EqOn (g₁.iso.toAffineEquiv.toAffineMap : Euc d →ᵃ[ℝ] Euc d)
      (g₂.iso.toAffineEquiv.toAffineMap : Euc d →ᵃ[ℝ] Euc d)
      (affineSpan ℝ P.carrier : Set (Euc d)) :=
    AffineMap.eqOn_affineSpan hon_hull
  rw [P.affineSpan_eq_top] at hon_top
  exact PolytopeSymmetry.ext (AffineIsometryEquiv.ext fun x ↦
    hon_top (AffineSubspace.mem_top ℝ (Euc d) x))

instance instFinite : Finite (PolytopeSymmetry P) :=
  Finite.of_injective (toPerm (P := P)) toPerm_injective

instance instFintype : Fintype (PolytopeSymmetry P) :=
  Fintype.ofFinite (PolytopeSymmetry P)

theorem toPerm_adj_iff (g : PolytopeSymmetry P) (u v : P.Vertex) :
    P.oneSkeleton.Adj (g.toPerm u) (g.toPerm v) ↔ P.oneSkeleton.Adj u v := by
  have himp : ∀ (h : PolytopeSymmetry P) {a b : P.Vertex},
      P.oneSkeleton.Adj a b → P.oneSkeleton.Adj (h.toPerm a) (h.toPerm b) := by
    intro h a b ⟨hne, hexp⟩
    refine ⟨h.toPerm.injective.ne hne, ?_⟩
    obtain ⟨ℓ, hℓ⟩ := hexp ⟨a.1, left_mem_segment ℝ a.1 b.1⟩
    intro _
    -- Pull `ℓ` back along `h.iso.symm.linear`:
    let ℓ' : Euc d →L[ℝ] ℝ :=
      ℓ.comp h.iso.symm.linear.toLinearMap.toContinuousLinearMap
    refine ⟨ℓ', ?_⟩
    ext y
    constructor
    · intro hy_seg
      obtain ⟨c₁, c₂, hc₁, hc₂, hsum, heq_y⟩ := hy_seg
      have hc₁_eq : c₁ = 1 - c₂ := by linarith
      subst hc₁_eq
      set w := (1 - c₂) • a.1 + c₂ • b.1
      have hw_seg : w ∈ segment ℝ a.1 b.1 := ⟨1 - c₂, c₂, hc₁, hc₂, hsum, rfl⟩
      have hy_eq : y = h.iso w := by
        have hmap := h.iso.toAffineEquiv.toAffineMap.apply_lineMap a.1 b.1 c₂
        simp only [AffineMap.lineMap_apply_module] at hmap
        exact heq_y.symm.trans hmap.symm
      rw [hy_eq]
      have hw_mem : w ∈ {x ∈ P.carrier | ∀ z ∈ P.carrier, ℓ z ≤ ℓ x} := hℓ ▸ hw_seg
      refine ⟨(h.mem_carrier_iff w).mpr hw_mem.1, fun z hz ↦ ?_⟩
      have hz_symm : h.iso.symm z ∈ P.carrier :=
        ((h⁻¹ : PolytopeSymmetry P).mem_carrier_iff z).mpr hz
      have hle := hw_mem.2 (h.iso.symm z) hz_symm
      have hdiff : ℓ' z - ℓ' (h.iso w) = ℓ (h.iso.symm z) - ℓ w := by
        dsimp only [ℓ']
        simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
        rw [← map_sub ℓ, ← map_sub ℓ, ← map_sub h.iso.symm.linear.toLinearMap]
        congr 1
        have hlin := h.iso.symm.toAffineEquiv.toAffineMap.linear_apply_vsub z (h.iso w)
        change (h.iso.symm.linear.toLinearMap) (z - h.iso w) = h.iso.symm z - h.iso.symm (h.iso w)
          at hlin
        rw [h.iso.symm_apply_apply] at hlin
        exact hlin
      linarith
    · rintro ⟨hyP, hmax⟩
      have hy_symm_P : h.iso.symm y ∈ P.carrier :=
        ((h⁻¹ : PolytopeSymmetry P).mem_carrier_iff y).mpr hyP
      have hmem_ab : h.iso.symm y ∈ segment ℝ a.1 b.1 := by
        rw [hℓ]
        refine ⟨hy_symm_P, fun z hz ↦ ?_⟩
        have hz_img : h.iso z ∈ P.carrier := (h.mem_carrier_iff z).mpr hz
        have hle := hmax (h.iso z) hz_img
        have hdiff : ℓ' (h.iso z) - ℓ' y = ℓ z - ℓ (h.iso.symm y) := by
          dsimp only [ℓ']
          simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap']
          rw [← map_sub ℓ, ← map_sub ℓ, ← map_sub h.iso.symm.linear.toLinearMap]
          congr 1
          have hlin := h.iso.symm.toAffineEquiv.toAffineMap.linear_apply_vsub (h.iso z) y
          change (h.iso.symm.linear.toLinearMap) (h.iso z - y) =
            h.iso.symm (h.iso z) - h.iso.symm y at hlin
          rw [h.iso.symm_apply_apply] at hlin
          exact hlin
        linarith
      obtain ⟨c₁, c₂, hc₁, hc₂, hsum, heq_symm⟩ := hmem_ab
      refine ⟨c₁, c₂, hc₁, hc₂, hsum, ?_⟩
      have hc₁_eq : c₁ = 1 - c₂ := by linarith
      subst hc₁_eq
      have hmap := h.iso.toAffineEquiv.toAffineMap.apply_lineMap a.1 b.1 c₂
      simp only [AffineMap.lineMap_apply_module] at hmap
      have h1 : h.iso ((1 - c₂) • a.1 + c₂ • b.1) = y := by
        rw [heq_symm, h.iso.apply_symm_apply]
      exact hmap.symm.trans h1
  refine ⟨fun h ↦ ?_, himp g⟩
  have h' := himp g⁻¹ h
  rw [toPerm_inv, toPerm_inv, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h'
  exact h'

end PolytopeSymmetry

section OrbitAveraging

variable {d : ℕ} (P : ConvexPolytope d)

/-- A polytope `P` is vertex-transitive under Euclidean symmetries if `PolytopeSymmetry P` acts
transitively on `P.Vertex`. -/
def IsVertexTransitivePolytope : Prop :=
  ∀ u v : P.Vertex, ∃ g : PolytopeSymmetry P, g.toPerm u = v

/-- Pushforward barycentric weight $m_{\mathrm{bar}}^{g\mathcal{T}}(\{v\}) =
m_{\mathrm{bar}}^{\mathcal{T}}(\{g^{-1} v\})$. -/
def pushedBaryWeight (T : PullingTriangulation P) (g : PolytopeSymmetry P) (v : P.Vertex) : ℝ :=
  T.baryWeight (g.toPerm.symm v)

/-- Pushforward routed conductance $c_{uv}^{g\mathcal{T}} = c_{g^{-1} u, g^{-1} v}^{\mathcal{T}}$.
-/
def pushedConductance (T : PullingTriangulation P) (g : PolytopeSymmetry P) (u v : P.Vertex) : ℝ :=
  routedConductance P T (g.toPerm.symm u) (g.toPerm.symm v)

/-- $\operatorname{Aut}(P)$-orbit-averaged vertex probability weight $\bar{m}_{\mathrm{bar}}$
(`AlexandrovSpectralPolytopes-2026.tex` L774). -/
def orbitAvgBaryWeight (T : PullingTriangulation P) (v : P.Vertex) : ℝ :=
  (Fintype.card (PolytopeSymmetry P) : ℝ)⁻¹ *
    ∑ g : PolytopeSymmetry P, pushedBaryWeight P T g v

/-- $\operatorname{Aut}(P)$-orbit-averaged edge conductances $\bar{c}_{uv}$
(`AlexandrovSpectralPolytopes-2026.tex` L776). -/
def orbitAvgConductance (T : PullingTriangulation P) (u v : P.Vertex) : ℝ :=
  (Fintype.card (PolytopeSymmetry P) : ℝ)⁻¹ *
    ∑ g : PolytopeSymmetry P, pushedConductance P T g u v

/-- Symmetry distortion ratio $\rho_{\mathrm{sym}} := \max_{g \in \operatorname{Aut}(P),\, v \in V}
\bar{m}_{\mathrm{bar}}(\{v\}) / m_{\mathrm{bar}}^{g\mathcal{T}}(\{v\}) \ge 1$
(`AlexandrovSpectralPolytopes-2026.tex` L778). -/
def orbitSymmetryRatio (T : PullingTriangulation P) : ℝ :=
  (Finset.univ : Finset (PolytopeSymmetry P × P.Vertex)).sup' Finset.univ_nonempty
    (fun q ↦ orbitAvgBaryWeight P T q.2 / pushedBaryWeight P T q.1 q.2)

theorem orbitAvgBaryWeight_pos (T : PullingTriangulation P) (v : P.Vertex) :
    0 < orbitAvgBaryWeight P T v := by
  have hcard_pos : 0 < (Fintype.card (PolytopeSymmetry P) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  unfold orbitAvgBaryWeight pushedBaryWeight
  refine mul_pos (inv_pos.mpr hcard_pos) ?_
  have h1 : 0 < T.baryWeight ((1 : PolytopeSymmetry P).toPerm.symm v) := T.baryWeight_pos _
  exact lt_of_lt_of_le h1
    (Finset.single_le_sum (f := fun g : PolytopeSymmetry P ↦ T.baryWeight (g.toPerm.symm v))
      (fun g _ ↦ (T.baryWeight_pos (g.toPerm.symm v)).le)
      (Finset.mem_univ (1 : PolytopeSymmetry P)))

theorem sum_orbitAvgBaryWeight_eq_one (T : PullingTriangulation P) :
    ∑ v : P.Vertex, orbitAvgBaryWeight P T v = 1 := by
  have hcard_pos : 0 < (Fintype.card (PolytopeSymmetry P) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  unfold orbitAvgBaryWeight pushedBaryWeight
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hg_sum : ∀ g : PolytopeSymmetry P,
      ∑ v : P.Vertex, T.baryWeight (g.toPerm.symm v) = 1 :=
    fun g ↦ (Equiv.sum_comp g.toPerm.symm T.baryWeight).trans T.sum_baryWeight_eq_one
  simp_rw [hg_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ hcard_pos.ne'

theorem orbitAvgConductance_symm (T : PullingTriangulation P) (u v : P.Vertex) :
    orbitAvgConductance P T u v = orbitAvgConductance P T v u := by
  unfold orbitAvgConductance pushedConductance
  congr 1
  exact Finset.sum_congr rfl fun g _ ↦ routedConductance_symm P T _ _

theorem orbitAvgConductance_pos (T : PullingTriangulation P) {u v : P.Vertex}
    (hadj : P.oneSkeleton.Adj u v) :
    0 < orbitAvgConductance P T u v := by
  have hcard_pos : 0 < (Fintype.card (PolytopeSymmetry P) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  unfold orbitAvgConductance pushedConductance
  refine mul_pos (inv_pos.mpr hcard_pos) ?_
  have hadj1 : P.oneSkeleton.Adj ((1 : PolytopeSymmetry P).toPerm.symm u)
      ((1 : PolytopeSymmetry P).toPerm.symm v) := hadj
  have h1 := routedConductance_pos P T hadj1
  exact lt_of_lt_of_le h1
    (Finset.single_le_sum
      (f := fun g : PolytopeSymmetry P ↦ routedConductance P T (g.toPerm.symm u) (g.toPerm.symm v))
      (fun g _ ↦ routedConductance_nonneg P T _ _)
      (Finset.mem_univ (1 : PolytopeSymmetry P)))

theorem orbitAvgConductance_nonneg (T : PullingTriangulation P) (u v : P.Vertex) :
    0 ≤ orbitAvgConductance P T u v := by
  unfold orbitAvgConductance pushedConductance
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun g _ ↦ routedConductance_nonneg P T _ _)

theorem one_le_orbitSymmetryRatio (T : PullingTriangulation P) :
    1 ≤ orbitSymmetryRatio P T := by
  -- Since `∑ v, orbitAvgBaryWeight v = 1 = ∑ v, pushedBaryWeight 1 v`, some `v` has
  -- `pushedBaryWeight 1 v ≤ orbitAvgBaryWeight v`!
  by_contra hlt
  push Not at hlt
  have hall_lt : ∀ v : P.Vertex,
      orbitAvgBaryWeight P T v < pushedBaryWeight P T 1 v := by
    intro v
    have hle : orbitAvgBaryWeight P T v / pushedBaryWeight P T 1 v ≤ orbitSymmetryRatio P T :=
      Finset.le_sup'
        (f := fun q : PolytopeSymmetry P × P.Vertex ↦
          orbitAvgBaryWeight P T q.2 / pushedBaryWeight P T q.1 q.2)
        (Finset.mem_univ (1, v))
    have hdiv_lt : orbitAvgBaryWeight P T v / pushedBaryWeight P T 1 v < 1 :=
      lt_of_le_of_lt hle hlt
    exact (div_lt_one (T.baryWeight_pos _)).mp hdiv_lt
  have hsum_lt : ∑ v : P.Vertex, orbitAvgBaryWeight P T v <
      ∑ v : P.Vertex, pushedBaryWeight P T 1 v :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun v _ ↦ hall_lt v
  have hsum1 : ∑ v : P.Vertex, pushedBaryWeight P T 1 v = 1 := T.sum_baryWeight_eq_one
  rw [sum_orbitAvgBaryWeight_eq_one P T, hsum1] at hsum_lt
  exact lt_irrefl 1 hsum_lt

/-- **Remark `rem:orbit-averaging-pulling` (Symmetry Preservation by Orbit Averaging,
`AlexandrovSpectralPolytopes-2026.tex` L770–779)**:
1. $\bar{m}_{\mathrm{bar}}$ and $\bar{c}$ are $\operatorname{Aut}(P)$-invariant, with
   $\bar{c}_{uv} > 0$ on $E(P)$ and $\rho_{\mathrm{sym}} \ge 1$;
2. $\lambda_1(G(P), \bar{c}, \bar{m}_{\mathrm{bar}}) \ge \frac{\pi^2}{\rho_{\mathrm{sym}} (d + 1)
   D_{\partial P}^2}$;
3. if `IsVertexTransitivePolytope P`, then $\bar{m}_{\mathrm{bar}}(\{v\}) = |V(P)|^{-1}$ for every
   $v \in V(P)$, and whenever `T.baryWeight` is uniform, $\rho_{\mathrm{sym}} = 1$. -/
theorem rem_orbit_averaging_pulling (T : PullingTriangulation P) :
    (∀ (h : PolytopeSymmetry P) (v : P.Vertex),
      orbitAvgBaryWeight P T (h.toPerm v) = orbitAvgBaryWeight P T v) ∧
    (∀ (h : PolytopeSymmetry P) (u v : P.Vertex),
      orbitAvgConductance P T (h.toPerm u) (h.toPerm v) = orbitAvgConductance P T u v) ∧
    1 ≤ orbitSymmetryRatio P T ∧
    Real.pi ^ 2 / (orbitSymmetryRatio P T * ((d : ℝ) + 1) * (boundaryDiam P) ^ 2) ≤
      graphSpectralGap P (orbitAvgConductance P T) (orbitAvgBaryWeight P T) ∧
    (IsVertexTransitivePolytope P →
      ∀ v : P.Vertex, orbitAvgBaryWeight P T v = (Fintype.card P.Vertex : ℝ)⁻¹) ∧
    ((∀ u v : P.Vertex, T.baryWeight u = T.baryWeight v) → orbitSymmetryRatio P T = 1) := by
  have hcard_G_pos : 0 < (Fintype.card (PolytopeSymmetry P) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hinv_m : ∀ (h : PolytopeSymmetry P) (v : P.Vertex),
      orbitAvgBaryWeight P T (h.toPerm v) = orbitAvgBaryWeight P T v := by
    intro h v
    unfold orbitAvgBaryWeight pushedBaryWeight
    congr 1
    -- Reindex `g ↦ h * g` (`(h * g)⁻¹ (h v) = g⁻¹ v`):
    refine (Equiv.sum_comp (Equiv.mulLeft h)
      (fun g : PolytopeSymmetry P ↦ T.baryWeight (g.toPerm.symm (h.toPerm v)))).symm.trans ?_
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    change T.baryWeight ((h * g).toPerm.symm (h.toPerm v)) = T.baryWeight (g.toPerm.symm v)
    have heq : (h * g).toPerm.symm (h.toPerm v) = g.toPerm.symm v := by
      apply (h * g).toPerm.injective
      rw [Equiv.apply_symm_apply, PolytopeSymmetry.toPerm_mul, Equiv.apply_symm_apply]
    rw [heq]
  have hinv_c : ∀ (h : PolytopeSymmetry P) (u v : P.Vertex),
      orbitAvgConductance P T (h.toPerm u) (h.toPerm v) = orbitAvgConductance P T u v := by
    intro h u v
    unfold orbitAvgConductance pushedConductance
    congr 1
    refine (Equiv.sum_comp (Equiv.mulLeft h)
      (fun g : PolytopeSymmetry P ↦
        routedConductance P T (g.toPerm.symm (h.toPerm u))
          (g.toPerm.symm (h.toPerm v)))).symm.trans ?_
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    change routedConductance P T ((h * g).toPerm.symm (h.toPerm u))
        ((h * g).toPerm.symm (h.toPerm v)) =
      routedConductance P T (g.toPerm.symm u) (g.toPerm.symm v)
    have hequ : (h * g).toPerm.symm (h.toPerm u) = g.toPerm.symm u := by
      apply (h * g).toPerm.injective
      rw [Equiv.apply_symm_apply, PolytopeSymmetry.toPerm_mul, Equiv.apply_symm_apply]
    have heqv : (h * g).toPerm.symm (h.toPerm v) = g.toPerm.symm v := by
      apply (h * g).toPerm.injective
      rw [Equiv.apply_symm_apply, PolytopeSymmetry.toPerm_mul, Equiv.apply_symm_apply]
    rw [hequ, heqv]
  have hρ_ge1 : 1 ≤ orbitSymmetryRatio P T := one_le_orbitSymmetryRatio P T
  refine ⟨hinv_m, hinv_c, hρ_ge1, ?_, ?_, ?_⟩
  · -- Spectral gap bound via `orbit_avg_rho_sym_bound`:
    have hne := graphRayleighSet_nonempty P T.one_le_dim (orbitAvgConductance P T)
      (orbitAvgBaryWeight_pos P T) (sum_orbitAvgBaryWeight_eq_one P T)
    refine le_csInf hne ?_
    rintro q ⟨f, hvar_pos, rfl⟩
    set ρ := orbitSymmetryRatio P T
    have hρ_pos : 0 < ρ := lt_of_lt_of_le one_pos hρ_ge1
    -- Bound `discreteVar` under `orbitAvgBaryWeight` by `ρ * discreteVar (pushedBaryWeight g)`:
    have hvar_g : ∀ g : PolytopeSymmetry P,
        discreteVar P (orbitAvgBaryWeight P T) f / ρ ≤
          discreteVar P (pushedBaryWeight P T g) f := by
      intro g
      set a_g := discreteMean P (pushedBaryWeight P T g) f
      have h1 : discreteVar P (orbitAvgBaryWeight P T) f ≤
          ∑ v : P.Vertex, (f v - a_g) ^ 2 * orbitAvgBaryWeight P T v :=
        discreteVar_le_sum_sub_sq P (sum_orbitAvgBaryWeight_eq_one P T) f a_g
      have h2 : ∑ v : P.Vertex, (f v - a_g) ^ 2 * orbitAvgBaryWeight P T v ≤
          ρ * discreteVar P (pushedBaryWeight P T g) f := by
        unfold discreteVar
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun v _ ↦ ?_
        have hmv : orbitAvgBaryWeight P T v ≤ ρ * pushedBaryWeight P T g v := by
          have hsup : orbitAvgBaryWeight P T v / pushedBaryWeight P T g v ≤ ρ :=
            Finset.le_sup'
              (f := fun p : PolytopeSymmetry P × P.Vertex ↦
                orbitAvgBaryWeight P T p.2 / pushedBaryWeight P T p.1 p.2)
              (Finset.mem_univ (g, v))
          exact (div_le_iff₀ (T.baryWeight_pos _)).mp hsup
        calc (f v - a_g) ^ 2 * orbitAvgBaryWeight P T v
            ≤ (f v - a_g) ^ 2 * (ρ * pushedBaryWeight P T g v) :=
              mul_le_mul_of_nonneg_left hmv (sq_nonneg _)
          _ = ρ * ((f v - a_g) ^ 2 * pushedBaryWeight P T g v) := by ring
      exact orbit_avg_rho_sym_bound hρ_ge1 (h1.trans h2)
    -- Push `f` back by `g` (`f ∘ g.toPerm`) to relate `(pushedConductance g, pushedBaryWeight g)`
    -- to `(routedConductance P T, T.baryWeight)`:
    have hdir_g : ∀ g : PolytopeSymmetry P,
        (Real.pi ^ 2 / (((d : ℝ) + 1) * (boundaryDiam P) ^ 2)) *
            (discreteVar P (orbitAvgBaryWeight P T) f / ρ) ≤
          graphDirichletForm P (pushedConductance P T g) f := by
      intro g
      let f_g : P.Vertex → ℝ := fun u ↦ f (g.toPerm u)
      have hmean_eq : discreteMean P (pushedBaryWeight P T g) f = T.baryMean f_g := by
        unfold discreteMean pushedBaryWeight IntrinsicDeltaComplex.baryMean
        refine (Equiv.sum_comp g.toPerm (fun v ↦ f v *
          T.baryWeight (g.toPerm.symm v))).symm.trans ?_
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Equiv.symm_apply_apply]
      have hvar_eq : discreteVar P (pushedBaryWeight P T g) f = T.baryVar f_g := by
        unfold discreteVar IntrinsicDeltaComplex.baryVar
        rw [hmean_eq]
        unfold pushedBaryWeight
        refine (Equiv.sum_comp g.toPerm (fun v ↦ (f v - T.baryMean f_g) ^ 2 *
          T.baryWeight (g.toPerm.symm v))).symm.trans ?_
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Equiv.symm_apply_apply]
      have hdir_eq : graphDirichletForm P (pushedConductance P T g) f =
          graphDirichletForm P (routedConductance P T) f_g := by
        unfold graphDirichletForm pushedConductance
        congr 1
        refine (Equiv.sum_comp g.toPerm (fun u ↦ ∑ b ∈ P.oneSkeleton.neighborFinset u,
          routedConductance P T (g.toPerm.symm u) (g.toPerm.symm b) *
            (f u - f b) ^ 2)).symm.trans ?_
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Equiv.symm_apply_apply]
        refine Finset.sum_bij (fun b _ ↦ g.toPerm.symm b)
          (fun b hb ↦ by
            have hadj := (P.oneSkeleton.mem_neighborFinset (g.toPerm u) b).mp hb
            have hadj_ub : P.oneSkeleton.Adj u (g.toPerm.symm b) :=
              (g.toPerm_adj_iff u (g.toPerm.symm b)).mp
                (by simpa only [Equiv.apply_symm_apply] using hadj)
            exact (P.oneSkeleton.mem_neighborFinset u (g.toPerm.symm b)).mpr hadj_ub)
          (fun _ _ _ _ h ↦ g.toPerm.symm.injective h)
          (fun w hw ↦ ⟨g.toPerm w, (P.oneSkeleton.mem_neighborFinset (g.toPerm u) (g.toPerm w)).mpr
            ((g.toPerm_adj_iff u w).mpr ((P.oneSkeleton.mem_neighborFinset u w).mp hw)),
            Equiv.symm_apply_apply _ _⟩)
          (fun b _ ↦ by dsimp only [f_g]; rw [Equiv.apply_symm_apply])
      have hgap_le := graphSpectralGap_mul_var_le P
        (fun a b _ ↦ routedConductance_nonneg P T a b) T.baryWeight_pos f_g
      have hpi_le := graphSpectralGap_routed_ge_pi_sq P T
      have hpi_pos : 0 ≤ Real.pi ^ 2 / (((d : ℝ) + 1) * (boundaryDiam P) ^ 2) := by
        have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast T.three_le_dim
        have hD_pos : 0 < boundaryDiam P := boundaryDiam_pos P T.two_le_dim
        positivity
      calc (Real.pi ^ 2 / (((d : ℝ) + 1) * (boundaryDiam P) ^ 2)) *
            (discreteVar P (orbitAvgBaryWeight P T) f / ρ)
          ≤ (Real.pi ^ 2 / (((d : ℝ) + 1) * (boundaryDiam P) ^ 2)) *
              discreteVar P (pushedBaryWeight P T g) f :=
            mul_le_mul_of_nonneg_left (hvar_g g) hpi_pos
        _ ≤ graphSpectralGap P (routedConductance P T) T.baryWeight *
              discreteVar P T.baryWeight f_g := by
            rw [hvar_eq]
            exact mul_le_mul_of_nonneg_right hpi_le
              (Finset.sum_nonneg fun v _ ↦ mul_nonneg (sq_nonneg _) (T.baryWeight_pos v).le)
        _ ≤ graphDirichletForm P (routedConductance P T) f_g := hgap_le
        _ = graphDirichletForm P (pushedConductance P T g) f := hdir_eq.symm
    -- Average `hdir_g` over `g : PolytopeSymmetry P`:
    have hdir_avg : graphDirichletForm P (orbitAvgConductance P T) f =
        (Fintype.card (PolytopeSymmetry P) : ℝ)⁻¹ *
          ∑ g : PolytopeSymmetry P, graphDirichletForm P (pushedConductance P T g) f := by
      unfold graphDirichletForm orbitAvgConductance
      simp_rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      conv_lhs =>
        rw [Finset.sum_congr rfl fun u _ ↦ Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun u _ ↦
        Finset.sum_congr rfl fun v _ ↦ by ring
    have hsum_ineq : (Real.pi ^ 2 / (((d : ℝ) + 1) * (boundaryDiam P) ^ 2)) *
          (discreteVar P (orbitAvgBaryWeight P T) f / ρ) ≤
        graphDirichletForm P (orbitAvgConductance P T) f := by
      rw [hdir_avg]
      calc (Real.pi ^ 2 / (((d : ℝ) + 1) * (boundaryDiam P) ^ 2)) *
            (discreteVar P (orbitAvgBaryWeight P T) f / ρ)
          = (Fintype.card (PolytopeSymmetry P) : ℝ)⁻¹ *
              ∑ _g : PolytopeSymmetry P,
                (Real.pi ^ 2 / (((d : ℝ) + 1) * (boundaryDiam P) ^ 2)) *
                  (discreteVar P (orbitAvgBaryWeight P T) f / ρ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ hcard_G_pos.ne', one_mul]
        _ ≤ (Fintype.card (PolytopeSymmetry P) : ℝ)⁻¹ *
              ∑ g : PolytopeSymmetry P, graphDirichletForm P (pushedConductance P T g) f :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ hdir_g g)
              (inv_nonneg.mpr hcard_G_pos.le)
    rw [le_div_iff₀ hvar_pos]
    have hd1_pos : 0 < (d : ℝ) + 1 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast T.three_le_dim
      linarith
    have hD_pos : 0 < boundaryDiam P := boundaryDiam_pos P T.two_le_dim
    have hrew : (Real.pi ^ 2 / (ρ * ((d : ℝ) + 1) * (boundaryDiam P) ^ 2)) *
          discreteVar P (orbitAvgBaryWeight P T) f =
        (Real.pi ^ 2 / (((d : ℝ) + 1) * (boundaryDiam P) ^ 2)) *
          (discreteVar P (orbitAvgBaryWeight P T) f / ρ) := by
      field_simp [hρ_pos.ne', hd1_pos.ne', hD_pos.ne']
    exact hrew ▸ hsum_ineq
  · -- Vertex-transitive uniformity:
    intro hvt v
    have hconst : ∀ u : P.Vertex, orbitAvgBaryWeight P T u = orbitAvgBaryWeight P T v := by
      intro u
      obtain ⟨g, hgu⟩ := hvt v u
      rw [← hgu, hinv_m g v]
    have hsum := sum_orbitAvgBaryWeight_eq_one P T
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    have hV_pos : 0 < (Fintype.card P.Vertex : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    exact eq_inv_of_mul_eq_one_right hsum
  · -- Uniform `T.baryWeight` implies `orbitSymmetryRatio = 1`:
    intro hunif
    apply le_antisymm _ hρ_ge1
    unfold orbitSymmetryRatio
    rw [Finset.sup'_le_iff]
    intro q _
    have hpush_eq : ∀ g : PolytopeSymmetry P,
        pushedBaryWeight P T g q.2 = T.baryWeight q.2 :=
      fun g ↦ hunif _ _
    have havg_eq : orbitAvgBaryWeight P T q.2 = T.baryWeight q.2 := by
      unfold orbitAvgBaryWeight
      simp_rw [hpush_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hcard_G_pos.ne', one_mul]
    rw [havg_eq, hpush_eq q.1, div_self (T.baryWeight_pos q.2).ne']

end OrbitAveraging

/-! ### 4. Facet-Subdividing Refinements & `prop_spectral_convergence` Part (1) -/

/-- Minimum Euclidean edge length $\ell_{\min}(\sigma) := \min_{i \neq j} \|v_i - v_j\|_2 > 0$ of a
non-degenerate $(d - 1)$-simplex `σ : EuclideanSimplex d` (`2 ≤ d`). -/
def minSimplexEdge {d : ℕ} (σ : EuclideanSimplex d) (hd : 2 ≤ d) : ℝ :=
  ((Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 ≠ p.2)).inf'
    (by
      let i₀ : Fin d := ⟨0, by omega⟩
      let i₁ : Fin d := ⟨1, by omega⟩
      refine ⟨(i₀, i₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro h; exact absurd (congrArg Fin.val h) (by norm_num))
    (fun p ↦ ‖σ.vertex p.1 - σ.vertex p.2‖)

theorem minSimplexEdge_pos_of_polytope {d : ℕ} (_P : ConvexPolytope d)
    (σ : EuclideanSimplex d) (hd : 2 ≤ d) :
    0 < minSimplexEdge σ hd := by
  unfold minSimplexEdge
  rw [Finset.lt_inf'_iff]
  intro p hp
  have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
  exact norm_pos_iff.mpr (sub_ne_zero.mpr (σ.vertex_injective.ne hne))

theorem minSimplexEdge_le_norm_vertex_sub {d : ℕ} (_P : ConvexPolytope d)
    (σ : EuclideanSimplex d) (hd : 2 ≤ d) {i j : Fin d} (hij : i ≠ j) :
    minSimplexEdge σ hd ≤ ‖σ.vertex i - σ.vertex j‖ := by
  unfold minSimplexEdge
  exact Finset.inf'_le (fun p : Fin d × Fin d ↦ ‖σ.vertex p.1 - σ.vertex p.2‖)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, j), hij⟩)

theorem minSimplexEdge_le_maxSimplexEdge_of_polytope {d : ℕ} (P : ConvexPolytope d)
    (σ : EuclideanSimplex d) (hd : 2 ≤ d) :
    minSimplexEdge σ hd ≤ maxSimplexEdge σ := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := fun h ↦ absurd (congrArg Fin.val h) (by norm_num)
  exact (minSimplexEdge_le_norm_vertex_sub P σ hd hne).trans
    (norm_vertex_sub_le_maxSimplexEdge σ i₀ i₁)

/-- Quantitative near-regularity stiffness perturbation (`AlexandrovSpectralPolytopes-2026.tex`
L757, L765): if every edge of `σ : EuclideanSimplex d` (`3 ≤ d`) satisfies
$(1 - \eta)\,L \le \|v_i - v_j\|_2 \le L$ with $0 \le \eta \le \frac{1}{8 d^2}$, then for every
$g : \mathrm{Fin}\,d \to \mathbb{R}$,
$$(1 - 8 d^2 \eta)\,\mathcal{Q}_{\mathrm{reg}}(\sigma, g) \le \|\nabla \tilde{g}\|_2^2 \le
  (1 + 8 d^2 \eta)\,\mathcal{Q}_{\mathrm{reg}}(\sigma, g),$$
where $\mathcal{Q}_{\mathrm{reg}}(\sigma, g) := \frac{1}{d(d - 1)}
(\sum_{r=0}^{d-1} a_r(\sigma)^{-2}) \sum_{i < j} (g_i - g_j)^2$. -/
theorem near_regular_simplex_stiffness_bounds {d : ℕ} (_P : ConvexPolytope d) (hd : 3 ≤ d)
    (σ : EuclideanSimplex d) {η : ℝ} (hη0 : 0 ≤ η) (hη_hi : 8 * (d : ℝ) ^ 2 * η ≤ 1 / 2)
    (h_edge : ∀ {i j : Fin d}, i ≠ j → (1 - η) * maxSimplexEdge σ ≤ ‖σ.vertex i - σ.vertex j‖)
    (g : Fin d → ℝ) :
    let Q_reg : ℝ :=
      (1 / ((d : ℝ) * ((d : ℝ) - 1))) *
        (∑ r : Fin d, (simplexAltitude σ r)⁻¹ ^ 2) *
        ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·), (g i - g j) ^ 2
    (1 - 8 * (d : ℝ) ^ 2 * η) * Q_reg ≤ ‖affineExtGrad σ g‖ ^ 2 ∧
      ‖affineExtGrad σ g‖ ^ 2 ≤ (1 + 8 * (d : ℝ) ^ 2 * η) * Q_reg := by
  intro Q_reg
  have hd2 : 2 ≤ d := by omega
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : 0 < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  set L := maxSimplexEdge σ
  have hL_pos : 0 < L := maxSimplexEdge_pos σ hd2
  set i₀ : Fin d := ⟨0, by omega⟩
  -- Rescaled edge vectors `u i := L⁻¹ • (σ.vertex i - σ.vertex i₀)` and rescaled gradients
  -- `p i := L • baryGrad σ i`:
  let u : Fin d → Euc (d - 1) := fun i ↦ L⁻¹ • (σ.vertex i - σ.vertex i₀)
  let p : Fin d → Euc (d - 1) := fun i ↦ L • baryGrad σ i
  have hp_sum : ∑ i : Fin d, p i = 0 := by
    dsimp only [p]
    rw [← Finset.smul_sum, sum_baryGrad_eq_zero σ, smul_zero]
  have hp_biorth : ∀ i j : Fin d, j ≠ i₀ →
      ⟪p i, u j⟫ = (if i = j then 1 else 0) - (if i = i₀ then 1 else 0) := by
    intro i j _
    dsimp only [p, u]
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      mul_inv_cancel₀ hL_pos.ne', one_mul, ← baryCoord_sub_eq_inner σ i,
      baryCoord_vertex σ i j, baryCoord_vertex σ i i₀]
  -- Every vector `w : Euc (d - 1)` expands as `∑_{j ≠ i₀} ⟪p j, w⟫ • u j`:
  have hw_expand : ∀ w : Euc (d - 1),
      w = ∑ j ∈ Finset.univ.erase i₀, ⟪p j, w⟫ • u j := by
    intro w
    -- Check `x := σ.vertex i₀ + L • w`: `x - σ.vertex i₀ = ∑_{j} baryCoord j x • (vertex j - v₀)`
    have hbary := sum_baryCoord_smul_vertex σ (σ.vertex i₀ + L • w)
    have hsum1 := sum_baryCoord_eq_one σ (σ.vertex i₀ + L • w)
    have hsub : L • w =
        ∑ j : Fin d,
          (baryCoord σ j (σ.vertex i₀ + L • w) - if j = i₀ then 1 else 0) •
            (σ.vertex j - σ.vertex i₀) := by
      have hv0 : ∑ j : Fin d,
          baryCoord σ j (σ.vertex i₀ + L • w) • σ.vertex i₀ = σ.vertex i₀ := by
        rw [← Finset.sum_smul, hsum1, one_smul]
      calc L • w = (σ.vertex i₀ + L • w) - σ.vertex i₀ := (add_sub_cancel_left _ _).symm
        _ = (∑ j : Fin d, baryCoord σ j (σ.vertex i₀ + L • w) • σ.vertex j) -
              ∑ j : Fin d, baryCoord σ j (σ.vertex i₀ + L • w) • σ.vertex i₀ := by
              rw [hbary, hv0]
        _ = ∑ j : Fin d,
              baryCoord σ j (σ.vertex i₀ + L • w) • (σ.vertex j - σ.vertex i₀) := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
        _ = ∑ j : Fin d,
              (baryCoord σ j (σ.vertex i₀ + L • w) - if j = i₀ then 1 else 0) •
                (σ.vertex j - σ.vertex i₀) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              by_cases hj : j = i₀
              · subst hj; simp
              · simp [hj]
    have hcoeff : ∀ j ∈ Finset.univ.erase i₀,
        baryCoord σ j (σ.vertex i₀ + L • w) - (if j = i₀ then 1 else 0) = ⟪p j, w⟫ := by
      intro j hj
      have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      simp only [hj_ne, ↓reduceIte, sub_zero]
      have h1 := baryCoord_sub_eq_inner σ j (σ.vertex i₀ + L • w) (σ.vertex i₀)
      rw [baryCoord_vertex_ne σ hj_ne, sub_zero, add_sub_cancel_left, inner_smul_right] at h1
      dsimp only [p]
      rw [real_inner_smul_left]
      exact h1
    have hsub_erase : L • w =
        ∑ j ∈ Finset.univ.erase i₀, ⟪p j, w⟫ • (σ.vertex j - σ.vertex i₀) := by
      rw [hsub, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), sub_self, smul_zero, zero_add]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hcoeff j hj]
    calc w = L⁻¹ • (L • w) := by rw [smul_smul, inv_mul_cancel₀ hL_pos.ne', one_smul]
      _ = ∑ j ∈ Finset.univ.erase i₀, ⟪p j, w⟫ • u j := by
          rw [hsub_erase, Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [u]
          rw [smul_comm]
  -- Entrywise Gram error `|⟪u i, u j⟫ - G₀ i j| ≤ 2 * η` for `i, j ∈ erase i₀`:
  have hη_le1 : η ≤ 1 := by
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  have hu_norm_sq : ∀ i ∈ Finset.univ.erase i₀,
      1 - 2 * η ≤ ‖u i‖ ^ 2 ∧ ‖u i‖ ^ 2 ≤ 1 := by
    intro i hi
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    have hlo : (1 - η) * L ≤ ‖σ.vertex i - σ.vertex i₀‖ := h_edge hne
    have hhi : ‖σ.vertex i - σ.vertex i₀‖ ≤ L := norm_vertex_sub_le_maxSimplexEdge σ i i₀
    have hun : ‖u i‖ = L⁻¹ * ‖σ.vertex i - σ.vertex i₀‖ := by
      dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL_pos)]
    have h1 : 1 - η ≤ ‖u i‖ := by
      rw [hun]; calc 1 - η = L⁻¹ * ((1 - η) * L) := by field_simp [hL_pos.ne']
        _ ≤ L⁻¹ * ‖σ.vertex i - σ.vertex i₀‖ :=
          mul_le_mul_of_nonneg_left hlo (inv_pos.mpr hL_pos).le
    have h2 : ‖u i‖ ≤ 1 := by
      rw [hun]; calc L⁻¹ * ‖σ.vertex i - σ.vertex i₀‖ ≤ L⁻¹ * L :=
          mul_le_mul_of_nonneg_left hhi (inv_pos.mpr hL_pos).le
        _ = 1 := inv_mul_cancel₀ hL_pos.ne'
    refine ⟨?_, ?_⟩
    · calc 1 - 2 * η ≤ (1 - η) ^ 2 := by nlinarith [sq_nonneg η]
        _ ≤ ‖u i‖ ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    · calc ‖u i‖ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ = 1 := one_pow 2
  have hu_diff_sq : ∀ i ∈ Finset.univ.erase i₀, ∀ j ∈ Finset.univ.erase i₀, i ≠ j →
      1 - 2 * η ≤ ‖u i - u j‖ ^ 2 ∧ ‖u i - u j‖ ^ 2 ≤ 1 := by
    intro i _ j _ hij
    have hlo : (1 - η) * L ≤ ‖σ.vertex i - σ.vertex j‖ := h_edge hij
    have hhi : ‖σ.vertex i - σ.vertex j‖ ≤ L := norm_vertex_sub_le_maxSimplexEdge σ i j
    have hun : ‖u i - u j‖ = L⁻¹ * ‖σ.vertex i - σ.vertex j‖ := by
      dsimp only [u]
      rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hL_pos)]
    have h1 : 1 - η ≤ ‖u i - u j‖ := by
      rw [hun]; calc 1 - η = L⁻¹ * ((1 - η) * L) := by field_simp [hL_pos.ne']
        _ ≤ L⁻¹ * ‖σ.vertex i - σ.vertex j‖ :=
          mul_le_mul_of_nonneg_left hlo (inv_pos.mpr hL_pos).le
    have h2 : ‖u i - u j‖ ≤ 1 := by
      rw [hun]; calc L⁻¹ * ‖σ.vertex i - σ.vertex j‖ ≤ L⁻¹ * L :=
          mul_le_mul_of_nonneg_left hhi (inv_pos.mpr hL_pos).le
        _ = 1 := inv_mul_cancel₀ hL_pos.ne'
    exact ⟨(by nlinarith [sq_nonneg η] : 1 - 2 * η ≤ (1 - η) ^ 2).trans
      (pow_le_pow_left₀ (by linarith) h1 2),
      (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq (one_pow 2)⟩
  have hgram_err : ∀ i ∈ Finset.univ.erase i₀, ∀ j ∈ Finset.univ.erase i₀,
      |⟪u i, u j⟫ - (if i = j then (1 : ℝ) else 1 / 2)| ≤ 2 * η := by
    intro i hi j hj
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, real_inner_self_eq_norm_sq]
      obtain ⟨h1, h2⟩ := hu_norm_sq i hi
      rw [abs_le]; constructor <;> linarith
    · simp only [hij, ↓reduceIte]
      have hpol : 2 * ⟪u i, u j⟫ = ‖u i‖ ^ 2 + ‖u j‖ ^ 2 - ‖u i - u j‖ ^ 2 := by
        rw [norm_sub_sq_real]; ring
      obtain ⟨hi1, hi2⟩ := hu_norm_sq i hi
      obtain ⟨hj1, hj2⟩ := hu_norm_sq j hj
      obtain ⟨hd_1, hd_2⟩ := hu_diff_sq i hi j hj hij
      rw [abs_le]; constructor <;> linarith
  -- Quadratic form comparison `(1 - δ) * (1/2) * ∑_k ⟪p k, w⟫^2 ≤ ‖w‖^2 ≤ (1 + δ) * ...`:
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set δ : ℝ := 4 * (d : ℝ) * η
  have hδ_nn : 0 ≤ δ := by positivity
  have hδ_le_half : δ ≤ 1 / 2 := by
    dsimp only [δ]
    nlinarith
  have hframe_w : ∀ w : Euc (d - 1),
      (1 - δ) * ((1 / 2 : ℝ) * ∑ k : Fin d, ⟪p k, w⟫ ^ 2) ≤ ‖w‖ ^ 2 ∧
        ‖w‖ ^ 2 ≤ (1 + δ) * ((1 / 2 : ℝ) * ∑ k : Fin d, ⟪p k, w⟫ ^ 2) := by
    intro w
    let c : Fin d → ℝ := fun k ↦ ⟪p k, w⟫
    have hc0 : c i₀ = -∑ j ∈ Finset.univ.erase i₀, c j := by
      have h0 : ∑ k : Fin d, c k = 0 := by
        dsimp only [c]
        rw [← sum_inner, hp_sum, inner_zero_left]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at h0
      linarith
    have hQ0 : ∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ Finset.univ.erase i₀,
          c i * c j * (if i = j then (1 : ℝ) else 1 / 2) =
        (1 / 2 : ℝ) * ∑ k : Fin d, (c k) ^ 2 := by
      have hsplit : ∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ Finset.univ.erase i₀,
            c i * c j * (if i = j then (1 : ℝ) else 1 / 2) =
          (1 / 2 : ℝ) * (∑ i ∈ Finset.univ.erase i₀, (c i) ^ 2) +
            (1 / 2 : ℝ) * (∑ i ∈ Finset.univ.erase i₀, c i) ^ 2 := by
        rw [sq (∑ i ∈ Finset.univ.erase i₀, c i), Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [← Finset.add_sum_erase _ _ hi]
        conv_rhs =>
          arg 2
          rw [← Finset.add_sum_erase _ _ hi]
        have hrest : ∑ j ∈ (Finset.univ.erase i₀).erase i,
            c i * c j * (if i = j then (1 : ℝ) else 1 / 2) =
            ∑ j ∈ (Finset.univ.erase i₀).erase i, (1 / 2 : ℝ) * (c i * c j) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
          simp only [hne, ↓reduceIte]; ring
        rw [hrest]
        simp only [↓reduceIte]
        ring
      rw [hsplit, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hc0]
      ring
    have hw_sq : ‖w‖ ^ 2 =
        ∑ i ∈ Finset.univ.erase i₀, ∑ j ∈ Finset.univ.erase i₀, c i * c j * ⟪u i, u j⟫ := by
      conv_lhs => rw [← real_inner_self_eq_norm_sq, hw_expand w]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_left, real_inner_smul_right]
      dsimp only [c]
      ring
    have herr : |‖w‖ ^ 2 - (1 / 2 : ℝ) * ∑ k : Fin d, (c k) ^ 2| ≤
        δ * ((1 / 2 : ℝ) * ∑ k : Fin d, (c k) ^ 2) := by
      conv_lhs => rw [hw_sq, ← hQ0, ← Finset.sum_sub_distrib]
      calc |∑ i ∈ Finset.univ.erase i₀,
              (∑ j ∈ Finset.univ.erase i₀, c i * c j * ⟪u i, u j⟫ -
               ∑ j ∈ Finset.univ.erase i₀, c i * c j * (if i = j then 1 else 1 / 2))|
          ≤ ∑ i ∈ Finset.univ.erase i₀,
              |∑ j ∈ Finset.univ.erase i₀,
                c i * c j * (⟪u i, u j⟫ - if i = j then 1 else 1 / 2)| := by
            simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.univ.erase i₀,
              ∑ j ∈ Finset.univ.erase i₀, |c i| * |c j| * (2 * η) := by
            refine Finset.sum_le_sum fun i hi ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left (hgram_err i hi j hj)
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = (2 * η) * (∑ i ∈ Finset.univ.erase i₀, |c i|) ^ 2 := by
            have hinner_eq : ∀ i : Fin d,
                ∑ j ∈ Finset.univ.erase i₀, |c i| * |c j| * (2 * η) =
                  (2 * η) * (|c i| * ∑ j ∈ Finset.univ.erase i₀, |c j|) := fun i ↦ by
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
            simp_rw [hinner_eq, ← Finset.mul_sum, ← Finset.sum_mul, ← sq]
        _ ≤ (2 * η) * (((Finset.univ.erase i₀).card : ℝ) *
              ∑ i ∈ Finset.univ.erase i₀, |c i| ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i₀)
              (fun _ ↦ (1 : ℝ)) (fun i ↦ |c i|)
            simpa [one_pow, one_mul, Finset.sum_const, nsmul_eq_mul] using hcs
        _ ≤ δ * ((1 / 2 : ℝ) * ∑ k : Fin d, (c k) ^ 2) := by
            simp_rw [sq_abs]
            have hcard_d : ((Finset.univ.erase i₀).card : ℝ) ≤ (d : ℝ) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
                Fintype.card_fin, Nat.cast_sub (by omega)]
              linarith
            have hsum_sub : ∑ i ∈ Finset.univ.erase i₀, (c i) ^ 2 ≤ ∑ k : Fin d, (c k) ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
            have h1 : (2 * η) * (((Finset.univ.erase i₀).card : ℝ) *
                ∑ i ∈ Finset.univ.erase i₀, (c i) ^ 2) ≤
                (2 * η) * ((d : ℝ) * ∑ k : Fin d, (c k) ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hcard_d hsum_sub
                  (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hd_pos.le)
                (by positivity)
            dsimp only [δ]
            linarith
    obtain ⟨h_lo, h_hi⟩ := abs_le.mp herr
    constructor <;> linarith
  -- Step 1: Sum `hframe_w` over `EuclideanSpace.basisFun (Fin (d - 1)) ℝ` to relate
  -- `L^2 * ∑ a_k⁻¹^2` to `2 * (d - 1)`:
  let b_euc : OrthonormalBasis (Fin (d - 1)) ℝ (Euc (d - 1)) :=
    EuclideanSpace.basisFun (Fin (d - 1)) ℝ
  have htrace_norm : ∑ r : Fin (d - 1), ‖b_euc r‖ ^ 2 = (d : ℝ) - 1 := by
    have hr1 : ∀ r : Fin (d - 1), ‖b_euc r‖ ^ 2 = (1 : ℝ) := fun r ↦ by
      rw [b_euc.orthonormal.1 r, one_pow]
    simp_rw [hr1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_sub (by omega), Nat.cast_one]
  have htrace_p : ∑ r : Fin (d - 1), ∑ k : Fin d, ⟪p k, b_euc r⟫ ^ 2 =
      L ^ 2 * ∑ k : Fin d, (simplexAltitude σ k)⁻¹ ^ 2 := by
    rw [Finset.sum_comm]
    have hk_eq : ∀ k : Fin d,
        ∑ r : Fin (d - 1), ⟪p k, b_euc r⟫ ^ 2 = L ^ 2 * (simplexAltitude σ k)⁻¹ ^ 2 := by
      intro k
      have hp_parseval : ∑ r : Fin (d - 1), ⟪p k, b_euc r⟫ ^ 2 = ‖p k‖ ^ 2 := by
        rw [← b_euc.sum_sq_inner_right (p k)]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [real_inner_comm]
      rw [hp_parseval]
      dsimp only [p]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL_pos, mul_pow,
        norm_baryGrad_eq_inv_simplexAltitude σ hd2 k]
    simp_rw [hk_eq, ← Finset.mul_sum]
  have halt_bounds :
      (1 - δ) * ((1 / 2 : ℝ) * (L ^ 2 * ∑ k : Fin d, (simplexAltitude σ k)⁻¹ ^ 2)) ≤
        (d : ℝ) - 1 ∧
      (d : ℝ) - 1 ≤
        (1 + δ) * ((1 / 2 : ℝ) * (L ^ 2 * ∑ k : Fin d, (simplexAltitude σ k)⁻¹ ^ 2)) := by
    have hlo_sum := Finset.sum_le_sum (s := Finset.univ)
      (fun r : Fin (d - 1) ↦ fun _ ↦ (hframe_w (b_euc r)).1)
    have hhi_sum := Finset.sum_le_sum (s := Finset.univ)
      (fun r : Fin (d - 1) ↦ fun _ ↦ (hframe_w (b_euc r)).2)
    rw [← Finset.mul_sum, ← Finset.mul_sum, htrace_p, htrace_norm] at hlo_sum hhi_sum
    exact ⟨hlo_sum, hhi_sum⟩
  -- Step 2: Mean-center `g` into `g₀ k := g k - g_bar` and bound `‖S_g‖^2` from both sides:
  let g_bar : ℝ := (1 / (d : ℝ)) * ∑ k : Fin d, g k
  let g₀ : Fin d → ℝ := fun k ↦ g k - g_bar
  have hg₀_sum : ∑ k : Fin d, g₀ k = 0 := by
    dsimp only [g₀, g_bar]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hd_pos.ne']
    ring
  have hg₀_sq_pairs : ∑ k : Fin d, (g₀ k) ^ 2 =
      (1 / (d : ℝ)) * ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·), (g i - g j) ^ 2 := by
    -- Exact identity from `mass_lumping_deficit_identity` applied to `g₀` (`∑ g₀ = 0`):
    have hdef := (lem_simplex_fem_mass_grad hd2 σ g₀).2.2.2.2.2.1
    rw [hg₀_sum, zero_pow two_ne_zero, add_zero] at hdef
    have hdiff_eq : ∀ i j : Fin d, (g₀ i - g₀ j) ^ 2 = (g i - g j) ^ 2 := fun i j ↦ by
      dsimp only [g₀]; ring
    simp_rw [hdiff_eq] at hdef
    have h1 : (1 / (d : ℝ)) * ∑ k : Fin d, (g₀ k) ^ 2 -
        (1 / ((d : ℝ) * ((d : ℝ) + 1))) * ∑ k : Fin d, (g₀ k) ^ 2 =
        ((d : ℝ) / ((d : ℝ) * ((d : ℝ) + 1))) * ∑ k : Fin d, (g₀ k) ^ 2 := by
      field_simp [hd_pos.ne', (show (d : ℝ) + 1 ≠ 0 by linarith)]
      ring
    rw [h1] at hdef
    have hd1_ne : (d : ℝ) + 1 ≠ 0 := by linarith
    field_simp [hd_pos.ne', hd1_ne] at hdef ⊢
    linarith
  let S_g : Euc (d - 1) := ∑ k : Fin d, g₀ k • p k
  have hS_eq : S_g = L • affineExtGrad σ g := by
    dsimp only [S_g, p, g₀, affineExtGrad]
    simp_rw [sub_smul]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hp_sum, smul_zero, sub_zero,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ (smul_comm _ _ _).symm
  -- Upper bound on `‖S_g‖^2`:
  have hSg_hi : (1 - δ) * ‖S_g‖ ^ 2 ≤ 2 * ∑ k : Fin d, (g₀ k) ^ 2 := by
    have hinner_Sg : ‖S_g‖ ^ 2 = ∑ k : Fin d, g₀ k * ⟪p k, S_g⟫ := by
      conv_lhs => rw [← real_inner_self_eq_norm_sq]
      dsimp only [S_g]
      rw [sum_inner]
      exact Finset.sum_congr rfl fun k _ ↦ real_inner_smul_left _ _ _
    have hcs : (∑ k : Fin d, g₀ k * ⟪p k, S_g⟫) ^ 2 ≤
        (∑ k : Fin d, (g₀ k) ^ 2) * (∑ k : Fin d, ⟪p k, S_g⟫ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g₀ (fun k ↦ ⟪p k, S_g⟫)
    have hfr := (hframe_w S_g).1
    have h1d_pos : 0 < 1 - δ := by linarith
    have hmul1 : (1 - δ) * ‖S_g‖ ^ 4 ≤
        (∑ k : Fin d, (g₀ k) ^ 2) * ((1 - δ) * ∑ k : Fin d, ⟪p k, S_g⟫ ^ 2) := by
      have h4 : ‖S_g‖ ^ 4 = (‖S_g‖ ^ 2) ^ 2 := by ring
      rw [h4, hinner_Sg]
      calc (1 - δ) * (∑ k : Fin d, g₀ k * ⟪p k, S_g⟫) ^ 2
          ≤ (1 - δ) * ((∑ k : Fin d, (g₀ k) ^ 2) * (∑ k : Fin d, ⟪p k, S_g⟫ ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs h1d_pos.le
        _ = (∑ k : Fin d, (g₀ k) ^ 2) * ((1 - δ) * ∑ k : Fin d, ⟪p k, S_g⟫ ^ 2) := by ring
    have hmul2 : (∑ k : Fin d, (g₀ k) ^ 2) * ((1 - δ) * ∑ k : Fin d, ⟪p k, S_g⟫ ^ 2) ≤
        (∑ k : Fin d, (g₀ k) ^ 2) * (2 * ‖S_g‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have htot := hmul1.trans hmul2
    by_cases hS0 : ‖S_g‖ = 0
    · rw [hS0, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · have hS2_pos : 0 < ‖S_g‖ ^ 2 := sq_pos_of_ne_zero hS0
      nlinarith
  -- Lower bound on `‖S_g‖^2` via explicit right-inverse `w₀ := ∑_{j ≠ i₀} g₀ j • u j`:
  have hSg_lo : 2 * ∑ k : Fin d, (g₀ k) ^ 2 ≤ (1 + δ) * ‖S_g‖ ^ 2 := by
    let w₀ : Euc (d - 1) := ∑ j ∈ Finset.univ.erase i₀, g₀ j • u j
    have hpw₀ : ∀ k : Fin d, ⟪p k, w₀⟫ = g₀ k := by
      intro k
      dsimp only [w₀]
      rw [inner_sum]
      have hterm : ∀ j ∈ Finset.univ.erase i₀,
          ⟪p k, g₀ j • u j⟫ =
            g₀ j * ((if k = j then 1 else 0) - (if k = i₀ then 1 else 0)) := by
        intro j hj
        rw [real_inner_smul_right, hp_biorth k j (Finset.mem_erase.mp hj).1]
      rw [Finset.sum_congr rfl hterm]
      by_cases hk0 : k = i₀
      · subst hk0
        have h0_sum : ∑ j ∈ Finset.univ.erase i₀,
            g₀ j * ((if i₀ = j then (1 : ℝ) else 0) - (if i₀ = i₀ then 1 else 0)) =
            -∑ j ∈ Finset.univ.erase i₀, g₀ j := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hne : i₀ ≠ j := (Finset.mem_erase.mp hj).1.symm
          simp only [hne, ↓reduceIte]; ring
        rw [h0_sum]
        have hsplit := hg₀_sum
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsplit
        linarith
      · have hk_mem : k ∈ Finset.univ.erase i₀ :=
          Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ k⟩
        rw [← Finset.add_sum_erase _ _ hk_mem]
        simp only [hk0, ↓reduceIte, sub_zero, mul_one]
        have hrest : ∑ j ∈ (Finset.univ.erase i₀).erase k,
            g₀ j * (if k = j then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hne : k ≠ j := (Finset.mem_erase.mp hj).1.symm
          simp [hne]
        rw [hrest, add_zero]
    have hpair_w₀ : ∑ k : Fin d, (g₀ k) ^ 2 = ⟪S_g, w₀⟫ := by
      dsimp only [S_g]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_inner_smul_left, hpw₀ k, sq]
    have hcs_w₀ : (∑ k : Fin d, (g₀ k) ^ 2) ^ 2 ≤ ‖S_g‖ ^ 2 * ‖w₀‖ ^ 2 := by
      rw [hpair_w₀, ← sq_abs, mul_comm (‖S_g‖ ^ 2), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by rw [mul_comm]; exact abs_real_inner_le_norm S_g w₀) 2
    have hw₀_hi : ‖w₀‖ ^ 2 ≤ (1 + δ) * ((1 / 2 : ℝ) * ∑ k : Fin d, (g₀ k) ^ 2) := by
      have h := (hframe_w w₀).2
      simp_rw [hpw₀] at h
      exact h
    set M₀ := ∑ k : Fin d, (g₀ k) ^ 2
    have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    by_cases hM0 : M₀ = 0
    · rw [hM0, mul_zero]; positivity
    · have hM_pos : 0 < M₀ := lt_of_le_of_ne hM₀_nn (Ne.symm hM0)
      have h1 : M₀ ^ 2 ≤ ‖S_g‖ ^ 2 * ((1 + δ) * ((1 / 2 : ℝ) * M₀)) :=
        hcs_w₀.trans (mul_le_mul_of_nonneg_left hw₀_hi (sq_nonneg _))
      nlinarith
  -- Step 3: Combine `hSg_lo`, `hSg_hi`, `halt_bounds`, and `hS_eq` using generalized scalars
  -- so polynomial arithmetic executes instantaneously without unfolding big sums:
  have hnorm_Sg : ‖S_g‖ ^ 2 = L ^ 2 * ‖affineExtGrad σ g‖ ^ 2 := by
    rw [hS_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hL_pos, mul_pow]
  have hA_nn : 0 ≤ ∑ r : Fin d, (simplexAltitude σ r)⁻¹ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hP_nn : 0 ≤ ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·), (g i - g j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hM0_nn : 0 ≤ ∑ k : Fin d, (g₀ k) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hG_nn : 0 ≤ ‖affineExtGrad σ g‖ ^ 2 := sq_nonneg _
  have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL_pos
  have h1d_pos : 0 < 1 - δ := by linarith
  have h1p_pos : 0 < 1 + δ := by linarith
  have h_ratio_lo : (1 - 8 * (d : ℝ) ^ 2 * η) * (1 + δ) ≤ 1 - δ := by
    dsimp only [δ]
    have hid : (1 - 4 * (d : ℝ) * η) - (1 - 8 * (d : ℝ) ^ 2 * η) * (1 + 4 * (d : ℝ) * η) =
        8 * (d : ℝ) * ((d : ℝ) - 1) * η + 32 * (d : ℝ) ^ 3 * η ^ 2 := by ring
    have hnn : 0 ≤ 8 * (d : ℝ) * ((d : ℝ) - 1) * η + 32 * (d : ℝ) ^ 3 * η ^ 2 := by positivity
    linarith
  have h_ratio_hi : 1 + δ ≤ (1 + 8 * (d : ℝ) ^ 2 * η) * (1 - δ) := by
    dsimp only [δ]
    have hsq_bound : 32 * (d : ℝ) ^ 3 * η ^ 2 ≤ 2 * (d : ℝ) * η := by
      calc 32 * (d : ℝ) ^ 3 * η ^ 2
          = (4 * (d : ℝ) * η) * (8 * (d : ℝ) ^ 2 * η) := by ring
        _ ≤ (4 * (d : ℝ) * η) * (1 / 2) :=
            mul_le_mul_of_nonneg_left hη_hi (by positivity)
        _ = 2 * (d : ℝ) * η := by ring
    have hid : (1 + 8 * (d : ℝ) ^ 2 * η) * (1 - 4 * (d : ℝ) * η) - (1 + 4 * (d : ℝ) * η) =
        2 * (d : ℝ) * (4 * (d : ℝ) - 5) * η + (2 * (d : ℝ) * η - 32 * (d : ℝ) ^ 3 * η ^ 2) := by
      ring
    have h45 : 0 ≤ 4 * (d : ℝ) - 5 := by linarith
    have hnn1 : 0 ≤ 2 * (d : ℝ) * (4 * (d : ℝ) - 5) * η := by positivity
    linarith
  dsimp only [Q_reg]
  rw [hnorm_Sg] at hSg_hi hSg_lo
  generalize (∑ r : Fin d, (simplexAltitude σ r)⁻¹ ^ 2) = A_val at halt_bounds hA_nn ⊢
  generalize (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·), (g i - g j) ^ 2) = P_val
    at hg₀_sq_pairs hP_nn ⊢
  generalize (∑ k : Fin d, (g₀ k) ^ 2) = M_val at hg₀_sq_pairs hSg_hi hSg_lo hM0_nn
  generalize ‖affineExtGrad σ g‖ ^ 2 = G_val at hSg_hi hSg_lo hG_nn ⊢
  generalize L ^ 2 = L2_val at halt_bounds hSg_hi hSg_lo hL2_pos
  generalize (8 * (d : ℝ) ^ 2 * η) = E_val at h_ratio_lo h_ratio_hi ⊢
  generalize δ = d_val at halt_bounds hSg_hi hSg_lo h1d_pos h1p_pos h_ratio_lo h_ratio_hi
  have hQ_nn : 0 ≤ 1 / ((d : ℝ) * ((d : ℝ) - 1)) * A_val * P_val :=
    mul_nonneg (mul_nonneg (by positivity) hA_nn) hP_nn
  have hQ_eq : ((d : ℝ) - 1) * (1 / ((d : ℝ) * ((d : ℝ) - 1)) * A_val * P_val) =
      A_val * M_val := by
    rw [hg₀_sq_pairs]
    field_simp [hd_pos.ne', hd1_pos.ne']
  constructor
  · have h1 : (1 - d_val) * (L2_val * A_val) * M_val ≤ (2 * ((d : ℝ) - 1)) * M_val :=
      mul_le_mul_of_nonneg_right (by linarith [halt_bounds.1]) hM0_nn
    have h2 : (2 * ((d : ℝ) - 1)) * M_val ≤ ((d : ℝ) - 1) * ((1 + d_val) * (L2_val * G_val)) := by
      calc (2 * ((d : ℝ) - 1)) * M_val = ((d : ℝ) - 1) * (2 * M_val) := by ring
        _ ≤ ((d : ℝ) - 1) * ((1 + d_val) * (L2_val * G_val)) :=
          mul_le_mul_of_nonneg_left hSg_lo hd1_pos.le
    have h3 : L2_val * ((1 - d_val) * (A_val * M_val)) ≤
        L2_val * ((1 + d_val) * (((d : ℝ) - 1) * G_val)) := by linarith [h1.trans h2]
    have hmul_lo : (1 - d_val) * (((d : ℝ) - 1) *
          (1 / ((d : ℝ) * ((d : ℝ) - 1)) * A_val * P_val)) ≤
        (1 + d_val) * (((d : ℝ) - 1) * G_val) := by
      rw [hQ_eq]
      exact le_of_mul_le_mul_left h3 hL2_pos
    have hstep1 : ((1 - E_val) * (1 + d_val)) * (((d : ℝ) - 1) *
          (1 / ((d : ℝ) * ((d : ℝ) - 1)) * A_val * P_val)) ≤
        (1 - d_val) * (((d : ℝ) - 1) *
          (1 / ((d : ℝ) * ((d : ℝ) - 1)) * A_val * P_val)) :=
      mul_le_mul_of_nonneg_right h_ratio_lo (mul_nonneg hd1_pos.le hQ_nn)
    have hstep2 := hstep1.trans hmul_lo
    have hpos_fac : 0 < (1 + d_val) * ((d : ℝ) - 1) := mul_pos h1p_pos hd1_pos
    exact le_of_mul_le_mul_left (by linarith :
      (1 + d_val) * ((d : ℝ) - 1) *
        ((1 - E_val) * (1 / ((d : ℝ) * ((d : ℝ) - 1)) * A_val * P_val)) ≤
      (1 + d_val) * ((d : ℝ) - 1) * G_val) hpos_fac
  · have h1 : (2 * ((d : ℝ) - 1)) * ((1 - d_val) * (L2_val * G_val)) ≤
        (2 * ((d : ℝ) - 1)) * (2 * M_val) :=
      mul_le_mul_of_nonneg_left hSg_hi (by positivity)
    have h2 : (2 * ((d : ℝ) - 1)) * (2 * M_val) ≤
        ((1 + d_val) * (L2_val * A_val)) * (2 * M_val) :=
      mul_le_mul_of_nonneg_right (by linarith [halt_bounds.2]) (by positivity)
    have h3 : (2 * L2_val) * ((1 - d_val) * (((d : ℝ) - 1) * G_val)) ≤
        (2 * L2_val) * ((1 + d_val) * (A_val * M_val)) := by linarith [h1.trans h2]
    have hmul_hi : (1 - d_val) * (((d : ℝ) - 1) * G_val) ≤
        (1 + d_val) * (((d : ℝ) - 1) *
          (1 / ((d : ℝ) * ((d : ℝ) - 1)) * A_val * P_val)) := by
      rw [hQ_eq]
      exact le_of_mul_le_mul_left h3 (by positivity)
    have hstep1 : (1 + d_val) * (((d : ℝ) - 1) *
          (1 / ((d : ℝ) * ((d : ℝ) - 1)) * A_val * P_val)) ≤
        ((1 + E_val) * (1 - d_val)) * (((d : ℝ) - 1) *
          (1 / ((d : ℝ) * ((d : ℝ) - 1)) * A_val * P_val)) :=
      mul_le_mul_of_nonneg_right h_ratio_hi (mul_nonneg hd1_pos.le hQ_nn)
    have hstep2 := hmul_hi.trans hstep1
    have hpos_fac : 0 < (1 - d_val) * ((d : ℝ) - 1) := mul_pos h1d_pos hd1_pos
    exact le_of_mul_le_mul_left (by linarith :
      (1 - d_val) * ((d : ℝ) - 1) * G_val ≤
      (1 - d_val) * ((d : ℝ) - 1) *
        ((1 + E_val) * (1 / ((d : ℝ) * ((d : ℝ) - 1)) * A_val * P_val))) hpos_fac

/-- Conforming facet-subdividing $(d - 1)$-triangulation $\mathcal{T}$ of $\partial P$
(`AlexandrovSpectralPolytopes-2026.tex` L648–650, L711–718): allows an arbitrary finite vertex set
`Vert` on `∂P` (not restricted to `P.Vertex`, so `maxEdgeLen → 0` is genuinely non-vacuous under
iterated barycentric / Freudenthal / red-green facet refinement!). -/
structure FacetSubdivision {d : ℕ} (P : ConvexPolytope d) where
  /-- Ambient dimension `3 ≤ d`. -/
  three_le_dim : 3 ≤ d
  /-- Finite vertex type of the subdivision. -/
  Vert : Type
  /-- Finiteness of `Vert`. -/
  instFintypeVert : Fintype Vert
  /-- Decidable equality on `Vert`. -/
  instDecidableEqVert : DecidableEq Vert
  /-- Geometric position of each subdivision vertex on `BoundaryPoint P`. -/
  vertPoint : Vert → BoundaryPoint P
  /-- Finite $(d - 1)$-cell index type. -/
  Cell : Type
  /-- Finiteness of `Cell`. -/
  instFintypeCell : Fintype Cell
  /-- Decidable equality on `Cell`. -/
  instDecidableEqCell : DecidableEq Cell
  /-- Nonemptiness of `Cell`. -/
  cell_nonempty : Nonempty Cell
  /-- Model Euclidean $(d - 1)$-simplex of each cell. -/
  simplex : Cell → EuclideanSimplex d
  /-- Vertex map `Cell → Fin d → Vert`. -/
  cellVertex : Cell → Fin d → Vert
  /-- Every vertex in `Vert` belongs to at least one cell. -/
  vertex_surjective : Function.Surjective (fun p : Cell × Fin d ↦ cellVertex p.1 p.2)
  /-- Containing facet $F(c) \in \mathcal{F}(P)$ of each cell `c`. -/
  cellFacet : Cell → P.Facet
  /-- Linear isometric identification of model space `Euc (d - 1)` with `(facetAffineSpan P F)`. -/
  facetLinIso : ∀ c : Cell, Euc (d - 1) ≃ₗᵢ[ℝ] (facetAffineSpan P (cellFacet c)).direction
  /-- Every closed model simplex maps into `(cellFacet c).carrier`. -/
  image_carrier_subset :
    ∀ c : Cell, ∀ y ∈ (simplex c).carrier,
      facetEmbed P (cellFacet c) (facetLinIso c y) ∈ (cellFacet c).carrier
  /-- Every open model simplex maps into `facetInteriorDomain P (cellFacet c)`. -/
  image_openCarrier_subset :
    ∀ c : Cell, ∀ y ∈ (simplex c).openCarrier,
      facetLinIso c y ∈ facetInteriorDomain P (cellFacet c)
  /-- Model vertices map to the corresponding `vertPoint`s. -/
  chart_vertex_eq :
    ∀ (c : Cell) (i : Fin d),
      facetEmbed P (cellFacet c) (facetLinIso c ((simplex c).vertex i)) =
        (vertPoint (cellVertex c i)).1
  /-- Open cells are pairwise disjoint in ambient space `Euc d`. -/
  openCells_pairwiseDisjoint :
    Pairwise fun c₁ c₂ : Cell ↦
      Disjoint
        ((fun y ↦ facetEmbed P (cellFacet c₁) (facetLinIso c₁ y)) '' (simplex c₁).openCarrier)
        ((fun y ↦ facetEmbed P (cellFacet c₂) (facetLinIso c₂ y)) '' (simplex c₂).openCarrier)
  /-- Closed cells cover `frontier P.carrier`. -/
  closedCell_cover_frontier :
    ∀ x ∈ frontier P.carrier, ∃ (c : Cell) (y : Euc (d - 1)),
      y ∈ (simplex c).carrier ∧ facetEmbed P (cellFacet c) (facetLinIso c y) = x
  /-- Face-to-face conforming gluing of barycentric coordinates along shared cell boundaries. -/
  chart_gluing :
    ∀ (c₁ c₂ : Cell) (y₁ : Euc (d - 1)) (_ : y₁ ∈ (simplex c₁).carrier)
      (y₂ : Euc (d - 1)) (_ : y₂ ∈ (simplex c₂).carrier),
      facetEmbed P (cellFacet c₁) (facetLinIso c₁ y₁) =
        facetEmbed P (cellFacet c₂) (facetLinIso c₂ y₂) →
      ∀ i₁ : Fin d, baryCoord (simplex c₁) i₁ y₁ ≠ 0 →
        ∃ i₂ : Fin d,
          baryCoord (simplex c₂) i₂ y₂ = baryCoord (simplex c₁) i₁ y₁ ∧
          cellVertex c₁ i₁ = cellVertex c₂ i₂

attribute [instance] FacetSubdivision.instFintypeVert FacetSubdivision.instDecidableEqVert
attribute [instance] FacetSubdivision.instFintypeCell FacetSubdivision.instDecidableEqCell

private theorem continuous_facetEmbed {d : ℕ} (P : ConvexPolytope d) (F : P.Facet) :
    Continuous (facetEmbed P F) :=
  continuous_subtype_val.add continuous_const

private theorem facetChartMap_mem_facet {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d) (F : P.Facet)
    {v : (facetAffineSpan P F).direction} (hv : v ∈ facetEmbed P F ⁻¹' F.carrier) :
    (facetChartMap P hd F v).val = facetEmbed P F v ∧
      (facetChartMap P hd F v).val ∈ F.carrier := by
  have hfr : facetEmbed P F v ∈ frontier P.carrier := F.subset_frontier hv
  have hval : (facetChartMap P hd F v).val = facetEmbed P F v := by
    unfold facetChartMap
    rw [dite_eq_left hfr]
  exact ⟨hval, hval ▸ hv⟩

private theorem dist_facetChartMap_eq_norm {d : ℕ} (P : ConvexPolytope d) {hd1 : 1 ≤ d}
    (hd : 2 ≤ d) (F : P.Facet) {v₁ v₂ : (facetAffineSpan P F).direction}
    (hv₁ : v₁ ∈ facetEmbed P F ⁻¹' F.carrier) (hv₂ : v₂ ∈ facetEmbed P F ⁻¹' F.carrier) :
    dist (facetChartMap P hd1 F v₁) (facetChartMap P hd1 F v₂) = ‖v₁ - v₂‖ := by
  obtain ⟨hval₁, hmem₁⟩ := facetChartMap_mem_facet P hd1 F hv₁
  obtain ⟨hval₂, hmem₂⟩ := facetChartMap_mem_facet P hd1 F hv₂
  rw [facet_segment_boundaryDist_eq_norm P hd F hmem₁ hmem₂, hval₁, hval₂]
  change ‖((v₁ : Euc d) + _) - ((v₂ : Euc d) + _)‖ = ‖v₁ - v₂‖
  rw [add_sub_add_right_eq_sub]
  rfl

private theorem volume_facetInteriorDomain_lt_top {d : ℕ} (P : ConvexPolytope d) (F : P.Facet) :
    (volume : Measure (facetAffineSpan P F).direction) (facetInteriorDomain P F) < ⊤ := by
  obtain ⟨R, hR⟩ := F.isCompact.isBounded.subset_closedBall (facetBasepoint P F : Euc d)
  have hsub : facetInteriorDomain P F ⊆
      Metric.closedBall (0 : (facetAffineSpan P F).direction) R := by
    intro v hv
    have hvF : facetEmbed P F v ∈ F.carrier :=
      (interior_subset hv.1 : v ∈ facetEmbed P F ⁻¹' F.carrier)
    have hball : dist (facetEmbed P F v) (facetBasepoint P F : Euc d) ≤ R := hR hvF
    rw [Metric.mem_closedBall, dist_zero_right]
    have hnorm : dist (facetEmbed P F v) (facetBasepoint P F : Euc d) = ‖v‖ := by
      dsimp only [facetEmbed]
      rw [dist_eq_norm, add_sub_cancel_right, Submodule.norm_coe]
    rwa [← hnorm]
  exact (measure_mono hsub).trans_lt
    (isCompact_closedBall (0 : (facetAffineSpan P F).direction) R).measure_lt_top

private theorem nullMeasurableSet_inter_of_restrict {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s t : Set α} (ht : MeasurableSet t)
    (hs : NullMeasurableSet s (μ.restrict t)) :
    NullMeasurableSet (t ∩ s) μ := by
  obtain ⟨u, hu_meas, hu_ae⟩ := hs
  obtain ⟨h1, h2⟩ := ae_eq_set.mp hu_ae
  rw [Measure.restrict_apply' ht] at h1 h2
  have hsub2 : (t ∩ u) \ (t ∩ s) ⊆ (u \ s) ∩ t :=
    fun _ ⟨⟨hxt, hxu⟩, hxns⟩ ↦ ⟨⟨hxu, fun hxs ↦ hxns ⟨hxt, hxs⟩⟩, hxt⟩
  have hsub1 : (t ∩ s) \ (t ∩ u) ⊆ (s \ u) ∩ t :=
    fun _ ⟨⟨hxt, hxs⟩, hxnu⟩ ↦ ⟨⟨hxs, fun hxu ↦ hxnu ⟨hxt, hxu⟩⟩, hxt⟩
  exact (ht.inter hu_meas).nullMeasurableSet.congr
    (ae_eq_set.mpr ⟨measure_mono_null hsub2 h2, measure_mono_null hsub1 h1⟩)

namespace FacetSubdivision

section Basic

variable {d : ℕ}

theorem one_le_dim {P : ConvexPolytope d} (S : FacetSubdivision P) : 1 ≤ d :=
  Nat.le_trans (by decide : 1 ≤ 3) S.three_le_dim

theorem two_le_dim {P : ConvexPolytope d} (S : FacetSubdivision P) : 2 ≤ d :=
  Nat.le_trans (by decide : 2 ≤ 3) S.three_le_dim

theorem boundaryArea_toReal_pos {P : ConvexPolytope d} (S : FacetSubdivision P) :
    0 < (boundaryArea P).toReal :=
  ENNReal.toReal_pos (boundaryArea_pos P S.two_le_dim).ne'
    (boundaryArea_lt_top P S.two_le_dim).ne

instance instNonemptyVert {P : ConvexPolytope d} (S : FacetSubdivision P) : Nonempty S.Vert :=
  ⟨S.cellVertex S.cell_nonempty.some ⟨0, S.one_le_dim⟩⟩

/-- Ambient affine-isometric map `Euc (d - 1) → Euc d` of cell `c`. -/
def ambientMap {P : ConvexPolytope d} (S : FacetSubdivision P)
    (c : S.Cell) (y : Euc (d - 1)) : Euc d :=
  facetEmbed P (S.cellFacet c) (S.facetLinIso c y)

theorem norm_ambientMap_sub {P : ConvexPolytope d} (S : FacetSubdivision P)
    (c : S.Cell) (y₁ y₂ : Euc (d - 1)) :
    ‖S.ambientMap c y₁ - S.ambientMap c y₂‖ = ‖y₁ - y₂‖ := by
  dsimp only [ambientMap, facetEmbed]
  rw [add_sub_add_right_eq_sub, ← Submodule.coe_sub, Submodule.norm_coe,
    ← map_sub, LinearIsometryEquiv.norm_map]

theorem ambientMap_injective {P : ConvexPolytope d} (S : FacetSubdivision P) (c : S.Cell) :
    Function.Injective (S.ambientMap c) := by
  intro y₁ y₂ h
  have hd0 : ‖y₁ - y₂‖ = 0 := by rw [← S.norm_ambientMap_sub c, h, sub_self, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp hd0)

/-- Boundary chart `Euc (d - 1) → BoundaryPoint P` of cell `c`. -/
def chart {P : ConvexPolytope d} (S : FacetSubdivision P)
    (c : S.Cell) (y : Euc (d - 1)) : BoundaryPoint P :=
  facetChartMap P S.one_le_dim (S.cellFacet c) (S.facetLinIso c y)

theorem chart_val_of_mem_carrier {P : ConvexPolytope d} (S : FacetSubdivision P)
    (c : S.Cell) {y : Euc (d - 1)} (hy : y ∈ (S.simplex c).carrier) :
    (S.chart c y).1 = S.ambientMap c y := by
  have hmem := S.image_carrier_subset c y hy
  have hfr : facetEmbed P (S.cellFacet c) (S.facetLinIso c y) ∈ frontier P.carrier :=
    (S.cellFacet c).subset_frontier hmem
  dsimp only [chart, facetChartMap, ambientMap]
  simp only [hfr, ↓reduceDIte]

theorem chart_vertex {P : ConvexPolytope d} (S : FacetSubdivision P)
    (c : S.Cell) (i : Fin d) :
    S.chart c ((S.simplex c).vertex i) = S.vertPoint (S.cellVertex c i) := by
  apply BoundaryPoint.ext
  rw [S.chart_val_of_mem_carrier c ((S.simplex c).vertex_mem_carrier i)]
  exact S.chart_vertex_eq c i

theorem dist_chart_eq_norm {P : ConvexPolytope d} (S : FacetSubdivision P)
    (c : S.Cell) {y₁ y₂ : Euc (d - 1)}
    (hy₁ : y₁ ∈ (S.simplex c).carrier) (hy₂ : y₂ ∈ (S.simplex c).carrier) :
    dist (S.chart c y₁) (S.chart c y₂) = ‖y₁ - y₂‖ := by
  have hm₁ : S.ambientMap c y₁ ∈ (S.cellFacet c).carrier := S.image_carrier_subset c y₁ hy₁
  have hm₂ : S.ambientMap c y₂ ∈ (S.cellFacet c).carrier := S.image_carrier_subset c y₂ hy₂
  rw [facet_segment_boundaryDist_eq_norm P S.two_le_dim (S.cellFacet c)
    (by rwa [S.chart_val_of_mem_carrier c hy₁]) (by rwa [S.chart_val_of_mem_carrier c hy₂]),
    S.chart_val_of_mem_carrier c hy₁, S.chart_val_of_mem_carrier c hy₂,
    S.norm_ambientMap_sub]

/-- Closed cell image on `BoundaryPoint P`. -/
def closedCell {P : ConvexPolytope d} (S : FacetSubdivision P) (c : S.Cell) :
    Set (BoundaryPoint P) :=
  S.chart c '' (S.simplex c).carrier

theorem isCompact_closedCell {P : ConvexPolytope d} (S : FacetSubdivision P) (c : S.Cell) :
    IsCompact (S.closedCell c) := by
  have hcont : ContinuousOn (S.chart c) (S.simplex c).carrier := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun y₁ hy₁ y₂ hy₂ ↦ ?_).continuousOn
    rw [NNReal.coe_one, one_mul, S.dist_chart_eq_norm c hy₁ hy₂, dist_eq_norm]
  exact (S.simplex c).isCompact_carrier.image_of_continuousOn hcont

theorem isClosed_closedCell {P : ConvexPolytope d} (S : FacetSubdivision P) (c : S.Cell) :
    IsClosed (S.closedCell c) :=
  (S.isCompact_closedCell c).isClosed

/-- Mesh size $L_T(\mathcal{T}) := \max_{c \in \mathcal{T}} \operatorname{diam}(\hat{\sigma}_c)$. -/
def maxEdgeLen {P : ConvexPolytope d} (S : FacetSubdivision P) : ℝ :=
  (Finset.univ : Finset S.Cell).sup' ⟨S.cell_nonempty.some, Finset.mem_univ _⟩
    fun c ↦ maxSimplexEdge (S.simplex c)

theorem maxSimplexEdge_le_maxEdgeLen {P : ConvexPolytope d} (S : FacetSubdivision P)
    (c : S.Cell) :
    maxSimplexEdge (S.simplex c) ≤ S.maxEdgeLen :=
  Finset.le_sup' (fun c : S.Cell ↦ maxSimplexEdge (S.simplex c)) (Finset.mem_univ c)

theorem maxEdgeLen_pos {P : ConvexPolytope d} (S : FacetSubdivision P) : 0 < S.maxEdgeLen :=
  (maxSimplexEdge_pos (S.simplex S.cell_nonempty.some) S.two_le_dim).trans_le
    (S.maxSimplexEdge_le_maxEdgeLen S.cell_nonempty.some)

/-- Maximum edge-length anisotropy
$\max_{c \in \mathcal{T}} (\operatorname{diam}(\hat{\sigma}_c) / \ell_{\min}(\hat{\sigma}_c) - 1)
\ge 0$ (`AlexandrovSpectralPolytopes-2026.tex` L718). -/
def maxAnisotropy {P : ConvexPolytope d} (S : FacetSubdivision P) : ℝ :=
  (Finset.univ : Finset S.Cell).sup' ⟨S.cell_nonempty.some, Finset.mem_univ _⟩
    fun c ↦ maxSimplexEdge (S.simplex c) / minSimplexEdge (S.simplex c) S.two_le_dim - 1

theorem anisotropy_cell_le {P : ConvexPolytope d} (S : FacetSubdivision P) (c : S.Cell) :
    maxSimplexEdge (S.simplex c) / minSimplexEdge (S.simplex c) S.two_le_dim - 1 ≤
      S.maxAnisotropy :=
  Finset.le_sup'
    (fun c : S.Cell ↦
      maxSimplexEdge (S.simplex c) / minSimplexEdge (S.simplex c) S.two_le_dim - 1)
    (Finset.mem_univ c)

theorem maxAnisotropy_nonneg {P : ConvexPolytope d} (S : FacetSubdivision P) :
    0 ≤ S.maxAnisotropy := by
  let c₀ := S.cell_nonempty.some
  have hm_pos := minSimplexEdge_pos_of_polytope P (S.simplex c₀) S.two_le_dim
  have hle := minSimplexEdge_le_maxSimplexEdge_of_polytope P (S.simplex c₀) S.two_le_dim
  have h0 : 0 ≤ maxSimplexEdge (S.simplex c₀) / minSimplexEdge (S.simplex c₀) S.two_le_dim - 1 :=
    sub_nonneg.mpr ((one_le_div hm_pos).mpr hle)
  exact h0.trans (S.anisotropy_cell_le c₀)

end Basic

variable {d : ℕ} {P : ConvexPolytope d} (S : FacetSubdivision P)

/-- Exact facet-wise volume partition: on each facet `F : P.Facet`, the open cell images
`S.facetLinIso c '' (S.simplex c).openCarrier` (`c` with `S.cellFacet c = F`) are pairwise disjoint
subsets of `facetInteriorDomain P F` covering it up to a `volume`-null set. -/
theorem sum_simplexVolume_eq_boundaryArea :
    ∑ c : S.Cell, simplexVolume (S.simplex c) = (boundaryArea P).toReal := by
  have hF_vol : ∀ F : P.Facet,
      (volume : Measure (facetAffineSpan P F).direction) (facetInteriorDomain P F) =
        ∑ c ∈ Finset.univ.filter (fun c : S.Cell ↦ S.cellFacet c = F),
          ENNReal.ofReal (simplexVolume (S.simplex c)) := by
    intro F
    set Ω_F := facetInteriorDomain P F
    set C_F := Finset.univ.filter (fun c : S.Cell ↦ S.cellFacet c = F)
    let ψ_F : S.Cell → Euc (d - 1) → (facetAffineSpan P F).direction := fun c y ↦
      if hc : S.cellFacet c = F then hc ▸ S.facetLinIso c y else 0
    have hψ_eq : ∀ {c : S.Cell} (hc : S.cellFacet c = F) (y : Euc (d - 1)),
        facetEmbed P F (ψ_F c y) = S.ambientMap c y := by
      intro c hc y
      subst hc
      simp [ψ_F, ambientMap]
    have hψ_iso_vol : ∀ c ∈ C_F, ∀ (E : Set (Euc (d - 1))), MeasurableSet E →
        (volume : Measure (facetAffineSpan P F).direction) (ψ_F c '' E) =
          (volume : Measure (Euc (d - 1))) E := by
      intro c hc E hE
      have hF_eq : S.cellFacet c = F := (Finset.mem_filter.mp hc).2
      subst hF_eq
      have hfn : ψ_F c = S.facetLinIso c := funext fun y ↦ by simp [ψ_F]
      have hpre : (S.facetLinIso c : Euc (d - 1) → _) '' E = (S.facetLinIso c).symm ⁻¹' E :=
        (S.facetLinIso c).toEquiv.image_eq_preimage_symm E
      rw [hfn, hpre]
      exact (S.facetLinIso c).symm.measurePreserving.measure_preimage hE.nullMeasurableSet
    have hopen_sub : ∀ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier ⊆ Ω_F := by
      intro c hc z hz
      obtain ⟨y, hy, rfl⟩ := hz
      have hF_eq : S.cellFacet c = F := (Finset.mem_filter.mp hc).2
      subst hF_eq
      have hy_eq : ψ_F c y = S.facetLinIso c y := by simp [ψ_F]
      rw [hy_eq]
      exact S.image_openCarrier_subset c y hy
    have hopen_meas : ∀ c ∈ C_F, MeasurableSet (ψ_F c '' (S.simplex c).openCarrier) := by
      intro c hc
      have hF_eq : S.cellFacet c = F := (Finset.mem_filter.mp hc).2
      subst hF_eq
      have hfn : ψ_F c = S.facetLinIso c := funext fun _ ↦ by simp [ψ_F]
      rw [hfn]
      exact ((S.facetLinIso c).toHomeomorph.isOpenMap _
        (S.simplex c).isOpen_openCarrier).measurableSet
    have hopen_disj : PairwiseDisjoint (C_F : Set S.Cell)
        (fun c ↦ ψ_F c '' (S.simplex c).openCarrier) := by
      intro c₁ hc₁ c₂ hc₂ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
      have hF₁ : S.cellFacet c₁ = F := (Finset.mem_filter.mp hc₁).2
      have hF₂ : S.cellFacet c₂ = F := (Finset.mem_filter.mp hc₂).2
      have hamb : S.ambientMap c₁ y₁ = S.ambientMap c₂ y₂ := by
        rw [← hψ_eq hF₁ y₁, ← hψ_eq hF₂ y₂, heq]
      exact Set.disjoint_left.mp (S.openCells_pairwiseDisjoint hne)
        ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hamb.symm⟩
    have hsdiff_sub : Ω_F \ (⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier) ⊆
        ⋃ c ∈ C_F, ψ_F c '' ((S.simplex c).carrier \ (S.simplex c).openCarrier) := by
      intro v ⟨hv_Ω, hv_not⟩
      have hv_F : facetEmbed P F v ∈ F.carrier :=
        (interior_subset hv_Ω.1 : v ∈ facetEmbed P F ⁻¹' F.carrier)
      have hv_fr : facetEmbed P F v ∈ frontier P.carrier := F.subset_frontier hv_F
      obtain ⟨c, y, hy_car, hamb⟩ := S.closedCell_cover_frontier (facetEmbed P F v) hv_fr
      have hc_F : S.cellFacet c = F := by
        by_contra hne
        have hG : facetEmbed P F v ∈ (S.cellFacet c).carrier :=
          hamb ▸ S.image_carrier_subset c y hy_car
        exact hv_Ω.2 (Set.mem_iUnion₂.mpr
          ⟨S.cellFacet c, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hG⟩)
      have hc_mem : c ∈ C_F := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc_F⟩
      have hψ_y : ψ_F c y = v := by
        have h1 := (hψ_eq hc_F y).trans hamb
        dsimp only [facetEmbed] at h1
        exact Subtype.ext (add_right_cancel h1)
      have hy_not_op : y ∉ (S.simplex c).openCarrier := fun hy_op ↦
        hv_not (Set.mem_iUnion₂.mpr ⟨c, hc_mem, y, hy_op, hψ_y⟩)
      exact Set.mem_iUnion₂.mpr ⟨c, hc_mem, y, ⟨hy_car, hy_not_op⟩, hψ_y⟩
    have hsdiff_null : (volume : Measure (facetAffineSpan P F).direction)
        (Ω_F \ ⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier) = 0 := by
      refine nonpos_iff_eq_zero.mp ((measure_mono hsdiff_sub).trans ?_)
      refine (measure_biUnion_finset_le C_F _).trans ?_
      suffices h0 : ∀ c ∈ C_F,
          (volume : Measure (facetAffineSpan P F).direction)
            (ψ_F c '' ((S.simplex c).carrier \ (S.simplex c).openCarrier)) = 0 from
        (Finset.sum_eq_zero h0).le
      intro c hc
      rw [hψ_iso_vol c hc _ ((S.simplex c).isClosed_carrier.measurableSet.diff
        (S.simplex c).isOpen_openCarrier.measurableSet)]
      exact (S.simplex c).volume_carrier_sdiff_openCarrier
    have hunion_sub : (⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier) ⊆ Ω_F :=
      Set.iUnion₂_subset hopen_sub
    have hvol_eq : (volume : Measure (facetAffineSpan P F).direction) Ω_F =
        (volume : Measure (facetAffineSpan P F).direction)
          (⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier) := by
      apply le_antisymm _ (measure_mono hunion_sub)
      calc (volume : Measure (facetAffineSpan P F).direction) Ω_F
          ≤ (volume : Measure (facetAffineSpan P F).direction)
              ((⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier) ∪
                (Ω_F \ ⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier)) :=
            measure_mono (fun x hx ↦ by
              by_cases h : x ∈ ⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier
              · exact Or.inl h
              · exact Or.inr ⟨hx, h⟩)
        _ ≤ (volume : Measure (facetAffineSpan P F).direction)
              (⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier) +
            (volume : Measure (facetAffineSpan P F).direction)
              (Ω_F \ ⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier) :=
            measure_union_le _ _
        _ = (volume : Measure (facetAffineSpan P F).direction)
              (⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier) := by
            rw [hsdiff_null, add_zero]
    rw [hvol_eq, measure_biUnion_finset hopen_disj hopen_meas]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [hψ_iso_vol c hc _ (S.simplex c).isOpen_openCarrier.measurableSet]
    have hop_eq : (volume : Measure (Euc (d - 1))) (S.simplex c).openCarrier =
        (volume : Measure (Euc (d - 1))) (S.simplex c).carrier := by
      apply le_antisymm (measure_mono (S.simplex c).openCarrier_subset_carrier)
      calc (volume : Measure (Euc (d - 1))) (S.simplex c).carrier
          ≤ (volume : Measure (Euc (d - 1)))
              ((S.simplex c).openCarrier ∪
                ((S.simplex c).carrier \ (S.simplex c).openCarrier)) :=
            measure_mono (fun x hx ↦ by
              by_cases h : x ∈ (S.simplex c).openCarrier
              · exact Or.inl h
              · exact Or.inr ⟨hx, h⟩)
        _ ≤ (volume : Measure (Euc (d - 1))) (S.simplex c).openCarrier +
            (volume : Measure (Euc (d - 1)))
              ((S.simplex c).carrier \ (S.simplex c).openCarrier) :=
            measure_union_le _ _
        _ = (volume : Measure (Euc (d - 1))) (S.simplex c).openCarrier := by
            rw [(S.simplex c).volume_carrier_sdiff_openCarrier, add_zero]
    rw [hop_eq, volume_carrier_eq_ofReal_simplexVolume]
  -- Sum `hF_vol` over `F ∈ P.facets`:
  have harea_sum : boundaryArea P =
      ∑ F ∈ P.facets, (volume : Measure (facetAffineSpan P F).direction)
        (facetInteriorDomain P F) := by
    rw [boundaryArea, boundaryHausdorffMeasure_apply_eq_sum_facets P S.two_le_dim Set.univ]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [Set.univ_inter, boundaryHausdorffMeasure_facet_subset_eq_euc P S.two_le_dim F subset_rfl]
    have himg_F : BoundaryPoint.val '' facetSet P F = F.carrier := by
      ext z
      simp only [Set.mem_image, facetSet, Set.mem_ofPred_eq]
      refine ⟨fun ⟨p, hp, hpz⟩ ↦ hpz ▸ hp, fun hz ↦ ⟨⟨z, F.subset_frontier hz⟩, hz, rfl⟩⟩
    rw [himg_F]
    set A := facetAffineSpan P F
    have : Nonempty A := ⟨facetBasepoint P F⟩
    have hdim : Module.finrank ℝ A.direction = d - 1 := by
      change Module.finrank ℝ (affineSpan ℝ F.carrier).direction = d - 1
      rw [direction_affineSpan]
      have := F.finrank_add_one
      omega
    have hconv_CF : Convex ℝ (facetEmbed P F ⁻¹' F.carrier) := by
      let φ_aff : A.direction →ᵃ[ℝ] Euc d :=
        A.direction.subtype.toAffineMap +
          AffineMap.const ℝ A.direction (facetBasepoint P F : Euc d)
      have hfn : facetEmbed P F = φ_aff := funext fun _ ↦ rfl
      rw [hfn]
      exact F.convex.affine_preimage φ_aff
    have hvadd := AffineSubspace.volume_preimage_coe_vadd A (facetBasepoint P F) F.carrier
    have hinter_A : F.carrier ∩ (A : Set (Euc d)) = F.carrier :=
      Set.inter_eq_left.mpr (subset_affineSpan ℝ F.carrier)
    rw [hinter_A, hdim] at hvadd
    have h1 : (volume : Measure A.direction) (interior (facetEmbed P F ⁻¹' F.carrier)) =
        (volume : Measure A.direction) (facetEmbed P F ⁻¹' F.carrier) := by
      rw [← Measure.restrict_apply_univ, ← Measure.restrict_apply_univ (s := facetEmbed P F ⁻¹' _),
        hconv_CF.restrict_eq_restrict_interior volume]
    have hridge_null : (volume : Measure A.direction)
        (interior (facetEmbed P F ⁻¹' F.carrier) ∩
          ⋃ G ∈ P.facets.erase F, facetEmbed P F ⁻¹' G.carrier) = 0 := by
      rw [Set.inter_iUnion₂]
      refine nonpos_iff_eq_zero.mp ((measure_biUnion_finset_le (P.facets.erase F) _).trans ?_)
      suffices h0 : ∀ G ∈ P.facets.erase F,
          (volume : Measure A.direction)
            (interior (facetEmbed P F ⁻¹' F.carrier) ∩ facetEmbed P F ⁻¹' G.carrier) = 0 from
        (Finset.sum_eq_zero h0).le
      intro G hG
      have hne : F ≠ G := (Finset.mem_erase.mp hG).1.symm
      have hsub : interior (facetEmbed P F ⁻¹' F.carrier) ∩ facetEmbed P F ⁻¹' G.carrier ⊆
          facetEmbed P F ⁻¹' (F.carrier ∩ G.carrier) :=
        fun _ ⟨hvF, hvG⟩ ↦ ⟨(interior_subset hvF : _ ∈ facetEmbed P F ⁻¹' F.carrier), hvG⟩
      have hvadd_G := AffineSubspace.volume_preimage_coe_vadd A (facetBasepoint P F)
        (F.carrier ∩ G.carrier)
      have hinter_G : (F.carrier ∩ G.carrier) ∩ (A : Set (Euc d)) = F.carrier ∩ G.carrier :=
        Set.inter_eq_left.mpr (Set.inter_subset_left.trans (subset_affineSpan ℝ F.carrier))
      rw [hinter_G, hdim] at hvadd_G
      exact measure_mono_null hsub
        (hvadd_G.trans (facet_inter_euclideanHausdorffMeasure_eq_zero P S.two_le_dim hne))
    have hdom_eq : (volume : Measure A.direction) (facetInteriorDomain P F) =
        (volume : Measure A.direction) (interior (facetEmbed P F ⁻¹' F.carrier)) := by
      apply le_antisymm (measure_mono Set.sdiff_subset)
      calc (volume : Measure A.direction) (interior (facetEmbed P F ⁻¹' F.carrier))
          ≤ (volume : Measure A.direction)
              (facetInteriorDomain P F ∪
                (interior (facetEmbed P F ⁻¹' F.carrier) ∩
                  ⋃ G ∈ P.facets.erase F, facetEmbed P F ⁻¹' G.carrier)) :=
            measure_mono (fun x hx ↦ by
              by_cases h : x ∈ ⋃ G ∈ P.facets.erase F, facetEmbed P F ⁻¹' G.carrier
              · exact Or.inr ⟨hx, h⟩
              · exact Or.inl ⟨hx, h⟩)
        _ ≤ (volume : Measure A.direction) (facetInteriorDomain P F) +
            (volume : Measure A.direction)
              (interior (facetEmbed P F ⁻¹' F.carrier) ∩
                ⋃ G ∈ P.facets.erase F, facetEmbed P F ⁻¹' G.carrier) :=
            measure_union_le _ _
        _ = (volume : Measure A.direction) (facetInteriorDomain P F) := by
            rw [hridge_null, add_zero]
    have hpre_eq : ((fun v : A.direction ↦ ((v +ᵥ facetBasepoint P F : A) : Euc d)) ⁻¹'
        F.carrier) = facetEmbed P F ⁻¹' F.carrier := rfl
    rw [← hvadd, hpre_eq, ← h1, ← hdom_eq]
  have hsum_facets :
      ∑ F ∈ P.facets,
        ∑ c ∈ Finset.univ.filter (fun c : S.Cell ↦ S.cellFacet c = F),
          ENNReal.ofReal (simplexVolume (S.simplex c)) =
      ∑ c : S.Cell, ENNReal.ofReal (simplexVolume (S.simplex c)) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hmem_F : S.cellFacet c ∈ P.facets := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ hmem_F]
    simp only [↓reduceIte]
    have h0 : ∑ F ∈ P.facets.erase (S.cellFacet c),
        (if S.cellFacet c = F then ENNReal.ofReal (simplexVolume (S.simplex c)) else 0) = 0 := by
      refine Finset.sum_eq_zero fun F hF ↦ ?_
      have hne : S.cellFacet c ≠ F := (Finset.mem_erase.mp hF).1.symm
      simp [hne]
    rw [h0, add_zero]
  have henn : boundaryArea P = ENNReal.ofReal (∑ c : S.Cell, simplexVolume (S.simplex c)) := by
    rw [harea_sum, Finset.sum_congr rfl fun F _ ↦ hF_vol F, hsum_facets,
      ENNReal.ofReal_sum_of_nonneg fun c _ ↦ (simplexVolume_pos (S.simplex c)).le]
  rw [henn, ENNReal.toReal_ofReal
    (Finset.sum_nonneg fun c _ ↦ (simplexVolume_pos (S.simplex c)).le)]

theorem cellVertex_injective (c : S.Cell) : Function.Injective (S.cellVertex c) := by
  intro i j hij
  have h1 := S.chart_vertex_eq c i
  have h2 := S.chart_vertex_eq c j
  rw [hij] at h1
  have hamb : S.ambientMap c ((S.simplex c).vertex i) =
      S.ambientMap c ((S.simplex c).vertex j) := h1.trans h2.symm
  exact (S.simplex c).vertex_injective (S.ambientMap_injective c hamb)

theorem exists_closedCell_preimage (x : BoundaryPoint P) :
    ∃ (c : S.Cell) (y : Euc (d - 1)), y ∈ (S.simplex c).carrier ∧ S.chart c y = x := by
  obtain ⟨c, y, hy, hamb⟩ := S.closedCell_cover_frontier x.1 x.2
  exact ⟨c, y, hy, BoundaryPoint.ext ((S.chart_val_of_mem_carrier c hy).trans hamb)⟩

theorem aemeasurable_chart_carrier (c : S.Cell) :
    AEMeasurable (S.chart c)
      ((volume : Measure (Euc (d - 1))).restrict (S.simplex c).carrier) := by
  have hcont : ContinuousOn (S.chart c) (S.simplex c).carrier := by
    refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun y₁ hy₁ y₂ hy₂ ↦ ?_).continuousOn
    rw [NNReal.coe_one, one_mul, S.dist_chart_eq_norm c hy₁ hy₂, dist_eq_norm]
  exact (hcont.aestronglyMeasurable (S.simplex c).isClosed_carrier.measurableSet).aemeasurable

/-- Measure decomposition of `boundaryHausdorffMeasure P` as the sum of pushforwards of Lebesgue
measure on `(S.simplex c).carrier` across `c : S.Cell`. -/
theorem boundaryHausdorffMeasure_eq_sum_cells :
    boundaryHausdorffMeasure P =
      ∑ c : S.Cell,
        ((volume : Measure (Euc (d - 1))).restrict (S.simplex c).carrier).map (S.chart c) := by
  have hsum_apply : ∀ (s : Finset S.Cell) (μ : S.Cell → Measure (BoundaryPoint P))
      (B : Set (BoundaryPoint P)), (∑ i ∈ s, μ i) B = ∑ i ∈ s, μ i B := by
    intro s μ B
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
  ext B hB
  rw [hsum_apply]
  -- Step 1: Decompose `boundaryHausdorffMeasure P B` over `F ∈ P.facets`:
  have hB_facets : boundaryHausdorffMeasure P B =
      ∑ F ∈ P.facets,
        (volume : Measure (facetAffineSpan P F).direction)
          (facetInteriorDomain P F ∩ (facetChartMap P S.one_le_dim F) ⁻¹' B) := by
    rw [boundaryHausdorffMeasure_apply_eq_sum_facets P S.two_le_dim B]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rw [boundaryHausdorffMeasure_facet_subset_eq_euc P S.two_le_dim F Set.inter_subset_right]
    set A := facetAffineSpan P F
    have : Nonempty A := ⟨facetBasepoint P F⟩
    have hdim : Module.finrank ℝ A.direction = d - 1 := by
      change Module.finrank ℝ (affineSpan ℝ F.carrier).direction = d - 1
      rw [direction_affineSpan]
      have := F.finrank_add_one
      omega
    have hconv_CF : Convex ℝ (facetEmbed P F ⁻¹' F.carrier) := by
      let φ_aff : A.direction →ᵃ[ℝ] Euc d :=
        A.direction.subtype.toAffineMap +
          AffineMap.const ℝ A.direction (facetBasepoint P F : Euc d)
      have hfn : facetEmbed P F = φ_aff := funext fun _ ↦ rfl
      rw [hfn]
      exact F.convex.affine_preimage φ_aff
    have hvadd := AffineSubspace.volume_preimage_coe_vadd A (facetBasepoint P F)
      (BoundaryPoint.val '' (B ∩ facetSet P F))
    have hinter_A : (BoundaryPoint.val '' (B ∩ facetSet P F)) ∩ (A : Set (Euc d)) =
        BoundaryPoint.val '' (B ∩ facetSet P F) := by
      refine Set.inter_eq_left.mpr ?_
      rintro _ ⟨x, ⟨_, hxF⟩, rfl⟩
      exact subset_affineSpan ℝ F.carrier hxF
    rw [hinter_A, hdim] at hvadd
    have hpre_eq :
        ((fun v : A.direction ↦ ((v +ᵥ facetBasepoint P F : A) : Euc d)) ⁻¹'
          (BoundaryPoint.val '' (B ∩ facetSet P F))) =
        (facetEmbed P F ⁻¹' F.carrier) ∩ (facetChartMap P S.one_le_dim F) ⁻¹' B := by
      ext v
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff, facetSet, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨x, ⟨hxB, hxF⟩, hval⟩
        have hval_emb : x.1 = facetEmbed P F v := hval
        have hvF : v ∈ facetEmbed P F ⁻¹' F.carrier := by
          show facetEmbed P F v ∈ F.carrier
          rw [← hval_emb]
          exact hxF
        obtain ⟨hchart_val, _⟩ := facetChartMap_mem_facet P S.one_le_dim F hvF
        have hchart_eq : facetChartMap P S.one_le_dim F v = x :=
          BoundaryPoint.ext (hchart_val.trans hval_emb.symm)
        exact ⟨hvF, hchart_eq ▸ hxB⟩
      · rintro ⟨hvF, hvB⟩
        obtain ⟨hchart_val, hchart_F⟩ := facetChartMap_mem_facet P S.one_le_dim F hvF
        exact ⟨facetChartMap P S.one_le_dim F v, ⟨hvB, hchart_F⟩, hchart_val⟩
    rw [← hvadd, hpre_eq]
    have hrest_int :
        (volume : Measure A.direction).restrict (facetEmbed P F ⁻¹' F.carrier) =
          (volume : Measure A.direction).restrict (interior (facetEmbed P F ⁻¹' F.carrier)) :=
      hconv_CF.restrict_eq_restrict_interior volume
    have hridge_null : (volume : Measure A.direction)
        (interior (facetEmbed P F ⁻¹' F.carrier) ∩
          ⋃ G ∈ P.facets.erase F, facetEmbed P F ⁻¹' G.carrier) = 0 := by
      rw [Set.inter_iUnion₂]
      refine nonpos_iff_eq_zero.mp ((measure_biUnion_finset_le (P.facets.erase F) _).trans ?_)
      suffices h0 : ∀ G ∈ P.facets.erase F,
          (volume : Measure A.direction)
            (interior (facetEmbed P F ⁻¹' F.carrier) ∩ facetEmbed P F ⁻¹' G.carrier) = 0 from
        (Finset.sum_eq_zero h0).le
      intro G hG
      have hne : F ≠ G := (Finset.mem_erase.mp hG).1.symm
      have hsub : interior (facetEmbed P F ⁻¹' F.carrier) ∩ facetEmbed P F ⁻¹' G.carrier ⊆
          facetEmbed P F ⁻¹' (F.carrier ∩ G.carrier) :=
        fun _ ⟨hvF, hvG⟩ ↦ ⟨(interior_subset hvF : _ ∈ facetEmbed P F ⁻¹' F.carrier), hvG⟩
      have hvadd_G := AffineSubspace.volume_preimage_coe_vadd A (facetBasepoint P F)
        (F.carrier ∩ G.carrier)
      have hinter_G : (F.carrier ∩ G.carrier) ∩ (A : Set (Euc d)) = F.carrier ∩ G.carrier :=
        Set.inter_eq_left.mpr (Set.inter_subset_left.trans (subset_affineSpan ℝ F.carrier))
      rw [hinter_G, hdim] at hvadd_G
      exact measure_mono_null hsub
        (hvadd_G.trans (facet_inter_euclideanHausdorffMeasure_eq_zero P S.two_le_dim hne))
    have hae_dom : (facetInteriorDomain P F : Set A.direction) =ᵐ[volume]
        interior (facetEmbed P F ⁻¹' F.carrier) := by
      refine ae_iff.mpr ?_
      have hsub : {v : A.direction |
          ¬ (v ∈ facetInteriorDomain P F ↔ v ∈ interior (facetEmbed P F ⁻¹' F.carrier))} ⊆
          interior (facetEmbed P F ⁻¹' F.carrier) ∩
            ⋃ G ∈ P.facets.erase F, facetEmbed P F ⁻¹' G.carrier := by
        intro v hv
        by_cases hvI : v ∈ interior (facetEmbed P F ⁻¹' F.carrier)
        · refine ⟨hvI, ?_⟩
          by_contra hvR
          exact hv ⟨fun h ↦ h.1, fun _ ↦ ⟨hvI, hvR⟩⟩
        · exfalso
          exact hv ⟨fun h ↦ absurd h.1 hvI, fun h ↦ absurd h hvI⟩
      exact measure_mono_null hsub hridge_null
    have hrest_eq : (volume : Measure A.direction).restrict (facetEmbed P F ⁻¹' F.carrier) =
        (volume : Measure A.direction).restrict (facetInteriorDomain P F) :=
      hrest_int.trans (Measure.restrict_congr_set hae_dom).symm
    have hcont_on : ContinuousOn (facetChartMap P S.one_le_dim F) (facetInteriorDomain P F) := by
      refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun v₁ hv₁ v₂ hv₂ ↦ ?_).continuousOn
      rw [NNReal.coe_one, one_mul, dist_eq_norm]
      exact (dist_facetChartMap_eq_norm P S.two_le_dim F
        (interior_subset hv₁.1) (interior_subset hv₂.1)).le
    have hm_pre : NullMeasurableSet ((facetChartMap P S.one_le_dim F) ⁻¹' B)
        ((volume : Measure A.direction).restrict (facetInteriorDomain P F)) :=
      ((hcont_on.aestronglyMeasurable
        (isOpen_facetInteriorDomain P F).measurableSet).aemeasurable.nullMeasurable hB)
    have h1 : (volume : Measure A.direction)
        ((facetEmbed P F ⁻¹' F.carrier) ∩ (facetChartMap P S.one_le_dim F) ⁻¹' B) =
        ((volume : Measure A.direction).restrict (facetEmbed P F ⁻¹' F.carrier))
          ((facetChartMap P S.one_le_dim F) ⁻¹' B) := by
      rw [Measure.restrict_apply' (F.isClosed.preimage (continuous_facetEmbed P F)).measurableSet,
        Set.inter_comm]
    have h2 : ((volume : Measure A.direction).restrict (facetInteriorDomain P F))
        ((facetChartMap P S.one_le_dim F) ⁻¹' B) =
        (volume : Measure A.direction)
          (facetInteriorDomain P F ∩ (facetChartMap P S.one_le_dim F) ⁻¹' B) := by
      rw [Measure.restrict_apply' (isOpen_facetInteriorDomain P F).measurableSet, Set.inter_comm]
    rw [h1, hrest_eq, h2]
  -- Step 2: Decompose each `facetInteriorDomain P F` into open cells `c` with `S.cellFacet c = F`:
  have hF_cells : ∀ F : P.Facet,
      (volume : Measure (facetAffineSpan P F).direction)
        (facetInteriorDomain P F ∩ (facetChartMap P S.one_le_dim F) ⁻¹' B) =
      ∑ c ∈ Finset.univ.filter (fun c : S.Cell ↦ S.cellFacet c = F),
        (((volume : Measure (Euc (d - 1))).restrict (S.simplex c).carrier).map (S.chart c)) B := by
    intro F
    set Ω_F := facetInteriorDomain P F
    set C_F := Finset.univ.filter (fun c : S.Cell ↦ S.cellFacet c = F)
    set E_B := Ω_F ∩ (facetChartMap P S.one_le_dim F) ⁻¹' B
    let ψ_F : S.Cell → Euc (d - 1) → (facetAffineSpan P F).direction := fun c y ↦
      if hc : S.cellFacet c = F then hc ▸ S.facetLinIso c y else 0
    have hψ_eq : ∀ {c : S.Cell} (hc : S.cellFacet c = F) (y : Euc (d - 1)),
        facetEmbed P F (ψ_F c y) = S.ambientMap c y := by
      intro c hc y; subst hc; simp [ψ_F, ambientMap]
    have hψ_iso_vol : ∀ c ∈ C_F, ∀ (E : Set (Euc (d - 1))), NullMeasurableSet E volume →
        (volume : Measure (facetAffineSpan P F).direction) (ψ_F c '' E) =
          (volume : Measure (Euc (d - 1))) E := by
      intro c hc E hE
      have hF_eq : S.cellFacet c = F := (Finset.mem_filter.mp hc).2
      subst hF_eq
      have hfn : ψ_F c = S.facetLinIso c := funext fun y ↦ by simp [ψ_F]
      have hpre : (S.facetLinIso c : Euc (d - 1) → _) '' E = (S.facetLinIso c).symm ⁻¹' E :=
        (S.facetLinIso c).toEquiv.image_eq_preimage_symm E
      rw [hfn, hpre]
      exact (S.facetLinIso c).symm.measurePreserving.measure_preimage hE
    have hopen_sub : ∀ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier ⊆ Ω_F := by
      intro c hc v hv
      obtain ⟨y, hy, rfl⟩ := hv
      have hF_eq : S.cellFacet c = F := (Finset.mem_filter.mp hc).2
      subst hF_eq
      have hy_eq : ψ_F c y = S.facetLinIso c y := by simp [ψ_F]
      rw [hy_eq]
      exact S.image_openCarrier_subset c y hy
    have hopen_meas : ∀ c ∈ C_F, MeasurableSet (ψ_F c '' (S.simplex c).openCarrier) := by
      intro c hc
      have hF_eq : S.cellFacet c = F := (Finset.mem_filter.mp hc).2
      subst hF_eq
      have hfn : ψ_F c = S.facetLinIso c := funext fun _ ↦ by simp [ψ_F]
      rw [hfn]
      exact ((S.facetLinIso c).toHomeomorph.isOpenMap _
        (S.simplex c).isOpen_openCarrier).measurableSet
    have hopen_disj : PairwiseDisjoint (C_F : Set S.Cell)
        (fun c ↦ (ψ_F c '' (S.simplex c).openCarrier) ∩ E_B) := by
      intro c₁ hc₁ c₂ hc₂ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨⟨y₁, hy₁, rfl⟩, _⟩ ⟨⟨y₂, hy₂, heq⟩, _⟩
      have hF₁ : S.cellFacet c₁ = F := (Finset.mem_filter.mp hc₁).2
      have hF₂ : S.cellFacet c₂ = F := (Finset.mem_filter.mp hc₂).2
      have hamb : S.ambientMap c₁ y₁ = S.ambientMap c₂ y₂ := by
        rw [← hψ_eq hF₁ y₁, ← hψ_eq hF₂ y₂, heq]
      exact Set.disjoint_left.mp (S.openCells_pairwiseDisjoint hne)
        ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hamb.symm⟩
    have hsdiff_sub : Ω_F \ (⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier) ⊆
        ⋃ c ∈ C_F, ψ_F c '' ((S.simplex c).carrier \ (S.simplex c).openCarrier) := by
      intro v ⟨hv_Ω, hv_not⟩
      have hv_F : facetEmbed P F v ∈ F.carrier :=
        (interior_subset hv_Ω.1 : v ∈ facetEmbed P F ⁻¹' F.carrier)
      obtain ⟨c, y, hy_car, hamb⟩ :=
        S.closedCell_cover_frontier (facetEmbed P F v) (F.subset_frontier hv_F)
      have hc_F : S.cellFacet c = F := by
        by_contra hne
        have hG : facetEmbed P F v ∈ (S.cellFacet c).carrier :=
          hamb ▸ S.image_carrier_subset c y hy_car
        exact hv_Ω.2 (Set.mem_iUnion₂.mpr
          ⟨S.cellFacet c, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hG⟩)
      have hc_mem : c ∈ C_F := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc_F⟩
      have hψ_y : ψ_F c y = v := by
        have h1 := (hψ_eq hc_F y).trans hamb
        dsimp only [facetEmbed] at h1
        exact Subtype.ext (add_right_cancel h1)
      have hy_not_op : y ∉ (S.simplex c).openCarrier := fun hy_op ↦
        hv_not (Set.mem_iUnion₂.mpr ⟨c, hc_mem, y, hy_op, hψ_y⟩)
      exact Set.mem_iUnion₂.mpr ⟨c, hc_mem, y, ⟨hy_car, hy_not_op⟩, hψ_y⟩
    have hsdiff_null : (volume : Measure (facetAffineSpan P F).direction)
        (E_B \ ⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier) = 0 := by
      have hsub1 : E_B \ (⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier) ⊆
          Ω_F \ (⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier) :=
        Set.sdiff_subset_sdiff Set.inter_subset_left subset_rfl
      refine nonpos_iff_eq_zero.mp ((measure_mono (hsub1.trans hsdiff_sub)).trans ?_)
      refine (measure_biUnion_finset_le C_F _).trans ?_
      suffices h0 : ∀ c ∈ C_F,
          (volume : Measure (facetAffineSpan P F).direction)
            (ψ_F c '' ((S.simplex c).carrier \ (S.simplex c).openCarrier)) = 0 from
        (Finset.sum_eq_zero h0).le
      intro c hc
      rw [hψ_iso_vol c hc _ ((S.simplex c).isClosed_carrier.measurableSet.diff
        (S.simplex c).isOpen_openCarrier.measurableSet).nullMeasurableSet]
      exact (S.simplex c).volume_carrier_sdiff_openCarrier
    have hcont_on : ContinuousOn (facetChartMap P S.one_le_dim F) Ω_F := by
      refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun v₁ hv₁ v₂ hv₂ ↦ ?_).continuousOn
      rw [NNReal.coe_one, one_mul, dist_eq_norm]
      exact (dist_facetChartMap_eq_norm P S.two_le_dim F
        (interior_subset hv₁.1) (interior_subset hv₂.1)).le
    have hm_EB : NullMeasurableSet E_B volume := by
      have hm1 : NullMeasurableSet ((facetChartMap P S.one_le_dim F) ⁻¹' B)
          ((volume : Measure (facetAffineSpan P F).direction).restrict Ω_F) :=
        (hcont_on.aestronglyMeasurable
          (isOpen_facetInteriorDomain P F).measurableSet).aemeasurable.nullMeasurable hB
      exact nullMeasurableSet_inter_of_restrict (isOpen_facetInteriorDomain P F).measurableSet hm1
    have hvol_EB : (volume : Measure (facetAffineSpan P F).direction) E_B =
        (volume : Measure (facetAffineSpan P F).direction)
          (⋃ c ∈ C_F, (ψ_F c '' (S.simplex c).openCarrier) ∩ E_B) := by
      have heq_inter : (⋃ c ∈ C_F, (ψ_F c '' (S.simplex c).openCarrier) ∩ E_B) =
          (⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier) ∩ E_B := by
        ext v
        simp only [Set.mem_iUnion, Set.mem_inter_iff]
        exact ⟨fun ⟨c, hc, hv1, hv2⟩ ↦ ⟨⟨c, hc, hv1⟩, hv2⟩,
          fun ⟨⟨c, hc, hv1⟩, hv2⟩ ↦ ⟨c, hc, hv1, hv2⟩⟩
      rw [heq_inter]
      apply le_antisymm _ (measure_mono Set.inter_subset_right)
      calc (volume : Measure (facetAffineSpan P F).direction) E_B
          ≤ (volume : Measure (facetAffineSpan P F).direction)
              (((⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier) ∩ E_B) ∪
                (E_B \ ⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier)) :=
            measure_mono (fun v hv ↦ by
              by_cases h : v ∈ ⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier
              · exact Or.inl ⟨h, hv⟩
              · exact Or.inr ⟨hv, h⟩)
        _ ≤ (volume : Measure (facetAffineSpan P F).direction)
              ((⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier) ∩ E_B) +
            (volume : Measure (facetAffineSpan P F).direction)
              (E_B \ ⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier) :=
            measure_union_le _ _
        _ = (volume : Measure (facetAffineSpan P F).direction)
              ((⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier) ∩ E_B) := by
            rw [hsdiff_null, add_zero]
    rw [hvol_EB, measure_biUnion_finset₀ hopen_disj.aedisjoint
      (fun c hc ↦ (hopen_meas c hc).nullMeasurableSet.inter hm_EB)]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hF_eq : S.cellFacet c = F := (Finset.mem_filter.mp hc).2
    subst hF_eq
    have himg_eq : (ψ_F c '' (S.simplex c).openCarrier) ∩ E_B =
        S.facetLinIso c '' ((S.simplex c).openCarrier ∩ S.chart c ⁻¹' B) := by
      ext v
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, ⟨_, hvB⟩⟩
        have hy_eq : ψ_F c y = S.facetLinIso c y := by simp [ψ_F]
        rw [hy_eq] at hvB ⊢
        exact ⟨y, ⟨hy, hvB⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hyB⟩, rfl⟩
        have hy_eq : ψ_F c y = S.facetLinIso c y := by simp [ψ_F]
        exact ⟨⟨y, hy, hy_eq⟩, ⟨S.image_openCarrier_subset c y hy, hyB⟩⟩
    have hfn : ψ_F c = S.facetLinIso c := funext fun _ ↦ by simp [ψ_F]
    have hm_chart_B : NullMeasurableSet ((S.simplex c).openCarrier ∩ S.chart c ⁻¹' B) volume := by
      have hm0 := (S.aemeasurable_chart_carrier c).nullMeasurable hB
      have hm1 := nullMeasurableSet_inter_of_restrict
        (S.simplex c).isClosed_carrier.measurableSet hm0
      have heq_set : (S.simplex c).openCarrier ∩ S.chart c ⁻¹' B =
          (S.simplex c).openCarrier ∩ ((S.simplex c).carrier ∩ S.chart c ⁻¹' B) := by
        ext y
        simp only [Set.mem_inter_iff]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, (S.simplex c).openCarrier_subset_carrier h1, h2⟩,
          fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
      rw [heq_set]
      exact (S.simplex c).isOpen_openCarrier.measurableSet.nullMeasurableSet.inter hm1
    rw [himg_eq, ← hfn, hψ_iso_vol c hc _ hm_chart_B,
      Measure.map_apply_of_aemeasurable (S.aemeasurable_chart_carrier c) hB,
      Measure.restrict_apply' (S.simplex c).isClosed_carrier.measurableSet, Set.inter_comm]
    -- `openCarrier ∩ B'` and `carrier ∩ B'` differ by a subset of `carrier \ openCarrier`:
    apply le_antisymm
      (measure_mono (Set.inter_subset_inter_right _ (S.simplex c).openCarrier_subset_carrier))
    calc (volume : Measure (Euc (d - 1))) (S.chart c ⁻¹' B ∩ (S.simplex c).carrier)
        ≤ (volume : Measure (Euc (d - 1)))
            ((S.chart c ⁻¹' B ∩ (S.simplex c).openCarrier) ∪
              ((S.simplex c).carrier \ (S.simplex c).openCarrier)) :=
          measure_mono (fun y ⟨hyB, hyC⟩ ↦ by
            by_cases h : y ∈ (S.simplex c).openCarrier
            · exact Or.inl ⟨hyB, h⟩
            · exact Or.inr ⟨hyC, h⟩)
      _ ≤ (volume : Measure (Euc (d - 1))) (S.chart c ⁻¹' B ∩ (S.simplex c).openCarrier) +
          (volume : Measure (Euc (d - 1)))
            ((S.simplex c).carrier \ (S.simplex c).openCarrier) :=
          measure_union_le _ _
      _ = (volume : Measure (Euc (d - 1))) (S.chart c ⁻¹' B ∩ (S.simplex c).openCarrier) := by
          rw [(S.simplex c).volume_carrier_sdiff_openCarrier, add_zero]
  rw [hB_facets, Finset.sum_congr rfl fun F _ ↦ hF_cells F]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hmem_F : S.cellFacet c ∈ P.facets := Finset.mem_univ _
  rw [← Finset.add_sum_erase _ _ hmem_F]
  simp only [↓reduceIte]
  have h0 : ∑ F ∈ P.facets.erase (S.cellFacet c),
      (if S.cellFacet c = F then
        (((volume : Measure (Euc (d - 1))).restrict (S.simplex c).carrier).map (S.chart c)) B
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun F hF ↦ ?_
    have hne : S.cellFacet c ≠ F := (Finset.mem_erase.mp hF).1.symm
    simp [hne]
  rw [h0, add_zero]

theorem integral_boundaryMeasure_eq_sum_cells_of_continuous {u : BoundaryPoint P → ℝ}
    (hu : Continuous u) :
    ∫ x, u x ∂(boundaryMeasure P) =
      ((boundaryArea P).toReal)⁻¹ *
        ∑ c : S.Cell,
          ∫ y in (S.simplex c).carrier, u (S.chart c y) ∂(volume : Measure (Euc (d - 1))) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hu.continuousOn
  have hu_bdd : ∀ x : BoundaryPoint P, ‖u x‖ ≤ B := fun x ↦ hB x (Set.mem_univ x)
  have hsum_apply : ∀ (s : Finset S.Cell) (μ : S.Cell → Measure (BoundaryPoint P))
      (E : Set (BoundaryPoint P)), (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
    intro s μ E
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
  have hsum_meas : ∀ (s : Finset S.Cell),
      ∫ x, u x ∂(∑ c ∈ s,
        ((volume : Measure (Euc (d - 1))).restrict (S.simplex c).carrier).map (S.chart c)) =
      ∑ c ∈ s,
        ∫ y in (S.simplex c).carrier, u (S.chart c y) ∂(volume : Measure (Euc (d - 1))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert c s hc ih =>
      let μ_c : Measure (BoundaryPoint P) :=
        ((volume : Measure (Euc (d - 1))).restrict (S.simplex c).carrier).map (S.chart c)
      let μ_s : Measure (BoundaryPoint P) :=
        ∑ c' ∈ s,
          ((volume : Measure (Euc (d - 1))).restrict (S.simplex c').carrier).map (S.chart c')
      have hfin_c : IsFiniteMeasure μ_c := by
        refine ⟨?_⟩
        rw [Measure.map_apply_of_aemeasurable (S.aemeasurable_chart_carrier c) MeasurableSet.univ,
          Set.preimage_univ, Measure.restrict_apply_univ]
        exact (S.simplex c).isCompact_carrier.measure_lt_top
      have hfin_s : IsFiniteMeasure μ_s := by
        refine ⟨?_⟩
        dsimp only [μ_s]
        rw [hsum_apply]
        refine ENNReal.sum_lt_top.mpr fun c' _ ↦ ?_
        rw [Measure.map_apply_of_aemeasurable (S.aemeasurable_chart_carrier c') MeasurableSet.univ,
          Set.preimage_univ, Measure.restrict_apply_univ]
        exact (S.simplex c').isCompact_carrier.measure_lt_top
      have hint_c : Integrable u μ_c :=
        Integrable.of_bound hu.measurable.aestronglyMeasurable B (Eventually.of_forall hu_bdd)
      have hint_s : Integrable u μ_s :=
        Integrable.of_bound hu.measurable.aestronglyMeasurable B (Eventually.of_forall hu_bdd)
      rw [Finset.sum_insert hc, integral_add_measure hint_c hint_s, ih, Finset.sum_insert hc,
        integral_map (S.aemeasurable_chart_carrier c) hu.measurable.aestronglyMeasurable]
  rw [boundaryMeasure, MeasureTheory.integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    S.boundaryHausdorffMeasure_eq_sum_cells, hsum_meas Finset.univ]

/-- Conforming well-definedness of affine extensions across shared faces of `S`. -/
theorem affineExt_chart_congr {c₁ c₂ : S.Cell} {y₁ y₂ : Euc (d - 1)}
    (hy₁ : y₁ ∈ (S.simplex c₁).carrier) (hy₂ : y₂ ∈ (S.simplex c₂).carrier)
    (hchart : S.chart c₁ y₁ = S.chart c₂ y₂) (f : S.Vert → ℝ) :
    affineExt (S.simplex c₁) (f ∘ S.cellVertex c₁) y₁ =
      affineExt (S.simplex c₂) (f ∘ S.cellVertex c₂) y₂ := by
  have hamb : S.ambientMap c₁ y₁ = S.ambientMap c₂ y₂ :=
    (S.chart_val_of_mem_carrier c₁ hy₁).symm.trans
      ((congrArg BoundaryPoint.val hchart).trans (S.chart_val_of_mem_carrier c₂ hy₂))
  have hfib : ∀ (c : S.Cell) (y : Euc (d - 1)),
      affineExt (S.simplex c) (f ∘ S.cellVertex c) y =
        ∑ v : S.Vert, f v *
          ∑ i ∈ Finset.univ.filter (fun i ↦ S.cellVertex c i = v),
            baryCoord (S.simplex c) i y := by
    intro c y
    unfold affineExt
    dsimp only [Function.comp_apply]
    rw [← Finset.sum_fiberwise_of_maps_to (g := S.cellVertex c) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2]
  rw [hfib c₁ y₁, hfib c₂ y₂]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  congr 1
  by_cases hex₁ : ∃ i₁ : Fin d, S.cellVertex c₁ i₁ = v ∧ baryCoord (S.simplex c₁) i₁ y₁ ≠ 0
  · obtain ⟨i₁, hi₁_v, hi₁_ne⟩ := hex₁
    obtain ⟨i₂, hb_eq, hv_eq⟩ := S.chart_gluing c₁ c₂ y₁ hy₁ y₂ hy₂ hamb i₁ hi₁_ne
    have hi₂_v : S.cellVertex c₂ i₂ = v := hv_eq.symm.trans hi₁_v
    have hf₁ : Finset.univ.filter (fun i ↦ S.cellVertex c₁ i = v) = {i₁} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ S.cellVertex_injective c₁ (h.trans hi₁_v.symm), fun h ↦ h ▸ hi₁_v⟩
    have hf₂ : Finset.univ.filter (fun j ↦ S.cellVertex c₂ j = v) = {i₂} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ S.cellVertex_injective c₂ (h.trans hi₂_v.symm), fun h ↦ h ▸ hi₂_v⟩
    rw [hf₁, hf₂, Finset.sum_singleton, Finset.sum_singleton, hb_eq]
  · push Not at hex₁
    have h0₁ : ∑ i ∈ Finset.univ.filter (fun i ↦ S.cellVertex c₁ i = v),
        baryCoord (S.simplex c₁) i y₁ = 0 :=
      Finset.sum_eq_zero fun i hi ↦ hex₁ i (Finset.mem_filter.mp hi).2
    have h0₂ : ∑ j ∈ Finset.univ.filter (fun j ↦ S.cellVertex c₂ j = v),
        baryCoord (S.simplex c₂) j y₂ = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_v := (Finset.mem_filter.mp hj).2
      by_contra hj_ne
      obtain ⟨i₁, hb_eq, hv_eq⟩ := S.chart_gluing c₂ c₁ y₂ hy₂ y₁ hy₁ hamb.symm j hj_ne
      exact hj_ne (hb_eq.symm.trans (hex₁ i₁ (hv_eq.symm.trans hj_v)))
    rw [h0₁, h0₂]

/-- Conforming piecewise-affine $P_1$ extension $\tilde{f} : \partial P \to \mathbb{R}$ on `S`. -/
def ext (f : S.Vert → ℝ) (x : BoundaryPoint P) : ℝ :=
  let h := S.exists_closedCell_preimage x
  affineExt (S.simplex h.choose) (f ∘ S.cellVertex h.choose) h.choose_spec.choose

theorem ext_chart {c : S.Cell} {y : Euc (d - 1)} (hy : y ∈ (S.simplex c).carrier)
    (f : S.Vert → ℝ) :
    S.ext f (S.chart c y) = affineExt (S.simplex c) (f ∘ S.cellVertex c) y := by
  let h := S.exists_closedCell_preimage (S.chart c y)
  exact S.affineExt_chart_congr h.choose_spec.choose_spec.1 hy h.choose_spec.choose_spec.2 f

@[simp]
theorem ext_vertPoint (f : S.Vert → ℝ) (v : S.Vert) :
    S.ext f (S.vertPoint v) = f v := by
  obtain ⟨⟨c, i⟩, rfl⟩ := S.vertex_surjective v
  rw [← S.chart_vertex c i, S.ext_chart ((S.simplex c).vertex_mem_carrier i), affineExt_vertex]
  rfl

theorem ext_sub_const (f : S.Vert → ℝ) (m : ℝ) (x : BoundaryPoint P) :
    S.ext (fun v ↦ f v - m) x = S.ext f x - m := by
  obtain ⟨c, y, hy, rfl⟩ := S.exists_closedCell_preimage x
  rw [S.ext_chart hy, S.ext_chart hy]
  unfold affineExt
  dsimp only [Function.comp_apply]
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_baryCoord_eq_one, mul_one]

/-- Local shared-cell subisometry around any `p : BoundaryPoint P`. -/
theorem local_shared_cell (p : BoundaryPoint P) :
    ∃ r_p : ℝ, 0 < r_p ∧
      ∀ z ∈ Metric.ball p r_p, ∃ (c : S.Cell) (x_p x_z : Euc (d - 1)),
        x_p ∈ (S.simplex c).carrier ∧ x_z ∈ (S.simplex c).carrier ∧
        S.chart c x_p = p ∧ S.chart c x_z = z ∧ ‖x_z - x_p‖ = dist p z := by
  let bad : Finset S.Cell := Finset.univ.filter fun c ↦ p ∉ S.closedCell c
  let K_bad : Set (BoundaryPoint P) := ⋃ c ∈ bad, S.closedCell c
  have hK_closed : IsClosed K_bad := isClosed_biUnion_finset fun c _ ↦ S.isClosed_closedCell c
  have hp_compl : p ∈ K_badᶜ := by
    simp only [K_bad, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    intro c hc hpC
    exact (Finset.mem_filter.mp hc).2 hpC
  obtain ⟨r_p, hr_p, hball⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl p hp_compl
  refine ⟨r_p, hr_p, fun z hz ↦ ?_⟩
  obtain ⟨c, x_z, hx_z, hcz⟩ := S.exists_closedCell_preimage z
  have hp_C : p ∈ S.closedCell c := by
    by_contra hp_not
    have hc_bad : c ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hp_not⟩
    exact hball hz (Set.mem_iUnion₂.mpr ⟨c, hc_bad, x_z, hx_z, hcz⟩)
  obtain ⟨x_p, hx_p, hcp⟩ := hp_C
  refine ⟨c, x_p, x_z, hx_p, hx_z, hcp, hcz, ?_⟩
  rw [norm_sub_rev, ← S.dist_chart_eq_norm c hx_p hx_z, hcp, hcz]

/-- Maximum Euclidean cell-gradient norm
$\max_{c \in \mathcal{T}} \|\nabla(\tilde{f} \circ \iota_c)\|_2$. -/
def maxExtGradNorm (f : S.Vert → ℝ) : ℝ :=
  (Finset.univ : Finset S.Cell).sup' ⟨S.cell_nonempty.some, Finset.mem_univ _⟩
    fun c ↦ ‖affineExtGrad (S.simplex c) (f ∘ S.cellVertex c)‖

theorem norm_affineExtGrad_le_maxExtGradNorm (f : S.Vert → ℝ) (c : S.Cell) :
    ‖affineExtGrad (S.simplex c) (f ∘ S.cellVertex c)‖ ≤ S.maxExtGradNorm f :=
  Finset.le_sup' (fun c : S.Cell ↦ ‖affineExtGrad (S.simplex c) (f ∘ S.cellVertex c)‖)
    (Finset.mem_univ c)

theorem maxExtGradNorm_nonneg (f : S.Vert → ℝ) : 0 ≤ S.maxExtGradNorm f :=
  (norm_nonneg _).trans (S.norm_affineExtGrad_le_maxExtGradNorm f S.cell_nonempty.some)

theorem continuous_ext (f : S.Vert → ℝ) : Continuous (S.ext f) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  set L := S.maxExtGradNorm f
  have hL_nn : 0 ≤ L := S.maxExtGradNorm_nonneg f
  have hL1_pos : 0 < L + 1 := by linarith
  obtain ⟨r_p, hr_p, hrad⟩ := S.local_shared_cell p
  refine ⟨min r_p (ε / (L + 1)), lt_min hr_p (div_pos hε hL1_pos), fun z hz ↦ ?_⟩
  have hz_r : z ∈ Metric.ball p r_p := Metric.ball_subset_ball (min_le_left _ _) hz
  have hz_ε : dist z p < ε / (L + 1) := lt_of_lt_of_le hz (min_le_right _ _)
  obtain ⟨c, x_p, x_z, hxp, hxz, hcp, hcz, hnorm_eq⟩ := hrad z hz_r
  rw [Real.dist_eq, ← hcz, ← hcp, S.ext_chart hxz f, S.ext_chart hxp f, affineExt_sub_eq_inner]
  calc |⟪affineExtGrad (S.simplex c) (f ∘ S.cellVertex c), x_z - x_p⟫|
      ≤ ‖affineExtGrad (S.simplex c) (f ∘ S.cellVertex c)‖ * ‖x_z - x_p‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ L * dist z p := by
        rw [hnorm_eq, dist_comm p z]
        exact mul_le_mul_of_nonneg_right (S.norm_affineExtGrad_le_maxExtGradNorm f c) dist_nonneg
    _ ≤ (L + 1) * dist z p := by nlinarith [dist_nonneg (x := z) (y := p)]
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hz_ε hL1_pos
    _ = ε := mul_div_cancel₀ ε hL1_pos.ne'

/-- Global Lipschitz regularity of `S.ext f` on `(BoundaryPoint P, d_∂P)`. -/
theorem lipschitzWith_ext (f : S.Vert → ℝ) :
    LipschitzWith (S.maxExtGradNorm f).toNNReal (S.ext f) := by
  set L := S.maxExtGradNorm f
  have hL_nn : 0 ≤ L := S.maxExtGradNorm_nonneg f
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal L hL_nn, Real.dist_eq]
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · have hd_pos : 0 < dist x y := dist_pos.mpr hxy
    obtain ⟨γ, hγ⟩ := (thm_boundary_geodesic_proper P S.two_le_dim).2.2.2 x y
    let T_set : Set ℝ :=
      {t ∈ Set.Icc (0 : ℝ) 1 | |S.ext f (γ t) - S.ext f x| ≤ L * (t * dist x y)}
    have h0_mem : (0 : ℝ) ∈ T_set := by
      refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [hγ.source, sub_self, abs_zero, zero_mul, mul_zero]
    have hT_closed : IsClosed T_set := by
      have hcont_lhs : ContinuousOn (fun t : ℝ ↦ |S.ext f (γ t) - S.ext f x|) (Set.Icc 0 1) :=
        continuous_abs.comp_continuousOn
          (((S.continuous_ext f).comp_continuousOn hγ.continuousOn).sub continuousOn_const)
      have hcont_rhs : ContinuousOn (fun t : ℝ ↦ L * (t * dist x y)) (Set.Icc 0 1) := by fun_prop
      exact isClosed_Icc.isClosed_le hcont_lhs hcont_rhs
    have hT_comp : IsCompact T_set := isCompact_Icc.of_isClosed_subset hT_closed fun _ ht ↦ ht.1
    set t_star := sSup T_set
    have ht_star_mem : t_star ∈ T_set := hT_comp.sSup_mem ⟨0, h0_mem⟩
    have ht_star_eq_one : t_star = 1 := by
      by_contra hne1
      have ht_lt_one : t_star < 1 := lt_of_le_of_ne ht_star_mem.1.2 hne1
      obtain ⟨r_p, hr_p, hrad⟩ := S.local_shared_cell (γ t_star)
      let δ : ℝ := min (1 - t_star) (r_p / (2 * dist x y))
      have hδ_pos : 0 < δ := lt_min (sub_pos.mpr ht_lt_one) (by positivity)
      let t' : ℝ := t_star + δ
      have ht'_Icc : t' ∈ Set.Icc (0 : ℝ) 1 := by
        refine ⟨add_nonneg ht_star_mem.1.1 hδ_pos.le, ?_⟩
        have hle : δ ≤ 1 - t_star := min_le_left _ _
        dsimp only [t']
        linarith
      have hdist_step : dist (γ t_star) (γ t') = δ * dist x y := by
        rw [hγ.dist_eq t_star ht_star_mem.1 t' ht'_Icc, abs_sub_comm,
          abs_of_pos (by dsimp only [t']; linarith)]
        dsimp only [t']
        ring
      have hmem_ball : γ t' ∈ Metric.ball (γ t_star) r_p := by
        rw [Metric.mem_ball, dist_comm, hdist_step]
        have hδ_le : δ ≤ r_p / (2 * dist x y) := min_le_right _ _
        calc δ * dist x y
            ≤ (r_p / (2 * dist x y)) * dist x y := mul_le_mul_of_nonneg_right hδ_le hd_pos.le
          _ = r_p / 2 := by field_simp [hd_pos.ne']
          _ < r_p := half_lt_self hr_p
      obtain ⟨c, x_p, x_z, hxp, hxz, hcp, hcz, hnorm_eq⟩ := hrad (γ t') hmem_ball
      have hstep_f : |S.ext f (γ t') - S.ext f (γ t_star)| ≤ L * (δ * dist x y) := by
        rw [← hcz, ← hcp, S.ext_chart hxz f, S.ext_chart hxp f, affineExt_sub_eq_inner]
        calc |⟪affineExtGrad (S.simplex c) (f ∘ S.cellVertex c), x_z - x_p⟫|
            ≤ ‖affineExtGrad (S.simplex c) (f ∘ S.cellVertex c)‖ * ‖x_z - x_p‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ L * (δ * dist x y) := by
              rw [hnorm_eq, hdist_step]
              exact mul_le_mul_of_nonneg_right (S.norm_affineExtGrad_le_maxExtGradNorm f c)
                (by positivity)
      have ht'_mem : t' ∈ T_set := by
        refine ⟨ht'_Icc, ?_⟩
        calc |S.ext f (γ t') - S.ext f x|
            = |(S.ext f (γ t') - S.ext f (γ t_star)) + (S.ext f (γ t_star) - S.ext f x)| := by
              ring_nf
          _ ≤ |S.ext f (γ t') - S.ext f (γ t_star)| + |S.ext f (γ t_star) - S.ext f x| :=
              abs_add_le _ _
          _ ≤ L * (δ * dist x y) + L * (t_star * dist x y) := add_le_add hstep_f ht_star_mem.2
          _ = L * (t' * dist x y) := by dsimp only [t']; ring
      have hle_sup : t' ≤ t_star := le_csSup (hT_comp.bddAbove) ht'_mem
      dsimp only [t'] at hle_sup
      linarith
    have h1_mem : (1 : ℝ) ∈ T_set := ht_star_eq_one ▸ ht_star_mem
    have hres := h1_mem.2
    rw [hγ.target, one_mul] at hres
    rw [abs_sub_comm]
    exact hres

/-- Barycentric vertex weight $m_{\mathrm{bar}}^{\mathcal{T}}(\{v\})$ on `S`. -/
def baryWeight (v : S.Vert) : ℝ :=
  (1 / ((d : ℝ) * (boundaryArea P).toReal)) *
    ∑ c : S.Cell,
      ∑ _i ∈ Finset.univ.filter (fun i ↦ S.cellVertex c i = v),
        simplexVolume (S.simplex c)

theorem baryWeight_pos (v : S.Vert) : 0 < S.baryWeight v := by
  obtain ⟨⟨c₀, i₀⟩, rfl⟩ := S.vertex_surjective v
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr S.one_le_dim
  have hA_pos : 0 < (boundaryArea P).toReal := S.boundaryArea_toReal_pos
  unfold baryWeight
  refine mul_pos (one_div_pos.mpr (mul_pos hd_pos hA_pos)) ?_
  have h_inner : 0 < ∑ _i ∈ Finset.univ.filter (fun i ↦ S.cellVertex c₀ i = S.cellVertex c₀ i₀),
      simplexVolume (S.simplex c₀) := by
    have hmem : i₀ ∈ Finset.univ.filter (fun i ↦ S.cellVertex c₀ i = S.cellVertex c₀ i₀) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩
    exact lt_of_lt_of_le (simplexVolume_pos (S.simplex c₀))
      (Finset.single_le_sum (f := fun _ ↦ simplexVolume (S.simplex c₀))
        (fun _ _ ↦ (simplexVolume_pos (S.simplex c₀)).le) hmem)
  exact lt_of_lt_of_le h_inner
    (Finset.single_le_sum
      (f := fun c ↦ ∑ _i ∈ Finset.univ.filter (fun i ↦ S.cellVertex c i = S.cellVertex c₀ i₀),
        simplexVolume (S.simplex c))
      (fun c _ ↦ Finset.sum_nonneg fun _ _ ↦ (simplexVolume_pos (S.simplex c)).le)
      (Finset.mem_univ c₀))

theorem sum_baryWeight_eq_one : ∑ v : S.Vert, S.baryWeight v = 1 := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr S.one_le_dim
  have hA_pos : 0 < (boundaryArea P).toReal := S.boundaryArea_toReal_pos
  unfold baryWeight
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hcell : ∀ c : S.Cell,
      (∑ v : S.Vert, ∑ _i ∈ Finset.univ.filter (fun i ↦ S.cellVertex c i = v),
        simplexVolume (S.simplex c)) = (d : ℝ) * simplexVolume (S.simplex c) := by
    intro c
    rw [Finset.sum_fiberwise_of_maps_to (g := S.cellVertex c) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  simp_rw [hcell, ← Finset.mul_sum, S.sum_simplexVolume_eq_boundaryArea]
  field_simp [hd_pos.ne', hA_pos.ne']

theorem integral_ext_eq_sum_baryWeight (f : S.Vert → ℝ) :
    ∫ x, S.ext f x ∂(boundaryMeasure P) = ∑ v : S.Vert, f v * S.baryWeight v := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr S.one_le_dim
  have hA_pos : 0 < (boundaryArea P).toReal := S.boundaryArea_toReal_pos
  rw [S.integral_boundaryMeasure_eq_sum_cells_of_continuous (S.continuous_ext f)]
  have hcell : ∀ c : S.Cell,
      ∫ y in (S.simplex c).carrier, S.ext f (S.chart c y) ∂(volume : Measure (Euc (d - 1))) =
        (simplexVolume (S.simplex c) / (d : ℝ)) * ∑ i : Fin d, f (S.cellVertex c i) := by
    intro c
    have hcongr : Set.EqOn (fun y ↦ S.ext f (S.chart c y))
        (affineExt (S.simplex c) (f ∘ S.cellVertex c)) (S.simplex c).carrier :=
      fun y hy ↦ S.ext_chart hy f
    rw [setIntegral_congr_fun (S.simplex c).isClosed_carrier.measurableSet hcongr,
      (lem_simplex_fem_mass_grad S.two_le_dim (S.simplex c) (f ∘ S.cellVertex c)).2.2.1]
    rfl
  simp_rw [hcell]
  unfold baryWeight
  rw [Finset.mul_sum]
  have hrhs_v : ∀ v : S.Vert,
      f v * ((1 / ((d : ℝ) * (boundaryArea P).toReal)) *
        ∑ c : S.Cell, ∑ _i ∈ Finset.univ.filter (fun i ↦ S.cellVertex c i = v),
          simplexVolume (S.simplex c)) =
      ∑ c : S.Cell, f v * ((1 / ((d : ℝ) * (boundaryArea P).toReal)) *
        ∑ _i ∈ Finset.univ.filter (fun i ↦ S.cellVertex c i = v),
          simplexVolume (S.simplex c)) := fun v ↦ by
    simp_rw [Finset.mul_sum]
  simp_rw [hrhs_v]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hfib : (∑ v : S.Vert,
      f v * ((1 / ((d : ℝ) * (boundaryArea P).toReal)) *
        ∑ _i ∈ Finset.univ.filter (fun i ↦ S.cellVertex c i = v),
          simplexVolume (S.simplex c))) =
      (1 / ((d : ℝ) * (boundaryArea P).toReal)) *
        (simplexVolume (S.simplex c) * ∑ i : Fin d, f (S.cellVertex c i)) := by
    have h1 : ∀ v : S.Vert,
        f v * ((1 / ((d : ℝ) * (boundaryArea P).toReal)) *
          ∑ _i ∈ Finset.univ.filter (fun i ↦ S.cellVertex c i = v),
            simplexVolume (S.simplex c)) =
        (1 / ((d : ℝ) * (boundaryArea P).toReal)) *
          ∑ i ∈ Finset.univ.filter (fun i ↦ S.cellVertex c i = v),
            simplexVolume (S.simplex c) * f (S.cellVertex c i) := by
      intro v
      rw [← mul_assoc, mul_comm (f v), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [(Finset.mem_filter.mp hi).2, mul_comm]
    simp_rw [h1, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_fiberwise_of_maps_to (g := S.cellVertex c) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  rw [hfib]
  field_simp [hd_pos.ne', hA_pos.ne']

/-- Barycentric vertex mean $\mathbb{E}_{m_{\mathrm{bar}}^{\mathcal{T}}}[f]$. -/
def baryMean (f : S.Vert → ℝ) : ℝ :=
  ∑ v : S.Vert, f v * S.baryWeight v

/-- Barycentric vertex variance $\operatorname{Var}_{m_{\mathrm{bar}}^{\mathcal{T}}}(f)$. -/
def baryVar (f : S.Vert → ℝ) : ℝ :=
  ∑ v : S.Vert, (f v - S.baryMean f) ^ 2 * S.baryWeight v

/-- Consistent $P_1$ mass form
$\mathcal{M}^{\mathcal{T}}(f) := \int_{\partial P} \tilde{f}^2\,d\mu$. -/
def massForm (f : S.Vert → ℝ) : ℝ :=
  ∫ x, (S.ext f x) ^ 2 ∂(boundaryMeasure P)

/-- Conforming $P_1$ Dirichlet energy
$\mathcal{E}_{P_1}^{\mathcal{T}}(f) := \int_{\partial P} |\nabla \tilde{f}|^2 \, d\mu$. -/
def dirichletEnergyP1 (f : S.Vert → ℝ) : ℝ :=
  ∫ x, ((TauCeti.localLipschitzConstant (S.ext f) x).toReal) ^ 2 ∂(boundaryMeasure P)

/-- Altitude-weighted discrete Dirichlet energy $\mathcal{E}_{\mathrm{alt}}^{\mathcal{T}}(f)$
(`AlexandrovSpectralPolytopes-2026.tex` L451, L718, L757). -/
def altitudeEnergy (f : S.Vert → ℝ) : ℝ :=
  ((boundaryArea P).toReal)⁻¹ *
    ∑ c : S.Cell,
      simplexVolume (S.simplex c) *
        ((1 / (d : ℝ)) * (∑ r : Fin d, (simplexAltitude (S.simplex c) r)⁻¹ ^ 2) *
          ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·),
            (f (S.cellVertex c i) - f (S.cellVertex c j)) ^ 2)

theorem baryMean_sub_baryMean (f : S.Vert → ℝ) :
    S.baryMean (fun v ↦ f v - S.baryMean f) = 0 := by
  unfold baryMean
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, S.sum_baryWeight_eq_one, mul_one,
    sub_self]

theorem baryVar_sub_const {P : ConvexPolytope d} (S : FacetSubdivision P)
    (f : S.Vert → ℝ) (m : ℝ) :
    S.baryVar (fun v ↦ f v - m) = S.baryVar f := by
  have hm : S.baryMean (fun v ↦ f v - m) = S.baryMean f - m := by
    unfold baryMean
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, S.sum_baryWeight_eq_one, mul_one]
  unfold baryVar
  rw [hm]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem baryVar_eq_sum_sq_of_baryMean_eq_zero {f : S.Vert → ℝ} (hmean : S.baryMean f = 0) :
    S.baryVar f = ∑ v : S.Vert, (f v) ^ 2 * S.baryWeight v := by
  unfold baryVar
  simp [hmean]

theorem massForm_eq_sum_cells (f : S.Vert → ℝ) :
    S.massForm f =
      (1 / ((d : ℝ) * ((d : ℝ) + 1) * (boundaryArea P).toReal)) *
        ∑ c : S.Cell,
          simplexVolume (S.simplex c) *
            ((∑ i : Fin d, (f (S.cellVertex c i)) ^ 2) +
              (∑ i : Fin d, f (S.cellVertex c i)) ^ 2) := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr S.one_le_dim
  have hd1_pos : 0 < (d : ℝ) + 1 := by positivity
  have hA_pos : 0 < (boundaryArea P).toReal := S.boundaryArea_toReal_pos
  unfold massForm
  have hcont_sq : Continuous (fun x ↦ (S.ext f x) ^ 2) := (S.continuous_ext f).pow 2
  rw [S.integral_boundaryMeasure_eq_sum_cells_of_continuous hcont_sq]
  have hcell : ∀ c : S.Cell,
      ∫ y in (S.simplex c).carrier, (S.ext f (S.chart c y)) ^ 2 ∂(volume : Measure (Euc (d - 1))) =
        (simplexVolume (S.simplex c) / ((d : ℝ) * ((d : ℝ) + 1))) *
          ((∑ i : Fin d, (f (S.cellVertex c i)) ^ 2) +
            (∑ i : Fin d, f (S.cellVertex c i)) ^ 2) := by
    intro c
    have hcongr : Set.EqOn (fun y ↦ (S.ext f (S.chart c y)) ^ 2)
        (fun y ↦ (affineExt (S.simplex c) (f ∘ S.cellVertex c) y) ^ 2) (S.simplex c).carrier :=
      fun y hy ↦ by dsimp only; rw [S.ext_chart hy f]
    rw [setIntegral_congr_fun (S.simplex c).isClosed_carrier.measurableSet hcongr,
      (lem_simplex_fem_mass_grad S.two_le_dim (S.simplex c) (f ∘ S.cellVertex c)).2.2.2.1]
    rfl
  simp_rw [hcell, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ by field_simp [hd_pos.ne', hd1_pos.ne', hA_pos.ne']

theorem sum_sq_baryWeight_div_le_massForm (f : S.Vert → ℝ) :
    (1 / ((d : ℝ) + 1)) * (∑ v : S.Vert, (f v) ^ 2 * S.baryWeight v) ≤ S.massForm f := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr S.one_le_dim
  have hd1_pos : 0 < (d : ℝ) + 1 := by positivity
  have hA_pos : 0 < (boundaryArea P).toReal := S.boundaryArea_toReal_pos
  rw [S.massForm_eq_sum_cells f]
  have hv_sum : (∑ v : S.Vert, (f v) ^ 2 * S.baryWeight v) =
      (1 / ((d : ℝ) * (boundaryArea P).toReal)) *
        ∑ c : S.Cell, simplexVolume (S.simplex c) * ∑ i : Fin d, (f (S.cellVertex c i)) ^ 2 := by
    have h1 := S.integral_ext_eq_sum_baryWeight (fun v ↦ (f v) ^ 2)
    rw [S.integral_boundaryMeasure_eq_sum_cells_of_continuous
      (S.continuous_ext (fun v ↦ (f v) ^ 2))] at h1
    have hcell_sq : ∀ c : S.Cell,
        ∫ y in (S.simplex c).carrier, S.ext (fun v ↦ (f v) ^ 2) (S.chart c y)
          ∂(volume : Measure (Euc (d - 1))) =
        (simplexVolume (S.simplex c) / (d : ℝ)) *
          ∑ i : Fin d, (f (S.cellVertex c i)) ^ 2 := by
      intro c
      have hcongr : Set.EqOn (fun y ↦ S.ext (fun v ↦ (f v) ^ 2) (S.chart c y))
          (affineExt (S.simplex c) ((fun v ↦ (f v) ^ 2) ∘ S.cellVertex c))
          (S.simplex c).carrier :=
        fun y hy ↦ S.ext_chart hy _
      rw [setIntegral_congr_fun (S.simplex c).isClosed_carrier.measurableSet hcongr,
        (lem_simplex_fem_mass_grad S.two_le_dim (S.simplex c)
          ((fun v ↦ (f v) ^ 2) ∘ S.cellVertex c)).2.2.1]
      rfl
    simp_rw [hcell_sq] at h1
    rw [← h1]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ by field_simp [hd_pos.ne', hA_pos.ne']
  have hlhs : (1 / ((d : ℝ) + 1)) * (∑ v : S.Vert, (f v) ^ 2 * S.baryWeight v) =
      (1 / ((d : ℝ) * ((d : ℝ) + 1) * (boundaryArea P).toReal)) *
        ∑ c : S.Cell, simplexVolume (S.simplex c) * ∑ i : Fin d, (f (S.cellVertex c i)) ^ 2 := by
    rw [hv_sum]
    field_simp [hd_pos.ne', hd1_pos.ne', hA_pos.ne']
  rw [hlhs]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _))
    (simplexVolume_pos (S.simplex c)).le

theorem global_mass_lumping_deficit_eq (f : S.Vert → ℝ) :
    (∑ v : S.Vert, (f v) ^ 2 * S.baryWeight v) - S.massForm f =
      (1 / ((d : ℝ) * ((d : ℝ) + 1) * (boundaryArea P).toReal)) *
        ∑ c : S.Cell,
          simplexVolume (S.simplex c) *
            ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·),
              (f (S.cellVertex c i) - f (S.cellVertex c j)) ^ 2 := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr S.one_le_dim
  have hd1_pos : 0 < (d : ℝ) + 1 := by positivity
  have hA_pos : 0 < (boundaryArea P).toReal := S.boundaryArea_toReal_pos
  have hv_sum : (∑ v : S.Vert, (f v) ^ 2 * S.baryWeight v) =
      (1 / ((d : ℝ) * (boundaryArea P).toReal)) *
        ∑ c : S.Cell, simplexVolume (S.simplex c) * ∑ i : Fin d, (f (S.cellVertex c i)) ^ 2 := by
    have h1 := S.integral_ext_eq_sum_baryWeight (fun v ↦ (f v) ^ 2)
    rw [S.integral_boundaryMeasure_eq_sum_cells_of_continuous
      (S.continuous_ext (fun v ↦ (f v) ^ 2))] at h1
    have hcell_sq : ∀ c : S.Cell,
        ∫ y in (S.simplex c).carrier, S.ext (fun v ↦ (f v) ^ 2) (S.chart c y)
          ∂(volume : Measure (Euc (d - 1))) =
        (simplexVolume (S.simplex c) / (d : ℝ)) *
          ∑ i : Fin d, (f (S.cellVertex c i)) ^ 2 := by
      intro c
      have hcongr : Set.EqOn (fun y ↦ S.ext (fun v ↦ (f v) ^ 2) (S.chart c y))
          (affineExt (S.simplex c) ((fun v ↦ (f v) ^ 2) ∘ S.cellVertex c))
          (S.simplex c).carrier :=
        fun y hy ↦ S.ext_chart hy _
      rw [setIntegral_congr_fun (S.simplex c).isClosed_carrier.measurableSet hcongr,
        (lem_simplex_fem_mass_grad S.two_le_dim (S.simplex c)
          ((fun v ↦ (f v) ^ 2) ∘ S.cellVertex c)).2.2.1]
      rfl
    simp_rw [hcell_sq] at h1
    rw [← h1]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ by field_simp [hd_pos.ne', hA_pos.ne']
  rw [hv_sum, S.massForm_eq_sum_cells f]
  have hrew : (1 / ((d : ℝ) * (boundaryArea P).toReal)) *
        (∑ c : S.Cell, simplexVolume (S.simplex c) * ∑ i : Fin d, (f (S.cellVertex c i)) ^ 2) -
      (1 / ((d : ℝ) * ((d : ℝ) + 1) * (boundaryArea P).toReal)) *
        (∑ c : S.Cell, simplexVolume (S.simplex c) *
          ((∑ i : Fin d, (f (S.cellVertex c i)) ^ 2) +
            (∑ i : Fin d, f (S.cellVertex c i)) ^ 2)) =
      ∑ c : S.Cell,
        (1 / (boundaryArea P).toReal) *
          (simplexVolume (S.simplex c) *
            ((1 / (d : ℝ)) * ∑ i : Fin d, (f (S.cellVertex c i)) ^ 2 -
              (1 / ((d : ℝ) * ((d : ℝ) + 1))) *
                ((∑ i : Fin d, (f (S.cellVertex c i)) ^ 2) +
                  (∑ i : Fin d, f (S.cellVertex c i)) ^ 2))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ by field_simp [hd_pos.ne', hd1_pos.ne', hA_pos.ne']
  rw [hrew, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hdef := (lem_simplex_fem_mass_grad S.two_le_dim (S.simplex c)
    (f ∘ S.cellVertex c)).2.2.2.2.2.1
  dsimp only [Function.comp_apply] at hdef
  rw [hdef]
  field_simp [hd_pos.ne', hd1_pos.ne', hA_pos.ne']

/-- Exact facet-chart Fréchet derivative norm of `S.ext f` on open cells, and exact cell-sum
representation of `S.dirichletEnergyP1 f`. -/
theorem norm_fderiv_ext_facetChartMap_of_mem_openCarrier (f : S.Vert → ℝ) (F : P.Facet)
    {c : S.Cell} (hc : S.cellFacet c = F) {y₀ : Euc (d - 1)}
    (hy₀ : y₀ ∈ (S.simplex c).openCarrier) :
    let v₀ : (facetAffineSpan P F).direction := hc ▸ S.facetLinIso c y₀
    ‖fderiv ℝ (S.ext f ∘ facetChartMap P S.one_le_dim F) v₀‖ =
      ‖affineExtGrad (S.simplex c) (f ∘ S.cellVertex c)‖ := by
  subst hc
  intro v₀
  set g_c := affineExtGrad (S.simplex c) (f ∘ S.cellVertex c)
  set U_c : Set (facetAffineSpan P (S.cellFacet c)).direction :=
    S.facetLinIso c '' (S.simplex c).openCarrier
  have hU_open : IsOpen U_c :=
    (S.facetLinIso c).toHomeomorph.isOpenMap _ (S.simplex c).isOpen_openCarrier
  have hv₀_U : v₀ ∈ U_c := ⟨y₀, hy₀, rfl⟩
  let L_c : (facetAffineSpan P (S.cellFacet c)).direction →L[ℝ] ℝ :=
    (innerSL ℝ g_c).comp (S.facetLinIso c).symm.toContinuousLinearMap
  have hev : (S.ext f ∘ facetChartMap P S.one_le_dim (S.cellFacet c)) =ᶠ[𝓝 v₀]
      fun v ↦ L_c v + (S.ext f (S.chart c y₀) - L_c v₀) := by
    filter_upwards [hU_open.mem_nhds hv₀_U] with v hv_mem
    obtain ⟨y, hy, rfl⟩ := hv_mem
    have hy_car := (S.simplex c).openCarrier_subset_carrier hy
    have hy₀_car := (S.simplex c).openCarrier_subset_carrier hy₀
    have hchart_y :
        (S.ext f ∘ facetChartMap P S.one_le_dim (S.cellFacet c)) (S.facetLinIso c y) =
          S.ext f (S.chart c y) := rfl
    rw [hchart_y, S.ext_chart hy_car f]
    have hLy : L_c (S.facetLinIso c y) - L_c v₀ = ⟪g_c, y - y₀⟫ := by
      have hv0_eq : v₀ = S.facetLinIso c y₀ := rfl
      rw [hv0_eq, ← map_sub]
      change innerSL ℝ g_c ((S.facetLinIso c).symm (S.facetLinIso c y - S.facetLinIso c y₀)) = _
      rw [map_sub, (S.facetLinIso c).symm_apply_apply, (S.facetLinIso c).symm_apply_apply,
        innerSL_apply_apply]
    have hy0_ext : S.ext f (S.chart c y₀) = affineExt (S.simplex c) (f ∘ S.cellVertex c) y₀ :=
      S.ext_chart hy₀_car f
    linarith [hLy, hy0_ext, affineExt_sub_eq_inner (S.simplex c) (f ∘ S.cellVertex c) y y₀]
  have hhas : HasFDerivAt (S.ext f ∘ facetChartMap P S.one_le_dim (S.cellFacet c)) L_c v₀ :=
    ((L_c.hasFDerivAt (x := v₀)).add_const
      (S.ext f (S.chart c y₀) - L_c v₀)).congr_of_eventuallyEq hev
  rw [hhas.fderiv]
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound L_c (norm_nonneg g_c) fun w ↦ ?_
    dsimp only [L_c, ContinuousLinearMap.comp_apply]
    rw [innerSL_apply_apply, Real.norm_eq_abs]
    calc |⟪g_c, (S.facetLinIso c).symm w⟫|
        ≤ ‖g_c‖ * ‖(S.facetLinIso c).symm w‖ := abs_real_inner_le_norm _ _
      _ = ‖g_c‖ * ‖w‖ := by rw [LinearIsometryEquiv.norm_map]
  · rcases eq_or_ne g_c 0 with hg0 | hne
    · rw [hg0, norm_zero]
      exact norm_nonneg L_c
    · have hg_pos : 0 < ‖g_c‖ := norm_pos_iff.mpr hne
      let w : (facetAffineSpan P (S.cellFacet c)).direction := S.facetLinIso c g_c
      have hw_norm : ‖w‖ = ‖g_c‖ := LinearIsometryEquiv.norm_map _ _
      have happ : ‖L_c w‖ = ‖g_c‖ * ‖w‖ := by
        change ‖innerSL ℝ g_c ((S.facetLinIso c).symm (S.facetLinIso c g_c))‖ = ‖g_c‖ * ‖w‖
        rw [(S.facetLinIso c).symm_apply_apply, innerSL_apply_apply,
          real_inner_self_eq_norm_sq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hw_norm, sq]
      have hle := L_c.le_opNorm w
      rw [happ, hw_norm] at hle
      exact le_of_mul_le_mul_right hle hg_pos

theorem dirichletEnergyP1_eq_sum_cells (f : S.Vert → ℝ) :
    S.dirichletEnergyP1 f =
      ((boundaryArea P).toReal)⁻¹ *
        ∑ c : S.Cell,
          simplexVolume (S.simplex c) *
            ‖affineExtGrad (S.simplex c) (f ∘ S.cellVertex c)‖ ^ 2 := by
  have hA_pos : 0 < (boundaryArea P).toReal := S.boundaryArea_toReal_pos
  have hlip := S.lipschitzWith_ext f
  set K := (S.maxExtGradNorm f).toNNReal
  -- Relate Bochner integral of `(localLipschitzConstant.toReal)^2` to `lintegral`:
  have h_ae_lt_top : ∀ x : BoundaryPoint P,
      TauCeti.localLipschitzConstant (S.ext f) x ≤ (K : ℝ≥0∞) :=
    fun x ↦ hlip.localLipschitzConstant_le x
  have hm_slope : Measurable fun x ↦ TauCeti.localLipschitzConstant (S.ext f) x :=
    hlip.continuous.measurable_localLipschitzConstant
  have h_boch : S.dirichletEnergyP1 f =
      (∫⁻ x, TauCeti.localLipschitzConstant (S.ext f) x ^ 2 ∂boundaryMeasure P).toReal := by
    unfold dirichletEnergyP1
    have : IsProbabilityMeasure (boundaryMeasure P) :=
      isProbabilityMeasure_boundaryMeasure P S.two_le_dim
    have hint : Integrable
        (fun x ↦ ((TauCeti.localLipschitzConstant (S.ext f) x).toReal) ^ 2)
        (boundaryMeasure P) := by
      refine Integrable.of_bound (hm_slope.ennreal_toReal.pow_const 2).aestronglyMeasurable
        ((K : ℝ) ^ 2) (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hle : (TauCeti.localLipschitzConstant (S.ext f) x).toReal ≤ (K : ℝ) := by
        simpa using ENNReal.toReal_mono ENNReal.coe_ne_top (h_ae_lt_top x)
      exact pow_le_pow_left₀ ENNReal.toReal_nonneg hle 2
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hint.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    have hne_top : TauCeti.localLipschitzConstant (S.ext f) x ≠ ⊤ :=
      lt_of_le_of_lt (h_ae_lt_top x) ENNReal.coe_lt_top |>.ne
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hne_top]
  -- Cancel `/ 2` from `boundary_lintegral_localLipschitzConstant_sq_eq_sum_facets`:
  have hlin_div := boundary_lintegral_localLipschitzConstant_sq_eq_sum_facets P S.two_le_dim hlip
  have hlin : ∫⁻ x, TauCeti.localLipschitzConstant (S.ext f) x ^ 2 ∂boundaryMeasure P =
      (boundaryArea P)⁻¹ *
        ∑ F ∈ P.facets,
          ∫⁻ v in facetInteriorDomain P F,
            ‖fderiv ℝ (S.ext f ∘ facetChartMap P S.one_le_dim F) v‖ₑ ^ 2 ∂volume := by
    have h1 := congrArg (· * 2) hlin_div
    rwa [ENNReal.div_mul_cancel (by norm_num) (by norm_num),
      ENNReal.div_mul_cancel (by norm_num) (by norm_num)] at h1
  -- Evaluate each facet `lintegral` over the open cells `c` with `S.cellFacet c = F`:
  have hF_lin : ∀ F : P.Facet,
      ∫⁻ v in facetInteriorDomain P F,
        ‖fderiv ℝ (S.ext f ∘ facetChartMap P S.one_le_dim F) v‖ₑ ^ 2 ∂volume =
      ∑ c ∈ Finset.univ.filter (fun c : S.Cell ↦ S.cellFacet c = F),
        ENNReal.ofReal
          (simplexVolume (S.simplex c) *
            ‖affineExtGrad (S.simplex c) (f ∘ S.cellVertex c)‖ ^ 2) := by
    intro F
    set Ω_F := facetInteriorDomain P F
    set C_F := Finset.univ.filter (fun c : S.Cell ↦ S.cellFacet c = F)
    let ψ_F : S.Cell → Euc (d - 1) → (facetAffineSpan P F).direction := fun c y ↦
      if hc : S.cellFacet c = F then hc ▸ S.facetLinIso c y else 0
    have hψ_eq : ∀ {c : S.Cell} (hc : S.cellFacet c = F) (y : Euc (d - 1)),
        facetEmbed P F (ψ_F c y) = S.ambientMap c y := by
      intro c hc y; subst hc; simp [ψ_F, ambientMap]
    have hψ_iso_vol : ∀ c ∈ C_F, ∀ (E : Set (Euc (d - 1))), MeasurableSet E →
        (volume : Measure (facetAffineSpan P F).direction) (ψ_F c '' E) =
          (volume : Measure (Euc (d - 1))) E := by
      intro c hc E hE
      have hF_eq : S.cellFacet c = F := (Finset.mem_filter.mp hc).2
      subst hF_eq
      have hfn : ψ_F c = S.facetLinIso c := funext fun y ↦ by simp [ψ_F]
      have hpre : (S.facetLinIso c : Euc (d - 1) → _) '' E = (S.facetLinIso c).symm ⁻¹' E :=
        (S.facetLinIso c).toEquiv.image_eq_preimage_symm E
      rw [hfn, hpre]
      exact (S.facetLinIso c).symm.measurePreserving.measure_preimage hE.nullMeasurableSet
    have hopen_sub : ∀ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier ⊆ Ω_F := by
      intro c hc v hv
      obtain ⟨y, hy, rfl⟩ := hv
      have hF_eq : S.cellFacet c = F := (Finset.mem_filter.mp hc).2
      subst hF_eq
      have hy_eq : ψ_F c y = S.facetLinIso c y := by simp [ψ_F]
      rw [hy_eq]
      exact S.image_openCarrier_subset c y hy
    have hopen_meas : ∀ c ∈ C_F, MeasurableSet (ψ_F c '' (S.simplex c).openCarrier) := by
      intro c hc
      have hF_eq : S.cellFacet c = F := (Finset.mem_filter.mp hc).2
      subst hF_eq
      have hfn : ψ_F c = S.facetLinIso c := funext fun _ ↦ by simp [ψ_F]
      rw [hfn]
      exact ((S.facetLinIso c).toHomeomorph.isOpenMap _
        (S.simplex c).isOpen_openCarrier).measurableSet
    have hopen_disj : PairwiseDisjoint (C_F : Set S.Cell)
        (fun c ↦ ψ_F c '' (S.simplex c).openCarrier) := by
      intro c₁ hc₁ c₂ hc₂ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
      have hF₁ : S.cellFacet c₁ = F := (Finset.mem_filter.mp hc₁).2
      have hF₂ : S.cellFacet c₂ = F := (Finset.mem_filter.mp hc₂).2
      have hamb : S.ambientMap c₁ y₁ = S.ambientMap c₂ y₂ := by
        rw [← hψ_eq hF₁ y₁, ← hψ_eq hF₂ y₂, heq]
      exact Set.disjoint_left.mp (S.openCells_pairwiseDisjoint hne)
        ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hamb.symm⟩
    have hsdiff_sub : Ω_F \ (⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier) ⊆
        ⋃ c ∈ C_F, ψ_F c '' ((S.simplex c).carrier \ (S.simplex c).openCarrier) := by
      intro v ⟨hv_Ω, hv_not⟩
      have hv_F : facetEmbed P F v ∈ F.carrier :=
        (interior_subset hv_Ω.1 : v ∈ facetEmbed P F ⁻¹' F.carrier)
      obtain ⟨c, y, hy_car, hamb⟩ :=
        S.closedCell_cover_frontier (facetEmbed P F v) (F.subset_frontier hv_F)
      have hc_F : S.cellFacet c = F := by
        by_contra hne
        have hG : facetEmbed P F v ∈ (S.cellFacet c).carrier :=
          hamb ▸ S.image_carrier_subset c y hy_car
        exact hv_Ω.2 (Set.mem_iUnion₂.mpr
          ⟨S.cellFacet c, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hG⟩)
      have hc_mem : c ∈ C_F := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc_F⟩
      have hψ_y : ψ_F c y = v := by
        have h1 := (hψ_eq hc_F y).trans hamb
        dsimp only [facetEmbed] at h1
        exact Subtype.ext (add_right_cancel h1)
      have hy_not_op : y ∉ (S.simplex c).openCarrier := fun hy_op ↦
        hv_not (Set.mem_iUnion₂.mpr ⟨c, hc_mem, y, hy_op, hψ_y⟩)
      exact Set.mem_iUnion₂.mpr ⟨c, hc_mem, y, ⟨hy_car, hy_not_op⟩, hψ_y⟩
    have hsdiff_null : (volume : Measure (facetAffineSpan P F).direction)
        (Ω_F \ ⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier) = 0 := by
      refine nonpos_iff_eq_zero.mp ((measure_mono hsdiff_sub).trans ?_)
      refine (measure_biUnion_finset_le C_F _).trans ?_
      suffices h0 : ∀ c ∈ C_F,
          (volume : Measure (facetAffineSpan P F).direction)
            (ψ_F c '' ((S.simplex c).carrier \ (S.simplex c).openCarrier)) = 0 from
        (Finset.sum_eq_zero h0).le
      intro c hc
      rw [hψ_iso_vol c hc _ ((S.simplex c).isClosed_carrier.measurableSet.diff
        (S.simplex c).isOpen_openCarrier.measurableSet)]
      exact (S.simplex c).volume_carrier_sdiff_openCarrier
    have hae_union : (Ω_F : Set (facetAffineSpan P F).direction) =ᵐ[volume]
        (⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier) := by
      have hunion_sub : (⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier) ⊆ Ω_F :=
        Set.iUnion₂_subset hopen_sub
      refine ae_iff.mpr ?_
      have hsub : {v : (facetAffineSpan P F).direction |
          ¬ (v ∈ Ω_F ↔ v ∈ ⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier)} ⊆
          Ω_F \ ⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier := by
        intro v hv
        by_cases hvU : v ∈ ⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier
        · exfalso; exact hv ⟨fun _ ↦ hvU, fun _ ↦ hunion_sub hvU⟩
        · refine ⟨?_, hvU⟩
          by_contra hvΩ
          exact hv ⟨fun h ↦ absurd h hvΩ, fun h ↦ absurd h hvU⟩
      exact measure_mono_null hsub hsdiff_null
    rw [setLIntegral_congr hae_union, lintegral_biUnion_finset hopen_disj hopen_meas]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hF_eq : S.cellFacet c = F := (Finset.mem_filter.mp hc).2
    have hconst : Set.EqOn
        (fun v ↦ ‖fderiv ℝ (S.ext f ∘ facetChartMap P S.one_le_dim F) v‖ₑ ^ 2)
        (fun _ ↦ ENNReal.ofReal (‖affineExtGrad (S.simplex c) (f ∘ S.cellVertex c)‖ ^ 2))
        (ψ_F c '' (S.simplex c).openCarrier) := by
      rintro v ⟨y, hy, rfl⟩
      dsimp only [ψ_F]
      rw [dite_eq_left hF_eq]
      have hn := S.norm_fderiv_ext_facetChartMap_of_mem_openCarrier f F hF_eq hy
      dsimp only at hn
      rw [← ofReal_norm, hn, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [setLIntegral_congr_fun (hopen_meas c hc) hconst, setLIntegral_const,
      hψ_iso_vol c hc _ (S.simplex c).isOpen_openCarrier.measurableSet]
    have hop_eq : (volume : Measure (Euc (d - 1))) (S.simplex c).openCarrier =
        ENNReal.ofReal (simplexVolume (S.simplex c)) := by
      have h1 : (volume : Measure (Euc (d - 1))) (S.simplex c).openCarrier =
          (volume : Measure (Euc (d - 1))) (S.simplex c).carrier := by
        apply le_antisymm (measure_mono (S.simplex c).openCarrier_subset_carrier)
        calc (volume : Measure (Euc (d - 1))) (S.simplex c).carrier
            ≤ (volume : Measure (Euc (d - 1)))
                ((S.simplex c).openCarrier ∪
                  ((S.simplex c).carrier \ (S.simplex c).openCarrier)) :=
              measure_mono (fun x hx ↦ by
                by_cases h : x ∈ (S.simplex c).openCarrier
                · exact Or.inl h
                · exact Or.inr ⟨hx, h⟩)
          _ ≤ (volume : Measure (Euc (d - 1))) (S.simplex c).openCarrier +
              (volume : Measure (Euc (d - 1)))
                ((S.simplex c).carrier \ (S.simplex c).openCarrier) :=
              measure_union_le _ _
          _ = (volume : Measure (Euc (d - 1))) (S.simplex c).openCarrier := by
              rw [(S.simplex c).volume_carrier_sdiff_openCarrier, add_zero]
      rw [h1, volume_carrier_eq_ofReal_simplexVolume]
    rw [hop_eq, ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  have hsum_cells :
      ∑ F ∈ P.facets,
        ∑ c ∈ Finset.univ.filter (fun c : S.Cell ↦ S.cellFacet c = F),
          ENNReal.ofReal
            (simplexVolume (S.simplex c) *
              ‖affineExtGrad (S.simplex c) (f ∘ S.cellVertex c)‖ ^ 2) =
      ENNReal.ofReal
        (∑ c : S.Cell,
          simplexVolume (S.simplex c) *
            ‖affineExtGrad (S.simplex c) (f ∘ S.cellVertex c)‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg
      (fun c _ ↦ mul_nonneg (simplexVolume_pos (S.simplex c)).le (sq_nonneg _))]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hmem_F : S.cellFacet c ∈ P.facets := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ hmem_F]
    simp only [↓reduceIte]
    have h0 : ∑ F ∈ P.facets.erase (S.cellFacet c),
        (if S.cellFacet c = F then
          ENNReal.ofReal
            (simplexVolume (S.simplex c) *
              ‖affineExtGrad (S.simplex c) (f ∘ S.cellVertex c)‖ ^ 2)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun F hF ↦ ?_
      have hne : S.cellFacet c ≠ F := (Finset.mem_erase.mp hF).1.symm
      simp [hne]
    rw [h0, add_zero]
  rw [h_boch, hlin, Finset.sum_congr rfl fun F _ ↦ hF_lin F, hsum_cells,
    ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal
      (Finset.sum_nonneg fun c _ ↦
        mul_nonneg (simplexVolume_pos (S.simplex c)).le (sq_nonneg _))]

theorem dirichletEnergyP1_sub_const (f : S.Vert → ℝ) (m : ℝ) :
    S.dirichletEnergyP1 (fun v ↦ f v - m) = S.dirichletEnergyP1 f := by
  rw [S.dirichletEnergyP1_eq_sum_cells, S.dirichletEnergyP1_eq_sum_cells]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  congr 1
  rw [(lem_simplex_fem_mass_grad S.two_le_dim (S.simplex c) _).2.2.2.2.2.2.2.1,
    (lem_simplex_fem_mass_grad S.two_le_dim (S.simplex c) _).2.2.2.2.2.2.2.1]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [Function.comp_apply]
  ring

theorem altitudeEnergy_sub_const {P : ConvexPolytope d} (S : FacetSubdivision P)
    (f : S.Vert → ℝ) (m : ℝ) :
    S.altitudeEnergy (fun v ↦ f v - m) = S.altitudeEnergy f := by
  unfold altitudeEnergy
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem dirichletEnergyP1_le_altitudeEnergy (f : S.Vert → ℝ) :
    S.dirichletEnergyP1 f ≤ S.altitudeEnergy f := by
  rw [S.dirichletEnergyP1_eq_sum_cells]
  unfold altitudeEnergy
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ ?_)
    (inv_nonneg.mpr S.boundaryArea_toReal_pos.le)
  refine mul_le_mul_of_nonneg_left ?_ (simplexVolume_pos (S.simplex c)).le
  have hle := (lem_simplex_fem_mass_grad S.two_le_dim (S.simplex c)
    (f ∘ S.cellVertex c)).2.2.2.2.2.2.2.2.1
  dsimp only [Function.comp_apply] at hle
  linarith

/-- Consistent-mass $P_1$, lumped-mass cotangent, and altitude Rayleigh sets and spectral gaps on
`S : FacetSubdivision P`. -/
def p1RayleighSet : Set ℝ :=
  {q : ℝ | ∃ f : S.Vert → ℝ,
    S.baryMean f = 0 ∧ (∃ v : S.Vert, f v ≠ 0) ∧
    q = S.dirichletEnergyP1 f / S.massForm f}

def p1SpectralGap : ℝ := sInf S.p1RayleighSet

def cotanRayleighSet : Set ℝ :=
  {q : ℝ | ∃ f : S.Vert → ℝ, 0 < S.baryVar f ∧ q = S.dirichletEnergyP1 f / S.baryVar f}

def cotanSpectralGap : ℝ := sInf S.cotanRayleighSet

def altitudeRayleighSet : Set ℝ :=
  {q : ℝ | ∃ f : S.Vert → ℝ, 0 < S.baryVar f ∧ q = S.altitudeEnergy f / S.baryVar f}

def altitudeSpectralGap : ℝ := sInf S.altitudeRayleighSet

theorem exists_baryMean_zero_ne_zero :
    ∃ f : S.Vert → ℝ, S.baryMean f = 0 ∧ ∃ v : S.Vert, f v ≠ 0 := by
  let c₀ := S.cell_nonempty.some
  let v₀ := S.cellVertex c₀ ⟨0, S.one_le_dim⟩
  let v₁ := S.cellVertex c₀ ⟨1, S.two_le_dim⟩
  have hne : v₀ ≠ v₁ := fun h ↦
    absurd (congrArg Fin.val (S.cellVertex_injective c₀ h)) (by norm_num)
  let g : S.Vert → ℝ := fun v ↦ if v = v₀ then 1 else 0
  let f : S.Vert → ℝ := fun v ↦ g v - S.baryMean g
  refine ⟨f, S.baryMean_sub_baryMean g, ?_⟩
  by_cases h0 : f v₀ = 0
  · refine ⟨v₁, fun h1 ↦ ?_⟩
    have hdiff : f v₀ - f v₁ = 1 := by dsimp only [f, g]; simp [hne.symm]
    rw [h0, h1, sub_self] at hdiff
    exact zero_ne_one hdiff
  · exact ⟨v₀, h0⟩

theorem baryVar_pos_of_baryMean_eq_zero_of_ne_zero {f : S.Vert → ℝ}
    (hmean : S.baryMean f = 0) {v₀ : S.Vert} (hv₀ : f v₀ ≠ 0) :
    0 < S.baryVar f := by
  rw [S.baryVar_eq_sum_sq_of_baryMean_eq_zero hmean]
  have hterm : 0 < (f v₀) ^ 2 * S.baryWeight v₀ :=
    mul_pos (sq_pos_of_ne_zero hv₀) (S.baryWeight_pos v₀)
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (f := fun v ↦ (f v) ^ 2 * S.baryWeight v)
      (fun v _ ↦ mul_nonneg (sq_nonneg _) (S.baryWeight_pos v).le) (Finset.mem_univ v₀))

theorem massForm_pos_of_baryMean_eq_zero_of_ne_zero {P : ConvexPolytope d}
    (S : FacetSubdivision P) {f : S.Vert → ℝ}
    (hmean : S.baryMean f = 0) {v₀ : S.Vert} (hv₀ : f v₀ ≠ 0) :
    0 < S.massForm f := by
  have hvar_pos := S.baryVar_pos_of_baryMean_eq_zero_of_ne_zero hmean hv₀
  have hdiv_pos : 0 < (1 / ((d : ℝ) + 1)) * S.baryVar f :=
    mul_pos (one_div_pos.mpr (by positivity)) hvar_pos
  rw [S.baryVar_eq_sum_sq_of_baryMean_eq_zero hmean] at hdiv_pos
  exact lt_of_lt_of_le hdiv_pos (S.sum_sq_baryWeight_div_le_massForm f)

theorem p1RayleighSet_nonempty : S.p1RayleighSet.Nonempty := by
  obtain ⟨f, hmean, hv⟩ := S.exists_baryMean_zero_ne_zero
  exact ⟨_, f, hmean, hv, rfl⟩

theorem p1RayleighSet_bddBelow : BddBelow S.p1RayleighSet := by
  refine ⟨0, ?_⟩
  rintro q ⟨f, hmean, ⟨v₀, hv₀⟩, rfl⟩
  exact div_nonneg (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
    (S.massForm_pos_of_baryMean_eq_zero_of_ne_zero hmean hv₀).le

theorem cotanRayleighSet_nonempty : S.cotanRayleighSet.Nonempty := by
  obtain ⟨f, hmean, ⟨v₀, hv₀⟩⟩ := S.exists_baryMean_zero_ne_zero
  exact ⟨_, f, S.baryVar_pos_of_baryMean_eq_zero_of_ne_zero hmean hv₀, rfl⟩

theorem cotanRayleighSet_bddBelow : BddBelow S.cotanRayleighSet := by
  refine ⟨0, ?_⟩
  rintro q ⟨f, hvar_pos, rfl⟩
  exact div_nonneg (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _) hvar_pos.le

theorem altitudeRayleighSet_nonempty : S.altitudeRayleighSet.Nonempty := by
  obtain ⟨f, hmean, ⟨v₀, hv₀⟩⟩ := S.exists_baryMean_zero_ne_zero
  exact ⟨_, f, S.baryVar_pos_of_baryMean_eq_zero_of_ne_zero hmean hv₀, rfl⟩

theorem altitudeRayleighSet_bddBelow : BddBelow S.altitudeRayleighSet := by
  refine ⟨0, ?_⟩
  rintro q ⟨f, hvar_pos, rfl⟩
  have he_nn : 0 ≤ S.altitudeEnergy f :=
    (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _).trans
      (S.dirichletEnergyP1_le_altitudeEnergy f)
  exact div_nonneg he_nn hvar_pos.le

theorem p1SpectralGap_ge_continuumSpectralGap :
    continuumSpectralGap P ≤ S.p1SpectralGap := by
  refine le_csInf S.p1RayleighSet_nonempty ?_
  rintro q ⟨f, hmean, ⟨v₀, hv₀⟩, rfl⟩
  have hlip := S.lipschitzWith_ext f
  have hint0 : ∫ x, S.ext f x ∂(boundaryMeasure P) = 0 :=
    (S.integral_ext_eq_sum_baryWeight f).trans hmean
  have hm_pos : 0 < ∫ x, (S.ext f x) ^ 2 ∂(boundaryMeasure P) :=
    S.massForm_pos_of_baryMean_eq_zero_of_ne_zero hmean hv₀
  have hmem : S.dirichletEnergyP1 f / S.massForm f ∈ continuumRayleighSet P :=
    ⟨S.ext f, ⟨_, hlip⟩, hint0, hm_pos, rfl⟩
  exact csInf_le (continuumRayleighSet_bddBelow P) hmem

theorem p1SpectralGap_pos : 0 < S.p1SpectralGap :=
  lt_of_lt_of_le (continuumSpectralGap_pos P S.three_le_dim) S.p1SpectralGap_ge_continuumSpectralGap

/-- Two-sided mass-lumping comparison on `S : FacetSubdivision P`
(`AlexandrovSpectralPolytopes-2026.tex` L751–755):
$$\frac{\lambda_1^{P_1}(\mathcal{T})}{1 + \frac{d - 1}{2(d + 1)} L_T(\mathcal{T})^2
  \lambda_1^{P_1}(\mathcal{T})} \le \lambda_1^{\mathrm{cot}}(\mathcal{T}) \le
  \lambda_1^{P_1}(\mathcal{T}).$$ -/
theorem cotanSpectralGap_bounds :
    S.p1SpectralGap /
        (1 + (((d : ℝ) - 1) / (2 * ((d : ℝ) + 1))) * (S.maxEdgeLen) ^ 2 * S.p1SpectralGap) ≤
      S.cotanSpectralGap ∧
    S.cotanSpectralGap ≤ S.p1SpectralGap := by
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr S.one_le_dim
  have hd1_pos : 0 < (d : ℝ) + 1 := by positivity
  have hA_pos : 0 < (boundaryArea P).toReal := S.boundaryArea_toReal_pos
  have hp1_pos : 0 < S.p1SpectralGap := S.p1SpectralGap_pos
  set c_lump : ℝ := (((d : ℝ) - 1) / (2 * ((d : ℝ) + 1))) * (S.maxEdgeLen) ^ 2
  have hc_nn : 0 ≤ c_lump := by
    dsimp only [c_lump]
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast S.one_le_dim
    exact mul_nonneg (div_nonneg (by linarith) (by positivity)) (sq_nonneg _)
  -- Helper: `0 ≤ S.baryVar g - S.massForm g ≤ c_lump * S.dirichletEnergyP1 g` for zero-mean `g`:
  have hlump : ∀ {g : S.Vert → ℝ}, S.baryMean g = 0 →
      0 ≤ S.baryVar g - S.massForm g ∧
        S.baryVar g - S.massForm g ≤ c_lump * S.dirichletEnergyP1 g := by
    intro g hmean
    rw [S.baryVar_eq_sum_sq_of_baryMean_eq_zero hmean, S.global_mass_lumping_deficit_eq g]
    have hhalf_sq : ∀ w : Fin d → ℝ,
        (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·), (w i - w j) ^ 2) =
          (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, (w i - w j) ^ 2 := by
      intro w
      have hlt_gt : (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·), (w i - w j) ^ 2) =
          ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (· < i), (w i - w j) ^ 2 := by
        simp_rw [Finset.sum_filter]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h : i < j <;> simp [h]
        ring
      have htot : (∑ i : Fin d, ∑ j : Fin d, (w i - w j) ^ 2) =
          (∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·), (w i - w j) ^ 2) +
            ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (· < i), (w i - w j) ^ 2 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · have hng : ¬ j < i := not_lt.mpr hlt.le; simp [hlt, hng]
        · simp
        · have hnl : ¬ i < j := not_lt.mpr hgt.le; simp [hnl, hgt]
      linarith
    refine ⟨mul_nonneg (by positivity)
      (Finset.sum_nonneg fun c _ ↦ mul_nonneg (simplexVolume_pos (S.simplex c)).le
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)), ?_⟩
    rw [S.dirichletEnergyP1_eq_sum_cells g]
    -- Bound each cell's edge-difference sum by `(d * (d - 1) / 2) * maxEdgeLen^2 * ‖grad‖^2`:
    have hcell_le : ∀ c : S.Cell,
        ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·),
          (g (S.cellVertex c i) - g (S.cellVertex c j)) ^ 2 ≤
        ((d : ℝ) * ((d : ℝ) - 1) / 2) * (S.maxEdgeLen) ^ 2 *
          ‖affineExtGrad (S.simplex c) (g ∘ S.cellVertex c)‖ ^ 2 := by
      intro c
      rw [hhalf_sq (fun i ↦ g (S.cellVertex c i))]
      have hpair : ∀ i j : Fin d,
          (g (S.cellVertex c i) - g (S.cellVertex c j)) ^ 2 ≤
            (if i = j then (0 : ℝ) else 1) *
              ((S.maxEdgeLen) ^ 2 *
                ‖affineExtGrad (S.simplex c) (g ∘ S.cellVertex c)‖ ^ 2) := by
        intro i j
        by_cases hij : i = j
        · simp [hij]
        · simp only [hij, ↓reduceIte, one_mul]
          have hdiff := affineExt_sub_eq_inner (S.simplex c) (g ∘ S.cellVertex c)
            ((S.simplex c).vertex i) ((S.simplex c).vertex j)
          rw [affineExt_vertex, affineExt_vertex] at hdiff
          dsimp only [Function.comp_apply] at hdiff
          have hcs := abs_real_inner_le_norm (affineExtGrad (S.simplex c) (g ∘ S.cellVertex c))
            ((S.simplex c).vertex i - (S.simplex c).vertex j)
          have hedge : ‖(S.simplex c).vertex i - (S.simplex c).vertex j‖ ≤ S.maxEdgeLen :=
            (norm_vertex_sub_le_maxSimplexEdge (S.simplex c) i j).trans
              (S.maxSimplexEdge_le_maxEdgeLen c)
          have habs : |g (S.cellVertex c i) - g (S.cellVertex c j)| ≤
              S.maxEdgeLen * ‖affineExtGrad (S.simplex c) (g ∘ S.cellVertex c)‖ := by
            rw [hdiff, mul_comm]
            exact hcs.trans (mul_le_mul_of_nonneg_left hedge (norm_nonneg _))
          calc (g (S.cellVertex c i) - g (S.cellVertex c j)) ^ 2
              = |g (S.cellVertex c i) - g (S.cellVertex c j)| ^ 2 := (sq_abs _).symm
            _ ≤ (S.maxEdgeLen * ‖affineExtGrad (S.simplex c) (g ∘ S.cellVertex c)‖) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) habs 2
            _ = (S.maxEdgeLen) ^ 2 * ‖affineExtGrad (S.simplex c) (g ∘ S.cellVertex c)‖ ^ 2 :=
                mul_pow _ _ 2
      have hcount : (∑ i : Fin d, ∑ j : Fin d, if i = j then (0 : ℝ) else 1) =
          (d : ℝ) * ((d : ℝ) - 1) := by
        have hi : ∀ i : Fin d, (∑ j : Fin d, if i = j then (0 : ℝ) else 1) = (d : ℝ) - 1 := by
          intro i
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          simp only [↓reduceIte, zero_add]
          have h1 : ∀ j ∈ Finset.univ.erase i, (if i = j then (0 : ℝ) else 1) = 1 := by
            intro j hj
            have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
            simp [hne]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem
            (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            Nat.cast_sub S.one_le_dim, Nat.cast_one]
        simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
              (g (S.cellVertex c i) - g (S.cellVertex c j)) ^ 2
          ≤ (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
              (if i = j then (0 : ℝ) else 1) *
                ((S.maxEdgeLen) ^ 2 *
                  ‖affineExtGrad (S.simplex c) (g ∘ S.cellVertex c)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair i j) (by positivity)
        _ = ((d : ℝ) * ((d : ℝ) - 1) / 2) * (S.maxEdgeLen) ^ 2 *
              ‖affineExtGrad (S.simplex c) (g ∘ S.cellVertex c)‖ ^ 2 := by
            simp_rw [← Finset.sum_mul]
            rw [hcount]
            ring
    calc (1 / ((d : ℝ) * ((d : ℝ) + 1) * (boundaryArea P).toReal)) *
            ∑ c : S.Cell, simplexVolume (S.simplex c) *
              ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·),
                (g (S.cellVertex c i) - g (S.cellVertex c j)) ^ 2
        ≤ (1 / ((d : ℝ) * ((d : ℝ) + 1) * (boundaryArea P).toReal)) *
            ∑ c : S.Cell, simplexVolume (S.simplex c) *
              (((d : ℝ) * ((d : ℝ) - 1) / 2) * (S.maxEdgeLen) ^ 2 *
                ‖affineExtGrad (S.simplex c) (g ∘ S.cellVertex c)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun c _ ↦
              mul_le_mul_of_nonneg_left (hcell_le c) (simplexVolume_pos (S.simplex c)).le)
            (by positivity)
      _ = c_lump * (((boundaryArea P).toReal)⁻¹ *
            ∑ c : S.Cell, simplexVolume (S.simplex c) *
              ‖affineExtGrad (S.simplex c) (g ∘ S.cellVertex c)‖ ^ 2) := by
          dsimp only [c_lump]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          field_simp [hd_pos.ne', hd1_pos.ne', hA_pos.ne']
  constructor
  · refine le_csInf S.cotanRayleighSet_nonempty ?_
    rintro q ⟨f, hvar_pos, rfl⟩
    let g : S.Vert → ℝ := fun v ↦ f v - S.baryMean f
    have hg_mean : S.baryMean g = 0 := S.baryMean_sub_baryMean f
    have hg_var : S.baryVar g = S.baryVar f := S.baryVar_sub_const f _
    have hg_en : S.dirichletEnergyP1 g = S.dirichletEnergyP1 f := S.dirichletEnergyP1_sub_const f _
    have hex_ne : ∃ v : S.Vert, g v ≠ 0 := by
      by_contra hall
      push Not at hall
      have hv0 : S.baryVar g = 0 := by
        rw [S.baryVar_eq_sum_sq_of_baryMean_eq_zero hg_mean]
        simp [hall]
      linarith
    obtain ⟨v₀, hv₀⟩ := hex_ne
    have hm_pos := S.massForm_pos_of_baryMean_eq_zero_of_ne_zero hg_mean hv₀
    have hp1_le : S.p1SpectralGap * S.massForm g ≤ S.dirichletEnergyP1 g := by
      have hmem : S.dirichletEnergyP1 g / S.massForm g ∈ S.p1RayleighSet :=
        ⟨g, hg_mean, ⟨v₀, hv₀⟩, rfl⟩
      exact (le_div_iff₀ hm_pos).mp (csInf_le S.p1RayleighSet_bddBelow hmem)
    have hmass_le : S.massForm g ≤ S.dirichletEnergyP1 g / S.p1SpectralGap :=
      (le_div_iff₀ hp1_pos).mpr (by linarith)
    have hvar_le : S.baryVar g ≤ (1 / S.p1SpectralGap + c_lump) * S.dirichletEnergyP1 g := by
      have h2 := (hlump hg_mean).2
      have hdiv : S.dirichletEnergyP1 g / S.p1SpectralGap =
          (1 / S.p1SpectralGap) * S.dirichletEnergyP1 g := by ring
      linarith
    have hden_pos : 0 < 1 / S.p1SpectralGap + c_lump :=
      add_pos_of_pos_of_nonneg (by positivity) hc_nn
    rw [← hg_var, ← hg_en, ← v3_lumped_cotan_inv_eq hp1_pos hc_nn, inv_eq_one_div,
      div_le_div_iff₀ hden_pos (hg_var ▸ hvar_pos), one_mul]
    linarith
  · refine le_csInf S.p1RayleighSet_nonempty ?_
    rintro q ⟨f, hmean, ⟨v₀, hv₀⟩, rfl⟩
    have hm_pos := S.massForm_pos_of_baryMean_eq_zero_of_ne_zero hmean hv₀
    have hvar_pos := S.baryVar_pos_of_baryMean_eq_zero_of_ne_zero hmean hv₀
    have hm_le_var : S.massForm f ≤ S.baryVar f := by linarith [(hlump hmean).1]
    have hmem : S.dirichletEnergyP1 f / S.baryVar f ∈ S.cotanRayleighSet := ⟨f, hvar_pos, rfl⟩
    exact (csInf_le S.cotanRayleighSet_bddBelow hmem).trans
      (div_le_div_of_nonneg_left (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
        hm_pos hm_le_var)

/-- Near-regularity two-sided sandwich between `S.altitudeSpectralGap` and
`(d - 1) * S.cotanSpectralGap` (`AlexandrovSpectralPolytopes-2026.tex` L757). -/
theorem altitudeSpectralGap_bounds_of_anisotropy {η : ℝ} (hη0 : 0 ≤ η)
    (hη_hi : 8 * (d : ℝ) ^ 2 * η ≤ 1 / 2)
    (h_edge : ∀ (c : S.Cell) {i j : Fin d}, i ≠ j →
      (1 - η) * maxSimplexEdge (S.simplex c) ≤
        ‖(S.simplex c).vertex i - (S.simplex c).vertex j‖) :
    (((d : ℝ) - 1) / (1 + 8 * (d : ℝ) ^ 2 * η)) * S.cotanSpectralGap ≤ S.altitudeSpectralGap ∧
    S.altitudeSpectralGap ≤ (((d : ℝ) - 1) / (1 - 8 * (d : ℝ) ^ 2 * η)) * S.cotanSpectralGap := by
  have hd1_pos : 0 < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast S.three_le_dim
    linarith
  have h1m_pos : 0 < 1 - 8 * (d : ℝ) ^ 2 * η := by linarith
  have h1p_pos : 0 < 1 + 8 * (d : ℝ) ^ 2 * η := by positivity
  have henergy : ∀ f : S.Vert → ℝ,
      (1 - 8 * (d : ℝ) ^ 2 * η) * S.altitudeEnergy f ≤ ((d : ℝ) - 1) * S.dirichletEnergyP1 f ∧
      ((d : ℝ) - 1) * S.dirichletEnergyP1 f ≤ (1 + 8 * (d : ℝ) ^ 2 * η) * S.altitudeEnergy f := by
    intro f
    rw [S.dirichletEnergyP1_eq_sum_cells f]
    unfold altitudeEnergy
    have hcell : ∀ c : S.Cell,
        let A_c :=
          (1 / (d : ℝ)) * (∑ r : Fin d, (simplexAltitude (S.simplex c) r)⁻¹ ^ 2) *
            ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·),
              (f (S.cellVertex c i) - f (S.cellVertex c j)) ^ 2
        (1 - 8 * (d : ℝ) ^ 2 * η) * A_c ≤
          ((d : ℝ) - 1) * ‖affineExtGrad (S.simplex c) (f ∘ S.cellVertex c)‖ ^ 2 ∧
        ((d : ℝ) - 1) * ‖affineExtGrad (S.simplex c) (f ∘ S.cellVertex c)‖ ^ 2 ≤
          (1 + 8 * (d : ℝ) ^ 2 * η) * A_c := by
      intro c A_c
      obtain ⟨hlo, hhi⟩ := near_regular_simplex_stiffness_bounds P S.three_le_dim (S.simplex c)
        hη0 hη_hi (fun hij ↦ h_edge c hij) (f ∘ S.cellVertex c)
      have hQ_eq : (1 / ((d : ℝ) * ((d : ℝ) - 1))) *
            (∑ r : Fin d, (simplexAltitude (S.simplex c) r)⁻¹ ^ 2) *
            ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·),
              (f (S.cellVertex c i) - f (S.cellVertex c j)) ^ 2 =
          A_c / ((d : ℝ) - 1) := by
        dsimp only [A_c]
        have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr S.one_le_dim
        field_simp [hd_pos.ne', hd1_pos.ne']
      dsimp only [Function.comp_apply] at hlo hhi
      rw [hQ_eq] at hlo hhi
      constructor
      · have h := mul_le_mul_of_nonneg_left hlo hd1_pos.le
        have hrw : ((d : ℝ) - 1) * ((1 - 8 * (d : ℝ) ^ 2 * η) * (A_c / ((d : ℝ) - 1))) =
            (1 - 8 * (d : ℝ) ^ 2 * η) * A_c := by field_simp [hd1_pos.ne']
        linarith
      · have h := mul_le_mul_of_nonneg_left hhi hd1_pos.le
        have hrw : ((d : ℝ) - 1) * ((1 + 8 * (d : ℝ) ^ 2 * η) * (A_c / ((d : ℝ) - 1))) =
            (1 + 8 * (d : ℝ) ^ 2 * η) * A_c := by field_simp [hd1_pos.ne']
        linarith
    constructor
    · calc (1 - 8 * (d : ℝ) ^ 2 * η) *
              (((boundaryArea P).toReal)⁻¹ *
                ∑ c : S.Cell, simplexVolume (S.simplex c) *
                  ((1 / (d : ℝ)) * (∑ r : Fin d, (simplexAltitude (S.simplex c) r)⁻¹ ^ 2) *
                    ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·),
                      (f (S.cellVertex c i) - f (S.cellVertex c j)) ^ 2))
          = ((boundaryArea P).toReal)⁻¹ *
              ∑ c : S.Cell, simplexVolume (S.simplex c) *
                ((1 - 8 * (d : ℝ) ^ 2 * η) *
                  ((1 / (d : ℝ)) * (∑ r : Fin d, (simplexAltitude (S.simplex c) r)⁻¹ ^ 2) *
                    ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·),
                      (f (S.cellVertex c i) - f (S.cellVertex c j)) ^ 2)) := by
            rw [← mul_assoc, mul_comm (1 - _), mul_assoc, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun c _ ↦ by ring
        _ ≤ ((boundaryArea P).toReal)⁻¹ *
              ∑ c : S.Cell, simplexVolume (S.simplex c) *
                (((d : ℝ) - 1) * ‖affineExtGrad (S.simplex c) (f ∘ S.cellVertex c)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun c _ ↦
                mul_le_mul_of_nonneg_left (hcell c).1 (simplexVolume_pos (S.simplex c)).le)
              (inv_nonneg.mpr S.boundaryArea_toReal_pos.le)
        _ = ((d : ℝ) - 1) *
              (((boundaryArea P).toReal)⁻¹ *
                ∑ c : S.Cell, simplexVolume (S.simplex c) *
                  ‖affineExtGrad (S.simplex c) (f ∘ S.cellVertex c)‖ ^ 2) := by
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ by ring
    · calc ((d : ℝ) - 1) *
              (((boundaryArea P).toReal)⁻¹ *
                ∑ c : S.Cell, simplexVolume (S.simplex c) *
                  ‖affineExtGrad (S.simplex c) (f ∘ S.cellVertex c)‖ ^ 2)
          = ((boundaryArea P).toReal)⁻¹ *
              ∑ c : S.Cell, simplexVolume (S.simplex c) *
                (((d : ℝ) - 1) * ‖affineExtGrad (S.simplex c) (f ∘ S.cellVertex c)‖ ^ 2) := by
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ by ring
        _ ≤ ((boundaryArea P).toReal)⁻¹ *
              ∑ c : S.Cell, simplexVolume (S.simplex c) *
                ((1 + 8 * (d : ℝ) ^ 2 * η) *
                  ((1 / (d : ℝ)) * (∑ r : Fin d, (simplexAltitude (S.simplex c) r)⁻¹ ^ 2) *
                    ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·),
                      (f (S.cellVertex c i) - f (S.cellVertex c j)) ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun c _ ↦
                mul_le_mul_of_nonneg_left (hcell c).2 (simplexVolume_pos (S.simplex c)).le)
              (inv_nonneg.mpr S.boundaryArea_toReal_pos.le)
        _ = (1 + 8 * (d : ℝ) ^ 2 * η) *
              (((boundaryArea P).toReal)⁻¹ *
                ∑ c : S.Cell, simplexVolume (S.simplex c) *
                  ((1 / (d : ℝ)) * (∑ r : Fin d, (simplexAltitude (S.simplex c) r)⁻¹ ^ 2) *
                    ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·),
                      (f (S.cellVertex c i) - f (S.cellVertex c j)) ^ 2)) := by
            symm
            rw [← mul_assoc, mul_comm (1 + _), mul_assoc, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun c _ ↦ by ring
  constructor
  · refine le_csInf S.altitudeRayleighSet_nonempty ?_
    rintro q ⟨f, hvar_pos, rfl⟩
    have hcot_le : S.cotanSpectralGap ≤ S.dirichletEnergyP1 f / S.baryVar f :=
      csInf_le S.cotanRayleighSet_bddBelow ⟨f, hvar_pos, rfl⟩
    have h1 := (henergy f).2
    have h2 : (((d : ℝ) - 1) / (1 + 8 * (d : ℝ) ^ 2 * η)) *
        (S.dirichletEnergyP1 f / S.baryVar f) ≤ S.altitudeEnergy f / S.baryVar f := by
      rw [div_mul_div_comm, div_le_iff₀ (mul_pos h1p_pos hvar_pos)]
      have hrew : S.altitudeEnergy f / S.baryVar f *
          ((1 + 8 * (d : ℝ) ^ 2 * η) * S.baryVar f) =
          (1 + 8 * (d : ℝ) ^ 2 * η) * S.altitudeEnergy f := by field_simp [hvar_pos.ne']
      linarith
    exact (mul_le_mul_of_nonneg_left hcot_le (by positivity)).trans h2
  · have hpos_fac : 0 < ((d : ℝ) - 1) / (1 - 8 * (d : ℝ) ^ 2 * η) := div_pos hd1_pos h1m_pos
    refine (div_le_iff₀' hpos_fac).mp (le_csInf S.cotanRayleighSet_nonempty ?_)
    rintro q ⟨f, hvar_pos, rfl⟩
    have halt_le : S.altitudeSpectralGap ≤ S.altitudeEnergy f / S.baryVar f :=
      csInf_le S.altitudeRayleighSet_bddBelow ⟨f, hvar_pos, rfl⟩
    have h1 := (henergy f).1
    have h2 : S.altitudeEnergy f / S.baryVar f /
        (((d : ℝ) - 1) / (1 - 8 * (d : ℝ) ^ 2 * η)) ≤
        S.dirichletEnergyP1 f / S.baryVar f := by
      rw [div_le_div_iff₀ hpos_fac hvar_pos, div_mul_cancel₀ _ hvar_pos.ne', ← mul_div_assoc,
        le_div_iff₀ h1m_pos]
      linarith
    exact (div_le_div_of_nonneg_right halt_le hpos_fac.le).trans h2

end FacetSubdivision

/-- Every convex $d$-polytope `P` (`3 ≤ d`) canonically admits a `FacetSubdivision P` via its
canonical pulling triangulation `canonicalPullingTriangulation P hd`, whose `maxEdgeLen`,
`baryWeight`, `massForm`, `dirichletEnergyP1`, `p1SpectralGap`, and `cotanSpectralGap` coincide
with those of `(canonicalPullingTriangulation P hd).toIntrinsicDeltaComplex`. -/
def canonicalFacetSubdivision {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) :
    FacetSubdivision P where
  three_le_dim := hd
  Vert := P.Vertex
  instFintypeVert := inferInstance
  instDecidableEqVert := inferInstance
  vertPoint := vertexBoundaryPoint P (by omega)
  Cell := PullingCellType P
  instFintypeCell := inferInstance
  instDecidableEqCell := inferInstance
  cell_nonempty := (canonicalPullingIntrinsicDeltaComplex P hd).cell_nonempty
  simplex := pullingCellSimplex P hd
  cellVertex := pullingCellVertex P (by omega)
  vertex_surjective v := by
    obtain ⟨c, i, hci⟩ := (canonicalPullingIntrinsicDeltaComplex P hd).vertex_surjective v
    exact ⟨(c, i), hci⟩
  cellFacet c := c.1.1
  facetLinIso c := (facetCoordIso P (by omega) c.1.1).symm
  image_carrier_subset c y hy := modelToFacet_mem_facet_of_mem_carrier P hd c hy
  image_openCarrier_subset c y hy := by
    have hd2 : 2 ≤ d := by omega
    set F := c.1.1
    set U_c := (facetCoordIso P hd2 F).symm '' (pullingCellSimplex P hd c).openCarrier
    have hU_open : IsOpen U_c :=
      (facetCoordIso P hd2 F).symm.toHomeomorph.isOpenMap _
        (pullingCellSimplex P hd c).isOpen_openCarrier
    have hU_sub : U_c ⊆ facetEmbed P F ⁻¹' F.carrier := by
      rintro _ ⟨z, hz, rfl⟩
      exact modelToFacet_mem_facet_of_mem_carrier P hd c
        ((pullingCellSimplex P hd c).openCarrier_subset_carrier hz)
    refine ⟨interior_maximal hU_sub hU_open ⟨y, hy, rfl⟩, ?_⟩
    simp only [Set.mem_iUnion, not_exists]
    intro G hG hvG
    obtain ⟨hval, _⟩ := pullingCellChart_val_of_model_mem_facet P hd c
      (modelToFacet_mem_facet_of_mem_carrier P hd c
        ((pullingCellSimplex P hd c).openCarrier_subset_carrier hy))
    have hG' : (pullingCellChart P hd c y).val ∈ G.carrier := by
      rw [hval]
      exact hvG
    exact (Finset.mem_erase.mp hG).1 (openCell_disjoint_other_facet P hd c hy hG')
  chart_vertex_eq c i := modelToFacet_pullingCellSimplex_vertex P hd c i
  openCells_pairwiseDisjoint c₁ c₂ hne := by
    dsimp only
    rw [Set.disjoint_left]
    rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
    obtain ⟨hv₁, _⟩ := pullingCellChart_val_of_model_mem_facet P hd c₁
      (modelToFacet_mem_facet_of_mem_carrier P hd c₁
        ((pullingCellSimplex P hd c₁).openCarrier_subset_carrier hy₁))
    obtain ⟨hv₂, _⟩ := pullingCellChart_val_of_model_mem_facet P hd c₂
      (modelToFacet_mem_facet_of_mem_carrier P hd c₂
        ((pullingCellSimplex P hd c₂).openCarrier_subset_carrier hy₂))
    have hchart_eq : pullingCellChart P hd c₁ y₁ = pullingCellChart P hd c₂ y₂ :=
      BoundaryPoint.ext (hv₁.trans (heq.symm.trans hv₂.symm))
    exact Set.disjoint_left.mp
      ((canonicalPullingIntrinsicDeltaComplex P hd).openCell_pairwiseDisjoint hne)
      ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hchart_eq.symm⟩
  closedCell_cover_frontier x hx := by
    let p : BoundaryPoint P := ⟨x, hx⟩
    have hp_mem : p ∈ ⋃ c : PullingCellType P,
        pullingCellChart P hd c '' (pullingCellSimplex P hd c).carrier := by
      rw [pullingClosedCell_cover P hd]
      exact Set.mem_univ p
    obtain ⟨c, y, hy, hpy⟩ := Set.mem_iUnion.mp hp_mem
    obtain ⟨hval, _⟩ := pullingCellChart_val_of_model_mem_facet P hd c
      (modelToFacet_mem_facet_of_mem_carrier P hd c hy)
    exact ⟨c, y, hy, hval.symm.trans (congrArg BoundaryPoint.val hpy)⟩
  chart_gluing c₁ c₂ y₁ hy₁ y₂ hy₂ hamb i₁ hi₁_ne := by
    obtain ⟨hv₁, _⟩ := pullingCellChart_val_of_model_mem_facet P hd c₁
      (modelToFacet_mem_facet_of_mem_carrier P hd c₁ hy₁)
    obtain ⟨hv₂, _⟩ := pullingCellChart_val_of_model_mem_facet P hd c₂
      (modelToFacet_mem_facet_of_mem_carrier P hd c₂ hy₂)
    have hchart : pullingCellChart P hd c₁ y₁ = pullingCellChart P hd c₂ y₂ :=
      BoundaryPoint.ext (hv₁.trans (hamb.trans hv₂.symm))
    set v := pullingCellVertex P (by omega) c₁ i₁
    have hcons := pullingBaryWeight_consistent P hd hy₁ hy₂ hchart v
    have hinj₁ := (canonicalPullingTriangulation P hd).cellVertex_injective c₁
    have hinj₂ := (canonicalPullingTriangulation P hd).cellVertex_injective c₂
    have hf₁ : Finset.univ.filter (fun i ↦ pullingCellVertex P (by omega) c₁ i = v) = {i₁} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ hinj₁ h, fun h ↦ h ▸ rfl⟩
    rw [hf₁, Finset.sum_singleton] at hcons
    have hex₂ : ∃ i₂ ∈ Finset.univ.filter (fun j ↦ pullingCellVertex P (by omega) c₂ j = v),
        baryCoord (pullingCellSimplex P hd c₂) i₂ y₂ ≠ 0 := by
      by_contra hall0
      push Not at hall0
      rw [Finset.sum_eq_zero hall0] at hcons
      exact hi₁_ne hcons
    obtain ⟨i₂, hi₂_mem, _⟩ := hex₂
    have hi₂_v : pullingCellVertex P (by omega) c₂ i₂ = v := (Finset.mem_filter.mp hi₂_mem).2
    have hf₂ : Finset.univ.filter (fun j ↦ pullingCellVertex P (by omega) c₂ j = v) = {i₂} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ hinj₂ (h.trans hi₂_v.symm), fun h ↦ h ▸ hi₂_v⟩
    rw [hf₂, Finset.sum_singleton] at hcons
    exact ⟨i₂, hcons.symm, hi₂_v.symm⟩

theorem canonicalFacetSubdivision_gaps_eq {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) :
    (canonicalFacetSubdivision P hd).maxEdgeLen =
      (canonicalPullingTriangulation P hd).toIntrinsicDeltaComplex.maxEdgeLen ∧
    (∀ v : P.Vertex,
      (canonicalFacetSubdivision P hd).baryWeight v =
        (canonicalPullingTriangulation P hd).toIntrinsicDeltaComplex.baryWeight v) ∧
    (∀ f : P.Vertex → ℝ,
      (canonicalFacetSubdivision P hd).massForm f =
        (canonicalPullingTriangulation P hd).toIntrinsicDeltaComplex.massForm f) ∧
    (∀ f : P.Vertex → ℝ,
      (canonicalFacetSubdivision P hd).dirichletEnergyP1 f =
        (canonicalPullingTriangulation P hd).toIntrinsicDeltaComplex.dirichletEnergyP1 f) ∧
    (canonicalFacetSubdivision P hd).p1SpectralGap =
      p1SpectralGap (canonicalPullingTriangulation P hd).toIntrinsicDeltaComplex ∧
    (canonicalFacetSubdivision P hd).cotanSpectralGap =
      cotanSpectralGap (canonicalPullingTriangulation P hd).toIntrinsicDeltaComplex := by
  set S := canonicalFacetSubdivision P hd
  set T := (canonicalPullingTriangulation P hd).toIntrinsicDeltaComplex
  have hmax : S.maxEdgeLen = T.maxEdgeLen := rfl
  have hbary : ∀ v : P.Vertex, S.baryWeight v = T.baryWeight v :=
    fun v ↦ (T.baryWeight_eq_sum_cells v).symm
  have hbaryMean : ∀ f : P.Vertex → ℝ, S.baryMean f = T.baryMean f := by
    intro f
    change ∑ v : P.Vertex, f v * S.baryWeight v = ∑ v : P.Vertex, f v * T.baryWeight v
    exact Finset.sum_congr rfl fun v _ ↦ by rw [hbary v]
  have hbaryVar : ∀ f : P.Vertex → ℝ, S.baryVar f = T.baryVar f := by
    intro f
    change ∑ v : P.Vertex, (f v - S.baryMean f) ^ 2 * S.baryWeight v =
      ∑ v : P.Vertex, (f v - T.baryMean f) ^ 2 * T.baryWeight v
    exact Finset.sum_congr rfl fun v _ ↦ by rw [hbaryMean f, hbary v]
  have hext : S.ext = T.deltaComplexExt := by
    ext f x
    obtain ⟨c, y, hy, rfl⟩ := S.exists_closedCell_preimage x
    have hchart_eq : S.chart c y = T.chart c y := rfl
    rw [S.ext_chart hy f, hchart_eq, T.deltaComplexExt_chart hy f]
    rfl
  have hmass : ∀ f : P.Vertex → ℝ, S.massForm f = T.massForm f := by
    intro f
    unfold FacetSubdivision.massForm IntrinsicDeltaComplex.massForm
    rw [hext]
  have hen : ∀ f : P.Vertex → ℝ, S.dirichletEnergyP1 f = T.dirichletEnergyP1 f := by
    intro f
    unfold FacetSubdivision.dirichletEnergyP1 IntrinsicDeltaComplex.dirichletEnergyP1
    rw [hext]
  have hp1_set : S.p1RayleighSet = p1RayleighSet T := by
    ext q
    constructor
    · rintro ⟨f, hf1, hf2, rfl⟩
      exact ⟨f, (hbaryMean f) ▸ hf1, hf2, by rw [hen f, hmass f]⟩
    · rintro ⟨f, hf1, hf2, rfl⟩
      exact ⟨f, (hbaryMean f).symm ▸ hf1, hf2, by rw [hen f, hmass f]⟩
  have hcot_set : S.cotanRayleighSet = cotanRayleighSet T := by
    ext q
    constructor
    · rintro ⟨f, hf1, rfl⟩
      exact ⟨f, (hbaryVar f) ▸ hf1, by rw [hen f, hbaryVar f]⟩
    · rintro ⟨f, hf1, rfl⟩
      exact ⟨f, (hbaryVar f).symm ▸ hf1, by rw [hen f, hbaryVar f]⟩
  exact ⟨hmax, hbary, hmass, hen, congrArg sInf hp1_set, congrArg sInf hcot_set⟩

theorem canonicalFacetSubdivision_altitudeSpectralGap_eq_of_simplicial {d : ℕ}
    (P : ConvexPolytope d) (hd : 3 ≤ d) (hSimp : IsSimplicialPolytope P) :
    (canonicalFacetSubdivision P hd).altitudeSpectralGap =
      graphSpectralGap P (routedConductance P (canonicalPullingTriangulation P hd))
        (canonicalPullingTriangulation P hd).baryWeight := by
  set S := canonicalFacetSubdivision P hd
  set T := canonicalPullingTriangulation P hd
  have hbary := (canonicalFacetSubdivision_gaps_eq P hd).2.1
  have halt_eq : ∀ f : P.Vertex → ℝ,
      S.altitudeEnergy f = graphDirichletForm P (routedConductance P T) f := by
    intro f
    have hd1 : 1 ≤ d := by omega
    have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd1
    have hA_pos : 0 < (boundaryArea P).toReal := S.boundaryArea_toReal_pos
    have hrhs_eq : graphDirichletForm P (routedConductance P T) f =
        ∑ c : T.Cell,
          (simplexVolume (T.simplex c) / ((d : ℝ) * (boundaryArea P).toReal)) *
            (∑ w : Fin d, (simplexAltitude (T.simplex c) w)⁻¹ ^ 2) *
            ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
              ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) *
                ((cellPairShortestWalk P T c p.1 p.2).edges.map (sym2DiffSq f)).sum := by
      unfold graphDirichletForm
      have hexp_edge : ∀ a : P.Vertex, ∀ b ∈ P.oneSkeleton.neighborFinset a,
          routedConductance P T a b * (f a - f b) ^ 2 =
            ∑ c : T.Cell,
              (simplexVolume (T.simplex c) / ((d : ℝ) * (boundaryArea P).toReal)) *
                (∑ w : Fin d, (simplexAltitude (T.simplex c) w)⁻¹ ^ 2) *
                ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
                  if s(a, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges
                  then ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) * (f a - f b) ^ 2
                  else 0 := by
        intro a b hb
        have hadj : P.oneSkeleton.Adj a b := (P.oneSkeleton.mem_neighborFinset a b).mp hb
        simp only [routedConductance, hadj, ↓reduceIte, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        split_ifs <;> ring
      have hsum1 : (∑ a : P.Vertex, ∑ b ∈ P.oneSkeleton.neighborFinset a,
            routedConductance P T a b * (f a - f b) ^ 2) =
          ∑ c : T.Cell, ∑ a : P.Vertex, ∑ b ∈ P.oneSkeleton.neighborFinset a,
            (simplexVolume (T.simplex c) / ((d : ℝ) * (boundaryArea P).toReal)) *
              (∑ w : Fin d, (simplexAltitude (T.simplex c) w)⁻¹ ^ 2) *
              ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
                if s(a, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges
                then ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) * (f a - f b) ^ 2
                else 0 := by
        have hcongr : ∀ a : P.Vertex,
            (∑ b ∈ P.oneSkeleton.neighborFinset a, routedConductance P T a b * (f a - f b) ^ 2) =
              ∑ c : T.Cell, ∑ b ∈ P.oneSkeleton.neighborFinset a,
                (simplexVolume (T.simplex c) / ((d : ℝ) * (boundaryArea P).toReal)) *
                  (∑ w : Fin d, (simplexAltitude (T.simplex c) w)⁻¹ ^ 2) *
                  ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
                    if s(a, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges
                    then ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) * (f a - f b) ^ 2
                    else 0 := fun a ↦ by
          rw [Finset.sum_congr rfl (hexp_edge a), Finset.sum_comm]
        simp_rw [hcongr]
        exact Finset.sum_comm
      rw [hsum1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      set coef : ℝ := (simplexVolume (T.simplex c) / ((d : ℝ) * (boundaryArea P).toReal)) *
        (∑ w : Fin d, (simplexAltitude (T.simplex c) w)⁻¹ ^ 2)
      have hfactor : (1 / 2 : ℝ) *
          (∑ a : P.Vertex, ∑ b ∈ P.oneSkeleton.neighborFinset a,
            coef * ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
              if s(a, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges
              then ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) * (f a - f b) ^ 2
              else 0) =
          coef * ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
            (1 / 2 : ℝ) * ∑ a : P.Vertex, ∑ b ∈ P.oneSkeleton.neighborFinset a,
              if s(a, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges
              then ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) * (f a - f b) ^ 2
              else 0 := by
        simp_rw [← Finset.mul_sum]
        conv_lhs =>
          arg 2; arg 2
          rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm]
        rw [Finset.sum_comm]
        ring
      rw [hfactor]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      set γ := cellPairShortestWalk P T c p.1 p.2
      have hnodup : γ.edges.Nodup := liftedFacetWalk_edges_nodup P (T.cellFacet c) _ _
      have hmem_ind : ∀ a b : P.Vertex,
          (if s(a, b) ∈ γ.edges then (γ.length : ℝ) * (f a - f b) ^ 2 else 0) =
            ∑ e ∈ γ.edges.toFinset,
              if s(a, b) = e then (γ.length : ℝ) * sym2DiffSq f s(a, b) else 0 := by
        intro a b
        by_cases hm : s(a, b) ∈ γ.edges
        · have hm_fin : s(a, b) ∈ γ.edges.toFinset := List.mem_toFinset.mpr hm
          simp only [hm, ↓reduceIte]
          rw [← Finset.add_sum_erase _ _ hm_fin]
          simp only [↓reduceIte]
          have h0 : ∑ e ∈ γ.edges.toFinset.erase s(a, b),
              (if s(a, b) = e then (γ.length : ℝ) * sym2DiffSq f s(a, b) else 0) = 0 := by
            refine Finset.sum_eq_zero fun e he ↦ ?_
            have hne_e : s(a, b) ≠ e := (Finset.mem_erase.mp he).1.symm
            simp [hne_e]
          rw [h0, add_zero, sym2DiffSq_mk]
        · have h0 : ∑ e ∈ γ.edges.toFinset,
              (if s(a, b) = e then (γ.length : ℝ) * sym2DiffSq f s(a, b) else 0) = 0 := by
            refine Finset.sum_eq_zero fun e he ↦ ?_
            have hne_e : s(a, b) ≠ e := fun h ↦ hm (h ▸ List.mem_toFinset.mp he)
            simp [hne_e]
          simp only [hm, ↓reduceIte, h0]
      simp_rw [hmem_ind]
      conv_lhs =>
        arg 2
        rw [Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm, Finset.sum_comm]
      rw [Finset.mul_sum]
      have he_eval : ∀ e ∈ γ.edges.toFinset,
          (1 / 2 : ℝ) * ∑ a : P.Vertex, ∑ b ∈ P.oneSkeleton.neighborFinset a,
            (if s(a, b) = e then (γ.length : ℝ) * sym2DiffSq f s(a, b) else 0) =
          (γ.length : ℝ) * sym2DiffSq f e := fun e he ↦
        sum_directed_edges_sym2_indicator P e
          (γ.edges_subset_edgeSet (List.mem_toFinset.mp he))
          (fun z ↦ (γ.length : ℝ) * sym2DiffSq f z)
      rw [Finset.sum_congr rfl he_eval, ← Finset.mul_sum,
        List.sum_toFinset _ hnodup]
    rw [hrhs_eq]
    unfold FacetSubdivision.altitudeEnergy
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hp_walk : ∀ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
        ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) *
          ((cellPairShortestWalk P T c p.1 p.2).edges.map (sym2DiffSq f)).sum =
        (f (T.cellVertex c p.1) - f (T.cellVertex c p.2)) ^ 2 := by
      intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hv_ne : T.cellVertex c p.1 ≠ T.cellVertex c p.2 :=
        (T.cellVertex_injective c).ne hlt.ne
      have hadj_c : P.oneSkeleton.Adj (T.cellVertex c p.1) (T.cellVertex c p.2) :=
        hSimp.adj_of_mem_facet (T.cellVertex_mem_facet c p.1) (T.cellVertex_mem_facet c p.2) hv_ne
      obtain ⟨hlen1, hed1⟩ := liftedFacetWalk_edges_of_adj P (T.cellFacet c)
        (x := ⟨T.cellVertex c p.1, T.cellVertex_mem_facet c p.1⟩)
        (y := ⟨T.cellVertex c p.2, T.cellVertex_mem_facet c p.2⟩) hadj_c
      change ((liftedFacetWalk P (T.cellFacet c) _ _).length : ℝ) *
        ((liftedFacetWalk P (T.cellFacet c) _ _).edges.map (sym2DiffSq f)).sum = _
      rw [hlen1, hed1]
      simp [sym2DiffSq_mk]
    rw [Finset.sum_congr rfl hp_walk]
    have hprod_sum :
        (∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
          (f (T.cellVertex c p.1) - f (T.cellVertex c p.2)) ^ 2) =
        ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·),
          (f (T.cellVertex c i) - f (T.cellVertex c j)) ^ 2 := by
      simp_rw [Finset.sum_filter]
      rw [← Finset.univ_product_univ, Finset.sum_product]
    rw [hprod_sum]
    have hSc : S.simplex c = T.simplex c := rfl
    have hSv : S.cellVertex c = T.cellVertex c := rfl
    rw [hSc, hSv]
    field_simp [hd_pos.ne', hA_pos.ne']
  have hbaryMean : ∀ f : P.Vertex → ℝ, S.baryMean f = discreteMean P T.baryWeight f := by
    intro f
    change ∑ v : P.Vertex, f v * S.baryWeight v = ∑ v : P.Vertex, f v * T.baryWeight v
    exact Finset.sum_congr rfl fun v _ ↦ by rw [hbary v]
  have hvar_eq : ∀ f : P.Vertex → ℝ, S.baryVar f = discreteVar P T.baryWeight f := by
    intro f
    change ∑ v : P.Vertex, (f v - S.baryMean f) ^ 2 * S.baryWeight v =
      ∑ v : P.Vertex, (f v - discreteMean P T.baryWeight f) ^ 2 * T.baryWeight v
    exact Finset.sum_congr rfl fun v _ ↦ by rw [hbaryMean f, hbary v]
  have hset_eq : S.altitudeRayleighSet =
      graphRayleighSet P (routedConductance P T) T.baryWeight := by
    ext q
    constructor
    · rintro ⟨f, hf1, rfl⟩
      exact ⟨f, (hvar_eq f) ▸ hf1, by rw [halt_eq f, hvar_eq f]⟩
    · rintro ⟨f, hf1, rfl⟩
      exact ⟨f, (hvar_eq f).symm ▸ hf1, by rw [halt_eq f, hvar_eq f]⟩
  exact congrArg sInf hset_eq

private theorem cell_cast_sdiff_volume_zero {d : ℕ} (P : ConvexPolytope d)
    (S : FacetSubdivision P) (F : P.Facet) (c : S.Cell) (hc : S.cellFacet c = F) :
    (volume : Measure (facetAffineSpan P F).direction)
      ((fun y ↦ if h : S.cellFacet c = F then h ▸ S.facetLinIso c y else 0) ''
        ((S.simplex c).carrier \ (S.simplex c).openCarrier)) = 0 := by
  subst hc
  have hfn : (fun y ↦ if h : S.cellFacet c = S.cellFacet c then h ▸ S.facetLinIso c y else 0) =
      S.facetLinIso c := funext fun y ↦ by simp
  have hpre : (S.facetLinIso c : Euc (d - 1) → _) ''
      ((S.simplex c).carrier \ (S.simplex c).openCarrier) =
      (S.facetLinIso c).symm ⁻¹' ((S.simplex c).carrier \ (S.simplex c).openCarrier) :=
    (S.facetLinIso c).toEquiv.image_eq_preimage_symm _
  rw [hfn, hpre, (S.facetLinIso c).symm.measurePreserving.measure_preimage
    ((S.simplex c).isClosed_carrier.measurableSet.diff
      (S.simplex c).isOpen_openCarrier.measurableSet).nullMeasurableSet]
  exact (S.simplex c).volume_carrier_sdiff_openCarrier

private theorem norm_fderiv_interpolant_sub_lt {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (u : BoundaryPoint P → ℝ) {θ₀ η δ_o : ℝ} (hθ₀ : 0 < θ₀) (hη : 0 < η)
    (S : FacetSubdivision P) (hmesh_S : S.maxEdgeLen < δ_o)
    (hshape_S : ∀ (c' : S.Cell) (i : Fin d),
      θ₀ * maxSimplexEdge (S.simplex c') ≤ simplexAltitude (S.simplex c') i)
    (F : P.Facet) (c' : S.Cell) (hc' : S.cellFacet c' = F)
    (v : (facetAffineSpan P F).direction)
    (L_v : (facetAffineSpan P F).direction →L[ℝ] ℝ)
    (hδ_o : ∀ ⦃h : (facetAffineSpan P F).direction⦄, dist h 0 < δ_o →
      ‖(u ∘ facetChartMap P (by omega) F) (v + h) -
        (u ∘ facetChartMap P (by omega) F) v - L_v h‖ ≤
        (η * θ₀ / (2 * (d : ℝ) + 1)) * ‖h‖)
    (y₀ : Euc (d - 1)) (hy₀ : y₀ ∈ (S.simplex c').openCarrier)
    (hv_eq : (hc' ▸ S.facetLinIso c' y₀ : (facetAffineSpan P F).direction) = v) :
    |‖fderiv ℝ (S.ext (fun w ↦ u (S.vertPoint w)) ∘ facetChartMap P (by omega) F) v‖ -
      ‖L_v‖| < η := by
  subst hc'
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hv_eq' : S.facetLinIso c' y₀ = v := hv_eq
  have hn := S.norm_fderiv_ext_facetChartMap_of_mem_openCarrier
    (fun w ↦ u (S.vertPoint w)) (S.cellFacet c') rfl hy₀
  dsimp only at hn
  rw [hv_eq'] at hn
  rw [hn]
  let η' : ℝ := η * θ₀ / (2 * (d : ℝ) + 1)
  have hη'_pos : 0 < η' := by dsimp [η']; positivity
  let b_euc : OrthonormalBasis (Fin (d - 1)) ℝ (Euc (d - 1)) :=
    EuclideanSpace.basisFun (Fin (d - 1)) ℝ
  let w_v : Euc (d - 1) :=
    ∑ r : Fin (d - 1), (L_v (S.facetLinIso c' (b_euc r))) • b_euc r
  have hw_inner : ∀ z : Euc (d - 1), ⟪w_v, z⟫ = L_v (S.facetLinIso c' z) := by
    intro z
    conv_rhs => rw [← b_euc.sum_repr z]
    rw [map_sum, map_sum]
    dsimp only [w_v]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [real_inner_smul_left, map_smul, map_smul, smul_eq_mul,
      b_euc.repr_apply_apply, real_inner_comm z (b_euc r)]
    ring
  have hw_norm : ‖w_v‖ = ‖L_v‖ := by
    apply le_antisymm
    · rcases eq_or_ne w_v 0 with hw0 | hw_ne
      · rw [hw0, norm_zero]
        exact ContinuousLinearMap.opNorm_nonneg L_v
      · have hw_pos : 0 < ‖w_v‖ := norm_pos_iff.mpr hw_ne
        have h1 := L_v.le_opNorm (S.facetLinIso c' w_v)
        have h2 : L_v (S.facetLinIso c' w_v) = ‖w_v‖ ^ 2 := by
          rw [← hw_inner w_v, real_inner_self_eq_norm_sq]
        have h3 : ‖L_v (S.facetLinIso c' w_v)‖ = ‖w_v‖ * ‖w_v‖ := by
          rw [h2, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
        rw [h3, LinearIsometryEquiv.norm_map] at h1
        exact le_of_mul_le_mul_right h1 hw_pos
    · refine ContinuousLinearMap.opNorm_le_bound L_v (norm_nonneg w_v) fun z' ↦ ?_
      have hz' : z' = S.facetLinIso c' ((S.facetLinIso c').symm z') :=
        ((S.facetLinIso c').apply_symm_apply z').symm
      conv_lhs => rw [hz', ← hw_inner]
      rw [Real.norm_eq_abs]
      calc |⟪w_v, (S.facetLinIso c').symm z'⟫|
          ≤ ‖w_v‖ * ‖(S.facetLinIso c').symm z'‖ := abs_real_inner_le_norm _ _
        _ = ‖w_v‖ * ‖z'‖ := by rw [LinearIsometryEquiv.norm_map]
  set σ := S.simplex c'
  set u_F := u ∘ facetChartMap P hd1 (S.cellFacet c')
  let ℓ_i : Fin d → ℝ := fun i ↦ u_F v + ⟪w_v, σ.vertex i - y₀⟫
  have hgrad_ℓ : affineExtGrad σ ℓ_i = w_v := by
    have haff_eq : ∀ z : Euc (d - 1), affineExt σ ℓ_i z = u_F v + ⟪w_v, z - y₀⟫ := by
      intro z
      unfold affineExt
      dsimp only [ℓ_i]
      simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_baryCoord_eq_one, mul_one]
      congr 1
      have hz_comb : z - y₀ = ∑ i : Fin d, baryCoord σ i z • (σ.vertex i - y₀) := by
        conv_lhs => rw [← sum_baryCoord_smul_vertex σ z]
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
          sum_baryCoord_eq_one, one_smul]
      conv_rhs => rw [hz_comb, inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right, mul_comm]
    apply ext_inner_right ℝ
    intro z
    have hdiff := affineExt_sub_eq_inner σ ℓ_i (y₀ + z) y₀
    rw [haff_eq (y₀ + z), haff_eq y₀] at hdiff
    simp only [add_sub_cancel_left, sub_self, inner_zero_right, add_zero] at hdiff
    linarith
  let rem_i : Fin d → ℝ := fun i ↦ u (S.vertPoint (S.cellVertex c' i)) - ℓ_i i
  have hgrad_sub :
      affineExtGrad σ ((fun w ↦ u (S.vertPoint w)) ∘ S.cellVertex c') - w_v =
      affineExtGrad σ rem_i := by
    rw [← hgrad_ℓ]
    unfold affineExtGrad
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      dsimp only [Function.comp_apply, rem_i]
      rw [sub_smul]
  set L_c := maxSimplexEdge σ
  have hLc_pos : 0 < L_c := maxSimplexEdge_pos σ hd2
  have hrem_le : ∀ i : Fin d, |rem_i i| ≤ η' * L_c := by
    intro i
    let h_i : (facetAffineSpan P (S.cellFacet c')).direction :=
      S.facetLinIso c' (σ.vertex i - y₀)
    have hhi_norm : ‖h_i‖ ≤ L_c := by
      dsimp only [h_i]
      rw [LinearIsometryEquiv.norm_map]
      have hy_bary := (mem_carrier_iff_baryCoord_nonneg σ y₀).mp
        (σ.openCarrier_subset_carrier hy₀)
      have hsum1 := sum_baryCoord_eq_one σ y₀
      have hy_comb : σ.vertex i - y₀ =
          ∑ j : Fin d, baryCoord σ j y₀ • (σ.vertex i - σ.vertex j) := by
        conv_lhs => rw [← sum_baryCoord_smul_vertex σ y₀]
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum1, one_smul]
      rw [hy_comb]
      calc ‖∑ j : Fin d, baryCoord σ j y₀ • (σ.vertex i - σ.vertex j)‖
          ≤ ∑ j : Fin d, ‖baryCoord σ j y₀ • (σ.vertex i - σ.vertex j)‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin d, baryCoord σ j y₀ * L_c := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hy_bary j)]
            exact mul_le_mul_of_nonneg_left
              (norm_vertex_sub_le_maxSimplexEdge σ i j) (hy_bary j)
        _ = L_c := by rw [← Finset.sum_mul, hsum1, one_mul]
    have hhi_lt_δ : dist h_i 0 < δ_o := by
      rw [dist_zero_right]
      exact hhi_norm.trans_lt ((S.maxSimplexEdge_le_maxEdgeLen c').trans_lt hmesh_S)
    have ho_i := hδ_o hhi_lt_δ
    have hvh_eq : v + h_i = S.facetLinIso c' (σ.vertex i) := by
      dsimp only [h_i]
      rw [← hv_eq', ← map_add, add_sub_cancel]
    have hchart_vi : u_F (v + h_i) = u (S.vertPoint (S.cellVertex c' i)) := by
      rw [hvh_eq, ← S.chart_vertex c' i]
      rfl
    have hrem_eq : rem_i i = u_F (v + h_i) - u_F v - L_v h_i := by
      dsimp only [rem_i, ℓ_i, h_i]
      rw [hchart_vi, hw_inner]
      ring
    rw [hrem_eq, ← Real.norm_eq_abs]
    exact ho_i.trans (mul_le_mul_of_nonneg_left hhi_norm hη'_pos.le)
  have hstiff := (lem_simplex_fem_mass_grad hd2 σ rem_i).2.2.2.2.2.2.2.2.1
  have halt_le : ∑ r : Fin d, (simplexAltitude σ r)⁻¹ ^ 2 ≤
      (d : ℝ) * (θ₀ * L_c)⁻¹ ^ 2 := by
    calc ∑ r : Fin d, (simplexAltitude σ r)⁻¹ ^ 2
        ≤ ∑ _r : Fin d, (θ₀ * L_c)⁻¹ ^ 2 := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have hr := hshape_S c' r
          have hpos : 0 < θ₀ * L_c := mul_pos hθ₀ hLc_pos
          exact pow_le_pow_left₀ (inv_nonneg.mpr (hpos.trans_le hr).le)
            (inv_anti₀ hpos hr) 2
      _ = (d : ℝ) * (θ₀ * L_c)⁻¹ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpair_rem : ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·),
      (rem_i i - rem_i j) ^ 2 ≤ (d : ℝ) ^ 2 * (2 * η' * L_c) ^ 2 := by
    calc ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·), (rem_i i - rem_i j) ^ 2
        ≤ ∑ i : Fin d, ∑ _j : Fin d, (2 * η' * L_c) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ sq_nonneg _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          have habs : |rem_i i - rem_i j| ≤ 2 * η' * L_c := by
            calc |rem_i i - rem_i j| ≤ |rem_i i| + |rem_i j| := abs_sub _ _
              _ ≤ η' * L_c + η' * L_c := add_le_add (hrem_le i) (hrem_le j)
              _ = 2 * η' * L_c := by ring
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (d : ℝ) ^ 2 * (2 * η' * L_c) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd1
  have hrem_grad_sq :
      ‖affineExtGrad σ rem_i‖ ^ 2 ≤ (2 * (d : ℝ) * η' / θ₀) ^ 2 := by
    calc ‖affineExtGrad σ rem_i‖ ^ 2
        ≤ ((d : ℝ) * (θ₀ * L_c)⁻¹ ^ 2) *
            ((1 / (d : ℝ)) * ((d : ℝ) ^ 2 * (2 * η' * L_c) ^ 2)) :=
          hstiff.trans (mul_le_mul halt_le
            (mul_le_mul_of_nonneg_left hpair_rem (by positivity))
            (by positivity) (by positivity))
      _ = (2 * (d : ℝ) * η' / θ₀) ^ 2 := by
          field_simp [hd_pos.ne', hθ₀.ne', hLc_pos.ne']
  have hrem_grad : ‖affineExtGrad σ rem_i‖ < η := by
    have hle1 : ‖affineExtGrad σ rem_i‖ ≤ 2 * (d : ℝ) * η' / θ₀ := by
      have hnn : 0 ≤ 2 * (d : ℝ) * η' / θ₀ := by positivity
      nlinarith [sq_nonneg (‖affineExtGrad σ rem_i‖ - 2 * (d : ℝ) * η' / θ₀)]
    have hlt1 : 2 * (d : ℝ) * η' / θ₀ < η := by
      dsimp only [η']
      have hden_pos : 0 < 2 * (d : ℝ) + 1 := by positivity
      have hrw : 2 * (d : ℝ) * (η * θ₀ / (2 * (d : ℝ) + 1)) / θ₀ =
          η * (2 * (d : ℝ) / (2 * (d : ℝ) + 1)) := by
        field_simp [hθ₀.ne', hden_pos.ne']
      rw [hrw]
      have hfrac_lt : 2 * (d : ℝ) / (2 * (d : ℝ) + 1) < 1 :=
        (div_lt_one hden_pos).mpr (by linarith)
      nlinarith
    exact lt_of_le_of_lt hle1 hlt1
  rw [← hw_norm]
  calc |‖affineExtGrad σ ((fun w ↦ u (S.vertPoint w)) ∘ S.cellVertex c')‖ - ‖w_v‖|
      ≤ ‖affineExtGrad σ ((fun w ↦ u (S.vertPoint w)) ∘ S.cellVertex c') - w_v‖ :=
        abs_norm_sub_norm_le _ _
    _ = ‖affineExtGrad σ rem_i‖ := by rw [hgrad_sub]
    _ < η := hrem_grad

private theorem continuum_slope_sq_eq_sum_facets {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {u : BoundaryPoint P → ℝ} {K : ℝ≥0} (hu_lip : LipschitzWith K u) :
    ∫ x, ((TauCeti.localLipschitzConstant u x).toReal) ^ 2 ∂(boundaryMeasure P) =
      ((boundaryArea P).toReal)⁻¹ *
        ∑ F ∈ P.facets,
          ∫ v in facetInteriorDomain P F,
            ‖fderiv ℝ (u ∘ facetChartMap P (by omega) F) v‖ ^ 2 ∂volume := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have : IsProbabilityMeasure (boundaryMeasure P) := isProbabilityMeasure_boundaryMeasure P hd2
  have hm_slope : Measurable fun x ↦ TauCeti.localLipschitzConstant u x :=
    hu_lip.continuous.measurable_localLipschitzConstant
  have h_ae_lt : ∀ x : BoundaryPoint P,
      TauCeti.localLipschitzConstant u x ≤ (K : ℝ≥0∞) :=
    fun x ↦ hu_lip.localLipschitzConstant_le x
  have hint_lhs : Integrable
      (fun x ↦ ((TauCeti.localLipschitzConstant u x).toReal) ^ 2)
      (boundaryMeasure P) := by
    refine Integrable.of_bound (hm_slope.ennreal_toReal.pow_const 2).aestronglyMeasurable
      ((K : ℝ) ^ 2) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle : (TauCeti.localLipschitzConstant u x).toReal ≤ (K : ℝ) := by
      simpa using ENNReal.toReal_mono ENNReal.coe_ne_top (h_ae_lt x)
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg hle 2
  have hlin_div := boundary_lintegral_localLipschitzConstant_sq_eq_sum_facets P hd2 hu_lip
  have hlin : ∫⁻ x, TauCeti.localLipschitzConstant u x ^ 2 ∂boundaryMeasure P =
      (boundaryArea P)⁻¹ *
        ∑ F ∈ P.facets,
          ∫⁻ v in facetInteriorDomain P F,
            ‖fderiv ℝ (u ∘ facetChartMap P hd1 F) v‖ₑ ^ 2 ∂volume := by
    have h1 := congrArg (· * 2) hlin_div
    rwa [ENNReal.div_mul_cancel (by norm_num) (by norm_num),
      ENNReal.div_mul_cancel (by norm_num) (by norm_num)] at h1
  have hboch_lhs :
      ∫ x, ((TauCeti.localLipschitzConstant u x).toReal) ^ 2 ∂(boundaryMeasure P) =
        (∫⁻ x, TauCeti.localLipschitzConstant u x ^ 2 ∂boundaryMeasure P).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hint_lhs.aestronglyMeasurable]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    have hne_top : TauCeti.localLipschitzConstant u x ≠ ⊤ :=
      lt_of_le_of_lt (h_ae_lt x) ENNReal.coe_lt_top |>.ne
    rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hne_top]
  rw [hboch_lhs, hlin, ENNReal.toReal_mul, ENNReal.toReal_inv]
  congr 1
  have hF_boch : ∀ F ∈ P.facets,
      ∫⁻ v in facetInteriorDomain P F,
        ‖fderiv ℝ (u ∘ facetChartMap P hd1 F) v‖ₑ ^ 2 ∂volume =
      ENNReal.ofReal
        (∫ v in facetInteriorDomain P F,
          ‖fderiv ℝ (u ∘ facetChartMap P hd1 F) v‖ ^ 2 ∂volume) := by
    intro F _
    set Ω_F := facetInteriorDomain P F
    set u_F := u ∘ facetChartMap P hd1 F
    have huF_lip : LipschitzOnWith K u_F Ω_F := by
      refine LipschitzOnWith.of_dist_le_mul fun v₁ hv₁ v₂ hv₂ ↦ ?_
      dsimp only [u_F, Function.comp_apply]
      calc dist (u (facetChartMap P hd1 F v₁)) (u (facetChartMap P hd1 F v₂))
          ≤ (K : ℝ) * dist (facetChartMap P hd1 F v₁) (facetChartMap P hd1 F v₂) :=
            hu_lip.dist_le_mul _ _
        _ = (K : ℝ) * dist v₁ v₂ := by
            rw [dist_facetChartMap_eq_norm P hd2 F
              (interior_subset hv₁.1) (interior_subset hv₂.1), dist_eq_norm]
    have hvol_lt_top : (volume : Measure (facetAffineSpan P F).direction) Ω_F < ⊤ :=
      volume_facetInteriorDomain_lt_top P F
    let μ_F : Measure (facetAffineSpan P F).direction :=
      (volume : Measure (facetAffineSpan P F).direction).restrict Ω_F
    have : IsFiniteMeasure μ_F := ⟨by rw [Measure.restrict_apply_univ]; exact hvol_lt_top⟩
    have hfderiv_meas : AEStronglyMeasurable (fun v ↦ ‖fderiv ℝ u_F v‖ ^ 2) μ_F :=
      ((measurable_fderiv ℝ u_F).norm.pow_const 2).aestronglyMeasurable
    have hfderiv_bdd : ∀ v ∈ Ω_F, ‖fderiv ℝ u_F v‖ ≤ (K : ℝ) := by
      intro v hv
      have hlip_nhds : ∀ᶠ z in 𝓝 v, dist (u_F z) (u_F v) ≤ (K : ℝ) * dist z v := by
        filter_upwards [(isOpen_facetInteriorDomain P F).mem_nhds hv] with z hz
        exact huF_lip.dist_le_mul z hz v hv
      by_cases hdiff : DifferentiableAt ℝ u_F v
      · refine ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg fun w ↦ ?_
        rcases eq_or_ne w 0 with rfl | hw_ne
        · simp
        · by_contra hgt
          push Not at hgt
          set δ₀ := (‖fderiv ℝ u_F v w‖ - (K : ℝ) * ‖w‖) / (2 * ‖w‖)
          have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
          have hδ₀_pos : 0 < δ₀ := div_pos (by linarith) (by positivity)
          have ho := Asymptotics.isLittleO_iff.mp
            (hasFDerivAt_iff_isLittleO_nhds_zero.mp hdiff.hasFDerivAt) hδ₀_pos
          have ht0 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹) • w) atTop (𝓝 0) := by
            have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n ↦ one_div _
            simpa only [zero_smul] using hinv.smul_const w
          have hvt : Tendsto (fun n : ℕ ↦ v + (((n : ℝ) + 1)⁻¹) • w) atTop (𝓝 v) := by
            simpa using tendsto_const_nhds.add ht0
          obtain ⟨n, hn_o, hn_lip⟩ :=
            ((ht0.eventually ho).and (hvt.eventually hlip_nhds)).exists
          set t := ((n : ℝ) + 1)⁻¹
          have ht_pos : 0 < t := by dsimp [t]; positivity
          change ‖u_F (v + t • w) - u_F v - (fderiv ℝ u_F v) (t • w)‖ ≤ δ₀ * ‖t • w‖ at hn_o
          change dist (u_F (v + t • w)) (u_F v) ≤ (K : ℝ) * dist (v + t • w) v at hn_lip
          have hnorm_tw : ‖t • w‖ = t * ‖w‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
          have hdist_tw : dist (v + t • w) v = t * ‖w‖ := by
            rw [dist_eq_norm, add_sub_cancel_left, hnorm_tw]
          rw [hdist_tw, Real.dist_eq] at hn_lip
          rw [Real.norm_eq_abs, hnorm_tw, map_smul, smul_eq_mul] at hn_o
          have htri : t * ‖fderiv ℝ u_F v w‖ ≤
              |u_F (v + t • w) - u_F v| +
                |u_F (v + t • w) - u_F v - t * fderiv ℝ u_F v w| := by
            have h1 : t * |fderiv ℝ u_F v w| = |t * fderiv ℝ u_F v w| := by
              rw [abs_mul, abs_of_pos ht_pos]
            rw [Real.norm_eq_abs, h1]
            have : t * fderiv ℝ u_F v w =
                (u_F (v + t • w) - u_F v) -
                  (u_F (v + t • w) - u_F v - t * fderiv ℝ u_F v w) := by ring
            conv_lhs => rw [this]
            exact abs_sub _ _
          have hcomb : t * ‖fderiv ℝ u_F v w‖ ≤
              (K : ℝ) * (t * ‖w‖) + δ₀ * (t * ‖w‖) := by linarith
          have hdiv_t : ‖fderiv ℝ u_F v w‖ ≤ ((K : ℝ) + δ₀) * ‖w‖ :=
            le_of_mul_le_mul_left (by linarith) ht_pos
          have hrhs_eq : ((K : ℝ) + δ₀) * ‖w‖ =
              (‖fderiv ℝ u_F v w‖ + (K : ℝ) * ‖w‖) / 2 := by
            dsimp only [δ₀]; field_simp [hw_pos.ne']; ring
          linarith
      · rw [fderiv_zero_of_not_differentiableAt hdiff, ContinuousLinearMap.opNorm_zero]
        exact K.coe_nonneg
    have hint_F : Integrable (fun v ↦ ‖fderiv ℝ u_F v‖ ^ 2) μ_F := by
      refine Integrable.of_bound hfderiv_meas ((K : ℝ) ^ 2) ?_
      rw [ae_restrict_iff' (isOpen_facetInteriorDomain P F).measurableSet]
      exact Eventually.of_forall fun v hv ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        set s : ℝ := ‖fderiv ℝ u_F v‖
        have hs0 : 0 ≤ s := ContinuousLinearMap.opNorm_nonneg (fderiv ℝ u_F v)
        have hsK : s ≤ (K : ℝ) := hfderiv_bdd v hv
        nlinarith
    have hfin_lin : (∫⁻ v, ENNReal.ofReal (‖fderiv ℝ u_F v‖ ^ 2) ∂μ_F) ≠ ⊤ := by
      have hconv : ∀ v, ENNReal.ofReal (‖fderiv ℝ u_F v‖ ^ 2) = ‖‖fderiv ℝ u_F v‖ ^ 2‖ₑ :=
        fun v ↦ by rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simp_rw [hconv]
      exact hint_F.2.ne
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hint_F.aestronglyMeasurable, ENNReal.ofReal_toReal hfin_lin]
    refine lintegral_congr fun v ↦ ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [Finset.sum_congr rfl hF_boch,
    ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun F _ ↦
    ENNReal.toReal_ofReal (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)

private theorem subdivision_dirichletEnergyP1_eq_sum_facets {d : ℕ} (P : ConvexPolytope d)
    (hd : 3 ≤ d) (S : FacetSubdivision P) (f : S.Vert → ℝ) :
    S.dirichletEnergyP1 f =
      ((boundaryArea P).toReal)⁻¹ *
        ∑ F ∈ P.facets,
          ∫ v in facetInteriorDomain P F,
            ‖fderiv ℝ (S.ext f ∘ facetChartMap P (by omega) F) v‖ ^ 2 ∂volume := by
  have hd1 : 1 ≤ d := by omega
  rw [S.dirichletEnergyP1_eq_sum_cells f]
  congr 1
  have hpart :
      (∑ c : S.Cell,
        simplexVolume (S.simplex c) *
          ‖affineExtGrad (S.simplex c) (f ∘ S.cellVertex c)‖ ^ 2) =
      ∑ F ∈ P.facets,
        ∑ c ∈ Finset.univ.filter (fun c : S.Cell ↦ S.cellFacet c = F),
          simplexVolume (S.simplex c) *
            ‖affineExtGrad (S.simplex c) (f ∘ S.cellVertex c)‖ ^ 2 := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hmem_F : S.cellFacet c ∈ P.facets := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ hmem_F]
    simp only [↓reduceIte]
    have h0 : ∑ F ∈ P.facets.erase (S.cellFacet c),
        (if S.cellFacet c = F then
          simplexVolume (S.simplex c) *
            ‖affineExtGrad (S.simplex c) (f ∘ S.cellVertex c)‖ ^ 2
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun F hF ↦ ?_
      have hne : S.cellFacet c ≠ F := (Finset.mem_erase.mp hF).1.symm
      simp [hne]
    rw [h0, add_zero]
  rw [hpart]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  set Ω_F := facetInteriorDomain P F
  set C_F := Finset.univ.filter (fun c : S.Cell ↦ S.cellFacet c = F)
  let ψ_F : S.Cell → Euc (d - 1) → (facetAffineSpan P F).direction := fun c y ↦
    if hc : S.cellFacet c = F then hc ▸ S.facetLinIso c y else 0
  have hψ_eq : ∀ {c : S.Cell} (hc : S.cellFacet c = F) (y : Euc (d - 1)),
      facetEmbed P F (ψ_F c y) = S.ambientMap c y := by
    intro c hc y; subst hc; simp [ψ_F, FacetSubdivision.ambientMap]
  have hψ_iso_vol : ∀ c ∈ C_F, ∀ (E : Set (Euc (d - 1))), MeasurableSet E →
      (volume : Measure (facetAffineSpan P F).direction) (ψ_F c '' E) =
        (volume : Measure (Euc (d - 1))) E := by
    intro c hc E hE
    have hF_eq : S.cellFacet c = F := (Finset.mem_filter.mp hc).2
    subst hF_eq
    have hfn : ψ_F c = S.facetLinIso c := funext fun y ↦ by simp [ψ_F]
    have hpre : (S.facetLinIso c : Euc (d - 1) → _) '' E = (S.facetLinIso c).symm ⁻¹' E :=
      (S.facetLinIso c).toEquiv.image_eq_preimage_symm E
    rw [hfn, hpre]
    exact (S.facetLinIso c).symm.measurePreserving.measure_preimage hE.nullMeasurableSet
  have hopen_sub : ∀ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier ⊆ Ω_F := by
    intro c hc v hv
    obtain ⟨y, hy, rfl⟩ := hv
    have hF_eq : S.cellFacet c = F := (Finset.mem_filter.mp hc).2
    subst hF_eq
    have hy_eq : ψ_F c y = S.facetLinIso c y := by simp [ψ_F]
    rw [hy_eq]
    exact S.image_openCarrier_subset c y hy
  have hopen_meas : ∀ c ∈ C_F, MeasurableSet (ψ_F c '' (S.simplex c).openCarrier) := by
    intro c hc
    have hF_eq : S.cellFacet c = F := (Finset.mem_filter.mp hc).2
    subst hF_eq
    have hfn : ψ_F c = S.facetLinIso c := funext fun _ ↦ by simp [ψ_F]
    rw [hfn]
    exact ((S.facetLinIso c).toHomeomorph.isOpenMap _
      (S.simplex c).isOpen_openCarrier).measurableSet
  have hopen_disj : PairwiseDisjoint (C_F : Set S.Cell)
      (fun c ↦ ψ_F c '' (S.simplex c).openCarrier) := by
    intro c₁ hc₁ c₂ hc₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
    have hF₁ : S.cellFacet c₁ = F := (Finset.mem_filter.mp hc₁).2
    have hF₂ : S.cellFacet c₂ = F := (Finset.mem_filter.mp hc₂).2
    have hamb : S.ambientMap c₁ y₁ = S.ambientMap c₂ y₂ := by
      rw [← hψ_eq hF₁ y₁, ← hψ_eq hF₂ y₂, heq]
    exact Set.disjoint_left.mp (S.openCells_pairwiseDisjoint hne)
      ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hamb.symm⟩
  have hsdiff_null : (volume : Measure (facetAffineSpan P F).direction)
      (Ω_F \ ⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier) = 0 := by
    have hsdiff_sub : Ω_F \ (⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier) ⊆
        ⋃ c ∈ C_F, ψ_F c '' ((S.simplex c).carrier \ (S.simplex c).openCarrier) := by
      intro v ⟨hv_Ω, hv_not⟩
      have hv_F : facetEmbed P F v ∈ F.carrier :=
        (interior_subset hv_Ω.1 : v ∈ facetEmbed P F ⁻¹' F.carrier)
      obtain ⟨c, y, hy_car, hamb⟩ :=
        S.closedCell_cover_frontier (facetEmbed P F v) (F.subset_frontier hv_F)
      have hc_F : S.cellFacet c = F := by
        by_contra hne
        have hG : facetEmbed P F v ∈ (S.cellFacet c).carrier :=
          hamb ▸ S.image_carrier_subset c y hy_car
        exact hv_Ω.2 (Set.mem_iUnion₂.mpr
          ⟨S.cellFacet c, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hG⟩)
      have hc_mem : c ∈ C_F := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc_F⟩
      have hψ_y : ψ_F c y = v := by
        have h1 := (hψ_eq hc_F y).trans hamb
        dsimp only [facetEmbed] at h1
        exact Subtype.ext (add_right_cancel h1)
      have hy_not_op : y ∉ (S.simplex c).openCarrier := fun hy_op ↦
        hv_not (Set.mem_iUnion₂.mpr ⟨c, hc_mem, y, hy_op, hψ_y⟩)
      exact Set.mem_iUnion₂.mpr ⟨c, hc_mem, y, ⟨hy_car, hy_not_op⟩, hψ_y⟩
    refine nonpos_iff_eq_zero.mp ((measure_mono hsdiff_sub).trans ?_)
    refine (measure_biUnion_finset_le C_F _).trans ?_
    suffices h0 : ∀ c ∈ C_F,
        (volume : Measure (facetAffineSpan P F).direction)
          (ψ_F c '' ((S.simplex c).carrier \ (S.simplex c).openCarrier)) = 0 from
      (Finset.sum_eq_zero h0).le
    intro c hc
    exact cell_cast_sdiff_volume_zero P S F c (Finset.mem_filter.mp hc).2
  have hae_union : (Ω_F : Set (facetAffineSpan P F).direction) =ᵐ[volume]
      (⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier) := by
    have hunion_sub : (⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier) ⊆ Ω_F :=
      Set.iUnion₂_subset hopen_sub
    refine ae_iff.mpr ?_
    have hsub : {v : (facetAffineSpan P F).direction |
        ¬ (v ∈ Ω_F ↔ v ∈ ⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier)} ⊆
        Ω_F \ ⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier := by
      intro v hv
      by_cases hvU : v ∈ ⋃ c ∈ C_F, ψ_F c '' (S.simplex c).openCarrier
      · exfalso; exact hv ⟨fun _ ↦ hvU, fun _ ↦ hunion_sub hvU⟩
      · refine ⟨?_, hvU⟩
        by_contra hvΩ
        exact hv ⟨fun h ↦ absurd h hvΩ, fun h ↦ absurd h hvU⟩
    exact measure_mono_null hsub hsdiff_null
  have hconst_c : ∀ c ∈ C_F,
      Set.EqOn (fun v ↦ ‖fderiv ℝ (S.ext f ∘ facetChartMap P hd1 F) v‖ ^ 2)
        (fun _ ↦ ‖affineExtGrad (S.simplex c) (f ∘ S.cellVertex c)‖ ^ 2)
        (ψ_F c '' (S.simplex c).openCarrier) := by
    intro c hc v hv
    obtain ⟨y, hy, rfl⟩ := hv
    have hF_eq : S.cellFacet c = F := (Finset.mem_filter.mp hc).2
    dsimp only [ψ_F]
    rw [dite_eq_left hF_eq]
    have hn := S.norm_fderiv_ext_facetChartMap_of_mem_openCarrier f F hF_eq hy
    dsimp only at hn
    rw [hn]
  have hint_c : ∀ c ∈ C_F, IntegrableOn
      (fun v ↦ ‖fderiv ℝ (S.ext f ∘ facetChartMap P hd1 F) v‖ ^ 2)
      (ψ_F c '' (S.simplex c).openCarrier) volume := by
    intro c hc
    have hfin_c : (volume : Measure (facetAffineSpan P F).direction)
        (ψ_F c '' (S.simplex c).openCarrier) < ⊤ := by
      rw [hψ_iso_vol c hc _ (S.simplex c).isOpen_openCarrier.measurableSet]
      exact (measure_mono (S.simplex c).openCarrier_subset_carrier).trans_lt
        (S.simplex c).isCompact_carrier.measure_lt_top
    exact (integrableOn_const (hs := hfin_c.ne)).congr_fun_ae
      (ae_restrict_of_forall_mem (hopen_meas c hc) fun v hv ↦ (hconst_c c hc hv).symm)
  rw [setIntegral_congr_set hae_union,
    integral_biUnion_finset C_F hopen_meas hopen_disj hint_c]
  refine (Finset.sum_congr rfl fun c hc ↦ ?_).symm
  rw [setIntegral_congr_fun (hopen_meas c hc) (hconst_c c hc), setIntegral_const,
    smul_eq_mul, Measure.real,
    hψ_iso_vol c hc _ (S.simplex c).isOpen_openCarrier.measurableSet]
  have hop_eq : (volume : Measure (Euc (d - 1))) (S.simplex c).openCarrier =
      ENNReal.ofReal (simplexVolume (S.simplex c)) := by
    have h1 : (volume : Measure (Euc (d - 1))) (S.simplex c).openCarrier =
        (volume : Measure (Euc (d - 1))) (S.simplex c).carrier := by
      apply le_antisymm (measure_mono (S.simplex c).openCarrier_subset_carrier)
      calc (volume : Measure (Euc (d - 1))) (S.simplex c).carrier
          ≤ (volume : Measure (Euc (d - 1)))
              ((S.simplex c).openCarrier ∪
                ((S.simplex c).carrier \ (S.simplex c).openCarrier)) :=
            measure_mono (fun x hx ↦ by
              by_cases h : x ∈ (S.simplex c).openCarrier
              · exact Or.inl h
              · exact Or.inr ⟨hx, h⟩)
        _ ≤ (volume : Measure (Euc (d - 1))) (S.simplex c).openCarrier +
            (volume : Measure (Euc (d - 1)))
              ((S.simplex c).carrier \ (S.simplex c).openCarrier) :=
            measure_union_le _ _
        _ = (volume : Measure (Euc (d - 1))) (S.simplex c).openCarrier := by
            rw [(S.simplex c).volume_carrier_sdiff_openCarrier, add_zero]
    rw [h1, volume_carrier_eq_ofReal_simplexVolume]
  rw [hop_eq, ENNReal.toReal_ofReal (simplexVolume_pos (S.simplex c)).le]

/-- **Proposition `prop:spectral-convergence` Part (1) (`AlexandrovSpectralPolytopes-2026.tex`
L711–719)**: along any shape-regular sequence `S_k : ℕ → FacetSubdivision P` (`3 ≤ d`) with
`maxEdgeLen → 0` and uniform shape-regularity `θ₀ > 0`, both `p1SpectralGap` and `cotanSpectralGap`
converge to `continuumSpectralGap P`, and if `maxAnisotropy → 0`, `altitudeSpectralGap` converges to
`(d - 1) * continuumSpectralGap P`. -/
theorem prop_spectral_convergence_part1 {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (S_k : ℕ → FacetSubdivision P)
    (hmesh : Tendsto (fun k ↦ (S_k k).maxEdgeLen) atTop (𝓝 0))
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hshape : ∀ (k : ℕ) (c : (S_k k).Cell) (i : Fin d),
      θ₀ * maxSimplexEdge ((S_k k).simplex c) ≤ simplexAltitude ((S_k k).simplex c) i) :
    Tendsto (fun k ↦ (S_k k).p1SpectralGap) atTop (𝓝 (continuumSpectralGap P)) ∧
    Tendsto (fun k ↦ (S_k k).cotanSpectralGap) atTop (𝓝 (continuumSpectralGap P)) ∧
    (Tendsto (fun k ↦ (S_k k).maxAnisotropy) atTop (𝓝 0) →
      Tendsto (fun k ↦ (S_k k).altitudeSpectralGap) atTop
        (𝓝 (((d : ℝ) - 1) * continuumSpectralGap P))) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have : IsProbabilityMeasure (boundaryMeasure P) := isProbabilityMeasure_boundaryMeasure P hd2
  have hA_pos : 0 < (boundaryArea P).toReal :=
    ENNReal.toReal_pos (boundaryArea_pos P hd2).ne' (boundaryArea_lt_top P hd2).ne
  -- Step 1: Upper bound on `(S_k k).p1SpectralGap` via nodal interpolation of any admissible `u`:
  have h_upper : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ k in atTop, (S_k k).p1SpectralGap < continuumSpectralGap P + ε := by
    intro ε hε
    obtain ⟨q, ⟨u, ⟨K, hu_lip⟩, hu_mean, hu2_pos, rfl⟩, hq_lt⟩ :=
      (csInf_lt_iff (continuumRayleighSet_bddBelow P)
        (continuumRayleighSet_nonempty P hd2)).mp (lt_add_of_pos_right (continuumSpectralGap P) hε)
    set u_k : ∀ k : ℕ, (S_k k).Vert → ℝ := fun k v ↦ u ((S_k k).vertPoint v)
    set pi_k : ℕ → BoundaryPoint P → ℝ := fun k ↦ (S_k k).ext (u_k k)
    -- Pointwise uniform interpolation bound `|pi_k k x - u x| ≤ (K : ℝ) * (S_k k).maxEdgeLen`:
    have hunif_err : ∀ (k : ℕ) (x : BoundaryPoint P),
        |pi_k k x - u x| ≤ (K : ℝ) * (S_k k).maxEdgeLen := by
      intro k x
      obtain ⟨c, y, hy, rfl⟩ := (S_k k).exists_closedCell_preimage x
      have hy_bary := (mem_carrier_iff_baryCoord_nonneg ((S_k k).simplex c) y).mp hy
      have hsum1 := sum_baryCoord_eq_one ((S_k k).simplex c) y
      have hdiff_eq : pi_k k ((S_k k).chart c y) - u ((S_k k).chart c y) =
          ∑ i : Fin d,
            (u ((S_k k).vertPoint ((S_k k).cellVertex c i)) - u ((S_k k).chart c y)) *
              baryCoord ((S_k k).simplex c) i y := by
        dsimp only [pi_k, u_k]
        rw [(S_k k).ext_chart hy]
        unfold affineExt
        dsimp only [Function.comp_apply]
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum1, mul_one]
      rw [hdiff_eq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm_le : ∀ i : Fin d,
          |(u ((S_k k).vertPoint ((S_k k).cellVertex c i)) - u ((S_k k).chart c y)) *
            baryCoord ((S_k k).simplex c) i y| ≤
          ((K : ℝ) * (S_k k).maxEdgeLen) * baryCoord ((S_k k).simplex c) i y := by
        intro i
        rw [abs_mul, abs_of_nonneg (hy_bary i)]
        refine mul_le_mul_of_nonneg_right ?_ (hy_bary i)
        rw [← (S_k k).chart_vertex c i, ← Real.dist_eq]
        refine (hu_lip.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
        rw [(S_k k).dist_chart_eq_norm c (((S_k k).simplex c).vertex_mem_carrier i) hy]
        -- Convex-hull diameter bound `‖vertex i - y‖ ≤ maxSimplexEdge`:
        have hy_comb : ((S_k k).simplex c).vertex i - y =
            ∑ j : Fin d, baryCoord ((S_k k).simplex c) j y •
              (((S_k k).simplex c).vertex i - ((S_k k).simplex c).vertex j) := by
          conv_lhs => rw [← sum_baryCoord_smul_vertex ((S_k k).simplex c) y]
          simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum1, one_smul]
        rw [hy_comb]
        calc ‖∑ j : Fin d, baryCoord ((S_k k).simplex c) j y •
                (((S_k k).simplex c).vertex i - ((S_k k).simplex c).vertex j)‖
            ≤ ∑ j : Fin d, ‖baryCoord ((S_k k).simplex c) j y •
                (((S_k k).simplex c).vertex i - ((S_k k).simplex c).vertex j)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ j : Fin d, baryCoord ((S_k k).simplex c) j y * (S_k k).maxEdgeLen := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hy_bary j)]
              exact mul_le_mul_of_nonneg_left
                ((norm_vertex_sub_le_maxSimplexEdge ((S_k k).simplex c) i j).trans
                  ((S_k k).maxSimplexEdge_le_maxEdgeLen c))
                (hy_bary j)
          _ = (S_k k).maxEdgeLen := by rw [← Finset.sum_mul, hsum1, one_mul]
      calc ∑ i : Fin d, _
          ≤ ∑ i : Fin d, ((K : ℝ) * (S_k k).maxEdgeLen) * baryCoord ((S_k k).simplex c) i y :=
            Finset.sum_le_sum fun i _ ↦ hterm_le i
        _ = (K : ℝ) * (S_k k).maxEdgeLen := by rw [← Finset.mul_sum, hsum1, mul_one]
    -- Step 1a: Mean `m_k := (S_k k).baryMean (u_k k) → 0` and centered massForm `→ ∫ u^2 dμ`:
    set m_k : ℕ → ℝ := fun k ↦ (S_k k).baryMean (u_k k)
    have hm_tendsto : Tendsto m_k atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_)
        (by simpa [mul_zero] using hmesh.const_mul (K : ℝ))
      have hm_eq : m_k k = ∫ x, (pi_k k x - u x) ∂(boundaryMeasure P) := by
        have hint_pi : Integrable (pi_k k) (boundaryMeasure P) :=
          ((S_k k).continuous_ext (u_k k)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hint_u : Integrable u (boundaryMeasure P) :=
          hu_lip.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [MeasureTheory.integral_sub hint_pi hint_u, hu_mean, sub_zero,
          (S_k k).integral_ext_eq_sum_baryWeight (u_k k)]
        rfl
      rw [hm_eq, Real.norm_eq_abs]
      calc |∫ x, (pi_k k x - u x) ∂(boundaryMeasure P)|
          ≤ ∫ x, |pi_k k x - u x| ∂(boundaryMeasure P) := abs_integral_le_integral_abs
        _ ≤ ∫ _x, ((K : ℝ) * (S_k k).maxEdgeLen) ∂(boundaryMeasure P) :=
            MeasureTheory.integral_mono
              ((((S_k k).continuous_ext (u_k k)).sub hu_lip.continuous).abs
                |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              (integrable_const _) (hunif_err k)
        _ = (K : ℝ) * (S_k k).maxEdgeLen := by
            rw [MeasureTheory.integral_const, probReal_univ, one_smul]
    set g_k : ∀ k : ℕ, (S_k k).Vert → ℝ := fun k v ↦ u_k k v - m_k k
    have hmass_tendsto : Tendsto (fun k ↦ (S_k k).massForm (g_k k)) atTop
        (𝓝 (∫ x, (u x) ^ 2 ∂(boundaryMeasure P))) := by
      obtain ⟨B_u, hB_u⟩ :=
        isCompact_univ.exists_bound_of_continuousOn hu_lip.continuous.continuousOn
      have hB_nn : 0 ≤ B_u := (norm_nonneg _).trans (hB_u (BoundaryPoint.nonempty P hd1).some
        (Set.mem_univ _))
      refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
      have herr_0 : Tendsto (fun k ↦ (K : ℝ) * (S_k k).maxEdgeLen + |m_k k|) atTop (𝓝 0) := by
        simpa using (hmesh.const_mul (K : ℝ)).add hm_tendsto.abs
      let C_u : ℝ := 2 * B_u + 1
      have hCu_pos : 0 < C_u := by dsimp [C_u]; linarith
      have hev1 := (Metric.tendsto_nhds.mp herr_0) (min 1 (δ / (2 * C_u)))
        (lt_min zero_lt_one (by positivity))
      filter_upwards [hev1] with k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg
        (mul_nonneg K.coe_nonneg (S_k k).maxEdgeLen_pos.le) (abs_nonneg _))] at hk
      have hk_le1 : (K : ℝ) * (S_k k).maxEdgeLen + |m_k k| ≤ 1 := (min_le_left _ _).trans' hk.le
      have hk_ltδ : (K : ℝ) * (S_k k).maxEdgeLen + |m_k k| < δ / (2 * C_u) :=
        lt_of_lt_of_le hk (min_le_right _ _)
      have hpt : ∀ x : BoundaryPoint P,
          |((S_k k).ext (g_k k) x) ^ 2 - (u x) ^ 2| ≤
            C_u * ((K : ℝ) * (S_k k).maxEdgeLen + |m_k k|) := by
        intro x
        rw [(S_k k).ext_sub_const (u_k k) (m_k k) x]
        set a := pi_k k x - m_k k
        set b := u x
        have hab : |a - b| ≤ (K : ℝ) * (S_k k).maxEdgeLen + |m_k k| := by
          have : a - b = (pi_k k x - u x) - m_k k := by dsimp [a, b]; ring
          rw [this]
          exact (abs_sub _ _).trans (add_le_add (hunif_err k x) le_rfl)
        have hb_le : |b| ≤ B_u := by simpa [Real.norm_eq_abs] using hB_u x (Set.mem_univ x)
        have ha_add_b : |a + b| ≤ C_u := by
          have : a + b = (a - b) + 2 * b := by ring
          rw [this]
          have h2b : |2 * b| = 2 * |b| := by rw [abs_mul, abs_of_nonneg zero_le_two]
          calc |(a - b) + 2 * b| ≤ |a - b| + 2 * |b| := (abs_add_le _ _).trans (by rw [h2b])
            _ ≤ 1 + 2 * B_u := by linarith [hab.trans hk_le1]
            _ = C_u := by dsimp [C_u]; ring
        have hsq : a ^ 2 - b ^ 2 = (a + b) * (a - b) := by ring
        rw [hsq, abs_mul]
        exact mul_le_mul ha_add_b hab (abs_nonneg _) hCu_pos.le
      rw [Real.dist_eq]
      have hint_g2 : Integrable (fun x ↦ ((S_k k).ext (g_k k) x) ^ 2) (boundaryMeasure P) :=
        (((S_k k).continuous_ext (g_k k)).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_u2 : Integrable (fun x ↦ (u x) ^ 2) (boundaryMeasure P) :=
        (hu_lip.continuous.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      unfold FacetSubdivision.massForm
      rw [← MeasureTheory.integral_sub hint_g2 hint_u2]
      calc |∫ x, (((S_k k).ext (g_k k) x) ^ 2 - (u x) ^ 2) ∂(boundaryMeasure P)|
          ≤ ∫ x, |((S_k k).ext (g_k k) x) ^ 2 - (u x) ^ 2| ∂(boundaryMeasure P) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _x, (C_u * ((K : ℝ) * (S_k k).maxEdgeLen + |m_k k|)) ∂(boundaryMeasure P) :=
            MeasureTheory.integral_mono (hint_g2.sub hint_u2).abs (integrable_const _) hpt
        _ = C_u * ((K : ℝ) * (S_k k).maxEdgeLen + |m_k k|) := by
            rw [MeasureTheory.integral_const, probReal_univ, one_smul]
        _ < C_u * (δ / (2 * C_u)) := mul_lt_mul_of_pos_left hk_ltδ hCu_pos
        _ = δ / 2 := by field_simp [hCu_pos.ne']
        _ < δ := half_lt_self hδ
    -- Step 1b: Energy convergence `(S_k k).dirichletEnergyP1 (u_k k) → ∫ (lip u)^2 dμ` via
    -- facetwise Rademacher + Lebesgue Dominated Convergence!
    have henergy_tendsto : Tendsto (fun k ↦ (S_k k).dirichletEnergyP1 (u_k k)) atTop
        (𝓝 (∫ x, ((TauCeti.localLipschitzConstant u x).toReal) ^ 2 ∂(boundaryMeasure P))) := by
      have hu_slope_eq := continuum_slope_sq_eq_sum_facets P hd hu_lip
      have hk_slope_eq : ∀ k : ℕ,
          (S_k k).dirichletEnergyP1 (u_k k) =
            ((boundaryArea P).toReal)⁻¹ *
              ∑ F ∈ P.facets,
                ∫ v in facetInteriorDomain P F,
                  ‖fderiv ℝ (pi_k k ∘ facetChartMap P hd1 F) v‖ ^ 2 ∂volume :=
        fun k ↦ subdivision_dirichletEnergyP1_eq_sum_facets P hd (S_k k) (u_k k)
      simp_rw [hk_slope_eq, hu_slope_eq]
      have hfin_sum : ∀ (s : Finset P.Facet),
          (∀ F ∈ s, Tendsto
            (fun k ↦ ∫ v in facetInteriorDomain P F,
              ‖fderiv ℝ (pi_k k ∘ facetChartMap P hd1 F) v‖ ^ 2 ∂volume)
            atTop
            (𝓝 (∫ v in facetInteriorDomain P F,
              ‖fderiv ℝ (u ∘ facetChartMap P hd1 F) v‖ ^ 2 ∂volume))) →
          Tendsto
            (fun k ↦ ∑ F ∈ s, ∫ v in facetInteriorDomain P F,
              ‖fderiv ℝ (pi_k k ∘ facetChartMap P hd1 F) v‖ ^ 2 ∂volume)
            atTop
            (𝓝 (∑ F ∈ s, ∫ v in facetInteriorDomain P F,
              ‖fderiv ℝ (u ∘ facetChartMap P hd1 F) v‖ ^ 2 ∂volume)) := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            simp_rw [Finset.sum_insert ha]
            exact (hs a (Finset.mem_insert_self a s)).add
              (ih fun b hb ↦ hs b (Finset.mem_insert_of_mem hb))
      refine Tendsto.const_mul _ (hfin_sum P.facets fun F _ ↦ ?_)
      -- Dominated convergence on `Ω_F := facetInteriorDomain P F`!
      set A := facetAffineSpan P F
      set Ω_F := facetInteriorDomain P F
      set u_F := u ∘ facetChartMap P hd1 F
      have hvol_lt_top : (volume : Measure A.direction) Ω_F < ⊤ :=
        volume_facetInteriorDomain_lt_top P F
      have : IsFiniteMeasure ((volume : Measure A.direction).restrict Ω_F) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hvol_lt_top⟩
      -- Uniform bound on `‖affineExtGrad ((S_k k).simplex c) (u_k k ∘ cellVertex c)‖ ^ 2`:
      let M_dom : ℝ := (d : ℝ) ^ 2 * ((K : ℝ) + 1) ^ 2 / θ₀ ^ 2
      have hcell_grad_bdd : ∀ (k : ℕ) (c : (S_k k).Cell),
          ‖affineExtGrad ((S_k k).simplex c) (u_k k ∘ (S_k k).cellVertex c)‖ ^ 2 ≤ M_dom := by
        intro k c
        set σ := (S_k k).simplex c
        set L_c := maxSimplexEdge σ
        have hLc_pos : 0 < L_c := maxSimplexEdge_pos σ hd2
        have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr hd1
        have halt_le : ∑ r : Fin d, (simplexAltitude σ r)⁻¹ ^ 2 ≤
            (d : ℝ) * (θ₀ * L_c)⁻¹ ^ 2 := by
          calc ∑ r : Fin d, (simplexAltitude σ r)⁻¹ ^ 2
              ≤ ∑ _r : Fin d, (θ₀ * L_c)⁻¹ ^ 2 := by
                refine Finset.sum_le_sum fun r _ ↦ ?_
                have hr := hshape k c r
                have hpos : 0 < θ₀ * L_c := mul_pos hθ₀ hLc_pos
                exact pow_le_pow_left₀ (inv_nonneg.mpr (hpos.trans_le hr).le)
                  (inv_anti₀ hpos hr) 2
            _ = (d : ℝ) * (θ₀ * L_c)⁻¹ ^ 2 := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hdiff_le : ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·),
            (u_k k ((S_k k).cellVertex c i) - u_k k ((S_k k).cellVertex c j)) ^ 2 ≤
            (d : ℝ) ^ 2 * (((K : ℝ) + 1) * L_c) ^ 2 := by
          calc ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·),
                  (u_k k ((S_k k).cellVertex c i) - u_k k ((S_k k).cellVertex c j)) ^ 2
              ≤ ∑ i : Fin d, ∑ _j : Fin d, (((K : ℝ) + 1) * L_c) ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ ↦ sq_nonneg _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
                have h1 : |u_k k ((S_k k).cellVertex c i) - u_k k ((S_k k).cellVertex c j)| ≤
                    ((K : ℝ) + 1) * L_c := by
                  dsimp only [u_k]
                  rw [← (S_k k).chart_vertex c i, ← (S_k k).chart_vertex c j, ← Real.dist_eq]
                  calc dist (u ((S_k k).chart c (σ.vertex i))) (u ((S_k k).chart c (σ.vertex j)))
                      ≤ (K : ℝ) * dist ((S_k k).chart c (σ.vertex i))
                          ((S_k k).chart c (σ.vertex j)) := hu_lip.dist_le_mul _ _
                    _ = (K : ℝ) * ‖σ.vertex i - σ.vertex j‖ := by
                        rw [(S_k k).dist_chart_eq_norm c (σ.vertex_mem_carrier i)
                          (σ.vertex_mem_carrier j)]
                    _ ≤ ((K : ℝ) + 1) * L_c := by
                        have hle_L := norm_vertex_sub_le_maxSimplexEdge σ i j
                        nlinarith [K.coe_nonneg, norm_nonneg (σ.vertex i - σ.vertex j)]
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) h1 2
            _ = (d : ℝ) ^ 2 * (((K : ℝ) + 1) * L_c) ^ 2 := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                ring
        have hstiff := (lem_simplex_fem_mass_grad hd2 σ
          (u_k k ∘ (S_k k).cellVertex c)).2.2.2.2.2.2.2.2.1
        dsimp only [Function.comp_apply] at hstiff
        calc ‖affineExtGrad σ (u_k k ∘ (S_k k).cellVertex c)‖ ^ 2
            ≤ ((d : ℝ) * (θ₀ * L_c)⁻¹ ^ 2) *
                ((1 / (d : ℝ)) * ((d : ℝ) ^ 2 * (((K : ℝ) + 1) * L_c) ^ 2)) :=
              hstiff.trans (mul_le_mul halt_le
                (mul_le_mul_of_nonneg_left hdiff_le (by positivity))
                (by positivity) (by positivity))
          _ = M_dom := by
              dsimp only [M_dom]
              field_simp [hd_pos.ne', hθ₀.ne', hLc_pos.ne']
      -- Countable union of `(d - 2)`-skeletons on `Ω_F` is `volume`-null!
      let ψ_k : ∀ k : ℕ, (S_k k).Cell → Euc (d - 1) → (facetAffineSpan P F).direction :=
        fun k c y ↦ if hc : (S_k k).cellFacet c = F then hc ▸ (S_k k).facetLinIso c y else 0
      let openUnion : ℕ → Set (facetAffineSpan P F).direction := fun k ↦
        ⋃ c ∈ Finset.univ.filter (fun c : (S_k k).Cell ↦ (S_k k).cellFacet c = F),
          ψ_k k c '' ((S_k k).simplex c).openCarrier
      have hskel_k_null : ∀ k : ℕ,
          (volume : Measure (facetAffineSpan P F).direction) (Ω_F \ openUnion k) = 0 := by
        intro k
        set S := S_k k
        set C_F := Finset.univ.filter (fun c : S.Cell ↦ S.cellFacet c = F)
        have hψ_eq : ∀ {c : S.Cell} (hc : S.cellFacet c = F) (y : Euc (d - 1)),
            facetEmbed P F (ψ_k k c y) = S.ambientMap c y := by
          intro c hc y
          dsimp only [ψ_k]
          rw [dite_eq_left hc]
          cases hc
          rfl
        have hsdiff_sub : Ω_F \ (⋃ c ∈ C_F, ψ_k k c '' (S.simplex c).openCarrier) ⊆
            ⋃ c ∈ C_F, ψ_k k c '' ((S.simplex c).carrier \ (S.simplex c).openCarrier) := by
          intro v ⟨hv_Ω, hv_not⟩
          have hv_F : facetEmbed P F v ∈ F.carrier :=
            (interior_subset hv_Ω.1 : v ∈ facetEmbed P F ⁻¹' F.carrier)
          obtain ⟨c, y, hy_car, hamb⟩ :=
            S.closedCell_cover_frontier (facetEmbed P F v) (F.subset_frontier hv_F)
          have hc_F : S.cellFacet c = F := by
            by_contra hne
            have hG : facetEmbed P F v ∈ (S.cellFacet c).carrier :=
              hamb ▸ S.image_carrier_subset c y hy_car
            exact hv_Ω.2 (Set.mem_iUnion₂.mpr
              ⟨S.cellFacet c, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩, hG⟩)
          have hc_mem : c ∈ C_F := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc_F⟩
          have hψ_y : ψ_k k c y = v := by
            have h1 := (hψ_eq hc_F y).trans hamb
            dsimp only [facetEmbed] at h1
            exact Subtype.ext (add_right_cancel h1)
          have hy_not_op : y ∉ (S.simplex c).openCarrier := fun hy_op ↦
            hv_not (Set.mem_iUnion₂.mpr ⟨c, hc_mem, y, hy_op, hψ_y⟩)
          exact Set.mem_iUnion₂.mpr ⟨c, hc_mem, y, ⟨hy_car, hy_not_op⟩, hψ_y⟩
        refine nonpos_iff_eq_zero.mp ((measure_mono hsdiff_sub).trans ?_)
        refine (measure_biUnion_finset_le C_F _).trans ?_
        suffices h0 : ∀ c ∈ C_F,
            (volume : Measure A.direction)
              (ψ_k k c '' ((S.simplex c).carrier \ (S.simplex c).openCarrier)) = 0 from
          (Finset.sum_eq_zero h0).le
        intro c hc
        exact cell_cast_sdiff_volume_zero P S F c (Finset.mem_filter.mp hc).2
      have hskel_all_null :
          (volume : Measure A.direction) (⋃ k : ℕ, (Ω_F \ openUnion k)) = 0 :=
        measure_iUnion_null hskel_k_null
      -- Rademacher a.e. differentiability of `u_F` on `Ω_F`:
      have huF_lip : LipschitzOnWith K u_F Ω_F := by
        refine LipschitzOnWith.of_dist_le_mul fun v₁ hv₁ v₂ hv₂ ↦ ?_
        dsimp only [u_F, Function.comp_apply]
        calc dist (u (facetChartMap P hd1 F v₁)) (u (facetChartMap P hd1 F v₂))
            ≤ (K : ℝ) * dist (facetChartMap P hd1 F v₁) (facetChartMap P hd1 F v₂) :=
              hu_lip.dist_le_mul _ _
          _ = (K : ℝ) * dist v₁ v₂ := by
              rw [dist_facetChartMap_eq_norm P hd2 F
                (interior_subset hv₁.1) (interior_subset hv₂.1), dist_eq_norm]
      have hae_diff : ∀ᵐ v ∂(volume : Measure A.direction),
          v ∈ Ω_F → DifferentiableAt ℝ u_F v :=
        huF_lip.locallyLipschitzOn.ae_differentiableAt_of_mem (isOpen_facetInteriorDomain P F)
      have hae_not_skel : ∀ᵐ v ∂(volume : Measure A.direction),
          v ∉ ⋃ k : ℕ, (Ω_F \ openUnion k) :=
        compl_mem_ae_iff.mpr hskel_all_null
      -- Apply `tendsto_integral_of_dominated_convergence` on `volume.restrict Ω_F`!
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M_dom)
        (fun k ↦ ((measurable_fderiv ℝ (pi_k k ∘ facetChartMap P hd1 F)).norm.pow_const 2)
          |>.aestronglyMeasurable)
        (integrable_const M_dom) ?_ ?_
      · intro k
        rw [ae_restrict_iff' (isOpen_facetInteriorDomain P F).measurableSet]
        filter_upwards [hae_not_skel] with v hv_not hv_Ω
        have hv_open : v ∈ openUnion k := by
          by_contra hv_no
          exact hv_not (Set.mem_iUnion.mpr ⟨k, hv_Ω, hv_no⟩)
        obtain ⟨c, hc_mem, y, hy, rfl⟩ := Set.mem_iUnion₂.mp hv_open
        have hF_eq : (S_k k).cellFacet c = F := (Finset.mem_filter.mp hc_mem).2
        dsimp only [ψ_k, pi_k]
        rw [dite_eq_left hF_eq]
        have hn := (S_k k).norm_fderiv_ext_facetChartMap_of_mem_openCarrier (u_k k) F hF_eq hy
        dsimp only at hn
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hn]
        exact hcell_grad_bdd k c
      · rw [ae_restrict_iff' (isOpen_facetInteriorDomain P F).measurableSet]
        filter_upwards [hae_diff, hae_not_skel] with v hv_diff hv_not hv_Ω
        have hdiff_v : DifferentiableAt ℝ u_F v := hv_diff hv_Ω
        set L_v := fderiv ℝ u_F v
        -- Show `‖fderiv ℝ (pi_k k ∘ facetChartMap P hd1 F) v‖ → ‖L_v‖`, then square!
        suffices hnorm_lim : Tendsto
            (fun k ↦ ‖fderiv ℝ (pi_k k ∘ facetChartMap P hd1 F) v‖) atTop (𝓝 ‖L_v‖) from
          hnorm_lim.pow 2
        refine Metric.tendsto_nhds.mpr fun η hη ↦ ?_
        -- Choose `δ_o > 0` from `HasFDerivAt` so `‖u_F (v + h) - u_F v - L_v h‖ ≤ η' * ‖h‖`:
        let η' : ℝ := η * θ₀ / (2 * (d : ℝ) + 1)
        have hη'_pos : 0 < η' := by dsimp [η']; positivity
        have ho := Asymptotics.isLittleO_iff.mp
          (hasFDerivAt_iff_isLittleO_nhds_zero.mp hdiff_v.hasFDerivAt) hη'_pos
        rw [Metric.eventually_nhds_iff] at ho
        obtain ⟨δ_o, hδ_o_pos, hδ_o⟩ := ho
        have hev_mesh := (Metric.tendsto_nhds.mp hmesh) δ_o hδ_o_pos
        filter_upwards [hev_mesh] with k hk_mesh
        rw [Real.dist_eq, sub_zero, abs_of_pos (S_k k).maxEdgeLen_pos] at hk_mesh
        have hv_open : v ∈ openUnion k := by
          by_contra hv_no
          exact hv_not (Set.mem_iUnion.mpr ⟨k, hv_Ω, hv_no⟩)
        obtain ⟨c, hc_mem, hv_c⟩ := Set.mem_iUnion₂.mp hv_open
        have hF_eq : (S_k k).cellFacet c = F := (Finset.mem_filter.mp hc_mem).2
        obtain ⟨y₀, hy₀, hy₀_v⟩ := hv_c
        dsimp only [ψ_k] at hy₀_v
        rw [dite_eq_left hF_eq] at hy₀_v
        rw [Real.dist_eq]
        exact norm_fderiv_interpolant_sub_lt P hd u hθ₀ hη (S_k k) hk_mesh (hshape k) F c hF_eq
          v L_v hδ_o y₀ hy₀ hy₀_v
    -- Combine `hmass_tendsto` and `henergy_tendsto` to bound `(S_k k).p1SpectralGap`:
    have hquot_tendsto :
        Tendsto (fun k ↦ (S_k k).dirichletEnergyP1 (g_k k) / (S_k k).massForm (g_k k)) atTop
          (𝓝 ((∫ x, ((TauCeti.localLipschitzConstant u x).toReal) ^ 2 ∂(boundaryMeasure P)) /
                (∫ x, (u x) ^ 2 ∂(boundaryMeasure P)))) := by
      dsimp only [g_k]
      simp_rw [fun k ↦ (S_k k).dirichletEnergyP1_sub_const (u_k k) (m_k k)]
      exact henergy_tendsto.div hmass_tendsto hu2_pos.ne'
    have hev_pos := hmass_tendsto.eventually (Ioi_mem_nhds hu2_pos)
    have hev_lt := hquot_tendsto.eventually (Iio_mem_nhds hq_lt)
    filter_upwards [hev_pos, hev_lt] with k hmk_pos hqk_lt
    have hmean_gk : (S_k k).baryMean (g_k k) = 0 := (S_k k).baryMean_sub_baryMean (u_k k)
    have hex_ne : ∃ v : (S_k k).Vert, g_k k v ≠ 0 := by
      by_contra hall0
      push Not at hall0
      have hm0 : (S_k k).massForm (g_k k) = 0 := by
        rw [(S_k k).massForm_eq_sum_cells]
        have h0 : ∀ c : (S_k k).Cell,
            simplexVolume ((S_k k).simplex c) *
              ((∑ i : Fin d, (g_k k ((S_k k).cellVertex c i)) ^ 2) +
                (∑ i : Fin d, g_k k ((S_k k).cellVertex c i)) ^ 2) = 0 :=
          fun c ↦ by simp [hall0]
        simp [h0]
      linarith
    have hmem : (S_k k).dirichletEnergyP1 (g_k k) / (S_k k).massForm (g_k k) ∈
        (S_k k).p1RayleighSet :=
      ⟨g_k k, hmean_gk, hex_ne, rfl⟩
    exact (csInf_le (S_k k).p1RayleighSet_bddBelow hmem).trans_lt hqk_lt
  -- Conclude `p1SpectralGap → continuumSpectralGap P`:
  have hp1_tendsto : Tendsto (fun k ↦ (S_k k).p1SpectralGap) atTop
      (𝓝 (continuumSpectralGap P)) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h_upper ε hε)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hlo := (S_k k).p1SpectralGap_ge_continuumSpectralGap
    have hhi := hN k hk
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  -- Conclude `cotanSpectralGap → continuumSpectralGap P` by two-sided mass-lumping squeeze:
  have hcot_tendsto : Tendsto (fun k ↦ (S_k k).cotanSpectralGap) atTop
      (𝓝 (continuumSpectralGap P)) := by
    have hden_tendsto : Tendsto
        (fun k ↦ 1 + (((d : ℝ) - 1) / (2 * ((d : ℝ) + 1))) *
          ((S_k k).maxEdgeLen) ^ 2 * (S_k k).p1SpectralGap) atTop (𝓝 1) := by
      have h0 : Tendsto
          (fun k ↦ (((d : ℝ) - 1) / (2 * ((d : ℝ) + 1))) *
            ((S_k k).maxEdgeLen) ^ 2 * (S_k k).p1SpectralGap) atTop (𝓝 0) := by
        simpa using
          ((hmesh.pow 2).const_mul (((d : ℝ) - 1) / (2 * ((d : ℝ) + 1)))).mul hp1_tendsto
      simpa using tendsto_const_nhds.add h0
    have hlo_tendsto : Tendsto
        (fun k ↦ (S_k k).p1SpectralGap /
          (1 + (((d : ℝ) - 1) / (2 * ((d : ℝ) + 1))) *
            ((S_k k).maxEdgeLen) ^ 2 * (S_k k).p1SpectralGap))
        atTop (𝓝 (continuumSpectralGap P)) := by
      have h := hp1_tendsto.div hden_tendsto one_ne_zero
      rwa [div_one] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_tendsto hp1_tendsto
      (fun k ↦ ((S_k k).cotanSpectralGap_bounds).1)
      (fun k ↦ ((S_k k).cotanSpectralGap_bounds).2)
  -- Conclude `altitudeSpectralGap → (d - 1) * continuumSpectralGap P` when `maxAnisotropy → 0`:
  refine ⟨hp1_tendsto, hcot_tendsto, fun haniso ↦ ?_⟩
  let η_k : ℕ → ℝ := fun k ↦ (S_k k).maxAnisotropy / (1 + (S_k k).maxAnisotropy)
  have hη_nn : ∀ k : ℕ, 0 ≤ η_k k := fun k ↦
    div_nonneg (S_k k).maxAnisotropy_nonneg (by linarith [(S_k k).maxAnisotropy_nonneg])
  have hη_tendsto : Tendsto η_k atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ 1 + (S_k k).maxAnisotropy) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add haniso
    have h := haniso.div h1 one_ne_zero
    rwa [zero_div] at h
  have hev_small : ∀ᶠ k in atTop, 8 * (d : ℝ) ^ 2 * η_k k ≤ 1 / 2 := by
    have h0 : Tendsto (fun k ↦ 8 * (d : ℝ) ^ 2 * η_k k) atTop (𝓝 0) := by
      simpa using hη_tendsto.const_mul (8 * (d : ℝ) ^ 2)
    exact (h0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
  have hedge_η : ∀ (k : ℕ) (c : (S_k k).Cell) {i j : Fin d}, i ≠ j →
      (1 - η_k k) * maxSimplexEdge ((S_k k).simplex c) ≤
        ‖((S_k k).simplex c).vertex i - ((S_k k).simplex c).vertex j‖ := by
    intro k c i j hij
    set α := (S_k k).maxAnisotropy
    have hα_nn : 0 ≤ α := (S_k k).maxAnisotropy_nonneg
    have h1α_pos : 0 < 1 + α := by linarith
    have hm_pos := minSimplexEdge_pos_of_polytope P ((S_k k).simplex c) hd2
    have hle_α : maxSimplexEdge ((S_k k).simplex c) /
        minSimplexEdge ((S_k k).simplex c) hd2 ≤ 1 + α := by
      linarith [(S_k k).anisotropy_cell_le c]
    have h1m : 1 - η_k k = 1 / (1 + α) := by
      have hη_eq : η_k k = α / (1 + α) := rfl
      rw [hη_eq]
      field_simp [h1α_pos.ne']
      ring
    rw [h1m, one_div_mul_eq_div]
    have hdiv_le : maxSimplexEdge ((S_k k).simplex c) / (1 + α) ≤
        minSimplexEdge ((S_k k).simplex c) hd2 := by
      rw [div_le_iff₀ h1α_pos]
      have := (div_le_iff₀ hm_pos).mp hle_α
      linarith
    exact hdiv_le.trans (minSimplexEdge_le_norm_vertex_sub P ((S_k k).simplex c) hd2 hij)
  have hlo_lim : Tendsto
      (fun k ↦ (((d : ℝ) - 1) / (1 + 8 * (d : ℝ) ^ 2 * η_k k)) * (S_k k).cotanSpectralGap)
      atTop (𝓝 (((d : ℝ) - 1) * continuumSpectralGap P)) := by
    have h1 : Tendsto (fun k ↦ 1 + 8 * (d : ℝ) ^ 2 * η_k k) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hη_tendsto.const_mul (8 * (d : ℝ) ^ 2))
    have h2 : Tendsto (fun k ↦ ((d : ℝ) - 1) / (1 + 8 * (d : ℝ) ^ 2 * η_k k))
        atTop (𝓝 ((d : ℝ) - 1)) := by
      have h := (tendsto_const_nhds (x := (d : ℝ) - 1)).div h1 one_ne_zero
      rwa [div_one] at h
    exact h2.mul hcot_tendsto
  have hhi_lim : Tendsto
      (fun k ↦ (((d : ℝ) - 1) / (1 - 8 * (d : ℝ) ^ 2 * η_k k)) * (S_k k).cotanSpectralGap)
      atTop (𝓝 (((d : ℝ) - 1) * continuumSpectralGap P)) := by
    have h1 : Tendsto (fun k ↦ 1 - 8 * (d : ℝ) ^ 2 * η_k k) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hη_tendsto.const_mul (8 * (d : ℝ) ^ 2))
    have h2 : Tendsto (fun k ↦ ((d : ℝ) - 1) / (1 - 8 * (d : ℝ) ^ 2 * η_k k))
        atTop (𝓝 ((d : ℝ) - 1)) := by
      have h := (tendsto_const_nhds (x := (d : ℝ) - 1)).div h1 one_ne_zero
      rwa [div_one] at h
    exact h2.mul hcot_tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim
    (hev_small.mono fun k hk ↦
      ((S_k k).altitudeSpectralGap_bounds_of_anisotropy (hη_nn k) hk (hedge_η k)).1)
    (hev_small.mono fun k hk ↦
      ((S_k k).altitudeSpectralGap_bounds_of_anisotropy (hη_nn k) hk (hedge_η k)).2)

/-! ### 5. Equilateral Simplicial Ratio & Spherical Spectral Convergence
(`prop:spectral-convergence` Part (2)) -/

section SphericalSpectralConvergence

/-- On any simplicial $d$-polytope `P` (`3 ≤ d`) and pulling triangulation `T` whose cells are all
regular $(d - 1)$-simplices (`∀ c, IsRegularSimplex (T.simplex c)`), the routed conductance equals
`(d - 1) * T.toIntrinsicDeltaComplex.cotanWeight` identically on all vertex pairs
(`AlexandrovSpectralPolytopes-2026.tex` L721, L764–765). -/
theorem regular_simplicial_routedConductance_eq_mul_cotanWeight {d : ℕ}
    (P : ConvexPolytope d) (hd : 3 ≤ d) (hSimp : IsSimplicialPolytope P)
    (T : PullingTriangulation P) (hReg : ∀ c : T.Cell, IsRegularSimplex (T.simplex c))
    (a b : P.Vertex) :
    routedConductance P T a b =
      ((d : ℝ) - 1) * T.toIntrinsicDeltaComplex.cotanWeight a b := by
  have hd2 : 2 ≤ d := by omega
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : 0 < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hA_pos : 0 < (boundaryArea P).toReal :=
    ENNReal.toReal_pos (boundaryArea_pos P hd2).ne' (boundaryArea_lt_top P hd2).ne
  by_cases hadj : P.oneSkeleton.Adj a b
  · have hab_ne : a ≠ b := hadj.ne
    simp only [routedConductance, hadj, ↓reduceIte, IntrinsicDeltaComplex.cotanWeight,
      hab_ne]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hc_eq : T.toIntrinsicDeltaComplex.simplex c = T.simplex c := rfl
    -- Rewrite the `cotanWeight` inner filter as an `if` over `{p | p.1 < p.2}`:
    have hfilt_split :
        (∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter
          (fun p ↦ p.1 < p.2 ∧
            ((T.toIntrinsicDeltaComplex.cellVertex c p.1 = a ∧
                T.toIntrinsicDeltaComplex.cellVertex c p.2 = b) ∨
             (T.toIntrinsicDeltaComplex.cellVertex c p.1 = b ∧
                T.toIntrinsicDeltaComplex.cellVertex c p.2 = a))),
          ((d : ℝ) - 1) * T.toIntrinsicDeltaComplex.cotanPairWeight c p.1 p.2) =
        ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
          if (T.cellVertex c p.1 = a ∧ T.cellVertex c p.2 = b) ∨
             (T.cellVertex c p.1 = b ∧ T.cellVertex c p.2 = a)
          then ((d : ℝ) - 1) * T.toIntrinsicDeltaComplex.cotanPairWeight c p.1 p.2
          else 0 := by
      simp_rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases h1 : p.1 < p.2 <;> by_cases h2 :
          (T.cellVertex c p.1 = a ∧ T.cellVertex c p.2 = b) ∨
            (T.cellVertex c p.1 = b ∧ T.cellVertex c p.2 = a) <;>
        simp [h1, h2]
    conv_rhs => rw [Finset.mul_sum, hfilt_split]
    conv_lhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne_p : T.cellVertex c p.1 ≠ T.cellVertex c p.2 :=
      (T.cellVertex_injective c).ne hlt.ne
    have hadj_p : P.oneSkeleton.Adj (T.cellVertex c p.1) (T.cellVertex c p.2) :=
      hSimp.adj_of_mem_facet (T.cellVertex_mem_facet c p.1) (T.cellVertex_mem_facet c p.2) hne_p
    obtain ⟨hlen1, hed1⟩ := liftedFacetWalk_edges_of_adj P (T.cellFacet c)
      (x := ⟨T.cellVertex c p.1, T.cellVertex_mem_facet c p.1⟩)
      (y := ⟨T.cellVertex c p.2, T.cellVertex_mem_facet c p.2⟩) hadj_p
    have hmem_walk : s(a, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges ↔
        (T.cellVertex c p.1 = a ∧ T.cellVertex c p.2 = b) ∨
          (T.cellVertex c p.1 = b ∧ T.cellVertex c p.2 = a) := by
      change s(a, b) ∈ (liftedFacetWalk P (T.cellFacet c) _ _).edges ↔ _
      rw [hed1, List.mem_singleton, Sym2.eq_iff]
      exact ⟨fun h ↦ h.imp (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩),
        fun h ↦ h.imp (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩)⟩
    have hwalk_len : (cellPairShortestWalk P T c p.1 p.2).length = 1 := hlen1
    by_cases hcond : (T.cellVertex c p.1 = a ∧ T.cellVertex c p.2 = b) ∨
        (T.cellVertex c p.1 = b ∧ T.cellVertex c p.2 = a)
    · have hm : s(a, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges := hmem_walk.mpr hcond
      simp only [hm, hcond, ↓reduceIte, hwalk_len, Nat.cast_one, mul_one]
      unfold IntrinsicDeltaComplex.cotanPairWeight
      rw [hc_eq]
      have hoff := (regular_simplex_inner_baryGrad (T.simplex c) hd2 (hReg c)).1 p.1 p.2 hlt.ne
      have hinner : -⟪baryGrad (T.simplex c) p.1, baryGrad (T.simplex c) p.2⟫ =
          (1 / ((d : ℝ) * ((d : ℝ) - 1))) *
            ∑ r : Fin d, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2 := hoff
      have hneg_mul : -(simplexVolume (T.simplex c) *
            ⟪baryGrad (T.simplex c) p.1, baryGrad (T.simplex c) p.2⟫) =
          simplexVolume (T.simplex c) *
            (-⟪baryGrad (T.simplex c) p.1, baryGrad (T.simplex c) p.2⟫) := by ring
      rw [hneg_mul, hinner]
      field_simp [hd_pos.ne', hd1_pos.ne', hA_pos.ne']
    · have hm : s(a, b) ∉ (cellPairShortestWalk P T c p.1 p.2).edges :=
        fun h ↦ hcond (hmem_walk.mp h)
      simp [hm, hcond]
  · simp only [routedConductance, hadj, ↓reduceIte]
    by_cases hab : a = b
    · subst hab; simp
    · simp only [IntrinsicDeltaComplex.cotanWeight, hab, ↓reduceIte]
      have h0 : ∑ c : T.Cell,
          ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter
            (fun p ↦ p.1 < p.2 ∧
              ((T.toIntrinsicDeltaComplex.cellVertex c p.1 = a ∧
                  T.toIntrinsicDeltaComplex.cellVertex c p.2 = b) ∨
               (T.toIntrinsicDeltaComplex.cellVertex c p.1 = b ∧
                  T.toIntrinsicDeltaComplex.cellVertex c p.2 = a))),
            T.toIntrinsicDeltaComplex.cotanPairWeight c p.1 p.2 = 0 := by
        refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun p hp ↦ ?_
        exfalso
        obtain ⟨_, hmatch⟩ := Finset.mem_filter.mp hp
        rcases hmatch.2 with ⟨ha1, hb2⟩ | ⟨hb1, ha2⟩
        · exact hadj (hSimp.adj_of_mem_facet
            (ha1 ▸ T.cellVertex_mem_facet c p.1) (hb2 ▸ T.cellVertex_mem_facet c p.2) hab)
        · exact hadj (hSimp.adj_of_mem_facet
            (ha2 ▸ T.cellVertex_mem_facet c p.2) (hb1 ▸ T.cellVertex_mem_facet c p.1) hab)
      rw [h0, mul_zero]

theorem regular_simplicial_graphSpectralGap_eq_mul_cotanSpectralGap {d : ℕ}
    (P : ConvexPolytope d) (hd : 3 ≤ d) (hSimp : IsSimplicialPolytope P)
    (T : PullingTriangulation P) (hReg : ∀ c : T.Cell, IsRegularSimplex (T.simplex c)) :
    graphSpectralGap P (routedConductance P T) T.baryWeight =
      ((d : ℝ) - 1) * cotanSpectralGap T.toIntrinsicDeltaComplex := by
  have hd1_pos : 0 < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hform : ∀ f : P.Vertex → ℝ,
      graphDirichletForm P (routedConductance P T) f =
        ((d : ℝ) - 1) * T.toIntrinsicDeltaComplex.dirichletEnergyP1 f := by
    intro f
    unfold graphDirichletForm
    rw [T.toIntrinsicDeltaComplex.dirichletEnergyP1_eq_sum_cotanWeight f]
    have hu_sum : ∀ u : P.Vertex,
        (∑ v ∈ P.oneSkeleton.neighborFinset u,
          routedConductance P T u v * (f u - f v) ^ 2) =
        ∑ v : P.Vertex,
          (((d : ℝ) - 1) * T.toIntrinsicDeltaComplex.cotanWeight u v) * (f u - f v) ^ 2 := by
      intro u
      simp_rw [← regular_simplicial_routedConductance_eq_mul_cotanWeight P hd hSimp T hReg]
      rw [← Finset.sum_subset (Finset.subset_univ (P.oneSkeleton.neighborFinset u))]
      intro v _ hv_not
      have hna : ¬ P.oneSkeleton.Adj u v :=
        fun ha ↦ hv_not ((P.oneSkeleton.mem_neighborFinset u v).mpr ha)
      simp [routedConductance, hna]
    simp_rw [hu_sum]
    have hpull : ∑ u : P.Vertex, ∑ v : P.Vertex,
          (((d : ℝ) - 1) * T.toIntrinsicDeltaComplex.cotanWeight u v) * (f u - f v) ^ 2 =
        ((d : ℝ) - 1) * ∑ u : P.Vertex, ∑ v : P.Vertex,
          T.toIntrinsicDeltaComplex.cotanWeight u v * (f u - f v) ^ 2 := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hpull]
    ring
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨q, ⟨f, hvar_pos, rfl⟩, hq_lt⟩ :=
      (csInf_lt_iff (cotanRayleighSet_bddBelow T.toIntrinsicDeltaComplex)
        (cotanRayleighSet_nonempty T.toIntrinsicDeltaComplex)).mp
        (lt_add_of_pos_right (cotanSpectralGap T.toIntrinsicDeltaComplex)
          (div_pos hε hd1_pos))
    have hvar_eq : discreteVar P T.baryWeight f = T.toIntrinsicDeltaComplex.baryVar f := rfl
    have hmem : graphDirichletForm P (routedConductance P T) f /
        discreteVar P T.baryWeight f ∈
        graphRayleighSet P (routedConductance P T) T.baryWeight :=
      ⟨f, hvar_eq.symm ▸ hvar_pos, rfl⟩
    have hle : graphSpectralGap P (routedConductance P T) T.baryWeight ≤
        graphDirichletForm P (routedConductance P T) f / discreteVar P T.baryWeight f :=
      csInf_le (graphRayleighSet_bddBelow P (fun u v _ ↦
        routedConductance_nonneg P T u v) T.baryWeight) hmem
    rw [hform f, hvar_eq, mul_div_assoc] at hle
    have hmul := mul_lt_mul_of_pos_left hq_lt hd1_pos
    have hrhs : ((d : ℝ) - 1) * (cotanSpectralGap T.toIntrinsicDeltaComplex + ε / ((d : ℝ) - 1)) =
        ((d : ℝ) - 1) * cotanSpectralGap T.toIntrinsicDeltaComplex + ε := by
      rw [mul_add, mul_div_cancel₀ _ hd1_pos.ne']
    linarith
  · refine le_csInf (graphRayleighSet_nonempty P (by omega) (routedConductance P T)
      (fun v ↦ T.baryWeight_pos v) T.sum_baryWeight_eq_one) ?_
    rintro q ⟨f, hvar_pos, rfl⟩
    have hvar_eq : discreteVar P T.baryWeight f = T.toIntrinsicDeltaComplex.baryVar f := rfl
    have hmem : T.toIntrinsicDeltaComplex.dirichletEnergyP1 f /
        T.toIntrinsicDeltaComplex.baryVar f ∈
        cotanRayleighSet T.toIntrinsicDeltaComplex :=
      ⟨f, hvar_eq ▸ hvar_pos, rfl⟩
    have hle := csInf_le (cotanRayleighSet_bddBelow T.toIntrinsicDeltaComplex) hmem
    rw [hform f, hvar_eq, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hle hd1_pos.le

/-- Dimension-$3$ equilateral triangle specialization (`I_0` identity in
`AlexandrovSpectralPolytopes-2026.tex` L721): `c_{uv} = 2 w_{uv}^{\mathrm{cot}}` and
`λ_1(G(P), c, m_{\mathrm{bar}}) = 2 λ_1^{\mathrm{cot}}(P)`. -/
theorem equilateral_dim3_routedConductance_and_gap
    (P : ConvexPolytope 3) (hSimp : IsSimplicialPolytope P)
    (T : PullingTriangulation P) (hReg : ∀ c : T.Cell, IsRegularSimplex (T.simplex c)) :
    (∀ u v : P.Vertex,
      routedConductance P T u v = 2 * T.toIntrinsicDeltaComplex.cotanWeight u v) ∧
    graphSpectralGap P (routedConductance P T) T.baryWeight =
      2 * cotanSpectralGap T.toIntrinsicDeltaComplex := by
  have h2 : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
  refine ⟨fun u v ↦ ?_, ?_⟩
  · simpa only [h2] using
      regular_simplicial_routedConductance_eq_mul_cotanWeight P (by decide) hSimp T hReg u v
  · simpa only [h2] using
      regular_simplicial_graphSpectralGap_eq_mul_cotanSpectralGap P (by decide) hSimp T hReg

/-! #### 5A. Origin-Centered Inscribed $3$-Polytopes: Facet Support `h_min → 1` & Cylindrical
Jacobian -/

private def originFacetNormal {d : ℕ} (P : ConvexPolytope d) (h0 : (0 : Euc d) ∈ interior P.carrier)
    (F : P.Facet) : Euc d :=
  (F.exists_unit_normal h0).choose

private def originFacetSupport {d : ℕ} (P : ConvexPolytope d)
    (h0 : (0 : Euc d) ∈ interior P.carrier) (F : P.Facet) : ℝ :=
  (F.exists_unit_normal h0).choose_spec.choose

private theorem norm_originFacetNormal {d : ℕ} (P : ConvexPolytope d)
    (h0 : (0 : Euc d) ∈ interior P.carrier) (F : P.Facet) :
    ‖originFacetNormal P h0 F‖ = 1 :=
  (F.exists_unit_normal h0).choose_spec.choose_spec.1

private theorem originFacetSupport_pos {d : ℕ} (P : ConvexPolytope d)
    (h0 : (0 : Euc d) ∈ interior P.carrier) (F : P.Facet) :
    0 < originFacetSupport P h0 F :=
  (F.exists_unit_normal h0).choose_spec.choose_spec.2.1

private theorem inner_originFacetNormal_eq_on_facet {d : ℕ} (P : ConvexPolytope d)
    (h0 : (0 : Euc d) ∈ interior P.carrier) (F : P.Facet) {y : Euc d} (hy : y ∈ F.carrier) :
    ⟪originFacetNormal P h0 F, y⟫ = originFacetSupport P h0 F := by
  unfold originFacetNormal originFacetSupport
  simpa only [sub_zero] using (F.exists_unit_normal h0).choose_spec.choose_spec.2.2.1 y hy

private theorem inner_originFacetNormal_le_on_carrier {d : ℕ} (P : ConvexPolytope d)
    (h0 : (0 : Euc d) ∈ interior P.carrier) (F : P.Facet) {y : Euc d} (hy : y ∈ P.carrier) :
    ⟪originFacetNormal P h0 F, y⟫ ≤ originFacetSupport P h0 F := by
  unfold originFacetNormal originFacetSupport
  simpa only [sub_zero] using (F.exists_unit_normal h0).choose_spec.choose_spec.2.2.2 y hy

private theorem carrier_eq_inter_originHalfspaces {d : ℕ} (P : ConvexPolytope d)
    (h0 : (0 : Euc d) ∈ interior P.carrier) :
    P.carrier = {x : Euc d | ∀ F ∈ P.facets,
      ⟪originFacetNormal P h0 F, x⟫ ≤ originFacetSupport P h0 F} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hx F _ ↦ inner_originFacetNormal_le_on_carrier P h0 F hx, fun hall ↦ ?_⟩
  by_contra hxP
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hxP (interior_subset h0)
  have hg_pos : 0 < gauge (polytopeGaugeSet P 0) x := by
    simpa only [sub_zero] using gauge_polytopeGaugeSet_pos P h0 (sub_ne_zero.mpr hx0)
  have hg_gt_one : 1 < gauge (polytopeGaugeSet P 0) x := by
    by_contra hle
    push Not at hle
    have hconv : Convex ℝ (polytopeGaugeSet P 0) := P.convex.translate_preimage_right 0
    have hnhds : polytopeGaugeSet P 0 ∈ 𝓝 (0 : Euc d) :=
      (continuous_const_add (0 : Euc d)).continuousAt.preimage_mem_nhds
        (by simpa using mem_interior_iff_mem_nhds.mp h0)
    have hmem : x ∈ closure (polytopeGaugeSet P 0) :=
      (gauge_le_one_iff_mem_closure hconv hnhds).mp hle
    have hclosed : IsClosed (polytopeGaugeSet P 0) := P.isClosed.preimage (continuous_const_add 0)
    rw [hclosed.closure_eq] at hmem
    have hx_in : (0 : Euc d) + x ∈ P.carrier := hmem
    rw [zero_add] at hx_in
    exact hxP hx_in
  let z : Euc d := radialBoundaryInv P 0 x
  have hz_fr : z ∈ frontier P.carrier := radialBoundaryInv_mem_frontier P h0 hx0
  rw [P.frontier_eq_biUnion_facets] at hz_fr
  obtain ⟨F, hF, hzF⟩ := Set.mem_iUnion₂.mp hz_fr
  have h_eq := inner_originFacetNormal_eq_on_facet P h0 F hzF
  have hz_val : z = (gauge (polytopeGaugeSet P 0) x)⁻¹ • x := by
    dsimp only [z, radialBoundaryInv]
    simp
  rw [hz_val, inner_smul_right] at h_eq
  have h_le := hall F hF
  have hb_pos := originFacetSupport_pos P h0 F
  have hmul : originFacetSupport P h0 F * gauge (polytopeGaugeSet P 0) x =
      ⟪originFacetNormal P h0 F, x⟫ := by
    rw [← h_eq]
    field_simp [hg_pos.ne']
  nlinarith

private theorem mem_facet_iff_inner_originFacetNormal_eq {d : ℕ} (P : ConvexPolytope d)
    (h0 : (0 : Euc d) ∈ interior P.carrier) (F : P.Facet) {x : Euc d} (hxP : x ∈ P.carrier) :
    x ∈ F.carrier ↔ ⟪originFacetNormal P h0 F, x⟫ = originFacetSupport P h0 F := by
  refine ⟨fun hxF ↦ inner_originFacetNormal_eq_on_facet P h0 F hxF, fun hx_eq ↦ ?_⟩
  have hd1 : 1 ≤ d := by
    have := F.finrank_add_one
    omega
  set ν_F := originFacetNormal P h0 F
  set h_F := originFacetSupport P h0 F
  obtain ⟨y₀, hy₀⟩ := F.nonempty
  have hy₀_eq : ⟪ν_F, y₀⟫ = h_F := inner_originFacetNormal_eq_on_facet P h0 F hy₀
  have hdir_le : vectorSpan ℝ F.carrier ≤ (Submodule.span ℝ ({ν_F} : Set (Euc d)))ᗮ := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hy₀, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [vsub_eq_sub, SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left,
      inner_sub_left, real_inner_comm ν_F y, real_inner_comm ν_F y₀,
      inner_originFacetNormal_eq_on_facet P h0 F hy, hy₀_eq, sub_self]
  have hν_ne : ν_F ≠ 0 := by
    intro hzero
    have h1 : ‖ν_F‖ = 1 := norm_originFacetNormal P h0 F
    rw [hzero, norm_zero] at h1
    exact zero_ne_one h1
  have hfin_N : Module.finrank ℝ (Submodule.span ℝ ({ν_F} : Set (Euc d)))ᗮ = d - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({ν_F} : Set (Euc d)))
    have hE : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
    rw [hE, finrank_span_singleton hν_ne] at hsum
    omega
  have hfin_F : Module.finrank ℝ (vectorSpan ℝ F.carrier) = d - 1 := by
    have := F.finrank_add_one
    omega
  have hdir_eq : vectorSpan ℝ F.carrier = (Submodule.span ℝ ({ν_F} : Set (Euc d)))ᗮ :=
    Submodule.eq_of_le_of_finrank_eq hdir_le (hfin_F.trans hfin_N.symm)
  have hx_vsub : x - y₀ ∈ vectorSpan ℝ F.carrier := by
    rw [hdir_eq, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      real_inner_comm ν_F x, real_inner_comm ν_F y₀, hx_eq, hy₀_eq, sub_self]
  obtain ⟨ℓ, hℓ⟩ := F.isExposed F.nonempty
  have hy₀_mem : y₀ ∈ {z ∈ P.carrier | ∀ w ∈ P.carrier, ℓ w ≤ ℓ z} := hℓ ▸ hy₀
  have hker : vectorSpan ℝ F.carrier ≤ LinearMap.ker ℓ.toLinearMap := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ hy₀, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [vsub_eq_sub, SetLike.mem_coe, LinearMap.mem_ker]
    have hy_mem : y ∈ {z ∈ P.carrier | ∀ w ∈ P.carrier, ℓ w ≤ ℓ z} := hℓ ▸ hy
    have h_eq_y : ℓ y = ℓ y₀ := le_antisymm (hy₀_mem.2 y hy_mem.1) (hy_mem.2 y₀ hy₀_mem.1)
    change ℓ (y - y₀) = 0
    rw [map_sub, h_eq_y, sub_self]
  have hℓ_sub : ℓ (x - y₀) = 0 := LinearMap.mem_ker.mp (hker hx_vsub)
  have hℓ_x : ℓ x = ℓ y₀ := sub_eq_zero.mp (by rwa [← map_sub])
  rw [hℓ]
  exact ⟨hxP, fun w hw ↦ (hy₀_mem.2 w hw).trans_eq hℓ_x.symm⟩

private def minOriginFacetSupport (P : ConvexPolytope 3)
    (h0 : (0 : Euc 3) ∈ interior P.carrier) : ℝ :=
  P.facets.inf' (facets_nonempty P (by decide)) (originFacetSupport P h0)

private theorem minOriginFacetSupport_pos (P : ConvexPolytope 3)
    (h0 : (0 : Euc 3) ∈ interior P.carrier) :
    0 < minOriginFacetSupport P h0 := by
  unfold minOriginFacetSupport
  exact (Finset.lt_inf'_iff _).mpr fun F _ ↦ originFacetSupport_pos P h0 F

private theorem minOriginFacetSupport_le_facet (P : ConvexPolytope 3)
    (h0 : (0 : Euc 3) ∈ interior P.carrier) (F : P.Facet) :
    minOriginFacetSupport P h0 ≤ originFacetSupport P h0 F :=
  Finset.inf'_le _ (Finset.mem_univ F)

/-- Quantitative inscribed-polyhedron radial proximity bound:
if `(0 : Euc 3) ∈ interior P.carrier`, every vertex of `P` lies on $S^2$, and the canonical facet
subdivision has shape-regularity constant `θ₀ > 0`, then every facet support distance satisfies
`1 - h_F^2 ≤ (3 / (4 * θ₀^2)) * maxEdgeLen^2`, and every boundary point satisfies
`minOriginFacetSupport P h0 ≤ ‖x.1‖ ≤ 1`. -/
private theorem inscribed3_facetSupport_and_norm_bounds (P : ConvexPolytope 3)
    (h0 : (0 : Euc 3) ∈ interior P.carrier)
    (hInsc : ∀ v : P.Vertex, ‖v.1‖ = 1)
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hShape : ∀ (c : (canonicalFacetSubdivision P (by decide)).Cell) (i : Fin 3),
      θ₀ * maxSimplexEdge ((canonicalFacetSubdivision P (by decide)).simplex c) ≤
        simplexAltitude ((canonicalFacetSubdivision P (by decide)).simplex c) i) :
    minOriginFacetSupport P h0 ≤ 1 ∧
    1 - (minOriginFacetSupport P h0) ^ 2 ≤
      (3 / (4 * θ₀ ^ 2)) * (canonicalFacetSubdivision P (by decide)).maxEdgeLen ^ 2 ∧
    ∀ x : BoundaryPoint P, minOriginFacetSupport P h0 ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 1 := by
  let S := canonicalFacetSubdivision P (by decide)
  -- Step 1: Bound `originFacetSupport P h0 F ≤ 1` and `1 - h_F^2 ≤ (3 / (4 * θ₀^2)) * maxEdgeLen^2`
  -- on every facet `F`:
  have hF_bounds : ∀ F : P.Facet,
      originFacetSupport P h0 F ≤ 1 ∧
      1 - (originFacetSupport P h0 F) ^ 2 ≤ (3 / (4 * θ₀ ^ 2)) * S.maxEdgeLen ^ 2 := by
    intro F
    set ν_F := originFacetNormal P h0 F
    set h_F := originFacetSupport P h0 F
    have hν_norm : ‖ν_F‖ = 1 := norm_originFacetNormal P h0 F
    have hh_pos : 0 < h_F := originFacetSupport_pos P h0 F
    -- Pick a cell `c : S.Cell` on `F` via `pullSimplices_cover_and_vertices`:
    obtain ⟨z₀, hz₀⟩ := F.nonempty
    have hdim_F : (ExposedFace.ofFacet P F).dim = 2 := ExposedFace.ofFacet_dim P (by decide) F
    obtain ⟨_, hcov_F, _⟩ :=
      pullSimplices_cover_and_vertices P (canonicalVertOrder P) 2 (ExposedFace.ofFacet P F) hdim_F
    have hz_face : z₀ ∈ (ExposedFace.ofFacet P F).carrier := hz₀
    rw [hcov_F] at hz_face
    obtain ⟨σ_tup, hσ_tup, _⟩ := Set.mem_iUnion₂.mp hz_face
    let c : S.Cell := ⟨(F, σ_tup), hσ_tup⟩
    let σ := S.simplex c
    -- Each vertex `p_i := (S.cellVertex c i).1` lies on `F` and on `S^2`:
    have hp_mem : ∀ i : Fin 3, (S.cellVertex c i).1 ∈ F.carrier := fun i ↦ by
      have h1 : S.ambientMap c (σ.vertex i) ∈ (S.cellFacet c).carrier :=
        S.image_carrier_subset c (σ.vertex i) (σ.vertex_mem_carrier i)
      have h2 : S.ambientMap c (σ.vertex i) = (S.cellVertex c i).1 := S.chart_vertex_eq c i
      rwa [h2] at h1
    have hp_norm : ∀ i : Fin 3, ‖(S.cellVertex c i).1‖ = 1 := fun i ↦ hInsc (S.cellVertex c i)
    have hp_in : ∀ i : Fin 3, ⟪ν_F, (S.cellVertex c i).1⟫ = h_F :=
      fun i ↦ inner_originFacetNormal_eq_on_facet P h0 F (hp_mem i)
    have hh_le_one : h_F ≤ 1 := by
      calc h_F = ⟪ν_F, (S.cellVertex c 0).1⟫ := (hp_in 0).symm
        _ ≤ ‖ν_F‖ * ‖(S.cellVertex c 0).1‖ := real_inner_le_norm _ _
        _ = 1 := by rw [hν_norm, hp_norm 0, mul_one]
    -- Show `h_F • ν_F - b_F ∈ (facetAffineSpan P F).direction` and pull back to `y_c : Euc 2`:
    have hdir_le :
        (facetAffineSpan P F).direction ≤ (Submodule.span ℝ ({ν_F} : Set (Euc 3)))ᗮ := by
      rw [facetAffineSpan, direction_affineSpan,
        vectorSpan_eq_span_vsub_set_right ℝ hz₀, Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      dsimp only
      rw [vsub_eq_sub, SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left,
        inner_sub_left, real_inner_comm ν_F y, real_inner_comm ν_F z₀,
        inner_originFacetNormal_eq_on_facet P h0 F hy,
        inner_originFacetNormal_eq_on_facet P h0 F hz₀, sub_self]
    have hν_ne : ν_F ≠ 0 := by
      intro hzero; rw [hzero, norm_zero] at hν_norm; exact zero_ne_one hν_norm
    have hfin_N : Module.finrank ℝ (Submodule.span ℝ ({ν_F} : Set (Euc 3)))ᗮ = 2 := by
      have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({ν_F} : Set (Euc 3)))
      have hE : Module.finrank ℝ (Euc 3) = 3 := finrank_euclideanSpace_fin
      rw [hE, finrank_span_singleton hν_ne] at hsum
      omega
    have hfin_dir : Module.finrank ℝ (facetAffineSpan P F).direction = 2 := by
      rw [facetAffineSpan, direction_affineSpan]
      have := F.finrank_add_one
      omega
    have hdir_eq : (facetAffineSpan P F).direction = (Submodule.span ℝ ({ν_F} : Set (Euc 3)))ᗮ :=
      Submodule.eq_of_le_of_finrank_eq hdir_le (hfin_dir.trans hfin_N.symm)
    have hb_mem : (facetBasepoint P (S.cellFacet c) : Euc 3) ∈ F.carrier := F.nonempty.some_mem
    have hproj_mem : h_F • ν_F - (facetBasepoint P (S.cellFacet c) : Euc 3) ∈
        (facetAffineSpan P (S.cellFacet c)).direction := by
      change h_F • ν_F - (facetBasepoint P (S.cellFacet c) : Euc 3) ∈
        (facetAffineSpan P F).direction
      rw [hdir_eq, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hν_norm,
        real_inner_comm ν_F (facetBasepoint P (S.cellFacet c) : Euc 3),
        inner_originFacetNormal_eq_on_facet P h0 F hb_mem]
      ring
    let v_proj : (facetAffineSpan P (S.cellFacet c)).direction :=
      ⟨h_F • ν_F - (facetBasepoint P (S.cellFacet c) : Euc 3), hproj_mem⟩
    let y_c : Euc 2 := (S.facetLinIso c).symm v_proj
    have hamb_yc : S.ambientMap c y_c = h_F • ν_F := by
      unfold FacetSubdivision.ambientMap
      rw [(S.facetLinIso c).apply_symm_apply]
      dsimp only [facetEmbed, v_proj]
      exact sub_add_cancel _ _
    -- Equidistance `‖σ.vertex i - y_c‖^2 = 1 - h_F^2` for all `i : Fin 3`:
    have hdist_yc : ∀ i : Fin 3, ‖σ.vertex i - y_c‖ ^ 2 = 1 - h_F ^ 2 := fun i ↦ by
      rw [← S.norm_ambientMap_sub c (σ.vertex i) y_c]
      have hvi : S.ambientMap c (σ.vertex i) = (S.cellVertex c i).1 := S.chart_vertex_eq c i
      rw [hvi, hamb_yc, norm_sub_sq_real, hp_norm i, norm_smul, Real.norm_eq_abs,
        abs_of_pos hh_pos, hν_norm, mul_one, inner_smul_right, real_inner_comm ν_F _, hp_in i]
      ring
    -- Exact inner product `⟪σ.vertex 0 - y_c, σ.vertex i - σ.vertex 0⟫ = -(1/2) ‖v_i - v_0‖^2`:
    have hin_0i : ∀ i : Fin 3, ⟪σ.vertex 0 - y_c, σ.vertex i - σ.vertex 0⟫ =
        -(1 / 2 : ℝ) * ‖σ.vertex i - σ.vertex 0‖ ^ 2 := by
      intro i
      have hsplit : σ.vertex i - y_c = (σ.vertex i - σ.vertex 0) + (σ.vertex 0 - y_c) := by abel
      have hsq := hdist_yc i
      rw [hsplit, norm_add_sq_real, hdist_yc 0,
        real_inner_comm (σ.vertex 0 - y_c) (σ.vertex i - σ.vertex 0)] at hsq
      linarith
    let g_c : Fin 3 → ℝ := fun i ↦ -(1 / 2 : ℝ) * ‖σ.vertex i - σ.vertex 0‖ ^ 2
    have haff_g : ∀ z : Euc 2, affineExt σ g_c z = ⟪σ.vertex 0 - y_c, z - σ.vertex 0⟫ := by
      intro z
      unfold affineExt
      have hz_comb : z - σ.vertex 0 =
          ∑ i : Fin 3, baryCoord σ i z • (σ.vertex i - σ.vertex 0) := by
        conv_lhs => rw [← sum_baryCoord_smul_vertex σ z]
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
          sum_baryCoord_eq_one, one_smul]
      conv_rhs => rw [hz_comb, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right, hin_0i i]
      dsimp only [g_c]
      ring
    have hgrad_g : affineExtGrad σ g_c = σ.vertex 0 - y_c := by
      apply ext_inner_right ℝ
      intro z
      have hdiff := affineExt_sub_eq_inner σ g_c (σ.vertex 0 + z) (σ.vertex 0)
      rw [haff_g (σ.vertex 0 + z), haff_g (σ.vertex 0)] at hdiff
      simp only [add_sub_cancel_left, sub_self, inner_zero_right] at hdiff
      linarith
    -- Bound `‖affineExtGrad σ g_c‖ ^ 2` via `lem_simplex_fem_mass_grad`:
    set L_c := maxSimplexEdge σ
    have hLc_pos : 0 < L_c := maxSimplexEdge_pos σ (by decide)
    have hstiff := (lem_simplex_fem_mass_grad (by decide : 2 ≤ 3) σ g_c).2.2.2.2.2.2.2.2.1
    have halt_le : ∑ r : Fin 3, (simplexAltitude σ r)⁻¹ ^ 2 ≤ 3 * (θ₀ * L_c)⁻¹ ^ 2 := by
      calc ∑ r : Fin 3, (simplexAltitude σ r)⁻¹ ^ 2
          ≤ ∑ _r : Fin 3, (θ₀ * L_c)⁻¹ ^ 2 := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            have hr := hShape c r
            have hpos : 0 < θ₀ * L_c := mul_pos hθ₀ hLc_pos
            exact pow_le_pow_left₀ (inv_nonneg.mpr (hpos.trans_le hr).le)
              (inv_anti₀ hpos hr) 2
        _ = 3 * (θ₀ * L_c)⁻¹ ^ 2 := by norm_num
    have hpair_le : ∀ i j : Fin 3, (g_c i - g_c j) ^ 2 ≤ ((1 / 2 : ℝ) * L_c ^ 2) ^ 2 := by
      intro i j
      have hi0 : 0 ≤ ‖σ.vertex i - σ.vertex 0‖ ^ 2 := sq_nonneg _
      have hi1 : ‖σ.vertex i - σ.vertex 0‖ ^ 2 ≤ L_c ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_vertex_sub_le_maxSimplexEdge σ i 0) 2
      have hj0 : 0 ≤ ‖σ.vertex j - σ.vertex 0‖ ^ 2 := sq_nonneg _
      have hj1 : ‖σ.vertex j - σ.vertex 0‖ ^ 2 ≤ L_c ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_vertex_sub_le_maxSimplexEdge σ j 0) 2
      have habs : |g_c i - g_c j| ≤ (1 / 2 : ℝ) * L_c ^ 2 := by
        dsimp only [g_c]
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsum_pair : ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (i < ·), (g_c i - g_c j) ^ 2 ≤
        3 * ((1 / 2 : ℝ) * L_c ^ 2) ^ 2 := by
      have hexp : (∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (i < ·), (g_c i - g_c j) ^ 2) =
          (g_c 0 - g_c 1) ^ 2 + (g_c 0 - g_c 2) ^ 2 + (g_c 1 - g_c 2) ^ 2 := by
        rw [Fin.sum_univ_three]
        simp only [Finset.sum_filter, Fin.sum_univ_three,
          show ¬ ((0 : Fin 3) < 0) by decide, show ((0 : Fin 3) < 1) by decide,
          show ((0 : Fin 3) < 2) by decide, show ¬ ((1 : Fin 3) < 0) by decide,
          show ¬ ((1 : Fin 3) < 1) by decide, show ((1 : Fin 3) < 2) by decide,
          show ¬ ((2 : Fin 3) < 0) by decide, show ¬ ((2 : Fin 3) < 1) by decide,
          show ¬ ((2 : Fin 3) < 2) by decide, ↓reduceIte]
        ring
      linarith [hpair_le 0 1, hpair_le 0 2, hpair_le 1 2]
    refine ⟨hh_le_one, ?_⟩
    calc 1 - h_F ^ 2 = ‖σ.vertex 0 - y_c‖ ^ 2 := (hdist_yc 0).symm
      _ = ‖affineExtGrad σ g_c‖ ^ 2 := by rw [hgrad_g]
      _ ≤ (3 * (θ₀ * L_c)⁻¹ ^ 2) * ((1 / 3 : ℝ) * (3 * ((1 / 2 : ℝ) * L_c ^ 2) ^ 2)) :=
          hstiff.trans (mul_le_mul halt_le
            (mul_le_mul_of_nonneg_left hsum_pair (by positivity))
            (by positivity) (by positivity))
      _ = (3 / (4 * θ₀ ^ 2)) * L_c ^ 2 := by
          field_simp [hθ₀.ne', hLc_pos.ne']
          ring
      _ ≤ (3 / (4 * θ₀ ^ 2)) * S.maxEdgeLen ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hLc_pos.le (S.maxSimplexEdge_le_maxEdgeLen c) 2)
            (by positivity)
  -- Attain `minOriginFacetSupport` on some facet `F_min`:
  obtain ⟨F_min, _, hF_min_eq⟩ :=
    Finset.exists_mem_eq_inf' (facets_nonempty P (by decide)) (originFacetSupport P h0)
  have hF_min_eq' : minOriginFacetSupport P h0 = originFacetSupport P h0 F_min := hF_min_eq
  refine ⟨by rw [hF_min_eq']; exact (hF_bounds F_min).1,
    by rw [hF_min_eq']; exact (hF_bounds F_min).2, fun x ↦ ?_⟩
  constructor
  · obtain ⟨F, _, hxF⟩ := Set.mem_iUnion₂.mp (P.frontier_eq_biUnion_facets ▸ x.2)
    calc minOriginFacetSupport P h0
        ≤ originFacetSupport P h0 F := minOriginFacetSupport_le_facet P h0 F
      _ = ⟪originFacetNormal P h0 F, x.1⟫ := (inner_originFacetNormal_eq_on_facet P h0 F hxF).symm
      _ ≤ ‖originFacetNormal P h0 F‖ * ‖x.1‖ := real_inner_le_norm _ _
      _ = ‖x.1‖ := by rw [norm_originFacetNormal P h0 F, one_mul]
  · obtain ⟨c, y, hy, rfl⟩ := S.exists_closedCell_preimage x
    rw [S.chart_val_of_mem_carrier c hy]
    have hy_bary := (mem_carrier_iff_baryCoord_nonneg (S.simplex c) y).mp hy
    have hsum1 := sum_baryCoord_eq_one (S.simplex c) y
    have hamb_comb : S.ambientMap c y =
        ∑ i : Fin 3, baryCoord (S.simplex c) i y • (S.cellVertex c i).1 := by
      have hy_eq := (sum_baryCoord_smul_vertex (S.simplex c) y).symm
      have haff : S.ambientMap c y - S.ambientMap c ((S.simplex c).vertex 0) =
          ∑ i : Fin 3, baryCoord (S.simplex c) i y •
            (S.ambientMap c ((S.simplex c).vertex i) -
              S.ambientMap c ((S.simplex c).vertex 0)) := by
        dsimp only [FacetSubdivision.ambientMap, facetEmbed]
        rw [add_sub_add_right_eq_sub]
        have hlin : S.facetLinIso c y - S.facetLinIso c ((S.simplex c).vertex 0) =
            ∑ i : Fin 3, baryCoord (S.simplex c) i y •
              (S.facetLinIso c ((S.simplex c).vertex i) -
                S.facetLinIso c ((S.simplex c).vertex 0)) := by
          rw [← map_sub]
          have hsub_y : y - (S.simplex c).vertex 0 =
              ∑ i : Fin 3, baryCoord (S.simplex c) i y •
                ((S.simplex c).vertex i - (S.simplex c).vertex 0) := by
            conv_lhs => rw [hy_eq]
            simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum1, one_smul]
          rw [hsub_y, map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_sub]
        rw [← Submodule.coe_sub, hlin, Submodule.coe_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Submodule.coe_smul_of_tower, Submodule.coe_sub, add_sub_add_right_eq_sub]
      have hvi : ∀ i : Fin 3, S.ambientMap c ((S.simplex c).vertex i) = (S.cellVertex c i).1 :=
        fun i ↦ S.chart_vertex_eq c i
      simp_rw [hvi] at haff
      have hrhs : ∑ i : Fin 3, baryCoord (S.simplex c) i y •
            ((S.cellVertex c i).1 - (S.cellVertex c 0).1) =
          (∑ i : Fin 3, baryCoord (S.simplex c) i y • (S.cellVertex c i).1) -
            (S.cellVertex c 0).1 := by
        simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum1, one_smul]
      rw [hrhs] at haff
      exact sub_left_inj.mp haff
    rw [hamb_comb]
    calc ‖∑ i : Fin 3, baryCoord (S.simplex c) i y • (S.cellVertex c i).1‖
        ≤ ∑ i : Fin 3, ‖baryCoord (S.simplex c) i y • (S.cellVertex c i).1‖ := norm_sum_le _ _
      _ = ∑ i : Fin 3, baryCoord (S.simplex c) i y := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hy_bary i), hInsc (S.cellVertex c i),
            mul_one]
      _ = 1 := hsum1

/-- Determinant of a continuous linear endomorphism of `ℝ × ℝ` in standard coordinates. -/
private theorem det_plane_clm (L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) :
    L.det = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun f ↦ (f 0, f 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) := (Pi.basisFun ℝ (Fin 2)).map e
  change L.toLinearMap.det = _
  rw [← LinearMap.det_toMatrix b L.toLinearMap, Matrix.det_fin_two]
  have hb0 : b 0 = (1, 0) := by simp [b, e, Pi.basisFun_apply]
  have hb1 : b 1 = (0, 1) := by simp [b, e, Pi.basisFun_apply]
  have hr0 : ∀ p : ℝ × ℝ, b.repr p 0 = p.1 := fun p ↦ by simp [b, e]
  have hr1 : ∀ p : ℝ × ℝ, b.repr p 1 = p.2 := fun p ↦ by simp [b, e]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, hb0, hb1, hr0, hr1]

/-- Open cylindrical parameter rectangle `(-1, 1) × (-π, π)`. -/
private def cylDomain : Set (ℝ × ℝ) :=
  Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi

private theorem isOpen_cylDomain : IsOpen cylDomain :=
  isOpen_Ioo.prod isOpen_Ioo

private theorem measurableSet_cylDomain : MeasurableSet cylDomain :=
  isOpen_cylDomain.measurableSet

private theorem volume_cylDomain :
    (volume : Measure (ℝ × ℝ)) cylDomain = ENNReal.ofReal (4 * Real.pi) := by
  unfold cylDomain
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  have h1 : (1 : ℝ) - (-1) = 2 := by ring
  have h2 : Real.pi - (-Real.pi) = 2 * Real.pi := by ring
  rw [h1, h2, ← ENNReal.ofReal_mul (by norm_num)]
  ring_nf

/-- Clamped axial coordinate `max (-1) (min 1 z) ∈ [-1, 1]` so `cylUnitVec` has unit norm on all of
`ℝ × ℝ` while agreeing with cylindrical coordinates on `[-1, 1] × ℝ`. -/
private def clampUnit (z : ℝ) : ℝ :=
  max (-1) (min 1 z)

private theorem clampUnit_eq_of_mem_Icc {z : ℝ} (hz : z ∈ Set.Icc (-1 : ℝ) 1) :
    clampUnit z = z := by
  unfold clampUnit
  rw [min_eq_right hz.2, max_eq_right hz.1]

/-- Cylindrical parameterization `(z, φ) ↦ (√(1 - z^2) cos φ, √(1 - z^2) sin φ, z)` of $S^2$
(clamped outside `[-1, 1]` so `‖cylUnitVec w‖ = 1` globally on `ℝ × ℝ`). -/
private def cylUnitVec (w : ℝ × ℝ) : Euc 3 :=
  WithLp.toLp 2
    ![Real.sqrt (1 - (clampUnit w.1) ^ 2) * Real.cos w.2,
      Real.sqrt (1 - (clampUnit w.1) ^ 2) * Real.sin w.2,
      clampUnit w.1]

private theorem cylUnitVec_apply_of_mem_Icc {w : ℝ × ℝ} (hw : w.1 ∈ Set.Icc (-1 : ℝ) 1) :
    cylUnitVec w =
      WithLp.toLp 2
        ![Real.sqrt (1 - w.1 ^ 2) * Real.cos w.2,
          Real.sqrt (1 - w.1 ^ 2) * Real.sin w.2,
          w.1] := by
  simp only [cylUnitVec, clampUnit_eq_of_mem_Icc hw]

private theorem norm_cylUnitVec (w : ℝ × ℝ) : ‖cylUnitVec w‖ = 1 := by
  have hz : clampUnit w.1 ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hnn : 0 ≤ 1 - (clampUnit w.1) ^ 2 := by nlinarith [hz.1, hz.2]
  have hsq : ‖cylUnitVec w‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, cylUnitVec, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    calc (Real.sqrt (1 - (clampUnit w.1) ^ 2) * Real.cos w.2) ^ 2 +
            (Real.sqrt (1 - (clampUnit w.1) ^ 2) * Real.sin w.2) ^ 2 + (clampUnit w.1) ^ 2
        = Real.sqrt (1 - (clampUnit w.1) ^ 2) ^ 2 *
            (Real.cos w.2 ^ 2 + Real.sin w.2 ^ 2) + (clampUnit w.1) ^ 2 := by ring
      _ = (1 - (clampUnit w.1) ^ 2) * 1 + (clampUnit w.1) ^ 2 := by
          rw [Real.sq_sqrt hnn, Real.cos_sq_add_sin_sq]
      _ = 1 := by ring
  nlinarith [norm_nonneg (cylUnitVec w)]

private theorem continuous_cylUnitVec : Continuous cylUnitVec := by
  unfold cylUnitVec clampUnit
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · change Continuous fun p : ℝ × ℝ ↦
      Real.sqrt (1 - max (-1) (min 1 p.1) ^ 2) * Real.cos p.2
    fun_prop
  · change Continuous fun p : ℝ × ℝ ↦
      Real.sqrt (1 - max (-1) (min 1 p.1) ^ 2) * Real.sin p.2
    fun_prop
  · change Continuous fun p : ℝ × ℝ ↦ max (-1) (min 1 p.1)
    fun_prop

private theorem cylUnitVec_injOn : Set.InjOn cylUnitVec cylDomain := by
  intro w₁ hw₁ w₂ hw₂ heq
  have hz₁_Icc : w₁.1 ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self hw₁.1
  have hz₂_Icc : w₂.1 ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self hw₂.1
  have hc2 : (cylUnitVec w₁).ofLp 2 = (cylUnitVec w₂).ofLp 2 := by rw [heq]
  simp only [cylUnitVec_apply_of_mem_Icc hz₁_Icc, cylUnitVec_apply_of_mem_Icc hz₂_Icc,
    WithLp.ofLp_toLp, Matrix.cons_val] at hc2
  have hs_pos : 0 < Real.sqrt (1 - w₁.1 ^ 2) :=
    Real.sqrt_pos.mpr (by nlinarith [hw₁.1.1, hw₁.1.2])
  have hc0 : (cylUnitVec w₁).ofLp 0 = (cylUnitVec w₂).ofLp 0 := by rw [heq]
  have hc1 : (cylUnitVec w₁).ofLp 1 = (cylUnitVec w₂).ofLp 1 := by rw [heq]
  simp only [cylUnitVec_apply_of_mem_Icc hz₁_Icc, cylUnitVec_apply_of_mem_Icc hz₂_Icc,
    WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, ← hc2] at hc0 hc1
  have hcos : Real.cos w₁.2 = Real.cos w₂.2 := mul_left_cancel₀ hs_pos.ne' hc0
  have hsin : Real.sin w₁.2 = Real.sin w₂.2 := mul_left_cancel₀ hs_pos.ne' hc1
  have harg₁ := Complex.arg_cos_add_sin_mul_I (Set.Ioo_subset_Ioc_self hw₁.2)
  have harg₂ := Complex.arg_cos_add_sin_mul_I (Set.Ioo_subset_Ioc_self hw₂.2)
  have hcpx : Complex.cos (w₁.2 : ℂ) + Complex.sin (w₁.2 : ℂ) * Complex.I =
      Complex.cos (w₂.2 : ℂ) + Complex.sin (w₂.2 : ℂ) * Complex.I := by
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
  exact Prod.ext hc2 (harg₁.symm.trans ((congrArg Complex.arg hcpx).trans harg₂))

/-- Every unit vector `u : Euc 3` outside the single plane `{u | u 1 = 0}` lies in
`cylUnitVec '' cylDomain`. -/
private theorem exists_cylDomain_of_unit_of_coord1_ne_zero {u : Euc 3}
    (hu : ‖u‖ = 1) (hu1 : u.ofLp 1 ≠ 0) :
    ∃ w ∈ cylDomain, cylUnitVec w = u := by
  have hnorm_sq : (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 + (u.ofLp 2) ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu
    simpa only [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs,
      sq_abs] using h
  have hu1_sq : 0 < (u.ofLp 1) ^ 2 := sq_pos_of_ne_zero hu1
  have hz_sq_lt : (u.ofLp 2) ^ 2 < 1 := by nlinarith [sq_nonneg (u.ofLp 0)]
  have hz_Ioo : u.ofLp 2 ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by nlinarith [sq_nonneg (u.ofLp 2 + 1)], by nlinarith [sq_nonneg (u.ofLp 2 - 1)]⟩
  let ζ : ℂ := ⟨u.ofLp 0, u.ofLp 1⟩
  have hζ_im : ζ.im = u.ofLp 1 := rfl
  have hζ_re : ζ.re = u.ofLp 0 := rfl
  have hζ_norm : ‖ζ‖ = Real.sqrt (1 - (u.ofLp 2) ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]
    congr 1
    linarith
  have harg_ne_pi : Complex.arg ζ ≠ Real.pi := by
    rw [ne_eq, Complex.arg_eq_pi_iff]
    rintro ⟨_, him⟩
    exact hu1 (hζ_im ▸ him)
  have hφ_Ioo : Complex.arg ζ ∈ Set.Ioo (-Real.pi) Real.pi :=
    ⟨Complex.neg_pi_lt_arg ζ, lt_of_le_of_ne (Complex.arg_le_pi ζ) harg_ne_pi⟩
  refine ⟨(u.ofLp 2, Complex.arg ζ), ⟨hz_Ioo, hφ_Ioo⟩, ?_⟩
  rw [cylUnitVec_apply_of_mem_Icc (Set.Ioo_subset_Icc_self hz_Ioo)]
  ext i
  fin_cases i
  · change Real.sqrt (1 - (u.ofLp 2) ^ 2) * Real.cos (Complex.arg ζ) = u.ofLp 0
    rw [← hζ_norm, Complex.norm_mul_cos_arg, hζ_re]
  · change Real.sqrt (1 - (u.ofLp 2) ^ 2) * Real.sin (Complex.arg ζ) = u.ofLp 1
    rw [← hζ_norm, Complex.norm_mul_sin_arg, hζ_im]
  · rfl

/-- Radial distance `r(w) = (gauge_{P}(cylUnitVec w))⁻¹ > 0` from the origin to `∂P` along
`cylUnitVec w`. -/
private def cylRadius (P : ConvexPolytope 3) (_h0 : (0 : Euc 3) ∈ interior P.carrier)
    (w : ℝ × ℝ) : ℝ :=
  (gauge (polytopeGaugeSet P 0) (cylUnitVec w))⁻¹

private theorem cylRadius_pos (P : ConvexPolytope 3) (h0 : (0 : Euc 3) ∈ interior P.carrier)
    (w : ℝ × ℝ) :
    0 < cylRadius P h0 w := by
  unfold cylRadius
  refine inv_pos.mpr (gauge_polytopeGaugeSet_pos P h0 ?_)
  intro hzero
  have h1 := norm_cylUnitVec w
  rw [hzero, norm_zero] at h1
  exact zero_ne_one h1

/-- Cylindrical boundary map `ℝ × ℝ → BoundaryPoint P` sending `w` to `r(w) • cylUnitVec w ∈ ∂P`. -/
private def cylBoundaryMap (P : ConvexPolytope 3) (h0 : (0 : Euc 3) ∈ interior P.carrier)
    (w : ℝ × ℝ) : BoundaryPoint P :=
  ⟨radialBoundaryInv P 0 (cylUnitVec w), radialBoundaryInv_mem_frontier P h0 (by
    intro hzero
    have h1 := norm_cylUnitVec w
    rw [hzero, norm_zero] at h1
    exact zero_ne_one h1)⟩

private theorem cylBoundaryMap_val_eq (P : ConvexPolytope 3)
    (h0 : (0 : Euc 3) ∈ interior P.carrier) (w : ℝ × ℝ) :
    (cylBoundaryMap P h0 w).1 = cylRadius P h0 w • cylUnitVec w := by
  simp [cylBoundaryMap, radialBoundaryInv, cylRadius]

private theorem norm_cylBoundaryMap_eq_cylRadius (P : ConvexPolytope 3)
    (h0 : (0 : Euc 3) ∈ interior P.carrier) (w : ℝ × ℝ) :
    ‖(cylBoundaryMap P h0 w).1‖ = cylRadius P h0 w := by
  rw [cylBoundaryMap_val_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (cylRadius_pos P h0 w),
    norm_cylUnitVec, mul_one]

private theorem continuous_cylBoundaryMap (P : ConvexPolytope 3)
    (h0 : (0 : Euc 3) ∈ interior P.carrier) :
    Continuous (cylBoundaryMap P h0) := by
  let H := radialBoundaryHomeomorph P h0 zero_lt_one
  let f_sph : ℝ × ℝ → Metric.sphere (0 : Euc 3) 1 := fun w ↦
    ⟨cylUnitVec w, by rw [Metric.mem_sphere, dist_zero_right, norm_cylUnitVec]⟩
  have hf_cont : Continuous f_sph := continuous_cylUnitVec.subtype_mk _
  have hfn : cylBoundaryMap P h0 =
      fun w ↦ (BoundaryPoint.homeomorphFrontier P).symm (H.symm (f_sph w)) :=
    funext fun _ ↦ rfl
  rw [hfn]
  exact (BoundaryPoint.homeomorphFrontier P).symm.continuous.comp (H.symm.continuous.comp hf_cont)

/-- Elementary origin-inscribed Lipschitz bound for `radialBoundaryInv P 0` on unit vectors:
`‖radialBoundaryInv P 0 u₁ - radialBoundaryInv P 0 u₂‖ ≤ (1 + h_min⁻¹) * ‖u₁ - u₂‖`. -/
private theorem norm_radialBoundaryInv_origin_sub_le (P : ConvexPolytope 3)
    (h0 : (0 : Euc 3) ∈ interior P.carrier)
    (h_norm_le : ∀ x : BoundaryPoint P, minOriginFacetSupport P h0 ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 1)
    {u₁ u₂ : Euc 3} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) :
    ‖radialBoundaryInv P 0 u₁ - radialBoundaryInv P 0 u₂‖ ≤
      (1 + (minOriginFacetSupport P h0)⁻¹) * ‖u₁ - u₂‖ := by
  have hh_pos := minOriginFacetSupport_pos P h0
  -- One-sided difference bound `r₂ - r₁ ≤ ‖u₁ - u₂‖ / h_min`:
  have hone : ∀ {v₁ v₂ : Euc 3} (hv₁ : ‖v₁‖ = 1) (hv₂ : ‖v₂‖ = 1),
      (gauge (polytopeGaugeSet P 0) v₂)⁻¹ - (gauge (polytopeGaugeSet P 0) v₁)⁻¹ ≤
        (minOriginFacetSupport P h0)⁻¹ * ‖v₁ - v₂‖ := by
    intro v₁ v₂ hv₁ hv₂
    have hv₁_ne : v₁ ≠ 0 := by intro h; rw [h, norm_zero] at hv₁; exact zero_ne_one hv₁
    have hv₂_ne : v₂ ≠ 0 := by intro h; rw [h, norm_zero] at hv₂; exact zero_ne_one hv₂
    set r₁ := (gauge (polytopeGaugeSet P 0) v₁)⁻¹
    set r₂ := (gauge (polytopeGaugeSet P 0) v₂)⁻¹
    have hr₁_pos : 0 < r₁ := inv_pos.mpr (gauge_polytopeGaugeSet_pos P h0 hv₁_ne)
    have hr₂_pos : 0 < r₂ := inv_pos.mpr (gauge_polytopeGaugeSet_pos P h0 hv₂_ne)
    let x₁ : BoundaryPoint P :=
      ⟨radialBoundaryInv P 0 v₁, radialBoundaryInv_mem_frontier P h0 hv₁_ne⟩
    let x₂ : BoundaryPoint P :=
      ⟨radialBoundaryInv P 0 v₂, radialBoundaryInv_mem_frontier P h0 hv₂_ne⟩
    have hx₁_val : x₁.1 = r₁ • v₁ := by simp [x₁, radialBoundaryInv, r₁]
    have hx₂_val : x₂.1 = r₂ • v₂ := by simp [x₂, radialBoundaryInv, r₂]
    have hr₁_le : r₁ ≤ 1 := by
      have h := (h_norm_le x₁).2
      rwa [hx₁_val, norm_smul, Real.norm_eq_abs, abs_of_pos hr₁_pos, hv₁, mul_one] at h
    have hr₂_le : r₂ ≤ 1 := by
      have h := (h_norm_le x₂).2
      rwa [hx₂_val, norm_smul, Real.norm_eq_abs, abs_of_pos hr₂_pos, hv₂, mul_one] at h
    by_cases hlt : r₂ ≤ r₁
    · have hnn : 0 ≤ (minOriginFacetSupport P h0)⁻¹ * ‖v₁ - v₂‖ := by positivity
      linarith
    · push Not at hlt
      obtain ⟨F₁, _, hx₁F⟩ := Set.mem_iUnion₂.mp (P.frontier_eq_biUnion_facets ▸ x₁.2)
      have h_eq₁ := inner_originFacetNormal_eq_on_facet P h0 F₁ hx₁F
      have hx₂P : x₂.1 ∈ P.carrier := P.isClosed.frontier_subset x₂.2
      have h_le₂ := inner_originFacetNormal_le_on_carrier P h0 F₁ hx₂P
      rw [hx₁_val, inner_smul_right] at h_eq₁
      rw [hx₂_val, inner_smul_right] at h_le₂
      have hF_ge := minOriginFacetSupport_le_facet P h0 F₁
      have h_in_ge : minOriginFacetSupport P h0 ≤ ⟪originFacetNormal P h0 F₁, v₁⟫ := by
        have hpos_in : 0 < ⟪originFacetNormal P h0 F₁, v₁⟫ := by
          by_contra hnp; push Not at hnp; nlinarith [originFacetSupport_pos P h0 F₁]
        nlinarith
      have hcs : |⟪originFacetNormal P h0 F₁, v₁ - v₂⟫| ≤ ‖v₁ - v₂‖ := by
        calc |⟪originFacetNormal P h0 F₁, v₁ - v₂⟫|
            ≤ ‖originFacetNormal P h0 F₁‖ * ‖v₁ - v₂‖ := abs_real_inner_le_norm _ _
          _ = ‖v₁ - v₂‖ := by rw [norm_originFacetNormal P h0 F₁, one_mul]
      have hdiff_in : ⟪originFacetNormal P h0 F₁, v₁⟫ - ⟪originFacetNormal P h0 F₁, v₂⟫ ≤
          ‖v₁ - v₂‖ := by
        rw [← inner_sub_right]
        exact (le_abs_self _).trans hcs
      have hprod : (r₂ - r₁) * minOriginFacetSupport P h0 ≤ ‖v₁ - v₂‖ := by
        calc (r₂ - r₁) * minOriginFacetSupport P h0
            ≤ (r₂ - r₁) * ⟪originFacetNormal P h0 F₁, v₁⟫ :=
              mul_le_mul_of_nonneg_left h_in_ge (by linarith)
          _ = (r₂ * ⟪originFacetNormal P h0 F₁, v₂⟫ - r₁ * ⟪originFacetNormal P h0 F₁, v₁⟫) +
                r₂ * (⟪originFacetNormal P h0 F₁, v₁⟫ - ⟪originFacetNormal P h0 F₁, v₂⟫) := by
              ring
          _ ≤ 0 + r₂ * ‖v₁ - v₂‖ := by
              have h1 : r₂ * ⟪originFacetNormal P h0 F₁, v₂⟫ -
                  r₁ * ⟪originFacetNormal P h0 F₁, v₁⟫ ≤ 0 := by linarith
              have h2 : r₂ * (⟪originFacetNormal P h0 F₁, v₁⟫ -
                  ⟪originFacetNormal P h0 F₁, v₂⟫) ≤ r₂ * ‖v₁ - v₂‖ :=
                mul_le_mul_of_nonneg_left hdiff_in hr₂_pos.le
              linarith
          _ ≤ 1 * ‖v₁ - v₂‖ := by
              rw [zero_add]
              exact mul_le_mul_of_nonneg_right hr₂_le (norm_nonneg _)
          _ = ‖v₁ - v₂‖ := one_mul _
      rw [inv_mul_eq_div, le_div_iff₀ hh_pos]
      exact hprod
  have hu₁_ne : u₁ ≠ 0 := by intro h; rw [h, norm_zero] at hu₁; exact zero_ne_one hu₁
  have hu₂_ne : u₂ ≠ 0 := by intro h; rw [h, norm_zero] at hu₂; exact zero_ne_one hu₂
  set r₁ := (gauge (polytopeGaugeSet P 0) u₁)⁻¹
  set r₂ := (gauge (polytopeGaugeSet P 0) u₂)⁻¹
  have hr₂_pos : 0 < r₂ := inv_pos.mpr (gauge_polytopeGaugeSet_pos P h0 hu₂_ne)
  let x₂ : BoundaryPoint P :=
    ⟨radialBoundaryInv P 0 u₂, radialBoundaryInv_mem_frontier P h0 hu₂_ne⟩
  have hr₂_le : r₂ ≤ 1 := by
    have h := (h_norm_le x₂).2
    have hx₂_val : x₂.1 = r₂ • u₂ := by simp [x₂, radialBoundaryInv, r₂]
    rwa [hx₂_val, norm_smul, Real.norm_eq_abs, abs_of_pos hr₂_pos, hu₂, mul_one] at h
  have habs_r : |r₁ - r₂| ≤ (minOriginFacetSupport P h0)⁻¹ * ‖u₁ - u₂‖ := by
    rw [abs_sub_le_iff]
    refine ⟨?_, hone hu₁ hu₂⟩
    simpa only [norm_sub_rev u₂ u₁] using hone hu₂ hu₁
  have hsub_eq : radialBoundaryInv P 0 u₁ - radialBoundaryInv P 0 u₂ =
      (r₁ - r₂) • u₁ + r₂ • (u₁ - u₂) := by
    simp only [radialBoundaryInv, zero_add, sub_zero, r₁, r₂]
    module
  calc ‖radialBoundaryInv P 0 u₁ - radialBoundaryInv P 0 u₂‖
      = ‖(r₁ - r₂) • u₁ + r₂ • (u₁ - u₂)‖ := by rw [hsub_eq]
    _ ≤ ‖(r₁ - r₂) • u₁‖ + ‖r₂ • (u₁ - u₂)‖ := norm_add_le _ _
    _ = |r₁ - r₂| + r₂ * ‖u₁ - u₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu₁, mul_one,
          abs_of_pos hr₂_pos]
    _ ≤ (minOriginFacetSupport P h0)⁻¹ * ‖u₁ - u₂‖ + 1 * ‖u₁ - u₂‖ :=
        add_le_add habs_r (mul_le_mul_of_nonneg_right hr₂_le (norm_nonneg _))
    _ = (1 + (minOriginFacetSupport P h0)⁻¹) * ‖u₁ - u₂‖ := by ring

/-- Chosen isometric identification `Euc 2 ≃ₗᵢ[ℝ] (facetAffineSpan P F).direction` for a facet `F`
of a $3$-polytope `P`. -/
private def facetDirIso3 (P : ConvexPolytope 3) (F : P.Facet) :
    Euc 2 ≃ₗᵢ[ℝ] (facetAffineSpan P F).direction :=
  ((stdOrthonormalBasis ℝ (facetAffineSpan P F).direction).reindex
    (finCongr (by
      rw [facetAffineSpan, direction_affineSpan]
      have := F.finrank_add_one
      omega))).repr.symm

/-- Measure-preserving continuous linear equivalence `(ℝ × ℝ) ≃L[ℝ] (facetAffineSpan P F).direction`
on each facet `F` of a $3$-polytope `P`. -/
private def planeToFacetEquiv (P : ConvexPolytope 3) (F : P.Facet) :
    (ℝ × ℝ) ≃L[ℝ] (facetAffineSpan P F).direction :=
  (LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p ↦ WithLp.toLp 2 ![p.1, p.2]
      invFun := fun y ↦ (y.ofLp 0, y.ofLp 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun y ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }).trans
    (facetDirIso3 P F).toContinuousLinearEquiv

private theorem measurePreserving_planeToFacetEquiv_symm (P : ConvexPolytope 3) (F : P.Facet) :
    MeasurePreserving (planeToFacetEquiv P F).symm volume volume := by
  have hfn : ((planeToFacetEquiv P F).symm : (facetAffineSpan P F).direction → ℝ × ℝ) =
      (@MeasurableEquiv.finTwoArrow ℝ _) ∘ (@WithLp.ofLp 2 (Fin 2 → ℝ)) ∘
        (facetDirIso3 P F).symm := by
    ext v <;> rfl
  rw [hfn]
  exact (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    ((PiLp.volume_preserving_ofLp (Fin 2)).comp (facetDirIso3 P F).symm.measurePreserving)

private def facetBasisVec1 (P : ConvexPolytope 3) (F : P.Facet) : Euc 3 :=
  (facetDirIso3 P F (WithLp.toLp 2 ![1, 0])).1

private def facetBasisVec2 (P : ConvexPolytope 3) (F : P.Facet) : Euc 3 :=
  (facetDirIso3 P F (WithLp.toLp 2 ![0, 1])).1

private theorem planeToFacetEquiv_symm_eq_inner (P : ConvexPolytope 3) (F : P.Facet)
    (v : (facetAffineSpan P F).direction) :
    (planeToFacetEquiv P F).symm v =
      (⟪facetBasisVec1 P F, v.1⟫, ⟪facetBasisVec2 P F, v.1⟫) := by
  have h1 : ((facetDirIso3 P F).symm v).ofLp 0 =
      ⟪WithLp.toLp 2 ![1, 0], (facetDirIso3 P F).symm v⟫ := by
    rw [PiLp.inner_apply]
    simp [Fin.sum_univ_two]
  have h2 : ((facetDirIso3 P F).symm v).ofLp 1 =
      ⟪WithLp.toLp 2 ![0, 1], (facetDirIso3 P F).symm v⟫ := by
    rw [PiLp.inner_apply]
    simp [Fin.sum_univ_two]
  have hi1 : ⟪WithLp.toLp 2 ![1, 0], (facetDirIso3 P F).symm v⟫ =
      ⟪facetBasisVec1 P F, v.1⟫ := by
    have := (facetDirIso3 P F).inner_map_map (WithLp.toLp 2 ![1, 0]) ((facetDirIso3 P F).symm v)
    rw [(facetDirIso3 P F).apply_symm_apply] at this
    exact this.symm
  have hi2 : ⟪WithLp.toLp 2 ![0, 1], (facetDirIso3 P F).symm v⟫ =
      ⟪facetBasisVec2 P F, v.1⟫ := by
    have := (facetDirIso3 P F).inner_map_map (WithLp.toLp 2 ![0, 1]) ((facetDirIso3 P F).symm v)
    rw [(facetDirIso3 P F).apply_symm_apply] at this
    exact this.symm
  ext
  · change ((facetDirIso3 P F).symm v).ofLp 0 = _
    rw [h1, hi1]
  · change ((facetDirIso3 P F).symm v).ofLp 1 = _
    rw [h2, hi2]

private theorem planeToFacetEquiv_coe_eq (P : ConvexPolytope 3) (F : P.Facet) (p : ℝ × ℝ) :
    (planeToFacetEquiv P F p).1 =
      p.1 • facetBasisVec1 P F + p.2 • facetBasisVec2 P F := by
  have hdecomp : WithLp.toLp 2 ![p.1, p.2] =
      p.1 • WithLp.toLp 2 ![1, 0] + p.2 • WithLp.toLp 2 ![0, 1] := by
    ext i; fin_cases i <;> simp
  change (facetDirIso3 P F (WithLp.toLp 2 ![p.1, p.2])).1 = _
  rw [hdecomp, map_add, map_smul, map_smul]
  rfl

private theorem facetFrame_orthonormal (P : ConvexPolytope 3)
    (h0 : (0 : Euc 3) ∈ interior P.carrier) (F : P.Facet) :
    ‖facetBasisVec1 P F‖ = 1 ∧ ‖facetBasisVec2 P F‖ = 1 ∧
    ⟪facetBasisVec1 P F, facetBasisVec2 P F⟫ = 0 ∧
    ⟪facetBasisVec1 P F, originFacetNormal P h0 F⟫ = 0 ∧
    ⟪facetBasisVec2 P F, originFacetNormal P h0 F⟫ = 0 := by
  have hn1 : ‖facetBasisVec1 P F‖ = 1 := by
    change ‖facetDirIso3 P F (WithLp.toLp 2 ![1, 0])‖ = 1
    rw [(facetDirIso3 P F).norm_map]
    have hsq : ‖(WithLp.toLp 2 ![1, 0] : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 0] : Euc 2)]
  have hn2 : ‖facetBasisVec2 P F‖ = 1 := by
    change ‖facetDirIso3 P F (WithLp.toLp 2 ![0, 1])‖ = 1
    rw [(facetDirIso3 P F).norm_map]
    have hsq : ‖(WithLp.toLp 2 ![0, 1] : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 1] : Euc 2)]
  have h12 : ⟪facetBasisVec1 P F, facetBasisVec2 P F⟫ = 0 := by
    change ⟪facetDirIso3 P F (WithLp.toLp 2 ![1, 0]),
      facetDirIso3 P F (WithLp.toLp 2 ![0, 1])⟫ = 0
    rw [(facetDirIso3 P F).inner_map_map, PiLp.inner_apply]
    simp [Fin.sum_univ_two]
  obtain ⟨z₀, hz₀⟩ := F.nonempty
  have h_orth : ∀ v : (facetAffineSpan P F).direction,
      ⟪v.1, originFacetNormal P h0 F⟫ = 0 := by
    have hle : (facetAffineSpan P F).direction ≤
        (Submodule.span ℝ ({originFacetNormal P h0 F} : Set (Euc 3)))ᗮ := by
      rw [facetAffineSpan, direction_affineSpan,
        vectorSpan_eq_span_vsub_set_right ℝ hz₀, Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      dsimp only
      rw [vsub_eq_sub, SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left,
        inner_sub_left, real_inner_comm (originFacetNormal P h0 F) y,
        real_inner_comm (originFacetNormal P h0 F) z₀,
        inner_originFacetNormal_eq_on_facet P h0 F hy,
        inner_originFacetNormal_eq_on_facet P h0 F hz₀, sub_self]
    intro v
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hle v.2)
  exact ⟨hn1, hn2, h12, h_orth _, h_orth _⟩

private theorem euc3_eq_facetFrame_comb (P : ConvexPolytope 3)
    (h0 : (0 : Euc 3) ∈ interior P.carrier) (F : P.Facet) (x : Euc 3) :
    x = ⟪facetBasisVec1 P F, x⟫ • facetBasisVec1 P F +
        ⟪facetBasisVec2 P F, x⟫ • facetBasisVec2 P F +
        ⟪originFacetNormal P h0 F, x⟫ • originFacetNormal P h0 F := by
  obtain ⟨hn1, hn2, h12, h1ν, h2ν⟩ := facetFrame_orthonormal P h0 F
  have hν : ‖originFacetNormal P h0 F‖ = 1 := norm_originFacetNormal P h0 F
  set q₁ := facetBasisVec1 P F
  set q₂ := facetBasisVec2 P F
  set ν := originFacetNormal P h0 F
  obtain ⟨z₀, hz₀⟩ := F.nonempty
  have hν_ne : ν ≠ 0 := by intro h; rw [h, norm_zero] at hν; exact zero_ne_one hν
  have hle : (facetAffineSpan P F).direction ≤ (Submodule.span ℝ ({ν} : Set (Euc 3)))ᗮ := by
    rw [facetAffineSpan, direction_affineSpan,
      vectorSpan_eq_span_vsub_set_right ℝ hz₀, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    rw [vsub_eq_sub, SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left,
      inner_sub_left, real_inner_comm ν y, real_inner_comm ν z₀,
      inner_originFacetNormal_eq_on_facet P h0 F hy,
      inner_originFacetNormal_eq_on_facet P h0 F hz₀, sub_self]
  have hfin1 : Module.finrank ℝ (Submodule.span ℝ ({ν} : Set (Euc 3)))ᗮ = 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({ν} : Set (Euc 3)))
    have hE : Module.finrank ℝ (Euc 3) = 3 := finrank_euclideanSpace_fin
    rw [hE, finrank_span_singleton hν_ne] at hsum
    omega
  have hfin2 : Module.finrank ℝ (facetAffineSpan P F).direction = 2 := by
    rw [facetAffineSpan, direction_affineSpan]
    have := F.finrank_add_one
    omega
  have hdir_eq : (facetAffineSpan P F).direction = (Submodule.span ℝ ({ν} : Set (Euc 3)))ᗮ :=
    Submodule.eq_of_le_of_finrank_eq hle (hfin2.trans hfin1.symm)
  have hmem : x - ⟪ν, x⟫ • ν ∈ (facetAffineSpan P F).direction := by
    rw [hdir_eq, Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hν, real_inner_comm ν x]
    ring
  let v_x : (facetAffineSpan P F).direction := ⟨x - ⟪ν, x⟫ • ν, hmem⟩
  have hv_eq : v_x = planeToFacetEquiv P F ((planeToFacetEquiv P F).symm v_x) :=
    ((planeToFacetEquiv P F).apply_symm_apply v_x).symm
  have hcoe := congrArg Subtype.val hv_eq
  rw [planeToFacetEquiv_coe_eq, planeToFacetEquiv_symm_eq_inner] at hcoe
  dsimp only [v_x] at hcoe
  have hin1 : ⟪q₁, x - ⟪ν, x⟫ • ν⟫ = ⟪q₁, x⟫ := by
    rw [inner_sub_right, inner_smul_right, h1ν, mul_zero, sub_zero]
  have hin2 : ⟪q₂, x - ⟪ν, x⟫ • ν⟫ = ⟪q₂, x⟫ := by
    rw [inner_sub_right, inner_smul_right, h2ν, mul_zero, sub_zero]
  rw [hin1, hin2] at hcoe
  exact eq_add_of_sub_eq hcoe

/-- Smooth facet-plane projection map `φ_F : ℝ × ℝ → ℝ × ℝ` sending cylindrical coordinates `w`
to the `(q₁, q₂)`-coordinates of `(h_F / ⟪ν_F, cylUnitVec w⟫) • cylUnitVec w - b_F`. -/
private def cylFacetPlaneMap (P : ConvexPolytope 3) (h0 : (0 : Euc 3) ∈ interior P.carrier)
    (F : P.Facet) (w : ℝ × ℝ) : ℝ × ℝ :=
  let X : Euc 3 :=
    (originFacetSupport P h0 F / ⟪originFacetNormal P h0 F, cylUnitVec w⟫) • cylUnitVec w -
      (facetBasepoint P F : Euc 3)
  (⟪facetBasisVec1 P F, X⟫, ⟪facetBasisVec2 P F, X⟫)

/-- Open hemisphere-slit domain `W_F = {w ∈ cylDomain | 0 < ⟪ν_F, cylUnitVec w⟫}` where rays meet
the hyperplane `⟪ν_F, x⟫ = h_F` positively. -/
private def cylHalfspaceOpen (P : ConvexPolytope 3) (h0 : (0 : Euc 3) ∈ interior P.carrier)
    (F : P.Facet) : Set (ℝ × ℝ) :=
  {w ∈ cylDomain | 0 < ⟪originFacetNormal P h0 F, cylUnitVec w⟫}

/-- Open cylindrical preimage `U_F ⊆ W_F` of `facetInteriorDomain P F`. -/
private def cylFacetOpen (P : ConvexPolytope 3) (h0 : (0 : Euc 3) ∈ interior P.carrier)
    (F : P.Facet) : Set (ℝ × ℝ) :=
  {w ∈ cylHalfspaceOpen P h0 F |
    planeToFacetEquiv P F (cylFacetPlaneMap P h0 F w) ∈ facetInteriorDomain P F}

private theorem isOpen_cylHalfspaceOpen (P : ConvexPolytope 3)
    (h0 : (0 : Euc 3) ∈ interior P.carrier) (F : P.Facet) :
    IsOpen (cylHalfspaceOpen P h0 F) := by
  let L_ν := (InnerProductSpace.toDual ℝ (Euc 3)) (originFacetNormal P h0 F)
  exact isOpen_cylDomain.inter
    (isOpen_lt (continuous_const : Continuous fun _ : ℝ × ℝ ↦ (0 : ℝ))
      (L_ν.continuous.comp continuous_cylUnitVec))

private theorem isOpen_cylFacetOpen (P : ConvexPolytope 3)
    (h0 : (0 : Euc 3) ∈ interior P.carrier) (F : P.Facet) :
    IsOpen (cylFacetOpen P h0 F) := by
  let L_ν := (InnerProductSpace.toDual ℝ (Euc 3)) (originFacetNormal P h0 F)
  let L_q1 := (InnerProductSpace.toDual ℝ (Euc 3)) (facetBasisVec1 P F)
  let L_q2 := (InnerProductSpace.toDual ℝ (Euc 3)) (facetBasisVec2 P F)
  have hcont_on : ContinuousOn (fun w ↦ planeToFacetEquiv P F (cylFacetPlaneMap P h0 F w))
      (cylHalfspaceOpen P h0 F) := by
    refine (planeToFacetEquiv P F).continuous.comp_continuousOn ?_
    unfold cylFacetPlaneMap
    have hrad_c : ContinuousOn
        (fun w : ℝ × ℝ ↦ originFacetSupport P h0 F / ⟪originFacetNormal P h0 F, cylUnitVec w⟫)
        (cylHalfspaceOpen P h0 F) :=
      continuousOn_const.div (L_ν.continuous.comp continuous_cylUnitVec).continuousOn
        fun w hw ↦ hw.2.ne'
    have hX : ContinuousOn (fun w : ℝ × ℝ ↦
        (originFacetSupport P h0 F / ⟪originFacetNormal P h0 F, cylUnitVec w⟫) • cylUnitVec w -
          (facetBasepoint P F : Euc 3)) (cylHalfspaceOpen P h0 F) :=
      (hrad_c.smul continuous_cylUnitVec.continuousOn).sub continuousOn_const
    exact (L_q1.continuous.comp_continuousOn hX).prodMk
      (L_q2.continuous.comp_continuousOn hX)
  exact hcont_on.isOpen_inter_preimage (isOpen_cylHalfspaceOpen P h0 F)
    (isOpen_facetInteriorDomain P F)

/-- On `cylHalfspaceOpen P h0 F`, `facetEmbed P F (planeToFacetEquiv P F (cylFacetPlaneMap ...))`
equals `(h_F / ⟪ν_F, cylUnitVec w⟫) • cylUnitVec w`. -/
private theorem facetEmbed_cylFacetPlaneMap_eq (P : ConvexPolytope 3)
    (h0 : (0 : Euc 3) ∈ interior P.carrier) (F : P.Facet)
    {w : ℝ × ℝ} (_hw : w ∈ cylHalfspaceOpen P h0 F) :
    facetEmbed P F (planeToFacetEquiv P F (cylFacetPlaneMap P h0 F w)) =
      (originFacetSupport P h0 F / ⟪originFacetNormal P h0 F, cylUnitVec w⟫) • cylUnitVec w := by
  set ν := originFacetNormal P h0 F
  set h_F := originFacetSupport P h0 F
  set Φ := cylUnitVec w
  set X : Euc 3 := (h_F / ⟪ν, Φ⟫) • Φ - (facetBasepoint P F : Euc 3)
  have hb_mem : (facetBasepoint P F : Euc 3) ∈ F.carrier := F.nonempty.some_mem
  have hX_ν : ⟪ν, X⟫ = 0 := by
    by_cases hD : ⟪ν, Φ⟫ = 0
    · exfalso; exact _hw.2.ne' hD
    · dsimp only [X]
      rw [inner_sub_right, inner_smul_right, inner_originFacetNormal_eq_on_facet P h0 F hb_mem]
      field_simp [hD]
      ring
  have hcomb := euc3_eq_facetFrame_comb P h0 F X
  rw [hX_ν, zero_smul, add_zero] at hcomb
  unfold facetEmbed cylFacetPlaneMap
  rw [planeToFacetEquiv_coe_eq]
  dsimp only
  change (⟪facetBasisVec1 P F, X⟫ • facetBasisVec1 P F +
      ⟪facetBasisVec2 P F, X⟫ • facetBasisVec2 P F) + (facetBasepoint P F : Euc 3) = _
  rw [← hcomb]
  exact sub_add_cancel _ _

/-- Whenever `w ∈ cylHalfspaceOpen P h0 F` maps into `F.carrier` (in particular for all
`w ∈ cylFacetOpen P h0 F`), `cylRadius P h0 w = h_F / ⟪ν_F, cylUnitVec w⟫` and
`cylBoundaryMap P h0 w = facetChartMap P (by decide) F (planeToFacetEquiv P F (φ_F w))`. -/
private theorem cylRadius_and_boundaryMap_on_facet (P : ConvexPolytope 3)
    (h0 : (0 : Euc 3) ∈ interior P.carrier) (F : P.Facet)
    {w : ℝ × ℝ} (hw : w ∈ cylHalfspaceOpen P h0 F)
    (hmem_F : planeToFacetEquiv P F (cylFacetPlaneMap P h0 F w) ∈ facetEmbed P F ⁻¹' F.carrier) :
    cylRadius P h0 w = originFacetSupport P h0 F / ⟪originFacetNormal P h0 F, cylUnitVec w⟫ ∧
    cylBoundaryMap P h0 w =
      facetChartMap P (by decide) F (planeToFacetEquiv P F (cylFacetPlaneMap P h0 F w)) := by
  have hh_pos := originFacetSupport_pos P h0 F
  have hr_pos : 0 < originFacetSupport P h0 F / ⟪originFacetNormal P h0 F, cylUnitVec w⟫ :=
    div_pos hh_pos hw.2
  have hamb : facetEmbed P F (planeToFacetEquiv P F (cylFacetPlaneMap P h0 F w)) =
      (originFacetSupport P h0 F / ⟪originFacetNormal P h0 F, cylUnitVec w⟫) • cylUnitVec w :=
    facetEmbed_cylFacetPlaneMap_eq P h0 F hw
  have hF_pt : (originFacetSupport P h0 F / ⟪originFacetNormal P h0 F, cylUnitVec w⟫) •
      cylUnitVec w ∈ frontier P.carrier := by
    rw [P.frontier_eq_biUnion_facets]
    refine Set.mem_iUnion₂.mpr ⟨F, Finset.mem_univ F, ?_⟩
    rwa [← hamb]
  have hgauge1 := (mem_frontier_iff_gauge_eq_one P h0 _).mp hF_pt
  rw [sub_zero, gauge_smul_of_nonneg hr_pos.le, smul_eq_mul] at hgauge1
  have hrad : cylRadius P h0 w =
      originFacetSupport P h0 F / ⟪originFacetNormal P h0 F, cylUnitVec w⟫ := by
    unfold cylRadius
    have hg_eq : gauge (polytopeGaugeSet P 0) (cylUnitVec w) =
        ⟪originFacetNormal P h0 F, cylUnitVec w⟫ / originFacetSupport P h0 F := by
      have hmul1 : originFacetSupport P h0 F * gauge (polytopeGaugeSet P 0) (cylUnitVec w) =
          ⟪originFacetNormal P h0 F, cylUnitVec w⟫ := by
        rw [div_mul_eq_mul_div, div_eq_iff hw.2.ne', one_mul] at hgauge1
        exact hgauge1
      rw [eq_div_iff hh_pos.ne', mul_comm]
      exact hmul1
    rw [hg_eq, inv_div]
  refine ⟨hrad, BoundaryPoint.ext ?_⟩
  rw [cylBoundaryMap_val_eq, hrad, ← hamb, (facetChartMap_mem_facet P (by decide) F hmem_F).1]

private theorem cylFacetPlaneMap_injOn (P : ConvexPolytope 3)
    (h0 : (0 : Euc 3) ∈ interior P.carrier) (F : P.Facet) :
    Set.InjOn (cylFacetPlaneMap P h0 F) (cylHalfspaceOpen P h0 F) := by
  intro w₁ hw₁ w₂ hw₂ heq
  have hh_pos := originFacetSupport_pos P h0 F
  have hamb : (originFacetSupport P h0 F / ⟪originFacetNormal P h0 F, cylUnitVec w₁⟫) •
        cylUnitVec w₁ =
      (originFacetSupport P h0 F / ⟪originFacetNormal P h0 F, cylUnitVec w₂⟫) •
        cylUnitVec w₂ := by
    rw [← facetEmbed_cylFacetPlaneMap_eq P h0 F hw₁, ← facetEmbed_cylFacetPlaneMap_eq P h0 F hw₂,
      heq]
  have hr₁_pos : 0 < originFacetSupport P h0 F / ⟪originFacetNormal P h0 F, cylUnitVec w₁⟫ :=
    div_pos hh_pos hw₁.2
  have hr₂_pos : 0 < originFacetSupport P h0 F / ⟪originFacetNormal P h0 F, cylUnitVec w₂⟫ :=
    div_pos hh_pos hw₂.2
  have hnorm := congrArg (‖·‖) hamb
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hr₁_pos, abs_of_pos hr₂_pos,
    norm_cylUnitVec, mul_one] at hnorm
  rw [hnorm] at hamb
  exact cylUnitVec_injOn hw₁.1 hw₂.1 (smul_right_injective _ hr₂_pos.ne' hamb)

/-- Partial derivatives of `cylUnitVec` on `cylDomain`:
`∂_z Φ` and `∂_φ Φ`. -/
private def cylPartialZ (w : ℝ × ℝ) : Euc 3 :=
  WithLp.toLp 2
    ![(-w.1 / Real.sqrt (1 - w.1 ^ 2)) * Real.cos w.2,
      (-w.1 / Real.sqrt (1 - w.1 ^ 2)) * Real.sin w.2,
      1]

private def cylPartialPhi (w : ℝ × ℝ) : Euc 3 :=
  WithLp.toLp 2
    ![-Real.sqrt (1 - w.1 ^ 2) * Real.sin w.2,
      Real.sqrt (1 - w.1 ^ 2) * Real.cos w.2,
      0]

private theorem hasFDerivAt_cylUnitVec {w : ℝ × ℝ} (hw : w ∈ cylDomain) :
    HasFDerivAt cylUnitVec
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (cylPartialZ w) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (cylPartialPhi w)) w := by
  have h_open : Set.Ioo (-1 : ℝ) 1 ×ˢ Set.univ ∈ 𝓝 w :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hw.1, trivial⟩
  let Φ_raw : ℝ × ℝ → Euc 3 := fun p ↦
    WithLp.toLp 2
      ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2,
        Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2,
        p.1]
  have heq : cylUnitVec =ᶠ[𝓝 w] Φ_raw := by
    filter_upwards [h_open] with p hp
    exact cylUnitVec_apply_of_mem_Icc (Set.Ioo_subset_Icc_self hp.1)
  refine HasFDerivAt.congr_of_eventuallyEq ?_ heq
  have h1_pos : 0 < 1 - w.1 ^ 2 := by nlinarith [hw.1.1, hw.1.2]
  have hs_ne : Real.sqrt (1 - w.1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1_pos).ne'
  -- Differentiate coordinatewise via `(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm`:
  let E3 := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm
  have hd_sqrt1 : HasDerivAt (fun z : ℝ ↦ Real.sqrt (1 - z ^ 2))
      (-w.1 / Real.sqrt (1 - w.1 ^ 2)) w.1 := by
    have hpoly : HasDerivAt (fun z : ℝ ↦ 1 - z ^ 2) (-(2 * w.1)) w.1 := by
      have hp := (hasDerivAt_pow 2 w.1).const_sub (1 : ℝ)
      exact hp.congr_deriv (by ring)
    have hsq := (Real.hasDerivAt_sqrt h1_pos.ne').comp w.1 hpoly
    exact hsq.congr_deriv (by field_simp [hs_ne])
  have hsqrt : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.sqrt (1 - p.1 ^ 2))
      ((-w.1 / Real.sqrt (1 - w.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ) w :=
    hd_sqrt1.comp_hasFDerivAt w (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hcos : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.cos p.2)
      ((-Real.sin w.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) w :=
    (Real.hasDerivAt_cos w.2).comp_hasFDerivAt w (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hsin : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.sin p.2)
      ((Real.cos w.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) w :=
    (Real.hasDerivAt_sin w.2).comp_hasFDerivAt w (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hc0 := hsqrt.mul hcos
  have hc1 := hsqrt.mul hsin
  have hc2 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := w)
  have hpi : HasFDerivAt (fun p : ℝ × ℝ ↦
      ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2,
        Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2,
        p.1])
      (ContinuousLinearMap.pi fun i : Fin 3 ↦
        match i with
        | 0 => Real.sqrt (1 - w.1 ^ 2) • ((-Real.sin w.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
            Real.cos w.2 • ((-w.1 / Real.sqrt (1 - w.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ)
        | 1 => Real.sqrt (1 - w.1 ^ 2) • ((Real.cos w.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
            Real.sin w.2 • ((-w.1 / Real.sqrt (1 - w.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ)
        | 2 => ContinuousLinearMap.fst ℝ ℝ ℝ) w := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  have hcomp := E3.toContinuousLinearMap.hasFDerivAt.comp w hpi
  refine hcomp.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨u, v⟩
  ext i
  fin_cases i
  · change (Real.sqrt (1 - w.1 ^ 2) * (-Real.sin w.2 * v) +
        Real.cos w.2 * ((-w.1 / Real.sqrt (1 - w.1 ^ 2)) * u)) =
      u * ((-w.1 / Real.sqrt (1 - w.1 ^ 2)) * Real.cos w.2) +
        v * (-Real.sqrt (1 - w.1 ^ 2) * Real.sin w.2)
    ring
  · change (Real.sqrt (1 - w.1 ^ 2) * (Real.cos w.2 * v) +
        Real.sin w.2 * ((-w.1 / Real.sqrt (1 - w.1 ^ 2)) * u)) =
      u * ((-w.1 / Real.sqrt (1 - w.1 ^ 2)) * Real.sin w.2) +
        v * (Real.sqrt (1 - w.1 ^ 2) * Real.cos w.2)
    ring
  · change u = u * 1 + v * 0
    ring

/-- Exact Fréchet derivative and $2 \times 2$ Jacobian `|(fderiv ℝ φ_F w).det| = r^3 / h_F`
on `cylHalfspaceOpen P h0 F`. -/
private theorem fderiv_and_abs_det_cylFacetPlaneMap (P : ConvexPolytope 3)
    (h0 : (0 : Euc 3) ∈ interior P.carrier) (F : P.Facet)
    {w : ℝ × ℝ} (hw : w ∈ cylHalfspaceOpen P h0 F) :
    DifferentiableAt ℝ (cylFacetPlaneMap P h0 F) w ∧
    (let ν := originFacetNormal P h0 F
     let h_F := originFacetSupport P h0 F
     let Φ := cylUnitVec w
     let D := ⟪ν, Φ⟫
     let r := h_F / D
     let V_z := r • cylPartialZ w - (r * ⟪ν, cylPartialZ w⟫ / D) • Φ
     let V_φ := r • cylPartialPhi w - (r * ⟪ν, cylPartialPhi w⟫ / D) • Φ
     fderiv ℝ (cylFacetPlaneMap P h0 F) w (1, 0) =
       (⟪facetBasisVec1 P F, V_z⟫, ⟪facetBasisVec2 P F, V_z⟫) ∧
     fderiv ℝ (cylFacetPlaneMap P h0 F) w (0, 1) =
       (⟪facetBasisVec1 P F, V_φ⟫, ⟪facetBasisVec2 P F, V_φ⟫) ∧
     |(fderiv ℝ (cylFacetPlaneMap P h0 F) w).det| = r ^ 3 / h_F) := by
  set ν := originFacetNormal P h0 F
  set h_F := originFacetSupport P h0 F
  set Φ := cylUnitVec w
  set D := ⟪ν, Φ⟫
  have hD_pos : 0 < D := hw.2
  have hh_pos : 0 < h_F := originFacetSupport_pos P h0 F
  set r := h_F / D
  have hr_pos : 0 < r := div_pos hh_pos hD_pos
  set V_z : Euc 3 := r • cylPartialZ w - (r * ⟪ν, cylPartialZ w⟫ / D) • Φ
  set V_φ : Euc 3 := r • cylPartialPhi w - (r * ⟪ν, cylPartialPhi w⟫ / D) • Φ
  have hΦ_fd := hasFDerivAt_cylUnitVec hw.1
  -- Linear functionals `⟪ν, ·⟫, ⟪q₁, ·⟫, ⟪q₂, ·⟫ : Euc 3 →L[ℝ] ℝ`:
  let L_ν : Euc 3 →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ (Euc 3)) ν
  let L_q1 : Euc 3 →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ (Euc 3)) (facetBasisVec1 P F)
  let L_q2 : Euc 3 →L[ℝ] ℝ := (InnerProductSpace.toDual ℝ (Euc 3)) (facetBasisVec2 P F)
  let dΦ : (ℝ × ℝ) →L[ℝ] Euc 3 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (cylPartialZ w) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (cylPartialPhi w)
  have hD_fd : HasFDerivAt (fun p ↦ ⟪ν, cylUnitVec p⟫) (L_ν.comp dΦ) w :=
    L_ν.hasFDerivAt.comp w hΦ_fd
  have hr_fd : HasFDerivAt (fun p ↦ h_F / ⟪ν, cylUnitVec p⟫)
      ((-(h_F / D ^ 2)) • (L_ν.comp dΦ)) w := by
    have h1 := (hasDerivAt_inv hD_pos.ne').comp_hasFDerivAt w hD_fd
    have h2 : HasFDerivAt (fun p ↦ h_F * (⟪ν, cylUnitVec p⟫)⁻¹)
        (h_F • (-(D ^ 2)⁻¹ • (L_ν.comp dΦ))) w := h1.const_mul h_F
    have h2' : HasFDerivAt (fun p ↦ h_F / ⟪ν, cylUnitVec p⟫)
        (h_F • (-(D ^ 2)⁻¹ • (L_ν.comp dΦ))) w := by
      simpa only [div_eq_mul_inv] using h2
    refine h2'.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro u
    change h_F * (-(D ^ 2)⁻¹ * (L_ν (dΦ u))) = -(h_F / D ^ 2) * (L_ν (dΦ u))
    ring
  have hX_fd : HasFDerivAt
      (fun p ↦ (h_F / ⟪ν, cylUnitVec p⟫) • cylUnitVec p - (facetBasepoint P F : Euc 3))
      (r • dΦ + ((-(h_F / D ^ 2)) • (L_ν.comp dΦ)).smulRight Φ) w :=
    (hr_fd.smul hΦ_fd).sub_const _
  let L_pair : Euc 3 →L[ℝ] ℝ × ℝ := L_q1.prod L_q2
  have hφ_fd : HasFDerivAt (cylFacetPlaneMap P h0 F)
      (L_pair.comp (r • dΦ + ((-(h_F / D ^ 2)) • (L_ν.comp dΦ)).smulRight Φ)) w :=
    L_pair.hasFDerivAt.comp w hX_fd
  have hdiff := hφ_fd.differentiableAt
  have hfderiv_eq := hφ_fd.fderiv
  have heval10 :
      (L_pair.comp (r • dΦ + ((-(h_F / D ^ 2)) • (L_ν.comp dΦ)).smulRight Φ)) (1, 0) =
        (⟪facetBasisVec1 P F, V_z⟫, ⟪facetBasisVec2 P F, V_z⟫) := by
    have hsub : r • cylPartialZ w + (-(h_F / D ^ 2) * ⟪ν, cylPartialZ w⟫) • Φ = V_z := by
      dsimp only [V_z, r]
      have hcoef : -(h_F / D ^ 2) * ⟪ν, cylPartialZ w⟫ = -(h_F / D * ⟪ν, cylPartialZ w⟫ / D) := by
        field_simp [hD_pos.ne']
      rw [hcoef, neg_smul, ← sub_eq_add_neg]
    have h_arg : (r • dΦ + ((-(h_F / D ^ 2)) • (L_ν.comp dΦ)).smulRight Φ) (1, 0) = V_z := by
      change r • ((1 : ℝ) • cylPartialZ w + (0 : ℝ) • cylPartialPhi w) +
          (-(h_F / D ^ 2) * ⟪ν, (1 : ℝ) • cylPartialZ w + (0 : ℝ) • cylPartialPhi w⟫) • Φ = V_z
      simpa only [one_smul, zero_smul, add_zero] using hsub
    exact congrArg L_pair h_arg
  have heval01 :
      (L_pair.comp (r • dΦ + ((-(h_F / D ^ 2)) • (L_ν.comp dΦ)).smulRight Φ)) (0, 1) =
        (⟪facetBasisVec1 P F, V_φ⟫, ⟪facetBasisVec2 P F, V_φ⟫) := by
    have hsub : r • cylPartialPhi w + (-(h_F / D ^ 2) * ⟪ν, cylPartialPhi w⟫) • Φ = V_φ := by
      dsimp only [V_φ, r]
      have hcoef : -(h_F / D ^ 2) * ⟪ν, cylPartialPhi w⟫ =
          -(h_F / D * ⟪ν, cylPartialPhi w⟫ / D) := by
        field_simp [hD_pos.ne']
      rw [hcoef, neg_smul, ← sub_eq_add_neg]
    have h_arg : (r • dΦ + ((-(h_F / D ^ 2)) • (L_ν.comp dΦ)).smulRight Φ) (0, 1) = V_φ := by
      change r • ((0 : ℝ) • cylPartialZ w + (1 : ℝ) • cylPartialPhi w) +
          (-(h_F / D ^ 2) * ⟪ν, (0 : ℝ) • cylPartialZ w + (1 : ℝ) • cylPartialPhi w⟫) • Φ = V_φ
      simpa only [one_smul, zero_smul, zero_add] using hsub
    exact congrArg L_pair h_arg
  refine ⟨hdiff, ?_⟩
  dsimp only
  rw [hfderiv_eq]
  refine ⟨heval10, heval01, ?_⟩
  -- Compute `|(fderiv ℝ φ_F w).det| = r^3 / h_F` via $3 \times 3$ orthogonal frame factorization:
  rw [det_plane_clm, heval10, heval01]
  dsimp only
  set q₁ := facetBasisVec1 P F
  set q₂ := facetBasisVec2 P F
  obtain ⟨hn1, hn2, h12, h1ν, h2ν⟩ := facetFrame_orthonormal P h0 F
  have hν_norm : ‖ν‖ = 1 := norm_originFacetNormal P h0 F
  have hVz_ν : ⟪ν, V_z⟫ = 0 := by
    dsimp only [V_z]
    rw [inner_sub_right, inner_smul_right, inner_smul_right]
    change r * ⟪ν, cylPartialZ w⟫ - r * ⟪ν, cylPartialZ w⟫ / D * D = 0
    field_simp [hD_pos.ne']
    ring
  have hVφ_ν : ⟪ν, V_φ⟫ = 0 := by
    dsimp only [V_φ]
    rw [inner_sub_right, inner_smul_right, inner_smul_right]
    change r * ⟪ν, cylPartialPhi w⟫ - r * ⟪ν, cylPartialPhi w⟫ / D * D = 0
    field_simp [hD_pos.ne']
    ring
  let qVec : Fin 3 → Euc 3 := ![q₁, q₂, ν]
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ (qVec j).ofLp i
  have hQtQ : Q.transpose * Q = 1 := by
    have hin_eq : ∀ u v : Euc 3, ∑ i : Fin 3, u.ofLp i * v.ofLp i = ⟪u, v⟫ := fun u v ↦ by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hq11 : ⟪q₁, q₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn1, one_pow]
    have hq22 : ⟪q₂, q₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn2, one_pow]
    have hνν : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν_norm, one_pow]
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, Q, Matrix.of_apply, hin_eq]
    fin_cases i <;> fin_cases j
    · exact hq11
    · change ⟪facetBasisVec1 P F, facetBasisVec2 P F⟫ = 0
      exact h12
    · change ⟪facetBasisVec1 P F, originFacetNormal P h0 F⟫ = 0
      exact h1ν
    · change ⟪facetBasisVec2 P F, facetBasisVec1 P F⟫ = 0
      rw [real_inner_comm]
      exact h12
    · exact hq22
    · change ⟪facetBasisVec2 P F, originFacetNormal P h0 F⟫ = 0
      exact h2ν
    · change ⟪originFacetNormal P h0 F, facetBasisVec1 P F⟫ = 0
      rw [real_inner_comm]
      exact h1ν
    · change ⟪originFacetNormal P h0 F, facetBasisVec2 P F⟫ = 0
      rw [real_inner_comm]
      exact h2ν
    · exact hνν
  have habs_detQ : |Q.det| = 1 := by
    have hsq : Q.det ^ 2 = 1 := by
      calc Q.det ^ 2 = Q.transpose.det * Q.det := by rw [Matrix.det_transpose, sq]
        _ = (Q.transpose * Q).det := (Matrix.det_mul _ _).symm
        _ = 1 := by rw [hQtQ, Matrix.det_one]
    exact sq_eq_one_iff.mp hsq |>.imp id (fun h ↦ by rw [h, abs_neg, abs_one]) |>.elim
      (fun h ↦ by rw [h, abs_one]) id
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if j = 0 then V_z.ofLp i else if j = 1 then V_φ.ofLp i else Φ.ofLp i
  let C : Matrix (Fin 3) (Fin 3) ℝ :=
    !![⟪q₁, V_z⟫, ⟪q₁, V_φ⟫, ⟪q₁, Φ⟫;
       ⟪q₂, V_z⟫, ⟪q₂, V_φ⟫, ⟪q₂, Φ⟫;
       0, 0, D]
  have hM_eq_QC : M = Q * C := by
    have hcVz := euc3_eq_facetFrame_comb P h0 F V_z
    have hcVφ := euc3_eq_facetFrame_comb P h0 F V_φ
    have hcΦ := euc3_eq_facetFrame_comb P h0 F Φ
    rw [hVz_ν, zero_smul, add_zero] at hcVz
    rw [hVφ_ν, zero_smul, add_zero] at hcVφ
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases j
    · have hi := congrArg (fun v : Euc 3 ↦ v.ofLp i) hcVz
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
      simp [M, Q, qVec, C]
      linarith
    · have hi := congrArg (fun v : Euc 3 ↦ v.ofLp i) hcVφ
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
      simp [M, Q, qVec, C]
      linarith
    · have hi := congrArg (fun v : Euc 3 ↦ v.ofLp i) hcΦ
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
      simp [M, Q, qVec, C, D]
      linarith
  have hdetC : C.det = (⟪q₁, V_z⟫ * ⟪q₂, V_φ⟫ - ⟪q₁, V_φ⟫ * ⟪q₂, V_z⟫) * D := by
    rw [Matrix.det_fin_three]
    simp only [C, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hdetM : M.det = -(r ^ 2) := by
    have hz_Icc : w.1 ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self hw.1.1
    have hs_pos : 0 < Real.sqrt (1 - w.1 ^ 2) :=
      Real.sqrt_pos.mpr (by nlinarith [hw.1.1.1, hw.1.1.2])
    have hs_sq : Real.sqrt (1 - w.1 ^ 2) ^ 2 = 1 - w.1 ^ 2 :=
      Real.sq_sqrt (by nlinarith [hw.1.1.1, hw.1.1.2])
    rw [Matrix.det_fin_three]
    simp only [M, Matrix.of_apply, ↓reduceIte,
      show ¬ ((1 : Fin 3) = 0) by decide, show ¬ ((2 : Fin 3) = 0) by decide,
      show ¬ ((2 : Fin 3) = 1) by decide,
      V_z, V_φ, Φ, cylUnitVec_apply_of_mem_Icc hz_Icc, cylPartialZ, cylPartialPhi,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp [hs_pos.ne', hD_pos.ne']
    simp only [hs_sq]
    linear_combination -(D ^ 2) * Real.cos_sq_add_sin_sq w.2
  have habs_prod : |⟪q₁, V_z⟫ * ⟪q₂, V_φ⟫ - ⟪q₁, V_φ⟫ * ⟪q₂, V_z⟫| * D = r ^ 2 := by
    have h1 : |M.det| = r ^ 2 := by rw [hdetM, abs_neg, abs_of_nonneg (sq_nonneg r)]
    rw [hM_eq_QC, Matrix.det_mul, abs_mul, habs_detQ, one_mul, hdetC, abs_mul,
      abs_of_pos hD_pos] at h1
    exact h1
  calc |⟪q₁, V_z⟫ * ⟪q₂, V_φ⟫ - ⟪q₁, V_φ⟫ * ⟪q₂, V_z⟫|
      = (|⟪q₁, V_z⟫ * ⟪q₂, V_φ⟫ - ⟪q₁, V_φ⟫ * ⟪q₂, V_z⟫| * D) / D :=
        (mul_div_cancel_right₀ _ hD_pos.ne').symm
    _ = r ^ 2 / (h_F / r) := by
        rw [habs_prod]
        have hDr : D = h_F / r := by dsimp only [r]; field_simp [hD_pos.ne', hh_pos.ne']
        rw [hDr]
    _ = r ^ 3 / h_F := by field_simp [hr_pos.ne', hh_pos.ne']

/-- The intersection of any facet chart `(facetAffineSpan P F).direction` with `{x | x 1 = 0}` has
$2$-dimensional Lebesgue `volume` zero whenever `(0 : Euc 3) ∈ interior P.carrier`. -/
private theorem volume_facet_coord1_zero_eq_zero (P : ConvexPolytope 3)
    (h0 : (0 : Euc 3) ∈ interior P.carrier) (F : P.Facet) :
    (volume : Measure (facetAffineSpan P F).direction)
      {v : (facetAffineSpan P F).direction | (facetEmbed P F v).ofLp 1 = 0} = 0 := by
  set A := facetAffineSpan P F
  let L_lin : A.direction →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ v.1.ofLp 1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let L_aff : A.direction →ᵃ[ℝ] ℝ :=
    L_lin.toAffineMap + AffineMap.const ℝ A.direction ((facetBasepoint P F : Euc 3).ofLp 1)
  let S_aff : AffineSubspace ℝ A.direction :=
    AffineSubspace.comap L_aff (AffineSubspace.mk' 0 ⊥)
  have hS_set : (S_aff : Set A.direction) =
      {v : A.direction | (facetEmbed P F v).ofLp 1 = 0} := by
    ext v
    change L_aff v ∈ AffineSubspace.mk' (0 : ℝ) (⊥ : Submodule ℝ ℝ) ↔
      (facetEmbed P F v).ofLp 1 = 0
    rw [AffineSubspace.mem_mk', vsub_eq_sub, sub_zero, Submodule.mem_bot]
    rfl
  have hne_top : S_aff ≠ ⊤ := by
    intro htop
    have hall : ∀ v : A.direction, (facetEmbed P F v).ofLp 1 = 0 := fun v ↦ by
      have hm : v ∈ (S_aff : Set A.direction) := by rw [htop]; trivial
      rwa [hS_set] at hm
    have hb0 : (facetBasepoint P F : Euc 3).ofLp 1 = 0 := by
      have := hall 0
      simpa [facetEmbed] using this
    have hv0 : ∀ v : A.direction, v.1.ofLp 1 = 0 := fun v ↦ by
      have := hall v
      dsimp only [facetEmbed] at this
      rw [PiLp.add_apply, hb0, add_zero] at this
      exact this
    let e₁ : Euc 3 := WithLp.toLp 2 ![0, 1, 0]
    have hq1 : ⟪facetBasisVec1 P F, e₁⟫ = 0 := by
      rw [PiLp.inner_apply]
      have := hv0 (facetDirIso3 P F (WithLp.toLp 2 ![1, 0]))
      change (facetBasisVec1 P F).ofLp 1 = 0 at this
      simp [Fin.sum_univ_three, e₁, this]
    have hq2 : ⟪facetBasisVec2 P F, e₁⟫ = 0 := by
      rw [PiLp.inner_apply]
      have := hv0 (facetDirIso3 P F (WithLp.toLp 2 ![0, 1]))
      change (facetBasisVec2 P F).ofLp 1 = 0 at this
      simp [Fin.sum_univ_three, e₁, this]
    have he1_comb := euc3_eq_facetFrame_comb P h0 F e₁
    rw [hq1, hq2, zero_smul, zero_smul, zero_add, zero_add] at he1_comb
    have hb_mem : (facetBasepoint P F : Euc 3) ∈ F.carrier := F.nonempty.some_mem
    have hin_b : ⟪e₁, (facetBasepoint P F : Euc 3)⟫ = 0 := by
      rw [PiLp.inner_apply]
      simp [Fin.sum_univ_three, e₁, hb0]
    rw [he1_comb, real_inner_smul_left, inner_originFacetNormal_eq_on_facet P h0 F hb_mem] at hin_b
    have hc0 : ⟪originFacetNormal P h0 F, e₁⟫ = 0 :=
      (mul_eq_zero.mp hin_b).resolve_right (originFacetSupport_pos P h0 F).ne'
    rw [hc0, zero_smul] at he1_comb
    have h10 : (1 : ℝ) = 0 := by
      have := congrArg (fun u : Euc 3 ↦ u.ofLp 1) he1_comb
      simp [e₁] at this
    exact one_ne_zero h10
  rw [← hS_set]
  exact MeasureTheory.Measure.addHaar_affineSubspace volume S_aff hne_top

/-- Up to a `volume`-null slit, `(planeToFacetEquiv P F ∘ cylFacetPlaneMap P h0 F) '' cylFacetOpen`
equals `facetInteriorDomain P F`, and `⋃ F ∈ P.facets, cylFacetOpen P h0 F =ᵐ[volume] cylDomain`
with pairwise disjoint open pieces. -/
private theorem cylFacetOpen_coverage_and_disjoint (P : ConvexPolytope 3)
    (h0 : (0 : Euc 3) ∈ interior P.carrier) :
    (∀ F : P.Facet,
      ((fun w ↦ planeToFacetEquiv P F (cylFacetPlaneMap P h0 F w)) '' cylFacetOpen P h0 F :
        Set (facetAffineSpan P F).direction) =ᵐ[volume] facetInteriorDomain P F) ∧
    PairwiseDisjoint (P.facets : Set P.Facet) (cylFacetOpen P h0) ∧
    (⋃ F ∈ P.facets, cylFacetOpen P h0 F : Set (ℝ × ℝ)) =ᵐ[volume] cylDomain := by
  refine ⟨fun F ↦ ?_, ?_, ?_⟩
  · -- Image of `cylFacetOpen` covers `facetInteriorDomain` outside `{v | (facetEmbed v) 1 = 0}`:
    set A := facetAffineSpan P F
    let ψ : ℝ × ℝ → A.direction := fun w ↦ planeToFacetEquiv P F (cylFacetPlaneMap P h0 F w)
    have hsub1 : ψ '' cylFacetOpen P h0 F ⊆ facetInteriorDomain P F := by
      rintro _ ⟨w, hw, rfl⟩
      exact hw.2
    have hsdiff_sub : facetInteriorDomain P F \ ψ '' cylFacetOpen P h0 F ⊆
        {v : A.direction | (facetEmbed P F v).ofLp 1 = 0} := by
      intro v ⟨hv_dom, hv_not⟩
      by_contra hv1_ne
      set x : Euc 3 := facetEmbed P F v
      have hx_F : x ∈ F.carrier :=
        (interior_subset hv_dom.1 : v ∈ facetEmbed P F ⁻¹' F.carrier)
      have hh_pos := originFacetSupport_pos P h0 F
      have hx_in := inner_originFacetNormal_eq_on_facet P h0 F hx_F
      have hx_ne : x ≠ 0 := by
        intro hzero
        rw [hzero, inner_zero_right] at hx_in
        exact hh_pos.ne hx_in
      have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
      let u : Euc 3 := (‖x‖)⁻¹ • x
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
          inv_mul_cancel₀ hnorm_pos.ne']
      have hu1_ne : u.ofLp 1 ≠ 0 := by
        dsimp only [u]
        rw [PiLp.smul_apply, smul_eq_mul]
        exact mul_ne_zero (inv_ne_zero hnorm_pos.ne') hv1_ne
      obtain ⟨w, hw_dom, hw_u⟩ := exists_cylDomain_of_unit_of_coord1_ne_zero hu_norm hu1_ne
      have hu_in : ⟪originFacetNormal P h0 F, u⟫ = originFacetSupport P h0 F / ‖x‖ := by
        dsimp only [u]
        rw [inner_smul_right, hx_in, inv_mul_eq_div]
      have hw_half : w ∈ cylHalfspaceOpen P h0 F := by
        refine ⟨hw_dom, ?_⟩
        rw [hw_u, hu_in]
        exact div_pos hh_pos hnorm_pos
      have hamb_eq : facetEmbed P F (ψ w) = x := by
        rw [facetEmbed_cylFacetPlaneMap_eq P h0 F hw_half, hw_u, hu_in]
        have hr_eq : originFacetSupport P h0 F / (originFacetSupport P h0 F / ‖x‖) = ‖x‖ := by
          field_simp [hh_pos.ne', hnorm_pos.ne']
        rw [hr_eq]
        dsimp only [u]
        rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
      have hψ_eq : ψ w = v := by
        apply Subtype.ext
        have h1 : (ψ w).1 + (facetBasepoint P F : Euc 3) = v.1 + (facetBasepoint P F : Euc 3) :=
          hamb_eq
        exact add_right_cancel h1
      have hψ_dom : ψ w ∈ facetInteriorDomain P F := by rwa [hψ_eq]
      exact hv_not ⟨w, ⟨hw_half, hψ_dom⟩, hψ_eq⟩
    exact ae_eq_set.mpr ⟨measure_mono_null
      (fun v ⟨h1, _⟩ ↦ absurd (hsub1 h1) ‹_›) (measure_empty (μ := volume)),
      measure_mono_null hsdiff_sub (volume_facet_coord1_zero_eq_zero P h0 F)⟩
  · -- Pairwise disjointness of `cylFacetOpen P h0`:
    intro F₁ _ F₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro w hw₁ hw₂
    have hbm₁ := (cylRadius_and_boundaryMap_on_facet P h0 F₁ hw₁.1
      (interior_subset hw₁.2.1)).2
    have hbm₂ := (cylRadius_and_boundaryMap_on_facet P h0 F₂ hw₂.1
      (interior_subset hw₂.2.1)).2
    have hval_eq : facetEmbed P F₁ (planeToFacetEquiv P F₁ (cylFacetPlaneMap P h0 F₁ w)) =
        facetEmbed P F₂ (planeToFacetEquiv P F₂ (cylFacetPlaneMap P h0 F₂ w)) := by
      have h1 := (facetChartMap_mem_facet P (by decide) F₁ (interior_subset hw₁.2.1)).1
      have h2 := (facetChartMap_mem_facet P (by decide) F₂ (interior_subset hw₂.2.1)).1
      rw [← h1, ← hbm₁, hbm₂, h2]
    have hF₂_mem : facetEmbed P F₁ (planeToFacetEquiv P F₁ (cylFacetPlaneMap P h0 F₁ w)) ∈
        F₂.carrier := by
      rw [hval_eq]
      exact (interior_subset hw₂.2.1 : _ ∈ facetEmbed P F₂ ⁻¹' F₂.carrier)
    exact hw₁.2.2 (Set.mem_iUnion₂.mpr ⟨F₂, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ F₂⟩,
      hF₂_mem⟩)
  · -- `⋃ F ∈ P.facets, cylFacetOpen P h0 F =ᵐ[volume] cylDomain`:
    have hsub_u : (⋃ F ∈ P.facets, cylFacetOpen P h0 F) ⊆ cylDomain :=
      Set.iUnion₂_subset fun F _ w hw ↦ hw.1.1
    refine ae_eq_set.mpr ⟨measure_mono_null (fun w ⟨h1, h2⟩ ↦ absurd (hsub_u h1) h2)
      (measure_empty (μ := volume)), ?_⟩
    -- Every `w ∈ cylDomain \ ⋃ F, U_F` lands in the ridge/boundary null set of some facet `F`:
    let badSet : P.Facet → Set (ℝ × ℝ) := fun F ↦
      {w ∈ cylHalfspaceOpen P h0 F |
        planeToFacetEquiv P F (cylFacetPlaneMap P h0 F w) ∈
          (facetEmbed P F ⁻¹' F.carrier) \ facetInteriorDomain P F}
    have hcov_bad : cylDomain \ ⋃ F ∈ P.facets, cylFacetOpen P h0 F ⊆
        ⋃ F ∈ P.facets, badSet F := by
      intro w ⟨hw_dom, hw_not⟩
      obtain ⟨F, hF_mem, hxF⟩ :=
        Set.mem_iUnion₂.mp (P.frontier_eq_biUnion_facets ▸ (cylBoundaryMap P h0 w).2)
      have hx_val := cylBoundaryMap_val_eq P h0 w
      have hr_pos := cylRadius_pos P h0 w
      have hh_pos := originFacetSupport_pos P h0 F
      have hin_F := inner_originFacetNormal_eq_on_facet P h0 F hxF
      rw [hx_val, inner_smul_right] at hin_F
      have hD_pos : 0 < ⟪originFacetNormal P h0 F, cylUnitVec w⟫ := by
        by_contra hnp; push Not at hnp; nlinarith
      have hw_half : w ∈ cylHalfspaceOpen P h0 F := ⟨hw_dom, hD_pos⟩
      have hr_eq : cylRadius P h0 w =
          originFacetSupport P h0 F / ⟪originFacetNormal P h0 F, cylUnitVec w⟫ := by
        field_simp [hD_pos.ne']
        linarith
      have hamb_F : facetEmbed P F (planeToFacetEquiv P F (cylFacetPlaneMap P h0 F w)) ∈
          F.carrier := by
        rw [facetEmbed_cylFacetPlaneMap_eq P h0 F hw_half, ← hr_eq, ← hx_val]
        exact hxF
      have hnot_int : planeToFacetEquiv P F (cylFacetPlaneMap P h0 F w) ∉
          facetInteriorDomain P F :=
        fun hint ↦ hw_not (Set.mem_iUnion₂.mpr ⟨F, hF_mem, hw_half, hint⟩)
      exact Set.mem_iUnion₂.mpr ⟨F, hF_mem, hw_half, hamb_F, hnot_int⟩
    refine measure_mono_null hcov_bad ?_
    refine nonpos_iff_eq_zero.mp ((measure_biUnion_finset_le P.facets badSet).trans ?_)
    suffices h0_bad : ∀ F ∈ P.facets, (volume : Measure (ℝ × ℝ)) (badSet F) = 0 by
      exact (Finset.sum_eq_zero h0_bad).le
    intro F _
    -- First show `(facetEmbed P F ⁻¹' F.carrier) \ facetInteriorDomain P F` has `volume = 0`:
    let A := facetAffineSpan P F
    have : Nonempty A := ⟨facetBasepoint P F⟩
    have hconv_CF : Convex ℝ (facetEmbed P F ⁻¹' F.carrier) := by
      let φ_aff : A.direction →ᵃ[ℝ] Euc 3 :=
        A.direction.subtype.toAffineMap +
          AffineMap.const ℝ A.direction (facetBasepoint P F : Euc 3)
      have hfn : facetEmbed P F = φ_aff := funext fun _ ↦ rfl
      rw [hfn]
      exact F.convex.affine_preimage φ_aff
    have hdim_A : Module.finrank ℝ A.direction = 2 := by
      rw [show A.direction = (affineSpan ℝ F.carrier).direction from rfl, direction_affineSpan]
      have := F.finrank_add_one
      omega
    have hbd_null : (volume : Measure A.direction)
        ((facetEmbed P F ⁻¹' F.carrier) \ interior (facetEmbed P F ⁻¹' F.carrier)) = 0 := by
      have hsub_fr : (facetEmbed P F ⁻¹' F.carrier) \ interior (facetEmbed P F ⁻¹' F.carrier) ⊆
          frontier (facetEmbed P F ⁻¹' F.carrier) :=
        fun _ ⟨h1, h2⟩ ↦ ⟨subset_closure h1, h2⟩
      exact measure_mono_null hsub_fr (hconv_CF.addHaar_frontier volume)
    have hridge_null : (volume : Measure A.direction)
        (interior (facetEmbed P F ⁻¹' F.carrier) ∩
          ⋃ G ∈ P.facets.erase F, facetEmbed P F ⁻¹' G.carrier) = 0 := by
      rw [Set.inter_iUnion₂]
      refine nonpos_iff_eq_zero.mp ((measure_biUnion_finset_le (P.facets.erase F) _).trans ?_)
      suffices h0_G : ∀ G ∈ P.facets.erase F,
          (volume : Measure A.direction)
            (interior (facetEmbed P F ⁻¹' F.carrier) ∩ facetEmbed P F ⁻¹' G.carrier) = 0 by
        exact (Finset.sum_eq_zero h0_G).le
      intro G hG
      have hne : F ≠ G := (Finset.mem_erase.mp hG).1.symm
      have hsub_G : interior (facetEmbed P F ⁻¹' F.carrier) ∩ facetEmbed P F ⁻¹' G.carrier ⊆
          facetEmbed P F ⁻¹' (F.carrier ∩ G.carrier) :=
        fun v ⟨hvF, hvG⟩ ↦ ⟨(interior_subset hvF : v ∈ facetEmbed P F ⁻¹' F.carrier), hvG⟩
      have hvadd := AffineSubspace.volume_preimage_coe_vadd A (facetBasepoint P F)
        (F.carrier ∩ G.carrier)
      have hinter_A : (F.carrier ∩ G.carrier) ∩ (A : Set (Euc 3)) = F.carrier ∩ G.carrier :=
        Set.inter_eq_left.mpr (Set.inter_subset_left.trans (subset_affineSpan ℝ F.carrier))
      rw [hinter_A, hdim_A] at hvadd
      exact measure_mono_null hsub_G
        (hvadd.trans (facet_inter_euclideanHausdorffMeasure_eq_zero P (by decide) hne))
    have hdiff_null : (volume : Measure A.direction)
        ((facetEmbed P F ⁻¹' F.carrier) \ facetInteriorDomain P F) = 0 := by
      have hsub_u2 : (facetEmbed P F ⁻¹' F.carrier) \ facetInteriorDomain P F ⊆
          ((facetEmbed P F ⁻¹' F.carrier) \ interior (facetEmbed P F ⁻¹' F.carrier)) ∪
            (interior (facetEmbed P F ⁻¹' F.carrier) ∩
              ⋃ G ∈ P.facets.erase F, facetEmbed P F ⁻¹' G.carrier) := by
        intro v ⟨hvF, hv_not⟩
        by_cases hvI : v ∈ interior (facetEmbed P F ⁻¹' F.carrier)
        · exact Or.inr ⟨hvI, by by_contra hnr; exact hv_not ⟨hvI, hnr⟩⟩
        · exact Or.inl ⟨hvF, hvI⟩
      exact measure_mono_null hsub_u2 (measure_union_null hbd_null hridge_null)
    -- Pull `hdiff_null` to `ℝ × ℝ` via `measurePreserving_planeToFacetEquiv_symm` and Jacobian:
    set E_plane : Set (ℝ × ℝ) :=
      (planeToFacetEquiv P F) ⁻¹' ((facetEmbed P F ⁻¹' F.carrier) \ facetInteriorDomain P F)
    have hE_meas : MeasurableSet E_plane :=
      ((F.isClosed.preimage (continuous_facetEmbed P F)).measurableSet.diff
        (isOpen_facetInteriorDomain P F).measurableSet).preimage
        (planeToFacetEquiv P F).continuous.measurable
    have hE_vol : (volume : Measure (ℝ × ℝ)) E_plane = 0 := by
      have hmp_fwd : MeasurePreserving (planeToFacetEquiv P F) volume volume := by
        simpa using (measurePreserving_planeToFacetEquiv_symm P F).symm
          (planeToFacetEquiv P F).toHomeomorph.symm.toMeasurableEquiv
      exact (hmp_fwd.measure_preimage
        ((F.isClosed.preimage (continuous_facetEmbed P F)).measurableSet.diff
          (isOpen_facetInteriorDomain P F).measurableSet).nullMeasurableSet).trans hdiff_null
    have hm_φ : Measurable (cylFacetPlaneMap P h0 F) := by
      let L_ν := (InnerProductSpace.toDual ℝ (Euc 3)) (originFacetNormal P h0 F)
      let L_q1 := (InnerProductSpace.toDual ℝ (Euc 3)) (facetBasisVec1 P F)
      let L_q2 := (InnerProductSpace.toDual ℝ (Euc 3)) (facetBasisVec2 P F)
      have hm_rad : Measurable
          (fun w : ℝ × ℝ ↦ originFacetSupport P h0 F / ⟪originFacetNormal P h0 F, cylUnitVec w⟫) :=
        measurable_const.div (L_ν.continuous.measurable.comp continuous_cylUnitVec.measurable)
      have hm_X : Measurable (fun w : ℝ × ℝ ↦
          (originFacetSupport P h0 F / ⟪originFacetNormal P h0 F, cylUnitVec w⟫) • cylUnitVec w -
            (facetBasepoint P F : Euc 3)) :=
        (hm_rad.smul continuous_cylUnitVec.measurable).sub measurable_const
      exact (L_q1.continuous.measurable.comp hm_X).prodMk
        (L_q2.continuous.measurable.comp hm_X)
    have hbad_m : MeasurableSet (badSet F) :=
      (isOpen_cylHalfspaceOpen P h0 F).measurableSet.inter (hE_meas.preimage hm_φ)
    -- Apply `TauCeti.lintegral_ofReal_image_eq_lintegral_ofReal_of_eq_abs_det_mul` on `badSet F`:
    have himg_sub : cylFacetPlaneMap P h0 F '' badSet F ⊆ E_plane := by
      rintro _ ⟨w, hw, rfl⟩; exact hw.2
    have himg_zero : (volume : Measure (ℝ × ℝ)) (cylFacetPlaneMap P h0 F '' badSet F) = 0 :=
      measure_mono_null himg_sub hE_vol
    have hjac := TauCeti.lintegral_ofReal_image_eq_lintegral_ofReal_of_eq_abs_det_mul
      (g := fun _ ↦ (1 : ℝ))
      (f := fun w ↦ |(fderiv ℝ (cylFacetPlaneMap P h0 F) w).det| * 1)
      hbad_m ((cylFacetPlaneMap_injOn P h0 F).mono fun _ hw ↦ hw.1)
      (fun w hw ↦ (fderiv_and_abs_det_cylFacetPlaneMap P h0 F hw.1).1)
      (fun _ _ ↦ rfl)
    simp only [ENNReal.ofReal_one, setLIntegral_one, himg_zero, mul_one] at hjac
    -- On `badSet F`, `|(fderiv ℝ φ_F w).det| = r^3 / h_F ≥ h_F^2 > 0` since `D ≤ 1`:
    have hh_pos := originFacetSupport_pos P h0 F
    have hlo : ∀ w ∈ badSet F,
        ENNReal.ofReal (originFacetSupport P h0 F ^ 2) ≤
          ENNReal.ofReal |(fderiv ℝ (cylFacetPlaneMap P h0 F) w).det| := by
      intro w hw
      have hdet := (fderiv_and_abs_det_cylFacetPlaneMap P h0 F hw.1).2.2.2
      rw [hdet]
      refine ENNReal.ofReal_le_ofReal ?_
      have hD_le1 : ⟪originFacetNormal P h0 F, cylUnitVec w⟫ ≤ 1 := by
        calc ⟪originFacetNormal P h0 F, cylUnitVec w⟫
            ≤ ‖originFacetNormal P h0 F‖ * ‖cylUnitVec w‖ := real_inner_le_norm _ _
          _ = 1 := by rw [norm_originFacetNormal P h0 F, norm_cylUnitVec, mul_one]
      have hD_pos : 0 < ⟪originFacetNormal P h0 F, cylUnitVec w⟫ := hw.1.2
      have hr_ge : originFacetSupport P h0 F ≤
          originFacetSupport P h0 F / ⟪originFacetNormal P h0 F, cylUnitVec w⟫ :=
        le_div_self hh_pos.le hD_pos hD_le1
      calc originFacetSupport P h0 F ^ 2
          = originFacetSupport P h0 F ^ 3 / originFacetSupport P h0 F := by
              field_simp [hh_pos.ne']
        _ ≤ (originFacetSupport P h0 F / ⟪originFacetNormal P h0 F, cylUnitVec w⟫) ^ 3 /
              originFacetSupport P h0 F :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ hh_pos.le hr_ge 3) hh_pos.le
    have hle_lint : ENNReal.ofReal (originFacetSupport P h0 F ^ 2) * volume (badSet F) ≤ 0 := by
      calc ENNReal.ofReal (originFacetSupport P h0 F ^ 2) * volume (badSet F)
          = ∫⁻ _w in badSet F, ENNReal.ofReal (originFacetSupport P h0 F ^ 2) ∂volume := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ w in badSet F, ENNReal.ofReal |(fderiv ℝ (cylFacetPlaneMap P h0 F) w).det| ∂volume :=
            setLIntegral_mono' hbad_m hlo
        _ = 0 := hjac.symm
    have hpos_c : ENNReal.ofReal (originFacetSupport P h0 F ^ 2) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hh_pos)).ne'
    exact (mul_eq_zero.mp (nonpos_iff_eq_zero.mp hle_lint)).resolve_left hpos_c

/-- **Master Cylindrical Surface Integration Formula** on `boundaryHausdorffMeasure P`:
for every continuous function `H : BoundaryPoint P → ℝ` on an origin-enclosing $3$-polytope `P`,
`∫ x, H x ∂(boundaryHausdorffMeasure P)` equals the facet-sum over `cylFacetOpen P h0 F` with
Jacobian weight `(cylRadius P h0 w) ^ 3 / originFacetSupport P h0 F`. -/
private theorem integral_boundaryHausdorffMeasure_eq_sum_cylFacetOpen (P : ConvexPolytope 3)
    (h0 : (0 : Euc 3) ∈ interior P.carrier) {H : BoundaryPoint P → ℝ} (hH : Continuous H) :
    ∫ x, H x ∂(boundaryHausdorffMeasure P) =
      ∑ F ∈ P.facets,
        ∫ w in cylFacetOpen P h0 F,
          ((cylRadius P h0 w) ^ 3 / originFacetSupport P h0 F) *
            H (cylBoundaryMap P h0 w) ∂volume := by
  -- Step 1: Decompose `∫ x, H x ∂boundaryHausdorffMeasure P` into facet interior integrals:
  have hsum_app : ∀ (s : Finset P.Facet) (μ_f : P.Facet → Measure (BoundaryPoint P))
      (B : Set (BoundaryPoint P)), (∑ F ∈ s, μ_f F) B = ∑ F ∈ s, μ_f F B := by
    intro s μ_f B
    induction s using Finset.induction_on with
    | empty => simp
    | insert F s hFs ih => simp [Finset.sum_insert hFs, ih]
  -- Prove `boundaryHausdorffMeasure P = ∑ F, (volume.restrict Ω_F).map (facetChartMap ...)`:
  have hmeas_eq : boundaryHausdorffMeasure P =
      ∑ F ∈ P.facets,
        ((volume : Measure (facetAffineSpan P F).direction).restrict (facetInteriorDomain P F)).map
          (facetChartMap P (by decide) F) := by
    ext B hB
    rw [boundaryHausdorffMeasure_apply_eq_sum_facets P (by decide) B, hsum_app]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    let A := facetAffineSpan P F
    have : Nonempty A := ⟨facetBasepoint P F⟩
    have hdim : Module.finrank ℝ A.direction = 2 := by
      rw [show A.direction = (affineSpan ℝ F.carrier).direction from rfl, direction_affineSpan]
      have := F.finrank_add_one
      omega
    have hconv_CF : Convex ℝ (facetEmbed P F ⁻¹' F.carrier) := by
      let φ_aff : A.direction →ᵃ[ℝ] Euc 3 :=
        A.direction.subtype.toAffineMap +
          AffineMap.const ℝ A.direction (facetBasepoint P F : Euc 3)
      have hfn : facetEmbed P F = φ_aff := funext fun _ ↦ rfl
      rw [hfn]
      exact F.convex.affine_preimage φ_aff
    have hridge_null : (volume : Measure A.direction)
        (interior (facetEmbed P F ⁻¹' F.carrier) ∩
          ⋃ G ∈ P.facets.erase F, facetEmbed P F ⁻¹' G.carrier) = 0 := by
      rw [Set.inter_iUnion₂]
      refine nonpos_iff_eq_zero.mp ((measure_biUnion_finset_le (P.facets.erase F) _).trans ?_)
      suffices h0_G : ∀ G ∈ P.facets.erase F,
          (volume : Measure A.direction)
            (interior (facetEmbed P F ⁻¹' F.carrier) ∩ facetEmbed P F ⁻¹' G.carrier) = 0 by
        exact (Finset.sum_eq_zero h0_G).le
      intro G hG
      have hne : F ≠ G := (Finset.mem_erase.mp hG).1.symm
      have hsub_G : interior (facetEmbed P F ⁻¹' F.carrier) ∩ facetEmbed P F ⁻¹' G.carrier ⊆
          facetEmbed P F ⁻¹' (F.carrier ∩ G.carrier) :=
        fun v ⟨hvF, hvG⟩ ↦ ⟨(interior_subset hvF : v ∈ facetEmbed P F ⁻¹' F.carrier), hvG⟩
      have hvadd := AffineSubspace.volume_preimage_coe_vadd A (facetBasepoint P F)
        (F.carrier ∩ G.carrier)
      have hinter_A : (F.carrier ∩ G.carrier) ∩ (A : Set (Euc 3)) = F.carrier ∩ G.carrier :=
        Set.inter_eq_left.mpr (Set.inter_subset_left.trans (subset_affineSpan ℝ F.carrier))
      rw [hinter_A, hdim] at hvadd
      exact measure_mono_null hsub_G
        (hvadd.trans (facet_inter_euclideanHausdorffMeasure_eq_zero P (by decide) hne))
    have hae_sdiff : (facetInteriorDomain P F : Set A.direction) =ᵐ[volume]
        interior (facetEmbed P F ⁻¹' F.carrier) := by
      unfold facetInteriorDomain
      refine ae_iff.mpr (measure_mono_null (fun v hv ↦ ?_) hridge_null)
      by_cases hvI : v ∈ interior (facetEmbed P F ⁻¹' F.carrier)
      · exact ⟨hvI, by by_contra hvR; exact hv ⟨fun h ↦ h.1, fun _ ↦ ⟨hvI, hvR⟩⟩⟩
      · exact absurd hvI fun hnot ↦ hv ⟨fun h ↦ absurd h.1 hnot, fun h ↦ absurd h hnot⟩
    have hrest_eq : (volume : Measure A.direction).restrict (facetInteriorDomain P F) =
        (volume : Measure A.direction).restrict (facetEmbed P F ⁻¹' F.carrier) :=
      (Measure.restrict_congr_set hae_sdiff).trans
        (hconv_CF.restrict_eq_restrict_interior volume).symm
    have hcont_on : ContinuousOn (facetChartMap P (by decide) F) (facetInteriorDomain P F) := by
      refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun v₁ hv₁ v₂ hv₂ ↦ ?_).continuousOn
      rw [NNReal.coe_one, one_mul, dist_eq_norm]
      exact (dist_facetChartMap_eq_norm P (by decide) F
        (interior_subset hv₁.1) (interior_subset hv₂.1)).le
    have hm_chart : AEMeasurable (facetChartMap P (by decide) F)
        ((volume : Measure A.direction).restrict (facetInteriorDomain P F)) :=
      (hcont_on.aestronglyMeasurable (isOpen_facetInteriorDomain P F).measurableSet).aemeasurable
    rw [Measure.map_apply₀ hm_chart hB.nullMeasurableSet, hrest_eq,
      Measure.restrict_apply' (F.isClosed.preimage (continuous_facetEmbed P F)).measurableSet,
      boundaryHausdorffMeasure_facet_subset_eq_euc P (by decide) F Set.inter_subset_right]
    have hvadd := AffineSubspace.volume_preimage_coe_vadd A (facetBasepoint P F)
      (BoundaryPoint.val '' (B ∩ facetSet P F))
    have hinter_A : (BoundaryPoint.val '' (B ∩ facetSet P F)) ∩ (A : Set (Euc 3)) =
        BoundaryPoint.val '' (B ∩ facetSet P F) := by
      refine Set.inter_eq_left.mpr ?_
      rintro _ ⟨x, ⟨_, hxF⟩, rfl⟩
      exact subset_affineSpan ℝ F.carrier hxF
    rw [hinter_A, hdim] at hvadd
    rw [← hvadd]
    congr 1
    ext v
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_inter_iff, facetSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, ⟨hxB, hxF⟩, hval⟩
      have hvF : v ∈ facetEmbed P F ⁻¹' F.carrier := by
        have hfe : facetEmbed P F v = x.val := hval.symm
        change facetEmbed P F v ∈ F.carrier
        rwa [hfe]
      obtain ⟨hc_val, _⟩ := facetChartMap_mem_facet P (by decide) F hvF
      have hc_eq : facetChartMap P (by decide) F v = x :=
        BoundaryPoint.ext (hc_val.trans hval.symm)
      exact ⟨hc_eq ▸ hxB, hvF⟩
    · rintro ⟨hvB, hvF⟩
      obtain ⟨hc_val, hc_F⟩ := facetChartMap_mem_facet P (by decide) F hvF
      exact ⟨facetChartMap P (by decide) F v, ⟨hvB, hc_F⟩, hc_val⟩
  -- Bound `H` on compact `BoundaryPoint P`:
  obtain ⟨B_H, hB_H⟩ := isCompact_univ.exists_bound_of_continuousOn hH.continuousOn
  have hH_bdd : ∀ x, ‖H x‖ ≤ B_H := fun x ↦ hB_H x (Set.mem_univ x)
  have hm_chart : ∀ F : P.Facet, AEMeasurable (facetChartMap P (by decide) F)
      ((volume : Measure (facetAffineSpan P F).direction).restrict (facetInteriorDomain P F)) := by
    intro F
    have hcont_on : ContinuousOn (facetChartMap P (by decide) F) (facetInteriorDomain P F) := by
      refine (LipschitzOnWith.of_dist_le_mul (K := 1) fun v₁ hv₁ v₂ hv₂ ↦ ?_).continuousOn
      rw [NNReal.coe_one, one_mul, dist_eq_norm]
      exact (dist_facetChartMap_eq_norm P (by decide) F
        (interior_subset hv₁.1) (interior_subset hv₂.1)).le
    exact (hcont_on.aestronglyMeasurable
      (isOpen_facetInteriorDomain P F).measurableSet).aemeasurable
  have hsum_int : ∀ s : Finset P.Facet,
      ∫ x, H x ∂(∑ F ∈ s,
        ((volume : Measure (facetAffineSpan P F).direction).restrict
          (facetInteriorDomain P F)).map (facetChartMap P (by decide) F)) =
      ∑ F ∈ s, ∫ v in facetInteriorDomain P F, H (facetChartMap P (by decide) F v) ∂volume := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert F s hFs ih =>
      let μ_F := ((volume : Measure (facetAffineSpan P F).direction).restrict
        (facetInteriorDomain P F)).map (facetChartMap P (by decide) F)
      let μ_s := ∑ G ∈ s, ((volume : Measure (facetAffineSpan P G).direction).restrict
        (facetInteriorDomain P G)).map (facetChartMap P (by decide) G)
      have hfin_F : IsFiniteMeasure μ_F := ⟨by
        rw [Measure.map_apply₀ (hm_chart F) MeasurableSet.univ.nullMeasurableSet,
          Set.preimage_univ, Measure.restrict_apply_univ]
        exact volume_facetInteriorDomain_lt_top P F⟩
      have hfin_s : IsFiniteMeasure μ_s := ⟨by
        dsimp only [μ_s]
        rw [hsum_app]
        refine ENNReal.sum_lt_top.mpr fun G _ ↦ ?_
        rw [Measure.map_apply₀ (hm_chart G) MeasurableSet.univ.nullMeasurableSet,
          Set.preimage_univ, Measure.restrict_apply_univ]
        exact volume_facetInteriorDomain_lt_top P G⟩
      have hint_F : Integrable H μ_F :=
        Integrable.of_bound hH.measurable.aestronglyMeasurable B_H (Eventually.of_forall hH_bdd)
      have hint_s : Integrable H μ_s :=
        Integrable.of_bound hH.measurable.aestronglyMeasurable B_H (Eventually.of_forall hH_bdd)
      rw [Finset.sum_insert hFs, integral_add_measure hint_F hint_s, ih, Finset.sum_insert hFs,
        integral_map (hm_chart F) hH.measurable.aestronglyMeasurable]
  rw [hmeas_eq, hsum_int P.facets]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  -- Step 2: Change variables `v = planeToFacetEquiv P F z`, then `z = cylFacetPlaneMap P h0 F w`:
  obtain ⟨hcov_F, _, _⟩ := cylFacetOpen_coverage_and_disjoint P h0
  have hae_F := hcov_F F
  have hmp_fwd : MeasurePreserving (planeToFacetEquiv P F) volume volume := by
    simpa using (measurePreserving_planeToFacetEquiv_symm P F).symm
      (planeToFacetEquiv P F).toHomeomorph.symm.toMeasurableEquiv
  let U_plane : Set (ℝ × ℝ) := cylFacetPlaneMap P h0 F '' cylFacetOpen P h0 F
  have hm_emb := (planeToFacetEquiv P F).toHomeomorph.measurableEmbedding
  have hstep1 : ∫ v in facetInteriorDomain P F, H (facetChartMap P (by decide) F v) ∂volume =
      ∫ z in (planeToFacetEquiv P F) ⁻¹' facetInteriorDomain P F,
        H (facetChartMap P (by decide) F (planeToFacetEquiv P F z)) ∂volume :=
    (hmp_fwd.setIntegral_preimage_emb hm_emb
      (fun v ↦ H (facetChartMap P (by decide) F v)) (facetInteriorDomain P F)).symm
  have hae_plane : U_plane =ᵐ[volume] (planeToFacetEquiv P F) ⁻¹' facetInteriorDomain P F := by
    have hpre_img : (planeToFacetEquiv P F) ⁻¹'
        ((fun w ↦ planeToFacetEquiv P F (cylFacetPlaneMap P h0 F w)) '' cylFacetOpen P h0 F) =
        U_plane := by
      ext z
      simp only [Set.mem_preimage, Set.mem_image, U_plane]
      exact ⟨fun ⟨w, hw, heq⟩ ↦ ⟨w, hw, (planeToFacetEquiv P F).injective heq⟩,
        fun ⟨w, hw, hz⟩ ↦ ⟨w, hw, by rw [hz]⟩⟩
    obtain ⟨h1, h2⟩ := ae_eq_set.mp hae_F
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · rw [← hpre_img, ← Set.preimage_sdiff]
      exact hmp_fwd.quasiMeasurePreserving.preimage_null h1
    · rw [← hpre_img, ← Set.preimage_sdiff]
      exact hmp_fwd.quasiMeasurePreserving.preimage_null h2
  rw [hstep1, ← Measure.restrict_congr_set hae_plane]
  -- Apply `TauCeti.integral_image_eq_integral_of_eq_abs_det_smul` on `cylFacetOpen P h0 F`:
  exact TauCeti.integral_image_eq_integral_of_eq_abs_det_smul
    (isOpen_cylFacetOpen P h0 F).measurableSet
    ((cylFacetPlaneMap_injOn P h0 F).mono fun _ hw ↦ hw.1)
    (fun w hw ↦ (fderiv_and_abs_det_cylFacetPlaneMap P h0 F hw.1).1)
    fun w hw ↦ by
      obtain ⟨hrad, hbm⟩ := cylRadius_and_boundaryMap_on_facet P h0 F hw.1
        (interior_subset hw.2.1)
      have hdet := (fderiv_and_abs_det_cylFacetPlaneMap P h0 F hw.1).2.2.2
      rw [hdet, ← hrad, ← hbm, smul_eq_mul]

/-- Area sandwich and coordinate-eigenfunction $P_1$ upper bound for an origin-inscribed
$3$-polytope `P`:
1. `4 * Real.pi * h_min^3 ≤ (boundaryArea P).toReal ≤ 4 * Real.pi * h_min⁻¹`;
2. `S.p1SpectralGap * (h_min^2 - 3 * ((1 - h_min^4) / h_min^4)^2) ≤ 2`. -/
private theorem inscribed3_area_and_p1SpectralGap_le (P : ConvexPolytope 3)
    (h0 : (0 : Euc 3) ∈ interior P.carrier)
    (h_norm : ∀ x : BoundaryPoint P, minOriginFacetSupport P h0 ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 1)
    (hF_le1 : ∀ F : P.Facet, originFacetSupport P h0 F ≤ 1) :
    (4 * Real.pi * (minOriginFacetSupport P h0) ^ 3 ≤ (boundaryArea P).toReal ∧
      (boundaryArea P).toReal ≤ 4 * Real.pi * (minOriginFacetSupport P h0)⁻¹) ∧
    (canonicalFacetSubdivision P (by decide)).p1SpectralGap *
      ((minOriginFacetSupport P h0) ^ 2 -
        3 * ((1 - (minOriginFacetSupport P h0) ^ 4) / (minOriginFacetSupport P h0) ^ 4) ^ 2) ≤
      2 := by
  let S := canonicalFacetSubdivision P (by decide)
  set h_min := minOriginFacetSupport P h0
  have hh_pos : 0 < h_min := minOriginFacetSupport_pos P h0
  have hh_le1 : h_min ≤ 1 := by
    obtain ⟨F₀, _⟩ := facets_nonempty P (by decide)
    exact (minOriginFacetSupport_le_facet P h0 F₀).trans (hF_le1 F₀)
  obtain ⟨_, hdisj_U, hae_U⟩ := cylFacetOpen_coverage_and_disjoint P h0
  -- Sum of `(volume (cylFacetOpen P h0 F)).toReal` over `P.facets` equals `4 * Real.pi`:
  have hsum_vol : ∑ F ∈ P.facets, ((volume : Measure (ℝ × ℝ)) (cylFacetOpen P h0 F)).toReal =
      4 * Real.pi := by
    have hu_vol : (volume : Measure (ℝ × ℝ)) (⋃ F ∈ P.facets, cylFacetOpen P h0 F) =
        ENNReal.ofReal (4 * Real.pi) :=
      (measure_congr hae_U).trans volume_cylDomain
    rw [measure_biUnion_finset hdisj_U (fun F _ ↦ (isOpen_cylFacetOpen P h0 F).measurableSet)]
      at hu_vol
    have hfin : ∀ F ∈ P.facets, (volume : Measure (ℝ × ℝ)) (cylFacetOpen P h0 F) ≠ ⊤ := fun F _ ↦ by
      have hsub_dom : cylFacetOpen P h0 F ⊆ cylDomain := fun _ hw ↦ hw.1.1
      refine lt_of_le_of_lt (measure_mono hsub_dom) ?_ |>.ne
      rw [volume_cylDomain]
      exact ENNReal.ofReal_lt_top
    have htr := congrArg ENNReal.toReal hu_vol
    rwa [ENNReal.toReal_sum hfin, ENNReal.toReal_ofReal (by positivity)] at htr
  -- Step 1: Area bounds via `H := fun _ ↦ 1`:
  have hArea_eq : (boundaryArea P).toReal =
      ∑ F ∈ P.facets, ∫ w in cylFacetOpen P h0 F,
        (cylRadius P h0 w) ^ 3 / originFacetSupport P h0 F ∂volume := by
    have h1 := integral_boundaryHausdorffMeasure_eq_sum_cylFacetOpen P h0
      (H := fun _ ↦ (1 : ℝ)) continuous_const
    rw [MeasureTheory.integral_const, smul_eq_mul, mul_one] at h1
    simpa only [Measure.real, boundaryArea, mul_one] using h1
  have hrad_bounds : ∀ w : ℝ × ℝ, h_min ≤ cylRadius P h0 w ∧ cylRadius P h0 w ≤ 1 := fun w ↦ by
    simpa only [norm_cylBoundaryMap_eq_cylRadius] using h_norm (cylBoundaryMap P h0 w)
  have hcont_bval : Continuous (BoundaryPoint.val : BoundaryPoint P → Euc 3) :=
    (BoundaryPoint.lipschitzWith_one_val P).continuous
  have hjac_int : ∀ F : P.Facet,
      IntegrableOn (fun w ↦ (cylRadius P h0 w) ^ 3 / originFacetSupport P h0 F)
        (cylFacetOpen P h0 F) volume := by
    intro F
    have hcont_r : Continuous (cylRadius P h0) := by
      have hfn : cylRadius P h0 = fun w ↦ ‖(cylBoundaryMap P h0 w).1‖ :=
        funext fun w ↦ (norm_cylBoundaryMap_eq_cylRadius P h0 w).symm
      rw [hfn]
      exact continuous_norm.comp (hcont_bval.comp (continuous_cylBoundaryMap P h0))
    have hsub_dom : cylFacetOpen P h0 F ⊆ cylDomain := fun _ hw ↦ hw.1.1
    have hvol_lt : (volume : Measure (ℝ × ℝ)) (cylFacetOpen P h0 F) < ⊤ :=
      lt_of_le_of_lt (measure_mono hsub_dom) (volume_cylDomain ▸ ENNReal.ofReal_lt_top)
    have : IsFiniteMeasure (volume.restrict (cylFacetOpen P h0 F)) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hvol_lt⟩
    exact Integrable.of_bound
      ((hcont_r.pow 3).div_const _).measurable.aestronglyMeasurable
      (h_min⁻¹) (Eventually.of_forall fun w ↦ by
        have hr0 : 0 ≤ cylRadius P h0 w := hh_pos.le.trans (hrad_bounds w).1
        rw [Real.norm_eq_abs, abs_of_nonneg
          (div_nonneg (pow_nonneg hr0 3) (originFacetSupport_pos P h0 F).le)]
        calc (cylRadius P h0 w) ^ 3 / originFacetSupport P h0 F
            ≤ 1 ^ 3 / h_min := div_le_div₀ (by norm_num)
              (pow_le_pow_left₀ hr0 (hrad_bounds w).2 3)
              hh_pos (minOriginFacetSupport_le_facet P h0 F)
          _ = h_min⁻¹ := by ring)
  have hArea_lo : 4 * Real.pi * h_min ^ 3 ≤ (boundaryArea P).toReal := by
    rw [hArea_eq]
    calc 4 * Real.pi * h_min ^ 3
        = ∑ F ∈ P.facets,
            h_min ^ 3 * ((volume : Measure (ℝ × ℝ)) (cylFacetOpen P h0 F)).toReal := by
            rw [← Finset.mul_sum, hsum_vol, mul_comm]
      _ ≤ ∑ F ∈ P.facets, ∫ w in cylFacetOpen P h0 F,
            (cylRadius P h0 w) ^ 3 / originFacetSupport P h0 F ∂volume := by
          refine Finset.sum_le_sum fun F _ ↦ ?_
          have hconst : h_min ^ 3 * ((volume : Measure (ℝ × ℝ)) (cylFacetOpen P h0 F)).toReal =
              ∫ _w in cylFacetOpen P h0 F, h_min ^ 3 ∂volume := by
            rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
          rw [hconst]
          have hsub_dom : cylFacetOpen P h0 F ⊆ cylDomain := fun _ hw ↦ hw.1.1
          have hvol_lt : (volume : Measure (ℝ × ℝ)) (cylFacetOpen P h0 F) < ⊤ :=
            lt_of_le_of_lt (measure_mono hsub_dom)
              (volume_cylDomain ▸ ENNReal.ofReal_lt_top)
          refine setIntegral_mono_on (integrableOn_const hvol_lt.ne) (hjac_int F)
            (isOpen_cylFacetOpen P h0 F).measurableSet fun w _ ↦ ?_
          calc h_min ^ 3 = h_min ^ 3 / 1 := (div_one _).symm
            _ ≤ (cylRadius P h0 w) ^ 3 / originFacetSupport P h0 F :=
                div_le_div₀ (pow_nonneg (hh_pos.le.trans (hrad_bounds w).1) 3)
                  (pow_le_pow_left₀ hh_pos.le (hrad_bounds w).1 3)
                  (originFacetSupport_pos P h0 F) (hF_le1 F)
  have hArea_hi : (boundaryArea P).toReal ≤ 4 * Real.pi * h_min⁻¹ := by
    rw [hArea_eq]
    calc ∑ F ∈ P.facets, ∫ w in cylFacetOpen P h0 F,
            (cylRadius P h0 w) ^ 3 / originFacetSupport P h0 F ∂volume
        ≤ ∑ F ∈ P.facets, h_min⁻¹ * ((volume : Measure (ℝ × ℝ)) (cylFacetOpen P h0 F)).toReal := by
          refine Finset.sum_le_sum fun F _ ↦ ?_
          have hsub_dom : cylFacetOpen P h0 F ⊆ cylDomain := fun _ hw ↦ hw.1.1
          have hvol_lt : (volume : Measure (ℝ × ℝ)) (cylFacetOpen P h0 F) < ⊤ :=
            lt_of_le_of_lt (measure_mono hsub_dom)
              (volume_cylDomain ▸ ENNReal.ofReal_lt_top)
          have hconst : h_min⁻¹ * ((volume : Measure (ℝ × ℝ)) (cylFacetOpen P h0 F)).toReal =
              ∫ _w in cylFacetOpen P h0 F, h_min⁻¹ ∂volume := by
            rw [setIntegral_const, Measure.real, smul_eq_mul, mul_comm]
          rw [hconst]
          refine setIntegral_mono_on (hjac_int F) (integrableOn_const hvol_lt.ne)
            (isOpen_cylFacetOpen P h0 F).measurableSet fun w _ ↦ ?_
          calc (cylRadius P h0 w) ^ 3 / originFacetSupport P h0 F
              ≤ 1 ^ 3 / h_min := div_le_div₀ (by norm_num)
                (pow_le_pow_left₀ (hh_pos.le.trans (hrad_bounds w).1) (hrad_bounds w).2 3)
                hh_pos (minOriginFacetSupport_le_facet P h0 F)
            _ = h_min⁻¹ := by ring
      _ = 4 * Real.pi * h_min⁻¹ := by rw [← Finset.mul_sum, hsum_vol, mul_comm]
  refine ⟨⟨hArea_lo, hArea_hi⟩, ?_⟩
  -- Step 2: Coordinate eigenfunction test `coord_j(v) := v.1.ofLp j` (`j : Fin 3`):
  let coord : Fin 3 → S.Vert → ℝ := fun j v ↦ v.1.ofLp j
  let g : Fin 3 → S.Vert → ℝ := fun j v ↦ coord j v - S.baryMean (coord j)
  -- `S.ext (coord j) x = x.1.ofLp j` on all `x : BoundaryPoint P`:
  have hext_coord : ∀ (j : Fin 3) (x : BoundaryPoint P), S.ext (coord j) x = x.1.ofLp j := by
    intro j x
    obtain ⟨c, y, hy, rfl⟩ := S.exists_closedCell_preimage x
    rw [S.ext_chart hy (coord j), S.chart_val_of_mem_carrier c hy]
    have hsum1 := sum_baryCoord_eq_one (S.simplex c) y
    have hy_eq := (sum_baryCoord_smul_vertex (S.simplex c) y).symm
    have haff : S.ambientMap c y - S.ambientMap c ((S.simplex c).vertex 0) =
        ∑ i : Fin 3, baryCoord (S.simplex c) i y •
          (S.ambientMap c ((S.simplex c).vertex i) -
            S.ambientMap c ((S.simplex c).vertex 0)) := by
      dsimp only [FacetSubdivision.ambientMap, facetEmbed]
      rw [add_sub_add_right_eq_sub]
      have hlin : S.facetLinIso c y - S.facetLinIso c ((S.simplex c).vertex 0) =
          ∑ i : Fin 3, baryCoord (S.simplex c) i y •
            (S.facetLinIso c ((S.simplex c).vertex i) -
              S.facetLinIso c ((S.simplex c).vertex 0)) := by
        rw [← map_sub]
        have hsub_y : y - (S.simplex c).vertex 0 =
            ∑ i : Fin 3, baryCoord (S.simplex c) i y •
              ((S.simplex c).vertex i - (S.simplex c).vertex 0) := by
          conv_lhs => rw [hy_eq]
          simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum1, one_smul]
        rw [hsub_y, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_sub]
      rw [← Submodule.coe_sub, hlin, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Submodule.coe_smul_of_tower, Submodule.coe_sub, add_sub_add_right_eq_sub]
    have hvi : ∀ i : Fin 3, S.ambientMap c ((S.simplex c).vertex i) = (S.cellVertex c i).1 :=
      fun i ↦ S.chart_vertex_eq c i
    simp_rw [hvi] at haff
    have hrhs : ∑ i : Fin 3, baryCoord (S.simplex c) i y •
          ((S.cellVertex c i).1 - (S.cellVertex c 0).1) =
        (∑ i : Fin 3, baryCoord (S.simplex c) i y • (S.cellVertex c i).1) -
          (S.cellVertex c 0).1 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum1, one_smul]
    rw [hrhs] at haff
    have hamb_comb := sub_left_inj.mp haff
    rw [hamb_comb]
    unfold affineExt
    simp only [Function.comp_apply, coord, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  -- Exact sum of P1 Dirichlet energies `∑ j : Fin 3, S.dirichletEnergyP1 (g j) = 2`:
  have hsum_energy : ∑ j : Fin 3, S.dirichletEnergyP1 (g j) = 2 := by
    have hcell_grad : ∀ c : S.Cell,
        ∑ j : Fin 3, ‖affineExtGrad (S.simplex c) (g j ∘ S.cellVertex c)‖ ^ 2 = 2 := by
      intro c
      let u₁ : Euc 3 := (S.facetLinIso c (WithLp.toLp 2 ![1, 0])).1
      let u₂ : Euc 3 := (S.facetLinIso c (WithLp.toLp 2 ![0, 1])).1
      have hu₁ : ‖u₁‖ ^ 2 = 1 := by
        change ‖S.facetLinIso c (WithLp.toLp 2 ![1, 0])‖ ^ 2 = 1
        rw [(S.facetLinIso c).norm_map, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two]
      have hu₂ : ‖u₂‖ ^ 2 = 1 := by
        change ‖S.facetLinIso c (WithLp.toLp 2 ![0, 1])‖ ^ 2 = 1
        rw [(S.facetLinIso c).norm_map, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two]
      have hgrad_j : ∀ j : Fin 3, affineExtGrad (S.simplex c) (g j ∘ S.cellVertex c) =
          WithLp.toLp 2 ![u₁.ofLp j, u₂.ofLp j] := by
        intro j
        apply ext_inner_right ℝ
        intro z
        have hdiff := affineExt_sub_eq_inner (S.simplex c) (g j ∘ S.cellVertex c)
          ((S.simplex c).vertex 0 + z) ((S.simplex c).vertex 0)
        simp only [add_sub_cancel_left] at hdiff
        -- Compare with `affineExt` of `coord j`:
        have haff_sub :
            affineExt (S.simplex c) (g j ∘ S.cellVertex c) ((S.simplex c).vertex 0 + z) -
              affineExt (S.simplex c) (g j ∘ S.cellVertex c) ((S.simplex c).vertex 0) =
            (S.facetLinIso c z).1.ofLp j := by
          have hg_sub : ∀ y : Euc 2, affineExt (S.simplex c) (g j ∘ S.cellVertex c) y =
              affineExt (S.simplex c) (coord j ∘ S.cellVertex c) y - S.baryMean (coord j) := by
            intro y
            unfold affineExt
            simp_rw [Function.comp_apply, g, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
              sum_baryCoord_eq_one, mul_one]
          have hcoord_amb : ∀ y : Euc 2,
              affineExt (S.simplex c) (coord j ∘ S.cellVertex c) y =
                (S.ambientMap c y).ofLp j := by
            intro y
            have hsum1 := sum_baryCoord_eq_one (S.simplex c) y
            have hy_eq := (sum_baryCoord_smul_vertex (S.simplex c) y).symm
            have hlin : S.facetLinIso c y - S.facetLinIso c ((S.simplex c).vertex 0) =
                ∑ i : Fin 3, baryCoord (S.simplex c) i y •
                  (S.facetLinIso c ((S.simplex c).vertex i) -
                    S.facetLinIso c ((S.simplex c).vertex 0)) := by
              rw [← map_sub]
              have hsub_y : y - (S.simplex c).vertex 0 =
                  ∑ i : Fin 3, baryCoord (S.simplex c) i y •
                    ((S.simplex c).vertex i - (S.simplex c).vertex 0) := by
                conv_lhs => rw [hy_eq]
                simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum1, one_smul]
              rw [hsub_y, map_sum]
              exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_sub]
            have hamb_y : S.ambientMap c y =
                ∑ i : Fin 3, baryCoord (S.simplex c) i y • (S.cellVertex c i).1 := by
              have h1 : S.ambientMap c y - S.ambientMap c ((S.simplex c).vertex 0) =
                  (S.facetLinIso c y - S.facetLinIso c ((S.simplex c).vertex 0)).1 := by
                dsimp only [FacetSubdivision.ambientMap, facetEmbed]
                rw [Submodule.coe_sub, add_sub_add_right_eq_sub]
              rw [hlin, Submodule.coe_sum] at h1
              have hvi : ∀ i : Fin 3, S.ambientMap c ((S.simplex c).vertex i) =
                  (S.cellVertex c i).1 := fun i ↦ S.chart_vertex_eq c i
              have h2 : ∑ i : Fin 3,
                    (baryCoord (S.simplex c) i y •
                      (S.facetLinIso c ((S.simplex c).vertex i) -
                        S.facetLinIso c ((S.simplex c).vertex 0))).1 =
                  (∑ i : Fin 3, baryCoord (S.simplex c) i y • (S.cellVertex c i).1) -
                    (S.cellVertex c 0).1 := by
                have hstep : ∀ i : Fin 3,
                    (baryCoord (S.simplex c) i y •
                      (S.facetLinIso c ((S.simplex c).vertex i) -
                        S.facetLinIso c ((S.simplex c).vertex 0))).1 =
                    baryCoord (S.simplex c) i y •
                      ((S.cellVertex c i).1 - (S.cellVertex c 0).1) := fun i ↦ by
                  rw [Submodule.coe_smul_of_tower, Submodule.coe_sub, ← hvi i, ← hvi 0]
                  dsimp only [FacetSubdivision.ambientMap, facetEmbed]
                  rw [add_sub_add_right_eq_sub]
                simp_rw [hstep, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum1,
                  one_smul]
              rw [hvi 0, h2] at h1
              exact sub_left_inj.mp h1
            rw [hamb_y]
            unfold affineExt
            simp only [Function.comp_apply, coord, Fin.sum_univ_three, PiLp.add_apply,
              PiLp.smul_apply, smul_eq_mul]
            ring
          rw [hg_sub, hg_sub, sub_sub_sub_cancel_right, hcoord_amb, hcoord_amb]
          dsimp only [FacetSubdivision.ambientMap, facetEmbed]
          have hz_add : S.facetLinIso c ((S.simplex c).vertex 0 + z) =
              S.facetLinIso c ((S.simplex c).vertex 0) + S.facetLinIso c z := map_add _ _ _
          rw [hz_add, Submodule.coe_add]
          simp only [PiLp.add_apply]
          ring
        rw [haff_sub] at hdiff
        have hz_decomp : z = z.ofLp 0 • WithLp.toLp 2 ![1, 0] +
            z.ofLp 1 • WithLp.toLp 2 ![0, 1] := by
          ext k; fin_cases k <;> simp
        have hlin_z : (S.facetLinIso c z).1.ofLp j =
            ⟪WithLp.toLp 2 ![u₁.ofLp j, u₂.ofLp j], z⟫ := by
          conv_lhs => rw [hz_decomp, map_add, map_smul, map_smul]
          rw [PiLp.inner_apply]
          simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, PiLp.add_apply,
            PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.cons_val_zero,
            Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, u₁, u₂]
        linarith
      simp only [hgrad_j, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      rw [Finset.sum_add_distrib]
      rw [EuclideanSpace.norm_sq_eq] at hu₁ hu₂
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hu₁ hu₂
      simp only [Fin.sum_univ_three]
      linarith
    have he_j : ∀ j : Fin 3, S.dirichletEnergyP1 (g j) =
        ((boundaryArea P).toReal)⁻¹ *
          ∑ c : S.Cell, simplexVolume (S.simplex c) *
            ‖affineExtGrad (S.simplex c) (g j ∘ S.cellVertex c)‖ ^ 2 :=
      fun j ↦ S.dirichletEnergyP1_eq_sum_cells (g j)
    simp_rw [he_j, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hcell_grad, ← Finset.sum_mul, S.sum_simplexVolume_eq_boundaryArea]
    field_simp [S.boundaryArea_toReal_pos.ne']
  -- Bound each mean `|S.baryMean (coord j)| ≤ (1 - h_min^4) / h_min^4`:
  have hmean_le : ∀ j : Fin 3,
      |S.baryMean (coord j)| ≤ (1 - h_min ^ 4) / h_min ^ 4 := by
    intro j
    have hmean_int : S.baryMean (coord j) =
        ((boundaryArea P).toReal)⁻¹ * ∫ x, x.1.ofLp j ∂(boundaryHausdorffMeasure P) := by
      have h1 := S.integral_ext_eq_sum_baryWeight (coord j)
      have h2 : S.baryMean (coord j) = ∑ v : S.Vert, coord j v * S.baryWeight v := rfl
      rw [← h2, show S.ext (coord j) = fun x : BoundaryPoint P ↦ x.1.ofLp j from
        funext (hext_coord j), boundaryMeasure, MeasureTheory.integral_smul_measure,
        ENNReal.toReal_inv, smul_eq_mul] at h1
      exact h1.symm
    -- Symmetry `∫ w in cylDomain, (cylUnitVec w).ofLp j ∂volume = 0`:
    have hcont_uj : Continuous (fun w : ℝ × ℝ ↦ (cylUnitVec w).ofLp j) :=
      (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_cylUnitVec)
    have hbdd_uj : ∀ w : ℝ × ℝ, ‖(cylUnitVec w).ofLp j‖ ≤ 1 := fun w ↦
      (PiLp.norm_apply_le (cylUnitVec w) j).trans_eq (norm_cylUnitVec w)
    have hint_uj : IntegrableOn (fun w : ℝ × ℝ ↦ (cylUnitVec w).ofLp j) cylDomain volume := by
      have : IsFiniteMeasure (volume.restrict cylDomain) := ⟨by
        rw [Measure.restrict_apply_univ, volume_cylDomain]; exact ENNReal.ofReal_lt_top⟩
      exact Integrable.of_bound hcont_uj.measurable.aestronglyMeasurable 1
        (Eventually.of_forall hbdd_uj)
    have hcyl_zero : ∫ w in cylDomain, (cylUnitVec w).ofLp j ∂volume = 0 := by
      have hprod_int : IntegrableOn (fun w : ℝ × ℝ ↦ (cylUnitVec w).ofLp j)
          (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) (volume.prod volume) := by
        rwa [← Measure.volume_eq_prod]
      unfold cylDomain
      rw [Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hprod_int]
      have hinner0 : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
          (j = 0 → ∫ y in Set.Ioo (-Real.pi) Real.pi, (cylUnitVec (x, y)).ofLp j ∂volume = 0) ∧
          (j = 1 → ∫ y in Set.Ioo (-Real.pi) Real.pi, (cylUnitVec (x, y)).ofLp j ∂volume = 0) := by
        intro x hx
        have hx_Icc : x ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
        constructor <;> rintro rfl
        · have heq : (fun y : ℝ ↦ (cylUnitVec (x, y)).ofLp 0) =
              fun y ↦ Real.sqrt (1 - x ^ 2) * Real.cos y := funext fun y ↦ by
            rw [cylUnitVec_apply_of_mem_Icc hx_Icc]; simp
          rw [heq, MeasureTheory.integral_const_mul,
            ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
            integral_cos, Real.sin_pi, Real.sin_neg, Real.sin_pi, neg_zero, sub_self, mul_zero]
        · have heq : (fun y : ℝ ↦ (cylUnitVec (x, y)).ofLp 1) =
              fun y ↦ Real.sqrt (1 - x ^ 2) * Real.sin y := funext fun y ↦ by
            rw [cylUnitVec_apply_of_mem_Icc hx_Icc]; simp
          rw [heq, MeasureTheory.integral_const_mul,
            ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
            integral_sin, Real.cos_neg, sub_self, mul_zero]
      fin_cases j
      · exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ (hinner0 x hx).1 rfl
      · exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ (hinner0 x hx).2 rfl
      · change ∫ x in Set.Ioo (-1 : ℝ) 1,
            (∫ y in Set.Ioo (-Real.pi) Real.pi, (cylUnitVec (x, y)).ofLp 2 ∂volume) ∂volume = 0
        have hcongr2 : Set.EqOn
            (fun x : ℝ ↦ ∫ y in Set.Ioo (-Real.pi) Real.pi, (cylUnitVec (x, y)).ofLp 2 ∂volume)
            (fun x : ℝ ↦ (2 * Real.pi) * x) (Set.Ioo (-1 : ℝ) 1) := fun x hx ↦ by
          dsimp only
          have heq : (fun y : ℝ ↦ (cylUnitVec (x, y)).ofLp 2) = fun _ ↦ x := funext fun y ↦ by
            rw [cylUnitVec_apply_of_mem_Icc (Set.Ioo_subset_Icc_self hx)]; simp
          rw [heq, setIntegral_const, Measure.real, Real.volume_Ioo,
            ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul]
          ring
        rw [setIntegral_congr_fun measurableSet_Ioo hcongr2, MeasureTheory.integral_const_mul,
          ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num), integral_id]
        norm_num
    -- Split `0 = ∫ w in cylDomain, (cylUnitVec w).ofLp j` across `cylFacetOpen`:
    have hsum_uj0 : ∑ F ∈ P.facets,
        ∫ w in cylFacetOpen P h0 F, (cylUnitVec w).ofLp j ∂volume = 0 := by
      have hu_int : IntegrableOn (fun w : ℝ × ℝ ↦ (cylUnitVec w).ofLp j)
          (⋃ F ∈ P.facets, cylFacetOpen P h0 F) volume :=
        hint_uj.mono_set (Set.iUnion₂_subset fun _ _ _ hw ↦ hw.1.1)
      rw [← integral_biUnion_finset P.facets (fun F _ ↦ (isOpen_cylFacetOpen P h0 F).measurableSet)
        hdisj_U (fun F hF ↦ hu_int.mono_set
          (Set.subset_iUnion₂ (s := fun G _ ↦ cylFacetOpen P h0 G) F hF)),
        Measure.restrict_congr_set hae_U]
      exact hcyl_zero
    -- Express `∫ x, x.1.ofLp j ∂boundaryHausdorffMeasure P` over `cylFacetOpen` and subtract `0`:
    have hH_cont : Continuous (fun x : BoundaryPoint P ↦ x.1.ofLp j) :=
      (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp hcont_bval)
    have hint_surf := integral_boundaryHausdorffMeasure_eq_sum_cylFacetOpen P h0 hH_cont
    have hterm_eq : ∀ F : P.Facet, ∀ w : ℝ × ℝ,
        ((cylRadius P h0 w) ^ 3 / originFacetSupport P h0 F) *
          (cylBoundaryMap P h0 w).1.ofLp j =
        ((cylRadius P h0 w) ^ 4 / originFacetSupport P h0 F) * (cylUnitVec w).ofLp j := by
      intro F w
      rw [cylBoundaryMap_val_eq, PiLp.smul_apply, smul_eq_mul]
      ring
    simp_rw [hterm_eq] at hint_surf
    have hdiff_sum : ∫ x, x.1.ofLp j ∂(boundaryHausdorffMeasure P) =
        ∑ F ∈ P.facets, ∫ w in cylFacetOpen P h0 F,
          ((cylRadius P h0 w) ^ 4 / originFacetSupport P h0 F - 1) *
            (cylUnitVec w).ofLp j ∂volume := by
      rw [hint_surf, ← sub_zero (∑ F ∈ P.facets, _), ← hsum_uj0, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      have hcont_r : Continuous (cylRadius P h0) := by
        have hfn : cylRadius P h0 = fun w ↦ ‖(cylBoundaryMap P h0 w).1‖ :=
          funext fun w ↦ (norm_cylBoundaryMap_eq_cylRadius P h0 w).symm
        rw [hfn]
        exact continuous_norm.comp (hcont_bval.comp (continuous_cylBoundaryMap P h0))
      have hsub_dom : cylFacetOpen P h0 F ⊆ cylDomain := fun _ hw ↦ hw.1.1
      have hvol_lt : (volume : Measure (ℝ × ℝ)) (cylFacetOpen P h0 F) < ⊤ :=
        lt_of_le_of_lt (measure_mono hsub_dom)
          (volume_cylDomain ▸ ENNReal.ofReal_lt_top)
      have : IsFiniteMeasure (volume.restrict (cylFacetOpen P h0 F)) := ⟨by
        rw [Measure.restrict_apply_univ]; exact hvol_lt⟩
      have hi1 : IntegrableOn
          (fun w ↦ ((cylRadius P h0 w) ^ 4 / originFacetSupport P h0 F) * (cylUnitVec w).ofLp j)
          (cylFacetOpen P h0 F) volume :=
        Integrable.of_bound
          (((hcont_r.pow 4).div_const _).mul hcont_uj).measurable.aestronglyMeasurable
          (h_min⁻¹) (Eventually.of_forall fun w ↦ by
            rw [norm_mul]
            calc ‖(cylRadius P h0 w) ^ 4 / originFacetSupport P h0 F‖ * ‖(cylUnitVec w).ofLp j‖
                ≤ h_min⁻¹ * 1 := by
                  refine mul_le_mul ?_ (hbdd_uj w) (norm_nonneg _) (inv_nonneg.mpr hh_pos.le)
                  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg
                    (pow_nonneg (hh_pos.le.trans (hrad_bounds w).1) 4)
                    (originFacetSupport_pos P h0 F).le)]
                  calc (cylRadius P h0 w) ^ 4 / originFacetSupport P h0 F
                      ≤ 1 ^ 4 / h_min := div_le_div₀ (by norm_num)
                        (pow_le_pow_left₀ (hh_pos.le.trans (hrad_bounds w).1) (hrad_bounds w).2 4)
                        hh_pos (minOriginFacetSupport_le_facet P h0 F)
                    _ = h_min⁻¹ := by ring
              _ = h_min⁻¹ := mul_one _)
      have hi2 : IntegrableOn (fun w ↦ (cylUnitVec w).ofLp j) (cylFacetOpen P h0 F) volume :=
        hint_uj.mono_set hsub_dom
      rw [← integral_sub hi1 hi2]
      exact setIntegral_congr_fun (isOpen_cylFacetOpen P h0 F).measurableSet fun _ _ ↦ by ring
    -- Bound each integrand by `(1 - h_min^4) / h_min`:
    have hpt_err : ∀ F : P.Facet, ∀ w : ℝ × ℝ,
        ‖((cylRadius P h0 w) ^ 4 / originFacetSupport P h0 F - 1) * (cylUnitVec w).ofLp j‖ ≤
          (1 - h_min ^ 4) / h_min := by
      intro F w
      have hr_lo := (hrad_bounds w).1
      have hr_hi := (hrad_bounds w).2
      have hF_lo := minOriginFacetSupport_le_facet P h0 F
      have hF_hi := hF_le1 F
      have hF_pos := originFacetSupport_pos P h0 F
      have hq_lo : h_min ^ 4 ≤ (cylRadius P h0 w) ^ 4 / originFacetSupport P h0 F := by
        calc h_min ^ 4 = h_min ^ 4 / 1 := (div_one _).symm
          _ ≤ (cylRadius P h0 w) ^ 4 / originFacetSupport P h0 F :=
              div_le_div₀ (pow_nonneg (hh_pos.le.trans hr_lo) 4)
                (pow_le_pow_left₀ hh_pos.le hr_lo 4) hF_pos hF_hi
      have hq_hi : (cylRadius P h0 w) ^ 4 / originFacetSupport P h0 F ≤ h_min⁻¹ := by
        calc (cylRadius P h0 w) ^ 4 / originFacetSupport P h0 F
            ≤ 1 ^ 4 / h_min := div_le_div₀ (by norm_num)
              (pow_le_pow_left₀ (hh_pos.le.trans hr_lo) hr_hi 4) hh_pos hF_lo
          _ = h_min⁻¹ := by ring
      have habs_q : |(cylRadius P h0 w) ^ 4 / originFacetSupport P h0 F - 1| ≤
          (1 - h_min ^ 4) / h_min := by
        rw [abs_le]
        have h_inv_sub : h_min⁻¹ - 1 ≤ (1 - h_min ^ 4) / h_min := by
          have h1 : h_min⁻¹ - 1 = (1 - h_min) / h_min := by field_simp [hh_pos.ne']
          rw [h1]
          refine div_le_div_of_nonneg_right ?_ hh_pos.le
          have hp4 : h_min ^ 4 ≤ h_min := by
            have hp3 : h_min ^ 3 ≤ 1 := by
              simpa using pow_le_pow_left₀ hh_pos.le hh_le1 3
            nlinarith
          linarith
        have h_sub_lo : -((1 - h_min ^ 4) / h_min) ≤ h_min ^ 4 - 1 := by
          have hnn : 0 ≤ 1 - h_min ^ 4 := by
            have : h_min ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ hh_pos.le hh_le1 4
            linarith
          have hdiv_ge : 1 - h_min ^ 4 ≤ (1 - h_min ^ 4) / h_min :=
            le_div_self hnn hh_pos hh_le1
          linarith
        exact ⟨by linarith, by linarith⟩
      rw [norm_mul, Real.norm_eq_abs ((cylRadius P h0 w) ^ 4 / _ - 1)]
      calc |(cylRadius P h0 w) ^ 4 / originFacetSupport P h0 F - 1| * ‖(cylUnitVec w).ofLp j‖
          ≤ ((1 - h_min ^ 4) / h_min) * 1 :=
            mul_le_mul habs_q (hbdd_uj w) (norm_nonneg _) (by
              refine div_nonneg ?_ hh_pos.le
              have : h_min ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ hh_pos.le hh_le1 4
              linarith)
        _ = (1 - h_min ^ 4) / h_min := mul_one _
    have habs_int : |∫ x, x.1.ofLp j ∂(boundaryHausdorffMeasure P)| ≤
        4 * Real.pi * ((1 - h_min ^ 4) / h_min) := by
      rw [hdiff_sum, ← Real.norm_eq_abs]
      calc ‖∑ F ∈ P.facets, ∫ w in cylFacetOpen P h0 F,
              ((cylRadius P h0 w) ^ 4 / originFacetSupport P h0 F - 1) *
                (cylUnitVec w).ofLp j ∂volume‖
          ≤ ∑ F ∈ P.facets, ‖∫ w in cylFacetOpen P h0 F,
              ((cylRadius P h0 w) ^ 4 / originFacetSupport P h0 F - 1) *
                (cylUnitVec w).ofLp j ∂volume‖ := norm_sum_le _ _
        _ ≤ ∑ F ∈ P.facets,
              ((1 - h_min ^ 4) / h_min) *
                ((volume : Measure (ℝ × ℝ)) (cylFacetOpen P h0 F)).toReal := by
            refine Finset.sum_le_sum fun F _ ↦ ?_
            have hsub_dom : cylFacetOpen P h0 F ⊆ cylDomain := fun _ hw ↦ hw.1.1
            simpa only [Measure.real, mul_comm ((1 - h_min ^ 4) / h_min)] using
              norm_setIntegral_le_of_norm_le_const
                (lt_of_le_of_lt (measure_mono hsub_dom)
                  (volume_cylDomain ▸ ENNReal.ofReal_lt_top))
                (fun w _ ↦ hpt_err F w)
        _ = 4 * Real.pi * ((1 - h_min ^ 4) / h_min) := by
            rw [← Finset.mul_sum, hsum_vol, mul_comm]
    rw [hmean_int, abs_mul, abs_inv, abs_of_pos S.boundaryArea_toReal_pos, inv_mul_eq_div]
    calc |∫ x, x.1.ofLp j ∂(boundaryHausdorffMeasure P)| / (boundaryArea P).toReal
        ≤ (4 * Real.pi * ((1 - h_min ^ 4) / h_min)) / (4 * Real.pi * h_min ^ 3) :=
          div_le_div₀ (by
            have : h_min ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ hh_pos.le hh_le1 4
            exact mul_nonneg (by positivity) (div_nonneg (by linarith) hh_pos.le))
            habs_int (by positivity) hArea_lo
      _ = (1 - h_min ^ 4) / h_min ^ 4 := by
          field_simp [Real.pi_ne_zero, hh_pos.ne']
  -- Lower bound `∑ j : Fin 3, S.massForm (g j)` and conclude Rayleigh inequality:
  have hmass_sum : h_min ^ 2 - 3 * ((1 - h_min ^ 4) / h_min ^ 4) ^ 2 ≤
      ∑ j : Fin 3, S.massForm (g j) := by
    have hgj_ext : ∀ (j : Fin 3) (x : BoundaryPoint P),
        S.ext (g j) x = x.1.ofLp j - S.baryMean (coord j) := fun j x ↦ by
      obtain ⟨c, y, hy, rfl⟩ := S.exists_closedCell_preimage x
      rw [S.ext_chart hy (g j), ← hext_coord j (S.chart c y), S.ext_chart hy (coord j)]
      unfold affineExt
      simp_rw [Function.comp_apply, g, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_baryCoord_eq_one, mul_one]
    have hmass_j : ∀ j : Fin 3,
        S.massForm (g j) =
          (∫ x : BoundaryPoint P, (x.1.ofLp j) ^ 2 ∂(boundaryMeasure P)) -
            (S.baryMean (coord j)) ^ 2 := by
      intro j
      unfold FacetSubdivision.massForm
      simp_rw [hgj_ext j]
      have hcont_x : Continuous (fun x : BoundaryPoint P ↦ x.1.ofLp j) :=
        (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp hcont_bval)
      have hint_x2 : Integrable (fun x : BoundaryPoint P ↦ (x.1.ofLp j) ^ 2) (boundaryMeasure P) :=
        (hcont_x.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_x : Integrable (fun x : BoundaryPoint P ↦ x.1.ofLp j) (boundaryMeasure P) :=
        hcont_x.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hexp : (fun x : BoundaryPoint P ↦ (x.1.ofLp j - S.baryMean (coord j)) ^ 2) =
          fun x ↦ (x.1.ofLp j) ^ 2 -
            (2 * S.baryMean (coord j) * x.1.ofLp j - (S.baryMean (coord j)) ^ 2) :=
        funext fun _ ↦ by ring
      have hint_lin : Integrable
          (fun x : BoundaryPoint P ↦
            2 * S.baryMean (coord j) * x.1.ofLp j - (S.baryMean (coord j)) ^ 2)
          (boundaryMeasure P) :=
        (hint_x.const_mul _).sub (integrable_const _)
      have hmean_x : ∫ x : BoundaryPoint P, x.1.ofLp j ∂(boundaryMeasure P) =
          S.baryMean (coord j) := by
        have h1 := S.integral_ext_eq_sum_baryWeight (coord j)
        rwa [show S.ext (coord j) = fun x : BoundaryPoint P ↦ x.1.ofLp j from
          funext (hext_coord j)] at h1
      have : IsProbabilityMeasure (boundaryMeasure P) :=
        isProbabilityMeasure_boundaryMeasure P (by decide)
      rw [hexp, integral_sub hint_x2 hint_lin,
        integral_sub (hint_x.const_mul _) (integrable_const _),
        MeasureTheory.integral_const_mul, hmean_x, MeasureTheory.integral_const, probReal_univ,
        one_smul]
      ring
    simp_rw [hmass_j, Finset.sum_sub_distrib]
    have : IsProbabilityMeasure (boundaryMeasure P) :=
      isProbabilityMeasure_boundaryMeasure P (by decide)
    have hint_j2 : ∀ j : Fin 3,
        Integrable (fun x : BoundaryPoint P ↦ (x.1.ofLp j) ^ 2) (boundaryMeasure P) := fun j ↦ by
      have hc : Continuous (fun x : BoundaryPoint P ↦ x.1.ofLp j) :=
        (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp hcont_bval)
      exact (hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsum_int3 : ∑ j : Fin 3, ∫ x : BoundaryPoint P, (x.1.ofLp j) ^ 2 ∂(boundaryMeasure P) =
        ∫ x : BoundaryPoint P, (∑ j : Fin 3, (x.1.ofLp j) ^ 2) ∂(boundaryMeasure P) := by
      have hint_01 : Integrable
          (fun x : BoundaryPoint P ↦ (x.1.ofLp 0) ^ 2 + (x.1.ofLp 1) ^ 2)
          (boundaryMeasure P) := (hint_j2 0).add (hint_j2 1)
      simp only [Fin.sum_univ_three]
      rw [← integral_add (hint_j2 0) (hint_j2 1), ← integral_add hint_01 (hint_j2 2)]
    rw [hsum_int3]
    have hnorm_sum : (fun x : BoundaryPoint P ↦ ∑ j : Fin 3, (x.1.ofLp j) ^ 2) =
        fun x ↦ ‖x.1‖ ^ 2 := funext fun x ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    rw [hnorm_sum]
    have hint_nsq : Integrable (fun x : BoundaryPoint P ↦ ‖x.1‖ ^ 2) (boundaryMeasure P) :=
      (continuous_norm.comp hcont_bval |>.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hlo_nsq : h_min ^ 2 ≤ ∫ x : BoundaryPoint P, ‖x.1‖ ^ 2 ∂(boundaryMeasure P) := by
      calc h_min ^ 2 = ∫ _x : BoundaryPoint P, h_min ^ 2 ∂(boundaryMeasure P) := by
            rw [MeasureTheory.integral_const, probReal_univ, one_smul]
        _ ≤ ∫ x : BoundaryPoint P, ‖x.1‖ ^ 2 ∂(boundaryMeasure P) :=
            integral_mono (integrable_const _) hint_nsq fun x ↦
              pow_le_pow_left₀ hh_pos.le (h_norm x).1 2
    have hhi_msq : ∑ j : Fin 3, (S.baryMean (coord j)) ^ 2 ≤
        3 * ((1 - h_min ^ 4) / h_min ^ 4) ^ 2 := by
      have hj_sq : ∀ j : Fin 3, (S.baryMean (coord j)) ^ 2 ≤
          ((1 - h_min ^ 4) / h_min ^ 4) ^ 2 := fun j ↦ by
        rw [← sq_abs (S.baryMean (coord j))]
        exact pow_le_pow_left₀ (abs_nonneg _) (hmean_le j) 2
      rw [Fin.sum_univ_three]
      linarith [hj_sq 0, hj_sq 1, hj_sq 2]
    linarith
  -- Rayleigh bound `S.p1SpectralGap * S.massForm (g j) ≤ S.dirichletEnergyP1 (g j)` for each `j`:
  have hray_j : ∀ j : Fin 3, S.p1SpectralGap * S.massForm (g j) ≤ S.dirichletEnergyP1 (g j) := by
    intro j
    by_cases hnz : ∃ v : S.Vert, g j v ≠ 0
    · obtain ⟨v₀, hv₀⟩ := hnz
      have hmean0 : S.baryMean (g j) = 0 := S.baryMean_sub_baryMean (coord j)
      have hm_pos := S.massForm_pos_of_baryMean_eq_zero_of_ne_zero hmean0 hv₀
      have hmem : S.dirichletEnergyP1 (g j) / S.massForm (g j) ∈ S.p1RayleighSet :=
        ⟨g j, hmean0, ⟨v₀, hv₀⟩, rfl⟩
      exact (le_div_iff₀ hm_pos).mp (csInf_le S.p1RayleighSet_bddBelow hmem)
    · push Not at hnz
      have hg0 : g j = fun _ ↦ 0 := funext hnz
      have hext0 : S.ext (g j) = fun _ ↦ 0 := funext fun x ↦ by
        obtain ⟨c, y, hy, rfl⟩ := S.exists_closedCell_preimage x
        rw [S.ext_chart hy (g j), hg0]
        unfold affineExt
        simp
      have hm0 : S.massForm (g j) = 0 := by
        unfold FacetSubdivision.massForm; simp [hext0]
      rw [hm0, mul_zero]
      exact integral_nonneg fun _ ↦ sq_nonneg _
  have hp1_nn : 0 ≤ S.p1SpectralGap :=
    (continuumSpectralGap_pos P (by decide)).le.trans S.p1SpectralGap_ge_continuumSpectralGap
  calc S.p1SpectralGap * (h_min ^ 2 - 3 * ((1 - h_min ^ 4) / h_min ^ 4) ^ 2)
      ≤ S.p1SpectralGap * ∑ j : Fin 3, S.massForm (g j) :=
        mul_le_mul_of_nonneg_left hmass_sum hp1_nn
    _ = ∑ j : Fin 3, S.p1SpectralGap * S.massForm (g j) := Finset.mul_sum _ _ _
    _ ≤ ∑ j : Fin 3, S.dirichletEnergyP1 (g j) := Finset.sum_le_sum fun j _ ↦ hray_j j
    _ = 2 := hsum_energy

/-! #### 5B. Cylindrical Legendre–Wirtinger Spherical Poincaré & Continuum Lower Bound -/

/-- Operator-norm bound `‖fderiv ℝ f x‖ ≤ K` at any point `x` of an open set `U` where `f` is
`K`-Lipschitz. -/
private theorem norm_fderiv_le_of_lipschitzOnWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U) {f : E → ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f U) {x : E} (hx : x ∈ U) :
    ‖fderiv ℝ f x‖ ≤ (K : ℝ) := by
  have hlip_nhds : ∀ᶠ z in 𝓝 x, dist (f z) (f x) ≤ (K : ℝ) * dist z x := by
    filter_upwards [hU.mem_nhds hx] with z hz
    exact hf.dist_le_mul z hz x hx
  by_cases hdiff : DifferentiableAt ℝ f x
  · refine ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg fun w ↦ ?_
    rcases eq_or_ne w 0 with rfl | hw_ne
    · simp
    · by_contra hgt
      push Not at hgt
      set δ₀ := (‖fderiv ℝ f x w‖ - (K : ℝ) * ‖w‖) / (2 * ‖w‖)
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      have hδ₀_pos : 0 < δ₀ := div_pos (by linarith) (by positivity)
      have ho := Asymptotics.isLittleO_iff.mp
        (hasFDerivAt_iff_isLittleO_nhds_zero.mp hdiff.hasFDerivAt) hδ₀_pos
      have ht0 : Tendsto (fun n : ℕ ↦ (((n : ℝ) + 1)⁻¹) • w) atTop (𝓝 0) := by
        have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ ↦ one_div _
        simpa only [zero_smul] using hinv.smul_const w
      have hvt : Tendsto (fun n : ℕ ↦ x + (((n : ℝ) + 1)⁻¹) • w) atTop (𝓝 x) := by
        simpa using tendsto_const_nhds.add ht0
      obtain ⟨n, hn_o, hn_lip⟩ := ((ht0.eventually ho).and (hvt.eventually hlip_nhds)).exists
      set t := ((n : ℝ) + 1)⁻¹
      have ht_pos : 0 < t := by dsimp [t]; positivity
      change ‖f (x + t • w) - f x - (fderiv ℝ f x) (t • w)‖ ≤ δ₀ * ‖t • w‖ at hn_o
      change dist (f (x + t • w)) (f x) ≤ (K : ℝ) * dist (x + t • w) x at hn_lip
      have hnorm_tw : ‖t • w‖ = t * ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
      have hdist_tw : dist (x + t • w) x = t * ‖w‖ := by
        rw [dist_eq_norm, add_sub_cancel_left, hnorm_tw]
      rw [hdist_tw, Real.dist_eq] at hn_lip
      rw [Real.norm_eq_abs, hnorm_tw, map_smul, smul_eq_mul] at hn_o
      have htri : t * ‖fderiv ℝ f x w‖ ≤
          |f (x + t • w) - f x| + |f (x + t • w) - f x - t * fderiv ℝ f x w| := by
        have h1 : t * |fderiv ℝ f x w| = |t * fderiv ℝ f x w| := by
          rw [abs_mul, abs_of_pos ht_pos]
        rw [Real.norm_eq_abs, h1]
        have : t * fderiv ℝ f x w =
            (f (x + t • w) - f x) - (f (x + t • w) - f x - t * fderiv ℝ f x w) := by ring
        conv_lhs => rw [this]
        exact abs_sub _ _
      have hdiv_t : ‖fderiv ℝ f x w‖ ≤ ((K : ℝ) + δ₀) * ‖w‖ :=
        le_of_mul_le_mul_left (by linarith) ht_pos
      have hrhs_eq : ((K : ℝ) + δ₀) * ‖w‖ = (‖fderiv ℝ f x w‖ + (K : ℝ) * ‖w‖) / 2 := by
        dsimp only [δ₀]; field_simp [hw_pos.ne']; ring
      linarith
  · rw [fderiv_zero_of_not_differentiableAt hdiff, ContinuousLinearMap.opNorm_zero]
    exact K.coe_nonneg

/-- Forward difference quotients along any positive sequence `t_n → 0⁺` converge to `f'` whenever
`HasDerivAt f f' z` holds. -/
private theorem tendsto_forward_diff_of_hasDerivAt {f : ℝ → ℝ} {f' z : ℝ}
    (hf : HasDerivAt f f' z) {t : ℕ → ℝ} (ht_pos : ∀ n, 0 < t n)
    (ht0 : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n ↦ (f (z + t n) - f z) / t n) atTop (𝓝 f') := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have ho := Asymptotics.isLittleO_iff.mp
    (hasDerivAt_iff_isLittleO_nhds_zero.mp hf) (half_pos hε)
  filter_upwards [ht0.eventually ho] with n hn
  have htp := ht_pos n
  simp only [Real.norm_eq_abs, smul_eq_mul, abs_of_pos htp] at hn
  rw [Real.dist_eq]
  have hrew : (f (z + t n) - f z) / t n - f' = (f (z + t n) - f z - t n * f') / t n := by
    field_simp [htp.ne']
  rw [hrew, abs_div, abs_of_pos htp, div_lt_iff₀ htp]
  nlinarith

/-- Periodicity, pole oscillation, and strip Lipschitz bounds for `cylUnitVec`. -/
private theorem cylUnitVec_lipschitz_and_pole_bounds :
    (∀ z : ℝ, cylUnitVec (z, -Real.pi) = cylUnitVec (z, Real.pi)) ∧
    (∀ {z : ℝ}, z ∈ Set.Icc (-1 : ℝ) 1 → ∀ φ₁ φ₂ : ℝ,
      ‖cylUnitVec (z, φ₁) - cylUnitVec (z, φ₂)‖ ≤ 2 * Real.sqrt (1 - z ^ 2)) ∧
    (∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
      LipschitzOnWith (4 / Real.sqrt (δ / 2) + 4).toNNReal cylUnitVec
        (Set.Ioo (-1 + δ / 2) (1 - δ / 2) ×ˢ Set.univ)) := by
  refine ⟨fun z ↦ ?_, fun {z} hz φ₁ φ₂ ↦ ?_, fun {δ} hδ0 hδ1 ↦ ?_⟩
  · unfold cylUnitVec
    ext i
    fin_cases i <;> simp [Real.cos_neg, Real.sin_pi]
  · have hs_nn : 0 ≤ Real.sqrt (1 - z ^ 2) := Real.sqrt_nonneg _
    have hsq : ‖cylUnitVec (z, φ₁) - cylUnitVec (z, φ₂)‖ ^ 2 ≤
        (2 * Real.sqrt (1 - z ^ 2)) ^ 2 := by
      rw [cylUnitVec_apply_of_mem_Icc hz, cylUnitVec_apply_of_mem_Icc hz,
        EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Real.norm_eq_abs, sq_abs, sub_self]
      have hc : (Real.cos φ₁ - Real.cos φ₂) ^ 2 + (Real.sin φ₁ - Real.sin φ₂) ^ 2 ≤ 4 := by
        have h1 := Real.cos_sq_add_sin_sq φ₁
        have h2 := Real.cos_sq_add_sin_sq φ₂
        have h3 : -1 ≤ Real.cos (φ₁ - φ₂) := Real.neg_one_le_cos _
        rw [Real.cos_sub] at h3
        linarith
      nlinarith [sq_nonneg (Real.sqrt (1 - z ^ 2))]
    nlinarith [norm_nonneg (cylUnitVec (z, φ₁) - cylUnitVec (z, φ₂))]
  · set K_c : ℝ := 4 / Real.sqrt (δ / 2) + 4
    have hsδ_pos : 0 < Real.sqrt (δ / 2) := Real.sqrt_pos.mpr (by positivity)
    have hKc_pos : 0 < K_c := by dsimp [K_c]; positivity
    refine LipschitzOnWith.of_dist_le_mul fun w₁ hw₁ w₂ hw₂ ↦ ?_
    rw [Real.coe_toNNReal _ hKc_pos.le, dist_eq_norm]
    have hz₁_Icc : w₁.1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hw₁.1.1], by linarith [hw₁.1.2]⟩
    have hz₂_Icc : w₂.1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hw₂.1.1], by linarith [hw₂.1.2]⟩
    have h1mw₁ : δ / 2 ≤ 1 - w₁.1 ^ 2 := by
      have h1 := hw₁.1.1; have h2 := hw₁.1.2; nlinarith
    have h1mw₂ : δ / 2 ≤ 1 - w₂.1 ^ 2 := by
      have h1 := hw₂.1.1; have h2 := hw₂.1.2; nlinarith
    have hs₁_ge : Real.sqrt (δ / 2) ≤ Real.sqrt (1 - w₁.1 ^ 2) := Real.sqrt_le_sqrt h1mw₁
    have hs₂_ge : Real.sqrt (δ / 2) ≤ Real.sqrt (1 - w₂.1 ^ 2) := Real.sqrt_le_sqrt h1mw₂
    have hs₂_le1 : Real.sqrt (1 - w₂.1 ^ 2) ≤ 1 := by
      calc Real.sqrt (1 - w₂.1 ^ 2)
          ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg w₂.1])
        _ = 1 := Real.sqrt_one
    have hdz : |w₁.1 - w₂.1| ≤ dist w₁ w₂ := le_max_left _ _
    have hdφ : |w₁.2 - w₂.2| ≤ dist w₁ w₂ := le_max_right _ _
    -- Bound `|√(1 - z₁^2) - √(1 - z₂^2)| ≤ |z₁ - z₂| / √(δ / 2)`:
    have hds : |Real.sqrt (1 - w₁.1 ^ 2) - Real.sqrt (1 - w₂.1 ^ 2)| ≤
        dist w₁ w₂ / Real.sqrt (δ / 2) := by
      set s₁ := Real.sqrt (1 - w₁.1 ^ 2)
      set s₂ := Real.sqrt (1 - w₂.1 ^ 2)
      have hsum_pos : 0 < s₁ + s₂ := by linarith
      have hprod : (s₁ - s₂) * (s₁ + s₂) = (w₂.1 + w₁.1) * (w₂.1 - w₁.1) := by
        have hsq₁ : s₁ ^ 2 = 1 - w₁.1 ^ 2 := Real.sq_sqrt (by linarith)
        have hsq₂ : s₂ ^ 2 = 1 - w₂.1 ^ 2 := Real.sq_sqrt (by linarith)
        nlinarith
      have hsum_z : |w₂.1 + w₁.1| ≤ 2 := by
        rw [abs_le]
        exact ⟨by linarith [hz₁_Icc.1, hz₂_Icc.1], by linarith [hz₁_Icc.2, hz₂_Icc.2]⟩
      have habs_p : |s₁ - s₂| * (2 * Real.sqrt (δ / 2)) ≤ 2 * dist w₁ w₂ := by
        calc |s₁ - s₂| * (2 * Real.sqrt (δ / 2))
            ≤ |s₁ - s₂| * (s₁ + s₂) :=
              mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          _ = |(s₁ - s₂) * (s₁ + s₂)| := by rw [abs_mul, abs_of_pos hsum_pos]
          _ = |w₂.1 + w₁.1| * |w₁.1 - w₂.1| := by rw [hprod, abs_mul, abs_sub_comm w₂.1 w₁.1]
          _ ≤ 2 * dist w₁ w₂ := mul_le_mul hsum_z hdz (abs_nonneg _) zero_le_two
      rw [le_div_iff₀ hsδ_pos]
      linarith
    have hdcos : |Real.cos w₁.2 - Real.cos w₂.2| ≤ dist w₁ w₂ := by
      have h := Real.lipschitzWith_cos.dist_le_mul w₁.2 w₂.2
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h
      exact h.trans hdφ
    have hdsin : |Real.sin w₁.2 - Real.sin w₂.2| ≤ dist w₁ w₂ := by
      have h := Real.lipschitzWith_sin.dist_le_mul w₁.2 w₂.2
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h
      exact h.trans hdφ
    have hc0 : |Real.sqrt (1 - w₁.1 ^ 2) * Real.cos w₁.2 -
          Real.sqrt (1 - w₂.1 ^ 2) * Real.cos w₂.2| ≤
        (1 / Real.sqrt (δ / 2) + 1) * dist w₁ w₂ := by
      have hsplit : Real.sqrt (1 - w₁.1 ^ 2) * Real.cos w₁.2 -
            Real.sqrt (1 - w₂.1 ^ 2) * Real.cos w₂.2 =
          (Real.sqrt (1 - w₁.1 ^ 2) - Real.sqrt (1 - w₂.1 ^ 2)) * Real.cos w₁.2 +
            Real.sqrt (1 - w₂.1 ^ 2) * (Real.cos w₁.2 - Real.cos w₂.2) := by ring
      rw [hsplit]
      calc |(Real.sqrt (1 - w₁.1 ^ 2) - Real.sqrt (1 - w₂.1 ^ 2)) * Real.cos w₁.2 +
              Real.sqrt (1 - w₂.1 ^ 2) * (Real.cos w₁.2 - Real.cos w₂.2)|
          ≤ |Real.sqrt (1 - w₁.1 ^ 2) - Real.sqrt (1 - w₂.1 ^ 2)| * |Real.cos w₁.2| +
              |Real.sqrt (1 - w₂.1 ^ 2)| * |Real.cos w₁.2 - Real.cos w₂.2| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ (dist w₁ w₂ / Real.sqrt (δ / 2)) * 1 + 1 * dist w₁ w₂ :=
            add_le_add (mul_le_mul hds (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity))
              (mul_le_mul (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hs₂_le1) hdcos
                (abs_nonneg _) zero_le_one)
        _ = (1 / Real.sqrt (δ / 2) + 1) * dist w₁ w₂ := by ring
    have hc1 : |Real.sqrt (1 - w₁.1 ^ 2) * Real.sin w₁.2 -
          Real.sqrt (1 - w₂.1 ^ 2) * Real.sin w₂.2| ≤
        (1 / Real.sqrt (δ / 2) + 1) * dist w₁ w₂ := by
      have hsplit : Real.sqrt (1 - w₁.1 ^ 2) * Real.sin w₁.2 -
            Real.sqrt (1 - w₂.1 ^ 2) * Real.sin w₂.2 =
          (Real.sqrt (1 - w₁.1 ^ 2) - Real.sqrt (1 - w₂.1 ^ 2)) * Real.sin w₁.2 +
            Real.sqrt (1 - w₂.1 ^ 2) * (Real.sin w₁.2 - Real.sin w₂.2) := by ring
      rw [hsplit]
      calc |(Real.sqrt (1 - w₁.1 ^ 2) - Real.sqrt (1 - w₂.1 ^ 2)) * Real.sin w₁.2 +
              Real.sqrt (1 - w₂.1 ^ 2) * (Real.sin w₁.2 - Real.sin w₂.2)|
          ≤ |Real.sqrt (1 - w₁.1 ^ 2) - Real.sqrt (1 - w₂.1 ^ 2)| * |Real.sin w₁.2| +
              |Real.sqrt (1 - w₂.1 ^ 2)| * |Real.sin w₁.2 - Real.sin w₂.2| :=
            (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        _ ≤ (dist w₁ w₂ / Real.sqrt (δ / 2)) * 1 + 1 * dist w₁ w₂ :=
            add_le_add (mul_le_mul hds (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity))
              (mul_le_mul (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hs₂_le1) hdsin
                (abs_nonneg _) zero_le_one)
        _ = (1 / Real.sqrt (δ / 2) + 1) * dist w₁ w₂ := by ring
    have hsq_le : ‖cylUnitVec w₁ - cylUnitVec w₂‖ ^ 2 ≤ (K_c * dist w₁ w₂) ^ 2 := by
      rw [cylUnitVec_apply_of_mem_Icc hz₁_Icc, cylUnitVec_apply_of_mem_Icc hz₂_Icc,
        EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs]
      have h0_sq := pow_le_pow_left₀ (abs_nonneg _) hc0 2
      have h1_sq := pow_le_pow_left₀ (abs_nonneg _) hc1 2
      have h2_sq := pow_le_pow_left₀ (abs_nonneg _) hdz 2
      have hinv_pos : 0 < 1 / Real.sqrt (δ / 2) := one_div_pos.mpr hsδ_pos
      dsimp only [K_c]
      have h_alg : 2 * ((1 / Real.sqrt (δ / 2) + 1) * dist w₁ w₂) ^ 2 + (dist w₁ w₂) ^ 2 ≤
          ((4 / Real.sqrt (δ / 2) + 4) * dist w₁ w₂) ^ 2 := by
        have hq : 2 * (1 / Real.sqrt (δ / 2) + 1) ^ 2 + 1 ≤
            (4 / Real.sqrt (δ / 2) + 4) ^ 2 := by
          have : 4 / Real.sqrt (δ / 2) = 4 * (1 / Real.sqrt (δ / 2)) := by ring
          rw [this]
          nlinarith
        nlinarith [sq_nonneg (dist w₁ w₂)]
      linarith
    have hrhs_nn : 0 ≤ K_c * dist w₁ w₂ := mul_nonneg hKc_pos.le dist_nonneg
    nlinarith [norm_nonneg (cylUnitVec w₁ - cylUnitVec w₂)]

/-- **1D Non-Zonal Legendre Inequality** on `[-1 + δ, 1 - δ]` (`0 < δ ≤ 1 / 4`):
uses the exact barrier `H₂(z) = z * r(z)^2` (`H₂'(z) = r^2 + 2 z r r'`). -/
private theorem legendre_nonzonal_ac_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {r r' : ℝ → ℝ} (hr : AbsolutelyContinuousOnInterval r (-1 + δ) (1 - δ))
    (hrr' : ∀ᵐ z, z ∈ uIoc (-1 + δ) (1 - δ) → HasDerivAt r (r' z) z)
    (hr'_sq : IntervalIntegrable (fun z ↦ (r' z) ^ 2) volume (-1 + δ) (1 - δ)) :
    2 * ∫ z in (-1 + δ)..(1 - δ), (r z) ^ 2 ≤
      (∫ z in (-1 + δ)..(1 - δ), ((1 - z ^ 2) * (r' z) ^ 2 + (r z) ^ 2 / (1 - z ^ 2))) +
        (1 - δ) * ((r (1 - δ)) ^ 2 + (r (-1 + δ)) ^ 2) := by
  set a := -1 + δ
  set b := 1 - δ
  have hab : a ≤ b := by dsimp [a, b]; linarith
  let H₂ : ℝ → ℝ := fun z ↦ z * (r z) ^ 2
  let H₂' : ℝ → ℝ := fun z ↦ (r z) ^ 2 + 2 * z * r z * r' z
  have hH₂_ac : AbsolutelyContinuousOnInterval H₂ a b := by
    have hmul : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1 * p.2 ^ 2) := by fun_prop
    exact ((LipschitzWith.id.lipschitzOnWith).absolutelyContinuousOnInterval.prodMk hr)
      |>.comp_of_contDiffAt fun _ _ ↦ hmul.contDiffAt
  have hH₂_der : ∀ᵐ z, z ∈ uIoc a b → HasDerivAt H₂ (H₂' z) z := by
    filter_upwards [hrr'] with z hz hmem
    have hr2 : HasDerivAt (fun t ↦ (r t) ^ 2) (2 * r z * r' z) z := by
      have hp := (hz hmem).pow 2
      exact hp.congr_deriv (by ring)
    have hm := (hasDerivAt_id z).mul hr2
    exact hm.congr_deriv (by dsimp [H₂']; ring)
  have hftc := hH₂_ac.integral_eq_sub_of_ae_hasDerivAt hH₂_der
  have hH₂_ii : IntervalIntegrable H₂' volume a b :=
    hH₂_ac.intervalIntegrable_of_ae_hasDerivAt hH₂_der
  have hr_cont : ContinuousOn r (uIcc a b) := hr.continuousOn
  have hr2_ii : IntervalIntegrable (fun z ↦ (r z) ^ 2) volume a b :=
    (hr_cont.pow 2).intervalIntegrable
  have h1mz_pos : ∀ z ∈ uIcc a b, 0 < 1 - z ^ 2 := fun z hz ↦ by
    rw [uIcc_of_le hab] at hz
    dsimp only [a, b] at hz
    nlinarith [hz.1, hz.2]
  have hdiv_ii : IntervalIntegrable (fun z ↦ (r z) ^ 2 / (1 - z ^ 2)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (hr_cont.pow 2).div (continuousOn_const.sub (continuousOn_id.pow 2))
      fun z hz ↦ (h1mz_pos z hz).ne'
  have h1_ii : IntervalIntegrable (fun z ↦ (1 - z ^ 2) * (r' z) ^ 2) volume a b :=
    hr'_sq.continuousOn_mul (continuousOn_const.sub (continuousOn_id.pow 2))
  have hpt : ∀ z ∈ Icc a b,
      2 * (r z) ^ 2 ≤ ((1 - z ^ 2) * (r' z) ^ 2 + (r z) ^ 2 / (1 - z ^ 2)) + H₂' z := by
    intro z hz
    have hz_u : z ∈ uIcc a b := by rwa [uIcc_of_le hab]
    have hp := h1mz_pos z hz_u
    dsimp only [H₂']
    -- Multiply by `1 - z ^ 2 > 0`: `(1 - z^2)^2 (r')^2 - 2 z (1 - z^2) r r' + z^2 r^2 ≥ 0`!
    rw [← sub_nonneg]
    have hsq_id : ((1 - z ^ 2) * (r' z) ^ 2 + (r z) ^ 2 / (1 - z ^ 2) +
          ((r z) ^ 2 + 2 * z * r z * r' z) - 2 * (r z) ^ 2) * (1 - z ^ 2) =
        ((1 - z ^ 2) * r' z + z * r z) ^ 2 := by
      field_simp [hp.ne']
      ring
    have hnn_prod : 0 ≤ (((1 - z ^ 2) * (r' z) ^ 2 + (r z) ^ 2 / (1 - z ^ 2) +
        ((r z) ^ 2 + 2 * z * r z * r' z)) - 2 * (r z) ^ 2) * (1 - z ^ 2) := by
      rw [hsq_id]; exact sq_nonneg _
    exact nonneg_of_mul_nonneg_left hnn_prod hp
  have hint_le := intervalIntegral.integral_mono_on hab (hr2_ii.const_mul 2)
    ((h1_ii.add hdiv_ii).add hH₂_ii) hpt
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (h1_ii.add hdiv_ii) hH₂_ii, hftc] at hint_le
  have hend : H₂ b - H₂ a = (1 - δ) * ((r (1 - δ)) ^ 2 + (r (-1 + δ)) ^ 2) := by
    dsimp only [H₂, a, b]; ring
  linarith

/-- **1D Zonal Legendre Inequality** on `[δ, 1 - δ]` (`0 < δ ≤ 1 / 4`):
uses the barrier `H₁(z) = -((1 - z^2) / z) * f(z)^2` (`H₁(1 - δ) ≤ 0`). -/
private theorem legendre_zonal_pos_ac_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    {f f' : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f δ (1 - δ))
    (hff' : ∀ᵐ z, z ∈ uIoc δ (1 - δ) → HasDerivAt f (f' z) z)
    (hf'_sq : IntervalIntegrable (fun z ↦ (f' z) ^ 2) volume δ (1 - δ)) :
    2 * ∫ z in δ..(1 - δ), (f z) ^ 2 ≤
      (∫ z in δ..(1 - δ), (1 - z ^ 2) * (f' z) ^ 2) + ((1 - δ ^ 2) / δ) * (f δ) ^ 2 := by
  set b := 1 - δ
  have hab : δ ≤ b := by dsimp [b]; linarith
  let g₁ : ℝ → ℝ := fun z ↦ -((1 - z ^ 2) / z)
  let g₁' : ℝ → ℝ := fun z ↦ 1 / z ^ 2 + 1
  have hz_pos : ∀ z ∈ uIcc δ b, 0 < z := fun z hz ↦ by
    rw [uIcc_of_le hab] at hz; linarith [hz.1]
  have hg₁_cont : ContinuousOn g₁ (uIcc δ b) :=
    (continuousOn_const.sub (continuousOn_id.pow 2)).div continuousOn_id
      (fun z hz ↦ (hz_pos z hz).ne') |>.neg
  have hg₁'_cont : ContinuousOn g₁' (uIcc δ b) :=
    (continuousOn_const.div (continuousOn_id.pow 2)
      fun z hz ↦ (sq_pos_of_pos (hz_pos z hz)).ne').add continuousOn_const
  have hg₁_der : ∀ z ∈ Ioo (min δ b) (max δ b) \ (∅ : Set ℝ), HasDerivAt g₁ (g₁' z) z := by
    intro z hz
    have hzp : 0 < z := by rw [min_eq_left hab] at hz; linarith [hz.1.1]
    have hrew : g₁ =ᶠ[𝓝 z] fun t ↦ t - t⁻¹ := by
      filter_upwards [isOpen_Ioi.mem_nhds hzp] with t (ht : 0 < t)
      dsimp only [g₁]
      field_simp [ht.ne']
      ring
    refine HasDerivAt.congr_of_eventuallyEq ?_ hrew
    have hd := (hasDerivAt_id z).sub (hasDerivAt_inv hzp.ne')
    exact hd.congr_deriv (by dsimp [g₁']; ring)
  have hg₁_ac : AbsolutelyContinuousOnInterval g₁ δ b :=
    hg₁_cont.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable countable_empty
      hg₁_der hg₁'_cont.intervalIntegrable
  let H₁ : ℝ → ℝ := fun z ↦ g₁ z * (f z) ^ 2
  let H₁' : ℝ → ℝ := fun z ↦ g₁' z * (f z) ^ 2 + g₁ z * (2 * f z * f' z)
  have hH₁_ac : AbsolutelyContinuousOnInterval H₁ δ b := by
    have hmul : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1 * p.2 ^ 2) := by fun_prop
    exact (hg₁_ac.prodMk hf).comp_of_contDiffAt fun _ _ ↦ hmul.contDiffAt
  have hH₁_der : ∀ᵐ z, z ∈ uIoc δ b → HasDerivAt H₁ (H₁' z) z := by
    filter_upwards [hff'] with z hz hmem
    rw [uIoc_of_le hab] at hmem
    have hzp : 0 < z := by linarith [hmem.1]
    have hd_g : HasDerivAt g₁ (g₁' z) z := by
      have hrew : g₁ =ᶠ[𝓝 z] fun t ↦ t - t⁻¹ := by
        filter_upwards [isOpen_Ioi.mem_nhds hzp] with t (ht : 0 < t)
        dsimp only [g₁]; field_simp [ht.ne']; ring
      refine HasDerivAt.congr_of_eventuallyEq ?_ hrew
      exact ((hasDerivAt_id z).sub (hasDerivAt_inv hzp.ne')).congr_deriv (by dsimp [g₁']; ring)
    rw [uIoc_of_le hab] at hz
    have hf2 : HasDerivAt (fun t ↦ (f t) ^ 2) (2 * f z * f' z) z :=
      ((hz hmem).pow 2).congr_deriv (by ring)
    exact hd_g.mul hf2
  have hftc := hH₁_ac.integral_eq_sub_of_ae_hasDerivAt hH₁_der
  have hH₁_ii : IntervalIntegrable H₁' volume δ b :=
    hH₁_ac.intervalIntegrable_of_ae_hasDerivAt hH₁_der
  have hf2_ii : IntervalIntegrable (fun z ↦ (f z) ^ 2) volume δ b :=
    (hf.continuousOn.pow 2).intervalIntegrable
  have h1_ii : IntervalIntegrable (fun z ↦ (1 - z ^ 2) * (f' z) ^ 2) volume δ b :=
    hf'_sq.continuousOn_mul (continuousOn_const.sub (continuousOn_id.pow 2))
  have hpt : ∀ z ∈ Icc δ b, 2 * (f z) ^ 2 ≤ (1 - z ^ 2) * (f' z) ^ 2 + H₁' z := by
    intro z hz
    have hzp : 0 < z := by linarith [hz.1]
    have h1mz : 0 ≤ 1 - z ^ 2 := by dsimp [b] at hz; nlinarith [hz.1, hz.2]
    rw [← sub_nonneg]
    dsimp only [H₁', g₁, g₁']
    have hid : ((1 - z ^ 2) * (f' z) ^ 2 +
          ((1 / z ^ 2 + 1) * (f z) ^ 2 + -((1 - z ^ 2) / z) * (2 * f z * f' z)) -
          2 * (f z) ^ 2) * z ^ 2 =
        (1 - z ^ 2) * (z * f' z - f z) ^ 2 := by
      field_simp [hzp.ne']
      ring
    have hnn_z : 0 ≤ (((1 - z ^ 2) * (f' z) ^ 2 +
        ((1 / z ^ 2 + 1) * (f z) ^ 2 + -((1 - z ^ 2) / z) * (2 * f z * f' z))) -
        2 * (f z) ^ 2) * z ^ 2 := by
      rw [hid]; exact mul_nonneg h1mz (sq_nonneg _)
    exact nonneg_of_mul_nonneg_left hnn_z (sq_pos_of_pos hzp)
  have hint_le := intervalIntegral.integral_mono_on hab (hf2_ii.const_mul 2)
    (h1_ii.add hH₁_ii) hpt
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h1_ii hH₁_ii,
    hftc] at hint_le
  have hH₁_b_np : H₁ b ≤ 0 := by
    dsimp only [H₁, g₁, b]
    have hb_pos : 0 < 1 - δ := by linarith
    have hnum_nn : 0 ≤ 1 - (1 - δ) ^ 2 := by nlinarith
    have hdiv_nn : 0 ≤ (1 - (1 - δ) ^ 2) / (1 - δ) := div_nonneg hnum_nn hb_pos.le
    nlinarith [sq_nonneg (f (1 - δ))]
  have hH₁_δ : -H₁ δ = ((1 - δ ^ 2) / δ) * (f δ) ^ 2 := by dsimp [H₁, g₁]; ring
  linarith

/-- **1D Zonal Poincaré Estimate on `[-1 + δ, 1 - δ]`**: combines positive and negative wings
(`legendre_zonal_pos_ac_bound`) with the middle interval `[-δ, δ]`. -/
private theorem cylDomain_zonal_poincare_1d {m M₁ : ℝ → ℝ} {L_mid δ L_δ : ℝ}
    (hL_mid_nn : 0 ≤ L_mid)
    (hm_mid_lip : ∀ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), |m z - m 0| ≤ L_mid * |z|)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (_hLδ_nn : 0 ≤ L_δ)
    (hm_lip : LipschitzOnWith L_δ.toNNReal m (uIcc (-1 + δ) (1 - δ)))
    (hm_der : ∀ᵐ z ∂volume, z ∈ uIoc (-1 + δ) (1 - δ) → HasDerivAt m (M₁ z) z)
    (hm_M₁ : Measurable M₁)
    (hM₁_bdd : ∀ z ∈ Set.Icc (-1 + δ) (1 - δ), |M₁ z| ≤ L_δ) :
    2 * ∫ z in (-1 + δ)..(1 - δ), (m z - m 0) ^ 2 ≤
      (∫ z in (-1 + δ)..(1 - δ), (1 - z ^ 2) * (M₁ z) ^ 2) + 6 * L_mid ^ 2 * δ := by
  set a := -1 + δ
  set b := 1 - δ
  have hab : a < b := by dsimp [a, b]; linarith
  have hm_ac : AbsolutelyContinuousOnInterval m a b := hm_lip.absolutelyContinuousOnInterval
  have hM₁_sq_ii : IntervalIntegrable (fun z ↦ (M₁ z) ^ 2) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) := ⟨by
      rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound (hm_M₁.pow_const 2).aestronglyMeasurable (L_δ ^ 2) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun z hz ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM₁_bdd z (Set.Ioc_subset_Icc_self hz)) 2
  have hsub_pos : uIcc δ b ⊆ uIcc a b := by
    rw [uIcc_of_le (by dsimp [b]; linarith), uIcc_of_le hab.le]
    exact fun z hz ↦ ⟨by dsimp [a]; linarith [hz.1], hz.2⟩
  have hf_pos_ac : AbsolutelyContinuousOnInterval (fun z ↦ m z - m 0) δ b :=
    (hm_ac.mono hsub_pos).sub
      (LipschitzWith.const (m 0)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hf_pos_der : ∀ᵐ z ∂volume, z ∈ uIoc δ b →
      HasDerivAt (fun t ↦ m t - m 0) (M₁ z) z := by
    filter_upwards [hm_der] with z hz hmem
    have hm_ab : z ∈ uIoc a b := by
      rw [uIoc_of_le (by dsimp [b]; linarith)] at hmem
      rw [uIoc_of_le hab.le]
      exact ⟨by dsimp [a]; linarith [hmem.1], hmem.2⟩
    exact (hz hm_ab).sub_const (m 0)
  have hM₁_pos_ii : IntervalIntegrable (fun z ↦ (M₁ z) ^ 2) volume δ b :=
    hM₁_sq_ii.mono_set hsub_pos
  have h_pos_wing := legendre_zonal_pos_ac_bound hδ0 hδ1 hf_pos_ac hf_pos_der hM₁_pos_ii
  have h_pos_err : ((1 - δ ^ 2) / δ) * (m δ - m 0) ^ 2 ≤ L_mid ^ 2 * δ := by
    have hmδ := hm_mid_lip δ ⟨by linarith, by linarith⟩
    rw [abs_of_pos hδ0] at hmδ
    have hsq_δ : (m δ - m 0) ^ 2 ≤ L_mid ^ 2 * δ ^ 2 := by
      calc (m δ - m 0) ^ 2 = |m δ - m 0| ^ 2 := (sq_abs _).symm
        _ ≤ (L_mid * δ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hmδ 2
        _ = L_mid ^ 2 * δ ^ 2 := by ring
    calc ((1 - δ ^ 2) / δ) * (m δ - m 0) ^ 2
        ≤ (1 / δ) * (L_mid ^ 2 * δ ^ 2) :=
          mul_le_mul (div_le_div_of_nonneg_right (by nlinarith) hδ0.le) hsq_δ
            (sq_nonneg _) (by positivity)
      _ = L_mid ^ 2 * δ := by field_simp [hδ0.ne']
  have ha_eq_negb : -b = a := by dsimp [a, b]; ring
  let m_neg : ℝ → ℝ := fun z ↦ m (-z) - m 0
  have hm_neg_lip : LipschitzOnWith L_δ.toNNReal m_neg (uIcc δ b) := by
    rw [uIcc_of_le (by dsimp [b]; linarith)]
    refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
    have h1 := hm_lip.dist_le_mul (-z₁)
      (by rw [uIcc_of_le hab.le]; exact ⟨by dsimp [a]; dsimp [b] at hz₁; linarith [hz₁.2],
        by dsimp [b]; linarith [hz₁.1]⟩)
      (-z₂)
      (by rw [uIcc_of_le hab.le]; exact ⟨by dsimp [a]; dsimp [b] at hz₂; linarith [hz₂.2],
        by dsimp [b]; linarith [hz₂.1]⟩)
    simpa [m_neg, Real.dist_eq, sub_neg_eq_add, abs_sub_comm] using h1
  have hae_ne_b : ∀ᵐ z : ℝ ∂volume, z ≠ b :=
    ae_iff.mpr (by simp)
  have hm_neg_der : ∀ᵐ z ∂volume, z ∈ uIoc δ b → HasDerivAt m_neg (-M₁ (-z)) z := by
    have hae_neg := (Measure.measurePreserving_neg (volume : Measure ℝ))
      |>.quasiMeasurePreserving.ae hm_der
    filter_upwards [hae_neg, hae_ne_b] with z hz hzb hmem
    rw [uIoc_of_le (by dsimp [b]; linarith)] at hmem
    have hlt_b : z < b := lt_of_le_of_ne hmem.2 hzb
    have hneg_mem : -z ∈ uIoc a b := by
      rw [uIoc_of_le hab.le]
      exact ⟨by dsimp [a]; dsimp [b] at hlt_b; linarith,
        by dsimp [b]; linarith [hmem.1]⟩
    have hd1 := ((hz hneg_mem).comp z (hasDerivAt_neg z)).sub_const (m 0)
    exact hd1.congr_deriv (by ring)
  have hM₁_neg_ii : IntervalIntegrable (fun z ↦ (-M₁ (-z)) ^ 2) volume δ b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by dsimp [b]; linarith)]
    have : IsFiniteMeasure (volume.restrict (Set.Ioc δ b)) := ⟨by
      rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine Integrable.of_bound
      (((hm_M₁.comp measurable_neg).neg).pow_const 2).aestronglyMeasurable (L_δ ^ 2) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    exact Eventually.of_forall fun z hz ↦ by
      have hneg_Icc : -z ∈ Set.Icc a b :=
        ⟨by dsimp [a]; dsimp [b] at hz; linarith [hz.2], by dsimp [b]; linarith [hz.1]⟩
      rw [Real.norm_eq_abs, neg_sq, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hM₁_bdd (-z) hneg_Icc) 2
  have h_neg_wing_raw := legendre_zonal_pos_ac_bound hδ0 hδ1
    hm_neg_lip.absolutelyContinuousOnInterval hm_neg_der hM₁_neg_ii
  have h_neg_err : ((1 - δ ^ 2) / δ) * (m_neg δ) ^ 2 ≤ L_mid ^ 2 * δ := by
    have hmδ := hm_mid_lip (-δ) ⟨by linarith, by linarith⟩
    rw [abs_neg, abs_of_pos hδ0] at hmδ
    have hsq_δ : (m_neg δ) ^ 2 ≤ L_mid ^ 2 * δ ^ 2 := by
      calc (m_neg δ) ^ 2 = |m (-δ) - m 0| ^ 2 := (sq_abs _).symm
        _ ≤ (L_mid * δ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hmδ 2
        _ = L_mid ^ 2 * δ ^ 2 := by ring
    calc ((1 - δ ^ 2) / δ) * (m_neg δ) ^ 2
        ≤ (1 / δ) * (L_mid ^ 2 * δ ^ 2) :=
          mul_le_mul (div_le_div_of_nonneg_right (by nlinarith) hδ0.le) hsq_δ
            (sq_nonneg _) (by positivity)
      _ = L_mid ^ 2 * δ := by field_simp [hδ0.ne']
  have hrew_neg1 : ∫ z in δ..b, (m_neg z) ^ 2 = ∫ z in a..(-δ), (m z - m 0) ^ 2 := by
    have h :=
      intervalIntegral.integral_comp_neg (f := fun t ↦ (m t - m 0) ^ 2) (a := δ) (b := b)
    rwa [ha_eq_negb] at h
  have hrew_neg2 : ∫ z in δ..b, (1 - z ^ 2) * (-M₁ (-z)) ^ 2 =
      ∫ z in a..(-δ), (1 - z ^ 2) * (M₁ z) ^ 2 := by
    have hcongr : (fun z : ℝ ↦ (1 - z ^ 2) * (-M₁ (-z)) ^ 2) =
        fun z ↦ (1 - (-z) ^ 2) * (M₁ (-z)) ^ 2 := funext fun _ ↦ by ring
    have h :=
      intervalIntegral.integral_comp_neg (f := fun t ↦ (1 - t ^ 2) * (M₁ t) ^ 2) (a := δ) (b := b)
    rw [hcongr]
    exact ha_eq_negb ▸ h
  have hsub2 : uIcc (-δ) δ ⊆ uIcc a b := by
    rw [uIcc_of_le (by linarith), uIcc_of_le hab.le]
    exact fun z hz ↦ ⟨by dsimp [a]; linarith [hz.1], by dsimp [b]; linarith [hz.2]⟩
  have h_mid : 2 * ∫ z in (-δ)..δ, (m z - m 0) ^ 2 ≤
      (∫ z in (-δ)..δ, (1 - z ^ 2) * (M₁ z) ^ 2) + 4 * L_mid ^ 2 * δ := by
    have hmid_ii : IntervalIntegrable (fun z ↦ (m z - m 0) ^ 2) volume (-δ) δ :=
      (((hm_ac.continuousOn.mono hsub2).sub continuousOn_const).pow 2).intervalIntegrable
    have hle_c : ∫ z in (-δ)..δ, (m z - m 0) ^ 2 ≤ ∫ _z in (-δ)..δ, (L_mid * δ) ^ 2 := by
      refine intervalIntegral.integral_mono_on (by linarith) hmid_ii intervalIntegrable_const
        fun z hz ↦ ?_
      have hm_z := hm_mid_lip z ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have habs_z : |z| ≤ δ := abs_le.mpr hz
      have hm_z' : |m z - m 0| ≤ L_mid * δ :=
        hm_z.trans (mul_le_mul_of_nonneg_left habs_z hL_mid_nn)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hm_z' 2
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show δ - -δ = 2 * δ by ring] at hle_c
    have hnn_int : 0 ≤ ∫ z in (-δ)..δ, (1 - z ^ 2) * (M₁ z) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun z hz ↦
        mul_nonneg (by nlinarith [hz.1, hz.2]) (sq_nonneg _)
    have hδ_le1 : δ ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg L_mid]
  have hm2_ii : IntervalIntegrable (fun z ↦ (m z - m 0) ^ 2) volume a b :=
    ((hm_ac.continuousOn.sub continuousOn_const).pow 2).intervalIntegrable
  have h1M_ii : IntervalIntegrable (fun z ↦ (1 - z ^ 2) * (M₁ z) ^ 2) volume a b :=
    hM₁_sq_ii.continuousOn_mul (continuousOn_const.sub (continuousOn_id.pow 2))
  have hsub1 : uIcc a (-δ) ⊆ uIcc a b := by
    rw [uIcc_of_le (by dsimp [a]; linarith), uIcc_of_le hab.le]
    exact fun z hz ↦ ⟨hz.1, by dsimp [b]; linarith [hz.2]⟩
  have hsub12 : uIcc a δ ⊆ uIcc a b := by
    rw [uIcc_of_le (by dsimp [a]; linarith), uIcc_of_le hab.le]
    exact fun z hz ↦ ⟨hz.1, by dsimp [b]; linarith [hz.2]⟩
  have hsplit_lhs : ∫ z in a..b, (m z - m 0) ^ 2 =
      (∫ z in a..(-δ), (m z - m 0) ^ 2) + (∫ z in (-δ)..δ, (m z - m 0) ^ 2) +
        (∫ z in δ..b, (m z - m 0) ^ 2) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hm2_ii.mono_set hsub1)
        (hm2_ii.mono_set hsub2),
      intervalIntegral.integral_add_adjacent_intervals (hm2_ii.mono_set hsub12)
        (hm2_ii.mono_set hsub_pos)]
  have hsplit_rhs : ∫ z in a..b, (1 - z ^ 2) * (M₁ z) ^ 2 =
      (∫ z in a..(-δ), (1 - z ^ 2) * (M₁ z) ^ 2) +
        (∫ z in (-δ)..δ, (1 - z ^ 2) * (M₁ z) ^ 2) +
        (∫ z in δ..b, (1 - z ^ 2) * (M₁ z) ^ 2) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (h1M_ii.mono_set hsub1)
        (h1M_ii.mono_set hsub2),
      intervalIntegral.integral_add_adjacent_intervals (h1M_ii.mono_set hsub12)
        (h1M_ii.mono_set hsub_pos)]
  dsimp only [a, b] at hsplit_lhs hsplit_rhs hrew_neg1 hrew_neg2 ⊢
  rw [hrew_neg1, hrew_neg2] at h_neg_wing_raw
  linarith

/-- **2D Non-Zonal Poincaré Estimate on `[-1 + δ, 1 - δ] × [-π, π]`**: combines
`legendre_nonzonal_ac_bound` along `z`-fibers with Wirtinger's inequality along `φ`-fibers. -/
private theorem cylDomain_nonzonal_poincare_2d {G d₁G d₂G : ℝ × ℝ → ℝ} {m M₁ : ℝ → ℝ}
    {C_lip δ L_δ : ℝ}
    (hG_cont : Continuous G) (hC_nn : 0 ≤ C_lip)
    (hG_cyl : ∀ w₁ w₂ : ℝ × ℝ, |G w₁ - G w₂| ≤ C_lip * ‖cylUnitVec w₁ - cylUnitVec w₂‖)
    (hG_per : ∀ z : ℝ, G (z, -Real.pi) = G (z, Real.pi))
    (hm_def : ∀ z : ℝ, m z = (2 * Real.pi)⁻¹ * ∫ φ in (-Real.pi)..Real.pi, G (z, φ))
    (hm_d₁ : Measurable d₁G) (hm_d₂ : Measurable d₂G)
    (hm_m : Measurable m) (hm_M₁ : Measurable M₁)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (_hLδ_nn : 0 ≤ L_δ)
    (hG_lipS : LipschitzOnWith L_δ.toNNReal G
      (Set.Ioo (-1 + δ / 2) (1 - δ / 2) ×ˢ Set.univ))
    (hd_bdd : ∀ w ∈ Set.Ioo (-1 + δ / 2) (1 - δ / 2) ×ˢ Set.univ,
      |d₁G w| ≤ L_δ ∧ |d₂G w| ≤ L_δ)
    (hd₁_eq : ∀ w, d₁G w = fderiv ℝ G w (1, 0))
    (hd₂_eq : ∀ w, d₂G w = fderiv ℝ G w (0, 1))
    (hae_z_φ : ∀ᵐ z ∂volume, ∀ᵐ φ ∂volume,
      (z, φ) ∈ Set.Ioo (-1 + δ / 2) (1 - δ / 2) ×ˢ Set.univ → DifferentiableAt ℝ G (z, φ))
    (hae_φ_z : ∀ᵐ φ ∂volume, ∀ᵐ z ∂volume,
      (z, φ) ∈ Set.Ioo (-1 + δ / 2) (1 - δ / 2) ×ˢ Set.univ → DifferentiableAt ℝ G (z, φ))
    (hm_ac : AbsolutelyContinuousOnInterval m (-1 + δ) (1 - δ))
    (hm_der : ∀ᵐ z ∂volume, z ∈ uIoc (-1 + δ) (1 - δ) → HasDerivAt m (M₁ z) z)
    (hM₁_bdd : ∀ z ∈ Set.Icc (-1 + δ) (1 - δ), |M₁ z| ≤ L_δ)
    (hpole_r : ∀ z ∈ ({-1 + δ, 1 - δ} : Set ℝ), ∀ φ : ℝ,
      (G (z, φ) - m z) ^ 2 ≤ 8 * C_lip ^ 2 * δ) :
    2 * ∫ z in (-1 + δ)..(1 - δ), (∫ φ in (-Real.pi)..Real.pi, (G (z, φ) - m z) ^ 2) ≤
      (∫ z in (-1 + δ)..(1 - δ), ∫ φ in (-Real.pi)..Real.pi,
        ((1 - z ^ 2) * (d₁G (z, φ) - M₁ z) ^ 2 + (d₂G (z, φ)) ^ 2 / (1 - z ^ 2))) +
        32 * Real.pi * C_lip ^ 2 * δ := by
  set a := -1 + δ
  set b := 1 - δ
  have hab : a < b := by dsimp [a, b]; linarith
  let S_δ : Set (ℝ × ℝ) := Set.Ioo (-1 + δ / 2) (1 - δ / 2) ×ˢ Set.univ
  have hIcc_sub_Ioo : Set.Icc a b ⊆ Set.Ioo (-1 + δ / 2) (1 - δ / 2) := fun z hz ↦
    ⟨by dsimp [a] at hz; linarith [hz.1], by dsimp [b] at hz; linarith [hz.2]⟩
  let Q_oc : Set (ℝ × ℝ) := Set.Ioc a b ×ˢ Set.Ioc (-Real.pi) Real.pi
  have hQ_sub_S : Q_oc ⊆ S_δ := fun w hw ↦
    ⟨hIcc_sub_Ioo (Set.Ioc_subset_Icc_self hw.1), trivial⟩
  have hQ_meas : MeasurableSet Q_oc := measurableSet_Ioc.prod measurableSet_Ioc
  have hQ_fin : (volume : Measure (ℝ × ℝ)) Q_oc < ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hint_on_Q : ∀ {H : ℝ × ℝ → ℝ} (hmH : Measurable H) {B : ℝ}
      (hB : ∀ w ∈ Q_oc, |H w| ≤ B), IntegrableOn H Q_oc volume := by
    intro H hmH B hB
    have : IsFiniteMeasure (volume.restrict Q_oc) := ⟨by
      rw [Measure.restrict_apply_univ]; exact hQ_fin⟩
    refine Integrable.of_bound hmH.aestronglyMeasurable B ?_
    rw [ae_restrict_iff' hQ_meas]
    exact Eventually.of_forall fun w hw ↦ by rw [Real.norm_eq_abs]; exact hB w hw
  have hae_φ_leg : ∀ᵐ φ ∂volume, φ ∈ Set.Icc (-Real.pi) Real.pi →
      2 * ∫ z in a..b, (G (z, φ) - m z) ^ 2 ≤
        (∫ z in a..b, ((1 - z ^ 2) * (d₁G (z, φ) - M₁ z) ^ 2 +
          (G (z, φ) - m z) ^ 2 / (1 - z ^ 2))) + 16 * C_lip ^ 2 * δ := by
    filter_upwards [hae_φ_z] with φ hφ _
    let r_φ : ℝ → ℝ := fun z ↦ G (z, φ) - m z
    let r'_φ : ℝ → ℝ := fun z ↦ d₁G (z, φ) - M₁ z
    have hGφ_lip : LipschitzOnWith L_δ.toNNReal (fun z ↦ G (z, φ)) (uIcc a b) := by
      rw [uIcc_of_le hab.le]
      refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
      have h1 := hG_lipS.dist_le_mul (z₁, φ) ⟨hIcc_sub_Ioo hz₁, trivial⟩
        (z₂, φ) ⟨hIcc_sub_Ioo hz₂, trivial⟩
      simpa [Prod.dist_eq] using h1
    have hr_ac : AbsolutelyContinuousOnInterval r_φ a b :=
      hGφ_lip.absolutelyContinuousOnInterval.sub hm_ac
    have hrr' : ∀ᵐ z ∂volume, z ∈ uIoc a b → HasDerivAt r_φ (r'_φ z) z := by
      filter_upwards [hφ, hm_der] with z hz_G hz_m hmem
      have hz_Icc : z ∈ Set.Icc a b :=
        Set.Ioc_subset_Icc_self (by rwa [uIoc_of_le hab.le] at hmem)
      have hd_G : HasDerivAt (fun s ↦ G (s, φ)) (d₁G (z, φ)) z := by
        rw [hd₁_eq (z, φ)]
        exact (hz_G ⟨hIcc_sub_Ioo hz_Icc, trivial⟩).hasFDerivAt.comp_hasDerivAt z
          ((hasDerivAt_id z).prodMk (hasDerivAt_const z φ))
      exact hd_G.sub (hz_m hmem)
    have hr'_sq : IntervalIntegrable (fun z ↦ (r'_φ z) ^ 2) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
      have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) := ⟨by
        rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      refine Integrable.of_bound
        (((hm_d₁.comp (measurable_id.prodMk measurable_const)).sub hm_M₁).pow_const
          2).aestronglyMeasurable
        ((2 * L_δ) ^ 2) ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall fun z hz ↦ by
        have hz_Icc := Set.Ioc_subset_Icc_self hz
        have h1 := (hd_bdd (z, φ) ⟨hIcc_sub_Ioo hz_Icc, trivial⟩).1
        have h2 := hM₁_bdd z hz_Icc
        have habs : |r'_φ z| ≤ 2 * L_δ :=
          (abs_sub _ _).trans (by linarith)
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hleg := legendre_nonzonal_ac_bound hδ0 hδ1 hr_ac hrr' hr'_sq
    have hbd_end : (1 - δ) * ((r_φ b) ^ 2 + (r_φ a) ^ 2) ≤ 16 * C_lip ^ 2 * δ := by
      have hb_le := hpole_r b (by simp [b]) φ
      have ha_le := hpole_r a (by simp [a]) φ
      have h1mδ : 1 - δ ≤ 1 := by linarith
      nlinarith [sq_nonneg (r_φ b), sq_nonneg (r_φ a)]
    dsimp only [a, b] at *
    linarith
  have hG_all_bdd : ∀ w : ℝ × ℝ, |G w| ≤ |G (0, 0)| + 2 * C_lip := fun w ↦ by
    have h1 := hG_cyl w (0, 0)
    have hn : ‖cylUnitVec w - cylUnitVec (0, 0)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_cylUnitVec, norm_cylUnitVec]; norm_num)
    have h2 : |G w - G (0, 0)| ≤ 2 * C_lip :=
      h1.trans ((mul_le_mul_of_nonneg_left hn hC_nn).trans_eq (by ring))
    linarith [abs_sub_abs_le_abs_sub (G w) (G (0, 0))]
  set B_r : ℝ := 2 * (|G (0, 0)| + 2 * C_lip)
  have hm_all_bdd : ∀ z : ℝ, |m z| ≤ |G (0, 0)| + 2 * C_lip := fun z ↦ by
    rw [hm_def z, abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
    have habs : |∫ φ in (-Real.pi)..Real.pi, G (z, φ)| ≤
        2 * Real.pi * (|G (0, 0)| + 2 * C_lip) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
        (C := |G (0, 0)| + 2 * C_lip)
        (a := -Real.pi) (b := Real.pi) (f := fun φ ↦ G (z, φ)) fun φ _ ↦ by
        rw [Real.norm_eq_abs]; exact hG_all_bdd (z, φ)
      have hlen : |Real.pi - -Real.pi| = 2 * Real.pi := by
        rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, abs_of_pos Real.two_pi_pos]
      rw [Real.norm_eq_abs, hlen, mul_comm] at h1
      exact h1
    calc (2 * Real.pi)⁻¹ * |∫ φ in (-Real.pi)..Real.pi, G (z, φ)|
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (|G (0, 0)| + 2 * C_lip)) :=
          mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr Real.two_pi_pos.le)
      _ = |G (0, 0)| + 2 * C_lip := inv_mul_cancel_left₀ Real.two_pi_pos.ne' _
  have hr_all_bdd : ∀ w : ℝ × ℝ, |G w - m w.1| ≤ B_r := fun w ↦
    (abs_sub _ _).trans (by dsimp [B_r]; linarith [hG_all_bdd w, hm_all_bdd w.1])
  have hu_eq : uIoc a b ×ˢ uIoc (-Real.pi) Real.pi = Q_oc := by
    rw [uIoc_of_le hab.le, uIoc_of_le (by linarith [Real.pi_pos])]
  have hint_r2_Q : IntegrableOn (fun w : ℝ × ℝ ↦ (G w - m w.1) ^ 2)
      (uIoc a b ×ˢ uIoc (-Real.pi) Real.pi) volume := by
    rw [hu_eq]
    refine hint_on_Q ((hG_cont.measurable.sub (hm_m.comp measurable_fst)).pow_const 2)
      (B := B_r ^ 2) fun w _ ↦ ?_
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hr_all_bdd w) 2
  have hint_rhs_Q : IntegrableOn
      (fun w : ℝ × ℝ ↦ (1 - w.1 ^ 2) * (d₁G w - M₁ w.1) ^ 2 +
        (G w - m w.1) ^ 2 / (1 - w.1 ^ 2))
      (uIoc a b ×ˢ uIoc (-Real.pi) Real.pi) volume := by
    rw [hu_eq]
    refine hint_on_Q
      ((((measurable_const.sub (measurable_fst.pow_const 2)).mul
        ((hm_d₁.sub (hm_M₁.comp measurable_fst)).pow_const 2))).add
        (((hG_cont.measurable.sub (hm_m.comp measurable_fst)).pow_const 2).div
          (measurable_const.sub (measurable_fst.pow_const 2))))
      (B := (2 * L_δ) ^ 2 + B_r ^ 2 / δ) fun w hw ↦ ?_
    have hz_Icc := Set.Ioc_subset_Icc_self hw.1
    have h1mz_ge : δ ≤ 1 - w.1 ^ 2 := by
      dsimp [a, b] at hz_Icc; nlinarith [hz_Icc.1, hz_Icc.2]
    have h1mz_le1 : 1 - w.1 ^ 2 ≤ 1 := by nlinarith
    have h1_nn : 0 ≤ (1 - w.1 ^ 2) * (d₁G w - M₁ w.1) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have h2_nn : 0 ≤ (G w - m w.1) ^ 2 / (1 - w.1 ^ 2) :=
      div_nonneg (sq_nonneg _) (by linarith)
    rw [abs_of_nonneg (add_nonneg h1_nn h2_nn)]
    have hd_diff : |d₁G w - M₁ w.1| ≤ 2 * L_δ :=
      (abs_sub _ _).trans (by
        linarith [(hd_bdd w (hQ_sub_S hw)).1, hM₁_bdd w.1 hz_Icc])
    have ht1 : (1 - w.1 ^ 2) * (d₁G w - M₁ w.1) ^ 2 ≤ (2 * L_δ) ^ 2 := by
      calc (1 - w.1 ^ 2) * (d₁G w - M₁ w.1) ^ 2
          ≤ 1 * |d₁G w - M₁ w.1| ^ 2 :=
            mul_le_mul h1mz_le1 (by rw [sq_abs]) (sq_nonneg _) zero_le_one
        _ ≤ (2 * L_δ) ^ 2 := by rw [one_mul]; exact pow_le_pow_left₀ (abs_nonneg _) hd_diff 2
    have ht2 : (G w - m w.1) ^ 2 / (1 - w.1 ^ 2) ≤ B_r ^ 2 / δ := by
      refine div_le_div₀ (sq_nonneg B_r) ?_ hδ0 h1mz_ge
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hr_all_bdd w) 2
    linarith
  have hswap_lhs : ∫ z in a..b, ∫ φ in (-Real.pi)..Real.pi, (G (z, φ) - m z) ^ 2 =
      ∫ φ in (-Real.pi)..Real.pi, ∫ z in a..b, (G (z, φ) - m z) ^ 2 :=
    intervalIntegral_intervalIntegral_swap hint_r2_Q
  have hswap_rhs : ∫ z in a..b, ∫ φ in (-Real.pi)..Real.pi,
        ((1 - z ^ 2) * (d₁G (z, φ) - M₁ z) ^ 2 + (G (z, φ) - m z) ^ 2 / (1 - z ^ 2)) =
      ∫ φ in (-Real.pi)..Real.pi, ∫ z in a..b,
        ((1 - z ^ 2) * (d₁G (z, φ) - M₁ z) ^ 2 + (G (z, φ) - m z) ^ 2 / (1 - z ^ 2)) :=
    intervalIntegral_intervalIntegral_swap hint_rhs_Q
  have hφ_int_lhs : IntervalIntegrable
      (fun φ ↦ 2 * ∫ z in a..b, (G (z, φ) - m z) ^ 2) volume (-Real.pi) Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
    have hint_p : Integrable (fun w : ℝ × ℝ ↦ (G w - m w.1) ^ 2)
        ((volume.restrict (Set.Ioc a b)).prod
          (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
      rw [hu_eq] at hint_r2_Q
      change Integrable _
        (volume.restrict (Set.Ioc a b ×ˢ Set.Ioc (-Real.pi) Real.pi)) at hint_r2_Q
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have h1 := (hint_p.swap.integral_prod_left).const_mul 2
    refine h1.congr (Eventually.of_forall fun φ ↦ ?_)
    dsimp only
    rw [intervalIntegral.integral_of_le hab.le]
    rfl
  have hφ_int_rhs0 : IntervalIntegrable
      (fun φ ↦ ∫ z in a..b, ((1 - z ^ 2) * (d₁G (z, φ) - M₁ z) ^ 2 +
        (G (z, φ) - m z) ^ 2 / (1 - z ^ 2)))
      volume (-Real.pi) Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
    have hint_p : Integrable
        (fun w : ℝ × ℝ ↦ (1 - w.1 ^ 2) * (d₁G w - M₁ w.1) ^ 2 +
          (G w - m w.1) ^ 2 / (1 - w.1 ^ 2))
        ((volume.restrict (Set.Ioc a b)).prod
          (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
      rw [hu_eq] at hint_rhs_Q
      change Integrable _
        (volume.restrict (Set.Ioc a b ×ˢ Set.Ioc (-Real.pi) Real.pi)) at hint_rhs_Q
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine hint_p.swap.integral_prod_left.congr (Eventually.of_forall fun φ ↦ ?_)
    dsimp only
    rw [intervalIntegral.integral_of_le hab.le]
    rfl
  have hφ_int_rhs : IntervalIntegrable
      (fun φ ↦ (∫ z in a..b, ((1 - z ^ 2) * (d₁G (z, φ) - M₁ z) ^ 2 +
        (G (z, φ) - m z) ^ 2 / (1 - z ^ 2))) + 16 * C_lip ^ 2 * δ)
      volume (-Real.pi) Real.pi :=
    hφ_int_rhs0.add intervalIntegrable_const
  have hint_φ_le := intervalIntegral.integral_mono_ae_restrict (by linarith [Real.pi_pos])
    hφ_int_lhs hφ_int_rhs ((ae_restrict_iff' measurableSet_Icc).mpr hae_φ_leg)
  rw [intervalIntegral.integral_const_mul, ← hswap_lhs,
    intervalIntegral.integral_add hφ_int_rhs0 intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul,
    show Real.pi - -Real.pi = 2 * Real.pi by ring, ← hswap_rhs] at hint_φ_le
  have hwirt_ae : ∀ᵐ z ∂volume, z ∈ Set.Icc a b →
      ∫ φ in (-Real.pi)..Real.pi,
          ((1 - z ^ 2) * (d₁G (z, φ) - M₁ z) ^ 2 + (G (z, φ) - m z) ^ 2 / (1 - z ^ 2)) ≤
        ∫ φ in (-Real.pi)..Real.pi,
          ((1 - z ^ 2) * (d₁G (z, φ) - M₁ z) ^ 2 + (d₂G (z, φ)) ^ 2 / (1 - z ^ 2)) := by
    filter_upwards [hae_z_φ] with z hz_ae hz_Icc
    have h1mz_pos : 0 < 1 - z ^ 2 := by dsimp [a, b] at hz_Icc; nlinarith [hz_Icc.1, hz_Icc.2]
    have hf_lip : LipschitzOnWith L_δ.toNNReal (fun φ ↦ G (z, φ))
        (uIcc (-Real.pi) Real.pi) := by
      refine LipschitzOnWith.of_dist_le_mul fun φ₁ _ φ₂ _ ↦ ?_
      have h1 := hG_lipS.dist_le_mul (z, φ₁) ⟨hIcc_sub_Ioo hz_Icc, trivial⟩
        (z, φ₂) ⟨hIcc_sub_Ioo hz_Icc, trivial⟩
      simpa [Prod.dist_eq] using h1
    have hf_ac : AbsolutelyContinuousOnInterval (fun φ ↦ G (z, φ)) (-Real.pi) Real.pi :=
      hf_lip.absolutelyContinuousOnInterval
    have hff' : ∀ᵐ φ ∂volume, φ ∈ uIoc (-Real.pi) Real.pi →
        HasDerivAt (fun t ↦ G (z, t)) (d₂G (z, φ)) φ := by
      filter_upwards [hz_ae] with φ hφ _
      rw [hd₂_eq (z, φ)]
      exact (hφ ⟨hIcc_sub_Ioo hz_Icc, trivial⟩).hasFDerivAt.comp_hasDerivAt φ
        ((hasDerivAt_const φ z).prodMk (hasDerivAt_id φ))
    have hf'_L2 : MemLp (fun φ ↦ d₂G (z, φ)) 2
        (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
      have : IsFiniteMeasure (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := ⟨by
        rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      refine MemLp.of_bound
        (hm_d₂.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable L_δ
        (Eventually.of_forall fun φ ↦ ?_)
      rw [Real.norm_eq_abs]
      exact (hd_bdd (z, φ) ⟨hIcc_sub_Ioo hz_Icc, trivial⟩).2
    have hw := TauCeti.integral_norm_sub_average_sq_le (by linarith [Real.pi_pos])
      hf_ac hff' (hG_per z) hf'_L2
    have havg : (⨍ y in (-Real.pi)..Real.pi, G (z, y)) = m z := by
      rw [interval_average_eq, show Real.pi - -Real.pi = 2 * Real.pi by ring, smul_eq_mul,
        hm_def z]
    have hcoef1 : ((Real.pi - -Real.pi) / (2 * Real.pi)) ^ 2 = 1 := by
      field_simp [Real.pi_ne_zero]; ring
    simp only [havg, hcoef1, one_mul, Real.norm_eq_abs, sq_abs] at hw
    have hi_a : IntervalIntegrable (fun φ ↦ (1 - z ^ 2) * (d₁G (z, φ) - M₁ z) ^ 2)
        volume (-Real.pi) Real.pi := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
      have : IsFiniteMeasure (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := ⟨by
        rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      exact Integrable.of_bound
        (((hm_d₁.comp (measurable_const.prodMk measurable_id)).sub measurable_const).pow_const
          2 |>.const_mul _).aestronglyMeasurable
        ((2 * L_δ) ^ 2) (Eventually.of_forall fun φ ↦ by
          have h1 := (hd_bdd (z, φ) ⟨hIcc_sub_Ioo hz_Icc, trivial⟩).1
          have h2 := hM₁_bdd z hz_Icc
          have hd_le : |d₁G (z, φ) - M₁ z| ≤ 2 * L_δ := (abs_sub _ _).trans (by linarith)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h1mz_pos.le (sq_nonneg _))]
          calc (1 - z ^ 2) * (d₁G (z, φ) - M₁ z) ^ 2
              ≤ 1 * |d₁G (z, φ) - M₁ z| ^ 2 :=
                mul_le_mul (by nlinarith) (by rw [sq_abs]) (sq_nonneg _) zero_le_one
            _ ≤ (2 * L_δ) ^ 2 := by
                rw [one_mul]; exact pow_le_pow_left₀ (abs_nonneg _) hd_le 2)
    have hi_r : IntervalIntegrable (fun φ ↦ (G (z, φ) - m z) ^ 2 / (1 - z ^ 2))
        volume (-Real.pi) Real.pi :=
      (((hG_cont.comp (continuous_const.prodMk continuous_id)).sub continuous_const).pow 2
        |>.div_const _).intervalIntegrable _ _
    have hi_d2 : IntervalIntegrable (fun φ ↦ (d₂G (z, φ)) ^ 2 / (1 - z ^ 2))
        volume (-Real.pi) Real.pi := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
      exact ((memLp_two_iff_integrable_sq_norm hf'_L2.aestronglyMeasurable).mp hf'_L2 |>.congr
        (Eventually.of_forall fun φ ↦ by simp [Real.norm_eq_abs, sq_abs])).div_const _
    rw [intervalIntegral.integral_add hi_a hi_r, intervalIntegral.integral_add hi_a hi_d2,
      intervalIntegral.integral_div, intervalIntegral.integral_div]
    linarith [div_le_div_of_nonneg_right hw h1mz_pos.le]
  have hz_int1 : IntervalIntegrable
      (fun z ↦ ∫ φ in (-Real.pi)..Real.pi,
        ((1 - z ^ 2) * (d₁G (z, φ) - M₁ z) ^ 2 + (G (z, φ) - m z) ^ 2 / (1 - z ^ 2)))
      volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    have hint_p : Integrable
        (fun w : ℝ × ℝ ↦ (1 - w.1 ^ 2) * (d₁G w - M₁ w.1) ^ 2 +
          (G w - m w.1) ^ 2 / (1 - w.1 ^ 2))
        ((volume.restrict (Set.Ioc a b)).prod
          (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
      rw [hu_eq] at hint_rhs_Q
      change Integrable _
        (volume.restrict (Set.Ioc a b ×ˢ Set.Ioc (-Real.pi) Real.pi)) at hint_rhs_Q
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hint_p.integral_prod_left.congr (Eventually.of_forall fun z ↦ by
      dsimp only; rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])])
  have hint_e_Q : IntegrableOn
      (fun w : ℝ × ℝ ↦ (1 - w.1 ^ 2) * (d₁G w - M₁ w.1) ^ 2 +
        (d₂G w) ^ 2 / (1 - w.1 ^ 2)) Q_oc volume := by
    refine hint_on_Q
      (((measurable_const.sub (measurable_fst.pow_const 2)).mul
        ((hm_d₁.sub (hm_M₁.comp measurable_fst)).pow_const 2)).add
        ((hm_d₂.pow_const 2).div (measurable_const.sub (measurable_fst.pow_const 2))))
      (B := (2 * L_δ) ^ 2 + L_δ ^ 2 / δ) fun w hw ↦ ?_
    have hz_Icc := Set.Ioc_subset_Icc_self hw.1
    have h1mz_ge : δ ≤ 1 - w.1 ^ 2 := by dsimp [a, b] at hz_Icc; nlinarith [hz_Icc.1, hz_Icc.2]
    rw [abs_of_nonneg (add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
      (div_nonneg (sq_nonneg _) (by linarith)))]
    have hd1_le : |d₁G w - M₁ w.1| ≤ 2 * L_δ :=
      (abs_sub _ _).trans (by linarith [(hd_bdd w (hQ_sub_S hw)).1, hM₁_bdd w.1 hz_Icc])
    have hd2_le := (hd_bdd w (hQ_sub_S hw)).2
    have ht1 : (1 - w.1 ^ 2) * (d₁G w - M₁ w.1) ^ 2 ≤ (2 * L_δ) ^ 2 := by
      calc (1 - w.1 ^ 2) * (d₁G w - M₁ w.1) ^ 2
          ≤ 1 * |d₁G w - M₁ w.1| ^ 2 :=
            mul_le_mul (by nlinarith) (by rw [sq_abs]) (sq_nonneg _) zero_le_one
        _ ≤ (2 * L_δ) ^ 2 := by rw [one_mul]; exact pow_le_pow_left₀ (abs_nonneg _) hd1_le 2
    have ht2 : (d₂G w) ^ 2 / (1 - w.1 ^ 2) ≤ L_δ ^ 2 / δ := by
      refine div_le_div₀ (sq_nonneg L_δ) ?_ hδ0 h1mz_ge
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd2_le 2
    linarith
  have hz_int2 : IntervalIntegrable
      (fun z ↦ ∫ φ in (-Real.pi)..Real.pi,
        ((1 - z ^ 2) * (d₁G (z, φ) - M₁ z) ^ 2 + (d₂G (z, φ)) ^ 2 / (1 - z ^ 2)))
      volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    have hint_p : Integrable
        (fun w : ℝ × ℝ ↦ (1 - w.1 ^ 2) * (d₁G w - M₁ w.1) ^ 2 +
          (d₂G w) ^ 2 / (1 - w.1 ^ 2))
        ((volume.restrict (Set.Ioc a b)).prod
          (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
      change Integrable _
        (volume.restrict (Set.Ioc a b ×ˢ Set.Ioc (-Real.pi) Real.pi)) at hint_e_Q
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hint_p.integral_prod_left.congr (Eventually.of_forall fun z ↦ by
      dsimp only; rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])])
  have hz_le := intervalIntegral.integral_mono_ae_restrict hab.le hz_int1 hz_int2
    ((ae_restrict_iff' measurableSet_Icc).mpr hwirt_ae)
  dsimp only [a, b] at *
  linarith

/-- **2D Cylindrical Spherical Poincaré Inequality** (`λ_1(S^2) ≥ 2`):
for any continuous function `G : ℝ × ℝ → ℝ` with
`|G w₁ - G w₂| ≤ C_lip * ‖cylUnitVec w₁ - cylUnitVec w₂‖` whose spherical gradient density
`E_sph(w) := (1 - w.1^2) (∂_z G)^2 + (∂_φ G)^2 / (1 - w.1^2)` is integrable on `cylDomain`,
setting `Ḡ := (4 * Real.pi)⁻¹ * ∫ w in cylDomain, G w ∂volume`, we have
`2 * ∫ w in cylDomain, (G w - Ḡ)^2 ∂volume ≤ ∫ w in cylDomain, E_sph w ∂volume`. -/
private theorem cylDomain_spherical_poincare {G : ℝ × ℝ → ℝ} (hG_cont : Continuous G)
    {C_lip : ℝ} (hC_nn : 0 ≤ C_lip)
    (hG_cyl : ∀ w₁ w₂ : ℝ × ℝ, |G w₁ - G w₂| ≤ C_lip * ‖cylUnitVec w₁ - cylUnitVec w₂‖)
    (hE_int : IntegrableOn
      (fun w : ℝ × ℝ ↦
        (1 - w.1 ^ 2) * (fderiv ℝ G w (1, 0)) ^ 2 +
          (fderiv ℝ G w (0, 1)) ^ 2 / (1 - w.1 ^ 2))
      cylDomain volume) :
    let G_bar := (4 * Real.pi)⁻¹ * ∫ w in cylDomain, G w ∂volume
    2 * ∫ w in cylDomain, (G w - G_bar) ^ 2 ∂volume ≤
      ∫ w in cylDomain,
        ((1 - w.1 ^ 2) * (fderiv ℝ G w (1, 0)) ^ 2 +
          (fderiv ℝ G w (0, 1)) ^ 2 / (1 - w.1 ^ 2)) ∂volume := by
  intro G_bar
  set d₁G : ℝ × ℝ → ℝ := fun w ↦ fderiv ℝ G w (1, 0)
  set d₂G : ℝ × ℝ → ℝ := fun w ↦ fderiv ℝ G w (0, 1)
  set E_sph : ℝ × ℝ → ℝ := fun w ↦ (1 - w.1 ^ 2) * (d₁G w) ^ 2 + (d₂G w) ^ 2 / (1 - w.1 ^ 2)
  have hm_d₁ : Measurable d₁G :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.measurable.comp
      (measurable_fderiv ℝ G)
  have hm_d₂ : Measurable d₂G :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.measurable.comp
      (measurable_fderiv ℝ G)
  obtain ⟨hper_u, hpole_u, hstrip_u⟩ := cylUnitVec_lipschitz_and_pole_bounds
  have hG_per : ∀ z : ℝ, G (z, -Real.pi) = G (z, Real.pi) := fun z ↦ by
    have h := hG_cyl (z, -Real.pi) (z, Real.pi)
    rw [hper_u z, sub_self, norm_zero, mul_zero] at h
    exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
  -- Azimuthal mean `m(z)` and derivative mean `M₁(z)`:
  let m : ℝ → ℝ := fun z ↦ (2 * Real.pi)⁻¹ * ∫ φ in (-Real.pi)..Real.pi, G (z, φ)
  let M₁ : ℝ → ℝ := fun z ↦ (2 * Real.pi)⁻¹ * ∫ φ in (-Real.pi)..Real.pi, d₁G (z, φ)
  -- Fixed Lipschitz constant of `m` on `[-1/2, 1/2]` (`δ₀ = 1/2`):
  set L_mid : ℝ := C_lip * (4 / Real.sqrt ((1 / 2 : ℝ) / 2) + 4)
  have hL_mid_nn : 0 ≤ L_mid := by dsimp [L_mid]; positivity
  have hm_mid_lip : ∀ z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), |m z - m 0| ≤ L_mid * |z| := by
    intro z hz
    have hS_half := hstrip_u (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
    have hpt_φ : ∀ φ : ℝ, |G (z, φ) - G (0, φ)| ≤ L_mid * |z| := fun φ ↦ by
      have hz_mem : (z, φ) ∈ Set.Ioo (-1 + (1 / 2 : ℝ) / 2) (1 - (1 / 2 : ℝ) / 2) ×ˢ Set.univ :=
        ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, trivial⟩
      have h0_mem : ((0 : ℝ), φ) ∈
          Set.Ioo (-1 + (1 / 2 : ℝ) / 2) (1 - (1 / 2 : ℝ) / 2) ×ˢ Set.univ :=
        ⟨⟨by norm_num, by norm_num⟩, trivial⟩
      have h1 := hS_half.dist_le_mul (z, φ) hz_mem (0, φ) h0_mem
      rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at h1
      have hd_eq : dist (z, φ) (0, φ) = |z| := by simp [Prod.dist_eq]
      rw [hd_eq] at h1
      exact (hG_cyl (z, φ) (0, φ)).trans
        ((mul_le_mul_of_nonneg_left h1 hC_nn).trans_eq (by dsimp [L_mid]; ring))
    have hint1 : IntervalIntegrable (fun φ ↦ G (z, φ)) volume (-Real.pi) Real.pi :=
      (hG_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hint0 : IntervalIntegrable (fun φ ↦ G (0, φ)) volume (-Real.pi) Real.pi :=
      (hG_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hsub_m : m z - m 0 =
        (2 * Real.pi)⁻¹ * ∫ φ in (-Real.pi)..Real.pi, (G (z, φ) - G (0, φ)) := by
      dsimp only [m]
      rw [← mul_sub, intervalIntegral.integral_sub hint1 hint0]
    rw [hsub_m, abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
    have habs_int : |∫ φ in (-Real.pi)..Real.pi, (G (z, φ) - G (0, φ))| ≤
        2 * Real.pi * (L_mid * |z|) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := L_mid * |z|)
        (a := -Real.pi) (b := Real.pi) (f := fun φ ↦ G (z, φ) - G (0, φ))
        fun φ _ ↦ by rw [Real.norm_eq_abs]; exact hpt_φ φ
      have hlen : |Real.pi - -Real.pi| = 2 * Real.pi := by
        rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, abs_of_pos Real.two_pi_pos]
      rw [Real.norm_eq_abs, hlen, mul_comm] at h1
      exact h1
    calc (2 * Real.pi)⁻¹ * |∫ φ in (-Real.pi)..Real.pi, (G (z, φ) - G (0, φ))|
        ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (L_mid * |z|)) :=
          mul_le_mul_of_nonneg_left habs_int (inv_nonneg.mpr Real.two_pi_pos.le)
      _ = L_mid * |z| := inv_mul_cancel_left₀ Real.two_pi_pos.ne' _
  -- Step 1: Uniform interior estimate on `Q_δ° := Ioo (-1 + δ) (1 - δ) ×ˢ Ioo (-π) π` for
  -- every `δ ∈ (0, 1 / 4]`:
  let C_err : ℝ := 32 * Real.pi * C_lip ^ 2 + 12 * Real.pi * L_mid ^ 2
  have h_interior : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 4 →
      2 * ∫ w in Set.Ioo (-1 + δ) (1 - δ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          (G w - m 0) ^ 2 ∂volume ≤
        (∫ w in cylDomain, E_sph w ∂volume) + C_err * δ := by
    intro δ hδ0 hδ1
    set a := -1 + δ
    set b := 1 - δ
    have hab : a < b := by dsimp [a, b]; linarith
    let S_δ : Set (ℝ × ℝ) := Set.Ioo (-1 + δ / 2) (1 - δ / 2) ×ˢ Set.univ
    have hS_open : IsOpen S_δ := isOpen_Ioo.prod isOpen_univ
    set L_δ : ℝ := C_lip * (4 / Real.sqrt (δ / 2) + 4)
    have hLδ_nn : 0 ≤ L_δ := by dsimp [L_δ]; positivity
    have hG_lipS : LipschitzOnWith L_δ.toNNReal G S_δ := by
      refine LipschitzOnWith.of_dist_le_mul fun w₁ hw₁ w₂ hw₂ ↦ ?_
      rw [Real.coe_toNNReal _ hLδ_nn, Real.dist_eq]
      have hu_lip := (hstrip_u hδ0 (by linarith)).dist_le_mul w₁ hw₁ w₂ hw₂
      rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)] at hu_lip
      exact (hG_cyl w₁ w₂).trans
        ((mul_le_mul_of_nonneg_left hu_lip hC_nn).trans_eq (by dsimp [L_δ]; ring))
    have hd_bdd : ∀ w ∈ S_δ, |d₁G w| ≤ L_δ ∧ |d₂G w| ≤ L_δ := fun w hw ↦ by
      have hfn := norm_fderiv_le_of_lipschitzOnWith hS_open hG_lipS hw
      rw [Real.coe_toNNReal _ hLδ_nn] at hfn
      have h10 : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      have h01 : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      refine ⟨?_, ?_⟩
      · calc |d₁G w| = ‖fderiv ℝ G w (1, 0)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ G w‖ * ‖((1 : ℝ), (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ L_δ := by rw [h10, mul_one]; exact hfn
      · calc |d₂G w| = ‖fderiv ℝ G w (0, 1)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ G w‖ * ‖((0 : ℝ), (1 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ L_δ := by rw [h01, mul_one]; exact hfn
    -- Rademacher + Tonelli slice differentiability on `S_δ`:
    have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
      rw [Measure.volume_eq_prod]; infer_instance
    have hae_S : ∀ᵐ w ∂(volume : Measure (ℝ × ℝ)), w ∈ S_δ → DifferentiableAt ℝ G w :=
      (hG_lipS.locallyLipschitzOn).ae_differentiableAt_of_mem hS_open
    obtain ⟨E_bad, hE_sub, hE_meas, hE_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hae_S)
    have hE_prod_null : (volume.prod volume : Measure (ℝ × ℝ)) E_bad = 0 := by
      rwa [← Measure.volume_eq_prod]
    have hl_z : ∫⁻ z, (∫⁻ φ, E_bad.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, φ) ∂volume) ∂volume = 0 := by
      rw [← lintegral_prod _ (measurable_const.indicator hE_meas).aemeasurable,
        lintegral_indicator hE_meas, setLIntegral_one, hE_prod_null]
    have hl_φ : ∫⁻ φ, (∫⁻ z, E_bad.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, φ) ∂volume) ∂volume = 0 := by
      rw [← lintegral_prod_symm _ (measurable_const.indicator hE_meas).aemeasurable,
        lintegral_indicator hE_meas, setLIntegral_one, hE_prod_null]
    have hae_z_φ : ∀ᵐ z ∂volume, ∀ᵐ φ ∂volume, (z, φ) ∈ S_δ → DifferentiableAt ℝ G (z, φ) := by
      have hm_inner : Measurable (fun z ↦
          ∫⁻ φ, E_bad.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, φ) ∂volume) :=
        (measurable_const.indicator hE_meas).lintegral_prod_right'
      filter_upwards [(lintegral_eq_zero_iff hm_inner).mp hl_z] with z hz
      have hm_φ : Measurable (fun φ ↦ E_bad.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, φ)) :=
        (measurable_const.indicator hE_meas).comp (measurable_const.prodMk measurable_id)
      filter_upwards [(lintegral_eq_zero_iff hm_φ).mp hz] with φ hφ hmem
      by_contra hnd
      have hin : (z, φ) ∈ E_bad := hE_sub (by simp [hmem, hnd])
      simp [hin] at hφ
    have hae_φ_z : ∀ᵐ φ ∂volume, ∀ᵐ z ∂volume, (z, φ) ∈ S_δ → DifferentiableAt ℝ G (z, φ) := by
      have hm_inner : Measurable (fun φ ↦
          ∫⁻ z, E_bad.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, φ) ∂volume) :=
        (measurable_const.indicator hE_meas).lintegral_prod_left'
      filter_upwards [(lintegral_eq_zero_iff hm_inner).mp hl_φ] with φ hφ
      have hm_z : Measurable (fun z ↦ E_bad.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, φ)) :=
        (measurable_const.indicator hE_meas).comp (measurable_id.prodMk measurable_const)
      filter_upwards [(lintegral_eq_zero_iff hm_z).mp hφ] with z hz hmem
      by_contra hnd
      have hin : (z, φ) ∈ E_bad := hE_sub (by simp [hmem, hnd])
      simp [hin] at hz
    have hIcc_sub_Ioo : Set.Icc a b ⊆ Set.Ioo (-1 + δ / 2) (1 - δ / 2) := fun z hz ↦
      ⟨by dsimp [a] at hz; linarith [hz.1], by dsimp [b] at hz; linarith [hz.2]⟩
    -- Lipschitz & AC of `m` on `[a, b]` and `HasDerivAt m (M₁ z) z` for a.e. `z ∈ uIoc a b`:
    have hm_lip : LipschitzOnWith L_δ.toNNReal m (uIcc a b) := by
      rw [uIcc_of_le hab.le]
      refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
      rw [Real.coe_toNNReal _ hLδ_nn, Real.dist_eq, Real.dist_eq]
      have hint1 : IntervalIntegrable (fun φ ↦ G (z₁, φ)) volume (-Real.pi) Real.pi :=
        (hG_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      have hint2 : IntervalIntegrable (fun φ ↦ G (z₂, φ)) volume (-Real.pi) Real.pi :=
        (hG_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      have hsub_m : m z₁ - m z₂ =
          (2 * Real.pi)⁻¹ * ∫ φ in (-Real.pi)..Real.pi, (G (z₁, φ) - G (z₂, φ)) := by
        dsimp only [m]; rw [← mul_sub, intervalIntegral.integral_sub hint1 hint2]
      rw [hsub_m, abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
      have habs_int : |∫ φ in (-Real.pi)..Real.pi, (G (z₁, φ) - G (z₂, φ))| ≤
          2 * Real.pi * (L_δ * |z₁ - z₂|) := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := L_δ * |z₁ - z₂|)
          (a := -Real.pi) (b := Real.pi) (f := fun φ ↦ G (z₁, φ) - G (z₂, φ)) fun φ _ ↦ by
          rw [Real.norm_eq_abs]
          have h2 := hG_lipS.dist_le_mul (z₁, φ) ⟨hIcc_sub_Ioo hz₁, trivial⟩
            (z₂, φ) ⟨hIcc_sub_Ioo hz₂, trivial⟩
          simpa [Real.dist_eq, Prod.dist_eq, Real.coe_toNNReal _ hLδ_nn] using h2
        have hlen : |Real.pi - -Real.pi| = 2 * Real.pi := by
          rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, abs_of_pos Real.two_pi_pos]
        rw [Real.norm_eq_abs, hlen, mul_comm] at h1
        exact h1
      calc (2 * Real.pi)⁻¹ * |∫ φ in (-Real.pi)..Real.pi, (G (z₁, φ) - G (z₂, φ))|
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (L_δ * |z₁ - z₂|)) :=
            mul_le_mul_of_nonneg_left habs_int (inv_nonneg.mpr Real.two_pi_pos.le)
        _ = L_δ * |z₁ - z₂| := inv_mul_cancel_left₀ Real.two_pi_pos.ne' _
    have hm_ac : AbsolutelyContinuousOnInterval m a b := hm_lip.absolutelyContinuousOnInterval
    have hm_der : ∀ᵐ z ∂volume, z ∈ uIoc a b → HasDerivAt m (M₁ z) z := by
      filter_upwards [hm_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc, hae_z_φ]
        with z hz_diff hz_ae hmem
      have hdm : HasDerivAt m (deriv m z) z := (hz_diff (uIoc_subset_uIcc hmem)).hasDerivAt
      rw [uIoc_of_le hab.le] at hmem
      have hz_Icc : z ∈ Set.Icc a b := Set.Ioc_subset_Icc_self hmem
      -- Choose `N₀` with `((N₀ : ℝ) + 1)⁻¹ < δ / 2` so `z + t_n ∈ Ioo (-1 + δ/2) (1 - δ/2)`:
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / δ)
      let t_seq : ℕ → ℝ := fun n ↦ ((n + N₀ : ℕ) + 1 : ℝ)⁻¹
      have ht_pos : ∀ n, 0 < t_seq n := fun n ↦ by dsimp [t_seq]; positivity
      have ht_lt : ∀ n, t_seq n < δ / 2 := fun n ↦ by
        dsimp only [t_seq]
        have hgt : 2 / δ < ((n + N₀ : ℕ) + 1 : ℝ) := by
          have : (N₀ : ℝ) ≤ (n + N₀ : ℕ) := by exact_mod_cast Nat.le_add_left N₀ n
          linarith
        rw [inv_eq_one_div, div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hδ0).mp hgt
        linarith
      have ht0 : Tendsto t_seq atTop (𝓝 0) := by
        have hbase : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.congr fun _ ↦ one_div _
        exact hbase.comp (tendsto_add_atTop_nat N₀)
      have hlim_m := tendsto_forward_diff_of_hasDerivAt hdm ht_pos ht0
      -- Apply Dominated Convergence to `q_n(φ) := (G(z + t_seq n, φ) - G(z, φ)) / t_seq n`:
      let μ_φ := (volume : Measure ℝ).restrict (Set.Ioc (-Real.pi) Real.pi)
      have : IsFiniteMeasure μ_φ := ⟨by
        rw [Measure.restrict_apply_univ, Real.volume_Ioc]
        exact ENNReal.ofReal_lt_top⟩
      let q_n : ℕ → ℝ → ℝ := fun n φ ↦ (G (z + t_seq n, φ) - G (z, φ)) / t_seq n
      have hq_meas : ∀ n, AEStronglyMeasurable (q_n n) μ_φ := fun n ↦ by
        have hc : Continuous (q_n n) :=
          ((hG_cont.comp (continuous_const.prodMk continuous_id)).sub
            (hG_cont.comp (continuous_const.prodMk continuous_id))).div_const _
        exact hc.aestronglyMeasurable
      have hq_bdd : ∀ n, ∀ᵐ φ ∂μ_φ, ‖q_n n φ‖ ≤ L_δ := fun n ↦ Eventually.of_forall fun φ ↦ by
        dsimp only [q_n]
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (ht_pos n), div_le_iff₀ (ht_pos n)]
        have hz_n : (z + t_seq n, φ) ∈ S_δ :=
          ⟨⟨by dsimp [a] at hz_Icc; linarith [hz_Icc.1, ht_pos n],
            by dsimp [b] at hz_Icc; linarith [hz_Icc.2, ht_lt n]⟩, trivial⟩
        have h1 := hG_lipS.dist_le_mul (z + t_seq n, φ) hz_n (z, φ) ⟨hIcc_sub_Ioo hz_Icc, trivial⟩
        have hd_t : dist (z + t_seq n, φ) (z, φ) = t_seq n := by
          simp [Prod.dist_eq, abs_of_pos (ht_pos n), (ht_pos n).le]
        rw [Real.dist_eq, Real.coe_toNNReal _ hLδ_nn, hd_t] at h1
        linarith
      have hq_lim : ∀ᵐ φ ∂μ_φ, Tendsto (fun n ↦ q_n n φ) atTop (𝓝 (d₁G (z, φ))) := by
        refine ae_restrict_of_ae (hz_ae.mono fun φ hφ ↦ ?_)
        have hd_slice : HasDerivAt (fun s : ℝ ↦ G (s, φ)) (d₁G (z, φ)) z :=
          (hφ ⟨hIcc_sub_Ioo hz_Icc, trivial⟩).hasFDerivAt.comp_hasDerivAt z
            ((hasDerivAt_id z).prodMk (hasDerivAt_const z φ))
        exact tendsto_forward_diff_of_hasDerivAt hd_slice ht_pos ht0
      have hint_lim := tendsto_integral_of_dominated_convergence (fun _ ↦ L_δ) hq_meas
        (integrable_const L_δ) hq_bdd hq_lim
      have hq_eq_m : ∀ n, (2 * Real.pi)⁻¹ * ∫ φ, q_n n φ ∂μ_φ =
          (m (z + t_seq n) - m z) / t_seq n := fun n ↦ by
        have hle_pi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
        have hi1 : IntervalIntegrable (fun φ ↦ G (z + t_seq n, φ)) volume (-Real.pi) Real.pi :=
          (hG_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun φ ↦ G (z, φ)) volume (-Real.pi) Real.pi :=
          (hG_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
        change (2 * Real.pi)⁻¹ * ∫ φ in Set.Ioc (-Real.pi) Real.pi, q_n n φ ∂volume = _
        rw [← intervalIntegral.integral_of_le hle_pi]
        dsimp only [q_n, m]
        rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hi1 hi2]
        ring
      have hM₁_eq : (2 * Real.pi)⁻¹ * ∫ φ, d₁G (z, φ) ∂μ_φ = M₁ z := by
        rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
      have hlim_M₁ : Tendsto (fun n ↦ (m (z + t_seq n) - m z) / t_seq n) atTop (𝓝 (M₁ z)) := by
        simpa only [hq_eq_m, hM₁_eq] using hint_lim.const_mul (2 * Real.pi)⁻¹
      rwa [tendsto_nhds_unique hlim_m hlim_M₁] at hdm
    -- Integrability of bounded measurable functions on `Q_δ° := Ioc a b ×ˢ Ioc (-π) π`:
    let Q_oc : Set (ℝ × ℝ) := Set.Ioc a b ×ˢ Set.Ioc (-Real.pi) Real.pi
    have hQ_sub_S : Q_oc ⊆ S_δ := fun w hw ↦
      ⟨hIcc_sub_Ioo (Set.Ioc_subset_Icc_self hw.1), trivial⟩
    have hQ_meas : MeasurableSet Q_oc := measurableSet_Ioc.prod measurableSet_Ioc
    have hQ_fin : (volume : Measure (ℝ × ℝ)) Q_oc < ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hint_on_Q : ∀ {H : ℝ × ℝ → ℝ} (hmH : Measurable H) {B : ℝ}
        (hB : ∀ w ∈ Q_oc, |H w| ≤ B), IntegrableOn H Q_oc volume := by
      intro H hmH B hB
      have : IsFiniteMeasure (volume.restrict Q_oc) := ⟨by
        rw [Measure.restrict_apply_univ]; exact hQ_fin⟩
      refine Integrable.of_bound hmH.aestronglyMeasurable B ?_
      rw [ae_restrict_iff' hQ_meas]
      exact Eventually.of_forall fun w hw ↦ by rw [Real.norm_eq_abs]; exact hB w hw
    have hm_M₁ : Measurable M₁ := by
      have hfn : M₁ = fun z ↦ (2 * Real.pi)⁻¹ *
          ∫ φ, d₁G (z, φ) ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
        funext fun z ↦ by
          dsimp only [M₁]
          rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      rw [hfn]
      exact (hm_d₁.stronglyMeasurable.integral_prod_right'.measurable).const_mul _
    have hM₁_bdd : ∀ z ∈ Set.Icc a b, |M₁ z| ≤ L_δ := fun z hz ↦ by
      dsimp only [M₁]
      rw [abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
      have habs : |∫ φ in (-Real.pi)..Real.pi, d₁G (z, φ)| ≤ 2 * Real.pi * L_δ := by
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := L_δ)
          (a := -Real.pi) (b := Real.pi) (f := fun φ ↦ d₁G (z, φ)) fun φ _ ↦ by
          rw [Real.norm_eq_abs]; exact (hd_bdd (z, φ) ⟨hIcc_sub_Ioo hz, trivial⟩).1
        have hlen : |Real.pi - -Real.pi| = 2 * Real.pi := by
          rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, abs_of_pos Real.two_pi_pos]
        rw [Real.norm_eq_abs, hlen, mul_comm] at h1
        exact h1
      calc (2 * Real.pi)⁻¹ * |∫ φ in (-Real.pi)..Real.pi, d₁G (z, φ)|
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * L_δ) :=
            mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr Real.two_pi_pos.le)
        _ = L_δ := inv_mul_cancel_left₀ Real.two_pi_pos.ne' _
    have hm_m : Measurable m := by
      have hfn : m = fun z ↦ (2 * Real.pi)⁻¹ *
          ∫ φ, G (z, φ) ∂(volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
        funext fun z ↦ by
          dsimp only [m]
          rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      rw [hfn]
      exact (hG_cont.measurable.stronglyMeasurable.integral_prod_right'.measurable).const_mul _
    -- Pole oscillation bound `|G(±(1 - δ), φ) - m(±(1 - δ))| ≤ 2 * C_lip * √(2 * δ)`:
    have hpole_r : ∀ z ∈ ({a, b} : Set ℝ), ∀ φ : ℝ,
        (G (z, φ) - m z) ^ 2 ≤ 8 * C_lip ^ 2 * δ := by
      intro z hz φ
      have hz_Icc : z ∈ Set.Icc (-1 : ℝ) 1 := by
        rcases hz with rfl | rfl <;> refine ⟨by dsimp [a, b]; linarith, by dsimp [a, b]; linarith⟩
      have h1mz_le : 1 - z ^ 2 ≤ 2 * δ := by
        rcases hz with rfl | rfl <;> { dsimp [a, b]; nlinarith }
      have hosc : ∀ ψ : ℝ, |G (z, φ) - G (z, ψ)| ≤ 2 * C_lip * Real.sqrt (2 * δ) := fun ψ ↦ by
        calc |G (z, φ) - G (z, ψ)|
            ≤ C_lip * ‖cylUnitVec (z, φ) - cylUnitVec (z, ψ)‖ := hG_cyl _ _
          _ ≤ C_lip * (2 * Real.sqrt (1 - z ^ 2)) :=
              mul_le_mul_of_nonneg_left (hpole_u hz_Icc φ ψ) hC_nn
          _ ≤ 2 * C_lip * Real.sqrt (2 * δ) := by
              have hs := Real.sqrt_le_sqrt h1mz_le
              linarith [mul_le_mul_of_nonneg_left hs hC_nn]
      have hint_G : IntervalIntegrable (fun ψ ↦ G (z, ψ)) volume (-Real.pi) Real.pi :=
        (hG_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      have hdiff_m : G (z, φ) - m z =
          (2 * Real.pi)⁻¹ * ∫ ψ in (-Real.pi)..Real.pi, (G (z, φ) - G (z, ψ)) := by
        dsimp only [m]
        rw [intervalIntegral.integral_sub intervalIntegrable_const hint_G,
          intervalIntegral.integral_const, smul_eq_mul,
          show Real.pi - -Real.pi = 2 * Real.pi by ring]
        field_simp [Real.two_pi_pos.ne']
      have habs_le : |G (z, φ) - m z| ≤ 2 * C_lip * Real.sqrt (2 * δ) := by
        rw [hdiff_m, abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
        have habs_i : |∫ ψ in (-Real.pi)..Real.pi, (G (z, φ) - G (z, ψ))| ≤
            2 * Real.pi * (2 * C_lip * Real.sqrt (2 * δ)) := by
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
            (C := 2 * C_lip * Real.sqrt (2 * δ))
            (a := -Real.pi) (b := Real.pi) (f := fun ψ ↦ G (z, φ) - G (z, ψ)) fun ψ _ ↦ by
            rw [Real.norm_eq_abs]; exact hosc ψ
          have hlen : |Real.pi - -Real.pi| = 2 * Real.pi := by
            rw [show Real.pi - -Real.pi = 2 * Real.pi by ring, abs_of_pos Real.two_pi_pos]
          rw [Real.norm_eq_abs, hlen, mul_comm] at h1
          exact h1
        calc (2 * Real.pi)⁻¹ * |∫ ψ in (-Real.pi)..Real.pi, (G (z, φ) - G (z, ψ))|
            ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (2 * C_lip * Real.sqrt (2 * δ))) :=
              mul_le_mul_of_nonneg_left habs_i (inv_nonneg.mpr Real.two_pi_pos.le)
          _ = 2 * C_lip * Real.sqrt (2 * δ) := inv_mul_cancel_left₀ Real.two_pi_pos.ne' _
      calc (G (z, φ) - m z) ^ 2 = |G (z, φ) - m z| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * C_lip * Real.sqrt (2 * δ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
        _ = 4 * C_lip ^ 2 * Real.sqrt (2 * δ) ^ 2 := by ring
        _ = 8 * C_lip ^ 2 * δ := by rw [Real.sq_sqrt (by positivity)]; ring
    -- Step 1A: Non-zonal integral bound over `(-π)..π` and `a..b`:
    have h_nonzonal_2d :
        2 * ∫ z in a..b, (∫ φ in (-Real.pi)..Real.pi, (G (z, φ) - m z) ^ 2) ≤
          (∫ z in a..b, ∫ φ in (-Real.pi)..Real.pi,
            ((1 - z ^ 2) * (d₁G (z, φ) - M₁ z) ^ 2 + (d₂G (z, φ)) ^ 2 / (1 - z ^ 2))) +
            32 * Real.pi * C_lip ^ 2 * δ :=
      cylDomain_nonzonal_poincare_2d hG_cont hC_nn hG_cyl hG_per (fun _ ↦ rfl)
        hm_d₁ hm_d₂ hm_m hm_M₁ hδ0 hδ1 hLδ_nn hG_lipS hd_bdd (fun _ ↦ rfl) (fun _ ↦ rfl)
        hae_z_φ hae_φ_z hm_ac hm_der hM₁_bdd hpole_r
    -- Step 1B: Zonal bound `2 * ∫_a^b (m z - m 0)^2 ≤ ∫_a^b (1 - z^2) (M₁ z)^2 + 6 L_mid^2 δ`:
    have hM₁_sq_ii : IntervalIntegrable (fun z ↦ (M₁ z) ^ 2) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
      have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) := ⟨by
        rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      refine Integrable.of_bound (hm_M₁.pow_const 2).aestronglyMeasurable (L_δ ^ 2) ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      exact Eventually.of_forall fun z hz ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM₁_bdd z (Set.Ioc_subset_Icc_self hz)) 2
    have h_zonal_1d :
        2 * ∫ z in a..b, (m z - m 0) ^ 2 ≤
          (∫ z in a..b, (1 - z ^ 2) * (M₁ z) ^ 2) + 6 * L_mid ^ 2 * δ :=
      cylDomain_zonal_poincare_1d hL_mid_nn hm_mid_lip hδ0 hδ1 hLδ_nn hm_lip hm_der hm_M₁ hM₁_bdd
    -- Step 1C: Combine `h_nonzonal_2d` + `2 * Real.pi * h_zonal_1d` via azimuthal orthogonality!
    have horth_var : ∀ z : ℝ,
        ∫ φ in (-Real.pi)..Real.pi, (G (z, φ) - m 0) ^ 2 =
          (∫ φ in (-Real.pi)..Real.pi, (G (z, φ) - m z) ^ 2) +
            2 * Real.pi * (m z - m 0) ^ 2 := fun z ↦ by
      have hiG : IntervalIntegrable (fun φ ↦ G (z, φ)) volume (-Real.pi) Real.pi :=
        (hG_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      have hexp : (fun φ : ℝ ↦ (G (z, φ) - m 0) ^ 2) =
          fun φ ↦ (G (z, φ) - m z) ^ 2 +
            (2 * (m z - m 0) * G (z, φ) + ((m z - m 0) ^ 2 - 2 * (m z - m 0) * m z)) :=
        funext fun _ ↦ by ring
      have hi1 : IntervalIntegrable (fun φ ↦ (G (z, φ) - m z) ^ 2) volume (-Real.pi) Real.pi :=
        (((hG_cont.comp (continuous_const.prodMk continuous_id)).sub continuous_const).pow
          2).intervalIntegrable _ _
      have hi2 : IntervalIntegrable
          (fun φ ↦ 2 * (m z - m 0) * G (z, φ) + ((m z - m 0) ^ 2 - 2 * (m z - m 0) * m z))
          volume (-Real.pi) Real.pi :=
        (hiG.const_mul _).add intervalIntegrable_const
      rw [hexp, intervalIntegral.integral_add hi1 hi2,
        intervalIntegral.integral_add (hiG.const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
        show Real.pi - -Real.pi = 2 * Real.pi by ring]
      have hm_def : ∫ φ in (-Real.pi)..Real.pi, G (z, φ) = 2 * Real.pi * m z := by
        dsimp only [m]; field_simp [Real.two_pi_pos.ne']
      rw [hm_def]
      ring
    have horth_d1 : ∀ z ∈ Set.Icc a b,
        (∫ φ in (-Real.pi)..Real.pi,
            ((1 - z ^ 2) * (d₁G (z, φ) - M₁ z) ^ 2 + (d₂G (z, φ)) ^ 2 / (1 - z ^ 2))) +
          2 * Real.pi * ((1 - z ^ 2) * (M₁ z) ^ 2) =
        ∫ φ in (-Real.pi)..Real.pi, E_sph (z, φ) := fun z hz ↦ by
      have h1mz_pos : 0 < 1 - z ^ 2 := by dsimp [a, b] at hz; nlinarith [hz.1, hz.2]
      have hid1 : IntervalIntegrable (fun φ ↦ d₁G (z, φ)) volume (-Real.pi) Real.pi := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
        have : IsFiniteMeasure (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := ⟨by
          rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        exact Integrable.of_bound
          (hm_d₁.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable L_δ
          (Eventually.of_forall fun φ ↦ by
            rw [Real.norm_eq_abs]; exact (hd_bdd (z, φ) ⟨hIcc_sub_Ioo hz, trivial⟩).1)
      have hid1_sq : IntervalIntegrable (fun φ ↦ (d₁G (z, φ)) ^ 2) volume (-Real.pi) Real.pi := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
        have : IsFiniteMeasure (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := ⟨by
          rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        exact Integrable.of_bound
          ((hm_d₁.comp (measurable_const.prodMk measurable_id)).pow_const 2).aestronglyMeasurable
          (L_δ ^ 2) (Eventually.of_forall fun φ ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (hd_bdd (z, φ) ⟨hIcc_sub_Ioo hz, trivial⟩).1 2)
      have hid2_div : IntervalIntegrable (fun φ ↦ (d₂G (z, φ)) ^ 2 / (1 - z ^ 2))
          volume (-Real.pi) Real.pi := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])]
        have : IsFiniteMeasure (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := ⟨by
          rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
        exact Integrable.of_bound
          (((hm_d₂.comp (measurable_const.prodMk measurable_id)).pow_const 2).div_const
            _).aestronglyMeasurable
          (L_δ ^ 2 / (1 - z ^ 2)) (Eventually.of_forall fun φ ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) h1mz_pos.le)]
            refine div_le_div_of_nonneg_right ?_ h1mz_pos.le
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (hd_bdd (z, φ) ⟨hIcc_sub_Ioo hz, trivial⟩).2 2)
      have hexp : (fun φ : ℝ ↦
            (1 - z ^ 2) * (d₁G (z, φ) - M₁ z) ^ 2 + (d₂G (z, φ)) ^ 2 / (1 - z ^ 2)) =
          fun φ ↦ E_sph (z, φ) +
            ((-2 * (1 - z ^ 2) * M₁ z) * d₁G (z, φ) + (1 - z ^ 2) * (M₁ z) ^ 2) :=
        funext fun _ ↦ by dsimp only [E_sph]; ring
      have hiE : IntervalIntegrable (fun φ ↦ E_sph (z, φ)) volume (-Real.pi) Real.pi :=
        (hid1_sq.const_mul (1 - z ^ 2)).add hid2_div
      have hi_rem : IntervalIntegrable
          (fun φ ↦ (-2 * (1 - z ^ 2) * M₁ z) * d₁G (z, φ) + (1 - z ^ 2) * (M₁ z) ^ 2)
          volume (-Real.pi) Real.pi :=
        (hid1.const_mul _).add intervalIntegrable_const
      rw [hexp, intervalIntegral.integral_add hiE hi_rem,
        intervalIntegral.integral_add (hid1.const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
        show Real.pi - -Real.pi = 2 * Real.pi by ring]
      have hM_def : ∫ φ in (-Real.pi)..Real.pi, d₁G (z, φ) = 2 * Real.pi * M₁ z := by
        dsimp only [M₁]; field_simp [Real.two_pi_pos.ne']
      rw [hM_def]
      ring
    -- Relate the iterated `intervalIntegral`s to `setIntegral` on `Ioo a b ×ˢ Ioo (-π) π`:
    let Q_oo : Set (ℝ × ℝ) := Set.Ioo a b ×ˢ Set.Ioo (-Real.pi) Real.pi
    have hQ_oo_ae : Q_oo =ᵐ[volume] Q_oc := by
      refine ae_eq_set.mpr ⟨measure_mono_null (fun w ⟨hw1, hw2⟩ ↦
        absurd ⟨Set.Ioo_subset_Ioc_self hw1.1, Set.Ioo_subset_Ioc_self hw1.2⟩ hw2)
        measure_empty, ?_⟩
      have hsub_bd : Q_oc \ Q_oo ⊆
          ({b} ×ˢ Set.Ioc (-Real.pi) Real.pi) ∪ (Set.Ioc a b ×ˢ {Real.pi}) := by
        rintro ⟨z, φ⟩ ⟨⟨⟨haz, hzb⟩, ⟨hpi1, hpi2⟩⟩, hnot⟩
        by_cases hzb_eq : z = b
        · exact Or.inl ⟨hzb_eq, ⟨hpi1, hpi2⟩⟩
        · have hφ_eq : φ = Real.pi := by
            by_contra hne
            exact hnot ⟨⟨haz, lt_of_le_of_ne hzb hzb_eq⟩, ⟨hpi1, lt_of_le_of_ne hpi2 hne⟩⟩
          exact Or.inr ⟨⟨haz, hzb⟩, hφ_eq⟩
      refine measure_mono_null hsub_bd (measure_union_null ?_ ?_)
      · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
      · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    have hlhs_eq : ∫ w in Q_oo, (G w - m 0) ^ 2 ∂volume =
        (∫ z in a..b, ∫ φ in (-Real.pi)..Real.pi, (G (z, φ) - m z) ^ 2) +
          2 * Real.pi * ∫ z in a..b, (m z - m 0) ^ 2 := by
      have hint_Gm0 : IntegrableOn (fun w : ℝ × ℝ ↦ (G w - m 0) ^ 2) Q_oc volume :=
        ((hG_cont.sub continuous_const).pow 2).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc) |>.mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rw [setIntegral_congr_set hQ_oo_ae]
      have hint_Gm0_p : IntegrableOn (fun w : ℝ × ℝ ↦ (G w - m 0) ^ 2) Q_oc
          (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
      have hprod := setIntegral_prod (fun w : ℝ × ℝ ↦ (G w - m 0) ^ 2) hint_Gm0_p
      rw [← Measure.volume_eq_prod] at hprod
      rw [hprod]
      simp_rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
        ← intervalIntegral.integral_of_le hab.le, horth_var]
      have hi_tot : IntervalIntegrable
          (fun z ↦ ∫ φ in (-Real.pi)..Real.pi, (G (z, φ) - m 0) ^ 2) volume a b := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
        have hp : Integrable (fun w : ℝ × ℝ ↦ (G w - m 0) ^ 2)
            ((volume.restrict (Set.Ioc a b)).prod
              (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
          change Integrable _ ((volume.prod volume).restrict
            (Set.Ioc a b ×ˢ Set.Ioc (-Real.pi) Real.pi)) at hint_Gm0_p
          rwa [Measure.prod_restrict]
        exact hp.integral_prod_left.congr
          (Eventually.of_forall fun z ↦ by
            dsimp only; rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])])
      have hi_z : IntervalIntegrable (fun z ↦ 2 * Real.pi * (m z - m 0) ^ 2) volume a b :=
        (((hm_ac.continuousOn.sub continuousOn_const).pow 2).intervalIntegrable).const_mul _
      have hi_nz : IntervalIntegrable
          (fun z ↦ ∫ φ in (-Real.pi)..Real.pi, (G (z, φ) - m z) ^ 2) volume a b :=
        (hi_tot.sub hi_z).congr fun z _ ↦ by linarith [horth_var z]
      rw [intervalIntegral.integral_add hi_nz hi_z, intervalIntegral.integral_const_mul]
    have hrhs_le_cyl :
        (∫ z in a..b, ∫ φ in (-Real.pi)..Real.pi,
            ((1 - z ^ 2) * (d₁G (z, φ) - M₁ z) ^ 2 + (d₂G (z, φ)) ^ 2 / (1 - z ^ 2))) +
          2 * Real.pi * (∫ z in a..b, (1 - z ^ 2) * (M₁ z) ^ 2) ≤
        ∫ w in cylDomain, E_sph w ∂volume := by
      have hQoo_sub_cyl : Q_oo ⊆ cylDomain := by
        intro w hw
        dsimp only [Q_oo, a, b] at hw
        exact ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, hw.2⟩
      have hint_EQ : IntegrableOn E_sph Q_oc volume :=
        (hE_int.mono_set hQoo_sub_cyl).congr_set_ae hQ_oo_ae.symm
      have hi_1 : IntervalIntegrable
          (fun z ↦ ∫ φ in (-Real.pi)..Real.pi,
            ((1 - z ^ 2) * (d₁G (z, φ) - M₁ z) ^ 2 + (d₂G (z, φ)) ^ 2 / (1 - z ^ 2)))
          volume a b := by
        -- Reuse boundedness on `Q_oc`:
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
        have hint_e_Q2 : IntegrableOn
            (fun w : ℝ × ℝ ↦ (1 - w.1 ^ 2) * (d₁G w - M₁ w.1) ^ 2 +
              (d₂G w) ^ 2 / (1 - w.1 ^ 2)) Q_oc volume := by
          refine hint_on_Q
            (((measurable_const.sub (measurable_fst.pow_const 2)).mul
              ((hm_d₁.sub (hm_M₁.comp measurable_fst)).pow_const 2)).add
              ((hm_d₂.pow_const 2).div (measurable_const.sub (measurable_fst.pow_const 2))))
            (B := (2 * L_δ) ^ 2 + L_δ ^ 2 / δ) fun w hw ↦ ?_
          have hz_Icc := Set.Ioc_subset_Icc_self hw.1
          have h1mz_ge : δ ≤ 1 - w.1 ^ 2 := by
            dsimp [a, b] at hz_Icc; nlinarith [hz_Icc.1, hz_Icc.2]
          rw [abs_of_nonneg (add_nonneg (mul_nonneg (by linarith) (sq_nonneg _))
            (div_nonneg (sq_nonneg _) (by linarith)))]
          have hd1_le : |d₁G w - M₁ w.1| ≤ 2 * L_δ :=
            (abs_sub _ _).trans (by linarith [(hd_bdd w (hQ_sub_S hw)).1, hM₁_bdd w.1 hz_Icc])
          have hd2_le := (hd_bdd w (hQ_sub_S hw)).2
          have ht1 : (1 - w.1 ^ 2) * (d₁G w - M₁ w.1) ^ 2 ≤ (2 * L_δ) ^ 2 := by
            calc (1 - w.1 ^ 2) * (d₁G w - M₁ w.1) ^ 2
                ≤ 1 * |d₁G w - M₁ w.1| ^ 2 :=
                  mul_le_mul (by nlinarith) (by rw [sq_abs]) (sq_nonneg _) zero_le_one
              _ ≤ (2 * L_δ) ^ 2 := by rw [one_mul]; exact pow_le_pow_left₀ (abs_nonneg _) hd1_le 2
          have ht2 : (d₂G w) ^ 2 / (1 - w.1 ^ 2) ≤ L_δ ^ 2 / δ := by
            refine div_le_div₀ (sq_nonneg L_δ) ?_ hδ0 h1mz_ge
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd2_le 2
          linarith
        have hint_p : Integrable
            (fun w : ℝ × ℝ ↦ (1 - w.1 ^ 2) * (d₁G w - M₁ w.1) ^ 2 +
              (d₂G w) ^ 2 / (1 - w.1 ^ 2))
            ((volume.restrict (Set.Ioc a b)).prod
              (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
          change Integrable _
            (volume.restrict (Set.Ioc a b ×ˢ Set.Ioc (-Real.pi) Real.pi)) at hint_e_Q2
          rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
        exact hint_p.integral_prod_left.congr
          (Eventually.of_forall fun z ↦ by
            dsimp only; rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])])
      have hi_2 : IntervalIntegrable (fun z ↦ 2 * Real.pi * ((1 - z ^ 2) * (M₁ z) ^ 2))
          volume a b :=
        (hM₁_sq_ii.continuousOn_mul (continuousOn_const.sub (continuousOn_id.pow 2))).const_mul _
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi_1 hi_2]
      have hcongr_z : ∫ z in a..b,
            ((∫ φ in (-Real.pi)..Real.pi,
                ((1 - z ^ 2) * (d₁G (z, φ) - M₁ z) ^ 2 + (d₂G (z, φ)) ^ 2 / (1 - z ^ 2))) +
              2 * Real.pi * ((1 - z ^ 2) * (M₁ z) ^ 2)) =
          ∫ z in a..b, ∫ φ in (-Real.pi)..Real.pi, E_sph (z, φ) :=
        intervalIntegral.integral_congr fun z hz ↦
          horth_d1 z (by rwa [uIcc_of_le hab.le] at hz)
      rw [hcongr_z, intervalIntegral.integral_of_le hab.le]
      simp_rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
      have hint_EQ_p : IntegrableOn E_sph Q_oc (volume.prod volume) := by
        rwa [← Measure.volume_eq_prod]
      have hprod := (setIntegral_prod E_sph hint_EQ_p).symm
      rw [← Measure.volume_eq_prod] at hprod
      rw [hprod, ← setIntegral_congr_set hQ_oo_ae]
      exact setIntegral_mono_set hE_int
        ((ae_restrict_iff' measurableSet_cylDomain).mpr
          (Eventually.of_forall fun w hw ↦ add_nonneg
            (mul_nonneg (by nlinarith [hw.1.1, hw.1.2]) (sq_nonneg _))
            (div_nonneg (sq_nonneg _) (by nlinarith [hw.1.1, hw.1.2]))))
        (Eventually.of_forall hQoo_sub_cyl)
    have hmul_z := mul_le_mul_of_nonneg_left h_zonal_1d Real.two_pi_pos.le
    rw [hlhs_eq]
    dsimp only [C_err]
    linarith
  -- Step 2: Exhaust `cylDomain` by `Q_{δ_n}°` at `δ_n := 1 / ((n : ℝ) + 5) → 0⁺`:
  let δ_seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 5)
  have hδ_pos : ∀ n, 0 < δ_seq n := fun n ↦ by dsimp [δ_seq]; positivity
  have hδ_le : ∀ n, δ_seq n ≤ 1 / 4 := fun n ↦ by
    dsimp only [δ_seq]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hδ_lim : Tendsto δ_seq atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact (h1.comp (tendsto_add_atTop_nat 4)).congr fun n ↦ by
      dsimp [δ_seq]; push_cast; ring_nf
  -- Dominated convergence of `(Q_{δ_n}°).indicator (fun w ↦ (G w - m 0)^2)` on `cylDomain`:
  have hGm0_bdd : ∀ w : ℝ × ℝ, |G w| ≤ |G (0, 0)| + 2 * C_lip := fun w ↦ by
    have h1 := hG_cyl w (0, 0)
    have hn : ‖cylUnitVec w - cylUnitVec (0, 0)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_cylUnitVec, norm_cylUnitVec]; norm_num)
    have h2 : |G w - G (0, 0)| ≤ 2 * C_lip := by
      linarith [h1, mul_le_mul_of_nonneg_left hn hC_nn]
    linarith [abs_sub_abs_le_abs_sub (G w) (G (0, 0)), h2]
  set B_sq : ℝ := (|G (0, 0)| + 2 * C_lip + |m 0|) ^ 2
  have : IsFiniteMeasure (volume.restrict cylDomain) := ⟨by
    rw [Measure.restrict_apply_univ, volume_cylDomain]; exact ENNReal.ofReal_lt_top⟩
  let Q_n : ℕ → Set (ℝ × ℝ) := fun n ↦
    Set.Ioo (-1 + δ_seq n) (1 - δ_seq n) ×ˢ Set.Ioo (-Real.pi) Real.pi
  have hQn_meas : ∀ n, MeasurableSet (Q_n n) := fun _ ↦ isOpen_Ioo.prod isOpen_Ioo |>.measurableSet
  have hQn_sub : ∀ n, Q_n n ⊆ cylDomain := fun n w hw ↦
    ⟨⟨by linarith [hw.1.1, hδ_pos n], by linarith [hw.1.2, hδ_pos n]⟩, hw.2⟩
  have hind_lim : Tendsto
      (fun n ↦ ∫ w in cylDomain, (Q_n n).indicator (fun p ↦ (G p - m 0) ^ 2) w ∂volume)
      atTop (𝓝 (∫ w in cylDomain, (G w - m 0) ^ 2 ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B_sq)
      (fun n ↦ (((hG_cont.sub continuous_const).pow 2).measurable.indicator
        (hQn_meas n)).aestronglyMeasurable)
      (integrable_const B_sq)
      (fun n ↦ Eventually.of_forall fun w ↦ ?_)
      ( ?_ )
    · by_cases hw : w ∈ Q_n n
      · rw [Set.indicator_of_mem hw, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (add_le_add (hGm0_bdd w) le_rfl)) 2
      · rw [Set.indicator_of_notMem hw, norm_zero]
        exact sq_nonneg _
    · rw [ae_restrict_iff' measurableSet_cylDomain]
      refine Eventually.of_forall fun w hw ↦ tendsto_const_nhds.congr' ?_
      have hgap : 0 < min (w.1 - (-1)) (1 - w.1) :=
        lt_min (sub_pos.mpr hw.1.1) (sub_pos.mpr hw.1.2)
      filter_upwards [hδ_lim.eventually (Iio_mem_nhds hgap)] with n hn
      have hw_in : w ∈ Q_n n := by
        refine ⟨⟨?_, ?_⟩, hw.2⟩
        · linarith [(lt_min_iff.mp hn).1]
        · linarith [(lt_min_iff.mp hn).2]
      exact (Set.indicator_of_mem hw_in (fun p ↦ (G p - m 0) ^ 2)).symm
  have hind_eq : ∀ n, ∫ w in cylDomain, (Q_n n).indicator (fun p ↦ (G p - m 0) ^ 2) w ∂volume =
      ∫ w in Q_n n, (G w - m 0) ^ 2 ∂volume := fun n ↦ by
    rw [setIntegral_indicator (hQn_meas n), Set.inter_eq_right.mpr (hQn_sub n)]
  simp_rw [hind_eq] at hind_lim
  have hrhs_lim : Tendsto (fun n ↦ (∫ w in cylDomain, E_sph w ∂volume) + C_err * δ_seq n)
      atTop (𝓝 (∫ w in cylDomain, E_sph w ∂volume)) := by
    simpa using tendsto_const_nhds.add (hδ_lim.const_mul C_err)
  have h2_m0 : 2 * ∫ w in cylDomain, (G w - m 0) ^ 2 ∂volume ≤
      ∫ w in cylDomain, E_sph w ∂volume :=
    le_of_tendsto_of_tendsto (hind_lim.const_mul 2) hrhs_lim
      (Eventually.of_forall fun n ↦ h_interior (hδ_pos n) (hδ_le n))
  -- Finally, `∫_{cylDomain} (G w - G_bar)^2 ≤ ∫_{cylDomain} (G w - m 0)^2`:
  have hint_G : IntegrableOn G cylDomain volume :=
    Integrable.of_bound hG_cont.measurable.aestronglyMeasurable (|G (0, 0)| + 2 * C_lip)
      (Eventually.of_forall fun w ↦ by rw [Real.norm_eq_abs]; exact hGm0_bdd w)
  have hint_G2 : IntegrableOn (fun w ↦ (G w) ^ 2) cylDomain volume :=
    Integrable.of_bound (hG_cont.pow 2).measurable.aestronglyMeasurable
      ((|G (0, 0)| + 2 * C_lip) ^ 2)
      (Eventually.of_forall fun w ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hGm0_bdd w) 2)
  have hvar_min : ∫ w in cylDomain, (G w - G_bar) ^ 2 ∂volume ≤
      ∫ w in cylDomain, (G w - m 0) ^ 2 ∂volume := by
    have hdiff_fn : (fun w : ℝ × ℝ ↦ (G w - m 0) ^ 2 - (G w - G_bar) ^ 2) =
        fun w ↦ 2 * (G_bar - m 0) * G w + ((m 0) ^ 2 - G_bar ^ 2) := funext fun _ ↦ by ring
    have hi_a : IntegrableOn (fun w ↦ (G w - m 0) ^ 2) cylDomain volume :=
      Integrable.of_bound ((hG_cont.sub continuous_const).pow 2).measurable.aestronglyMeasurable
        B_sq (Eventually.of_forall fun w ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            ((abs_sub _ _).trans (add_le_add (hGm0_bdd w) le_rfl)) 2)
    have hi_b : IntegrableOn (fun w ↦ (G w - G_bar) ^ 2) cylDomain volume := by
      have hexp : (fun w : ℝ × ℝ ↦ (G w - G_bar) ^ 2) =
          fun w ↦ (G w) ^ 2 + (-2 * G_bar * G w + G_bar ^ 2) := funext fun _ ↦ by ring
      rw [hexp]
      exact hint_G2.add ((hint_G.const_mul _).add (integrableOn_const (by
        rw [volume_cylDomain]; exact ENNReal.ofReal_ne_top)))
    have hvol_real : (volume : Measure (ℝ × ℝ)).real cylDomain = 4 * Real.pi := by
      rw [Measure.real, volume_cylDomain, ENNReal.toReal_ofReal (by positivity)]
    have hsub_int : ∫ w in cylDomain, (G w - m 0) ^ 2 ∂volume -
          ∫ w in cylDomain, (G w - G_bar) ^ 2 ∂volume =
        4 * Real.pi * (G_bar - m 0) ^ 2 := by
      rw [← integral_sub hi_a hi_b]
      simp_rw [hdiff_fn]
      rw [integral_add (hint_G.const_mul _) (integrableOn_const (by
          rw [volume_cylDomain]; exact ENNReal.ofReal_ne_top)),
        MeasureTheory.integral_const_mul, setIntegral_const, smul_eq_mul, hvol_real]
      have hG_int : ∫ w in cylDomain, G w ∂volume = 4 * Real.pi * G_bar := by
        dsimp only [G_bar]; field_simp [Real.pi_ne_zero]
      rw [hG_int]
      ring
    nlinarith [sq_nonneg (G_bar - m 0), Real.pi_pos]
  linarith

/-- Cylindrical tangential Dirichlet-energy comparison between `G := u ∘ cylBoundaryMap P h0` on
`cylDomain` and the intrinsic slope energy `∫ (lip u)^2 ∂boundaryMeasure P` on `∂P`. -/
private theorem cylDomain_tangential_energy_le (P : ConvexPolytope 3)
    (h0 : (0 : Euc 3) ∈ interior P.carrier)
    (h_norm : ∀ x : BoundaryPoint P, minOriginFacetSupport P h0 ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 1)
    (hF_le1 : ∀ F : P.Facet, originFacetSupport P h0 F ≤ 1)
    {u : BoundaryPoint P → ℝ} {K : ℝ≥0} (hu_lip : LipschitzWith K u) :
    let G : ℝ × ℝ → ℝ := fun w ↦ u (cylBoundaryMap P h0 w)
    let E_sph : ℝ × ℝ → ℝ := fun w ↦
      (1 - w.1 ^ 2) * (fderiv ℝ G w (1, 0)) ^ 2 + (fderiv ℝ G w (0, 1)) ^ 2 / (1 - w.1 ^ 2)
    IntegrableOn E_sph cylDomain volume ∧
    ∫ w in cylDomain, E_sph w ∂volume ≤
      4 * Real.pi * (minOriginFacetSupport P h0)⁻¹ ^ 2 *
        ∫ x, ((TauCeti.localLipschitzConstant u x).toReal) ^ 2 ∂(boundaryMeasure P) := by
  intro G E_sph
  set h_min := minOriginFacetSupport P h0
  have hh_pos : 0 < h_min := minOriginFacetSupport_pos P h0
  obtain ⟨hcov_F, hdisj_U, hae_U⟩ := cylFacetOpen_coverage_and_disjoint P h0
  have hG_cont : Continuous G := hu_lip.continuous.comp (continuous_cylBoundaryMap P h0)
  have hm_d₁ : Measurable (fun w : ℝ × ℝ ↦ fderiv ℝ G w (1, 0)) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.measurable.comp
      (measurable_fderiv ℝ G)
  have hm_d₂ : Measurable (fun w : ℝ × ℝ ↦ fderiv ℝ G w (0, 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.measurable.comp
      (measurable_fderiv ℝ G)
  have hm_E : Measurable E_sph :=
    (((measurable_const.sub (measurable_fst.pow_const 2)).mul (hm_d₁.pow_const 2)).add
      ((hm_d₂.pow_const 2).div (measurable_const.sub (measurable_fst.pow_const 2))))
  have hrad_bounds : ∀ w : ℝ × ℝ, h_min ≤ cylRadius P h0 w ∧ cylRadius P h0 w ≤ 1 := fun w ↦ by
    simpa only [norm_cylBoundaryMap_eq_cylRadius] using h_norm (cylBoundaryMap P h0 w)
  -- Per-facet Rademacher + Jacobian comparison on `cylFacetOpen P h0 F`:
  have hfacet_est : ∀ F : P.Facet,
      IntegrableOn E_sph (cylFacetOpen P h0 F) volume ∧
      ∫ w in cylFacetOpen P h0 F, E_sph w ∂volume ≤
        h_min⁻¹ *
          ∫ v in facetInteriorDomain P F,
            ‖fderiv ℝ (u ∘ facetChartMap P (by decide) F) v‖ ^ 2 ∂volume := by
    intro F
    set Ω_F := facetInteriorDomain P F
    set u_F := u ∘ facetChartMap P (by decide) F
    let ψ_F : ℝ × ℝ → (facetAffineSpan P F).direction :=
      fun w ↦ planeToFacetEquiv P F (cylFacetPlaneMap P h0 F w)
    have huF_lip : LipschitzOnWith K u_F Ω_F := by
      refine LipschitzOnWith.of_dist_le_mul fun v₁ hv₁ v₂ hv₂ ↦ ?_
      dsimp only [u_F, Function.comp_apply]
      calc dist (u (facetChartMap P (by decide) F v₁)) (u (facetChartMap P (by decide) F v₂))
          ≤ (K : ℝ) * dist (facetChartMap P (by decide) F v₁) (facetChartMap P (by decide) F v₂) :=
            hu_lip.dist_le_mul _ _
        _ = (K : ℝ) * dist v₁ v₂ := by
            rw [dist_facetChartMap_eq_norm P (by decide) F
              (interior_subset hv₁.1) (interior_subset hv₂.1), dist_eq_norm]
    have hae_diff : ∀ᵐ v ∂(volume : Measure (facetAffineSpan P F).direction),
        v ∈ Ω_F → DifferentiableAt ℝ u_F v :=
      (huF_lip.locallyLipschitzOn).ae_differentiableAt_of_mem (isOpen_facetInteriorDomain P F)
    obtain ⟨E_dir, hE_dir_sub, hE_dir_meas, hE_dir_null⟩ :=
      exists_measurable_superset_of_null (ae_iff.mp hae_diff)
    have hmp_fwd : MeasurePreserving (planeToFacetEquiv P F) volume volume := by
      simpa using (measurePreserving_planeToFacetEquiv_symm P F).symm
        (planeToFacetEquiv P F).toHomeomorph.symm.toMeasurableEquiv
    let E_plane : Set (ℝ × ℝ) := (planeToFacetEquiv P F) ⁻¹' E_dir
    have hE_plane_meas : MeasurableSet E_plane :=
      hE_dir_meas.preimage (planeToFacetEquiv P F).continuous.measurable
    have hE_plane_null : (volume : Measure (ℝ × ℝ)) E_plane = 0 :=
      (hmp_fwd.measure_preimage hE_dir_meas.nullMeasurableSet).trans hE_dir_null
    have hm_φ : Measurable (cylFacetPlaneMap P h0 F) := by
      unfold cylFacetPlaneMap
      have hm_in : Measurable (fun w : ℝ × ℝ ↦ ⟪originFacetNormal P h0 F, cylUnitVec w⟫) :=
        ((InnerProductSpace.toDual ℝ (Euc 3))
          (originFacetNormal P h0 F)).continuous.measurable.comp continuous_cylUnitVec.measurable
      have hm_X : Measurable (fun w : ℝ × ℝ ↦
          (originFacetSupport P h0 F / ⟪originFacetNormal P h0 F, cylUnitVec w⟫) • cylUnitVec w -
            (facetBasepoint P F : Euc 3)) :=
        ((measurable_const.div hm_in).smul continuous_cylUnitVec.measurable).sub measurable_const
      exact (((InnerProductSpace.toDual ℝ (Euc 3))
          (facetBasisVec1 P F)).continuous.measurable.comp hm_X).prodMk
        (((InnerProductSpace.toDual ℝ (Euc 3))
          (facetBasisVec2 P F)).continuous.measurable.comp hm_X)
    let B_F : Set (ℝ × ℝ) := cylFacetOpen P h0 F ∩ (cylFacetPlaneMap P h0 F) ⁻¹' E_plane
    have hBF_meas : MeasurableSet B_F :=
      (isOpen_cylFacetOpen P h0 F).measurableSet.inter (hE_plane_meas.preimage hm_φ)
    have hBF_sub_cyl : B_F ⊆ cylDomain := fun _ hw ↦ hw.1.1.1
    have hBF_fin : (volume : Measure (ℝ × ℝ)) B_F < ⊤ :=
      lt_of_le_of_lt (measure_mono hBF_sub_cyl) (volume_cylDomain ▸ ENNReal.ofReal_lt_top)
    -- `volume B_F = 0` via `integral_image_eq_integral_of_eq_abs_det_smul` with `g := 1`:
    have hBF_null : (volume : Measure (ℝ × ℝ)) B_F = 0 := by
      have himg_sub : cylFacetPlaneMap P h0 F '' B_F ⊆ E_plane := by
        rintro _ ⟨w, hw, rfl⟩; exact hw.2
      have himg_null : (volume : Measure (ℝ × ℝ)) (cylFacetPlaneMap P h0 F '' B_F) = 0 :=
        measure_mono_null himg_sub hE_plane_null
      have hjac_zero : ∫ w in B_F, |(fderiv ℝ (cylFacetPlaneMap P h0 F) w).det| ∂volume = 0 := by
        have hcov := (TauCeti.integral_image_eq_integral_of_eq_abs_det_smul hBF_meas
          ((cylFacetPlaneMap_injOn P h0 F).mono fun _ hw ↦ hw.1.1)
          (fun w hw ↦ (fderiv_and_abs_det_cylFacetPlaneMap P h0 F hw.1.1).1)
          (g := fun _ ↦ (1 : ℝ))
          (f := fun w ↦ |(fderiv ℝ (cylFacetPlaneMap P h0 F) w).det|)
          (fun w _ ↦ by simp)).symm
        rw [hcov, setIntegral_const, Measure.real, himg_null, ENNReal.toReal_zero, zero_smul]
      have hF_pos := originFacetSupport_pos P h0 F
      have hdet_ge : ∀ w ∈ B_F, h_min ^ 3 ≤ |(fderiv ℝ (cylFacetPlaneMap P h0 F) w).det| := by
        intro w hw
        rw [(fderiv_and_abs_det_cylFacetPlaneMap P h0 F hw.1.1).2.2.2]
        obtain ⟨hrad, _⟩ := cylRadius_and_boundaryMap_on_facet P h0 F hw.1.1
          (interior_subset hw.1.2.1)
        rw [← hrad]
        calc h_min ^ 3 = h_min ^ 3 / 1 := (div_one _).symm
          _ ≤ (cylRadius P h0 w) ^ 3 / originFacetSupport P h0 F :=
              div_le_div₀ (pow_nonneg (hh_pos.le.trans (hrad_bounds w).1) 3)
                (pow_le_pow_left₀ hh_pos.le (hrad_bounds w).1 3) hF_pos (hF_le1 F)
      have hdet_int : IntegrableOn (fun w ↦ |(fderiv ℝ (cylFacetPlaneMap P h0 F) w).det|)
          B_F volume := by
        have : IsFiniteMeasure (volume.restrict B_F) := ⟨by
          rw [Measure.restrict_apply_univ]; exact hBF_fin⟩
        have hcont_bval : Continuous (BoundaryPoint.val : BoundaryPoint P → Euc 3) :=
          (BoundaryPoint.lipschitzWith_one_val P).continuous
        have hcont_r : Continuous (cylRadius P h0) := by
          have hfn : cylRadius P h0 = fun w ↦ ‖(cylBoundaryMap P h0 w).1‖ :=
            funext fun w ↦ (norm_cylBoundaryMap_eq_cylRadius P h0 w).symm
          rw [hfn]
          exact continuous_norm.comp (hcont_bval.comp (continuous_cylBoundaryMap P h0))
        have hint_r : IntegrableOn (fun w ↦ (cylRadius P h0 w) ^ 3 / originFacetSupport P h0 F)
            B_F volume :=
          Integrable.of_bound ((hcont_r.pow 3).div_const _).measurable.aestronglyMeasurable
            (h_min⁻¹) (Eventually.of_forall fun w ↦ by
              have hr0 : 0 ≤ cylRadius P h0 w := hh_pos.le.trans (hrad_bounds w).1
              rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg hr0 3) hF_pos.le)]
              calc (cylRadius P h0 w) ^ 3 / originFacetSupport P h0 F
                  ≤ 1 ^ 3 / h_min := div_le_div₀ (by norm_num)
                    (pow_le_pow_left₀ hr0 (hrad_bounds w).2 3) hh_pos
                    (minOriginFacetSupport_le_facet P h0 F)
                _ = h_min⁻¹ := by ring)
        refine hint_r.congr_fun (fun w hw ↦ ?_) hBF_meas
        obtain ⟨hrad, _⟩ := cylRadius_and_boundaryMap_on_facet P h0 F hw.1.1
          (interior_subset hw.1.2.1)
        rw [(fderiv_and_abs_det_cylFacetPlaneMap P h0 F hw.1.1).2.2.2, ← hrad]
      have hle0 := setIntegral_mono_on (integrableOn_const hBF_fin.ne) hdet_int hBF_meas hdet_ge
      rw [setIntegral_const, Measure.real, smul_eq_mul, hjac_zero] at hle0
      have htr0 : ((volume : Measure (ℝ × ℝ)) B_F).toReal = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_left hle0 (pow_pos hh_pos 3)) ENNReal.toReal_nonneg
      exact (ENNReal.toReal_eq_zero_iff _).mp htr0 |>.resolve_right hBF_fin.ne
    -- Pointwise tangential-energy bound on `cylFacetOpen P h0 F \ B_F`:
    have hpt_E : ∀ w ∈ cylFacetOpen P h0 F \ B_F,
        E_sph w ≤ h_min⁻¹ *
          (((cylRadius P h0 w) ^ 3 / originFacetSupport P h0 F) *
            ‖fderiv ℝ u_F (ψ_F w)‖ ^ 2) ∧
        E_sph w ≤ (h_min⁻¹) ^ 2 * (K : ℝ) ^ 2 := by
      intro w ⟨hw_op, hw_notB⟩
      have hψ_mem : ψ_F w ∈ Ω_F := hw_op.2
      have hdiff_uF : DifferentiableAt ℝ u_F (ψ_F w) := by
        by_contra hnd
        have hin_dir : ψ_F w ∈ E_dir := hE_dir_sub (by simp [hψ_mem, hnd])
        exact hw_notB ⟨hw_op, hin_dir⟩
      obtain ⟨hdiff_φ, heval10, heval01, _⟩ := fderiv_and_abs_det_cylFacetPlaneMap P h0 F hw_op.1
      let L_pf : (ℝ × ℝ) →L[ℝ] (facetAffineSpan P F).direction :=
        (planeToFacetEquiv P F).toContinuousLinearMap
      have hψ_fd : HasFDerivAt ψ_F
          (L_pf.comp (fderiv ℝ (cylFacetPlaneMap P h0 F) w)) w :=
        L_pf.hasFDerivAt.comp w hdiff_φ.hasFDerivAt
      have hcomp_fd : HasFDerivAt (u_F ∘ ψ_F)
          ((fderiv ℝ u_F (ψ_F w)).comp
            (L_pf.comp (fderiv ℝ (cylFacetPlaneMap P h0 F) w))) w :=
        hdiff_uF.hasFDerivAt.comp w hψ_fd
      have hG_ev : G =ᶠ[𝓝 w] (u_F ∘ ψ_F) := by
        filter_upwards [(isOpen_cylFacetOpen P h0 F).mem_nhds hw_op] with p hp
        dsimp only [G, u_F, ψ_F, Function.comp_apply]
        rw [(cylRadius_and_boundaryMap_on_facet P h0 F hp.1 (interior_subset hp.2.1)).2]
      have hG_fderiv := (hcomp_fd.congr_of_eventuallyEq hG_ev).fderiv
      -- Express `fderiv ℝ u_F (ψ_F w)` via its Riesz vector `g_dir`:
      set ν := originFacetNormal P h0 F
      set h_F := originFacetSupport P h0 F
      set Φ := cylUnitVec w
      set D := ⟪ν, Φ⟫
      have hD_pos : 0 < D := hw_op.1.2
      have hF_pos : 0 < h_F := originFacetSupport_pos P h0 F
      set r := h_F / D
      have hr_eq : r = cylRadius P h0 w :=
        ((cylRadius_and_boundaryMap_on_facet P h0 F hw_op.1 (interior_subset hw_op.2.1)).1).symm
      set V_z : Euc 3 := r • cylPartialZ w - (r * ⟪ν, cylPartialZ w⟫ / D) • Φ
      set V_φ : Euc 3 := r • cylPartialPhi w - (r * ⟪ν, cylPartialPhi w⟫ / D) • Φ
      let g_dir : (facetAffineSpan P F).direction :=
        (InnerProductSpace.toDual ℝ (facetAffineSpan P F).direction).symm (fderiv ℝ u_F (ψ_F w))
      let g : Euc 3 := g_dir.1
      have hg_norm : ‖g‖ = ‖fderiv ℝ u_F (ψ_F w)‖ :=
        ((InnerProductSpace.toDual ℝ (facetAffineSpan P F).direction).symm.norm_map _)
      have hg_le_K : ‖fderiv ℝ u_F (ψ_F w)‖ ≤ (K : ℝ) :=
        norm_fderiv_le_of_lipschitzOnWith (isOpen_facetInteriorDomain P F) huF_lip hψ_mem
      obtain ⟨_, _, _, h1ν, h2ν⟩ := facetFrame_orthonormal P h0 F
      have hν_norm : ‖ν‖ = 1 := norm_originFacetNormal P h0 F
      have hg_ν : ⟪g, ν⟫ = 0 := by
        have hgd : g_dir = planeToFacetEquiv P F ((planeToFacetEquiv P F).symm g_dir) :=
          ((planeToFacetEquiv P F).apply_symm_apply g_dir).symm
        have hgc : g = (planeToFacetEquiv P F ((planeToFacetEquiv P F).symm g_dir)).1 :=
          congrArg Subtype.val hgd
        rw [hgc, planeToFacetEquiv_coe_eq, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, h1ν, h2ν]
        ring
      have hVz_ν : ⟪ν, V_z⟫ = 0 := by
        dsimp only [V_z]
        rw [inner_sub_right, inner_smul_right, inner_smul_right]
        change r * ⟪ν, cylPartialZ w⟫ - r * ⟪ν, cylPartialZ w⟫ / D * D = 0
        field_simp [hD_pos.ne']; ring
      have hVφ_ν : ⟪ν, V_φ⟫ = 0 := by
        dsimp only [V_φ]
        rw [inner_sub_right, inner_smul_right, inner_smul_right]
        change r * ⟪ν, cylPartialPhi w⟫ - r * ⟪ν, cylPartialPhi w⟫ / D * D = 0
        field_simp [hD_pos.ne']; ring
      have hp_Vz :
          (planeToFacetEquiv P F (fderiv ℝ (cylFacetPlaneMap P h0 F) w (1, 0))).1 = V_z := by
        rw [heval10, planeToFacetEquiv_coe_eq]
        have hc := euc3_eq_facetFrame_comb P h0 F V_z
        rw [hVz_ν, zero_smul, add_zero] at hc
        exact hc.symm
      have hp_Vφ :
          (planeToFacetEquiv P F (fderiv ℝ (cylFacetPlaneMap P h0 F) w (0, 1))).1 = V_φ := by
        rw [heval01, planeToFacetEquiv_coe_eq]
        have hc := euc3_eq_facetFrame_comb P h0 F V_φ
        rw [hVφ_ν, zero_smul, add_zero] at hc
        exact hc.symm
      have hd1_eq : fderiv ℝ G w (1, 0) = ⟪g, V_z⟫ := by
        rw [hG_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
        change fderiv ℝ u_F (ψ_F w)
          (planeToFacetEquiv P F (fderiv ℝ (cylFacetPlaneMap P h0 F) w (1, 0))) = _
        have hr : fderiv ℝ u_F (ψ_F w) = (InnerProductSpace.toDual ℝ _) g_dir :=
          ((InnerProductSpace.toDual ℝ _).apply_symm_apply _).symm
        rw [hr, InnerProductSpace.toDual_apply_apply]
        change ⟪g, (planeToFacetEquiv P F (fderiv ℝ (cylFacetPlaneMap P h0 F) w (1, 0))).1⟫ = _
        rw [hp_Vz]
      have hd2_eq : fderiv ℝ G w (0, 1) = ⟪g, V_φ⟫ := by
        rw [hG_fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
        change fderiv ℝ u_F (ψ_F w)
          (planeToFacetEquiv P F (fderiv ℝ (cylFacetPlaneMap P h0 F) w (0, 1))) = _
        have hr : fderiv ℝ u_F (ψ_F w) = (InnerProductSpace.toDual ℝ _) g_dir :=
          ((InnerProductSpace.toDual ℝ _).apply_symm_apply _).symm
        rw [hr, InnerProductSpace.toDual_apply_apply]
        change ⟪g, (planeToFacetEquiv P F (fderiv ℝ (cylFacetPlaneMap P h0 F) w (0, 1))).1⟫ = _
        rw [hp_Vφ]
      -- Adjoint vector `w_tan := r • g - (r * ⟪g, Φ⟫ / D) • ν` and spherical orthonormal pair:
      let w_tan : Euc 3 := r • g - (r * ⟪g, Φ⟫ / D) • ν
      have hw_z : ⟪w_tan, cylPartialZ w⟫ = ⟪g, V_z⟫ := by
        dsimp only [w_tan, V_z]
        rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
          inner_sub_right, inner_smul_right, inner_smul_right]
        ring
      have hw_φ : ⟪w_tan, cylPartialPhi w⟫ = ⟪g, V_φ⟫ := by
        dsimp only [w_tan, V_φ]
        rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left,
          inner_sub_right, inner_smul_right, inner_smul_right]
        ring
      have hz_Ioo := hw_op.1.1.1
      have h1mz_pos : 0 < 1 - w.1 ^ 2 := by nlinarith [hz_Ioo.1, hz_Ioo.2]
      set s := Real.sqrt (1 - w.1 ^ 2)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr h1mz_pos
      have hs_sq : s ^ 2 = 1 - w.1 ^ 2 := Real.sq_sqrt h1mz_pos.le
      let e_z : Euc 3 := WithLp.toLp 2 ![-w.1 * Real.cos w.2, -w.1 * Real.sin w.2, s]
      let e_φ : Euc 3 := WithLp.toLp 2 ![-Real.sin w.2, Real.cos w.2, 0]
      have hez_eq : e_z = s • cylPartialZ w := by
        ext i; fin_cases i
        · simp [e_z, cylPartialZ, s]; field_simp [hs_pos.ne']
        · simp [e_z, cylPartialZ, s]; field_simp [hs_pos.ne']
        · simp [e_z, cylPartialZ, s]
      have heφ_eq : cylPartialPhi w = s • e_φ := by
        ext i; fin_cases i <;> simp [e_φ, cylPartialPhi, s]
      have hez_norm : ‖e_z‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [e_z, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs, hs_sq]
        linear_combination (w.1 ^ 2) * Real.cos_sq_add_sin_sq w.2
      have heφ_norm : ‖e_φ‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [e_φ, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
        linear_combination Real.cos_sq_add_sin_sq w.2
      have hez_eφ : ⟪e_z, e_φ⟫ = 0 := by
        rw [PiLp.inner_apply]
        simp only [e_z, e_φ, Fin.sum_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply, conj_trivial]
        ring
      -- Bessel inequality `⟪w_tan, e_z⟫^2 + ⟪w_tan, e_φ⟫^2 ≤ ‖w_tan‖^2`:
      have hbessel : ⟪w_tan, e_z⟫ ^ 2 + ⟪w_tan, e_φ⟫ ^ 2 ≤ ‖w_tan‖ ^ 2 := by
        set u_t : Euc 3 := w_tan - ⟪w_tan, e_z⟫ • e_z - ⟪w_tan, e_φ⟫ • e_φ
        have hu_sq : ‖u_t‖ ^ 2 = ‖w_tan‖ ^ 2 - ⟪w_tan, e_z⟫ ^ 2 - ⟪w_tan, e_φ⟫ ^ 2 := by
          have h1 : ‖w_tan - ⟪w_tan, e_z⟫ • e_z‖ ^ 2 = ‖w_tan‖ ^ 2 - ⟪w_tan, e_z⟫ ^ 2 := by
            rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hez_norm,
              mul_one, inner_smul_right]
            ring
          have h2 : ⟪w_tan - ⟪w_tan, e_z⟫ • e_z, e_φ⟫ = ⟪w_tan, e_φ⟫ := by
            rw [inner_sub_left, real_inner_smul_left, hez_eφ, mul_zero, sub_zero]
          dsimp only [u_t]
          rw [norm_sub_sq_real, h1, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, heφ_norm,
            mul_one, inner_smul_right, h2]
          ring
        linarith [sq_nonneg ‖u_t‖]
      have hEsph_eq : E_sph w = ⟪w_tan, e_z⟫ ^ 2 + ⟪w_tan, e_φ⟫ ^ 2 := by
        dsimp only [E_sph]
        rw [hd1_eq, hd2_eq, ← hw_z, ← hw_φ, hez_eq, heφ_eq, inner_smul_right, inner_smul_right]
        field_simp [hs_pos.ne', h1mz_pos.ne']
        rw [hs_sq]
        ring
      -- Bound `‖w_tan‖^2 ≤ (r^2 / D^2) * ‖g‖^2`:
      have hwtan_sq : ‖w_tan‖ ^ 2 ≤ (r ^ 2 / D ^ 2) * ‖g‖ ^ 2 := by
        have hexp : ‖w_tan‖ ^ 2 = r ^ 2 * ‖g‖ ^ 2 + (r / D) ^ 2 * ⟪g, Φ⟫ ^ 2 := by
          dsimp only [w_tan]
          rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            mul_pow, mul_pow, sq_abs, sq_abs, hν_norm, one_pow, mul_one,
            inner_smul_left, inner_smul_right, conj_trivial, hg_ν]
          ring
        have hΦ_orth : ⟪g, Φ⟫ = ⟪g, Φ - D • ν⟫ := by
          rw [inner_sub_right, inner_smul_right, hg_ν, mul_zero, sub_zero]
        have hΦ_norm : ‖Φ - D • ν‖ ^ 2 = 1 - D ^ 2 := by
          have hΦν : ⟪Φ, ν⟫ = D := real_inner_comm ν Φ
          rw [norm_sub_sq_real, norm_cylUnitVec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
            hν_norm, one_pow, mul_one, inner_smul_right, hΦν]
          ring
        have hcs : ⟪g, Φ⟫ ^ 2 ≤ ‖g‖ ^ 2 * (1 - D ^ 2) := by
          rw [hΦ_orth, ← sq_abs]
          calc |⟪g, Φ - D • ν⟫| ^ 2
              ≤ (‖g‖ * ‖Φ - D • ν‖) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
            _ = ‖g‖ ^ 2 * ‖Φ - D • ν‖ ^ 2 := mul_pow _ _ 2
            _ = ‖g‖ ^ 2 * (1 - D ^ 2) := by rw [hΦ_norm]
        calc ‖w_tan‖ ^ 2
            = r ^ 2 * ‖g‖ ^ 2 + (r / D) ^ 2 * ⟪g, Φ⟫ ^ 2 := hexp
          _ ≤ r ^ 2 * ‖g‖ ^ 2 + (r / D) ^ 2 * (‖g‖ ^ 2 * (1 - D ^ 2)) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))
          _ = (r ^ 2 / D ^ 2) * ‖g‖ ^ 2 := by field_simp [hD_pos.ne']; ring
      have hr_pos : 0 < r := div_pos hF_pos hD_pos
      have hr_le1 : r ≤ 1 := hr_eq ▸ (hrad_bounds w).2
      have hF_ge : h_min ≤ h_F := minOriginFacetSupport_le_facet P h0 F
      have hfactor_eq : r ^ 2 / D ^ 2 = (r / h_F) * (r ^ 3 / h_F) := by
        have hDr : D = h_F / r := by dsimp only [r]; field_simp [hD_pos.ne', hF_pos.ne']
        rw [hDr]; field_simp [hr_pos.ne', hF_pos.ne']
      have hrf_le : r / h_F ≤ h_min⁻¹ := by
        calc r / h_F ≤ 1 / h_min := div_le_div₀ zero_le_one hr_le1 hh_pos hF_ge
          _ = h_min⁻¹ := one_div _
      have hr3f_le : r ^ 3 / h_F ≤ h_min⁻¹ := by
        calc r ^ 3 / h_F ≤ 1 ^ 3 / h_min :=
              div_le_div₀ (by norm_num) (pow_le_pow_left₀ hr_pos.le hr_le1 3) hh_pos hF_ge
          _ = h_min⁻¹ := by ring
      have hE_le1 : E_sph w ≤ h_min⁻¹ * (((cylRadius P h0 w) ^ 3 / h_F) *
          ‖fderiv ℝ u_F (ψ_F w)‖ ^ 2) := by
        rw [hEsph_eq, ← hr_eq, ← hg_norm]
        calc ⟪w_tan, e_z⟫ ^ 2 + ⟪w_tan, e_φ⟫ ^ 2
            ≤ (r ^ 2 / D ^ 2) * ‖g‖ ^ 2 := hbessel.trans hwtan_sq
          _ = (r / h_F) * ((r ^ 3 / h_F) * ‖g‖ ^ 2) := by rw [hfactor_eq]; ring
          _ ≤ h_min⁻¹ * ((r ^ 3 / h_F) * ‖g‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hrf_le (by positivity)
      have hE_le2 : E_sph w ≤ (h_min⁻¹) ^ 2 * (K : ℝ) ^ 2 := by
        calc E_sph w
            ≤ h_min⁻¹ * (((cylRadius P h0 w) ^ 3 / h_F) * ‖fderiv ℝ u_F (ψ_F w)‖ ^ 2) := hE_le1
          _ ≤ h_min⁻¹ * (h_min⁻¹ * (K : ℝ) ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hh_pos.le)
              rw [← hr_eq]
              have hg_sq_le : ‖fderiv ℝ u_F (ψ_F w)‖ ^ 2 ≤ (K : ℝ) ^ 2 := by
                rw [← hg_norm]
                exact pow_le_pow_left₀ (norm_nonneg g) (hg_norm.trans_le hg_le_K) 2
              exact mul_le_mul hr3f_le hg_sq_le (sq_nonneg _) (inv_nonneg.mpr hh_pos.le)
          _ = (h_min⁻¹) ^ 2 * (K : ℝ) ^ 2 := by ring
      exact ⟨hE_le1, hE_le2⟩
    -- Prove `IntegrableOn E_sph (cylFacetOpen P h0 F) volume` and integrate `hpt_E`:
    have hU_sub : cylFacetOpen P h0 F ⊆ cylDomain := fun _ hw ↦ hw.1.1
    have hU_fin : (volume : Measure (ℝ × ℝ)) (cylFacetOpen P h0 F) < ⊤ :=
      lt_of_le_of_lt (measure_mono hU_sub) (volume_cylDomain ▸ ENNReal.ofReal_lt_top)
    have hae_diff_set : (cylFacetOpen P h0 F \ B_F : Set (ℝ × ℝ)) =ᵐ[volume]
        cylFacetOpen P h0 F := by
      refine ae_eq_set.mpr ⟨measure_mono_null (fun _ ⟨h1, h2⟩ ↦ absurd h1.1 h2) measure_empty, ?_⟩
      have hsub_B : cylFacetOpen P h0 F \ (cylFacetOpen P h0 F \ B_F) ⊆ B_F :=
        fun w ⟨h1, h2⟩ ↦ by by_contra hnot; exact h2 ⟨h1, hnot⟩
      exact measure_mono_null hsub_B hBF_null
    have hint_EF : IntegrableOn E_sph (cylFacetOpen P h0 F) volume := by
      have hUF_fin : (volume : Measure (ℝ × ℝ)) (cylFacetOpen P h0 F \ B_F) < ⊤ :=
        lt_of_le_of_lt (measure_mono Set.sdiff_subset) hU_fin
      have : IsFiniteMeasure (volume.restrict (cylFacetOpen P h0 F \ B_F)) := ⟨by
        rw [Measure.restrict_apply_univ]; exact hUF_fin⟩
      have hint_diff : IntegrableOn E_sph (cylFacetOpen P h0 F \ B_F) volume := by
        refine Integrable.of_bound hm_E.aestronglyMeasurable ((h_min⁻¹) ^ 2 * (K : ℝ) ^ 2) ?_
        rw [ae_restrict_iff' ((isOpen_cylFacetOpen P h0 F).measurableSet.diff hBF_meas)]
        exact Eventually.of_forall fun w hw ↦ by
          have hnn : 0 ≤ E_sph w := add_nonneg
            (mul_nonneg (by nlinarith [hw.1.1.1.1.1, hw.1.1.1.1.2]) (sq_nonneg _))
            (div_nonneg (sq_nonneg _) (by nlinarith [hw.1.1.1.1.1, hw.1.1.1.1.2]))
          rw [Real.norm_eq_abs, abs_of_nonneg hnn]
          exact (hpt_E w hw).2
      exact hint_diff.congr_set_ae hae_diff_set.symm
    -- Change of variables on the RHS density `(r^3 / h_F) * ‖fderiv ℝ u_F (ψ_F w)‖^2`:
    have hcont_bval : Continuous (BoundaryPoint.val : BoundaryPoint P → Euc 3) :=
      (BoundaryPoint.lipschitzWith_one_val P).continuous
    have hcont_r : Continuous (cylRadius P h0) := by
      have hfn : cylRadius P h0 = fun w ↦ ‖(cylBoundaryMap P h0 w).1‖ :=
        funext fun w ↦ (norm_cylBoundaryMap_eq_cylRadius P h0 w).symm
      rw [hfn]
      exact continuous_norm.comp (hcont_bval.comp (continuous_cylBoundaryMap P h0))
    have hm_rhs_F : Measurable (fun w : ℝ × ℝ ↦
        ((cylRadius P h0 w) ^ 3 / originFacetSupport P h0 F) * ‖fderiv ℝ u_F (ψ_F w)‖ ^ 2) :=
      ((hcont_r.measurable.pow_const 3).div_const _).mul
        (((measurable_fderiv ℝ u_F).comp
          ((planeToFacetEquiv P F).continuous.measurable.comp hm_φ)).norm.pow_const 2)
    have hint_rhs_F : IntegrableOn (fun w : ℝ × ℝ ↦
        ((cylRadius P h0 w) ^ 3 / originFacetSupport P h0 F) * ‖fderiv ℝ u_F (ψ_F w)‖ ^ 2)
        (cylFacetOpen P h0 F) volume := by
      have : IsFiniteMeasure (volume.restrict (cylFacetOpen P h0 F)) := ⟨by
        rw [Measure.restrict_apply_univ]; exact hU_fin⟩
      refine Integrable.of_bound hm_rhs_F.aestronglyMeasurable (h_min⁻¹ * (K : ℝ) ^ 2) ?_
      rw [ae_restrict_iff' (isOpen_cylFacetOpen P h0 F).measurableSet]
      exact Eventually.of_forall fun w hw ↦ by
        have hr0 : 0 ≤ cylRadius P h0 w := hh_pos.le.trans (hrad_bounds w).1
        have hF_pos := originFacetSupport_pos P h0 F
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
          (div_nonneg (pow_nonneg hr0 3) hF_pos.le) (sq_nonneg _))]
        have h1 : (cylRadius P h0 w) ^ 3 / originFacetSupport P h0 F ≤ h_min⁻¹ := by
          calc (cylRadius P h0 w) ^ 3 / originFacetSupport P h0 F
              ≤ 1 ^ 3 / h_min := div_le_div₀ (by norm_num)
                (pow_le_pow_left₀ hr0 (hrad_bounds w).2 3) hh_pos
                (minOriginFacetSupport_le_facet P h0 F)
            _ = h_min⁻¹ := by ring
        have h2 : ‖fderiv ℝ u_F (ψ_F w)‖ ≤ (K : ℝ) :=
          norm_fderiv_le_of_lipschitzOnWith (isOpen_facetInteriorDomain P F) huF_lip hw.2
        have h2_sq : ‖fderiv ℝ u_F (ψ_F w)‖ ^ 2 ≤ (K : ℝ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg (fderiv ℝ u_F (ψ_F w))) h2 2
        exact mul_le_mul h1 h2_sq (sq_nonneg _) (inv_nonneg.mpr hh_pos.le)
    have hcov_rhs : ∫ w in cylFacetOpen P h0 F,
          ((cylRadius P h0 w) ^ 3 / originFacetSupport P h0 F) * ‖fderiv ℝ u_F (ψ_F w)‖ ^ 2
            ∂volume =
        ∫ v in Ω_F, ‖fderiv ℝ u_F v‖ ^ 2 ∂volume := by
      have hae_F := hcov_F F
      let U_plane : Set (ℝ × ℝ) := cylFacetPlaneMap P h0 F '' cylFacetOpen P h0 F
      have hm_emb := (planeToFacetEquiv P F).toHomeomorph.measurableEmbedding
      have hstep1 : ∫ v in Ω_F, ‖fderiv ℝ u_F v‖ ^ 2 ∂volume =
          ∫ z in (planeToFacetEquiv P F) ⁻¹' Ω_F,
            ‖fderiv ℝ u_F (planeToFacetEquiv P F z)‖ ^ 2 ∂volume :=
        (hmp_fwd.setIntegral_preimage_emb hm_emb (fun v ↦ ‖fderiv ℝ u_F v‖ ^ 2) Ω_F).symm
      have hae_plane : U_plane =ᵐ[volume] (planeToFacetEquiv P F) ⁻¹' Ω_F := by
        have hpre_img : (planeToFacetEquiv P F) ⁻¹' (ψ_F '' cylFacetOpen P h0 F) = U_plane := by
          ext z
          simp only [Set.mem_preimage, Set.mem_image, U_plane, ψ_F]
          exact ⟨fun ⟨w, hw, heq⟩ ↦ ⟨w, hw, (planeToFacetEquiv P F).injective heq⟩,
            fun ⟨w, hw, hz⟩ ↦ ⟨w, hw, by rw [hz]⟩⟩
        obtain ⟨h1, h2⟩ := ae_eq_set.mp hae_F
        refine ae_eq_set.mpr ⟨?_, ?_⟩
        · rw [← hpre_img, ← Set.preimage_sdiff]
          exact hmp_fwd.quasiMeasurePreserving.preimage_null h1
        · rw [← hpre_img, ← Set.preimage_sdiff]
          exact hmp_fwd.quasiMeasurePreserving.preimage_null h2
      rw [hstep1, ← Measure.restrict_congr_set hae_plane]
      exact (TauCeti.integral_image_eq_integral_of_eq_abs_det_smul
        (isOpen_cylFacetOpen P h0 F).measurableSet
        ((cylFacetPlaneMap_injOn P h0 F).mono fun _ hw ↦ hw.1)
        (fun w hw ↦ (fderiv_and_abs_det_cylFacetPlaneMap P h0 F hw.1).1)
        (g := fun z ↦ ‖fderiv ℝ u_F (planeToFacetEquiv P F z)‖ ^ 2)
        fun w hw ↦ by
          obtain ⟨hrad, _⟩ := cylRadius_and_boundaryMap_on_facet P h0 F hw.1
            (interior_subset hw.2.1)
          rw [(fderiv_and_abs_det_cylFacetPlaneMap P h0 F hw.1).2.2.2, ← hrad, smul_eq_mul]).symm
    have hint_le_F : ∫ w in cylFacetOpen P h0 F, E_sph w ∂volume ≤
        h_min⁻¹ * ∫ v in Ω_F, ‖fderiv ℝ u_F v‖ ^ 2 ∂volume := by
      rw [← setIntegral_congr_set hae_diff_set, ← hcov_rhs, ← MeasureTheory.integral_const_mul,
        ← setIntegral_congr_set (f := fun w ↦ h_min⁻¹ *
          (((cylRadius P h0 w) ^ 3 / originFacetSupport P h0 F) * ‖fderiv ℝ u_F (ψ_F w)‖ ^ 2))
          hae_diff_set]
      exact setIntegral_mono_on (hint_EF.mono_set Set.sdiff_subset)
        ((hint_rhs_F.mono_set Set.sdiff_subset).const_mul h_min⁻¹)
        ((isOpen_cylFacetOpen P h0 F).measurableSet.diff hBF_meas)
        fun w hw ↦ (hpt_E w hw).1
    exact ⟨hint_EF, hint_le_F⟩
  -- Assemble `IntegrableOn E_sph cylDomain volume` and sum across `P.facets`:
  have hint_union : IntegrableOn E_sph (⋃ F ∈ P.facets, cylFacetOpen P h0 F) volume :=
    integrableOn_finset_iUnion.mpr fun F _ ↦ (hfacet_est F).1
  have hint_cyl : IntegrableOn E_sph cylDomain volume :=
    hint_union.congr_set_ae hae_U.symm
  refine ⟨hint_cyl, ?_⟩
  rw [← setIntegral_congr_set hae_U,
    integral_biUnion_finset P.facets (fun F _ ↦ (isOpen_cylFacetOpen P h0 F).measurableSet)
      hdisj_U (fun F _ ↦ (hfacet_est F).1)]
  have hsum_le : ∑ F ∈ P.facets, ∫ w in cylFacetOpen P h0 F, E_sph w ∂volume ≤
      h_min⁻¹ * ∑ F ∈ P.facets,
        ∫ v in facetInteriorDomain P F,
          ‖fderiv ℝ (u ∘ facetChartMap P (by decide) F) v‖ ^ 2 ∂volume := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun F _ ↦ (hfacet_est F).2
  have hslope_eq := continuum_slope_sq_eq_sum_facets P (by decide) hu_lip
  have hA_pos : 0 < (boundaryArea P).toReal :=
    ENNReal.toReal_pos (boundaryArea_pos P (by decide)).ne' (boundaryArea_lt_top P (by decide)).ne
  have hsum_facets_eq :
      (∑ F ∈ P.facets,
        ∫ v in facetInteriorDomain P F,
          ‖fderiv ℝ (u ∘ facetChartMap P (by decide) F) v‖ ^ 2 ∂volume) =
      (boundaryArea P).toReal *
        ∫ x, ((TauCeti.localLipschitzConstant u x).toReal) ^ 2 ∂(boundaryMeasure P) := by
    rw [hslope_eq, mul_inv_cancel_left₀ hA_pos.ne']
  have hArea_hi := (inscribed3_area_and_p1SpectralGap_le P h0 h_norm hF_le1).1.2
  have hslope_nn : 0 ≤
      ∫ x, ((TauCeti.localLipschitzConstant u x).toReal) ^ 2 ∂(boundaryMeasure P) :=
    integral_nonneg fun _ ↦ sq_nonneg _
  calc ∑ F ∈ P.facets, ∫ w in cylFacetOpen P h0 F, E_sph w ∂volume
      ≤ h_min⁻¹ * ((boundaryArea P).toReal *
          ∫ x, ((TauCeti.localLipschitzConstant u x).toReal) ^ 2 ∂(boundaryMeasure P)) := by
        rwa [← hsum_facets_eq]
    _ ≤ h_min⁻¹ * ((4 * Real.pi * h_min⁻¹) *
          ∫ x, ((TauCeti.localLipschitzConstant u x).toReal) ^ 2 ∂(boundaryMeasure P)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hArea_hi hslope_nn)
          (inv_nonneg.mpr hh_pos.le)
    _ = 4 * Real.pi * h_min⁻¹ ^ 2 *
          ∫ x, ((TauCeti.localLipschitzConstant u x).toReal) ^ 2 ∂(boundaryMeasure P) := by ring

/-- **Quantitative Continuum Spectral Gap Lower Bound for Inscribed $3$-Polytopes**:
`2 * (minOriginFacetSupport P h0)^6 ≤ continuumSpectralGap P`. -/
private theorem inscribed3_continuumSpectralGap_ge (P : ConvexPolytope 3)
    (h0 : (0 : Euc 3) ∈ interior P.carrier)
    (h_norm : ∀ x : BoundaryPoint P, minOriginFacetSupport P h0 ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 1)
    (hF_le1 : ∀ F : P.Facet, originFacetSupport P h0 F ≤ 1) :
    2 * (minOriginFacetSupport P h0) ^ 6 ≤ continuumSpectralGap P := by
  set h_min := minOriginFacetSupport P h0
  have hh_pos : 0 < h_min := minOriginFacetSupport_pos P h0
  have : IsProbabilityMeasure (boundaryMeasure P) :=
    isProbabilityMeasure_boundaryMeasure P (by decide)
  have hArea_lo := (inscribed3_area_and_p1SpectralGap_le P h0 h_norm hF_le1).1.1
  obtain ⟨_, hdisj_U, hae_U⟩ := cylFacetOpen_coverage_and_disjoint P h0
  refine le_csInf (continuumRayleighSet_nonempty P (by decide)) ?_
  rintro q ⟨u, ⟨K, hu_lip⟩, hu_mean, hu2_pos, rfl⟩
  rw [le_div_iff₀ hu2_pos]
  let G : ℝ × ℝ → ℝ := fun w ↦ u (cylBoundaryMap P h0 w)
  have hG_cont : Continuous G := hu_lip.continuous.comp (continuous_cylBoundaryMap P h0)
  set C_lip : ℝ := (K : ℝ) * boundaryLipschitzConst P * (1 + h_min⁻¹)
  have hC_nn : 0 ≤ C_lip := by
    dsimp only [C_lip]
    exact mul_nonneg (mul_nonneg K.coe_nonneg (boundaryLipschitzConst_pos P).le) (by positivity)
  have hG_cyl : ∀ w₁ w₂ : ℝ × ℝ, |G w₁ - G w₂| ≤ C_lip * ‖cylUnitVec w₁ - cylUnitVec w₂‖ := by
    intro w₁ w₂
    have h1 := hu_lip.dist_le_mul (cylBoundaryMap P h0 w₁) (cylBoundaryMap P h0 w₂)
    rw [Real.dist_eq] at h1
    have h2 : dist (cylBoundaryMap P h0 w₁) (cylBoundaryMap P h0 w₂) ≤
        boundaryLipschitzConst P * ‖(cylBoundaryMap P h0 w₁).1 - (cylBoundaryMap P h0 w₂).1‖ :=
      BoundaryPoint.boundaryDist_le_lipschitzConst_mul_norm (by decide) _ _
    have h3 : ‖(cylBoundaryMap P h0 w₁).1 - (cylBoundaryMap P h0 w₂).1‖ ≤
        (1 + h_min⁻¹) * ‖cylUnitVec w₁ - cylUnitVec w₂‖ :=
      norm_radialBoundaryInv_origin_sub_le P h0 h_norm (norm_cylUnitVec w₁) (norm_cylUnitVec w₂)
    calc |G w₁ - G w₂|
        ≤ (K : ℝ) * dist (cylBoundaryMap P h0 w₁) (cylBoundaryMap P h0 w₂) := h1
      _ ≤ (K : ℝ) * (boundaryLipschitzConst P *
            ((1 + h_min⁻¹) * ‖cylUnitVec w₁ - cylUnitVec w₂‖)) :=
          mul_le_mul_of_nonneg_left
            (h2.trans (mul_le_mul_of_nonneg_left h3 (boundaryLipschitzConst_pos P).le))
            K.coe_nonneg
      _ = C_lip * ‖cylUnitVec w₁ - cylUnitVec w₂‖ := by dsimp [C_lip]; ring
  obtain ⟨hE_int, hE_le⟩ := cylDomain_tangential_energy_le P h0 h_norm hF_le1 hu_lip
  have hpoin := cylDomain_spherical_poincare hG_cont hC_nn hG_cyl hE_int
  set G_bar : ℝ := (4 * Real.pi)⁻¹ * ∫ w in cylDomain, G w ∂volume
  -- Lower bound `4 * Real.pi * h_min^4 * ∫ u^2 ∂μ ≤ ∫_{cylDomain} (G - G_bar)^2`:
  have hu_int : Integrable u (boundaryMeasure P) :=
    hu_lip.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu2_int : Integrable (fun x ↦ (u x) ^ 2) (boundaryMeasure P) :=
    (hu_lip.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu2_le_shift : ∫ x, (u x) ^ 2 ∂(boundaryMeasure P) ≤
      ∫ x, (u x - G_bar) ^ 2 ∂(boundaryMeasure P) := by
    have hexp : (fun x : BoundaryPoint P ↦ (u x - G_bar) ^ 2) =
        fun x ↦ (u x) ^ 2 + (-2 * G_bar * u x + G_bar ^ 2) := funext fun _ ↦ by ring
    have hu_mul_int : Integrable (fun x ↦ -2 * G_bar * u x) (boundaryMeasure P) :=
      hu_int.const_mul (-2 * G_bar)
    have hlin_int : Integrable (fun x ↦ -2 * G_bar * u x + G_bar ^ 2) (boundaryMeasure P) :=
      hu_mul_int.add (integrable_const (G_bar ^ 2))
    rw [hexp, integral_add hu2_int hlin_int,
      integral_add hu_mul_int (integrable_const (G_bar ^ 2)),
      MeasureTheory.integral_const_mul, hu_mean, mul_zero, zero_add,
      MeasureTheory.integral_const, probReal_univ, one_smul]
    linarith [sq_nonneg G_bar]
  have hrad_bounds : ∀ w : ℝ × ℝ, h_min ≤ cylRadius P h0 w ∧ cylRadius P h0 w ≤ 1 := fun w ↦ by
    simpa only [norm_cylBoundaryMap_eq_cylRadius] using h_norm (cylBoundaryMap P h0 w)
  have hGbar_int_cyl : IntegrableOn (fun w ↦ (G w - G_bar) ^ 2) cylDomain volume := by
    have : IsFiniteMeasure (volume.restrict cylDomain) := ⟨by
      rw [Measure.restrict_apply_univ, volume_cylDomain]; exact ENNReal.ofReal_lt_top⟩
    have hGm0_bdd : ∀ w : ℝ × ℝ, |G w - G_bar| ≤ |G (0, 0)| + 2 * C_lip + |G_bar| := fun w ↦ by
      have h1 := hG_cyl w (0, 0)
      have hn : ‖cylUnitVec w - cylUnitVec (0, 0)‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [norm_cylUnitVec, norm_cylUnitVec]; norm_num)
      have h2 : |G w - G (0, 0)| ≤ 2 * C_lip :=
        h1.trans ((mul_le_mul_of_nonneg_left hn hC_nn).trans_eq (by ring))
      have hGw : |G w| ≤ |G (0, 0)| + 2 * C_lip := by
        linarith [abs_sub_abs_le_abs_sub (G w) (G (0, 0))]
      exact (abs_sub _ _).trans (add_le_add hGw le_rfl)
    exact Integrable.of_bound
      ((hG_cont.sub continuous_const).pow 2).measurable.aestronglyMeasurable
      ((|G (0, 0)| + 2 * C_lip + |G_bar|) ^ 2)
      (Eventually.of_forall fun w ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hGm0_bdd w) 2)
  have hsurf_shift :
      (boundaryArea P).toReal * ∫ x, (u x - G_bar) ^ 2 ∂(boundaryMeasure P) ≤
        h_min⁻¹ * ∫ w in cylDomain, (G w - G_bar) ^ 2 ∂volume := by
    have hA_pos : 0 < (boundaryArea P).toReal :=
      ENNReal.toReal_pos (boundaryArea_pos P (by decide)).ne' (boundaryArea_lt_top P (by decide)).ne
    have hmeas_int : (boundaryArea P).toReal * ∫ x, (u x - G_bar) ^ 2 ∂(boundaryMeasure P) =
        ∫ x, (u x - G_bar) ^ 2 ∂(boundaryHausdorffMeasure P) := by
      rw [boundaryMeasure, MeasureTheory.integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
        mul_inv_cancel_left₀ hA_pos.ne']
    have hH_cont : Continuous (fun x : BoundaryPoint P ↦ (u x - G_bar) ^ 2) :=
      (hu_lip.continuous.sub continuous_const).pow 2
    rw [hmeas_int, integral_boundaryHausdorffMeasure_eq_sum_cylFacetOpen P h0 hH_cont]
    have hcont_bval : Continuous (BoundaryPoint.val : BoundaryPoint P → Euc 3) :=
      (BoundaryPoint.lipschitzWith_one_val P).continuous
    have hcont_r : Continuous (cylRadius P h0) := by
      have hfn : cylRadius P h0 = fun w ↦ ‖(cylBoundaryMap P h0 w).1‖ :=
        funext fun w ↦ (norm_cylBoundaryMap_eq_cylRadius P h0 w).symm
      rw [hfn]
      exact continuous_norm.comp (hcont_bval.comp (continuous_cylBoundaryMap P h0))
    have hsum_le :
        (∑ F ∈ P.facets, ∫ w in cylFacetOpen P h0 F,
          ((cylRadius P h0 w) ^ 3 / originFacetSupport P h0 F) * (G w - G_bar) ^ 2 ∂volume) ≤
        ∑ F ∈ P.facets, ∫ w in cylFacetOpen P h0 F,
          h_min⁻¹ * (G w - G_bar) ^ 2 ∂volume := by
      refine Finset.sum_le_sum fun F _ ↦ ?_
      have hsub_dom : cylFacetOpen P h0 F ⊆ cylDomain := fun _ hw ↦ hw.1.1
      have hvol_lt : (volume : Measure (ℝ × ℝ)) (cylFacetOpen P h0 F) < ⊤ :=
        lt_of_le_of_lt (measure_mono hsub_dom) (volume_cylDomain ▸ ENNReal.ofReal_lt_top)
      have : IsFiniteMeasure (volume.restrict (cylFacetOpen P h0 F)) := ⟨by
        rw [Measure.restrict_apply_univ]; exact hvol_lt⟩
      have hi_l : IntegrableOn
          (fun w ↦ ((cylRadius P h0 w) ^ 3 / originFacetSupport P h0 F) * (G w - G_bar) ^ 2)
          (cylFacetOpen P h0 F) volume := by
        have hF_pos := originFacetSupport_pos P h0 F
        exact ((hGbar_int_cyl.mono_set hsub_dom).const_mul h_min⁻¹).mono'
          ((((hcont_r.pow 3).div_const _).mul
            ((hG_cont.sub continuous_const).pow 2)).measurable.aestronglyMeasurable)
          (Eventually.of_forall fun w ↦ by
            have hr0 : 0 ≤ cylRadius P h0 w := hh_pos.le.trans (hrad_bounds w).1
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
              (div_nonneg (pow_nonneg hr0 3) hF_pos.le) (sq_nonneg _))]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            calc (cylRadius P h0 w) ^ 3 / originFacetSupport P h0 F
                ≤ 1 ^ 3 / h_min := div_le_div₀ (by norm_num)
                  (pow_le_pow_left₀ hr0 (hrad_bounds w).2 3) hh_pos
                  (minOriginFacetSupport_le_facet P h0 F)
              _ = h_min⁻¹ := by ring)
      exact setIntegral_mono_on hi_l ((hGbar_int_cyl.mono_set hsub_dom).const_mul h_min⁻¹)
        (isOpen_cylFacetOpen P h0 F).measurableSet fun w _ ↦ by
          have hr0 : 0 ≤ cylRadius P h0 w := hh_pos.le.trans (hrad_bounds w).1
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          calc (cylRadius P h0 w) ^ 3 / originFacetSupport P h0 F
              ≤ 1 ^ 3 / h_min := div_le_div₀ (by norm_num)
                (pow_le_pow_left₀ hr0 (hrad_bounds w).2 3) hh_pos
                (minOriginFacetSupport_le_facet P h0 F)
            _ = h_min⁻¹ := by ring
    refine hsum_le.trans_eq ?_
    simp_rw [MeasureTheory.integral_const_mul, ← Finset.mul_sum]
    congr 1
    rw [← integral_biUnion_finset P.facets (fun F _ ↦ (isOpen_cylFacetOpen P h0 F).measurableSet)
      hdisj_U (fun F _ ↦ hGbar_int_cyl.mono_set fun _ hw ↦ hw.1.1),
      setIntegral_congr_set hae_U]
  have hvar_lo : 4 * Real.pi * h_min ^ 4 * ∫ x, (u x) ^ 2 ∂(boundaryMeasure P) ≤
      ∫ w in cylDomain, (G w - G_bar) ^ 2 ∂volume := by
    have h1 : 4 * Real.pi * h_min ^ 3 * ∫ x, (u x) ^ 2 ∂(boundaryMeasure P) ≤
        (boundaryArea P).toReal * ∫ x, (u x - G_bar) ^ 2 ∂(boundaryMeasure P) :=
      mul_le_mul hArea_lo hu2_le_shift hu2_pos.le
        (ENNReal.toReal_nonneg)
    have h2 := mul_le_mul_of_nonneg_left (h1.trans hsurf_shift) hh_pos.le
    have hlhs : h_min * (4 * Real.pi * h_min ^ 3 * ∫ x, (u x) ^ 2 ∂(boundaryMeasure P)) =
        4 * Real.pi * h_min ^ 4 * ∫ x, (u x) ^ 2 ∂(boundaryMeasure P) := by ring
    have hrhs : h_min * (h_min⁻¹ * ∫ w in cylDomain, (G w - G_bar) ^ 2 ∂volume) =
        ∫ w in cylDomain, (G w - G_bar) ^ 2 ∂volume := mul_inv_cancel_left₀ hh_pos.ne' _
    rwa [hlhs, hrhs] at h2
  -- Chain `hvar_lo`, `hpoin`, and `hE_le`:
  have hchain :
      8 * Real.pi * h_min ^ 4 * ∫ x, (u x) ^ 2 ∂(boundaryMeasure P) ≤
        4 * Real.pi * h_min⁻¹ ^ 2 *
          ∫ x, ((TauCeti.localLipschitzConstant u x).toReal) ^ 2 ∂(boundaryMeasure P) := by
    linarith
  have hpos_div : 0 < 4 * Real.pi * h_min⁻¹ ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hchain (inv_nonneg.mpr hpos_div.le)
  have hlhs_simp : (4 * Real.pi * h_min⁻¹ ^ 2)⁻¹ *
      (8 * Real.pi * h_min ^ 4 * ∫ x, (u x) ^ 2 ∂(boundaryMeasure P)) =
      2 * h_min ^ 6 * ∫ x, (u x) ^ 2 ∂(boundaryMeasure P) := by
    field_simp [Real.pi_ne_zero, hh_pos.ne']; ring
  have hrhs_simp : (4 * Real.pi * h_min⁻¹ ^ 2)⁻¹ *
      (4 * Real.pi * h_min⁻¹ ^ 2 *
        ∫ x, ((TauCeti.localLipschitzConstant u x).toReal) ^ 2 ∂(boundaryMeasure P)) =
      ∫ x, ((TauCeti.localLipschitzConstant u x).toReal) ^ 2 ∂(boundaryMeasure P) :=
    inv_mul_cancel_left₀ hpos_div.ne' _
  rwa [hlhs_simp, hrhs_simp] at hmul

/-- **Proposition `prop:spectral-convergence` Part (2) (`AlexandrovSpectralPolytopes-2026.tex`
L720–722)**: along any sequence `P_k : ℕ → ConvexPolytope 3` enclosing the origin (`0 ∈ interior
P_k`) with vertices on $S^2$, uniform shape-regularity `θ₀ > 0`, and `maxEdgeLen → 0`, all three of
`continuumSpectralGap (P_k k)`, `p1SpectralGap`, and `cotanSpectralGap` converge to
$\lambda_1(S^2) = 2$; moreover, if `P_k` is simplicial and asymptotically equilateral
(`maxAnisotropy → 0`), the altitude-routed graph gap converges to $4 = 2\,\lambda_1(S^2)$. -/
theorem prop_spectral_convergence_part2
    (P_k : ℕ → ConvexPolytope 3)
    (h0 : ∀ k : ℕ, (0 : Euc 3) ∈ interior (P_k k).carrier)
    (hInsc : ∀ (k : ℕ) (v : (P_k k).Vertex), ‖v.1‖ = 1)
    {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hShape : ∀ (k : ℕ) (c : (canonicalPullingTriangulation (P_k k) (by decide)).Cell) (i : Fin 3),
      θ₀ * maxSimplexEdge ((canonicalPullingTriangulation (P_k k) (by decide)).simplex c) ≤
        simplexAltitude ((canonicalPullingTriangulation (P_k k) (by decide)).simplex c) i)
    (hMesh : Tendsto
      (fun k ↦
        (canonicalPullingTriangulation (P_k k) (by decide)).toIntrinsicDeltaComplex.maxEdgeLen)
      atTop (𝓝 0)) :
    Tendsto (fun k ↦ continuumSpectralGap (P_k k)) atTop (𝓝 2) ∧
    Tendsto
      (fun k ↦ p1SpectralGap
        (canonicalPullingTriangulation (P_k k) (by decide)).toIntrinsicDeltaComplex)
      atTop (𝓝 2) ∧
    Tendsto
      (fun k ↦ cotanSpectralGap
        (canonicalPullingTriangulation (P_k k) (by decide)).toIntrinsicDeltaComplex)
      atTop (𝓝 2) ∧
    ((∀ k : ℕ, IsSimplicialPolytope (P_k k)) →
      Tendsto (fun k ↦ (canonicalFacetSubdivision (P_k k) (by decide)).maxAnisotropy)
        atTop (𝓝 0) →
      Tendsto
        (fun k ↦ graphSpectralGap (P_k k)
          (routedConductance (P_k k) (canonicalPullingTriangulation (P_k k) (by decide)))
          (canonicalPullingTriangulation (P_k k) (by decide)).baryWeight)
        atTop (𝓝 4)) := by
  let S_k : ∀ k : ℕ, FacetSubdivision (P_k k) := fun k ↦
    canonicalFacetSubdivision (P_k k) (by decide)
  let T_k : ∀ k : ℕ, PullingTriangulation (P_k k) := fun k ↦
    canonicalPullingTriangulation (P_k k) (by decide)
  have hmesh_S : Tendsto (fun k ↦ (S_k k).maxEdgeLen) atTop (𝓝 0) :=
    hMesh.congr fun k ↦ ((canonicalFacetSubdivision_gaps_eq (P_k k) (by decide)).1).symm
  -- Step 1: `h_k := minOriginFacetSupport (P_k k) (h0 k) → 1`:
  let h_k : ℕ → ℝ := fun k ↦ minOriginFacetSupport (P_k k) (h0 k)
  have hh_pos : ∀ k, 0 < h_k k := fun k ↦ minOriginFacetSupport_pos (P_k k) (h0 k)
  have hh_bounds : ∀ k, h_k k ≤ 1 ∧
      1 - (h_k k) ^ 2 ≤ (3 / (4 * θ₀ ^ 2)) * (S_k k).maxEdgeLen ^ 2 ∧
      (∀ x : BoundaryPoint (P_k k), h_k k ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 1) :=
    fun k ↦ inscribed3_facetSupport_and_norm_bounds (P_k k) (h0 k) (hInsc k) hθ₀ (hShape k)
  have hF_le1 : ∀ (k : ℕ) (F : (P_k k).Facet), originFacetSupport (P_k k) (h0 k) F ≤ 1 := by
    intro k F
    obtain ⟨z₀, hz₀⟩ := F.nonempty
    have hdim_F : (ExposedFace.ofFacet (P_k k) F).dim = 2 :=
      ExposedFace.ofFacet_dim (P_k k) (by decide) F
    obtain ⟨_, hcov_F, _⟩ :=
      pullSimplices_cover_and_vertices (P_k k) (canonicalVertOrder (P_k k)) 2
        (ExposedFace.ofFacet (P_k k) F) hdim_F
    have hz_face : z₀ ∈ (ExposedFace.ofFacet (P_k k) F).carrier := hz₀
    rw [hcov_F] at hz_face
    obtain ⟨σ_tup, hσ_tup, _⟩ := Set.mem_iUnion₂.mp hz_face
    let c : (S_k k).Cell := ⟨(F, σ_tup), hσ_tup⟩
    have hp_mem : ((S_k k).cellVertex c 0).1 ∈ F.carrier := by
      have h1 := (S_k k).image_carrier_subset c (((S_k k).simplex c).vertex 0)
        (((S_k k).simplex c).vertex_mem_carrier 0)
      rwa [(S_k k).chart_vertex_eq c 0] at h1
    calc originFacetSupport (P_k k) (h0 k) F
        = ⟪originFacetNormal (P_k k) (h0 k) F, ((S_k k).cellVertex c 0).1⟫ :=
          (inner_originFacetNormal_eq_on_facet (P_k k) (h0 k) F hp_mem).symm
      _ ≤ ‖originFacetNormal (P_k k) (h0 k) F‖ * ‖((S_k k).cellVertex c 0).1‖ :=
          real_inner_le_norm _ _
      _ = 1 := by rw [norm_originFacetNormal, hInsc k ((S_k k).cellVertex c 0), mul_one]
  have hh_sq_lim : Tendsto (fun k ↦ (h_k k) ^ 2) atTop (𝓝 1) := by
    have hlo_lim : Tendsto (fun k ↦ 1 - (3 / (4 * θ₀ ^ 2)) * (S_k k).maxEdgeLen ^ 2)
        atTop (𝓝 1) := by
      have hm2 : Tendsto (fun k ↦ (S_k k).maxEdgeLen ^ 2) atTop (𝓝 0) := by
        simpa using hmesh_S.pow 2
      simpa using tendsto_const_nhds.sub (hm2.const_mul (3 / (4 * θ₀ ^ 2)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim tendsto_const_nhds
      (fun k ↦ by linarith [(hh_bounds k).2.1])
      (fun k ↦ by simpa using pow_le_pow_left₀ (hh_pos k).le (hh_bounds k).1 2)
  have hh_lim : Tendsto h_k atTop (𝓝 1) := by
    have hsq := (Real.continuous_sqrt.tendsto 1).comp hh_sq_lim
    rw [Real.sqrt_one] at hsq
    exact hsq.congr fun k ↦ Real.sqrt_sq (hh_pos k).le
  -- Step 2: Squeeze `2 * (h_k k)^6 ≤ continuumSpectralGap (P_k k) ≤ p1SpectralGap ≤ 2 / α_k`:
  let α_k : ℕ → ℝ := fun k ↦ (h_k k) ^ 2 - 3 * ((1 - (h_k k) ^ 4) / (h_k k) ^ 4) ^ 2
  have hα_lim : Tendsto α_k atTop (𝓝 1) := by
    have hh4 : Tendsto (fun k ↦ (h_k k) ^ 4) atTop (𝓝 1) := by simpa using hh_lim.pow 4
    have hsub4 : Tendsto (fun k ↦ 1 - (h_k k) ^ 4) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hh4
    have hfrac : Tendsto (fun k ↦ (1 - (h_k k) ^ 4) / (h_k k) ^ 4) atTop (𝓝 0) := by
      have h := hsub4.div hh4 one_ne_zero
      rwa [zero_div] at h
    have herr : Tendsto (fun k ↦ 3 * ((1 - (h_k k) ^ 4) / (h_k k) ^ 4) ^ 2) atTop (𝓝 0) := by
      simpa using (hfrac.pow 2).const_mul 3
    simpa [α_k] using hh_sq_lim.sub herr
  have hev_α_pos : ∀ᶠ k in atTop, 0 < α_k k :=
    hα_lim.eventually (Ioi_mem_nhds zero_lt_one)
  have hlo_2 : Tendsto (fun k ↦ 2 * (h_k k) ^ 6) atTop (𝓝 2) := by
    simpa using (hh_lim.pow 6).const_mul 2
  have hhi_2 : Tendsto (fun k ↦ 2 / α_k k) atTop (𝓝 2) := by
    have h := (tendsto_const_nhds (x := (2 : ℝ))).div hα_lim one_ne_zero
    rwa [div_one] at h
  have hcont_ge : ∀ k, 2 * (h_k k) ^ 6 ≤ continuumSpectralGap (P_k k) :=
    fun k ↦ inscribed3_continuumSpectralGap_ge (P_k k) (h0 k) (hh_bounds k).2.2 (hF_le1 k)
  have hp1_ge : ∀ k, continuumSpectralGap (P_k k) ≤ (S_k k).p1SpectralGap :=
    fun k ↦ (S_k k).p1SpectralGap_ge_continuumSpectralGap
  have hp1_mul_le : ∀ k, (S_k k).p1SpectralGap * α_k k ≤ 2 :=
    fun k ↦ (inscribed3_area_and_p1SpectralGap_le (P_k k) (h0 k) (hh_bounds k).2.2 (hF_le1 k)).2
  have hp1_le_div : ∀ᶠ k in atTop, (S_k k).p1SpectralGap ≤ 2 / α_k k :=
    hev_α_pos.mono fun k hk ↦ (le_div_iff₀ hk).mpr (hp1_mul_le k)
  have hcont_lim : Tendsto (fun k ↦ continuumSpectralGap (P_k k)) atTop (𝓝 2) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_2 hhi_2
      (Eventually.of_forall hcont_ge)
      (hp1_le_div.mono fun k hk ↦ (hp1_ge k).trans hk)
  have hp1_S_lim : Tendsto (fun k ↦ (S_k k).p1SpectralGap) atTop (𝓝 2) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_2 hhi_2
      (Eventually.of_forall fun k ↦ (hcont_ge k).trans (hp1_ge k))
      hp1_le_div
  have hp1_T_lim : Tendsto (fun k ↦ p1SpectralGap (T_k k).toIntrinsicDeltaComplex)
      atTop (𝓝 2) :=
    hp1_S_lim.congr fun k ↦ (canonicalFacetSubdivision_gaps_eq (P_k k) (by decide)).2.2.2.2.1
  -- Step 3: `cotanSpectralGap → 2` via `cotanSpectralGap_bounds`:
  have hcot_S_lim : Tendsto (fun k ↦ (S_k k).cotanSpectralGap) atTop (𝓝 2) := by
    set c_d : ℝ := ((3 : ℝ) - 1) / (2 * ((3 : ℝ) + 1))
    have hden : Tendsto (fun k ↦ 1 + c_d * (S_k k).maxEdgeLen ^ 2 * (S_k k).p1SpectralGap)
        atTop (𝓝 1) := by
      have hm2 : Tendsto (fun k ↦ (S_k k).maxEdgeLen ^ 2) atTop (𝓝 0) := by
        simpa using hmesh_S.pow 2
      have hprod : Tendsto (fun k ↦ c_d * (S_k k).maxEdgeLen ^ 2 * (S_k k).p1SpectralGap)
          atTop (𝓝 0) := by
        simpa using (hm2.const_mul c_d).mul hp1_S_lim
      simpa using tendsto_const_nhds.add hprod
    have hlo_cot : Tendsto
        (fun k ↦ (S_k k).p1SpectralGap /
          (1 + c_d * (S_k k).maxEdgeLen ^ 2 * (S_k k).p1SpectralGap)) atTop (𝓝 2) := by
      have h := hp1_S_lim.div hden one_ne_zero
      rwa [div_one] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_cot hp1_S_lim
      (fun k ↦ ((S_k k).cotanSpectralGap_bounds).1)
      (fun k ↦ ((S_k k).cotanSpectralGap_bounds).2)
  have hcot_T_lim : Tendsto (fun k ↦ cotanSpectralGap (T_k k).toIntrinsicDeltaComplex)
      atTop (𝓝 2) :=
    hcot_S_lim.congr fun k ↦ (canonicalFacetSubdivision_gaps_eq (P_k k) (by decide)).2.2.2.2.2
  -- Step 4: Asymptotically equilateral simplicial `graphSpectralGap → 4`:
  refine ⟨hcont_lim, hp1_T_lim, hcot_T_lim, fun hSimp hAniso ↦ ?_⟩
  have hAniso_S : Tendsto (fun k ↦ (S_k k).maxAnisotropy) atTop (𝓝 0) := hAniso
  let η_k : ℕ → ℝ := fun k ↦ (S_k k).maxAnisotropy / (1 + (S_k k).maxAnisotropy)
  have hη_nn : ∀ k, 0 ≤ η_k k := fun k ↦
    div_nonneg (S_k k).maxAnisotropy_nonneg (by linarith [(S_k k).maxAnisotropy_nonneg])
  have hη_lim : Tendsto η_k atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ 1 + (S_k k).maxAnisotropy) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hAniso_S
    have h := hAniso_S.div h1 one_ne_zero
    rwa [zero_div] at h
  have hev_η : ∀ᶠ k in atTop, 8 * ((3 : ℕ) : ℝ) ^ 2 * η_k k ≤ 1 / 2 := by
    have h1 : Tendsto (fun k ↦ 8 * ((3 : ℕ) : ℝ) ^ 2 * η_k k) atTop (𝓝 0) := by
      simpa using hη_lim.const_mul (8 * ((3 : ℕ) : ℝ) ^ 2)
    exact (h1.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ hk ↦ hk.le
  have hedge_η : ∀ (k : ℕ) (c : (S_k k).Cell) (i j : Fin 3), i ≠ j →
      (1 - η_k k) * maxSimplexEdge ((S_k k).simplex c) ≤
        ‖((S_k k).simplex c).vertex i - ((S_k k).simplex c).vertex j‖ := by
    intro k c i j hij
    set α := (S_k k).maxAnisotropy
    have h1α_pos : 0 < 1 + α := by linarith [(S_k k).maxAnisotropy_nonneg]
    have hm_pos := minSimplexEdge_pos_of_polytope (P_k k) ((S_k k).simplex c) (by decide)
    have hle_α : maxSimplexEdge ((S_k k).simplex c) /
        minSimplexEdge ((S_k k).simplex c) (by decide) ≤ 1 + α := by
      linarith [(S_k k).anisotropy_cell_le c]
    have h1m : 1 - η_k k = 1 / (1 + α) := by
      change 1 - α / (1 + α) = 1 / (1 + α); field_simp [h1α_pos.ne']; ring
    rw [h1m, one_div_mul_eq_div]
    have hdiv_le : maxSimplexEdge ((S_k k).simplex c) / (1 + α) ≤
        minSimplexEdge ((S_k k).simplex c) (by decide) := by
      rw [div_le_iff₀ h1α_pos]
      have := (div_le_iff₀ hm_pos).mp hle_α
      linarith
    exact hdiv_le.trans (minSimplexEdge_le_norm_vertex_sub (P_k k) ((S_k k).simplex c)
      (by decide) hij)
  have hlo_4 : Tendsto
      (fun k ↦ ((((3 : ℕ) : ℝ) - 1) / (1 + 8 * ((3 : ℕ) : ℝ) ^ 2 * η_k k)) *
        (S_k k).cotanSpectralGap)
      atTop (𝓝 4) := by
    have h1 : Tendsto (fun k ↦ 1 + 8 * ((3 : ℕ) : ℝ) ^ 2 * η_k k) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hη_lim.const_mul (8 * ((3 : ℕ) : ℝ) ^ 2))
    have h2 : Tendsto (fun k ↦ (((3 : ℕ) : ℝ) - 1) / (1 + 8 * ((3 : ℕ) : ℝ) ^ 2 * η_k k))
        atTop (𝓝 2) := by
      have h := (tendsto_const_nhds (x := ((3 : ℕ) : ℝ) - 1)).div h1 one_ne_zero
      rwa [show (((3 : ℕ) : ℝ) - 1) / 1 = 2 by norm_num] at h
    have hm := h2.mul hcot_S_lim
    rwa [show (2 : ℝ) * 2 = 4 by norm_num] at hm
  have hhi_4 : Tendsto
      (fun k ↦ ((((3 : ℕ) : ℝ) - 1) / (1 - 8 * ((3 : ℕ) : ℝ) ^ 2 * η_k k)) *
        (S_k k).cotanSpectralGap)
      atTop (𝓝 4) := by
    have h1 : Tendsto (fun k ↦ 1 - 8 * ((3 : ℕ) : ℝ) ^ 2 * η_k k) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hη_lim.const_mul (8 * ((3 : ℕ) : ℝ) ^ 2))
    have h2 : Tendsto (fun k ↦ (((3 : ℕ) : ℝ) - 1) / (1 - 8 * ((3 : ℕ) : ℝ) ^ 2 * η_k k))
        atTop (𝓝 2) := by
      have h := (tendsto_const_nhds (x := ((3 : ℕ) : ℝ) - 1)).div h1 one_ne_zero
      rwa [show (((3 : ℕ) : ℝ) - 1) / 1 = 2 by norm_num] at h
    have hm := h2.mul hcot_S_lim
    rwa [show (2 : ℝ) * 2 = 4 by norm_num] at hm
  have halt_lim : Tendsto (fun k ↦ (S_k k).altitudeSpectralGap) atTop (𝓝 4) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_4 hhi_4
      (hev_η.mono fun k hk ↦
        ((S_k k).altitudeSpectralGap_bounds_of_anisotropy (hη_nn k) hk (hedge_η k)).1)
      (hev_η.mono fun k hk ↦
        ((S_k k).altitudeSpectralGap_bounds_of_anisotropy (hη_nn k) hk (hedge_η k)).2)
  exact halt_lim.congr fun k ↦
    canonicalFacetSubdivision_altitudeSpectralGap_eq_of_simplicial (P_k k) (by decide) (hSimp k)

end SphericalSpectralConvergence

/-- **Proposition `prop:spectral-convergence` (`AlexandrovSpectralPolytopes-2026.tex` L708–723,
Spectral Convergence and Equilateral Altitude Ratio)**:
bundles Part (1) (facet-subdividing refinements `S_k` on any convex $d$-polytope `P`, `3 ≤ d`) and
Part (2) (inscribed $3$-polytopes `P_k` on $S^2$ and equilateral factor-$2$ conductance/gap
identities). -/
theorem prop_spectral_convergence {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) :
    (∀ (S_k : ℕ → FacetSubdivision P),
      Tendsto (fun k ↦ (S_k k).maxEdgeLen) atTop (𝓝 0) →
      ∀ {θ₀ : ℝ}, 0 < θ₀ →
      (∀ (k : ℕ) (c : (S_k k).Cell) (i : Fin d),
        θ₀ * maxSimplexEdge ((S_k k).simplex c) ≤ simplexAltitude ((S_k k).simplex c) i) →
      Tendsto (fun k ↦ (S_k k).p1SpectralGap) atTop (𝓝 (continuumSpectralGap P)) ∧
      Tendsto (fun k ↦ (S_k k).cotanSpectralGap) atTop (𝓝 (continuumSpectralGap P)) ∧
      (Tendsto (fun k ↦ (S_k k).maxAnisotropy) atTop (𝓝 0) →
        Tendsto (fun k ↦ (S_k k).altitudeSpectralGap) atTop
          (𝓝 (((d : ℝ) - 1) * continuumSpectralGap P)))) ∧
    (∀ (P_k : ℕ → ConvexPolytope 3)
      (h0 : ∀ k : ℕ, (0 : Euc 3) ∈ interior (P_k k).carrier),
      (∀ (k : ℕ) (v : (P_k k).Vertex), ‖v.1‖ = 1) →
      ∀ {θ₀ : ℝ}, 0 < θ₀ →
      (∀ (k : ℕ) (c : (canonicalPullingTriangulation (P_k k) (by decide)).Cell) (i : Fin 3),
        θ₀ * maxSimplexEdge ((canonicalPullingTriangulation (P_k k) (by decide)).simplex c) ≤
          simplexAltitude ((canonicalPullingTriangulation (P_k k) (by decide)).simplex c) i) →
      Tendsto
        (fun k ↦
          (canonicalPullingTriangulation (P_k k) (by decide)).toIntrinsicDeltaComplex.maxEdgeLen)
        atTop (𝓝 0) →
      Tendsto (fun k ↦ continuumSpectralGap (P_k k)) atTop (𝓝 2) ∧
      Tendsto
        (fun k ↦ p1SpectralGap
          (canonicalPullingTriangulation (P_k k) (by decide)).toIntrinsicDeltaComplex)
        atTop (𝓝 2) ∧
      Tendsto
        (fun k ↦ cotanSpectralGap
          (canonicalPullingTriangulation (P_k k) (by decide)).toIntrinsicDeltaComplex)
        atTop (𝓝 2) ∧
      ((∀ k : ℕ, IsSimplicialPolytope (P_k k)) →
        Tendsto (fun k ↦ (canonicalFacetSubdivision (P_k k) (by decide)).maxAnisotropy)
          atTop (𝓝 0) →
        Tendsto
          (fun k ↦ graphSpectralGap (P_k k)
            (routedConductance (P_k k) (canonicalPullingTriangulation (P_k k) (by decide)))
            (canonicalPullingTriangulation (P_k k) (by decide)).baryWeight)
          atTop (𝓝 4))) ∧
    (∀ (Q : ConvexPolytope 3), IsSimplicialPolytope Q →
      ∀ (T : PullingTriangulation Q),
      (∀ c : T.Cell, IsRegularSimplex (T.simplex c)) →
      (∀ u v : Q.Vertex,
        routedConductance Q T u v = 2 * T.toIntrinsicDeltaComplex.cotanWeight u v) ∧
      graphSpectralGap Q (routedConductance Q T) T.baryWeight =
        2 * cotanSpectralGap T.toIntrinsicDeltaComplex) :=
  ⟨fun S_k hmesh _ hθ₀ hshape ↦ prop_spectral_convergence_part1 P hd S_k hmesh hθ₀ hshape,
   fun P_k h0 hInsc _ hθ₀ hShape hMesh ↦
     prop_spectral_convergence_part2 P_k h0 hInsc hθ₀ hShape hMesh,
   fun Q hSimp T hReg ↦ equilateral_dim3_routedConductance_and_gap Q hSimp T hReg⟩

/-! ### 6. MainTheorem A (`thm_poincare_spectral_gap`) -/

/-- **MainTheorem A (`thm:poincare-spectral-gap`, `AlexandrovSpectralPolytopes-2026.tex`
L592–651): Conforming $P_1$, Delaunay, and $1$-Skeleton Spectral Gaps**.

For every full-dimensional compact convex $d$-polytope `P : ConvexPolytope d` (`3 ≤ d`), with zero
uninstantiated geometric typeclasses:
1. **Part (1) — Lossless Conforming $P_1$ Rayleigh–Ritz Bound (`eq:thmA-p1`)**:
   `π^2 / D_∂P^2 ≤ continuumSpectralGap P ≤ p1SpectralGap T` for all `T : IntrinsicDeltaComplex P`.
2. **Part (2) — Mass-Lumping Estimate, Lumped Cotangent Lower Bounds (`eq:thmA-cot`), and 3D
   Delaunay Positivity**:
   for every `T : IntrinsicDeltaComplex P` and `m_bar`-mean-zero `f : P.Vertex → ℝ`,
   `0 ≤ Var_{m_bar}(f) - M^T(f) ≤ ((d - 1)/(2(d + 1))) * L_T(T)^2 * E_{P1}^T(f)`,
   `cotanSpectralGap T ≤ p1SpectralGap T`, the two-branch bounds `eq:thmA-cot` hold, non-obtuse
   model simplices have `0 ≤ cotanWeight T u v`, and in dimension $3$ every `D : IntrinsicDelaunay3`
   satisfies `0 ≤ delaunayEdgeWeight D s` and `0 ≤ cotanWeight D u v`.
3. **Part (3) — Strictly Positive Facet-Routed $1$-Skeleton Conductances & Conditioning Bounds
   (`eq:routed-conductances`, `eq:gamma-std-conditioning`)**:
   `P` admits a vertex-preserving `PullingTriangulation P`, and for each
   `T : PullingTriangulation P`,
   `0 < routedConductance P T a b` on every edge `{a, b}` of `P.oneSkeleton`,
   `π^2 / ((d + 1) D_∂P^2) ≤ cotanSpectralGap T ≤ graphSpectralGap P (routedConductance P T) m`,
   `1 ≤ routingLoad P T`, `maxConductanceDeg P T ≤ d(d - 1) ν_route(T) / a_min(T)^2`,
   `spectralGapStd P T ≥ (π^2 / (d(d^2 - 1) ν_route(T))) * (a_min(T) / D_∂P)^2`, and when `P` is
   simplicial, `routingLoad P T = 1`.
4. **Part (4) — Refinement Spectral Convergence**:
   along any shape-regular sequence `S_k : ℕ → FacetSubdivision P` with `maxEdgeLen → 0`, both
   `p1SpectralGap` and `cotanSpectralGap` converge to `continuumSpectralGap P`. -/
theorem thm_poincare_spectral_gap {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) :
    -- Part (1): Continuum & lossless conforming P1 Rayleigh–Ritz bounds (`eq:thmA-p1`)
    (Real.pi ^ 2 / (boundaryDiam P) ^ 2 ≤ continuumSpectralGap P ∧
      ∀ T : IntrinsicDeltaComplex P,
        continuumSpectralGap P ≤ p1SpectralGap T ∧
        Real.pi ^ 2 / (boundaryDiam P) ^ 2 ≤ p1SpectralGap T) ∧
    -- Part (2): Mass-lumping estimate, cotangent lower bounds (`eq:thmA-cot`), & Delaunay >= 0
    ((∀ (T : IntrinsicDeltaComplex P) (f : P.Vertex → ℝ),
        T.baryMean f = 0 →
        0 ≤ T.baryVar f - T.massForm f ∧
        T.baryVar f - T.massForm f ≤
          (((d : ℝ) - 1) / (2 * ((d : ℝ) + 1))) * T.maxEdgeLen ^ 2 * T.dirichletEnergyP1 f) ∧
      (∀ T : IntrinsicDeltaComplex P,
        cotanSpectralGap T ≤ p1SpectralGap T ∧
        max (continuumSpectralGap P / ((d : ℝ) + 1))
          (continuumSpectralGap P /
            (1 + (((d : ℝ) - 1) / (2 * ((d : ℝ) + 1))) * T.maxEdgeLen ^ 2 *
              continuumSpectralGap P)) ≤ cotanSpectralGap T ∧
        max (Real.pi ^ 2 / (((d : ℝ) + 1) * (boundaryDiam P) ^ 2))
          (Real.pi ^ 2 /
            ((boundaryDiam P) ^ 2 +
              (((d : ℝ) - 1) / (2 * ((d : ℝ) + 1))) * Real.pi ^ 2 * T.maxEdgeLen ^ 2)) ≤
          cotanSpectralGap T ∧
        ((∀ (c : T.Cell) (i j : Fin d), i < j →
            0 ≤ -⟪baryGrad (T.simplex c) i, baryGrad (T.simplex c) j⟫) →
          ∀ u v : P.Vertex, 0 ≤ T.cotanWeight u v)) ∧
      (∀ (Q : ConvexPolytope 3) (D : IntrinsicDelaunay3 Q),
        (∀ s : D.Cell × Fin 3, 0 ≤ D.delaunayEdgeWeight s) ∧
        (∀ u v : Q.Vertex, 0 ≤ D.cotanWeight u v))) ∧
    -- Part (3): Existence of pulling triangulation, positive routed conductances, & conditioning
    ((∃ T : PullingTriangulation P,
        (∀ a b : P.Vertex, P.oneSkeleton.Adj a b → 0 < routedConductance P T a b) ∧
        (Real.pi ^ 2 / ((d : ℝ) * ((d : ℝ) ^ 2 - 1) * routingLoad P T)) *
            (minSimplexAltitude T.toIntrinsicDeltaComplex / boundaryDiam P) ^ 2 ≤
          spectralGapStd P T) ∧
      ∀ T : PullingTriangulation P,
        (∀ a b : P.Vertex, P.oneSkeleton.Adj a b → 0 < routedConductance P T a b) ∧
        cotanSpectralGap T.toIntrinsicDeltaComplex ≤
          graphSpectralGap P (routedConductance P T) T.baryWeight ∧
        Real.pi ^ 2 / (((d : ℝ) + 1) * (boundaryDiam P) ^ 2) ≤
          graphSpectralGap P (routedConductance P T) T.baryWeight ∧
        1 ≤ routingLoad P T ∧
        maxConductanceDeg P T ≤
          (d : ℝ) * ((d : ℝ) - 1) * routingLoad P T /
            (minSimplexAltitude T.toIntrinsicDeltaComplex) ^ 2 ∧
        Real.pi ^ 2 / (((d : ℝ) + 1) * maxConductanceDeg P T * (boundaryDiam P) ^ 2) ≤
          spectralGapStd P T ∧
        (Real.pi ^ 2 / ((d : ℝ) * ((d : ℝ) ^ 2 - 1) * routingLoad P T)) *
            (minSimplexAltitude T.toIntrinsicDeltaComplex / boundaryDiam P) ^ 2 ≤
          spectralGapStd P T ∧
        (IsSimplicialPolytope P →
          routingLoad P T = 1 ∧
          maxConductanceDeg P T ≤
            (d : ℝ) * ((d : ℝ) - 1) / (minSimplexAltitude T.toIntrinsicDeltaComplex) ^ 2 ∧
          (Real.pi ^ 2 / ((d : ℝ) * ((d : ℝ) ^ 2 - 1))) *
              (minSimplexAltitude T.toIntrinsicDeltaComplex / boundaryDiam P) ^ 2 ≤
            spectralGapStd P T)) ∧
    -- Part (4): Spectral convergence under shape-regular facet refinement
    (∀ (S_k : ℕ → FacetSubdivision P),
      Tendsto (fun k ↦ (S_k k).maxEdgeLen) atTop (𝓝 0) →
      ∀ {θ₀ : ℝ}, 0 < θ₀ →
      (∀ (k : ℕ) (c : (S_k k).Cell) (i : Fin d),
        θ₀ * maxSimplexEdge ((S_k k).simplex c) ≤ simplexAltitude ((S_k k).simplex c) i) →
      Tendsto (fun k ↦ (S_k k).p1SpectralGap) atTop (𝓝 (continuumSpectralGap P)) ∧
      Tendsto (fun k ↦ (S_k k).cotanSpectralGap) atTop (𝓝 (continuumSpectralGap P))) := by
  have hpart3_univ : ∀ T : PullingTriangulation P,
      (∀ a b : P.Vertex, P.oneSkeleton.Adj a b → 0 < routedConductance P T a b) ∧
      cotanSpectralGap T.toIntrinsicDeltaComplex ≤
        graphSpectralGap P (routedConductance P T) T.baryWeight ∧
      Real.pi ^ 2 / (((d : ℝ) + 1) * (boundaryDiam P) ^ 2) ≤
        graphSpectralGap P (routedConductance P T) T.baryWeight ∧
      1 ≤ routingLoad P T ∧
      maxConductanceDeg P T ≤
        (d : ℝ) * ((d : ℝ) - 1) * routingLoad P T /
          (minSimplexAltitude T.toIntrinsicDeltaComplex) ^ 2 ∧
      Real.pi ^ 2 / (((d : ℝ) + 1) * maxConductanceDeg P T * (boundaryDiam P) ^ 2) ≤
        spectralGapStd P T ∧
      (Real.pi ^ 2 / ((d : ℝ) * ((d : ℝ) ^ 2 - 1) * routingLoad P T)) *
          (minSimplexAltitude T.toIntrinsicDeltaComplex / boundaryDiam P) ^ 2 ≤
        spectralGapStd P T ∧
      (IsSimplicialPolytope P →
        routingLoad P T = 1 ∧
        maxConductanceDeg P T ≤
          (d : ℝ) * ((d : ℝ) - 1) / (minSimplexAltitude T.toIntrinsicDeltaComplex) ^ 2 ∧
        (Real.pi ^ 2 / ((d : ℝ) * ((d : ℝ) ^ 2 - 1))) *
            (minSimplexAltitude T.toIntrinsicDeltaComplex / boundaryDiam P) ^ 2 ≤
          spectralGapStd P T) := fun T ↦ by
    have hcond := spectralGapStd_ge_conditioning P T
    exact ⟨fun a b hadj ↦ routedConductance_pos P T hadj,
      graphSpectralGap_routed_ge_cotanSpectralGap P T,
      graphSpectralGap_routed_ge_pi_sq P T,
      one_le_routingLoad P T,
      maxConductanceDeg_le P T,
      hcond.1,
      hcond.2.trans hcond.1,
      fun hS ↦ spectralGapStd_simplicial_bounds P T hS⟩
  obtain ⟨T₀⟩ := exists_pullingTriangulation P hd
  refine ⟨⟨continuumSpectralGap_ge_pi_sq P hd, fun T ↦
      ⟨p1SpectralGap_ge_continuumSpectralGap T, p1SpectralGap_ge_pi_sq T⟩⟩,
    ⟨fun T _f hf ↦ mass_lumping_deficit_bounds T hf,
      fun T ↦ ⟨cotanSpectralGap_le_p1SpectralGap T,
        (cotanSpectralGap_ge_max T).1,
        (cotanSpectralGap_ge_max T).2.trans (cotanSpectralGap_ge_max T).1,
        fun hno u v ↦ T.cotanWeight_nonneg_of_nonobtuse hno u v⟩,
      fun _Q D ↦ ⟨fun s ↦ D.delaunayEdgeWeight_nonneg s, fun u v ↦ D.cotanWeight_nonneg u v⟩⟩,
    ⟨⟨T₀, (hpart3_univ T₀).1, (hpart3_univ T₀).2.2.2.2.2.2.1⟩, hpart3_univ⟩,
    fun S_k hmesh _ hθ₀ hshape ↦
      ⟨(prop_spectral_convergence_part1 P hd S_k hmesh hθ₀ hshape).1,
       (prop_spectral_convergence_part1 P hd S_k hmesh hθ₀ hshape).2.1⟩⟩

end RoughRicciPolytopes

end
