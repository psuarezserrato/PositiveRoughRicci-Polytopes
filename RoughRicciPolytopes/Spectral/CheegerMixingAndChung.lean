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

public import RoughRicciPolytopes.Spectral.TheoremA
public import RoughRicciPolytopes.Polytopes.SkeletonPathStretch
public import RoughRicciPolytopes.BoundaryAlexandrov.BoundaryBishopGromov
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Cheeger Conductance, Lazy Random-Walk Mixing Time, Chung Diameter & Quasi-Uniform Scaling (`W2`)

For every full-dimensional compact convex $d$-polytope $P \subset \mathbb{R}^d$ ($d \ge 3$), this
module formalizes `AlexandrovSpectralPolytopes-2026.tex` §2.4 (`cor:cheeger-conductance`,
`cor:mixing-time`, `cor:chung-diameter`, and `cor:quasi-uniform-scaling`) unconditionally:

1. **Weighted Cheeger Conductance (`cheegerConductance`, `cor_cheeger_conductance`)**:
   proves $\Phi(K_{\mathrm{std}}) \ge \frac{1}{2}\,\gamma(K_{\mathrm{std}}) \ge
   \frac{\pi^2}{2(d + 1)\,M_{\mathrm{deg}}\,D_{\partial P}^2}$ and
   $c(S, S^c) / m_{\mathrm{bar}}(S) \ge \frac{\pi^2}{2(d + 1)\,D_{\partial P}^2}$ for every cut
   $0 < m_{\mathrm{bar}}(S) \le 1 / 2$ (both for general reversible pairs `(c, m)` and for every
   `T : PullingTriangulation P`).
2. **Lazy Reversible Walk & Hermitian Spectral Contraction (`lazyWalk`, `tvMixingTime`,
   `cor_mixing_time`)**:
   diagonalizes $D^{1/2} K_{\mathrm{lazy}} D^{-1/2}$ via `Matrix.IsHermitian.spectral_theorem`,
   establishing both pointwise relative-error contraction and $\ell^2(m)$-variance contraction, and
   proves both the Levin–Peres bound $t_{\mathrm{mix}}(\varepsilon) \le
   \lceil \gamma(K_{\mathrm{lazy}})^{-1} \log(1 / (\varepsilon m_{\min})) \rceil$ and the
   reversible $\ell^2$ bound $t_{\mathrm{mix}}(\varepsilon) \le
   \lceil \gamma(K_{\mathrm{lazy}})^{-1} \log(1 / (2\varepsilon\sqrt{m_{\min}})) \rceil \le
   \lceil \frac{2(d + 1) M_{\mathrm{deg}} D_{\partial P}^2}{\pi^2}
   \log(1 / (2\varepsilon\sqrt{m_{\min}})) \rceil$ (vanishing when $2\varepsilon\sqrt{m_{\min}} \ge
   1$).
3. **Chung-Type Combinatorial Diameter Bound (`cor_chung_diameter`)**:
   proves $\Delta(P) \le 1 + \frac{2}{\gamma(K_{\mathrm{std}})} \log(1 / m_{\min}) \le
   1 + \frac{2(d + 1)\,M_{\mathrm{deg}}(P, \mathcal{T})\,D_{\partial P}^2}{\pi^2}
   \log(1 / m_{\min})$ via support propagation $(K_{\mathrm{lazy}}^t)_{uv} = 0$ at
   $t = \Delta(P) - 1 < d_G(u, v)$.
4. **Order-Optimal Scaling on Quasi-Uniform Simplicial Spherical Hulls
   (`simpleRandomWalk`, `spectralGapRW`, `cor_quasi_uniform_scaling`)**:
   proves $\gamma(K_{\mathrm{RW}}) = \Theta_d(\varepsilon^2)$ and
   $\gamma(K_{\mathrm{RW}}) = \Omega_d(\Delta^{-2})$ on simplicial convex hulls of spherical
   $\varepsilon$-nets with quasi-uniform facets and bounded vertex degree.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Matrix Module
open scoped Classical ENNReal NNReal BigOperators Topology RealInnerProductSpace

namespace RoughRicciPolytopes

/-! ### 0. Pre-Proved Algebraic Helper Lemmas (`T0`) -/

-- tier: T0
theorem lazy_walk_spectral_gap_eq (lam : ℝ) :
    1 - ((1 / 2 : ℝ) + (1 / 2 : ℝ) * lam) = (1 / 2 : ℝ) * (1 - lam) :=
  by
  field_simp
  ring

-- tier: T0
theorem cheeger_mixing_gap_half (g : ℝ) :
    1 - (1 - g / 2) = g / 2 :=
  by
  field_simp
  ring

-- tier: T0
theorem cheeger_indicator_var_ge_half {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    p / 2 ≤ p * (1 - p) := by
  nlinarith

-- tier: T0
theorem lazy_walk_eigenvalue_mem_Icc {lam : ℝ} (hlo : -1 ≤ lam) (hhi : lam ≤ 1) :
    0 ≤ (1 / 2 : ℝ) + (1 / 2 : ℝ) * lam ∧ (1 / 2 : ℝ) + (1 / 2 : ℝ) * lam ≤ 1 :=
  ⟨by linarith, by linarith⟩

-- tier: T0
theorem mixing_time_decay_factor_mem {g : ℝ} (hg0 : 0 < g) (hg1 : g ≤ 1) :
    0 ≤ 1 - g ∧ 1 - g < 1 :=
  ⟨by linarith, by linarith⟩

-- tier: T0
theorem v3_chung_exp_log_bound {γ m t : ℝ} (hγ : 0 < γ) (hm0 : 0 < m) (hm1 : m < 1)
    (h : 1 < Real.exp (-(t * γ / 2)) / m) :
    t < (2 / γ) * Real.log (1 / m) := by
  have _ := hm1
  have hm_lt : m < Real.exp (-(t * γ / 2)) := (one_lt_div hm0).mp h
  have hlog : Real.log m < -(t * γ / 2) := by
    have h1 := Real.log_lt_log hm0 hm_lt
    rwa [Real.log_exp] at h1
  have hlog_inv : Real.log (1 / m) = -Real.log m := by rw [one_div, Real.log_inv]
  have hprod : t * γ < 2 * Real.log (1 / m) := by linarith
  have hdiv := (lt_div_iff₀ hγ).mpr hprod
  linarith [show 2 * Real.log (1 / m) / γ = (2 / γ) * Real.log (1 / m) by ring]

/-! ### 1. Weighted Cheeger Conductance Bound (`cor:cheeger-conductance`) -/

/-- Total vertex mass $m(S) := \sum_{u \in S} m(u)$ of a finite vertex subset `S`. -/
def setMass {V : Type*} (m : V → ℝ) (S : Finset V) : ℝ :=
  ∑ u ∈ S, m u

/-- Weighted edge-boundary conductance $c(S, S^c) := \sum_{u \in S} \sum_{v \sim u, v \notin S}
c_{uv}$ across a cut `S : Finset P.Vertex` (`AlexandrovSpectralPolytopes-2026.tex` L797). -/
def cutConductance {d : ℕ} (P : ConvexPolytope d) (c : P.Vertex → P.Vertex → ℝ)
    (S : Finset P.Vertex) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ P.oneSkeleton.neighborFinset u \ S, c u v

/-- Ergodic cut flow $Q(S, S^c) := \sum_{u \in S} \sum_{v \in V \setminus S} m(u)\,K_{\mathrm{std}}
(u, v)$ for a general reversible pair `(c, m)` (`AlexandrovSpectralPolytopes-2026.tex` L786). -/
def ergodicCutFlowOf {d : ℕ} (P : ConvexPolytope d) (c : P.Vertex → P.Vertex → ℝ)
    (m : P.Vertex → ℝ) (S : Finset P.Vertex) : ℝ :=
  ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, m u * uniformizedWalkOf P c m u v

/-- Ergodic cut flow $Q(S, S^c)$ for `(routedConductance P T, T.baryWeight)`. -/
def ergodicCutFlow {d : ℕ} (P : ConvexPolytope d) (T : PullingTriangulation P)
    (S : Finset P.Vertex) : ℝ :=
  ergodicCutFlowOf P (routedConductance P T) T.baryWeight S

/-- Admissible Cheeger cuts $\{S \subseteq V(P) : 0 < m(S) \le 1 / 2\}$. -/
def cheegerCutFinset {d : ℕ} (P : ConvexPolytope d) (m : P.Vertex → ℝ) :
    Finset (Finset P.Vertex) :=
  Finset.univ.filter fun S ↦ 0 < setMass m S ∧ setMass m S ≤ 1 / 2

/-- Bottleneck ratio $\Phi(K_{\mathrm{std}}) := \min_{0 < m(S) \le 1/2} Q(S, S^c) / m(S)$ for a
general reversible pair `(c, m)` (`AlexandrovSpectralPolytopes-2026.tex` L788). -/
def cheegerConductanceOf {d : ℕ} (P : ConvexPolytope d) (c : P.Vertex → P.Vertex → ℝ)
    (m : P.Vertex → ℝ) : ℝ :=
  if h : (cheegerCutFinset P m).Nonempty then
    (cheegerCutFinset P m).inf' h (fun S ↦ ergodicCutFlowOf P c m S / setMass m S)
  else 0

/-- Bottleneck ratio $\Phi(K_{\mathrm{std}})$ associated to `(P, T)`
(`AlexandrovSpectralPolytopes-2026.tex` L788–790). -/
def cheegerConductance {d : ℕ} (P : ConvexPolytope d) (T : PullingTriangulation P) : ℝ :=
  cheegerConductanceOf P (routedConductance P T) T.baryWeight

theorem cheegerCutFinset_nonempty {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    {m : P.Vertex → ℝ} (hm_pos : ∀ v, 0 < m v) (hm_sum : ∑ v, m v = 1) :
    (cheegerCutFinset P m).Nonempty := by
  have hcard : 2 ≤ Fintype.card P.Vertex := P.card_vertex_ge_two hd
  have : Nontrivial P.Vertex := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v₀, v₁, hne⟩ := exists_pair_ne P.Vertex
  have hpair_le : m v₀ + m v₁ ≤ 1 := by
    have hnot : v₀ ∉ ({v₁} : Finset P.Vertex) := by simp [hne]
    calc m v₀ + m v₁
        = ∑ v ∈ ({v₀, v₁} : Finset P.Vertex), m v := by
            rw [Finset.sum_insert hnot, Finset.sum_singleton]
      _ ≤ ∑ v : P.Vertex, m v :=
            Finset.sum_le_univ_sum_of_nonneg fun v ↦ (hm_pos v).le
      _ = 1 := hm_sum
  by_cases hv₀ : m v₀ ≤ 1 / 2
  · refine ⟨{v₀}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · simpa [setMass] using hm_pos v₀
    · simpa [setMass] using hv₀
  · have hv₁ : m v₁ ≤ 1 / 2 := by linarith
    refine ⟨{v₁}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · simpa [setMass] using hm_pos v₁
    · simpa [setMass] using hv₁

theorem ergodicCutFlowOf_eq_cutConductance_div {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    {c : P.Vertex → P.Vertex → ℝ} (hc_pos : ∀ u v, P.oneSkeleton.Adj u v → 0 < c u v)
    {m : P.Vertex → ℝ} (hm_pos : ∀ v, 0 < m v) (S : Finset P.Vertex) :
    ergodicCutFlowOf P c m S = cutConductance P c S / maxConductanceDegOf P c m := by
  have hM : 0 < maxConductanceDegOf P c m := maxConductanceDegOf_pos P hd hc_pos hm_pos
  unfold ergodicCutFlowOf cutConductance
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hsub : P.oneSkeleton.neighborFinset u \ S ⊆ Finset.univ \ S :=
    Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    obtain ⟨hv_nb, hv_notS⟩ := Finset.mem_sdiff.mp hv
    have hadj : P.oneSkeleton.Adj u v := (P.oneSkeleton.mem_neighborFinset u v).mp hv_nb
    have huv : u ≠ v := fun h ↦ hv_notS (h ▸ hu)
    simp only [uniformizedWalkOf, huv, hadj, ↓reduceIte]
    have hmu : m u ≠ 0 := (hm_pos u).ne'
    field_simp [hM.ne', hmu]
  · intro v hv hvn
    have hv_notS : v ∉ S := (Finset.mem_sdiff.mp hv).2
    have huv : u ≠ v := fun h ↦ hv_notS (h ▸ hu)
    have hnot_adj : ¬ P.oneSkeleton.Adj u v := fun hadj ↦
      hvn (Finset.mem_sdiff.mpr ⟨(P.oneSkeleton.mem_neighborFinset u v).mpr hadj, hv_notS⟩)
    simp [uniformizedWalkOf, huv, hnot_adj]

theorem indicator_discreteVar_and_dirichletForm {d : ℕ} (P : ConvexPolytope d)
    {c : P.Vertex → P.Vertex → ℝ} (hc_symm : ∀ u v, c u v = c v u)
    {m : P.Vertex → ℝ} (hm_sum : ∑ v, m v = 1) (S : Finset P.Vertex) :
    let indS : P.Vertex → ℝ := fun u ↦ if u ∈ S then 1 else 0
    discreteMean P m indS = setMass m S ∧
    discreteVar P m indS = setMass m S * (1 - setMass m S) ∧
    graphDirichletForm P c indS = cutConductance P c S := by
  intro indS
  have hmean : discreteMean P m indS = setMass m S := by
    unfold discreteMean setMass
    have hrw : ∀ u : P.Vertex, indS u * m u = if u ∈ S then m u else 0 := fun u ↦ by
      dsimp only [indS]; split_ifs <;> ring
    simp_rw [hrw, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hcomp_mass : ∑ u ∈ Finset.univ \ S, m u = 1 - setMass m S := by
    have hsplit := Finset.sum_sdiff (f := m) (Finset.subset_univ S)
    unfold setMass
    linarith
  have hvar : discreteVar P m indS = setMass m S * (1 - setMass m S) := by
    unfold discreteVar
    rw [hmean, ← Finset.sum_sdiff (Finset.subset_univ S)]
    have h_on_S : ∑ u ∈ S, (indS u - setMass m S) ^ 2 * m u =
        (1 - setMass m S) ^ 2 * setMass m S := by
      have h1 : ∀ u ∈ S, (indS u - setMass m S) ^ 2 * m u =
          (1 - setMass m S) ^ 2 * m u := fun u hu ↦ by simp [indS, hu]
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
      rfl
    have h_off_S : ∑ u ∈ Finset.univ \ S, (indS u - setMass m S) ^ 2 * m u =
        (setMass m S) ^ 2 * (1 - setMass m S) := by
      have h1 : ∀ u ∈ Finset.univ \ S, (indS u - setMass m S) ^ 2 * m u =
          (setMass m S) ^ 2 * m u := fun u hu ↦ by
        have hu_not : u ∉ S := (Finset.mem_sdiff.mp hu).2
        simp only [indS, hu_not, ↓reduceIte]
        ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hcomp_mass]
    rw [h_on_S, h_off_S]
    ring
  have hdir : graphDirichletForm P c indS = cutConductance P c S := by
    unfold graphDirichletForm cutConductance
    rw [← Finset.sum_sdiff (Finset.subset_univ S)]
    have h_in : ∑ u ∈ S, ∑ v ∈ P.oneSkeleton.neighborFinset u, c u v * (indS u - indS v) ^ 2 =
        ∑ u : P.Vertex, ∑ v : P.Vertex,
          if u ∈ S ∧ v ∉ S ∧ P.oneSkeleton.Adj u v then c u v else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [← Finset.sum_subset (Finset.subset_univ (P.oneSkeleton.neighborFinset u))]
        · refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hadj : P.oneSkeleton.Adj u v := (P.oneSkeleton.mem_neighborFinset u v).mp hv
          by_cases hvS : v ∈ S <;> simp [indS, hu, hvS, hadj]
        · intro v _ hvn
          have hnot : ¬ P.oneSkeleton.Adj u v := fun h ↦
            hvn ((P.oneSkeleton.mem_neighborFinset u v).mpr h)
          simp [hnot]
      · intro u _ hun
        simp [hun]
    have h_out : ∑ u ∈ Finset.univ \ S, ∑ v ∈ P.oneSkeleton.neighborFinset u,
          c u v * (indS u - indS v) ^ 2 =
        ∑ u : P.Vertex, ∑ v : P.Vertex,
          if u ∉ S ∧ v ∈ S ∧ P.oneSkeleton.Adj u v then c u v else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ \ S))]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hun : u ∉ S := (Finset.mem_sdiff.mp hu).2
        rw [← Finset.sum_subset (Finset.subset_univ (P.oneSkeleton.neighborFinset u))]
        · refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hadj : P.oneSkeleton.Adj u v := (P.oneSkeleton.mem_neighborFinset u v).mp hv
          by_cases hvS : v ∈ S <;> simp [indS, hun, hvS, hadj]
        · intro v _ hvn
          have hnot : ¬ P.oneSkeleton.Adj u v := fun h ↦
            hvn ((P.oneSkeleton.mem_neighborFinset u v).mpr h)
          simp [hnot]
      · intro u _ hun
        have huS : u ∈ S := by
          by_contra hnot
          exact hun (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hnot⟩)
        simp [huS]
    have h_swap : (∑ u : P.Vertex, ∑ v : P.Vertex,
          if u ∉ S ∧ v ∈ S ∧ P.oneSkeleton.Adj u v then c u v else 0) =
        ∑ u : P.Vertex, ∑ v : P.Vertex,
          if u ∈ S ∧ v ∉ S ∧ P.oneSkeleton.Adj u v then c u v else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases h1 : v ∈ S <;> by_cases h2 : u ∈ S <;>
        by_cases h3 : P.oneSkeleton.Adj v u
      · simp [h1, h2]
      · simp [h1, h2]
      · have h3' : P.oneSkeleton.Adj u v := h3.symm
        simp [h1, h2, h3, h3', hc_symm u v]
      · have h3' : ¬ P.oneSkeleton.Adj u v := fun h ↦ h3 h.symm
        simp [h1, h2, h3, h3']
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    have h_cut_eq : (∑ u ∈ S, ∑ v ∈ P.oneSkeleton.neighborFinset u \ S, c u v) =
        ∑ u : P.Vertex, ∑ v : P.Vertex,
          if u ∈ S ∧ v ∉ S ∧ P.oneSkeleton.Adj u v then c u v else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        rw [← Finset.sum_subset (Finset.subset_univ (P.oneSkeleton.neighborFinset u \ S))]
        · refine Finset.sum_congr rfl fun v hv ↦ ?_
          obtain ⟨hv_nb, hvnS⟩ := Finset.mem_sdiff.mp hv
          have hadj : P.oneSkeleton.Adj u v := (P.oneSkeleton.mem_neighborFinset u v).mp hv_nb
          simp [hu, hvnS, hadj]
        · intro v _ hvn
          have hnot : ¬ (v ∉ S ∧ P.oneSkeleton.Adj u v) := fun ⟨h1, h2⟩ ↦
            hvn (Finset.mem_sdiff.mpr ⟨(P.oneSkeleton.mem_neighborFinset u v).mpr h2, h1⟩)
          by_cases hvS : v ∈ S
          · simp [hvS]
          · have hnadj : ¬ P.oneSkeleton.Adj u v := fun h ↦ hnot ⟨hvS, h⟩
            simp [hu, hvS, hnadj]
      · intro u _ hun
        simp [hun]
    rw [h_out, h_in, h_swap, ← h_cut_eq]
    ring
  exact ⟨hmean, hvar, hdir⟩

/-- General reversible Cheeger conductance bound (`cor:cheeger-conductance` for arbitrary `(c, m)`):
$\Phi(K_{\mathrm{std}}) \ge \frac{1}{2}\,\gamma(K_{\mathrm{std}})$ and
$c(S, S^c) / m(S) \ge \frac{1}{2}\,\lambda_1(G(P), c, m)$ for all $0 < m(S) \le 1 / 2$. -/
theorem cor_cheeger_conductance_of {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    {c : P.Vertex → P.Vertex → ℝ} (hc_symm : ∀ u v, c u v = c v u)
    (hc_pos : ∀ u v, P.oneSkeleton.Adj u v → 0 < c u v)
    {m : P.Vertex → ℝ} (hm_pos : ∀ v, 0 < m v) (hm_sum : ∑ v, m v = 1) :
    (1 / 2 : ℝ) * spectralGapStdOf P c m ≤ cheegerConductanceOf P c m ∧
    ∀ S : Finset P.Vertex, 0 < setMass m S → setMass m S ≤ 1 / 2 →
      (1 / 2 : ℝ) * graphSpectralGap P c m ≤ cutConductance P c S / setMass m S ∧
      (1 / 2 : ℝ) * spectralGapStdOf P c m ≤ ergodicCutFlowOf P c m S / setMass m S := by
  have hc_nn : ∀ u v, P.oneSkeleton.Adj u v → 0 ≤ c u v := fun u v h ↦ (hc_pos u v h).le
  have hgap_nonneg : 0 ≤ graphSpectralGap P c m := by
    refine le_csInf (graphRayleighSet_nonempty P hd c hm_pos hm_sum) ?_
    rintro q ⟨f, hvar_pos, rfl⟩
    have he_nn : 0 ≤ graphDirichletForm P c f := by
      unfold graphDirichletForm
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ ↦
        Finset.sum_nonneg fun v hv ↦
          mul_nonneg (hc_nn u v ((P.oneSkeleton.mem_neighborFinset u v).mp hv)) (sq_nonneg _))
    exact div_nonneg he_nn hvar_pos.le
  have hM : 0 < maxConductanceDegOf P c m := maxConductanceDegOf_pos P hd hc_pos hm_pos
  have hcut : ∀ S : Finset P.Vertex, 0 < setMass m S → setMass m S ≤ 1 / 2 →
      (1 / 2 : ℝ) * graphSpectralGap P c m ≤ cutConductance P c S / setMass m S ∧
      (1 / 2 : ℝ) * spectralGapStdOf P c m ≤ ergodicCutFlowOf P c m S / setMass m S := by
    intro S hp0 hp1
    obtain ⟨_, hvar, hdir⟩ := indicator_discreteVar_and_dirichletForm P hc_symm hm_sum S
    have hp_half := cheeger_indicator_var_ge_half hp0.le hp1
    have hray := graphSpectralGap_mul_var_le P hc_nn hm_pos (fun u ↦ if u ∈ S then 1 else 0)
    rw [hvar, hdir] at hray
    have hmul : graphSpectralGap P c m * (setMass m S / 2) ≤ cutConductance P c S :=
      (mul_le_mul_of_nonneg_left hp_half hgap_nonneg).trans hray
    have hc_le : (1 / 2 : ℝ) * graphSpectralGap P c m ≤ cutConductance P c S / setMass m S := by
      rw [le_div_iff₀ hp0]
      linarith
    refine ⟨hc_le, ?_⟩
    rw [ergodicCutFlowOf_eq_cutConductance_div P hd hc_pos hm_pos S]
    unfold spectralGapStdOf
    calc (1 / 2 : ℝ) * (graphSpectralGap P c m / maxConductanceDegOf P c m)
        = ((1 / 2 : ℝ) * graphSpectralGap P c m) / maxConductanceDegOf P c m := by ring
      _ ≤ (cutConductance P c S / setMass m S) / maxConductanceDegOf P c m :=
          div_le_div_of_nonneg_right hc_le hM.le
      _ = (cutConductance P c S / maxConductanceDegOf P c m) / setMass m S := by
          rw [div_div, div_div, mul_comm (setMass m S)]
  refine ⟨?_, hcut⟩
  have hne := cheegerCutFinset_nonempty P hd hm_pos hm_sum
  unfold cheegerConductanceOf
  rw [dite_eq_left hne, Finset.le_inf'_iff]
  intro S hS
  obtain ⟨_, hp0, hp1⟩ := Finset.mem_filter.mp hS
  exact (hcut S hp0 hp1).2

/-- **Corollary `cor:cheeger-conductance` (`AlexandrovSpectralPolytopes-2026.tex` L785–802,
Weighted Cheeger Conductance Bound)**:
for every `P : ConvexPolytope d` (`3 ≤ d`) and `T : PullingTriangulation P`,
$$\Phi(K_{\mathrm{std}}) \ge \frac{1}{2}\,\gamma(K_{\mathrm{std}}) \ge
  \frac{\pi^2}{2(d + 1)\,M_{\mathrm{deg}}(P, \mathcal{T})\,D_{\partial P}^2},$$
and for every cut $S \subseteq V(P)$ with $0 < m_{\mathrm{bar}}^{\mathcal{T}}(S) \le 1 / 2$,
$$\frac{c^{\mathcal{T}}(S, S^c)}{m_{\mathrm{bar}}^{\mathcal{T}}(S)} \ge
  \frac{\pi^2}{2(d + 1)\,D_{\partial P}^2}.$$ -/
theorem cor_cheeger_conductance {d : ℕ} (P : ConvexPolytope d) (T : PullingTriangulation P) :
    (1 / 2 : ℝ) * spectralGapStd P T ≤ cheegerConductance P T ∧
    Real.pi ^ 2 / (2 * ((d : ℝ) + 1) * maxConductanceDeg P T * (boundaryDiam P) ^ 2) ≤
      (1 / 2 : ℝ) * spectralGapStd P T ∧
    Real.pi ^ 2 / (2 * ((d : ℝ) + 1) * maxConductanceDeg P T * (boundaryDiam P) ^ 2) ≤
      cheegerConductance P T ∧
    ∀ S : Finset P.Vertex,
      0 < setMass T.baryWeight S → setMass T.baryWeight S ≤ 1 / 2 →
        Real.pi ^ 2 / (2 * ((d : ℝ) + 1) * (boundaryDiam P) ^ 2) ≤
          cutConductance P (routedConductance P T) S / setMass T.baryWeight S := by
  have hgen := cor_cheeger_conductance_of P T.one_le_dim
    (routedConductance_symm P T)
    (fun _ _ hadj ↦ routedConductance_pos P T hadj)
    T.baryWeight_pos T.sum_baryWeight_eq_one
  have hcond := (spectralGapStd_ge_conditioning P T).1
  have hgap := graphSpectralGap_routed_ge_pi_sq P T
  have hd1_pos : 0 < (d : ℝ) + 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast T.three_le_dim
    linarith
  have hM_pos : 0 < maxConductanceDeg P T := maxConductanceDeg_pos P T
  have hD_pos : 0 < boundaryDiam P := boundaryDiam_pos P T.two_le_dim
  have hlo : Real.pi ^ 2 / (2 * ((d : ℝ) + 1) * maxConductanceDeg P T * (boundaryDiam P) ^ 2) ≤
      (1 / 2 : ℝ) * spectralGapStd P T := by
    calc Real.pi ^ 2 / (2 * ((d : ℝ) + 1) * maxConductanceDeg P T * (boundaryDiam P) ^ 2)
        = (1 / 2 : ℝ) *
            (Real.pi ^ 2 / (((d : ℝ) + 1) * maxConductanceDeg P T * (boundaryDiam P) ^ 2)) := by
            field_simp [hd1_pos.ne', hM_pos.ne', hD_pos.ne']
      _ ≤ (1 / 2 : ℝ) * spectralGapStd P T :=
          mul_le_mul_of_nonneg_left hcond (by positivity)
  refine ⟨hgen.1, hlo, hlo.trans hgen.1, fun S hp0 hp1 ↦ ?_⟩
  calc Real.pi ^ 2 / (2 * ((d : ℝ) + 1) * (boundaryDiam P) ^ 2)
      = (1 / 2 : ℝ) * (Real.pi ^ 2 / (((d : ℝ) + 1) * (boundaryDiam P) ^ 2)) := by
          field_simp [hd1_pos.ne', hD_pos.ne']
    _ ≤ (1 / 2 : ℝ) * graphSpectralGap P (routedConductance P T) T.baryWeight :=
        mul_le_mul_of_nonneg_left hgap (by positivity)
    _ ≤ cutConductance P (routedConductance P T) S / setMass T.baryWeight S :=
        (hgen.2 S hp0 hp1).1

/-! ### 2. Lazy Reversible Random Walk & Hermitian Spectral Decomposition (`cor:mixing-time`) -/

/-- Lazy reversible Markov kernel $K_{\mathrm{lazy}} := \frac{1}{2}(I + K_{\mathrm{std}})$ for a
general conductance-measure pair `(c, m)` (`AlexandrovSpectralPolytopes-2026.tex` L878). -/
def lazyWalkOf {d : ℕ} (P : ConvexPolytope d) (c : P.Vertex → P.Vertex → ℝ)
    (m : P.Vertex → ℝ) : Matrix P.Vertex P.Vertex ℝ :=
  (1 / 2 : ℝ) • (1 : Matrix P.Vertex P.Vertex ℝ) + (1 / 2 : ℝ) • uniformizedWalkOf P c m

/-- Lazy reversible Markov kernel $K_{\mathrm{lazy}} := \frac{1}{2}(I + K_{\mathrm{std}})$
associated to `(P, T)` (`AlexandrovSpectralPolytopes-2026.tex` L878). -/
def lazyWalk {d : ℕ} (P : ConvexPolytope d) (T : PullingTriangulation P) :
    Matrix P.Vertex P.Vertex ℝ :=
  lazyWalkOf P (routedConductance P T) T.baryWeight

/-- Lazy spectral gap $\gamma(K_{\mathrm{lazy}}) := \frac{1}{2}\,\gamma(K_{\mathrm{std}})$ for a
general reversible pair `(c, m)` (`AlexandrovSpectralPolytopes-2026.tex` L878). -/
def spectralGapLazyOf {d : ℕ} (P : ConvexPolytope d) (c : P.Vertex → P.Vertex → ℝ)
    (m : P.Vertex → ℝ) : ℝ :=
  (1 / 2 : ℝ) * spectralGapStdOf P c m

/-- Lazy spectral gap $\gamma(K_{\mathrm{lazy}}) := \frac{1}{2}\,\gamma(K_{\mathrm{std}})$
associated to `(P, T)`. -/
def spectralGapLazy {d : ℕ} (P : ConvexPolytope d) (T : PullingTriangulation P) : ℝ :=
  (1 / 2 : ℝ) * spectralGapStd P T

/-- Minimum vertex mass $m_{\min} := \min_{v \in V(P)} m(v)$ (`AlexandrovSpectralPolytopes-2026.tex`
L878). -/
def minVertexMassOf {d : ℕ} (P : ConvexPolytope d) (m : P.Vertex → ℝ) : ℝ :=
  (Finset.univ : Finset P.Vertex).inf' Finset.univ_nonempty m

/-- Minimum barycentric vertex mass $m_{\min} := \min_{v \in V(P)} m_{\mathrm{bar}}^{\mathcal{T}}
(\{v\}) > 0$. -/
def minVertexMass {d : ℕ} (P : ConvexPolytope d) (T : PullingTriangulation P) : ℝ :=
  minVertexMassOf P T.baryWeight

/-- Total-variation distance $\|K^t(u, \cdot) - m\|_{\mathrm{TV}} := \frac{1}{2} \sum_{v \in V}
|K^t(u, v) - m(v)|$ from stationarity after `t` steps starting at `u`. -/
def tvDistFromStationary {d : ℕ} (P : ConvexPolytope d)
    (K : Matrix P.Vertex P.Vertex ℝ) (m : P.Vertex → ℝ) (t : ℕ) (u : P.Vertex) : ℝ :=
  (1 / 2 : ℝ) * ∑ v : P.Vertex, |(K ^ t) u v - m v|

/-- Worst-case total-variation distance $\max_{u \in V(P)} \|K^t(u, \cdot) - m\|_{\mathrm{TV}}$ at
time `t`. -/
def maxTvDist {d : ℕ} (P : ConvexPolytope d) (K : Matrix P.Vertex P.Vertex ℝ)
    (m : P.Vertex → ℝ) (t : ℕ) : ℝ :=
  (Finset.univ : Finset P.Vertex).sup' Finset.univ_nonempty (tvDistFromStationary P K m t)

/-- Total-variation mixing time $t_{\mathrm{mix}}(\varepsilon) := \min\{t \ge 0 :
\max_{u \in V} \|K_{\mathrm{lazy}}^t(u, \cdot) - m\|_{\mathrm{TV}} \le \varepsilon\}$ for a general
reversible pair `(c, m)` (`AlexandrovSpectralPolytopes-2026.tex` L879). -/
def tvMixingTimeOf {d : ℕ} (P : ConvexPolytope d) (c : P.Vertex → P.Vertex → ℝ)
    (m : P.Vertex → ℝ) (ε : ℝ) : ℕ :=
  sInf {t : ℕ | maxTvDist P (lazyWalkOf P c m) m t ≤ ε}

/-- Total-variation mixing time $t_{\mathrm{mix}}(\varepsilon)$ of `lazyWalk P T`
(`AlexandrovSpectralPolytopes-2026.tex` L879). -/
def tvMixingTime {d : ℕ} (P : ConvexPolytope d) (T : PullingTriangulation P) (ε : ℝ) : ℕ :=
  tvMixingTimeOf P (routedConductance P T) T.baryWeight ε

theorem minVertexMassOf_pos {d : ℕ} (P : ConvexPolytope d) {m : P.Vertex → ℝ}
    (hm_pos : ∀ v, 0 < m v) :
    0 < minVertexMassOf P m := by
  unfold minVertexMassOf
  rw [Finset.lt_inf'_iff]
  exact fun v _ ↦ hm_pos v

theorem minVertexMassOf_le {d : ℕ} (P : ConvexPolytope d) (m : P.Vertex → ℝ) (v : P.Vertex) :
    minVertexMassOf P m ≤ m v :=
  Finset.inf'_le m (Finset.mem_univ v)

theorem minVertexMassOf_le_inv_card {d : ℕ} (P : ConvexPolytope d) {m : P.Vertex → ℝ}
    (hm_sum : ∑ v, m v = 1) :
    minVertexMassOf P m ≤ 1 / (Fintype.card P.Vertex : ℝ) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card P.Vertex : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  rw [le_div_iff₀ hcard_pos, mul_comm]
  calc (Fintype.card P.Vertex : ℝ) * minVertexMassOf P m
      = ∑ _v : P.Vertex, minVertexMassOf P m := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ v : P.Vertex, m v := Finset.sum_le_sum fun v _ ↦ minVertexMassOf_le P m v
    _ = 1 := hm_sum

theorem minVertexMassOf_lt_one {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    {m : P.Vertex → ℝ} (hm_sum : ∑ v, m v = 1) :
    minVertexMassOf P m < 1 := by
  have hcard : (2 : ℝ) ≤ (Fintype.card P.Vertex : ℝ) := by
    exact_mod_cast P.card_vertex_ge_two hd
  have hle := minVertexMassOf_le_inv_card P hm_sum
  have hhalf : 1 / (Fintype.card P.Vertex : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le two_pos hcard
  linarith

theorem minVertexMass_pos {d : ℕ} (P : ConvexPolytope d) (T : PullingTriangulation P) :
    0 < minVertexMass P T :=
  minVertexMassOf_pos P T.baryWeight_pos

theorem minVertexMass_le_quarter {d : ℕ} (P : ConvexPolytope d) (T : PullingTriangulation P) :
    minVertexMass P T ≤ 1 / 4 := by
  have hcard : (4 : ℝ) ≤ (Fintype.card P.Vertex : ℝ) := by
    have h := P.card_vertex_ge_succ
    have hd3 := T.three_le_dim
    exact_mod_cast (by omega : 4 ≤ Fintype.card P.Vertex)
  exact (minVertexMassOf_le_inv_card P T.sum_baryWeight_eq_one).trans
    (one_div_le_one_div_of_le (by positivity) hcard)

theorem lazyWalkOf_row_sum {d : ℕ} (P : ConvexPolytope d) (c : P.Vertex → P.Vertex → ℝ)
    (m : P.Vertex → ℝ) (u : P.Vertex) :
    ∑ v : P.Vertex, lazyWalkOf P c m u v = 1 := by
  unfold lazyWalkOf
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, uniformizedWalkOf_row_sum]
  have hone : ∑ v : P.Vertex, (1 : Matrix P.Vertex P.Vertex ℝ) u v = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    simp only [Matrix.one_apply_eq]
    have h0 : ∑ v ∈ Finset.univ.erase u, (1 : Matrix P.Vertex P.Vertex ℝ) u v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ Matrix.one_apply_ne ((Finset.mem_erase.mp hv).1.symm)
    rw [h0, add_zero]
  rw [hone]
  ring

theorem lazyWalkOf_reversible {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    {c : P.Vertex → P.Vertex → ℝ} (hc_symm : ∀ u v, c u v = c v u)
    (hc_pos : ∀ u v, P.oneSkeleton.Adj u v → 0 < c u v)
    {m : P.Vertex → ℝ} (hm_pos : ∀ v, 0 < m v) (u v : P.Vertex) :
    m u * lazyWalkOf P c m u v = m v * lazyWalkOf P c m v u := by
  unfold lazyWalkOf
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hrev := uniformizedWalkOf_reversible P hd hc_symm hc_pos hm_pos u v
  have hone : m u * (1 : Matrix P.Vertex P.Vertex ℝ) u v =
      m v * (1 : Matrix P.Vertex P.Vertex ℝ) v u := by
    by_cases huv : u = v
    · subst huv; rfl
    · simp [huv, Ne.symm huv]
  linarith

/-- Symmetrized lazy walk matrix $A := D^{1/2}\,K_{\mathrm{lazy}}\,D^{-1/2}$ on `P.Vertex`, where
$D := \operatorname{diag}(m)$. -/
def symLazyWalkOf {d : ℕ} (P : ConvexPolytope d) (c : P.Vertex → P.Vertex → ℝ)
    (m : P.Vertex → ℝ) : Matrix P.Vertex P.Vertex ℝ :=
  Matrix.diagonal (fun u ↦ Real.sqrt (m u)) * lazyWalkOf P c m *
    Matrix.diagonal (fun v ↦ (Real.sqrt (m v))⁻¹)

theorem symLazyWalkOf_apply {d : ℕ} (P : ConvexPolytope d) (c : P.Vertex → P.Vertex → ℝ)
    (m : P.Vertex → ℝ) (u v : P.Vertex) :
    symLazyWalkOf P c m u v =
      Real.sqrt (m u) * lazyWalkOf P c m u v * (Real.sqrt (m v))⁻¹ := by
  unfold symLazyWalkOf
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem isHermitian_symLazyWalkOf {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    {c : P.Vertex → P.Vertex → ℝ} (hc_symm : ∀ u v, c u v = c v u)
    (hc_pos : ∀ u v, P.oneSkeleton.Adj u v → 0 < c u v)
    {m : P.Vertex → ℝ} (hm_pos : ∀ v, 0 < m v) :
    (symLazyWalkOf P c m).IsHermitian := by
  ext u v
  rw [Matrix.conjTranspose_apply, star_trivial, symLazyWalkOf_apply, symLazyWalkOf_apply]
  have hsu : 0 < Real.sqrt (m u) := Real.sqrt_pos.mpr (hm_pos u)
  have hsv : 0 < Real.sqrt (m v) := Real.sqrt_pos.mpr (hm_pos v)
  have hmu : Real.sqrt (m u) * Real.sqrt (m u) = m u := Real.mul_self_sqrt (hm_pos u).le
  have hmv : Real.sqrt (m v) * Real.sqrt (m v) = m v := Real.mul_self_sqrt (hm_pos v).le
  have hrev := lazyWalkOf_reversible P hd hc_symm hc_pos hm_pos v u
  have halg : ∀ {su sv mu mv k1 k2 : ℝ}, su ≠ 0 → sv ≠ 0 →
      su * su = mu → sv * sv = mv → mv * k1 = mu * k2 →
      sv * k1 * su⁻¹ = su * k2 * sv⁻¹ :=
    fun {su sv mu mv _ _} h1 h2 hmu' hmv' hr ↦ by
      subst hmu' hmv'
      field_simp [h1, h2]
      linear_combination hr
  exact halg hsu.ne' hsv.ne' hmu hmv hrev

theorem lazyWalkOf_pow_eq_symLazyWalkOf_pow {d : ℕ} (P : ConvexPolytope d)
    (c : P.Vertex → P.Vertex → ℝ) {m : P.Vertex → ℝ} (hm_pos : ∀ v, 0 < m v) (t : ℕ) :
    (lazyWalkOf P c m) ^ t =
      Matrix.diagonal (fun u ↦ (Real.sqrt (m u))⁻¹) *
        (symLazyWalkOf P c m) ^ t *
        Matrix.diagonal (fun v ↦ Real.sqrt (m v)) := by
  set D_half : Matrix P.Vertex P.Vertex ℝ := Matrix.diagonal (fun u ↦ Real.sqrt (m u))
  set D_inv : Matrix P.Vertex P.Vertex ℝ := Matrix.diagonal (fun u ↦ (Real.sqrt (m u))⁻¹)
  have hD_inv_half : D_inv * D_half = 1 := by
    dsimp only [D_inv, D_half]
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun u : P.Vertex ↦ (Real.sqrt (m u))⁻¹ * Real.sqrt (m u)) = fun _ ↦ 1 :=
      funext fun u ↦ inv_mul_cancel₀ (Real.sqrt_pos.mpr (hm_pos u)).ne'
    rw [h1, Matrix.diagonal_one]
  induction t with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.mul_one, hD_inv_half]
  | succ t ih =>
    rw [pow_succ, ih, pow_succ]
    change D_inv * (symLazyWalkOf P c m ^ t) * D_half * lazyWalkOf P c m =
      D_inv * (symLazyWalkOf P c m ^ t * (D_half * lazyWalkOf P c m * D_inv)) * D_half
    simp only [Matrix.mul_assoc]
    rw [hD_inv_half, Matrix.mul_one]

/-- **Hermitian Spectral Contraction Theorem for `lazyWalkOf`**
(`AlexandrovSpectralPolytopes-2026.tex` L893–903 & L923–929):
applying `Matrix.IsHermitian.spectral_theorem` to $A = D^{1/2} K_{\mathrm{lazy}} D^{-1/2}$ yields
both the pointwise relative-error bound and the $\ell^2(m)$-variance contraction bound for all
$t \in \mathbb{N}$ and $u, v \in V(P)$. -/
theorem lazyWalkOf_spectral_contraction {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    {c : P.Vertex → P.Vertex → ℝ} (hc_symm : ∀ u v, c u v = c v u)
    (hc_pos : ∀ u v, P.oneSkeleton.Adj u v → 0 < c u v)
    {m : P.Vertex → ℝ} (hm_pos : ∀ v, 0 < m v) (hm_sum : ∑ v, m v = 1) :
    0 ≤ 1 - spectralGapLazyOf P c m ∧
    spectralGapLazyOf P c m ≤ 1 ∧
    (∀ (t : ℕ) (u v : P.Vertex),
      |(lazyWalkOf P c m ^ t) u v / m v - 1| ≤
        (1 - spectralGapLazyOf P c m) ^ t *
          Real.sqrt ((1 - m u) / m u) * Real.sqrt ((1 - m v) / m v)) ∧
    (∀ (t : ℕ) (u : P.Vertex),
      ∑ v : P.Vertex, m v * ((lazyWalkOf P c m ^ t) u v / m v - 1) ^ 2 ≤
        (1 - spectralGapLazyOf P c m) ^ (2 * t) * ((1 - m u) / m u)) := by
  have hM : 0 < maxConductanceDegOf P c m := maxConductanceDegOf_pos P hd hc_pos hm_pos
  have hc_nn : ∀ u v, P.oneSkeleton.Adj u v → 0 ≤ c u v := fun u v h ↦ (hc_pos u v h).le
  set A := symLazyWalkOf P c m
  have hA : A.IsHermitian := isHermitian_symLazyWalkOf P hd hc_symm hc_pos hm_pos
  let b := hA.eigenvectorBasis
  let μ_eig := hA.eigenvalues
  let ψ : P.Vertex → P.Vertex → ℝ := fun j u ↦ (Real.sqrt (m u))⁻¹ * (b j) u
  let φ₀ : EuclideanSpace ℝ P.Vertex := WithLp.toLp 2 (fun u ↦ Real.sqrt (m u))
  -- Step 1: Diagonalize `A ^ t` via `Matrix.IsHermitian.spectral_theorem`:
  have hA_pow_entry : ∀ (t : ℕ) (u v : P.Vertex),
      (A ^ t) u v = ∑ j : P.Vertex, (μ_eig j) ^ t * (b j) u * (b j) v := by
    intro t u v
    have hpow : A ^ t =
        Unitary.conjStarAlgAut ℝ (Matrix P.Vertex P.Vertex ℝ) hA.eigenvectorUnitary
          ((Matrix.diagonal (RCLike.ofReal ∘ μ_eig)) ^ t) := by
      conv_lhs => rw [hA.spectral_theorem]
      exact (map_pow
        (Unitary.conjStarAlgAut ℝ (Matrix P.Vertex P.Vertex ℝ) hA.eigenvectorUnitary)
        (Matrix.diagonal (RCLike.ofReal ∘ μ_eig)) t).symm
    have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ μ_eig)) ^ t =
        Matrix.diagonal (fun j ↦ (μ_eig j) ^ t) := by
      ext i j
      simp [Matrix.diagonal_pow, RCLike.ofReal_real_eq_id, Matrix.diagonal_apply]
    let U : Matrix P.Vertex P.Vertex ℝ := hA.eigenvectorUnitary.1
    have hspec : A ^ t = U * Matrix.diagonal (fun j ↦ (μ_eig j) ^ t) * Uᴴ := by
      rw [hpow, hdiag, Unitary.conjStarAlgAut_apply]
      rfl
    rw [hspec, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_diagonal]
    have hU : U u j = (b j) u := hA.eigenvectorUnitary_apply u j
    have hU_star : (Uᴴ) j v = (b j) v := by
      rw [Matrix.conjTranspose_apply, star_trivial]
      exact hA.eigenvectorUnitary_apply v j
    rw [hU, hU_star]
    ring
  have hK_rel : ∀ (t : ℕ) (u v : P.Vertex),
      (lazyWalkOf P c m ^ t) u v / m v = ∑ j : P.Vertex, (μ_eig j) ^ t * ψ j u * ψ j v := by
    intro t u v
    rw [lazyWalkOf_pow_eq_symLazyWalkOf_pow P c hm_pos t,
      Matrix.mul_diagonal, Matrix.diagonal_mul, hA_pow_entry t u v]
    have hsv : 0 < Real.sqrt (m v) := Real.sqrt_pos.mpr (hm_pos v)
    have hmv : Real.sqrt (m v) * Real.sqrt (m v) = m v := Real.mul_self_sqrt (hm_pos v).le
    have hsu : 0 < Real.sqrt (m u) := Real.sqrt_pos.mpr (hm_pos u)
    have halg : ∀ {su sv mv S : ℝ}, su ≠ 0 → sv ≠ 0 → sv * sv = mv →
        (su⁻¹ * S * sv) / mv = su⁻¹ * sv⁻¹ * S :=
      fun {su sv mv _} h1 h2 hmv' ↦ by subst hmv'; field_simp [h1, h2]
    have hsimp : ((Real.sqrt (m u))⁻¹ * (∑ j : P.Vertex, (μ_eig j) ^ t * (b j) u * (b j) v) *
          Real.sqrt (m v)) / m v =
        (Real.sqrt (m u))⁻¹ * (Real.sqrt (m v))⁻¹ *
          ∑ j : P.Vertex, (μ_eig j) ^ t * (b j) u * (b j) v :=
      halg hsu.ne' hsv.ne' hmv
    rw [hsimp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [ψ]
    ring
  -- Step 2: Orthonormality of `ψ j` in `ℓ²(m)` and inner product with `φ₀`:
  have hb_inner : ∀ x y : EuclideanSpace ℝ P.Vertex,
      ⟪x, y⟫ = ∑ u : P.Vertex, y u * x u := fun x y ↦ by
    rw [PiLp.inner_apply]
    rfl
  have hψ_orthonormal : ∀ j₁ j₂ : P.Vertex,
      ∑ u : P.Vertex, m u * ψ j₁ u * ψ j₂ u = if j₁ = j₂ then 1 else 0 := by
    intro j₁ j₂
    have hterm : ∀ u : P.Vertex, m u * ψ j₁ u * ψ j₂ u = (b j₂) u * (b j₁) u := fun u ↦ by
      dsimp only [ψ]
      have hsu : 0 < Real.sqrt (m u) := Real.sqrt_pos.mpr (hm_pos u)
      have hmu : Real.sqrt (m u) * Real.sqrt (m u) = m u := Real.mul_self_sqrt (hm_pos u).le
      have halg : ∀ {s mu x₁ x₂ : ℝ}, s ≠ 0 → s * s = mu →
          mu * (s⁻¹ * x₁) * (s⁻¹ * x₂) = x₂ * x₁ :=
        fun {s mu _ _} hs hmu' ↦ by subst hmu'; field_simp [hs]
      exact halg hsu.ne' hmu
    simp_rw [hterm, ← hb_inner (b j₁) (b j₂)]
    by_cases h12 : j₁ = j₂
    · subst h12
      simp only [↓reduceIte, real_inner_self_eq_norm_sq, b.orthonormal.1 j₁, one_pow]
    · simp only [h12, ↓reduceIte]
      exact b.orthonormal.2 h12
  have hψ_sq_sum : ∀ j : P.Vertex, ∑ u : P.Vertex, (ψ j u) ^ 2 * m u = 1 := fun j ↦ by
    have h := hψ_orthonormal j j
    simp only [↓reduceIte] at h
    refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans h
    ring
  have hψ_mean_inner : ∀ j : P.Vertex, discreteMean P m (ψ j) = ⟪b j, φ₀⟫ := fun j ↦ by
    unfold discreteMean
    rw [hb_inner]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only [ψ, φ₀]
    rw [PiLp.toLp_apply]
    have hsu : 0 < Real.sqrt (m u) := Real.sqrt_pos.mpr (hm_pos u)
    have hmu : Real.sqrt (m u) * Real.sqrt (m u) = m u := Real.mul_self_sqrt (hm_pos u).le
    have halg : ∀ {s mu x : ℝ}, s ≠ 0 → s * s = mu → (s⁻¹ * x) * mu = s * x :=
      fun {s mu _} hs hmu' ↦ by subst hmu'; field_simp [hs]
    exact halg hsu.ne' hmu
  -- Step 3: Eigenvalue identities: `(1 - μ_eig j) * discreteMean P m (ψ j) = 0` and
  -- `1 - μ_eig j = (1 / 2) * (graphDirichletForm P c (ψ j) / maxConductanceDegOf P c m)`.
  have hA_mulVec_b : ∀ (j u : P.Vertex),
      ∑ v : P.Vertex, A u v * (b j) v = μ_eig j * (b j) u := fun j u ↦ by
    have hmv := congrFun (hA.mulVec_eigenvectorBasis j) u
    simpa [Matrix.mulVec, dotProduct] using hmv
  have hA_symm : ∀ u v : P.Vertex, A u v = A v u := fun u v ↦ by
    have h := congrFun (congrFun hA.eq v) u
    simpa [Matrix.conjTranspose_apply] using h
  have hmean_orth : ∀ j : P.Vertex, μ_eig j ≠ 1 → discreteMean P m (ψ j) = 0 := by
    intro j hj_ne
    have h1 : ∑ u : P.Vertex, ∑ v : P.Vertex, (b j) u * A u v * Real.sqrt (m v) =
        discreteMean P m (ψ j) := by
      have hrow : ∀ u : P.Vertex,
          ∑ v : P.Vertex, (b j) u * A u v * Real.sqrt (m v) =
            (b j) u * Real.sqrt (m u) := fun u ↦ by
        have hv : ∀ v : P.Vertex, (b j) u * A u v * Real.sqrt (m v) =
            (b j) u * Real.sqrt (m u) * lazyWalkOf P c m u v := fun v ↦ by
          dsimp only [A]
          rw [symLazyWalkOf_apply]
          have hsv : (Real.sqrt (m v)) ≠ 0 := (Real.sqrt_pos.mpr (hm_pos v)).ne'
          field_simp [hsv]
        simp_rw [hv, ← Finset.mul_sum, lazyWalkOf_row_sum, mul_one]
      simp_rw [hrow]
      rw [hψ_mean_inner j, hb_inner]
      exact Finset.sum_congr rfl fun u _ ↦ by dsimp [φ₀]; rw [PiLp.toLp_apply]; ring
    have h2 : ∑ u : P.Vertex, ∑ v : P.Vertex, (b j) u * A u v * Real.sqrt (m v) =
        μ_eig j * discreteMean P m (ψ j) := by
      rw [Finset.sum_comm]
      have hcol : ∀ v : P.Vertex,
          ∑ u : P.Vertex, (b j) u * A u v * Real.sqrt (m v) =
            μ_eig j * ((b j) v * Real.sqrt (m v)) := fun v ↦ by
        have hu : ∀ u : P.Vertex, (b j) u * A u v * Real.sqrt (m v) =
            (A v u * (b j) u) * Real.sqrt (m v) := fun u ↦ by rw [hA_symm u v]; ring
        simp_rw [hu, ← Finset.sum_mul, hA_mulVec_b j v]
        ring
      simp_rw [hcol, ← Finset.mul_sum]
      congr 1
      rw [hψ_mean_inner j, hb_inner]
      exact Finset.sum_congr rfl fun v _ ↦ by dsimp [φ₀]; rw [PiLp.toLp_apply]; ring
    have hdiff : (1 - μ_eig j) * discreteMean P m (ψ j) = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hj_ne.symm)
  have heig_dirichlet : ∀ j : P.Vertex,
      μ_eig j =
        (1 / 2 : ℝ) + (1 / 2 : ℝ) *
          (1 - graphDirichletForm P c (ψ j) / maxConductanceDegOf P c m) ∧
      1 - μ_eig j =
        (1 / 2 : ℝ) * (graphDirichletForm P c (ψ j) / maxConductanceDegOf P c m) := by
    intro j
    -- Compute `μ_eig j = ∑ u, ∑ v, m u * lazyWalkOf u v * ψ j u * ψ j v`:
    have hμ_quad : μ_eig j =
        ∑ u : P.Vertex, ∑ v : P.Vertex, m u * lazyWalkOf P c m u v * ψ j u * ψ j v := by
      have h1 : μ_eig j = ∑ u : P.Vertex, (b j) u * (μ_eig j * (b j) u) := by
        simp_rw [mul_left_comm ((b j) _), ← Finset.mul_sum]
        have hn : ∑ u : P.Vertex, (b j) u * (b j) u = 1 := by
          rw [← hb_inner (b j) (b j), real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
        rw [hn, mul_one]
      rw [h1]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← hA_mulVec_b j u, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp only [A, ψ]
      rw [symLazyWalkOf_apply]
      have hsu : 0 < Real.sqrt (m u) := Real.sqrt_pos.mpr (hm_pos u)
      have hsv : 0 < Real.sqrt (m v) := Real.sqrt_pos.mpr (hm_pos v)
      have hmu : Real.sqrt (m u) * Real.sqrt (m u) = m u := Real.mul_self_sqrt (hm_pos u).le
      have halg : ∀ {su sv mu k x₁ x₂ : ℝ}, su ≠ 0 → sv ≠ 0 → su * su = mu →
          x₁ * ((su * k * sv⁻¹) * x₂) = mu * k * (su⁻¹ * x₁) * (sv⁻¹ * x₂) :=
        fun {su sv mu _ _ _} h1 h2 hmu' ↦ by subst hmu'; field_simp [h1, h2]
      exact halg hsu.ne' hsv.ne' hmu
    have hsq1 : ∑ u : P.Vertex, ∑ v : P.Vertex, m u * lazyWalkOf P c m u v * (ψ j u) ^ 2 = 1 := by
      have hrow : ∀ u : P.Vertex,
          ∑ v : P.Vertex, m u * lazyWalkOf P c m u v * (ψ j u) ^ 2 =
            (ψ j u) ^ 2 * m u := fun u ↦ by
        have hv : ∀ v : P.Vertex, m u * lazyWalkOf P c m u v * (ψ j u) ^ 2 =
            ((ψ j u) ^ 2 * m u) * lazyWalkOf P c m u v := fun _ ↦ by ring
        simp_rw [hv, ← Finset.mul_sum, lazyWalkOf_row_sum, mul_one]
      simp_rw [hrow]
      exact hψ_sq_sum j
    have hsq2 : ∑ u : P.Vertex, ∑ v : P.Vertex, m u * lazyWalkOf P c m u v * (ψ j v) ^ 2 = 1 := by
      rw [Finset.sum_comm]
      have hcol : ∀ v : P.Vertex,
          ∑ u : P.Vertex, m u * lazyWalkOf P c m u v * (ψ j v) ^ 2 =
            ∑ u : P.Vertex, m v * lazyWalkOf P c m v u * (ψ j v) ^ 2 := fun v ↦
        Finset.sum_congr rfl fun u _ ↦ by
          rw [lazyWalkOf_reversible P hd hc_symm hc_pos hm_pos u v]
      simp_rw [hcol]
      exact hsq1
    have h1mμ : 1 - μ_eig j =
        (1 / 2 : ℝ) * ∑ u : P.Vertex, ∑ v : P.Vertex,
          m u * lazyWalkOf P c m u v * (ψ j u - ψ j v) ^ 2 := by
      have hexp : ∀ u v : P.Vertex,
          m u * lazyWalkOf P c m u v * (ψ j u - ψ j v) ^ 2 =
            m u * lazyWalkOf P c m u v * (ψ j u) ^ 2 +
            m u * lazyWalkOf P c m u v * (ψ j v) ^ 2 -
            2 * (m u * lazyWalkOf P c m u v * ψ j u * ψ j v) := fun _ _ ↦ by ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith [hμ_quad, hsq1, hsq2]
    have hsum_lazy : (∑ u : P.Vertex, ∑ v : P.Vertex,
          m u * lazyWalkOf P c m u v * (ψ j u - ψ j v) ^ 2) =
        graphDirichletForm P c (ψ j) / maxConductanceDegOf P c m := by
      unfold graphDirichletForm
      rw [mul_div_assoc]
      have h_u : ∀ u : P.Vertex,
          (∑ v : P.Vertex, m u * lazyWalkOf P c m u v * (ψ j u - ψ j v) ^ 2) =
          (1 / 2 : ℝ) * ((∑ v ∈ P.oneSkeleton.neighborFinset u, c u v * (ψ j u - ψ j v) ^ 2) /
            maxConductanceDegOf P c m) := by
        intro u
        rw [← Finset.sum_subset (Finset.subset_univ (P.oneSkeleton.neighborFinset u))]
        · rw [Finset.sum_div, Finset.mul_sum]
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          have hadj : P.oneSkeleton.Adj u v := (P.oneSkeleton.mem_neighborFinset u v).mp hv
          have huv : u ≠ v := hadj.ne
          unfold lazyWalkOf
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne huv,
            mul_zero, zero_add, uniformizedWalkOf, huv, hadj, ↓reduceIte]
          have hmu : m u ≠ 0 := (hm_pos u).ne'
          field_simp [hM.ne', hmu]
        · intro v _ hvn
          by_cases huv : u = v
          · subst huv; simp
          · have hnot : ¬ P.oneSkeleton.Adj u v := fun h ↦
              hvn ((P.oneSkeleton.mem_neighborFinset u v).mpr h)
            unfold lazyWalkOf
            simp [Matrix.one_apply_ne huv, uniformizedWalkOf, huv, hnot]
      simp_rw [h_u, ← Finset.mul_sum, ← Finset.sum_div]
    have hgap_id : 1 - μ_eig j =
        (1 / 2 : ℝ) * (graphDirichletForm P c (ψ j) / maxConductanceDegOf P c m) := by
      rw [h1mμ, hsum_lazy]
    refine ⟨?_, hgap_id⟩
    have hlam := lazy_walk_spectral_gap_eq
      (1 - graphDirichletForm P c (ψ j) / maxConductanceDegOf P c m)
    linarith
  -- Step 4: Bound `μ_eig j ∈ [0, 1]` via `lazy_walk_eigenvalue_mem_Icc`:
  have heig_bounds : ∀ j : P.Vertex, 0 ≤ μ_eig j ∧ μ_eig j ≤ 1 := by
    intro j
    set q_j := graphDirichletForm P c (ψ j) / maxConductanceDegOf P c m
    have hq_nn : 0 ≤ q_j := by
      refine div_nonneg ?_ hM.le
      unfold graphDirichletForm
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ ↦
        Finset.sum_nonneg fun v hv ↦
          mul_nonneg (hc_nn u v ((P.oneSkeleton.mem_neighborFinset u v).mp hv)) (sq_nonneg _))
    have hq_le2 : q_j ≤ 2 := by
      rw [div_le_iff₀ hM]
      -- Bound `(ψ j u - ψ j v)^2 ≤ 2 * ((ψ j u)^2 + (ψ j v)^2)`:
      have hpw : ∀ u : P.Vertex, ∀ v ∈ P.oneSkeleton.neighborFinset u,
          c u v * (ψ j u - ψ j v) ^ 2 ≤
            2 * (c u v * (ψ j u) ^ 2 + c u v * (ψ j v) ^ 2) := fun u v hv ↦ by
        have hadj := (P.oneSkeleton.mem_neighborFinset u v).mp hv
        have hsq : (ψ j u - ψ j v) ^ 2 ≤ 2 * ((ψ j u) ^ 2 + (ψ j v) ^ 2) := by
          nlinarith [sq_nonneg (ψ j u + ψ j v)]
        have hm := mul_le_mul_of_nonneg_left hsq (hc_nn u v hadj)
        linarith
      have hsum_v_eq : (∑ u : P.Vertex, ∑ v ∈ P.oneSkeleton.neighborFinset u,
            c u v * (ψ j v) ^ 2) =
          ∑ u : P.Vertex, ∑ v ∈ P.oneSkeleton.neighborFinset u,
            c u v * (ψ j u) ^ 2 := by
        have h1 : ∀ f : P.Vertex → P.Vertex → ℝ,
            (∑ u : P.Vertex, ∑ v ∈ P.oneSkeleton.neighborFinset u, f u v) =
              ∑ u : P.Vertex, ∑ v : P.Vertex,
                if P.oneSkeleton.Adj u v then f u v else 0 := fun f ↦ by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.sum_subset (Finset.subset_univ (P.oneSkeleton.neighborFinset u))]
          · refine Finset.sum_congr rfl fun v hv ↦ ?_
            have hadj := (P.oneSkeleton.mem_neighborFinset u v).mp hv
            simp [hadj]
          · intro v _ hvn
            have hnot : ¬ P.oneSkeleton.Adj u v := fun h ↦
              hvn ((P.oneSkeleton.mem_neighborFinset u v).mpr h)
            simp [hnot]
        rw [h1, h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hadj : P.oneSkeleton.Adj u v
        · simp [hadj, hadj.symm, hc_symm u v]
        · have hn : ¬ P.oneSkeleton.Adj v u := fun h ↦ hadj h.symm
          simp [hadj, hn]
      have hdeg_sum : (∑ u : P.Vertex, ∑ v ∈ P.oneSkeleton.neighborFinset u,
            c u v * (ψ j u) ^ 2) ≤ maxConductanceDegOf P c m := by
        calc ∑ u : P.Vertex, ∑ v ∈ P.oneSkeleton.neighborFinset u, c u v * (ψ j u) ^ 2
            = ∑ u : P.Vertex, (∑ v ∈ P.oneSkeleton.neighborFinset u, c u v) * (ψ j u) ^ 2 :=
                Finset.sum_congr rfl fun u _ ↦ (Finset.sum_mul _ _ _).symm
          _ ≤ ∑ u : P.Vertex, (maxConductanceDegOf P c m * m u) * (ψ j u) ^ 2 :=
                Finset.sum_le_sum fun u _ ↦
                  mul_le_mul_of_nonneg_right
                    (sum_neighborFinset_le_maxConductanceDegOf P hm_pos u) (sq_nonneg _)
          _ = maxConductanceDegOf P c m * ∑ u : P.Vertex, (ψ j u) ^ 2 * m u := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun u _ ↦ by ring
          _ = maxConductanceDegOf P c m := by rw [hψ_sq_sum j, mul_one]
      have hdir_le : graphDirichletForm P c (ψ j) ≤ 2 * maxConductanceDegOf P c m := by
        unfold graphDirichletForm
        have hstep := Finset.sum_le_sum (s := Finset.univ) fun u _ ↦
          Finset.sum_le_sum (hpw u)
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib] at hstep
        rw [hsum_v_eq] at hstep
        linarith
      exact hdir_le
    have hmem := lazy_walk_eigenvalue_mem_Icc (lam := 1 - q_j) (by linarith) (by linarith)
    rwa [← (heig_dirichlet j).1] at hmem
  -- Step 5: Identify the `μ_eig j = 1` eigenspace and bound `μ_eig j ≤ 1 - spectralGapLazyOf`
  -- on `μ_eig j ≠ 1`:
  have heig_sub_le : ∀ j : P.Vertex, μ_eig j ≠ 1 →
      μ_eig j ≤ 1 - spectralGapLazyOf P c m := by
    intro j hj_ne
    have hm0 := hmean_orth j hj_ne
    have hvar1 : discreteVar P m (ψ j) = 1 :=
      (discreteVar_eq_sum_sq_of_mean_zero P hm0).trans (hψ_sq_sum j)
    have hray := graphSpectralGap_mul_var_le P hc_nn hm_pos (ψ j)
    rw [hvar1, mul_one] at hray
    have hdiv : spectralGapLazyOf P c m ≤ 1 - μ_eig j := by
      rw [(heig_dirichlet j).2]
      unfold spectralGapLazyOf spectralGapStdOf
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hray hM.le) (by positivity)
    linarith
  have hψ_const_of_one : ∀ j : P.Vertex, μ_eig j = 1 → ∀ u : P.Vertex, ψ j u = ⟪b j, φ₀⟫ := by
    intro j hj1 u
    have hdir0 : graphDirichletForm P c (ψ j) = 0 := by
      have h := (heig_dirichlet j).2
      rw [hj1, sub_self] at h
      have hdiv0 : graphDirichletForm P c (ψ j) / maxConductanceDegOf P c m = 0 := by linarith
      exact (div_eq_zero_iff.mp hdiv0).resolve_right hM.ne'
    have hadj_eq : ∀ x y : P.Vertex, P.oneSkeleton.Adj x y → ψ j x = ψ j y := by
      intro x y hadj
      unfold graphDirichletForm at hdir0
      have hsum0 : ∑ a : P.Vertex, ∑ w ∈ P.oneSkeleton.neighborFinset a,
          c a w * (ψ j a - ψ j w) ^ 2 = 0 := by linarith
      have hu0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        Finset.sum_nonneg fun w hw ↦
          mul_nonneg (hc_nn a w ((P.oneSkeleton.mem_neighborFinset a w).mp hw))
            (sq_nonneg _)).mp hsum0 x (Finset.mem_univ x)
      have hv0 := (Finset.sum_eq_zero_iff_of_nonneg fun w hw ↦
        mul_nonneg (hc_nn x w ((P.oneSkeleton.mem_neighborFinset x w).mp hw))
          (sq_nonneg _)).mp hu0 y ((P.oneSkeleton.mem_neighborFinset x y).mpr hadj)
      have hsq0 : (ψ j x - ψ j y) ^ 2 = 0 :=
        (mul_eq_zero.mp hv0).resolve_left (hc_pos x y hadj).ne'
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hall_eq : ∀ w : P.Vertex, ψ j w = ψ j u := by
      intro w
      obtain ⟨p⟩ := P.oneSkeleton_connected w u
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact (hadj_eq _ _ hadj).trans ih
    have hm_eq : discreteMean P m (ψ j) = ψ j u := by
      unfold discreteMean
      simp_rw [hall_eq, ← Finset.mul_sum, hm_sum, mul_one]
    exact hm_eq.symm.trans (hψ_mean_inner j)
  let S_one : Finset P.Vertex := Finset.univ.filter fun j ↦ μ_eig j = 1
  let S_sub : Finset P.Vertex := Finset.univ.filter fun j ↦ μ_eig j ≠ 1
  have hsum_one : ∀ u v : P.Vertex, ∑ j ∈ S_one, ψ j u * ψ j v = 1 := by
    intro u v
    have hcongr : ∑ j ∈ S_one, ψ j u * ψ j v = ∑ j ∈ S_one, ⟪b j, φ₀⟫ ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hj1 := (Finset.mem_filter.mp hj).2
        rw [hψ_const_of_one j hj1 u, hψ_const_of_one j hj1 v, sq]
    have hzero_sub : ∑ j ∈ S_sub, ⟪b j, φ₀⟫ ^ 2 = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have hj_ne := (Finset.mem_filter.mp hj).2
        rw [← hψ_mean_inner j, hmean_orth j hj_ne, zero_pow two_ne_zero]
    have htot : ∑ j : P.Vertex, ⟪b j, φ₀⟫ ^ 2 = 1 := by
      rw [b.sum_sq_inner_right φ₀, ← real_inner_self_eq_norm_sq, hb_inner]
      have hsq : ∀ w : P.Vertex, φ₀ w * φ₀ w = m w := fun w ↦ by
        dsimp only [φ₀]
        exact Real.mul_self_sqrt (hm_pos w).le
      simp_rw [hsq]
      exact hm_sum
    have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ μ_eig j = 1)
      (fun j ↦ ⟪b j, φ₀⟫ ^ 2)
    change (∑ j ∈ S_one, ⟪b j, φ₀⟫ ^ 2) + (∑ j ∈ S_sub, ⟪b j, φ₀⟫ ^ 2) =
      ∑ j : P.Vertex, ⟪b j, φ₀⟫ ^ 2 at hpart
    linarith
  have hrel_sub : ∀ (t : ℕ) (u v : P.Vertex),
      (lazyWalkOf P c m ^ t) u v / m v - 1 =
        ∑ j ∈ S_sub, (μ_eig j) ^ t * ψ j u * ψ j v := by
    intro t u v
    have hpart := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ μ_eig j = 1)
      (fun j ↦ (μ_eig j) ^ t * ψ j u * ψ j v)
    change (∑ j ∈ S_one, (μ_eig j) ^ t * ψ j u * ψ j v) +
      (∑ j ∈ S_sub, (μ_eig j) ^ t * ψ j u * ψ j v) =
      ∑ j : P.Vertex, (μ_eig j) ^ t * ψ j u * ψ j v at hpart
    have hone_t : ∑ j ∈ S_one, (μ_eig j) ^ t * ψ j u * ψ j v = 1 := by
      refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans (hsum_one u v)
      rw [(Finset.mem_filter.mp hj).2, one_pow, one_mul]
    rw [hK_rel t u v, ← hpart, hone_t]
    ring
  have hsub_sq_u : ∀ u : P.Vertex, ∑ j ∈ S_sub, (ψ j u) ^ 2 = (1 - m u) / m u := by
    intro u
    have h0 := hrel_sub 0 u u
    simp only [pow_zero, Matrix.one_apply_eq, one_mul] at h0
    have hmu : m u ≠ 0 := (hm_pos u).ne'
    have hlhs : 1 / m u - 1 = (1 - m u) / m u := by field_simp [hmu]
    rw [hlhs] at h0
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h0.symm
    ring
  -- Show `S_sub.Nonempty` (since `Fintype.card P.Vertex ≥ 2` implies `m u₀ < 1` for some `u₀`),
  -- deducing `0 ≤ 1 - spectralGapLazyOf P c m` and `spectralGapLazyOf P c m ≤ 1`:
  have hex_sub : S_sub.Nonempty := by
    have hcard : 2 ≤ Fintype.card P.Vertex := P.card_vertex_ge_two hd
    have : Nontrivial P.Vertex := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u₀, u₁, hne⟩ := exists_pair_ne P.Vertex
    have hmu₀_lt : m u₀ < 1 := by
      have hnot : u₀ ∉ ({u₁} : Finset P.Vertex) := by simp [hne]
      have hle : m u₀ + m u₁ ≤ 1 := by
        calc m u₀ + m u₁ = ∑ v ∈ ({u₀, u₁} : Finset P.Vertex), m v := by
              rw [Finset.sum_insert hnot, Finset.sum_singleton]
          _ ≤ ∑ v : P.Vertex, m v := Finset.sum_le_univ_sum_of_nonneg fun v ↦ (hm_pos v).le
          _ = 1 := hm_sum
      linarith [hm_pos u₁]
    have hpos_sum : 0 < ∑ j ∈ S_sub, (ψ j u₀) ^ 2 := by
      rw [hsub_sq_u u₀]
      exact div_pos (sub_pos.mpr hmu₀_lt) (hm_pos u₀)
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hpos_sum
    exact lt_irrefl 0 hpos_sum
  obtain ⟨j_sub, hj_sub⟩ := hex_sub
  have h1mg_nn : 0 ≤ 1 - spectralGapLazyOf P c m :=
    (heig_bounds j_sub).1.trans (heig_sub_le j_sub (Finset.mem_filter.mp hj_sub).2)
  have hg_le1 : spectralGapLazyOf P c m ≤ 1 := by linarith
  -- Step 6: Pointwise relative-error contraction and `ℓ²(m)` variance contraction:
  refine ⟨h1mg_nn, hg_le1, ?_, ?_⟩
  · intro t u v
    rw [hrel_sub t u v]
    have hcs_sq : (∑ j ∈ S_sub, |ψ j u| * |ψ j v|) ^ 2 ≤
        (∑ j ∈ S_sub, (ψ j u) ^ 2) * (∑ j ∈ S_sub, (ψ j v) ^ 2) := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq S_sub (fun j ↦ |ψ j u|) (fun j ↦ |ψ j v|)
      simpa [sq_abs] using h
    have hcs : ∑ j ∈ S_sub, |ψ j u| * |ψ j v| ≤
        Real.sqrt ((1 - m u) / m u) * Real.sqrt ((1 - m v) / m v) := by
      rw [hsub_sq_u u, hsub_sq_u v] at hcs_sq
      have h1_nn : 0 ≤ (1 - m u) / m u :=
        (hsub_sq_u u) ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h2_nn : 0 ≤ (1 - m v) / m v :=
        (hsub_sq_u v) ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hrhs_sq : (Real.sqrt ((1 - m u) / m u) * Real.sqrt ((1 - m v) / m v)) ^ 2 =
          ((1 - m u) / m u) * ((1 - m v) / m v) := by
        rw [mul_pow, Real.sq_sqrt h1_nn, Real.sq_sqrt h2_nn]
      rw [← hrhs_sq] at hcs_sq
      exact le_of_sq_le_sq hcs_sq (by positivity)
    calc |∑ j ∈ S_sub, (μ_eig j) ^ t * ψ j u * ψ j v|
        ≤ ∑ j ∈ S_sub, |(μ_eig j) ^ t * ψ j u * ψ j v| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ S_sub, (μ_eig j) ^ t * (|ψ j u| * |ψ j v|) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_assoc, abs_mul, abs_mul,
            abs_of_nonneg (pow_nonneg (heig_bounds j).1 t)]
      _ ≤ ∑ j ∈ S_sub, (1 - spectralGapLazyOf P c m) ^ t * (|ψ j u| * |ψ j v|) :=
          Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (heig_bounds j).1
                (heig_sub_le j (Finset.mem_filter.mp hj).2) t)
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = (1 - spectralGapLazyOf P c m) ^ t * ∑ j ∈ S_sub, |ψ j u| * |ψ j v| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 - spectralGapLazyOf P c m) ^ t *
            (Real.sqrt ((1 - m u) / m u) * Real.sqrt ((1 - m v) / m v)) :=
          mul_le_mul_of_nonneg_left hcs (pow_nonneg h1mg_nn t)
      _ = (1 - spectralGapLazyOf P c m) ^ t *
            Real.sqrt ((1 - m u) / m u) * Real.sqrt ((1 - m v) / m v) := by ring
  · intro t u
    simp_rw [hrel_sub t u]
    -- Expand the square using `ℓ²(m)`-orthonormality `hψ_orthonormal`:
    have horth_sum : ∑ v : P.Vertex,
          m v * (∑ j ∈ S_sub, (μ_eig j) ^ t * ψ j u * ψ j v) ^ 2 =
        ∑ j ∈ S_sub, (μ_eig j) ^ (2 * t) * (ψ j u) ^ 2 := by
      have hexp_v : ∀ v : P.Vertex,
          m v * (∑ j ∈ S_sub, (μ_eig j) ^ t * ψ j u * ψ j v) ^ 2 =
            ∑ j₁ ∈ S_sub, ∑ j₂ ∈ S_sub,
              ((μ_eig j₁) ^ t * ψ j₁ u) * ((μ_eig j₂) ^ t * ψ j₂ u) *
                (m v * ψ j₁ v * ψ j₂ v) := fun v ↦ by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j₂ _ ↦ by ring
      simp_rw [hexp_v]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
      rw [Finset.sum_comm]
      have hinner_j₂ : ∀ j₂ ∈ S_sub,
          (∑ v : P.Vertex,
            ((μ_eig j₁) ^ t * ψ j₁ u) * ((μ_eig j₂) ^ t * ψ j₂ u) *
              (m v * ψ j₁ v * ψ j₂ v)) =
          if j₁ = j₂ then (μ_eig j₁) ^ (2 * t) * (ψ j₁ u) ^ 2 else 0 := by
        intro j₂ _
        rw [← Finset.mul_sum, hψ_orthonormal j₁ j₂]
        by_cases h12 : j₁ = j₂
        · subst h12
          simp only [↓reduceIte, mul_one]
          rw [two_mul, pow_add]
          ring
        · simp [h12]
      rw [Finset.sum_congr rfl hinner_j₂, ← Finset.add_sum_erase _ _ hj₁]
      simp only [↓reduceIte]
      have h0 : ∑ j₂ ∈ S_sub.erase j₁,
          (if j₁ = j₂ then (μ_eig j₁) ^ (2 * t) * (ψ j₁ u) ^ 2 else 0) = 0 :=
        Finset.sum_eq_zero fun j₂ hj₂ ↦ by
          have hne : j₁ ≠ j₂ := (Finset.mem_erase.mp hj₂).1.symm
          simp [hne]
      rw [h0, add_zero]
    rw [horth_sum]
    calc ∑ j ∈ S_sub, (μ_eig j) ^ (2 * t) * (ψ j u) ^ 2
        ≤ ∑ j ∈ S_sub, (1 - spectralGapLazyOf P c m) ^ (2 * t) * (ψ j u) ^ 2 :=
          Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (heig_bounds j).1
                (heig_sub_le j (Finset.mem_filter.mp hj).2) (2 * t))
              (sq_nonneg _)
      _ = (1 - spectralGapLazyOf P c m) ^ (2 * t) * ∑ j ∈ S_sub, (ψ j u) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = (1 - spectralGapLazyOf P c m) ^ (2 * t) * ((1 - m u) / m u) := by
          rw [hsub_sq_u u]

/-- General total-variation decay and mixing-time bounds for any reversible pair `(c, m)` with
positive spectral gap (`cor:mixing-time`). -/
theorem cor_mixing_time_of {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    {c : P.Vertex → P.Vertex → ℝ} (hc_symm : ∀ u v, c u v = c v u)
    (hc_pos : ∀ u v, P.oneSkeleton.Adj u v → 0 < c u v)
    {m : P.Vertex → ℝ} (hm_pos : ∀ v, 0 < m v) (hm_sum : ∑ v, m v = 1)
    (hgap_pos : 0 < graphSpectralGap P c m) :
    0 < spectralGapLazyOf P c m ∧
    (∀ t : ℕ,
      maxTvDist P (lazyWalkOf P c m) m t ≤
        Real.exp (-(t : ℝ) * spectralGapLazyOf P c m) / minVertexMassOf P m ∧
      maxTvDist P (lazyWalkOf P c m) m t ≤
        Real.exp (-(t : ℝ) * spectralGapLazyOf P c m) /
          (2 * Real.sqrt (minVertexMassOf P m))) ∧
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
      tvMixingTimeOf P c m ε ≤
        Nat.ceil ((spectralGapLazyOf P c m)⁻¹ *
          Real.log (1 / (ε * minVertexMassOf P m))) ∧
      tvMixingTimeOf P c m ε ≤
        Nat.ceil ((spectralGapLazyOf P c m)⁻¹ *
          Real.log (1 / (2 * ε * Real.sqrt (minVertexMassOf P m)))) ∧
      (1 ≤ 2 * ε * Real.sqrt (minVertexMassOf P m) → tvMixingTimeOf P c m ε = 0) := by
  have hM : 0 < maxConductanceDegOf P c m := maxConductanceDegOf_pos P hd hc_pos hm_pos
  have hγ_std_pos : 0 < spectralGapStdOf P c m := div_pos hgap_pos hM
  have hγ_pos : 0 < spectralGapLazyOf P c m := by
    have hhalf_id : 1 - (1 - spectralGapStdOf P c m / 2) = spectralGapLazyOf P c m := by
      rw [cheeger_mixing_gap_half]
      unfold spectralGapLazyOf
      ring
    rw [← hhalf_id, cheeger_mixing_gap_half]
    exact half_pos hγ_std_pos
  obtain ⟨_, hγ_le1, hpw, hl2⟩ :=
    lazyWalkOf_spectral_contraction P hd hc_symm hc_pos hm_pos hm_sum
  obtain ⟨hdec0, _⟩ := mixing_time_decay_factor_mem hγ_pos hγ_le1
  have hm_min_pos : 0 < minVertexMassOf P m := minVertexMassOf_pos P hm_pos
  have hpow_le_exp : ∀ t : ℕ,
      (1 - spectralGapLazyOf P c m) ^ t ≤
        Real.exp (-(t : ℝ) * spectralGapLazyOf P c m) := by
    intro t
    have h1 : 1 - spectralGapLazyOf P c m ≤ Real.exp (-spectralGapLazyOf P c m) := by
      have h := Real.add_one_le_exp (-spectralGapLazyOf P c m)
      linarith
    calc (1 - spectralGapLazyOf P c m) ^ t
        ≤ (Real.exp (-spectralGapLazyOf P c m)) ^ t := pow_le_pow_left₀ hdec0 h1 t
      _ = Real.exp (-(t : ℝ) * spectralGapLazyOf P c m) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  have htv_bounds : ∀ t : ℕ,
      maxTvDist P (lazyWalkOf P c m) m t ≤
        Real.exp (-(t : ℝ) * spectralGapLazyOf P c m) / minVertexMassOf P m ∧
      maxTvDist P (lazyWalkOf P c m) m t ≤
        Real.exp (-(t : ℝ) * spectralGapLazyOf P c m) /
          (2 * Real.sqrt (minVertexMassOf P m)) := by
    intro t
    have hsqrt_le : ∀ w : P.Vertex,
        Real.sqrt ((1 - m w) / m w) ≤ Real.sqrt (1 / minVertexMassOf P m) := fun w ↦ by
      refine Real.sqrt_le_sqrt ?_
      calc (1 - m w) / m w ≤ 1 / m w :=
            div_le_div_of_nonneg_right (by linarith [hm_pos w]) (hm_pos w).le
        _ ≤ 1 / minVertexMassOf P m :=
            one_div_le_one_div_of_le hm_min_pos (minVertexMassOf_le P m w)
    constructor
    · unfold maxTvDist
      rw [Finset.sup'_le_iff]
      intro u _
      unfold tvDistFromStationary
      have hv_bound : ∀ v : P.Vertex,
          |(lazyWalkOf P c m ^ t) u v - m v| ≤
            m v * (Real.exp (-(t : ℝ) * spectralGapLazyOf P c m) / minVertexMassOf P m) := by
        intro v
        have hmv_pos := hm_pos v
        have hrel_eq : |(lazyWalkOf P c m ^ t) u v - m v| =
            m v * |(lazyWalkOf P c m ^ t) u v / m v - 1| := by
          have hrw : (lazyWalkOf P c m ^ t) u v - m v =
              m v * ((lazyWalkOf P c m ^ t) u v / m v - 1) := by field_simp [hmv_pos.ne']
          rw [hrw, abs_mul, abs_of_pos hmv_pos]
        rw [hrel_eq]
        refine mul_le_mul_of_nonneg_left ?_ hmv_pos.le
        have hprod_sqrt :
            Real.sqrt ((1 - m u) / m u) * Real.sqrt ((1 - m v) / m v) ≤
              1 / minVertexMassOf P m := by
          calc Real.sqrt ((1 - m u) / m u) * Real.sqrt ((1 - m v) / m v)
              ≤ Real.sqrt (1 / minVertexMassOf P m) * Real.sqrt (1 / minVertexMassOf P m) :=
                mul_le_mul (hsqrt_le u) (hsqrt_le v) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            _ = 1 / minVertexMassOf P m := Real.mul_self_sqrt (by positivity)
        calc |(lazyWalkOf P c m ^ t) u v / m v - 1|
            ≤ (1 - spectralGapLazyOf P c m) ^ t *
                (Real.sqrt ((1 - m u) / m u) * Real.sqrt ((1 - m v) / m v)) := by
                simpa [mul_assoc] using hpw t u v
          _ ≤ Real.exp (-(t : ℝ) * spectralGapLazyOf P c m) * (1 / minVertexMassOf P m) :=
                mul_le_mul (hpow_le_exp t) hprod_sqrt
                  (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
                  (Real.exp_pos _).le
          _ = Real.exp (-(t : ℝ) * spectralGapLazyOf P c m) / minVertexMassOf P m :=
                mul_one_div _ _
      calc (1 / 2 : ℝ) * ∑ v : P.Vertex, |(lazyWalkOf P c m ^ t) u v - m v|
          ≤ (1 / 2 : ℝ) * ∑ v : P.Vertex,
              m v * (Real.exp (-(t : ℝ) * spectralGapLazyOf P c m) / minVertexMassOf P m) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ ↦ hv_bound v) (by positivity)
        _ = (1 / 2 : ℝ) *
              (Real.exp (-(t : ℝ) * spectralGapLazyOf P c m) / minVertexMassOf P m) := by
            rw [← Finset.sum_mul, hm_sum, one_mul]
        _ ≤ Real.exp (-(t : ℝ) * spectralGapLazyOf P c m) / minVertexMassOf P m := by
            have hpos : 0 ≤ Real.exp (-(t : ℝ) * spectralGapLazyOf P c m) /
                minVertexMassOf P m := div_nonneg (Real.exp_pos _).le hm_min_pos.le
            linarith
    · unfold maxTvDist
      rw [Finset.sup'_le_iff]
      intro u _
      unfold tvDistFromStationary
      -- Cauchy–Schwarz `(∑ v, |K^t u v - m v|)^2 ≤ ∑ v, m v * ((K^t u v / m v) - 1)^2`:
      have hcs : (∑ v : P.Vertex, |(lazyWalkOf P c m ^ t) u v - m v|) ^ 2 ≤
          ∑ v : P.Vertex, m v * ((lazyWalkOf P c m ^ t) u v / m v - 1) ^ 2 := by
        have hterm : ∀ v : P.Vertex,
            |(lazyWalkOf P c m ^ t) u v - m v| =
              Real.sqrt (m v) *
                (Real.sqrt (m v) * |(lazyWalkOf P c m ^ t) u v / m v - 1|) := fun v ↦ by
          have hmv := hm_pos v
          have hrw : (lazyWalkOf P c m ^ t) u v - m v =
              m v * ((lazyWalkOf P c m ^ t) u v / m v - 1) := by field_simp [hmv.ne']
          rw [hrw, abs_mul, abs_of_pos hmv, ← mul_assoc, Real.mul_self_sqrt hmv.le]
        simp_rw [hterm]
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun v ↦ Real.sqrt (m v))
          (fun v ↦ Real.sqrt (m v) * |(lazyWalkOf P c m ^ t) u v / m v - 1|)
        have hsum1 : ∑ v : P.Vertex, (Real.sqrt (m v)) ^ 2 = 1 := by
          have hsq : ∀ v : P.Vertex, (Real.sqrt (m v)) ^ 2 = m v := fun v ↦
            Real.sq_sqrt (hm_pos v).le
          simp_rw [hsq]
          exact hm_sum
        have hsum2 : ∑ v : P.Vertex,
            (Real.sqrt (m v) * |(lazyWalkOf P c m ^ t) u v / m v - 1|) ^ 2 =
            ∑ v : P.Vertex, m v * ((lazyWalkOf P c m ^ t) u v / m v - 1) ^ 2 :=
          Finset.sum_congr rfl fun v _ ↦ by
            rw [mul_pow, Real.sq_sqrt (hm_pos v).le, sq_abs]
        rw [hsum1, one_mul, hsum2] at h
        exact h
      have hl2_bound : ∑ v : P.Vertex, m v * ((lazyWalkOf P c m ^ t) u v / m v - 1) ^ 2 ≤
          (Real.exp (-(t : ℝ) * spectralGapLazyOf P c m) /
            Real.sqrt (minVertexMassOf P m)) ^ 2 := by
        have hu_le : (1 - m u) / m u ≤ 1 / minVertexMassOf P m := by
          calc (1 - m u) / m u ≤ 1 / m u :=
                div_le_div_of_nonneg_right (by linarith [hm_pos u]) (hm_pos u).le
            _ ≤ 1 / minVertexMassOf P m :=
                one_div_le_one_div_of_le hm_min_pos (minVertexMassOf_le P m u)
        have hpow2 : (1 - spectralGapLazyOf P c m) ^ (2 * t) ≤
            (Real.exp (-(t : ℝ) * spectralGapLazyOf P c m)) ^ 2 := by
          rw [mul_comm 2 t, pow_mul]
          exact pow_le_pow_left₀ (pow_nonneg hdec0 t) (hpow_le_exp t) 2
        calc ∑ v : P.Vertex, m v * ((lazyWalkOf P c m ^ t) u v / m v - 1) ^ 2
            ≤ (1 - spectralGapLazyOf P c m) ^ (2 * t) * ((1 - m u) / m u) := hl2 t u
          _ ≤ (Real.exp (-(t : ℝ) * spectralGapLazyOf P c m)) ^ 2 *
                (1 / minVertexMassOf P m) :=
              mul_le_mul hpow2 hu_le
                (div_nonneg (sub_nonneg.mpr (by
                  rw [← hm_sum]
                  exact Finset.single_le_sum (f := m) (fun w _ ↦ (hm_pos w).le)
                    (Finset.mem_univ u))) (hm_pos u).le)
                (sq_nonneg _)
          _ = (Real.exp (-(t : ℝ) * spectralGapLazyOf P c m) /
                Real.sqrt (minVertexMassOf P m)) ^ 2 := by
              rw [div_pow, Real.sq_sqrt hm_min_pos.le, mul_one_div]
      have hsum_le : ∑ v : P.Vertex, |(lazyWalkOf P c m ^ t) u v - m v| ≤
          Real.exp (-(t : ℝ) * spectralGapLazyOf P c m) /
            Real.sqrt (minVertexMassOf P m) :=
        le_of_sq_le_sq (hcs.trans hl2_bound) (by positivity)
      calc (1 / 2 : ℝ) * ∑ v : P.Vertex, |(lazyWalkOf P c m ^ t) u v - m v|
          ≤ (1 / 2 : ℝ) *
              (Real.exp (-(t : ℝ) * spectralGapLazyOf P c m) /
                Real.sqrt (minVertexMassOf P m)) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = Real.exp (-(t : ℝ) * spectralGapLazyOf P c m) /
              (2 * Real.sqrt (minVertexMassOf P m)) := by ring
  -- Helper deriving `sInf ≤ Nat.ceil (...)` from `maxTvDist ... t ≤ exp(-t * γ) / C`:
  have hceil_bound : ∀ {C ε : ℝ}, 0 < C → 0 < ε →
      (∀ t : ℕ, maxTvDist P (lazyWalkOf P c m) m t ≤
        Real.exp (-(t : ℝ) * spectralGapLazyOf P c m) / C) →
      tvMixingTimeOf P c m ε ≤
        Nat.ceil ((spectralGapLazyOf P c m)⁻¹ * Real.log (1 / (ε * C))) := by
    intro C ε hC hε hdec
    set N := Nat.ceil ((spectralGapLazyOf P c m)⁻¹ * Real.log (1 / (ε * C)))
    refine Nat.sInf_le ?_
    change maxTvDist P (lazyWalkOf P c m) m N ≤ ε
    have hle_N : (spectralGapLazyOf P c m)⁻¹ * Real.log (1 / (ε * C)) ≤ (N : ℝ) :=
      Nat.le_ceil _
    have hlog_le : Real.log (1 / (ε * C)) ≤ (N : ℝ) * spectralGapLazyOf P c m := by
      have hm := mul_le_mul_of_nonneg_left hle_N hγ_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hγ_pos.ne', one_mul] at hm
      linarith
    have hneg_le : -(N : ℝ) * spectralGapLazyOf P c m ≤ Real.log (ε * C) := by
      have hinv : Real.log (1 / (ε * C)) = -Real.log (ε * C) := by
        rw [one_div, Real.log_inv]
      linarith
    have hexp_le : Real.exp (-(N : ℝ) * spectralGapLazyOf P c m) ≤ ε * C := by
      calc Real.exp (-(N : ℝ) * spectralGapLazyOf P c m)
          ≤ Real.exp (Real.log (ε * C)) := Real.exp_le_exp.mpr hneg_le
        _ = ε * C := Real.exp_log (mul_pos hε hC)
    calc maxTvDist P (lazyWalkOf P c m) m N
        ≤ Real.exp (-(N : ℝ) * spectralGapLazyOf P c m) / C := hdec N
      _ ≤ (ε * C) / C := div_le_div_of_nonneg_right hexp_le hC.le
      _ = ε := mul_div_cancel_right₀ ε hC.ne'
  refine ⟨hγ_pos, htv_bounds, fun {ε} hε _ ↦ ?_⟩
  have hb1 := hceil_bound hm_min_pos hε (fun t ↦ (htv_bounds t).1)
  have hb2 := hceil_bound (mul_pos two_pos (Real.sqrt_pos.mpr hm_min_pos)) hε
    (fun t ↦ (htv_bounds t).2)
  rw [show ε * (2 * Real.sqrt (minVertexMassOf P m)) =
      2 * ε * Real.sqrt (minVertexMassOf P m) by ring] at hb2
  refine ⟨hb1, hb2, fun hge1 ↦ ?_⟩
  have hlog_np : Real.log (1 / (2 * ε * Real.sqrt (minVertexMassOf P m))) ≤ 0 := by
    refine Real.log_nonpos (by positivity) ?_
    exact div_le_one_of_le₀ hge1 (by positivity)
  have hprod_np : (spectralGapLazyOf P c m)⁻¹ *
      Real.log (1 / (2 * ε * Real.sqrt (minVertexMassOf P m))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hγ_pos.le) hlog_np
  have hceil0 : Nat.ceil ((spectralGapLazyOf P c m)⁻¹ *
      Real.log (1 / (2 * ε * Real.sqrt (minVertexMassOf P m)))) = 0 :=
    Nat.ceil_eq_zero.mpr hprod_np
  exact Nat.eq_zero_of_le_zero (hb2.trans_eq hceil0)

/-- **Corollary `cor:mixing-time` (`AlexandrovSpectralPolytopes-2026.tex` L877–905,
Lazy Random-Walk Mixing Time)**:
for every `P : ConvexPolytope d` (`3 ≤ d`), `T : PullingTriangulation P`, and $\varepsilon \in
(0, 1 / 2]$, `lazyWalk P T` satisfies both the Levin–Peres Theorem 12.4 bound and the reversible
$\ell^2$-contraction bound combined with MainTheorem A. -/
theorem cor_mixing_time {d : ℕ} (P : ConvexPolytope d) (T : PullingTriangulation P)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    spectralGapLazy P T = (1 / 2 : ℝ) * spectralGapStd P T ∧
    0 < minVertexMass P T ∧
    tvMixingTime P T ε ≤
      Nat.ceil ((spectralGapLazy P T)⁻¹ * Real.log (1 / (ε * minVertexMass P T))) ∧
    tvMixingTime P T ε ≤
      Nat.ceil ((spectralGapLazy P T)⁻¹ *
        Real.log (1 / (2 * ε * Real.sqrt (minVertexMass P T)))) ∧
    tvMixingTime P T ε ≤
      Nat.ceil (((2 * ((d : ℝ) + 1) * maxConductanceDeg P T * (boundaryDiam P) ^ 2) / Real.pi ^ 2) *
        Real.log (1 / (2 * ε * Real.sqrt (minVertexMass P T)))) ∧
    (1 ≤ 2 * ε * Real.sqrt (minVertexMass P T) → tvMixingTime P T ε = 0) := by
  have hd1_pos : 0 < (d : ℝ) + 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast T.three_le_dim
    linarith
  have hM_pos : 0 < maxConductanceDeg P T := maxConductanceDeg_pos P T
  have hD_pos : 0 < boundaryDiam P := boundaryDiam_pos P T.two_le_dim
  have hgap_pos : 0 < graphSpectralGap P (routedConductance P T) T.baryWeight :=
    lt_of_lt_of_le
      (div_pos (sq_pos_of_pos Real.pi_pos) (mul_pos hd1_pos (sq_pos_of_pos hD_pos)))
      (graphSpectralGap_routed_ge_pi_sq P T)
  obtain ⟨hγ_pos, _, hmix⟩ := cor_mixing_time_of P T.one_le_dim
    (routedConductance_symm P T)
    (fun _ _ hadj ↦ routedConductance_pos P T hadj)
    T.baryWeight_pos T.sum_baryWeight_eq_one hgap_pos
  obtain ⟨hb1, hb2, hzero⟩ := hmix hε0 hε1
  change tvMixingTime P T ε ≤
    Nat.ceil ((spectralGapLazy P T)⁻¹ * Real.log (1 / (ε * minVertexMass P T))) at hb1
  change tvMixingTime P T ε ≤
    Nat.ceil ((spectralGapLazy P T)⁻¹ *
      Real.log (1 / (2 * ε * Real.sqrt (minVertexMass P T)))) at hb2
  have hcond := (spectralGapStd_ge_conditioning P T).1
  have hγ_lo : Real.pi ^ 2 /
        (2 * ((d : ℝ) + 1) * maxConductanceDeg P T * (boundaryDiam P) ^ 2) ≤
      spectralGapLazy P T := by
    unfold spectralGapLazy
    calc Real.pi ^ 2 / (2 * ((d : ℝ) + 1) * maxConductanceDeg P T * (boundaryDiam P) ^ 2)
        = (1 / 2 : ℝ) *
            (Real.pi ^ 2 / (((d : ℝ) + 1) * maxConductanceDeg P T * (boundaryDiam P) ^ 2)) := by
            field_simp [hd1_pos.ne', hM_pos.ne', hD_pos.ne']
      _ ≤ (1 / 2 : ℝ) * spectralGapStd P T :=
          mul_le_mul_of_nonneg_left hcond (by positivity)
  have hlo_pos : 0 < Real.pi ^ 2 /
      (2 * ((d : ℝ) + 1) * maxConductanceDeg P T * (boundaryDiam P) ^ 2) :=
    div_pos (sq_pos_of_pos Real.pi_pos)
      (mul_pos (mul_pos (mul_pos two_pos hd1_pos) hM_pos) (sq_pos_of_pos hD_pos))
  have hinv_le : (spectralGapLazy P T)⁻¹ ≤
      (2 * ((d : ℝ) + 1) * maxConductanceDeg P T * (boundaryDiam P) ^ 2) / Real.pi ^ 2 := by
    have h := inv_anti₀ hlo_pos hγ_lo
    rwa [inv_div] at h
  -- Compare ceilings in both signs of `Real.log (1 / (2 * ε * √m_min))`:
  set L := Real.log (1 / (2 * ε * Real.sqrt (minVertexMass P T)))
  have hceil_mono :
      Nat.ceil ((spectralGapLazy P T)⁻¹ * L) ≤
        Nat.ceil (((2 * ((d : ℝ) + 1) * maxConductanceDeg P T * (boundaryDiam P) ^ 2) /
          Real.pi ^ 2) * L) := by
    by_cases hL : 0 ≤ L
    · exact Nat.ceil_mono (mul_le_mul_of_nonneg_right hinv_le hL)
    · push Not at hL
      have hc1 : Nat.ceil ((spectralGapLazy P T)⁻¹ * L) = 0 :=
        Nat.ceil_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hγ_pos.le) hL.le)
      rw [hc1]
      exact Nat.zero_le _
  exact ⟨rfl, minVertexMass_pos P T, hb1, hb2, hb2.trans hceil_mono, hzero⟩

/-! ### 3. Chung-Type Combinatorial Diameter Bound (`cor:chung-diameter`) -/

/-- Support propagation of `lazyWalkOf`: if `(lazyWalkOf P c m ^ t) u v ≠ 0`, then `u` and `v` lie
at graph distance at most `t` in `P.oneSkeleton` (`AlexandrovSpectralPolytopes-2026.tex` L922). -/
theorem dist_le_of_lazyWalkOf_pow_ne_zero {d : ℕ} (P : ConvexPolytope d)
    (c : P.Vertex → P.Vertex → ℝ) (m : P.Vertex → ℝ) :
    ∀ (t : ℕ) {u v : P.Vertex}, (lazyWalkOf P c m ^ t) u v ≠ 0 →
      P.oneSkeleton.dist u v ≤ t
  | 0, u, v, hne => by
    rw [pow_zero] at hne
    by_cases huv : u = v
    · subst huv; simp
    · exact absurd (Matrix.one_apply_ne huv) hne
  | t + 1, u, v, hne => by
    rw [pow_succ, Matrix.mul_apply] at hne
    obtain ⟨w, _, hw_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h1 : (lazyWalkOf P c m ^ t) u w ≠ 0 := left_ne_zero_of_mul hw_ne
    have h2 : lazyWalkOf P c m w v ≠ 0 := right_ne_zero_of_mul hw_ne
    have hduw : P.oneSkeleton.dist u w ≤ t := dist_le_of_lazyWalkOf_pow_ne_zero P c m t h1
    by_cases hwv : w = v
    · subst hwv; omega
    · have hadj : P.oneSkeleton.Adj w v := by
        by_contra hnot
        apply h2
        unfold lazyWalkOf
        simp [Matrix.one_apply_ne hwv, uniformizedWalkOf, hwv, hnot]
      have htri : P.oneSkeleton.dist u v ≤ P.oneSkeleton.dist u w + P.oneSkeleton.dist w v :=
        (P.oneSkeleton_connected).dist_triangle
      have hdwv : P.oneSkeleton.dist w v = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
      omega

/-- General Chung-type combinatorial diameter bound for any reversible pair `(c, m)` with positive
spectral gap (`cor:chung-diameter`). -/
theorem cor_chung_diameter_of {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    {c : P.Vertex → P.Vertex → ℝ} (hc_symm : ∀ u v, c u v = c v u)
    (hc_pos : ∀ u v, P.oneSkeleton.Adj u v → 0 < c u v)
    {m : P.Vertex → ℝ} (hm_pos : ∀ v, 0 < m v) (hm_sum : ∑ v, m v = 1)
    (hgap_pos : 0 < graphSpectralGap P c m) :
    (P.combDiam : ℝ) ≤
      1 + (2 / spectralGapStdOf P c m) * Real.log (1 / minVertexMassOf P m) ∧
    P.combDiam ≤
      1 + Nat.floor ((2 / spectralGapStdOf P c m) * Real.log (1 / minVertexMassOf P m)) := by
  have hM : 0 < maxConductanceDegOf P c m := maxConductanceDegOf_pos P hd hc_pos hm_pos
  set γ := spectralGapStdOf P c m
  have hγ_pos : 0 < γ := div_pos hgap_pos hM
  set m_min := minVertexMassOf P m
  have hm_min_pos : 0 < m_min := minVertexMassOf_pos P hm_pos
  have hm_min_lt1 : m_min < 1 := minVertexMassOf_lt_one P hd hm_sum
  have hlog_pos : 0 < Real.log (1 / m_min) :=
    Real.log_pos ((one_lt_div hm_min_pos).mpr hm_min_lt1)
  have hrhs_nn : 0 ≤ (2 / γ) * Real.log (1 / m_min) := by positivity
  by_cases hΔ : P.combDiam ≤ 1
  · refine ⟨?_, by omega⟩
    have hΔ_cast : (P.combDiam : ℝ) ≤ 1 := by exact_mod_cast hΔ
    linarith
  · push Not at hΔ
    -- `2 ≤ P.combDiam`: choose `u, v` realizing `P.oneSkeleton.dist u v = P.combDiam` and set
    -- `t := P.combDiam - 1`:
    obtain ⟨u, v, huv_dist⟩ := P.oneSkeleton.exists_dist_eq_diam
    have hdist_eq : P.oneSkeleton.dist u v = P.combDiam := huv_dist
    set t : ℕ := P.combDiam - 1
    have ht_lt : t < P.oneSkeleton.dist u v := by omega
    have hKt_zero : (lazyWalkOf P c m ^ t) u v = 0 := by
      by_contra hne
      exact not_le_of_gt ht_lt (dist_le_of_lazyWalkOf_pow_ne_zero P c m t hne)
    obtain ⟨hdec0, _, hpw, _⟩ :=
      lazyWalkOf_spectral_contraction P hd hc_symm hc_pos hm_pos hm_sum
    have hpw_uv := hpw t u v
    rw [hKt_zero, zero_div, zero_sub, abs_neg, abs_one] at hpw_uv
    have huv_ne : u ≠ v := by
      intro heq
      rw [heq, SimpleGraph.dist_self] at hdist_eq
      omega
    have hmu_lt1 : m u < 1 := by
      have hnot : u ∉ ({v} : Finset P.Vertex) := by simp [huv_ne]
      have hle : m u + m v ≤ 1 := by
        calc m u + m v = ∑ w ∈ ({u, v} : Finset P.Vertex), m w := by
              rw [Finset.sum_insert hnot, Finset.sum_singleton]
          _ ≤ ∑ w : P.Vertex, m w := Finset.sum_le_univ_sum_of_nonneg fun w ↦ (hm_pos w).le
          _ = 1 := hm_sum
      linarith [hm_pos v]
    have hmv_lt1 : m v < 1 := by
      have hnot : u ∉ ({v} : Finset P.Vertex) := by simp [huv_ne]
      have hle : m u + m v ≤ 1 := by
        calc m u + m v = ∑ w ∈ ({u, v} : Finset P.Vertex), m w := by
              rw [Finset.sum_insert hnot, Finset.sum_singleton]
          _ ≤ ∑ w : P.Vertex, m w := Finset.sum_le_univ_sum_of_nonneg fun w ↦ (hm_pos w).le
          _ = 1 := hm_sum
      linarith [hm_pos u]
    have hsu_pos : 0 < Real.sqrt ((1 - m u) / m u) :=
      Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hmu_lt1) (hm_pos u))
    have hsv_pos : 0 < Real.sqrt ((1 - m v) / m v) :=
      Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hmv_lt1) (hm_pos v))
    have hsu_lt : Real.sqrt ((1 - m u) / m u) < Real.sqrt (1 / m_min) := by
      refine Real.sqrt_lt_sqrt (div_pos (sub_pos.mpr hmu_lt1) (hm_pos u)).le ?_
      have hlt1 : (1 - m u) / m u < 1 / m u :=
        div_lt_div_of_pos_right (by linarith [hm_pos u]) (hm_pos u)
      exact lt_of_lt_of_le hlt1 (one_div_le_one_div_of_le hm_min_pos (minVertexMassOf_le P m u))
    have hsv_lt : Real.sqrt ((1 - m v) / m v) < Real.sqrt (1 / m_min) := by
      refine Real.sqrt_lt_sqrt (div_pos (sub_pos.mpr hmv_lt1) (hm_pos v)).le ?_
      have hlt1 : (1 - m v) / m v < 1 / m v :=
        div_lt_div_of_pos_right (by linarith [hm_pos v]) (hm_pos v)
      exact lt_of_lt_of_le hlt1 (one_div_le_one_div_of_le hm_min_pos (minVertexMassOf_le P m v))
    have hprod_lt : Real.sqrt ((1 - m u) / m u) * Real.sqrt ((1 - m v) / m v) < 1 / m_min := by
      calc Real.sqrt ((1 - m u) / m u) * Real.sqrt ((1 - m v) / m v)
          < Real.sqrt (1 / m_min) * Real.sqrt (1 / m_min) :=
            mul_lt_mul'' hsu_lt hsv_lt hsu_pos.le hsv_pos.le
        _ = 1 / m_min := Real.mul_self_sqrt (by positivity)
    have hpow_pos : 0 < (1 - spectralGapLazyOf P c m) ^ t := by
      by_contra hnp
      have h0 : (1 - spectralGapLazyOf P c m) ^ t = 0 :=
        le_antisymm (not_lt.mp hnp) (pow_nonneg hdec0 t)
      rw [h0, zero_mul, zero_mul] at hpw_uv
      linarith
    have hpow_exp : (1 - spectralGapLazyOf P c m) ^ t ≤ Real.exp (-((t : ℝ) * γ / 2)) := by
      have h1 : 1 - spectralGapLazyOf P c m ≤ Real.exp (-spectralGapLazyOf P c m) := by
        have h := Real.add_one_le_exp (-spectralGapLazyOf P c m)
        linarith
      calc (1 - spectralGapLazyOf P c m) ^ t
          ≤ (Real.exp (-spectralGapLazyOf P c m)) ^ t := pow_le_pow_left₀ hdec0 h1 t
        _ = Real.exp (-((t : ℝ) * γ / 2)) := by
            rw [← Real.exp_nat_mul]
            congr 1
            unfold spectralGapLazyOf
            dsimp only [γ]
            ring
    have hexp_gt1 : 1 < Real.exp (-((t : ℝ) * γ / 2)) / m_min := by
      calc (1 : ℝ)
          ≤ (1 - spectralGapLazyOf P c m) ^ t *
              (Real.sqrt ((1 - m u) / m u) * Real.sqrt ((1 - m v) / m v)) := by
              simpa [mul_assoc] using hpw_uv
        _ < (1 - spectralGapLazyOf P c m) ^ t * (1 / m_min) :=
            mul_lt_mul_of_pos_left hprod_lt hpow_pos
        _ ≤ Real.exp (-((t : ℝ) * γ / 2)) * (1 / m_min) :=
            mul_le_mul_of_nonneg_right hpow_exp (by positivity)
        _ = Real.exp (-((t : ℝ) * γ / 2)) / m_min := mul_one_div _ _
    have ht_bound := v3_chung_exp_log_bound hγ_pos hm_min_pos hm_min_lt1 hexp_gt1
    have hΔ_eq : P.combDiam = 1 + t := by omega
    have hΔ_cast : (P.combDiam : ℝ) = 1 + (t : ℝ) := by exact_mod_cast hΔ_eq
    refine ⟨by linarith, ?_⟩
    have ht_floor : t ≤ Nat.floor ((2 / γ) * Real.log (1 / m_min)) :=
      Nat.le_floor ht_bound.le
    omega

/-- **Corollary `cor:chung-diameter` (`AlexandrovSpectralPolytopes-2026.tex` L907–931,
Chung-Type Combinatorial Diameter Bound)**:
for every `P : ConvexPolytope d` (`3 ≤ d`) and `T : PullingTriangulation P`,
$$\Delta(P) \le 1 + \frac{2}{\gamma(K_{\mathrm{std}})} \log\!\left(\frac{1}{m_{\min}}\right)
  \le 1 + \frac{2(d + 1)\,M_{\mathrm{deg}}(P, \mathcal{T})\,D_{\partial P}^2}{\pi^2}
    \log\!\left(\frac{1}{m_{\min}}\right).$$ -/
theorem cor_chung_diameter {d : ℕ} (P : ConvexPolytope d) (T : PullingTriangulation P) :
    (P.combDiam : ℝ) ≤
      1 + (2 / spectralGapStd P T) * Real.log (1 / minVertexMass P T) ∧
    (2 / spectralGapStd P T) * Real.log (1 / minVertexMass P T) ≤
      ((2 * ((d : ℝ) + 1) * maxConductanceDeg P T * (boundaryDiam P) ^ 2) / Real.pi ^ 2) *
        Real.log (1 / minVertexMass P T) ∧
    (P.combDiam : ℝ) ≤
      1 + ((2 * ((d : ℝ) + 1) * maxConductanceDeg P T * (boundaryDiam P) ^ 2) / Real.pi ^ 2) *
        Real.log (1 / minVertexMass P T) ∧
    P.combDiam ≤
      1 + Nat.floor ((2 / spectralGapStd P T) * Real.log (1 / minVertexMass P T)) := by
  have hd1_pos : 0 < (d : ℝ) + 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast T.three_le_dim
    linarith
  have hM_pos : 0 < maxConductanceDeg P T := maxConductanceDeg_pos P T
  have hD_pos : 0 < boundaryDiam P := boundaryDiam_pos P T.two_le_dim
  have hgap_pos : 0 < graphSpectralGap P (routedConductance P T) T.baryWeight :=
    lt_of_lt_of_le
      (div_pos (sq_pos_of_pos Real.pi_pos) (mul_pos hd1_pos (sq_pos_of_pos hD_pos)))
      (graphSpectralGap_routed_ge_pi_sq P T)
  obtain ⟨hb_real, hb_nat⟩ := cor_chung_diameter_of P T.one_le_dim
    (routedConductance_symm P T)
    (fun _ _ hadj ↦ routedConductance_pos P T hadj)
    T.baryWeight_pos T.sum_baryWeight_eq_one hgap_pos
  have hcond := (spectralGapStd_ge_conditioning P T).1
  have hlo_pos : 0 < Real.pi ^ 2 / (((d : ℝ) + 1) * maxConductanceDeg P T * (boundaryDiam P) ^ 2) :=
    div_pos (sq_pos_of_pos Real.pi_pos) (mul_pos (mul_pos hd1_pos hM_pos) (sq_pos_of_pos hD_pos))
  have hm_pos : 0 < minVertexMass P T := minVertexMass_pos P T
  have hm_lt1 : minVertexMass P T < 1 := by
    linarith [minVertexMass_le_quarter P T]
  have hlog_pos : 0 < Real.log (1 / minVertexMass P T) :=
    Real.log_pos ((one_lt_div hm_pos).mpr hm_lt1)
  have h2_div_le : 2 / spectralGapStd P T ≤
      (2 * ((d : ℝ) + 1) * maxConductanceDeg P T * (boundaryDiam P) ^ 2) / Real.pi ^ 2 := by
    have h1 := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2) hlo_pos hcond
    calc 2 / spectralGapStd P T
        ≤ 2 / (Real.pi ^ 2 / (((d : ℝ) + 1) * maxConductanceDeg P T * (boundaryDiam P) ^ 2)) := h1
      _ = (2 * ((d : ℝ) + 1) * maxConductanceDeg P T * (boundaryDiam P) ^ 2) / Real.pi ^ 2 := by
          field_simp [Real.pi_ne_zero]
  have hstep2 : (2 / spectralGapStd P T) * Real.log (1 / minVertexMass P T) ≤
      ((2 * ((d : ℝ) + 1) * maxConductanceDeg P T * (boundaryDiam P) ^ 2) / Real.pi ^ 2) *
        Real.log (1 / minVertexMass P T) :=
    mul_le_mul_of_nonneg_right h2_div_le hlog_pos.le
  change (P.combDiam : ℝ) ≤
    1 + (2 / spectralGapStd P T) * Real.log (1 / minVertexMass P T) at hb_real
  change P.combDiam ≤
    1 + Nat.floor ((2 / spectralGapStd P T) * Real.log (1 / minVertexMass P T)) at hb_nat
  exact ⟨hb_real, hstep2, by linarith, hb_nat⟩

/-! ### 4. Simple Random Walk $K_{\mathrm{RW}}$ & Quasi-Uniform Spherical Scaling
(`cor:quasi-uniform-scaling`) -/

/-- Unweighted simple random walk transition matrix $K_{\mathrm{RW}}(u, v) := \mathbf{1}_{u \sim v}
/ \deg_G(u)$ on `P.oneSkeleton` (`AlexandrovSpectralPolytopes-2026.tex` L941). -/
def simpleRandomWalk {d : ℕ} (P : ConvexPolytope d) : Matrix P.Vertex P.Vertex ℝ :=
  fun u v ↦ if P.oneSkeleton.Adj u v then 1 / (P.oneSkeleton.degree u : ℝ) else 0

/-- Stationary distribution $\pi_{\mathrm{RW}}(u) := \deg_G(u) / (2\,|E(P)|)$ of `simpleRandomWalk`
(`AlexandrovSpectralPolytopes-2026.tex` L941). -/
def stationaryRW {d : ℕ} (P : ConvexPolytope d) (u : P.Vertex) : ℝ :=
  (P.oneSkeleton.degree u : ℝ) / (2 * (P.oneSkeleton.edgeFinset.card : ℝ))

/-- Normalized unweighted edge conductance $c_{\mathrm{RW}}(u, v) := \mathbf{1}_{u \sim v} /
(2\,|E(P)|)$ for which $K_{\mathrm{std}}(c_{\mathrm{RW}}, \pi_{\mathrm{RW}}) = K_{\mathrm{RW}}$ and
$M_{\mathrm{deg}} = 1$. -/
def conductanceRW {d : ℕ} (P : ConvexPolytope d) (u v : P.Vertex) : ℝ :=
  if P.oneSkeleton.Adj u v then 1 / (2 * (P.oneSkeleton.edgeFinset.card : ℝ)) else 0

/-- Spectral gap $\gamma(K_{\mathrm{RW}}) := \lambda_1(G(P), c_{\mathrm{RW}}, \pi_{\mathrm{RW}})$
of the unweighted simple random walk on `P.oneSkeleton`
(`AlexandrovSpectralPolytopes-2026.tex` L941–945). -/
def spectralGapRW {d : ℕ} (P : ConvexPolytope d) : ℝ :=
  graphSpectralGap P (conductanceRW P) (stationaryRW P)

theorem oneSkeleton_degree_pos {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d) (u : P.Vertex) :
    0 < P.oneSkeleton.degree u := by
  have hcard : 2 ≤ Fintype.card P.Vertex := P.card_vertex_ge_two hd
  have : Nontrivial P.Vertex := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v, huv⟩ := exists_ne u
  obtain ⟨w⟩ := P.oneSkeleton_connected u v
  cases w with
  | nil => exact absurd rfl huv.symm
  | @cons _ z _ hadj _ =>
    rw [← P.oneSkeleton.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨z, (P.oneSkeleton.mem_neighborFinset u z).mpr hadj⟩

theorem oneSkeleton_edgeFinset_card_pos {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d) :
    0 < P.oneSkeleton.edgeFinset.card := by
  obtain ⟨u₀⟩ := (inferInstance : Nonempty P.Vertex)
  have hdeg := oneSkeleton_degree_pos P hd u₀
  have hsum : P.oneSkeleton.degree u₀ ≤ ∑ v : P.Vertex, P.oneSkeleton.degree v :=
    Finset.single_le_sum (f := fun v : P.Vertex ↦ P.oneSkeleton.degree v)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u₀)
  rw [P.oneSkeleton.sum_degrees_eq_twice_card_edges] at hsum
  omega

theorem simpleRandomWalk_reversible_spec {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d) :
    (∀ u : P.Vertex, 0 < stationaryRW P u) ∧
    ∑ u : P.Vertex, stationaryRW P u = 1 ∧
    (∀ u v : P.Vertex, conductanceRW P u v = conductanceRW P v u) ∧
    (∀ u v : P.Vertex, P.oneSkeleton.Adj u v → 0 < conductanceRW P u v) ∧
    maxConductanceDegOf P (conductanceRW P) (stationaryRW P) = 1 ∧
    uniformizedWalkOf P (conductanceRW P) (stationaryRW P) = simpleRandomWalk P ∧
    spectralGapStdOf P (conductanceRW P) (stationaryRW P) = spectralGapRW P := by
  have hE_pos : (0 : ℝ) < (P.oneSkeleton.edgeFinset.card : ℝ) :=
    Nat.cast_pos.mpr (oneSkeleton_edgeFinset_card_pos P hd)
  have h2E_pos : (0 : ℝ) < 2 * (P.oneSkeleton.edgeFinset.card : ℝ) := by positivity
  have hstat_pos : ∀ u : P.Vertex, 0 < stationaryRW P u := fun u ↦
    div_pos (Nat.cast_pos.mpr (oneSkeleton_degree_pos P hd u)) h2E_pos
  have hstat_sum : ∑ u : P.Vertex, stationaryRW P u = 1 := by
    unfold stationaryRW
    rw [← Finset.sum_div]
    have hdeg_sum : ∑ u : P.Vertex, (P.oneSkeleton.degree u : ℝ) =
        2 * (P.oneSkeleton.edgeFinset.card : ℝ) := by
      exact_mod_cast P.oneSkeleton.sum_degrees_eq_twice_card_edges
    rw [hdeg_sum, div_self h2E_pos.ne']
  have hcond_symm : ∀ u v : P.Vertex, conductanceRW P u v = conductanceRW P v u := fun u v ↦ by
    unfold conductanceRW
    by_cases hadj : P.oneSkeleton.Adj u v
    · simp [hadj, hadj.symm]
    · have hn : ¬ P.oneSkeleton.Adj v u := fun h ↦ hadj h.symm
      simp [hadj, hn]
  have hcond_pos : ∀ u v : P.Vertex, P.oneSkeleton.Adj u v → 0 < conductanceRW P u v :=
    fun u v hadj ↦ by
      simp only [conductanceRW, hadj, ↓reduceIte]
      exact div_pos one_pos h2E_pos
  have hrow_c : ∀ u : P.Vertex,
      (∑ v ∈ P.oneSkeleton.neighborFinset u, conductanceRW P u v) = stationaryRW P u := by
    intro u
    have h1 : ∀ v ∈ P.oneSkeleton.neighborFinset u,
        conductanceRW P u v = 1 / (2 * (P.oneSkeleton.edgeFinset.card : ℝ)) := fun v hv ↦ by
      have hadj := (P.oneSkeleton.mem_neighborFinset u v).mp hv
      simp [conductanceRW, hadj]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, P.oneSkeleton.card_neighborFinset_eq_degree,
      nsmul_eq_mul]
    unfold stationaryRW
    ring
  have hM1 : maxConductanceDegOf P (conductanceRW P) (stationaryRW P) = 1 := by
    unfold maxConductanceDegOf
    have h1 : ∀ u : P.Vertex,
        (∑ v ∈ P.oneSkeleton.neighborFinset u, conductanceRW P u v) / stationaryRW P u = 1 :=
      fun u ↦ by rw [hrow_c u, div_self (hstat_pos u).ne']
    simp_rw [h1]
    exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ : P.Vertex ↦ (1 : ℝ)) (Finset.mem_univ Classical.ofNonempty))
  have hwalk_eq : uniformizedWalkOf P (conductanceRW P) (stationaryRW P) = simpleRandomWalk P := by
    ext u v
    unfold uniformizedWalkOf simpleRandomWalk
    rw [hM1, one_mul]
    have hdeg_pos : (0 : ℝ) < (P.oneSkeleton.degree u : ℝ) :=
      Nat.cast_pos.mpr (oneSkeleton_degree_pos P hd u)
    by_cases huv : u = v
    · subst huv
      have hnadj : ¬ P.oneSkeleton.Adj u u := P.oneSkeleton.loopless.irrefl u
      simp only [↓reduceIte, hnadj, ← Finset.sum_div, hrow_c u, div_self (hstat_pos u).ne',
        sub_self]
    · simp only [huv, ↓reduceIte]
      by_cases hadj : P.oneSkeleton.Adj u v
      · simp only [hadj, ↓reduceIte, conductanceRW, stationaryRW]
        field_simp [h2E_pos.ne', hdeg_pos.ne']
      · simp [hadj]
  have hgap_eq : spectralGapStdOf P (conductanceRW P) (stationaryRW P) = spectralGapRW P := by
    unfold spectralGapStdOf spectralGapRW
    rw [hM1, div_one]
  exact ⟨hstat_pos, hstat_sum, hcond_symm, hcond_pos, hM1, hwalk_eq, hgap_eq⟩

/-- On any simplicial $d$-polytope `P` (`3 ≤ d`) and `T : PullingTriangulation P`, the number of
cells containing a vertex `u : P.Vertex` is between `1` and `(P.oneSkeleton.degree u).choose
(d - 1)`. -/
theorem simplicial_vertex_cell_card_bounds {d : ℕ} (P : ConvexPolytope d)
    (T : PullingTriangulation P) (hS : IsSimplicialPolytope P) (u : P.Vertex) :
    1 ≤ (Finset.univ.filter (fun c : T.Cell ↦ ∃ i : Fin d, T.cellVertex c i = u)).card ∧
    (Finset.univ.filter (fun c : T.Cell ↦ ∃ i : Fin d, T.cellVertex c i = u)).card ≤
      (P.oneSkeleton.degree u).choose (d - 1) := by
  set S_u := Finset.univ.filter (fun c : T.Cell ↦ ∃ i : Fin d, T.cellVertex c i = u)
  set F_u := P.facets.filter (fun F : P.Facet ↦ u ∈ F.vertices)
  constructor
  · obtain ⟨c₀, i₀, hci₀⟩ := T.vertex_surjective u
    exact Finset.card_pos.mpr ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, i₀, hci₀⟩⟩
  · -- Step 1: `T.cellFacet` maps `S_u` injectively into `F_u`:
    have hmap_F : ∀ c ∈ S_u, T.cellFacet c ∈ F_u := by
      intro c hc
      obtain ⟨i, rfl⟩ := (Finset.mem_filter.mp hc).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.cellVertex_mem_facet c i⟩
    have hinj_F : Set.InjOn T.cellFacet (S_u : Set T.Cell) := by
      intro c₁ _ c₂ _ hF_eq
      set F := T.cellFacet c₂
      have hc₁ : c₁ ∈ Finset.univ.filter (fun c : T.Cell ↦ T.cellFacet c = F) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ c₁, hF_eq⟩
      have hc₂ : c₂ ∈ Finset.univ.filter (fun c : T.Cell ↦ T.cellFacet c = F) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ c₂, rfl⟩
      have hcard1 := T.simplicial_card_cell_per_facet hS F
      exact Finset.card_le_one.mp hcard1.le c₁ hc₁ c₂ hc₂
    have hle1 : S_u.card ≤ F_u.card := Finset.card_le_card_of_injOn T.cellFacet hmap_F hinj_F
    -- Step 2: `F ↦ F.vertices.erase u` maps `F_u` injectively into
    -- `(P.oneSkeleton.neighborFinset u).powersetCard (d - 1)`:
    have hmap_nb : ∀ F ∈ F_u,
        F.vertices.erase u ∈ (P.oneSkeleton.neighborFinset u).powersetCard (d - 1) := by
      intro F hF
      have huF : u ∈ F.vertices := (Finset.mem_filter.mp hF).2
      rw [Finset.mem_powersetCard]
      refine ⟨fun v hv ↦ ?_, ?_⟩
      · obtain ⟨hne, hvF⟩ := Finset.mem_erase.mp hv
        exact (P.oneSkeleton.mem_neighborFinset u v).mpr (hS.adj_of_mem_facet huF hvF hne.symm)
      · rw [Finset.card_erase_of_mem huF, hS.facet_card_eq F]
    have hinj_nb : Set.InjOn (fun F : P.Facet ↦ F.vertices.erase u) (F_u : Set P.Facet) := by
      intro F₁ hF₁ F₂ hF₂ heq
      have hu₁ : u ∈ F₁.vertices := (Finset.mem_filter.mp hF₁).2
      have hu₂ : u ∈ F₂.vertices := (Finset.mem_filter.mp hF₂).2
      have hv_eq : F₁.vertices = F₂.vertices := by
        change F₁.vertices.erase u = F₂.vertices.erase u at heq
        rw [← Finset.insert_erase hu₁, ← Finset.insert_erase hu₂, heq]
      apply ConvexPolytope.Facet.ext
      rw [F₁.carrier_eq_convexHull_vertices, F₂.carrier_eq_convexHull_vertices, hv_eq]
    have hle2 : F_u.card ≤ ((P.oneSkeleton.neighborFinset u).powersetCard (d - 1)).card :=
      Finset.card_le_card_of_injOn (fun F : P.Facet ↦ F.vertices.erase u) hmap_nb hinj_nb
    rw [Finset.card_powersetCard, P.oneSkeleton.card_neighborFinset_eq_degree] at hle2
    exact hle1.trans hle2

/-- Uniform geometric bounds on any convex $d$-polytope `P` (`3 ≤ d`) whose vertices form an
$\varepsilon$-net (`0 < ε ≤ 1`) on the unit sphere $S^{d-1}$:
$\overline{B}(0, 1 / 2) \subseteq P \subseteq \overline{B}(0, 1)$,
$\operatorname{diam}(V, d_G^{\mathrm{path}}) \ge 1$, $D_{\partial P} \le 3\pi$, and
$\omega_{d-1}\,(1 / 2)^{d-1} \le \mathcal{H}^{d-1}(\partial P) \le \omega_{d-1}\,(3\pi + 1)^{d-1}$.
-/
theorem sphericalEpsNet_geometric_bounds {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {ε : ℝ} (_hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hSphere : ∀ v : P.Vertex, ‖v.1‖ = 1)
    (hNet : ∀ y : Euc d, ‖y‖ = 1 → ∃ v : P.Vertex, ‖y - v.1‖ ≤ ε) :
    Metric.closedBall (0 : Euc d) (1 / 2) ⊆ P.carrier ∧
    P.carrier ⊆ Metric.closedBall (0 : Euc d) 1 ∧
    1 ≤ Metric.diam (Set.univ : Set (EuclideanSkeletonVertex P)) ∧
    boundaryDiam P ≤ 3 * Real.pi ∧
    unitBallVolume (d - 1) * (1 / 2 : ℝ) ^ (d - 1) ≤ (boundaryArea P).toReal ∧
    (boundaryArea P).toReal ≤ unitBallVolume (d - 1) * (3 * Real.pi + 1) ^ (d - 1) := by
  have hd2 : 2 ≤ d := by omega
  -- 1. `P.carrier ⊆ closedBall 0 1`:
  have hsub_one : P.carrier ⊆ Metric.closedBall (0 : Euc d) 1 := by
    rw [P.carrier_eq_convexHull_range_vertex]
    refine convexHull_min ?_ (convex_closedBall (0 : Euc d) 1)
    rintro _ ⟨v, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, hSphere v]
  -- 2. `closedBall 0 (1 / 2) ⊆ P.carrier` via Weyl–Minkowski half-space representation:
  have hball_half : Metric.closedBall (0 : Euc d) (1 / 2) ⊆ P.carrier := by
    obtain ⟨m_hs, g₀, hg₀⟩ := TauCeti.isConvexPolyhedron_iff.mp P.isConvexPolyhedron
    intro x hx
    have hx_norm : ‖x‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    rw [hg₀]
    intro j
    let ℓ : Euc d →L[ℝ] ℝ := (g₀ j).contLinear
    let w : Euc d := (InnerProductSpace.toDual ℝ (Euc d)).symm ℓ
    have hw_apply : ∀ z : Euc d, g₀ j z = g₀ j 0 + ⟪w, z⟫ := fun z ↦ by
      have hlin : g₀ j z - g₀ j 0 = ℓ z := by
        simpa [ℓ] using (g₀ j).toAffineMap.linear_apply_vsub z 0 |>.symm
      have hinner : ⟪w, z⟫ = ℓ z := InnerProductSpace.toDual_symm_apply
      linarith
    by_cases hw0 : w = 0
    · obtain ⟨v₀⟩ := (inferInstance : Nonempty P.Vertex)
      have hv₀_le : g₀ j v₀.1 ≤ 0 := by
        have hvP := v₀.2.1
        rw [hg₀] at hvP
        exact hvP j
      rw [hw_apply x, hw0, inner_zero_left, add_zero]
      rw [hw_apply v₀.1, hw0, inner_zero_left, add_zero] at hv₀_le
      exact hv₀_le
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let y : Euc d := ‖w‖⁻¹ • w
      have hy_norm : ‖y‖ = 1 := by
        dsimp only [y]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hw_pos.ne']
      obtain ⟨v, hv_dist⟩ := hNet y hy_norm
      have hv_le0 : g₀ j v.1 ≤ 0 := by
        have hvP := v.2.1
        rw [hg₀] at hvP
        exact hvP j
      have hy_v : 1 / 2 ≤ ⟪y, v.1⟫ := by
        have hsq : ‖y - v.1‖ ^ 2 ≤ 1 := by
          calc ‖y - v.1‖ ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv_dist 2
            _ ≤ 1 ^ 2 := pow_le_pow_left₀ (by linarith) hε1 2
            _ = 1 := one_pow 2
        rw [norm_sub_sq_real, hy_norm, hSphere v] at hsq
        linarith
      have hy_x : ⟪y, x⟫ ≤ 1 / 2 := by
        calc ⟪y, x⟫ ≤ ‖y‖ * ‖x‖ := real_inner_le_norm y x
          _ = ‖x‖ := by rw [hy_norm, one_mul]
          _ ≤ 1 / 2 := hx_norm
      have hwx_le_wv : ⟪w, x⟫ ≤ ⟪w, v.1⟫ := by
        have h1 : ‖w‖ * ⟪y, x⟫ ≤ ‖w‖ * ⟪y, v.1⟫ :=
          mul_le_mul_of_nonneg_left (hy_x.trans hy_v) hw_pos.le
        dsimp only [y] at h1
        rwa [real_inner_smul_left, real_inner_smul_left, ← mul_assoc, ← mul_assoc,
          mul_inv_cancel₀ hw_pos.ne', one_mul, one_mul] at h1
      linarith [hw_apply x, hw_apply v.1]
  have h0_int : (0 : Euc d) ∈ interior P.carrier := by
    refine interior_maximal (Metric.ball_subset_closedBall.trans hball_half) isOpen_ball ?_
    simp [Metric.mem_ball]
  -- 3. `1 ≤ Metric.diam (Set.univ : Set (EuclideanSkeletonVertex P))`:
  have hdiam_V_ge1 : 1 ≤ Metric.diam (Set.univ : Set (EuclideanSkeletonVertex P)) := by
    obtain ⟨u⟩ := (inferInstance : Nonempty P.Vertex)
    have hnu : ‖-u.1‖ = 1 := by rw [norm_neg, hSphere u]
    obtain ⟨v, hv_dist⟩ := hNet (-u.1) hnu
    have h2 : (2 : ℝ) = ‖(u.1 - v.1) - (-u.1 - v.1)‖ := by
      have hsub : (u.1 - v.1) - (-u.1 - v.1) = (2 : ℝ) • u.1 := by module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos, hSphere u, mul_one]
    have htri := norm_sub_le (u.1 - v.1) (-u.1 - v.1)
    have huv_ge1 : 1 ≤ ‖u.1 - v.1‖ := by linarith
    have hnorm_le_path : ‖u.1 - v.1‖ ≤ euclideanSkeletonPathDist P u v := by
      have hwalk_norm : ∀ {a c : P.Vertex} (p : P.oneSkeleton.Walk a c),
          ‖a.1 - c.1‖ ≤ euclideanWalkLen P p := by
        intro a c p
        induction p with
        | nil => simp [euclideanWalkLen]
        | @cons a b c _ q ih =>
          simp only [euclideanWalkLen]
          calc ‖a.1 - c.1‖ = ‖(a.1 - b.1) + (b.1 - c.1)‖ := by abel_nf
            _ ≤ ‖a.1 - b.1‖ + ‖b.1 - c.1‖ := norm_add_le _ _
            _ ≤ ‖a.1 - b.1‖ + euclideanWalkLen P q := by linarith
      obtain ⟨w, _, hw⟩ := exists_isPath_euclideanWalkLen_eq P u v
      rw [← hw]
      exact hwalk_norm w
    have hbdd : Bornology.IsBounded (Set.univ : Set (EuclideanSkeletonVertex P)) :=
      (Set.finite_univ : (Set.univ : Set (EuclideanSkeletonVertex P)).Finite).isBounded
    exact huv_ge1.trans (hnorm_le_path.trans
      (Metric.dist_le_diam_of_mem hbdd
        (Set.mem_univ (EuclideanSkeletonVertex.ofVertex u))
        (Set.mem_univ (EuclideanSkeletonVertex.ofVertex v))))
  -- 4. `boundaryDiam P ≤ 3 * Real.pi` via radial inverse from `Metric.sphere 0 1`:
  have hdiam_B_le : boundaryDiam P ≤ 3 * Real.pi := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun x _ y _ ↦ ?_
    -- Gauge bounds on `polytopeGaugeSet P 0 = P.carrier`:
    have hgauge_ge : ∀ z : Euc d, ‖z‖ ≤ gauge (polytopeGaugeSet P 0) z := by
      intro z
      rw [gauge]
      refine le_csInf ?_ ?_
      · refine ⟨2 * (‖z‖ + 1), by positivity, (2 * (‖z‖ + 1))⁻¹ • z, ?_, ?_⟩
        · show (0 : Euc d) + (2 * (‖z‖ + 1))⁻¹ • z ∈ P.carrier
          rw [zero_add]
          apply hball_half
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 * (‖z‖ + 1))]
          have hden : (0 : ℝ) < 2 * (‖z‖ + 1) := by positivity
          rw [inv_mul_le_iff₀ hden]
          linarith
        · dsimp only
          rw [smul_smul, mul_inv_cancel₀ (by positivity : (2 * (‖z‖ + 1)) ≠ 0), one_smul]
      · rintro a ⟨ha, p, hp, rfl⟩
        have hp_norm : ‖p‖ ≤ 1 := by
          have hpP : (0 : Euc d) + p ∈ P.carrier := hp
          rw [zero_add] at hpP
          simpa [Metric.mem_closedBall, dist_zero_right] using hsub_one hpP
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
        exact mul_le_of_le_one_right ha.le hp_norm
    have hgauge_le : ∀ z : Euc d, gauge (polytopeGaugeSet P 0) z ≤ 2 * ‖z‖ := by
      intro z
      rcases eq_or_ne z 0 with rfl | hz
      · simp
      · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
        refine gauge_le_of_mem (by positivity) ⟨(2 * ‖z‖)⁻¹ • z, ?_, ?_⟩
        · show (0 : Euc d) + (2 * ‖z‖)⁻¹ • z ∈ P.carrier
          rw [zero_add]
          apply hball_half
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 * ‖z‖)]
          field_simp [hzn.ne']
          exact le_rfl
        · dsimp only
          rw [smul_smul, mul_inv_cancel₀ (by positivity : (2 * ‖z‖) ≠ 0), one_smul]
    have hconv_g : Convex ℝ (polytopeGaugeSet P 0) := P.convex.translate_preimage_right 0
    have habs_g : Absorbent ℝ (polytopeGaugeSet P 0) :=
      absorbent_nhds_zero ((continuous_const_add (0 : Euc d)).continuousAt.preimage_mem_nhds
        (by simpa using mem_interior_iff_mem_nhds.mp h0_int))
    have hrad_lip : ∀ z₁ z₂ : Metric.sphere (0 : Euc d) 1,
        ‖radialBoundaryInv P 0 z₁.1 - radialBoundaryInv P 0 z₂.1‖ ≤ 3 * ‖z₁.1 - z₂.1‖ := by
      intro z₁ z₂
      have hz₁ : ‖z₁.1‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z₁.2
      have hz₂ : ‖z₂.1‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z₂.2
      set g₁ := gauge (polytopeGaugeSet P 0) z₁.1
      set g₂ := gauge (polytopeGaugeSet P 0) z₂.1
      have hg₁_ge1 : 1 ≤ g₁ := by simpa [g₁, hz₁] using hgauge_ge z₁.1
      have hg₂_ge1 : 1 ≤ g₂ := by simpa [g₂, hz₂] using hgauge_ge z₂.1
      have hg₁_pos : 0 < g₁ := lt_of_lt_of_le one_pos hg₁_ge1
      have hg₂_pos : 0 < g₂ := lt_of_lt_of_le one_pos hg₂_ge1
      have hg_diff : |g₁ - g₂| ≤ 2 * ‖z₁.1 - z₂.1‖ := by
        have h1 : g₁ - g₂ ≤ 2 * ‖z₁.1 - z₂.1‖ := by
          have ha := gauge_add_le hconv_g habs_g z₂.1 (z₁.1 - z₂.1)
          rw [add_sub_cancel] at ha
          linarith [hgauge_le (z₁.1 - z₂.1)]
        have h2 : g₂ - g₁ ≤ 2 * ‖z₁.1 - z₂.1‖ := by
          have ha := gauge_add_le hconv_g habs_g z₁.1 (z₂.1 - z₁.1)
          rw [add_sub_cancel] at ha
          have hrev : ‖z₂.1 - z₁.1‖ = ‖z₁.1 - z₂.1‖ := norm_sub_rev z₂.1 z₁.1
          linarith [hrev ▸ hgauge_le (z₂.1 - z₁.1)]
        exact abs_le.mpr ⟨by linarith, h1⟩
      have hinv_diff : |g₁⁻¹ - g₂⁻¹| ≤ 2 * ‖z₁.1 - z₂.1‖ := by
        have heq : g₁⁻¹ - g₂⁻¹ = (g₂ - g₁) / (g₁ * g₂) := by field_simp [hg₁_pos.ne', hg₂_pos.ne']
        have hprod_ge1 : 1 ≤ g₁ * g₂ := by nlinarith
        rw [heq, abs_div, abs_sub_comm, abs_of_pos (mul_pos hg₁_pos hg₂_pos)]
        exact (div_le_self (abs_nonneg _) hprod_ge1).trans hg_diff
      have hinv2_le1 : g₂⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hg₂_ge1
      have hsplit : radialBoundaryInv P 0 z₁.1 - radialBoundaryInv P 0 z₂.1 =
          (g₁⁻¹ - g₂⁻¹) • z₁.1 + g₂⁻¹ • (z₁.1 - z₂.1) := by
        simp only [radialBoundaryInv, sub_zero, zero_add]
        dsimp only [g₁, g₂]
        module
      calc ‖radialBoundaryInv P 0 z₁.1 - radialBoundaryInv P 0 z₂.1‖
          = ‖(g₁⁻¹ - g₂⁻¹) • z₁.1 + g₂⁻¹ • (z₁.1 - z₂.1)‖ := by rw [hsplit]
        _ ≤ ‖(g₁⁻¹ - g₂⁻¹) • z₁.1‖ + ‖g₂⁻¹ • (z₁.1 - z₂.1)‖ := norm_add_le _ _
        _ = |g₁⁻¹ - g₂⁻¹| + g₂⁻¹ * ‖z₁.1 - z₂.1‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hz₁, mul_one,
              abs_of_pos (inv_pos.mpr hg₂_pos)]
        _ ≤ 2 * ‖z₁.1 - z₂.1‖ + 1 * ‖z₁.1 - z₂.1‖ :=
            add_le_add hinv_diff (mul_le_mul_of_nonneg_right hinv2_le1 (norm_nonneg _))
        _ = 3 * ‖z₁.1 - z₂.1‖ := by ring
    -- Push a unit-sphere great-circle arc from `radialProj 0 1 x.val` to `radialProj 0 1 y.val`:
    have hx_ne : x.val ≠ 0 := frontier_ne_center h0_int x.mem_frontier
    have hy_ne : y.val ≠ 0 := frontier_ne_center h0_int y.mem_frontier
    set z₁ : Metric.sphere (0 : Euc d) 1 :=
      ⟨radialProj 0 1 x.val, radialProj_mem_sphere hx_ne one_pos⟩
    set z₂ : Metric.sphere (0 : Euc d) 1 :=
      ⟨radialProj 0 1 y.val, radialProj_mem_sphere hy_ne one_pos⟩
    have hu : ‖z₁.1‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z₁.2
    have hv : ‖z₂.1‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using z₂.2
    set θ := InnerProductGeometry.angle z₁.1 z₂.1
    have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg _ _
    have hθpi : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
    -- Orthonormal 2-plane decomposition `z₂.1 = cos θ • z₁.1 + sin θ • w`:
    have hex_w : ∃ w : Euc d, ‖w‖ = 1 ∧ ⟪z₁.1, w⟫ = 0 ∧
        z₂.1 = Real.cos θ • z₁.1 + Real.sin θ • w := by
      have hinner : ⟪z₁.1, z₂.1⟫ = Real.cos θ :=
        InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hu hv
      have hsin_nn : 0 ≤ Real.sin θ := InnerProductGeometry.sin_angle_nonneg z₁.1 z₂.1
      by_cases hsin0 : Real.sin θ = 0
      · have hlt : Module.finrank ℝ (ℝ ∙ z₁.1) < Module.finrank ℝ (Euc d) := by
          have h1 : Module.finrank ℝ (ℝ ∙ z₁.1) ≤ 1 :=
            (finrank_span_le_card ({z₁.1} : Set (Euc d))).trans (by simp)
          rw [finrank_euclideanSpace_fin]; omega
        have hne_top : (ℝ ∙ z₁.1) ≠ ⊤ := fun htop ↦ by
          rw [htop, finrank_top] at hlt; exact lt_irrefl _ hlt
        have horth_ne : (ℝ ∙ z₁.1)ᗮ ≠ ⊥ := fun hbot ↦ hne_top (by
          have := Submodule.orthogonal_orthogonal (ℝ ∙ z₁.1)
          rw [hbot, Submodule.bot_orthogonal_eq_top] at this
          exact this.symm)
        obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
        have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
        refine ⟨‖w₀‖⁻¹ • w₀, ?_, ?_, ?_⟩
        · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hw₀_pos.ne']
        · rw [inner_smul_right, real_inner_comm,
            Submodule.mem_orthogonal_singleton_iff_inner_left.mp hw₀_mem, mul_zero]
        · rw [hsin0, zero_smul, add_zero]
          have hsq : ‖z₂.1 - Real.cos θ • z₁.1‖ ^ 2 = 0 := by
            rw [norm_sub_sq_real, hv, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs,
              inner_smul_right, real_inner_comm, hinner]
            have hsc := Real.sin_sq_add_cos_sq θ
            rw [hsin0, zero_pow two_ne_zero, zero_add] at hsc
            linarith
          exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      · have hsin_pos : 0 < Real.sin θ := lt_of_le_of_ne hsin_nn (Ne.symm hsin0)
        let w : Euc d := (Real.sin θ)⁻¹ • (z₂.1 - Real.cos θ • z₁.1)
        have hsq : ‖z₂.1 - Real.cos θ • z₁.1‖ ^ 2 = Real.sin θ ^ 2 := by
          rw [norm_sub_sq_real, hv, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs,
            inner_smul_right, real_inner_comm, hinner]
          linarith [Real.sin_sq_add_cos_sq θ]
        have hnd : ‖z₂.1 - Real.cos θ • z₁.1‖ = Real.sin θ :=
          (sq_eq_sq₀ (norm_nonneg _) hsin_pos.le).mp hsq
        refine ⟨w, ?_, ?_, ?_⟩
        · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsin_pos, hnd,
            inv_mul_cancel₀ hsin_pos.ne']
        · simp only [w, inner_smul_right, inner_sub_right, hinner, real_inner_self_eq_norm_sq,
            hu, one_pow, mul_one, sub_self, mul_zero]
        · simp only [w, smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul]; abel
    obtain ⟨w, hw, huw, hv_eq⟩ := hex_w
    let σ_euc : ℝ → Euc d := fun t ↦ Real.cos (t * θ) • z₁.1 + Real.sin (t * θ) • w
    have hσ_mem : ∀ t : ℝ, σ_euc t ∈ Metric.sphere (0 : Euc d) 1 := fun t ↦ by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖σ_euc t‖ ^ 2 = 1 ^ 2 := by
        dsimp only [σ_euc]
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu, hw,
          mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, inner_smul_right, huw]
        linarith [Real.sin_sq_add_cos_sq (t * θ)]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    let σ : ℝ → Metric.sphere (0 : Euc d) 1 := fun t ↦ ⟨σ_euc t, hσ_mem t⟩
    let φ := radialBoundaryHomeomorph P h0_int one_pos
    let γ : ℝ → ↥(frontier P.carrier) := fun t ↦ φ.symm (σ t)
    have hγ_lip : LipschitzWith (3 * θ).toNNReal γ := by
      refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
      rw [Real.coe_toNNReal _ (by positivity), Subtype.dist_eq, dist_eq_norm]
      have h1 : ‖(γ s : Euc d) - (γ t : Euc d)‖ ≤ 3 * ‖σ_euc s - σ_euc t‖ :=
        hrad_lip (σ s) (σ t)
      have hsq : ‖σ_euc s - σ_euc t‖ ^ 2 = (2 * |Real.sin ((s - t) * θ / 2)|) ^ 2 := by
        have hdiff : σ_euc s - σ_euc t =
            (Real.cos (s * θ) - Real.cos (t * θ)) • z₁.1 +
              (Real.sin (s * θ) - Real.sin (t * θ)) • w := by dsimp [σ_euc]; module
        rw [hdiff, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          hu, hw, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, inner_smul_right, huw,
          mul_pow, sq_abs]
        have hsc_s := Real.sin_sq_add_cos_sq (s * θ)
        have hsc_t := Real.sin_sq_add_cos_sq (t * θ)
        have hcos_sub := Real.cos_sub (s * θ) (t * θ)
        have hcos_half := Real.cos_two_mul ((s - t) * θ / 2)
        have htwo : 2 * ((s - t) * θ / 2) = s * θ - t * θ := by ring
        rw [htwo] at hcos_half
        have hsc_h := Real.sin_sq_add_cos_sq ((s - t) * θ / 2)
        linarith
      have hnorm_eq : ‖σ_euc s - σ_euc t‖ = 2 * |Real.sin ((s - t) * θ / 2)| :=
        (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      have h2 : ‖σ_euc s - σ_euc t‖ ≤ |s - t| * θ := by
        rw [hnorm_eq]
        calc 2 * |Real.sin ((s - t) * θ / 2)|
            ≤ 2 * |(s - t) * θ / 2| :=
              mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two
          _ = |s - t| * θ := by rw [abs_div, abs_mul, abs_two, abs_of_nonneg hθ0]; ring
      calc ‖(γ s : Euc d) - (γ t : Euc d)‖
          ≤ 3 * (|s - t| * θ) := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = 3 * θ * dist s t := by rw [Real.dist_eq]; ring
    have hγ0 : γ 0 = x.toFrontier := by
      have hσ0 : σ 0 = φ x.toFrontier :=
        Subtype.ext (by simp [σ, σ_euc, φ, z₁, BoundaryPoint.toFrontier])
      simp [γ, hσ0]
    have hγ1 : γ 1 = y.toFrontier := by
      have hσ1 : σ 1 = φ y.toFrontier :=
        Subtype.ext (by simp [σ, σ_euc, ← hv_eq, φ, z₂, BoundaryPoint.toFrontier])
      simp [γ, hσ1]
    have hed : TauCeti.intrinsicEDist x.toFrontier y.toFrontier ≤ ENNReal.ofReal (3 * θ) := by
      calc TauCeti.intrinsicEDist x.toFrontier y.toFrontier
          = TauCeti.intrinsicEDist (γ 0) (γ 1) := by rw [hγ0, hγ1]
        _ ≤ eVariationOn γ (Icc 0 1) :=
            TauCeti.intrinsicEDist_le_eVariationOn_Icc zero_le_one hγ_lip.continuous.continuousOn
        _ ≤ ((3 * θ).toNNReal : ℝ≥0∞) * eVariationOn id (Icc (0 : ℝ) 1) :=
            hγ_lip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_id _)
        _ = ENNReal.ofReal (3 * θ) := by
            rw [eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one]; rfl
    rw [BoundaryPoint.boundaryDist_eq_intrinsicEDist_toReal hd2]
    exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq
      (ENNReal.toReal_ofReal (by positivity))).trans (by linarith)
  -- 5. Upper area bound via `thm_boundary_bishopGromov_absolute`:
  have hArea_hi : (boundaryArea P).toReal ≤
      unitBallVolume (d - 1) * (3 * Real.pi + 1) ^ (d - 1) := by
    obtain ⟨x₀⟩ := BoundaryPoint.nonempty P (by omega)
    have huniv : (Set.univ : Set (BoundaryPoint P)) =
        Metric.closedBall x₀ (3 * Real.pi + 1) := by
      ext x
      simp only [Set.mem_univ, Metric.mem_closedBall, true_iff]
      have hle : dist x x₀ ≤ boundaryDiam P :=
        Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ (Set.mem_univ x) (Set.mem_univ x₀)
      linarith
    unfold boundaryArea
    rw [huniv]
    exact thm_boundary_bishopGromov_absolute P hd x₀ (by positivity)
  -- 6. Lower area bound via 1-Lipschitz orthogonal projection onto `Euc (d - 1)`:
  have hArea_lo : unitBallVolume (d - 1) * (1 / 2 : ℝ) ^ (d - 1) ≤ (boundaryArea P).toReal := by
    let idxIn : Fin (d - 1) → Fin d := fun i ↦ ⟨i.val, by omega⟩
    have hidx_inj : Function.Injective idxIn :=
      fun _ _ h ↦ Fin.ext (congrArg (Fin.val (n := d)) h)
    let projEuc : Euc d → Euc (d - 1) :=
      fun z ↦ WithLp.toLp 2 (fun i : Fin (d - 1) ↦ z (idxIn i))
    let proj : BoundaryPoint P → Euc (d - 1) := fun p ↦ projEuc p.val
    have hprojEuc_lip : LipschitzWith 1 projEuc := by
      refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
      have hsq : ‖projEuc z₁ - projEuc z₂‖ ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        have hlhs : (∑ i : Fin (d - 1), ‖(projEuc z₁ - projEuc z₂) i‖ ^ 2) =
            ∑ i : Fin (d - 1), ‖(z₁ - z₂) (idxIn i)‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by simp [projEuc]
        rw [hlhs, ← Finset.sum_image (f := fun j : Fin d ↦ ‖(z₁ - z₂) j‖ ^ 2)
          (fun _ _ _ _ h ↦ hidx_inj h)]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    -- Every `y ∈ closedBall (0 : Euc (d - 1)) (1 / 2)` is hit by `proj` on `BoundaryPoint P`:
    have hsurj_ball : Metric.closedBall (0 : Euc (d - 1)) (1 / 2) ⊆ proj '' Set.univ := by
      intro y hy
      have hy_norm : ‖y‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      let lift : ℝ → Euc d := fun t ↦
        WithLp.toLp 2 (fun j : Fin d ↦ if hj : j.val < d - 1 then y ⟨j.val, hj⟩ else t)
      have hcont_lift : Continuous lift := by
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
        by_cases hj : j.val < d - 1
        · simp only [hj, ↓reduceDIte]
          exact continuous_const
        · simp only [hj, ↓reduceDIte]
          exact continuous_id
      have hlift_norm_sq : ∀ t : ℝ, ‖lift t‖ ^ 2 = ‖y‖ ^ 2 + t ^ 2 := by
        intro t
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        let j_last : Fin d := ⟨d - 1, by omega⟩
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j_last), add_comm]
        have hlast_term : ‖(lift t) j_last‖ ^ 2 = t ^ 2 := by
          have hj_not : ¬ j_last.val < d - 1 := by simp [j_last]
          simp [lift, hj_not, Real.norm_eq_abs, sq_abs]
        have himg_eq : Finset.univ.image idxIn = (Finset.univ : Finset (Fin d)).erase j_last := by
          ext j
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
          constructor
          · rintro ⟨i, rfl⟩
            refine ⟨fun h ↦ ?_, trivial⟩
            have hv := congrArg (Fin.val (n := d)) h
            dsimp only [idxIn, j_last] at hv
            omega
          · rintro ⟨hne, _⟩
            have hj_lt : j.val < d - 1 := by
              have hne_val : j.val ≠ d - 1 := fun hv ↦ hne (Fin.ext hv)
              omega
            exact ⟨⟨j.val, hj_lt⟩, Fin.ext rfl⟩
        have herase_sum : (∑ j ∈ (Finset.univ : Finset (Fin d)).erase j_last, ‖(lift t) j‖ ^ 2) =
            ∑ i : Fin (d - 1), ‖y i‖ ^ 2 := by
          rw [← himg_eq, Finset.sum_image (fun _ _ _ _ h ↦ hidx_inj h)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hi_lt : (idxIn i).val < d - 1 := i.isLt
          simp [lift, idxIn, hi_lt]
        rw [hlast_term, herase_sum]
      have hlift0 : lift 0 ∈ P.carrier := by
        apply hball_half
        rw [Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖lift 0‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
          rw [hlift_norm_sq 0, zero_pow two_ne_zero, add_zero]
          exact pow_le_pow_left₀ (norm_nonneg y) hy_norm 2
        exact le_of_sq_le_sq hsq (by positivity)
      have hlift2_not : lift 2 ∉ P.carrier := by
        intro hmem
        have hle1 : ‖lift 2‖ ≤ 1 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hsub_one hmem
        have hsq1 : ‖lift 2‖ ^ 2 ≤ 1 := by
          simpa using pow_le_pow_left₀ (norm_nonneg _) hle1 2
        have hge4 : 4 ≤ ‖lift 2‖ ^ 2 := by
          rw [hlift_norm_sq 2]
          nlinarith [sq_nonneg ‖y‖]
        linarith
      let S_t : Set ℝ := {t : ℝ | t ∈ Set.Icc 0 2 ∧ lift t ∈ P.carrier}
      have hS_closed : IsClosed S_t :=
        isClosed_Icc.inter (P.isClosed.preimage hcont_lift)
      have hS_ne : S_t.Nonempty := ⟨0, ⟨by norm_num, by norm_num⟩, hlift0⟩
      have hS_bdd : BddAbove S_t := ⟨2, fun _ ht ↦ ht.1.2⟩
      set t_star := sSup S_t
      have ht_mem : t_star ∈ S_t := hS_closed.csSup_mem hS_ne hS_bdd
      have ht_lt2 : t_star < 2 := lt_of_le_of_ne ht_mem.1.2 fun h2 ↦ hlift2_not (h2 ▸ ht_mem.2)
      have hnot_int : lift t_star ∉ interior P.carrier := by
        intro hint
        obtain ⟨δ, hδ, hball_δ⟩ :=
          Metric.mem_nhds_iff.mp ((hcont_lift.continuousAt).preimage_mem_nhds
            (mem_interior_iff_mem_nhds.mp hint))
        set t_next := min 2 (t_star + δ / 2)
        have htn_gt : t_star < t_next := lt_min ht_lt2 (by linarith)
        have htn_dist : dist t_next t_star < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr htn_gt)]
          have hle : t_next ≤ t_star + δ / 2 := min_le_right _ _
          linarith
        have htn_P : lift t_next ∈ P.carrier := hball_δ htn_dist
        have htn_S : t_next ∈ S_t :=
          ⟨⟨ht_mem.1.1.trans htn_gt.le, min_le_left _ _⟩, htn_P⟩
        exact not_le_of_gt htn_gt (le_csSup hS_bdd htn_S)
      have hfr : lift t_star ∈ frontier P.carrier := by
        rw [frontier, P.isClosed.closure_eq]
        exact ⟨ht_mem.2, hnot_int⟩
      refine ⟨⟨lift t_star, hfr⟩, Set.mem_univ _, ?_⟩
      ext i
      have hi_lt : (idxIn i).val < d - 1 := i.isLt
      simp [proj, projEuc, lift, idxIn, hi_lt]
    -- Compare Hausdorff measures via `euclideanHausdorffMeasure_image_le`:
    have hvol_euc : (μHE[d - 1] : Measure (Euc (d - 1))) = volume := by
      have h := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := Euc (d - 1))
      rwa [finrank_euclideanSpace_fin] at h
    have himg_eq : proj '' (Set.univ : Set (BoundaryPoint P)) =
        projEuc '' (BoundaryPoint.val '' (Set.univ : Set (BoundaryPoint P))) := by
      ext y; simp [proj]
    have hmeas_le :
        (volume : Measure (Euc (d - 1))) (Metric.closedBall (0 : Euc (d - 1)) (1 / 2)) ≤
          boundaryArea P := by
      calc (volume : Measure (Euc (d - 1))) (Metric.closedBall (0 : Euc (d - 1)) (1 / 2))
          ≤ (volume : Measure (Euc (d - 1))) (proj '' Set.univ) := measure_mono hsurj_ball
        _ = (μHE[d - 1] : Measure (Euc (d - 1)))
              (projEuc '' (BoundaryPoint.val '' Set.univ)) := by rw [← hvol_euc, himg_eq]
        _ ≤ (μHE[d - 1] : Measure (Euc d)) (BoundaryPoint.val '' Set.univ) := by
            have h := (hprojEuc_lip.lipschitzOnWith
              (s := BoundaryPoint.val '' (Set.univ : Set (BoundaryPoint P))))
              |>.euclideanHausdorffMeasure_image_le (d - 1)
            simpa using h
        _ = boundaryArea P := by
            rw [boundaryArea, boundaryHausdorffMeasure_apply_eq_euc P hd2 Set.univ]
    have hcb_vol : (volume : Measure (Euc (d - 1)))
        (Metric.closedBall (0 : Euc (d - 1)) (1 / 2)) =
        ENNReal.ofReal (unitBallVolume (d - 1) * (1 / 2 : ℝ) ^ (d - 1)) := by
      rw [Measure.addHaar_closedBall volume (0 : Euc (d - 1)) (by norm_num : (0 : ℝ) ≤ 1 / 2),
        finrank_euclideanSpace_fin, ← ennreal_ofReal_unitBallVolume (d - 1),
        ← ENNReal.ofReal_mul (by positivity), mul_comm]
    rw [hcb_vol] at hmeas_le
    have hreal := ENNReal.toReal_mono (boundaryArea_lt_top P hd2).ne hmeas_le
    rwa [ENNReal.toReal_ofReal (mul_nonneg (unitBallVolume_pos (d - 1)).le (by positivity))]
      at hreal
  exact ⟨hball_half, hsub_one, hdiam_V_ge1, hdiam_B_le, hArea_lo, hArea_hi⟩

/-- On `canonicalPullingTriangulation P hd`, the piecewise-affine $P_1$ extension of any ambient
coordinate function `v ↦ v.1 i₀` equals `x ↦ x.val i₀` everywhere on `BoundaryPoint P`. -/
theorem canonicalPulling_deltaComplexExt_coord {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (i₀ : Fin d) (x : BoundaryPoint P) :
    (canonicalPullingTriangulation P hd).deltaComplexExt (fun v : P.Vertex ↦ v.1 i₀) x =
      x.val i₀ := by
  have hd1 : 1 ≤ d := by omega
  have hx_cov : x ∈ ⋃ c : PullingCellType P,
      pullingCellChart P hd c '' (pullingCellSimplex P hd c).carrier := by
    rw [pullingClosedCell_cover P hd]
    exact Set.mem_univ x
  obtain ⟨c, y, hy_car, rfl⟩ := Set.mem_iUnion.mp hx_cov
  have hext_c := (canonicalPullingIntrinsicDeltaComplex P hd).deltaComplexExt_chart (c := c)
    hy_car (fun v : P.Vertex ↦ v.1 i₀)
  obtain ⟨hval_y, _⟩ := pullingCellChart_val_of_model_mem_facet P hd c
    (modelToFacet_mem_facet_of_mem_carrier P hd c hy_car)
  rw [modelToFacet_eq_baryComb P hd c y] at hval_y
  have hsum_apply : ∀ (s : Finset (Fin d)) (g : Fin d → Euc d),
      (∑ k ∈ s, g k) i₀ = ∑ k ∈ s, (g k) i₀ := by
    intro s g
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]
  have hcoord_y : (pullingCellChart P hd c y).val i₀ =
      ∑ k : Fin d, baryCoord (pullingCellSimplex P hd c) k y *
        (pullingCellVertex P hd1 c k).1 i₀ := by
    rw [hval_y, hsum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [PiLp.smul_apply, smul_eq_mul]
  refine hext_c.trans ?_
  rw [hcoord_y]
  unfold affineExt
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem quasiUniform_mass_and_cond_cmp {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (T : PullingTriangulation P)
    {c₁ c₂ c₂' ε A_lo A_hi : ℝ}
    (hc₁ : 0 < c₁) (hc₂_pos : 0 < c₂) (hc₂' : (d : ℝ) ≤ c₂')
    (hε0 : 0 < ε) (hA_lo_pos : 0 < A_lo) (hA_hi_pos : 0 < A_hi)
    (hArea_lo : A_lo ≤ (boundaryArea P).toReal)
    (hArea_hi : (boundaryArea P).toReal ≤ A_hi)
    (hSimp : IsSimplicialPolytope P)
    (halt : ∀ (c : T.Cell) (i : Fin d), c₁ * ε ≤ simplexAltitude (T.simplex c) i)
    (hvol : ∀ c : T.Cell,
      c₁ * ε ^ (d - 1) ≤ simplexVolume (T.simplex c) ∧
      simplexVolume (T.simplex c) ≤ c₂ * ε ^ (d - 1))
    (hdeg : ∀ v : P.Vertex, d ≤ P.oneSkeleton.degree v ∧ (P.oneSkeleton.degree v : ℝ) ≤ c₂') :
    let N_inc : ℕ := (Nat.floor c₂').choose (d - 1)
    let M_var : ℝ :=
      (c₂' * (N_inc : ℝ) * c₂ / ((d : ℝ) ^ 2 * A_lo)) / (c₁ / ((d : ℝ) * A_hi))
    let M_mass : ℝ :=
      ((N_inc : ℝ) * c₂ / ((d : ℝ) * A_lo)) / (c₁ / (c₂' * A_hi))
    let C_cond : ℝ := (N_inc : ℝ) * c₂ * (d : ℝ) ^ 2 / (A_lo * c₁ ^ 2)
    let M_cond : ℝ := C_cond / (c₁ / (c₂' * (d : ℝ) * A_hi))
    (∀ v : P.Vertex,
      stationaryRW P v ≤ M_var * T.baryWeight v ∧
      T.baryWeight v ≤ M_mass * stationaryRW P v) ∧
    (∀ a b : P.Vertex, P.oneSkeleton.Adj a b →
      ε ^ 2 * routedConductance P T a b ≤ M_cond * conductanceRW P a b) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hc₂'_pos : 0 < c₂' := lt_of_lt_of_le hd_pos hc₂'
  let N_inc : ℕ := (Nat.floor c₂').choose (d - 1)
  have hd_le_fl : d ≤ Nat.floor c₂' := Nat.le_floor hc₂'
  have hN_inc_pos : 0 < (N_inc : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega : d - 1 ≤ Nat.floor c₂'))
  let M_var : ℝ :=
    (c₂' * (N_inc : ℝ) * c₂ / ((d : ℝ) ^ 2 * A_lo)) / (c₁ / ((d : ℝ) * A_hi))
  let M_mass : ℝ :=
    ((N_inc : ℝ) * c₂ / ((d : ℝ) * A_lo)) / (c₁ / (c₂' * A_hi))
  let C_cond : ℝ := (N_inc : ℝ) * c₂ * (d : ℝ) ^ 2 / (A_lo * c₁ ^ 2)
  let M_cond : ℝ := C_cond / (c₁ / (c₂' * (d : ℝ) * A_hi))
  have hM_var_pos : 0 < M_var := by positivity
  have hM_mass_pos : 0 < M_mass := by positivity
  have hC_cond_pos : 0 < C_cond := by positivity
  have hM_cond_pos : 0 < M_cond := by positivity
  have hArea_pos : 0 < (boundaryArea P).toReal := T.boundaryArea_toReal_pos
  have hinc_bounds : ∀ v : P.Vertex,
      1 ≤ (Finset.univ.filter (fun c : T.Cell ↦ ∃ i : Fin d, T.cellVertex c i = v)).card ∧
      (Finset.univ.filter (fun c : T.Cell ↦ ∃ i : Fin d, T.cellVertex c i = v)).card ≤ N_inc := by
    intro v
    obtain ⟨h1, h2⟩ := simplicial_vertex_cell_card_bounds P T hSimp v
    have hdeg_fl : P.oneSkeleton.degree v ≤ Nat.floor c₂' := Nat.le_floor (hdeg v).2
    exact ⟨h1, h2.trans (Nat.choose_le_choose (d - 1) hdeg_fl)⟩
  have hbary_bounds : ∀ v : P.Vertex,
      (c₁ / ((d : ℝ) * A_hi)) * ε ^ (d - 1) ≤ T.baryWeight v ∧
      T.baryWeight v ≤ ((N_inc : ℝ) * c₂ / ((d : ℝ) * A_lo)) * ε ^ (d - 1) := by
    intro v
    have hrew := routingLoadDen_eq_baryWeight P T v
    unfold routingLoadDen at hrew
    have hd_sub_pos : 0 < (d : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    set S_v := Finset.univ.filter (fun c : T.Cell ↦ ∃ i : Fin d, T.cellVertex c i = v)
    have hb_eq : T.baryWeight v =
        (∑ c ∈ S_v, simplexVolume (T.simplex c)) / ((d : ℝ) * (boundaryArea P).toReal) := by
      have h1 : (∑ c ∈ S_v, simplexVolume (T.simplex c)) =
          (d : ℝ) * (boundaryArea P).toReal * T.baryWeight v := by
        apply mul_left_cancel₀ hd_sub_pos.ne'
        linarith
      rw [h1, mul_div_cancel_left₀ _ (mul_pos hd_pos hArea_pos).ne']
    rw [hb_eq]
    obtain ⟨hc_ge1, hc_leN⟩ := hinc_bounds v
    have hsum_lo : c₁ * ε ^ (d - 1) ≤ ∑ c ∈ S_v, simplexVolume (T.simplex c) := by
      obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp hc_ge1
      exact (hvol c₀).1.trans
        (Finset.single_le_sum (fun c _ ↦ (simplexVolume_pos (T.simplex c)).le) hc₀)
    have hsum_hi : ∑ c ∈ S_v, simplexVolume (T.simplex c) ≤
        (N_inc : ℝ) * (c₂ * ε ^ (d - 1)) := by
      calc ∑ c ∈ S_v, simplexVolume (T.simplex c)
          ≤ ∑ _c ∈ S_v, c₂ * ε ^ (d - 1) := Finset.sum_le_sum fun c _ ↦ (hvol c).2
        _ = (S_v.card : ℝ) * (c₂ * ε ^ (d - 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N_inc : ℝ) * (c₂ * ε ^ (d - 1)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc_leN) (by positivity)
    constructor
    · calc (c₁ / ((d : ℝ) * A_hi)) * ε ^ (d - 1)
          = (c₁ * ε ^ (d - 1)) / ((d : ℝ) * A_hi) := by ring
        _ ≤ (∑ c ∈ S_v, simplexVolume (T.simplex c)) / ((d : ℝ) * A_hi) :=
            div_le_div_of_nonneg_right hsum_lo (by positivity)
        _ ≤ (∑ c ∈ S_v, simplexVolume (T.simplex c)) / ((d : ℝ) * (boundaryArea P).toReal) :=
            div_le_div_of_nonneg_left
              (Finset.sum_nonneg fun c _ ↦ (simplexVolume_pos (T.simplex c)).le)
              (mul_pos hd_pos hArea_pos)
              (mul_le_mul_of_nonneg_left hArea_hi hd_pos.le)
    · calc (∑ c ∈ S_v, simplexVolume (T.simplex c)) / ((d : ℝ) * (boundaryArea P).toReal)
          ≤ ((N_inc : ℝ) * (c₂ * ε ^ (d - 1))) / ((d : ℝ) * (boundaryArea P).toReal) :=
            div_le_div_of_nonneg_right hsum_hi (by positivity)
        _ ≤ ((N_inc : ℝ) * (c₂ * ε ^ (d - 1))) / ((d : ℝ) * A_lo) :=
            div_le_div_of_nonneg_left (by positivity) (mul_pos hd_pos hA_lo_pos)
              (mul_le_mul_of_nonneg_left hArea_lo hd_pos.le)
        _ = ((N_inc : ℝ) * c₂ / ((d : ℝ) * A_lo)) * ε ^ (d - 1) := by ring
  have h2E_bounds :
      ((d : ℝ) ^ 2 * A_lo / ((N_inc : ℝ) * c₂)) / ε ^ (d - 1) ≤
        2 * (P.oneSkeleton.edgeFinset.card : ℝ) ∧
      2 * (P.oneSkeleton.edgeFinset.card : ℝ) ≤
        (c₂' * (d : ℝ) * A_hi / c₁) / ε ^ (d - 1) := by
    have hV_lo : (((d : ℝ) * A_lo) / ((N_inc : ℝ) * c₂)) / ε ^ (d - 1) ≤
        (Fintype.card P.Vertex : ℝ) := by
      have h1 : 1 ≤ (Fintype.card P.Vertex : ℝ) *
          (((N_inc : ℝ) * c₂ / ((d : ℝ) * A_lo)) * ε ^ (d - 1)) := by
        calc (1 : ℝ) = ∑ v : P.Vertex, T.baryWeight v := T.sum_baryWeight_eq_one.symm
          _ ≤ ∑ _v : P.Vertex, ((N_inc : ℝ) * c₂ / ((d : ℝ) * A_lo)) * ε ^ (d - 1) :=
              Finset.sum_le_sum fun v _ ↦ (hbary_bounds v).2
          _ = (Fintype.card P.Vertex : ℝ) *
                (((N_inc : ℝ) * c₂ / ((d : ℝ) * A_lo)) * ε ^ (d - 1)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hden_pos : 0 < ((N_inc : ℝ) * c₂ / ((d : ℝ) * A_lo)) * ε ^ (d - 1) := by positivity
      have h2 : 1 / (((N_inc : ℝ) * c₂ / ((d : ℝ) * A_lo)) * ε ^ (d - 1)) ≤
          (Fintype.card P.Vertex : ℝ) := (div_le_iff₀ hden_pos).mpr h1
      calc (((d : ℝ) * A_lo) / ((N_inc : ℝ) * c₂)) / ε ^ (d - 1)
          = 1 / (((N_inc : ℝ) * c₂ / ((d : ℝ) * A_lo)) * ε ^ (d - 1)) := by
              field_simp [hN_inc_pos.ne', hc₂_pos.ne', hd_pos.ne', hA_lo_pos.ne', hε0.ne']
        _ ≤ (Fintype.card P.Vertex : ℝ) := h2
    have hV_hi : (Fintype.card P.Vertex : ℝ) ≤ (((d : ℝ) * A_hi) / c₁) / ε ^ (d - 1) := by
      have h1 : (Fintype.card P.Vertex : ℝ) * ((c₁ / ((d : ℝ) * A_hi)) * ε ^ (d - 1)) ≤ 1 := by
        calc (Fintype.card P.Vertex : ℝ) * ((c₁ / ((d : ℝ) * A_hi)) * ε ^ (d - 1))
            = ∑ _v : P.Vertex, (c₁ / ((d : ℝ) * A_hi)) * ε ^ (d - 1) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ ∑ v : P.Vertex, T.baryWeight v := Finset.sum_le_sum fun v _ ↦ (hbary_bounds v).1
          _ = 1 := T.sum_baryWeight_eq_one
      have hden_pos : 0 < (c₁ / ((d : ℝ) * A_hi)) * ε ^ (d - 1) := by positivity
      have h2 := (le_div_iff₀ hden_pos).mpr h1
      refine h2.trans_eq ?_
      field_simp [hc₁.ne', hd_pos.ne', hA_hi_pos.ne', hε0.ne']
    have hhs : 2 * (P.oneSkeleton.edgeFinset.card : ℝ) =
        ∑ v : P.Vertex, (P.oneSkeleton.degree v : ℝ) := by
      exact_mod_cast P.oneSkeleton.sum_degrees_eq_twice_card_edges.symm
    rw [hhs]
    constructor
    · calc ((d : ℝ) ^ 2 * A_lo / ((N_inc : ℝ) * c₂)) / ε ^ (d - 1)
          = (d : ℝ) * ((((d : ℝ) * A_lo) / ((N_inc : ℝ) * c₂)) / ε ^ (d - 1)) := by
              field_simp [hN_inc_pos.ne', hc₂_pos.ne', hε0.ne']
        _ ≤ (d : ℝ) * (Fintype.card P.Vertex : ℝ) :=
            mul_le_mul_of_nonneg_left hV_lo hd_pos.le
        _ = ∑ _v : P.Vertex, (d : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ v : P.Vertex, (P.oneSkeleton.degree v : ℝ) :=
            Finset.sum_le_sum fun v _ ↦ by exact_mod_cast (hdeg v).1
    · calc ∑ v : P.Vertex, (P.oneSkeleton.degree v : ℝ)
          ≤ ∑ _v : P.Vertex, c₂' := Finset.sum_le_sum fun v _ ↦ (hdeg v).2
        _ = c₂' * (Fintype.card P.Vertex : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        _ ≤ c₂' * ((((d : ℝ) * A_hi) / c₁) / ε ^ (d - 1)) :=
            mul_le_mul_of_nonneg_left hV_hi hc₂'_pos.le
        _ = (c₂' * (d : ℝ) * A_hi / c₁) / ε ^ (d - 1) := by
            field_simp [hc₁.ne', hε0.ne']
  have hmass_cmp : ∀ v : P.Vertex,
      stationaryRW P v ≤ M_var * T.baryWeight v ∧
      T.baryWeight v ≤ M_mass * stationaryRW P v := by
    intro v
    unfold stationaryRW
    constructor
    · have h1 : (P.oneSkeleton.degree v : ℝ) / (2 * (P.oneSkeleton.edgeFinset.card : ℝ)) ≤
          c₂' / (((d : ℝ) ^ 2 * A_lo / ((N_inc : ℝ) * c₂)) / ε ^ (d - 1)) := by
        calc (P.oneSkeleton.degree v : ℝ) / (2 * (P.oneSkeleton.edgeFinset.card : ℝ))
            ≤ c₂' / (2 * (P.oneSkeleton.edgeFinset.card : ℝ)) :=
              div_le_div_of_nonneg_right (hdeg v).2 (by positivity)
          _ ≤ c₂' / (((d : ℝ) ^ 2 * A_lo / ((N_inc : ℝ) * c₂)) / ε ^ (d - 1)) :=
              div_le_div_of_nonneg_left hc₂'_pos.le (by positivity) h2E_bounds.1
      have hrew : c₂' / (((d : ℝ) ^ 2 * A_lo / ((N_inc : ℝ) * c₂)) / ε ^ (d - 1)) =
          M_var * ((c₁ / ((d : ℝ) * A_hi)) * ε ^ (d - 1)) := by
        dsimp only [M_var]
        field_simp [hc₁.ne', hd_pos.ne', hA_lo_pos.ne', hA_hi_pos.ne', hN_inc_pos.ne',
          hc₂_pos.ne', hε0.ne']
      exact h1.trans (hrew.trans_le (mul_le_mul_of_nonneg_left (hbary_bounds v).1 hM_var_pos.le))
    · have h1 : (c₁ / (c₂' * A_hi)) * ε ^ (d - 1) ≤
          (P.oneSkeleton.degree v : ℝ) / (2 * (P.oneSkeleton.edgeFinset.card : ℝ)) := by
        have hd_le_v : (d : ℝ) ≤ (P.oneSkeleton.degree v : ℝ) := by exact_mod_cast (hdeg v).1
        calc (c₁ / (c₂' * A_hi)) * ε ^ (d - 1)
            = (d : ℝ) / ((c₂' * (d : ℝ) * A_hi / c₁) / ε ^ (d - 1)) := by
                field_simp [hc₁.ne', hc₂'_pos.ne', hd_pos.ne', hA_hi_pos.ne', hε0.ne']
          _ ≤ (d : ℝ) / (2 * (P.oneSkeleton.edgeFinset.card : ℝ)) :=
              div_le_div_of_nonneg_left hd_pos.le
                (Nat.cast_pos.mpr (oneSkeleton_edgeFinset_card_pos P hd1) |> mul_pos two_pos)
                h2E_bounds.2
          _ ≤ (P.oneSkeleton.degree v : ℝ) / (2 * (P.oneSkeleton.edgeFinset.card : ℝ)) :=
              div_le_div_of_nonneg_right hd_le_v (by positivity)
      have hrew : ((N_inc : ℝ) * c₂ / ((d : ℝ) * A_lo)) * ε ^ (d - 1) =
          M_mass * ((c₁ / (c₂' * A_hi)) * ε ^ (d - 1)) := by
        dsimp only [M_mass]
        field_simp [hc₁.ne', hc₂'_pos.ne', hd_pos.ne', hA_lo_pos.ne', hA_hi_pos.ne', hε0.ne']
      exact (hbary_bounds v).2.trans (hrew.trans_le (mul_le_mul_of_nonneg_left h1 hM_mass_pos.le))
  have hcond_cmp : ∀ a b : P.Vertex, P.oneSkeleton.Adj a b →
      ε ^ 2 * routedConductance P T a b ≤ M_cond * conductanceRW P a b := by
    intro a b hadj
    simp only [routedConductance, hadj, ↓reduceIte, conductanceRW]
    set S_a := Finset.univ.filter (fun c : T.Cell ↦ ∃ i : Fin d, T.cellVertex c i = a)
    have hcell_zero : ∀ c : T.Cell, c ∉ S_a →
        (simplexVolume (T.simplex c) / ((d : ℝ) * (boundaryArea P).toReal)) *
          (∑ w : Fin d, (simplexAltitude (T.simplex c) w)⁻¹ ^ 2) *
          (∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
            if s(a, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges
            then ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) else 0) = 0 := by
      intro c hc_not
      have hp0 : ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
          (if s(a, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges
           then ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        have hv_ne : T.cellVertex c p.1 ≠ T.cellVertex c p.2 :=
          (T.cellVertex_injective c).ne hlt.ne
        have hadj_c := hSimp.adj_of_mem_facet
          (T.cellVertex_mem_facet c p.1) (T.cellVertex_mem_facet c p.2) hv_ne
        obtain ⟨_, hed1⟩ := liftedFacetWalk_edges_of_adj P (T.cellFacet c)
          (x := ⟨T.cellVertex c p.1, T.cellVertex_mem_facet c p.1⟩)
          (y := ⟨T.cellVertex c p.2, T.cellVertex_mem_facet c p.2⟩) hadj_c
        have hnot_mem : s(a, b) ∉ (cellPairShortestWalk P T c p.1 p.2).edges := by
          change s(a, b) ∉ (liftedFacetWalk P (T.cellFacet c) _ _).edges
          rw [hed1, List.mem_singleton]
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨ha1, _⟩ | ⟨ha2, _⟩
          · exact hc_not (Finset.mem_filter.mpr ⟨Finset.mem_univ c, p.1, ha1.symm⟩)
          · exact hc_not (Finset.mem_filter.mpr ⟨Finset.mem_univ c, p.2, ha2.symm⟩)
        simp [hnot_mem]
      rw [hp0, mul_zero]
    rw [← Finset.sum_subset (Finset.subset_univ S_a) (fun c _ hc ↦ hcell_zero c hc)]
    have hcell_bound : ∀ c ∈ S_a,
        (simplexVolume (T.simplex c) / ((d : ℝ) * (boundaryArea P).toReal)) *
          (∑ w : Fin d, (simplexAltitude (T.simplex c) w)⁻¹ ^ 2) *
          (∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
            if s(a, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges
            then ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) else 0) ≤
        (c₂ * (d : ℝ) ^ 2 / (A_lo * c₁ ^ 2)) * ε ^ (d - 3) := by
      intro c _
      have hv_div : simplexVolume (T.simplex c) / ((d : ℝ) * (boundaryArea P).toReal) ≤
          (c₂ * ε ^ (d - 1)) / ((d : ℝ) * A_lo) := by
        calc simplexVolume (T.simplex c) / ((d : ℝ) * (boundaryArea P).toReal)
            ≤ (c₂ * ε ^ (d - 1)) / ((d : ℝ) * (boundaryArea P).toReal) :=
              div_le_div_of_nonneg_right (hvol c).2 (by positivity)
          _ ≤ (c₂ * ε ^ (d - 1)) / ((d : ℝ) * A_lo) :=
              div_le_div_of_nonneg_left (by positivity) (mul_pos hd_pos hA_lo_pos)
                (mul_le_mul_of_nonneg_left hArea_lo hd_pos.le)
      have halt_sum : ∑ w : Fin d, (simplexAltitude (T.simplex c) w)⁻¹ ^ 2 ≤
          (d : ℝ) / (c₁ * ε) ^ 2 := by
        calc ∑ w : Fin d, (simplexAltitude (T.simplex c) w)⁻¹ ^ 2
            ≤ ∑ _w : Fin d, (c₁ * ε)⁻¹ ^ 2 :=
              Finset.sum_le_sum fun w _ ↦
                pow_le_pow_left₀ (inv_nonneg.mpr
                  (simplexAltitude_pos (T.simplex c) hd2 w).le)
                  (inv_anti₀ (mul_pos hc₁ hε0) (halt c w)) 2
          _ = (d : ℝ) / (c₁ * ε) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
                div_eq_mul_inv]
      have hp_sum : ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
            (if s(a, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges
             then ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) else 0) ≤ (d : ℝ) ^ 2 := by
        have hp_le1 : ∀ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
            (if s(a, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges
             then ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) else 0) ≤ 1 := by
          intro p hp
          have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          have hv_ne : T.cellVertex c p.1 ≠ T.cellVertex c p.2 :=
            (T.cellVertex_injective c).ne hlt.ne
          have hadj_c := hSimp.adj_of_mem_facet
            (T.cellVertex_mem_facet c p.1) (T.cellVertex_mem_facet c p.2) hv_ne
          obtain ⟨hlen1, _⟩ := liftedFacetWalk_edges_of_adj P (T.cellFacet c)
            (x := ⟨T.cellVertex c p.1, T.cellVertex_mem_facet c p.1⟩)
            (y := ⟨T.cellVertex c p.2, T.cellVertex_mem_facet c p.2⟩) hadj_c
          have hw1 : (cellPairShortestWalk P T c p.1 p.2).length = 1 := hlen1
          rw [hw1, Nat.cast_one]
          split_ifs <;> norm_num
        calc ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
              (if s(a, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges
               then ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) else 0)
            ≤ ∑ _p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2), (1 : ℝ) :=
              Finset.sum_le_sum hp_le1
          _ ≤ ∑ _p : Fin d × Fin d, (1 : ℝ) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ zero_le_one
          _ = (d : ℝ) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                nsmul_eq_mul, mul_one, Nat.cast_mul, sq]
      have hpow_split : ε ^ (d - 1) = ε ^ (d - 3) * ε ^ 2 := by
        rw [← pow_add, show d - 3 + 2 = d - 1 by omega]
      calc (simplexVolume (T.simplex c) / ((d : ℝ) * (boundaryArea P).toReal)) *
            (∑ w : Fin d, (simplexAltitude (T.simplex c) w)⁻¹ ^ 2) *
            (∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
              if s(a, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges
              then ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) else 0)
          ≤ ((c₂ * ε ^ (d - 1)) / ((d : ℝ) * A_lo)) * ((d : ℝ) / (c₁ * ε) ^ 2) * (d : ℝ) ^ 2 := by
            refine mul_le_mul (mul_le_mul hv_div halt_sum
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)) hp_sum
              (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity) (by positivity)
        _ = (c₂ * (d : ℝ) ^ 2 / (A_lo * c₁ ^ 2)) * ε ^ (d - 3) := by
            rw [hpow_split, mul_pow]
            field_simp [hd_pos.ne', hA_lo_pos.ne', hc₁.ne', hε0.ne']
    have hsum_Sa : ∑ c ∈ S_a,
          (simplexVolume (T.simplex c) / ((d : ℝ) * (boundaryArea P).toReal)) *
            (∑ w : Fin d, (simplexAltitude (T.simplex c) w)⁻¹ ^ 2) *
            (∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
              if s(a, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges
              then ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) else 0) ≤
        C_cond * ε ^ (d - 3) := by
      calc ∑ c ∈ S_a, _
          ≤ ∑ _c ∈ S_a, (c₂ * (d : ℝ) ^ 2 / (A_lo * c₁ ^ 2)) * ε ^ (d - 3) :=
            Finset.sum_le_sum hcell_bound
        _ = (S_a.card : ℝ) * ((c₂ * (d : ℝ) ^ 2 / (A_lo * c₁ ^ 2)) * ε ^ (d - 3)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N_inc : ℝ) * ((c₂ * (d : ℝ) ^ 2 / (A_lo * c₁ ^ 2)) * ε ^ (d - 3)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hinc_bounds a).2) (by positivity)
        _ = C_cond * ε ^ (d - 3) := by dsimp only [C_cond]; ring
    have hpow_split : ε ^ 2 * ε ^ (d - 3) = ε ^ (d - 1) := by
      rw [← pow_add, show 2 + (d - 3) = d - 1 by omega]
    have hrw_lo : (c₁ / (c₂' * (d : ℝ) * A_hi)) * ε ^ (d - 1) ≤
        1 / (2 * (P.oneSkeleton.edgeFinset.card : ℝ)) := by
      calc (c₁ / (c₂' * (d : ℝ) * A_hi)) * ε ^ (d - 1)
          = 1 / ((c₂' * (d : ℝ) * A_hi / c₁) / ε ^ (d - 1)) := by
              field_simp [hc₁.ne', hc₂'_pos.ne', hd_pos.ne', hA_hi_pos.ne', hε0.ne']
        _ ≤ 1 / (2 * (P.oneSkeleton.edgeFinset.card : ℝ)) :=
            one_div_le_one_div_of_le
              (Nat.cast_pos.mpr (oneSkeleton_edgeFinset_card_pos P hd1) |> mul_pos two_pos)
              h2E_bounds.2
    calc ε ^ 2 * _
        ≤ ε ^ 2 * (C_cond * ε ^ (d - 3)) :=
          mul_le_mul_of_nonneg_left hsum_Sa (sq_nonneg ε)
      _ = C_cond * ε ^ (d - 1) := by
          rw [← mul_assoc, mul_comm (ε ^ 2) C_cond, mul_assoc, hpow_split]
      _ = M_cond * ((c₁ / (c₂' * (d : ℝ) * A_hi)) * ε ^ (d - 1)) := by
          dsimp only [M_cond]
          field_simp [hc₁.ne', hc₂'_pos.ne', hd_pos.ne', hA_hi_pos.ne']
      _ ≤ M_cond * (1 / (2 * (P.oneSkeleton.edgeFinset.card : ℝ))) :=
          mul_le_mul_of_nonneg_left hrw_lo hM_cond_pos.le
  exact ⟨hmass_cmp, hcond_cmp⟩

private theorem quasiUniform_spectralGapRW_lower {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (T : PullingTriangulation P)
    {c₂ ε D_hi M_var M_cond : ℝ}
    (hc₂_pos : 0 < c₂) (hε0 : 0 < ε)
    (hD_hi_pos : 0 < D_hi) (hM_var_pos : 0 < M_var) (hM_cond_pos : 0 < M_cond)
    (hdiam_V_ge1 : 1 ≤ Metric.diam (Set.univ : Set (EuclideanSkeletonVertex P)))
    (hdiam_B_le : boundaryDiam P ≤ D_hi)
    (hedge_hi : ∀ u v : P.Vertex, P.oneSkeleton.Adj u v → ‖u.1 - v.1‖ ≤ c₂ * ε)
    (hmass_lo : ∀ v : P.Vertex, stationaryRW P v ≤ M_var * T.baryWeight v)
    (hcond_cmp : ∀ a b : P.Vertex, P.oneSkeleton.Adj a b →
      ε ^ 2 * routedConductance P T a b ≤ M_cond * conductanceRW P a b) :
    let C_lo : ℝ := Real.pi ^ 2 / (((d : ℝ) + 1) * D_hi ^ 2 * M_var * M_cond)
    let C_diam : ℝ := C_lo / c₂ ^ 2
    C_lo * ε ^ 2 ≤ spectralGapRW P ∧
    C_diam / (P.combDiam : ℝ) ^ 2 ≤ spectralGapRW P := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd1_pos : 0 < (d : ℝ) + 1 := by positivity
  let C_lo : ℝ := Real.pi ^ 2 / (((d : ℝ) + 1) * D_hi ^ 2 * M_var * M_cond)
  let C_diam : ℝ := C_lo / c₂ ^ 2
  have hC_lo_pos : 0 < C_lo := by positivity
  obtain ⟨hstat_pos, hstat_sum, _, _, _, _, _⟩ := simpleRandomWalk_reversible_spec P hd1
  have hgap_lo : C_lo * ε ^ 2 ≤ spectralGapRW P := by
    refine le_csInf (graphRayleighSet_nonempty P hd1 (conductanceRW P) hstat_pos hstat_sum) ?_
    rintro q ⟨f, hvar_pos, rfl⟩
    rw [le_div_iff₀ hvar_pos]
    have hvar_cmp : discreteVar P (stationaryRW P) f ≤ M_var * discreteVar P T.baryWeight f := by
      calc discreteVar P (stationaryRW P) f
          ≤ ∑ v : P.Vertex, (f v - discreteMean P T.baryWeight f) ^ 2 * stationaryRW P v :=
            discreteVar_le_sum_sub_sq P hstat_sum f (discreteMean P T.baryWeight f)
        _ ≤ ∑ v : P.Vertex,
              (f v - discreteMean P T.baryWeight f) ^ 2 * (M_var * T.baryWeight v) :=
            Finset.sum_le_sum fun v _ ↦
              mul_le_mul_of_nonneg_left (hmass_lo v) (sq_nonneg _)
        _ = M_var * discreteVar P T.baryWeight f := by
            unfold discreteVar
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdir_cmp :
        ε ^ 2 * graphDirichletForm P (routedConductance P T) f ≤
          M_cond * graphDirichletForm P (conductanceRW P) f := by
      unfold graphDirichletForm
      rw [← mul_assoc, mul_comm (ε ^ 2) (1 / 2 : ℝ), mul_assoc,
        ← mul_assoc M_cond, mul_comm M_cond (1 / 2 : ℝ), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv ↦ ?_
      have hadj := (P.oneSkeleton.mem_neighborFinset u v).mp hv
      calc ε ^ 2 * (routedConductance P T u v * (f u - f v) ^ 2)
          = (ε ^ 2 * routedConductance P T u v) * (f u - f v) ^ 2 := by ring
        _ ≤ (M_cond * conductanceRW P u v) * (f u - f v) ^ 2 :=
            mul_le_mul_of_nonneg_right (hcond_cmp u v hadj) (sq_nonneg _)
        _ = M_cond * (conductanceRW P u v * (f u - f v) ^ 2) := by ring
    have hthmA : (Real.pi ^ 2 / (((d : ℝ) + 1) * D_hi ^ 2)) * discreteVar P T.baryWeight f ≤
        graphDirichletForm P (routedConductance P T) f := by
      have hD_pos : 0 < boundaryDiam P := boundaryDiam_pos P hd2
      have hpi_le : Real.pi ^ 2 / (((d : ℝ) + 1) * D_hi ^ 2) ≤
          Real.pi ^ 2 / (((d : ℝ) + 1) * (boundaryDiam P) ^ 2) :=
        div_le_div_of_nonneg_left (sq_nonneg _)
          (mul_pos hd1_pos (sq_pos_of_pos hD_pos))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD_pos.le hdiam_B_le 2) hd1_pos.le)
      have hgap_le := hpi_le.trans (graphSpectralGap_routed_ge_pi_sq P T)
      have hvar_b_nn : 0 ≤ discreteVar P T.baryWeight f :=
        Finset.sum_nonneg fun v _ ↦ mul_nonneg (sq_nonneg _) (T.baryWeight_pos v).le
      exact (mul_le_mul_of_nonneg_right hgap_le hvar_b_nn).trans
        (graphSpectralGap_mul_var_le P (fun u v _ ↦ routedConductance_nonneg P T u v)
          T.baryWeight_pos f)
    have hchain : (C_lo * ε ^ 2 * discreteVar P (stationaryRW P) f) * M_cond ≤
        graphDirichletForm P (conductanceRW P) f * M_cond := by
      calc (C_lo * ε ^ 2 * discreteVar P (stationaryRW P) f) * M_cond
          ≤ (C_lo * ε ^ 2 * (M_var * discreteVar P T.baryWeight f)) * M_cond :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hvar_cmp (by positivity)) hM_cond_pos.le
        _ = ε ^ 2 * ((Real.pi ^ 2 / (((d : ℝ) + 1) * D_hi ^ 2)) *
              discreteVar P T.baryWeight f) := by
            dsimp only [C_lo]
            field_simp [hd1_pos.ne', hD_hi_pos.ne', hM_var_pos.ne', hM_cond_pos.ne']
        _ ≤ ε ^ 2 * graphDirichletForm P (routedConductance P T) f :=
            mul_le_mul_of_nonneg_left hthmA (sq_nonneg ε)
        _ ≤ M_cond * graphDirichletForm P (conductanceRW P) f := hdir_cmp
        _ = graphDirichletForm P (conductanceRW P) f * M_cond := mul_comm _ _
    exact le_of_mul_le_mul_right hchain hM_cond_pos
  have hgap_diam : C_diam / (P.combDiam : ℝ) ^ 2 ≤ spectralGapRW P := by
    have hdiam_le_comb :
        Metric.diam (Set.univ : Set (EuclideanSkeletonVertex P)) ≤
          c₂ * ε * (P.combDiam : ℝ) := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) fun u _ v _ ↦ ?_
      obtain ⟨w, _, hw_len⟩ := (P.oneSkeleton_connected u v).exists_path_of_dist
      have hwalk_euc : ∀ {a z : P.Vertex} (p : P.oneSkeleton.Walk a z),
          euclideanWalkLen P p ≤ (c₂ * ε) * (p.length : ℝ) := by
        intro a z p
        induction p with
        | nil => simp [euclideanWalkLen]
        | @cons a b z hadj q ih =>
          simp only [euclideanWalkLen, SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
          linarith [hedge_hi a b hadj]
      have hw_euc : euclideanWalkLen P w ≤ (c₂ * ε) * (w.length : ℝ) := hwalk_euc w
      have hlen_le_diam : w.length ≤ P.combDiam := by
        rw [hw_len, ConvexPolytope.combDiam]
        exact SimpleGraph.dist_le_diam
          (SimpleGraph.connected_iff_ediam_ne_top.mp P.oneSkeleton_connected)
      calc dist u v = euclideanSkeletonPathDist P u v := rfl
        _ ≤ euclideanWalkLen P w := euclideanSkeletonPathDist_le_walk P w
        _ ≤ (c₂ * ε) * (w.length : ℝ) := hw_euc
        _ ≤ (c₂ * ε) * (P.combDiam : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlen_le_diam) (by positivity)
    have h1_le : 1 ≤ c₂ * ε * (P.combDiam : ℝ) := hdiam_V_ge1.trans hdiam_le_comb
    have hΔ_pos : (0 : ℝ) < (P.combDiam : ℝ) := by
      by_contra hnp
      have h0 : (P.combDiam : ℝ) ≤ 0 := not_lt.mp hnp
      have : c₂ * ε * (P.combDiam : ℝ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) h0
      linarith
    have heps_ge : 1 / (c₂ * (P.combDiam : ℝ)) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc C_diam / (P.combDiam : ℝ) ^ 2
        = C_lo * (1 / (c₂ * (P.combDiam : ℝ))) ^ 2 := by
            dsimp only [C_diam]
            field_simp [hc₂_pos.ne', hΔ_pos.ne']
      _ ≤ C_lo * ε ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) heps_ge 2) hC_lo_pos.le
      _ ≤ spectralGapRW P := hgap_lo
  exact ⟨hgap_lo, hgap_diam⟩

private theorem quasiUniform_spectralGapRW_upper {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (T : PullingTriangulation P)
    {c₂ ε M_mass : ℝ} (hc₂_pos : 0 < c₂) (hε0 : 0 < ε) (hM_mass_pos : 0 < M_mass)
    (hball_half : Metric.closedBall (0 : Euc d) (1 / 2) ⊆ P.carrier)
    (hdiam_B_le : boundaryDiam P ≤ 3 * Real.pi)
    (hedge_hi : ∀ u v : P.Vertex, P.oneSkeleton.Adj u v → ‖u.1 - v.1‖ ≤ c₂ * ε)
    (hmass_hi : ∀ v : P.Vertex, T.baryWeight v ≤ M_mass * stationaryRW P v)
    (hext_coord : ∀ x : BoundaryPoint P,
      T.deltaComplexExt (fun v : P.Vertex ↦ v.1 ⟨0, by omega⟩) x = x.val ⟨0, by omega⟩) :
    let w₀ : ℝ := (1 / (4 * (3 * Real.pi + 1))) ^ (d - 1)
    let C_hi : ℝ := ((1 / 2 : ℝ) * c₂ ^ 2) / (w₀ / (16 * M_mass))
    spectralGapRW P ≤ C_hi * ε ^ 2 := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  let w₀ : ℝ := (1 / (4 * (3 * Real.pi + 1))) ^ (d - 1)
  let C_hi : ℝ := ((1 / 2 : ℝ) * c₂ ^ 2) / (w₀ / (16 * M_mass))
  have hw₀_pos : 0 < w₀ := by positivity
  let i₀ : Fin d := ⟨0, hd1⟩
  let f₀ : P.Vertex → ℝ := fun v ↦ v.1 i₀
  have hE_f₀ : graphDirichletForm P (conductanceRW P) f₀ ≤ (1 / 2 : ℝ) * c₂ ^ 2 * ε ^ 2 := by
    unfold graphDirichletForm
    have hpw_f₀ : ∀ u : P.Vertex, ∀ v ∈ P.oneSkeleton.neighborFinset u,
        conductanceRW P u v * (f₀ u - f₀ v) ^ 2 ≤
          (1 / (2 * (P.oneSkeleton.edgeFinset.card : ℝ))) * (c₂ * ε) ^ 2 := by
      intro u v hv
      have hadj := (P.oneSkeleton.mem_neighborFinset u v).mp hv
      have hcoord : |f₀ u - f₀ v| ≤ ‖u.1 - v.1‖ := by
        have hsq : |f₀ u - f₀ v| ^ 2 ≤ ‖u.1 - v.1‖ ^ 2 := by
          rw [sq_abs, PiLp.norm_sq_eq_of_L2]
          have h1 : (f₀ u - f₀ v) ^ 2 = ‖(u.1 - v.1) i₀‖ ^ 2 := by
            dsimp only [f₀]; rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
          rw [h1]
          exact Finset.single_le_sum (f := fun i : Fin d ↦ ‖(u.1 - v.1) i‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
        exact le_of_sq_le_sq hsq (norm_nonneg _)
      have hsq_le : (f₀ u - f₀ v) ^ 2 ≤ (c₂ * ε) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord.trans (hedge_hi u v hadj)) 2
      simp only [conductanceRW, hadj, ↓reduceIte]
      exact mul_le_mul_of_nonneg_left hsq_le (by positivity)
    have hsum_deg : ∑ u : P.Vertex, ∑ _v ∈ P.oneSkeleton.neighborFinset u,
        (1 / (2 * (P.oneSkeleton.edgeFinset.card : ℝ))) * (c₂ * ε) ^ 2 = (c₂ * ε) ^ 2 := by
      simp_rw [Finset.sum_const, P.oneSkeleton.card_neighborFinset_eq_degree, nsmul_eq_mul,
        ← mul_assoc, ← Finset.sum_mul]
      have hhs : ∑ u : P.Vertex, (P.oneSkeleton.degree u : ℝ) =
          2 * (P.oneSkeleton.edgeFinset.card : ℝ) := by
        exact_mod_cast P.oneSkeleton.sum_degrees_eq_twice_card_edges
      have h2E_ne : (2 * (P.oneSkeleton.edgeFinset.card : ℝ)) ≠ 0 :=
        (mul_pos two_pos (Nat.cast_pos.mpr (oneSkeleton_edgeFinset_card_pos P hd1))).ne'
      rw [hhs, mul_one_div_cancel h2E_ne, one_mul]
    calc (1 / 2 : ℝ) * ∑ u : P.Vertex, ∑ v ∈ P.oneSkeleton.neighborFinset u,
            conductanceRW P u v * (f₀ u - f₀ v) ^ 2
        ≤ (1 / 2 : ℝ) * ∑ u : P.Vertex, ∑ _v ∈ P.oneSkeleton.neighborFinset u,
            (1 / (2 * (P.oneSkeleton.edgeFinset.card : ℝ))) * (c₂ * ε) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum (hpw_f₀ u)) (by positivity)
      _ = (1 / 2 : ℝ) * c₂ ^ 2 * ε ^ 2 := by rw [hsum_deg]; ring
  let e₀ : Euc d := EuclideanSpace.single i₀ 1
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have h1 : e₀ i₀ = 1 := by simp [e₀]
    rw [h0] at h1
    exact one_ne_zero h1.symm
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have h0_int : (0 : Euc d) ∈ interior P.carrier := by
    refine interior_maximal (Metric.ball_subset_closedBall.trans hball_half) isOpen_ball ?_
    simp [Metric.mem_ball]
  let p_pos : BoundaryPoint P :=
    ⟨radialBoundaryInv P 0 e₀, radialBoundaryInv_mem_frontier P h0_int he₀_ne⟩
  let p_neg : BoundaryPoint P :=
    ⟨radialBoundaryInv P 0 (-e₀),
      radialBoundaryInv_mem_frontier P h0_int (neg_ne_zero.mpr he₀_ne)⟩
  have hp_pos_coord : 1 / 2 ≤ p_pos.val i₀ := by
    have hg_pos : 0 < gauge (polytopeGaugeSet P 0) e₀ :=
      gauge_polytopeGaugeSet_pos P h0_int he₀_ne
    have hp_norm : 1 / 2 ≤ ‖p_pos.val‖ := by
      by_contra hlt
      push Not at hlt
      have hint : p_pos.val ∈ interior P.carrier :=
        interior_maximal (Metric.ball_subset_closedBall.trans hball_half) isOpen_ball
          (by simpa [Metric.mem_ball, dist_zero_right] using hlt)
      exact p_pos.mem_frontier.2 hint
    have hp_eq : p_pos.val = (gauge (polytopeGaugeSet P 0) e₀)⁻¹ • e₀ := by
      simp [p_pos, radialBoundaryInv]
    have hn_eq : ‖p_pos.val‖ = (gauge (polytopeGaugeSet P 0) e₀)⁻¹ := by
      rw [hp_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hg_pos, he₀_norm, mul_one]
    have hc_eq : p_pos.val i₀ = (gauge (polytopeGaugeSet P 0) e₀)⁻¹ := by
      rw [hp_eq]
      simp [e₀]
    linarith
  have hp_neg_coord : p_neg.val i₀ ≤ -(1 / 2 : ℝ) := by
    have hg_pos : 0 < gauge (polytopeGaugeSet P 0) (-e₀) :=
      gauge_polytopeGaugeSet_pos P h0_int (neg_ne_zero.mpr he₀_ne)
    have hp_norm : 1 / 2 ≤ ‖p_neg.val‖ := by
      by_contra hlt
      push Not at hlt
      have hint : p_neg.val ∈ interior P.carrier :=
        interior_maximal (Metric.ball_subset_closedBall.trans hball_half) isOpen_ball
          (by simpa [Metric.mem_ball, dist_zero_right] using hlt)
      exact p_neg.mem_frontier.2 hint
    have hp_eq : p_neg.val = (gauge (polytopeGaugeSet P 0) (-e₀))⁻¹ • (-e₀) := by
      simp [p_neg, radialBoundaryInv]
    have hn_eq : ‖p_neg.val‖ = (gauge (polytopeGaugeSet P 0) (-e₀))⁻¹ := by
      rw [hp_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hg_pos, norm_neg, he₀_norm,
        mul_one]
    have hc_eq : p_neg.val i₀ = -(gauge (polytopeGaugeSet P 0) (-e₀))⁻¹ := by
      rw [hp_eq]
      simp [e₀]
    linarith
  have hball_w₀ : ∀ p : BoundaryPoint P,
      w₀ ≤ (boundaryMeasure P (Metric.closedBall p (1 / 4))).toReal := by
    intro p
    have : IsProbabilityMeasure (boundaryMeasure P) := isProbabilityMeasure_boundaryMeasure P hd2
    have huniv : Metric.closedBall p (3 * Real.pi + 1) = Set.univ := by
      ext x
      simp only [Metric.mem_closedBall, Set.mem_univ, iff_true]
      have hle : dist x p ≤ boundaryDiam P :=
        Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ (Set.mem_univ x) (Set.mem_univ p)
      linarith
    have hrel := thm_boundary_bishopGromov_relative P hd p
      (by norm_num : (0 : ℝ) < 1 / 4) (by linarith [Real.pi_pos] : (1 / 4 : ℝ) ≤ 3 * Real.pi + 1)
    have hmR : (boundaryMeasure P (Metric.closedBall p (3 * Real.pi + 1))).toReal = 1 := by
      rw [huniv, measure_univ, ENNReal.toReal_one]
    have hmr_pos : 0 < (boundaryMeasure P (Metric.closedBall p (1 / 4))).toReal :=
      boundaryMeasure_closedBall_pos P hd p (by norm_num)
    rw [hmR, div_le_iff₀ hmr_pos] at hrel
    have hpow_pos : 0 < ((3 * Real.pi + 1) / (1 / 4 : ℝ)) ^ (d - 1) := by positivity
    have hrew : w₀ = (((3 * Real.pi + 1) / (1 / 4 : ℝ)) ^ (d - 1))⁻¹ := by
      dsimp only [w₀]
      rw [← inv_pow]
      congr 1
      field_simp
    rw [hrew]
    exact (inv_le_iff_one_le_mul₀' hpow_pos).mpr (by linarith)
  set μ₀ := discreteMean P (stationaryRW P) f₀
  have hext_eq : ∀ x : BoundaryPoint P,
      T.deltaComplexExt (fun v ↦ f₀ v - μ₀) x = x.val i₀ - μ₀ := fun x ↦ by
    rw [T.deltaComplexExt_sub_const f₀ μ₀ x, hext_coord x]
  have hmass_lo : w₀ / 16 ≤ T.massForm (fun v ↦ f₀ v - μ₀) := by
    unfold IntrinsicDeltaComplex.massForm
    simp_rw [hext_eq]
    have hcont_sq : Continuous (fun x : BoundaryPoint P ↦ (x.val i₀ - μ₀) ^ 2) := by
      have hc_val := (BoundaryPoint.lipschitzWith_one_val P).continuous
      have hc_i₀ : Continuous (fun z : Euc d ↦ z i₀) := PiLp.continuous_apply 2 _ i₀
      exact ((hc_i₀.comp hc_val).sub continuous_const).pow 2
    have hint_sq : Integrable (fun x : BoundaryPoint P ↦ (x.val i₀ - μ₀) ^ 2)
        (boundaryMeasure P) :=
      hcont_sq.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    by_cases hμ₀ : μ₀ ≤ 0
    · set B := Metric.closedBall p_pos (1 / 4)
      have hon_B : ∀ x ∈ B, (1 / 16 : ℝ) ≤ (x.val i₀ - μ₀) ^ 2 := by
        intro x hx
        have hdist : ‖x.val - p_pos.val‖ ≤ 1 / 4 :=
          (BoundaryPoint.dist_le_boundaryDist x p_pos).trans (Metric.mem_closedBall.mp hx)
        have hcoord_diff : |x.val i₀ - p_pos.val i₀| ≤ 1 / 4 := by
          have hsq : |x.val i₀ - p_pos.val i₀| ^ 2 ≤ ‖x.val - p_pos.val‖ ^ 2 := by
            rw [sq_abs, PiLp.norm_sq_eq_of_L2]
            have h1 : (x.val i₀ - p_pos.val i₀) ^ 2 = ‖(x.val - p_pos.val) i₀‖ ^ 2 := by
              rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
            rw [h1]
            exact Finset.single_le_sum (f := fun i : Fin d ↦ ‖(x.val - p_pos.val) i‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
          exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans hdist
        have hx_ge : 1 / 4 ≤ x.val i₀ - μ₀ := by linarith [(abs_le.mp hcoord_diff).1]
        nlinarith
      have hind_le : ∀ x : BoundaryPoint P,
          B.indicator (fun _ ↦ (1 / 16 : ℝ)) x ≤ (x.val i₀ - μ₀) ^ 2 := fun x ↦ by
        by_cases hx : x ∈ B
        · rw [Set.indicator_of_mem hx]; exact hon_B x hx
        · rw [Set.indicator_of_notMem hx]; exact sq_nonneg _
      have hint_ind : Integrable (B.indicator fun _ : BoundaryPoint P ↦ (1 / 16 : ℝ))
          (boundaryMeasure P) :=
        (integrable_const _).indicator measurableSet_closedBall
      calc w₀ / 16
          ≤ (boundaryMeasure P B).toReal * (1 / 16 : ℝ) := by
              have hw := hball_w₀ p_pos
              change w₀ ≤ (boundaryMeasure P B).toReal at hw
              linarith
        _ = ∫ x, B.indicator (fun _ ↦ (1 / 16 : ℝ)) x ∂(boundaryMeasure P) := by
              rw [MeasureTheory.integral_indicator measurableSet_closedBall, setIntegral_const,
                smul_eq_mul, Measure.real]
        _ ≤ ∫ x, (x.val i₀ - μ₀) ^ 2 ∂(boundaryMeasure P) :=
              integral_mono hint_ind hint_sq hind_le
    · push Not at hμ₀
      set B := Metric.closedBall p_neg (1 / 4)
      have hon_B : ∀ x ∈ B, (1 / 16 : ℝ) ≤ (x.val i₀ - μ₀) ^ 2 := by
        intro x hx
        have hdist : ‖x.val - p_neg.val‖ ≤ 1 / 4 :=
          (BoundaryPoint.dist_le_boundaryDist x p_neg).trans (Metric.mem_closedBall.mp hx)
        have hcoord_diff : |x.val i₀ - p_neg.val i₀| ≤ 1 / 4 := by
          have hsq : |x.val i₀ - p_neg.val i₀| ^ 2 ≤ ‖x.val - p_neg.val‖ ^ 2 := by
            rw [sq_abs, PiLp.norm_sq_eq_of_L2]
            have h1 : (x.val i₀ - p_neg.val i₀) ^ 2 = ‖(x.val - p_neg.val) i₀‖ ^ 2 := by
              rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
            rw [h1]
            exact Finset.single_le_sum (f := fun i : Fin d ↦ ‖(x.val - p_neg.val) i‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
          exact (le_of_sq_le_sq hsq (norm_nonneg _)).trans hdist
        have hx_le : x.val i₀ - μ₀ ≤ -(1 / 4 : ℝ) := by linarith [(abs_le.mp hcoord_diff).2]
        nlinarith
      have hind_le : ∀ x : BoundaryPoint P,
          B.indicator (fun _ ↦ (1 / 16 : ℝ)) x ≤ (x.val i₀ - μ₀) ^ 2 := fun x ↦ by
        by_cases hx : x ∈ B
        · rw [Set.indicator_of_mem hx]; exact hon_B x hx
        · rw [Set.indicator_of_notMem hx]; exact sq_nonneg _
      have hint_ind : Integrable (B.indicator fun _ : BoundaryPoint P ↦ (1 / 16 : ℝ))
          (boundaryMeasure P) :=
        (integrable_const _).indicator measurableSet_closedBall
      calc w₀ / 16
          ≤ (boundaryMeasure P B).toReal * (1 / 16 : ℝ) := by
              have hw := hball_w₀ p_neg
              change w₀ ≤ (boundaryMeasure P B).toReal at hw
              linarith
        _ = ∫ x, B.indicator (fun _ ↦ (1 / 16 : ℝ)) x ∂(boundaryMeasure P) := by
              rw [MeasureTheory.integral_indicator measurableSet_closedBall, setIntegral_const,
                smul_eq_mul, Measure.real]
        _ ≤ ∫ x, (x.val i₀ - μ₀) ^ 2 ∂(boundaryMeasure P) :=
              integral_mono hint_ind hint_sq hind_le
  have hmass_le_sum : T.massForm (fun v ↦ f₀ v - μ₀) ≤
      ∑ v : P.Vertex, (f₀ v - μ₀) ^ 2 * T.baryWeight v := by
    have hdef := T.global_mass_lumping_deficit_eq (fun v ↦ f₀ v - μ₀)
    have hrhs_nn : 0 ≤ (1 / ((d : ℝ) * ((d : ℝ) + 1) * (boundaryArea P).toReal)) *
        ∑ c : T.Cell, simplexVolume (T.simplex c) *
          ∑ i : Fin d, ∑ j ∈ Finset.univ.filter (i < ·),
            ((f₀ (T.cellVertex c i) - μ₀) - (f₀ (T.cellVertex c j) - μ₀)) ^ 2 := by
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ ↦ ?_)
      exact mul_nonneg (simplexVolume_pos (T.simplex c)).le
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  have hvar_f₀_ge : w₀ / (16 * M_mass) ≤ discreteVar P (stationaryRW P) f₀ := by
    have hsum_le : ∑ v : P.Vertex, (f₀ v - μ₀) ^ 2 * T.baryWeight v ≤
        M_mass * discreteVar P (stationaryRW P) f₀ := by
      calc ∑ v : P.Vertex, (f₀ v - μ₀) ^ 2 * T.baryWeight v
          ≤ ∑ v : P.Vertex, (f₀ v - μ₀) ^ 2 * (M_mass * stationaryRW P v) :=
            Finset.sum_le_sum fun v _ ↦
              mul_le_mul_of_nonneg_left (hmass_hi v) (sq_nonneg _)
        _ = M_mass * discreteVar P (stationaryRW P) f₀ := by
            unfold discreteVar
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [μ₀]; ring
    have htot : w₀ / 16 ≤ M_mass * discreteVar P (stationaryRW P) f₀ :=
      hmass_lo.trans (hmass_le_sum.trans hsum_le)
    rw [div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hM_mass_pos)]
    have h1 : w₀ ≤ M_mass * discreteVar P (stationaryRW P) f₀ * 16 :=
      (div_le_iff₀ (by norm_num : (0 : ℝ) < 16)).mp htot
    calc w₀ ≤ M_mass * discreteVar P (stationaryRW P) f₀ * 16 := h1
      _ = discreteVar P (stationaryRW P) f₀ * (16 * M_mass) := by ring
  have hvar_f₀_pos : 0 < discreteVar P (stationaryRW P) f₀ :=
    lt_of_lt_of_le (by positivity) hvar_f₀_ge
  have hmem_ray : graphDirichletForm P (conductanceRW P) f₀ /
      discreteVar P (stationaryRW P) f₀ ∈
      graphRayleighSet P (conductanceRW P) (stationaryRW P) :=
    ⟨f₀, hvar_f₀_pos, rfl⟩
  calc spectralGapRW P
      ≤ graphDirichletForm P (conductanceRW P) f₀ / discreteVar P (stationaryRW P) f₀ :=
        csInf_le (graphRayleighSet_bddBelow P
          (fun u v hadj ↦ ((simpleRandomWalk_reversible_spec P hd1).2.2.2.1 u v hadj).le)
          (stationaryRW P)) hmem_ray
    _ ≤ ((1 / 2 : ℝ) * c₂ ^ 2 * ε ^ 2) / (w₀ / (16 * M_mass)) :=
        div_le_div₀ (by positivity) hE_f₀ (by positivity) hvar_f₀_ge
    _ = C_hi * ε ^ 2 := by
        dsimp only [C_hi]
        ring

/-- **Corollary `cor:quasi-uniform-scaling` (`AlexandrovSpectralPolytopes-2026.tex` L938–957,
Order-Optimal Scaling on Quasi-Uniform Spherical Hulls)**:
for fixed dimension $d \ge 3$ and shape/degree constants $0 < c_1 \le c_2$, $c_2' \ge d$, there
exist explicit positive constants $C_{\mathrm{lo}}, C_{\mathrm{diam}}, C_{\mathrm{hi}} > 0$
depending **only** on $(d, c_1, c_2, c_2')$ such that for every simplicial convex $d$-polytope `P`
whose vertices form an $\varepsilon$-net on $S^{d-1}$ ($0 < \varepsilon \le 1$) with edge lengths in
$[c_1 \varepsilon, c_2 \varepsilon]$, simplex altitudes $\ge c_1 \varepsilon$, simplex
$(d - 1)$-volumes in $[c_1 \varepsilon^{d-1}, c_2 \varepsilon^{d-1}]$, and vertex degrees in
$[d, c_2']$, the unweighted simple random walk $K_{\mathrm{RW}}$ satisfies
$$C_{\mathrm{lo}}\,\varepsilon^2 \le \gamma(K_{\mathrm{RW}}) \le C_{\mathrm{hi}}\,\varepsilon^2
  \qquad\text{and}\qquad
  \frac{C_{\mathrm{diam}}}{\Delta(P)^2} \le \gamma(K_{\mathrm{RW}}).$$ -/
theorem cor_quasi_uniform_scaling (d : ℕ) (hd : 3 ≤ d)
    {c₁ c₂ c₂' : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₂' : (d : ℝ) ≤ c₂') :
    ∃ C_lo C_diam C_hi : ℝ,
      0 < C_lo ∧ 0 < C_diam ∧ 0 < C_hi ∧
      ∀ (P : ConvexPolytope d) (ε : ℝ),
        0 < ε → ε ≤ 1 →
        IsSimplicialPolytope P →
        (∀ v : P.Vertex, ‖v.1‖ = 1) →
        (∀ y : Euc d, ‖y‖ = 1 → ∃ v : P.Vertex, ‖y - v.1‖ ≤ ε) →
        (∀ u v : P.Vertex, P.oneSkeleton.Adj u v →
          c₁ * ε ≤ ‖u.1 - v.1‖ ∧ ‖u.1 - v.1‖ ≤ c₂ * ε) →
        (∀ (c : (canonicalPullingTriangulation P hd).Cell) (i : Fin d),
          c₁ * ε ≤ simplexAltitude ((canonicalPullingTriangulation P hd).simplex c) i) →
        (∀ c : (canonicalPullingTriangulation P hd).Cell,
          c₁ * ε ^ (d - 1) ≤ simplexVolume ((canonicalPullingTriangulation P hd).simplex c) ∧
          simplexVolume ((canonicalPullingTriangulation P hd).simplex c) ≤ c₂ * ε ^ (d - 1)) →
        (∀ v : P.Vertex, d ≤ P.oneSkeleton.degree v ∧ (P.oneSkeleton.degree v : ℝ) ≤ c₂') →
        C_lo * ε ^ 2 ≤ spectralGapRW P ∧
        C_diam / (P.combDiam : ℝ) ^ 2 ≤ spectralGapRW P ∧
        spectralGapRW P ≤ C_hi * ε ^ 2 := by
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : 0 < (d : ℝ) + 1 := by positivity
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  have hc₂'_pos : 0 < c₂' := lt_of_lt_of_le hd_pos hc₂'
  let N_inc : ℕ := (Nat.floor c₂').choose (d - 1)
  have hd_le_fl : d ≤ Nat.floor c₂' := Nat.le_floor hc₂'
  have hN_inc_pos : 0 < (N_inc : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega : d - 1 ≤ Nat.floor c₂'))
  let A_lo : ℝ := unitBallVolume (d - 1) * (1 / 2 : ℝ) ^ (d - 1)
  let A_hi : ℝ := unitBallVolume (d - 1) * (3 * Real.pi + 1) ^ (d - 1)
  let D_hi : ℝ := 3 * Real.pi
  have hA_lo_pos : 0 < A_lo := mul_pos (unitBallVolume_pos (d - 1)) (by positivity)
  have hA_hi_pos : 0 < A_hi := mul_pos (unitBallVolume_pos (d - 1)) (by positivity)
  have hD_hi_pos : 0 < D_hi := by positivity
  let M_var : ℝ :=
    (c₂' * (N_inc : ℝ) * c₂ / ((d : ℝ) ^ 2 * A_lo)) / (c₁ / ((d : ℝ) * A_hi))
  let M_mass : ℝ :=
    ((N_inc : ℝ) * c₂ / ((d : ℝ) * A_lo)) / (c₁ / (c₂' * A_hi))
  let C_cond : ℝ := (N_inc : ℝ) * c₂ * (d : ℝ) ^ 2 / (A_lo * c₁ ^ 2)
  let M_cond : ℝ := C_cond / (c₁ / (c₂' * (d : ℝ) * A_hi))
  have hM_var_pos : 0 < M_var := by positivity
  have hM_mass_pos : 0 < M_mass := by positivity
  have hC_cond_pos : 0 < C_cond := by positivity
  have hM_cond_pos : 0 < M_cond := by positivity
  let C_lo : ℝ := Real.pi ^ 2 / (((d : ℝ) + 1) * D_hi ^ 2 * M_var * M_cond)
  let C_diam : ℝ := C_lo / c₂ ^ 2
  let w₀ : ℝ := (1 / (4 * (3 * Real.pi + 1))) ^ (d - 1)
  let C_hi : ℝ := ((1 / 2 : ℝ) * c₂ ^ 2) / (w₀ / (16 * M_mass))
  have hC_lo_pos : 0 < C_lo := by positivity
  have hC_diam_pos : 0 < C_diam := by positivity
  have hw₀_pos : 0 < w₀ := by positivity
  have hC_hi_pos : 0 < C_hi := by positivity
  refine ⟨C_lo, C_diam, C_hi, hC_lo_pos, hC_diam_pos, hC_hi_pos, ?_⟩
  intro P ε hε0 hε1 hSimp hSphere hNet hedge halt hvol hdeg
  obtain ⟨hball_half, _, hdiam_V_ge1, hdiam_B_le, hArea_lo, hArea_hi⟩ :=
    sphericalEpsNet_geometric_bounds P hd hε0 hε1 hSphere hNet
  obtain ⟨hmass_cmp, hcond_cmp⟩ :=
    quasiUniform_mass_and_cond_cmp P hd (canonicalPullingTriangulation P hd)
      hc₁ hc₂_pos hc₂' hε0 hA_lo_pos hA_hi_pos hArea_lo hArea_hi hSimp halt hvol hdeg
  obtain ⟨hgap_lo, hgap_diam⟩ :=
    quasiUniform_spectralGapRW_lower P hd (canonicalPullingTriangulation P hd)
      hc₂_pos hε0 hD_hi_pos hM_var_pos hM_cond_pos hdiam_V_ge1 hdiam_B_le
      (fun u v hadj ↦ (hedge u v hadj).2)
      (fun v ↦ (hmass_cmp v).1) hcond_cmp
  have hgap_hi : spectralGapRW P ≤ C_hi * ε ^ 2 :=
    quasiUniform_spectralGapRW_upper P hd (canonicalPullingTriangulation P hd)
      hc₂_pos hε0 hM_mass_pos hball_half hdiam_B_le
      (fun u v hadj ↦ (hedge u v hadj).2)
      (fun v ↦ (hmass_cmp v).2)
      (canonicalPulling_deltaComplexExt_coord P hd ⟨0, by omega⟩)
  exact ⟨hgap_lo, hgap_diam, hgap_hi⟩

end RoughRicciPolytopes

end
