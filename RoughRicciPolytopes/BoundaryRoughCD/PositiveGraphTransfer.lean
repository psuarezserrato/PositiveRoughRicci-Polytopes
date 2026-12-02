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

public import RoughRicciPolytopes.BoundaryRoughCD.GraphTransfer
public import RoughRicciPolytopes.BoundaryRoughCD.IcosahedronAndNets
public import RoughRicciPolytopes.BoundaryRoughCD.SphericalProjectionCD
public import RoughRicciPolytopes.Midsphere3.MidsphereConsequences
public import RoughRicciPolytopes.Polytopes.RadialBiLipschitz
public import RoughRicciPolytopes.RoughTransport.GeneralLambdaRoughCD

/-!
# Positive Rough Ricci Curvature Transfer to Polytope $1$-Skeletons (`V7-W3`)

This module formalizes Corollary 25 (`cor:graph-multiplicative-rough-cd`, Parts 1–3,
`AlexandrovSpectralPolytopes-V7-2026.tex` L2043–2090):

1. **Pulled-Back Spherical Voronoi Vertex Spaces (`sphericalBoundaryVertexMMS`,
   `sphericalSkeletonPathVertexMMS`, `sphericalCombSkeletonVertexMMS`) & Gate L4**:
   pulling the normalized spherical Voronoi measure $m_V^S$ (`sphericalVertexMMS P hd hp₀ hρ`)
   back along the radial vertex bijections to $(V, d_{\partial P}, m_V^S)$,
   $(V, d_G^{\mathrm{path}}, m_V^S)$, and $(V, d_G, m_V^S)$, with unconditional full support
   `support = Set.univ`, strict mass positivity `0 < m_V^S {v}`, and `IsProbabilityMeasure`.
2. **V7 Corollary 25 (`cor_graph_multiplicative_rough_cd_v7`, Parts 1–3, L2043–2090)**:
   * **Parts (1)–(2)** (`cor_graph_multiplicative_rough_cd`): $K = 0$ multiplicative-additive
     rough curvature transfer of `MainTheorem B(1)` to $(V, d_G^{\mathrm{path}}, m_V)$ and
     $(V, d_G, m_V)$;
   * **Part (3) (Strictly Positive Rough Ricci Curvature Transfer)**: combining `MainTheorem B(5)`
     (`thm_calibrated_rough_curvature_v7`) with `lem_radial_bilipschitz` and
     `lem_bilipschitz_rough_cd_transfer` yields strictly positive weak and strong
     $(\Lambda, h)\text{-}\mathsf{CD}(K, d - 1)$ on:
     - $(V, d_{\partial P}, m_V^S)$ at $K_{\partial}^S = (d - 2) / r_{\mathrm{in}}^2 > 0$,
       $\Lambda_{\partial}^S = (R_{\mathrm{out}} / r_{\mathrm{in}})^2$;
     - $(V, d_G^{\mathrm{path}}, m_V^S)$ at
       $K_{\mathrm{path}}^S = (d - 2) / r_{\mathrm{in}}^2 > 0$,
       $\Lambda_{\mathrm{path}}^S = \varsigma_{\partial P}(P)\,(R_{\mathrm{out}} /
       r_{\mathrm{in}})^2$;
     - $(V, d_G, m_V^S)$ at $K_G^S = (d - 2)\,\ell_{\max}^2 / r_{\mathrm{in}}^2 > 0$,
       $\Lambda_G^S = (\ell_{\max} / \ell_{\min})\,\varsigma_{\partial P}(P)\,
       (R_{\mathrm{out}} / r_{\mathrm{in}})^2$;
     together with the strict combinatorial rough Bonnet–Myers diameter bound
     $$\Delta(P) < \Lambda_G^S\!\left(\pi\sqrt{\frac{d - 2}{K_G^S}} + h_{G, 0}^S\right)
       = \Lambda_G^S\!\left(\frac{\pi\,r_{\mathrm{in}}}{\ell_{\max}} + h_{G, 0}^S\right),$$
     the exact small-$R_S$ non-vacuity characterization $\Delta(P) > \Lambda_G^S h_{G, 0}^S$, and
     asymptotic non-vacuity on quasi-uniform spherical $\varepsilon_n$-net hulls and on
     `geodesicIcosahedron k` ($k \ge 3$).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped Classical ENNReal NNReal BigOperators RealInnerProductSpace Topology

namespace RoughRicciPolytopes

/-! ### 1. Algebraic Helper Lemmas -/

-- tier: T0
theorem v7_pos_graph_bm_rad_eq {d_sub_two r_in l_max : ℝ}
    (hd : d_sub_two ≠ 0) (hr : r_in ≠ 0) (hlmax : l_max ≠ 0) :
    d_sub_two / (d_sub_two * l_max ^ 2 / r_in ^ 2) = (r_in / l_max) ^ 2 := by
  field_simp

-- tier: T0
theorem v7_pos_graph_curv_eq {d_sub_two ρ r_in l_max : ℝ}
    (hρ : ρ ≠ 0) (hr : r_in ≠ 0) (hlmax : l_max ≠ 0) :
    (d_sub_two / ρ ^ 2) / (r_in / (ρ * l_max)) ^ 2 =
      d_sub_two * l_max ^ 2 / r_in ^ 2 := by
  field_simp

-- tier: T0
theorem v7_pos_graph_lambda_eq {ς R_out r_in ρ l_min l_max : ℝ}
    (hr : r_in ≠ 0) (hρ : ρ ≠ 0) (hlmin : l_min ≠ 0) (hlmax : l_max ≠ 0) :
    (ς * R_out ^ 2 / (ρ * r_in * l_min)) / (r_in / (ρ * l_max)) =
      (l_max / l_min) * ς * (R_out / r_in) ^ 2 := by
  field_simp

/-! ### 2. Pulled-Back Spherical Voronoi Vertex Spaces & Gate L4 Positivity -/

section PulledBackSphericalSpaces

/-- Canonical bijection between `(sphericalVoronoiDiscretization P hd hp₀ hρ).NetCarrier` and
`(boundaryVoronoiDiscretization P _).NetCarrier` (`3 ≤ d`). -/
def sphericalNetEquivBoundaryNet {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    (sphericalVoronoiDiscretization P hd hp₀ hρ).NetCarrier ≃
      (boundaryVoronoiDiscretization P (by omega)).NetCarrier :=
  (vertexEquivSphericalNetCarrier P hd hp₀ hρ).symm.trans
    (vertexEquivBoundaryNetCarrier P (by omega))

/-- Canonical bijection between `(sphericalVoronoiDiscretization P hd hp₀ hρ).NetCarrier` and
`EuclideanSkeletonVertex P` (`3 ≤ d`). -/
def sphericalNetEquivSkeletonPath {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    (sphericalVoronoiDiscretization P hd hp₀ hρ).NetCarrier ≃ EuclideanSkeletonVertex P :=
  (vertexEquivSphericalNetCarrier P hd hp₀ hρ).symm.trans
    { toFun := EuclideanSkeletonVertex.ofVertex
      invFun := EuclideanSkeletonVertex.toVertex
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Canonical bijection between `(sphericalVoronoiDiscretization P hd hp₀ hρ).NetCarrier` and
`CombGraphVertex P` (`3 ≤ d`). -/
def sphericalNetEquivCombGraph {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    (sphericalVoronoiDiscretization P hd hp₀ hρ).NetCarrier ≃ CombGraphVertex P :=
  (vertexEquivSphericalNetCarrier P hd hp₀ hρ).symm.trans
    { toFun := CombGraphVertex.ofVertex
      invFun := CombGraphVertex.toVertex
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

-- tier: T1
theorem isFiniteMeasure_map_sphericalVertexMMS {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ)
    {Y : Type*} [MeasurableSpace Y]
    (f : (sphericalVoronoiDiscretization P hd hp₀ hρ).NetCarrier → Y) (hf : Measurable f) :
    IsFiniteMeasure ((sphericalVertexMMS P hd hp₀ hρ).reference.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]
      exact ENNReal.one_lt_top⟩

/-- Pulled-back spherical-Voronoi vertex metric-measure space $(V, d_{\partial P}, m_V^S)$ on
`(boundaryVoronoiDiscretization P _).NetCarrier` (`3 ≤ d`, V7 Corollary 25(3), L2054). -/
def sphericalBoundaryVertexMMS {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    TauCeti.MetricMeasureSpace (boundaryVoronoiDiscretization P (by omega)).NetCarrier :=
  let e := sphericalNetEquivBoundaryNet P hd hp₀ hρ
  have : IsFiniteMeasure ((sphericalVertexMMS P hd hp₀ hρ).reference.map e) :=
    isFiniteMeasure_map_sphericalVertexMMS P hd hp₀ hρ e (measurable_of_countable e)
  TauCeti.MetricMeasureSpace.ofFinite ((sphericalVertexMMS P hd hp₀ hρ).reference.map e)

/-- Pulled-back spherical-Voronoi vertex metric-measure space $(V, d_G^{\mathrm{path}}, m_V^S)$ on
`EuclideanSkeletonVertex P` (`3 ≤ d`, V7 Corollary 25(3), L2058). -/
def sphericalSkeletonPathVertexMMS {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    TauCeti.MetricMeasureSpace (EuclideanSkeletonVertex P) :=
  let e := sphericalNetEquivSkeletonPath P hd hp₀ hρ
  have : IsFiniteMeasure ((sphericalVertexMMS P hd hp₀ hρ).reference.map e) :=
    isFiniteMeasure_map_sphericalVertexMMS P hd hp₀ hρ e (measurable_of_countable e)
  TauCeti.MetricMeasureSpace.ofFinite ((sphericalVertexMMS P hd hp₀ hρ).reference.map e)

/-- Pulled-back spherical-Voronoi vertex metric-measure space $(V, d_G, m_V^S)$ on
`CombGraphVertex P` (`3 ≤ d`, V7 Corollary 25(3), L2061). -/
def sphericalCombSkeletonVertexMMS {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    TauCeti.MetricMeasureSpace (CombGraphVertex P) :=
  let e := sphericalNetEquivCombGraph P hd hp₀ hρ
  have : IsFiniteMeasure ((sphericalVertexMMS P hd hp₀ hρ).reference.map e) :=
    isFiniteMeasure_map_sphericalVertexMMS P hd hp₀ hρ e (measurable_of_countable e)
  TauCeti.MetricMeasureSpace.ofFinite ((sphericalVertexMMS P hd hp₀ hρ).reference.map e)

-- tier: T1
private theorem pushforward_spherical_support_and_pos {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ)
    {Y : Type*} [Fintype Y] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [DiscreteMeasurableSpace Y]
    (M_Y : TauCeti.MetricMeasureSpace Y)
    (e : (sphericalVoronoiDiscretization P hd hp₀ hρ).NetCarrier ≃ Y)
    (hmap : M_Y.reference = (sphericalVertexMMS P hd hp₀ hρ).reference.map e) :
    M_Y.support = Set.univ ∧
      (∀ y : Y, 0 < M_Y.reference {y}) ∧
      IsProbabilityMeasure M_Y.reference := by
  have he : Measurable e := measurable_of_countable e
  have hpos : ∀ y : Y, 0 < M_Y.reference {y} := fun y ↦ by
    have hpre : e ⁻¹' ({y} : Set Y) = {e.symm y} := by
      ext z
      simp [Equiv.eq_symm_apply]
    rw [hmap, Measure.map_apply he (measurableSet_singleton y), hpre]
    exact sphericalVertexMMS_singleton_pos P hd hp₀ hρ (e.symm y)
  have hsupp : M_Y.support = Set.univ := by
    rw [TauCeti.MetricMeasureSpace.support_def]
    refine Set.eq_univ_of_forall fun y ↦ ?_
    rw [Measure.mem_support_iff_forall]
    intro U hU
    exact (hpos y).trans_le (measure_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
  have hprob : IsProbabilityMeasure M_Y.reference :=
    ⟨by rw [hmap, Measure.map_apply he MeasurableSet.univ, preimage_univ, measure_univ]⟩
  exact ⟨hsupp, hpos, hprob⟩

/-- **Gate L4 Full Support, Strict Atom Positivity & Probability Normalization** on all three
pulled-back spherical-Voronoi vertex spaces (`3 ≤ d`). -/
theorem sphericalGraphVertexMMS_l4_props {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    ((sphericalBoundaryVertexMMS P hd hp₀ hρ).support = Set.univ ∧
      (∀ y, 0 < (sphericalBoundaryVertexMMS P hd hp₀ hρ).reference {y}) ∧
      IsProbabilityMeasure (sphericalBoundaryVertexMMS P hd hp₀ hρ).reference) ∧
    ((sphericalSkeletonPathVertexMMS P hd hp₀ hρ).support = Set.univ ∧
      (∀ y, 0 < (sphericalSkeletonPathVertexMMS P hd hp₀ hρ).reference {y}) ∧
      IsProbabilityMeasure (sphericalSkeletonPathVertexMMS P hd hp₀ hρ).reference) ∧
    ((sphericalCombSkeletonVertexMMS P hd hp₀ hρ).support = Set.univ ∧
      (∀ y, 0 < (sphericalCombSkeletonVertexMMS P hd hp₀ hρ).reference {y}) ∧
      IsProbabilityMeasure (sphericalCombSkeletonVertexMMS P hd hp₀ hρ).reference) :=
  ⟨pushforward_spherical_support_and_pos P hd hp₀ hρ _ (sphericalNetEquivBoundaryNet P hd hp₀ hρ)
      (TauCeti.MetricMeasureSpace.reference_ofFinite _),
    pushforward_spherical_support_and_pos P hd hp₀ hρ _ (sphericalNetEquivSkeletonPath P hd hp₀ hρ)
      (TauCeti.MetricMeasureSpace.reference_ofFinite _),
    pushforward_spherical_support_and_pos P hd hp₀ hρ _ (sphericalNetEquivCombGraph P hd hp₀ hρ)
      (TauCeti.MetricMeasureSpace.reference_ofFinite _)⟩

end PulledBackSphericalSpaces

/-! ### 3. Explicit Scale Constants of V7 Corollary 25(3) (`L2051–2090`) -/

section PositiveGraphConstants

/-- Boundary multiplicative distortion $\Lambda_{\partial}^S := (R_{\mathrm{out}} /
r_{\mathrm{in}})^2$ (`L2054`). -/
def posBoundaryLambdaScale (r_in R_out : ℝ) : ℝ :=
  (R_out / r_in) ^ 2

/-- Boundary & weighted-path positive rough curvature
$K_{\mathrm{path}}^S := (d - 2) / r_{\mathrm{in}}^2$ (`L2055`, `L2059`). -/
def posSkeletonPathCurvature (d : ℕ) (r_in : ℝ) : ℝ :=
  ((d : ℝ) - 2) / r_in ^ 2

/-- Weighted $1$-skeleton path multiplicative distortion
$\Lambda_{\mathrm{path}}^S := \varsigma_{\partial P}(P)\,(R_{\mathrm{out}} / r_{\mathrm{in}})^2$
(`L2058`). -/
def posSkeletonPathLambdaScale {d : ℕ} (P : ConvexPolytope d) (r_in R_out : ℝ) : ℝ :=
  boundaryStretchFactor P * (R_out / r_in) ^ 2

/-- Combinatorial $1$-skeleton multiplicative distortion
$\Lambda_G^S := (\ell_{\max} / \ell_{\min})\,\varsigma_{\partial P}(P)\,
(R_{\mathrm{out}} / r_{\mathrm{in}})^2$ (`L2062`). -/
def posGraphLambdaScale {d : ℕ} (P : ConvexPolytope d) (r_in R_out : ℝ) : ℝ :=
  (maxEdgeLength P / minEdgeLength P) * boundaryStretchFactor P * (R_out / r_in) ^ 2

/-- Combinatorial $1$-skeleton positive rough Ricci curvature
$K_G^S := (d - 2)\,\ell_{\max}^2 / r_{\mathrm{in}}^2$ (`L2062`). -/
def posGraphCurvature {d : ℕ} (P : ConvexPolytope d) (d_dim : ℕ) (r_in : ℝ) : ℝ :=
  ((d_dim : ℝ) - 2) * maxEdgeLength P ^ 2 / r_in ^ 2

/-- Weak combinatorial additive roughness scale
$h_{G, 0}^S := 4\,\varsigma_{\partial P}(P)\,\frac{R_{\mathrm{out}}^2}{\rho\,r_{\mathrm{in}}}\,
\frac{R_S}{\ell_{\min}}$ (`L2063`). -/
def posGraphWeakScale {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) (r_in R_out : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : ℝ :=
  4 * boundaryStretchFactor P * (R_out ^ 2 / (ρ * r_in)) *
    sphericalVoronoiRadius P hd hp₀ hρ / minEdgeLength P

/-- Strong combinatorial additive roughness scale
$h_{G, s}^S := \varsigma_{\partial P}(P)\,\frac{R_{\mathrm{out}}^2}{\rho\,r_{\mathrm{in}}}\,
\frac{\sqrt{8\pi\rho R_S}}{\ell_{\min}}$ (`L2063`). -/
def posGraphStrongScale {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) (r_in R_out : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : ℝ :=
  boundaryStretchFactor P * (R_out ^ 2 / (ρ * r_in)) *
    Real.sqrt (8 * Real.pi * ρ * sphericalVoronoiRadius P hd hp₀ hρ) / minEdgeLength P

-- tier: T1
theorem posGraphCurvature_pos {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) {r_in : ℝ}
    (hr : 0 < r_in) :
    0 < posSkeletonPathCurvature d r_in ∧ 0 < posGraphCurvature P d r_in := by
  have hd1 : 1 ≤ d := by omega
  have hd_sub : (0 : ℝ) < (d : ℝ) - 2 := by
    have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hlmax : 0 < maxEdgeLength P := maxEdgeLength_pos P hd1
  exact ⟨div_pos hd_sub (sq_pos_of_pos hr), by dsimp [posGraphCurvature]; positivity⟩

end PositiveGraphConstants

/-! ### 4. Proof of `cor_graph_multiplicative_rough_cd_v7` (V7 Corollary 25, Parts 1–3) -/

section PositiveGraphTransferProof

-- tier: T1
private theorem vertex_radial_bilipschitz_net {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {r_in R_out ρ : ℝ}
    (hr : 0 < r_in) (hrR : r_in ≤ R_out)
    (h_in : Metric.closedBall p₀ r_in ⊆ P.carrier)
    (h_out : P.carrier ⊆ Metric.closedBall p₀ R_out)
    (hρ : 0 < ρ)
    (x₁ x₂ : (sphericalVoronoiDiscretization P hd hp₀ hρ).NetCarrier) :
    let u₁ := (vertexEquivSphericalNetCarrier P hd hp₀ hρ).symm x₁
    let u₂ := (vertexEquivSphericalNetCarrier P hd hp₀ hρ).symm x₂
    (r_in / ρ) * dist x₁ x₂ ≤
        dist (vertexBoundaryPoint P (by omega) u₁) (vertexBoundaryPoint P (by omega) u₂) ∧
      dist (vertexBoundaryPoint P (by omega) u₁) (vertexBoundaryPoint P (by omega) u₂) ≤
        (R_out ^ 2 / (ρ * r_in)) * dist x₁ x₂ := by
  dsimp only
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  set u₁ := (vertexEquivSphericalNetCarrier P hd hp₀ hρ).symm x₁
  set u₂ := (vertexEquivSphericalNetCarrier P hd hp₀ hρ).symm x₂
  have hx₁ : vertexEquivSphericalNetCarrier P hd hp₀ hρ u₁ = x₁ :=
    Equiv.apply_symm_apply _ x₁
  have hx₂ : vertexEquivSphericalNetCarrier P hd hp₀ hρ u₂ = x₂ :=
    Equiv.apply_symm_apply _ x₂
  have hd_eq : dist x₁ x₂ =
      sphericalDist p₀ ρ (boundarySphereProj P hp₀ hρ (vertexBoundaryPoint P hd1 u₁))
        (boundarySphereProj P hp₀ hρ (vertexBoundaryPoint P hd1 u₂)) := by
    rw [← hx₁, ← hx₂, dist_vertexEquivSphericalNetCarrier_eq P hd hp₀ hρ u₁ u₂,
      vertexSphericalDist_eq_sphericalDist P hd1 hp₀ hρ u₁ u₂]
    rfl
  rw [hd_eq]
  exact lem_radial_bilipschitz P hd2 hp₀ hr hrR h_in h_out hρ
    (vertexBoundaryPoint P hd1 u₁) (vertexBoundaryPoint P hd1 u₂)

/-- **Exact Small-$R_S$ Non-Vacuity Characterization** (`cor:graph-multiplicative-rough-cd`(3),
V7 L2064): on $(V, d_G, m_V^S)$, the combinatorial diameter strictly exceeds the rough Bonnet–Myers
defect $\Lambda_G^S \cdot h_{G, 0}^S$ if and only if
$$R_S(P; p_0, \rho) <
  \frac{\Delta(P)\,\rho\,r_{\mathrm{in}}^3\,\ell_{\min}^2}{
    4\,\varsigma_{\partial P}(P)^2\,\ell_{\max}\,R_{\mathrm{out}}^4}.$$ -/
theorem pos_graph_nonvacuous_iff {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {r_in R_out ρ : ℝ}
    (hr : 0 < r_in) (hrR : r_in ≤ R_out) (hρ : 0 < ρ) :
    posGraphLambdaScale P r_in R_out * posGraphWeakScale P hd hp₀ r_in R_out hρ <
        (P.combDiam : ℝ) ↔
      sphericalVoronoiRadius P hd hp₀ hρ <
        (P.combDiam : ℝ) * ρ * r_in ^ 3 * minEdgeLength P ^ 2 /
          (4 * boundaryStretchFactor P ^ 2 * maxEdgeLength P * R_out ^ 4) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hR : 0 < R_out := hr.trans_le hrR
  have hς : 0 < boundaryStretchFactor P := zero_lt_one.trans_le (one_le_boundaryStretchFactor P hd2)
  have hlmin : 0 < minEdgeLength P := minEdgeLength_pos P hd1
  have hlmax : 0 < maxEdgeLength P := maxEdgeLength_pos P hd1
  set R_S := sphericalVoronoiRadius P hd hp₀ hρ
  set num := 4 * boundaryStretchFactor P ^ 2 * maxEdgeLength P * R_out ^ 4
  set den := ρ * r_in ^ 3 * minEdgeLength P ^ 2
  have hnum_pos : 0 < num := by dsimp [num]; positivity
  have hden_pos : 0 < den := by dsimp [den]; positivity
  have hprod_eq : posGraphLambdaScale P r_in R_out * posGraphWeakScale P hd hp₀ r_in R_out hρ =
      (num / den) * R_S := by
    unfold posGraphLambdaScale posGraphWeakScale
    dsimp only [R_S, num, den]
    field_simp [hr.ne', hρ.ne', hlmin.ne']
  rw [hprod_eq, div_mul_eq_mul_div, div_lt_iff₀ hden_pos, lt_div_iff₀ hnum_pos]
  constructor <;> intro h <;> linarith [show num * R_S = R_S * num by ring,
    show (P.combDiam : ℝ) * den = (P.combDiam : ℝ) * ρ * r_in ^ 3 * minEdgeLength P ^ 2 by
      dsimp [den]; ring]

-- tier: T1
private theorem sphericalEpsNet_maxEdgeLength_le_two_sin {d : ℕ} (P : ConvexPolytope d)
    (hd : 2 ≤ d) (hSphere : ∀ v : P.Vertex, ‖v.1‖ = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε_pi : ε < Real.pi / 2)
    (h0 : (0 : Euc d) ∈ interior P.carrier)
    (hsupp : Real.cos ε ≤ minInscribedSupport P (by omega) h0) :
    maxEdgeLength P ≤ 2 * Real.sin ε := by
  have hd1 : 1 ≤ d := by omega
  have hcos_pos : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hε_pi⟩
  have hsin_nn : 0 ≤ Real.sin ε :=
    Real.sin_nonneg_of_nonneg_of_le_pi hε0.le (hε_pi.le.trans (by linarith [Real.pi_pos]))
  rw [maxEdgeLength]
  split_ifs with hne_edges
  swap
  · positivity
  rw [Finset.sup'_le_iff]
  intro e he
  have hadj : P.oneSkeleton.Adj e.1 e.2 := (mem_polytopeDirectedEdges_iff P e).mp he
  let mid : Euc d := (1 / 2 : ℝ) • e.1.1 + (1 / 2 : ℝ) • e.2.1
  have hmid_seg : mid ∈ segment ℝ e.1.1 e.2.1 :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hmid_front : mid ∈ frontier P.carrier := P.edge_subset_frontier hd hadj hmid_seg
  obtain ⟨F, -, hmid_F⟩ := Set.mem_iUnion₂.mp (P.frontier_eq_biUnion_facets ▸ hmid_front)
  obtain ⟨hwF, hsF_pos, hFeq, hPle⟩ := inscribedFacetNormal_props P h0 F
  set wF := inscribedFacetNormal P h0 F
  set sF := inscribedFacetSupport P h0 F
  have hsF_ge : Real.cos ε ≤ sF := hsupp.trans (minInscribedSupport_le_facet P hd1 h0 F)
  have hu_le : ⟪wF, e.1.1⟫ ≤ sF := hPle e.1.1 e.1.2.1
  have hv_le : ⟪wF, e.2.1⟫ ≤ sF := hPle e.2.1 e.2.2.1
  have hmid_eq : (1 / 2 : ℝ) * ⟪wF, e.1.1⟫ + (1 / 2 : ℝ) * ⟪wF, e.2.1⟫ = sF := by
    have hm := hFeq mid hmid_F
    dsimp [mid] at hm
    rwa [inner_add_right, inner_smul_right, inner_smul_right] at hm
  have hu_eq : ⟪wF, e.1.1⟫ = sF := by linarith
  have hv_eq : ⟪wF, e.2.1⟫ = sF := by linarith
  have hrad_vert : ∀ v : P.Vertex, ⟪wF, v.1⟫ = sF → ‖v.1 - sF • wF‖ ≤ Real.sin ε :=
    fun v hvin ↦ by
      have hsq : ‖v.1 - sF • wF‖ ^ 2 ≤ Real.sin ε ^ 2 := by
        rw [norm_sub_sq_real, hSphere v, norm_smul, Real.norm_eq_abs, abs_of_pos hsF_pos, hwF,
          mul_one, inner_smul_right, real_inner_comm wF v.1, hvin]
        have hcos_sq : Real.cos ε ^ 2 ≤ sF ^ 2 := pow_le_pow_left₀ hcos_pos.le hsF_ge 2
        linarith [Real.sin_sq_add_cos_sq ε]
      exact (sq_le_sq₀ (norm_nonneg _) hsin_nn).mp hsq
  calc ‖e.1.1 - e.2.1‖
      = ‖(e.1.1 - sF • wF) - (e.2.1 - sF • wF)‖ := by congr 1; abel
    _ ≤ ‖e.1.1 - sF • wF‖ + ‖e.2.1 - sF • wF‖ := norm_sub_le _ _
    _ ≤ Real.sin ε + Real.sin ε := add_le_add (hrad_vert e.1 hu_eq) (hrad_vert e.2 hv_eq)
    _ = 2 * Real.sin ε := (two_mul _).symm

-- tier: T1
theorem sphericalVoronoiRadius_le_boundaryVoronoiRadius_div {d : ℕ} (P : ConvexPolytope d)
    (hd : 3 ≤ d) {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {r_in R_out ρ : ℝ}
    (hr : 0 < r_in) (hrR : r_in ≤ R_out)
    (h_in : Metric.closedBall p₀ r_in ⊆ P.carrier)
    (h_out : P.carrier ⊆ Metric.closedBall p₀ R_out) (hρ : 0 < ρ) :
    sphericalVoronoiRadius P hd hp₀ hρ ≤
      (ρ / r_in) * boundaryVoronoiRadius P (by omega) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  refine sphericalVoronoiRadius_le_of_forall P hd hp₀ hρ fun u ↦ ?_
  let projS := boundaryRoundSphereHomeomorphDim P hd1 hp₀ hρ
  let x : BoundaryPoint P := projS.symm u
  have hxu : projS x = u := projS.apply_symm_apply u
  obtain ⟨v, hv⟩ := exists_vertex_dist_eq_nearestVertexDist P hd1 x
  have hv_le : dist (vertexBoundaryPoint P hd1 v) x ≤ boundaryVoronoiRadius P hd1 := by
    rw [hv]
    exact nearestVertexDist_le_boundaryVoronoiRadius P hd1 x
  have hbi := (lem_radial_bilipschitz_roundSphere_dim P hd2 hp₀ hr hrR h_in h_out hρ
    (vertexBoundaryPoint P hd1 v) x).1
  refine ⟨v, ?_⟩
  rw [projectedSphereVertex, ← hxu]
  have hdiv : dist (projS (vertexBoundaryPoint P hd1 v)) (projS x) ≤
      dist (vertexBoundaryPoint P hd1 v) x / (r_in / ρ) :=
    (le_div_iff₀' (div_pos hr hρ)).mpr hbi
  calc dist (projS (vertexBoundaryPoint P hd1 v)) (projS x)
      ≤ boundaryVoronoiRadius P hd1 / (r_in / ρ) :=
        hdiv.trans (div_le_div_of_nonneg_right hv_le (div_pos hr hρ).le)
    _ = (ρ / r_in) * boundaryVoronoiRadius P hd1 := by field_simp [hr.ne', hρ.ne']

/-- **Asymptotic Non-Vacuity on Quasi-Uniform Spherical $\varepsilon_n$-Net Hulls**
(`cor:graph-multiplicative-rough-cd`(3), V7 L2088–2090):
along any sequence `P : ℕ → ConvexPolytope d` (`3 ≤ d`) of simplicial unit-sphere
$\varepsilon_n$-net polytopes (`∀ n v, ‖v.1‖ = 1`, `0 < ε n`, `ε n → 0`) with uniformly bounded
stretch `boundaryStretchFactor (P n) ≤ ς_max` and edge aspect
`maxEdgeLength (P n) / minEdgeLength (P n) ≤ κ_max`, eventually (`∀ᶠ n in atTop`)
$(0 : \mathbb{R}^d) \in \operatorname{int}(P_n)$ with $r_{\mathrm{in}, n} := \cos\varepsilon_n > 0$
and $$\Lambda_G^S(P_n) \cdot h_{G, 0}^S(P_n) < \Delta(P_n).$$ -/
theorem pos_graph_asymptotic_nonvacuity_epsNet {d : ℕ} (hd : 3 ≤ d)
    (P : ℕ → ConvexPolytope d) (hSimp : ∀ n, IsSimplicialPolytope (P n))
    (hSphere : ∀ n (v : (P n).Vertex), ‖v.1‖ = 1)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_tend : Tendsto ε atTop (𝓝 0))
    (hNet : ∀ n (u : RoundSphere (d - 1) 0 1),
      ∃ v : (P n).Vertex,
        dist u (RoundSphere.ofSphere ⟨(eucSuccEquiv d (by omega)).symm v.1, by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hSphere n v]⟩) ≤ ε n)
    {ς_max κ_max : ℝ} (hς_bdd : ∀ n, boundaryStretchFactor (P n) ≤ ς_max)
    (hκ_bdd : ∀ n, maxEdgeLength (P n) / minEdgeLength (P n) ≤ κ_max) :
    ∀ᶠ n in atTop, ∃ h0 : (0 : Euc d) ∈ interior (P n).carrier,
      0 < Real.cos (ε n) ∧
      Metric.closedBall (0 : Euc d) (Real.cos (ε n)) ⊆ (P n).carrier ∧
      (P n).carrier ⊆ Metric.closedBall (0 : Euc d) 1 ∧
      posGraphLambdaScale (P n) (Real.cos (ε n)) 1 *
        posGraphWeakScale (P n) hd h0 (Real.cos (ε n)) 1 one_pos < ((P n).combDiam : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hς_ge1 : 1 ≤ ς_max := (one_le_boundaryStretchFactor (P 0) hd2).trans (hς_bdd 0)
  have hκ_ge1 : 1 ≤ κ_max := by
    have hl0 : 0 < minEdgeLength (P 0) := minEdgeLength_pos (P 0) hd1
    have hle := minEdgeLength_le_maxEdgeLength (P 0) hd1
    exact ((one_le_div hl0).mpr hle).trans (hκ_bdd 0)
  set B_const : ℝ := 64 * ς_max ^ 2 * κ_max ^ 2
  have hB_pos : 0 < B_const := by dsimp [B_const]; positivity
  set δ_target : ℝ := min (Real.pi / 3) (1 / (4 * (B_const + 1)))
  have hδ_pos : 0 < δ_target := lt_min (by positivity) (by positivity)
  filter_upwards [hε_tend.eventually (gt_mem_nhds hδ_pos)] with n hε_lt
  have hε_pi3 : ε n < Real.pi / 3 := hε_lt.trans_le (min_le_left _ _)
  have hε_small : ε n < 1 / (4 * (B_const + 1)) := hε_lt.trans_le (min_le_right _ _)
  have hε_pi2 : ε n < Real.pi / 2 := hε_pi3.trans (by linarith [Real.pi_pos])
  obtain ⟨h0, hsub1, hcos_supp, _, hsin_le⟩ :=
    sphericalEpsNet_inball_and_voronoiRadius hd2 (P n) (hSphere n) (hε_pos n) hε_pi2 (hNet n)
  have hcos_half : 1 / 2 < Real.cos (ε n) := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi (hε_pos n).le (by linarith [Real.pi_pos]) hε_pi3
  have hcos_pos : 0 < Real.cos (ε n) := by linarith
  have hcos_le1 : Real.cos (ε n) ≤ 1 := Real.cos_le_one (ε n)
  have hin_sub : Metric.closedBall (0 : Euc d) (Real.cos (ε n)) ⊆ (P n).carrier :=
    (Metric.closedBall_subset_closedBall hcos_supp).trans
      (closedBall_minInscribedSupport_subset (P n) hd1 h0).1
  refine ⟨h0, hcos_pos, hin_sub, hsub1, ?_⟩
  set r_in := Real.cos (ε n)
  have hlmin_pos : 0 < minEdgeLength (P n) := minEdgeLength_pos (P n) hd1
  have hlmax_pos : 0 < maxEdgeLength (P n) := maxEdgeLength_pos (P n) hd1
  -- Upper bound `Λ_G^S * h_{G, 0}^S ≤ B_const`:
  have hR_jung : boundaryVoronoiRadius (P n) hd1 ≤ maxEdgeLength (P n) / Real.sqrt 2 := by
    obtain ⟨h1, h2⟩ := lem_jung_voronoi_radius_simplicial (P n) hd2 (hSimp n)
    exact h1.trans h2
  have hRS_le : sphericalVoronoiRadius (P n) hd h0 one_pos ≤
      maxEdgeLength (P n) / (Real.sqrt 2 * r_in) := by
    have h1 := sphericalVoronoiRadius_le_boundaryVoronoiRadius_div (P n) hd h0 hcos_pos hcos_le1
      hin_sub hsub1 one_pos
    calc sphericalVoronoiRadius (P n) hd h0 one_pos
        ≤ (1 / r_in) * (maxEdgeLength (P n) / Real.sqrt 2) :=
          h1.trans (mul_le_mul_of_nonneg_left hR_jung (by positivity))
      _ = maxEdgeLength (P n) / (Real.sqrt 2 * r_in) := by ring
  have hlhs_le : posGraphLambdaScale (P n) r_in 1 *
      posGraphWeakScale (P n) hd h0 r_in 1 one_pos ≤ B_const := by
    have hς_nn : 0 ≤ boundaryStretchFactor (P n) :=
      zero_le_one.trans (one_le_boundaryStretchFactor (P n) hd2)
    have hprod_le : posGraphLambdaScale (P n) r_in 1 *
        posGraphWeakScale (P n) hd h0 r_in 1 one_pos ≤
        (4 / (Real.sqrt 2 * r_in ^ 4)) * boundaryStretchFactor (P n) ^ 2 *
          (maxEdgeLength (P n) / minEdgeLength (P n)) ^ 2 := by
      unfold posGraphLambdaScale posGraphWeakScale
      have hstep : 4 * boundaryStretchFactor (P n) * (1 ^ 2 / (1 * r_in)) *
          sphericalVoronoiRadius (P n) hd h0 one_pos / minEdgeLength (P n) ≤
          4 * boundaryStretchFactor (P n) * (1 ^ 2 / (1 * r_in)) *
            (maxEdgeLength (P n) / (Real.sqrt 2 * r_in)) / minEdgeLength (P n) := by
        refine div_le_div_of_nonneg_right ?_ hlmin_pos.le
        exact mul_le_mul_of_nonneg_left hRS_le (by positivity)
      have hΛ_nn : 0 ≤ maxEdgeLength (P n) / minEdgeLength (P n) *
          boundaryStretchFactor (P n) * (1 / r_in) ^ 2 := by positivity
      refine (mul_le_mul_of_nonneg_left hstep hΛ_nn).trans_eq ?_
      field_simp [hcos_pos.ne', hlmin_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
    have hrin4 : (1 / 16 : ℝ) ≤ r_in ^ 4 := by
      have h1 : (1 / 2 : ℝ) ^ 4 ≤ r_in ^ 4 := pow_le_pow_left₀ (by norm_num) hcos_half.le 4
      linarith [show (1 / 2 : ℝ) ^ 4 = 1 / 16 by norm_num]
    have hsqrt2_ge1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt one_le_two
    have hcoef_le : 4 / (Real.sqrt 2 * r_in ^ 4) ≤ 64 := by
      rw [div_le_iff₀ (by positivity)]
      have hp : (1 : ℝ) * (1 / 16) ≤ Real.sqrt 2 * r_in ^ 4 :=
        mul_le_mul hsqrt2_ge1 hrin4 (by norm_num) (by positivity)
      linarith
    have hsq_ς : boundaryStretchFactor (P n) ^ 2 ≤ ς_max ^ 2 :=
      pow_le_pow_left₀ hς_nn (hς_bdd n) 2
    have hsq_κ : (maxEdgeLength (P n) / minEdgeLength (P n)) ^ 2 ≤ κ_max ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hκ_bdd n) 2
    calc posGraphLambdaScale (P n) r_in 1 * posGraphWeakScale (P n) hd h0 r_in 1 one_pos
        ≤ (4 / (Real.sqrt 2 * r_in ^ 4)) * boundaryStretchFactor (P n) ^ 2 *
            (maxEdgeLength (P n) / minEdgeLength (P n)) ^ 2 := hprod_le
      _ ≤ 64 * ς_max ^ 2 * κ_max ^ 2 := by
          have hm1 := mul_le_mul hcoef_le hsq_ς (sq_nonneg _) (by norm_num)
          exact mul_le_mul hm1 hsq_κ (sq_nonneg _) (by positivity)
      _ = B_const := rfl
  -- Lower bound `B_const < (P n).combDiam`:
  have hlmax_le : maxEdgeLength (P n) ≤ 2 * ε n :=
    (sphericalEpsNet_maxEdgeLength_le_two_sin (P n) hd2 (hSphere n) (hε_pos n) hε_pi2
      h0 hcos_supp).trans (by linarith [hsin_le])
  have hRS_le_eps : sphericalVoronoiRadius (P n) hd h0 one_pos ≤ ε n := by
    refine sphericalVoronoiRadius_le_of_forall (P n) hd h0 one_pos fun u ↦ ?_
    let e1 := radialEucSuccEquiv d hd1
    let e2 := eucSuccEquiv d hd1
    let u_euc : RoundSphere (d - 1) 0 1 :=
      RoundSphere.ofSphere ⟨e2.symm (e1 u.val), by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
        simpa [sphereCenterDim] using u.norm_val_sub_center⟩
    obtain ⟨v, hv_dist⟩ := hNet n u_euc
    refine ⟨v, ?_⟩
    have heq_dist : dist (projectedSphereVertex (P n) hd1 h0 one_pos v) u =
        dist u_euc (RoundSphere.ofSphere ⟨e2.symm v.1, by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hSphere n v]⟩) := by
      rw [dist_comm _ u, RoundSphere.dist_eq_mul_angle one_pos,
        RoundSphere.dist_eq_mul_angle one_pos, one_mul, one_mul]
      have hpv := boundaryRoundSphereHomeomorphDim_val (P n) hd1 h0 one_pos
        (vertexBoundaryPoint (P n) hd1 v)
      change InnerProductGeometry.angle (u.val - e1.symm 0)
          ((projectedSphereVertex (P n) hd1 h0 one_pos v).val - e1.symm 0) =
        InnerProductGeometry.angle (e2.symm (e1 u.val) - 0) (e2.symm v.1 - 0)
      simp only [map_zero, sub_zero]
      have hang1 : InnerProductGeometry.angle u.val
          (projectedSphereVertex (P n) hd1 h0 one_pos v).val =
          InnerProductGeometry.angle (e1 u.val)
            (e1 (projectedSphereVertex (P n) hd1 h0 one_pos v).val) := by
        rw [InnerProductGeometry.angle, InnerProductGeometry.angle,
          e1.inner_map_map, e1.norm_map, e1.norm_map]
      have hang2 : InnerProductGeometry.angle (e2.symm (e1 u.val)) (e2.symm v.1) =
          InnerProductGeometry.angle (e1 u.val) v.1 := by
        rw [InnerProductGeometry.angle, InnerProductGeometry.angle,
          e2.symm.inner_map_map, e2.symm.norm_map, e2.symm.norm_map]
      rw [hang1, hang2]
      change InnerProductGeometry.angle (e1 u.val)
        (e1 (boundaryRoundSphereHomeomorphDim (P n) hd1 h0 one_pos
          (vertexBoundaryPoint (P n) hd1 v)).val) = _
      have hvbp : (vertexBoundaryPoint (P n) hd1 v).val = v.1 := rfl
      rw [hpv, radialProj, zero_add, sub_zero, hvbp, hSphere n v, div_one, one_smul]
    rwa [heq_dist]
  have hDS_ge : Real.pi - ε n ≤ sphericalVertexDiam (P n) hd h0 one_pos := by
    have h1 := (lem_spherical_jung_voronoi_radius (P n) hd h0 one_pos).2.2.1.1
    linarith [hRS_le_eps]
  obtain ⟨p_max, -, hp_max⟩ := Finset.exists_max_image
    (Finset.univ : Finset ((sphericalVoronoiDiscretization (P n) hd h0 one_pos).NetCarrier ×
      (sphericalVoronoiDiscretization (P n) hd h0 one_pos).NetCarrier))
    (fun q ↦ dist q.1 q.2) Finset.univ_nonempty
  have hDS_le_pair : sphericalVertexDiam (P n) hd h0 one_pos ≤ dist p_max.1 p_max.2 :=
    Metric.diam_le_of_forall_dist_le dist_nonneg fun a _ b _ ↦ hp_max (a, b) (Finset.mem_univ _)
  set u_a := (vertexEquivSphericalNetCarrier (P n) hd h0 one_pos).symm p_max.1
  set u_b := (vertexEquivSphericalNetCarrier (P n) hd h0 one_pos).symm p_max.2
  have hbi_ab := (vertex_radial_bilipschitz_net (P n) hd h0 hcos_pos hcos_le1
    hin_sub hsub1 one_pos p_max.1 p_max.2).1
  have hpath_ge : r_in * (Real.pi - ε n) ≤ maxEdgeLength (P n) * ((P n).combDiam : ℝ) := by
    have hd_comb : ((P n).oneSkeleton.dist u_a u_b : ℝ) ≤ ((P n).combDiam : ℝ) := by
      exact_mod_cast SimpleGraph.dist_le_diam
        ((P n).oneSkeleton.connected_iff_ediam_ne_top.mp (P n).oneSkeleton_connected)
    calc r_in * (Real.pi - ε n)
        ≤ (r_in / 1) * dist p_max.1 p_max.2 := by
          rw [div_one]
          exact mul_le_mul_of_nonneg_left (hDS_ge.trans hDS_le_pair) hcos_pos.le
      _ ≤ dist (vertexBoundaryPoint (P n) hd1 u_a) (vertexBoundaryPoint (P n) hd1 u_b) := hbi_ab
      _ ≤ euclideanSkeletonPathDist (P n) u_a u_b :=
          boundaryDist_le_euclideanSkeletonPathDist (P n) hd2 u_a u_b
      _ ≤ maxEdgeLength (P n) * ((P n).oneSkeleton.dist u_a u_b : ℝ) :=
          (combDist_sandwich_euclideanSkeletonPathDist (P n) hd1 u_a u_b).2
      _ ≤ maxEdgeLength (P n) * ((P n).combDiam : ℝ) :=
          mul_le_mul_of_nonneg_left hd_comb hlmax_pos.le
  have hpi_sub_gt2 : 2 < Real.pi - ε n := by
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    linarith [hε_pi3]
  have hdiam_gt : B_const < ((P n).combDiam : ℝ) := by
    have hnum_gt : 1 < r_in * (Real.pi - ε n) := by
      calc (1 : ℝ) = (1 / 2) * 2 := by norm_num
        _ < r_in * (Real.pi - ε n) :=
          mul_lt_mul'' hcos_half hpi_sub_gt2 (by norm_num) (by norm_num)
    have h2eps_lt : 2 * ε n < 1 / (B_const + 1) := by
      rw [lt_div_iff₀ (by positivity)]
      have h1 : ε n * (4 * (B_const + 1)) < 1 := (lt_div_iff₀ (by positivity)).mp hε_small
      have hε_pos_n : 0 < ε n := hε_pos n
      nlinarith
    have hlmax_lt : maxEdgeLength (P n) < 1 / (B_const + 1) := hlmax_le.trans_lt h2eps_lt
    have hprod_lt : maxEdgeLength (P n) * (B_const + 1) < 1 :=
      (lt_div_iff₀ (by positivity)).mp hlmax_lt
    by_contra hle
    push Not at hle
    have h1 : maxEdgeLength (P n) * ((P n).combDiam : ℝ) ≤
        maxEdgeLength (P n) * (B_const + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hlmax_pos.le
    linarith [hpath_ge, hnum_gt, hprod_lt, h1]
  exact hlhs_le.trans_lt hdiam_gt

/-- **Geodesic Icosahedron Quantitative & $k \ge 3$ Positive-Graph Non-Vacuity**
(`cor:graph-multiplicative-rough-cd`(3), V7 L2088–2090):
on `P_k := geodesicIcosahedron k` (`p₀ = 0`, `ρ = 1`, `r_in := icoInballRadius k`, `R_out = 1`):
1. `0 < icoInballRadius k ≤ 1` and
   `closedBall (0 : Euc 3) (icoInballRadius k) ⊆ P_k.carrier ⊆ closedBall (0 : Euc 3) 1`;
2. for every $k \in \mathbb{N}$,
   $$\Lambda_G^S(I_k) \cdot h_{G, 0}^S(I_k) \le
     \frac{4\,\rho_k^2\,\varsigma_{\partial I_k}(I_k)^2}{\sqrt{3}\,c_k^4};$$
3. for every $k \ge 3$, whenever $\varsigma_{\partial I_k}(I_k) \le 2$ (matching V7 Table 2 where
   $\varsigma_{\partial I_k} \approx 1.23 < 2$),
   $$\Lambda_G^S(I_k) \cdot h_{G, 0}^S(I_k) < 19 < 24 \le 3 \cdot 2^k \le \Delta(I_k);$$
4. for any uniform stretch bound $\varsigma_{\max}$, $\Lambda_G^S(I_k) \cdot h_{G, 0}^S(I_k) <
   \Delta(I_k)$ holds for all sufficiently large $k$ satisfying
   $\varsigma_{\partial I_k}(I_k) \le \varsigma_{\max}$. -/
theorem geodesicIcosahedron_pos_graph_nonvacuity (k : ℕ) :
    let P_k := geodesicIcosahedron k
    let c_k := icoInballRadius k
    let h0 : (0 : Euc 3) ∈ interior P_k.carrier := (geodesicIcosahedron_structure k).2.1
    0 < c_k ∧
    c_k ≤ 1 ∧
    Metric.closedBall (0 : Euc 3) c_k ⊆ P_k.carrier ∧
    P_k.carrier ⊆ Metric.closedBall (0 : Euc 3) 1 ∧
    posGraphLambdaScale P_k c_k 1 *
        posGraphWeakScale P_k (by decide) h0 c_k 1 one_pos ≤
      4 * icoRho k ^ 2 * boundaryStretchFactor P_k ^ 2 / (Real.sqrt 3 * c_k ^ 4) ∧
    (3 ≤ k → boundaryStretchFactor P_k ≤ 2 →
      posGraphLambdaScale P_k c_k 1 *
          posGraphWeakScale P_k (by decide) h0 c_k 1 one_pos <
        (P_k.combDiam : ℝ)) ∧
    (3 ≤ k → ∀ {ς_max : ℝ}, boundaryStretchFactor P_k ≤ ς_max →
      5 * ς_max ^ 2 < 3 * (2 : ℝ) ^ k →
      posGraphLambdaScale P_k c_k 1 *
          posGraphWeakScale P_k (by decide) h0 c_k 1 one_pos <
        (P_k.combDiam : ℝ)) := by
  dsimp only
  set P_k := geodesicIcosahedron k
  set c_k := icoInballRadius k
  set h0 : (0 : Euc 3) ∈ interior P_k.carrier := (geodesicIcosahedron_structure k).2.1
  obtain ⟨_, _, hsub1, _, _, _, _, _, _, _, hmin_e, hmax_e, hR_bd, hsupp_d⟩ :=
    geodesicIcosahedron_structure k
  obtain ⟨hs_pos, hs_le_S, hS_lt, _, _, hrho_lt⟩ := icoRec_lyapunov_bounds k
  have hS_pos : 0 < icoSMax k := hs_pos.trans_le hs_le_S
  have hRS_pos : 0 < sphericalVoronoiRadius P_k (by decide) h0 one_pos :=
    sphericalVoronoiRadius_pos P_k (by decide) h0 one_pos
  have hck_pos : 0 < c_k := by
    dsimp [c_k, icoInballRadius]
    refine Real.sqrt_pos.mpr ?_
    have hsq := pow_lt_pow_left₀ hS_lt (hs_pos.le.trans hs_le_S) (by decide : 2 ≠ 0)
    linarith
  have hck_le1 : c_k ≤ 1 := by
    dsimp [c_k, icoInballRadius]
    exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (icoSMax k)])
  have hin_sub : Metric.closedBall (0 : Euc 3) c_k ⊆ P_k.carrier :=
    (Metric.closedBall_subset_closedBall (hsupp_d h0).1).trans
      (closedBall_minInscribedSupport_subset P_k (by decide) h0).1
  have hlmin_pos : 0 < minEdgeLength P_k := minEdgeLength_pos P_k (by decide)
  have hRS_le : sphericalVoronoiRadius P_k (by decide) h0 one_pos ≤
      2 * icoSMax k / (Real.sqrt 3 * c_k) := by
    have h1 := sphericalVoronoiRadius_le_boundaryVoronoiRadius_div P_k (by decide) h0 hck_pos
      hck_le1 hin_sub hsub1 one_pos
    calc sphericalVoronoiRadius P_k (by decide) h0 one_pos
        ≤ (1 / c_k) * (2 * icoSMax k / Real.sqrt 3) :=
          h1.trans (mul_le_mul_of_nonneg_left hR_bd (by positivity))
      _ = 2 * icoSMax k / (Real.sqrt 3 * c_k) := by ring
  have hRS_div_lmin : sphericalVoronoiRadius P_k (by decide) h0 one_pos / minEdgeLength P_k ≤
      icoRho k / (Real.sqrt 3 * c_k) := by
    calc sphericalVoronoiRadius P_k (by decide) h0 one_pos / minEdgeLength P_k
        ≤ (2 * icoSMax k / (Real.sqrt 3 * c_k)) / minEdgeLength P_k :=
          div_le_div_of_nonneg_right hRS_le hlmin_pos.le
      _ ≤ (2 * icoSMax k / (Real.sqrt 3 * c_k)) / (2 * icoSMin k) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hmin_e
      _ = icoRho k / (Real.sqrt 3 * c_k) := by
          dsimp [icoRho]
          field_simp [hs_pos.ne', hck_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
  have hrat_le : maxEdgeLength P_k / minEdgeLength P_k ≤ icoRho k :=
    (lem_geodesic_icosahedron_acuteness k).2.2.2.2.2.2.2.1
  have hς_nn : 0 ≤ boundaryStretchFactor P_k :=
    zero_le_one.trans (one_le_boundaryStretchFactor P_k (by decide))
  have hprod_le : posGraphLambdaScale P_k c_k 1 *
      posGraphWeakScale P_k (by decide) h0 c_k 1 one_pos ≤
      4 * icoRho k ^ 2 * boundaryStretchFactor P_k ^ 2 / (Real.sqrt 3 * c_k ^ 4) := by
    unfold posGraphLambdaScale posGraphWeakScale
    have hΛ_le : maxEdgeLength P_k / minEdgeLength P_k * boundaryStretchFactor P_k *
        (1 / c_k) ^ 2 ≤ icoRho k * boundaryStretchFactor P_k * (1 / c_k) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrat_le hς_nn) (by positivity)
    have hh_le : 4 * boundaryStretchFactor P_k * (1 ^ 2 / (1 * c_k)) *
        sphericalVoronoiRadius P_k (by decide) h0 one_pos / minEdgeLength P_k ≤
        4 * boundaryStretchFactor P_k * (1 ^ 2 / (1 * c_k)) *
          (icoRho k / (Real.sqrt 3 * c_k)) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hRS_div_lmin (by positivity)
    calc (maxEdgeLength P_k / minEdgeLength P_k * boundaryStretchFactor P_k * (1 / c_k) ^ 2) *
          (4 * boundaryStretchFactor P_k * (1 ^ 2 / (1 * c_k)) *
            sphericalVoronoiRadius P_k (by decide) h0 one_pos / minEdgeLength P_k)
        ≤ (icoRho k * boundaryStretchFactor P_k * (1 / c_k) ^ 2) *
            (4 * boundaryStretchFactor P_k * (1 ^ 2 / (1 * c_k)) *
              (icoRho k / (Real.sqrt 3 * c_k))) :=
          mul_le_mul hΛ_le hh_le (by positivity)
            (mul_nonneg (mul_nonneg (div_nonneg (hs_pos.trans_le hs_le_S).le hs_pos.le) hς_nn)
              (by positivity))
      _ = 4 * icoRho k ^ 2 * boundaryStretchFactor P_k ^ 2 / (Real.sqrt 3 * c_k ^ 4) := by
          field_simp [hck_pos.ne', (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
  -- Helper for `3 ≤ k`: `4 * icoRho k ^ 2 / (√3 * c_k ^ 4) < 19 / 4`:
  have hcoef_k3 : 3 ≤ k → 4 * icoRho k ^ 2 / (Real.sqrt 3 * c_k ^ 4) < 19 / 4 := fun hk3 ↦ by
    have hS_dyad : icoSMax k ≤ 31 / 200 := by
      have hd_le := icoSMax_le_dyadic k
      have hpow : (2 : ℝ)⁻¹ ^ k ≤ (2 : ℝ)⁻¹ ^ 3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk3
      calc icoSMax k ≤ (31 / 25 : ℝ) * (2 : ℝ)⁻¹ ^ k := hd_le
        _ ≤ (31 / 25 : ℝ) * (2 : ℝ)⁻¹ ^ 3 := mul_le_mul_of_nonneg_left hpow (by norm_num)
        _ = 31 / 200 := by norm_num
    have hck_sq : 29 / 30 ≤ c_k ^ 2 := by
      have hS_sq : icoSMax k ^ 2 ≤ (31 / 200 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (hs_pos.le.trans hs_le_S) hS_dyad 2
      have hrad_nn : 0 ≤ 1 - (4 / 3 : ℝ) * icoSMax k ^ 2 := by linarith
      dsimp [c_k, icoInballRadius]
      rw [Real.sq_sqrt hrad_nn]
      linarith
    have hck4 : (9 / 10 : ℝ) ≤ c_k ^ 4 := by
      have hsq := pow_le_pow_left₀ (by norm_num) hck_sq 2
      linarith [show (c_k ^ 2) ^ 2 = c_k ^ 4 by ring]
    have hsq3 : (17 / 10 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 10)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hden_gt : (153 / 100 : ℝ) < Real.sqrt 3 * c_k ^ 4 := by
      calc (153 / 100 : ℝ) = (17 / 10) * (9 / 10) := by norm_num
        _ < Real.sqrt 3 * c_k ^ 4 :=
          mul_lt_mul hsq3 hck4 (by norm_num) (Real.sqrt_nonneg 3)
    have hrho_sq : icoRho k ^ 2 < (4 / 3 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hrho_lt (div_nonneg (hs_pos.le.trans hs_le_S) hs_pos.le) (by decide : 2 ≠ 0)
    rw [div_lt_iff₀ (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (pow_pos hck_pos 4))]
    nlinarith
  have hcomb_ge : (3 * (2 : ℝ) ^ k) ≤ (P_k.combDiam : ℝ) := by
    exact_mod_cast geodesicIcosahedron_combDiam_ge k
  refine ⟨hck_pos, hck_le1, hin_sub, hsub1, hprod_le, ?_, ?_⟩
  · intro hk3 hς2
    have hc := hcoef_k3 hk3
    have hς_sq : boundaryStretchFactor P_k ^ 2 ≤ 4 := by
      have := pow_le_pow_left₀ hς_nn hς2 2
      linarith
    have hlhs_lt19 : posGraphLambdaScale P_k c_k 1 *
        posGraphWeakScale P_k (by decide) h0 c_k 1 one_pos < 19 := by
      have hrew : 4 * icoRho k ^ 2 * boundaryStretchFactor P_k ^ 2 / (Real.sqrt 3 * c_k ^ 4) =
          (4 * icoRho k ^ 2 / (Real.sqrt 3 * c_k ^ 4)) * boundaryStretchFactor P_k ^ 2 := by ring
      have hς_pos : 0 < boundaryStretchFactor P_k ^ 2 :=
        sq_pos_of_pos (zero_lt_one.trans_le (one_le_boundaryStretchFactor P_k (by decide)))
      have hstrict : (4 * icoRho k ^ 2 / (Real.sqrt 3 * c_k ^ 4)) *
          boundaryStretchFactor P_k ^ 2 < (19 / 4 : ℝ) * boundaryStretchFactor P_k ^ 2 :=
        mul_lt_mul_of_pos_right hc hς_pos
      have hle4 : (19 / 4 : ℝ) * boundaryStretchFactor P_k ^ 2 ≤ 19 := by linarith [hς_sq]
      linarith [hprod_le, hrew]
    have h24 : (24 : ℝ) ≤ 3 * (2 : ℝ) ^ k := by
      have hp : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ one_le_two hk3
      linarith [show (3 : ℝ) * 2 ^ 3 = 24 by norm_num]
    linarith
  · intro hk3 ς_max hς_le h5
    have hc := hcoef_k3 hk3
    have hς_max_pos : 0 < ς_max :=
      (zero_lt_one.trans_le (one_le_boundaryStretchFactor P_k (by decide))).trans_le hς_le
    have hς_sq : boundaryStretchFactor P_k ^ 2 ≤ ς_max ^ 2 :=
      pow_le_pow_left₀ hς_nn hς_le 2
    have hrew : 4 * icoRho k ^ 2 * boundaryStretchFactor P_k ^ 2 / (Real.sqrt 3 * c_k ^ 4) =
        (4 * icoRho k ^ 2 / (Real.sqrt 3 * c_k ^ 4)) * boundaryStretchFactor P_k ^ 2 := by ring
    have hlt5 : (4 * icoRho k ^ 2 / (Real.sqrt 3 * c_k ^ 4)) *
        boundaryStretchFactor P_k ^ 2 < 5 * ς_max ^ 2 := by
      calc (4 * icoRho k ^ 2 / (Real.sqrt 3 * c_k ^ 4)) * boundaryStretchFactor P_k ^ 2
          ≤ (19 / 4 : ℝ) * ς_max ^ 2 :=
            mul_le_mul hc.le hς_sq (sq_nonneg _) (by norm_num)
        _ < 5 * ς_max ^ 2 := mul_lt_mul_of_pos_right (by norm_num) (sq_pos_of_pos hς_max_pos)
    linarith [hprod_le, hrew, hcomb_ge]

/-- **V7 Corollary 25 (`cor_graph_multiplicative_rough_cd_v7`, `cor:graph-multiplicative-rough-cd`,
Parts 1–3, `AlexandrovSpectralPolytopes-V7-2026.tex` L2043–2090)**:
let $P \subset \mathbb{R}^d$ ($d \ge 3$) be a full-dimensional compact convex $d$-polytope with
edge-length bounds $\ell_{\min} = \text{`minEdgeLength P`}$,
$\ell_{\max} = \text{`maxEdgeLength P`}$, boundary stretch factor
$\varsigma_{\partial P}(P) = \text{`boundaryStretchFactor P`}$, and boundary Voronoi radius
$R_{\partial P}(P) = \text{`boundaryVoronoiRadius P`}$.
- **Parts (1)–(2)** (`cor_graph_multiplicative_rough_cd`): $K = 0$ multiplicative-additive rough
  curvature transfer to $(V, d_G^{\mathrm{path}}, m_V)$ and $(V, d_G, m_V)$.
- **Part (3) (Strictly Positive Rough Ricci Curvature Transfer)**: for every interior center
  $p_0 \in \operatorname{int}(P)$, $0 < r_{\mathrm{in}} \le R_{\mathrm{out}}$ with
  $\overline{B}(p_0, r_{\mathrm{in}}) \subseteq P \subseteq \overline{B}(p_0, R_{\mathrm{out}})$,
  and $\rho > 0$, pulling $m_V^S$ back to $V$ transfers `MainTheorem B(5)`
  (`thm_calibrated_rough_curvature_v7`) via `lem_radial_bilipschitz` and
  `lem_bilipschitz_rough_cd_transfer` to:
  1. $(V, d_{\partial P}, m_V^S)$ (`sphericalBoundaryVertexMMS`): weak and strong
     $(\Lambda_{\partial}^S, h_{\partial, \bullet}^S)\text{-}\mathsf{CD}(K_{\mathrm{path}}^S,
     d - 1)$ with $\Lambda_{\partial}^S = (R_{\mathrm{out}} / r_{\mathrm{in}})^2$,
     $K_{\mathrm{path}}^S = (d - 2) / r_{\mathrm{in}}^2 > 0$,
     $h_{\partial, 0}^S = 4 (R_{\mathrm{out}}^2 / (\rho\,r_{\mathrm{in}})) R_S$, and
     $h_{\partial, s}^S = (R_{\mathrm{out}}^2 / (\rho\,r_{\mathrm{in}})) \sqrt{8\pi\rho R_S}$;
  2. $(V, d_G^{\mathrm{path}}, m_V^S)$ (`sphericalSkeletonPathVertexMMS`): weak and strong
     $(\Lambda_{\mathrm{path}}^S, h_{\mathrm{path}, \bullet}^S)\text{-}\mathsf{CD}(
     K_{\mathrm{path}}^S, d - 1)$ with
     $\Lambda_{\mathrm{path}}^S = \varsigma_{\partial P}(P)\,(R_{\mathrm{out}} /
     r_{\mathrm{in}})^2$,
     $h_{\mathrm{path}, 0}^S = 4\,\varsigma_{\partial P}(P)
     (R_{\mathrm{out}}^2 / (\rho\,r_{\mathrm{in}})) R_S$, and
     $h_{\mathrm{path}, s}^S = \varsigma_{\partial P}(P)
     (R_{\mathrm{out}}^2 / (\rho\,r_{\mathrm{in}})) \sqrt{8\pi\rho R_S}$;
  3. $(V, d_G, m_V^S)$ (`sphericalCombSkeletonVertexMMS`): weak and strong
     $(\Lambda_G^S, h_{G, \bullet}^S)\text{-}\mathsf{CD}(K_G^S, d - 1)$ with
     $\Lambda_G^S = (\ell_{\max} / \ell_{\min})\,\varsigma_{\partial P}(P)\,
     (R_{\mathrm{out}} / r_{\mathrm{in}})^2$,
     $K_G^S = (d - 2)\,\ell_{\max}^2 / r_{\mathrm{in}}^2 > 0$,
     $h_{G, 0}^S = 4\,\varsigma_{\partial P}(P)
     (R_{\mathrm{out}}^2 / (\rho\,r_{\mathrm{in}})) R_S / \ell_{\min}$, and
     $h_{G, s}^S = \varsigma_{\partial P}(P)
     (R_{\mathrm{out}}^2 / (\rho\,r_{\mathrm{in}})) \sqrt{8\pi\rho R_S} / \ell_{\min}$;
  4. **Strict combinatorial rough Bonnet–Myers bound**:
     $$\Delta(P) < \Lambda_G^S\!\left(\pi\sqrt{\frac{d - 2}{K_G^S}} + h_{G, 0}^S\right)
       = \Lambda_G^S\!\left(\frac{\pi\,r_{\mathrm{in}}}{\ell_{\max}} + h_{G, 0}^S\right),$$
     together with the exact non-vacuity characterization
     $\Lambda_G^S \cdot h_{G, 0}^S < \Delta(P)$ (`pos_graph_nonvacuous_iff`). -/
theorem cor_graph_multiplicative_rough_cd_v7 {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) :
    let hd1 : 1 ≤ d := by omega
    let ς := boundaryStretchFactor P
    let R := boundaryVoronoiRadius P hd1
    let h_path := 4 * ς * R
    let Λ_G := graphLambdaScale P
    let h_G := graphAdditiveScale P hd1
    -- Part (1): `K = 0` weighted `1`-skeleton path metric `(V, d_G^{path}, m_V)`
    (RoughLambdaCD (skeletonPathVertexMMS P hd1) ς h_path ((d : ℝ) - 1) ∧
      Metric.diam (skeletonPathVertexMMS P hd1).support =
        Metric.diam (Set.univ : Set (EuclideanSkeletonVertex P)) ∧
      (h_path < Metric.diam (skeletonPathVertexMMS P hd1).support / (4 * ς) ↔
        16 * ς ^ 2 * R < Metric.diam (Set.univ : Set (EuclideanSkeletonVertex P)))) ∧
    -- Part (2): `K = 0` unweighted combinatorial graph metric `(V, d_G, m_V)`
    (RoughLambdaCD (combSkeletonVertexMMS P hd1) Λ_G h_G ((d : ℝ) - 1) ∧
      Metric.diam (combSkeletonVertexMMS P hd1).support = (P.combDiam : ℝ) ∧
      graphCalibratedRatio P hd1 =
        16 * ς ^ 2 * maxEdgeLength P * R / (minEdgeLength P ^ 2 * (P.combDiam : ℝ)) ∧
      0 < graphCalibratedRatio P hd1 ∧
      (graphCalibratedRatio P hd1 < 1 ↔
        h_G < Metric.diam (combSkeletonVertexMMS P hd1).support / (4 * Λ_G)) ∧
      (IsSimplicialPolytope P →
        graphCalibratedRatio P hd1 ≤
          16 * Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ))) * ς ^ 2 *
            (maxEdgeLength P / minEdgeLength P) ^ 2 / (P.combDiam : ℝ))) ∧
    -- Part (3): Strictly positive rough Ricci curvature transfer from `MainTheorem B(5)`
    (∀ {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {r_in R_out ρ : ℝ}
      (hr : 0 < r_in) (hrR : r_in ≤ R_out),
      Metric.closedBall p₀ r_in ⊆ P.carrier →
      P.carrier ⊆ Metric.closedBall p₀ R_out →
      ∀ (hρ : 0 < ρ),
        let R_S := sphericalVoronoiRadius P hd hp₀ hρ
        let h_Ss := Real.sqrt (8 * Real.pi * ρ * R_S)
        let M_bd := sphericalBoundaryVertexMMS P hd hp₀ hρ
        let M_path := sphericalSkeletonPathVertexMMS P hd hp₀ hρ
        let M_comb := sphericalCombSkeletonVertexMMS P hd hp₀ hρ
        let Λ_bd := posBoundaryLambdaScale r_in R_out
        let K_path := posSkeletonPathCurvature d r_in
        let h_bd0 := 4 * (R_out ^ 2 / (ρ * r_in)) * R_S
        let h_bds := (R_out ^ 2 / (ρ * r_in)) * h_Ss
        let Λ_pathS := posSkeletonPathLambdaScale P r_in R_out
        let h_path0S := 4 * ς * (R_out ^ 2 / (ρ * r_in)) * R_S
        let h_pathsS := ς * (R_out ^ 2 / (ρ * r_in)) * h_Ss
        let Λ_GS := posGraphLambdaScale P r_in R_out
        let K_GS := posGraphCurvature P d r_in
        let h_G0S := posGraphWeakScale P hd hp₀ r_in R_out hρ
        let h_GsS := posGraphStrongScale P hd hp₀ r_in R_out hρ
        (0 < K_path ∧ 0 < K_GS) ∧
        (RoughLambdaCDGen M_bd Λ_bd h_bd0 K_path ((d : ℝ) - 1) ∧
          RoughLambdaCDsGen M_bd Λ_bd h_bds K_path ((d : ℝ) - 1)) ∧
        (RoughLambdaCDGen M_path Λ_pathS h_path0S K_path ((d : ℝ) - 1) ∧
          RoughLambdaCDsGen M_path Λ_pathS h_pathsS K_path ((d : ℝ) - 1)) ∧
        (RoughLambdaCDGen M_comb Λ_GS h_G0S K_GS ((d : ℝ) - 1) ∧
          RoughLambdaCDsGen M_comb Λ_GS h_GsS K_GS ((d : ℝ) - 1)) ∧
        ((P.combDiam : ℝ) < Λ_GS * (Real.pi * Real.sqrt (((d : ℝ) - 2) / K_GS) + h_G0S) ∧
          (P.combDiam : ℝ) < Λ_GS * (Real.pi * r_in / maxEdgeLength P + h_G0S)) ∧
        (Λ_GS * h_G0S < (P.combDiam : ℝ) ↔
          R_S < (P.combDiam : ℝ) * ρ * r_in ^ 3 * minEdgeLength P ^ 2 /
            (4 * ς ^ 2 * maxEdgeLength P * R_out ^ 4))) := by
  obtain ⟨hpart1, hpart2⟩ := cor_graph_multiplicative_rough_cd P hd
  refine ⟨hpart1, hpart2, ?_⟩
  intro p₀ hp₀ r_in R_out ρ hr hrR h_in h_out hρ
  dsimp only
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hR : 0 < R_out := hr.trans_le hrR
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 2 := by
    have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hN_gt1 : (1 : ℝ) < (d : ℝ) - 1 := by linarith
  have hN_ge1 : (1 : ℝ) ≤ (d : ℝ) - 1 := hN_gt1.le
  have hς_ge1 : 1 ≤ boundaryStretchFactor P := one_le_boundaryStretchFactor P hd2
  have hς_pos : 0 < boundaryStretchFactor P := zero_lt_one.trans_le hς_ge1
  have hlmin_pos : 0 < minEdgeLength P := minEdgeLength_pos P hd1
  have hlmax_pos : 0 < maxEdgeLength P := maxEdgeLength_pos P hd1
  have hlmin_le_lmax : minEdgeLength P ≤ maxEdgeLength P :=
    minEdgeLength_le_maxEdgeLength P hd1
  -- Extract `MainTheorem B(5)` (`thm_calibrated_rough_curvature_v7`):
  obtain ⟨hKS_pos, hRS_bounds, _, _, _, hWeak_S, _, _, _, hStrong_S, _⟩ :=
    (thm_calibrated_rough_curvature_v7 P hd).2 hp₀ hρ
  set M_S := sphericalVertexMMS P hd hp₀ hρ
  set R_S := sphericalVoronoiRadius P hd hp₀ hρ
  set h_Ss := Real.sqrt (8 * Real.pi * ρ * R_S)
  set K_S := ((d : ℝ) - 2) / ρ ^ 2
  have hsupp_S : M_S.support = Set.univ := support_sphericalVertexMMS_eq_univ P hd hp₀ hρ
  have hh0_nn : 0 ≤ 4 * R_S := by linarith [hRS_bounds.1]
  have hhs_nn : 0 ≤ h_Ss := Real.sqrt_nonneg _
  have hK_pos_pair := posGraphCurvature_pos P hd hr
  -- (3a) Transfer to `(V, d_{∂P}, m_V^S)` (`α_bd = r_in / ρ`, `β_bd = R_out^2 / (ρ * r_in)`):
  set α_bd := r_in / ρ
  set β_bd := R_out ^ 2 / (ρ * r_in)
  have hα_bd_pos : 0 < α_bd := v7_radialBiLipLower_div_pos hr hρ
  have hαβ_bd : α_bd ≤ β_bd := v7_radialBiLipLower_le_upper hr hrR hρ
  let e_bd := sphericalNetEquivBoundaryNet P hd hp₀ hρ
  have hdist_bd : ∀ x₁ x₂ : (sphericalVoronoiDiscretization P hd hp₀ hρ).NetCarrier,
      α_bd * dist x₁ x₂ ≤ dist (e_bd x₁) (e_bd x₂) ∧
        dist (e_bd x₁) (e_bd x₂) ≤ β_bd * dist x₁ x₂ := fun x₁ x₂ ↦ by
    have hbi := vertex_radial_bilipschitz_net P hd hp₀ hr hrR h_in h_out hρ x₁ x₂
    have hv₁ := vertexEquivBoundaryNetCarrier_val P hd1
      ((vertexEquivSphericalNetCarrier P hd hp₀ hρ).symm x₁)
    have hv₂ := vertexEquivBoundaryNetCarrier_val P hd1
      ((vertexEquivSphericalNetCarrier P hd hp₀ hρ).symm x₂)
    change α_bd * dist x₁ x₂ ≤ dist (e_bd x₁).1 (e_bd x₂).1 ∧
      dist (e_bd x₁).1 (e_bd x₂).1 ≤ β_bd * dist x₁ x₂
    dsimp [e_bd, sphericalNetEquivBoundaryNet]
    rwa [hv₁, hv₂]
  have htr_bd_weak := (lem_bilipschitz_rough_cd_transfer M_S
    (sphericalBoundaryVertexMMS P hd hp₀ hρ) hsupp_S e_bd
    (TauCeti.MetricMeasureSpace.reference_ofFinite _)
    hα_bd_pos hαβ_bd hh0_nn hKS_pos.le hN_ge1
    (fun x₁ x₂ ↦ (hdist_bd x₁ x₂).1) (fun x₁ x₂ ↦ (hdist_bd x₁ x₂).2)).1 hWeak_S
  have htr_bd_strong := (lem_bilipschitz_rough_cd_transfer M_S
    (sphericalBoundaryVertexMMS P hd hp₀ hρ) hsupp_S e_bd
    (TauCeti.MetricMeasureSpace.reference_ofFinite _)
    hα_bd_pos hαβ_bd hhs_nn hKS_pos.le hN_ge1
    (fun x₁ x₂ ↦ (hdist_bd x₁ x₂).1) (fun x₁ x₂ ↦ (hdist_bd x₁ x₂).2)).2 hStrong_S
  have hΛ_bd_eq : β_bd / α_bd = posBoundaryLambdaScale r_in R_out :=
    v7_radialBiLipRatio_eq hr hρ
  have hK_bd_eq : K_S / α_bd ^ 2 = posSkeletonPathCurvature d r_in := by
    dsimp [K_S, α_bd, posSkeletonPathCurvature]
    field_simp [hρ.ne', hr.ne']
  have hh_bd0_eq : β_bd * (4 * R_S) = 4 * (R_out ^ 2 / (ρ * r_in)) * R_S := by
    dsimp [β_bd]; ring
  rw [hΛ_bd_eq, hK_bd_eq, hh_bd0_eq] at htr_bd_weak
  rw [hΛ_bd_eq, hK_bd_eq] at htr_bd_strong
  -- (3b) Transfer to `(V, d_G^{path}, m_V^S)` (`α_p = r_in / ρ`,
  -- `β_p = ς * R_out^2 / (ρ * r_in)`):
  set ς := boundaryStretchFactor P
  set β_p := ς * R_out ^ 2 / (ρ * r_in)
  have hαβ_p : α_bd ≤ β_p := by
    calc α_bd ≤ 1 * β_bd := by rw [one_mul]; exact hαβ_bd
      _ ≤ ς * β_bd := mul_le_mul_of_nonneg_right hς_ge1 (by dsimp [β_bd]; positivity)
      _ = β_p := by dsimp [β_bd, β_p]; ring
  let e_path := sphericalNetEquivSkeletonPath P hd hp₀ hρ
  have hdist_path : ∀ x₁ x₂ : (sphericalVoronoiDiscretization P hd hp₀ hρ).NetCarrier,
      α_bd * dist x₁ x₂ ≤ dist (e_path x₁) (e_path x₂) ∧
        dist (e_path x₁) (e_path x₂) ≤ β_p * dist x₁ x₂ := fun x₁ x₂ ↦ by
    obtain ⟨hlo, hhi⟩ := vertex_radial_bilipschitz_net P hd hp₀ hr hrR h_in h_out hρ x₁ x₂
    set u₁ := (vertexEquivSphericalNetCarrier P hd hp₀ hρ).symm x₁
    set u₂ := (vertexEquivSphericalNetCarrier P hd hp₀ hρ).symm x₂
    change α_bd * dist x₁ x₂ ≤ euclideanSkeletonPathDist P u₁ u₂ ∧
      euclideanSkeletonPathDist P u₁ u₂ ≤ β_p * dist x₁ x₂
    refine ⟨hlo.trans (boundaryDist_le_euclideanSkeletonPathDist P hd2 u₁ u₂), ?_⟩
    calc euclideanSkeletonPathDist P u₁ u₂
        ≤ ς * dist (vertexBoundaryPoint P hd1 u₁) (vertexBoundaryPoint P hd1 u₂) :=
          euclideanSkeletonPathDist_le_stretch_mul_boundaryDist P hd2 u₁ u₂
      _ ≤ ς * ((R_out ^ 2 / (ρ * r_in)) * dist x₁ x₂) := mul_le_mul_of_nonneg_left hhi hς_pos.le
      _ = β_p * dist x₁ x₂ := by dsimp [β_p]; ring
  have htr_path_weak := (lem_bilipschitz_rough_cd_transfer M_S
    (sphericalSkeletonPathVertexMMS P hd hp₀ hρ) hsupp_S e_path
    (TauCeti.MetricMeasureSpace.reference_ofFinite _)
    hα_bd_pos hαβ_p hh0_nn hKS_pos.le hN_ge1
    (fun x₁ x₂ ↦ (hdist_path x₁ x₂).1) (fun x₁ x₂ ↦ (hdist_path x₁ x₂).2)).1 hWeak_S
  have htr_path_strong := (lem_bilipschitz_rough_cd_transfer M_S
    (sphericalSkeletonPathVertexMMS P hd hp₀ hρ) hsupp_S e_path
    (TauCeti.MetricMeasureSpace.reference_ofFinite _)
    hα_bd_pos hαβ_p hhs_nn hKS_pos.le hN_ge1
    (fun x₁ x₂ ↦ (hdist_path x₁ x₂).1) (fun x₁ x₂ ↦ (hdist_path x₁ x₂).2)).2 hStrong_S
  have hΛ_p_eq : β_p / α_bd = posSkeletonPathLambdaScale P r_in R_out := by
    dsimp [β_p, α_bd, ς, posSkeletonPathLambdaScale]
    field_simp [hρ.ne', hr.ne']
  have hh_p0_eq : β_p * (4 * R_S) = 4 * ς * (R_out ^ 2 / (ρ * r_in)) * R_S := by
    dsimp [β_p]; ring
  have hh_ps_eq : β_p * h_Ss = ς * (R_out ^ 2 / (ρ * r_in)) * h_Ss := by
    dsimp [β_p]; ring
  rw [hΛ_p_eq, hK_bd_eq, hh_p0_eq] at htr_path_weak
  rw [hΛ_p_eq, hK_bd_eq, hh_ps_eq] at htr_path_strong
  -- (3c) Transfer to `(V, d_G, m_V^S)` (`α_G = r_in / (ρ * ℓ_max)`,
  -- `β_G = ς * R_out^2 / (ρ * r_in * ℓ_min)`):
  set α_G := r_in / (ρ * maxEdgeLength P)
  set β_G := ς * R_out ^ 2 / (ρ * r_in * minEdgeLength P)
  have hα_G_pos : 0 < α_G := div_pos hr (mul_pos hρ hlmax_pos)
  have hαβ_G : α_G ≤ β_G := by
    have h1 : r_in / (ρ * maxEdgeLength P) ≤ r_in / (ρ * minEdgeLength P) :=
      div_le_div_of_nonneg_left hr.le (mul_pos hρ hlmin_pos)
        (mul_le_mul_of_nonneg_left hlmin_le_lmax hρ.le)
    have h2 : r_in / (ρ * minEdgeLength P) ≤ ς * R_out ^ 2 / (ρ * r_in * minEdgeLength P) := by
      have hp : α_bd / minEdgeLength P ≤ β_p / minEdgeLength P :=
        div_le_div_of_nonneg_right hαβ_p hlmin_pos.le
      have heq1 : α_bd / minEdgeLength P = r_in / (ρ * minEdgeLength P) := by
        dsimp [α_bd]; ring
      have heq2 : β_p / minEdgeLength P = ς * R_out ^ 2 / (ρ * r_in * minEdgeLength P) := by
        dsimp [β_p]; ring
      rwa [heq1, heq2] at hp
    exact h1.trans h2
  let e_comb := sphericalNetEquivCombGraph P hd hp₀ hρ
  have hdist_comb : ∀ x₁ x₂ : (sphericalVoronoiDiscretization P hd hp₀ hρ).NetCarrier,
      α_G * dist x₁ x₂ ≤ dist (e_comb x₁) (e_comb x₂) ∧
        dist (e_comb x₁) (e_comb x₂) ≤ β_G * dist x₁ x₂ := fun x₁ x₂ ↦ by
    obtain ⟨hlo_p, hhi_p⟩ := hdist_path x₁ x₂
    set u₁ := (vertexEquivSphericalNetCarrier P hd hp₀ hρ).symm x₁
    set u₂ := (vertexEquivSphericalNetCarrier P hd hp₀ hρ).symm x₂
    obtain ⟨hc_lo, hc_hi⟩ := combDist_sandwich_euclideanSkeletonPathDist P hd1 u₁ u₂
    change α_G * dist x₁ x₂ ≤ (P.oneSkeleton.dist u₁ u₂ : ℝ) ∧
      (P.oneSkeleton.dist u₁ u₂ : ℝ) ≤ β_G * dist x₁ x₂
    refine ⟨?_, ?_⟩
    · have hm : α_bd * dist x₁ x₂ ≤ maxEdgeLength P * (P.oneSkeleton.dist u₁ u₂ : ℝ) :=
        hlo_p.trans hc_hi
      have hdiv := (div_le_iff₀' hlmax_pos).mpr hm
      have heq : α_bd * dist x₁ x₂ / maxEdgeLength P = α_G * dist x₁ x₂ := by
        dsimp [α_bd, α_G]; ring
      rwa [heq] at hdiv
    · have hm : minEdgeLength P * (P.oneSkeleton.dist u₁ u₂ : ℝ) ≤ β_p * dist x₁ x₂ :=
        hc_lo.trans hhi_p
      have hdiv := (le_div_iff₀' hlmin_pos).mpr hm
      have heq : β_p * dist x₁ x₂ / minEdgeLength P = β_G * dist x₁ x₂ := by
        dsimp [β_p, β_G]; ring
      rwa [heq] at hdiv
  have htr_comb_weak := (lem_bilipschitz_rough_cd_transfer M_S
    (sphericalCombSkeletonVertexMMS P hd hp₀ hρ) hsupp_S e_comb
    (TauCeti.MetricMeasureSpace.reference_ofFinite _)
    hα_G_pos hαβ_G hh0_nn hKS_pos.le hN_ge1
    (fun x₁ x₂ ↦ (hdist_comb x₁ x₂).1) (fun x₁ x₂ ↦ (hdist_comb x₁ x₂).2)).1 hWeak_S
  have htr_comb_strong := (lem_bilipschitz_rough_cd_transfer M_S
    (sphericalCombSkeletonVertexMMS P hd hp₀ hρ) hsupp_S e_comb
    (TauCeti.MetricMeasureSpace.reference_ofFinite _)
    hα_G_pos hαβ_G hhs_nn hKS_pos.le hN_ge1
    (fun x₁ x₂ ↦ (hdist_comb x₁ x₂).1) (fun x₁ x₂ ↦ (hdist_comb x₁ x₂).2)).2 hStrong_S
  have hΛ_G_eq : β_G / α_G = posGraphLambdaScale P r_in R_out :=
    v7_pos_graph_lambda_eq hr.ne' hρ.ne' hlmin_pos.ne' hlmax_pos.ne'
  have hK_G_eq : K_S / α_G ^ 2 = posGraphCurvature P d r_in :=
    v7_pos_graph_curv_eq hρ.ne' hr.ne' hlmax_pos.ne'
  have hh_G0_eq : β_G * (4 * R_S) = posGraphWeakScale P hd hp₀ r_in R_out hρ := by
    dsimp [β_G, ς, R_S, posGraphWeakScale]; ring
  have hh_Gs_eq : β_G * h_Ss = posGraphStrongScale P hd hp₀ r_in R_out hρ := by
    dsimp [β_G, ς, h_Ss, R_S, posGraphStrongScale]; ring
  rw [hΛ_G_eq, hK_G_eq, hh_G0_eq] at htr_comb_weak
  rw [hΛ_G_eq, hK_G_eq, hh_Gs_eq] at htr_comb_strong
  -- (3d) Strict combinatorial rough Bonnet–Myers bound:
  have hsupp_comb : (sphericalCombSkeletonVertexMMS P hd hp₀ hρ).support = Set.univ :=
    (sphericalGraphVertexMMS_l4_props P hd hp₀ hρ).2.2.1
  have hΛ_GS_pos : 0 < posGraphLambdaScale P r_in R_out := by
    dsimp [posGraphLambdaScale]; positivity
  have hbm_comb_raw := roughLambdaCDGen_diam_lt_of_fintype hsupp_comb hΛ_GS_pos hK_pos_pair.2
    hN_gt1 htr_comb_weak
  rw [CombGraphVertex.diam_univ_eq_combDiam] at hbm_comb_raw
  have hsub1 : ((d : ℝ) - 1) - 1 = (d : ℝ) - 2 := by ring
  rw [hsub1] at hbm_comb_raw
  have hrad_bm : Real.sqrt (((d : ℝ) - 2) / posGraphCurvature P d r_in) =
      r_in / maxEdgeLength P := by
    have hdiv := v7_pos_graph_bm_rad_eq hd_sub_pos.ne' hr.ne' hlmax_pos.ne'
    change Real.sqrt (((d : ℝ) - 2) / (((d : ℝ) - 2) * maxEdgeLength P ^ 2 / r_in ^ 2)) = _
    rw [hdiv, Real.sqrt_sq (div_nonneg hr.le hlmax_pos.le)]
  have hbm_comb_simp : (P.combDiam : ℝ) <
      posGraphLambdaScale P r_in R_out *
        (Real.pi * r_in / maxEdgeLength P + posGraphWeakScale P hd hp₀ r_in R_out hρ) := by
    have h1 := hbm_comb_raw
    rw [hrad_bm, ← mul_div_assoc] at h1
    exact h1
  exact ⟨hK_pos_pair, ⟨htr_bd_weak, htr_bd_strong⟩, ⟨htr_path_weak, htr_path_strong⟩,
    ⟨htr_comb_weak, htr_comb_strong⟩, ⟨hbm_comb_raw, hbm_comb_simp⟩,
    pos_graph_nonvacuous_iff P hd hp₀ hr hrR hρ⟩

end PositiveGraphTransferProof

end RoughRicciPolytopes

end
