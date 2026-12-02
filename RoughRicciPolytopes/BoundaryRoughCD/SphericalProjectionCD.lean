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

public import RoughRicciPolytopes.BoundaryRoughCD.TheoremD
public import RoughRicciPolytopes.Midsphere3.EquatorialSeparation
public import RoughRicciPolytopes.Polytopes.RadialBiLipschitz
public import RoughRicciPolytopes.RoughTransport.PositiveRoughConsequences
public import RoughRicciPolytopes.SphereCD.McCannSphereCD

/-!
# Spherical-Projection Voronoi Discretization, Spherical Jung Bound & `MainTheorem B` (`V7-W3`)

This module formalizes the general-dimension spherical-projection rough-curvature theory of
`AlexandrovSpectralPolytopes-V7-2026.tex` (§1 L363–375 and §5.3 L1892–2023):

1. **Spherical Voronoi Discretization & Gate L4 Positivity**:
   for every full-dimensional compact convex $d$-polytope `P : ConvexPolytope d` (`3 ≤ d`),
   interior center `p₀ ∈ interior P.carrier`, and sphere radius `0 < ρ`, we construct the
   tie-broken Borel Voronoi discretization `sphericalVoronoiDiscretization P hd hp₀ hρ` of the
   normalized round sphere `SphereProbMMS (d - 1) ... ρ hρ` centered at the radially projected
   vertices $V' = \Pi_{p_0, \rho}(V(P))$, with covering radius `sphericalVoronoiRadius P hd hp₀ hρ`
   ($R_S(P; p_0, \rho)$) and probability-normalized discrete metric-measure space
   `sphericalVertexMMS P hd hp₀ hρ` ($(V', d_S, m_V^S)$), proving unconditional full support
   `Measure.support m_V^S = Set.univ` and strict vertex-mass positivity `0 < m_V^S {v'}`.
2. **Spherical Jung Bound (`lem_spherical_jung_voronoi_radius`, V7 Lemma 22(2), L1892–1932)**:
   unconditional bounds `0 < R_S ∧ R_S < (Real.pi / 2) * ρ` and
   `Real.pi * ρ - R_S ≤ D_{V'}^S ∧ D_{V'}^S ≤ Real.pi * ρ`, together with the simplicial
   **Spherical Jung Bound**
   $$R_S(P; p_0, \rho) \le
     \rho \arcsin\!\left(\sqrt{\frac{2(d - 1)}{d}}\,\sin\!\left(\frac{L_S}{2\rho}\right)\right)$$
   whenever `IsSimplicialPolytope P` and `L_S < (Real.pi / 2) * ρ`.
3. **V7 `MainTheorem B` (`thm_calibrated_rough_curvature_v7`, Parts 1–5, L1939–1979)**:
   unifies the intrinsic Alexandrov boundary calibration Parts (1)–(4)
   (`thm_calibrated_rough_curvature`) with Part (5): strictly positive rough curvature
   $K_S = (d - 2) / \rho^2 > 0$ at dimension $N = d - 1$ on $(V', d_S, m_V^S)$, proving
   $\mathbb{D}((V', d_S, m_V^S), (S^{d-1}(p_0, \rho), d_S, m_{S^{d-1}})) \le R_S$, weak
   $(4 R_S)\text{-}\mathsf{CD}((d - 2)/\rho^2, d - 1)$, $(4 R_S)\text{-}\operatorname{Curv} \ge
   (d - 2)/\rho^2$, and strong $\sqrt{8\pi\rho R_S}\text{-}\mathsf{CD}^s((d - 2)/\rho^2, d - 1)$.
4. **Corollary 23 (`cor_spherical_proj_consequences`, L1981–2023)** and **Linear-Objective
   Sub-Gaussian Concentration (`cor_linear_objective_subgaussian_concentration`, §1 L363–375)**:
   all five positive rough-curvature consequences (`thm_BS_B_positive_consequences`) on
   $(V', d_S, m_V^S)$ for every $d \ge 3$, spherical $\varepsilon$-net vanishing $R_S \le
   \varepsilon$, and $\rho$-independent $O((d - 2)^{-1/2})$ sub-Gaussian MGF and tail/median
   concentration for pulled-back linear objectives $\langle c, \Pi_{p_0, \rho}^{-1}(\cdot) - p_0
   \rangle$ on well-rounded polytopes.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped Classical ENNReal NNReal BigOperators RealInnerProductSpace Topology

namespace RoughRicciPolytopes

/-! ### 1. Algebraic Helper Lemmas -/

-- tier: T0
theorem v7_spherical_curv_pos {d : ℕ} (hd : 3 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < ((d : ℝ) - 2) / ρ ^ 2 := by
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  exact div_pos (by linarith) (sq_pos_of_pos hρ)

-- tier: T0
theorem v7_spherical_jung_factor_eq {d : ℝ} (hd : d ≠ 0) :
    ((d - 1) / (2 * d)) * 4 = 2 * (d - 1) / d := by
  field_simp
  ring

-- tier: T0
theorem v7_linear_obj_mgf_var_eq {d_sub_two ρ r_in R_out c_norm ξ : ℝ}
    (hd : d_sub_two ≠ 0) (hρ : ρ ≠ 0) (hr : r_in ≠ 0) :
    ξ ^ 2 / (2 * (d_sub_two / ρ ^ 2)) * (R_out ^ 2 / (ρ * r_in) * c_norm) ^ 2 =
      R_out ^ 4 * c_norm ^ 2 / (2 * d_sub_two * r_in ^ 2) * ξ ^ 2 := by
  field_simp

/-! ### 2. Spherical Voronoi Discretization, Gate L4 Support & Mass Positivity -/

section SphericalVoronoi

/-- Ambient sphere center in `Euc ((d - 1) + 1)` corresponding to `p₀ : Euc d` (`1 ≤ d`). -/
abbrev sphereCenterDim {d : ℕ} (hd : 1 ≤ d) (p₀ : Euc d) : Euc ((d - 1) + 1) :=
  (radialEucSuccEquiv d hd).symm p₀

/-- Radially projected vertex $\Pi_{p_0, \rho}(v) \in S^{d-1}(p_0, \rho)$ on
`RoundSphere (d - 1) (sphereCenterDim hd p₀) ρ` (`1 ≤ d`). -/
def projectedSphereVertex {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ)
    (v : P.Vertex) : RoundSphere (d - 1) (sphereCenterDim hd p₀) ρ :=
  boundaryRoundSphereHomeomorphDim P hd hp₀ hρ (vertexBoundaryPoint P hd v)

-- tier: T1
theorem projectedSphereVertex_injective {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    Function.Injective (projectedSphereVertex P hd hp₀ hρ) :=
  (boundaryRoundSphereHomeomorphDim P hd hp₀ hρ).injective.comp
    (vertexBoundaryPoint_injective P hd)

/-- Injective enumeration of the projected vertices $V' = \Pi_{p_0, \rho}(V(P))$ on
`RoundSphere (d - 1) (sphereCenterDim hd p₀) ρ` (`1 ≤ d`). -/
def sphericalVertexEmbedding {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    Fin (Fintype.card P.Vertex) ↪ RoundSphere (d - 1) (sphereCenterDim hd p₀) ρ where
  toFun i := projectedSphereVertex P hd hp₀ hρ ((Fintype.equivFin P.Vertex).symm i)
  inj' := (projectedSphereVertex_injective P hd hp₀ hρ).comp
    (Fintype.equivFin P.Vertex).symm.injective

-- tier: T1
theorem dist_boundaryRoundSphereHomeomorphDim_eq_mul_angle {d : ℕ} (P : ConvexPolytope d)
    (hd : 1 ≤ d) {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ)
    (x y : BoundaryPoint P) :
    dist (boundaryRoundSphereHomeomorphDim P hd hp₀ hρ x)
        (boundaryRoundSphereHomeomorphDim P hd hp₀ hρ y) =
      ρ * InnerProductGeometry.angle (x.val - p₀) (y.val - p₀) := by
  let e := radialEucSuccEquiv d hd
  rw [RoundSphere.dist_eq_mul_angle hρ]
  set ux := (boundaryRoundSphereHomeomorphDim P hd hp₀ hρ x).val
  set uy := (boundaryRoundSphereHomeomorphDim P hd hp₀ hρ y).val
  have hx := boundaryRoundSphereHomeomorphDim_val P hd hp₀ hρ x
  have hy := boundaryRoundSphereHomeomorphDim_val P hd hp₀ hρ y
  have hang : InnerProductGeometry.angle (ux - e.symm p₀) (uy - e.symm p₀) =
      InnerProductGeometry.angle (e (ux - e.symm p₀)) (e (uy - e.symm p₀)) := by
    rw [InnerProductGeometry.angle, InnerProductGeometry.angle,
      e.inner_map_map, e.norm_map, e.norm_map]
  rw [hang, map_sub, map_sub, LinearIsometryEquiv.apply_symm_apply]
  dsimp only [e]
  rw [hx, hy, radialProj_sub_center, radialProj_sub_center]
  have hx_pos : 0 < ‖x.val - p₀‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (frontier_ne_center hp₀ x.mem_frontier))
  have hy_pos : 0 < ‖y.val - p₀‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (frontier_ne_center hp₀ y.mem_frontier))
  rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (div_pos hρ hx_pos),
    InnerProductGeometry.angle_smul_right_of_pos _ _ (div_pos hρ hy_pos)]

-- tier: T1
theorem dist_projectedSphereVertex_eq_vertexSphericalDist {d : ℕ} (P : ConvexPolytope d)
    (hd : 1 ≤ d) {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ)
    (u v : P.Vertex) :
    dist (projectedSphereVertex P hd hp₀ hρ u) (projectedSphereVertex P hd hp₀ hρ v) =
      vertexSphericalDist P p₀ ρ u v := by
  rw [projectedSphereVertex, projectedSphereVertex,
    dist_boundaryRoundSphereHomeomorphDim_eq_mul_angle P hd hp₀ hρ,
    vertexSphericalDist_eq_sphericalDist P hd hp₀ hρ u v, sphericalDist]
  change ρ * InnerProductGeometry.angle (u.1 - p₀) (v.1 - p₀) =
    ρ * InnerProductGeometry.angle (radialProj p₀ ρ u.1 - p₀) (radialProj p₀ ρ v.1 - p₀)
  rw [radialProj_sub_center, radialProj_sub_center]
  have hu_pos : 0 < ‖u.1 - p₀‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (frontier_ne_center hp₀ (P.vertex_mem_frontier hd u)))
  have hv_pos : 0 < ‖v.1 - p₀‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (frontier_ne_center hp₀ (P.vertex_mem_frontier hd v)))
  rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (div_pos hρ hu_pos),
    InnerProductGeometry.angle_smul_right_of_pos _ _ (div_pos hρ hv_pos)]

/-- Intrinsic spherical distance from `u ∈ S^{d-1}(p₀, ρ)` to the nearest projected vertex in
$V' = \Pi_{p_0, \rho}(V(P))$ (`3 ≤ d`). -/
def nearestSphericalVertexDist {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ)
    (u : RoundSphere (d - 1) (sphereCenterDim (by omega) p₀) ρ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun v : P.Vertex ↦ dist (projectedSphereVertex P (by omega) hp₀ hρ v) u)

-- tier: T1
theorem nearestSphericalVertexDist_nonneg {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ)
    (u : RoundSphere (d - 1) (sphereCenterDim (by omega) p₀) ρ) :
    0 ≤ nearestSphericalVertexDist P hd hp₀ hρ u := by
  unfold nearestSphericalVertexDist
  rw [Finset.le_inf'_iff]
  intro _ _
  exact dist_nonneg

-- tier: T1
theorem nearestSphericalVertexDist_le_vertex {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ)
    (u : RoundSphere (d - 1) (sphereCenterDim (by omega) p₀) ρ) (v : P.Vertex) :
    nearestSphericalVertexDist P hd hp₀ hρ u ≤
      dist (projectedSphereVertex P (by omega) hp₀ hρ v) u :=
  Finset.inf'_le
    (f := fun w : P.Vertex ↦ dist (projectedSphereVertex P (by omega) hp₀ hρ w) u)
    (Finset.mem_univ v)

-- tier: T1
theorem exists_vertex_dist_eq_nearestSphericalVertexDist {d : ℕ} (P : ConvexPolytope d)
    (hd : 3 ≤ d) {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ)
    (u : RoundSphere (d - 1) (sphereCenterDim (by omega) p₀) ρ) :
    ∃ v : P.Vertex,
      dist (projectedSphereVertex P (by omega) hp₀ hρ v) u =
        nearestSphericalVertexDist P hd hp₀ hρ u := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun w : P.Vertex ↦ dist (projectedSphereVertex P (by omega) hp₀ hρ w) u)
  exact ⟨v, hv.symm⟩

-- tier: T1
theorem continuous_nearestSphericalVertexDist {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    Continuous (nearestSphericalVertexDist P hd hp₀ hρ) := by
  have hlip : LipschitzWith 1 (nearestSphericalVertexDist P hd hp₀ hρ) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
    constructor
    · obtain ⟨v, hv⟩ := exists_vertex_dist_eq_nearestSphericalVertexDist P hd hp₀ hρ y
      have h1 := nearestSphericalVertexDist_le_vertex P hd hp₀ hρ x v
      have h2 := dist_triangle (projectedSphereVertex P (by omega) hp₀ hρ v) y x
      rw [dist_comm y x] at h2
      linarith
    · obtain ⟨v, hv⟩ := exists_vertex_dist_eq_nearestSphericalVertexDist P hd hp₀ hρ x
      have h1 := nearestSphericalVertexDist_le_vertex P hd hp₀ hρ y v
      have h2 := dist_triangle (projectedSphereVertex P (by omega) hp₀ hρ v) x y
      linarith
  exact hlip.continuous

-- tier: T1
theorem dist_eq_nearestSphericalVertexDist_of_mem_voronoiCell {d : ℕ} (P : ConvexPolytope d)
    (hd : 3 ≤ d) {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ)
    {i : Fin (Fintype.card P.Vertex)}
    {u : RoundSphere (d - 1) (sphereCenterDim (by omega) p₀) ρ}
    (hu : u ∈ voronoiCell (sphericalVertexEmbedding P (by omega) hp₀ hρ) i) :
    dist (sphericalVertexEmbedding P (by omega) hp₀ hρ i) u =
      nearestSphericalVertexDist P hd hp₀ hρ u := by
  apply le_antisymm
  · unfold nearestSphericalVertexDist
    rw [Finset.le_inf'_iff]
    intro v _
    have hle := hu.1 (Fintype.equivFin P.Vertex v)
    rw [dist_comm u, dist_comm u] at hle
    simpa [sphericalVertexEmbedding] using hle
  · exact nearestSphericalVertexDist_le_vertex P hd hp₀ hρ u
      ((Fintype.equivFin P.Vertex).symm i)

/-- Spherical Voronoi covering radius
$R_S(P; p_0, \rho) := \sup_{u \in S^{d-1}(p_0, \rho)} \min_{v' \in V'} d_S(v', u)$
(`lem:jung-voronoi-radius`(2), V7 L1896). -/
def sphericalVoronoiRadius {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) : ℝ :=
  sSup (Set.range (nearestSphericalVertexDist P hd hp₀ hρ))

-- tier: T1
theorem nearestSphericalVertexDist_le_sphericalVoronoiRadius {d : ℕ} (P : ConvexPolytope d)
    (hd : 3 ≤ d) {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ)
    (u : RoundSphere (d - 1) (sphereCenterDim (by omega) p₀) ρ) :
    nearestSphericalVertexDist P hd hp₀ hρ u ≤ sphericalVoronoiRadius P hd hp₀ hρ := by
  have hbdd : BddAbove (Set.range (nearestSphericalVertexDist P hd hp₀ hρ)) :=
    (isCompact_range (continuous_nearestSphericalVertexDist P hd hp₀ hρ)).bddAbove
  exact le_csSup hbdd ⟨u, rfl⟩

-- tier: T1
theorem sphericalVoronoiRadius_nonneg {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ sphericalVoronoiRadius P hd hp₀ hρ := by
  obtain ⟨v₀⟩ := (inferInstance : Nonempty P.Vertex)
  let u₀ := projectedSphereVertex P (by omega) hp₀ hρ v₀
  exact (nearestSphericalVertexDist_nonneg P hd hp₀ hρ u₀).trans
    (nearestSphericalVertexDist_le_sphericalVoronoiRadius P hd hp₀ hρ u₀)

-- tier: T1
theorem dist_le_sphericalVoronoiRadius {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ)
    (i : Fin (Fintype.card P.Vertex))
    (u : RoundSphere (d - 1) (sphereCenterDim (by omega) p₀) ρ)
    (hu : u ∈ voronoiCell (sphericalVertexEmbedding P (by omega) hp₀ hρ) i) :
    dist (sphericalVertexEmbedding P (by omega) hp₀ hρ i) u ≤
      sphericalVoronoiRadius P hd hp₀ hρ := by
  rw [dist_eq_nearestSphericalVertexDist_of_mem_voronoiCell P hd hp₀ hρ hu]
  exact nearestSphericalVertexDist_le_sphericalVoronoiRadius P hd hp₀ hρ u

-- tier: T1
theorem sphericalVoronoiRadius_le_of_forall {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) {R : ℝ}
    (hR : ∀ u : RoundSphere (d - 1) (sphereCenterDim (by omega) p₀) ρ,
      ∃ v : P.Vertex, dist (projectedSphereVertex P (by omega) hp₀ hρ v) u ≤ R) :
    sphericalVoronoiRadius P hd hp₀ hρ ≤ R := by
  obtain ⟨v₀⟩ := (inferInstance : Nonempty P.Vertex)
  let u₀ := projectedSphereVertex P (by omega) hp₀ hρ v₀
  refine csSup_le ⟨nearestSphericalVertexDist P hd hp₀ hρ u₀, ⟨u₀, rfl⟩⟩ ?_
  rintro _ ⟨u, rfl⟩
  obtain ⟨v, hv⟩ := hR u
  exact (nearestSphericalVertexDist_le_vertex P hd hp₀ hρ u v).trans hv

/-- Canonical tie-broken Borel Voronoi discretization of the normalized round sphere
`SphereProbMMS (d - 1) (sphereCenterDim _ p₀) ρ hρ` centered at the projected vertices
$V' = \Pi_{p_0, \rho}(V(P))$ (`3 ≤ d`, V7 L1894–1898). -/
def sphericalVoronoiDiscretization {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    VoronoiDiscretization (SphereProbMMS (d - 1) (sphereCenterDim (by omega) p₀) ρ hρ) where
  k := Fintype.card P.Vertex
  hk := Fintype.card_pos
  pts := sphericalVertexEmbedding P (by omega) hp₀ hρ
  radius := sphericalVoronoiRadius P hd hp₀ hρ
  radius_nonneg := sphericalVoronoiRadius_nonneg P hd hp₀ hρ
  dist_le_radius := dist_le_sphericalVoronoiRadius P hd hp₀ hρ

/-- Probability-normalized discrete projected-vertex metric-measure space $(V', d_S, m_V^S)$ on
`SphereProbMMS (d - 1) (sphereCenterDim _ p₀) ρ hρ` (`3 ≤ d`, V7 L1955–1958). -/
def sphericalVertexMMS {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    TauCeti.MetricMeasureSpace (sphericalVoronoiDiscretization P hd hp₀ hρ).NetCarrier :=
  (sphericalVoronoiDiscretization P hd hp₀ hρ).discreteMMS

/-- Canonical bijection between `P.Vertex` and
`(sphericalVoronoiDiscretization P hd hp₀ hρ).NetCarrier`. -/
def vertexEquivSphericalNetCarrier {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    P.Vertex ≃ (sphericalVoronoiDiscretization P hd hp₀ hρ).NetCarrier :=
  (Fintype.equivFin P.Vertex).trans (sphericalVoronoiDiscretization P hd hp₀ hρ).netEquiv

-- tier: T1
@[simp]
theorem coe_vertexEquivSphericalNetCarrier {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) (v : P.Vertex) :
    ((vertexEquivSphericalNetCarrier P hd hp₀ hρ v :
        (sphericalVoronoiDiscretization P hd hp₀ hρ).NetCarrier) :
      RoundSphere (d - 1) (sphereCenterDim (by omega) p₀) ρ) =
      projectedSphereVertex P (by omega) hp₀ hρ v := by
  change sphericalVertexEmbedding P (by omega) hp₀ hρ (Fintype.equivFin P.Vertex v) = _
  simp [sphericalVertexEmbedding]

-- tier: T1
theorem dist_vertexEquivSphericalNetCarrier_eq {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) (u v : P.Vertex) :
    dist (vertexEquivSphericalNetCarrier P hd hp₀ hρ u)
        (vertexEquivSphericalNetCarrier P hd hp₀ hρ v) =
      vertexSphericalDist P p₀ ρ u v := by
  change dist ((vertexEquivSphericalNetCarrier P hd hp₀ hρ u :
        (sphericalVoronoiDiscretization P hd hp₀ hρ).NetCarrier).1)
      ((vertexEquivSphericalNetCarrier P hd hp₀ hρ v :
        (sphericalVoronoiDiscretization P hd hp₀ hρ).NetCarrier).1) = _
  rw [coe_vertexEquivSphericalNetCarrier, coe_vertexEquivSphericalNetCarrier]
  exact dist_projectedSphereVertex_eq_vertexSphericalDist P (by omega) hp₀ hρ u v

/-- Intrinsic spherical diameter $D_{V'}^S := \operatorname{diam}(V', d_S)$ of the projected
vertex set (`MainTheorem B`(5), V7 L1959). -/
def sphericalVertexDiam {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) : ℝ :=
  Metric.diam (Set.univ : Set (sphericalVoronoiDiscretization P hd hp₀ hρ).NetCarrier)

/-- Spherical Ricci curvature constant $K_S := (d - 2) / \rho^2 > 0$ on $S^{d-1}(p_0, \rho)$
(`3 ≤ d`). -/
def sphericalCurvature (d : ℕ) (ρ : ℝ) : ℝ :=
  ((d : ℝ) - 2) / ρ ^ 2

-- tier: T1
theorem sphericalCurvature_pos {d : ℕ} (hd : 3 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < sphericalCurvature d ρ :=
  v7_spherical_curv_pos hd hρ

/-- **Gate L4 Unconditional Full Support**: $\operatorname{supp}(m_V^S) = V'$ on
`sphericalVertexMMS P hd hp₀ hρ` (`3 ≤ d`). -/
theorem support_sphericalVertexMMS_eq_univ {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    (sphericalVertexMMS P hd hp₀ hρ).support = Set.univ :=
  (sphericalVoronoiDiscretization P hd hp₀ hρ).support_discreteMMS_eq_univ

-- tier: T1
theorem measure_support_sphericalVertexMMS_eq_univ {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    (sphericalVertexMMS P hd hp₀ hρ).reference.support = Set.univ := by
  rw [← TauCeti.MetricMeasureSpace.support_def]
  exact support_sphericalVertexMMS_eq_univ P hd hp₀ hρ

/-- **Gate L4 Strict Vertex-Mass Positivity**: every projected vertex `v' ∈ V'` has strictly
positive spherical Voronoi mass $m_V^S(\{v'\}) > 0$ (`3 ≤ d`). -/
theorem sphericalVertexMMS_singleton_pos {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ)
    (y : (sphericalVoronoiDiscretization P hd hp₀ hρ).NetCarrier) :
    0 < (sphericalVertexMMS P hd hp₀ hρ).reference {y} := by
  let D := sphericalVoronoiDiscretization P hd hp₀ hρ
  obtain ⟨i, rfl⟩ : ∃ i : Fin D.k, D.netPoint i = y := by
    rcases y with ⟨_, ⟨i, rfl⟩⟩
    exact ⟨i, rfl⟩
  change 0 < D.discreteMMS.reference {D.netPoint i}
  rw [VoronoiDiscretization.discreteMMS, TauCeti.MetricMeasureSpace.reference_ofFinite,
    VoronoiDiscretization.discreteMeasure, VoronoiDiscretization.measure_finset_sum_apply]
  have hterm : D.cellMass i = (D.cellMass i • Measure.dirac (D.netPoint i)) {D.netPoint i} := by
    simp [Measure.dirac_apply' (D.netPoint i) (measurableSet_singleton _)]
  have hle : D.cellMass i ≤
      ∑ j : Fin D.k, (D.cellMass j • Measure.dirac (D.netPoint j)) {D.netPoint i} := by
    rw [hterm]
    exact Finset.single_le_sum
      (f := fun j : Fin D.k ↦ (D.cellMass j • Measure.dirac (D.netPoint j)) {D.netPoint i})
      (fun _ _ ↦ zero_le) (Finset.mem_univ i)
  exact lt_of_lt_of_le (D.cellMass_pos i) hle

/-- Probability-measure instance on `(sphericalVertexMMS P hd hp₀ hρ).reference` (`3 ≤ d`). -/
theorem isProbabilityMeasure_sphericalVertexMMS {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    IsProbabilityMeasure (sphericalVertexMMS P hd hp₀ hρ).reference := by
  let D := sphericalVoronoiDiscretization P hd hp₀ hρ
  refine ⟨?_⟩
  change D.discreteMMS.reference Set.univ = 1
  rw [VoronoiDiscretization.discreteMMS, TauCeti.MetricMeasureSpace.reference_ofFinite,
    VoronoiDiscretization.discreteMeasure, VoronoiDiscretization.measure_finset_sum_apply]
  simp only [smul_apply, MeasurableSet.univ, Measure.dirac_apply', indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one, VoronoiDiscretization.cellMass]
  rw [← measure_biUnion_finset (fun i _ j _ hij ↦ D.pairwise_disjoint_cell hij)
    (fun i _ ↦ D.measurableSet_cell i)]
  have hunion : (⋃ i ∈ (Finset.univ : Finset (Fin D.k)), D.cell i) = Set.univ := by
    simpa using D.iUnion_cell
  rw [hunion, measure_univ]

instance instIsProbabilityMeasureSphericalVertexMMS {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    IsProbabilityMeasure (sphericalVertexMMS P hd hp₀ hρ).reference :=
  isProbabilityMeasure_sphericalVertexMMS P hd hp₀ hρ

-- tier: T1
theorem diam_support_sphericalVertexMMS_eq {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    Metric.diam (sphericalVertexMMS P hd hp₀ hρ).support =
      sphericalVertexDiam P hd hp₀ hρ := by
  rw [support_sphericalVertexMMS_eq_univ P hd hp₀ hρ, sphericalVertexDiam]

/-- Sturm $\mathbb{D}$-distance bound between `sphericalVertexMMS` and the ambient normalized
round sphere: $\mathbb{D}((V', d_S, m_V^S), (S^{d-1}(p_0, \rho), d_S, m_{S^{d-1}})) \le R_S$. -/
theorem sturmDist_sphericalVertexMMS_le {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    TauCeti.sturmEDist 2
        (SphereProbMMS (d - 1) (sphereCenterDim (by omega) p₀) ρ hρ).reference
        (sphericalVoronoiDiscretization P hd hp₀ hρ).discreteMeasure ≤
      ENNReal.ofReal (sphericalVoronoiRadius P hd hp₀ hρ) ∧
    (TauCeti.sturmEDist 2 (sphericalVertexMMS P hd hp₀ hρ).reference
      (SphereProbMMS (d - 1) (sphereCenterDim (by omega) p₀) ρ hρ).reference).toReal ≤
      sphericalVoronoiRadius P hd hp₀ hρ := by
  refine ⟨sturmEDist_voronoiDiscretization_le (sphericalVoronoiDiscretization P hd hp₀ hρ), ?_⟩
  rw [sphericalVertexMMS, VoronoiDiscretization.discreteMMS,
    TauCeti.MetricMeasureSpace.reference_ofFinite]
  exact sturmDist_standardDiscretization_le (sphericalVoronoiDiscretization P hd hp₀ hρ)

end SphericalVoronoi

/-! ### 3. Proof of `lem_spherical_jung_voronoi_radius` (V7 Lemma 22(2), L1892–1932) -/

section SphericalJung

-- tier: T1
theorem sphericalVoronoiRadius_pos {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < sphericalVoronoiRadius P hd hp₀ hρ := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  obtain ⟨⟨u, v⟩, huv⟩ := polytopeDirectedEdges_nonempty P hd1
  have hadj : P.oneSkeleton.Adj u v := (mem_polytopeDirectedEdges_iff P (u, v)).mp huv
  have hne : u.1 ≠ v.1 := fun h ↦ hadj.1 (Subtype.ext h)
  let mid : Euc d := (1 / 2 : ℝ) • u.1 + (1 / 2 : ℝ) • v.1
  have hmid_seg : mid ∈ segment ℝ u.1 v.1 :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  let x_mid : BoundaryPoint P := ⟨mid, P.edge_subset_frontier hd2 hadj hmid_seg⟩
  let u_mid := boundaryRoundSphereHomeomorphDim P hd1 hp₀ hρ x_mid
  have hnot_vert : ∀ w : P.Vertex, projectedSphereVertex P hd1 hp₀ hρ w ≠ u_mid := by
    intro w heq
    have hx_eq : vertexBoundaryPoint P hd1 w = x_mid :=
      (boundaryRoundSphereHomeomorphDim P hd1 hp₀ hρ).injective heq
    have hw_eq : w.1 = mid := congrArg BoundaryPoint.val hx_eq
    have hmem : mid ∈ P.vertices ∩ segment ℝ u.1 v.1 := ⟨hw_eq ▸ w.2, hmid_seg⟩
    rw [P.vertices_inter_edge hadj] at hmem
    rcases hmem with hmu | hmv
    · apply hne
      have hsub : (1 / 2 : ℝ) • (v.1 - u.1) = 0 := by
        calc (1 / 2 : ℝ) • (v.1 - u.1) = mid - u.1 := by dsimp only [mid]; module
          _ = 0 := by rw [hmu, sub_self]
      exact (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (by norm_num))).symm
    · apply hne
      have hsub : (1 / 2 : ℝ) • (u.1 - v.1) = 0 := by
        calc (1 / 2 : ℝ) • (u.1 - v.1) = mid - v.1 := by dsimp only [mid]; module
          _ = 0 := by rw [hmv, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (by norm_num))
  obtain ⟨w, hw⟩ := exists_vertex_dist_eq_nearestSphericalVertexDist P hd hp₀ hρ u_mid
  have hpos_mid : 0 < nearestSphericalVertexDist P hd hp₀ hρ u_mid := by
    rw [← hw]
    exact dist_pos.mpr (hnot_vert w)
  exact hpos_mid.trans_le (nearestSphericalVertexDist_le_sphericalVoronoiRadius P hd hp₀ hρ u_mid)

-- tier: T1
theorem sphericalVoronoiRadius_lt_pi_div_two_mul {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    sphericalVoronoiRadius P hd hp₀ hρ < (Real.pi / 2) * ρ := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨v₀⟩ := (inferInstance : Nonempty P.Vertex)
  let u₀ := projectedSphereVertex P hd1 hp₀ hρ v₀
  have hcont := continuous_nearestSphericalVertexDist P hd hp₀ hρ
  obtain ⟨u_max, -, hu_max⟩ := isCompact_univ.exists_isMaxOn ⟨u₀, mem_univ u₀⟩ hcont.continuousOn
  have hR_eq : sphericalVoronoiRadius P hd hp₀ hρ =
      nearestSphericalVertexDist P hd hp₀ hρ u_max := by
    apply le_antisymm
    · refine csSup_le ⟨nearestSphericalVertexDist P hd hp₀ hρ u₀, ⟨u₀, rfl⟩⟩ ?_
      rintro _ ⟨u, rfl⟩
      exact hu_max (mem_univ u)
    · exact nearestSphericalVertexDist_le_sphericalVoronoiRadius P hd hp₀ hρ u_max
  let projS := boundaryRoundSphereHomeomorphDim P hd1 hp₀ hρ
  let x_max : BoundaryPoint P := projS.symm u_max
  have hx_proj : projS x_max = u_max := projS.apply_symm_apply u_max
  have hx_norm : 0 < ‖x_max.val - p₀‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (frontier_ne_center hp₀ x_max.mem_frontier))
  let q : Euc d := ‖x_max.val - p₀‖⁻¹ • (x_max.val - p₀)
  have hq_norm : ‖q‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx_norm, inv_mul_cancel₀ hx_norm.ne']
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp₀)
  let y_in : Euc d := p₀ + (δ / 2) • q
  have hy_mem : y_in ∈ P.carrier := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (half_pos hδ_pos), hq_norm, mul_one]
    linarith
  rw [P.carrier_eq_convexHull_range_vertex, convexHull_eq] at hy_mem
  obtain ⟨ι, t, w, p, hw₀, hw₁, hp, hy_cm⟩ := hy_mem
  have hsum_y : ∑ i ∈ t, w i • p i = y_in := by
    rwa [Finset.centerMass_eq_of_sum_1 _ _ hw₁] at hy_cm
  have hsum_sub : ∑ i ∈ t, w i • (p i - p₀) = (δ / 2) • q := by
    calc ∑ i ∈ t, w i • (p i - p₀)
        = (∑ i ∈ t, w i • p i) - (∑ i ∈ t, w i) • p₀ := by
          simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      _ = y_in - p₀ := by rw [hsum_y, hw₁, one_smul]
      _ = (δ / 2) • q := add_sub_cancel_left p₀ _
  have hpos_sum : 0 < ∑ i ∈ t, w i * ⟪q, p i - p₀⟫ := by
    have heq : ∑ i ∈ t, w i * ⟪q, p i - p₀⟫ = δ / 2 := by
      calc ∑ i ∈ t, w i * ⟪q, p i - p₀⟫
          = ∑ i ∈ t, ⟪q, w i • (p i - p₀)⟫ :=
            Finset.sum_congr rfl fun i _ ↦ (inner_smul_right q (p i - p₀) (w i)).symm
        _ = ⟪q, ∑ i ∈ t, w i • (p i - p₀)⟫ := (inner_sum t _ q).symm
        _ = ⟪q, (δ / 2) • q⟫ := by rw [hsum_sub]
        _ = δ / 2 := by rw [inner_smul_right, real_inner_self_eq_norm_sq, hq_norm, one_pow, mul_one]
    linarith
  have hex_pos : ∃ i ∈ t, 0 < ⟪q, p i - p₀⟫ := by
    by_contra hle
    push Not at hle
    have hnonpos : ∑ i ∈ t, w i * ⟪q, p i - p₀⟫ ≤ 0 :=
      Finset.sum_nonpos fun i hi ↦ mul_nonpos_of_nonneg_of_nonpos (hw₀ i hi) (hle i hi)
    linarith
  obtain ⟨i, hit, hi_inner⟩ := hex_pos
  obtain ⟨v, hvp⟩ := hp i hit
  rw [← hvp] at hi_inner
  have hv_norm : 0 < ‖v.1 - p₀‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (frontier_ne_center hp₀ (P.vertex_mem_frontier hd1 v)))
  have hinner_vx : 0 < ⟪v.1 - p₀, x_max.val - p₀⟫ := by
    have hq_exp : ⟪q, v.1 - p₀⟫ = ‖x_max.val - p₀‖⁻¹ * ⟪x_max.val - p₀, v.1 - p₀⟫ :=
      real_inner_smul_left (x_max.val - p₀) (v.1 - p₀) ‖x_max.val - p₀‖⁻¹
    rw [real_inner_comm]
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hx_norm)).mp (hq_exp ▸ hi_inner)
  have hang_lt : InnerProductGeometry.angle (v.1 - p₀) (x_max.val - p₀) < Real.pi / 2 := by
    rw [InnerProductGeometry.angle, ← Real.arccos_zero]
    exact Real.arccos_lt_arccos (by norm_num) (div_pos hinner_vx (mul_pos hv_norm hx_norm))
      ((div_le_one (mul_pos hv_norm hx_norm)).mpr (real_inner_le_norm _ _))
  have hdist_v : dist (projectedSphereVertex P hd1 hp₀ hρ v) u_max < (Real.pi / 2) * ρ := by
    rw [← hx_proj, projectedSphereVertex,
      dist_boundaryRoundSphereHomeomorphDim_eq_mul_angle P hd1 hp₀ hρ]
    change ρ * InnerProductGeometry.angle (v.1 - p₀) (x_max.val - p₀) < (Real.pi / 2) * ρ
    nlinarith [mul_lt_mul_of_pos_left hang_lt hρ]
  rw [hR_eq]
  exact (nearestSphericalVertexDist_le_vertex P hd hp₀ hρ u_max v).trans_lt hdist_v

-- tier: T1
theorem sphericalVertexDiam_bounds {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    Real.pi * ρ - sphericalVoronoiRadius P hd hp₀ hρ ≤ sphericalVertexDiam P hd hp₀ hρ ∧
      sphericalVertexDiam P hd hp₀ hρ ≤ Real.pi * ρ := by
  have hd1 : 1 ≤ d := by omega
  set c' := sphereCenterDim hd1 p₀
  set D_S := sphericalVoronoiDiscretization P hd hp₀ hρ
  have hupper : sphericalVertexDiam P hd hp₀ hρ ≤ Real.pi * ρ := by
    refine Metric.diam_le_of_forall_dist_le (mul_nonneg Real.pi_pos.le hρ.le) fun x _ y _ ↦ ?_
    change dist x.1 y.1 ≤ Real.pi * ρ
    rw [RoundSphere.dist_eq_mul_angle hρ, mul_comm]
    exact mul_le_mul_of_nonneg_right (InnerProductGeometry.angle_le_pi _ _) hρ.le
  refine ⟨?_, hupper⟩
  obtain ⟨v₀⟩ := (inferInstance : Nonempty P.Vertex)
  let z₀ := projectedSphereVertex P hd1 hp₀ hρ v₀
  have hz₀_norm : ‖z₀.val - c'‖ = ρ := z₀.norm_val_sub_center
  let z_anti : RoundSphere (d - 1) c' ρ :=
    RoundSphere.ofSphere ⟨c' - (z₀.val - c'), by
      rw [Metric.mem_sphere, dist_eq_norm, sub_sub_cancel_left, norm_neg, hz₀_norm]⟩
  have hanti_dist : dist z₀ z_anti = Real.pi * ρ := by
    rw [RoundSphere.dist_eq_mul_angle hρ]
    have hsub : z_anti.val - c' = -(z₀.val - c') := by
      change (c' - (z₀.val - c')) - c' = -(z₀.val - c')
      abel
    have hne : z₀.val - c' ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero] at hz₀_norm
      exact hρ.ne hz₀_norm
    change ρ * InnerProductGeometry.angle (z₀.val - c') (z_anti.val - c') = Real.pi * ρ
    rw [hsub, InnerProductGeometry.angle_comm,
      InnerProductGeometry.angle_neg_self_of_ne_zero hne, mul_comm]
  obtain ⟨v₁, hv₁⟩ := exists_vertex_dist_eq_nearestSphericalVertexDist P hd hp₀ hρ z_anti
  have hv₁_le : dist (projectedSphereVertex P hd1 hp₀ hρ v₁) z_anti ≤
      sphericalVoronoiRadius P hd hp₀ hρ := by
    rw [hv₁]
    exact nearestSphericalVertexDist_le_sphericalVoronoiRadius P hd hp₀ hρ z_anti
  let n₀ := vertexEquivSphericalNetCarrier P hd hp₀ hρ v₀
  let n₁ := vertexEquivSphericalNetCarrier P hd hp₀ hρ v₁
  have h01_le_diam : dist z₀ (projectedSphereVertex P hd1 hp₀ hρ v₁) ≤
      sphericalVertexDiam P hd hp₀ hρ := by
    have heq : dist z₀ (projectedSphereVertex P hd1 hp₀ hρ v₁) = dist n₀ n₁ := by
      change dist z₀ _ = dist n₀.1 n₁.1
      rw [coe_vertexEquivSphericalNetCarrier, coe_vertexEquivSphericalNetCarrier]
    rw [heq, sphericalVertexDiam]
    exact Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ (mem_univ n₀) (mem_univ n₁)
  have htri : dist z₀ z_anti ≤
      dist z₀ (projectedSphereVertex P hd1 hp₀ hρ v₁) +
        dist (projectedSphereVertex P hd1 hp₀ hρ v₁) z_anti :=
    dist_triangle _ _ _
  linarith

-- tier: T1
private theorem jung_ratio_mono_of_le {m k : ℕ} (hmk : m ≤ k) :
    (m : ℝ) / (2 * ((m : ℝ) + 1)) ≤ (k : ℝ) / (2 * ((k : ℝ) + 1)) := by
  have hm1 : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
  have hk1 : (0 : ℝ) < 2 * ((k : ℝ) + 1) := by positivity
  have hmk_r : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hmk
  rw [div_le_div_iff₀ hm1 hk1]
  nlinarith

/-- **Simplicial Spherical Jung Bound** (`lem_spherical_jung_voronoi_radius` Part 3,
V7 Lemma 22(2), L1902–1932): for every simplicial $d$-polytope `P : ConvexPolytope d` (`3 ≤ d`),
`p₀ ∈ interior P.carrier`, and `0 < ρ` with
$L_S := \text{`maxSphericalEdgeLength P _ p₀ ρ`} < \frac{\pi}{2}\rho$,
$$R_S(P; p_0, \rho) \le
  \rho \arcsin\!\left(\sqrt{\frac{2(d - 1)}{d}}\,\sin\!\left(\frac{L_S}{2\rho}\right)\right).$$ -/
theorem sphericalVoronoiRadius_le_spherical_jung {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ)
    (hS : IsSimplicialPolytope P)
    (hLS : maxSphericalEdgeLength P (by omega) p₀ ρ < (Real.pi / 2) * ρ) :
    let L_S := maxSphericalEdgeLength P (by omega) p₀ ρ
    sphericalVoronoiRadius P hd hp₀ hρ ≤
      ρ * Real.arcsin (Real.sqrt (2 * ((d : ℝ) - 1) / (d : ℝ)) * Real.sin (L_S / (2 * ρ))) := by
  dsimp only
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set L_S := maxSphericalEdgeLength P hd1 p₀ ρ
  have hLS_pos : 0 < L_S := maxSphericalEdgeLength_pos P hd2 hp₀ hρ
  set α_half := L_S / (2 * ρ)
  have hα_pos : 0 < α_half := div_pos hLS_pos (mul_pos two_pos hρ)
  have h2α_lt : L_S / ρ < Real.pi / 2 := (div_lt_iff₀ hρ).mpr hLS
  have hα_lt_pi2 : α_half < Real.pi / 2 := by
    have h2 : 2 * α_half = L_S / ρ := by dsimp [α_half]; field_simp
    linarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin α_half :=
    Real.sin_pos_of_pos_of_lt_pi hα_pos (hα_lt_pi2.trans (by linarith [Real.pi_pos]))
  set D_chord : ℝ := 2 * Real.sin α_half
  have hD_pos : 0 < D_chord := mul_pos two_pos hsin_pos
  set r_Euc : ℝ := Real.sqrt (2 * ((d : ℝ) - 1) / (d : ℝ)) * Real.sin α_half
  have hr_Euc_nn : 0 ≤ r_Euc := by positivity
  have hr_Euc_sq_lt1 : r_Euc ^ 2 < 1 := by
    have hcos_pos : 0 < Real.cos (L_S / ρ) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [div_pos hLS_pos hρ, Real.pi_pos], h2α_lt⟩
    have h2α : 2 * α_half = L_S / ρ := by dsimp [α_half]; field_simp
    have hcos2 := Real.cos_two_mul α_half
    rw [h2α] at hcos2
    have hsin2_lt : 2 * Real.sin α_half ^ 2 < 1 := by
      linarith [Real.sin_sq_add_cos_sq α_half, hcos_pos, hcos2]
    have hfac_lt1 : ((d : ℝ) - 1) / (d : ℝ) < 1 :=
      (div_lt_one hd_pos).mpr (by linarith)
    have hfac_pos : 0 < ((d : ℝ) - 1) / (d : ℝ) := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      exact div_pos (by linarith) hd_pos
    have hfac_nn : 0 ≤ 2 * ((d : ℝ) - 1) / (d : ℝ) := by
      rw [mul_div_assoc]
      linarith [hfac_pos]
    calc r_Euc ^ 2
        = (2 * ((d : ℝ) - 1) / (d : ℝ)) * Real.sin α_half ^ 2 := by
          dsimp [r_Euc]
          rw [mul_pow, Real.sq_sqrt hfac_nn]
      _ = (((d : ℝ) - 1) / (d : ℝ)) * (2 * Real.sin α_half ^ 2) := by ring
      _ < 1 := by nlinarith [sq_pos_of_pos hsin_pos]
  have hr_Euc_le1 : r_Euc ≤ 1 := by nlinarith [hr_Euc_nn]
  have h1mr_nn : 0 ≤ 1 - r_Euc ^ 2 := by linarith
  -- Unit radial vector helper `uVec y = ‖y - p₀‖⁻¹ • (y - p₀)`.
  let uVec : Euc d → Euc d := fun y ↦ ‖y - p₀‖⁻¹ • (y - p₀)
  have huVec_norm : ∀ {y : Euc d}, y ∈ frontier P.carrier → ‖uVec y‖ = 1 := fun {y} hy ↦ by
    have hy_pos : 0 < ‖y - p₀‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (frontier_ne_center hp₀ hy))
    dsimp [uVec]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']
  -- Bound `sphericalVoronoiRadius` pointwise over `u_sph : RoundSphere ...`:
  refine sphericalVoronoiRadius_le_of_forall P hd hp₀ hρ fun u_sph ↦ ?_
  let projS := boundaryRoundSphereHomeomorphDim P hd1 hp₀ hρ
  let x : BoundaryPoint P := projS.symm u_sph
  have hx_proj : projS x = u_sph := projS.apply_symm_apply u_sph
  have hxU : x ∈ ⋃ F ∈ P.facets, facetSet P F := by
    rw [biUnion_facetSet_eq_univ P]; exact mem_univ x
  obtain ⟨F, -, hxF⟩ := mem_iUnion₂.mp hxU
  -- Step 1: Apply Euclidean Jung's theorem in the `(≤ d - 1)`-dimensional span of unit vertex
  -- differences `{uVec v.1 - uVec v₀.1 | v ∈ F.vertices.erase v₀}`.
  obtain ⟨v₀, hv₀⟩ := F.vertices_nonempty
  let S_diff : Finset (Euc d) := (F.vertices.erase v₀).image (fun v ↦ uVec v.1 - uVec v₀.1)
  let W_sub : Submodule ℝ (Euc d) := Submodule.span ℝ (S_diff : Set (Euc d))
  have hcard_erase : (F.vertices.erase v₀).card = d - 1 := by
    rw [Finset.card_erase_of_mem hv₀, hS.facet_card_eq F]
  have hW_finrank : Module.finrank ℝ W_sub ≤ d - 1 := by
    calc Module.finrank ℝ W_sub
        ≤ S_diff.card := finrank_span_finset_le_card S_diff
      _ ≤ (F.vertices.erase v₀).card := Finset.card_image_le
      _ = d - 1 := hcard_erase
  have hmem_W : ∀ v ∈ F.vertices, uVec v.1 - uVec v₀.1 ∈ W_sub := fun v hv ↦ by
    by_cases hvv₀ : v = v₀
    · subst hvv₀; rw [sub_self]; exact W_sub.zero_mem
    · exact Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hvv₀, hv⟩)))
  let toW : {v : P.Vertex // v ∈ F.vertices} → W_sub :=
    fun v ↦ ⟨uVec v.1.1 - uVec v₀.1, hmem_W v.1 v.2⟩
  let SW : Set W_sub := Set.range toW
  have hSW_ne : SW.Nonempty := ⟨toW ⟨v₀, hv₀⟩, ⟨⟨v₀, hv₀⟩, rfl⟩⟩
  have hSW_comp : IsCompact SW := (Set.finite_range toW).isCompact
  have hSW_diam : ∀ a ∈ SW, ∀ b ∈ SW, dist a b ≤ D_chord := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    rw [Subtype.dist_eq, dist_eq_norm]
    have hsub : (toW u : Euc d) - (toW v : Euc d) = uVec u.1.1 - uVec v.1.1 := by
      change (uVec u.1.1 - uVec v₀.1) - (uVec v.1.1 - uVec v₀.1) = _
      abel
    rw [hsub]
    by_cases huv : u.1 = v.1
    · rw [huv, sub_self, norm_zero]; exact hD_pos.le
    · have hadj : P.oneSkeleton.Adj u.1 v.1 := hS.adj_of_mem_facet u.2 v.2 huv
      have hedg_le : vertexSphericalDist P p₀ ρ u.1 v.1 ≤ L_S :=
        edge_le_maxSphericalEdgeLength P hd1 p₀ ρ hadj
      have hu_n : ‖uVec u.1.1‖ = 1 := huVec_norm (P.vertex_mem_frontier hd1 u.1)
      have hv_n : ‖uVec v.1.1‖ = 1 := huVec_norm (P.vertex_mem_frontier hd1 v.1)
      set θ := InnerProductGeometry.angle (uVec u.1.1) (uVec v.1.1)
      have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg _ _
      have hθpi : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
      have hedg_eq : vertexSphericalDist P p₀ ρ u.1 v.1 = ρ * θ := by
        rw [← dist_projectedSphereVertex_eq_vertexSphericalDist P hd1 hp₀ hρ u.1 v.1,
          projectedSphereVertex, projectedSphereVertex,
          dist_boundaryRoundSphereHomeomorphDim_eq_mul_angle P hd1 hp₀ hρ]
        have hu_p : 0 < ‖u.1.1 - p₀‖ :=
          norm_pos_iff.mpr
            (sub_ne_zero.mpr (frontier_ne_center hp₀ (P.vertex_mem_frontier hd1 u.1)))
        have hv_p : 0 < ‖v.1.1 - p₀‖ :=
          norm_pos_iff.mpr
            (sub_ne_zero.mpr (frontier_ne_center hp₀ (P.vertex_mem_frontier hd1 v.1)))
        dsimp [θ, uVec, vertexBoundaryPoint]
        rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr hu_p),
          InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr hv_p)]
      have hθ_half_le : θ / 2 ≤ α_half := by
        have hθ_le : θ ≤ L_S / ρ := (le_div_iff₀' hρ).mpr (hedg_eq ▸ hedg_le)
        dsimp [α_half]
        have hdiv : (L_S / ρ) / 2 = L_S / (2 * ρ) := by ring
        linarith
      have hchord_sq : ‖uVec u.1.1 - uVec v.1.1‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
        rw [norm_sub_sq_real, hu_n, hv_n,
          InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hu_n hv_n]
        have hcos2 := Real.cos_two_mul (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rw [h2] at hcos2
        linarith [Real.sin_sq_add_cos_sq (θ / 2)]
      have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hchord : ‖uVec u.1.1 - uVec v.1.1‖ = 2 * Real.sin (θ / 2) :=
        (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hchord_sq
      rw [hchord]
      exact mul_le_mul_of_nonneg_left
        (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hα_lt_pi2.le hθ_half_le) zero_le_two
  obtain ⟨zW, _, r, _, hr_le, hball_W⟩ :=
    thm_Jung_enclosing_radius hSW_ne hSW_comp hD_pos.le hSW_diam
  let z_Euc : Euc d := (zW : Euc d) + uVec v₀.1
  have hr_le_rEuc : r ≤ r_Euc := by
    have hrat_le : (Module.finrank ℝ W_sub : ℝ) / (2 * ((Module.finrank ℝ W_sub : ℝ) + 1)) ≤
        ((d : ℝ) - 1) / (2 * (d : ℝ)) := by
      have hmono := jung_ratio_mono_of_le hW_finrank
      have hcast1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub hd1, Nat.cast_one]
      rwa [hcast1, sub_add_cancel] at hmono
    have hrew : Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ))) * D_chord = r_Euc := by
      dsimp [D_chord, r_Euc]
      have hfac := v7_spherical_jung_factor_eq hd_pos.ne'
      have hj_nn : 0 ≤ ((d : ℝ) - 1) / (2 * (d : ℝ)) := by
        have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        exact div_nonneg (by linarith) (by positivity)
      have hsqrt : Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ))) * 2 =
          Real.sqrt (2 * ((d : ℝ) - 1) / (d : ℝ)) := by
        calc Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ))) * 2
            = Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ))) * Real.sqrt (2 ^ 2) := by
              rw [Real.sqrt_sq zero_le_two]
          _ = Real.sqrt ((((d : ℝ) - 1) / (2 * (d : ℝ))) * 4) := by
              rw [show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sqrt_mul hj_nn 4]
          _ = Real.sqrt (2 * ((d : ℝ) - 1) / (d : ℝ)) := by rw [hfac]
      calc Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ))) * (2 * Real.sin α_half)
          = (Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ))) * 2) * Real.sin α_half := by ring
        _ = Real.sqrt (2 * ((d : ℝ) - 1) / (d : ℝ)) * Real.sin α_half := by rw [hsqrt]
    exact hr_le.trans ((mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hrat_le) hD_pos.le).trans_eq
      hrew)
  have hball_u : ∀ v ∈ F.vertices, ‖uVec v.1 - z_Euc‖ ≤ r_Euc := fun v hv ↦ by
    have h1 := hball_W (toW ⟨v, hv⟩) ⟨⟨v, hv⟩, rfl⟩
    rw [Subtype.dist_eq, dist_eq_norm] at h1
    have hsub : (toW ⟨v, hv⟩ : Euc d) - (zW : Euc d) = uVec v.1 - z_Euc := by
      change (uVec v.1 - uVec v₀.1) - (zW : Euc d) = uVec v.1 - ((zW : Euc d) + uVec v₀.1)
      abel
    rw [hsub] at h1
    exact h1.trans hr_le_rEuc
  -- Step 2: Express the ray `x.val - p₀` as a positive multiple of a convex combination `w_c`
  -- of `{uVec v.1 | v ∈ F.vertices}`, and apply `convexComb_norm_sq_identity`.
  have hx_conv : x.val ∈ convexHull ℝ
      ((Subtype.val : P.Vertex → Euc d) '' (F.vertices : Set P.Vertex)) := by
    rwa [← F.carrier_eq_convexHull_vertices]
  rw [convexHull_eq] at hx_conv
  obtain ⟨ι, t, α, p, hα₀, hα₁, hp, hx_cm⟩ := hx_conv
  have hsum_x : ∑ i ∈ t, α i • p i = x.val := by
    rwa [Finset.centerMass_eq_of_sum_1 _ _ hα₁] at hx_cm
  have hp_mem : ∀ i ∈ t, ∃ v ∈ F.vertices, p i = v.1 := fun i hi ↦ by
    obtain ⟨v, hv, hvp⟩ := hp i hi
    exact ⟨v, Finset.mem_coe.mp hv, hvp.symm⟩
  have hp_front : ∀ i ∈ t, p i ∈ frontier P.carrier := fun i hi ↦ by
    obtain ⟨v, _, hvp⟩ := hp_mem i hi
    exact hvp ▸ P.vertex_mem_frontier hd1 v
  let β : ι → ℝ := fun i ↦ α i * ‖p i - p₀‖
  have hβ₀ : ∀ i ∈ t, 0 ≤ β i := fun i hi ↦ mul_nonneg (hα₀ i hi) (norm_nonneg _)
  have hray_eq : ∑ i ∈ t, β i • uVec (p i) = x.val - p₀ := by
    calc ∑ i ∈ t, β i • uVec (p i)
        = ∑ i ∈ t, α i • (p i - p₀) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hpos : 0 < ‖p i - p₀‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr (frontier_ne_center hp₀ (hp_front i hi)))
          dsimp [β, uVec]
          rw [mul_smul, smul_inv_smul₀ hpos.ne']
      _ = (∑ i ∈ t, α i • p i) - (∑ i ∈ t, α i) • p₀ := by
          simp only [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul]
      _ = x.val - p₀ := by rw [hsum_x, hα₁, one_smul]
  have hx_pos : 0 < ‖x.val - p₀‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (frontier_ne_center hp₀ x.mem_frontier))
  set B : ℝ := ∑ i ∈ t, β i
  have hB_pos : 0 < B := by
    have htri : ‖x.val - p₀‖ ≤ B := by
      rw [← hray_eq]
      calc ‖∑ i ∈ t, β i • uVec (p i)‖
          ≤ ∑ i ∈ t, ‖β i • uVec (p i)‖ := norm_sum_le t _
        _ = B := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hβ₀ i hi), huVec_norm (hp_front i hi),
            mul_one]
    exact hx_pos.trans_le htri
  let w : ι → ℝ := fun i ↦ β i / B
  have hw₀ : ∀ i ∈ t, 0 ≤ w i := fun i hi ↦ div_nonneg (hβ₀ i hi) hB_pos.le
  have hw₁ : ∑ i ∈ t, w i = 1 := by
    dsimp [w]
    rw [← Finset.sum_div, div_self hB_pos.ne']
  set w_c : Euc d := ∑ i ∈ t, w i • uVec (p i)
  have hBw : B • w_c = x.val - p₀ := by
    calc B • w_c = ∑ i ∈ t, B • ((β i / B) • uVec (p i)) := Finset.smul_sum
      _ = ∑ i ∈ t, β i • uVec (p i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [smul_smul, mul_div_cancel₀ _ hB_pos.ne']
      _ = x.val - p₀ := hray_eq
  have hw_c_norm_pos : 0 < ‖w_c‖ := by
    have hprod : B * ‖w_c‖ = ‖x.val - p₀‖ := by
      calc B * ‖w_c‖ = ‖B • w_c‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hB_pos]
        _ = ‖x.val - p₀‖ := by rw [hBw]
    exact (mul_pos_iff_of_pos_left hB_pos).mp (hprod ▸ hx_pos)
  set q : Euc d := uVec x.val
  have hq_norm : ‖q‖ = 1 := huVec_norm x.mem_frontier
  have hw_c_eq_q : w_c = ‖w_c‖ • q := by
    have hprod : B * ‖w_c‖ = ‖x.val - p₀‖ := by
      calc B * ‖w_c‖ = ‖B • w_c‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hB_pos]
        _ = ‖x.val - p₀‖ := by rw [hBw]
    have hsc : ‖w_c‖ * (B * ‖w_c‖)⁻¹ * B = 1 := by
      field_simp [hB_pos.ne', hw_c_norm_pos.ne']
    dsimp [q, uVec]
    rw [← hprod, ← hBw, smul_smul, smul_smul, hsc, one_smul]
  -- Apply `convexComb_norm_sq_identity` at `0` and at `z_Euc`:
  have hid0 := convexComb_norm_sq_identity t w (fun i ↦ uVec (p i)) hw₁ rfl (0 : Euc d)
  have hidz := convexComb_norm_sq_identity t w (fun i ↦ uVec (p i)) hw₁ rfl z_Euc
  have hsum_unit : ∑ i ∈ t, w i * ‖uVec (p i) - 0‖ ^ 2 = 1 := by
    calc ∑ i ∈ t, w i * ‖uVec (p i) - 0‖ ^ 2
        = ∑ i ∈ t, w i * 1 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [sub_zero, huVec_norm (hp_front i hi), one_pow]
      _ = 1 := by rw [← Finset.sum_mul, hw₁, one_mul]
  have hsum_z_le : ∑ i ∈ t, w i * ‖uVec (p i) - z_Euc‖ ^ 2 ≤ r_Euc ^ 2 := by
    calc ∑ i ∈ t, w i * ‖uVec (p i) - z_Euc‖ ^ 2
        ≤ ∑ i ∈ t, w i * r_Euc ^ 2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          obtain ⟨v, hvF, hvp⟩ := hp_mem i hi
          have hb := hvp ▸ hball_u v hvF
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) (hw₀ i hi)
      _ = r_Euc ^ 2 := by rw [← Finset.sum_mul, hw₁, one_mul]
  have hnorm_wc_ge_sq : 1 - r_Euc ^ 2 ≤ ‖w_c‖ ^ 2 := by
    rw [hsum_unit, sub_zero] at hid0
    nlinarith [sq_nonneg ‖w_c - z_Euc‖, hid0, hidz, hsum_z_le]
  have hnorm_wc_ge : Real.sqrt (1 - r_Euc ^ 2) ≤ ‖w_c‖ :=
    (Real.sqrt_le_sqrt hnorm_wc_ge_sq).trans_eq (Real.sqrt_sq hw_c_norm_pos.le)
  -- Step 3: Average inner product `∑ w_i ⟪uVec (p_i), q⟫ = ‖w_c‖` yields `v ∈ F.vertices` with
  -- `⟪uVec v.1, q⟫ ≥ √(1 - r_Euc^2) = cos(arcsin r_Euc)`.
  have hsum_inner : ∑ i ∈ t, w i * ⟪uVec (p i), q⟫ = ‖w_c‖ := by
    set s_n : ℝ := ‖w_c‖
    have hwc_sn : w_c = s_n • q := hw_c_eq_q
    calc ∑ i ∈ t, w i * ⟪uVec (p i), q⟫
        = ∑ i ∈ t, ⟪w i • uVec (p i), q⟫ :=
          Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left (uVec (p i)) q (w i)).symm
      _ = ⟪w_c, q⟫ := (sum_inner t _ q).symm
      _ = s_n := by
          rw [hwc_sn, real_inner_smul_left, real_inner_self_eq_norm_sq, hq_norm, one_pow, mul_one]
  have hex_i : ∃ i ∈ t, ‖w_c‖ ≤ ⟪uVec (p i), q⟫ := by
    by_contra hlt
    push Not at hlt
    have hex_wpos : ∃ i₀ ∈ t, 0 < w i₀ := by
      by_contra hz
      push Not at hz
      have h0 : ∑ i ∈ t, w i = 0 := Finset.sum_eq_zero fun i hi ↦ le_antisymm (hz i hi) (hw₀ i hi)
      linarith
    obtain ⟨i₀, hi₀t, hi₀pos⟩ := hex_wpos
    have hstrict : ∑ i ∈ t, w i * ⟪uVec (p i), q⟫ < ∑ i ∈ t, w i * ‖w_c‖ :=
      Finset.sum_lt_sum (fun i hi ↦ mul_le_mul_of_nonneg_left (hlt i hi).le (hw₀ i hi))
        ⟨i₀, hi₀t, mul_lt_mul_of_pos_left (hlt i₀ hi₀t) hi₀pos⟩
    rw [← Finset.sum_mul, hw₁, one_mul] at hstrict
    linarith
  obtain ⟨i, hit, hi_ge⟩ := hex_i
  obtain ⟨v, _, hvp⟩ := hp_mem i hit
  have hv_inner_ge : Real.cos (Real.arcsin r_Euc) ≤ ⟪uVec v.1, q⟫ := by
    rw [Real.cos_arcsin]
    exact hnorm_wc_ge.trans (hvp ▸ hi_ge)
  have hv_norm1 : ‖uVec v.1‖ = 1 := huVec_norm (P.vertex_mem_frontier hd1 v)
  have harcsin_nn : 0 ≤ Real.arcsin r_Euc := Real.arcsin_nonneg.mpr hr_Euc_nn
  have harcsin_le_pi : Real.arcsin r_Euc ≤ Real.pi :=
    (Real.arcsin_le_pi_div_two r_Euc).trans (by linarith [Real.pi_pos])
  have hang_le : InnerProductGeometry.angle (uVec v.1) q ≤ Real.arcsin r_Euc := by
    rw [InnerProductGeometry.angle, hv_norm1, hq_norm, mul_one, div_one]
    calc Real.arccos ⟪uVec v.1, q⟫
        ≤ Real.arccos (Real.cos (Real.arcsin r_Euc)) := Real.arccos_le_arccos hv_inner_ge
      _ = Real.arcsin r_Euc := Real.arccos_cos harcsin_nn harcsin_le_pi
  refine ⟨v, ?_⟩
  rw [← hx_proj, projectedSphereVertex,
    dist_boundaryRoundSphereHomeomorphDim_eq_mul_angle P hd1 hp₀ hρ]
  have hv_pos : 0 < ‖v.1 - p₀‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (frontier_ne_center hp₀ (P.vertex_mem_frontier hd1 v)))
  have hang_eq : InnerProductGeometry.angle (v.1 - p₀) (x.val - p₀) =
      InnerProductGeometry.angle (uVec v.1) q := by
    dsimp [uVec, q]
    rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr hv_pos),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr hx_pos)]
  change ρ * InnerProductGeometry.angle (v.1 - p₀) (x.val - p₀) ≤ ρ * Real.arcsin r_Euc
  rw [hang_eq]
  exact mul_le_mul_of_nonneg_left hang_le hρ.le

/-- **Spherical Jung & Voronoi Covering Radius Lemma (`lem_spherical_jung_voronoi_radius`,
V7 Lemma 22(2), `AlexandrovSpectralPolytopes-V7-2026.tex` L1892–1932)**:
for every full-dimensional compact convex $d$-polytope `P : ConvexPolytope d` (`3 ≤ d`),
`p₀ ∈ interior P.carrier`, and `0 < ρ`, the spherical Voronoi discretization
`sphericalVertexMMS P hd hp₀ hρ` ($(V', d_S, m_V^S)$) satisfies:
1. unconditional full support $\operatorname{supp}(m_V^S) = V'$ and strict mass positivity
   $m_V^S(\{v'\}) > 0$;
2. unconditional strict covering-radius and projected-diameter bounds
   $0 < R_S(P; p_0, \rho) < \frac{\pi}{2}\rho$ and
   $\pi\rho - R_S(P; p_0, \rho) \le D_{V'}^S \le \pi\rho$;
3. when `IsSimplicialPolytope P` and
   $L_S := \text{`maxSphericalEdgeLength P _ p₀ ρ`} < \frac{\pi}{2}\rho$, the **Spherical Jung
   Bound**
   $$R_S(P; p_0, \rho) \le
     \rho \arcsin\!\left(\sqrt{\frac{2(d - 1)}{d}}\,\sin\!\left(\frac{L_S}{2\rho}\right)\right).$$
-/
theorem lem_spherical_jung_voronoi_radius {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    let R_S := sphericalVoronoiRadius P hd hp₀ hρ
    let D_S := sphericalVertexDiam P hd hp₀ hρ
    let L_S := maxSphericalEdgeLength P (by omega) p₀ ρ
    ((sphericalVertexMMS P hd hp₀ hρ).support = Set.univ ∧
      ∀ v' : (sphericalVoronoiDiscretization P hd hp₀ hρ).NetCarrier,
        0 < (sphericalVertexMMS P hd hp₀ hρ).reference {v'}) ∧
    (0 < R_S ∧ R_S < (Real.pi / 2) * ρ) ∧
    (Real.pi * ρ - R_S ≤ D_S ∧ D_S ≤ Real.pi * ρ) ∧
    (IsSimplicialPolytope P → L_S < (Real.pi / 2) * ρ →
      R_S ≤ ρ * Real.arcsin (Real.sqrt (2 * ((d : ℝ) - 1) / (d : ℝ)) * Real.sin (L_S / (2 * ρ)))) :=
  ⟨⟨support_sphericalVertexMMS_eq_univ P hd hp₀ hρ,
      sphericalVertexMMS_singleton_pos P hd hp₀ hρ⟩,
    ⟨sphericalVoronoiRadius_pos P hd hp₀ hρ,
      sphericalVoronoiRadius_lt_pi_div_two_mul P hd hp₀ hρ⟩,
    sphericalVertexDiam_bounds P hd hp₀ hρ,
    fun hS hLS ↦ sphericalVoronoiRadius_le_spherical_jung P hd hp₀ hρ hS hLS⟩

end SphericalJung

/-! ### 4. V7 `MainTheorem B` (`thm_calibrated_rough_curvature_v7`, Parts 1–5, L1939–1979) -/

section MainTheoremB

/-- Normalized round-sphere `CD((d - 2) / ρ ^ 2, d - 1)` and `CD((d - 2) / ρ ^ 2, ∞)` for
`3 ≤ d` and `0 < ρ`. -/
theorem sphereProbMMS_dim_curvatureDimension {d : ℕ} (hd : 3 ≤ d) (p₀ : Euc d) {ρ : ℝ}
    (hρ : 0 < ρ) :
    let c' := sphereCenterDim (by omega) p₀
    let K_S := ((d : ℝ) - 2) / ρ ^ 2
    (SphereProbMMS (d - 1) c' ρ hρ).CurvatureDimension K_S ((d : ℝ) - 1) ∧
      (SphereProbMMS (d - 1) c' ρ hρ).CurvatureDimensionInfinity K_S := by
  dsimp only
  have hd1 : 1 ≤ d := by omega
  have hN1 : 1 ≤ d - 1 := by omega
  set c' := sphereCenterDim hd1 p₀
  have hcastN : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1, Nat.cast_one]
  have hcastK : (((d - 1 : ℕ) : ℝ) - 1) / ρ ^ 2 = ((d : ℝ) - 2) / ρ ^ 2 := by
    rw [hcastN]
    ring
  have hN_real : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hCD_sph : (SphereMMS (d - 1) c' ρ hρ).CurvatureDimension (((d : ℝ) - 2) / ρ ^ 2)
      ((d : ℝ) - 1) := by
    have h := sphere_curvatureDimension hN1 c' hρ
    rwa [hcastK, hcastN] at h
  have hCDinf_sph :
      (SphereMMS (d - 1) c' ρ hρ).CurvatureDimensionInfinity (((d : ℝ) - 2) / ρ ^ 2) := by
    have h := sphere_curvatureDimensionInfinity hN1 c' hρ
    rwa [hcastK] at h
  have hCD_prob : (SphereProbMMS (d - 1) c' ρ hρ).CurvatureDimension (((d : ℝ) - 2) / ρ ^ 2)
      ((d : ℝ) - 1) := by
    have h := (sphereToProbEquiv (d - 1) c' hρ).curvatureDimension hN_real hCD_sph
    simpa [one_pow, div_one] using h
  have hCDinf_prob :
      (SphereProbMMS (d - 1) c' ρ hρ).CurvatureDimensionInfinity (((d : ℝ) - 2) / ρ ^ 2) := by
    have h := (sphereToProbEquiv (d - 1) c' hρ).curvatureDimensionInfinity hCDinf_sph
    simpa [one_pow, div_one] using h
  exact ⟨hCD_prob, hCDinf_prob⟩

/-- **V7 `MainTheorem B` (`thm_calibrated_rough_curvature_v7`, `thm:calibrated-rough-curvature`,
Parts 1–5, `AlexandrovSpectralPolytopes-V7-2026.tex` L1939–1979)**:
let $P \subset \mathbb{R}^d$ ($d \ge 3$) be a full-dimensional compact convex $d$-polytope.
- **Parts (1)–(4)** (`thm_calibrated_rough_curvature`): on the intrinsic Alexandrov boundary
  discretization $(V, d_{\partial P}, m_V)$, weak $(4 R_{\partial P})\text{-}\mathsf{CD}(0, d - 1)$,
  strong $\sqrt{8 D_V R_{\partial P}}\text{-}\mathsf{CD}^s(0, d - 1)$,
  $h\text{-}\operatorname{Curv}(V, d_{\partial P}, m_V) \ge 0$ for all $h \ge 4 R_{\partial P}$,
  $\mathbb{D}((V, d_{\partial P}, m_V), (\partial P, d_{\partial P}, \mu)) \le R_{\partial P}$, and
  sharp vacuity calibration equivalences relative to `thm_sharp_vacuity_calibration`.
- **Part (5) (Positive Spherical-Projection Rough Curvature)**: for every interior center
  $p_0 \in \operatorname{int}(P)$ and sphere radius $\rho > 0$, the projected-vertex discretization
  `sphericalVertexMMS P hd hp₀ hρ` ($(V', d_S, m_V^S)$) on $S^{d-1}(p_0, \rho)$ with covering
  radius $R_S := \text{`sphericalVoronoiRadius P hd hp₀ hρ`}$ and strictly positive curvature
  $K_S := (d - 2) / \rho^2 > 0$ satisfies:
  * $0 < R_S < \frac{\pi}{2}\rho$ and $\pi\rho - R_S \le D_{V'}^S \le \pi\rho$
    (with Spherical Jung bound when `IsSimplicialPolytope P` and $L_S < \frac{\pi}{2}\rho$);
  * Sturm $\mathbb{D}$-distance bound $\mathbb{D}((V', d_S, m_V^S),
    (S^{d-1}(p_0, \rho), d_S, m_{S^{d-1}})) \le R_S$;
  * weak $(4 R_S)\text{-}\mathsf{CD}((d - 2)/\rho^2, d - 1)$ and
    $(4 R_S)\text{-}\operatorname{Curv}(V', d_S, m_V^S) \ge (d - 2)/\rho^2$ (and for all
    $h \ge 4 R_S$);
  * strong $\sqrt{8\pi\rho R_S}\text{-}\mathsf{CD}^s((d - 2)/\rho^2, d - 1)$ (and at the sharper
    projected-diameter scale $\sqrt{8 D_{V'}^S R_S} \le \sqrt{8\pi\rho R_S}$). -/
theorem thm_calibrated_rough_curvature_v7 {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) :
    let hd1 : 1 ≤ d := by omega
    let M_V := boundaryVertexMMS P hd1
    let R := boundaryVoronoiRadius P hd1
    let D_V := vertexBoundaryDiam P hd1
    -- Parts (1)–(4): Intrinsic boundary calibrated `K = 0` rough curvature
    (RoughCD M_V (4 * R) 0 ((d : ℝ) - 1) ∧
      RoughCDs M_V (Real.sqrt (8 * D_V * R)) 0 ((d : ℝ) - 1) ∧
      (∀ {h : ℝ}, 4 * R ≤ h → RoughCurv M_V h 0) ∧
      (TauCeti.sturmEDist 2 M_V.reference (BoundaryPolytopeMMS P).reference).toReal ≤ R ∧
      Metric.diam M_V.support = D_V ∧
      ((roughScaleRatioWeak P hd1 < 1 / 4 ↔ 4 * R < Metric.diam M_V.support / 4) ∧
        (roughScaleRatioWeak P hd1 < 1 / 4 ↔ 16 * R < D_V)) ∧
      ((roughScaleRatioStrong P hd1 < 1 / 2 ↔
          Real.sqrt (8 * D_V * R) < Metric.diam M_V.support / 2) ∧
        (roughScaleRatioStrong P hd1 < 1 / 2 ↔ 32 * R < D_V))) ∧
    -- Part (5): Positive spherical-projection rough curvature for any `p₀ ∈ int(P)` and `0 < ρ`
    (∀ {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ),
      let c' := sphereCenterDim hd1 p₀
      let D_disc := sphericalVoronoiDiscretization P hd hp₀ hρ
      let M_S := sphericalVertexMMS P hd hp₀ hρ
      let R_S := sphericalVoronoiRadius P hd hp₀ hρ
      let D_S := sphericalVertexDiam P hd hp₀ hρ
      let K_S := ((d : ℝ) - 2) / ρ ^ 2
      0 < K_S ∧
      (0 < R_S ∧ R_S < (Real.pi / 2) * ρ) ∧
      (Real.pi * ρ - R_S ≤ D_S ∧ D_S ≤ Real.pi * ρ) ∧
      TauCeti.sturmEDist 2 (SphereProbMMS (d - 1) c' ρ hρ).reference D_disc.discreteMeasure ≤
        ENNReal.ofReal R_S ∧
      (TauCeti.sturmEDist 2 M_S.reference (SphereProbMMS (d - 1) c' ρ hρ).reference).toReal ≤
        R_S ∧
      RoughCD M_S (4 * R_S) K_S ((d : ℝ) - 1) ∧
      RoughCurv M_S (4 * R_S) K_S ∧
      (∀ {h : ℝ}, 4 * R_S ≤ h → RoughCD M_S h K_S ((d : ℝ) - 1) ∧ RoughCurv M_S h K_S) ∧
      RoughCDs M_S (Real.sqrt (8 * D_S * R_S)) K_S ((d : ℝ) - 1) ∧
      RoughCDs M_S (Real.sqrt (8 * Real.pi * ρ * R_S)) K_S ((d : ℝ) - 1) ∧
      (IsSimplicialPolytope P → maxSphericalEdgeLength P hd1 p₀ ρ < (Real.pi / 2) * ρ →
        R_S ≤ ρ * Real.arcsin (Real.sqrt (2 * ((d : ℝ) - 1) / (d : ℝ)) *
          Real.sin (maxSphericalEdgeLength P hd1 p₀ ρ / (2 * ρ))))) := by
  refine ⟨thm_calibrated_rough_curvature P hd, ?_⟩
  intro p₀ hp₀ ρ hρ
  dsimp only
  have hd1 : 1 ≤ d := by omega
  set c' := sphereCenterDim hd1 p₀
  set D_disc := sphericalVoronoiDiscretization P hd hp₀ hρ
  set M_S := sphericalVertexMMS P hd hp₀ hρ
  set R_S := sphericalVoronoiRadius P hd hp₀ hρ
  set D_S := sphericalVertexDiam P hd hp₀ hρ
  set K_S := ((d : ℝ) - 2) / ρ ^ 2
  have hK_pos : 0 < K_S := v7_spherical_curv_pos hd hρ
  have hN_ge1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨_, hRS_bounds, hDS_bounds, hjung_simplicial⟩ :=
    lem_spherical_jung_voronoi_radius P hd hp₀ hρ
  obtain ⟨hCD_prob, hCDinf_prob⟩ := sphereProbMMS_dim_curvatureDimension hd p₀ hρ
  obtain ⟨hsturm_edist, hsturm_real⟩ := sturmDist_sphericalVertexMMS_le P hd hp₀ hρ
  have hweak_all : ∀ {h : ℝ}, 4 * R_S ≤ h →
      RoughCD M_S h K_S ((d : ℝ) - 1) ∧ RoughCurv M_S h K_S := by
    intro h hh
    have hh_nn : 0 ≤ h := by linarith [hRS_bounds.1]
    have hrad_le : D_disc.radius ≤ h / 4 := by
      change R_S ≤ h / 4
      linarith
    exact ⟨roughCD_of_voronoiDiscretization hN_ge1 hCD_prob D_disc hh,
      thm_BS_Stability (SphereProbMMS (d - 1) c' ρ hρ) hh_nn hCDinf_prob D_disc hrad_le⟩
  obtain ⟨hweak_0, hcurv_0⟩ := hweak_all (le_rfl : 4 * R_S ≤ 4 * R_S)
  have hDS_nn : 0 ≤ D_S := by
    have hlt := hRS_bounds.2
    linarith [hDS_bounds.1, Real.pi_pos]
  have hstrong_DS : RoughCDs M_S (Real.sqrt (8 * D_S * R_S)) K_S ((d : ℝ) - 1) := by
    have hs := roughCDs_of_roughCD_of_diam_le hDS_nn (by linarith [hRS_bounds.1]) hK_pos.le
      hN_ge1 (le_rfl : Metric.diam (Set.univ : Set D_disc.NetCarrier) ≤ D_S) hweak_0
    have hmul : 2 * D_S * (4 * R_S) = 8 * D_S * R_S := by ring
    rwa [hmul] at hs
  have hstrong_pi : RoughCDs M_S (Real.sqrt (8 * Real.pi * ρ * R_S)) K_S ((d : ℝ) - 1) := by
    have hs := roughCDs_of_roughCD_of_diam_le (mul_nonneg Real.pi_pos.le hρ.le)
      (by linarith [hRS_bounds.1]) hK_pos.le hN_ge1 hDS_bounds.2 hweak_0
    have hmul : 2 * (Real.pi * ρ) * (4 * R_S) = 8 * Real.pi * ρ * R_S := by ring
    rwa [hmul] at hs
  exact ⟨hK_pos, hRS_bounds, hDS_bounds, hsturm_edist, hsturm_real, hweak_0, hcurv_0, hweak_all,
    hstrong_DS, hstrong_pi, hjung_simplicial⟩

end MainTheoremB

/-! ### 5. Corollary 23 (`cor_spherical_proj_consequences`) & Linear-Objective Concentration -/

section PositiveConsequencesAndLinearObjective

-- tier: T1
theorem sphericalVoronoiRadius_le_of_epsNet {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) {ε : ℝ}
    (hNet : ∀ u : RoundSphere (d - 1) (sphereCenterDim (by omega) p₀) ρ,
      ∃ v : P.Vertex, dist (projectedSphereVertex P (by omega) hp₀ hρ v) u ≤ ε) :
    sphericalVoronoiRadius P hd hp₀ hρ ≤ ε :=
  sphericalVoronoiRadius_le_of_forall P hd hp₀ hρ hNet

-- tier: T1
theorem boltzmannEntropy_sphericalVertexMMS_ne_top {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ)
    (ν : Measure (sphericalVoronoiDiscretization P hd hp₀ hρ).NetCarrier)
    [IsProbabilityMeasure ν] :
    TauCeti.boltzmannEntropy (sphericalVertexMMS P hd hp₀ hρ).reference ν ≠ ⊤ := by
  have hm_pos := sphericalVertexMMS_singleton_pos P hd hp₀ hρ
  rw [(finite_discrete_entropies (sphericalVertexMMS P hd hp₀ hρ).reference ν hm_pos).2.2.2]
  exact EReal.coe_ne_top _

/-- **Corollary 23 (`cor_spherical_proj_consequences`, `cor:spherical-proj-consequences`,
`AlexandrovSpectralPolytopes-V7-2026.tex` L1981–2023)**:
for every full-dimensional compact convex $d$-polytope `P : ConvexPolytope d` (`3 ≤ d`),
`p₀ ∈ interior P.carrier`, and `0 < ρ`, setting `M_S := sphericalVertexMMS P hd hp₀ hρ`,
$R_S := \text{`sphericalVoronoiRadius P hd hp₀ hρ`}$,
$K_S := (d - 2) / \rho^2 > 0$, $h_{S, 0} := 4 R_S$, and $h_{S, s} := \sqrt{8\pi\rho R_S}$,
all five `[BS:09, B:14]` positive rough-curvature consequences (`thm_BS_B_positive_consequences`)
hold unconditionally on $(V', d_S, m_V^S)$:
1. **$h_{S, 0}$-Talagrand transportation-cost inequality**: for every probability measure $\nu$ on
   $V'$,
   $$d_W^{+4 R_S}(\nu, m_V^S) \le \rho \sqrt{\frac{2\,\operatorname{Ent}(\nu \mid m_V^S)}{d - 2}}
     = \sqrt{\frac{2\,\operatorname{Ent}(\nu \mid m_V^S)}{K_S}};$$
2. **Marton measure concentration & Gaussian tail**: for every $A \subseteq V'$ with
   $m_V^S(A) \ge 1 / 2$ and every $r \in \mathbb{R}$,
   $$1 - m_V^S(B_r^\circ(A)) \le
     \exp\!\left(-\frac{K_S}{2}
       \max\!\left(0, r - 8 R_S - \sqrt{\frac{2 \log 2}{K_S}}\right)^2\right),$$
   and $\alpha_{(V', d_S, m_V^S)}(r) \le \exp(-K_S r^2 / 8)$ for all
   $r \ge 2\sqrt{2 \log 2 / K_S} + 16 R_S$;
3. **Bobkov–Götze Lipschitz exponential integrability**: for every $L$-Lipschitz $\varphi \colon
   V' \to \mathbb{R}$ ($L \ge 0$) and $\xi > 0$,
   $$\int_{V'} e^{\xi \varphi} \, dm_V^S \le
     \exp\!\left(\xi \int_{V'} \varphi \, dm_V^S + \frac{\xi^2}{2 K_S} L^2 +
       4 R_S \xi L\right);$$
4. **Scale-covariant rough Brunn–Minkowski inequality** at $h_{S, s} = \sqrt{8\pi\rho R_S}$ for all
   nonempty subsets $A_0, A_1 \subseteq V'$, $t \in [0, 1]$, $N' \ge d - 1$, and $\zeta > h_{S, s}$;
5. **Rough Bonnet–Myers bound** $\operatorname{diam}(\operatorname{supp}[m_V^S], d_S) \le
   \sqrt{(d - 2) / K_S}\,\pi + h_{S, s} = \pi\rho + \sqrt{8\pi\rho R_S}$ and **spherical
   $\varepsilon$-net vanishing** ($R_S \le \varepsilon$ whenever $V'$ is an $\varepsilon$-net of
   $S^{d-1}(p_0, \rho)$). -/
theorem cor_spherical_proj_consequences {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    let D_disc := sphericalVoronoiDiscretization P hd hp₀ hρ
    let M_S := sphericalVertexMMS P hd hp₀ hρ
    let R_S := sphericalVoronoiRadius P hd hp₀ hρ
    let K_S := ((d : ℝ) - 2) / ρ ^ 2
    let h_S0 := 4 * R_S
    let h_Ss := Real.sqrt (8 * Real.pi * ρ * R_S)
    -- (1) `h_{S,0}`-Talagrand inequality (with automatic finite entropy on `V'`)
    (∀ (ν : Measure D_disc.NetCarrier) [IsProbabilityMeasure ν],
      perturbedWassersteinPlus h_S0 ν M_S.reference ≤
        Real.sqrt (2 * (TauCeti.boltzmannEntropy M_S.reference ν).toReal / K_S)) ∧
    -- (2) Marton measure concentration & Gaussian concentration function bound
    ((∀ {A : Set D_disc.NetCarrier}, 1 / 2 ≤ (M_S.reference A).toReal → ∀ r : ℝ,
        1 - (M_S.reference (Metric.thickening r A)).toReal ≤
          Real.exp (-(K_S / 2) *
            (max 0 (r - 8 * R_S - Real.sqrt (2 * Real.log 2 / K_S))) ^ 2)) ∧
      (∀ {r : ℝ}, 2 * Real.sqrt (2 * Real.log 2 / K_S) + 16 * R_S ≤ r →
        roughConcentrationFn M_S r ≤ Real.exp (-K_S * r ^ 2 / 8))) ∧
    -- (3) Bobkov–Götze Lipschitz MGF inequality
    (∀ {φ : D_disc.NetCarrier → ℝ} {L : ℝ}, 0 ≤ L →
      (∀ x y : D_disc.NetCarrier, |φ x - φ y| ≤ L * dist x y) →
      ∀ {ξ : ℝ}, 0 < ξ →
        ∫ x, Real.exp (ξ * φ x) ∂M_S.reference ≤
          Real.exp (ξ * ∫ x, φ x ∂M_S.reference + ξ ^ 2 / (2 * K_S) * L ^ 2 + h_S0 * ξ * L)) ∧
    -- (4) Scale-covariant rough Brunn–Minkowski inequality at `h_{S,s}`
    (∀ {A₀ A₁ : Set D_disc.NetCarrier}, A₀.Nonempty → A₁.Nonempty →
      ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ∀ {N' : ℝ}, (d : ℝ) - 1 ≤ N' → ∀ {ζ : ℝ}, h_Ss < ζ →
        (TauCeti.distortionTau K_S N' (1 - t) (roughThetaSet K_S h_Ss A₀ A₁)).toReal *
            (M_S.reference A₀).toReal ^ (1 / N') +
          (TauCeti.distortionTau K_S N' t (roughThetaSet K_S h_Ss A₀ A₁)).toReal *
            (M_S.reference A₁).toReal ^ (1 / N') ≤
          (M_S.reference (roughIntermediateSet t ζ A₀ A₁)).toReal ^ (1 / N') +
            (h_Ss / ζ) ^ (2 * (1 - 1 / N'))) ∧
    -- (5) Bonciocat rough Bonnet–Myers bound & spherical `ε`-net vanishing `R_S ≤ ε`
    (Metric.diam M_S.support ≤ Real.sqrt (((d : ℝ) - 2) / K_S) * Real.pi + h_Ss ∧
      Metric.diam M_S.support ≤ Real.pi * ρ + h_Ss ∧
      ∀ {ε : ℝ},
        (∀ u : RoundSphere (d - 1) (sphereCenterDim (by omega) p₀) ρ,
          ∃ v : P.Vertex, dist (projectedSphereVertex P (by omega) hp₀ hρ v) u ≤ ε) →
        R_S ≤ ε) := by
  dsimp only
  set D_disc := sphericalVoronoiDiscretization P hd hp₀ hρ
  set M_S := sphericalVertexMMS P hd hp₀ hρ
  set R_S := sphericalVoronoiRadius P hd hp₀ hρ
  set K_S := ((d : ℝ) - 2) / ρ ^ 2
  set h_S0 := 4 * R_S
  set h_Ss := Real.sqrt (8 * Real.pi * ρ * R_S)
  obtain ⟨hK_pos, hRS_bounds, _, _, _, _, hCurv0, _, _, hCDs_pi, _⟩ :=
    (thm_calibrated_rough_curvature_v7 P hd).2 hp₀ hρ
  obtain ⟨hTal, hConc, hMGF, hBM_ineq, hBonnetMyers⟩ := thm_BS_B_positive_consequences M_S
  have hbdd : Bornology.IsBounded M_S.support :=
    BoundedSpace.bounded_univ.subset (subset_univ _)
  have hh0_nn : 0 ≤ h_S0 := by dsimp [h_S0]; linarith [hRS_bounds.1]
  have hhs_pos : 0 < h_Ss := by
    dsimp [h_Ss]
    exact Real.sqrt_pos.mpr (mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hρ) hRS_bounds.1)
  have hN_ge1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ν _
    exact hTal hbdd hK_pos hCurv0 ν (boltzmannEntropy_sphericalVertexMMS_ne_top P hd hp₀ hρ ν)
  · obtain ⟨hMarton, hAlpha⟩ := hConc hbdd hK_pos hh0_nn hCurv0
    refine ⟨fun {A} hA r ↦ ?_, fun {r} hr ↦ ?_⟩
    · have h2h : 2 * h_S0 = 8 * R_S := by dsimp [h_S0]; ring
      simpa [h2h] using hMarton (DiscreteMeasurableSpace.forall_measurableSet A) hA r
    · have h4h : 4 * h_S0 = 16 * R_S := by dsimp [h_S0]; ring
      dsimp only [K_S] at hr
      exact hAlpha (by linarith)
  · intro φ L hL hφ ξ hξ
    exact hMGF hbdd hK_pos hh0_nn hCurv0 hL hφ hξ
  · intro A₀ A₁ hA₀_ne hA₁_ne t ht N' hN' ζ hζ
    obtain ⟨x₀, hx₀⟩ := hA₀_ne
    obtain ⟨x₁, hx₁⟩ := hA₁_ne
    have hm₀ : M_S.reference A₀ ≠ 0 :=
      ((sphericalVertexMMS_singleton_pos P hd hp₀ hρ x₀).trans_le
        (measure_mono (Set.singleton_subset_iff.mpr hx₀))).ne'
    have hm₁ : M_S.reference A₁ ≠ 0 :=
      ((sphericalVertexMMS_singleton_pos P hd hp₀ hρ x₁).trans_le
        (measure_mono (Set.singleton_subset_iff.mpr hx₁))).ne'
    exact hBM_ineq hhs_pos.le hN_ge1 hCDs_pi A₀.toFinite.isCompact A₁.toFinite.isCompact
      hm₀ hm₁ ht hN' hζ
  · have hbm_raw := hBonnetMyers hhs_pos hK_pos hN_ge1 hCDs_pi
    have hsub1 : ((d : ℝ) - 1) - 1 = (d : ℝ) - 2 := by ring
    rw [hsub1] at hbm_raw
    have hd2_ne : (d : ℝ) - 2 ≠ 0 := by
      have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hrad_eq : Real.sqrt (((d : ℝ) - 2) / K_S) * Real.pi = Real.pi * ρ := by
      have hdiv : ((d : ℝ) - 2) / K_S = ρ ^ 2 := by
        dsimp [K_S]
        field_simp [hd2_ne, hρ.ne']
      rw [hdiv, Real.sqrt_sq hρ.le, mul_comm]
    exact ⟨hbm_raw, hrad_eq ▸ hbm_raw,
      fun hNet ↦ sphericalVoronoiRadius_le_of_epsNet P hd hp₀ hρ hNet⟩

/-- Pulled-back linear objective $\varphi_c(u) := \langle c, \Pi_{p_0, \rho}^{-1}(u) - p_0 \rangle$
on `(sphericalVoronoiDiscretization P hd hp₀ hρ).NetCarrier` (`3 ≤ d`, V7 §1 L363–375). -/
def sphericalLinearObjective {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) (c : Euc d)
    (u : (sphericalVoronoiDiscretization P hd hp₀ hρ).NetCarrier) : ℝ :=
  ⟪c, ((boundaryRoundSphereHomeomorphDim P (by omega) hp₀ hρ).symm u.1).val - p₀⟫

-- tier: T1
@[simp]
theorem sphericalLinearObjective_vertex {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) (c : Euc d)
    (v : P.Vertex) :
    sphericalLinearObjective P hd hp₀ hρ c (vertexEquivSphericalNetCarrier P hd hp₀ hρ v) =
      ⟪c, v.1 - p₀⟫ := by
  unfold sphericalLinearObjective
  rw [coe_vertexEquivSphericalNetCarrier, projectedSphereVertex, Homeomorph.symm_apply_apply]
  rfl

-- tier: T1
private theorem sphericalLinearObjective_neg {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) (c : Euc d)
    (u : (sphericalVoronoiDiscretization P hd hp₀ hρ).NetCarrier) :
    sphericalLinearObjective P hd hp₀ hρ (-c) u = -sphericalLinearObjective P hd hp₀ hρ c u :=
  inner_neg_left c _

/-- **Linear-Objective Sub-Gaussian Concentration (`cor_linear_objective_subgaussian_concentration`,
`AlexandrovSpectralPolytopes-V7-2026.tex` §1 L363–375)**:
for every full-dimensional compact convex $d$-polytope `P : ConvexPolytope d` (`3 ≤ d`),
interior center `p₀ ∈ interior P.carrier` with
`closedBall p₀ r_in ⊆ P.carrier ⊆ closedBall p₀ R_out`
(`0 < r_in ≤ R_out`), sphere radius `0 < ρ`, and objective vector `c : Euc d`, the pulled-back
linear functional $\varphi_c(u) = \langle c, \Pi_{p_0, \rho}^{-1}(u) - p_0 \rangle$ (`= \langle c,
v - p_0 \rangle` at each projected vertex $u = \Pi_{p_0, \rho}(v)$) on
`M_S := sphericalVertexMMS P hd hp₀ hρ` satisfies:
1. **Exact radial-pullback Lipschitz bound**:
   $|\varphi_c(u) - \varphi_c(w)| \le \frac{R_{\mathrm{out}}^2}{\rho\,r_{\mathrm{in}}}\,\|c\|_2\,
   d_S(u, w)$;
2. **$\rho$-independent $O((d - 2)^{-1/2})$ sub-Gaussian MGF bound**: for all $\xi > 0$,
   $$\int_{V'} \exp(\xi \varphi_c) \, dm_V^S \le
     \exp\!\left(\xi \int_{V'} \varphi_c \, dm_V^S +
       \frac{R_{\mathrm{out}}^4 \|c\|_2^2}{2 (d - 2) r_{\mathrm{in}}^2}\,\xi^2 +
       4\,\frac{R_S}{\rho}\,\frac{R_{\mathrm{out}}^2 \|c\|_2}{r_{\mathrm{in}}}\,\xi\right);$$
3. **One-sided & two-sided Chernoff sub-Gaussian tail bounds**: for every $s \ge 0$, setting
   $\mu_c := \int_{V'} \varphi_c \, dm_V^S$ and
   $\mathrm{err}_c := 4 (R_S / \rho) (R_{\mathrm{out}}^2 / r_{\mathrm{in}}) \|c\|_2$,
   $$m_V^S\{u \in V' \mid \varphi_c(u) - \mu_c \ge \mathrm{err}_c + s\} \le
     \exp\!\left(-\frac{(d - 2)\,r_{\mathrm{in}}^2\,s^2}{2\,R_{\mathrm{out}}^4\,\|c\|_2^2}\right)$$
   and
   $$m_V^S\{u \in V' \mid |\varphi_c(u) - \mu_c| \ge \mathrm{err}_c + s\} \le
     2 \exp\!\left(
       -\frac{(d - 2)\,r_{\mathrm{in}}^2\,s^2}{2\,R_{\mathrm{out}}^4\,\|c\|_2^2}\right);$$
4. **$\rho$-independent Marton median concentration**: for every median level $\mathrm{med} \in
   \mathbb{R}$ with $m_V^S\{\varphi_c \le \mathrm{med}\} \ge 1 / 2$ and every $s > 0$ (`c ≠ 0`),
   $$m_V^S\{u \in V' \mid \mathrm{med} + s \le \varphi_c(u)\} \le
     \exp\!\left(-\frac{d - 2}{2}
       \max\!\left(0, \frac{r_{\mathrm{in}}\,s}{R_{\mathrm{out}}^2\,\|c\|_2} -
         \frac{8 R_S}{\rho} - \sqrt{\frac{2 \log 2}{d - 2}}\right)^2\right).$$ -/
theorem cor_linear_objective_subgaussian_concentration {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {r_in R_out ρ : ℝ}
    (hr : 0 < r_in) (hrR : r_in ≤ R_out)
    (h_in : Metric.closedBall p₀ r_in ⊆ P.carrier)
    (h_out : P.carrier ⊆ Metric.closedBall p₀ R_out)
    (hρ : 0 < ρ) (c : Euc d) :
    let D_disc := sphericalVoronoiDiscretization P hd hp₀ hρ
    let M_S := sphericalVertexMMS P hd hp₀ hρ
    let R_S := sphericalVoronoiRadius P hd hp₀ hρ
    let φ_c := sphericalLinearObjective P hd hp₀ hρ c
    let L_c := (R_out ^ 2 / (ρ * r_in)) * ‖c‖
    let err_c := 4 * (R_S / ρ) * (R_out ^ 2 / r_in) * ‖c‖
    -- (1) Pointwise Lipschitz bound on `(V', d_S)`
    (∀ u w : D_disc.NetCarrier, |φ_c u - φ_c w| ≤ L_c * dist u w) ∧
    -- (2) `ρ`-independent sub-Gaussian MGF bound
    (∀ {ξ : ℝ}, 0 < ξ →
      ∫ u, Real.exp (ξ * φ_c u) ∂M_S.reference ≤
        Real.exp (ξ * ∫ u, φ_c u ∂M_S.reference +
          R_out ^ 4 * ‖c‖ ^ 2 / (2 * ((d : ℝ) - 2) * r_in ^ 2) * ξ ^ 2 + err_c * ξ)) ∧
    -- (3) One-sided and two-sided `O((d - 2)^{-1/2})` sub-Gaussian tail bounds
    (∀ {s : ℝ}, 0 ≤ s →
      let μ_c := ∫ u, φ_c u ∂M_S.reference
      let tail_exp := Real.exp (-(((d : ℝ) - 2) * r_in ^ 2 * s ^ 2) / (2 * R_out ^ 4 * ‖c‖ ^ 2))
      (M_S.reference {u : D_disc.NetCarrier | err_c + s ≤ φ_c u - μ_c}).toReal ≤ tail_exp ∧
        (M_S.reference {u : D_disc.NetCarrier | err_c + s ≤ |φ_c u - μ_c|}).toReal ≤
          2 * tail_exp) ∧
    -- (4) Marton median concentration bound (`ρ`-independent variance scale)
    (c ≠ 0 → ∀ {med s : ℝ},
      1 / 2 ≤ (M_S.reference {u : D_disc.NetCarrier | φ_c u ≤ med}).toReal → 0 < s →
      (M_S.reference {u : D_disc.NetCarrier | med + s ≤ φ_c u}).toReal ≤
        Real.exp (-(((d : ℝ) - 2) / 2) *
          (max 0 (r_in * s / (R_out ^ 2 * ‖c‖) - 8 * R_S / ρ -
            Real.sqrt (2 * Real.log 2 / ((d : ℝ) - 2)))) ^ 2)) := by
  dsimp only
  have hd2 : 2 ≤ d := by omega
  have hR : 0 < R_out := hr.trans_le hrR
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 2 := by
    have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  set D_disc := sphericalVoronoiDiscretization P hd hp₀ hρ
  set M_S := sphericalVertexMMS P hd hp₀ hρ
  set R_S := sphericalVoronoiRadius P hd hp₀ hρ
  obtain ⟨_, ⟨hMarton, _⟩, hMGF_gen, _, _⟩ := cor_spherical_proj_consequences P hd hp₀ hρ
  -- Helper proving Parts (1)–(2) & one-sided (3) for ANY `c' : Euc d` (so `-c` gives two-sided!):
  have h_for_vec : ∀ c' : Euc d,
      let φ' := sphericalLinearObjective P hd hp₀ hρ c'
      let L' := (R_out ^ 2 / (ρ * r_in)) * ‖c'‖
      let err' := 4 * (R_S / ρ) * (R_out ^ 2 / r_in) * ‖c'‖
      (∀ u w : D_disc.NetCarrier, |φ' u - φ' w| ≤ L' * dist u w) ∧
      (∀ {ξ : ℝ}, 0 < ξ →
        ∫ u, Real.exp (ξ * φ' u) ∂M_S.reference ≤
          Real.exp (ξ * ∫ u, φ' u ∂M_S.reference +
            R_out ^ 4 * ‖c'‖ ^ 2 / (2 * ((d : ℝ) - 2) * r_in ^ 2) * ξ ^ 2 + err' * ξ)) ∧
      (∀ {s : ℝ}, 0 ≤ s →
        (M_S.reference {u : D_disc.NetCarrier |
            err' + s ≤ φ' u - ∫ w, φ' w ∂M_S.reference}).toReal ≤
          Real.exp (-(((d : ℝ) - 2) * r_in ^ 2 * s ^ 2) / (2 * R_out ^ 4 * ‖c'‖ ^ 2))) := by
    intro c'
    dsimp only
    set φ' := sphericalLinearObjective P hd hp₀ hρ c'
    set L' := (R_out ^ 2 / (ρ * r_in)) * ‖c'‖
    set err' := 4 * (R_S / ρ) * (R_out ^ 2 / r_in) * ‖c'‖
    have hL'_nn : 0 ≤ L' := by dsimp [L']; positivity
    have hlip' : ∀ u w : D_disc.NetCarrier, |φ' u - φ' w| ≤ L' * dist u w := fun u w ↦
      (lipschitz_linear_pullback_roundSphere_dim P hd2 hp₀ hr hrR h_in h_out hρ c').1 u.1 w.1
    have hmgf' : ∀ {ξ : ℝ}, 0 < ξ →
        ∫ u, Real.exp (ξ * φ' u) ∂M_S.reference ≤
          Real.exp (ξ * ∫ u, φ' u ∂M_S.reference +
            R_out ^ 4 * ‖c'‖ ^ 2 / (2 * ((d : ℝ) - 2) * r_in ^ 2) * ξ ^ 2 + err' * ξ) := by
      intro ξ hξ
      have hraw := hMGF_gen hL'_nn hlip' hξ
      have hvar := v7_linear_obj_mgf_var_eq hd_sub_pos.ne' hρ.ne' hr.ne' (R_out := R_out)
        (c_norm := ‖c'‖) (ξ := ξ)
      have herr : 4 * R_S * ξ * L' = err' * ξ := by
        dsimp [L', err']
        field_simp [hρ.ne', hr.ne']
      rwa [hvar, herr] at hraw
    refine ⟨hlip', hmgf', ?_⟩
    intro s hs
    set μ' := ∫ w, φ' w ∂M_S.reference
    set E_pos : Set D_disc.NetCarrier := {u | err' + s ≤ φ' u - μ'}
    by_cases hc'0 : c' = 0
    · subst hc'0
      have hexp0 : Real.exp (-(((d : ℝ) - 2) * r_in ^ 2 * s ^ 2) /
          (2 * R_out ^ 4 * ‖(0 : Euc d)‖ ^ 2)) = 1 := by
        rw [norm_zero, show (0 : ℝ) ^ 2 = 0 by ring, mul_zero, div_zero, Real.exp_zero]
      rw [hexp0, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := M_S.reference))
    · rcases eq_or_lt_of_le hs with rfl | hs_pos
      · have hexp0 : Real.exp (-(((d : ℝ) - 2) * r_in ^ 2 * (0 : ℝ) ^ 2) /
            (2 * R_out ^ 4 * ‖c'‖ ^ 2)) = 1 := by
          have hz : -(((d : ℝ) - 2) * r_in ^ 2 * (0 : ℝ) ^ 2) / (2 * R_out ^ 4 * ‖c'‖ ^ 2) = 0 :=
            by ring
          rw [hz, Real.exp_zero]
        rw [hexp0, ← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := M_S.reference))
      · have hc'_pos : 0 < ‖c'‖ := norm_pos_iff.mpr hc'0
        set σ_sq : ℝ := R_out ^ 4 * ‖c'‖ ^ 2 / (((d : ℝ) - 2) * r_in ^ 2)
        have hσ_pos : 0 < σ_sq := by dsimp [σ_sq]; positivity
        set ξ : ℝ := s / σ_sq
        have hξ_pos : 0 < ξ := div_pos hs_pos hσ_pos
        have hint : Integrable (fun u : D_disc.NetCarrier ↦ Real.exp (ξ * (φ' u - μ')))
            M_S.reference := Integrable.of_finite
        have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := M_S.reference)
          (Filter.Eventually.of_forall fun u ↦ (Real.exp_pos _).le) hint (Real.exp (ξ * (err' + s)))
        have hset_sub : E_pos ⊆
            {u : D_disc.NetCarrier | Real.exp (ξ * (err' + s)) ≤ Real.exp (ξ * (φ' u - μ'))} := by
          intro u hu
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hξ_pos.le)
        have hmeas_le : Real.exp (ξ * (err' + s)) * (M_S.reference E_pos).toReal ≤
            ∫ u, Real.exp (ξ * (φ' u - μ')) ∂M_S.reference := by
          have hm_mono : (M_S.reference E_pos).toReal ≤
              (M_S.reference {u | Real.exp (ξ * (err' + s)) ≤ Real.exp (ξ * (φ' u - μ'))}).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hset_sub)
          calc Real.exp (ξ * (err' + s)) * (M_S.reference E_pos).toReal
              ≤ Real.exp (ξ * (err' + s)) *
                  (M_S.reference
                    {u | Real.exp (ξ * (err' + s)) ≤ Real.exp (ξ * (φ' u - μ'))}).toReal :=
                mul_le_mul_of_nonneg_left hm_mono (Real.exp_pos _).le
            _ ≤ ∫ u, Real.exp (ξ * (φ' u - μ')) ∂M_S.reference := by
                simpa [Measure.real] using hmarkov
        have hint_factor : ∫ u, Real.exp (ξ * (φ' u - μ')) ∂M_S.reference =
            Real.exp (-(ξ * μ')) * ∫ u, Real.exp (ξ * φ' u) ∂M_S.reference := by
          have hcongr : (fun u : D_disc.NetCarrier ↦ Real.exp (ξ * (φ' u - μ'))) =
              fun u ↦ Real.exp (-(ξ * μ')) * Real.exp (ξ * φ' u) := by
            funext u
            rw [← Real.exp_add]
            congr 1
            ring
          rw [hcongr, integral_const_mul]
        have hcentered_mgf : ∫ u, Real.exp (ξ * (φ' u - μ')) ∂M_S.reference ≤
            Real.exp (σ_sq / 2 * ξ ^ 2 + err' * ξ) := by
          rw [hint_factor]
          calc Real.exp (-(ξ * μ')) * ∫ u, Real.exp (ξ * φ' u) ∂M_S.reference
              ≤ Real.exp (-(ξ * μ')) *
                  Real.exp (ξ * μ' + R_out ^ 4 * ‖c'‖ ^ 2 / (2 * ((d : ℝ) - 2) * r_in ^ 2) *
                    ξ ^ 2 + err' * ξ) :=
                mul_le_mul_of_nonneg_left (hmgf' hξ_pos) (Real.exp_pos _).le
            _ = Real.exp (σ_sq / 2 * ξ ^ 2 + err' * ξ) := by
                rw [← Real.exp_add]
                congr 1
                dsimp [σ_sq]
                field_simp [hd_sub_pos.ne', hr.ne']
                ring
        have hdiv_exp : (M_S.reference E_pos).toReal ≤
            Real.exp (σ_sq / 2 * ξ ^ 2 + err' * ξ - ξ * (err' + s)) := by
          rw [Real.exp_sub]
          exact (le_div_iff₀' (Real.exp_pos _)).mpr (hmeas_le.trans hcentered_mgf)
        have hexp_eq : σ_sq / 2 * ξ ^ 2 + err' * ξ - ξ * (err' + s) =
            -(((d : ℝ) - 2) * r_in ^ 2 * s ^ 2) / (2 * R_out ^ 4 * ‖c'‖ ^ 2) := by
          dsimp [ξ, σ_sq]
          field_simp [hd_sub_pos.ne', hr.ne', hR.ne', hc'_pos.ne']
          ring
        rwa [hexp_eq] at hdiv_exp
  obtain ⟨hlip_c, hmgf_c, htail_pos⟩ := h_for_vec c
  obtain ⟨_, _, htail_neg⟩ := h_for_vec (-c)
  refine ⟨hlip_c, hmgf_c, ?_, ?_⟩
  · -- Part (3): One-sided and two-sided tail bounds
    intro s hs
    refine ⟨htail_pos hs, ?_⟩
    set φ_c := sphericalLinearObjective P hd hp₀ hρ c
    set μ_c := ∫ u, φ_c u ∂M_S.reference
    set err_c := 4 * (R_S / ρ) * (R_out ^ 2 / r_in) * ‖c‖
    have hneg_mean : ∫ w, sphericalLinearObjective P hd hp₀ hρ (-c) w ∂M_S.reference = -μ_c := by
      have hcongr : sphericalLinearObjective P hd hp₀ hρ (-c) = fun w ↦ -φ_c w :=
        funext (sphericalLinearObjective_neg P hd hp₀ hρ c)
      rw [hcongr, integral_neg]
    have htail_neg' : (M_S.reference {u : D_disc.NetCarrier | err_c + s ≤ -(φ_c u - μ_c)}).toReal ≤
        Real.exp (-(((d : ℝ) - 2) * r_in ^ 2 * s ^ 2) / (2 * R_out ^ 4 * ‖c‖ ^ 2)) := by
      have hset_eq : {u : D_disc.NetCarrier | err_c + s ≤ -(φ_c u - μ_c)} =
          {u : D_disc.NetCarrier |
            4 * (R_S / ρ) * (R_out ^ 2 / r_in) * ‖-c‖ + s ≤
              sphericalLinearObjective P hd hp₀ hρ (-c) u -
                ∫ w, sphericalLinearObjective P hd hp₀ hρ (-c) w ∂M_S.reference} := by
        ext u
        simp only [Set.mem_ofPred]
        rw [norm_neg, sphericalLinearObjective_neg, hneg_mean]
        dsimp only [err_c, φ_c]
        constructor <;> intro h <;> linarith
      rw [hset_eq]
      simpa [norm_neg] using htail_neg hs
    set A_pos : Set D_disc.NetCarrier := {u | err_c + s ≤ φ_c u - μ_c}
    set A_neg : Set D_disc.NetCarrier := {u | err_c + s ≤ -(φ_c u - μ_c)}
    have hunion_sub : {u : D_disc.NetCarrier | err_c + s ≤ |φ_c u - μ_c|} ⊆ A_pos ∪ A_neg := by
      intro u hu
      simp only [Set.mem_ofPred, le_abs] at hu
      exact hu
    have hm_union : (M_S.reference {u : D_disc.NetCarrier | err_c + s ≤ |φ_c u - μ_c|}).toReal ≤
        (M_S.reference A_pos).toReal + (M_S.reference A_neg).toReal := by
      have hle_enn : M_S.reference {u : D_disc.NetCarrier | err_c + s ≤ |φ_c u - μ_c|} ≤
          M_S.reference A_pos + M_S.reference A_neg :=
        (measure_mono hunion_sub).trans (measure_union_le A_pos A_neg)
      exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
        hle_enn).trans_eq (ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _))
    linarith [htail_pos hs, htail_neg']
  · -- Part (4): Marton median concentration via `hMarton`
    intro hc_ne med s hmed hs
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc_ne
    set φ_c := sphericalLinearObjective P hd hp₀ hρ c
    set L_c := (R_out ^ 2 / (ρ * r_in)) * ‖c‖
    have hLc_pos : 0 < L_c := by dsimp [L_c]; positivity
    set r_rad : ℝ := s / L_c
    set A_med : Set D_disc.NetCarrier := {u | φ_c u ≤ med}
    set B_up : Set D_disc.NetCarrier := {u | med + s ≤ φ_c u}
    have hdisj : Disjoint B_up (Metric.thickening r_rad A_med) := by
      rw [Set.disjoint_left]
      intro u hu hthick
      rw [Metric.mem_thickening_iff] at hthick
      obtain ⟨w, hw, hdist_lt⟩ := hthick
      have hlip_uw := hlip_c u w
      have h1 : φ_c u - φ_c w ≤ L_c * dist u w := (le_abs_self _).trans hlip_uw
      have h2 : L_c * dist u w < s := by
        have hm := mul_lt_mul_of_pos_left hdist_lt hLc_pos
        have hmul_eq : L_c * r_rad = s := mul_div_cancel₀ s hLc_pos.ne'
        linarith
      have hmed_w : φ_c w ≤ med := hw
      have hup_u : med + s ≤ φ_c u := hu
      linarith
    have hprob_sum : (M_S.reference B_up).toReal +
        (M_S.reference (Metric.thickening r_rad A_med)).toReal ≤ 1 := by
      have hle1 : M_S.reference (B_up ∪ Metric.thickening r_rad A_med) ≤ 1 :=
        prob_le_one (μ := M_S.reference)
      rw [measure_union hdisj (DiscreteMeasurableSpace.forall_measurableSet _)] at hle1
      have hreal := ENNReal.toReal_mono ENNReal.one_ne_top hle1
      rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ENNReal.toReal_one] at hreal
    have hm_bound := hMarton hmed r_rad
    set K_S := ((d : ℝ) - 2) / ρ ^ 2
    have hexp_eq : -(K_S / 2) *
          (max 0 (r_rad - 8 * R_S - Real.sqrt (2 * Real.log 2 / K_S))) ^ 2 =
        -(((d : ℝ) - 2) / 2) *
          (max 0 (r_in * s / (R_out ^ 2 * ‖c‖) - 8 * R_S / ρ -
            Real.sqrt (2 * Real.log 2 / ((d : ℝ) - 2)))) ^ 2 := by
      have hsqrt_K : Real.sqrt (2 * Real.log 2 / K_S) =
          ρ * Real.sqrt (2 * Real.log 2 / ((d : ℝ) - 2)) := by
        have hdiv : 2 * Real.log 2 / K_S = ρ ^ 2 * (2 * Real.log 2 / ((d : ℝ) - 2)) := by
          dsimp [K_S]
          field_simp [hd_sub_pos.ne', hρ.ne']
        rw [hdiv, Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ.le]
      have hinner_rho : r_rad - 8 * R_S - Real.sqrt (2 * Real.log 2 / K_S) =
          ρ * (r_in * s / (R_out ^ 2 * ‖c‖) - 8 * R_S / ρ -
            Real.sqrt (2 * Real.log 2 / ((d : ℝ) - 2))) := by
        rw [hsqrt_K]
        dsimp [r_rad, L_c]
        field_simp [hρ.ne', hr.ne', hR.ne', hc_pos.ne']
      have hmax_rho : max 0 (r_rad - 8 * R_S - Real.sqrt (2 * Real.log 2 / K_S)) =
          ρ * max 0 (r_in * s / (R_out ^ 2 * ‖c‖) - 8 * R_S / ρ -
            Real.sqrt (2 * Real.log 2 / ((d : ℝ) - 2))) := by
        calc max 0 (r_rad - 8 * R_S - Real.sqrt (2 * Real.log 2 / K_S))
            = max (ρ * 0) (ρ * (r_in * s / (R_out ^ 2 * ‖c‖) - 8 * R_S / ρ -
                Real.sqrt (2 * Real.log 2 / ((d : ℝ) - 2)))) := by rw [mul_zero, hinner_rho]
          _ = ρ * max 0 (r_in * s / (R_out ^ 2 * ‖c‖) - 8 * R_S / ρ -
                Real.sqrt (2 * Real.log 2 / ((d : ℝ) - 2))) := (mul_max_of_nonneg _ _ hρ.le).symm
      rw [hmax_rho, mul_pow]
      dsimp [K_S]
      field_simp [hρ.ne']
    rw [hexp_eq] at hm_bound
    linarith

end PositiveConsequencesAndLinearObjective

end RoughRicciPolytopes

end
