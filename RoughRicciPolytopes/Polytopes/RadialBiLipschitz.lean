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

public import RoughRicciPolytopes.Polytopes.IntrinsicBoundary
public import RoughRicciPolytopes.SphereCD.SphericalMetricMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Radial-Projection Bi-Lipschitz Bounds & Spherical Diameter Comparison (`V7-W1`)

This module formalizes Lemma 2 (`lem:comb-vs-met-diam`, spherical half) and Lemma 3
(`lem:radial-bilipschitz`) of `AlexandrovSpectralPolytopes-V7-2026.tex` (L422–466), together
with `RoundSphere` homeomorphism bridges and linear-objective Lipschitz pullback corollaries for
downstream `V7-W2` and `V7-W3` modules:

1. **Bi-Lipschitz Scale Constants & Gate L4 Positivity**:
   `radialBiLipLower r_in ρ = r_in / ρ > 0` and
   `radialBiLipUpper r_in R_out ρ = R_out ^ 2 / (ρ * r_in) > 0`, with ratio
   `(R_out / r_in) ^ 2 ≥ 1`.
2. **Spherical Edge Scales & Combinatorial Diameter Bound (`lem_comb_vs_sphericalPath_diam`)**:
   extremal projected spherical edge lengths `minSphericalEdgeLength` ($\ell_S > 0$) and
   `maxSphericalEdgeLength` ($L_S > 0$), plus `lem_comb_vs_sphericalPath_diam` wrapping
   `lem_comb_vs_met_diam`.
3. **Radial-Projection Bi-Lipschitz Lemma (`lem_radial_bilipschitz`, V7 Lemma 3)**:
   for any `P : ConvexPolytope d` (`2 ≤ d`), `p₀ ∈ interior P.carrier`, `0 < r_in ≤ R_out` with
   `closedBall p₀ r_in ⊆ P.carrier ⊆ closedBall p₀ R_out`, and `0 < ρ`, every pair
   `x, y : BoundaryPoint P` satisfies
   $$\frac{r_{\mathrm{in}}}{\rho}\,d_S(\Pi_{p_0, \rho}(x), \Pi_{p_0, \rho}(y))
     \le d_{\partial P}(x, y)
     \le \frac{R_{\mathrm{out}}^2}{\rho\,r_{\mathrm{in}}}\,
         d_S(\Pi_{p_0, \rho}(x), \Pi_{p_0, \rho}(y)).$$
4. **`RoundSphere` Versions & Linear-Objective Lipschitz Pullback**:
   direct `MetricSpace` formulations on `RoundSphere N p₀ ρ` (`P : ConvexPolytope (N + 1)`) and
   `RoundSphere (d - 1) ... ρ` (`P : ConvexPolytope d`), plus Lipschitz bounds for
   $\varphi(u) = \langle c, \Pi_{p_0, \rho}^{-1}(u) - p_0 \rangle$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Topology

namespace RoughRicciPolytopes

/-! ### 1. Bi-Lipschitz Constants & Gate L4 Strict Positivity (`T0`) -/

/-- Lower radial bi-Lipschitz factor $r_{\mathrm{in}} / \rho$ (`lem:radial-bilipschitz`). -/
def radialBiLipLower (r_in ρ : ℝ) : ℝ :=
  r_in / ρ

/-- Upper radial bi-Lipschitz factor $R_{\mathrm{out}}^2 / (\rho\,r_{\mathrm{in}})$
(`lem:radial-bilipschitz`). -/
def radialBiLipUpper (r_in R_out ρ : ℝ) : ℝ :=
  R_out ^ 2 / (ρ * r_in)

-- tier: T0
theorem v7_radialBiLipLower_div_pos {r_in ρ : ℝ} (hr : 0 < r_in) (hρ : 0 < ρ) :
    0 < r_in / ρ := by
  apply div_pos hr hρ

-- tier: T0
theorem v7_radialBiLipUpper_div_pos {r_in R_out ρ : ℝ} (hr : 0 < r_in) (hR : 0 < R_out)
    (hρ : 0 < ρ) :
    0 < R_out ^ 2 / (ρ * r_in) := by
  positivity

-- tier: T0
theorem v7_radialBiLipLower_le_upper {r_in R_out ρ : ℝ} (hr : 0 < r_in) (hrR : r_in ≤ R_out)
    (hρ : 0 < ρ) :
    r_in / ρ ≤ R_out ^ 2 / (ρ * r_in) := by
  rw [div_le_div_iff₀ hρ (mul_pos hρ hr)]
  have h1 : r_in ^ 2 ≤ R_out ^ 2 := pow_le_pow_left₀ hr.le hrR 2
  nlinarith

-- tier: T0
theorem v7_radialBiLipRatio_eq {r_in R_out ρ : ℝ} (hr : 0 < r_in) (hρ : 0 < ρ) :
    (R_out ^ 2 / (ρ * r_in)) / (r_in / ρ) = (R_out / r_in) ^ 2 := by
  field_simp

theorem radialBiLipLower_pos {r_in ρ : ℝ} (hr : 0 < r_in) (hρ : 0 < ρ) :
    0 < radialBiLipLower r_in ρ :=
  v7_radialBiLipLower_div_pos hr hρ

theorem radialBiLipUpper_pos {r_in R_out ρ : ℝ} (hr : 0 < r_in) (hrR : r_in ≤ R_out)
    (hρ : 0 < ρ) :
    0 < radialBiLipUpper r_in R_out ρ :=
  v7_radialBiLipUpper_div_pos hr (hr.trans_le hrR) hρ

theorem radialBiLipLower_le_upper {r_in R_out ρ : ℝ} (hr : 0 < r_in) (hrR : r_in ≤ R_out)
    (hρ : 0 < ρ) :
    radialBiLipLower r_in ρ ≤ radialBiLipUpper r_in R_out ρ :=
  v7_radialBiLipLower_le_upper hr hrR hρ

/-! ### 2. Spherical Edge Scales & `lem_comb_vs_sphericalPath_diam` (V7 Lemma 2) -/

/-- Minimum projected spherical edge length $\ell_S := \min_{uv \in E} d_S(\Pi u, \Pi v)$ on
$S^{d-1}(p_0, \rho)$ (`1 ≤ d`). -/
def minSphericalEdgeLength {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d) (p₀ : Euc d) (ρ : ℝ) : ℝ :=
  (polytopeDirectedEdges P).inf' (polytopeDirectedEdges_nonempty P hd)
    fun e ↦ vertexSphericalDist P p₀ ρ e.1 e.2

/-- Maximum projected spherical edge length $L_S := \max_{uv \in E} d_S(\Pi u, \Pi v)$ on
$S^{d-1}(p_0, \rho)$ (`1 ≤ d`). -/
def maxSphericalEdgeLength {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d) (p₀ : Euc d) (ρ : ℝ) : ℝ :=
  (polytopeDirectedEdges P).sup' (polytopeDirectedEdges_nonempty P hd)
    fun e ↦ vertexSphericalDist P p₀ ρ e.1 e.2

theorem minSphericalEdgeLength_le_edge {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    (p₀ : Euc d) (ρ : ℝ) {u v : P.Vertex} (hadj : P.oneSkeleton.Adj u v) :
    minSphericalEdgeLength P hd p₀ ρ ≤ vertexSphericalDist P p₀ ρ u v :=
  Finset.inf'_le _ ((mem_polytopeDirectedEdges_iff P (u, v)).mpr hadj)

theorem edge_le_maxSphericalEdgeLength {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    (p₀ : Euc d) (ρ : ℝ) {u v : P.Vertex} (hadj : P.oneSkeleton.Adj u v) :
    vertexSphericalDist P p₀ ρ u v ≤ maxSphericalEdgeLength P hd p₀ ρ :=
  Finset.le_sup' (fun e : P.Vertex × P.Vertex ↦ vertexSphericalDist P p₀ ρ e.1 e.2)
    ((mem_polytopeDirectedEdges_iff P (u, v)).mpr hadj)

theorem minSphericalEdgeLength_le_maxSphericalEdgeLength {d : ℕ} (P : ConvexPolytope d)
    (hd : 1 ≤ d) (p₀ : Euc d) (ρ : ℝ) :
    minSphericalEdgeLength P hd p₀ ρ ≤ maxSphericalEdgeLength P hd p₀ ρ := by
  obtain ⟨e, he⟩ := polytopeDirectedEdges_nonempty P hd
  exact (Finset.inf'_le _ he).trans
    (Finset.le_sup' (fun q : P.Vertex × P.Vertex ↦ vertexSphericalDist P p₀ ρ q.1 q.2) he)

theorem minSphericalEdgeLength_pos {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < minSphericalEdgeLength P (by omega) p₀ ρ := by
  rw [minSphericalEdgeLength, Finset.lt_inf'_iff]
  intro e he
  have hadj : P.oneSkeleton.Adj e.1 e.2 := (mem_polytopeDirectedEdges_iff P e).mp he
  have hd1 : 1 ≤ d := by omega
  rw [vertexSphericalDist_eq_sphericalDist P hd1 hp₀ hρ e.1 e.2]
  set z₁ := radialBoundaryHomeomorph P hp₀ hρ ⟨e.1.1, P.vertex_mem_frontier hd1 e.1⟩
  set z₂ := radialBoundaryHomeomorph P hp₀ hρ ⟨e.2.1, P.vertex_mem_frontier hd1 e.2⟩
  have hne : z₁ ≠ z₂ := fun h ↦
    hadj.1 (Subtype.ext (congrArg (Subtype.val : ↥(frontier P.carrier) → Euc d)
      ((radialBoundaryHomeomorph P hp₀ hρ).injective h)))
  exact lt_of_le_of_ne (sphericalDist_nonneg hρ.le z₁ z₂)
    (Ne.symm ((sphericalDist_eq_zero_iff hρ z₁ z₂).not.mpr hne))

theorem maxSphericalEdgeLength_pos {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < maxSphericalEdgeLength P (by omega) p₀ ρ :=
  (minSphericalEdgeLength_pos P hd hp₀ hρ).trans_le
    (minSphericalEdgeLength_le_maxSphericalEdgeLength P (by omega) p₀ ρ)

/-- **Spherical Combinatorial vs. Path Diameter (`lem_comb_vs_sphericalPath_diam`, V7 Lemma 2,
L427)**: if every projected edge on $S^{d-1}(p_0, \rho)$ has spherical length at least $\ell_S$,
then $\ell_S \cdot \Delta(P) \le \operatorname{diam}(V', d_{G'}^{\mathrm{path}})$. -/
theorem lem_comb_vs_sphericalPath_diam {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ)
    {ℓ_S : ℝ} (hℓ : ∀ ⦃u v : P.Vertex⦄, P.oneSkeleton.Adj u v →
      ℓ_S ≤ vertexSphericalDist P p₀ ρ u v) :
    ℓ_S * (P.combDiam : ℝ) ≤
      Metric.diam (Set.univ : Set (SphericalGraphVertex P hd hp₀ hρ)) :=
  lem_comb_vs_met_diam P hd hp₀ hρ hℓ

/-- Specialization of `lem_comb_vs_sphericalPath_diam` to $\ell_S = \text{`minSphericalEdgeLength`}$
(V7 eq. `eq:comb-vs-met-diam`, L427). -/
theorem lem_comb_vs_sphericalPath_diam_minEdge {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    minSphericalEdgeLength P (by omega) p₀ ρ * (P.combDiam : ℝ) ≤
      Metric.diam (Set.univ : Set (SphericalGraphVertex P hd hp₀ hρ)) :=
  lem_comb_vs_sphericalPath_diam P hd hp₀ hρ
    (fun _ _ hadj ↦ minSphericalEdgeLength_le_edge P (by omega) p₀ ρ hadj)

/-! ### 3. Boundary-to-Sphere Radial Projections & Homeomorphisms -/

/-- Radial projection $\Pi_{p_0, \rho}(x) \in S^{d-1}(p_0, \rho)$ of a boundary point
`x : BoundaryPoint P` (`p₀ ∈ interior P.carrier`, `0 < ρ`). -/
def boundarySphereProj {d : ℕ} (P : ConvexPolytope d) {p₀ : Euc d}
    (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) (x : BoundaryPoint P) :
    Metric.sphere p₀ ρ :=
  ⟨radialProj p₀ ρ x.val, radialProj_mem_sphere (frontier_ne_center hp₀ x.mem_frontier) hρ⟩

@[simp]
theorem coe_boundarySphereProj {d : ℕ} (P : ConvexPolytope d) {p₀ : Euc d}
    (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) (x : BoundaryPoint P) :
    (boundarySphereProj P hp₀ hρ x : Euc d) = radialProj p₀ ρ x.val :=
  rfl

theorem boundarySphereProj_eq_homeomorph {d : ℕ} (P : ConvexPolytope d) {p₀ : Euc d}
    (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) (x : BoundaryPoint P) :
    boundarySphereProj P hp₀ hρ x = radialBoundaryHomeomorph P hp₀ hρ x.toFrontier :=
  rfl

/-- Radial homeomorphism $\Pi_{p_0, \rho} \colon \mathrm{BoundaryPoint}\,P \simeq_t
\text{`Metric.sphere`}\,p_0\,\rho$. -/
def boundarySphereHomeomorph {d : ℕ} (P : ConvexPolytope d) {p₀ : Euc d}
    (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    BoundaryPoint P ≃ₜ Metric.sphere p₀ ρ :=
  (BoundaryPoint.homeomorphFrontier P).trans (radialBoundaryHomeomorph P hp₀ hρ)

@[simp]
theorem boundarySphereHomeomorph_apply {d : ℕ} (P : ConvexPolytope d) {p₀ : Euc d}
    (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) (x : BoundaryPoint P) :
    boundarySphereHomeomorph P hp₀ hρ x = boundarySphereProj P hp₀ hρ x :=
  rfl

@[simp]
theorem boundarySphereHomeomorph_symm_val {d : ℕ} (P : ConvexPolytope d) {p₀ : Euc d}
    (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) (z : Metric.sphere p₀ ρ) :
    ((boundarySphereHomeomorph P hp₀ hρ).symm z).val = radialBoundaryInv P p₀ z.1 :=
  rfl

/-- Linear isometry equivalence $\mathbb{R}^{(d - 1) + 1} \simeq_{\ell_2} \mathbb{R}^d$ (`1 ≤ d`)
aligning `ConvexPolytope d` with `RoundSphere (d - 1) ...`. -/
def radialEucSuccEquiv (d : ℕ) (hd : 1 ≤ d) : Euc ((d - 1) + 1) ≃ₗᵢ[ℝ] Euc d :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (by omega))

/-- Radial homeomorphism $\mathrm{BoundaryPoint}\,P \simeq_t \mathrm{RoundSphere}\,N\,p_0\,\rho$
for `P : ConvexPolytope (N + 1)` (`p₀ ∈ interior P.carrier`, `0 < ρ`). -/
def boundaryRoundSphereHomeomorph {N : ℕ} (P : ConvexPolytope (N + 1)) {p₀ : Euc (N + 1)}
    (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    BoundaryPoint P ≃ₜ RoundSphere N p₀ ρ :=
  (boundarySphereHomeomorph P hp₀ hρ).trans (RoundSphere.homeomorphSphere N p₀ ρ).symm

@[simp]
theorem boundaryRoundSphereHomeomorph_val {N : ℕ} (P : ConvexPolytope (N + 1)) {p₀ : Euc (N + 1)}
    (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) (x : BoundaryPoint P) :
    (boundaryRoundSphereHomeomorph P hp₀ hρ x).val = radialProj p₀ ρ x.val :=
  rfl

@[simp]
theorem boundaryRoundSphereHomeomorph_symm_val {N : ℕ} (P : ConvexPolytope (N + 1))
    {p₀ : Euc (N + 1)} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ)
    (u : RoundSphere N p₀ ρ) :
    ((boundaryRoundSphereHomeomorph P hp₀ hρ).symm u).val = radialBoundaryInv P p₀ u.val :=
  rfl

/-- Radial homeomorphism $\mathrm{BoundaryPoint}\,P \simeq_t
\mathrm{RoundSphere}\,(d - 1)\,p_0'\,\rho$ for general `P : ConvexPolytope d` (`1 ≤ d`). -/
def boundaryRoundSphereHomeomorphDim {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    BoundaryPoint P ≃ₜ RoundSphere (d - 1) ((radialEucSuccEquiv d hd).symm p₀) ρ :=
  let e := radialEucSuccEquiv d hd
  let e_sph : Metric.sphere p₀ ρ ≃ₜ Metric.sphere (e.symm p₀) ρ :=
    { toFun := fun z ↦ ⟨e.symm z.1, by
        rw [Metric.mem_sphere, dist_eq_norm, ← map_sub, e.symm.norm_map, ← dist_eq_norm]
        exact Metric.mem_sphere.mp z.2⟩
      invFun := fun w ↦ ⟨e w.1, by
        rw [Metric.mem_sphere, dist_eq_norm]
        have hw : ‖w.1 - e.symm p₀‖ = ρ := by
          simpa [dist_eq_norm] using Metric.mem_sphere.mp w.2
        have heq : e w.1 - p₀ = e (w.1 - e.symm p₀) := by simp [map_sub]
        rw [heq, e.norm_map, hw]⟩
      left_inv := fun z ↦ Subtype.ext (by simp)
      right_inv := fun w ↦ Subtype.ext (by simp)
      continuous_toFun := Continuous.subtype_mk (e.symm.continuous.comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk (e.continuous.comp continuous_subtype_val) _ }
  (boundarySphereHomeomorph P hp₀ hρ).trans
    (e_sph.trans (RoundSphere.homeomorphSphere (d - 1) (e.symm p₀) ρ).symm)

theorem boundaryRoundSphereHomeomorphDim_val {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) (x : BoundaryPoint P) :
    radialEucSuccEquiv d hd (boundaryRoundSphereHomeomorphDim P hd hp₀ hρ x).val =
      radialProj p₀ ρ x.val := by
  change radialEucSuccEquiv d hd ((radialEucSuccEquiv d hd).symm (radialProj p₀ ρ x.val)) = _
  exact LinearIsometryEquiv.apply_symm_apply _ _

theorem boundaryRoundSphereHomeomorphDim_symm_val {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ)
    (u : RoundSphere (d - 1) ((radialEucSuccEquiv d hd).symm p₀) ρ) :
    ((boundaryRoundSphereHomeomorphDim P hd hp₀ hρ).symm u).val =
      radialBoundaryInv P p₀ (radialEucSuccEquiv d hd u.val) :=
  rfl

/-! ### 4. Proof of `lem_radial_bilipschitz` (V7 Lemma 3) -/

section BiLipschitzProof

private theorem norm_sub_center_bounds {d : ℕ} {P : ConvexPolytope d} {p₀ : Euc d}
    {r_in R_out : ℝ} (h_in : Metric.closedBall p₀ r_in ⊆ P.carrier)
    (h_out : P.carrier ⊆ Metric.closedBall p₀ R_out) {x : Euc d} (hx : x ∈ frontier P.carrier) :
    r_in ≤ ‖x - p₀‖ ∧ ‖x - p₀‖ ≤ R_out := by
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hsub : Metric.ball p₀ r_in ⊆ P.carrier := Metric.ball_subset_closedBall.trans h_in
    have hx_int : x ∈ interior P.carrier :=
      (interior_maximal hsub isOpen_ball) (by simpa [Metric.mem_ball, dist_eq_norm] using hlt)
    exact hx.2 hx_int
  · have hxP : x ∈ P.carrier := P.isClosed.frontier_subset hx
    simpa [Metric.mem_closedBall, dist_eq_norm] using h_out hxP

/-- Pointwise chordal contraction of unit-direction radial projection outside `B(p₀, r_in)`:
`‖‖a₁‖⁻¹ • a₁ - ‖a₂‖⁻¹ • a₂‖ ≤ r_in⁻¹ * ‖a₁ - a₂‖`. -/
theorem norm_unitDir_sub_le_inv_mul {d : ℕ} {r_in : ℝ} (hr : 0 < r_in) {a₁ a₂ : Euc d}
    (ha₁ : r_in ≤ ‖a₁‖) (ha₂ : r_in ≤ ‖a₂‖) :
    ‖‖a₁‖⁻¹ • a₁ - ‖a₂‖⁻¹ • a₂‖ ≤ r_in⁻¹ * ‖a₁ - a₂‖ := by
  set r₁ := ‖a₁‖
  set r₂ := ‖a₂‖
  have hr₁ : 0 < r₁ := hr.trans_le ha₁
  have hr₂ : 0 < r₂ := hr.trans_le ha₂
  set u₁ := r₁⁻¹ • a₁
  set u₂ := r₂⁻¹ • a₂
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₁, inv_mul_cancel₀ hr₁.ne']
  have hu₂ : ‖u₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₂, inv_mul_cancel₀ hr₂.ne']
  have ha₁_eq : a₁ = r₁ • u₁ := by dsimp [u₁]; rw [smul_inv_smul₀ hr₁.ne']
  have ha₂_eq : a₂ = r₂ • u₂ := by dsimp [u₂]; rw [smul_inv_smul₀ hr₂.ne']
  have hid : ‖a₁ - a₂‖ ^ 2 = (r₁ - r₂) ^ 2 + r₁ * r₂ * ‖u₁ - u₂‖ ^ 2 := by
    have h1 : ‖r₁ • u₁‖ = |r₁| := by rw [norm_smul, Real.norm_eq_abs, hu₁, mul_one]
    have h2 : ‖r₂ • u₂‖ = |r₂| := by rw [norm_smul, Real.norm_eq_abs, hu₂, mul_one]
    conv_lhs => rw [ha₁_eq, ha₂_eq]
    rw [norm_sub_sq_real, norm_sub_sq_real, h1, h2, sq_abs, sq_abs, hu₁, hu₂,
      real_inner_smul_left, inner_smul_right]
    ring
  have hprod : r_in ^ 2 ≤ r₁ * r₂ := by nlinarith
  have hsq : r_in ^ 2 * ‖u₁ - u₂‖ ^ 2 ≤ ‖a₁ - a₂‖ ^ 2 := by
    nlinarith [sq_nonneg (r₁ - r₂), sq_nonneg ‖u₁ - u₂‖]
  have hdiv : ‖u₁ - u₂‖ ^ 2 ≤ (r_in⁻¹ * ‖a₁ - a₂‖) ^ 2 := by
    rw [mul_pow, inv_pow]
    exact (le_inv_mul_iff₀ (sq_pos_of_pos hr)).mpr hsq
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hdiv

private theorem radial_inscribed_alg {c_P s r₁ r₂ h₂ a₁ a₂ D_sq U_sq : ℝ}
    (hc : 0 < c_P) (hs_ge_c : c_P ≤ s) (hr₁_ge_s : s ≤ r₁) (hab : r₁ ≤ r₂) (hr₂_le_1 : r₂ ≤ 1)
    (hb_le : h₂ ≤ s) (ha₁_nn : 0 ≤ a₁)
    (hr₁_sq : r₁ ^ 2 = s ^ 2 + a₁ ^ 2) (hr₂_sq : r₂ ^ 2 = h₂ ^ 2 + a₂ ^ 2)
    (hD_ge : (s - h₂) ^ 2 + (a₂ - a₁) ^ 2 ≤ D_sq)
    (hD_nn : 0 ≤ D_sq) (hU_nn : 0 ≤ U_sq)
    (hID : D_sq = (r₁ - r₂) ^ 2 + r₁ * r₂ * U_sq) :
    c_P ^ 2 * D_sq ≤ U_sq := by
  have hs_pos : 0 < s := hc.trans_le hs_ge_c
  have hr₂_ge_s : s ≤ r₂ := hr₁_ge_s.trans hab
  have hs_le_1 : s ≤ 1 := hr₂_ge_s.trans hr₂_le_1
  set b₂ := Real.sqrt (r₂ ^ 2 - s ^ 2)
  have hb₂_nn : 0 ≤ b₂ := Real.sqrt_nonneg _
  have hb₂_sq : b₂ ^ 2 = r₂ ^ 2 - s ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ hs_pos.le hr₂_ge_s 2))
  have ha₁_le_b₂ : a₁ ≤ b₂ := by
    have hsq : a₁ ^ 2 ≤ b₂ ^ 2 := by
      have hr12 := pow_le_pow_left₀ (hs_pos.le.trans hr₁_ge_s) hab 2
      linarith [hr₁_sq, hb₂_sq, hr12]
    exact (sq_le_sq₀ ha₁_nn hb₂_nn).mp hsq
  have hdot_le : s * h₂ + a₁ * a₂ ≤ s ^ 2 + a₁ * b₂ := by
    rcases le_or_gt a₂ b₂ with ha₂_le | ha₂_gt
    · have h1 : a₁ * a₂ ≤ a₁ * b₂ := mul_le_mul_of_nonneg_left ha₂_le ha₁_nn
      have h2 : s * h₂ ≤ s ^ 2 := by
        have := mul_le_mul_of_nonneg_left hb_le hs_pos.le
        rwa [← sq] at this
      linarith
    · have hden_pos : 0 < a₂ + b₂ := by linarith
      have hdiff_sq : a₂ ^ 2 - b₂ ^ 2 = (s - h₂) * (s + h₂) := by
        calc a₂ ^ 2 - b₂ ^ 2 = (r₂ ^ 2 - h₂ ^ 2) - (r₂ ^ 2 - s ^ 2) := by
              linarith [hr₂_sq, hb₂_sq]
          _ = (s - h₂) * (s + h₂) := by ring
      have hsh_nn : 0 ≤ s + h₂ := by
        have hpos_prod : 0 < (s - h₂) * (s + h₂) := by
          rw [← hdiff_sq]
          exact sub_pos.mpr (pow_lt_pow_left₀ ha₂_gt hb₂_nn (by decide : 2 ≠ 0))
        have hsub_pos : 0 < s - h₂ := by
          by_contra hle0
          have h0 : s - h₂ = 0 := le_antisymm (le_of_not_gt hle0) (sub_nonneg.mpr hb_le)
          rw [h0, zero_mul] at hpos_prod
          exact lt_irrefl 0 hpos_prod
        exact le_of_lt ((mul_pos_iff_of_pos_left hsub_pos).mp hpos_prod)
      have hmul_ab : (a₂ + b₂) * (a₁ * (a₂ - b₂)) ≤ (a₂ + b₂) * (s * (s - h₂)) := by
        have h1 : a₁ * (s + h₂) ≤ b₂ * (2 * s) :=
          mul_le_mul ha₁_le_b₂ (by linarith [hb_le]) hsh_nn hb₂_nn
        have h2 : b₂ * (2 * s) ≤ (a₂ + b₂) * s := by
          have : 2 * b₂ ≤ a₂ + b₂ := by linarith
          calc b₂ * (2 * s) = (2 * b₂) * s := by ring
            _ ≤ (a₂ + b₂) * s := mul_le_mul_of_nonneg_right this hs_pos.le
        have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (sub_nonneg.mpr hb_le)
        calc (a₂ + b₂) * (a₁ * (a₂ - b₂))
            = a₁ * (a₂ ^ 2 - b₂ ^ 2) := by ring
          _ = a₁ * ((s - h₂) * (s + h₂)) := by rw [hdiff_sq]
          _ = (s - h₂) * (a₁ * (s + h₂)) := by ring
          _ ≤ (s - h₂) * ((a₂ + b₂) * s) := h3
          _ = (a₂ + b₂) * (s * (s - h₂)) := by ring
      have hfrac : a₁ * (a₂ - b₂) ≤ s * (s - h₂) := le_of_mul_le_mul_left hmul_ab hden_pos
      linarith
  have hd_ge_b₂_sub : (b₂ - a₁) ^ 2 ≤ D_sq := by
    have h1 : (s - h₂) ^ 2 + (a₂ - a₁) ^ 2 = r₁ ^ 2 + r₂ ^ 2 - 2 * (s * h₂ + a₁ * a₂) := by
      linarith [hr₁_sq, hr₂_sq, show (s - h₂) ^ 2 + (a₂ - a₁) ^ 2 =
        (s ^ 2 + a₁ ^ 2) + (h₂ ^ 2 + a₂ ^ 2) - 2 * (s * h₂ + a₁ * a₂) by ring]
    have h2 : (b₂ - a₁) ^ 2 = r₁ ^ 2 + r₂ ^ 2 - 2 * (s ^ 2 + a₁ * b₂) := by
      linarith [hr₁_sq, hb₂_sq, show (b₂ - a₁) ^ 2 =
        (s ^ 2 + a₁ ^ 2) + (s ^ 2 + b₂ ^ 2) - 2 * (s ^ 2 + a₁ * b₂) by ring]
    linarith [hD_ge, hdot_le, h1, h2]
  have h1ms_nn : 0 ≤ 1 - s ^ 2 := sub_nonneg.mpr (by
    calc s ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hs_pos.le hs_le_1 2
      _ = 1 := one_pow 2)
  have ha₁_bound : a₁ ≤ Real.sqrt (1 - s ^ 2) * r₁ := by
    have hr₁_le_1 : r₁ ≤ 1 := hab.trans hr₂_le_1
    have hr₁_sq_le : r₁ ^ 2 ≤ 1 := by
      calc r₁ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (hs_pos.le.trans hr₁_ge_s) hr₁_le_1 2
        _ = 1 := one_pow 2
    have hsq : a₁ ^ 2 ≤ (Real.sqrt (1 - s ^ 2) * r₁) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1ms_nn]
      have hnn : 0 ≤ s ^ 2 * (1 - r₁ ^ 2) :=
        mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hr₁_sq_le)
      linarith [hr₁_sq, show (1 - s ^ 2) * r₁ ^ 2 - (r₁ ^ 2 - s ^ 2) = s ^ 2 * (1 - r₁ ^ 2)
        by ring]
    exact (sq_le_sq₀ ha₁_nn (mul_nonneg (Real.sqrt_nonneg _) (hs_pos.le.trans hr₁_ge_s))).mp hsq
  have hb₂_bound : b₂ ≤ Real.sqrt (1 - s ^ 2) * r₂ := by
    have hr₂_sq_le : r₂ ^ 2 ≤ 1 := by
      calc r₂ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (hs_pos.le.trans hr₂_ge_s) hr₂_le_1 2
        _ = 1 := one_pow 2
    have hsq : b₂ ^ 2 ≤ (Real.sqrt (1 - s ^ 2) * r₂) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1ms_nn, hb₂_sq]
      have hnn : 0 ≤ s ^ 2 * (1 - r₂ ^ 2) :=
        mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hr₂_sq_le)
      linarith [show (1 - s ^ 2) * r₂ ^ 2 - (r₂ ^ 2 - s ^ 2) = s ^ 2 * (1 - r₂ ^ 2) by ring]
    exact (sq_le_sq₀ hb₂_nn (mul_nonneg (Real.sqrt_nonneg _) (hs_pos.le.trans hr₂_ge_s))).mp hsq
  have hr_diff_le : (r₁ - r₂) ^ 2 ≤ (1 - s ^ 2) * D_sq := by
    have hid_r : (r₂ - r₁) * (r₁ + r₂) = (b₂ - a₁) * (a₁ + b₂) := by
      linarith [hr₁_sq, hb₂_sq, show (r₂ - r₁) * (r₁ + r₂) = r₂ ^ 2 - r₁ ^ 2 by ring,
        show (b₂ - a₁) * (a₁ + b₂) = b₂ ^ 2 - a₁ ^ 2 by ring]
    have hr_le : r₂ - r₁ ≤ Real.sqrt (1 - s ^ 2) * (b₂ - a₁) := by
      refine le_of_mul_le_mul_right ?_ (show 0 < r₁ + r₂ by linarith)
      rw [hid_r]
      calc (b₂ - a₁) * (a₁ + b₂)
          ≤ (b₂ - a₁) * (Real.sqrt (1 - s ^ 2) * (r₁ + r₂)) :=
            mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr ha₁_le_b₂)
        _ = Real.sqrt (1 - s ^ 2) * (b₂ - a₁) * (r₁ + r₂) := by ring
    have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hab) hr_le 2
    rw [mul_pow, Real.sq_sqrt h1ms_nn] at hsq
    calc (r₁ - r₂) ^ 2 = (r₂ - r₁) ^ 2 := by ring
      _ ≤ (1 - s ^ 2) * (b₂ - a₁) ^ 2 := hsq
      _ ≤ (1 - s ^ 2) * D_sq := mul_le_mul_of_nonneg_left hd_ge_b₂_sub h1ms_nn
  have hr12_le_1 : r₁ * r₂ ≤ 1 := by
    have hr₁_le_1 : r₁ ≤ 1 := hab.trans hr₂_le_1
    calc r₁ * r₂ ≤ 1 * 1 := mul_le_mul hr₁_le_1 hr₂_le_1 (hs_pos.le.trans hr₂_ge_s) zero_le_one
      _ = 1 := one_mul 1
  have hs2_ge : c_P ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hc.le hs_ge_c 2
  have hs_D_le : s ^ 2 * D_sq ≤ r₁ * r₂ * U_sq := by
    have hsum : s ^ 2 * D_sq + (1 - s ^ 2) * D_sq = D_sq := by ring
    linarith [hID, hr_diff_le, hsum]
  calc c_P ^ 2 * D_sq ≤ s ^ 2 * D_sq := mul_le_mul_of_nonneg_right hs2_ge hD_nn
    _ ≤ r₁ * r₂ * U_sq := hs_D_le
    _ ≤ 1 * U_sq := mul_le_mul_of_nonneg_right hr12_le_1 hU_nn
    _ = U_sq := one_mul _

/-- Global chordal Lipschitz bound for the inverse radial projection on `∂P`:
for `closedBall p₀ r_in ⊆ P.carrier ⊆ closedBall p₀ R_out` (`0 < r_in ≤ R_out`), every pair
`x₁, x₂ : BoundaryPoint P` obeys
`‖x₁.val - x₂.val‖ ≤ (R_out ^ 2 / r_in) *
  ‖‖x₁.val - p₀‖⁻¹ • (x₁.val - p₀) - ‖x₂.val - p₀‖⁻¹ • (x₂.val - p₀)‖`. -/
theorem norm_boundary_sub_le_mul_unitDir {d : ℕ} (P : ConvexPolytope d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {r_in R_out : ℝ}
    (hr : 0 < r_in) (hrR : r_in ≤ R_out)
    (h_in : Metric.closedBall p₀ r_in ⊆ P.carrier)
    (h_out : P.carrier ⊆ Metric.closedBall p₀ R_out)
    (x₁ x₂ : BoundaryPoint P) :
    ‖x₁.val - x₂.val‖ ≤
      (R_out ^ 2 / r_in) *
        ‖‖x₁.val - p₀‖⁻¹ • (x₁.val - p₀) - ‖x₂.val - p₀‖⁻¹ • (x₂.val - p₀)‖ := by
  have hR : 0 < R_out := hr.trans_le hrR
  suffices hord : ∀ a b : BoundaryPoint P, ‖a.val - p₀‖ ≤ ‖b.val - p₀‖ →
      ‖a.val - b.val‖ ≤ (R_out ^ 2 / r_in) *
        ‖‖a.val - p₀‖⁻¹ • (a.val - p₀) - ‖b.val - p₀‖⁻¹ • (b.val - p₀)‖ by
    rcases le_total ‖x₁.val - p₀‖ ‖x₂.val - p₀‖ with hle | hle
    · exact hord x₁ x₂ hle
    · rw [norm_sub_rev x₁.val x₂.val, norm_sub_rev (‖x₁.val - p₀‖⁻¹ • (x₁.val - p₀))]
      exact hord x₂ x₁ hle
  intro a b hab
  obtain ⟨F, -, haF⟩ := Set.mem_iUnion₂.mp (P.frontier_eq_biUnion_facets ▸ a.mem_frontier)
  obtain ⟨nF, δF, hnF, hδF, hFeq, hPle⟩ := F.exists_unit_normal hp₀
  have hδ_ge : r_in ≤ δF := by
    have hmem : p₀ + r_in • nF ∈ Metric.closedBall p₀ r_in := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, hnF, mul_one]
    have hle := hPle (p₀ + r_in • nF) (h_in hmem)
    rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq, hnF, one_pow,
      mul_one] at hle
    exact hle
  set q₁ : Euc d := R_out⁻¹ • (a.val - p₀)
  set q₂ : Euc d := R_out⁻¹ • (b.val - p₀)
  set c_P : ℝ := r_in / R_out
  set s : ℝ := δF / R_out
  have hc_pos : 0 < c_P := div_pos hr hR
  have hs_pos : 0 < s := div_pos hδF hR
  have hs_ge_c : c_P ≤ s := div_le_div_of_nonneg_right hδ_ge hR.le
  set r₁ := ‖q₁‖
  set r₂ := ‖q₂‖
  have hr₁_eq : r₁ = R_out⁻¹ * ‖a.val - p₀‖ := by
    simp [r₁, q₁, norm_smul, abs_of_pos hR]
  have hr₂_eq : r₂ = R_out⁻¹ * ‖b.val - p₀‖ := by
    simp [r₂, q₂, norm_smul, abs_of_pos hR]
  have hab_q : r₁ ≤ r₂ := by
    rw [hr₁_eq, hr₂_eq]
    exact mul_le_mul_of_nonneg_left hab (inv_nonneg.mpr hR.le)
  have ha_in : ⟪nF, q₁⟫ = s := by
    dsimp [q₁, s]
    rw [inner_smul_right, hFeq a.val haF, div_eq_inv_mul]
  have hb_in_le : ⟪nF, q₂⟫ ≤ s := by
    dsimp [q₂, s]
    rw [inner_smul_right, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hPle b.val (P.isClosed.frontier_subset b.mem_frontier))
      (inv_nonneg.mpr hR.le)
  have hr₁_ge_s : s ≤ r₁ := by
    calc s = ⟪nF, q₁⟫ := ha_in.symm
      _ ≤ ‖nF‖ * ‖q₁‖ := real_inner_le_norm nF q₁
      _ = r₁ := by rw [hnF, one_mul]
  have hr₂_le_1 : r₂ ≤ 1 := by
    rw [hr₂_eq]
    exact (inv_mul_le_iff₀ hR).mpr
      ((norm_sub_center_bounds h_in h_out b.mem_frontier).2.trans_eq (mul_one R_out).symm)
  have hr₁_pos : 0 < r₁ := hs_pos.trans_le hr₁_ge_s
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans_le hab_q
  set h₂ := ⟪nF, q₂⟫ with hh₂_def
  let y₁ : Euc d := q₁ - s • nF
  let y₂ : Euc d := q₂ - h₂ • nF
  have hy₁_orth : ⟪nF, y₁⟫ = 0 := by
    dsimp only [y₁]
    rw [inner_sub_right, ha_in, inner_smul_right, real_inner_self_eq_norm_sq, hnF]
    ring
  have hy₂_orth : ⟪nF, y₂⟫ = 0 := by
    dsimp only [y₂]
    rw [inner_sub_right, ← hh₂_def, inner_smul_right, real_inner_self_eq_norm_sq, hnF]
    ring
  set a₁ := ‖y₁‖
  set a₂ := ‖y₂‖
  have hr₁_sq : r₁ ^ 2 = s ^ 2 + a₁ ^ 2 := by
    have hdec : q₁ = s • nF + y₁ := by dsimp [y₁]; abel
    calc r₁ ^ 2 = ‖s • nF + y₁‖ ^ 2 := by rw [← hdec]
      _ = s ^ 2 + a₁ ^ 2 := by
          rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hnF, mul_one,
            real_inner_smul_left, hy₁_orth]
          ring
  have hr₂_sq : r₂ ^ 2 = h₂ ^ 2 + a₂ ^ 2 := by
    have hdec : q₂ = h₂ • nF + y₂ := by dsimp [y₂]; abel
    calc r₂ ^ 2 = ‖h₂ • nF + y₂‖ ^ 2 := by rw [← hdec]
      _ = h₂ ^ 2 + a₂ ^ 2 := by
          rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hnF, mul_one, sq_abs,
            real_inner_smul_left, hy₂_orth]
          ring
  have hnorm_qq_sq : ‖q₁ - q₂‖ ^ 2 = (s - h₂) ^ 2 + ‖y₁ - y₂‖ ^ 2 := by
    have hsub : q₁ - q₂ = (s - h₂) • nF + (y₁ - y₂) := by dsimp [y₁, y₂]; module
    rw [hsub, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hnF, mul_one, sq_abs,
      real_inner_smul_left, inner_sub_right, hy₁_orth, hy₂_orth]
    ring
  have hD_ge : (s - h₂) ^ 2 + (a₂ - a₁) ^ 2 ≤ ‖q₁ - q₂‖ ^ 2 := by
    have htri : |a₁ - a₂| ≤ ‖y₁ - y₂‖ := abs_norm_sub_norm_le y₁ y₂
    have hsq := pow_le_pow_left₀ (abs_nonneg _) htri 2
    rw [sq_abs] at hsq
    linarith [hnorm_qq_sq, hsq, show (a₂ - a₁) ^ 2 = (a₁ - a₂) ^ 2 by ring]
  have ha_pos : 0 < ‖a.val - p₀‖ := hr.trans_le (norm_sub_center_bounds h_in h_out a.mem_frontier).1
  have hb_pos : 0 < ‖b.val - p₀‖ := hr.trans_le (norm_sub_center_bounds h_in h_out b.mem_frontier).1
  set u₁ := ‖a.val - p₀‖⁻¹ • (a.val - p₀)
  set u₂ := ‖b.val - p₀‖⁻¹ • (b.val - p₀)
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha_pos, inv_mul_cancel₀ ha_pos.ne']
  have hu₂ : ‖u₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hb_pos, inv_mul_cancel₀ hb_pos.ne']
  have hq₁_eq : q₁ = r₁ • u₁ := by
    dsimp [q₁, u₁]
    rw [hr₁_eq, mul_smul, smul_inv_smul₀ ha_pos.ne']
  have hq₂_eq : q₂ = r₂ • u₂ := by
    dsimp [q₂, u₂]
    rw [hr₂_eq, mul_smul, smul_inv_smul₀ hb_pos.ne']
  have hID : ‖q₁ - q₂‖ ^ 2 = (r₁ - r₂) ^ 2 + r₁ * r₂ * ‖u₁ - u₂‖ ^ 2 := by
    have h1 : ‖r₁ • u₁‖ = |r₁| := by rw [norm_smul, Real.norm_eq_abs, hu₁, mul_one]
    have h2 : ‖r₂ • u₂‖ = |r₂| := by rw [norm_smul, Real.norm_eq_abs, hu₂, mul_one]
    conv_lhs => rw [hq₁_eq, hq₂_eq]
    rw [norm_sub_sq_real, norm_sub_sq_real, h1, h2, sq_abs, sq_abs, hu₁, hu₂,
      real_inner_smul_left, inner_smul_right]
    ring
  have halg := radial_inscribed_alg hc_pos hs_ge_c hr₁_ge_s hab_q hr₂_le_1 hb_in_le
    (norm_nonneg y₁) hr₁_sq hr₂_sq hD_ge (sq_nonneg _) (sq_nonneg _) hID
  have hq_sub : ‖q₁ - q₂‖ = R_out⁻¹ * ‖a.val - b.val‖ := by
    have hsub : q₁ - q₂ = R_out⁻¹ • (a.val - b.val) := by
      dsimp [q₁, q₂]; module
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR]
  have hsq_fin : ‖a.val - b.val‖ ^ 2 ≤ ((R_out ^ 2 / r_in) * ‖u₁ - u₂‖) ^ 2 := by
    rw [hq_sub] at halg
    have hcoef : c_P ^ 2 * (R_out⁻¹ * ‖a.val - b.val‖) ^ 2 =
        (r_in / R_out ^ 2) ^ 2 * ‖a.val - b.val‖ ^ 2 := by
      dsimp [c_P]
      field_simp
    rw [hcoef] at halg
    have hpos2 : 0 < (R_out ^ 2 / r_in) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left halg hpos2.le
    have h1 : (R_out ^ 2 / r_in) ^ 2 * ((r_in / R_out ^ 2) ^ 2 * ‖a.val - b.val‖ ^ 2) =
        ‖a.val - b.val‖ ^ 2 := by
      field_simp
    rw [h1, ← mul_pow] at hmul
    exact hmul
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_fin

private theorem angle_mul_cos_half_le_two_sin_half {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    θ * Real.cos (θ / 2) ≤ 2 * Real.sin (θ / 2) := by
  set x := θ / 2
  have hx0 : 0 ≤ x := by dsimp [x]; linarith
  have hx_pi2 : x ≤ Real.pi / 2 := by dsimp [x]; linarith
  let g : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (t * Real.sin t) t := fun t ↦ by
    have hsub := (Real.hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t))
    convert hsub using 1
    ring
  have hg_mono : MonotoneOn g (Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hg_deriv t).deriv]
    exact mul_nonneg ht.1.le
      (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (ht.2.le.trans (by linarith [Real.pi_pos])))
  have hg_x : g 0 ≤ g x := hg_mono ⟨le_rfl, by positivity⟩ ⟨hx0, hx_pi2⟩ hx0
  dsimp [g] at hg_x
  simp only [Real.sin_zero, zero_mul, sub_zero] at hg_x
  have hθ_eq : θ = 2 * x := by dsimp [x]; ring
  rw [hθ_eq]
  linarith

private theorem angle_le_eVariationOn_unitSphere {d : ℕ}
    {u₁ u₂ : Metric.sphere (0 : Euc d) 1} (σ : Path u₁ u₂) :
    ENNReal.ofReal (InnerProductGeometry.angle u₁.1 u₂.1) ≤ eVariationOn σ Set.univ := by
  by_cases htop : eVariationOn σ Set.univ = ∞
  · rw [htop]; exact le_top
  · rw [← ENNReal.ofReal_toReal htop]
    refine ENNReal.ofReal_le_ofReal ?_
    suffices hcos_all : ∀ η ∈ Ioo (0 : ℝ) (Real.pi / 2),
        Real.cos η * InnerProductGeometry.angle u₁.1 u₂.1 ≤ (eVariationOn σ Set.univ).toReal by
      by_contra hlt
      push Not at hlt
      set A := InnerProductGeometry.angle u₁.1 u₂.1
      set V := (eVariationOn σ Set.univ).toReal
      have htend : Tendsto (fun η : ℝ ↦ Real.cos η * A) (𝓝[>] 0) (𝓝 (Real.cos 0 * A)) :=
        ((Real.continuous_cos.continuousAt (x := 0)).tendsto.mono_left
          nhdsWithin_le_nhds).mul_const A
      rw [Real.cos_zero, one_mul] at htend
      have hev1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), V < Real.cos η * A :=
        htend.eventually (lt_mem_nhds hlt)
      have hev2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo (0 : ℝ) (Real.pi / 2) :=
        Ioo_mem_nhdsGT (by positivity)
      obtain ⟨η, hη_V, hη_Ioo⟩ := (hev1.and hev2).exists
      linarith [hcos_all η hη_Ioo]
    intro η hη
    have hcos_pos : 0 < Real.cos η :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hη.1, Real.pi_pos], hη.2⟩
    have hsin_pos : 0 < 2 * Real.sin η :=
      mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hη.1 (hη.2.trans (by linarith [Real.pi_pos])))
    let γ : ℝ → Metric.sphere (0 : Euc d) 1 := fun t ↦ σ (Set.projIcc 0 1 zero_le_one t)
    have hγ_cont : Continuous γ := σ.continuous.comp continuous_projIcc
    obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hγ_cont.continuousOn) (2 * Real.sin η)
      hsin_pos
    obtain ⟨m, hm_gt⟩ := exists_nat_gt (1 / δ)
    have hm_pos : 0 < m := by
      by_contra hm0
      have hm_z : m = 0 := Nat.eq_zero_of_not_pos hm0
      subst hm_z
      simp only [Nat.cast_zero] at hm_gt
      linarith [div_pos zero_lt_one hδ_pos]
    have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hstep_lt : (1 : ℝ) / (m : ℝ) < δ := by
      rw [div_lt_iff₀ hm_real_pos]
      have h := (div_lt_iff₀ hδ_pos).mp hm_gt
      linarith
    let pts : ℕ → unitInterval := fun k ↦ Set.projIcc 0 1 zero_le_one ((k : ℝ) / (m : ℝ))
    have hpts_mono : Monotone pts := fun i j hij ↦
      Set.monotone_projIcc zero_le_one
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hm_real_pos.le)
    have hpts_0 : pts 0 = 0 := by ext; simp [pts]
    have hpts_m : pts m = 1 := by ext; simp [pts, div_self hm_real_pos.ne']
    have hsph_eq : ∀ a b : Metric.sphere (0 : Euc d) 1,
        sphericalDist (0 : Euc d) 1 a b = InnerProductGeometry.angle a.1 b.1 := fun a b ↦ by
      simp [sphericalDist]
    have hang_sum : InnerProductGeometry.angle u₁.1 u₂.1 ≤
        ∑ k ∈ Finset.range m,
          InnerProductGeometry.angle (σ (pts k)).1 (σ (pts (k + 1))).1 := by
      have htel : ∀ k ≤ m, sphericalDist (0 : Euc d) 1 (σ (pts 0)) (σ (pts k)) ≤
          ∑ j ∈ Finset.range k,
            sphericalDist (0 : Euc d) 1 (σ (pts j)) (σ (pts (j + 1))) := by
        intro k
        induction k with
        | zero =>
          intro _
          simp [sphericalDist_self one_pos]
        | succ k ih =>
          intro hk
          rw [Finset.sum_range_succ]
          exact (sphericalDist_triangle zero_le_one _ (σ (pts k)) _).trans
            (add_le_add_left (ih (Nat.le_of_succ_le hk)) _)
      have hm_le := htel m le_rfl
      rw [hpts_0, hpts_m, σ.source, σ.target, hsph_eq] at hm_le
      exact hm_le.trans_eq (Finset.sum_congr rfl fun k _ ↦ hsph_eq _ _)
    have hterm_le : ∀ k ∈ Finset.range m,
        Real.cos η * InnerProductGeometry.angle (σ (pts k)).1 (σ (pts (k + 1))).1 ≤
          dist (σ (pts k)) (σ (pts (k + 1))) := by
      intro k hk
      have hk_lt : k < m := Finset.mem_range.mp hk
      set a := σ (pts k)
      set b := σ (pts (k + 1))
      set θ_k := InnerProductGeometry.angle a.1 b.1
      have hθ0 : 0 ≤ θ_k := InnerProductGeometry.angle_nonneg a.1 b.1
      have hθpi : θ_k ≤ Real.pi := InnerProductGeometry.angle_le_pi a.1 b.1
      have ha_norm : ‖a.1‖ = 1 := mem_sphere_zero_iff_norm.mp a.2
      have hb_norm : ‖b.1‖ = 1 := mem_sphere_zero_iff_norm.mp b.2
      have hchord_sq : ‖a.1 - b.1‖ ^ 2 = (2 * Real.sin (θ_k / 2)) ^ 2 := by
        rw [norm_sub_sq_real, ha_norm, hb_norm,
          InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one ha_norm hb_norm]
        have hcos2 := Real.cos_two_mul (θ_k / 2)
        have h2 : 2 * (θ_k / 2) = θ_k := by ring
        rw [h2] at hcos2
        linarith [Real.sin_sq_add_cos_sq (θ_k / 2)]
      have hsin_nn : 0 ≤ Real.sin (θ_k / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hchord : dist a b = 2 * Real.sin (θ_k / 2) := by
        rw [Subtype.dist_eq, dist_eq_norm]
        exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hchord_sq
      have ht1_mem : ((k : ℝ) / (m : ℝ)) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hm_real_pos).mpr (by exact_mod_cast hk_lt.le)⟩
      have ht2_mem : (((k + 1 : ℕ) : ℝ) / (m : ℝ)) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hm_real_pos).mpr (by exact_mod_cast hk_lt)⟩
      have hdt : dist ((k : ℝ) / (m : ℝ)) (((k + 1 : ℕ) : ℝ) / (m : ℝ)) < δ := by
        rw [Real.dist_eq, Nat.cast_add, Nat.cast_one]
        have hsub : (k : ℝ) / (m : ℝ) - ((k : ℝ) + 1) / (m : ℝ) = -(1 / (m : ℝ)) := by ring
        rw [hsub, abs_neg, abs_of_pos (div_pos zero_lt_one hm_real_pos)]
        exact hstep_lt
      have huc : dist a b < 2 * Real.sin η := by
        simpa [γ, pts, a, b] using hδ_uc _ ht1_mem _ ht2_mem hdt
      have hsin_lt : Real.sin (θ_k / 2) < Real.sin η := by linarith [hchord, huc]
      have hhalf_lt : θ_k / 2 < η := by
        by_contra hge
        push Not at hge
        have hle_sin : Real.sin η ≤ Real.sin (θ_k / 2) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hη.1]) (by linarith) hge
        linarith
      have hcos_le : Real.cos η ≤ Real.cos (θ_k / 2) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos, hη.2])
          hhalf_lt.le
      calc Real.cos η * θ_k
          ≤ Real.cos (θ_k / 2) * θ_k := mul_le_mul_of_nonneg_right hcos_le hθ0
        _ = θ_k * Real.cos (θ_k / 2) := mul_comm _ _
        _ ≤ 2 * Real.sin (θ_k / 2) := angle_mul_cos_half_le_two_sin_half hθ0 hθpi
        _ = dist a b := hchord.symm
    have hsum_var :
        (∑ k ∈ Finset.range m, edist (σ (pts k)) (σ (pts (k + 1)))) ≤
          eVariationOn σ Set.univ := by
      have hcomm : (∑ k ∈ Finset.range m, edist (σ (pts k)) (σ (pts (k + 1)))) =
          ∑ k ∈ Finset.range m, edist (σ (pts (k + 1))) (σ (pts k)) :=
        Finset.sum_congr rfl fun _ _ ↦ edist_comm _ _
      rw [hcomm]
      exact eVariationOn.sum_le (f := ⇑σ) hpts_mono (fun i ↦ mem_univ (pts i))
    have hsum_real :
        (∑ k ∈ Finset.range m, dist (σ (pts k)) (σ (pts (k + 1)))) ≤
          (eVariationOn σ Set.univ).toReal := by
      have heq_ofReal :
          ENNReal.ofReal (∑ k ∈ Finset.range m, dist (σ (pts k)) (σ (pts (k + 1)))) =
            ∑ k ∈ Finset.range m, edist (σ (pts k)) (σ (pts (k + 1))) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ dist_nonneg)]
        exact Finset.sum_congr rfl fun k _ ↦ (edist_dist (σ (pts k)) (σ (pts (k + 1)))).symm
      have hnn : 0 ≤ ∑ k ∈ Finset.range m, dist (σ (pts k)) (σ (pts (k + 1))) :=
        Finset.sum_nonneg fun _ _ ↦ dist_nonneg
      rw [← ENNReal.toReal_ofReal hnn, heq_ofReal]
      exact ENNReal.toReal_mono htop hsum_var
    calc Real.cos η * InnerProductGeometry.angle u₁.1 u₂.1
        ≤ Real.cos η *
            ∑ k ∈ Finset.range m,
              InnerProductGeometry.angle (σ (pts k)).1 (σ (pts (k + 1))).1 :=
          mul_le_mul_of_nonneg_left hang_sum hcos_pos.le
      _ = ∑ k ∈ Finset.range m,
            Real.cos η * InnerProductGeometry.angle (σ (pts k)).1 (σ (pts (k + 1))).1 :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.range m, dist (σ (pts k)) (σ (pts (k + 1))) :=
          Finset.sum_le_sum hterm_le
      _ ≤ (eVariationOn σ Set.univ).toReal := hsum_real

private theorem sphericalDist_boundarySphereProj_eq {d : ℕ} (P : ConvexPolytope d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ)
    (x y : BoundaryPoint P) :
    sphericalDist p₀ ρ (boundarySphereProj P hp₀ hρ x) (boundarySphereProj P hp₀ hρ y) =
      ρ * InnerProductGeometry.angle (‖x.val - p₀‖⁻¹ • (x.val - p₀))
        (‖y.val - p₀‖⁻¹ • (y.val - p₀)) := by
  have hx : 0 < ‖x.val - p₀‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (frontier_ne_center hp₀ x.mem_frontier))
  have hy : 0 < ‖y.val - p₀‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (frontier_ne_center hp₀ y.mem_frontier))
  simp only [sphericalDist, coe_boundarySphereProj, radialProj_sub_center]
  rw [InnerProductGeometry.angle_smul_left_of_pos _ _ (div_pos hρ hx),
    InnerProductGeometry.angle_smul_right_of_pos _ _ (div_pos hρ hy),
    InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr hx),
    InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr hy)]

/-- **Radial-Projection Bi-Lipschitz Bounds (`lem_radial_bilipschitz`, V7 Lemma 3,
`AlexandrovSpectralPolytopes-V7-2026.tex` L437–466)**:
for any compact convex $d$-polytope `P` (`2 ≤ d`), interior center `p₀ ∈ interior P.carrier`,
radii `0 < r_in ≤ R_out` with `closedBall p₀ r_in ⊆ P.carrier ⊆ closedBall p₀ R_out`, and
sphere radius `0 < ρ`, every pair `x, y : BoundaryPoint P` satisfies
`(r_in / ρ) * d_S(Π x, Π y) ≤ dist x y` and
`dist x y ≤ (R_out ^ 2 / (ρ * r_in)) * d_S(Π x, Π y)`. -/
theorem lem_radial_bilipschitz {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {r_in R_out ρ : ℝ}
    (hr : 0 < r_in) (hrR : r_in ≤ R_out)
    (h_in : Metric.closedBall p₀ r_in ⊆ P.carrier)
    (h_out : P.carrier ⊆ Metric.closedBall p₀ R_out)
    (hρ : 0 < ρ) (x y : BoundaryPoint P) :
    (r_in / ρ) *
        sphericalDist p₀ ρ (boundarySphereProj P hp₀ hρ x) (boundarySphereProj P hp₀ hρ y) ≤
      dist x y ∧
    dist x y ≤
      (R_out ^ 2 / (ρ * r_in)) *
        sphericalDist p₀ ρ (boundarySphereProj P hp₀ hρ x) (boundarySphereProj P hp₀ hρ y) := by
  have hd1 : 1 ≤ d := by omega
  have hR : 0 < R_out := hr.trans_le hrR
  set u := ‖x.val - p₀‖⁻¹ • (x.val - p₀)
  set v := ‖y.val - p₀‖⁻¹ • (y.val - p₀)
  set θ := InnerProductGeometry.angle u v
  have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg u v
  have hsph : sphericalDist p₀ ρ (boundarySphereProj P hp₀ hρ x) (boundarySphereProj P hp₀ hρ y) =
      ρ * θ := sphericalDist_boundarySphereProj_eq P hp₀ hρ x y
  constructor
  · -- Lower bound: push paths on `frontier P.carrier` to `Metric.sphere (0 : Euc d) 1`.
    let projU : ↥(frontier P.carrier) → Metric.sphere (0 : Euc d) 1 := fun z ↦
      ⟨‖z.1 - p₀‖⁻¹ • (z.1 - p₀), by
        have hpos : 0 < ‖z.1 - p₀‖ := hr.trans_le (norm_sub_center_bounds h_in h_out z.2).1
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']⟩
    have hproj_lip : LipschitzWith (r_in⁻¹).toNNReal projU := by
      refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
      rw [Real.coe_toNNReal _ (inv_nonneg.mpr hr.le), Subtype.dist_eq, Subtype.dist_eq,
        dist_eq_norm, dist_eq_norm]
      have hsub : (z₁.1 - p₀) - (z₂.1 - p₀) = z₁.1 - z₂.1 := by abel
      simpa [projU, hsub] using norm_unitDir_sub_le_inv_mul hr
        (norm_sub_center_bounds h_in h_out z₁.2).1
        (norm_sub_center_bounds h_in h_out z₂.2).1
    have hed_ge : ENNReal.ofReal (r_in * θ) ≤
        TauCeti.intrinsicEDist x.toFrontier y.toFrontier := by
      rw [TauCeti.le_intrinsicEDist_iff]
      intro γ
      let σ : Path (projU x.toFrontier) (projU y.toFrontier) := γ.map hproj_lip.continuous
      have h1 : ENNReal.ofReal θ ≤ eVariationOn σ Set.univ :=
        angle_le_eVariationOn_unitSphere σ
      have h2 : eVariationOn σ Set.univ ≤
          ((r_in⁻¹).toNNReal : ℝ≥0∞) * eVariationOn γ Set.univ :=
        hproj_lip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ _ _)
      have hmul : ENNReal.ofReal r_in * ENNReal.ofReal θ ≤
          ENNReal.ofReal r_in * (((r_in⁻¹).toNNReal : ℝ≥0∞) * eVariationOn γ Set.univ) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) zero_le
      have hcancel : ENNReal.ofReal r_in * ((r_in⁻¹).toNNReal : ℝ≥0∞) = 1 := by
        have hcoe : ((r_in⁻¹).toNNReal : ℝ≥0∞) = ENNReal.ofReal (r_in⁻¹) := rfl
        rw [hcoe, ← ENNReal.ofReal_mul hr.le, mul_inv_cancel₀ hr.ne', ENNReal.ofReal_one]
      rw [← ENNReal.ofReal_mul hr.le, ← mul_assoc, hcancel, one_mul] at hmul
      exact hmul
    have hcoeff : (r_in / ρ) * (ρ * θ) = r_in * θ := by field_simp
    rw [hsph, hcoeff, BoundaryPoint.boundaryDist_eq_intrinsicEDist_toReal hd x y]
    exact (ENNReal.toReal_ofReal (mul_nonneg hr.le hθ0)).symm.trans_le
      (ENNReal.toReal_mono (intrinsicEDist_frontier_ne_top P hd x.toFrontier y.toFrontier) hed_ge)
  · -- Upper bound: lift great-circle arc from `Metric.sphere p₀ 1` to `frontier P.carrier`.
    have hx_pos : 0 < ‖x.val - p₀‖ :=
      hr.trans_le (norm_sub_center_bounds h_in h_out x.mem_frontier).1
    have hy_pos : 0 < ‖y.val - p₀‖ :=
      hr.trans_le (norm_sub_center_bounds h_in h_out y.mem_frontier).1
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']
    let e := radialEucSuccEquiv d hd1
    obtain ⟨w_sub, hw_sub, huw_sub, hv_eq_sub⟩ :=
      RoundSphere.exists_ortho_unit_decomp (by omega : 1 ≤ d - 1)
        (u := e.symm u) (v := e.symm v)
        (by rw [LinearIsometryEquiv.norm_map, hu])
        (by rw [LinearIsometryEquiv.norm_map, hv])
    let w : Euc d := e w_sub
    have hw : ‖w‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hw_sub]
    have huw : ⟪u, w⟫ = 0 := by
      have := e.symm.inner_map_map u w
      simpa [w] using this.symm.trans huw_sub
    have hang_sub : InnerProductGeometry.angle (e.symm u) (e.symm v) = θ := by
      simp [θ, InnerProductGeometry.angle]
    have hv_eq : v = Real.cos θ • u + Real.sin θ • w := by
      have h := congrArg e hv_eq_sub
      simpa [w, hang_sub, map_add, map_smul] using h
    let dirAt : ℝ → Euc d := fun t ↦ Real.cos (t * θ) • u + Real.sin (t * θ) • w
    have hdir_norm : ∀ t : ℝ, ‖dirAt t‖ = 1 := fun t ↦ by
      have hsq : ‖dirAt t‖ ^ 2 = 1 ^ 2 := by
        have hcu : ‖Real.cos (t * θ) • u‖ = |Real.cos (t * θ)| := by
          rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
        have hsw : ‖Real.sin (t * θ) • w‖ = |Real.sin (t * θ)| := by
          rw [norm_smul, Real.norm_eq_abs, hw, mul_one]
        dsimp only [dirAt]
        rw [norm_add_sq_real, hcu, hsw, sq_abs, sq_abs, real_inner_smul_left,
          inner_smul_right, huw]
        linarith [Real.sin_sq_add_cos_sq (t * θ)]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have hdir_lip : ∀ s t : ℝ, ‖dirAt s - dirAt t‖ ≤ |s - t| * θ := fun s t ↦ by
      have hdiff : dirAt s - dirAt t =
          (Real.cos (s * θ) - Real.cos (t * θ)) • u +
            (Real.sin (s * θ) - Real.sin (t * θ)) • w := by
        dsimp [dirAt]; module
      have hsq : ‖dirAt s - dirAt t‖ ^ 2 = (2 * |Real.sin ((s - t) * θ / 2)|) ^ 2 := by
        have hcu : ‖(Real.cos (s * θ) - Real.cos (t * θ)) • u‖ =
            |Real.cos (s * θ) - Real.cos (t * θ)| := by
          rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
        have hsw : ‖(Real.sin (s * θ) - Real.sin (t * θ)) • w‖ =
            |Real.sin (s * θ) - Real.sin (t * θ)| := by
          rw [norm_smul, Real.norm_eq_abs, hw, mul_one]
        rw [hdiff, norm_add_sq_real, hcu, hsw, sq_abs, sq_abs, real_inner_smul_left,
          inner_smul_right, huw, mul_pow, sq_abs]
        have hcos_sub := Real.cos_sub (s * θ) (t * θ)
        have hcos_half := Real.cos_two_mul ((s - t) * θ / 2)
        have htwo : 2 * ((s - t) * θ / 2) = s * θ - t * θ := by ring
        rw [htwo] at hcos_half
        linarith [Real.sin_sq_add_cos_sq (s * θ), Real.sin_sq_add_cos_sq (t * θ),
          Real.sin_sq_add_cos_sq ((s - t) * θ / 2)]
      have hnorm_eq : ‖dirAt s - dirAt t‖ = 2 * |Real.sin ((s - t) * θ / 2)| :=
        (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      rw [hnorm_eq]
      calc 2 * |Real.sin ((s - t) * θ / 2)|
          ≤ 2 * |(s - t) * θ / 2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two
        _ = |s - t| * θ := by rw [abs_div, abs_mul, abs_two, abs_of_nonneg hθ0]; ring
    let σ : ℝ → Metric.sphere p₀ 1 := fun t ↦
      ⟨p₀ + dirAt t, by rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, hdir_norm t]⟩
    let φ := radialBoundaryHomeomorph P hp₀ one_pos
    let γ : ℝ → ↥(frontier P.carrier) := fun t ↦ φ.symm (σ t)
    set L : ℝ := R_out ^ 2 / r_in
    have hL_pos : 0 < L := by positivity
    have hunit_γ : ∀ t : ℝ, ‖(γ t).1 - p₀‖⁻¹ • ((γ t).1 - p₀) = dirAt t := fun t ↦ by
      have hproj : radialProj p₀ 1 (γ t).1 = (σ t).1 :=
        congrArg Subtype.val (φ.apply_symm_apply (σ t))
      have hsub := congrArg (· - p₀) hproj
      simpa [radialProj_sub_center, σ, one_div] using hsub
    have hγ_lip : LipschitzWith (L * θ).toNNReal γ := by
      refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
      rw [Real.coe_toNNReal _ (mul_nonneg hL_pos.le hθ0), Subtype.dist_eq, dist_eq_norm]
      have hstep := norm_boundary_sub_le_mul_unitDir P hp₀ hr hrR h_in h_out
        (BoundaryPoint.ofFrontier (γ s)) (BoundaryPoint.ofFrontier (γ t))
      dsimp only [BoundaryPoint.val_ofFrontier] at hstep
      rw [hunit_γ s, hunit_γ t] at hstep
      calc ‖(γ s).1 - (γ t).1‖ ≤ L * ‖dirAt s - dirAt t‖ := hstep
        _ ≤ L * (|s - t| * θ) := mul_le_mul_of_nonneg_left (hdir_lip s t) hL_pos.le
        _ = L * θ * dist s t := by rw [Real.dist_eq]; ring
    have hγ0 : γ 0 = x.toFrontier := by
      have hσ0 : σ 0 = φ x.toFrontier := by
        apply Subtype.ext
        change p₀ + dirAt 0 = radialProj p₀ 1 x.val
        simp [dirAt, u, radialProj, one_div]
      simp [γ, hσ0]
    have hγ1 : γ 1 = y.toFrontier := by
      have hσ1 : σ 1 = φ y.toFrontier := by
        apply Subtype.ext
        change p₀ + dirAt 1 = radialProj p₀ 1 y.val
        have h1 : dirAt 1 = v := by simpa [dirAt] using hv_eq.symm
        rw [h1]
        simp [v, radialProj, one_div]
      simp [γ, hσ1]
    have hed_le : TauCeti.intrinsicEDist x.toFrontier y.toFrontier ≤
        ENNReal.ofReal (L * θ) := by
      calc TauCeti.intrinsicEDist x.toFrontier y.toFrontier
          = TauCeti.intrinsicEDist (γ 0) (γ 1) := by rw [hγ0, hγ1]
        _ ≤ eVariationOn γ (Icc 0 1) :=
            TauCeti.intrinsicEDist_le_eVariationOn_Icc zero_le_one hγ_lip.continuous.continuousOn
        _ ≤ ((L * θ).toNNReal : ℝ≥0∞) * eVariationOn id (Icc (0 : ℝ) 1) :=
            hγ_lip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_id _)
        _ = ENNReal.ofReal (L * θ) := by
            rw [eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one]; rfl
    have hcoeff : (R_out ^ 2 / (ρ * r_in)) * (ρ * θ) = L * θ := by
      dsimp [L]; field_simp
    rw [hsph, hcoeff, BoundaryPoint.boundaryDist_eq_intrinsicEDist_toReal hd x y]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed_le).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hL_pos.le hθ0))

end BiLipschitzProof

/-! ### 5. `RoundSphere` Specializations & Linear-Objective Lipschitz Pullback -/

/-- `RoundSphere N p₀ ρ` version of `lem_radial_bilipschitz` for `P : ConvexPolytope (N + 1)`
(`1 ≤ N`). -/
theorem lem_radial_bilipschitz_roundSphere {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N)
    {p₀ : Euc (N + 1)} (hp₀ : p₀ ∈ interior P.carrier) {r_in R_out ρ : ℝ}
    (hr : 0 < r_in) (hrR : r_in ≤ R_out)
    (h_in : Metric.closedBall p₀ r_in ⊆ P.carrier)
    (h_out : P.carrier ⊆ Metric.closedBall p₀ R_out)
    (hρ : 0 < ρ) (x y : BoundaryPoint P) :
    let projS := boundaryRoundSphereHomeomorph P hp₀ hρ
    (r_in / ρ) * dist (projS x) (projS y) ≤ dist x y ∧
      dist x y ≤ (R_out ^ 2 / (ρ * r_in)) * dist (projS x) (projS y) := by
  dsimp only
  rw [RoundSphere.dist_eq_sphericalDist hρ]
  exact lem_radial_bilipschitz P (by omega) hp₀ hr hrR h_in h_out hρ x y

/-- `RoundSphere (d - 1)` version of `lem_radial_bilipschitz` for general `P : ConvexPolytope d`
(`2 ≤ d`). -/
theorem lem_radial_bilipschitz_roundSphere_dim {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {r_in R_out ρ : ℝ}
    (hr : 0 < r_in) (hrR : r_in ≤ R_out)
    (h_in : Metric.closedBall p₀ r_in ⊆ P.carrier)
    (h_out : P.carrier ⊆ Metric.closedBall p₀ R_out)
    (hρ : 0 < ρ) (x y : BoundaryPoint P) :
    let hd1 : 1 ≤ d := by omega
    let projS := boundaryRoundSphereHomeomorphDim P hd1 hp₀ hρ
    (r_in / ρ) * dist (projS x) (projS y) ≤ dist x y ∧
      dist x y ≤ (R_out ^ 2 / (ρ * r_in)) * dist (projS x) (projS y) := by
  dsimp only
  have hd1 : 1 ≤ d := by omega
  let e := radialEucSuccEquiv d hd1
  have hdist : dist (boundaryRoundSphereHomeomorphDim P hd1 hp₀ hρ x)
      (boundaryRoundSphereHomeomorphDim P hd1 hp₀ hρ y) =
      sphericalDist p₀ ρ (boundarySphereProj P hp₀ hρ x) (boundarySphereProj P hp₀ hρ y) := by
    rw [RoundSphere.dist_eq_mul_angle hρ]
    have hx := boundaryRoundSphereHomeomorphDim_val P hd1 hp₀ hρ x
    have hy := boundaryRoundSphereHomeomorphDim_val P hd1 hp₀ hρ y
    set ux := (boundaryRoundSphereHomeomorphDim P hd1 hp₀ hρ x).val
    set uy := (boundaryRoundSphereHomeomorphDim P hd1 hp₀ hρ y).val
    have hang : InnerProductGeometry.angle (ux - e.symm p₀) (uy - e.symm p₀) =
        InnerProductGeometry.angle (e (ux - e.symm p₀)) (e (uy - e.symm p₀)) := by
      rw [InnerProductGeometry.angle, InnerProductGeometry.angle,
        e.inner_map_map, e.norm_map, e.norm_map]
    rw [hang, map_sub, map_sub, LinearIsometryEquiv.apply_symm_apply]
    dsimp only [e]
    rw [hx, hy, sphericalDist, coe_boundarySphereProj, coe_boundarySphereProj]
  rw [hdist]
  exact lem_radial_bilipschitz P hd hp₀ hr hrR h_in h_out hρ x y

/-- **Linear-Objective Lipschitz Pullback on `Metric.sphere p₀ ρ`** (for `V7-W3`,
`cor_linear_objective_subgaussian_concentration`): for any `c : Euc d`, the pulled-back linear
functional $\varphi(u) := \langle c, \Pi_{p_0, \rho}^{-1}(u) - p_0 \rangle$ satisfies
$|\varphi(u) - \varphi(v)| \le
  \frac{R_{\mathrm{out}}^2}{\rho\,r_{\mathrm{in}}}\,\|c\|_2\,d_S(u, v)$. -/
theorem lipschitz_linear_pullback_sphere {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {r_in R_out ρ : ℝ}
    (hr : 0 < r_in) (hrR : r_in ≤ R_out)
    (h_in : Metric.closedBall p₀ r_in ⊆ P.carrier)
    (h_out : P.carrier ⊆ Metric.closedBall p₀ R_out)
    (hρ : 0 < ρ) (c : Euc d) (u v : Metric.sphere p₀ ρ) :
    |⟪c, radialBoundaryInv P p₀ u.1 - p₀⟫ - ⟪c, radialBoundaryInv P p₀ v.1 - p₀⟫| ≤
      (R_out ^ 2 / (ρ * r_in)) * ‖c‖ * sphericalDist p₀ ρ u v := by
  let x : BoundaryPoint P := (boundarySphereHomeomorph P hp₀ hρ).symm u
  let y : BoundaryPoint P := (boundarySphereHomeomorph P hp₀ hρ).symm v
  have hxu : boundarySphereProj P hp₀ hρ x = u :=
    (boundarySphereHomeomorph P hp₀ hρ).apply_symm_apply u
  have hyv : boundarySphereProj P hp₀ hρ y = v :=
    (boundarySphereHomeomorph P hp₀ hρ).apply_symm_apply v
  have hup := (lem_radial_bilipschitz P hd hp₀ hr hrR h_in h_out hρ x y).2
  rw [hxu, hyv] at hup
  have hdiff : ⟪c, radialBoundaryInv P p₀ u.1 - p₀⟫ - ⟪c, radialBoundaryInv P p₀ v.1 - p₀⟫ =
      ⟪c, x.val - y.val⟫ := by
    rw [← inner_sub_right]
    congr 1
    simp [x, y]
  calc |⟪c, radialBoundaryInv P p₀ u.1 - p₀⟫ - ⟪c, radialBoundaryInv P p₀ v.1 - p₀⟫|
      = |⟪c, x.val - y.val⟫| := by rw [hdiff]
    _ ≤ ‖c‖ * ‖x.val - y.val‖ := abs_real_inner_le_norm c (x.val - y.val)
    _ ≤ ‖c‖ * dist x y := mul_le_mul_of_nonneg_left (BoundaryPoint.dist_le_boundaryDist x y)
          (norm_nonneg c)
    _ ≤ ‖c‖ * ((R_out ^ 2 / (ρ * r_in)) * sphericalDist p₀ ρ u v) :=
          mul_le_mul_of_nonneg_left hup (norm_nonneg c)
    _ = (R_out ^ 2 / (ρ * r_in)) * ‖c‖ * sphericalDist p₀ ρ u v := by ring

/-- **Linear-Objective Lipschitz Pullback on `RoundSphere N p₀ ρ`** (`P : ConvexPolytope (N + 1)`,
`1 ≤ N`): both pointwise inequality and `LipschitzWith` instance for direct composition with
`thm_BS_rough_lipschitz_mgf`. -/
theorem lipschitz_linear_pullback_roundSphere {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N)
    {p₀ : Euc (N + 1)} (hp₀ : p₀ ∈ interior P.carrier) {r_in R_out ρ : ℝ}
    (hr : 0 < r_in) (hrR : r_in ≤ R_out)
    (h_in : Metric.closedBall p₀ r_in ⊆ P.carrier)
    (h_out : P.carrier ⊆ Metric.closedBall p₀ R_out)
    (hρ : 0 < ρ) (c : Euc (N + 1)) :
    let L := (R_out ^ 2 / (ρ * r_in)) * ‖c‖
    let φ : RoundSphere N p₀ ρ → ℝ := fun u ↦ ⟪c, radialBoundaryInv P p₀ u.val - p₀⟫
    (∀ u v : RoundSphere N p₀ ρ, |φ u - φ v| ≤ L * dist u v) ∧
      LipschitzWith L.toNNReal φ := by
  dsimp only
  have hR : 0 < R_out := hr.trans_le hrR
  have hL0 : 0 ≤ (R_out ^ 2 / (ρ * r_in)) * ‖c‖ := by positivity
  have hpt : ∀ u v : RoundSphere N p₀ ρ,
      |⟪c, radialBoundaryInv P p₀ u.val - p₀⟫ - ⟪c, radialBoundaryInv P p₀ v.val - p₀⟫| ≤
        (R_out ^ 2 / (ρ * r_in)) * ‖c‖ * dist u v := fun u v ↦ by
    rw [RoundSphere.dist_eq_sphericalDist hρ]
    exact lipschitz_linear_pullback_sphere P (by omega) hp₀ hr hrR h_in h_out hρ c
      u.toSphere v.toSphere
  refine ⟨hpt, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [Real.coe_toNNReal _ hL0, Real.dist_eq]
  exact hpt u v

/-- **Linear-Objective Lipschitz Pullback on `RoundSphere (d - 1)`** for general
`P : ConvexPolytope d` (`2 ≤ d`). -/
theorem lipschitz_linear_pullback_roundSphere_dim {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {r_in R_out ρ : ℝ}
    (hr : 0 < r_in) (hrR : r_in ≤ R_out)
    (h_in : Metric.closedBall p₀ r_in ⊆ P.carrier)
    (h_out : P.carrier ⊆ Metric.closedBall p₀ R_out)
    (hρ : 0 < ρ) (c : Euc d) :
    let hd1 : 1 ≤ d := by omega
    let projS := boundaryRoundSphereHomeomorphDim P hd1 hp₀ hρ
    let L := (R_out ^ 2 / (ρ * r_in)) * ‖c‖
    let φ : RoundSphere (d - 1) ((radialEucSuccEquiv d hd1).symm p₀) ρ → ℝ :=
      fun u ↦ ⟪c, (projS.symm u).val - p₀⟫
    (∀ u v, |φ u - φ v| ≤ L * dist u v) ∧ LipschitzWith L.toNNReal φ := by
  dsimp only
  have hd1 : 1 ≤ d := by omega
  have hR : 0 < R_out := hr.trans_le hrR
  have hL0 : 0 ≤ (R_out ^ 2 / (ρ * r_in)) * ‖c‖ := by positivity
  let projS := boundaryRoundSphereHomeomorphDim P hd1 hp₀ hρ
  have hpt : ∀ u v : RoundSphere (d - 1) ((radialEucSuccEquiv d hd1).symm p₀) ρ,
      |⟪c, (projS.symm u).val - p₀⟫ - ⟪c, (projS.symm v).val - p₀⟫| ≤
        (R_out ^ 2 / (ρ * r_in)) * ‖c‖ * dist u v := fun u v ↦ by
    have hbi := (lem_radial_bilipschitz_roundSphere_dim P hd hp₀ hr hrR h_in h_out hρ
      (projS.symm u) (projS.symm v)).2
    have hu : projS (projS.symm u) = u := projS.apply_symm_apply u
    have hv : projS (projS.symm v) = v := projS.apply_symm_apply v
    rw [hu, hv] at hbi
    have hdiff : ⟪c, (projS.symm u).val - p₀⟫ - ⟪c, (projS.symm v).val - p₀⟫ =
        ⟪c, (projS.symm u).val - (projS.symm v).val⟫ := by
      rw [← inner_sub_right]; congr 1; abel
    calc |⟪c, (projS.symm u).val - p₀⟫ - ⟪c, (projS.symm v).val - p₀⟫|
        = |⟪c, (projS.symm u).val - (projS.symm v).val⟫| := by rw [hdiff]
      _ ≤ ‖c‖ * ‖(projS.symm u).val - (projS.symm v).val‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖c‖ * dist (projS.symm u) (projS.symm v) :=
            mul_le_mul_of_nonneg_left (BoundaryPoint.dist_le_boundaryDist _ _) (norm_nonneg c)
      _ ≤ ‖c‖ * ((R_out ^ 2 / (ρ * r_in)) * dist u v) :=
            mul_le_mul_of_nonneg_left hbi (norm_nonneg c)
      _ = (R_out ^ 2 / (ρ * r_in)) * ‖c‖ * dist u v := by ring
  refine ⟨hpt, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [Real.coe_toNNReal _ hL0, Real.dist_eq]
  exact hpt u v

end RoughRicciPolytopes

end
