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
public import RoughRicciPolytopes.Polytopes.RadialAndSchlegel
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.Geometry.Manifold.Immersion.ShapeOperator
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.EVariationComparison
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.WithMetric
public import TauCeti.Geometry.Manifold.Riemannian.Induced
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity
public import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Order.Filter.AtTopBot.Field
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Distortion
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Stereographic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Geometry.Sphere.Connected

/-!
# Smooth Log-Sum-Exp Strictly Convex Approximations of Polytope Boundaries (`M3` Part 1)

For every full-dimensional compact convex $d$-polytope $P \subset \mathbb{R}^d$ ($d \ge 3$), this
module constructs an explicit family of smooth strictly convex bodies $K_\beta \to P$ ($\beta \to
\infty$) via the regularized Log-Sum-Exp potential around the interior center $c =
\mathrm{boundaryCenter}(P)$, together with:

1. Half-space facet representation $P = \{x \in \mathbb{R}^d : \forall F \in \mathcal{F}(P),\,
   \langle u_F, x - c\rangle \le b_F\}$ and radial homeomorphism $\Psi_P : S^{d-1} \simeq_t
   \partial P$.
2. Strictly convex level-set bodies $(1 - \varepsilon_\beta)(P - c) \subseteq K_\beta - c \subseteq
   P - c$ with $\varepsilon_\beta \to 0$, smooth radial profile $\rho_\beta : S^{d-1} \to (0,
   \infty)$, and smooth closed Riemannian hypersurface metric-measure spaces $(M_\beta, d_{M_\beta},
   \mu_\beta)$ (`SmoothBoundary`, `SmoothBoundaryMMS`).
3. Strictly positive definite shape operator $S_x \succ 0$ and Gauss equation yielding
   $\operatorname{Sec}_{M_\beta} > 0$ and $\operatorname{Ric}_{M_\beta} > 0$ everywhere.
4. Uniform intrinsic metric convergence $\sup_{u,v \in S^{d-1}} |d_{M_\beta}(\Psi_\beta(u),
   \Psi_\beta(v)) - d_{\partial P}(\Psi_P(u), \Psi_P(v))| \to 0$ and $L^1(S^{d-1})$ Jacobian
   convergence $J_\beta \to J_P$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Module Bundle CovariantDerivative
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace Manifold ContDiff Pointwise
open scoped Matrix

namespace RoughRicciPolytopes

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

-- tier: T0
theorem lse_eps_pos {β r_in log_m R_max : ℝ}
    (hβ : 0 < β) (hr : 0 < r_in) (hlog : 0 ≤ log_m) (hR : 0 < R_max) :
    0 < (β * log_m + R_max ^ 2 / 2) / (β ^ 2 * r_in) := by
  positivity

/-! ### 1. Sphere Model Dimension Cast and Facet Half-Space Representation -/

/-- Canonical model unit $(d - 1)$-sphere in $\mathbb{R}^{(d - 1) + 1}$, carrying Mathlib and
`TauCeti`'s analytic stereographic manifold structure `(𝓡 (d - 1))` unconditionally. -/
abbrev SmoothSphere (d : ℕ) : Type :=
  Metric.sphere (0 : Euc ((d - 1) + 1)) 1

/-- Linear isometry equivalence $\mathbb{R}^{(d - 1) + 1} \simeq_{\ell_2} \mathbb{R}^d$ for
$1 \le d$. -/
def eucSuccEquiv (d : ℕ) (hd : 1 ≤ d) : Euc ((d - 1) + 1) ≃ₗᵢ[ℝ] Euc d :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (by omega))

@[simp]
theorem norm_eucSuccEquiv {d : ℕ} (hd : 1 ≤ d) (x : Euc ((d - 1) + 1)) :
    ‖eucSuccEquiv d hd x‖ = ‖x‖ :=
  (eucSuccEquiv d hd).norm_map x

theorem smoothSphere_norm_eucSuccEquiv {d : ℕ} (hd : 1 ≤ d) (u : SmoothSphere d) :
    ‖eucSuccEquiv d hd u.1‖ = 1 := by
  rw [norm_eucSuccEquiv]
  simp

theorem smoothSphere_eucSuccEquiv_ne_zero {d : ℕ} (hd : 1 ≤ d) (u : SmoothSphere d) :
    eucSuccEquiv d hd u.1 ≠ 0 := by
  intro h0
  have hn := smoothSphere_norm_eucSuccEquiv hd u
  rw [h0, norm_zero] at hn
  exact zero_ne_one hn

instance instConnectedSpaceSmoothSphere {d : ℕ} [Fact (2 ≤ d)] :
    ConnectedSpace (SmoothSphere d) :=
  have hd : 2 ≤ d := Fact.out
  TauCeti.connectedSpace_euclideanSphere (by omega)

theorem connectedSpace_smoothSphere {d : ℕ} (hd : 2 ≤ d) :
    ConnectedSpace (SmoothSphere d) :=
  let _ : Fact (2 ≤ d) := ⟨hd⟩
  inferInstance

section FacetHalfspaces

variable {d : ℕ} (P : ConvexPolytope d)

/-- Chosen unit outward normal $u_F \in S^{d-1}$ of facet $F$ relative to `boundaryCenter P`. -/
def facetNormal (F : P.Facet) : Euc d :=
  (F.exists_unit_normal (boundaryCenter_mem_interior P)).choose

/-- Support distance $b_F > 0$ of facet $F$ from `boundaryCenter P`:
$\langle u_F, y - c\rangle = b_F$ on $F$ and $\langle u_F, y - c\rangle \le b_F$ on $P$. -/
def facetSupport (F : P.Facet) : ℝ :=
  (F.exists_unit_normal (boundaryCenter_mem_interior P)).choose_spec.choose

theorem norm_facetNormal (F : P.Facet) : ‖facetNormal P F‖ = 1 :=
  (F.exists_unit_normal (boundaryCenter_mem_interior P)).choose_spec.choose_spec.1

theorem facetSupport_pos (F : P.Facet) : 0 < facetSupport P F :=
  (F.exists_unit_normal (boundaryCenter_mem_interior P)).choose_spec.choose_spec.2.1

theorem inner_facetNormal_eq_on_facet (F : P.Facet) {y : Euc d} (hy : y ∈ F.carrier) :
    ⟪facetNormal P F, y - boundaryCenter P⟫ = facetSupport P F :=
  (F.exists_unit_normal (boundaryCenter_mem_interior P)).choose_spec.choose_spec.2.2.1 y hy

theorem inner_facetNormal_le_on_carrier (F : P.Facet) {y : Euc d} (hy : y ∈ P.carrier) :
    ⟪facetNormal P F, y - boundaryCenter P⟫ ≤ facetSupport P F :=
  (F.exists_unit_normal (boundaryCenter_mem_interior P)).choose_spec.choose_spec.2.2.2 y hy

theorem boundaryInradius_le_facetSupport (F : P.Facet) :
    boundaryInradius P ≤ facetSupport P F := by
  let y : Euc d := boundaryCenter P + boundaryInradius P • facetNormal P F
  have hy : y ∈ P.carrier := by
    apply closedBall_boundaryInradius_subset P
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : y - boundaryCenter P = boundaryInradius P • facetNormal P F :=
      add_sub_cancel_left _ _
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (boundaryInradius_pos P),
      norm_facetNormal, mul_one]
  have hle := inner_facetNormal_le_on_carrier P F hy
  have hsub : y - boundaryCenter P = boundaryInradius P • facetNormal P F :=
    add_sub_cancel_left _ _
  rw [hsub, inner_smul_right, real_inner_self_eq_norm_sq, norm_facetNormal, one_pow, mul_one]
    at hle
  exact hle

theorem facetSupport_le_boundaryCircumradius (F : P.Facet) :
    facetSupport P F ≤ boundaryCircumradius P := by
  obtain ⟨y, hy⟩ := F.nonempty
  have hyP : y ∈ P.carrier := F.subset_carrier hy
  have hball := carrier_subset_closedBall_circumradius P hyP
  rw [Metric.mem_closedBall, dist_eq_norm] at hball
  calc facetSupport P F = ⟪facetNormal P F, y - boundaryCenter P⟫ :=
        (inner_facetNormal_eq_on_facet P F hy).symm
    _ ≤ ‖facetNormal P F‖ * ‖y - boundaryCenter P‖ := real_inner_le_norm _ _
    _ = ‖y - boundaryCenter P‖ := by rw [norm_facetNormal, one_mul]
    _ ≤ boundaryCircumradius P := hball

theorem facets_nonempty (hd : 1 ≤ d) : P.facets.Nonempty := by
  let v : Euc d := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have hv0 : v ≠ 0 := by
    intro h
    have := congrArg (fun w : Euc d ↦ w ⟨0, by omega⟩) h
    simp [v] at this
  let z : Euc d := radialBoundaryInv P (boundaryCenter P) (boundaryCenter P + v)
  have hz_fr : z ∈ frontier P.carrier :=
    radialBoundaryInv_mem_frontier P (boundaryCenter_mem_interior P)
      (by intro h; exact hv0 (add_eq_left.mp h))
  rw [P.frontier_eq_biUnion_facets] at hz_fr
  obtain ⟨F, hF, -⟩ := Set.mem_iUnion₂.mp hz_fr
  exact ⟨F, hF⟩

theorem facets_card_pos (hd : 1 ≤ d) : 0 < P.facets.card :=
  Finset.card_pos.mpr (facets_nonempty P hd)

/-- **Exact Facet Half-Space Representation**:
$P = \{x \in \mathbb{R}^d : \forall F \in \mathcal{F}(P),\, \langle u_F, x - c\rangle \le b_F\}$. -/
theorem carrier_eq_inter_facetHalfspaces (_hd : 1 ≤ d) :
    P.carrier = {x : Euc d | ∀ F ∈ P.facets,
      ⟪facetNormal P F, x - boundaryCenter P⟫ ≤ facetSupport P F} := by
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · exact fun hx F _ ↦ inner_facetNormal_le_on_carrier P F hx
  · intro hall
    by_contra hxP
    have hxc : x ≠ boundaryCenter P := by
      rintro rfl
      exact hxP (interior_subset (boundaryCenter_mem_interior P))
    have hg_pos : 0 < gauge (polytopeGaugeSet P (boundaryCenter P)) (x - boundaryCenter P) :=
      gauge_polytopeGaugeSet_pos P (boundaryCenter_mem_interior P) (sub_ne_zero.mpr hxc)
    -- If `gauge ≤ 1`, then `x - c ∈ closure (polytopeGaugeSet) = polytopeGaugeSet`, contradiction!
    have hg_gt_one : 1 < gauge (polytopeGaugeSet P (boundaryCenter P)) (x - boundaryCenter P) := by
      by_contra hle
      push Not at hle
      have hconv : Convex ℝ (polytopeGaugeSet P (boundaryCenter P)) :=
        P.convex.translate_preimage_right (boundaryCenter P)
      have hnhds : polytopeGaugeSet P (boundaryCenter P) ∈ 𝓝 (0 : Euc d) :=
        (continuous_const_add (boundaryCenter P)).continuousAt.preimage_mem_nhds
          (by simpa using mem_interior_iff_mem_nhds.mp (boundaryCenter_mem_interior P))
      have hmem : x - boundaryCenter P ∈ closure (polytopeGaugeSet P (boundaryCenter P)) :=
        (gauge_le_one_iff_mem_closure hconv hnhds).mp hle
      have hclosed : IsClosed (polytopeGaugeSet P (boundaryCenter P)) :=
        P.isClosed.preimage (continuous_const_add (boundaryCenter P))
      rw [hclosed.closure_eq] at hmem
      have hx_in : boundaryCenter P + (x - boundaryCenter P) ∈ P.carrier := hmem
      rw [add_sub_cancel] at hx_in
      exact hxP hx_in
    let z : Euc d := radialBoundaryInv P (boundaryCenter P) x
    have hz_fr : z ∈ frontier P.carrier :=
      radialBoundaryInv_mem_frontier P (boundaryCenter_mem_interior P) hxc
    rw [P.frontier_eq_biUnion_facets] at hz_fr
    obtain ⟨F, hF, hzF⟩ := Set.mem_iUnion₂.mp hz_fr
    have h_eq := inner_facetNormal_eq_on_facet P F hzF
    have hz_sub : z - boundaryCenter P =
        (gauge (polytopeGaugeSet P (boundaryCenter P)) (x - boundaryCenter P))⁻¹ •
          (x - boundaryCenter P) :=
      add_sub_cancel_left _ _
    rw [hz_sub, inner_smul_right] at h_eq
    have h_le := hall F hF
    have hb_pos := facetSupport_pos P F
    have hmul : facetSupport P F *
        gauge (polytopeGaugeSet P (boundaryCenter P)) (x - boundaryCenter P) =
        ⟪facetNormal P F, x - boundaryCenter P⟫ := by
      rw [← h_eq]
      field_simp [hg_pos.ne']
    nlinarith

/-- Polyhedral radial profile $\rho_P(u) := (\mathrm{gauge}_{P - c}(u))^{-1}$ on `SmoothSphere d`.
-/
def polytopeRadius (hd : 1 ≤ d) (u : SmoothSphere d) : ℝ :=
  (gauge (polytopeGaugeSet P (boundaryCenter P)) (eucSuccEquiv d hd u.1))⁻¹

theorem polytopeRadius_pos (hd : 1 ≤ d) (u : SmoothSphere d) :
    0 < polytopeRadius P hd u :=
  inv_pos.mpr (gauge_polytopeGaugeSet_pos P (boundaryCenter_mem_interior P)
    (smoothSphere_eucSuccEquiv_ne_zero hd u))

theorem boundaryInradius_le_polytopeRadius (hd : 1 ≤ d) (u : SmoothSphere d) :
    boundaryInradius P ≤ polytopeRadius P hd u := by
  have hr_pos := boundaryInradius_pos P
  have hg_pos := gauge_polytopeGaugeSet_pos P (boundaryCenter_mem_interior P)
    (smoothSphere_eucSuccEquiv_ne_zero hd u)
  rw [polytopeRadius, le_inv_comm₀ hr_pos hg_pos]
  refine gauge_le_of_mem (inv_nonneg.mpr hr_pos.le) ?_
  refine ⟨boundaryInradius P • eucSuccEquiv d hd u.1, ?_, ?_⟩
  · show boundaryCenter P + boundaryInradius P • eucSuccEquiv d hd u.1 ∈ P.carrier
    apply closedBall_boundaryInradius_subset P
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr_pos, smoothSphere_norm_eucSuccEquiv, mul_one]
  · dsimp only
    rw [smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]

theorem polytopeRadius_le_boundaryCircumradius (hd : 1 ≤ d) (u : SmoothSphere d) :
    polytopeRadius P hd u ≤ boundaryCircumradius P := by
  let z : Euc d := boundaryCenter P + polytopeRadius P hd u • eucSuccEquiv d hd u.1
  have hz_fr : z ∈ frontier P.carrier := by
    have hzc : boundaryCenter P + eucSuccEquiv d hd u.1 ≠ boundaryCenter P := by
      intro h
      exact smoothSphere_eucSuccEquiv_ne_zero hd u (add_eq_left.mp h)
    have hmem := radialBoundaryInv_mem_frontier P (boundaryCenter_mem_interior P) hzc
    simpa [radialBoundaryInv, polytopeRadius, z] using hmem
  have hzP : z ∈ P.carrier := P.isClosed.frontier_subset hz_fr
  have hball := carrier_subset_closedBall_circumradius P hzP
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (polytopeRadius_pos P hd u), smoothSphere_norm_eucSuccEquiv, mul_one] at hball
  exact hball

theorem mem_centerSphere_of_smoothSphere (hd : 1 ≤ d) (u : SmoothSphere d) :
    boundaryCenter P + eucSuccEquiv d hd u.1 ∈ Metric.sphere (boundaryCenter P) 1 := by
  rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, smoothSphere_norm_eucSuccEquiv]

theorem mem_smoothSphere_of_centerSphere (hd : 1 ≤ d)
    (z : Metric.sphere (boundaryCenter P) 1) :
    (eucSuccEquiv d hd).symm (z.1 - boundaryCenter P) ∈
      Metric.sphere (0 : Euc ((d - 1) + 1)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map]
  simpa [dist_eq_norm] using Metric.mem_sphere.mp z.2

theorem centerSphere_left_inv (hd : 1 ≤ d) (u : SmoothSphere d) :
    (⟨(eucSuccEquiv d hd).symm ((boundaryCenter P + eucSuccEquiv d hd u.1) - boundaryCenter P),
      mem_smoothSphere_of_centerSphere P hd
        ⟨_, mem_centerSphere_of_smoothSphere P hd u⟩⟩ : SmoothSphere d) = u := by
  apply Subtype.ext
  simp

theorem centerSphere_right_inv (hd : 1 ≤ d) (z : Metric.sphere (boundaryCenter P) 1) :
    (⟨boundaryCenter P + eucSuccEquiv d hd ((eucSuccEquiv d hd).symm (z.1 - boundaryCenter P)),
      mem_centerSphere_of_smoothSphere P hd
        ⟨_, mem_smoothSphere_of_centerSphere P hd z⟩⟩ :
      Metric.sphere (boundaryCenter P) 1) = z := by
  apply Subtype.ext
  simp

/-- Canonical radial homeomorphism $\Psi_P : \mathrm{SmoothSphere}\,d \simeq_t
\mathrm{BoundaryPoint}\,P$. -/
def polytopeRadialHomeomorph (hd : 2 ≤ d) :
    SmoothSphere d ≃ₜ BoundaryPoint P :=
  let hd1 : 1 ≤ d := Nat.one_le_of_lt hd
  let e : SmoothSphere d ≃ₜ Metric.sphere (boundaryCenter P) 1 :=
    { toFun := fun u ↦ ⟨boundaryCenter P + eucSuccEquiv d hd1 u.1,
        mem_centerSphere_of_smoothSphere P hd1 u⟩
      invFun := fun z ↦ ⟨(eucSuccEquiv d hd1).symm (z.1 - boundaryCenter P),
        mem_smoothSphere_of_centerSphere P hd1 z⟩
      left_inv := centerSphere_left_inv P hd1
      right_inv := centerSphere_right_inv P hd1
      continuous_toFun := Continuous.subtype_mk
        (continuous_const.add ((eucSuccEquiv d hd1).continuous.comp continuous_subtype_val))
        (mem_centerSphere_of_smoothSphere P hd1)
      continuous_invFun := Continuous.subtype_mk
        ((eucSuccEquiv d hd1).symm.continuous.comp
          (continuous_subtype_val.sub continuous_const))
        (mem_smoothSphere_of_centerSphere P hd1) }
  e.trans (((radialBoundaryHomeomorph P (boundaryCenter_mem_interior P) zero_lt_one).symm).trans
    (BoundaryPoint.homeomorphFrontier P).symm)

@[simp]
theorem val_polytopeRadialHomeomorph_apply (hd : 2 ≤ d) (u : SmoothSphere d) :
    (polytopeRadialHomeomorph P hd u).val =
      boundaryCenter P +
        polytopeRadius P (Nat.one_le_of_lt hd) u • eucSuccEquiv d (Nat.one_le_of_lt hd) u.1 := by
  change boundaryCenter P +
      (gauge (polytopeGaugeSet P (boundaryCenter P))
        ((boundaryCenter P + eucSuccEquiv d (Nat.one_le_of_lt hd) u.1) - boundaryCenter P))⁻¹ •
        ((boundaryCenter P + eucSuccEquiv d (Nat.one_le_of_lt hd) u.1) - boundaryCenter P) = _
  rw [add_sub_cancel_left, polytopeRadius]

@[simp]
theorem coe_polytopeRadialHomeomorph_symm_apply (hd : 2 ≤ d) (x : BoundaryPoint P) :
    ((polytopeRadialHomeomorph P hd).symm x : Euc ((d - 1) + 1)) =
      (eucSuccEquiv d (Nat.one_le_of_lt hd)).symm
        (‖x.val - boundaryCenter P‖⁻¹ • (x.val - boundaryCenter P)) := by
  have h : ((polytopeRadialHomeomorph P hd).symm x : Euc ((d - 1) + 1)) =
      (eucSuccEquiv d (Nat.one_le_of_lt hd)).symm
        (radialProj (boundaryCenter P) 1 x.val - boundaryCenter P) := rfl
  rw [h, radialProj_sub_center, one_div]

end FacetHalfspaces

/-! ### 2. Log-Sum-Exp Potential $\Phi_\beta$, Strictly Convex Bodies $K_\beta \to P$, &
Transversality -/

section LogSumExp

variable {d : ℕ} (P : ConvexPolytope d)

/-- Unshifted Log-Sum-Exp potential around $0$ (matching the paper's exact formula):
$\Phi_\beta(y) := \beta^{-1}\log\bigl(\sum_{F \in \mathcal{F}(P)} \exp(\beta(\langle u_F, y\rangle
- b_F))\bigr) + (2\beta^2)^{-1}(\|y\|^2 - R_{\max}^2)$. -/
def lsePotential (β : ℝ) (y : Euc d) : ℝ :=
  β⁻¹ * Real.log (∑ F ∈ P.facets, Real.exp (β * (⟪facetNormal P F, y⟫ - facetSupport P F))) +
    (2 * β ^ 2)⁻¹ * (‖y‖ ^ 2 - boundaryCircumradius P ^ 2)

/-- Level threshold $-(R_{\max}^2) / (2\beta^2)$ for `lsePotential P β` ensuring $K_\beta \subseteq
P$ for all $\beta > 0$. -/
def lseThreshold (β : ℝ) : ℝ :=
  -(boundaryCircumradius P ^ 2) / (2 * β ^ 2)

/-- Shifted Log-Sum-Exp potential $\widetilde{\Phi}_\beta(y) := \Phi_\beta(y) - \mathrm{threshold}
= \beta^{-1}\log\bigl(\sum_{F \in \mathcal{F}(P)} \exp(\beta(\langle u_F, y\rangle - b_F))\bigr) +
(2\beta^2)^{-1}\|y\|^2$. -/
def lseShiftedPotential (β : ℝ) (y : Euc d) : ℝ :=
  β⁻¹ * Real.log (∑ F ∈ P.facets, Real.exp (β * (⟪facetNormal P F, y⟫ - facetSupport P F))) +
    (2 * β ^ 2)⁻¹ * ‖y‖ ^ 2

theorem lsePotential_sub_threshold (β : ℝ) (y : Euc d) :
    lsePotential P β y - lseThreshold P β = lseShiftedPotential P β y := by
  unfold lsePotential lseThreshold lseShiftedPotential
  ring

/-- Smooth strictly convex body $K_\beta := \{x \in \mathbb{R}^d : \Phi_\beta(x - c) \le
\mathrm{lseThreshold}(P, \beta)\}$. -/
def smoothBody (β : ℝ) : Set (Euc d) :=
  {x : Euc d | lsePotential P β (x - boundaryCenter P) ≤ lseThreshold P β}

theorem mem_smoothBody_iff (β : ℝ) (x : Euc d) :
    x ∈ smoothBody P β ↔ lseShiftedPotential P β (x - boundaryCenter P) ≤ 0 := by
  rw [smoothBody, Set.mem_ofPred_eq, ← sub_nonpos, lsePotential_sub_threshold]

/-- Explicit inner-approximation relative error $\varepsilon_\beta := \frac{\beta \log |\mathcal{F}|
+ R_{\max}^2 / 2}{\beta^2 r_{\mathrm{in}}} \to 0$ as $\beta \to \infty$. -/
def smoothEps (β : ℝ) : ℝ :=
  (β * Real.log (P.facets.card : ℝ) + boundaryCircumradius P ^ 2 / 2) /
    (β ^ 2 * boundaryInradius P)

/-- Threshold $\beta_0(P)$ above which $\varepsilon_\beta \le 3/8 < 1/2$ and uniform radial
transversality holds on $\partial K_\beta$. -/
def smoothBetaThreshold : ℝ :=
  max 1 (max (4 * Real.log (P.facets.card : ℝ) / boundaryInradius P)
    (2 * boundaryCircumradius P / Real.sqrt (boundaryInradius P)))

theorem one_le_smoothBetaThreshold : 1 ≤ smoothBetaThreshold P :=
  le_max_left _ _

theorem smoothBetaThreshold_pos : 0 < smoothBetaThreshold P :=
  lt_of_lt_of_le zero_lt_one (one_le_smoothBetaThreshold P)

theorem lseExpSum_pos (hd : 1 ≤ d) (β : ℝ) (y : Euc d) :
    0 < ∑ F ∈ P.facets, Real.exp (β * (⟪facetNormal P F, y⟫ - facetSupport P F)) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) (facets_nonempty P hd)

/-- **Outer Inclusion $K_\beta \subseteq P$**: holds unconditionally for every $\beta > 0$. -/
theorem smoothBody_subset_carrier (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    smoothBody P β ⊆ P.carrier := by
  intro x hx
  rw [mem_smoothBody_iff] at hx
  rw [carrier_eq_inter_facetHalfspaces P hd, Set.mem_ofPred_eq]
  intro F hF
  set y := x - boundaryCenter P
  have hterm_le : Real.exp (β * (⟪facetNormal P F, y⟫ - facetSupport P F)) ≤
      ∑ F' ∈ P.facets, Real.exp (β * (⟪facetNormal P F', y⟫ - facetSupport P F')) :=
    Finset.single_le_sum
      (f := fun F' ↦ Real.exp (β * (⟪facetNormal P F', y⟫ - facetSupport P F')))
      (fun _ _ ↦ (Real.exp_pos _).le) hF
  have hlog_le : β * (⟪facetNormal P F, y⟫ - facetSupport P F) ≤
      Real.log (∑ F' ∈ P.facets, Real.exp (β * (⟪facetNormal P F', y⟫ - facetSupport P F'))) := by
    rw [← Real.log_exp (β * (⟪facetNormal P F, y⟫ - facetSupport P F))]
    exact Real.log_le_log (Real.exp_pos _) hterm_le
  have hquad_nonneg : 0 ≤ (2 * β ^ 2)⁻¹ * ‖y‖ ^ 2 := by positivity
  have hlog_nonpos :
      Real.log (∑ F' ∈ P.facets, Real.exp (β * (⟪facetNormal P F', y⟫ - facetSupport P F'))) ≤
        0 := by
    unfold lseShiftedPotential at hx
    have hmul : β⁻¹ * Real.log (∑ F' ∈ P.facets,
        Real.exp (β * (⟪facetNormal P F', y⟫ - facetSupport P F'))) ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hmul (inv_pos.mpr hβ)
  have hprod_nonpos : β * (⟪facetNormal P F, y⟫ - facetSupport P F) ≤ 0 :=
    hlog_le.trans hlog_nonpos
  have hsub_nonpos : ⟪facetNormal P F, y⟫ - facetSupport P F ≤ 0 :=
    nonpos_of_mul_nonpos_right hprod_nonpos hβ
  linarith

theorem smoothEps_pos (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    0 < smoothEps P β := by
  have hcard : (1 : ℝ) ≤ (P.facets.card : ℝ) := by exact_mod_cast facets_card_pos P hd
  exact lse_eps_pos hβ (boundaryInradius_pos P) (Real.log_nonneg hcard)
    (boundaryCircumradius_pos P)

theorem smoothEps_tendsto_zero :
    Tendsto (smoothEps P) atTop (𝓝 0) := by
  have hr : boundaryInradius P ≠ 0 := (boundaryInradius_pos P).ne'
  have hrew : smoothEps P = fun β ↦
      (Real.log (P.facets.card : ℝ) / boundaryInradius P) * β⁻¹ +
        (boundaryCircumradius P ^ 2 / (2 * boundaryInradius P)) * (β ^ 2)⁻¹ := by
    funext β
    by_cases hβ : β = 0
    · simp [smoothEps, hβ]
    · unfold smoothEps
      field_simp [hβ, hr]
  rw [hrew]
  have h1 : Tendsto (fun β : ℝ ↦ (Real.log (P.facets.card : ℝ) / boundaryInradius P) * β⁻¹)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero : Tendsto (fun β : ℝ ↦ β⁻¹) atTop (𝓝 0))
  have h2 : Tendsto (fun β : ℝ ↦
      (boundaryCircumradius P ^ 2 / (2 * boundaryInradius P)) * (β ^ 2)⁻¹) atTop (𝓝 0) := by
    have hpow : Tendsto (fun β : ℝ ↦ (β ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa only [mul_zero] using tendsto_const_nhds.mul hpow
  simpa only [add_zero] using h1.add h2

theorem smoothEps_le_three_eighths (hd : 1 ≤ d) {β : ℝ} (hβ : smoothBetaThreshold P < β) :
    smoothEps P β ≤ 3 / 8 := by
  have _ := hd
  have hβ1 : 1 < β := lt_of_le_of_lt (one_le_smoothBetaThreshold P) hβ
  have hβ0 : 0 < β := zero_lt_one.trans hβ1
  have hr : 0 < boundaryInradius P := boundaryInradius_pos P
  have hmax1 : 4 * Real.log (P.facets.card : ℝ) / boundaryInradius P < β :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hβ
  have hmax2 : 2 * boundaryCircumradius P / Real.sqrt (boundaryInradius P) < β :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hβ
  have hterm1 : Real.log (P.facets.card : ℝ) / β ≤ boundaryInradius P / 4 := by
    rw [div_le_iff₀ hβ0]
    have := (div_lt_iff₀ hr).mp hmax1
    linarith
  have hterm2 : boundaryCircumradius P ^ 2 / (2 * β ^ 2) ≤ boundaryInradius P / 8 := by
    have hsq_pos : 0 < Real.sqrt (boundaryInradius P) := Real.sqrt_pos.mpr hr
    have hmul := (div_lt_iff₀ hsq_pos).mp hmax2
    have hsq : (2 * boundaryCircumradius P) ^ 2 ≤ (β * Real.sqrt (boundaryInradius P)) ^ 2 := by
      nlinarith [boundaryCircumradius_pos P]
    rw [mul_pow, mul_pow, Real.sq_sqrt hr.le] at hsq
    rw [div_le_iff₀ (by positivity)]
    linarith
  unfold smoothEps
  rw [div_le_iff₀ (by positivity)]
  have h1 := (div_le_iff₀ hβ0).mp hterm1
  have h2 := (div_le_iff₀ (by positivity : 0 < 2 * β ^ 2)).mp hterm2
  nlinarith

/-- **Inner Approximation $(1 - \varepsilon_\beta)(P - c) \subseteq K_\beta - c$**: every scaled
point $c + (1 - \varepsilon_\beta)(z - c)$ for $z \in P$ belongs to $K_\beta$. -/
theorem scaled_carrier_subset_smoothBody (hd : 1 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) {z : Euc d} (hz : z ∈ P.carrier) :
    boundaryCenter P + (1 - smoothEps P β) • (z - boundaryCenter P) ∈ smoothBody P β := by
  have hβ0 : 0 < β := (smoothBetaThreshold_pos P).trans hβ
  have heps0 : 0 < smoothEps P β := smoothEps_pos P hd hβ0
  have heps_le : smoothEps P β ≤ 3 / 8 := smoothEps_le_three_eighths P hd hβ
  have h1meps : 0 ≤ 1 - smoothEps P β := by linarith
  rw [mem_smoothBody_iff, add_sub_cancel_left]
  set y := (1 - smoothEps P β) • (z - boundaryCenter P)
  have hy_norm : ‖y‖ ≤ boundaryCircumradius P := by
    have hball := carrier_subset_closedBall_circumradius P hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hball
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h1meps]
    nlinarith [norm_nonneg (z - boundaryCenter P)]
  have hexp_le : ∀ F ∈ P.facets,
      Real.exp (β * (⟪facetNormal P F, y⟫ - facetSupport P F)) ≤
        Real.exp (-β * smoothEps P β * boundaryInradius P) := by
    intro F _
    apply Real.exp_le_exp.mpr
    have hzF := inner_facetNormal_le_on_carrier P F hz
    have hbF := boundaryInradius_le_facetSupport P F
    rw [inner_smul_right]
    have hstep :
        (1 - smoothEps P β) * ⟪facetNormal P F, z - boundaryCenter P⟫ - facetSupport P F ≤
          -smoothEps P β * boundaryInradius P := by
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hstep hβ0.le
    linarith
  have hsum_le : ∑ F ∈ P.facets, Real.exp (β * (⟪facetNormal P F, y⟫ - facetSupport P F)) ≤
      (P.facets.card : ℝ) * Real.exp (-β * smoothEps P β * boundaryInradius P) := by
    calc ∑ F ∈ P.facets, Real.exp (β * (⟪facetNormal P F, y⟫ - facetSupport P F))
        ≤ ∑ _ ∈ P.facets, Real.exp (-β * smoothEps P β * boundaryInradius P) :=
          Finset.sum_le_sum hexp_le
      _ = (P.facets.card : ℝ) * Real.exp (-β * smoothEps P β * boundaryInradius P) := by
          simp
  have hcard_pos : (0 : ℝ) < (P.facets.card : ℝ) := by exact_mod_cast facets_card_pos P hd
  have hlog_le : Real.log (∑ F ∈ P.facets,
      Real.exp (β * (⟪facetNormal P F, y⟫ - facetSupport P F))) ≤
      Real.log (P.facets.card : ℝ) - β * smoothEps P β * boundaryInradius P := by
    calc Real.log (∑ F ∈ P.facets, Real.exp (β * (⟪facetNormal P F, y⟫ - facetSupport P F)))
        ≤ Real.log ((P.facets.card : ℝ) * Real.exp (-β * smoothEps P β * boundaryInradius P)) :=
          Real.log_le_log (lseExpSum_pos P hd β y) hsum_le
      _ = Real.log (P.facets.card : ℝ) + (-β * smoothEps P β * boundaryInradius P) := by
          rw [Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      _ = Real.log (P.facets.card : ℝ) - β * smoothEps P β * boundaryInradius P := by ring
  unfold lseShiftedPotential
  have hmul_log : β⁻¹ * Real.log (∑ F ∈ P.facets,
      Real.exp (β * (⟪facetNormal P F, y⟫ - facetSupport P F))) ≤
      β⁻¹ * Real.log (P.facets.card : ℝ) - smoothEps P β * boundaryInradius P := by
    have := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hβ0.le)
    have hcancel : β⁻¹ * (Real.log (P.facets.card : ℝ) - β * smoothEps P β * boundaryInradius P) =
        β⁻¹ * Real.log (P.facets.card : ℝ) - smoothEps P β * boundaryInradius P := by
      field_simp [hβ0.ne']
    linarith
  have hquad_le : (2 * β ^ 2)⁻¹ * ‖y‖ ^ 2 ≤ (2 * β ^ 2)⁻¹ * boundaryCircumradius P ^ 2 := by
    gcongr
  have heps_id : β⁻¹ * Real.log (P.facets.card : ℝ) - smoothEps P β * boundaryInradius P +
      (2 * β ^ 2)⁻¹ * boundaryCircumradius P ^ 2 = 0 := by
    unfold smoothEps
    have hr := (boundaryInradius_pos P).ne'
    field_simp [hβ0.ne', hr]
    ring
  linarith

theorem lseShiftedPotential_zero_neg (hd : 1 ≤ d) {β : ℝ} (hβ : smoothBetaThreshold P < β) :
    lseShiftedPotential P β 0 ≤ -(5 / 8) * boundaryInradius P := by
  have hβ0 : 0 < β := (smoothBetaThreshold_pos P).trans hβ
  have hr : 0 < boundaryInradius P := boundaryInradius_pos P
  have hmax1 : 4 * Real.log (P.facets.card : ℝ) / boundaryInradius P < β :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hβ
  have hsum_le : ∑ F ∈ P.facets, Real.exp (β * (⟪facetNormal P F, (0 : Euc d)⟫ - facetSupport P F))
      ≤ (P.facets.card : ℝ) * Real.exp (-β * boundaryInradius P) := by
    calc ∑ F ∈ P.facets, Real.exp (β * (⟪facetNormal P F, (0 : Euc d)⟫ - facetSupport P F))
        ≤ ∑ _ ∈ P.facets, Real.exp (-β * boundaryInradius P) := by
          refine Finset.sum_le_sum fun F _ ↦ Real.exp_le_exp.mpr ?_
          rw [inner_zero_right, zero_sub]
          nlinarith [boundaryInradius_le_facetSupport P F]
      _ = (P.facets.card : ℝ) * Real.exp (-β * boundaryInradius P) := by simp
  have hcard_pos : (0 : ℝ) < (P.facets.card : ℝ) := by exact_mod_cast facets_card_pos P hd
  have hlog : Real.log (∑ F ∈ P.facets,
      Real.exp (β * (⟪facetNormal P F, (0 : Euc d)⟫ - facetSupport P F))) ≤
      Real.log (P.facets.card : ℝ) - β * boundaryInradius P := by
    calc Real.log (∑ F ∈ P.facets,
          Real.exp (β * (⟪facetNormal P F, (0 : Euc d)⟫ - facetSupport P F)))
        ≤ Real.log ((P.facets.card : ℝ) * Real.exp (-β * boundaryInradius P)) :=
          Real.log_le_log (lseExpSum_pos P hd β 0) hsum_le
      _ = Real.log (P.facets.card : ℝ) - β * boundaryInradius P := by
          rw [Real.log_mul hcard_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
          ring
  unfold lseShiftedPotential
  rw [norm_zero, zero_pow two_ne_zero, mul_zero, add_zero]
  have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hβ0.le)
  have hcancel : β⁻¹ * (Real.log (P.facets.card : ℝ) - β * boundaryInradius P) =
      Real.log (P.facets.card : ℝ) / β - boundaryInradius P := by
    field_simp [hβ0.ne']
  have hterm1 : Real.log (P.facets.card : ℝ) / β ≤ boundaryInradius P / 4 := by
    rw [div_le_iff₀ hβ0]
    have := (div_lt_iff₀ hr).mp hmax1
    linarith
  linarith

/-- Closed ball of radius $r_{\mathrm{in}} / 2$ around `boundaryCenter P` lies inside $K_\beta$. -/
theorem closedBall_half_inradius_subset_smoothBody (hd : 1 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) :
    Metric.closedBall (boundaryCenter P) (boundaryInradius P / 2) ⊆ smoothBody P β := by
  intro x hx
  have heps_le : smoothEps P β ≤ 3 / 8 := smoothEps_le_three_eighths P hd hβ
  have h1meps_pos : 0 < 1 - smoothEps P β := by linarith
  let z : Euc d := boundaryCenter P + (1 - smoothEps P β)⁻¹ • (x - boundaryCenter P)
  have hzP : z ∈ P.carrier := by
    apply closedBall_boundaryInradius_subset P
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos h1meps_pos]
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    rw [inv_mul_le_iff₀ h1meps_pos]
    nlinarith [boundaryInradius_pos P]
  have hmem := scaled_carrier_subset_smoothBody P hd hβ hzP
  have hzx : boundaryCenter P + (1 - smoothEps P β) • (z - boundaryCenter P) = x := by
    dsimp [z]
    rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ h1meps_pos.ne', one_smul, add_sub_cancel]
  rwa [hzx] at hmem

theorem center_mem_interior_smoothBody (hd : 1 ≤ d) {β : ℝ} (hβ : smoothBetaThreshold P < β) :
    boundaryCenter P ∈ interior (smoothBody P β) :=
  mem_interior.mpr ⟨Metric.ball (boundaryCenter P) (boundaryInradius P / 2),
    Metric.ball_subset_closedBall.trans (closedBall_half_inradius_subset_smoothBody P hd hβ),
    Metric.isOpen_ball, Metric.mem_ball_self (half_pos (boundaryInradius_pos P))⟩

/-! #### Smoothness, Explicit Gradient, Strict Convexity, and Radial Transversality of $\Phi_\beta$
-/

/-- Softmax weight $w_F(y) := \frac{\exp(\beta(\langle u_F, y\rangle - b_F))}{\sum_{F'}
\exp(\beta(\langle u_{F'}, y\rangle - b_{F'}))}$. -/
def softmaxWeight (β : ℝ) (y : Euc d) (F : P.Facet) : ℝ :=
  Real.exp (β * (⟪facetNormal P F, y⟫ - facetSupport P F)) /
    (∑ F' ∈ P.facets, Real.exp (β * (⟪facetNormal P F', y⟫ - facetSupport P F')))

/-- Explicit Euclidean gradient $\nabla \Phi_\beta(y) = \sum_{F \in \mathcal{F}(P)} w_F(y)\,u_F +
\beta^{-2} y$. -/
def lseGrad (β : ℝ) (y : Euc d) : Euc d :=
  (∑ F ∈ P.facets, softmaxWeight P β y F • facetNormal P F) + (β ^ 2)⁻¹ • y

theorem softmaxWeight_pos (hd : 1 ≤ d) (β : ℝ) (y : Euc d) (F : P.Facet) :
    0 < softmaxWeight P β y F :=
  div_pos (Real.exp_pos _) (lseExpSum_pos P hd β y)

theorem sum_softmaxWeight_eq_one (hd : 1 ≤ d) (β : ℝ) (y : Euc d) :
    ∑ F ∈ P.facets, softmaxWeight P β y F = 1 := by
  unfold softmaxWeight
  rw [← Finset.sum_div]
  exact div_self (lseExpSum_pos P hd β y).ne'

theorem contDiff_lseShiftedPotential (hd : 1 ≤ d) {β : ℝ} (_hβ : 0 < β) :
    ContDiff ℝ ∞ (lseShiftedPotential P β) := by
  unfold lseShiftedPotential
  have hsum : ContDiff ℝ ∞ (fun y : Euc d ↦
      ∑ F ∈ P.facets, Real.exp (β * (⟪facetNormal P F, y⟫ - facetSupport P F))) :=
    ContDiff.sum fun F _ ↦ Real.contDiff_exp.comp
      (contDiff_const.mul (((innerSL ℝ (facetNormal P F)).contDiff).sub contDiff_const))
  exact (contDiff_const.mul (hsum.log fun y ↦ (lseExpSum_pos P hd β y).ne')).add
    (contDiff_const.mul (contDiff_norm_sq ℝ))

theorem contDiff_softmaxWeight (hd : 1 ≤ d) (β : ℝ) (F : P.Facet) :
    ContDiff ℝ ∞ (fun y : Euc d ↦ softmaxWeight P β y F) := by
  unfold softmaxWeight
  have hnum : ContDiff ℝ ∞ (fun y : Euc d ↦
      Real.exp (β * (⟪facetNormal P F, y⟫ - facetSupport P F))) :=
    Real.contDiff_exp.comp
      (contDiff_const.mul (((innerSL ℝ (facetNormal P F)).contDiff).sub contDiff_const))
  have hden : ContDiff ℝ ∞ (fun y : Euc d ↦
      ∑ F' ∈ P.facets, Real.exp (β * (⟪facetNormal P F', y⟫ - facetSupport P F'))) :=
    ContDiff.sum fun F' _ ↦ Real.contDiff_exp.comp
      (contDiff_const.mul (((innerSL ℝ (facetNormal P F')).contDiff).sub contDiff_const))
  exact hnum.div hden fun y ↦ (lseExpSum_pos P hd β y).ne'

theorem contDiff_lseGrad (hd : 1 ≤ d) (β : ℝ) :
    ContDiff ℝ ∞ (lseGrad P β) := by
  unfold lseGrad
  exact (ContDiff.sum fun F _ ↦ (contDiff_softmaxWeight P hd β F).smul contDiff_const).add
    (contDiff_id.const_smul (β ^ 2)⁻¹)

theorem hasFDerivAt_lseShiftedPotential (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) (y : Euc d) :
    HasFDerivAt (lseShiftedPotential P β) (innerSL ℝ (lseGrad P β y)) y := by
  set S : Euc d → ℝ := fun z ↦
    ∑ F ∈ P.facets, Real.exp (β * (⟪facetNormal P F, z⟫ - facetSupport P F))
  have hS_pos : 0 < S y := lseExpSum_pos P hd β y
  have hterm : ∀ F ∈ P.facets, HasFDerivAt
      (fun z : Euc d ↦ Real.exp (β * (⟪facetNormal P F, z⟫ - facetSupport P F)))
      ((Real.exp (β * (⟪facetNormal P F, y⟫ - facetSupport P F)) * β) •
        innerSL ℝ (facetNormal P F)) y := by
    intro F _
    have hin : HasFDerivAt (fun z : Euc d ↦ ⟪facetNormal P F, z⟫ - facetSupport P F)
        (innerSL ℝ (facetNormal P F)) y :=
      (innerSL ℝ (facetNormal P F)).hasFDerivAt.sub_const (facetSupport P F)
    have hmul : HasFDerivAt (fun z : Euc d ↦ β * (⟪facetNormal P F, z⟫ - facetSupport P F))
        (β • innerSL ℝ (facetNormal P F)) y :=
      hin.const_mul β
    exact (Real.hasDerivAt_exp _).comp_hasFDerivAt y hmul |>.congr_fderiv (by
      ext v
      simp [smul_eq_mul, mul_assoc])
  have hS_deriv : HasFDerivAt S
      (∑ F ∈ P.facets, (Real.exp (β * (⟪facetNormal P F, y⟫ - facetSupport P F)) * β) •
        innerSL ℝ (facetNormal P F)) y :=
    HasFDerivAt.fun_sum hterm
  have hlog : HasFDerivAt (fun z ↦ β⁻¹ * Real.log (S z))
      (β⁻¹ • (S y)⁻¹ • ∑ F ∈ P.facets,
        (Real.exp (β * (⟪facetNormal P F, y⟫ - facetSupport P F)) * β) •
          innerSL ℝ (facetNormal P F)) y :=
    ((Real.hasDerivAt_log hS_pos.ne').comp_hasFDerivAt y hS_deriv).const_mul β⁻¹ |>.congr_fderiv
      (by ext v; simp [smul_eq_mul, mul_assoc])
  have hquad : HasFDerivAt (fun z : Euc d ↦ (2 * β ^ 2)⁻¹ * ‖z‖ ^ 2)
      ((2 * β ^ 2)⁻¹ • (2 • innerSL ℝ y)) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul (2 * β ^ 2)⁻¹
  refine (hlog.add hquad).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, sum_apply, innerSL_apply_apply, lseGrad, inner_add_left,
    sum_inner, real_inner_smul_left, softmaxWeight, S, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    field_simp [hβ.ne', hS_pos.ne']
  · have hns : (2 : ℕ) • ⟪y, v⟫ = 2 * ⟪y, v⟫ := two_nsmul ⟪y, v⟫ |>.trans (two_mul _).symm
    rw [hns]
    field_simp [hβ.ne']

/-- Explicit Hessian quadratic-form lower bound:
$\langle h, D(\nabla \Phi_\beta)_y(h)\rangle \ge \beta^{-2} \|h\|^2$ for every $y, h \in
\mathbb{R}^d$. -/
theorem inner_fderiv_lseGrad_ge (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) (y h : Euc d) :
    (β ^ 2)⁻¹ * ‖h‖ ^ 2 ≤ ⟪h, fderiv ℝ (lseGrad P β) y h⟫ := by
  set S : Euc d → ℝ := fun z ↦
    ∑ F ∈ P.facets, Real.exp (β * (⟪facetNormal P F, z⟫ - facetSupport P F))
  have hS_pos : 0 < S y := lseExpSum_pos P hd β y
  have hterm_exp : ∀ F ∈ P.facets, HasFDerivAt
      (fun z : Euc d ↦ Real.exp (β * (⟪facetNormal P F, z⟫ - facetSupport P F)))
      ((Real.exp (β * (⟪facetNormal P F, y⟫ - facetSupport P F)) * β) •
        innerSL ℝ (facetNormal P F)) y := by
    intro F _
    have hin : HasFDerivAt (fun z : Euc d ↦ ⟪facetNormal P F, z⟫ - facetSupport P F)
        (innerSL ℝ (facetNormal P F)) y :=
      (innerSL ℝ (facetNormal P F)).hasFDerivAt.sub_const (facetSupport P F)
    exact ((Real.hasDerivAt_exp _).comp_hasFDerivAt y (hin.const_mul β)).congr_fderiv
      (by ext v; simp [smul_eq_mul, mul_assoc])
  have hS_deriv : HasFDerivAt S
      (∑ F ∈ P.facets, (Real.exp (β * (⟪facetNormal P F, y⟫ - facetSupport P F)) * β) •
        innerSL ℝ (facetNormal P F)) y :=
    HasFDerivAt.fun_sum hterm_exp
  have hw_deriv : ∀ F ∈ P.facets, HasFDerivAt (fun z ↦ softmaxWeight P β z F)
      (β • softmaxWeight P β y F •
        (innerSL ℝ (facetNormal P F) -
          ∑ F' ∈ P.facets, softmaxWeight P β y F' • innerSL ℝ (facetNormal P F'))) y := by
    intro F hF
    have hS_inv : HasFDerivAt (fun z ↦ (S z)⁻¹) (-(S y ^ 2)⁻¹ •
        ∑ F' ∈ P.facets, (Real.exp (β * (⟪facetNormal P F', y⟫ - facetSupport P F')) * β) •
          innerSL ℝ (facetNormal P F')) y :=
      ((hasDerivAt_inv hS_pos.ne').comp_hasFDerivAt y hS_deriv).congr_fderiv (by
        ext v
        simp [smul_eq_mul, mul_comm])
    have hprod := (hterm_exp F hF).mul hS_inv
    have hfun : (fun z ↦ softmaxWeight P β z F) =
        fun z ↦ Real.exp (β * (⟪facetNormal P F, z⟫ - facetSupport P F)) * (S z)⁻¹ :=
      funext fun z ↦ div_eq_mul_inv _ _
    rw [hfun]
    refine hprod.congr_fderiv ?_
    ext v
    have hS_ne : S y ≠ 0 := hS_pos.ne'
    simp only [add_apply, smul_apply, sub_apply, sum_apply, innerSL_apply_apply,
      smul_eq_mul, softmaxWeight]
    change Real.exp (β * (⟪facetNormal P F, y⟫ - facetSupport P F)) *
        (-(S y ^ 2)⁻¹ * ∑ i ∈ P.facets,
          Real.exp (β * (⟪facetNormal P i, y⟫ - facetSupport P i)) * β * ⟪facetNormal P i, v⟫) +
      (S y)⁻¹ * (Real.exp (β * (⟪facetNormal P F, y⟫ - facetSupport P F)) * β *
        ⟪facetNormal P F, v⟫) =
      β * (Real.exp (β * (⟪facetNormal P F, y⟫ - facetSupport P F)) / S y *
        (⟪facetNormal P F, v⟫ - ∑ i ∈ P.facets,
          Real.exp (β * (⟪facetNormal P i, y⟫ - facetSupport P i)) / S y * ⟪facetNormal P i, v⟫))
    have hsum1 : (∑ i ∈ P.facets,
        Real.exp (β * (⟪facetNormal P i, y⟫ - facetSupport P i)) * β * ⟪facetNormal P i, v⟫) =
        β * ∑ i ∈ P.facets,
          Real.exp (β * (⟪facetNormal P i, y⟫ - facetSupport P i)) * ⟪facetNormal P i, v⟫ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum2 : (∑ i ∈ P.facets,
        Real.exp (β * (⟪facetNormal P i, y⟫ - facetSupport P i)) / S y * ⟪facetNormal P i, v⟫) =
        (S y)⁻¹ * ∑ i ∈ P.facets,
          Real.exp (β * (⟪facetNormal P i, y⟫ - facetSupport P i)) * ⟪facetNormal P i, v⟫ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [div_eq_mul_inv]; ring
    rw [hsum1, hsum2, div_eq_mul_inv, sq, mul_inv]
    ring
  have hgrad_deriv : HasFDerivAt (lseGrad P β)
      ((∑ F ∈ P.facets, (β • softmaxWeight P β y F •
          (innerSL ℝ (facetNormal P F) -
            ∑ F' ∈ P.facets, softmaxWeight P β y F' • innerSL ℝ (facetNormal P F'))).smulRight
          (facetNormal P F)) +
        (β ^ 2)⁻¹ • ContinuousLinearMap.id ℝ (Euc d)) y := by
    unfold lseGrad
    exact (HasFDerivAt.fun_sum fun F hF ↦ (hw_deriv F hF).smul_const (facetNormal P F)).add
      ((hasFDerivAt_id y).const_smul (β ^ 2)⁻¹)
  rw [hgrad_deriv.fderiv]
  simp only [add_apply, sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    sub_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    inner_add_right, inner_sum, inner_smul_right, smul_eq_mul]
  let m : ℝ := ∑ F' ∈ P.facets, softmaxWeight P β y F' * ⟪facetNormal P F', h⟫
  have hcov_nonneg : 0 ≤ ∑ F ∈ P.facets,
      β * (softmaxWeight P β y F * (⟪facetNormal P F, h⟫ - m)) * ⟪h, facetNormal P F⟫ := by
    have hsum_one := sum_softmaxWeight_eq_one P hd β y
    have hcomm : ∑ F ∈ P.facets,
        β * (softmaxWeight P β y F * (⟪facetNormal P F, h⟫ - m)) * ⟪h, facetNormal P F⟫ =
        ∑ F ∈ P.facets,
          β * (softmaxWeight P β y F * (⟪facetNormal P F, h⟫ - m)) * ⟪facetNormal P F, h⟫ :=
      Finset.sum_congr rfl fun F _ ↦ by rw [real_inner_comm h]
    rw [hcomm]
    have hzero : ∑ F ∈ P.facets, softmaxWeight P β y F * (⟪facetNormal P F, h⟫ - m) = 0 := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_one, one_mul]
      exact sub_self m
    have hvar : ∑ F ∈ P.facets,
        β * (softmaxWeight P β y F * (⟪facetNormal P F, h⟫ - m)) * ⟪facetNormal P F, h⟫ =
        β * ∑ F ∈ P.facets, softmaxWeight P β y F * (⟪facetNormal P F, h⟫ - m) ^ 2 := by
      calc ∑ F ∈ P.facets,
            β * (softmaxWeight P β y F * (⟪facetNormal P F, h⟫ - m)) * ⟪facetNormal P F, h⟫
          = β * ∑ F ∈ P.facets,
              softmaxWeight P β y F * (⟪facetNormal P F, h⟫ - m) * ⟪facetNormal P F, h⟫ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun F _ ↦ by ring
        _ = β * ∑ F ∈ P.facets,
              (softmaxWeight P β y F * (⟪facetNormal P F, h⟫ - m) ^ 2 +
                m * (softmaxWeight P β y F * (⟪facetNormal P F, h⟫ - m))) := by
            congr 1
            exact Finset.sum_congr rfl fun F _ ↦ by ring
        _ = β * (∑ F ∈ P.facets, softmaxWeight P β y F * (⟪facetNormal P F, h⟫ - m) ^ 2 +
              m * ∑ F ∈ P.facets, softmaxWeight P β y F * (⟪facetNormal P F, h⟫ - m)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = β * ∑ F ∈ P.facets, softmaxWeight P β y F * (⟪facetNormal P F, h⟫ - m) ^ 2 := by
            rw [hzero, mul_zero, add_zero]
    rw [hvar]
    exact mul_nonneg hβ.le (Finset.sum_nonneg fun F _ ↦
      mul_nonneg (softmaxWeight_pos P hd β y F).le (sq_nonneg _))
  rw [real_inner_self_eq_norm_sq]
  linarith

theorem convex_smoothBody (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    Convex ℝ (smoothBody P β) := by
  have hconv_pot : ConvexOn ℝ Set.univ (lseShiftedPotential P β) := by
    refine ⟨convex_univ, fun y _ z _ a b ha hb hab ↦ ?_⟩
    let g : ℝ → ℝ := fun t ↦ lseShiftedPotential P β ((1 - t) • y + t • z)
    have hseg : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (1 - s) • y + s • z) (z - y) t := fun t ↦ by
      have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const y
      have h2 := (hasDerivAt_id t).smul_const z
      exact (h1.add h2).congr_deriv (by module)
    have hg_deriv : ∀ t : ℝ, HasDerivAt g
        ⟪lseGrad P β ((1 - t) • y + t • z), z - y⟫ t := fun t ↦ by
      simpa only [g, Function.comp_def, innerSL_apply_apply] using
        (hasFDerivAt_lseShiftedPotential P hd hβ ((1 - t) • y + t • z)).comp_hasDerivAt t
          (hseg t)
    have hg'_deriv : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ ↦ ⟪lseGrad P β ((1 - s) • y + s • z), z - y⟫)
          ⟪z - y, fderiv ℝ (lseGrad P β) ((1 - t) • y + t • z) (z - y)⟫ t := fun t ↦ by
      have hG := (((contDiff_lseGrad P hd β).differentiable (by simp)).differentiableAt
        ).hasFDerivAt.comp_hasDerivAt t (hseg t)
      have hin : HasDerivAt (fun s : ℝ ↦ ⟪z - y, lseGrad P β ((1 - s) • y + s • z)⟫)
          ⟪z - y, fderiv ℝ (lseGrad P β) ((1 - t) • y + t • z) (z - y)⟫ t := by
        simpa only [Function.comp_def, innerSL_apply_apply] using
          (innerSL ℝ (z - y)).hasFDerivAt.comp_hasDerivAt t hG
      exact hin.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ real_inner_comm _ _)
    have hg'_mono : Monotone fun t : ℝ ↦ ⟪lseGrad P β ((1 - t) • y + t • z), z - y⟫ := by
      refine monotone_of_deriv_nonneg (fun t ↦ (hg'_deriv t).differentiableAt) fun t ↦ ?_
      rw [(hg'_deriv t).deriv]
      exact (by positivity : (0 : ℝ) ≤ (β ^ 2)⁻¹ * ‖z - y‖ ^ 2).trans
        (inner_fderiv_lseGrad_ge P hd hβ _ (z - y))
    have hg_conv : ConvexOn ℝ Set.univ g :=
      (show MonotoneOn (deriv g) (interior Set.univ) from fun s _ t _ hst ↦ by
        rw [(hg_deriv s).deriv, (hg_deriv t).deriv]
        exact hg'_mono hst).convexOn_of_deriv convex_univ
        (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hg_deriv t).differentiableAt.differentiableWithinAt)
    have hval := hg_conv.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) ha hb hab
    have hpt : (1 - (a * 0 + b * 1)) • y + (a * 0 + b * 1) • z = a • y + b • z := by
      have ha1 : 1 - b = a := by linarith
      simp [ha1]
    have h0 : g 0 = lseShiftedPotential P β y := by simp [g]
    have h1 : g 1 = lseShiftedPotential P β z := by simp [g]
    have hmid : g (a • (0 : ℝ) + b • (1 : ℝ)) = lseShiftedPotential P β (a • y + b • z) := by
      simpa [g, smul_eq_mul] using congrArg (lseShiftedPotential P β) hpt
    rw [h0, h1, hmid] at hval
    exact hval
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  rw [mem_smoothBody_iff] at hx₁ hx₂ ⊢
  have hsub : a • x₁ + b • x₂ - boundaryCenter P =
      a • (x₁ - boundaryCenter P) + b • (x₂ - boundaryCenter P) := by
    calc a • x₁ + b • x₂ - boundaryCenter P
        = a • x₁ + b • x₂ - (a + b) • boundaryCenter P := by rw [hab, one_smul]
      _ = a • (x₁ - boundaryCenter P) + b • (x₂ - boundaryCenter P) := by module
  rw [hsub]
  have hle := hconv_pot.2 (mem_univ (x₁ - boundaryCenter P)) (mem_univ (x₂ - boundaryCenter P))
    ha hb hab
  simp only [smul_eq_mul] at hle
  nlinarith

/-- **Uniform Radial Transversality**: at every level-set point $\widetilde{\Phi}_\beta(y) = 0$
with $\beta > \beta_0(P)$, $\langle \nabla \Phi_\beta(y), y\rangle \ge \frac{5}{8} r_{\mathrm{in}} >
0$ and hence $\nabla \Phi_\beta(y) \neq 0$. -/
theorem inner_lseGrad_self_ge_on_levelSet (hd : 1 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) {y : Euc d} (hy : lseShiftedPotential P β y = 0) :
    (5 / 8 : ℝ) * boundaryInradius P ≤ ⟪lseGrad P β y, y⟫ := by
  have hβ0 : 0 < β := (smoothBetaThreshold_pos P).trans hβ
  have hr : 0 < boundaryInradius P := boundaryInradius_pos P
  have hy_mem : boundaryCenter P + y ∈ smoothBody P β := by
    rw [mem_smoothBody_iff, add_sub_cancel_left]
    exact hy.le
  have hyP : boundaryCenter P + y ∈ P.carrier :=
    smoothBody_subset_carrier P hd hβ0 hy_mem
  have hy_norm : ‖y‖ ≤ boundaryCircumradius P := by
    have hball := carrier_subset_closedBall_circumradius P hyP
    rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left] at hball
  set S := ∑ F ∈ P.facets, Real.exp (β * (⟪facetNormal P F, y⟫ - facetSupport P F))
  have hS_pos : 0 < S := lseExpSum_pos P hd β y
  have hlogS : Real.log S = -(‖y‖ ^ 2 / (2 * β)) := by
    unfold lseShiftedPotential at hy
    have h1 : β⁻¹ * Real.log S = -(2 * β ^ 2)⁻¹ * ‖y‖ ^ 2 := by linarith
    have h2 : β * (β⁻¹ * Real.log S) = β * (-(2 * β ^ 2)⁻¹ * ‖y‖ ^ 2) :=
      congrArg (β * ·) h1
    field_simp [hβ0.ne'] at h2 ⊢
    linarith
  have hentropy : -Real.log (P.facets.card : ℝ) ≤
      ∑ F ∈ P.facets, softmaxWeight P β y F * Real.log (softmaxWeight P β y F) := by
    have hsum_one := sum_softmaxWeight_eq_one P hd β y
    have hcard_pos : (0 : ℝ) < (P.facets.card : ℝ) := by exact_mod_cast facets_card_pos P hd
    have hpt : ∀ F ∈ P.facets,
        softmaxWeight P β y F * (-Real.log (P.facets.card : ℝ)) -
          softmaxWeight P β y F * Real.log (softmaxWeight P β y F) ≤
          (P.facets.card : ℝ)⁻¹ - softmaxWeight P β y F := by
      intro F _
      have hw_pos := softmaxWeight_pos P hd β y F
      have hlog_le := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hw_pos hcard_pos))
      rw [Real.log_inv, Real.log_mul hw_pos.ne' hcard_pos.ne'] at hlog_le
      have hmul := mul_le_mul_of_nonneg_left hlog_le hw_pos.le
      have hsimp : softmaxWeight P β y F * ((softmaxWeight P β y F * (P.facets.card : ℝ))⁻¹ - 1) =
          (P.facets.card : ℝ)⁻¹ - softmaxWeight P β y F := by
        field_simp [hw_pos.ne', hcard_pos.ne']
      linarith
    have hsum_pt := Finset.sum_le_sum hpt
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_one, one_mul, Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne', hsum_one, sub_self] at hsum_pt
    linarith
  have hw_id : ∑ F ∈ P.facets,
      softmaxWeight P β y F * (β * (⟪facetNormal P F, y⟫ - facetSupport P F)) =
      (∑ F ∈ P.facets, softmaxWeight P β y F * Real.log (softmaxWeight P β y F)) + Real.log S := by
    have hsum_one := sum_softmaxWeight_eq_one P hd β y
    have hpt : ∀ F ∈ P.facets,
        β * (⟪facetNormal P F, y⟫ - facetSupport P F) =
          Real.log (softmaxWeight P β y F) + Real.log S := by
      intro F _
      unfold softmaxWeight
      rw [Real.log_div (Real.exp_pos _).ne' hS_pos.ne', Real.log_exp]
      ring
    calc ∑ F ∈ P.facets,
          softmaxWeight P β y F * (β * (⟪facetNormal P F, y⟫ - facetSupport P F))
        = ∑ F ∈ P.facets,
            softmaxWeight P β y F * (Real.log (softmaxWeight P β y F) + Real.log S) :=
          Finset.sum_congr rfl fun F hF ↦ by rw [hpt F hF]
      _ = (∑ F ∈ P.facets, softmaxWeight P β y F * Real.log (softmaxWeight P β y F)) +
            Real.log S := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_one, one_mul]
  have hb_sum : boundaryInradius P ≤ ∑ F ∈ P.facets, softmaxWeight P β y F * facetSupport P F := by
    calc boundaryInradius P
        = (∑ F ∈ P.facets, softmaxWeight P β y F) * boundaryInradius P := by
          rw [sum_softmaxWeight_eq_one P hd β y, one_mul]
      _ = ∑ F ∈ P.facets, softmaxWeight P β y F * boundaryInradius P := Finset.sum_mul _ _ _
      _ ≤ ∑ F ∈ P.facets, softmaxWeight P β y F * facetSupport P F :=
          Finset.sum_le_sum fun F _ ↦ mul_le_mul_of_nonneg_left
            (boundaryInradius_le_facetSupport P F) (softmaxWeight_pos P hd β y F).le
  have hinner_expand : ⟪lseGrad P β y, y⟫ =
      (∑ F ∈ P.facets, softmaxWeight P β y F * ⟪facetNormal P F, y⟫) +
        (β ^ 2)⁻¹ * ‖y‖ ^ 2 := by
    simp only [lseGrad, inner_add_left, sum_inner, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
  have hweighted_ge : β * (∑ F ∈ P.facets, softmaxWeight P β y F * ⟪facetNormal P F, y⟫) ≥
      β * boundaryInradius P - Real.log (P.facets.card : ℝ) - ‖y‖ ^ 2 / (2 * β) := by
    have hlhs : ∑ F ∈ P.facets,
        softmaxWeight P β y F * (β * (⟪facetNormal P F, y⟫ - facetSupport P F)) =
        β * (∑ F ∈ P.facets, softmaxWeight P β y F * ⟪facetNormal P F, y⟫) -
          β * (∑ F ∈ P.facets, softmaxWeight P β y F * facetSupport P F) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun F _ ↦ by ring
    rw [hw_id] at hlhs
    linarith [hentropy, hlogS, mul_le_mul_of_nonneg_left hb_sum hβ0.le]
  have hdiv := mul_le_mul_of_nonneg_left hweighted_ge.le (inv_nonneg.mpr hβ0.le)
  have hrhs_eq : β⁻¹ * (β * boundaryInradius P - Real.log (P.facets.card : ℝ) -
      ‖y‖ ^ 2 / (2 * β)) =
      boundaryInradius P - Real.log (P.facets.card : ℝ) / β - ‖y‖ ^ 2 / (2 * β ^ 2) := by
    field_simp [hβ0.ne']
  have hlhs_eq : β⁻¹ * (β * ∑ F ∈ P.facets, softmaxWeight P β y F * ⟪facetNormal P F, y⟫) =
      ∑ F ∈ P.facets, softmaxWeight P β y F * ⟪facetNormal P F, y⟫ := by
    field_simp [hβ0.ne']
  rw [hrhs_eq, hlhs_eq] at hdiv
  have heps_le := smoothEps_le_three_eighths P hd hβ
  have heps_mul : Real.log (P.facets.card : ℝ) / β +
      boundaryCircumradius P ^ 2 / (2 * β ^ 2) = smoothEps P β * boundaryInradius P := by
    unfold smoothEps
    field_simp [hβ0.ne', hr.ne']
  have hy_sq : ‖y‖ ^ 2 / (2 * β ^ 2) ≤ boundaryCircumradius P ^ 2 / (2 * β ^ 2) := by
    gcongr
  rw [hinner_expand]
  have hpos_quad : 0 ≤ (β ^ 2)⁻¹ * ‖y‖ ^ 2 := by positivity
  nlinarith

theorem norm_lseGrad_le (hd : 1 ≤ d) {β : ℝ} (hβ : 1 ≤ β) {y : Euc d}
    (hy : ‖y‖ ≤ 2 * boundaryCircumradius P) :
    ‖lseGrad P β y‖ ≤ 1 + 2 * boundaryCircumradius P := by
  unfold lseGrad
  have hβ2 : 1 ≤ β ^ 2 := by nlinarith
  have hinv_le : (β ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hβ2
  calc ‖(∑ F ∈ P.facets, softmaxWeight P β y F • facetNormal P F) + (β ^ 2)⁻¹ • y‖
      ≤ ‖∑ F ∈ P.facets, softmaxWeight P β y F • facetNormal P F‖ + ‖(β ^ 2)⁻¹ • y‖ :=
        norm_add_le _ _
    _ ≤ (∑ F ∈ P.facets, ‖softmaxWeight P β y F • facetNormal P F‖) + (β ^ 2)⁻¹ * ‖y‖ := by
        gcongr
        · exact norm_sum_le _ _
        · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    _ = 1 + (β ^ 2)⁻¹ * ‖y‖ := by
        congr 1
        have : ∀ F ∈ P.facets,
            ‖softmaxWeight P β y F • facetNormal P F‖ = softmaxWeight P β y F := fun F _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (softmaxWeight_pos P hd β y F),
            norm_facetNormal, mul_one]
        rw [Finset.sum_congr rfl this, sum_softmaxWeight_eq_one P hd β y]
    _ ≤ 1 + 1 * (2 * boundaryCircumradius P) := by
        gcongr
    _ = 1 + 2 * boundaryCircumradius P := by ring

end LogSumExp

/-! ### 3. Smooth Radial Profile $\rho_\beta : S^{d-1} \to (0, \infty)$ & Riemannian Manifold
$M_\beta$ -/

section SmoothHypersurfaceManifold

variable {d : ℕ} (P : ConvexPolytope d)

theorem existsUnique_smoothRadius (hd : 1 ≤ d) {β : ℝ} (hβ : smoothBetaThreshold P < β)
    {v : Euc d} (hv : v ≠ 0) :
    ∃! r : ℝ, 0 < r ∧ lseShiftedPotential P β (r • v) = 0 := by
  have hβ0 : 0 < β := (smoothBetaThreshold_pos P).trans hβ
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let g : ℝ → ℝ := fun r ↦ lseShiftedPotential P β (r • v)
  have hg_cont : Continuous g :=
    (contDiff_lseShiftedPotential P hd hβ0).continuous.comp (continuous_id.smul continuous_const)
  have hg_deriv : ∀ r : ℝ, HasDerivAt g ⟪lseGrad P β (r • v), v⟫ r := fun r ↦ by
    have hray : HasDerivAt (fun s : ℝ ↦ s • v) v r :=
      ((hasDerivAt_id' r).smul_const v).congr_deriv (one_smul ℝ v)
    exact (hasFDerivAt_lseShiftedPotential P hd hβ0 (r • v)).comp_hasDerivAt r hray
  have hg0 : g 0 < 0 := by
    have h0 := lseShiftedPotential_zero_neg P hd hβ
    have hr := boundaryInradius_pos P
    dsimp [g]
    rw [zero_smul]
    linarith
  let r_hi : ℝ := (boundaryCircumradius P + 1) / ‖v‖
  have hr_hi_pos : 0 < r_hi := div_pos (by linarith [boundaryCircumradius_pos P]) hv_pos
  have hghi : 0 < g r_hi := by
    by_contra hle
    push Not at hle
    have hmem : boundaryCenter P + r_hi • v ∈ smoothBody P β := by
      rw [mem_smoothBody_iff, add_sub_cancel_left]
      exact hle
    have hP := smoothBody_subset_carrier P hd hβ0 hmem
    have hball := carrier_subset_closedBall_circumradius P hP
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr_hi_pos] at hball
    have hnorm : r_hi * ‖v‖ = boundaryCircumradius P + 1 := div_mul_cancel₀ _ hv_pos.ne'
    linarith
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := intermediate_value_Icc hr_hi_pos.le hg_cont.continuousOn
    ⟨hg0.le, hghi.le⟩
  have hr₀_pos : 0 < r₀ := lt_of_le_of_ne hr₀_mem.1 fun h ↦ by
    subst h
    exact hg0.ne hr₀_eq
  refine ⟨r₀, ⟨hr₀_pos, hr₀_eq⟩, fun r₁ ⟨hr₁_pos, hr₁_eq⟩ ↦ ?_⟩
  have hg'_strict : StrictMono fun r : ℝ ↦ ⟪lseGrad P β (r • v), v⟫ := by
    refine strictMono_of_deriv_pos fun r ↦ ?_
    have hray : HasDerivAt (fun s : ℝ ↦ s • v) v r :=
      ((hasDerivAt_id' r).smul_const v).congr_deriv (one_smul ℝ v)
    have hG := (((contDiff_lseGrad P hd β).differentiable (by simp)).differentiableAt
      ).hasFDerivAt.comp_hasDerivAt r hray
    have hin : HasDerivAt (fun s ↦ ⟪lseGrad P β (s • v), v⟫)
        ⟪v, fderiv ℝ (lseGrad P β) (r • v) v⟫ r := by
      have hin0 : HasDerivAt (fun s : ℝ ↦ ⟪v, lseGrad P β (s • v)⟫)
          ⟪v, fderiv ℝ (lseGrad P β) (r • v) v⟫ r :=
        (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt r hG
      exact hin0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
    rw [hin.deriv]
    have hpos : 0 < (β ^ 2)⁻¹ * ‖v‖ ^ 2 := by positivity
    exact lt_of_lt_of_le hpos (inner_fderiv_lseGrad_ge P hd hβ0 (r • v) v)
  have hg'_pos_at_root : ∀ {r : ℝ}, 0 < r → g r = 0 → 0 < ⟪lseGrad P β (r • v), v⟫ := by
    intro r hr hgr
    have hge := inner_lseGrad_self_ge_on_levelSet P hd hβ hgr
    rw [inner_smul_right] at hge
    have : 0 < (5 / 8 : ℝ) * boundaryInradius P := by linarith [boundaryInradius_pos P]
    nlinarith
  rcases lt_trichotomy r₁ r₀ with hlt | heq | hgt
  · have hpos₁ := hg'_pos_at_root hr₁_pos hr₁_eq
    have hmono_on : StrictMonoOn g (Set.Ici r₁) :=
      strictMonoOn_of_deriv_pos (convex_Ici r₁) hg_cont.continuousOn fun s hs ↦ by
        rw [interior_Ici] at hs
        rw [(hg_deriv s).deriv]
        exact hpos₁.trans (hg'_strict hs)
    exact absurd (hr₁_eq.trans hr₀_eq.symm) (hmono_on (le_rfl : r₁ ∈ Set.Ici r₁) hlt.le hlt).ne
  · exact heq
  · have hpos₀ := hg'_pos_at_root hr₀_pos hr₀_eq
    have hmono_on : StrictMonoOn g (Set.Ici r₀) :=
      strictMonoOn_of_deriv_pos (convex_Ici r₀) hg_cont.continuousOn fun s hs ↦ by
        rw [interior_Ici] at hs
        rw [(hg_deriv s).deriv]
        exact hpos₀.trans (hg'_strict hs)
    exact absurd (hr₀_eq.trans hr₁_eq.symm) (hmono_on (le_rfl : r₀ ∈ Set.Ici r₀) hgt.le hgt).ne

/-- Ambient smooth radial function $\tilde{\rho}_\beta : \mathbb{R}^d \to \mathbb{R}$ sending every
$v \neq 0$ to the unique positive root $r > 0$ of $\widetilde{\Phi}_\beta(r v) = 0$ (and $0 \mapsto
0$). -/
def smoothAmbientRadius (hd : 1 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β) (v : Euc d) : ℝ :=
  if hv : v = 0 then 0 else (existsUnique_smoothRadius P hd hβ hv).choose

theorem smoothAmbientRadius_pos (hd : 1 ≤ d) {β : ℝ} (hβ : smoothBetaThreshold P < β)
    {v : Euc d} (hv : v ≠ 0) :
    0 < smoothAmbientRadius P hd β hβ v := by
  rw [smoothAmbientRadius, dite_eq_right hv]
  exact (existsUnique_smoothRadius P hd hβ hv).choose_spec.1.1

theorem lseShiftedPotential_smoothAmbientRadius (hd : 1 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) {v : Euc d} (hv : v ≠ 0) :
    lseShiftedPotential P β (smoothAmbientRadius P hd β hβ v • v) = 0 := by
  rw [smoothAmbientRadius, dite_eq_right hv]
  exact (existsUnique_smoothRadius P hd hβ hv).choose_spec.1.2

theorem smoothAmbientRadius_eq_of_pos_eq_zero (hd : 1 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) {v : Euc d} (hv : v ≠ 0) {r : ℝ}
    (hr : 0 < r) (hzero : lseShiftedPotential P β (r • v) = 0) :
    r = smoothAmbientRadius P hd β hβ v := by
  rw [smoothAmbientRadius, dite_eq_right hv]
  exact (existsUnique_smoothRadius P hd hβ hv).choose_spec.2 r ⟨hr, hzero⟩

/-- $C^\infty$ regularity of `smoothAmbientRadius` away from $0$, proved via the $C^\infty$ Inverse
Function Theorem applied to $(v, r) \mapsto (v, \widetilde{\Phi}_\beta(r v))$. -/
theorem contDiffAt_smoothAmbientRadius (hd : 1 ≤ d) {β : ℝ} (hβ : smoothBetaThreshold P < β)
    {v₀ : Euc d} (hv₀ : v₀ ≠ 0) :
    ContDiffAt ℝ ∞ (smoothAmbientRadius P hd β hβ) v₀ := by
  have hβ0 : 0 < β := (smoothBetaThreshold_pos P).trans hβ
  let r₀ := smoothAmbientRadius P hd β hβ v₀
  have hr₀_pos : 0 < r₀ := smoothAmbientRadius_pos P hd hβ hv₀
  have hr₀_zero : lseShiftedPotential P β (r₀ • v₀) = 0 :=
    lseShiftedPotential_smoothAmbientRadius P hd hβ hv₀
  let F : Euc d × ℝ → Euc d × ℝ := fun p ↦ (p.1, lseShiftedPotential P β (p.2 • p.1))
  have hF_smooth : ContDiff ℝ ∞ F :=
    contDiff_fst.prodMk ((contDiff_lseShiftedPotential P hd hβ0).comp
      (contDiff_snd.smul contDiff_fst))
  let g₀ : Euc d := lseGrad P β (r₀ • v₀)
  let c : ℝ := ⟪g₀, v₀⟫
  have hc_pos : 0 < c := by
    have hge := inner_lseGrad_self_ge_on_levelSet P hd hβ hr₀_zero
    rw [inner_smul_right] at hge
    have : 0 < (5 / 8 : ℝ) * boundaryInradius P := by linarith [boundaryInradius_pos P]
    dsimp [c, g₀]
    nlinarith
  let L_v : Euc d →L[ℝ] ℝ := r₀ • innerSL ℝ g₀
  let e : (Euc d × ℝ) ≃L[ℝ] (Euc d × ℝ) :=
    { toLinearEquiv :=
        { toFun := fun q ↦ (q.1, L_v q.1 + c * q.2)
          invFun := fun q ↦ (q.1, c⁻¹ * (q.2 - L_v q.1))
          map_add' := fun p q ↦ Prod.ext rfl (by dsimp; rw [map_add]; ring)
          map_smul' := fun s q ↦ Prod.ext rfl (by dsimp; rw [map_smul, smul_eq_mul]; ring)
          left_inv := fun q ↦ Prod.ext rfl (by dsimp; field_simp [hc_pos.ne']; ring)
          right_inv := fun q ↦ Prod.ext rfl (by dsimp; field_simp [hc_pos.ne']; ring) }
      continuous_toFun := continuous_fst.prodMk
        ((L_v.continuous.comp continuous_fst).add (continuous_const.mul continuous_snd))
      continuous_invFun := continuous_fst.prodMk
        (continuous_const.mul (continuous_snd.sub (L_v.continuous.comp continuous_fst))) }
  have hF_deriv : HasFDerivAt F e.toContinuousLinearMap (v₀, r₀) := by
    have hsmul : HasFDerivAt (fun p : Euc d × ℝ ↦ p.2 • p.1)
        (r₀ • ContinuousLinearMap.fst ℝ (Euc d) ℝ +
          (ContinuousLinearMap.snd ℝ (Euc d) ℝ).smulRight v₀) (v₀, r₀) := by
      exact ((ContinuousLinearMap.snd ℝ (Euc d) ℝ).hasFDerivAt.smul
        (ContinuousLinearMap.fst ℝ (Euc d) ℝ).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨dv, dr⟩ ↦ by simp [add_comm])
    have hcomp := (hasFDerivAt_lseShiftedPotential P hd hβ0 (r₀ • v₀)).comp (v₀, r₀) hsmul
    refine ((ContinuousLinearMap.fst ℝ (Euc d) ℝ).hasFDerivAt.prodMk hcomp).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun ⟨dv, dr⟩ ↦
      Prod.ext rfl (by simp [e, L_v, c, g₀, innerSL_apply_apply, mul_comm])
  have hFp₀ : F (v₀, r₀) = (v₀, 0) := Prod.ext rfl hr₀_zero
  have hinv_smooth : ContDiffAt ℝ ∞
      (hF_smooth.contDiffAt.localInverse hF_deriv (by simp)) (v₀, 0) := by
    simpa [hFp₀] using hF_smooth.contDiffAt.to_localInverse hF_deriv (by simp)
  let ψ : Euc d → ℝ := fun v ↦
    (hF_smooth.contDiffAt.localInverse hF_deriv (by simp) (v, 0)).2
  have hψ_smooth : ContDiffAt ℝ ∞ ψ v₀ :=
    contDiff_snd.contDiffAt.comp v₀
      (hinv_smooth.comp v₀ (contDiff_id.prodMk contDiff_const).contDiffAt)
  have hψ_v₀ : ψ v₀ = r₀ := by
    have := hF_smooth.contDiffAt.localInverse_apply_image hF_deriv (by simp)
    rw [hFp₀] at this
    exact congrArg Prod.snd this
  -- On a neighborhood of `v₀`, `F (localInverse (v, 0)) = (v, 0)` and `ψ v > 0`, so `ψ v =
  -- smoothAmbientRadius v`.
  have hev_right : ∀ᶠ p : Euc d × ℝ in 𝓝 (v₀, 0),
      F (hF_smooth.contDiffAt.localInverse hF_deriv (by simp) p) = p := by
    rw [← hFp₀]
    exact (hF_smooth.contDiffAt.hasStrictFDerivAt hF_deriv (by simp)).eventually_right_inverse
  have hev_v : ∀ᶠ v : Euc d in 𝓝 v₀,
      F (hF_smooth.contDiffAt.localInverse hF_deriv (by simp) (v, 0)) = (v, 0) :=
    ((continuous_id.prodMk continuous_const).continuousAt.tendsto).eventually hev_right
  have hev_pos : ∀ᶠ v : Euc d in 𝓝 v₀, 0 < ψ v :=
    hψ_smooth.continuousAt.eventually (hψ_v₀.symm ▸ Ioi_mem_nhds hr₀_pos)
  have hev_ne : ∀ᶠ v : Euc d in 𝓝 v₀, v ≠ 0 :=
    eventually_ne_nhds hv₀
  refine hψ_smooth.congr_of_eventuallyEq ?_
  filter_upwards [hev_v, hev_pos, hev_ne] with v hvF hvpos hvne
  set q := hF_smooth.contDiffAt.localInverse hF_deriv (by simp) (v, 0)
  have hq1 : q.1 = v := congrArg Prod.fst hvF
  have hq2 : lseShiftedPotential P β (q.2 • q.1) = 0 := congrArg Prod.snd hvF
  rw [hq1] at hq2
  exact (smoothAmbientRadius_eq_of_pos_eq_zero P hd hβ hvne hvpos hq2).symm

/-- Smooth radial profile $\rho_\beta : \mathrm{SmoothSphere}\,d \to (0, \infty)$ on the unit
sphere. -/
def smoothRadius (hd : 1 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β) (u : SmoothSphere d) : ℝ :=
  smoothAmbientRadius P hd β hβ (eucSuccEquiv d hd u.1)

theorem smoothRadius_pos (hd : 1 ≤ d) {β : ℝ} (hβ : smoothBetaThreshold P < β)
    (u : SmoothSphere d) :
    0 < smoothRadius P hd β hβ u :=
  smoothAmbientRadius_pos P hd hβ (smoothSphere_eucSuccEquiv_ne_zero hd u)

theorem lseShiftedPotential_smoothRadius (hd : 1 ≤ d) {β : ℝ} (hβ : smoothBetaThreshold P < β)
    (u : SmoothSphere d) :
    lseShiftedPotential P β (smoothRadius P hd β hβ u • eucSuccEquiv d hd u.1) = 0 :=
  lseShiftedPotential_smoothAmbientRadius P hd hβ (smoothSphere_eucSuccEquiv_ne_zero hd u)

theorem contMDiff_smoothRadius (hd : 1 ≤ d) {β : ℝ} (hβ : smoothBetaThreshold P < β) :
    ContMDiff (𝓡 (d - 1)) 𝓘(ℝ) ∞ (smoothRadius P hd β hβ) := by
  intro u
  have hcoe : ContMDiff (𝓡 (d - 1)) 𝓘(ℝ, Euc d) ∞
      (fun w : SmoothSphere d ↦ eucSuccEquiv d hd w.1) :=
    (eucSuccEquiv d hd).toContinuousLinearEquiv.contDiff.contMDiff.comp
      (contMDiff_coe_sphere.of_le le_top)
  exact (contDiffAt_smoothAmbientRadius P hd hβ
    (smoothSphere_eucSuccEquiv_ne_zero hd u)).contMDiffAt.comp u (hcoe u)

/-- **Two-Sided Radial Sandwich**:
$(1 - \varepsilon_\beta)\,\rho_P(u) \le \rho_\beta(u) \le \rho_P(u)$ for every $u \in S^{d-1}$. -/
theorem smoothRadius_mem_Icc_polytopeRadius (hd : 2 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) (u : SmoothSphere d) :
    (1 - smoothEps P β) * polytopeRadius P (Nat.one_le_of_lt hd) u ≤
        smoothRadius P (Nat.one_le_of_lt hd) β hβ u ∧
      smoothRadius P (Nat.one_le_of_lt hd) β hβ u ≤ polytopeRadius P (Nat.one_le_of_lt hd) u := by
  have hd1 : 1 ≤ d := Nat.one_le_of_lt hd
  have hβ0 : 0 < β := (smoothBetaThreshold_pos P).trans hβ
  have heps_le : smoothEps P β ≤ 3 / 8 := smoothEps_le_three_eighths P hd1 hβ
  have h1meps_pos : 0 < 1 - smoothEps P β := by linarith
  set rP := polytopeRadius P hd1 u
  set rB := smoothRadius P hd1 β hβ u
  set w := eucSuccEquiv d hd1 u.1
  constructor
  · let z : Euc d := (polytopeRadialHomeomorph P hd u).val
    have hzP : z ∈ P.carrier := P.isClosed.frontier_subset (polytopeRadialHomeomorph P hd u).2
    have hscaled := scaled_carrier_subset_smoothBody P hd1 hβ hzP
    dsimp only [z] at hscaled
    rw [val_polytopeRadialHomeomorph_apply, add_sub_cancel_left, smul_smul,
      mem_smoothBody_iff, add_sub_cancel_left] at hscaled
    by_contra hlt
    push Not at hlt
    set t₁ := (1 - smoothEps P β) * rP
    let g : ℝ → ℝ := fun r ↦ lseShiftedPotential P β (r • w)
    have hg_deriv : ∀ r : ℝ, HasDerivAt g ⟪lseGrad P β (r • w), w⟫ r := fun r ↦ by
      have hray : HasDerivAt (fun s : ℝ ↦ s • w) w r :=
        ((hasDerivAt_id' r).smul_const w).congr_deriv (one_smul ℝ w)
      exact (hasFDerivAt_lseShiftedPotential P hd1 hβ0 (r • w)).comp_hasDerivAt r hray
    have hg'_pos : ∀ r ≥ rB, 0 < ⟪lseGrad P β (r • w), w⟫ := by
      intro r hr_ge
      have hge0 := inner_lseGrad_self_ge_on_levelSet P hd1 hβ
        (lseShiftedPotential_smoothRadius P hd1 hβ u)
      rw [inner_smul_right] at hge0
      have hr_in := boundaryInradius_pos P
      have hrB_pos : 0 < rB := smoothRadius_pos P hd1 hβ u
      have hpos_rB : 0 < ⟪lseGrad P β (rB • w), w⟫ := by nlinarith
      rcases eq_or_lt_of_le hr_ge with rfl | hr_gt
      · exact hpos_rB
      · have hg'_deriv : ∀ s : ℝ, HasDerivAt (fun τ ↦ ⟪lseGrad P β (τ • w), w⟫)
            ⟪w, fderiv ℝ (lseGrad P β) (s • w) w⟫ s := fun s ↦ by
          have hray : HasDerivAt (fun τ : ℝ ↦ τ • w) w s :=
            ((hasDerivAt_id' s).smul_const w).congr_deriv (one_smul ℝ w)
          have hG := (((contDiff_lseGrad P hd1 β).differentiable (by simp)).differentiableAt
            ).hasFDerivAt.comp_hasDerivAt s hray
          have hin0 : HasDerivAt (fun τ : ℝ ↦ ⟪w, lseGrad P β (τ • w)⟫)
              ⟪w, fderiv ℝ (lseGrad P β) (s • w) w⟫ s :=
            (innerSL ℝ w).hasFDerivAt.comp_hasDerivAt s hG
          exact hin0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
        have hmono : Monotone fun s : ℝ ↦ ⟪lseGrad P β (s • w), w⟫ := by
          refine monotone_of_deriv_nonneg (fun s ↦ (hg'_deriv s).differentiableAt) fun s ↦ ?_
          rw [(hg'_deriv s).deriv]
          exact (by positivity : (0 : ℝ) ≤ (β ^ 2)⁻¹ * ‖w‖ ^ 2).trans
            (inner_fderiv_lseGrad_ge P hd1 hβ0 (s • w) w)
        exact lt_of_lt_of_le hpos_rB (hmono hr_gt.le)
    have hstrict : StrictMonoOn g (Set.Ici rB) :=
      strictMonoOn_of_deriv_pos (convex_Ici rB)
        ((contDiff_lseShiftedPotential P hd1 hβ0).continuous.comp
          (continuous_id.smul continuous_const)).continuousOn
        fun s hs ↦ by
          rw [interior_Ici] at hs
          rw [(hg_deriv s).deriv]
          exact hg'_pos s hs.le
    have hgt : g rB < g t₁ := hstrict (le_rfl : rB ∈ Set.Ici rB) hlt.le hlt
    have hg_rB : g rB = 0 := lseShiftedPotential_smoothRadius P hd1 hβ u
    linarith [hscaled]
  · have hmem : boundaryCenter P + rB • w ∈ smoothBody P β := by
      rw [mem_smoothBody_iff, add_sub_cancel_left]
      exact (lseShiftedPotential_smoothRadius P hd1 hβ u).le
    have hP : boundaryCenter P + rB • w ∈ P.carrier :=
      smoothBody_subset_carrier P hd1 hβ0 hmem
    have hg_le : gauge (polytopeGaugeSet P (boundaryCenter P)) (rB • w) ≤ 1 :=
      gauge_le_one_of_mem hP
    have hrB_pos := smoothRadius_pos P hd1 hβ u
    rw [gauge_smul_of_nonneg hrB_pos.le, smul_eq_mul] at hg_le
    have hg_pos := gauge_polytopeGaugeSet_pos P (boundaryCenter_mem_interior P)
      (smoothSphere_eucSuccEquiv_ne_zero hd1 u)
    dsimp only [rP, rB, w, polytopeRadius] at hg_le ⊢
    rw [inv_eq_one_div, le_div_iff₀ hg_pos]
    exact hg_le

theorem abs_smoothRadius_sub_polytopeRadius_le (hd : 2 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) (u : SmoothSphere d) :
    |smoothRadius P (Nat.one_le_of_lt hd) β hβ u -
        polytopeRadius P (Nat.one_le_of_lt hd) u| ≤
      smoothEps P β * boundaryCircumradius P := by
  obtain ⟨hlo, hhi⟩ := smoothRadius_mem_Icc_polytopeRadius P hd hβ u
  have heps_pos := smoothEps_pos P (Nat.one_le_of_lt hd) ((smoothBetaThreshold_pos P).trans hβ)
  have hrP_le := polytopeRadius_le_boundaryCircumradius P (Nat.one_le_of_lt hd) u
  have hnn : 0 ≤ smoothEps P β * boundaryCircumradius P :=
    mul_nonneg heps_pos.le (boundaryCircumradius_pos P).le
  rw [abs_sub_le_iff]
  constructor
  · linarith
  · have : smoothEps P β * polytopeRadius P (Nat.one_le_of_lt hd) u ≤
        smoothEps P β * boundaryCircumradius P :=
      mul_le_mul_of_nonneg_left hrP_le heps_pos.le
    linarith

theorem boundaryInradius_div_two_le_smoothRadius (hd : 2 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) (u : SmoothSphere d) :
    boundaryInradius P / 2 ≤ smoothRadius P (Nat.one_le_of_lt hd) β hβ u := by
  obtain ⟨hlo, -⟩ := smoothRadius_mem_Icc_polytopeRadius P hd hβ u
  have heps := smoothEps_le_three_eighths P (Nat.one_le_of_lt hd) hβ
  have hrP := boundaryInradius_le_polytopeRadius P (Nat.one_le_of_lt hd) u
  have hr_pos := boundaryInradius_pos P
  nlinarith

/-- Global smooth radial embedding $\Psi_\beta : \mathrm{SmoothSphere}\,d \to \mathbb{R}^d$ onto
$M_\beta = \partial K_\beta$. -/
def smoothRadialMap (hd : 1 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β) (u : SmoothSphere d) :
    Euc d :=
  boundaryCenter P + smoothRadius P hd β hβ u • eucSuccEquiv d hd u.1

theorem contMDiff_smoothRadialMap (hd : 1 ≤ d) {β : ℝ} (hβ : smoothBetaThreshold P < β) :
    ContMDiff (𝓡 (d - 1)) 𝓘(ℝ, Euc d) ∞ (smoothRadialMap P hd β hβ) := by
  unfold smoothRadialMap
  have hcoe : ContMDiff (𝓡 (d - 1)) 𝓘(ℝ, Euc d) ∞
      (fun w : SmoothSphere d ↦ eucSuccEquiv d hd w.1) :=
    (eucSuccEquiv d hd).toContinuousLinearEquiv.contDiff.contMDiff.comp
      (contMDiff_coe_sphere.of_le le_top)
  exact contMDiff_const.add ((contMDiff_smoothRadius P hd hβ).smul hcoe)

theorem mvfderiv_smoothRadialMap_apply (hd : 1 ≤ d) {β : ℝ} (hβ : smoothBetaThreshold P < β)
    (u : SmoothSphere d) (v : TangentSpace (𝓡 (d - 1)) u) :
    mvfderiv (𝓡 (d - 1)) (smoothRadialMap P hd β hβ) u v =
      (mvfderiv (𝓡 (d - 1)) (smoothRadius P hd β hβ) u v) • eucSuccEquiv d hd u.1 +
        smoothRadius P hd β hβ u •
          eucSuccEquiv d hd (mvfderiv (𝓡 (d - 1)) ((↑) : SmoothSphere d → Euc ((d - 1) + 1)) u v)
      := by
  let w_fun : SmoothSphere d → Euc d := fun q ↦ eucSuccEquiv d hd q.1
  have hw_mdiff : MDifferentiableAt (𝓡 (d - 1)) 𝓘(ℝ, Euc d) w_fun u :=
    ((eucSuccEquiv d hd).toContinuousLinearEquiv.contDiff.contMDiff.comp
      (contMDiff_coe_sphere (m := ∞)) u).mdifferentiableAt (by simp)
  have hρ_mdiff : MDifferentiableAt (𝓡 (d - 1)) 𝓘(ℝ) (smoothRadius P hd β hβ) u :=
    (contMDiff_smoothRadius P hd hβ u).mdifferentiableAt (by simp)
  have hw_deriv : mvfderiv (𝓡 (d - 1)) w_fun u v =
      eucSuccEquiv d hd (mvfderiv (𝓡 (d - 1)) ((↑) : SmoothSphere d → Euc ((d - 1) + 1)) u v) := by
    have hL : HasFDerivAt (eucSuccEquiv d hd)
        (eucSuccEquiv d hd).toContinuousLinearEquiv.toContinuousLinearMap u.1 :=
      (eucSuccEquiv d hd).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    exact TauCeti.mvfderiv_comp_apply_of_differentiableAt hL.differentiableAt
      ((contMDiff_coe_sphere (m := 1) u).mdifferentiableAt one_ne_zero) v |>.trans
        (by rw [hL.fderiv]; rfl)
  have hfn : smoothRadialMap P hd β hβ =
      fun q ↦ boundaryCenter P + smoothRadius P hd β hβ q • w_fun q := rfl
  have hsmul_mdiff : MDifferentiableAt (𝓡 (d - 1)) 𝓘(ℝ, Euc d)
      (fun q ↦ smoothRadius P hd β hβ q • w_fun q) u := hρ_mdiff.smul hw_mdiff
  rw [hfn, mvfderiv_fun_add mdifferentiableAt_const hsmul_mdiff,
    mvfderiv_const, zero_add, mvfderiv_fun_smul hρ_mdiff hw_mdiff,
    add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, hw_deriv, add_comm]

/-- Orthogonal Pythagoras identity for `mvfderiv (smoothRadialMap)`:
$\|d\Psi_\beta(v)\|^2 = (d\rho_\beta(v))^2 + \rho_\beta(u)^2 \|v\|_{S^{d-1}}^2$. -/
theorem norm_sq_mvfderiv_smoothRadialMap (hd : 1 ≤ d) {β : ℝ} (hβ : smoothBetaThreshold P < β)
    (u : SmoothSphere d) (v : TangentSpace (𝓡 (d - 1)) u) :
    ‖mvfderiv (𝓡 (d - 1)) (smoothRadialMap P hd β hβ) u v‖ ^ 2 =
      (mvfderiv (𝓡 (d - 1)) (smoothRadius P hd β hβ) u v) ^ 2 +
        (smoothRadius P hd β hβ u) ^ 2 * ‖v‖ ^ 2 := by
  rw [mvfderiv_smoothRadialMap_apply]
  set a := mvfderiv (𝓡 (d - 1)) (smoothRadius P hd β hβ) u v
  set r := smoothRadius P hd β hβ u
  set w := mvfderiv (𝓡 (d - 1)) ((↑) : SmoothSphere d → Euc ((d - 1) + 1)) u v
  have horth : ⟪eucSuccEquiv d hd u.1, eucSuccEquiv d hd w⟫ = 0 := by
    rw [LinearIsometryEquiv.inner_map_map]
    exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere u v
  rw [norm_add_sq_real, inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero, mul_zero,
    add_zero, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    smoothSphere_norm_eucSuccEquiv, mul_one, norm_eucSuccEquiv, sq_abs, mul_pow, sq_abs,
    TauCeti.norm_tangentSpace_sphere]

theorem injective_mvfderiv_smoothRadialMap (hd : 1 ≤ d) {β : ℝ} (hβ : smoothBetaThreshold P < β)
    (u : SmoothSphere d) :
    Function.Injective (mvfderiv (𝓡 (d - 1)) (smoothRadialMap P hd β hβ) u) := by
  refine LinearMap.ker_eq_bot.mp (Submodule.eq_bot_iff _ |>.mpr fun v hv ↦ ?_)
  have hv0 : mvfderiv (𝓡 (d - 1)) (smoothRadialMap P hd β hβ) u v = 0 := hv
  have hsq := norm_sq_mvfderiv_smoothRadialMap P hd hβ u v
  rw [hv0, norm_zero, zero_pow two_ne_zero] at hsq
  have hr_pos : 0 < (smoothRadius P hd β hβ u) ^ 2 :=
    sq_pos_of_pos (smoothRadius_pos P hd hβ u)
  have hnorm_zero : ‖v‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg (mvfderiv (𝓡 (d - 1)) (smoothRadius P hd β hβ) u v), sq_nonneg ‖v‖]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_zero)

/-- Pullback smooth Riemannian metric $g_\beta := \Psi_\beta^* g_{\mathbb{R}^d}$ on `SmoothSphere
d`. -/
def smoothMetric (hd : 1 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β) :
    ContMDiffRiemannianMetric (𝓡 (d - 1)) ∞ (Euc (d - 1))
      (fun u : SmoothSphere d ↦ TangentSpace (𝓡 (d - 1)) u) :=
  TauCeti.inducedRiemannianMetric (n := ∞) (smoothRadialMap P hd β hβ)
    (contMDiff_smoothRadialMap P hd hβ) (injective_mvfderiv_smoothRadialMap P hd hβ)

@[simp]
theorem smoothMetric_inner (hd : 1 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β)
    (u : SmoothSphere d) (v w : TangentSpace (𝓡 (d - 1)) u) :
    (smoothMetric P hd β hβ).inner u v w =
      inner ℝ (mvfderiv (𝓡 (d - 1)) (smoothRadialMap P hd β hβ) u v)
        (mvfderiv (𝓡 (d - 1)) (smoothRadialMap P hd β hβ) u w) :=
  TauCeti.inducedRiemannianMetric_inner (n := ∞) _ _ _ u v w

/-- Smooth closed Riemannian hypersurface $(M_\beta, g_\beta)$ represented on the metric-indexed
copy `WithMetric (smoothMetric P hd β hβ)`. -/
abbrev SmoothBoundary (hd : 3 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β) : Type :=
  TauCeti.WithMetric (smoothMetric P (by omega) β hβ)

instance instConnectedSpaceSmoothBoundary (hd : 3 ≤ d) (β : ℝ)
    (hβ : smoothBetaThreshold P < β) :
    ConnectedSpace (SmoothBoundary P hd β hβ) :=
  let _ : ConnectedSpace (SmoothSphere d) := connectedSpace_smoothSphere (by omega)
  inferInstance

instance instMetricSpaceSmoothBoundary (hd : 3 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β) :
    MetricSpace (SmoothBoundary P hd β hβ) :=
  TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (d - 1)) (SmoothBoundary P hd β hβ)

instance instIsRiemannianManifoldSmoothBoundary (hd : 3 ≤ d) (β : ℝ)
    (hβ : smoothBetaThreshold P < β) :
    IsRiemannianManifold (𝓡 (d - 1)) (SmoothBoundary P hd β hβ) :=
  ⟨fun _ _ ↦ rfl⟩

instance instProperSpaceSmoothBoundary (hd : 3 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β) :
    ProperSpace (SmoothBoundary P hd β hβ) :=
  ⟨fun _ _ ↦ IsCompact.of_isClosed_subset isCompact_univ isClosed_closedBall (subset_univ _)⟩

/-- Total Riemannian $(d - 1)$-area $\operatorname{Area}(M_\beta) > 0$. -/
def smoothArea (hd : 3 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β) : ℝ :=
  TauCeti.riemannianTotalVolume (𝓡 (d - 1)) (SmoothBoundary P hd β hβ)

theorem smoothArea_pos (hd : 3 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β) :
    0 < smoothArea P hd β hβ :=
  TauCeti.riemannianTotalVolume_pos

/-- Normalized probability measure
$\mu_\beta := \operatorname{Area}(M_\beta)^{-1}\,\mathrm{vol}_{g_\beta}$ on
`SmoothBoundary P hd β hβ`. -/
def smoothBoundaryMeasure (hd : 3 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β) :
    Measure (SmoothBoundary P hd β hβ) :=
  (ENNReal.ofReal (smoothArea P hd β hβ))⁻¹ •
    TauCeti.riemannianVolume (𝓡 (d - 1)) (SmoothBoundary P hd β hβ)

instance instIsProbabilityMeasureSmoothBoundaryMeasure (hd : 3 ≤ d) (β : ℝ)
    (hβ : smoothBetaThreshold P < β) :
    IsProbabilityMeasure (smoothBoundaryMeasure P hd β hβ) := by
  refine ⟨?_⟩
  rw [smoothBoundaryMeasure, smul_apply, smul_eq_mul,
    ← TauCeti.ofReal_riemannianTotalVolume, ← smoothArea]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr (smoothArea_pos P hd β hβ)).ne' ENNReal.ofReal_ne_top

theorem isOpenPosMeasure_riemannianVolume_smoothBoundary (hd : 3 ≤ d) (β : ℝ)
    (hβ : smoothBetaThreshold P < β) :
    (TauCeti.riemannianVolume (𝓡 (d - 1)) (SmoothBoundary P hd β hβ)).IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨α, hα⟩ ↦ ?_⟩
  let S := U ∩ (chartAt (EuclideanSpace ℝ (Fin (d - 1))) α).source
  have hS_open : IsOpen S := hU.inter (chartAt _ α).open_source
  have hS_pos : 0 < TauCeti.riemannianVolume (𝓡 (d - 1)) (SmoothBoundary P hd β hβ) S := by
    rw [TauCeti.riemannianVolume_apply_of_subset inter_subset_right]
    exact TauCeti.chartRiemannianVolume_pos_of_isOpen_subset_source α hS_open
      inter_subset_right ⟨α, hα, mem_chart_source _ α⟩
  exact (lt_of_lt_of_le hS_pos (measure_mono inter_subset_left)).ne'

theorem isOpenPosMeasure_smoothBoundaryMeasure (hd : 3 ≤ d) (β : ℝ)
    (hβ : smoothBetaThreshold P < β) :
    (smoothBoundaryMeasure P hd β hβ).IsOpenPosMeasure := by
  have := isOpenPosMeasure_riemannianVolume_smoothBoundary P hd β hβ
  refine ⟨fun U hU hne ↦ ?_⟩
  rw [smoothBoundaryMeasure, smul_apply, smul_eq_mul]
  refine mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) ?_
  exact (hU.measure_pos (TauCeti.riemannianVolume (𝓡 (d - 1)) (SmoothBoundary P hd β hβ)) hne).ne'

/-- Bundled smooth strictly convex hypersurface `TauCeti.MetricMeasureSpace`
$(M_\beta, d_{M_\beta}, \mu_\beta)$. -/
def SmoothBoundaryMMS (hd : 3 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β) :
    TauCeti.MetricMeasureSpace (SmoothBoundary P hd β hβ) :=
  TauCeti.MetricMeasureSpace.ofFinite (smoothBoundaryMeasure P hd β hβ)

@[simp]
theorem reference_smoothBoundaryMMS (hd : 3 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β) :
    (SmoothBoundaryMMS P hd β hβ).reference = smoothBoundaryMeasure P hd β hβ :=
  TauCeti.MetricMeasureSpace.reference_ofFinite _

theorem support_smoothBoundaryMMS_eq_univ (hd : 3 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β) :
    (SmoothBoundaryMMS P hd β hβ).support = Set.univ := by
  have := isOpenPosMeasure_smoothBoundaryMeasure P hd β hβ
  rw [TauCeti.MetricMeasureSpace.support_def, reference_smoothBoundaryMMS]
  exact Measure.support_eq_univ

end SmoothHypersurfaceManifold

/-! ### 4. Strictly Positive Shape Operator, Gauss Equation, and $\operatorname{Sec}_{M_\beta} > 0$,
$\operatorname{Ric}_{M_\beta} > 0$ -/

section SmoothCurvaturePositivity

variable {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β)

/-- Smooth isometric embedding $f_\beta : M_\beta \to \mathbb{R}^d$ of `SmoothBoundary`. -/
def smoothBoundaryImmersion (x : SmoothBoundary P hd β hβ) : Euc d :=
  smoothRadialMap P (by omega) β hβ x.ofWithMetric

theorem contMDiff_smoothBoundaryImmersion :
    ContMDiff (𝓡 (d - 1)) 𝓘(ℝ, Euc d) ∞ (smoothBoundaryImmersion P hd β hβ) :=
  (contMDiff_smoothRadialMap P (by omega) hβ).comp TauCeti.WithMetric.contMDiff_ofWithMetric

theorem inner_mvfderiv_smoothBoundaryImmersion (x : SmoothBoundary P hd β hβ)
    (v w : TangentSpace (𝓡 (d - 1)) x) :
    inner ℝ v w =
      inner ℝ (mvfderiv (𝓡 (d - 1)) (smoothBoundaryImmersion P hd β hβ) x v)
        (mvfderiv (𝓡 (d - 1)) (smoothBoundaryImmersion P hd β hβ) x w) := by
  rw [TauCeti.WithMetric.inner_def, smoothMetric_inner]
  have hfn : smoothBoundaryImmersion P hd β hβ =
      smoothRadialMap P (by omega) β hβ ∘ TauCeti.WithMetric.ofWithMetric := rfl
  rw [hfn, TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply,
    TauCeti.WithMetric.mvfderiv_comp_ofWithMetric_apply]

theorem norm_mvfderiv_smoothBoundaryImmersion (x : SmoothBoundary P hd β hβ)
    (v : TangentSpace (𝓡 (d - 1)) x) :
    ‖mvfderiv (𝓡 (d - 1)) (smoothBoundaryImmersion P hd β hβ) x v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
    ← inner_mvfderiv_smoothBoundaryImmersion P hd β hβ x v v]

theorem injective_mvfderiv_smoothBoundaryImmersion (x : SmoothBoundary P hd β hβ) :
    Function.Injective (mvfderiv (𝓡 (d - 1)) (smoothBoundaryImmersion P hd β hβ) x) := by
  intro v w hvw
  have hsub : mvfderiv (𝓡 (d - 1)) (smoothBoundaryImmersion P hd β hβ) x (v - w) = 0 := by
    rw [map_sub, hvw, sub_self]
  have hn := norm_mvfderiv_smoothBoundaryImmersion P hd β hβ x (v - w)
  rw [hsub, norm_zero] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp hn.symm)

theorem lseShiftedPotential_smoothBoundaryImmersion (x : SmoothBoundary P hd β hβ) :
    lseShiftedPotential P β (smoothBoundaryImmersion P hd β hβ x - boundaryCenter P) = 0 := by
  unfold smoothBoundaryImmersion smoothRadialMap
  rw [add_sub_cancel_left]
  exact lseShiftedPotential_smoothRadius P (by omega) hβ x.ofWithMetric

theorem norm_sub_center_smoothBoundaryImmersion_le (x : SmoothBoundary P hd β hβ) :
    ‖smoothBoundaryImmersion P hd β hβ x - boundaryCenter P‖ ≤ boundaryCircumradius P := by
  unfold smoothBoundaryImmersion smoothRadialMap
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (smoothRadius_pos P (by omega) hβ x.ofWithMetric),
    smoothSphere_norm_eucSuccEquiv, mul_one]
  exact (smoothRadius_mem_Icc_polytopeRadius P (by omega) hβ x.ofWithMetric).2.trans
    (polytopeRadius_le_boundaryCircumradius P (by omega) x.ofWithMetric)

theorem lseGrad_smoothBoundaryImmersion_norm_pos (x : SmoothBoundary P hd β hβ) :
    0 < ‖lseGrad P β (smoothBoundaryImmersion P hd β hβ x - boundaryCenter P)‖ := by
  have hge := inner_lseGrad_self_ge_on_levelSet P (by omega) hβ
    (lseShiftedPotential_smoothBoundaryImmersion P hd β hβ x)
  have hcs := real_inner_le_norm (lseGrad P β (smoothBoundaryImmersion P hd β hβ x -
    boundaryCenter P)) (smoothBoundaryImmersion P hd β hβ x - boundaryCenter P)
  have hr := boundaryInradius_pos P
  by_contra hle
  push Not at hle
  have h0 : ‖lseGrad P β (smoothBoundaryImmersion P hd β hβ x - boundaryCenter P)‖ = 0 :=
    le_antisymm hle (norm_nonneg _)
  rw [h0, zero_mul] at hcs
  linarith

theorem lseGrad_smoothBoundaryImmersion_norm_le (x : SmoothBoundary P hd β hβ) :
    ‖lseGrad P β (smoothBoundaryImmersion P hd β hβ x - boundaryCenter P)‖ ≤
      1 + 2 * boundaryCircumradius P := by
  have hβ1 : 1 ≤ β := (one_le_smoothBetaThreshold P).trans hβ.le
  refine norm_lseGrad_le P (by omega) hβ1 ?_
  have h1 := norm_sub_center_smoothBoundaryImmersion_le P hd β hβ x
  linarith [boundaryCircumradius_pos P]

theorem inner_lseGrad_mvfderiv_smoothBoundaryImmersion (x : SmoothBoundary P hd β hβ)
    (v : TangentSpace (𝓡 (d - 1)) x) :
    ⟪lseGrad P β (smoothBoundaryImmersion P hd β hβ x - boundaryCenter P),
      mvfderiv (𝓡 (d - 1)) (smoothBoundaryImmersion P hd β hβ) x v⟫ = 0 := by
  have hβ0 : 0 < β := (smoothBetaThreshold_pos P).trans hβ
  let hfun : SmoothBoundary P hd β hβ → ℝ :=
    fun y ↦ lseShiftedPotential P β (smoothBoundaryImmersion P hd β hβ y - boundaryCenter P)
  have hconst : hfun = fun _ ↦ 0 := funext (lseShiftedPotential_smoothBoundaryImmersion P hd β hβ)
  have hd_zero : mvfderiv (𝓡 (d - 1)) hfun x v = 0 := by
    rw [hconst, mvfderiv_const, zero_apply]
  have hsub_mdiff : MDifferentiableAt (𝓡 (d - 1)) 𝓘(ℝ, Euc d)
      (fun y ↦ smoothBoundaryImmersion P hd β hβ y - boundaryCenter P) x :=
    ((contMDiff_smoothBoundaryImmersion P hd β hβ x).mdifferentiableAt (by simp)).sub
      mdifferentiableAt_const
  have hpot_diff := hasFDerivAt_lseShiftedPotential P (by omega) hβ0
    (smoothBoundaryImmersion P hd β hβ x - boundaryCenter P)
  have hchain := TauCeti.mvfderiv_comp_apply_of_differentiableAt
    (g := fun y ↦ smoothBoundaryImmersion P hd β hβ y - boundaryCenter P)
    (φ := lseShiftedPotential P β) hpot_diff.differentiableAt hsub_mdiff v
  rw [hpot_diff.fderiv, mvfderiv_fun_sub
      ((contMDiff_smoothBoundaryImmersion P hd β hβ x).mdifferentiableAt (by simp))
      mdifferentiableAt_const,
    mvfderiv_const, sub_zero, innerSL_apply_apply] at hchain
  exact hchain.symm.trans hd_zero

/-- Smooth outward unit normal field $\nu_\beta(x) := \|\nabla \Phi_\beta\|^{-1}\nabla \Phi_\beta$
along `SmoothBoundary P hd β hβ`. -/
def smoothUnitNormal (x : SmoothBoundary P hd β hβ) : Euc d :=
  let g := lseGrad P β (smoothBoundaryImmersion P hd β hβ x - boundaryCenter P)
  ‖g‖⁻¹ • g

theorem contMDiff_smoothUnitNormal :
    ContMDiff (𝓡 (d - 1)) 𝓘(ℝ, Euc d) ∞ (smoothUnitNormal P hd β hβ) := by
  let g : SmoothBoundary P hd β hβ → Euc d :=
    fun x ↦ lseGrad P β (smoothBoundaryImmersion P hd β hβ x - boundaryCenter P)
  have hg : ContMDiff (𝓡 (d - 1)) 𝓘(ℝ, Euc d) ∞ g :=
    (contDiff_lseGrad P (by omega) β).contMDiff.comp
      ((contMDiff_smoothBoundaryImmersion P hd β hβ).sub contMDiff_const)
  have hnsq : ContMDiff (𝓡 (d - 1)) 𝓘(ℝ) ∞ (fun x ↦ ‖g x‖ ^ 2) :=
    (contDiff_norm_sq ℝ).contMDiff.comp hg
  have hnorm : ContMDiff (𝓡 (d - 1)) 𝓘(ℝ) ∞ (fun x ↦ ‖g x‖) := fun x ↦ by
    have hpos : 0 < ‖g x‖ ^ 2 :=
      sq_pos_of_pos (lseGrad_smoothBoundaryImmersion_norm_pos P hd β hβ x)
    exact ((Real.contDiffAt_sqrt hpos.ne').contMDiffAt.comp x (hnsq x)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (Real.sqrt_sq (norm_nonneg (g y))).symm)
  have hinv : ContMDiff (𝓡 (d - 1)) 𝓘(ℝ) ∞ (fun x ↦ ‖g x‖⁻¹) := fun x ↦
    (contDiffAt_inv ℝ (lseGrad_smoothBoundaryImmersion_norm_pos P hd β hβ x).ne').contMDiffAt.comp
      x (hnorm x)
  exact hinv.smul hg

theorem norm_smoothUnitNormal (x : SmoothBoundary P hd β hβ) :
    ‖smoothUnitNormal P hd β hβ x‖ = 1 := by
  unfold smoothUnitNormal
  set g := lseGrad P β (smoothBoundaryImmersion P hd β hβ x - boundaryCenter P)
  have hpos := lseGrad_smoothBoundaryImmersion_norm_pos P hd β hβ x
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hpos.ne']

theorem inner_smoothUnitNormal_mvfderiv (x : SmoothBoundary P hd β hβ)
    (v : TangentSpace (𝓡 (d - 1)) x) :
    ⟪smoothUnitNormal P hd β hβ x,
      mvfderiv (𝓡 (d - 1)) (smoothBoundaryImmersion P hd β hβ) x v⟫ = 0 := by
  unfold smoothUnitNormal
  rw [real_inner_smul_left, inner_lseGrad_mvfderiv_smoothBoundaryImmersion, mul_zero]

/-- Any ambient vector orthogonal to $df_x(T_x M_\beta)$ is a scalar multiple of
`smoothUnitNormal`. -/
theorem eq_inner_smul_smoothUnitNormal_of_forall_inner_mvfderiv_eq_zero
    (x : SmoothBoundary P hd β hβ) {z : Euc d}
    (hz : ∀ w : TangentSpace (𝓡 (d - 1)) x,
      ⟪z, mvfderiv (𝓡 (d - 1)) (smoothBoundaryImmersion P hd β hβ) x w⟫ = 0) :
    z = ⟪smoothUnitNormal P hd β hβ x, z⟫ • smoothUnitNormal P hd β hβ x := by
  set L : TangentSpace (𝓡 (d - 1)) x →ₗ[ℝ] Euc d :=
    (mvfderiv (𝓡 (d - 1)) (smoothBoundaryImmersion P hd β hβ) x).toLinearMap
  set R : Submodule ℝ (Euc d) := LinearMap.range L
  set ν : Euc d := smoothUnitNormal P hd β hβ x
  have hν_norm : ‖ν‖ = 1 := norm_smoothUnitNormal P hd β hβ x
  have hν_ne : ν ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hν_norm
    exact zero_ne_one hν_norm
  have hR_dim : Module.finrank ℝ R = d - 1 := by
    rw [LinearMap.finrank_range_of_inj (injective_mvfderiv_smoothBoundaryImmersion P hd β hβ x)]
    exact finrank_euclideanSpace_fin
  have horth_dim : Module.finrank ℝ Rᗮ = 1 := by
    have hsum := R.finrank_add_finrank_orthogonal
    rw [hR_dim, finrank_euclideanSpace_fin] at hsum
    omega
  have hν_mem : ν ∈ Rᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨w, rfl⟩
    rw [real_inner_comm]
    exact inner_smoothUnitNormal_mvfderiv P hd β hβ x w
  have hspan_eq : (ℝ ∙ ν) = Rᗮ :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hν_mem))
      ((finrank_span_singleton hν_ne).trans horth_dim.symm)
  have hz_mem : z ∈ Rᗮ := by
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨w, rfl⟩
    rw [real_inner_comm]
    exact hz w
  rw [← hspan_eq, Submodule.mem_span_singleton] at hz_mem
  obtain ⟨a, rfl⟩ := hz_mem
  rw [inner_smul_right, real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one]

/-- Scalar second fundamental form
$h_x(u, v) := \|\nabla\Phi_\beta(f(x) - c)\|^{-1}\langle D(\nabla\Phi_\beta)(df_x u), df_x v\rangle$
on `SmoothBoundary P hd β hβ`. -/
def smoothSecondForm (x : SmoothBoundary P hd β hβ) (u v : TangentSpace (𝓡 (d - 1)) x) : ℝ :=
  let y := smoothBoundaryImmersion P hd β hβ x - boundaryCenter P
  let df := mvfderiv (𝓡 (d - 1)) (smoothBoundaryImmersion P hd β hβ) x
  ‖lseGrad P β y‖⁻¹ * ⟪fderiv ℝ (lseGrad P β) y (df u), df v⟫

/-- Explicit uniform principal-curvature lower bound
$c_\beta(P) := (\beta^2 (1 + 2 R_{\max}))^{-1} > 0$. -/
def smoothPrincipalCurvatureLowerBound : ℝ :=
  (β ^ 2 * (1 + 2 * boundaryCircumradius P))⁻¹

theorem smoothPrincipalCurvatureLowerBound_pos (hβ : smoothBetaThreshold P < β) :
    0 < smoothPrincipalCurvatureLowerBound P β := by
  unfold smoothPrincipalCurvatureLowerBound
  have hβ0 : 0 < β := (smoothBetaThreshold_pos P).trans hβ
  have hR : 0 < boundaryCircumradius P := boundaryCircumradius_pos P
  positivity

theorem smoothSecondForm_symm (x : SmoothBoundary P hd β hβ)
    (u v : TangentSpace (𝓡 (d - 1)) x) :
    smoothSecondForm P hd β hβ x u v = smoothSecondForm P hd β hβ x v u := by
  have hβ0 : 0 < β := (smoothBetaThreshold_pos P).trans hβ
  set y := smoothBoundaryImmersion P hd β hβ x - boundaryCenter P
  set df := mvfderiv (𝓡 (d - 1)) (smoothBoundaryImmersion P hd β hβ) x
  have hf_eq : fderiv ℝ (lseShiftedPotential P β) = fun z ↦ innerSL ℝ (lseGrad P β z) :=
    funext fun z ↦ (hasFDerivAt_lseShiftedPotential P (by omega) hβ0 z).fderiv
  have hsymm :=
    ((contDiff_lseShiftedPotential P (by omega) hβ0).contDiffAt (x := y)).isSymmSndFDerivAt
      (by simp)
  have hderiv2 : ∀ a b : Euc d,
      fderiv ℝ (fderiv ℝ (lseShiftedPotential P β)) y a b =
        ⟪fderiv ℝ (lseGrad P β) y a, b⟫ := by
    intro a b
    rw [hf_eq]
    have hG := (((contDiff_lseGrad P (by omega) β).differentiable (by simp)
      ).differentiableAt (x := y)).hasFDerivAt
    have hcomp := (innerSL ℝ : Euc d →L[ℝ] Euc d →L[ℝ] ℝ).hasFDerivAt.comp y hG
    have hfn : (fun z ↦ innerSL ℝ (lseGrad P β z)) =
        (innerSL ℝ : Euc d →L[ℝ] Euc d →L[ℝ] ℝ) ∘ lseGrad P β := rfl
    rw [hfn, hcomp.fderiv]
    rfl
  have heq := hsymm.eq (df u) (df v)
  rw [hderiv2, hderiv2] at heq
  unfold smoothSecondForm
  dsimp only
  rw [heq, real_inner_comm]

theorem smoothSecondForm_self_ge (x : SmoothBoundary P hd β hβ)
    (u : TangentSpace (𝓡 (d - 1)) x) :
    smoothPrincipalCurvatureLowerBound P β * ‖u‖ ^ 2 ≤
      smoothSecondForm P hd β hβ x u u := by
  have hβ0 : 0 < β := (smoothBetaThreshold_pos P).trans hβ
  set y := smoothBoundaryImmersion P hd β hβ x - boundaryCenter P
  set df := mvfderiv (𝓡 (d - 1)) (smoothBoundaryImmersion P hd β hβ) x
  have hhess := inner_fderiv_lseGrad_ge P (by omega) hβ0 y (df u)
  rw [real_inner_comm] at hhess
  have hnorm_g_pos := lseGrad_smoothBoundaryImmersion_norm_pos P hd β hβ x
  have hnorm_g_le := lseGrad_smoothBoundaryImmersion_norm_le P hd β hβ x
  have hinv_ge : (1 + 2 * boundaryCircumradius P)⁻¹ ≤ ‖lseGrad P β y‖⁻¹ :=
    (inv_le_inv₀ (by linarith [boundaryCircumradius_pos P]) hnorm_g_pos).mpr hnorm_g_le
  have hnorm_df : ‖df u‖ = ‖u‖ := norm_mvfderiv_smoothBoundaryImmersion P hd β hβ x u
  unfold smoothSecondForm smoothPrincipalCurvatureLowerBound
  dsimp only
  calc (β ^ 2 * (1 + 2 * boundaryCircumradius P))⁻¹ * ‖u‖ ^ 2
      = (1 + 2 * boundaryCircumradius P)⁻¹ * ((β ^ 2)⁻¹ * ‖df u‖ ^ 2) := by
          rw [hnorm_df, mul_inv_rev]; ring
    _ ≤ ‖lseGrad P β y‖⁻¹ * ⟪fderiv ℝ (lseGrad P β) y (df u), df u⟫ :=
          mul_le_mul hinv_ge hhess (by positivity) (inv_nonneg.mpr hnorm_g_pos.le)

/-- **Weingarten Pairing Identity**: differentiating `smoothUnitNormal` along $u$ and pairing with
$df_x v$ recovers `smoothSecondForm x u v`. -/
theorem inner_mvfderiv_smoothUnitNormal_eq_smoothSecondForm (x : SmoothBoundary P hd β hβ)
    (u v : TangentSpace (𝓡 (d - 1)) x) :
    ⟪mvfderiv (𝓡 (d - 1)) (smoothUnitNormal P hd β hβ) x u,
      mvfderiv (𝓡 (d - 1)) (smoothBoundaryImmersion P hd β hβ) x v⟫ =
      smoothSecondForm P hd β hβ x u v := by
  let g : SmoothBoundary P hd β hβ → Euc d :=
    fun z ↦ lseGrad P β (smoothBoundaryImmersion P hd β hβ z - boundaryCenter P)
  let φ : SmoothBoundary P hd β hβ → ℝ := fun z ↦ ‖g z‖⁻¹
  have hg_smooth : ContMDiff (𝓡 (d - 1)) 𝓘(ℝ, Euc d) ∞ g :=
    (contDiff_lseGrad P (by omega) β).contMDiff.comp
      ((contMDiff_smoothBoundaryImmersion P hd β hβ).sub contMDiff_const)
  have hnsq : ContMDiff (𝓡 (d - 1)) 𝓘(ℝ) ∞ (fun z ↦ ‖g z‖ ^ 2) :=
    (contDiff_norm_sq ℝ).contMDiff.comp hg_smooth
  have hnorm_smooth : ContMDiff (𝓡 (d - 1)) 𝓘(ℝ) ∞ (fun z ↦ ‖g z‖) := fun z ↦ by
    have hpos : 0 < ‖g z‖ ^ 2 :=
      sq_pos_of_pos (lseGrad_smoothBoundaryImmersion_norm_pos P hd β hβ z)
    exact ((Real.contDiffAt_sqrt hpos.ne').contMDiffAt.comp z (hnsq z)).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ (Real.sqrt_sq (norm_nonneg (g q))).symm)
  have hφ_mdiff : MDifferentiableAt (𝓡 (d - 1)) 𝓘(ℝ) φ x :=
    ((contDiffAt_inv ℝ (lseGrad_smoothBoundaryImmersion_norm_pos P hd β hβ x).ne').contMDiffAt.comp
      x (hnorm_smooth x)).mdifferentiableAt (by simp)
  have hg_mdiff : MDifferentiableAt (𝓡 (d - 1)) 𝓘(ℝ, Euc d) g x :=
    (hg_smooth x).mdifferentiableAt (by simp)
  have hsmul : smoothUnitNormal P hd β hβ = fun z ↦ φ z • g z := rfl
  rw [hsmul, mvfderiv_fun_smul hφ_mdiff hg_mdiff]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, inner_add_left,
    real_inner_smul_left]
  rw [inner_lseGrad_mvfderiv_smoothBoundaryImmersion P hd β hβ x v, mul_zero, add_zero]
  have hsub_mdiff : MDifferentiableAt (𝓡 (d - 1)) 𝓘(ℝ, Euc d)
      (fun z ↦ smoothBoundaryImmersion P hd β hβ z - boundaryCenter P) x :=
    ((contMDiff_smoothBoundaryImmersion P hd β hβ x).mdifferentiableAt (by simp)).sub
      mdifferentiableAt_const
  have hg_chain := TauCeti.mvfderiv_comp_apply_of_differentiableAt
    (g := fun z ↦ smoothBoundaryImmersion P hd β hβ z - boundaryCenter P)
    (φ := lseGrad P β)
    (((contDiff_lseGrad P (by omega) β).differentiable (by simp)).differentiableAt) hsub_mdiff u
  rw [mvfderiv_fun_sub
      ((contMDiff_smoothBoundaryImmersion P hd β hβ x).mdifferentiableAt (by simp))
      mdifferentiableAt_const,
    mvfderiv_const, sub_zero] at hg_chain
  have hg_comp : g = lseGrad P β ∘ fun z ↦ smoothBoundaryImmersion P hd β hβ z - boundaryCenter P :=
    rfl
  rw [hg_comp, hg_chain]
  rfl

private theorem contMDiff_mvfderiv_smoothBoundaryImmersion_apply
    {V : Π y : SmoothBoundary P hd β hβ, TangentSpace (𝓡 (d - 1)) y}
    (hV : ContMDiff (𝓡 (d - 1)) (𝓡 (d - 1)).tangent ∞ (T% V)) :
    ContMDiff (𝓡 (d - 1)) 𝓘(ℝ, Euc d) ∞
      (fun y ↦ mvfderiv (𝓡 (d - 1)) (smoothBoundaryImmersion P hd β hβ) y (V y)) := by
  have htan : ContMDiff (𝓡 (d - 1)).tangent 𝓘(ℝ, Euc d).tangent ∞
      (tangentMap (𝓡 (d - 1)) 𝓘(ℝ, Euc d) (smoothBoundaryImmersion P hd β hβ)) :=
    (contMDiff_smoothBoundaryImmersion P hd β hβ).contMDiff_tangentMap (by simp)
  exact ((contMDiff_snd_tangentBundle_modelSpace (Euc d) 𝓘(ℝ, Euc d)).comp
    (htan.comp hV)).congr fun y ↦
      (mvfderiv_apply_eq_mfderiv_apply (smoothBoundaryImmersion P hd β hβ) y (V y)).symm

/-- Generalized Codimension-1 Gauss Formula for any Levi-Civita connection `cov` on $M_\beta$. -/
private theorem mvfderiv_mvfderiv_smoothBoundaryImmersion_eq_of_isLeviCivita
    (cov : CovariantDerivative (𝓡 (d - 1)) (Euc (d - 1))
      (fun y : SmoothBoundary P hd β hβ ↦ TangentSpace (𝓡 (d - 1)) y))
    (hLC : IsLeviCivitaConnection (𝓡 (d - 1)) cov)
    {U V : Π y : SmoothBoundary P hd β hβ, TangentSpace (𝓡 (d - 1)) y}
    (hU : ContMDiff (𝓡 (d - 1)) (𝓡 (d - 1)).tangent ∞ (T% U))
    (hV : ContMDiff (𝓡 (d - 1)) (𝓡 (d - 1)).tangent ∞ (T% V))
    (y : SmoothBoundary P hd β hβ) :
    mvfderiv (𝓡 (d - 1))
        (fun q ↦ mvfderiv (𝓡 (d - 1)) (smoothBoundaryImmersion P hd β hβ) q (V q)) y (U y) =
      mvfderiv (𝓡 (d - 1)) (smoothBoundaryImmersion P hd β hβ) y (cov V y (U y)) -
        smoothSecondForm P hd β hβ y (U y) (V y) • smoothUnitNormal P hd β hβ y := by
  let f := smoothBoundaryImmersion P hd β hβ
  set DUV := mvfderiv (𝓡 (d - 1)) (fun q ↦ mvfderiv (𝓡 (d - 1)) f q (V q)) y (U y)
  have horth_diff : ∀ w : TangentSpace (𝓡 (d - 1)) y,
      ⟪DUV - mvfderiv (𝓡 (d - 1)) f y (cov V y (U y)), mvfderiv (𝓡 (d - 1)) f y w⟫ = 0 := by
    intro w
    rw [inner_sub_left, ← inner_mvfderiv_smoothBoundaryImmersion P hd β hβ y (cov V y (U y)) w,
      hLC.inner_apply_eq_inner_mvfderiv
        ((contMDiff_smoothBoundaryImmersion P hd β hβ y).of_le (by simp))
        (inner_mvfderiv_smoothBoundaryImmersion P hd β hβ)
        ((hU y).mdifferentiableAt (by simp)) ((hV y).mdifferentiableAt (by simp)) w,
      sub_self]
  have hnorm_part :=
    eq_inner_smul_smoothUnitNormal_of_forall_inner_mvfderiv_eq_zero P hd β hβ y horth_diff
  rw [inner_sub_right, inner_smoothUnitNormal_mvfderiv P hd β hβ y, sub_zero] at hnorm_part
  have hzero_fun : (fun q ↦ ⟪smoothUnitNormal P hd β hβ q, mvfderiv (𝓡 (d - 1)) f q (V q)⟫) =
      fun _ ↦ (0 : ℝ) := funext fun q ↦ inner_smoothUnitNormal_mvfderiv P hd β hβ q (V q)
  have hprod := TauCeti.mvfderiv_inner_apply (𝕜 := ℝ)
    ((contMDiff_smoothUnitNormal P hd β hβ y).mdifferentiableAt (by simp))
    ((contMDiff_mvfderiv_smoothBoundaryImmersion_apply P hd β hβ hV y).mdifferentiableAt
      (by simp)) (U y)
  rw [hzero_fun, mvfderiv_const, zero_apply,
    inner_mvfderiv_smoothUnitNormal_eq_smoothSecondForm P hd β hβ y (U y) (V y)] at hprod
  have hinner_eq : ⟪smoothUnitNormal P hd β hβ y, DUV⟫ =
      -smoothSecondForm P hd β hβ y (U y) (V y) := by linarith
  rw [hinner_eq, neg_smul] at hnorm_part
  have := sub_eq_iff_eq_add.mp hnorm_part
  rw [this, ← sub_eq_neg_add]

/-- **Codimension-1 Gauss Formula**: for smooth vector fields $U, V$ on $M_\beta$,
$D_U(df\,V)(y) = df_y(\nabla_U V(y)) - h_y(U(y), V(y))\,\nu_\beta(y)$. -/
theorem mvfderiv_mvfderiv_smoothBoundaryImmersion_eq
    {U V : Π y : SmoothBoundary P hd β hβ, TangentSpace (𝓡 (d - 1)) y}
    (hU : ContMDiff (𝓡 (d - 1)) (𝓡 (d - 1)).tangent ∞ (T% U))
    (hV : ContMDiff (𝓡 (d - 1)) (𝓡 (d - 1)).tangent ∞ (T% V))
    (y : SmoothBoundary P hd β hβ) :
    mvfderiv (𝓡 (d - 1))
        (fun q ↦ mvfderiv (𝓡 (d - 1)) (smoothBoundaryImmersion P hd β hβ) q (V q)) y (U y) =
      mvfderiv (𝓡 (d - 1)) (smoothBoundaryImmersion P hd β hβ) y
          (leviCivitaConnection (𝓡 (d - 1)) (SmoothBoundary P hd β hβ) V y (U y)) -
        smoothSecondForm P hd β hβ y (U y) (V y) • smoothUnitNormal P hd β hβ y :=
  mvfderiv_mvfderiv_smoothBoundaryImmersion_eq_of_isLeviCivita P hd β hβ
    (leviCivitaConnection (𝓡 (d - 1)) (SmoothBoundary P hd β hβ))
    (isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 (d - 1))
      (M := SmoothBoundary P hd β hβ)) hU hV y

private lemma gauss_curv_cancel_aux (a b c r hXX hYY hXY hYX : ℝ)
    (hc : c = (a - hYY * hXX) - (b - hXY * hYX)) (hr : r = a - b - c) (hs : hXY = hYX) :
    r = hXX * hYY - hXY ^ 2 := by
  subst hc hr hs
  ring

private theorem inner_curvatureOperator_smoothBoundary_eq_of_isLeviCivita
    (cov : CovariantDerivative (𝓡 (d - 1)) (Euc (d - 1))
      (fun y : SmoothBoundary P hd β hβ ↦ TangentSpace (𝓡 (d - 1)) y))
    [cov.ContMDiffCovariantDerivative ∞]
    (hLC : IsLeviCivitaConnection (𝓡 (d - 1)) cov)
    (x : SmoothBoundary P hd β hβ)
    (X Y : Π y : SmoothBoundary P hd β hβ, TangentSpace (𝓡 (d - 1)) y)
    (hX : ContMDiff (𝓡 (d - 1)) (𝓡 (d - 1)).tangent ∞ (T% X))
    (hY : ContMDiff (𝓡 (d - 1)) (𝓡 (d - 1)).tangent ∞ (T% Y)) :
    ⟪cov.curvatureOperator X Y Y x, X x⟫ =
      smoothSecondForm P hd β hβ x (X x) (X x) * smoothSecondForm P hd β hβ x (Y x) (Y x) -
        (smoothSecondForm P hd β hβ x (X x) (Y x)) ^ 2 := by
  let f := smoothBoundaryImmersion P hd β hβ
  let ψ : SmoothBoundary P hd β hβ → Euc d := fun y ↦ mvfderiv (𝓡 (d - 1)) f y (Y y)
  have hψ : ContMDiff (𝓡 (d - 1)) 𝓘(ℝ, Euc d) ∞ ψ :=
    contMDiff_mvfderiv_smoothBoundaryImmersion_apply P hd β hβ hY
  have hmin : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by simp [minSmoothness_of_isRCLikeNormedField]
  have _ : IsManifold (𝓡 (d - 1)) (minSmoothness ℝ 2) (SmoothBoundary P hd β hβ) :=
    IsManifold.of_le (n := ∞) (by simp)
  have hcomm := mvfderiv_mlieBracket ((hψ x).of_le (by simp)) hmin
    ((hX x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp))
  have hgauss_y (U : Π y : SmoothBoundary P hd β hβ, TangentSpace (𝓡 (d - 1)) y)
      (hU : ContMDiff (𝓡 (d - 1)) (𝓡 (d - 1)).tangent ∞ (T% U))
      (y : SmoothBoundary P hd β hβ) :
      mvfderiv (𝓡 (d - 1)) ψ y (U y) =
        mvfderiv (𝓡 (d - 1)) f y (cov Y y (U y)) -
          smoothSecondForm P hd β hβ y (U y) (Y y) • smoothUnitNormal P hd β hβ y :=
    mvfderiv_mvfderiv_smoothBoundaryImmersion_eq_of_isLeviCivita P hd β hβ cov hLC hU hY y
  have hgauss (U : Π y : SmoothBoundary P hd β hβ, TangentSpace (𝓡 (d - 1)) y)
      (hU : ContMDiff (𝓡 (d - 1)) (𝓡 (d - 1)).tangent ∞ (T% U)) :
      (fun y ↦ mvfderiv (𝓡 (d - 1)) ψ y (U y)) =
        fun y ↦ mvfderiv (𝓡 (d - 1)) f y (cov Y y (U y)) -
          smoothSecondForm P hd β hβ y (U y) (Y y) • smoothUnitNormal P hd β hβ y :=
    funext (hgauss_y U hU)
  have hpair_second (U W : Π y : SmoothBoundary P hd β hβ, TangentSpace (𝓡 (d - 1)) y)
      (hU : ContMDiff (𝓡 (d - 1)) (𝓡 (d - 1)).tangent ∞ (T% U))
      (hW : ContMDiff (𝓡 (d - 1)) (𝓡 (d - 1)).tangent ∞ (T% W)) :
      ⟪mvfderiv (𝓡 (d - 1)) (fun y ↦ mvfderiv (𝓡 (d - 1)) ψ y (U y)) x (W x),
        mvfderiv (𝓡 (d - 1)) f x (X x)⟫ =
        ⟪cov (fun y ↦ cov Y y (U y)) x (W x), X x⟫ -
          smoothSecondForm P hd β hβ x (U x) (Y x) *
            smoothSecondForm P hd β hβ x (W x) (X x) := by
    have hcovUY : ContMDiff (𝓡 (d - 1)) (𝓡 (d - 1)).tangent ∞
        (T% (fun y ↦ cov Y y (U y))) := cov.contMDiff_apply hU hY
    have hdf_covUY : ContMDiff (𝓡 (d - 1)) 𝓘(ℝ, Euc d) ∞
        (fun y ↦ mvfderiv (𝓡 (d - 1)) f y (cov Y y (U y))) :=
      contMDiff_mvfderiv_smoothBoundaryImmersion_apply P hd β hβ hcovUY
    have hdνU : ContMDiff (𝓡 (d - 1)) 𝓘(ℝ, Euc d) ∞
        (fun y ↦ mvfderiv (𝓡 (d - 1)) (smoothUnitNormal P hd β hβ) y (U y)) := by
      have htan : ContMDiff (𝓡 (d - 1)).tangent 𝓘(ℝ, Euc d).tangent ∞
          (tangentMap (𝓡 (d - 1)) 𝓘(ℝ, Euc d) (smoothUnitNormal P hd β hβ)) :=
        (contMDiff_smoothUnitNormal P hd β hβ).contMDiff_tangentMap (by simp)
      exact ((contMDiff_snd_tangentBundle_modelSpace (Euc d) 𝓘(ℝ, Euc d)).comp
        (htan.comp hU)).congr fun y ↦
          (mvfderiv_apply_eq_mfderiv_apply (smoothUnitNormal P hd β hβ) y (U y)).symm
    have hh_mdiff : MDifferentiableAt (𝓡 (d - 1)) 𝓘(ℝ)
        (fun y ↦ smoothSecondForm P hd β hβ y (U y) (Y y)) x := by
      have hh_eq : (fun y ↦ smoothSecondForm P hd β hβ y (U y) (Y y)) =
          fun y ↦ ⟪mvfderiv (𝓡 (d - 1)) (smoothUnitNormal P hd β hβ) y (U y), ψ y⟫ :=
        funext fun y ↦
          (inner_mvfderiv_smoothUnitNormal_eq_smoothSecondForm P hd β hβ y (U y) (Y y)).symm
      rw [hh_eq]
      exact ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := Euc d)).contDiff.contMDiff.comp
        (hdνU.prodMk_space hψ) x).mdifferentiableAt (by simp)
    have hsmul_ν : MDifferentiableAt (𝓡 (d - 1)) 𝓘(ℝ, Euc d)
        (fun y ↦ smoothSecondForm P hd β hβ y (U y) (Y y) • smoothUnitNormal P hd β hβ y) x :=
      hh_mdiff.smul ((contMDiff_smoothUnitNormal P hd β hβ x).mdifferentiableAt (by simp))
    let F₁ : SmoothBoundary P hd β hβ → Euc d :=
      fun y ↦ mvfderiv (𝓡 (d - 1)) f y (cov Y y (U y))
    let F₂ : SmoothBoundary P hd β hβ → Euc d :=
      fun y ↦ smoothSecondForm P hd β hβ y (U y) (Y y) • smoothUnitNormal P hd β hβ y
    have hsplit_deriv : mvfderiv (𝓡 (d - 1)) (fun y ↦ mvfderiv (𝓡 (d - 1)) ψ y (U y)) x (W x) =
        mvfderiv (𝓡 (d - 1)) F₁ x (W x) - mvfderiv (𝓡 (d - 1)) F₂ x (W x) := by
      rw [hgauss U hU]
      exact congrArg (fun L ↦ L (W x))
        (mvfderiv_fun_sub ((hdf_covUY x).mdifferentiableAt (by simp)) hsmul_ν)
    have hp₁ : ⟪mvfderiv (𝓡 (d - 1)) F₁ x (W x), mvfderiv (𝓡 (d - 1)) f x (X x)⟫ =
        ⟪cov (fun y ↦ cov Y y (U y)) x (W x), X x⟫ :=
      (hLC.inner_apply_eq_inner_mvfderiv
        ((contMDiff_smoothBoundaryImmersion P hd β hβ x).of_le (by simp))
        (inner_mvfderiv_smoothBoundaryImmersion P hd β hβ)
        ((hW x).mdifferentiableAt (by simp)) ((hcovUY x).mdifferentiableAt (by simp)) (X x)).symm
    have hp₂ : ⟪mvfderiv (𝓡 (d - 1)) F₂ x (W x), mvfderiv (𝓡 (d - 1)) f x (X x)⟫ =
        smoothSecondForm P hd β hβ x (U x) (Y x) *
          smoothSecondForm P hd β hβ x (W x) (X x) := by
      have hd₂ : mvfderiv (𝓡 (d - 1)) F₂ x (W x) =
          smoothSecondForm P hd β hβ x (U x) (Y x) •
              mvfderiv (𝓡 (d - 1)) (smoothUnitNormal P hd β hβ) x (W x) +
            (mvfderiv (𝓡 (d - 1)) (fun y ↦ smoothSecondForm P hd β hβ y (U y) (Y y)) x (W x)) •
              smoothUnitNormal P hd β hβ x := by
        have h1 := congrArg (fun L ↦ L (W x)) (mvfderiv_fun_smul hh_mdiff
          ((contMDiff_smoothUnitNormal P hd β hβ x).mdifferentiableAt (by simp)))
        simpa only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] using h1
      have hn0 : ⟪smoothUnitNormal P hd β hβ x, mvfderiv (𝓡 (d - 1)) f x (X x)⟫ = 0 :=
        inner_smoothUnitNormal_mvfderiv P hd β hβ x (X x)
      have hn2 : ⟪mvfderiv (𝓡 (d - 1)) (smoothUnitNormal P hd β hβ) x (W x),
          mvfderiv (𝓡 (d - 1)) f x (X x)⟫ = smoothSecondForm P hd β hβ x (W x) (X x) :=
        inner_mvfderiv_smoothUnitNormal_eq_smoothSecondForm P hd β hβ x (W x) (X x)
      rw [hd₂, inner_add_left, real_inner_smul_left, real_inner_smul_left, hn2, hn0, mul_zero,
        add_zero]
    exact (congrArg (fun z ↦ ⟪z, mvfderiv (𝓡 (d - 1)) f x (X x)⟫) hsplit_deriv).trans
      ((inner_sub_left _ _ _).trans (congrArg₂ Sub.sub hp₁ hp₂))
  have hbr_smooth : ContMDiff (𝓡 (d - 1)) (𝓡 (d - 1)).tangent ∞
      (T% (VectorField.mlieBracket (𝓡 (d - 1)) X Y)) :=
    VectorField.contMDiff_mlieBracket hX hY
  have hpair_br :
      ⟪mvfderiv (𝓡 (d - 1)) ψ x (VectorField.mlieBracket (𝓡 (d - 1)) X Y x),
        mvfderiv (𝓡 (d - 1)) f x (X x)⟫ =
        ⟪cov Y x (VectorField.mlieBracket (𝓡 (d - 1)) X Y x), X x⟫ :=
    (hLC.inner_apply_eq_inner_mvfderiv
      ((contMDiff_smoothBoundaryImmersion P hd β hβ x).of_le (by simp))
      (inner_mvfderiv_smoothBoundaryImmersion P hd β hβ)
      ((hbr_smooth x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp))
      (X x)).symm
  have hpair_comm :
      ⟪cov Y x (VectorField.mlieBracket (𝓡 (d - 1)) X Y x), X x⟫ =
        (⟪cov (fun y ↦ cov Y y (Y y)) x (X x), X x⟫ -
            smoothSecondForm P hd β hβ x (Y x) (Y x) *
              smoothSecondForm P hd β hβ x (X x) (X x)) -
          (⟪cov (fun y ↦ cov Y y (X y)) x (Y x), X x⟫ -
            smoothSecondForm P hd β hβ x (X x) (Y x) *
              smoothSecondForm P hd β hβ x (Y x) (X x)) :=
    hpair_br.symm.trans ((congrArg (fun z ↦ ⟪z, mvfderiv (𝓡 (d - 1)) f x (X x)⟫) hcomm).trans
      ((inner_sub_left _ _ _).trans (congrArg₂ Sub.sub
        (hpair_second Y X hY hX) (hpair_second X Y hX hY))))
  have hcurv_eq : ⟪cov.curvatureOperator X Y Y x, X x⟫ =
      ⟪cov (fun y ↦ cov Y y (Y y)) x (X x), X x⟫ -
        ⟪cov (fun y ↦ cov Y y (X y)) x (Y x), X x⟫ -
        ⟪cov Y x (VectorField.mlieBracket (𝓡 (d - 1)) X Y x), X x⟫ :=
    (congrArg (fun z ↦ ⟪z, X x⟫) (cov.curvatureOperator_apply X Y Y x)).trans
      ((inner_sub_left _ _ _).trans (congrArg (fun t ↦ t - _) (inner_sub_left _ _ _)))
  exact gauss_curv_cancel_aux _ _ _ _ _ _ _ _ hpair_comm hcurv_eq
    (smoothSecondForm_symm P hd β hβ x (X x) (Y x))

private theorem inner_curvatureTensor_smoothBoundary_eq_of_isLeviCivita
    (cov : CovariantDerivative (𝓡 (d - 1)) (Euc (d - 1))
      (fun y : SmoothBoundary P hd β hβ ↦ TangentSpace (𝓡 (d - 1)) y))
    [cov.ContMDiffCovariantDerivative ∞]
    (hLC : IsLeviCivitaConnection (𝓡 (d - 1)) cov)
    (x : SmoothBoundary P hd β hβ) (u v : TangentSpace (𝓡 (d - 1)) x) :
    ⟪cov.curvatureTensor x u v v, u⟫ =
      smoothSecondForm P hd β hβ x u u * smoothSecondForm P hd β hβ x v v -
        (smoothSecondForm P hd β hβ x u v) ^ 2 := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq (𝓡 (d - 1)) (Euc (d - 1)) ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq (𝓡 (d - 1)) (Euc (d - 1)) ∞ v
  have hop : cov.curvatureTensor x (X x) (Y x) (Y x) = cov.curvatureOperator X Y Y x :=
    cov.curvatureTensor_apply x (X := X) (Y := Y) (σ := Y) hX hY hY
  exact (congrArg (fun z ↦ ⟪z, X x⟫) hop).trans
    (inner_curvatureOperator_smoothBoundary_eq_of_isLeviCivita P hd β hβ cov hLC x X Y hX hY)

/-- **The Gauss Curvature Equation on $M_\beta$**:
$\langle R_{M_\beta}(u, v)v, u\rangle = h_x(u, u)\,h_x(v, v) - h_x(u, v)^2$. -/
theorem inner_curvatureTensor_smoothBoundary_eq (x : SmoothBoundary P hd β hβ)
    (u v : TangentSpace (𝓡 (d - 1)) x) :
    let cov := leviCivitaConnection (𝓡 (d - 1)) (SmoothBoundary P hd β hβ)
    ⟪cov.curvatureTensor x u v v, u⟫ =
      smoothSecondForm P hd β hβ x u u * smoothSecondForm P hd β hβ x v v -
        (smoothSecondForm P hd β hβ x u v) ^ 2 := by
  intro cov
  exact inner_curvatureTensor_smoothBoundary_eq_of_isLeviCivita P hd β hβ cov
    (isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 (d - 1))
      (M := SmoothBoundary P hd β hβ)) x u v

/-- Determinant lower bound for `smoothSecondForm`: for all tangent vectors $u, v$,
$h_x(u, u)\,h_x(v, v) - h_x(u, v)^2 \ge c_\beta(P)^2\,\det\mathrm{Gram}(u, v)$. -/
theorem smoothSecondForm_det_ge_gram (x : SmoothBoundary P hd β hβ)
    (u v : TangentSpace (𝓡 (d - 1)) x) :
    smoothPrincipalCurvatureLowerBound P β ^ 2 * (Matrix.gram ℝ ![u, v]).det ≤
      smoothSecondForm P hd β hβ x u u * smoothSecondForm P hd β hβ x v v -
        (smoothSecondForm P hd β hβ x u v) ^ 2 := by
  set c₀ := smoothPrincipalCurvatureLowerBound P β
  have hc₀_pos : 0 < c₀ := smoothPrincipalCurvatureLowerBound_pos P β hβ
  set A₁₁ := smoothSecondForm P hd β hβ x u u - c₀ * ‖u‖ ^ 2
  set A₂₂ := smoothSecondForm P hd β hβ x v v - c₀ * ‖v‖ ^ 2
  set A₁₂ := smoothSecondForm P hd β hβ x u v - c₀ * ⟪u, v⟫
  have hA₁₁ : 0 ≤ A₁₁ := sub_nonneg.mpr (smoothSecondForm_self_ge P hd β hβ x u)
  have hA₂₂ : 0 ≤ A₂₂ := sub_nonneg.mpr (smoothSecondForm_self_ge P hd β hβ x v)
  -- Cauchy-Schwarz `A₁₂ ^ 2 ≤ A₁₁ * A₂₂` for the shifted bilinear form `h - c₀ ⟪·, ·⟫`:
  have hquad : ∀ s t : ℝ, 0 ≤ s ^ 2 * A₁₁ + 2 * s * t * A₁₂ + t ^ 2 * A₂₂ := by
    intro s t
    have hge := smoothSecondForm_self_ge P hd β hβ x (s • u + t • v)
    have hnorm_sq : ‖s • u + t • v‖ ^ 2 =
        s ^ 2 * ‖u‖ ^ 2 + 2 * s * t * ⟪u, v⟫ + t ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, inner_smul_right]
      ring
    have hexp : smoothSecondForm P hd β hβ x (s • u + t • v) (s • u + t • v) =
        s ^ 2 * smoothSecondForm P hd β hβ x u u +
          2 * s * t * smoothSecondForm P hd β hβ x u v +
          t ^ 2 * smoothSecondForm P hd β hβ x v v := by
      have hsym := smoothSecondForm_symm P hd β hβ x v u
      unfold smoothSecondForm at hsym ⊢
      dsimp only at hsym ⊢
      simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right]
      linear_combination s * t * hsym
    rw [hnorm_sq, hexp] at hge
    dsimp only [A₁₁, A₂₂, A₁₂]
    linarith
  have hCS_A : A₁₂ ^ 2 ≤ A₁₁ * A₂₂ := by
    rcases eq_or_lt_of_le hA₂₂ with h0 | hpos
    · have hA₁₂_0 : A₁₂ = 0 := by
        by_contra hne
        have ht := hquad 1 (-(A₁₁ + 1) / (2 * A₁₂))
        rw [← h0, mul_zero, add_zero, one_pow, one_mul] at ht
        have hcancel : 2 * 1 * (-(A₁₁ + 1) / (2 * A₁₂)) * A₁₂ = -(A₁₁ + 1) := by
          field_simp [hne]
        linarith
      rw [hA₁₂_0, ← h0]
      norm_num
    · have ht := mul_nonneg (hquad 1 (-A₁₂ / A₂₂)) hpos.le
      have hsimp : (1 ^ 2 * A₁₁ + 2 * 1 * (-A₁₂ / A₂₂) * A₁₂ + (-A₁₂ / A₂₂) ^ 2 * A₂₂) * A₂₂ =
          A₁₁ * A₂₂ - A₁₂ ^ 2 := by
        field_simp [hpos.ne']
        ring
      rw [hsimp] at ht
      linarith
  have hCS_G : ⟪u, v⟫ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    have h := abs_le.mp (abs_real_inner_le_norm u v)
    nlinarith [norm_nonneg u, norm_nonneg v]
  have hcross : 0 ≤ A₁₁ * ‖v‖ ^ 2 + A₂₂ * ‖u‖ ^ 2 - 2 * A₁₂ * ⟪u, v⟫ := by
    have hprod : A₁₂ ^ 2 * ⟪u, v⟫ ^ 2 ≤ (A₁₁ * A₂₂) * (‖u‖ ^ 2 * ‖v‖ ^ 2) :=
      mul_le_mul hCS_A hCS_G (sq_nonneg _) (mul_nonneg hA₁₁ hA₂₂)
    have hsq_diff : (A₁₁ * ‖v‖ ^ 2 + A₂₂ * ‖u‖ ^ 2) ^ 2 - (2 * A₁₂ * ⟪u, v⟫) ^ 2 =
        (A₁₁ * ‖v‖ ^ 2 - A₂₂ * ‖u‖ ^ 2) ^ 2 +
          4 * ((A₁₁ * A₂₂) * (‖u‖ ^ 2 * ‖v‖ ^ 2) - A₁₂ ^ 2 * ⟪u, v⟫ ^ 2) := by
      ring
    have hsum_nn : 0 ≤ A₁₁ * ‖v‖ ^ 2 + A₂₂ * ‖u‖ ^ 2 := by positivity
    have hsq_le : (2 * A₁₂ * ⟪u, v⟫) ^ 2 ≤ (A₁₁ * ‖v‖ ^ 2 + A₂₂ * ‖u‖ ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (A₁₁ * ‖v‖ ^ 2 - A₂₂ * ‖u‖ ^ 2)]
    have habs := abs_le_of_sq_le_sq' hsq_le hsum_nn
    linarith [habs.2]
  have hgram : (Matrix.gram ℝ ![u, v]).det = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
    rw [Matrix.real_det_gram_fin_two]
    simp only [real_inner_self_eq_norm_sq]
  have hexpand : smoothSecondForm P hd β hβ x u u * smoothSecondForm P hd β hβ x v v -
      (smoothSecondForm P hd β hβ x u v) ^ 2 =
      (A₁₁ * A₂₂ - A₁₂ ^ 2) + c₀ * (A₁₁ * ‖v‖ ^ 2 + A₂₂ * ‖u‖ ^ 2 - 2 * A₁₂ * ⟪u, v⟫) +
        c₀ ^ 2 * (‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2) := by
    dsimp only [A₁₁, A₂₂, A₁₂]
    ring
  rw [hgram, hexpand]
  nlinarith

/-- Uniform positive lower bound on sectional curvature of `SmoothBoundary P hd β hβ`:
$\operatorname{Sec}_{M_\beta}(u, v) \ge c_\beta(P)^2 > 0$ on every linearly independent tangent
two-plane. -/
theorem smoothBoundary_sectionalCurvature_ge (x : SmoothBoundary P hd β hβ)
    (u v : TangentSpace (𝓡 (d - 1)) x) (huv : LinearIndependent ℝ ![u, v]) :
    let cov := leviCivitaConnection (𝓡 (d - 1)) (SmoothBoundary P hd β hβ)
    smoothPrincipalCurvatureLowerBound P β ^ 2 ≤
      cov.sectionalCurvature
        (isMetricCompatible_leviCivitaConnection (𝓡 (d - 1)) (M := SmoothBoundary P hd β hβ))
        x u v := by
  intro cov
  rw [cov.sectionalCurvature_apply, inner_curvatureTensor_smoothBoundary_eq P hd β hβ x u v]
  have hdet_pos : 0 < (Matrix.gram ℝ ![u, v]).det :=
    (Matrix.posDef_gram_of_linearIndependent huv).det_pos
  exact (le_div_iff₀ hdet_pos).mpr (smoothSecondForm_det_ge_gram P hd β hβ x u v)

/-- Strict positivity $\operatorname{Sec}_{M_\beta}(u, v) > 0$ on every linearly independent tangent
two-plane of `SmoothBoundary P hd β hβ`. -/
theorem smoothBoundary_sectionalCurvature_pos (x : SmoothBoundary P hd β hβ)
    (u v : TangentSpace (𝓡 (d - 1)) x) (huv : LinearIndependent ℝ ![u, v]) :
    let cov := leviCivitaConnection (𝓡 (d - 1)) (SmoothBoundary P hd β hβ)
    0 < cov.sectionalCurvature
      (isMetricCompatible_leviCivitaConnection (𝓡 (d - 1)) (M := SmoothBoundary P hd β hβ))
      x u v := by
  intro cov
  exact lt_of_lt_of_le (sq_pos_of_pos (smoothPrincipalCurvatureLowerBound_pos P β hβ))
    (smoothBoundary_sectionalCurvature_ge P hd β hβ x u v huv)

/-- Uniform positive lower bound on Ricci curvature of `SmoothBoundary P hd β hβ`:
$\operatorname{Ric}_{M_\beta}(u, u) \ge (d - 2)\,c_\beta(P)^2\,\|u\|^2$. -/
theorem smoothBoundary_ricciTensor_ge (x : SmoothBoundary P hd β hβ)
    (u : TangentSpace (𝓡 (d - 1)) x) :
    let cov := leviCivitaConnection (𝓡 (d - 1)) (SmoothBoundary P hd β hβ)
    ((d : ℝ) - 2) * smoothPrincipalCurvatureLowerBound P β ^ 2 * ‖u‖ ^ 2 ≤
      cov.ricciTensor x u u := by
  intro cov
  set c₀ := smoothPrincipalCurvatureLowerBound P β
  have hnum : ∀ w : TangentSpace (𝓡 (d - 1)) x,
      c₀ ^ 2 * (Matrix.gram ℝ ![w, u]).det ≤ ⟪cov.curvatureTensor x w u u, w⟫ := fun w ↦ by
    rw [inner_curvatureTensor_smoothBoundary_eq P hd β hβ x w u]
    exact smoothSecondForm_det_ge_gram P hd β hβ x w u
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 (d - 1)) x)
  rw [cov.ricciTensor_eq_sum_inner x b u u]
  have hsum_ge : ∑ i, c₀ ^ 2 * (Matrix.gram ℝ ![b i, u]).det ≤
      ∑ i, ⟪b i, cov.curvatureTensor x (b i) u u⟫ :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [real_inner_comm]
      exact hnum (b i)
  have hdet_sum : ∑ i, (Matrix.gram ℝ ![b i, u]).det = ((d : ℝ) - 2) * ‖u‖ ^ 2 := by
    have hpt : ∀ i, (Matrix.gram ℝ ![b i, u]).det = ‖u‖ ^ 2 - ⟪b i, u⟫ ^ 2 := fun i ↦ by
      rw [Matrix.real_det_gram_fin_two]
      simp only [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, one_mul]
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, b.sum_sq_inner_right u]
    have hdim : Module.finrank ℝ (TangentSpace (𝓡 (d - 1)) x) = d - 1 :=
      finrank_euclideanSpace_fin
    rw [hdim, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    ring
  calc ((d : ℝ) - 2) * c₀ ^ 2 * ‖u‖ ^ 2
      = c₀ ^ 2 * (((d : ℝ) - 2) * ‖u‖ ^ 2) := by ring
    _ = c₀ ^ 2 * ∑ i, (Matrix.gram ℝ ![b i, u]).det := by rw [hdet_sum]
    _ = ∑ i, c₀ ^ 2 * (Matrix.gram ℝ ![b i, u]).det := Finset.mul_sum _ _ _
    _ ≤ ∑ i, ⟪b i, cov.curvatureTensor x (b i) u u⟫ := hsum_ge

/-- Nonnegativity $\operatorname{Ric}_{M_\beta}(u, u) \ge 0$ for every tangent vector $u$. -/
theorem smoothBoundary_ricciTensor_nonneg (x : SmoothBoundary P hd β hβ)
    (u : TangentSpace (𝓡 (d - 1)) x) :
    0 ≤ (leviCivitaConnection (𝓡 (d - 1)) (SmoothBoundary P hd β hβ)).ricciTensor x u u := by
  have hd_ge : (0 : ℝ) ≤ (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hnn : 0 ≤ ((d : ℝ) - 2) * smoothPrincipalCurvatureLowerBound P β ^ 2 * ‖u‖ ^ 2 := by
    positivity
  exact hnn.trans (smoothBoundary_ricciTensor_ge P hd β hβ x u)

/-- Strict positivity $\operatorname{Ric}_{M_\beta}(u, u) > 0$ for every nonzero tangent vector $u$
(`3 ≤ d`). -/
theorem smoothBoundary_ricciTensor_pos (x : SmoothBoundary P hd β hβ)
    {u : TangentSpace (𝓡 (d - 1)) x} (hu : u ≠ 0) :
    0 < (leviCivitaConnection (𝓡 (d - 1)) (SmoothBoundary P hd β hβ)).ricciTensor x u u := by
  have hd_gt : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hc₀_pos := smoothPrincipalCurvatureLowerBound_pos P β hβ
  have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hpos : 0 < ((d : ℝ) - 2) * smoothPrincipalCurvatureLowerBound P β ^ 2 * ‖u‖ ^ 2 := by
    positivity
  exact lt_of_lt_of_le hpos (smoothBoundary_ricciTensor_ge P hd β hβ x u)

end SmoothCurvaturePositivity

/-! ### 5. Uniform Intrinsic Metric Convergence and $L^1(S^{d-1})$ Jacobian Convergence -/

section MetricAndJacobianConvergence

/-! #### 5A. Hilbert Nearest-Point Projection onto Closed Convex Sets -/

theorem exists_convexProj {d : ℕ} {K : Set (Euc d)} (hK_ne : K.Nonempty)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (x : Euc d) :
    ∃ v : Euc d, v ∈ K ∧ ‖x - v‖ = ⨅ w : K, ‖x - w‖ := by
  obtain ⟨v, hv, heq⟩ := exists_norm_eq_iInf_of_complete_convex hK_ne hK_closed.isComplete hK_conv x
  exact ⟨v, hv, heq⟩

/-- Canonical Euclidean nearest-point projection onto a nonempty closed convex set
$K \subseteq \mathbb{R}^d$. -/
def convexProj {d : ℕ} (K : Set (Euc d)) (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (x : Euc d) : Euc d :=
  (exists_convexProj hK_ne hK_closed hK_conv x).choose

theorem convexProj_mem {d : ℕ} {K : Set (Euc d)} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) (x : Euc d) :
    convexProj K hK_ne hK_closed hK_conv x ∈ K :=
  (exists_convexProj hK_ne hK_closed hK_conv x).choose_spec.1

theorem norm_sub_convexProj_eq_iInf {d : ℕ} {K : Set (Euc d)} (hK_ne : K.Nonempty)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (x : Euc d) :
    ‖x - convexProj K hK_ne hK_closed hK_conv x‖ = ⨅ w : K, ‖x - w‖ :=
  (exists_convexProj hK_ne hK_closed hK_conv x).choose_spec.2

theorem inner_sub_convexProj_le_zero {d : ℕ} {K : Set (Euc d)} (hK_ne : K.Nonempty)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (x : Euc d) {w : Euc d} (hw : w ∈ K) :
    ⟪x - convexProj K hK_ne hK_closed hK_conv x,
      w - convexProj K hK_ne hK_closed hK_conv x⟫ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hK_conv
    (convexProj_mem hK_ne hK_closed hK_conv x)).mp
    (norm_sub_convexProj_eq_iInf hK_ne hK_closed hK_conv x) w hw

theorem norm_sub_convexProj_le {d : ℕ} {K : Set (Euc d)} (hK_ne : K.Nonempty)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (x : Euc d) {w : Euc d} (hw : w ∈ K) :
    ‖x - convexProj K hK_ne hK_closed hK_conv x‖ ≤ ‖x - w‖ := by
  set p := convexProj K hK_ne hK_closed hK_conv x
  have hin : ⟪x - p, w - p⟫ ≤ 0 := inner_sub_convexProj_le_zero hK_ne hK_closed hK_conv x hw
  have hsq : ‖x - p‖ ^ 2 ≤ ‖x - w‖ ^ 2 := by
    have hexp : ‖x - w‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, w - p⟫ + ‖w - p‖ ^ 2 := by
      have hsub : x - w = (x - p) - (w - p) := by abel
      rw [hsub, norm_sub_sq_real]
    nlinarith [hexp, sq_nonneg ‖w - p‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem convexProj_eq_self {d : ℕ} {K : Set (Euc d)} (hK_ne : K.Nonempty)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) {x : Euc d} (hx : x ∈ K) :
    convexProj K hK_ne hK_closed hK_conv x = x := by
  have hle := norm_sub_convexProj_le hK_ne hK_closed hK_conv x hx
  rw [sub_self, norm_zero] at hle
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))).symm

/-- Nearest-point projection onto a closed convex set in $\mathbb{R}^d$ is $1$-Lipschitz. -/
theorem norm_convexProj_sub_le {d : ℕ} {K : Set (Euc d)} (hK_ne : K.Nonempty)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (x y : Euc d) :
    ‖convexProj K hK_ne hK_closed hK_conv x - convexProj K hK_ne hK_closed hK_conv y‖ ≤
      ‖x - y‖ := by
  set px := convexProj K hK_ne hK_closed hK_conv x
  set py := convexProj K hK_ne hK_closed hK_conv y
  have h1 := inner_sub_convexProj_le_zero hK_ne hK_closed hK_conv x
    (convexProj_mem hK_ne hK_closed hK_conv y)
  have h2 := inner_sub_convexProj_le_zero hK_ne hK_closed hK_conv y
    (convexProj_mem hK_ne hK_closed hK_conv x)
  have hsum : ⟪x - px, py - px⟫ + ⟪y - py, px - py⟫ =
      ⟪x - y, py - px⟫ + ‖px - py‖ ^ 2 := by
    have hdiff : ⟪x - px, py - px⟫ + ⟪y - py, px - py⟫ =
        ⟪(x - y) + (py - px), py - px⟫ := by
      have hneg : px - py = -(py - px) := by abel
      rw [hneg, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
      congr 1
      abel
    rw [hdiff, inner_add_left, real_inner_self_eq_norm_sq, norm_sub_rev py px]
  have hneg_in : ⟪x - y, px - py⟫ = -⟪x - y, py - px⟫ := by
    rw [show px - py = -(py - px) by abel, inner_neg_right]
  have hsq_le : ‖px - py‖ ^ 2 ≤ ⟪x - y, px - py⟫ := by linarith
  have hcs : ⟪x - y, px - py⟫ ≤ ‖x - y‖ * ‖px - py‖ := real_inner_le_norm (x - y) (px - py)
  nlinarith [norm_nonneg (px - py), norm_nonneg (x - y)]

theorem convexProj_mem_frontier_of_notMem_interior {d : ℕ} {K : Set (Euc d)}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    {x : Euc d} (hx : x ∉ interior K) :
    convexProj K hK_ne hK_closed hK_conv x ∈ frontier K := by
  set p := convexProj K hK_ne hK_closed hK_conv x
  have hpK : p ∈ K := convexProj_mem hK_ne hK_closed hK_conv x
  rw [frontier, hK_closed.closure_eq]
  refine ⟨hpK, fun hp_int ↦ ?_⟩
  by_cases hxp : x = p
  · exact hx (hxp ▸ hp_int)
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp_int)
    have hnorm_pos : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxp)
    let t : ℝ := min (1 / 2) (r / (2 * ‖x - p‖))
    have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
    let w : Euc d := p + t • (x - p)
    have hw_mem : w ∈ K := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht_pos]
      calc t * ‖x - p‖ ≤ (r / (2 * ‖x - p‖)) * ‖x - p‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hnorm_pos.le
        _ = r / 2 := by field_simp [hnorm_pos.ne']
        _ < r := by linarith
    have hle := inner_sub_convexProj_le_zero hK_ne hK_closed hK_conv x hw_mem
    have hsub : w - p = t • (x - p) := add_sub_cancel_left _ _
    rw [hsub, inner_smul_right, real_inner_self_eq_norm_sq] at hle
    have hpos : 0 < t * ‖x - p‖ ^ 2 := by positivity
    linarith

/-! #### 5B. Frontier Identification for $K_\beta$ and Uniform Radial Bi-Lipschitz Bounds -/

section SmoothBodyFrontier

variable {d : ℕ} (P : ConvexPolytope d)

theorem isClosed_smoothBody (hd : 1 ≤ d) {β : ℝ} (hβ : 0 < β) :
    IsClosed (smoothBody P β) := by
  have hset : smoothBody P β = {x : Euc d | lseShiftedPotential P β (x - boundaryCenter P) ≤ 0} :=
    Set.ext (mem_smoothBody_iff P β)
  rw [hset]
  exact isClosed_le ((contDiff_lseShiftedPotential P hd hβ).continuous.comp
    (continuous_id.sub continuous_const)) continuous_const

theorem nonempty_smoothBody (hd : 1 ≤ d) {β : ℝ} (hβ : smoothBetaThreshold P < β) :
    (smoothBody P β).Nonempty :=
  ⟨boundaryCenter P, interior_subset (center_mem_interior_smoothBody P hd hβ)⟩

theorem mem_frontier_smoothBody_iff (hd : 1 ≤ d) {β : ℝ} (hβ : smoothBetaThreshold P < β)
    (x : Euc d) :
    x ∈ frontier (smoothBody P β) ↔
      lseShiftedPotential P β (x - boundaryCenter P) = 0 := by
  have hβ0 : 0 < β := (smoothBetaThreshold_pos P).trans hβ
  have hclosed := isClosed_smoothBody P hd hβ0
  rw [frontier, hclosed.closure_eq]
  constructor
  · rintro ⟨hx_le, hx_nint⟩
    rw [mem_smoothBody_iff] at hx_le
    refine le_antisymm hx_le ?_
    by_contra hlt
    push Not at hlt
    have hopen : IsOpen {z : Euc d | lseShiftedPotential P β (z - boundaryCenter P) < 0} :=
      isOpen_lt ((contDiff_lseShiftedPotential P hd hβ0).continuous.comp
        (continuous_id.sub continuous_const)) continuous_const
    have hsub : {z : Euc d | lseShiftedPotential P β (z - boundaryCenter P) < 0} ⊆
        smoothBody P β :=
      fun z hz ↦ (mem_smoothBody_iff P β z).mpr (le_of_lt hz)
    exact hx_nint (mem_interior.mpr ⟨_, hsub, hopen, hlt⟩)
  · intro hx_eq
    refine ⟨(mem_smoothBody_iff P β x).mpr hx_eq.le, fun hx_int ↦ ?_⟩
    set y := x - boundaryCenter P
    have hge := inner_lseGrad_self_ge_on_levelSet P hd hβ hx_eq
    have hr_in := boundaryInradius_pos P
    have hy_ne : y ≠ 0 := by
      rintro hy0
      rw [hy0, inner_zero_right] at hge
      linarith
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
    let g : ℝ → ℝ := fun t ↦ lseShiftedPotential P β (t • y)
    have hg_deriv : ∀ t : ℝ, HasDerivAt g ⟪lseGrad P β (t • y), y⟫ t := fun t ↦ by
      have hray : HasDerivAt (fun s : ℝ ↦ s • y) y t :=
        ((hasDerivAt_id' t).smul_const y).congr_deriv (one_smul ℝ y)
      exact (hasFDerivAt_lseShiftedPotential P hd hβ0 (t • y)).comp_hasDerivAt t hray
    have hg'_pos : 0 < ⟪lseGrad P β ((1 : ℝ) • y), y⟫ := by
      rw [one_smul]
      linarith
    -- Continuity of `t ↦ ⟪lseGrad P β (t • y), y⟫` at `t = 1` gives strict monotonicity on
    -- `[1, 1 + δ]`.
    have hcont_g' : Continuous fun t : ℝ ↦ ⟪lseGrad P β (t • y), y⟫ :=
      (((contDiff_lseGrad P hd β).continuous.comp
        (continuous_id.smul continuous_const)).inner continuous_const)
    obtain ⟨δ, hδ, hδ_pos⟩ := Metric.mem_nhds_iff.mp
      (hcont_g'.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hg'_pos))
    let τ : ℝ := 1 + min (δ / 2) (r / (2 * (‖y‖ + 1)))
    have hτ_sub : τ - 1 = min (δ / 2) (r / (2 * (‖y‖ + 1))) := add_sub_cancel_left 1 _
    have hτ_gt : 1 < τ := by
      have : 0 < min (δ / 2) (r / (2 * (‖y‖ + 1))) := lt_min (by positivity) (by positivity)
      linarith
    have hstrict : StrictMonoOn g (Icc 1 τ) :=
      strictMonoOn_of_deriv_pos (convex_Icc 1 τ)
        ((contDiff_lseShiftedPotential P hd hβ0).continuous.comp
          (continuous_id.smul continuous_const)).continuousOn
        fun t ht ↦ by
          rw [interior_Icc] at ht
          rw [(hg_deriv t).deriv]
          apply hδ_pos
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
          have h1 : τ - 1 ≤ δ / 2 := hτ_sub.trans_le (min_le_left _ _)
          linarith [ht.2]
    have hg_τ_pos : 0 < g τ := by
      have hg1 : g 1 = 0 := by simpa [g, y] using hx_eq
      rw [← hg1]
      exact hstrict ⟨le_rfl, hτ_gt.le⟩ ⟨hτ_gt.le, le_rfl⟩ hτ_gt
    have hz_ball : boundaryCenter P + τ • y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : (boundaryCenter P + τ • y) - x = (τ - 1) • y := by
        dsimp only [y]
        module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hτ_gt)]
      have h2 : τ - 1 ≤ r / (2 * (‖y‖ + 1)) := hτ_sub.trans_le (min_le_right _ _)
      calc (τ - 1) * ‖y‖ ≤ (r / (2 * (‖y‖ + 1))) * (‖y‖ + 1) :=
            mul_le_mul h2 (by linarith) (norm_nonneg y) (by positivity)
        _ = r / 2 := by field_simp [show (‖y‖ + 1) ≠ 0 by positivity]
        _ < r := by linarith
    have hz_mem := (mem_smoothBody_iff P β _).mp (hball hz_ball)
    rw [add_sub_cancel_left] at hz_mem
    linarith

theorem smoothBoundaryImmersion_mem_frontier (hd : 3 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) (q : SmoothBoundary P hd β hβ) :
    smoothBoundaryImmersion P hd β hβ q ∈ frontier (smoothBody P β) := by
  rw [mem_frontier_smoothBody_iff P (by omega) hβ]
  simpa [smoothBoundaryImmersion, smoothRadialMap] using
    lseShiftedPotential_smoothRadius P (by omega) hβ q.ofWithMetric

theorem smoothBoundaryImmersion_injective (hd : 3 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) :
    Function.Injective (smoothBoundaryImmersion P hd β hβ) := by
  intro q₁ q₂ h
  have hsub : smoothRadius P (by omega) β hβ q₁.ofWithMetric •
      eucSuccEquiv d (by omega) q₁.ofWithMetric.1 =
      smoothRadius P (by omega) β hβ q₂.ofWithMetric •
        eucSuccEquiv d (by omega) q₂.ofWithMetric.1 :=
    add_left_cancel h
  have hn := congrArg norm hsub
  have hr₁ := smoothRadius_pos P (by omega) hβ q₁.ofWithMetric
  have hr₂ := smoothRadius_pos P (by omega) hβ q₂.ofWithMetric
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr₁, abs_of_pos hr₂,
    smoothSphere_norm_eucSuccEquiv, smoothSphere_norm_eucSuccEquiv, mul_one, mul_one] at hn
  rw [hn] at hsub
  have hw := smul_right_injective (Euc d) hr₂.ne' hsub
  have hu : q₁.ofWithMetric = q₂.ofWithMetric :=
    Subtype.ext ((eucSuccEquiv d (by omega)).injective hw)
  exact TauCeti.WithMetric.ofWithMetric_injective hu

theorem lipschitzWith_one_smoothBoundaryImmersion (hd : 3 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) :
    LipschitzWith 1 (smoothBoundaryImmersion P hd β hβ) := by
  intro x y
  refine (TauCeti.Manifold.edist_le_mul_riemannianEDist (I := 𝓡 (d - 1)) (C := 1)
    ((contMDiff_smoothBoundaryImmersion P hd β hβ).of_le (by simp)) one_ne_zero
    (fun p v ↦ ?_) x y).trans_eq rfl
  rw [ENNReal.coe_one, one_mul, ← ofReal_norm, ← ofReal_norm,
    norm_mvfderiv_smoothBoundaryImmersion P hd β hβ p v]

/-- Canonical smooth diffeomorphism $\Psi_\beta : S^{d-1} \to M_\beta$ into `SmoothBoundary`. -/
def smoothBoundaryMap (hd : 3 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β)
    (u : SmoothSphere d) : SmoothBoundary P hd β hβ :=
  TauCeti.WithMetric.toWithMetric (smoothMetric P (by omega) β hβ) u

@[simp]
theorem ofWithMetric_smoothBoundaryMap (hd : 3 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β)
    (u : SmoothSphere d) :
    (smoothBoundaryMap P hd β hβ u).ofWithMetric = u :=
  rfl

theorem smoothBoundaryMap_ofWithMetric (hd : 3 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β)
    (q : SmoothBoundary P hd β hβ) :
    smoothBoundaryMap P hd β hβ q.ofWithMetric = q :=
  rfl

theorem unit_sub_center_mem_smoothSphere (hd : 1 ≤ d) {z : Euc d}
    (hz : z ≠ boundaryCenter P) :
    (eucSuccEquiv d hd).symm (‖z - boundaryCenter P‖⁻¹ • (z - boundaryCenter P)) ∈
      Metric.sphere (0 : Euc ((d - 1) + 1)) 1 := by
  have hne : ‖z - boundaryCenter P‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz)
  rw [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hne]

def defaultSmoothSphere (d : ℕ) (_hd : 1 ≤ d) : SmoothSphere d :=
  ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), by simp⟩

/-- Radial projection from $\mathbb{R}^d$ onto `SmoothBoundary P hd β hβ` (relative to
`boundaryCenter P`). -/
def radialToSmoothBoundary (hd : 3 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β)
    (z : Euc d) : SmoothBoundary P hd β hβ :=
  smoothBoundaryMap P hd β hβ
    (if hz : z ≠ boundaryCenter P then
      ⟨(eucSuccEquiv d (by omega)).symm (‖z - boundaryCenter P‖⁻¹ • (z - boundaryCenter P)),
        unit_sub_center_mem_smoothSphere P (by omega) hz⟩
    else defaultSmoothSphere d (by omega))

theorem smoothBoundaryImmersion_radialToSmoothBoundary_of_mem_frontier (hd : 3 ≤ d)
    {β : ℝ} (hβ : smoothBetaThreshold P < β) {z : Euc d}
    (hz : z ∈ frontier (smoothBody P β)) :
    smoothBoundaryImmersion P hd β hβ (radialToSmoothBoundary P hd β hβ z) = z := by
  have hz_eq := (mem_frontier_smoothBody_iff P (by omega) hβ z).mp hz
  have hzc : z ≠ boundaryCenter P := by
    rintro rfl
    have hmem := center_mem_interior_smoothBody P (by omega) hβ
    exact hz.2 hmem
  have hr_pos : 0 < ‖z - boundaryCenter P‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzc)
  let u : SmoothSphere d :=
    ⟨(eucSuccEquiv d (by omega)).symm (‖z - boundaryCenter P‖⁻¹ • (z - boundaryCenter P)),
      unit_sub_center_mem_smoothSphere P (by omega) hzc⟩
  have hw_eq : eucSuccEquiv d (by omega) u.1 =
      ‖z - boundaryCenter P‖⁻¹ • (z - boundaryCenter P) :=
    LinearIsometryEquiv.apply_symm_apply _ _
  have hsmul : ‖z - boundaryCenter P‖ • eucSuccEquiv d (by omega) u.1 = z - boundaryCenter P := by
    rw [hw_eq, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
  have hr_eq : smoothRadius P (by omega) β hβ u = ‖z - boundaryCenter P‖ := by
    refine (smoothAmbientRadius_eq_of_pos_eq_zero P (by omega) hβ
      (smoothSphere_eucSuccEquiv_ne_zero (by omega) u) hr_pos ?_).symm
    rwa [hsmul]
  unfold radialToSmoothBoundary smoothBoundaryImmersion smoothRadialMap smoothBoundaryMap
  rw [TauCeti.WithMetric.ofWithMetric_toWithMetric, dite_eq_left hzc]
  change boundaryCenter P + smoothRadius P (by omega) β hβ u • eucSuccEquiv d (by omega) u.1 = z
  rw [hr_eq, hsmul, add_sub_cancel]

/-- Implicit differentiation formula for `smoothRadius` on `SmoothSphere d`. -/
theorem mvfderiv_smoothRadius_apply (hd : 1 ≤ d) {β : ℝ} (hβ : smoothBetaThreshold P < β)
    (u : SmoothSphere d) (v : TangentSpace (𝓡 (d - 1)) u) :
    mvfderiv (𝓡 (d - 1)) (smoothRadius P hd β hβ) u v =
      -(smoothRadius P hd β hβ u ^ 2 /
          ⟪lseGrad P β (smoothRadius P hd β hβ u • eucSuccEquiv d hd u.1),
            smoothRadius P hd β hβ u • eucSuccEquiv d hd u.1⟫) *
        ⟪lseGrad P β (smoothRadius P hd β hβ u • eucSuccEquiv d hd u.1),
          eucSuccEquiv d hd
            (mvfderiv (𝓡 (d - 1)) ((↑) : SmoothSphere d → Euc ((d - 1) + 1)) u v)⟫ := by
  have hβ0 : 0 < β := (smoothBetaThreshold_pos P).trans hβ
  set r := smoothRadius P hd β hβ u
  set w := eucSuccEquiv d hd u.1
  set y := r • w
  set g := lseGrad P β y
  have hr_pos : 0 < r := smoothRadius_pos P hd hβ u
  have hzero_fun : (fun q : SmoothSphere d ↦
      lseShiftedPotential P β (smoothRadialMap P hd β hβ q - boundaryCenter P)) =
      fun _ ↦ (0 : ℝ) := by
    funext q
    simpa [smoothRadialMap] using lseShiftedPotential_smoothRadius P hd hβ q
  have hsub_mdiff : MDifferentiableAt (𝓡 (d - 1)) 𝓘(ℝ, Euc d)
      (fun q ↦ smoothRadialMap P hd β hβ q - boundaryCenter P) u :=
    ((contMDiff_smoothRadialMap P hd hβ u).mdifferentiableAt (by simp)).sub mdifferentiableAt_const
  have hchain := TauCeti.mvfderiv_comp_apply_of_differentiableAt
    (g := fun q ↦ smoothRadialMap P hd β hβ q - boundaryCenter P)
    (φ := lseShiftedPotential P β)
    (hasFDerivAt_lseShiftedPotential P hd hβ0
      (smoothRadialMap P hd β hβ u - boundaryCenter P)).differentiableAt hsub_mdiff v
  have hcomp_zero : mvfderiv (𝓡 (d - 1))
      (lseShiftedPotential P β ∘ fun q ↦ smoothRadialMap P hd β hβ q - boundaryCenter P) u v =
      0 := by
    change mvfderiv (𝓡 (d - 1)) (fun q ↦
      lseShiftedPotential P β (smoothRadialMap P hd β hβ q - boundaryCenter P)) u v = 0
    rw [hzero_fun, mvfderiv_const, zero_apply]
  have hy_eq : smoothRadialMap P hd β hβ u - boundaryCenter P = y :=
    add_sub_cancel_left _ _
  rw [hcomp_zero, hy_eq, (hasFDerivAt_lseShiftedPotential P hd hβ0 y).fderiv,
    mvfderiv_fun_sub ((contMDiff_smoothRadialMap P hd hβ u).mdifferentiableAt (by simp))
      mdifferentiableAt_const, mvfderiv_const, sub_zero,
    mvfderiv_smoothRadialMap_apply, innerSL_apply_apply, inner_add_right, inner_smul_right,
    inner_smul_right] at hchain
  -- Note `⟪g, y⟫ = r * ⟪g, w⟫ > 0`:
  have hgy_pos : 0 < ⟪g, y⟫ := by
    have hge := inner_lseGrad_self_ge_on_levelSet P hd hβ
      (lseShiftedPotential_smoothRadius P hd hβ u)
    linarith [boundaryInradius_pos P]
  have hgy_eq : ⟪g, y⟫ = r * ⟪g, w⟫ := inner_smul_right _ _ _
  have hgw_ne : ⟪g, w⟫ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hgy_eq; linarith
  rw [hgy_eq]
  field_simp [hr_pos.ne', hgw_ne]
  nlinarith [hchain]

/-- Uniform $\beta$-independent bound on the spherical differential of `smoothRadius`. -/
theorem abs_mvfderiv_smoothRadius_le (hd : 2 ≤ d) {β : ℝ} (hβ : smoothBetaThreshold P < β)
    (u : SmoothSphere d) (v : TangentSpace (𝓡 (d - 1)) u) :
    |mvfderiv (𝓡 (d - 1)) (smoothRadius P (Nat.one_le_of_lt hd) β hβ) u v| ≤
      (8 * boundaryCircumradius P ^ 2 * (1 + 2 * boundaryCircumradius P) /
        (5 * boundaryInradius P)) * ‖v‖ := by
  have hd1 : 1 ≤ d := Nat.one_le_of_lt hd
  rw [mvfderiv_smoothRadius_apply P hd1 hβ u v]
  set r := smoothRadius P hd1 β hβ u
  set w := eucSuccEquiv d hd1 u.1
  set y := r • w
  set g := lseGrad P β y
  set dw := eucSuccEquiv d hd1
    (mvfderiv (𝓡 (d - 1)) ((↑) : SmoothSphere d → Euc ((d - 1) + 1)) u v)
  have hr_pos : 0 < r := smoothRadius_pos P hd1 hβ u
  have hr_le : r ≤ boundaryCircumradius P :=
    (smoothRadius_mem_Icc_polytopeRadius P hd hβ u).2.trans
      (polytopeRadius_le_boundaryCircumradius P hd1 u)
  have hgy_ge : 5 / 8 * boundaryInradius P ≤ ⟪g, y⟫ :=
    inner_lseGrad_self_ge_on_levelSet P hd1 hβ (lseShiftedPotential_smoothRadius P hd1 hβ u)
  have hr_in : 0 < boundaryInradius P := boundaryInradius_pos P
  have hgy_pos : 0 < ⟪g, y⟫ := by linarith
  have hg_le : ‖g‖ ≤ 1 + 2 * boundaryCircumradius P :=
    norm_lseGrad_le P hd1 ((one_le_smoothBetaThreshold P).trans hβ.le) (by
      dsimp only [y, w]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, smoothSphere_norm_eucSuccEquiv, mul_one]
      linarith [boundaryCircumradius_pos P])
  have hdw_norm : ‖dw‖ = ‖v‖ := by
    rw [norm_eucSuccEquiv, ← TauCeti.norm_tangentSpace_sphere]
  rw [abs_mul, abs_neg, abs_div, abs_of_nonneg (sq_nonneg r), abs_of_pos hgy_pos]
  have hcs : |⟪g, dw⟫| ≤ (1 + 2 * boundaryCircumradius P) * ‖v‖ := by
    calc |⟪g, dw⟫| ≤ ‖g‖ * ‖dw‖ := abs_real_inner_le_norm g dw
      _ = ‖g‖ * ‖v‖ := by rw [hdw_norm]
      _ ≤ (1 + 2 * boundaryCircumradius P) * ‖v‖ :=
          mul_le_mul_of_nonneg_right hg_le (norm_nonneg v)
  have hquot : r ^ 2 / ⟪g, y⟫ ≤
      boundaryCircumradius P ^ 2 / (5 / 8 * boundaryInradius P) := by
    calc r ^ 2 / ⟪g, y⟫ ≤ boundaryCircumradius P ^ 2 / ⟪g, y⟫ :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hr_pos.le hr_le 2) hgy_pos.le
      _ ≤ boundaryCircumradius P ^ 2 / (5 / 8 * boundaryInradius P) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hgy_ge
  calc (r ^ 2 / ⟪g, y⟫) * |⟪g, dw⟫|
      ≤ (boundaryCircumradius P ^ 2 / (5 / 8 * boundaryInradius P)) *
          ((1 + 2 * boundaryCircumradius P) * ‖v‖) :=
        mul_le_mul hquot hcs (abs_nonneg _) (by positivity)
    _ = (8 * boundaryCircumradius P ^ 2 * (1 + 2 * boundaryCircumradius P) /
          (5 * boundaryInradius P)) * ‖v‖ := by
        field_simp [hr_in.ne']

/-- Explicit $\beta$-independent tangent stretch factor of `smoothRadialMap` on `SmoothSphere d`.
-/
def smoothRadialDerivBound : ℝ :=
  8 * boundaryCircumradius P ^ 2 * (1 + 2 * boundaryCircumradius P) /
      (5 * boundaryInradius P) +
    boundaryCircumradius P

theorem smoothRadialDerivBound_pos : 0 < smoothRadialDerivBound P := by
  unfold smoothRadialDerivBound
  have := boundaryInradius_pos P
  have := boundaryCircumradius_pos P
  positivity

theorem norm_mvfderiv_smoothRadialMap_le (hd : 2 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) (u : SmoothSphere d) (v : TangentSpace (𝓡 (d - 1)) u) :
    ‖mvfderiv (𝓡 (d - 1)) (smoothRadialMap P (Nat.one_le_of_lt hd) β hβ) u v‖ ≤
      smoothRadialDerivBound P * ‖v‖ := by
  have hd1 : 1 ≤ d := Nat.one_le_of_lt hd
  have hsq := norm_sq_mvfderiv_smoothRadialMap P hd1 hβ u v
  have habs := abs_mvfderiv_smoothRadius_le P hd hβ u v
  have hr_pos := smoothRadius_pos P hd1 hβ u
  have hr_le : smoothRadius P hd1 β hβ u ≤ boundaryCircumradius P :=
    (smoothRadius_mem_Icc_polytopeRadius P hd hβ u).2.trans
      (polytopeRadius_le_boundaryCircumradius P hd1 u)
  set A := 8 * boundaryCircumradius P ^ 2 * (1 + 2 * boundaryCircumradius P) /
    (5 * boundaryInradius P)
  have hA_pos : 0 < A := by
    dsimp only [A]
    have := boundaryInradius_pos P
    have := boundaryCircumradius_pos P
    positivity
  have h1 : (mvfderiv (𝓡 (d - 1)) (smoothRadius P hd1 β hβ) u v) ^ 2 ≤ (A * ‖v‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have h2 : (smoothRadius P hd1 β hβ u) ^ 2 * ‖v‖ ^ 2 ≤
      (boundaryCircumradius P * ‖v‖) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr_pos.le hr_le 2) (sq_nonneg _)
  have hsum_sq : ‖mvfderiv (𝓡 (d - 1)) (smoothRadialMap P hd1 β hβ) u v‖ ^ 2 ≤
      (smoothRadialDerivBound P * ‖v‖) ^ 2 := by
    rw [hsq]
    change _ ≤ ((A + boundaryCircumradius P) * ‖v‖) ^ 2
    have hcross : 0 ≤ 2 * A * boundaryCircumradius P * ‖v‖ ^ 2 := by
      have := boundaryCircumradius_pos P
      positivity
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (smoothRadialDerivBound_pos P).le (norm_nonneg v))).mp hsum_sq

/-- Short normalized-chord curve on `SmoothSphere d` for pairs with chordal distance $\le 1$,
giving a $\beta$-independent intrinsic distance bound on `SmoothBoundary P hd β hβ`. -/
private theorem dist_toWithMetric_le_of_norm_sub_le_one (hd : 3 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) {u v : SmoothSphere d} (huv : ‖u.1 - v.1‖ ≤ 1) :
    dist (smoothBoundaryMap P hd β hβ u) (smoothBoundaryMap P hd β hβ v) ≤
      4 * smoothRadialDerivBound P * ‖u.1 - v.1‖ := by
  let E := Euc ((d - 1) + 1)
  let γ₀ : ℝ → E := fun t ↦ (1 - t) • u.1 + t • v.1
  have hu_norm : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
  have hv_norm : ‖v.1‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hγ₀_sq (t : ℝ) : ‖γ₀ t‖ ^ 2 = 1 - t * (1 - t) * ‖u.1 - v.1‖ ^ 2 := by
    have hinner : 2 * ⟪u.1, v.1⟫ = 2 - ‖u.1 - v.1‖ ^ 2 := by
      rw [norm_sub_sq_real, hu_norm, hv_norm]
      ring
    dsimp only [γ₀]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, hu_norm, hv_norm, real_inner_smul_left, inner_smul_right]
    nlinarith
  let U_t : Set ℝ := {t : ℝ | (1 / 4 : ℝ) < ‖γ₀ t‖ ^ 2}
  have hU_open : IsOpen U_t := isOpen_lt continuous_const
    (((continuous_const.sub continuous_id).smul continuous_const |>.add
      (continuous_id.smul continuous_const)).norm.pow 2)
  have hIcc_sub : Icc (0 : ℝ) 1 ⊆ U_t := by
    intro t ht
    show (1 / 4 : ℝ) < ‖γ₀ t‖ ^ 2
    rw [hγ₀_sq t]
    have ht_prod : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hsq_le : ‖u.1 - v.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (u.1 - v.1)]
    have hprod_le : t * (1 - t) * ‖u.1 - v.1‖ ^ 2 ≤ 1 / 4 := by
      calc t * (1 - t) * ‖u.1 - v.1‖ ^ 2
          ≤ t * (1 - t) * 1 :=
            mul_le_mul_of_nonneg_left hsq_le (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))
        _ ≤ 1 / 4 := by linarith
    linarith
  let σ_euc : ℝ → E := fun t ↦ ‖γ₀ t‖⁻¹ • γ₀ t
  have hσ_mem (t : ℝ) (ht : t ∈ U_t) : σ_euc t ∈ Metric.sphere (0 : E) 1 := by
    have hpos : 0 < ‖γ₀ t‖ := by
      have : (1 / 4 : ℝ) < ‖γ₀ t‖ ^ 2 := ht
      nlinarith [norm_nonneg (γ₀ t)]
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ hpos.ne']
  let σ_sph : ℝ → SmoothSphere d := fun t ↦
    if ht : t ∈ U_t then ⟨σ_euc t, hσ_mem t ht⟩ else u
  let γ : ℝ → SmoothBoundary P hd β hβ := fun t ↦ smoothBoundaryMap P hd β hβ (σ_sph t)
  have hγ0 : γ 0 = smoothBoundaryMap P hd β hβ u := by
    have h0 : (0 : ℝ) ∈ U_t := hIcc_sub ⟨le_rfl, zero_le_one⟩
    have hγ₀0 : γ₀ 0 = u.1 := by simp [γ₀]
    apply TauCeti.WithMetric.ofWithMetric_injective
    rw [ofWithMetric_smoothBoundaryMap, ofWithMetric_smoothBoundaryMap]
    apply Subtype.ext
    simp [σ_sph, dite_eq_left h0, σ_euc, hγ₀0, hu_norm]
  have hγ1 : γ 1 = smoothBoundaryMap P hd β hβ v := by
    have h1 : (1 : ℝ) ∈ U_t := hIcc_sub ⟨zero_le_one, le_rfl⟩
    have hγ₀1 : γ₀ 1 = v.1 := by simp [γ₀]
    apply TauCeti.WithMetric.ofWithMetric_injective
    rw [ofWithMetric_smoothBoundaryMap, ofWithMetric_smoothBoundaryMap]
    apply Subtype.ext
    simp [σ_sph, dite_eq_left h1, σ_euc, hγ₀1, hv_norm]
  have hγ_c1_and_vel : ∀ t ∈ Icc (0 : ℝ) 1,
      ContMDiffAt 𝓘(ℝ) (𝓡 (d - 1)) 1 γ t ∧
        ‖mfderiv 𝓘(ℝ) (𝓡 (d - 1)) γ t (1 : ℝ)‖ ≤
          4 * smoothRadialDerivBound P * ‖u.1 - v.1‖ := by
    intro t ht
    have htU : t ∈ U_t := hIcc_sub ht
    have hnorm_gt : (1 / 2 : ℝ) < ‖γ₀ t‖ := by
      have : (1 / 2 : ℝ) ^ 2 < ‖γ₀ t‖ ^ 2 := by
        have hlt : (1 / 4 : ℝ) < ‖γ₀ t‖ ^ 2 := htU
        linarith
      nlinarith [norm_nonneg (γ₀ t)]
    have hγ₀_ne : γ₀ t ≠ 0 := norm_pos_iff.mp (by linarith)
    have hγ₀_smooth : ContDiff ℝ ∞ γ₀ :=
      ((contDiff_const.sub contDiff_id).smul contDiff_const).add
        (contDiff_id.smul contDiff_const)
    have hnorm_smooth : ContDiffAt ℝ ∞ (fun s ↦ ‖γ₀ s‖) t :=
      (contDiffAt_norm ℝ hγ₀_ne).comp t hγ₀_smooth.contDiffAt
    have hσ_euc_smooth : ContDiffAt ℝ ∞ σ_euc t :=
      ((contDiffAt_inv ℝ (by linarith : ‖γ₀ t‖ ≠ 0)).comp t hnorm_smooth).smul
        hγ₀_smooth.contDiffAt
    let q₀ : SmoothSphere d := ⟨σ_euc t, hσ_mem t htU⟩
    let V_euc : Set E := {z : E | ⟪-q₀.1, z⟫ < 1 / 2}
    have hV_open : IsOpen V_euc := isOpen_lt (continuous_const.inner continuous_id) continuous_const
    have hq₀_V : (q₀ : E) ∈ V_euc := by
      show ⟪-q₀.1, q₀.1⟫ < 1 / 2
      rw [inner_neg_left, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp q₀.2]
      norm_num
    have hU_mem : U_t ∈ 𝓝 t := hU_open.mem_nhds htU
    let U_iso := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) (d - 1)
      (ne_zero_of_mem_unit_sphere (-q₀))).repr
    let chart_amb : E → Euc (d - 1) := fun z ↦
      U_iso ((2 / (1 - ⟪(-q₀ : E), z⟫)) • (ℝ ∙ (-q₀ : E))ᗮ.orthogonalProjectionOnto z)
    have hdenom_ne : 1 - ⟪(-q₀ : E), σ_euc t⟫ ≠ 0 := by
      have : ⟪(-q₀ : E), σ_euc t⟫ < 1 / 2 := hq₀_V
      linarith
    have hchart_amb_smooth : ContDiffAt ℝ ∞ chart_amb (σ_euc t) := by
      refine U_iso.toContinuousLinearEquiv.contDiff.contDiffAt.comp (σ_euc t) ?_
      refine (contDiffAt_const.div
        (contDiffAt_const.sub (contDiffAt_const.inner ℝ contDiffAt_id)) hdenom_ne).smul ?_
      exact (ℝ ∙ (-q₀ : E))ᗮ.orthogonalProjectionOnto.contDiff.contDiffAt
    have hcoord_smooth : ContMDiffAt 𝓘(ℝ) (𝓡 (d - 1)) ∞
        (fun s ↦ (chartAt (Euc (d - 1)) q₀).symm (chart_amb (σ_euc s))) t :=
      (((TauCeti.isSmoothEmbedding_stereographic'_symm (-q₀)).contMDiff :
          ContMDiff (𝓡 (d - 1)) (𝓡 (d - 1)) ∞ (stereographic' (d - 1) (-q₀)).symm).contMDiffAt).comp
        t (contMDiffAt_iff_contDiffAt.mpr (hchart_amb_smooth.comp t hσ_euc_smooth))
    have hσ_ev : σ_sph =ᶠ[𝓝 t]
        fun s ↦ (chartAt (Euc (d - 1)) q₀).symm (chart_amb (σ_euc s)) := by
      have hpreV : σ_euc ⁻¹' V_euc ∈ 𝓝 t :=
        hσ_euc_smooth.continuousAt.preimage_mem_nhds (hV_open.mem_nhds hq₀_V)
      filter_upwards [hU_mem, hpreV] with s hsU hsV
      have hne_neg : (⟨σ_euc s, hσ_mem s hsU⟩ : SmoothSphere d) ≠ -q₀ := by
        intro heq
        have hin : ⟪(-q₀ : E), σ_euc s⟫ < 1 / 2 := hsV
        have heq_euc : σ_euc s = (-q₀ : E) := congrArg Subtype.val heq
        rw [heq_euc, real_inner_self_eq_norm_sq, norm_neg,
          mem_sphere_zero_iff_norm.mp q₀.2] at hin
        norm_num at hin
      have hsrc : (⟨σ_euc s, hσ_mem s hsU⟩ : SmoothSphere d) ∈
          (chartAt (Euc (d - 1)) q₀).source := by
        change (⟨σ_euc s, hσ_mem s hsU⟩ : SmoothSphere d) ∈
          (stereographic' (d - 1) (-q₀)).source
        simpa using hne_neg
      have hchart_eq : chartAt (Euc (d - 1)) q₀ ⟨σ_euc s, hσ_mem s hsU⟩ = chart_amb (σ_euc s) :=
        rfl
      rw [← hchart_eq, (chartAt (Euc (d - 1)) q₀).left_inv hsrc]
      simp [σ_sph, dite_eq_left hsU]
    have hσ_cmdiff : ContMDiffAt 𝓘(ℝ) (𝓡 (d - 1)) ∞ σ_sph t :=
      hcoord_smooth.congr_of_eventuallyEq hσ_ev
    have hγ_cmdiff : ContMDiffAt 𝓘(ℝ) (𝓡 (d - 1)) ∞ γ t :=
      TauCeti.WithMetric.contMDiff_toWithMetric.contMDiffAt.comp t hσ_cmdiff
    refine ⟨hγ_cmdiff.of_le (by simp), ?_⟩
    let v_sph : TangentSpace (𝓡 (d - 1)) (σ_sph t) :=
      mfderiv 𝓘(ℝ) (𝓡 (d - 1)) σ_sph t (1 : ℝ)
    have hv_eq : mfderiv (𝓡 (d - 1)) (𝓡 (d - 1))
        (TauCeti.WithMetric.ofWithMetric : SmoothBoundary P hd β hβ → SmoothSphere d) (γ t)
        (mfderiv 𝓘(ℝ) (𝓡 (d - 1)) γ t (1 : ℝ)) = v_sph := by
      have hof_md : MDifferentiableAt (𝓡 (d - 1)) (𝓡 (d - 1))
          (TauCeti.WithMetric.ofWithMetric : SmoothBoundary P hd β hβ → SmoothSphere d) (γ t) :=
        (TauCeti.WithMetric.contMDiff_ofWithMetric (I := 𝓡 (d - 1))
          (g := smoothMetric P (by omega) β hβ) (k := 1)).mdifferentiable one_ne_zero (γ t)
      have hγ_md : MDifferentiableAt 𝓘(ℝ) (𝓡 (d - 1)) γ t :=
        ((hγ_cmdiff.of_le (by simp)).mdifferentiableAt one_ne_zero)
      have := mfderiv_comp (I := 𝓘(ℝ)) (I' := 𝓡 (d - 1)) (I'' := 𝓡 (d - 1)) t hof_md hγ_md
      exact (DFunLike.congr_fun this (1 : ℝ)).symm
    have hnorm_γ_le : ‖mfderiv 𝓘(ℝ) (𝓡 (d - 1)) γ t (1 : ℝ)‖ ≤
        smoothRadialDerivBound P * ‖v_sph‖ := by
      set w_tan := mfderiv 𝓘(ℝ) (𝓡 (d - 1)) γ t (1 : ℝ)
      have hinner_eq : ‖w_tan‖ ^ 2 =
          ‖mvfderiv (𝓡 (d - 1)) (smoothRadialMap P (by omega) β hβ) (σ_sph t) v_sph‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, TauCeti.WithMetric.inner_def]
        change (smoothMetric P (by omega) β hβ).inner (σ_sph t)
          (mfderiv (𝓡 (d - 1)) (𝓡 (d - 1)) TauCeti.WithMetric.ofWithMetric (γ t) w_tan)
          (mfderiv (𝓡 (d - 1)) (𝓡 (d - 1)) TauCeti.WithMetric.ofWithMetric (γ t) w_tan) = _
        rw [hv_eq, smoothMetric_inner, ← real_inner_self_eq_norm_sq]
      have hsq_le : ‖w_tan‖ ^ 2 ≤ (smoothRadialDerivBound P * ‖v_sph‖) ^ 2 := by
        rw [hinner_eq]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_mvfderiv_smoothRadialMap_le P (by omega) hβ (σ_sph t) v_sph) 2
      exact (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg (smoothRadialDerivBound_pos P).le (norm_nonneg v_sph))).mp hsq_le
    have hv_sph_norm : ‖v_sph‖ = ‖deriv σ_euc t‖ := by
      rw [TauCeti.norm_tangentSpace_sphere]
      have hcoe_ev : (((↑) : SmoothSphere d → E) ∘ σ_sph) =ᶠ[𝓝 t] σ_euc := by
        filter_upwards [hU_mem] with s hsU
        dsimp only [Function.comp_apply, σ_sph]
        rw [dite_eq_left hsU]
      have hσ_md : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 (d - 1)) σ_sph t :=
        (hσ_cmdiff.of_le (by simp)).mdifferentiableAt one_ne_zero
      have hder_comp := TauCeti.Manifold.hasDerivAt_comp_curve
        ((contMDiff_coe_sphere (m := 1) (σ_sph t)).mdifferentiableAt one_ne_zero)
        (TauCeti.Manifold.hasMFDerivAt_curveVelocity hσ_md)
      have hder_euc := (hder_comp.congr_of_eventuallyEq hcoe_ev.symm).deriv
      rw [TauCeti.Manifold.curveVelocity_apply] at hder_euc
      exact congrArg norm hder_euc.symm
    have hγ₀_deriv : HasDerivAt γ₀ (v.1 - u.1) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • u.1) ((-1 : ℝ) • u.1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).smul_const u.1 |>.congr_deriv
          (by simp)
      have h2 : HasDerivAt (fun s : ℝ ↦ s • v.1) ((1 : ℝ) • v.1) t :=
        (hasDerivAt_id' t).smul_const v.1
      exact (h1.add h2).congr_deriv (by module)
    have hnorm_sq_deriv : HasDerivAt (fun s ↦ ‖γ₀ s‖ ^ 2) (2 * ⟪γ₀ t, v.1 - u.1⟫) t := by
      have h := (hasStrictFDerivAt_norm_sq (γ₀ t)).hasFDerivAt.comp_hasDerivAt t hγ₀_deriv
      exact h.congr_deriv (by simp [innerSL_apply_apply])
    have hnorm_deriv : HasDerivAt (fun s ↦ ‖γ₀ s‖) (‖γ₀ t‖⁻¹ * ⟪γ₀ t, v.1 - u.1⟫) t := by
      have hsq_pos : ‖γ₀ t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
      have hsqrt := (Real.hasDerivAt_sqrt hsq_pos).comp t hnorm_sq_deriv
      refine (hsqrt.congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ (Real.sqrt_sq (norm_nonneg (γ₀ s))).symm)).congr_deriv ?_
      rw [Real.sqrt_sq (norm_nonneg (γ₀ t))]
      field_simp [show ‖γ₀ t‖ ≠ 0 by linarith]
    have hinv_deriv : HasDerivAt (fun s ↦ ‖γ₀ s‖⁻¹)
        (-(‖γ₀ t‖ ^ 2)⁻¹ * (‖γ₀ t‖⁻¹ * ⟪γ₀ t, v.1 - u.1⟫)) t :=
      (hasDerivAt_inv (by linarith : ‖γ₀ t‖ ≠ 0)).comp t hnorm_deriv
    have hσ_deriv : HasDerivAt σ_euc
        ((-(‖γ₀ t‖ ^ 2)⁻¹ * (‖γ₀ t‖⁻¹ * ⟪γ₀ t, v.1 - u.1⟫)) • γ₀ t +
          ‖γ₀ t‖⁻¹ • (v.1 - u.1)) t :=
      (hinv_deriv.smul hγ₀_deriv).congr_deriv (add_comm _ _)
    have hderiv_le : ‖deriv σ_euc t‖ ≤ 4 * ‖u.1 - v.1‖ := by
      rw [hσ_deriv.deriv]
      have hn_pos : (0 : ℝ) < ‖γ₀ t‖ := by linarith
      have hinv_le : ‖γ₀ t‖⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
        norm_num
        exact hnorm_gt.le
      have hcs : |⟪γ₀ t, v.1 - u.1⟫| ≤ ‖γ₀ t‖ * ‖u.1 - v.1‖ := by
        rw [norm_sub_rev u.1 v.1]
        exact abs_real_inner_le_norm _ _
      calc ‖(-(‖γ₀ t‖ ^ 2)⁻¹ * (‖γ₀ t‖⁻¹ * ⟪γ₀ t, v.1 - u.1⟫)) • γ₀ t +
              ‖γ₀ t‖⁻¹ • (v.1 - u.1)‖
          ≤ ‖(-(‖γ₀ t‖ ^ 2)⁻¹ * (‖γ₀ t‖⁻¹ * ⟪γ₀ t, v.1 - u.1⟫)) • γ₀ t‖ +
              ‖‖γ₀ t‖⁻¹ • (v.1 - u.1)‖ := norm_add_le _ _
        _ = (‖γ₀ t‖ ^ 2)⁻¹ * ‖γ₀ t‖⁻¹ * |⟪γ₀ t, v.1 - u.1⟫| * ‖γ₀ t‖ +
              ‖γ₀ t‖⁻¹ * ‖u.1 - v.1‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg,
              abs_inv, abs_of_pos (sq_pos_of_pos hn_pos), abs_mul, abs_inv, abs_of_pos hn_pos,
              norm_sub_rev u.1 v.1]
            ring
        _ ≤ (‖γ₀ t‖ ^ 2)⁻¹ * ‖γ₀ t‖⁻¹ * (‖γ₀ t‖ * ‖u.1 - v.1‖) * ‖γ₀ t‖ +
              ‖γ₀ t‖⁻¹ * ‖u.1 - v.1‖ := by
            gcongr
        _ = 2 * ‖γ₀ t‖⁻¹ * ‖u.1 - v.1‖ := by
            field_simp [hn_pos.ne']
            ring
        _ ≤ 2 * 2 * ‖u.1 - v.1‖ := by gcongr
        _ = 4 * ‖u.1 - v.1‖ := by ring
    calc ‖mfderiv 𝓘(ℝ) (𝓡 (d - 1)) γ t (1 : ℝ)‖
        ≤ smoothRadialDerivBound P * ‖v_sph‖ := hnorm_γ_le
      _ = smoothRadialDerivBound P * ‖deriv σ_euc t‖ := by rw [hv_sph_norm]
      _ ≤ smoothRadialDerivBound P * (4 * ‖u.1 - v.1‖) :=
          mul_le_mul_of_nonneg_left hderiv_le (smoothRadialDerivBound_pos P).le
      _ = 4 * smoothRadialDerivBound P * ‖u.1 - v.1‖ := by ring
  have hγ_cmdiff_on : ContMDiffOn 𝓘(ℝ) (𝓡 (d - 1)) 1 γ (Icc 0 1) := fun t ht ↦
    (hγ_c1_and_vel t ht).1.contMDiffWithinAt
  set C := 4 * smoothRadialDerivBound P * ‖u.1 - v.1‖
  have hC_nn : 0 ≤ C := by
    dsimp only [C]
    exact mul_nonneg (mul_nonneg (by norm_num) (smoothRadialDerivBound_pos P).le) (norm_nonneg _)
  have hed : edist (γ 0) (γ 1) ≤ ENNReal.ofReal C := by
    calc edist (γ 0) (γ 1)
        ≤ Manifold.pathELength (𝓡 (d - 1)) γ 0 1 :=
          Manifold.riemannianEDist_le_pathELength hγ_cmdiff_on rfl rfl zero_le_one
      _ = ∫⁻ t in Ioo 0 1, ‖mfderiv 𝓘(ℝ) (𝓡 (d - 1)) γ t (1 : ℝ)‖ₑ :=
          Manifold.pathELength_eq_lintegral_mfderiv_Ioo (I := 𝓡 (d - 1))
      _ ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal C := by
          refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hγ_c1_and_vel t (Ioo_subset_Icc_self ht)).2
      _ = ENNReal.ofReal C := by simp
  rw [← hγ0, ← hγ1, dist_edist]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq (ENNReal.toReal_ofReal hC_nn)

/-- Global $\beta$-independent spherical chordal Lipschitz bound for `smoothBoundaryMap` on
`SmoothSphere d` (`3 ≤ d`). -/
theorem dist_toWithMetric_smoothMetric_le_mul_norm_sub (hd : 3 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) (u v : SmoothSphere d) :
    dist (smoothBoundaryMap P hd β hβ u) (smoothBoundaryMap P hd β hβ v) ≤
      16 * smoothRadialDerivBound P * ‖u.1 - v.1‖ := by
  by_cases huv : ‖u.1 - v.1‖ ≤ 1
  · refine (dist_toWithMetric_le_of_norm_sub_le_one P hd hβ huv).trans ?_
    have hB := (smoothRadialDerivBound_pos P).le
    have hn := norm_nonneg (u.1 - v.1)
    nlinarith
  · push Not at huv
    classical
    let s_fin : Finset (Euc ((d - 1) + 1)) := {u.1, v.1}
    let S : Submodule ℝ (Euc ((d - 1) + 1)) := Submodule.span ℝ (s_fin : Set _)
    have hS_le : Module.finrank ℝ S ≤ 2 :=
      (finrank_span_finset_le_card s_fin).trans (Finset.card_insert_le _ _)
    have hdim_tot := S.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at hdim_tot
    have horth_pos : 0 < Module.finrank ℝ Sᗮ := by omega
    have : Nontrivial Sᗮ := Module.nontrivial_of_finrank_pos horth_pos
    obtain ⟨w₀, hw₀_ne⟩ := exists_ne (0 : Sᗮ)
    have hw₀_val_ne : (w₀ : Euc ((d - 1) + 1)) ≠ 0 := Subtype.coe_ne_coe.mpr hw₀_ne
    have hw₀_pos : 0 < ‖(w₀ : Euc ((d - 1) + 1))‖ := norm_pos_iff.mpr hw₀_val_ne
    let w_val : Euc ((d - 1) + 1) := ‖(w₀ : Euc ((d - 1) + 1))‖⁻¹ • (w₀ : Euc ((d - 1) + 1))
    have hw_norm : ‖w_val‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hw₀_pos.ne']
    let w : SmoothSphere d := ⟨w_val, mem_sphere_zero_iff_norm.mpr hw_norm⟩
    have huw : ⟪u.1, w.1⟫ = 0 := by
      have huS : u.1 ∈ S := Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
      have hwS : w.1 ∈ Sᗮ := Sᗮ.smul_mem _ w₀.2
      rw [real_inner_comm]
      exact (S.mem_orthogonal' w.1).mp hwS u.1 huS
    have hvw : ⟪w.1, v.1⟫ = 0 := by
      have hvS : v.1 ∈ S := Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hwS : w.1 ∈ Sᗮ := Sᗮ.smul_mem _ w₀.2
      exact (S.mem_orthogonal' w.1).mp hwS v.1 hvS
    have horth_step : ∀ a b : SmoothSphere d, ⟪a.1, b.1⟫ = 0 →
        dist (smoothBoundaryMap P hd β hβ a) (smoothBoundaryMap P hd β hβ b) ≤
          8 * smoothRadialDerivBound P := by
      intro a b hab
      have ha_n : ‖a.1‖ = 1 := mem_sphere_zero_iff_norm.mp a.2
      have hb_n : ‖b.1‖ = 1 := mem_sphere_zero_iff_norm.mp b.2
      let m_val := (Real.sqrt 2)⁻¹ • (a.1 + b.1)
      have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hm_sq : ‖m_val‖ ^ 2 = 1 := by
        dsimp only [m_val]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsqrt2_pos, mul_pow, inv_pow,
          Real.sq_sqrt (by norm_num), norm_add_sq_real, ha_n, hb_n, hab]
        norm_num
      have hm_n : ‖m_val‖ = 1 :=
        (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hm_sq.trans (one_pow 2).symm)
      let m : SmoothSphere d := ⟨m_val, mem_sphere_zero_iff_norm.mpr hm_n⟩
      have ham_le : ‖a.1 - m.1‖ ≤ 1 := by
        have hsq : ‖a.1 - m.1‖ ^ 2 ≤ 1 ^ 2 := by
          rw [norm_sub_sq_real, ha_n, hm_n]
          have hin : ⟪a.1, m.1⟫ = (Real.sqrt 2)⁻¹ := by
            dsimp only [m, m_val]
            rw [inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, ha_n, hab]
            ring
          rw [hin]
          have : 1 ≤ 2 * (Real.sqrt 2)⁻¹ := by
            rw [le_mul_inv_iff₀ hsqrt2_pos, one_mul]
            nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
          linarith
        exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq
      have hmb_le : ‖m.1 - b.1‖ ≤ 1 := by
        have hsq : ‖m.1 - b.1‖ ^ 2 ≤ 1 ^ 2 := by
          rw [norm_sub_sq_real, hm_n, hb_n]
          have hin : ⟪m.1, b.1⟫ = (Real.sqrt 2)⁻¹ := by
            dsimp only [m, m_val]
            rw [real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hb_n, hab]
            ring
          rw [hin]
          have : 1 ≤ 2 * (Real.sqrt 2)⁻¹ := by
            rw [le_mul_inv_iff₀ hsqrt2_pos, one_mul]
            nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
          linarith
        exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq
      have hd1 := dist_toWithMetric_le_of_norm_sub_le_one P hd hβ ham_le
      have hd2 := dist_toWithMetric_le_of_norm_sub_le_one P hd hβ hmb_le
      have hB := (smoothRadialDerivBound_pos P).le
      calc dist (smoothBoundaryMap P hd β hβ a) (smoothBoundaryMap P hd β hβ b)
          ≤ dist (smoothBoundaryMap P hd β hβ a) (smoothBoundaryMap P hd β hβ m) +
            dist (smoothBoundaryMap P hd β hβ m) (smoothBoundaryMap P hd β hβ b) :=
            dist_triangle _ _ _
        _ ≤ 4 * smoothRadialDerivBound P * ‖a.1 - m.1‖ +
            4 * smoothRadialDerivBound P * ‖m.1 - b.1‖ := add_le_add hd1 hd2
        _ ≤ 4 * smoothRadialDerivBound P * 1 + 4 * smoothRadialDerivBound P * 1 := by gcongr
        _ = 8 * smoothRadialDerivBound P := by ring
    have hB := (smoothRadialDerivBound_pos P).le
    calc dist (smoothBoundaryMap P hd β hβ u) (smoothBoundaryMap P hd β hβ v)
        ≤ dist (smoothBoundaryMap P hd β hβ u) (smoothBoundaryMap P hd β hβ w) +
          dist (smoothBoundaryMap P hd β hβ w) (smoothBoundaryMap P hd β hβ v) :=
          dist_triangle _ _ _
      _ ≤ 8 * smoothRadialDerivBound P + 8 * smoothRadialDerivBound P :=
          add_le_add (horth_step u w huw) (horth_step w v hvw)
      _ = 16 * smoothRadialDerivBound P * 1 := by ring
      _ ≤ 16 * smoothRadialDerivBound P * ‖u.1 - v.1‖ :=
          mul_le_mul_of_nonneg_left huv.le (by positivity)

/-- Explicit $\beta$-independent ambient-chordal-to-intrinsic Lipschitz constant on
`SmoothBoundary P hd β hβ`. -/
def smoothChordalLipschitzConst : ℝ :=
  64 * smoothRadialDerivBound P / boundaryInradius P

theorem smoothChordalLipschitzConst_pos : 0 < smoothChordalLipschitzConst P := by
  unfold smoothChordalLipschitzConst
  have := smoothRadialDerivBound_pos P
  have := boundaryInradius_pos P
  positivity

/-- Uniform $\beta$-independent bi-Lipschitz upper bound:
$d_{M_\beta}(q_1, q_2) \le C_{\mathrm{smooth}}(P)\,\|f_\beta(q_1) - f_\beta(q_2)\|_2$. -/
theorem dist_smoothBoundary_le_chordalLipschitzConst_mul_norm (hd : 3 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) (q₁ q₂ : SmoothBoundary P hd β hβ) :
    dist q₁ q₂ ≤
      smoothChordalLipschitzConst P *
        ‖smoothBoundaryImmersion P hd β hβ q₁ - smoothBoundaryImmersion P hd β hβ q₂‖ := by
  let u₁ := q₁.ofWithMetric
  let u₂ := q₂.ofWithMetric
  set y₁ := smoothBoundaryImmersion P hd β hβ q₁ - boundaryCenter P
  set y₂ := smoothBoundaryImmersion P hd β hβ q₂ - boundaryCenter P
  have hy₁_eq : y₁ = smoothRadius P (by omega) β hβ u₁ • eucSuccEquiv d (by omega) u₁.1 :=
    add_sub_cancel_left _ _
  have hy₂_eq : y₂ = smoothRadius P (by omega) β hβ u₂ • eucSuccEquiv d (by omega) u₂.1 :=
    add_sub_cancel_left _ _
  have hr₁_pos := smoothRadius_pos P (by omega) hβ u₁
  have hr₂_pos := smoothRadius_pos P (by omega) hβ u₂
  have hy₁_norm : ‖y₁‖ = smoothRadius P (by omega) β hβ u₁ := by
    rw [hy₁_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hr₁_pos, smoothSphere_norm_eucSuccEquiv,
      mul_one]
  have hy₂_norm : ‖y₂‖ = smoothRadius P (by omega) β hβ u₂ := by
    rw [hy₂_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hr₂_pos, smoothSphere_norm_eucSuccEquiv,
      mul_one]
  have hr_in := boundaryInradius_pos P
  have hy₁_ge : boundaryInradius P / 2 ≤ ‖y₁‖ :=
    hy₁_norm ▸ boundaryInradius_div_two_le_smoothRadius P (by omega) hβ u₁
  have hy₂_ge : boundaryInradius P / 2 ≤ ‖y₂‖ :=
    hy₂_norm ▸ boundaryInradius_div_two_le_smoothRadius P (by omega) hβ u₂
  -- Bound `‖u₁.1 - u₂.1‖ ≤ (4 / r_in) * ‖y₁ - y₂‖`:
  have hu_sub : ‖u₁.1 - u₂.1‖ ≤ 4 / boundaryInradius P * ‖y₁ - y₂‖ := by
    rw [← norm_eucSuccEquiv (by omega : 1 ≤ d), map_sub]
    have hw₁ : eucSuccEquiv d (by omega) u₁.1 = ‖y₁‖⁻¹ • y₁ := by
      rw [hy₁_norm, hy₁_eq, smul_smul, inv_mul_cancel₀ hr₁_pos.ne', one_smul]
    have hw₂ : eucSuccEquiv d (by omega) u₂.1 = ‖y₂‖⁻¹ • y₂ := by
      rw [hy₂_norm, hy₂_eq, smul_smul, inv_mul_cancel₀ hr₂_pos.ne', one_smul]
    rw [hw₁, hw₂]
    have hsplit : ‖y₁‖⁻¹ • y₁ - ‖y₂‖⁻¹ • y₂ =
        ‖y₁‖⁻¹ • (y₁ - y₂) + (‖y₁‖⁻¹ - ‖y₂‖⁻¹) • y₂ := by module
    rw [hsplit]
    have hinv₁ : ‖y₁‖⁻¹ ≤ 2 / boundaryInradius P := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by linarith : 0 < ‖y₁‖) hr_in]
      linarith
    have habs_inv : |‖y₁‖⁻¹ - ‖y₂‖⁻¹| * ‖y₂‖ ≤ 2 / boundaryInradius P * ‖y₁ - y₂‖ := by
      have heq : (‖y₁‖⁻¹ - ‖y₂‖⁻¹) * ‖y₂‖ = ‖y₁‖⁻¹ * (‖y₂‖ - ‖y₁‖) := by
        field_simp [(by linarith : ‖y₁‖ ≠ 0), (by linarith : ‖y₂‖ ≠ 0)]
      have habs := congrArg abs heq
      rw [abs_mul, abs_of_pos (by linarith : 0 < ‖y₂‖), abs_mul,
        abs_of_pos (inv_pos.mpr (by linarith : 0 < ‖y₁‖)), abs_sub_comm ‖y₂‖ ‖y₁‖] at habs
      rw [habs]
      exact mul_le_mul hinv₁ (abs_norm_sub_norm_le y₁ y₂) (abs_nonneg _) (by positivity)
    calc ‖‖y₁‖⁻¹ • (y₁ - y₂) + (‖y₁‖⁻¹ - ‖y₂‖⁻¹) • y₂‖
        ≤ ‖‖y₁‖⁻¹ • (y₁ - y₂)‖ + ‖(‖y₁‖⁻¹ - ‖y₂‖⁻¹) • y₂‖ := norm_add_le _ _
      _ = ‖y₁‖⁻¹ * ‖y₁ - y₂‖ + |‖y₁‖⁻¹ - ‖y₂‖⁻¹| * ‖y₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_inv, abs_norm]
      _ ≤ (2 / boundaryInradius P) * ‖y₁ - y₂‖ + (2 / boundaryInradius P) * ‖y₁ - y₂‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hinv₁ (norm_nonneg _)) habs_inv
      _ = 4 / boundaryInradius P * ‖y₁ - y₂‖ := by ring
  have hq₁ : q₁ = smoothBoundaryMap P hd β hβ u₁ :=
    (smoothBoundaryMap_ofWithMetric P hd β hβ q₁).symm
  have hq₂ : q₂ = smoothBoundaryMap P hd β hβ u₂ :=
    (smoothBoundaryMap_ofWithMetric P hd β hβ q₂).symm
  have hy_sub : y₁ - y₂ =
      smoothBoundaryImmersion P hd β hβ q₁ - smoothBoundaryImmersion P hd β hβ q₂ := by
    dsimp only [y₁, y₂]
    abel
  rw [hq₁, hq₂]
  calc dist (smoothBoundaryMap P hd β hβ u₁) (smoothBoundaryMap P hd β hβ u₂)
      ≤ 16 * smoothRadialDerivBound P * ‖u₁.1 - u₂.1‖ :=
        dist_toWithMetric_smoothMetric_le_mul_norm_sub P hd hβ u₁ u₂
    _ ≤ 16 * smoothRadialDerivBound P * (4 / boundaryInradius P * ‖y₁ - y₂‖) :=
        mul_le_mul_of_nonneg_left hu_sub (by linarith [smoothRadialDerivBound_pos P])
    _ = smoothChordalLipschitzConst P *
          ‖smoothBoundaryImmersion P hd β hβ q₁ - smoothBoundaryImmersion P hd β hβ q₂‖ := by
        rw [hy_sub, smoothChordalLipschitzConst]
        ring

/-! #### 5C. Small-Scale $(1 + \xi)$ Chordal-to-Intrinsic Bound and Uniform Metric Convergence -/

/-- At fixed $\beta$ and any $\xi > 0$, sufficiently close points on $M_\beta$ have intrinsic
Riemannian distance at most $(1 + \xi)$ times their ambient Euclidean distance in $\mathbb{R}^d$. -/
private theorem exists_pos_dist_smoothBoundary_le_one_add_mul_norm_sub (hd : 3 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ δ > 0, ∀ q₁ q₂ : SmoothBoundary P hd β hβ,
      ‖smoothBoundaryImmersion P hd β hβ q₁ - smoothBoundaryImmersion P hd β hβ q₂‖ < δ →
        dist q₁ q₂ ≤
          (1 + ξ) *
            ‖smoothBoundaryImmersion P hd β hβ q₁ - smoothBoundaryImmersion P hd β hβ q₂‖ := by
  let f := smoothBoundaryImmersion P hd β hβ
  have hlocal : ∀ p : SmoothBoundary P hd β hβ,
      ∃ V : Set (SmoothBoundary P hd β hβ), IsOpen V ∧ p ∈ V ∧
      ∀ q₁ ∈ V, ∀ q₂ ∈ V, dist q₁ q₂ ≤ (1 + ξ) * ‖f q₁ - f q₂‖ := by
    intro p
    let ε : ℝ := min (1 / 2) (ξ / (2 + ξ))
    have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε_half : ε ≤ 1 / 2 := min_le_left _ _
    have h1mε_pos : 0 < 1 - ε := by linarith
    have hquot_le : (1 + ε) / (1 - ε) ≤ 1 + ξ := by
      rw [div_le_iff₀ h1mε_pos]
      have h2 : ε ≤ ξ / (2 + ξ) := min_le_right _ _
      have h3 : ε * (2 + ξ) ≤ ξ := (le_div_iff₀ (by positivity)).mp h2
      nlinarith
    let c_nn : ℝ≥0 := ⟨1 + ε, by positivity⟩
    have hc_gt1 : (1 : ℝ≥0) < c_nn := by exact_mod_cast (show (1 : ℝ) < 1 + ε by linarith)
    obtain ⟨r₁, hr₁, hn₁, hdist_exp⟩ :=
      TauCeti.Manifold.exists_isNormalDomain_ball_dist_riemannianExp_bounds
        (I := 𝓡 (d - 1)) p hc_gt1
    have hdim_p : Module.finrank ℝ (TangentSpace (𝓡 (d - 1)) p) = d - 1 :=
      (tangentSpaceCastModel (𝓡 (d - 1)) p).toLinearEquiv.finrank_eq.trans
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d - 1))
    let B_p := (stdOrthonormalBasis ℝ (TangentSpace (𝓡 (d - 1)) p)).reindex (finCongr hdim_p)
    let ι_p : Euc (d - 1) ≃ₗᵢ[ℝ] TangentSpace (𝓡 (d - 1)) p := B_p.repr.symm
    let ι_clm : Euc (d - 1) →L[ℝ] TangentSpace (𝓡 (d - 1)) p :=
      ι_p.toLinearIsometry.toContinuousLinearMap
    let exp_e : Euc (d - 1) → SmoothBoundary P hd β hβ := fun u ↦
      TauCeti.Manifold.riemannianExp (𝓡 (d - 1)) (SmoothBoundary P hd β hβ) p (ι_clm u)
    let Dp : TangentSpace (𝓡 (d - 1)) p →L[ℝ] Euc d := mvfderiv (𝓡 (d - 1)) f p
    let Dp_e : Euc (d - 1) →L[ℝ] Euc d := Dp.comp ι_clm
    have hDp_e_norm (u : Euc (d - 1)) : ‖Dp_e u‖ = ‖u‖ := by
      have hsq : ‖Dp (ι_clm u)‖ ^ 2 = ‖ι_clm u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        exact (inner_mvfderiv_smoothBoundaryImmersion P hd β hβ p (ι_clm u) (ι_clm u)).symm
      exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans (ι_p.norm_map u)
    let G_e : Euc (d - 1) → Euc d := fun u ↦ f (exp_e u) - Dp_e u
    have hι_ball {r : ℝ} {u : Euc (d - 1)} (hu : u ∈ Metric.ball (0 : Euc (d - 1)) r) :
        ι_clm u ∈ Metric.ball (0 : TangentSpace (𝓡 (d - 1)) p) r := by
      rw [Metric.mem_ball, dist_zero_right] at hu ⊢
      exact (ι_p.norm_map u).trans_lt hu
    have hG_smooth : ∀ u ∈ Metric.ball (0 : Euc (d - 1)) r₁, ContDiffAt ℝ ∞ G_e u := by
      intro u hu
      have hv_dom := hn₁.subset_expDomain (hι_ball hu)
      have hexp_sm : ContMDiffAt 𝓘(ℝ, Euc (d - 1)) (𝓡 (d - 1)) ∞ exp_e u :=
        (TauCeti.Manifold.contMDiffAt_riemannianExp hv_dom).comp u ι_clm.contMDiff.contMDiffAt
      have hf_exp_sm : ContMDiffAt 𝓘(ℝ, Euc (d - 1)) 𝓘(ℝ, Euc d) ∞ (f ∘ exp_e) u :=
        (contMDiff_smoothBoundaryImmersion P hd β hβ _).comp u hexp_sm
      exact (contMDiffAt_iff_contDiffAt.mp hf_exp_sm).sub Dp_e.contDiff.contDiffAt
    have hfderiv_G0 : fderiv ℝ G_e 0 = 0 :=
      ContinuousLinearMap.ext fun u ↦ by
        simp only [zero_apply]
        have hmvd_congr : ∀ {q : SmoothBoundary P hd β hβ} (hq : q = p)
            {w : TangentSpace (𝓡 (d - 1)) q} {v : TangentSpace (𝓡 (d - 1)) p},
            (w : Euc (d - 1)) = (v : Euc (d - 1)) →
            mvfderiv (𝓡 (d - 1)) f q w = mvfderiv (𝓡 (d - 1)) f p v := by
          intro q hq w v hw
          subst hq
          exact congrArg (mvfderiv (𝓡 (d - 1)) f q) hw
        have hG_diff : DifferentiableAt ℝ G_e 0 :=
          (hG_smooth 0 (Metric.mem_ball_self hr₁)).differentiableAt (by simp)
        have hc_der : HasDerivAt (fun t : ℝ ↦ t • u) u 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).smul_const u
        have hG_diff0 : HasFDerivAt G_e (fderiv ℝ G_e 0) ((0 : ℝ) • u) := by
          simpa only [zero_smul] using hG_diff.hasFDerivAt
        have hd1 : HasDerivAt (G_e ∘ fun t : ℝ ↦ t • u) ((fderiv ℝ G_e 0) u) 0 :=
          hG_diff0.comp_hasDerivAt 0 hc_der
        let γ_u : ℝ → SmoothBoundary P hd β hβ := fun t ↦
          TauCeti.Manifold.riemannianExp (𝓡 (d - 1)) (SmoothBoundary P hd β hβ) p (t • ι_clm u)
        have hγ_md : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 (d - 1)) γ_u 0 :=
          (TauCeti.Manifold.contMDiffAt_riemannianExp_smul_zero p (ι_clm u)).mdifferentiableAt
            (by simp)
        have hf_md : MDifferentiableAt (𝓡 (d - 1)) 𝓘(ℝ, Euc d) f (γ_u 0) :=
          ((contMDiff_smoothBoundaryImmersion P hd β hβ (γ_u 0)).of_le
            (by simp)).mdifferentiableAt one_ne_zero
        have hd_fγ := TauCeti.Manifold.hasDerivAt_comp_curve hf_md
          (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ_md)
        have hγ0 : γ_u 0 = p := by
          dsimp only [γ_u]
          rw [zero_smul, TauCeti.Manifold.riemannianExp_zero]
        have hd_fγ' : HasDerivAt (f ∘ γ_u) (Dp_e u) 0 :=
          hd_fγ.congr_deriv (hmvd_congr hγ0
            (TauCeti.Manifold.curveVelocity_riemannianExp_smul_zero p (ι_clm u)))
        have hd_lin : HasDerivAt (fun t : ℝ ↦ t • Dp_e u) (Dp_e u) 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).smul_const (Dp_e u)
        have hd2 : HasDerivAt (G_e ∘ fun t : ℝ ↦ t • u) 0 0 := by
          refine ((hd_fγ'.sub hd_lin).congr_of_eventuallyEq
            (Eventually.of_forall fun t ↦ ?_)).congr_deriv (sub_self (Dp_e u))
          dsimp only [G_e, exp_e, γ_u, Function.comp_apply, Pi.sub_apply]
          rw [map_smul ι_clm t u, map_smul Dp_e t u]
        exact hd1.unique hd2
    have hcont_fderiv : ContinuousAt (fderiv ℝ G_e) 0 :=
      (hG_smooth 0 (Metric.mem_ball_self hr₁)).continuousAt_fderiv (by simp)
    have hev_small : ∀ᶠ u : Euc (d - 1) in 𝓝 0, ‖fderiv ℝ G_e u‖ < ε := by
      filter_upwards [Metric.tendsto_nhds.mp hcont_fderiv.tendsto ε hε_pos] with u hu
      simpa only [hfderiv_G0, dist_zero_right] using hu
    obtain ⟨r₀, hr₀, hball_ε⟩ := Metric.mem_nhds_iff.mp hev_small
    let r₂ : ℝ := min r₁ r₀
    have hr₂ : 0 < r₂ := lt_min hr₁ hr₀
    have hr₂_sub₁ : Metric.ball (0 : Euc (d - 1)) r₂ ⊆ Metric.ball 0 r₁ :=
      Metric.ball_subset_ball (min_le_left _ _)
    have hr₂_sub₀ : Metric.ball (0 : Euc (d - 1)) r₂ ⊆ Metric.ball 0 r₀ :=
      Metric.ball_subset_ball (min_le_right _ _)
    have hn₂ := hn₁.ball (Metric.ball_subset_ball (min_le_left r₁ r₀)) hr₂
    have hG_lip : ∀ u₁ ∈ Metric.ball (0 : Euc (d - 1)) r₂,
        ∀ u₂ ∈ Metric.ball (0 : Euc (d - 1)) r₂,
        ‖G_e u₁ - G_e u₂‖ ≤ ε * ‖u₁ - u₂‖ := fun u₁ hu₁ u₂ hu₂ ↦
      Convex.norm_image_sub_le_of_norm_fderivWithin_le
        (fun u hu ↦ ((hG_smooth u (hr₂_sub₁ hu)).differentiableAt (by simp)).differentiableWithinAt)
        (fun u hu ↦ by
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hu]
          exact (hball_ε (hr₂_sub₀ hu)).le)
        (convex_ball 0 r₂) hu₂ hu₁
    refine ⟨TauCeti.Manifold.riemannianExp (𝓡 (d - 1)) (SmoothBoundary P hd β hβ) p ''
        Metric.ball 0 r₂, hn₂.isOpen_image, hn₂.self_mem_image, ?_⟩
    rintro _ ⟨v₁, hv₁, rfl⟩ _ ⟨v₂, hv₂, rfl⟩
    let u₁ : Euc (d - 1) := ι_p.symm v₁
    let u₂ : Euc (d - 1) := ι_p.symm v₂
    have hu₁ : u₁ ∈ Metric.ball (0 : Euc (d - 1)) r₂ := by
      rw [Metric.mem_ball, dist_zero_right] at hv₁ ⊢
      exact (ι_p.symm.norm_map v₁).trans_lt hv₁
    have hu₂ : u₂ ∈ Metric.ball (0 : Euc (d - 1)) r₂ := by
      rw [Metric.mem_ball, dist_zero_right] at hv₂ ⊢
      exact (ι_p.symm.norm_map v₂).trans_lt hv₂
    have hexp_u₁ : exp_e u₁ =
        TauCeti.Manifold.riemannianExp (𝓡 (d - 1)) (SmoothBoundary P hd β hβ) p v₁ := by
      dsimp only [exp_e, ι_clm, u₁]
      simp
    have hexp_u₂ : exp_e u₂ =
        TauCeti.Manifold.riemannianExp (𝓡 (d - 1)) (SmoothBoundary P hd β hβ) p v₂ := by
      dsimp only [exp_e, ι_clm, u₂]
      simp
    have hd_le : dist (exp_e u₁) (exp_e u₂) ≤ (1 + ε) * ‖u₁ - u₂‖ := by
      have hu_sub : ‖u₁ - u₂‖ = ‖v₁ - v₂‖ := by
        dsimp only [u₁, u₂]
        rw [← map_sub, ι_p.symm.norm_map]
      rw [hexp_u₁, hexp_u₂, hu_sub]
      exact (hdist_exp v₁ (Metric.ball_subset_ball (min_le_left _ _) hv₁)
        v₂ (Metric.ball_subset_ball (min_le_left _ _) hv₂)).2
    have hu_le_f : (1 - ε) * ‖u₁ - u₂‖ ≤ ‖f (exp_e u₁) - f (exp_e u₂)‖ := by
      have hdecomp : Dp_e (u₁ - u₂) =
          (f (exp_e u₁) - f (exp_e u₂)) - (G_e u₁ - G_e u₂) := by
        dsimp only [G_e]
        rw [map_sub]
        abel
      have htri : ‖u₁ - u₂‖ ≤ ‖f (exp_e u₁) - f (exp_e u₂)‖ + ‖G_e u₁ - G_e u₂‖ := by
        rw [← hDp_e_norm (u₁ - u₂), hdecomp]
        exact norm_sub_le _ _
      linarith [hG_lip u₁ hu₁ u₂ hu₂]
    have hu_div : ‖u₁ - u₂‖ ≤ ‖f (exp_e u₁) - f (exp_e u₂)‖ / (1 - ε) :=
      (le_div_iff₀ h1mε_pos).mpr (by linarith)
    rw [← hexp_u₁, ← hexp_u₂]
    calc dist (exp_e u₁) (exp_e u₂)
        ≤ (1 + ε) * (‖f (exp_e u₁) - f (exp_e u₂)‖ / (1 - ε)) :=
          hd_le.trans (mul_le_mul_of_nonneg_left hu_div (by positivity))
      _ = ((1 + ε) / (1 - ε)) * ‖f (exp_e u₁) - f (exp_e u₂)‖ := by ring
      _ ≤ (1 + ξ) * ‖f (exp_e u₁) - f (exp_e u₂)‖ :=
          mul_le_mul_of_nonneg_right hquot_le (norm_nonneg _)
  obtain ⟨V_fn, hV_spec⟩ := Classical.axiomOfChoice hlocal
  have hV_open (p : SmoothBoundary P hd β hβ) : IsOpen (V_fn p) := (hV_spec p).1
  have hpV (p : SmoothBoundary P hd β hβ) : p ∈ V_fn p := (hV_spec p).2.1
  have hV_dist (p q₁ : SmoothBoundary P hd β hβ) (hq₁ : q₁ ∈ V_fn p)
      (q₂ : SmoothBoundary P hd β hβ) (hq₂ : q₂ ∈ V_fn p) :
      dist q₁ q₂ ≤ (1 + ξ) * ‖f q₁ - f q₂‖ := (hV_spec p).2.2 q₁ hq₁ q₂ hq₂
  let W : Set (SmoothBoundary P hd β hβ × SmoothBoundary P hd β hβ) :=
    ⋃ p : SmoothBoundary P hd β hβ, V_fn p ×ˢ V_fn p
  have hW_open : IsOpen W := isOpen_iUnion fun p ↦ (hV_open p).prod (hV_open p)
  have hWc_compact : IsCompact Wᶜ := isCompact_univ.of_isClosed_subset hW_open.isClosed_compl
    (subset_univ _)
  rcases Wᶜ.eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, zero_lt_one, fun q₁ q₂ _ ↦ ?_⟩
    have hmem : (q₁, q₂) ∈ W := by
      by_contra hnot
      exact Set.notMem_empty (q₁, q₂) (hemp ▸ hnot)
    obtain ⟨p, hp₁, hp₂⟩ := Set.mem_iUnion.mp hmem
    exact hV_dist p q₁ hp₁ q₂ hp₂
  · have hcont_diff : Continuous fun x : SmoothBoundary P hd β hβ × SmoothBoundary P hd β hβ ↦
        ‖f x.1 - f x.2‖ :=
      (((contMDiff_smoothBoundaryImmersion P hd β hβ).continuous.comp continuous_fst).sub
        ((contMDiff_smoothBoundaryImmersion P hd β hβ).continuous.comp continuous_snd)).norm
    obtain ⟨x_min, hx_min_mem, hx_min_le⟩ :=
      hWc_compact.exists_isMinOn hne hcont_diff.continuousOn
    have hmin_bound : ∀ y ∈ Wᶜ, ‖f x_min.1 - f x_min.2‖ ≤ ‖f y.1 - f y.2‖ :=
      isMinOn_iff.mp hx_min_le
    have hne_pair : x_min.1 ≠ x_min.2 := by
      intro heq
      apply hx_min_mem
      exact Set.mem_iUnion.mpr ⟨x_min.1, hpV x_min.1, heq ▸ hpV x_min.1⟩
    have hδ_pos : 0 < ‖f x_min.1 - f x_min.2‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦
        hne_pair (smoothBoundaryImmersion_injective P hd hβ h))
    refine ⟨‖f x_min.1 - f x_min.2‖, hδ_pos, fun q₁ q₂ hlt ↦ ?_⟩
    have hmem : (q₁, q₂) ∈ W := by
      by_contra hnot
      exact not_le_of_gt hlt (hmin_bound (q₁, q₂) hnot)
    obtain ⟨p, hp₁, hp₂⟩ := Set.mem_iUnion.mp hmem
    exact hV_dist p q₁ hp₁ q₂ hp₂

/-- Nearest-point projection map $\Pi_\beta : \partial P \to M_\beta$. -/
def projToSmoothBoundary (hd : 3 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β)
    (x : BoundaryPoint P) : SmoothBoundary P hd β hβ :=
  radialToSmoothBoundary P hd β hβ
    (convexProj (smoothBody P β) (nonempty_smoothBody P (by omega) hβ)
      (isClosed_smoothBody P (by omega) ((smoothBetaThreshold_pos P).trans hβ))
      (convex_smoothBody P (by omega) ((smoothBetaThreshold_pos P).trans hβ)) x.val)

theorem smoothBoundaryImmersion_projToSmoothBoundary (hd : 3 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) (x : BoundaryPoint P) :
    smoothBoundaryImmersion P hd β hβ (projToSmoothBoundary P hd β hβ x) =
      convexProj (smoothBody P β) (nonempty_smoothBody P (by omega) hβ)
        (isClosed_smoothBody P (by omega) ((smoothBetaThreshold_pos P).trans hβ))
        (convex_smoothBody P (by omega) ((smoothBetaThreshold_pos P).trans hβ)) x.val := by
  have hx_not_int : x.val ∉ interior (smoothBody P β) := by
    intro hx_int
    have hsub := interior_mono (smoothBody_subset_carrier P (by omega)
      ((smoothBetaThreshold_pos P).trans hβ)) hx_int
    exact x.mem_frontier.2 hsub
  exact smoothBoundaryImmersion_radialToSmoothBoundary_of_mem_frontier P hd hβ
    (convexProj_mem_frontier_of_notMem_interior _ _ _ hx_not_int)

/-- **1-Lipschitz Contraction of $\Pi_\beta : \partial P \to M_\beta$**:
$d_{M_\beta}(\Pi_\beta(x), \Pi_\beta(y)) \le d_{\partial P}(x, y)$ for all $x, y \in \partial P$. -/
theorem dist_projToSmoothBoundary_le (hd : 3 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) (x y : BoundaryPoint P) :
    dist (projToSmoothBoundary P hd β hβ x) (projToSmoothBoundary P hd β hβ y) ≤ dist x y := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  by_cases hxy0 : dist x y = 0
  · rw [eq_of_dist_eq_zero hxy0, dist_self, dist_self]
    linarith
  · have hxy_pos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy0)
    let ξ : ℝ := ε / (2 * dist x y)
    have hξ_pos : 0 < ξ := by positivity
    obtain ⟨δ, hδ_pos, hδ_bound⟩ :=
      exists_pos_dist_smoothBoundary_le_one_add_mul_norm_sub P hd hβ hξ_pos
    obtain ⟨γ, hγ⟩ := (thm_boundary_geodesic_proper P (by omega)).2.2.2 x y
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (dist x y / δ)
    have hN_pos : 0 < N := by
      have : 0 < dist x y / δ := div_pos hxy_pos hδ_pos
      exact Nat.cast_pos.mp (this.trans hN_gt)
    have hstep_lt : dist x y / (N : ℝ) < δ :=
      (div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)).mpr
        ((div_lt_iff₀ hδ_pos).mp hN_gt |>.trans_eq (mul_comm _ _))
    let t_pt : ℕ → ℝ := fun k ↦ (k : ℝ) / (N : ℝ)
    have htelescope : ∀ k : ℕ, k ≤ N →
        dist (projToSmoothBoundary P hd β hβ (γ 0))
          (projToSmoothBoundary P hd β hβ (γ (t_pt k))) ≤
          (1 + ξ) * ((k : ℝ) / (N : ℝ) * dist x y) := by
      intro k hk
      induction k with
      | zero =>
        simp [t_pt]
      | succ k ih =>
        have hk_le : k ≤ N := Nat.le_of_succ_le hk
        have ht_k_mem : t_pt k ∈ Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hN_pos)).mpr (by exact_mod_cast hk_le)⟩
        have ht_succ_mem : t_pt (k + 1) ∈ Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hN_pos)).mpr (by exact_mod_cast hk)⟩
        have hγ_step : dist (γ (t_pt k)) (γ (t_pt (k + 1))) = dist x y / (N : ℝ) := by
          rw [hγ.dist_eq (t_pt k) ht_k_mem (t_pt (k + 1)) ht_succ_mem]
          have hdiff : t_pt k - t_pt (k + 1) = -(1 / (N : ℝ)) := by
            dsimp only [t_pt]
            push_cast
            ring
          rw [hdiff, abs_neg, abs_of_pos (one_div_pos.mpr (Nat.cast_pos.mpr hN_pos))]
          ring
        have hchord_le :
            ‖smoothBoundaryImmersion P hd β hβ (projToSmoothBoundary P hd β hβ (γ (t_pt k))) -
              smoothBoundaryImmersion P hd β hβ
                (projToSmoothBoundary P hd β hβ (γ (t_pt (k + 1))))‖ ≤
              dist x y / (N : ℝ) := by
          rw [smoothBoundaryImmersion_projToSmoothBoundary,
            smoothBoundaryImmersion_projToSmoothBoundary]
          exact (norm_convexProj_sub_le _ _ _ _ _).trans
            ((BoundaryPoint.dist_le_boundaryDist _ _).trans_eq hγ_step)
        have hlocal_step := hδ_bound _ _ (hchord_le.trans_lt hstep_lt)
        calc dist (projToSmoothBoundary P hd β hβ (γ 0))
              (projToSmoothBoundary P hd β hβ (γ (t_pt (k + 1))))
            ≤ dist (projToSmoothBoundary P hd β hβ (γ 0))
                (projToSmoothBoundary P hd β hβ (γ (t_pt k))) +
              dist (projToSmoothBoundary P hd β hβ (γ (t_pt k)))
                (projToSmoothBoundary P hd β hβ (γ (t_pt (k + 1)))) := dist_triangle _ _ _
          _ ≤ (1 + ξ) * ((k : ℝ) / (N : ℝ) * dist x y) +
              (1 + ξ) * (dist x y / (N : ℝ)) :=
              add_le_add (ih hk_le)
                (hlocal_step.trans (mul_le_mul_of_nonneg_left hchord_le (by linarith)))
          _ = (1 + ξ) * (((k + 1 : ℕ) : ℝ) / (N : ℝ) * dist x y) := by
              push_cast
              ring
    have hN1 : t_pt N = 1 := div_self (Nat.cast_pos.mpr hN_pos).ne'
    have htot := htelescope N le_rfl
    rw [hN1, div_self (Nat.cast_pos.mpr hN_pos).ne', one_mul, hγ.source, hγ.target] at htot
    have hexpand : (1 + ξ) * dist x y = dist x y + ε / 2 := by
      dsimp only [ξ]
      field_simp [hxy_pos.ne']
    linarith

theorem dilate_smoothBoundary_notMem_interior (hd : 3 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) (q : SmoothBoundary P hd β hβ) :
    boundaryCenter P +
        (1 - smoothEps P β)⁻¹ • (smoothBoundaryImmersion P hd β hβ q - boundaryCenter P) ∉
      interior P.carrier := by
  intro hint
  have heps_le := smoothEps_le_three_eighths P (by omega) hβ
  have h1meps_pos : 0 < 1 - smoothEps P β := by linarith
  set z := boundaryCenter P +
    (1 - smoothEps P β)⁻¹ • (smoothBoundaryImmersion P hd β hβ q - boundaryCenter P)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  -- Then `Metric.ball (f_β q) ((1 - ε_β) * r) ⊆ smoothBody P β`, contradicting `f_β q ∈ frontier`!
  have hsub_ball : Metric.ball (smoothBoundaryImmersion P hd β hβ q)
      ((1 - smoothEps P β) * r) ⊆ smoothBody P β := by
    intro w hw
    let w' : Euc d := boundaryCenter P + (1 - smoothEps P β)⁻¹ • (w - boundaryCenter P)
    have hw'_ball : w' ∈ Metric.ball z r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : w' - z = (1 - smoothEps P β)⁻¹ • (w - smoothBoundaryImmersion P hd β hβ q) := by
        dsimp only [w', z]
        module
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h1meps_pos]
      rw [Metric.mem_ball, dist_eq_norm] at hw
      exact (inv_mul_lt_iff₀ h1meps_pos).mpr hw
    have hw'_P : w' ∈ P.carrier := hball hw'_ball
    have hscaled := scaled_carrier_subset_smoothBody P (by omega) hβ hw'_P
    have hback : boundaryCenter P + (1 - smoothEps P β) • (w' - boundaryCenter P) = w := by
      dsimp only [w']
      rw [add_sub_cancel_left, smul_smul, mul_inv_cancel₀ h1meps_pos.ne', one_smul, add_sub_cancel]
    rwa [hback] at hscaled
  have hq_int : smoothBoundaryImmersion P hd β hβ q ∈ interior (smoothBody P β) :=
    mem_interior.mpr ⟨_, hsub_ball, Metric.isOpen_ball,
      Metric.mem_ball_self (mul_pos h1meps_pos hr)⟩
  exact (smoothBoundaryImmersion_mem_frontier P hd hβ q).2 hq_int

/-- Reverse projection $\Pi'_P : M_\beta \to \partial P$ via radial $(1 - \varepsilon_\beta)^{-1}$
dilation followed by $\pi_P$. -/
def projToPolytopeBoundary (hd : 3 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β)
    (q : SmoothBoundary P hd β hβ) : BoundaryPoint P :=
  ⟨convexProj P.carrier ⟨boundaryCenter P, interior_subset (boundaryCenter_mem_interior P)⟩
      P.isClosed P.convex
      (boundaryCenter P +
        (1 - smoothEps P β)⁻¹ • (smoothBoundaryImmersion P hd β hβ q - boundaryCenter P)),
    convexProj_mem_frontier_of_notMem_interior _ _ _
      (dilate_smoothBoundary_notMem_interior P hd hβ q)⟩

/-- **$(1 - \varepsilon_\beta)^{-1}$-Lipschitz Bound for $\Pi'_P : M_\beta \to \partial P$**:
$d_{\partial P}(\Pi'_P(p), \Pi'_P(q)) \le (1 - \varepsilon_\beta)^{-1}\,d_{M_\beta}(p, q)$. -/
theorem dist_projToPolytopeBoundary_le (hd : 3 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) (p q : SmoothBoundary P hd β hβ) :
    dist (projToPolytopeBoundary P hd β hβ p) (projToPolytopeBoundary P hd β hβ q) ≤
      (1 - smoothEps P β)⁻¹ * dist p q := by
  have heps_le := smoothEps_le_three_eighths P (by omega) hβ
  have h1meps_pos : 0 < 1 - smoothEps P β := by linarith
  have hinv_pos : 0 < (1 - smoothEps P β)⁻¹ := inv_pos.mpr h1meps_pos
  -- Show `toFrontier ∘ projToPolytopeBoundary` is `(1 - ε_β)⁻¹`-Lipschitz from `M_β` to
  -- `↥(frontier P.carrier)` (ambient Euclidean metric):
  let φ_front : SmoothBoundary P hd β hβ → ↥(frontier P.carrier) :=
    BoundaryPoint.toFrontier ∘ projToPolytopeBoundary P hd β hβ
  let K_lip : ℝ≥0 := ⟨(1 - smoothEps P β)⁻¹, hinv_pos.le⟩
  have hφ_lip : LipschitzWith K_lip φ_front := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [Subtype.dist_eq, dist_eq_norm]
    have h1 := norm_convexProj_sub_le
      ⟨boundaryCenter P, interior_subset (boundaryCenter_mem_interior P)⟩ P.isClosed P.convex
      (boundaryCenter P +
        (1 - smoothEps P β)⁻¹ • (smoothBoundaryImmersion P hd β hβ a - boundaryCenter P))
      (boundaryCenter P +
        (1 - smoothEps P β)⁻¹ • (smoothBoundaryImmersion P hd β hβ b - boundaryCenter P))
    have hdiff : (boundaryCenter P +
          (1 - smoothEps P β)⁻¹ • (smoothBoundaryImmersion P hd β hβ a - boundaryCenter P)) -
        (boundaryCenter P +
          (1 - smoothEps P β)⁻¹ • (smoothBoundaryImmersion P hd β hβ b - boundaryCenter P)) =
        (1 - smoothEps P β)⁻¹ •
          (smoothBoundaryImmersion P hd β hβ a - smoothBoundaryImmersion P hd β hβ b) := by
      module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hinv_pos] at h1
    have h2 : ‖smoothBoundaryImmersion P hd β hβ a - smoothBoundaryImmersion P hd β hβ b‖ ≤
        dist a b := by
      simpa [dist_eq_norm] using
        (lipschitzWith_one_smoothBoundaryImmersion P hd hβ).dist_le_mul a b
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hinv_pos.le)
  -- Infimize over `C¹` paths in `M_β` from `p` to `q` via `exists_pathELength_lt_of_dist_lt`:
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let r := dist p q + (1 - smoothEps P β) * (ε / 2)
  have hr_gt : dist p q < r := lt_add_of_pos_right _ (mul_pos h1meps_pos (half_pos hε))
  have hr_pos : 0 < r := dist_nonneg.trans_lt hr_gt
  obtain ⟨γ, hγ0, hγ1, hγ_c1, hlen_lt⟩ :=
    TauCeti.IsRiemannianManifold.exists_pathELength_lt_of_dist_lt (I := 𝓡 (d - 1)) hr_gt
  have hed : TauCeti.intrinsicEDist (φ_front p) (φ_front q) ≤
      ENNReal.ofReal ((1 - smoothEps P β)⁻¹ * r) := by
    calc TauCeti.intrinsicEDist (φ_front p) (φ_front q)
        = TauCeti.intrinsicEDist (φ_front (γ 0)) (φ_front (γ 1)) := by rw [hγ0, hγ1]
      _ ≤ eVariationOn (φ_front ∘ γ) (Icc 0 1) :=
          TauCeti.intrinsicEDist_le_eVariationOn_Icc zero_le_one
            (hφ_lip.continuous.comp_continuousOn hγ_c1.continuousOn)
      _ ≤ (K_lip : ℝ≥0∞) * eVariationOn γ (Icc 0 1) :=
          hφ_lip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ _ _)
      _ ≤ (K_lip : ℝ≥0∞) * Manifold.pathELength (𝓡 (d - 1)) γ 0 1 := by
          have := TauCeti.Manifold.eVariationOn_le_pathELength (I := 𝓡 (d - 1)) hγ_c1
          gcongr
      _ ≤ (K_lip : ℝ≥0∞) * ENNReal.ofReal r := by
          have := hlen_lt.le
          gcongr
      _ = ENNReal.ofReal ((1 - smoothEps P β)⁻¹ * r) := by
          rw [ENNReal.ofReal_mul hinv_pos.le, ← ENNReal.ofReal_coe_nnreal]
          rfl
  rw [BoundaryPoint.boundaryDist_eq_intrinsicEDist_toReal (by omega)]
  have htoReal : (TauCeti.intrinsicEDist (φ_front p) (φ_front q)).toReal ≤
      (1 - smoothEps P β)⁻¹ * r :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hinv_pos.le hr_pos.le))
  dsimp only [φ_front, Function.comp_apply] at htoReal
  have hexpand : (1 - smoothEps P β)⁻¹ * r = (1 - smoothEps P β)⁻¹ * dist p q + ε / 2 := by
    dsimp only [r]
    field_simp [h1meps_pos.ne']
  linarith

/-- Explicit constant $C_{\mathrm{dist}}(P) > 0$ governing the $O(\varepsilon_\beta)$ uniform
intrinsic metric convergence rate between $(M_\beta, d_{M_\beta})$ and $(\partial P, d_{\partial
P})$. -/
def smoothDistErrorConst : ℝ :=
  4 * smoothChordalLipschitzConst P * boundaryCircumradius P +
    32 / 5 * boundaryLipschitzConst P * boundaryCircumradius P +
    256 / 5 * smoothRadialDerivBound P

theorem smoothDistErrorConst_pos : 0 < smoothDistErrorConst P := by
  unfold smoothDistErrorConst
  have := smoothChordalLipschitzConst_pos P
  have := boundaryCircumradius_pos P
  have := boundaryLipschitzConst_pos P
  have := smoothRadialDerivBound_pos P
  positivity

/-- **Uniform $O(\varepsilon_\beta)$ Intrinsic Metric Comparison**:
$\bigl|d_{M_\beta}(\Psi_\beta(u), \Psi_\beta(v)) - d_{\partial P}(\Psi_P(u), \Psi_P(v))\bigr| \le
C_{\mathrm{dist}}(P)\,\varepsilon_\beta$ for all $u, v \in S^{d-1}$. -/
theorem abs_smoothDist_sub_boundaryDist_le (hd : 3 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) (u v : SmoothSphere d) :
    |dist (smoothBoundaryMap P hd β hβ u) (smoothBoundaryMap P hd β hβ v) -
      dist (polytopeRadialHomeomorph P (by omega) u)
        (polytopeRadialHomeomorph P (by omega) v)| ≤
      smoothDistErrorConst P * smoothEps P β := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hβ0 : 0 < β := (smoothBetaThreshold_pos P).trans hβ
  have heps_pos := smoothEps_pos P hd1 hβ0
  have heps_le := smoothEps_le_three_eighths P hd1 hβ
  have h1meps_pos : 0 < 1 - smoothEps P β := by linarith
  set p_β := smoothBoundaryMap P hd β hβ u
  set q_β := smoothBoundaryMap P hd β hβ v
  set p_P := polytopeRadialHomeomorph P hd2 u
  set q_P := polytopeRadialHomeomorph P hd2 v
  have hend_smooth : ∀ z : SmoothSphere d,
      dist (smoothBoundaryMap P hd β hβ z)
        (projToSmoothBoundary P hd β hβ (polytopeRadialHomeomorph P hd2 z)) ≤
        2 * smoothChordalLipschitzConst P * boundaryCircumradius P * smoothEps P β := by
    intro z
    set z_β := smoothBoundaryMap P hd β hβ z
    set z_P := polytopeRadialHomeomorph P hd2 z
    have hrad_diff : ‖z_P.val - smoothBoundaryImmersion P hd β hβ z_β‖ ≤
        smoothEps P β * boundaryCircumradius P := by
      have hval : z_P.val - smoothBoundaryImmersion P hd β hβ z_β =
          (polytopeRadius P hd1 z - smoothRadius P hd1 β hβ z) • eucSuccEquiv d hd1 z.1 := by
        rw [val_polytopeRadialHomeomorph_apply]
        change (boundaryCenter P + polytopeRadius P hd1 z • eucSuccEquiv d hd1 z.1) -
          (boundaryCenter P + smoothRadius P hd1 β hβ z • eucSuccEquiv d hd1 z.1) = _
        module
      rw [hval, norm_smul, Real.norm_eq_abs, abs_sub_comm, smoothSphere_norm_eucSuccEquiv, mul_one]
      exact abs_smoothRadius_sub_polytopeRadius_le P hd2 hβ z
    have hz_β_mem : smoothBoundaryImmersion P hd β hβ z_β ∈ smoothBody P β :=
      (isClosed_smoothBody P hd1 hβ0).frontier_subset
        (smoothBoundaryImmersion_mem_frontier P hd hβ z_β)
    have hproj_diff :
        ‖z_P.val - smoothBoundaryImmersion P hd β hβ (projToSmoothBoundary P hd β hβ z_P)‖ ≤
          smoothEps P β * boundaryCircumradius P := by
      rw [smoothBoundaryImmersion_projToSmoothBoundary]
      exact (norm_sub_convexProj_le _ _ _ z_P.val hz_β_mem).trans hrad_diff
    have htot_diff :
        ‖smoothBoundaryImmersion P hd β hβ z_β -
            smoothBoundaryImmersion P hd β hβ (projToSmoothBoundary P hd β hβ z_P)‖ ≤
          2 * boundaryCircumradius P * smoothEps P β := by
      calc ‖smoothBoundaryImmersion P hd β hβ z_β -
              smoothBoundaryImmersion P hd β hβ (projToSmoothBoundary P hd β hβ z_P)‖
          = ‖(smoothBoundaryImmersion P hd β hβ z_β - z_P.val) +
              (z_P.val -
                smoothBoundaryImmersion P hd β hβ (projToSmoothBoundary P hd β hβ z_P))‖ := by
            abel_nf
        _ ≤ ‖z_P.val - smoothBoundaryImmersion P hd β hβ z_β‖ +
              ‖z_P.val -
                smoothBoundaryImmersion P hd β hβ (projToSmoothBoundary P hd β hβ z_P)‖ := by
            rw [norm_sub_rev]
            exact norm_add_le _ _
        _ ≤ smoothEps P β * boundaryCircumradius P +
              smoothEps P β * boundaryCircumradius P := add_le_add hrad_diff hproj_diff
        _ = 2 * boundaryCircumradius P * smoothEps P β := by ring
    calc dist z_β (projToSmoothBoundary P hd β hβ z_P)
        ≤ smoothChordalLipschitzConst P *
            ‖smoothBoundaryImmersion P hd β hβ z_β -
              smoothBoundaryImmersion P hd β hβ (projToSmoothBoundary P hd β hβ z_P)‖ :=
          dist_smoothBoundary_le_chordalLipschitzConst_mul_norm P hd hβ _ _
      _ ≤ smoothChordalLipschitzConst P * (2 * boundaryCircumradius P * smoothEps P β) :=
          mul_le_mul_of_nonneg_left htot_diff (smoothChordalLipschitzConst_pos P).le
      _ = 2 * smoothChordalLipschitzConst P * boundaryCircumradius P * smoothEps P β := by ring
  have hupper : dist p_β q_β - dist p_P q_P ≤
      4 * smoothChordalLipschitzConst P * boundaryCircumradius P * smoothEps P β := by
    have h1 := hend_smooth u
    have h2 := hend_smooth v
    have hmid := dist_projToSmoothBoundary_le P hd hβ p_P q_P
    have htri1 := dist_triangle p_β (projToSmoothBoundary P hd β hβ p_P) q_β
    have htri2 := dist_triangle (projToSmoothBoundary P hd β hβ p_P)
      (projToSmoothBoundary P hd β hβ q_P) q_β
    rw [dist_comm (projToSmoothBoundary P hd β hβ q_P) q_β] at htri2
    linarith
  have hend_poly : ∀ z : SmoothSphere d,
      dist (polytopeRadialHomeomorph P hd2 z)
        (projToPolytopeBoundary P hd β hβ (smoothBoundaryMap P hd β hβ z)) ≤
        16 / 5 * boundaryLipschitzConst P * boundaryCircumradius P * smoothEps P β := by
    intro z
    set z_β := smoothBoundaryMap P hd β hβ z
    set z_P := polytopeRadialHomeomorph P hd2 z
    set g_z := boundaryCenter P +
      (1 - smoothEps P β)⁻¹ • (smoothBoundaryImmersion P hd β hβ z_β - boundaryCenter P)
    obtain ⟨hlo, hhi⟩ := smoothRadius_mem_Icc_polytopeRadius P hd2 hβ z
    have hrP_le := polytopeRadius_le_boundaryCircumradius P hd1 z
    have hgz_diff : ‖g_z - z_P.val‖ ≤ 8 / 5 * boundaryCircumradius P * smoothEps P β := by
      have hsub : g_z - z_P.val =
          ((1 - smoothEps P β)⁻¹ * smoothRadius P hd1 β hβ z - polytopeRadius P hd1 z) •
            eucSuccEquiv d hd1 z.1 := by
        rw [val_polytopeRadialHomeomorph_apply]
        dsimp only [g_z, smoothBoundaryImmersion, smoothRadialMap, z_β, smoothBoundaryMap]
        module
      rw [hsub, norm_smul, Real.norm_eq_abs, smoothSphere_norm_eucSuccEquiv, mul_one]
      have hscalar_nn : 0 ≤
          (1 - smoothEps P β)⁻¹ * smoothRadius P hd1 β hβ z - polytopeRadius P hd1 z := by
        have := (le_inv_mul_iff₀ h1meps_pos).mpr hlo
        linarith
      have hscalar_le :
          (1 - smoothEps P β)⁻¹ * smoothRadius P hd1 β hβ z - polytopeRadius P hd1 z ≤
            8 / 5 * boundaryCircumradius P * smoothEps P β := by
        have hstep1 : (1 - smoothEps P β)⁻¹ * smoothRadius P hd1 β hβ z ≤
            (1 - smoothEps P β)⁻¹ * polytopeRadius P hd1 z :=
          mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr h1meps_pos.le)
        have hinv_le : (1 - smoothEps P β)⁻¹ - 1 ≤ 8 / 5 * smoothEps P β := by
          have : (1 - smoothEps P β)⁻¹ - 1 = smoothEps P β / (1 - smoothEps P β) := by
            field_simp [h1meps_pos.ne']
            ring
          rw [this, div_le_iff₀ h1meps_pos]
          nlinarith
        calc (1 - smoothEps P β)⁻¹ * smoothRadius P hd1 β hβ z - polytopeRadius P hd1 z
            ≤ ((1 - smoothEps P β)⁻¹ - 1) * polytopeRadius P hd1 z := by linarith
          _ ≤ (8 / 5 * smoothEps P β) * boundaryCircumradius P :=
              mul_le_mul hinv_le hrP_le (polytopeRadius_pos P hd1 z).le (by positivity)
          _ = 8 / 5 * boundaryCircumradius P * smoothEps P β := by ring
      rw [abs_of_nonneg hscalar_nn]
      exact hscalar_le
    have hzP_mem : z_P.val ∈ P.carrier := P.isClosed.frontier_subset z_P.2
    have hproj_diff : ‖g_z - (projToPolytopeBoundary P hd β hβ z_β).val‖ ≤
        8 / 5 * boundaryCircumradius P * smoothEps P β :=
      (norm_sub_convexProj_le
        ⟨boundaryCenter P, interior_subset (boundaryCenter_mem_interior P)⟩
        P.isClosed P.convex g_z hzP_mem).trans hgz_diff
    have htot : ‖z_P.val - (projToPolytopeBoundary P hd β hβ z_β).val‖ ≤
        16 / 5 * boundaryCircumradius P * smoothEps P β := by
      calc ‖z_P.val - (projToPolytopeBoundary P hd β hβ z_β).val‖
          = ‖(z_P.val - g_z) + (g_z - (projToPolytopeBoundary P hd β hβ z_β).val)‖ := by abel_nf
        _ ≤ ‖g_z - z_P.val‖ + ‖g_z - (projToPolytopeBoundary P hd β hβ z_β).val‖ :=
            (norm_add_le _ _).trans_eq (by rw [norm_sub_rev z_P.val g_z])
        _ ≤ 8 / 5 * boundaryCircumradius P * smoothEps P β +
              8 / 5 * boundaryCircumradius P * smoothEps P β := add_le_add hgz_diff hproj_diff
        _ = 16 / 5 * boundaryCircumradius P * smoothEps P β := by ring
    calc dist z_P (projToPolytopeBoundary P hd β hβ z_β)
        ≤ boundaryLipschitzConst P * ‖z_P.val - (projToPolytopeBoundary P hd β hβ z_β).val‖ :=
          BoundaryPoint.boundaryDist_le_lipschitzConst_mul_norm hd2 _ _
      _ ≤ boundaryLipschitzConst P * (16 / 5 * boundaryCircumradius P * smoothEps P β) :=
          mul_le_mul_of_nonneg_left htot (boundaryLipschitzConst_pos P).le
      _ = 16 / 5 * boundaryLipschitzConst P * boundaryCircumradius P * smoothEps P β := by ring
  have hdist_β_le : dist p_β q_β ≤ 32 * smoothRadialDerivBound P := by
    have huv_two : ‖u.1 - v.1‖ ≤ 2 := by
      calc ‖u.1 - v.1‖ ≤ ‖u.1‖ + ‖v.1‖ := norm_sub_le _ _
        _ = 1 + 1 := by simp [mem_sphere_zero_iff_norm.mp u.2, mem_sphere_zero_iff_norm.mp v.2]
        _ = 2 := by norm_num
    calc dist p_β q_β ≤ 16 * smoothRadialDerivBound P * ‖u.1 - v.1‖ :=
          dist_toWithMetric_smoothMetric_le_mul_norm_sub P hd hβ u v
      _ ≤ 16 * smoothRadialDerivBound P * 2 :=
          mul_le_mul_of_nonneg_left huv_two (by linarith [smoothRadialDerivBound_pos P])
      _ = 32 * smoothRadialDerivBound P := by ring
  have hlower : dist p_P q_P - dist p_β q_β ≤
      (32 / 5 * boundaryLipschitzConst P * boundaryCircumradius P +
        256 / 5 * smoothRadialDerivBound P) * smoothEps P β := by
    have h1 := hend_poly u
    have h2 := hend_poly v
    have hmid := dist_projToPolytopeBoundary_le P hd hβ p_β q_β
    have htri1 := dist_triangle p_P (projToPolytopeBoundary P hd β hβ p_β) q_P
    have htri2 := dist_triangle (projToPolytopeBoundary P hd β hβ p_β)
      (projToPolytopeBoundary P hd β hβ q_β) q_P
    rw [dist_comm (projToPolytopeBoundary P hd β hβ q_β) q_P] at htri2
    have hscale_excess : (1 - smoothEps P β)⁻¹ * dist p_β q_β - dist p_β q_β ≤
        256 / 5 * smoothRadialDerivBound P * smoothEps P β := by
      have hinv_sub : (1 - smoothEps P β)⁻¹ - 1 ≤ 8 / 5 * smoothEps P β := by
        have : (1 - smoothEps P β)⁻¹ - 1 = smoothEps P β / (1 - smoothEps P β) := by
          field_simp [h1meps_pos.ne']
          ring
        rw [this, div_le_iff₀ h1meps_pos]
        nlinarith
      calc (1 - smoothEps P β)⁻¹ * dist p_β q_β - dist p_β q_β
          = ((1 - smoothEps P β)⁻¹ - 1) * dist p_β q_β := by ring
        _ ≤ (8 / 5 * smoothEps P β) * (32 * smoothRadialDerivBound P) :=
            mul_le_mul hinv_sub hdist_β_le dist_nonneg (by positivity)
        _ = 256 / 5 * smoothRadialDerivBound P * smoothEps P β := by ring
    linarith
  rw [abs_sub_le_iff]
  have hC1_nn : 0 ≤ (32 / 5 * boundaryLipschitzConst P * boundaryCircumradius P +
      256 / 5 * smoothRadialDerivBound P) * smoothEps P β := by
    have := boundaryLipschitzConst_pos P
    have := boundaryCircumradius_pos P
    have := smoothRadialDerivBound_pos P
    positivity
  have hC2_nn : 0 ≤ 4 * smoothChordalLipschitzConst P * boundaryCircumradius P * smoothEps P β := by
    have := smoothChordalLipschitzConst_pos P
    have := boundaryCircumradius_pos P
    positivity
  unfold smoothDistErrorConst
  constructor <;> linarith

/-- **Uniform Intrinsic Metric Convergence ($\beta \to \infty$)**:
there exists $\delta_\beta = C_{\mathrm{dist}}(P)\,\varepsilon_\beta \to 0$ uniformly bounding
$|d_{M_\beta}(\Psi_\beta(u), \Psi_\beta(v)) - d_{\partial P}(\Psi_P(u), \Psi_P(v))|$ on
`SmoothSphere d`. -/
theorem exists_tendsto_zero_abs_smoothDist_sub_boundaryDist_le (hd : 3 ≤ d) :
    ∃ δ : ℝ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      (∀ β, smoothBetaThreshold P < β → 0 < δ β) ∧
      ∀ (β : ℝ) (hβ : smoothBetaThreshold P < β) (u v : SmoothSphere d),
        |dist (smoothBoundaryMap P hd β hβ u) (smoothBoundaryMap P hd β hβ v) -
          dist (polytopeRadialHomeomorph P (by omega) u)
            (polytopeRadialHomeomorph P (by omega) v)| ≤ δ β := by
  refine ⟨fun β ↦ smoothDistErrorConst P * smoothEps P β, ?_, fun β hβ ↦ ?_,
    fun β hβ u v ↦ abs_smoothDist_sub_boundaryDist_le P hd hβ u v⟩
  · simpa only [mul_zero] using (smoothEps_tendsto_zero P).const_mul (smoothDistErrorConst P)
  · exact mul_pos (smoothDistErrorConst_pos P)
      (smoothEps_pos P (by omega) ((smoothBetaThreshold_pos P).trans hβ))

/-- Uniform $O(\varepsilon_\beta)$ diameter convergence
$|\operatorname{diam}(M_\beta) - D_{\partial P}| \le C_{\mathrm{dist}}(P)\,\varepsilon_\beta$. -/
theorem abs_smoothDiam_sub_boundaryDiam_le (hd : 3 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) :
    |Metric.diam (Set.univ : Set (SmoothBoundary P hd β hβ)) - boundaryDiam P| ≤
      smoothDistErrorConst P * smoothEps P β := by
  set err := smoothDistErrorConst P * smoothEps P β
  have herr_nn : 0 ≤ err := mul_nonneg (smoothDistErrorConst_pos P).le
    (smoothEps_pos P (by omega) ((smoothBetaThreshold_pos P).trans hβ)).le
  rw [abs_sub_le_iff, boundaryDiam]
  constructor
  · refine sub_le_iff_le_add'.mpr
      (Metric.diam_le_of_forall_dist_le (add_nonneg Metric.diam_nonneg herr_nn) fun x _ y _ ↦ ?_)
    let u := x.ofWithMetric
    let v := y.ofWithMetric
    have hx : x = smoothBoundaryMap P hd β hβ u :=
      (smoothBoundaryMap_ofWithMetric P hd β hβ x).symm
    have hy : y = smoothBoundaryMap P hd β hβ v :=
      (smoothBoundaryMap_ofWithMetric P hd β hβ y).symm
    rw [hx, hy]
    have hcomp := (abs_sub_le_iff.mp (abs_smoothDist_sub_boundaryDist_le P hd hβ u v)).1
    have hle_diam := Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ
      (mem_univ (polytopeRadialHomeomorph P (by omega) u))
      (mem_univ (polytopeRadialHomeomorph P (by omega) v))
    linarith
  · refine sub_le_iff_le_add'.mpr
      (Metric.diam_le_of_forall_dist_le (add_nonneg Metric.diam_nonneg herr_nn) fun x _ y _ ↦ ?_)
    let u := (polytopeRadialHomeomorph P (by omega)).symm x
    let v := (polytopeRadialHomeomorph P (by omega)).symm y
    have hx : x = polytopeRadialHomeomorph P (by omega) u :=
      ((polytopeRadialHomeomorph P (by omega)).apply_symm_apply x).symm
    have hy : y = polytopeRadialHomeomorph P (by omega) v :=
      ((polytopeRadialHomeomorph P (by omega)).apply_symm_apply y).symm
    rw [hx, hy]
    have hcomp := (abs_sub_le_iff.mp (abs_smoothDist_sub_boundaryDist_le P hd hβ u v)).2
    have hbdd_β : Bornology.IsBounded (Set.univ : Set (SmoothBoundary P hd β hβ)) :=
      isCompact_univ.isBounded
    have hle_diam := Metric.dist_le_diam_of_mem hbdd_β
      (mem_univ (smoothBoundaryMap P hd β hβ u))
      (mem_univ (smoothBoundaryMap P hd β hβ v))
    linarith

end SmoothBodyFrontier

/-! #### 5D. Closed-Form Surface-Area Jacobians $J_\beta, J_P$ and $L^1(S^{d-1})$ Convergence -/

/-- Canonical round $(d - 1)$-dimensional Riemannian volume measure on `SmoothSphere d`. -/
def sphereRoundVolume (d : ℕ) : Measure (SmoothSphere d) :=
  TauCeti.riemannianVolume (𝓡 (d - 1)) (SmoothSphere d)

instance instIsFiniteMeasureSphereRoundVolume (d : ℕ) :
    IsFiniteMeasure (sphereRoundVolume d) := by
  unfold sphereRoundVolume
  infer_instance

section JacobiansAndL1

attribute [local instance] Classical.propDecidable

variable {d : ℕ} (P : ConvexPolytope d)

/-- Smooth radial surface-area Jacobian $J_\beta : S^{d-1} \to (0, \infty)$ relative to
`sphereRoundVolume d`. -/
def smoothJacobian (hd : 1 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β) (u : SmoothSphere d) :
    ℝ :=
  Bundle.ContMDiffRiemannianMetric.relativeVolumeDensity
    TauCeti.sphereRoundMetric (smoothMetric P hd β hβ) u

theorem continuous_smoothJacobian (hd : 1 ≤ d) {β : ℝ} (hβ : smoothBetaThreshold P < β) :
    Continuous (smoothJacobian P hd β hβ) :=
  Bundle.ContMDiffRiemannianMetric.continuous_relativeVolumeDensity
    TauCeti.sphereRoundMetric (smoothMetric P hd β hβ)

theorem smoothJacobian_pos (hd : 1 ≤ d) {β : ℝ} (hβ : smoothBetaThreshold P < β)
    (u : SmoothSphere d) :
    0 < smoothJacobian P hd β hβ u :=
  Bundle.ContMDiffRiemannianMetric.relativeVolumeDensity_pos
    TauCeti.sphereRoundMetric (smoothMetric P hd β hβ) u

/-- Riemannian volume on `SmoothBoundary P hd β hβ` is the pushforward along `smoothBoundaryMap`
of `sphereRoundVolume d` weighted by `smoothJacobian`. -/
theorem riemannianVolume_smoothBoundary_eq_map_withDensity (hd : 3 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) :
    TauCeti.riemannianVolume (𝓡 (d - 1)) (SmoothBoundary P hd β hβ) =
      Measure.map (smoothBoundaryMap P hd β hβ)
        ((sphereRoundVolume d).withDensity fun u ↦
          ENNReal.ofReal (smoothJacobian P (by omega) β hβ u)) := by
  let g₀ : ContMDiffRiemannianMetric (𝓡 (d - 1)) ω (Euc (d - 1))
      (fun u : SmoothSphere d ↦ TangentSpace (𝓡 (d - 1)) u) :=
    TauCeti.sphereRoundMetric
  let g_β := smoothMetric P (by omega) β hβ
  rw [Bundle.ContMDiffRiemannianMetric.riemannianVolume_eq_map_withDensity_relativeVolumeDensity
    g₀ g_β]
  have hmp := (TauCeti.WithMetric.measurePreserving_ofWithMetric g₀).map_eq
  have hemb_of : MeasurableEmbedding (TauCeti.WithMetric.ofWithMetric :
      TauCeti.WithMetric g₀ → SmoothSphere d) :=
    TauCeti.WithMetric.measurableEmbedding_ofWithMetric g₀
  have hemb_to : MeasurableEmbedding (TauCeti.WithMetric.toWithMetric g₀) :=
    TauCeti.WithMetric.measurableEmbedding_toWithMetric g₀
  have hvol_eq : TauCeti.riemannianVolume (𝓡 (d - 1)) (TauCeti.WithMetric g₀) =
      Measure.map (TauCeti.WithMetric.toWithMetric g₀) (sphereRoundVolume d) := by
    rw [sphereRoundVolume, ← hmp, Measure.map_map hemb_to.measurable hemb_of.measurable]
    have hcomp : TauCeti.WithMetric.toWithMetric g₀ ∘ TauCeti.WithMetric.ofWithMetric = id :=
      funext (TauCeti.WithMetric.toWithMetric_ofWithMetric g₀)
    rw [hcomp, Measure.map_id]
  rw [hvol_eq]
  ext s hs
  have hemb_ι := TauCeti.WithMetric.measurableEmbedding_toWithMetric_ofWithMetric g₀ g_β
  have hemb_toβ : MeasurableEmbedding (smoothBoundaryMap P hd β hβ) :=
    TauCeti.WithMetric.measurableEmbedding_toWithMetric g_β
  rw [Measure.map_apply hemb_ι.measurable hs, Measure.map_apply hemb_toβ.measurable hs,
    withDensity_apply _ (hemb_ι.measurable hs), withDensity_apply _ (hemb_toβ.measurable hs),
    Measure.restrict_map hemb_to.measurable (hemb_ι.measurable hs),
    lintegral_map
      (f := fun a : TauCeti.WithMetric g₀ ↦
        ENNReal.ofReal (g₀.relativeVolumeDensity g_β a.ofWithMetric))
      (((continuous_smoothJacobian P (by omega) hβ).comp
        TauCeti.WithMetric.continuous_ofWithMetric).measurable.ennreal_ofReal)
      hemb_to.measurable]
  rfl

/-- Shared Gram determinant identity for radial hypersurfaces $u \mapsto c + r(u) w_u$ over an
orthonormal basis of $T_u S^{d-1}$ (`2 ≤ d`). -/
private theorem radialSurface_gram_det {hd : 2 ≤ d} (u : SmoothSphere d) {r : ℝ} (hr : 0 < r)
    (g : Euc d) (hcg : 0 < ⟪g, r • eucSuccEquiv d (Nat.one_le_of_lt hd) u.1⟫)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hcard : Fintype.card ι = d - 1)
    (b : OrthonormalBasis ι ℝ (TangentSpace (𝓡 (d - 1)) u))
    (D : TangentSpace (𝓡 (d - 1)) u →ₗ[ℝ] Euc d)
    (hD : ∀ v, D v =
      (-(r ^ 2 / ⟪g, r • eucSuccEquiv d (Nat.one_le_of_lt hd) u.1⟫) *
        ⟪g, eucSuccEquiv d (Nat.one_le_of_lt hd)
          (mvfderiv (𝓡 (d - 1)) ((↑) : SmoothSphere d → Euc ((d - 1) + 1)) u v)⟫) •
        eucSuccEquiv d (Nat.one_le_of_lt hd) u.1 +
      r • eucSuccEquiv d (Nat.one_le_of_lt hd)
        (mvfderiv (𝓡 (d - 1)) ((↑) : SmoothSphere d → Euc ((d - 1) + 1)) u v)) :
    (Matrix.of fun i j ↦ ⟪D (b i), D (b j)⟫).det =
      (r ^ d * ‖g‖ / ⟪g, r • eucSuccEquiv d (Nat.one_le_of_lt hd) u.1⟫) ^ 2 := by
  have hd1 : 1 ≤ d := Nat.one_le_of_lt hd
  set w := eucSuccEquiv d hd1 u.1
  set c_g := ⟪g, r • w⟫
  let α : ι → ℝ := fun i ↦
    -(r / c_g) *
      ⟪g, eucSuccEquiv d hd1
        (mvfderiv (𝓡 (d - 1)) ((↑) : SmoothSphere d → Euc ((d - 1) + 1)) u (b i))⟫
  have hmat : (Matrix.of fun i j ↦ ⟪D (b i), D (b j)⟫) =
      (r ^ 2) • (1 + Matrix.replicateCol Unit α * Matrix.replicateRow Unit α) := by
    ext i j
    rw [Matrix.of_apply, hD (b i), hD (b j)]
    set dbi := mvfderiv (𝓡 (d - 1)) ((↑) : SmoothSphere d → Euc ((d - 1) + 1)) u (b i)
    set dbj := mvfderiv (𝓡 (d - 1)) ((↑) : SmoothSphere d → Euc ((d - 1) + 1)) u (b j)
    have hw_norm : ‖w‖ = 1 := smoothSphere_norm_eucSuccEquiv hd1 u
    have horth_i : ⟪w, eucSuccEquiv d hd1 dbi⟫ = 0 := by
      dsimp only [w]
      rw [LinearIsometryEquiv.inner_map_map]
      exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere u (b i)
    have horth_i' : ⟪eucSuccEquiv d hd1 dbi, w⟫ = 0 := by
      rw [real_inner_comm]
      exact horth_i
    have horth_j : ⟪w, eucSuccEquiv d hd1 dbj⟫ = 0 := by
      dsimp only [w]
      rw [LinearIsometryEquiv.inner_map_map]
      exact TauCeti.inner_coe_mvfderiv_subtypeVal_sphere u (b j)
    have hbij : ⟪eucSuccEquiv d hd1 dbi, eucSuccEquiv d hd1 dbj⟫ =
        if i = j then 1 else 0 := by
      rw [LinearIsometryEquiv.inner_map_map, ← TauCeti.inner_tangentSpace_sphere]
      exact orthonormal_iff_ite.mp b.orthonormal i j
    rw [inner_add_left, inner_add_right, inner_add_right]
    simp only [real_inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
      hw_norm, horth_i', horth_j, hbij, mul_zero,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
      Fintype.univ_punit, Finset.sum_singleton, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, smul_eq_mul]
    dsimp only [α, dbi, dbj]
    split_ifs <;> ring
  have hα_dot : α ⬝ᵥ α = (r / c_g) ^ 2 * ‖g‖ ^ 2 - 1 := by
    let g_sph : Euc ((d - 1) + 1) := (eucSuccEquiv d hd1).symm g
    let g_perp_val : Euc ((d - 1) + 1) := g_sph - ⟪u.1, g_sph⟫ • u.1
    have hg_perp_mem : g_perp_val ∈ (ℝ ∙ u.1)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
      simp only [g_perp_val, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        mem_sphere_zero_iff_norm.mp u.2, one_pow, mul_one, sub_self]
    let g_perp : (ℝ ∙ u.1)ᗮ := ⟨g_perp_val, hg_perp_mem⟩
    let b_perp : OrthonormalBasis ι ℝ (ℝ ∙ u.1)ᗮ := b.map (TauCeti.sphereTangentEquiv u)
    have hparseval := b_perp.sum_sq_inner_right g_perp
    have hterm_eq : ∀ i, ⟪g, eucSuccEquiv d hd1
        (mvfderiv (𝓡 (d - 1)) ((↑) : SmoothSphere d → Euc ((d - 1) + 1)) u (b i))⟫ =
        ⟪b_perp i, g_perp⟫ := by
      intro i
      have hbi_val : (b_perp i : Euc ((d - 1) + 1)) =
          mvfderiv (𝓡 (d - 1)) ((↑) : SmoothSphere d → Euc ((d - 1) + 1)) u (b i) := by
        dsimp only [b_perp]
        rw [OrthonormalBasis.map_apply, TauCeti.coe_sphereTangentEquiv_apply,
          mvfderiv_apply_eq_mfderiv_apply]
      have horth_bi : ⟪(b_perp i : Euc ((d - 1) + 1)), u.1⟫ = 0 := by
        rw [real_inner_comm]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b_perp i).2
      change ⟪g, eucSuccEquiv d hd1 _⟫ = ⟪(b_perp i : Euc ((d - 1) + 1)), g_perp_val⟫
      rw [hbi_val]
      simp only [g_perp_val, inner_sub_right, inner_smul_right]
      rw [← hbi_val, horth_bi, mul_zero, sub_zero, hbi_val, real_inner_comm]
      dsimp only [g_sph]
      rw [← LinearIsometryEquiv.inner_map_map (eucSuccEquiv d hd1),
        LinearIsometryEquiv.apply_symm_apply]
    have hg_perp_sq : ‖g_perp‖ ^ 2 = ‖g‖ ^ 2 - (c_g / r) ^ 2 := by
      change ‖g_perp_val‖ ^ 2 = _
      have hdecomp : g_sph = ⟪u.1, g_sph⟫ • u.1 + g_perp_val := by simp [g_perp_val]
      have horth : ⟪⟪u.1, g_sph⟫ • u.1, g_perp_val⟫ = 0 := by
        rw [real_inner_smul_left,
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp hg_perp_mem, mul_zero]
      have hnorm_gsph : ‖g_sph‖ = ‖g‖ := LinearIsometryEquiv.norm_map _ g
      have hpyth : ‖g_sph‖ ^ 2 = ⟪u.1, g_sph⟫ ^ 2 + ‖g_perp_val‖ ^ 2 := by
        conv_lhs => rw [hdecomp]
        rw [norm_add_sq_real, horth, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          mem_sphere_zero_iff_norm.mp u.2]
        ring
      have hin_ug : ⟪u.1, g_sph⟫ = c_g / r := by
        dsimp only [c_g, w, g_sph]
        rw [inner_smul_right, ← LinearIsometryEquiv.inner_map_map (eucSuccEquiv d hd1),
          LinearIsometryEquiv.apply_symm_apply, real_inner_comm]
        field_simp [hr.ne']
      rw [hnorm_gsph, hin_ug] at hpyth
      linarith
    have hsum_α : α ⬝ᵥ α = (r / c_g) ^ 2 * ∑ i, ⟪b_perp i, g_perp⟫ ^ 2 := by
      simp only [dotProduct, α, hterm_eq]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum_α, hparseval, hg_perp_sq]
    field_simp [hr.ne', hcg.ne']
  rw [hmat, Matrix.det_smul, hcard, Matrix.det_one_add_replicateCol_mul_replicateRow, hα_dot]
  have hpow : (r ^ 2) ^ (d - 1) * ((r / c_g) ^ 2 * ‖g‖ ^ 2) =
      (r ^ d * ‖g‖ / c_g) ^ 2 := by
    have hrad_pow : (r ^ 2) ^ (d - 1) * r ^ 2 = (r ^ d) ^ 2 := by
      rw [← pow_mul, ← pow_add, ← pow_mul]
      congr 1
      omega
    calc (r ^ 2) ^ (d - 1) * ((r / c_g) ^ 2 * ‖g‖ ^ 2)
        = ((r ^ 2) ^ (d - 1) * r ^ 2) * ‖g‖ ^ 2 / c_g ^ 2 := by
          field_simp [hcg.ne']
      _ = (r ^ d) ^ 2 * ‖g‖ ^ 2 / c_g ^ 2 := by rw [hrad_pow]
      _ = (r ^ d * ‖g‖ / c_g) ^ 2 := by ring
  linarith [hpow]

/-- **Explicit Closed Form of `smoothJacobian`**:
$J_\beta(u) = \dfrac{\rho_\beta(u)^d\,\|\nabla\Phi_\beta(y_\beta(u))\|}{\langle
\nabla\Phi_\beta(y_\beta(u)), y_\beta(u)\rangle}$. -/
theorem smoothJacobian_eq (hd : 2 ≤ d) {β : ℝ} (hβ : smoothBetaThreshold P < β)
    (u : SmoothSphere d) :
    smoothJacobian P (Nat.one_le_of_lt hd) β hβ u =
      smoothRadius P (Nat.one_le_of_lt hd) β hβ u ^ d *
        ‖lseGrad P β
          (smoothRadius P (Nat.one_le_of_lt hd) β hβ u •
            eucSuccEquiv d (Nat.one_le_of_lt hd) u.1)‖ /
        ⟪lseGrad P β
          (smoothRadius P (Nat.one_le_of_lt hd) β hβ u •
            eucSuccEquiv d (Nat.one_le_of_lt hd) u.1),
          smoothRadius P (Nat.one_le_of_lt hd) β hβ u •
            eucSuccEquiv d (Nat.one_le_of_lt hd) u.1⟫ := by
  have hd1 : 1 ≤ d := Nat.one_le_of_lt hd
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 (d - 1)) u)
  rw [smoothJacobian, b.toBasis.relativeVolumeDensity_eq_sqrt_det_of_orthonormal fun i j ↦ by
    simp only [OrthonormalBasis.coe_toBasis]
    rw [TauCeti.sphereRoundMetric_inner, ← TauCeti.inner_tangentSpace_sphere]
    exact orthonormal_iff_ite.mp b.orthonormal i j]
  set r := smoothRadius P hd1 β hβ u
  set y := r • eucSuccEquiv d hd1 u.1
  set g := lseGrad P β y
  have hr_pos : 0 < r := smoothRadius_pos P hd1 hβ u
  have hcg_pos : 0 < ⟪g, y⟫ := by
    have := inner_lseGrad_self_ge_on_levelSet P hd1 hβ (lseShiftedPotential_smoothRadius P hd1 hβ u)
    linarith [boundaryInradius_pos P]
  have hcard : Fintype.card (Fin (Module.finrank ℝ (TangentSpace (𝓡 (d - 1)) u))) = d - 1 := by
    rw [Fintype.card_fin]
    exact finrank_euclideanSpace_fin
  have hdet := radialSurface_gram_det (hd := hd) u hr_pos g hcg_pos hcard b
    (mvfderiv (𝓡 (d - 1)) (smoothRadialMap P hd1 β hβ) u).toLinearMap fun v ↦ by
      change mvfderiv (𝓡 (d - 1)) (smoothRadialMap P hd1 β hβ) u v = _
      rw [mvfderiv_smoothRadialMap_apply P hd1 hβ u v, mvfderiv_smoothRadius_apply P hd1 hβ u v]
  have hmat_eq : (Matrix.of fun i j ↦
      (smoothMetric P hd1 β hβ).inner u (b.toBasis i) (b.toBasis j)) =
      Matrix.of fun i j ↦
        ⟪(mvfderiv (𝓡 (d - 1)) (smoothRadialMap P hd1 β hβ) u).toLinearMap (b i),
          (mvfderiv (𝓡 (d - 1)) (smoothRadialMap P hd1 β hβ) u).toLinearMap (b j)⟫ := by
    ext i j
    simp [smoothMetric_inner]
  rw [hmat_eq, hdet, Real.sqrt_sq (by positivity)]

/-- Uniform $\beta$-independent $L^\infty$ bound on `smoothJacobian`. -/
theorem smoothJacobian_le (hd : 2 ≤ d) {β : ℝ} (hβ : smoothBetaThreshold P < β)
    (u : SmoothSphere d) :
    smoothJacobian P (Nat.one_le_of_lt hd) β hβ u ≤
      8 * boundaryCircumradius P ^ d * (1 + 2 * boundaryCircumradius P) /
        (5 * boundaryInradius P) := by
  have hd1 : 1 ≤ d := Nat.one_le_of_lt hd
  rw [smoothJacobian_eq P hd hβ u]
  set r := smoothRadius P hd1 β hβ u
  set y := r • eucSuccEquiv d hd1 u.1
  set g := lseGrad P β y
  have hr_pos := smoothRadius_pos P hd1 hβ u
  have hr_le : r ≤ boundaryCircumradius P :=
    (smoothRadius_mem_Icc_polytopeRadius P hd hβ u).2.trans
      (polytopeRadius_le_boundaryCircumradius P hd1 u)
  have hg_le : ‖g‖ ≤ 1 + 2 * boundaryCircumradius P :=
    norm_lseGrad_le P hd1 ((one_le_smoothBetaThreshold P).trans hβ.le) (by
      dsimp only [y]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, smoothSphere_norm_eucSuccEquiv, mul_one]
      linarith [boundaryCircumradius_pos P])
  have hgy_ge := inner_lseGrad_self_ge_on_levelSet P hd1 hβ
    (lseShiftedPotential_smoothRadius P hd1 hβ u)
  have hr_in := boundaryInradius_pos P
  have hr_out := boundaryCircumradius_pos P
  have hgy_pos : 0 < ⟪g, y⟫ := by linarith
  have hnum_le : r ^ d * ‖g‖ ≤ boundaryCircumradius P ^ d * (1 + 2 * boundaryCircumradius P) :=
    mul_le_mul (pow_le_pow_left₀ hr_pos.le hr_le d) hg_le (norm_nonneg g) (by positivity)
  calc r ^ d * ‖g‖ / ⟪g, y⟫
      ≤ (boundaryCircumradius P ^ d * (1 + 2 * boundaryCircumradius P)) / ⟪g, y⟫ :=
        div_le_div_of_nonneg_right hnum_le hgy_pos.le
    _ ≤ (boundaryCircumradius P ^ d * (1 + 2 * boundaryCircumradius P)) /
          (5 / 8 * boundaryInradius P) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hgy_ge
    _ = 8 * boundaryCircumradius P ^ d * (1 + 2 * boundaryCircumradius P) /
          (5 * boundaryInradius P) := by
        field_simp [hr_in.ne']

/-- Polyhedral radial surface-area Jacobian $J_P : S^{d-1} \to (0, \infty)$:
on each spherical facet $M_F = \Psi_P^{-1}(F)$, $J_P(u) = \rho_P(u)^d / b_F$ (defined canonically
across `P.facets` via `Finset.sup'`). -/
def polytopeJacobian (hd : 2 ≤ d) (u : SmoothSphere d) : ℝ :=
  P.facets.sup' (facets_nonempty P (Nat.one_le_of_lt hd)) fun F ↦
    if (polytopeRadialHomeomorph P hd u).val ∈ F.carrier then
      polytopeRadius P (Nat.one_le_of_lt hd) u ^ d / facetSupport P F
    else 0

theorem measurable_polytopeJacobian (hd : 2 ≤ d) :
    Measurable (polytopeJacobian P hd) := by
  let term : P.Facet → SmoothSphere d → ℝ := fun F u ↦
    if (polytopeRadialHomeomorph P hd u).val ∈ F.carrier then
      polytopeRadius P (Nat.one_le_of_lt hd) u ^ d / facetSupport P F
    else 0
  have hterm_meas : ∀ F : P.Facet, Measurable (term F) := fun F ↦ by
    have hM_closed : IsClosed {u : SmoothSphere d |
        (polytopeRadialHomeomorph P hd u).val ∈ F.carrier} :=
      F.isClosed.preimage
        ((BoundaryPoint.lipschitzWith_one_val P).continuous.comp
          (polytopeRadialHomeomorph P hd).continuous)
    have hcont_r : Continuous (polytopeRadius P (Nat.one_le_of_lt hd)) := by
      have hval_cont : Continuous fun u : SmoothSphere d ↦
          ‖(polytopeRadialHomeomorph P hd u).val - boundaryCenter P‖ :=
        (((BoundaryPoint.lipschitzWith_one_val P).continuous.comp
          (polytopeRadialHomeomorph P hd).continuous).sub continuous_const).norm
      refine hval_cont.congr fun u ↦ ?_
      rw [val_polytopeRadialHomeomorph_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (polytopeRadius_pos P (Nat.one_le_of_lt hd) u), smoothSphere_norm_eucSuccEquiv,
        mul_one]
    exact Measurable.ite hM_closed.measurableSet
      ((hcont_r.pow d).div_const (facetSupport P F)).measurable measurable_const
  have hsup_meas : ∀ (s : Finset P.Facet) (hs : s.Nonempty),
      Measurable (fun u ↦ s.sup' hs (fun F ↦ term F u)) := by
    intro s hs
    induction s using Finset.cons_induction with
    | empty => exact (Finset.not_nonempty_empty hs).elim
    | cons a s ha ih =>
      rcases s.eq_empty_or_nonempty with rfl | hs_ne
      · simpa using hterm_meas a
      · have hfn : (fun u ↦ (Finset.cons a s ha).sup' hs (fun F ↦ term F u)) =
            fun u ↦ max (term a u) (s.sup' hs_ne (fun F ↦ term F u)) :=
          funext fun u ↦ Finset.sup'_cons hs_ne _
        rw [hfn]
        exact continuous_max.measurable.comp ((hterm_meas a).prodMk (ih hs_ne))
  exact hsup_meas P.facets (facets_nonempty P (Nat.one_le_of_lt hd))

theorem polytopeJacobian_nonneg (hd : 2 ≤ d) (u : SmoothSphere d) :
    0 ≤ polytopeJacobian P hd u := by
  obtain ⟨F, hF, huF⟩ := Set.mem_iUnion₂.mp
    (P.frontier_eq_biUnion_facets ▸ (polytopeRadialHomeomorph P hd u).2)
  have hpos : 0 ≤ polytopeRadius P (Nat.one_le_of_lt hd) u ^ d / facetSupport P F :=
    div_nonneg (pow_nonneg (polytopeRadius_pos P (Nat.one_le_of_lt hd) u).le d)
      (facetSupport_pos P F).le
  refine hpos.trans ?_
  unfold polytopeJacobian
  have hterm : (if (polytopeRadialHomeomorph P hd u).val ∈ F.carrier then
      polytopeRadius P (Nat.one_le_of_lt hd) u ^ d / facetSupport P F else 0) =
      polytopeRadius P (Nat.one_le_of_lt hd) u ^ d / facetSupport P F :=
    ite_eq_left huF
  rw [← hterm]
  exact Finset.le_sup' (f := fun G : P.Facet ↦
    if (polytopeRadialHomeomorph P hd u).val ∈ G.carrier then
      polytopeRadius P (Nat.one_le_of_lt hd) u ^ d / facetSupport P G else 0) hF

theorem polytopeJacobian_le (hd : 2 ≤ d) (u : SmoothSphere d) :
    polytopeJacobian P hd u ≤ boundaryCircumradius P ^ d / boundaryInradius P := by
  have hd1 : 1 ≤ d := Nat.one_le_of_lt hd
  unfold polytopeJacobian
  rw [Finset.sup'_le_iff]
  intro F _
  split_ifs with hmem
  · have hr_le := polytopeRadius_le_boundaryCircumradius P hd1 u
    have hr_pos := polytopeRadius_pos P hd1 u
    have hb_ge := boundaryInradius_le_facetSupport P F
    have hb_pos := facetSupport_pos P F
    have hr_in := boundaryInradius_pos P
    calc polytopeRadius P hd1 u ^ d / facetSupport P F
        ≤ boundaryCircumradius P ^ d / facetSupport P F :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hr_pos.le hr_le d) hb_pos.le
      _ ≤ boundaryCircumradius P ^ d / boundaryInradius P :=
          div_le_div_of_nonneg_left (pow_nonneg (boundaryCircumradius_pos P).le d) hr_in hb_ge
  · have := boundaryCircumradius_pos P
    have := boundaryInradius_pos P
    positivity

theorem polytopeJacobian_eq_on_unique_facet (hd : 2 ≤ d) {F : P.Facet} (hF : F ∈ P.facets)
    {u : SmoothSphere d} (huF : (polytopeRadialHomeomorph P hd u).val ∈ F.carrier)
    (huniq : ∀ G ∈ P.facets, G ≠ F → (polytopeRadialHomeomorph P hd u).val ∉ G.carrier) :
    polytopeJacobian P hd u =
      polytopeRadius P (Nat.one_le_of_lt hd) u ^ d / facetSupport P F := by
  have hd1 : 1 ≤ d := Nat.one_le_of_lt hd
  apply le_antisymm
  · unfold polytopeJacobian
    rw [Finset.sup'_le_iff]
    intro G hG
    by_cases hGF : G = F
    · subst hGF
      rw [ite_eq_left huF]
    · rw [ite_eq_right (huniq G hG hGF)]
      exact div_nonneg (pow_nonneg (polytopeRadius_pos P hd1 u).le d) (facetSupport_pos P F).le
  · unfold polytopeJacobian
    have hterm : (if (polytopeRadialHomeomorph P hd u).val ∈ F.carrier then
        polytopeRadius P hd1 u ^ d / facetSupport P F else 0) =
        polytopeRadius P hd1 u ^ d / facetSupport P F :=
      ite_eq_left huF
    rw [← hterm]
    exact Finset.le_sup' (f := fun G : P.Facet ↦
      if (polytopeRadialHomeomorph P hd u).val ∈ G.carrier then
        polytopeRadius P hd1 u ^ d / facetSupport P G else 0) hF

/-- Characterization of facet membership via the outward normal hyperplane:
for $x \in P$, $x \in F \iff \langle u_F, x - c\rangle = b_F$. -/
theorem mem_facet_iff_inner_eq (F : P.Facet) {x : Euc d} (hxP : x ∈ P.carrier) :
    x ∈ F.carrier ↔ ⟪facetNormal P F, x - boundaryCenter P⟫ = facetSupport P F := by
  refine ⟨inner_facetNormal_eq_on_facet P F, fun hx_eq ↦ ?_⟩
  obtain ⟨y₀, hy₀⟩ := F.nonempty
  have hy₀_eq := inner_facetNormal_eq_on_facet P F hy₀
  -- Show `affineSpan ℝ F.carrier = AffineSubspace.mk' y₀ (ℝ ∙ facetNormal P F)ᗮ`:
  let H : AffineSubspace ℝ (Euc d) := AffineSubspace.mk' y₀ (ℝ ∙ facetNormal P F)ᗮ
  have hF_sub_H : F.carrier ⊆ (H : Set (Euc d)) := by
    intro y hy
    change y ∈ H
    rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_orthogonal_singleton_iff_inner_right]
    have hy_eq := inner_facetNormal_eq_on_facet P F hy
    have hdiff : y - y₀ = (y - boundaryCenter P) - (y₀ - boundaryCenter P) := by abel
    rw [hdiff, inner_sub_right, hy_eq, hy₀_eq, sub_self]
  have hspan_le : affineSpan ℝ F.carrier ≤ H := affineSpan_le.mpr hF_sub_H
  have hdim_F : Module.finrank ℝ (affineSpan ℝ F.carrier).direction = d - 1 := by
    rw [direction_affineSpan]
    have := F.finrank_add_one
    omega
  have hdim_H : Module.finrank ℝ H.direction = d - 1 := by
    rw [AffineSubspace.direction_mk']
    have htot := (ℝ ∙ facetNormal P F).finrank_add_finrank_orthogonal
    have hu_ne : facetNormal P F ≠ 0 := by
      intro h0
      have := norm_facetNormal P F
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    rw [finrank_span_singleton hu_ne, finrank_euclideanSpace_fin] at htot
    omega
  have hdir_eq : (affineSpan ℝ F.carrier).direction = H.direction :=
    Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hspan_le)
      (hdim_F.trans hdim_H.symm)
  have hspan_eq : affineSpan ℝ F.carrier = H :=
    AffineSubspace.ext_of_direction_eq hdir_eq
      ⟨y₀, subset_affineSpan ℝ F.carrier hy₀, AffineSubspace.self_mem_mk' _ _⟩
  have hx_H : x ∈ H := by
    rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_orthogonal_singleton_iff_inner_right]
    have hdiff : x - y₀ = (x - boundaryCenter P) - (y₀ - boundaryCenter P) := by abel
    rw [hdiff, inner_sub_right, hx_eq, hy₀_eq, sub_self]
  have hx_span : x ∈ affineSpan ℝ F.carrier := hspan_eq.symm ▸ hx_H
  obtain ⟨ℓ, hℓ⟩ := F.isExposed F.nonempty
  have hy₀_mem : y₀ ∈ {z ∈ P.carrier | ∀ w ∈ P.carrier, ℓ w ≤ ℓ z} := hℓ ▸ hy₀
  have hℓ_on : Set.EqOn ℓ.toLinearMap.toAffineMap
      (AffineMap.const ℝ (Euc d) (ℓ y₀)) F.carrier := fun y hy ↦ by
    have hy_mem : y ∈ {z ∈ P.carrier | ∀ w ∈ P.carrier, ℓ w ≤ ℓ z} := hℓ ▸ hy
    exact le_antisymm (hy₀_mem.2 y hy_mem.1) (hy_mem.2 y₀ hy₀_mem.1)
  have hℓ_x : ℓ x = ℓ y₀ := AffineMap.eqOn_affineSpan hℓ_on hx_span
  rw [hℓ]
  exact ⟨hxP, fun w hw ↦ (hy₀_mem.2 w hw).trans_eq hℓ_x.symm⟩

/-- Area formula on each spherical facet $M_F = \{u \in S^{d-1} : \Psi_P(u) \in F\}$:
for any measurable $S \subseteq M_F$,
$\mathcal{H}^{d-1}(\Psi_P '' S) = \int^-_{u \in S} (\rho_P(u)^d / b_F)\,d\mathrm{vol}_{S^{d-1}}$.
-/
private theorem facet_euclideanHausdorffMeasure_eq_setLIntegral (hd : 2 ≤ d) (F : P.Facet)
    {S : Set (SmoothSphere d)} (hS_meas : MeasurableSet S)
    (hS_sub : ∀ u ∈ S, (polytopeRadialHomeomorph P hd u).val ∈ F.carrier) :
    (μHE[d - 1] : Measure (Euc d)) ((fun u ↦ (polytopeRadialHomeomorph P hd u).val) '' S) =
      ∫⁻ u in S,
        ENNReal.ofReal (polytopeRadius P (Nat.one_le_of_lt hd) u ^ d / facetSupport P F)
        ∂sphereRoundVolume d := by
  have hd1 : 1 ≤ d := Nat.one_le_of_lt hd
  -- Smooth radial-to-hyperplane parametrization `Ψ_F u = c + (b_F / ⟪u_F, w_u⟫) • w_u`
  -- on the open hemisphere `U_F = {u : SmoothSphere d | 0 < ⟪u_F, w_u⟫}`:
  let rF : SmoothSphere d → ℝ := fun u ↦
    facetSupport P F / ⟪facetNormal P F, eucSuccEquiv d hd1 u.1⟫
  let ΨF : SmoothSphere d → Euc d := fun u ↦
    boundaryCenter P + rF u • eucSuccEquiv d hd1 u.1
  let UF : Set (SmoothSphere d) :=
    {u : SmoothSphere d | 0 < ⟪facetNormal P F, eucSuccEquiv d hd1 u.1⟫}
  have hUF_open : IsOpen UF :=
    isOpen_lt continuous_const
      (continuous_const.inner ((eucSuccEquiv d hd1).continuous.comp continuous_subtype_val))
  have hS_UF : S ⊆ UF := by
    intro u hu
    have huF := hS_sub u hu
    have heq := inner_facetNormal_eq_on_facet P F huF
    rw [val_polytopeRadialHomeomorph_apply, add_sub_cancel_left, inner_smul_right] at heq
    have hr_pos := polytopeRadius_pos P hd1 u
    have hb_pos := facetSupport_pos P F
    show 0 < ⟪facetNormal P F, eucSuccEquiv d hd1 u.1⟫
    nlinarith
  have hrF_eq_on_S : ∀ u ∈ S, rF u = polytopeRadius P hd1 u := by
    intro u hu
    have huF := hS_sub u hu
    have heq := inner_facetNormal_eq_on_facet P F huF
    rw [val_polytopeRadialHomeomorph_apply, add_sub_cancel_left, inner_smul_right] at heq
    have hpos : 0 < ⟪facetNormal P F, eucSuccEquiv d hd1 u.1⟫ := hS_UF hu
    dsimp only [rF]
    rw [← heq]
    field_simp [hpos.ne']
  have hΨF_eq_on_S : Set.EqOn ΨF (fun u ↦ (polytopeRadialHomeomorph P hd u).val) S := by
    intro u hu
    dsimp only [ΨF]
    rw [val_polytopeRadialHomeomorph_apply, hrF_eq_on_S u hu]
  have hΨF_inj : InjOn ΨF UF := by
    intro u₁ hu₁ u₂ hu₂ h
    have hr₁ : 0 < rF u₁ := div_pos (facetSupport_pos P F) hu₁
    have hr₂ : 0 < rF u₂ := div_pos (facetSupport_pos P F) hu₂
    have hsub : rF u₁ • eucSuccEquiv d hd1 u₁.1 = rF u₂ • eucSuccEquiv d hd1 u₂.1 :=
      add_left_cancel h
    have hn := congrArg norm hsub
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr₁, abs_of_pos hr₂,
      smoothSphere_norm_eucSuccEquiv, smoothSphere_norm_eucSuccEquiv, mul_one, mul_one] at hn
    rw [hn] at hsub
    exact Subtype.ext ((eucSuccEquiv d hd1).injective (smul_right_injective _ hr₂.ne' hsub))
  have hpole_case : ∀ (v : SmoothSphere d) {T : Set (SmoothSphere d)},
      MeasurableSet T → T ⊆ S → (∀ u ∈ T, u ≠ v) →
      (μHE[d - 1] : Measure (Euc d)) (ΨF '' T) =
        ∫⁻ u in T, ENNReal.ofReal (rF u ^ d / facetSupport P F) ∂sphereRoundVolume d := by
    intro v T hT_meas hTS hTv
    let e_v := stereographic' (d - 1) v
    let f_v : Euc (d - 1) → SmoothSphere d := e_v.symm
    let A : Set (Euc (d - 1)) := f_v ⁻¹' T
    have hf_v_cmdiff : ContMDiff 𝓘(ℝ, Euc (d - 1)) (𝓡 (d - 1)) ∞ f_v :=
      (TauCeti.isSmoothEmbedding_stereographic'_symm v).contMDiff
    have hA_meas : MeasurableSet A := hT_meas.preimage hf_v_cmdiff.continuous.measurable
    have hf_v_image : f_v '' A = T := by
      refine Set.image_preimage_eq_of_subset fun u hu ↦ ?_
      have hu_src : u ∈ e_v.source := by simpa [e_v] using hTv u hu
      exact ⟨e_v u, e_v.left_inv hu_src⟩
    have hf_v_inj : InjOn f_v A := e_v.symm.injOn.mono (by simp [e_v])
    let Φ : Euc (d - 1) → Euc d := ΨF ∘ f_v
    have hΦ_image : Φ '' A = ΨF '' T := by rw [Set.image_comp, hf_v_image]
    have hΦ_inj : InjOn Φ A := hΨF_inj.comp hf_v_inj fun y hy ↦ hS_UF (hTS hy)
    let b_euc := stdOrthonormalBasis ℝ (Euc (d - 1))
    have hb_haar : b_euc.toBasis.addHaar = (volume : Measure (Euc (d - 1))) :=
      b_euc.addHaar_eq_volume
    have hΨF_mdiff : ∀ u ∈ UF, MDifferentiableAt (𝓡 (d - 1)) 𝓘(ℝ, Euc d) ΨF u ∧
        ∀ w : TangentSpace (𝓡 (d - 1)) u,
          mvfderiv (𝓡 (d - 1)) ΨF u w =
            (-(rF u ^ 2 / facetSupport P F) *
              ⟪facetNormal P F, eucSuccEquiv d hd1
                (mvfderiv (𝓡 (d - 1)) ((↑) : SmoothSphere d → Euc ((d - 1) + 1)) u w)⟫) •
              eucSuccEquiv d hd1 u.1 +
            rF u • eucSuccEquiv d hd1
              (mvfderiv (𝓡 (d - 1)) ((↑) : SmoothSphere d → Euc ((d - 1) + 1)) u w) := by
      intro u hu
      have hu_pos : 0 < ⟪facetNormal P F, eucSuccEquiv d hd1 u.1⟫ := hu
      have hw_mdiff : MDifferentiableAt (𝓡 (d - 1)) 𝓘(ℝ, Euc d)
          (fun q : SmoothSphere d ↦ eucSuccEquiv d hd1 q.1) u :=
        (((eucSuccEquiv d hd1).toContinuousLinearEquiv.contDiff.contMDiff.comp
          (contMDiff_coe_sphere (m := ∞)) u).of_le (by simp)).mdifferentiableAt one_ne_zero
      have hin_mdiff : MDifferentiableAt (𝓡 (d - 1)) 𝓘(ℝ)
          (fun q : SmoothSphere d ↦ ⟪facetNormal P F, eucSuccEquiv d hd1 q.1⟫) u :=
        ((innerSL ℝ (facetNormal P F)).differentiableAt.mdifferentiableAt).comp u hw_mdiff
      have hrF_mdiff : MDifferentiableAt (𝓡 (d - 1)) 𝓘(ℝ) rF u := by
        have hfn : rF = fun q ↦ facetSupport P F *
            (⟪facetNormal P F, eucSuccEquiv d hd1 q.1⟫)⁻¹ :=
          funext fun _ ↦ div_eq_mul_inv _ _
        rw [hfn]
        exact mdifferentiableAt_const.mul
          (((contDiffAt_inv ℝ hu_pos.ne' (n := 1)).contMDiffAt.mdifferentiableAt
            one_ne_zero).comp u hin_mdiff)
      have hΨ_mdiff : MDifferentiableAt (𝓡 (d - 1)) 𝓘(ℝ, Euc d) ΨF u :=
        mdifferentiableAt_const.add (hrF_mdiff.smul hw_mdiff)
      refine ⟨hΨ_mdiff, fun w ↦ ?_⟩
      have hw_deriv : mvfderiv (𝓡 (d - 1)) (fun q : SmoothSphere d ↦ eucSuccEquiv d hd1 q.1) u w =
          eucSuccEquiv d hd1
            (mvfderiv (𝓡 (d - 1)) ((↑) : SmoothSphere d → Euc ((d - 1) + 1)) u w) :=
        TauCeti.mvfderiv_comp_apply_of_differentiableAt
          (eucSuccEquiv d hd1).toContinuousLinearEquiv.toContinuousLinearMap.differentiableAt
          ((contMDiff_coe_sphere (m := 1) u).mdifferentiableAt one_ne_zero) w |>.trans
          (by rw [(eucSuccEquiv d hd1).toContinuousLinearEquiv.toContinuousLinearMap.fderiv]; rfl)
      have hin_deriv : mvfderiv (𝓡 (d - 1))
          (fun q : SmoothSphere d ↦ ⟪facetNormal P F, eucSuccEquiv d hd1 q.1⟫) u w =
          ⟪facetNormal P F, eucSuccEquiv d hd1
            (mvfderiv (𝓡 (d - 1)) ((↑) : SmoothSphere d → Euc ((d - 1) + 1)) u w)⟫ :=
        TauCeti.mvfderiv_comp_apply_of_differentiableAt
          (innerSL ℝ (facetNormal P F)).differentiableAt hw_mdiff w |>.trans
          (by rw [(innerSL ℝ (facetNormal P F)).fderiv, hw_deriv]; rfl)
      have hrF_deriv : mvfderiv (𝓡 (d - 1)) rF u w =
          -(rF u ^ 2 / facetSupport P F) *
            ⟪facetNormal P F, eucSuccEquiv d hd1
              (mvfderiv (𝓡 (d - 1)) ((↑) : SmoothSphere d → Euc ((d - 1) + 1)) u w)⟫ := by
        let inv_fn : ℝ → ℝ := fun s ↦ facetSupport P F * s⁻¹
        let in_fn : SmoothSphere d → ℝ := fun q ↦ ⟪facetNormal P F, eucSuccEquiv d hd1 q.1⟫
        have hfn : rF = inv_fn ∘ in_fn := funext fun _ ↦ div_eq_mul_inv _ _
        have h1d : HasDerivAt inv_fn
            (facetSupport P F * -((in_fn u) ^ 2)⁻¹) (in_fn u) :=
          (hasDerivAt_inv hu_pos.ne').const_mul (facetSupport P F)
        have hch := TauCeti.mvfderiv_comp_apply_of_differentiableAt
          (g := in_fn) (φ := inv_fn) h1d.differentiableAt hin_mdiff w
        conv_lhs => rw [hfn]
        rw [hch, h1d.hasFDerivAt.fderiv,
          ContinuousLinearMap.toSpanSingleton_apply, hin_deriv, smul_eq_mul]
        dsimp only [rF, in_fn]
        have hb_ne := (facetSupport_pos P F).ne'
        field_simp [hu_pos.ne', hb_ne]
      let F_smul : SmoothSphere d → Euc d := fun q ↦ rF q • eucSuccEquiv d hd1 q.1
      have hΨF_eq_add : ΨF = fun q ↦ F_smul q + boundaryCenter P :=
        funext fun q ↦ add_comm (boundaryCenter P) (F_smul q)
      have hsmul := congrArg (fun L ↦ L w) (mvfderiv_fun_smul hrF_mdiff hw_mdiff)
      rw [hΨF_eq_add, TauCeti.mvfderiv_add_const]
      dsimp only [F_smul] at hsmul ⊢
      rw [hsmul, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, hrF_deriv, hw_deriv, add_comm]
    have hΦ_diff_and_jac : ∀ y ∈ A, DifferentiableAt ℝ Φ y ∧
        Function.Injective (fderiv ℝ Φ y) ∧
        (fderiv ℝ Φ y).normDet =
          TauCeti.riemannianJacobian (I := 𝓡 (d - 1)) b_euc.toBasis f_v y *
            (rF (f_v y) ^ d / facetSupport P F) := by
      intro y hy
      set u := f_v y
      have hu_UF : u ∈ UF := hS_UF (hTS hy)
      have hu_pos : 0 < ⟪facetNormal P F, eucSuccEquiv d hd1 u.1⟫ := hu_UF
      obtain ⟨hΨ_md, hΨ_der⟩ := hΨF_mdiff u hu_UF
      have hf_md : MDifferentiableAt 𝓘(ℝ, Euc (d - 1)) (𝓡 (d - 1)) f_v y :=
        ((hf_v_cmdiff y).of_le (by simp)).mdifferentiableAt one_ne_zero
      have hΦ_md : MDifferentiableAt 𝓘(ℝ, Euc (d - 1)) 𝓘(ℝ, Euc d) Φ y :=
        hΨ_md.comp y hf_md
      have hΦ_diff : DifferentiableAt ℝ Φ y := mdifferentiableAt_iff_differentiableAt.mp hΦ_md
      set lam : ℝ := 4 / (‖y‖ ^ 2 + 4)
      have hlam_pos : 0 < lam := by dsimp [lam]; positivity
      let df_y : Euc (d - 1) →L[ℝ] TangentSpace (𝓡 (d - 1)) u :=
        mfderiv 𝓘(ℝ, Euc (d - 1)) (𝓡 (d - 1)) f_v y
      have hdf_inner : ∀ a b : Euc (d - 1), ⟪df_y a, df_y b⟫ = lam ^ 2 * ⟪a, b⟫ := fun a b ↦
        TauCeti.inner_mfderiv_stereographic'_symm v y a b
      let iso_lin : Euc (d - 1) →ₗᵢ[ℝ] TangentSpace (𝓡 (d - 1)) u :=
        { toLinearMap := lam⁻¹ • df_y.toLinearMap
          norm_map' := fun a ↦ by
            have hsq : ‖lam⁻¹ • df_y a‖ ^ 2 = ‖a‖ ^ 2 := by
              rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
                real_inner_smul_left, inner_smul_right, hdf_inner]
              field_simp [hlam_pos.ne']
            exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
      let b_tan : OrthonormalBasis (Fin (Module.finrank ℝ (Euc (d - 1)))) ℝ
          (TangentSpace (𝓡 (d - 1)) u) :=
        b_euc.map (iso_lin.toLinearIsometryEquiv rfl)
      have hb_tan_apply (i) : b_tan i = lam⁻¹ • df_y (b_euc i) := by
        rw [OrthonormalBasis.map_apply]
        rfl
      have hrjac : TauCeti.riemannianJacobian (I := 𝓡 (d - 1)) b_euc.toBasis f_v y =
          lam ^ (d - 1) := by
        rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram]
        have hgram_fv : Matrix.gram ℝ
            (fun i ↦ mfderiv 𝓘(ℝ, Euc (d - 1)) (𝓡 (d - 1)) f_v y (b_euc.toBasis i)) =
            (lam ^ 2) • (1 : Matrix (Fin (Module.finrank ℝ (Euc (d - 1)))) _ ℝ) := by
          ext i j
          simp only [Matrix.gram_apply, OrthonormalBasis.coe_toBasis]
          change ⟪df_y (b_euc i), df_y (b_euc j)⟫ = _
          rw [hdf_inner, orthonormal_iff_ite.mp b_euc.orthonormal i j, Matrix.smul_apply,
            Matrix.one_apply, smul_eq_mul]
        rw [hgram_fv, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin,
          finrank_euclideanSpace_fin, ← pow_mul, mul_comm 2 (d - 1), pow_mul,
          Real.sqrt_sq (pow_nonneg hlam_pos.le (d - 1))]
      have hfderiv_Φ (a : Euc (d - 1)) :
          fderiv ℝ Φ y a = mvfderiv (𝓡 (d - 1)) ΨF u (df_y a) := by
        have hc := mvfderiv_comp_apply y hΨ_md hf_md ((NormedSpace.fromTangentSpace y).symm a)
        rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] at hc
        exact hc.trans (congrArg (mvfderiv (𝓡 (d - 1)) ΨF u)
          (congrArg (mfderiv 𝓘(ℝ, Euc (d - 1)) (𝓡 (d - 1)) f_v y)
            (NormedSpace.fromTangentSpace_symm_apply y a)))
      have hrF_pos : 0 < rF u := div_pos (facetSupport_pos P F) hu_pos
      have hbF_pos : 0 < facetSupport P F := facetSupport_pos P F
      have hcg_F : ⟪facetNormal P F, rF u • eucSuccEquiv d hd1 u.1⟫ = facetSupport P F := by
        rw [inner_smul_right]
        dsimp only [rF]
        exact div_mul_cancel₀ _ hu_pos.ne'
      have hcg_pos : 0 < ⟪facetNormal P F, rF u • eucSuccEquiv d hd1 u.1⟫ :=
        hcg_F.symm ▸ hbF_pos
      have hcard_fin : Fintype.card (Fin (Module.finrank ℝ (Euc (d - 1)))) = d - 1 := by
        rw [Fintype.card_fin, finrank_euclideanSpace_fin]
      have hdet_tan := radialSurface_gram_det (hd := hd) u hrF_pos (facetNormal P F) hcg_pos
        hcard_fin b_tan (mvfderiv (𝓡 (d - 1)) ΨF u).toLinearMap fun w ↦ by
          change mvfderiv (𝓡 (d - 1)) ΨF u w = _
          rw [hcg_F]
          exact hΨ_der w
      rw [hcg_F, norm_facetNormal, mul_one] at hdet_tan
      have hgram_Φ : Matrix.gram ℝ (fun i ↦ (fderiv ℝ Φ y).toLinearMap (b_euc i)) =
          (lam ^ 2) • Matrix.of fun i j ↦
            ⟪(mvfderiv (𝓡 (d - 1)) ΨF u).toLinearMap (b_tan i),
              (mvfderiv (𝓡 (d - 1)) ΨF u).toLinearMap (b_tan j)⟫ := by
        ext i j
        simp only [Matrix.gram_apply, ContinuousLinearMap.coe_coe, hfderiv_Φ, hb_tan_apply,
          map_smul, real_inner_smul_left, inner_smul_right, Matrix.smul_apply, Matrix.of_apply,
          smul_eq_mul]
        field_simp [hlam_pos.ne']
      have hsq_normDet : (fderiv ℝ Φ y).normDet ^ 2 =
          (lam ^ (d - 1) * (rF u ^ d / facetSupport P F)) ^ 2 := by
        have h := (fderiv ℝ Φ y).toLinearMap.normDet_sq_eq_det_gram b_euc
        simp only [RCLike.ofReal_real_eq_id, id_eq] at h
        rw [h, hgram_Φ, Matrix.det_smul, hcard_fin, hdet_tan, ← pow_mul, mul_comm 2 (d - 1),
          pow_mul, mul_pow]
      have hnormDet_eq : (fderiv ℝ Φ y).normDet =
          TauCeti.riemannianJacobian (I := 𝓡 (d - 1)) b_euc.toBasis f_v y *
            (rF u ^ d / facetSupport P F) := by
        rw [hrjac, ← Real.sqrt_sq (LinearMap.normDet_nonneg _), hsq_normDet,
          Real.sqrt_sq (mul_nonneg (pow_nonneg hlam_pos.le _) (by positivity))]
      have hΦ_inj_deriv : Function.Injective (fderiv ℝ Φ y) := by
        have hne : (fderiv ℝ Φ y).normDet ≠ 0 := by
          rw [hnormDet_eq, hrjac]
          exact mul_ne_zero (pow_ne_zero _ hlam_pos.ne')
            (div_pos (pow_pos hrF_pos d) hbF_pos).ne'
        exact LinearMap.ker_eq_bot.mp
          (not_not.mp (mt LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr hne))
      exact ⟨hΦ_diff, hΦ_inj_deriv, hnormDet_eq⟩
    have harea := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul hA_meas
      (fun y hy ↦ (hΦ_diff_and_jac y hy).1) (fun y hy ↦ (hΦ_diff_and_jac y hy).2.1) hΦ_inj
      (fun _ ↦ 1)
    simp only [finrank_euclideanSpace_fin, hΦ_image, mul_one, lintegral_one,
      Measure.restrict_apply_univ] at harea
    have hcov := b_euc.toBasis.setLIntegral_riemannianVolume_image_of_injOn (I := 𝓡 (d - 1))
      (M := SmoothSphere d) rfl hA_meas hf_v_inj
      (fun y _ ↦ ((hf_v_cmdiff y).of_le (by simp)).mdifferentiableAt one_ne_zero)
      (fun u ↦ ENNReal.ofReal (rF u ^ d / facetSupport P F))
    rw [hf_v_image, hb_haar, ← sphereRoundVolume] at hcov
    rw [harea, hcov]
    refine setLIntegral_congr_fun hA_meas fun y hy ↦ ?_
    rw [(hΦ_diff_and_jac y hy).2.2,
      ENNReal.ofReal_mul (TauCeti.riemannianJacobian_nonneg _ _ _)]
  let v₀ : SmoothSphere d := defaultSmoothSphere d hd1
  have hv₀_ne_neg : v₀ ≠ -v₀ := ne_neg_of_mem_unit_sphere ℝ v₀
  let S₁ : Set (SmoothSphere d) := S ∩ {u | u = v₀}
  let S₂ : Set (SmoothSphere d) := S \ {u | u = v₀}
  have hpt_meas : MeasurableSet {u : SmoothSphere d | u = v₀} :=
    measurableSet_eq_fun measurable_id measurable_const
  have hS₁_meas : MeasurableSet S₁ := hS_meas.inter hpt_meas
  have hS₂_meas : MeasurableSet S₂ := hS_meas.diff hpt_meas
  have hΨ_img_eq : ((fun u ↦ (polytopeRadialHomeomorph P hd u).val) '' S) =
      (ΨF '' S₁) ∪ (ΨF '' S₂) := by
    rw [← Set.image_union, inter_union_sdiff]
    exact Set.image_congr hΨF_eq_on_S.symm
  have hdisj_img : Disjoint (ΨF '' S₁) (ΨF '' S₂) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, heq⟩
    have hu_eq : u₁ = u₂ := hΨF_inj (hS_UF hu₁.1) (hS_UF hu₂.1) heq.symm
    exact hu₂.2 (hu_eq ▸ hu₁.2)
  have himg₁_meas : MeasurableSet (ΨF '' S₁) := by
    have hfin : (ΨF '' S₁).Finite :=
      ((Set.finite_singleton v₀).subset inter_subset_right).image ΨF
    exact hfin.isClosed.measurableSet
  have himg₂_meas : MeasurableSet (ΨF '' S₂) := by
    have : ΨF '' S₂ = (fun u ↦ (polytopeRadialHomeomorph P hd u).val) '' S₂ :=
      Set.image_congr (hΨF_eq_on_S.mono Set.sdiff_subset)
    rw [this]
    have hemb : MeasurableEmbedding (fun u : SmoothSphere d ↦
        (polytopeRadialHomeomorph P hd u).val) := by
      have hcomp : (fun u : SmoothSphere d ↦ (polytopeRadialHomeomorph P hd u).val) =
          Subtype.val ∘ (BoundaryPoint.homeomorphFrontier P) ∘ (polytopeRadialHomeomorph P hd) :=
        rfl
      rw [hcomp]
      exact (MeasurableEmbedding.subtype_coe isClosed_frontier.measurableSet).comp
        (((polytopeRadialHomeomorph P hd).trans
          (BoundaryPoint.homeomorphFrontier P)).measurableEmbedding)
    exact hemb.measurableSet_image.mpr hS₂_meas
  rw [hΨ_img_eq, measure_union hdisj_img himg₂_meas,
    hpole_case (-v₀) hS₁_meas inter_subset_left (fun u hu ↦ hu.2.symm ▸ hv₀_ne_neg),
    hpole_case v₀ hS₂_meas Set.sdiff_subset (fun u hu ↦ hu.2),
    ← lintegral_union hS₂_meas (disjoint_sdiff_self_right.mono_left inter_subset_right),
    inter_union_sdiff]
  refine setLIntegral_congr_fun hS_meas fun u hu ↦ ?_
  rw [hrF_eq_on_S u hu]

/-- Codimension-2 ridge preimages on `SmoothSphere d` have zero `sphereRoundVolume d` measure! -/
theorem sphereRoundVolume_ridge_eq_zero (hd : 2 ≤ d) :
    sphereRoundVolume d
      (⋃ (F₁ ∈ P.facets) (F₂ ∈ P.facets.erase F₁),
        {u : SmoothSphere d |
          (polytopeRadialHomeomorph P hd u).val ∈ F₁.carrier ∧
            (polytopeRadialHomeomorph P hd u).val ∈ F₂.carrier}) = 0 := by
  classical
  refine nonpos_iff_eq_zero.mp ((measure_biUnion_finset_le P.facets _).trans ?_)
  suffices h0 : ∀ F₁ ∈ P.facets,
      sphereRoundVolume d
        (⋃ F₂ ∈ P.facets.erase F₁,
          {u : SmoothSphere d |
            (polytopeRadialHomeomorph P hd u).val ∈ F₁.carrier ∧
              (polytopeRadialHomeomorph P hd u).val ∈ F₂.carrier}) = 0 by
    exact (Finset.sum_eq_zero h0).le
  intro F₁ _
  refine nonpos_iff_eq_zero.mp ((measure_biUnion_finset_le (P.facets.erase F₁) _).trans ?_)
  suffices hpair : ∀ F₂ ∈ P.facets.erase F₁,
      sphereRoundVolume d
        {u : SmoothSphere d |
          (polytopeRadialHomeomorph P hd u).val ∈ F₁.carrier ∧
            (polytopeRadialHomeomorph P hd u).val ∈ F₂.carrier} = 0 by
    exact (Finset.sum_eq_zero hpair).le
  intro F₂ hF₂
  have hne : F₁ ≠ F₂ := (Finset.mem_erase.mp hF₂).1.symm
  set R := {u : SmoothSphere d |
    (polytopeRadialHomeomorph P hd u).val ∈ F₁.carrier ∧
      (polytopeRadialHomeomorph P hd u).val ∈ F₂.carrier}
  have hR_closed : IsClosed R :=
    (F₁.isClosed.inter F₂.isClosed).preimage
      ((BoundaryPoint.lipschitzWith_one_val P).continuous.comp
        (polytopeRadialHomeomorph P hd).continuous)
  have harea := facet_euclideanHausdorffMeasure_eq_setLIntegral P hd F₁ hR_closed.measurableSet
    fun u hu ↦ hu.1
  have himg_zero :
      (μHE[d - 1] : Measure (Euc d))
        ((fun u ↦ (polytopeRadialHomeomorph P hd u).val) '' R) = 0 := by
    refine nonpos_iff_eq_zero.mp ((measure_mono ?_).trans_eq
      (facet_inter_euclideanHausdorffMeasure_eq_zero P hd hne))
    rintro _ ⟨u, hu, rfl⟩
    exact hu
  rw [himg_zero] at harea
  set c_lo : ℝ := boundaryInradius P ^ d / boundaryCircumradius P
  have hc_pos : 0 < c_lo := by
    dsimp only [c_lo]
    have := boundaryInradius_pos P
    have := boundaryCircumradius_pos P
    positivity
  have hle_lint : ENNReal.ofReal c_lo * sphereRoundVolume d R ≤ 0 := by
    calc ENNReal.ofReal c_lo * sphereRoundVolume d R
        = ∫⁻ _ in R, ENNReal.ofReal c_lo ∂sphereRoundVolume d := by simp
      _ ≤ ∫⁻ u in R,
            ENNReal.ofReal (polytopeRadius P (Nat.one_le_of_lt hd) u ^ d / facetSupport P F₁)
            ∂sphereRoundVolume d := by
          refine setLIntegral_mono' hR_closed.measurableSet fun u _ ↦ ENNReal.ofReal_le_ofReal ?_
          have hr_ge := boundaryInradius_le_polytopeRadius P (Nat.one_le_of_lt hd) u
          have hb_le := facetSupport_le_boundaryCircumradius P F₁
          have hb_pos := facetSupport_pos P F₁
          have hr_in := boundaryInradius_pos P
          calc c_lo = boundaryInradius P ^ d / boundaryCircumradius P := rfl
            _ ≤ boundaryInradius P ^ d / facetSupport P F₁ :=
                div_le_div_of_nonneg_left (by positivity) hb_pos hb_le
            _ ≤ polytopeRadius P (Nat.one_le_of_lt hd) u ^ d / facetSupport P F₁ :=
                div_le_div_of_nonneg_right (pow_le_pow_left₀ hr_in.le hr_ge d) hb_pos.le
      _ = 0 := harea.symm
  have hmul_zero := nonpos_iff_eq_zero.mp hle_lint
  exact (mul_eq_zero.mp hmul_zero).resolve_left (ENNReal.ofReal_pos.mpr hc_pos).ne'

/-- **Global Radial Area Formula for `boundaryHausdorffMeasure P`**:
$\mathcal{H}^{d-1}\llcorner \partial P = (\Psi_P)_\# (J_P\,\mathrm{vol}_{S^{d-1}})$. -/
theorem boundaryHausdorffMeasure_eq_map_withDensity_polytopeJacobian (hd : 2 ≤ d) :
    boundaryHausdorffMeasure P =
      Measure.map (polytopeRadialHomeomorph P hd)
        ((sphereRoundVolume d).withDensity fun u ↦ ENNReal.ofReal (polytopeJacobian P hd u)) := by
  classical
  ext A hA
  have hemb := (polytopeRadialHomeomorph P hd).measurableEmbedding
  rw [Measure.map_apply hemb.measurable hA, withDensity_apply _ (hemb.measurable hA),
    boundaryHausdorffMeasure_apply_eq_sum_facets P hd A]
  -- Partition `S = Ψ_P ⁻¹' A` across `P.facets` modulo the null ridge set `R_all`:
  set R_all : Set (SmoothSphere d) :=
    ⋃ (F₁ ∈ P.facets) (F₂ ∈ P.facets.erase F₁),
      {u : SmoothSphere d |
        (polytopeRadialHomeomorph P hd u).val ∈ F₁.carrier ∧
          (polytopeRadialHomeomorph P hd u).val ∈ F₂.carrier}
  have hR_zero := sphereRoundVolume_ridge_eq_zero P hd
  have hR_meas : MeasurableSet R_all := by
    refine Finset.measurableSet_biUnion _ fun F₁ _ ↦ Finset.measurableSet_biUnion _ fun F₂ _ ↦ ?_
    exact ((F₁.isClosed.inter F₂.isClosed).preimage
      ((BoundaryPoint.lipschitzWith_one_val P).continuous.comp
        (polytopeRadialHomeomorph P hd).continuous)).measurableSet
  set S : Set (SmoothSphere d) := polytopeRadialHomeomorph P hd ⁻¹' A
  have hS_meas : MeasurableSet S := hemb.measurable hA
  let S_F : P.Facet → Set (SmoothSphere d) := fun F ↦
    (S \ R_all) ∩ {u | (polytopeRadialHomeomorph P hd u).val ∈ F.carrier}
  have hSF_meas (F : P.Facet) : MeasurableSet (S_F F) :=
    (hS_meas.diff hR_meas).inter
      (F.isClosed.preimage ((BoundaryPoint.lipschitzWith_one_val P).continuous.comp
        (polytopeRadialHomeomorph P hd).continuous)).measurableSet
  have hSF_disj : PairwiseDisjoint (P.facets : Set P.Facet) S_F := by
    intro F₁ hF₁ F₂ hF₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro u hu₁ hu₂
    apply hu₁.1.2
    exact Set.mem_iUnion₂.mpr ⟨F₁, hF₁, Set.mem_iUnion₂.mpr
      ⟨F₂, Finset.mem_erase.mpr ⟨hne.symm, hF₂⟩, hu₁.2, hu₂.2⟩⟩
  have hSF_union : (⋃ F ∈ P.facets, S_F F) = S \ R_all := by
    ext u
    simp only [S_F, mem_iUnion, mem_inter_iff]
    refine ⟨fun ⟨F, _, huS, _⟩ ↦ huS, fun huS ↦ ?_⟩
    obtain ⟨F, hF, huF⟩ := Set.mem_iUnion₂.mp
      (P.frontier_eq_biUnion_facets ▸ (polytopeRadialHomeomorph P hd u).2)
    exact ⟨F, hF, huS, huF⟩
  have hS_split : ∫⁻ u in S, ENNReal.ofReal (polytopeJacobian P hd u) ∂sphereRoundVolume d =
      ∑ F ∈ P.facets,
        ∫⁻ u in S_F F, ENNReal.ofReal (polytopeJacobian P hd u) ∂sphereRoundVolume d := by
    have hdiff_eq : Measure.restrict (sphereRoundVolume d) S =
        Measure.restrict (sphereRoundVolume d) (S \ R_all) :=
      Measure.restrict_congr_set (ae_iff.mpr (by
        have hsymm : {u : SmoothSphere d | ¬ (u ∈ S ↔ u ∈ S \ R_all)} ⊆ R_all := by
          intro u hu
          by_contra hnotR
          exact hu ⟨fun hS ↦ ⟨hS, hnotR⟩, fun hSR ↦ hSR.1⟩
        exact nonpos_iff_eq_zero.mp ((measure_mono hsymm).trans_eq hR_zero)))
    rw [hdiff_eq, ← hSF_union, lintegral_biUnion_finset hSF_disj fun F _ ↦ hSF_meas F]
  rw [hS_split]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  let M_F_S : Set (SmoothSphere d) := S ∩ {u | (polytopeRadialHomeomorph P hd u).val ∈ F.carrier}
  have hM_F_S_meas : MeasurableSet M_F_S :=
    hS_meas.inter (F.isClosed.preimage ((BoundaryPoint.lipschitzWith_one_val P).continuous.comp
      (polytopeRadialHomeomorph P hd).continuous)).measurableSet
  have hAF_eq : BoundaryPoint.val '' (A ∩ facetSet P F) =
      (fun u ↦ (polytopeRadialHomeomorph P hd u).val) '' M_F_S := by
    ext y
    simp only [mem_image, mem_inter_iff, facetSet, mem_ofPred_eq, M_F_S, S, mem_preimage]
    constructor
    · rintro ⟨x, ⟨hxA, hxF⟩, rfl⟩
      refine ⟨(polytopeRadialHomeomorph P hd).symm x, ?_, ?_⟩
      · simp [hxA, hxF]
      · simp
    · rintro ⟨u, ⟨huA, huF⟩, rfl⟩
      exact ⟨polytopeRadialHomeomorph P hd u, ⟨huA, huF⟩, rfl⟩
  rw [boundaryHausdorffMeasure_facet_subset_eq_euc P hd F inter_subset_right, hAF_eq,
    facet_euclideanHausdorffMeasure_eq_setLIntegral P hd F hM_F_S_meas fun u hu ↦ hu.2]
  have hrest_eq : Measure.restrict (sphereRoundVolume d) M_F_S =
      Measure.restrict (sphereRoundVolume d) (S_F F) :=
    Measure.restrict_congr_set (ae_iff.mpr (by
      have hsub : {u : SmoothSphere d | ¬ (u ∈ M_F_S ↔ u ∈ S_F F)} ⊆ R_all := by
        intro u hu
        by_contra hnotR
        exact hu ⟨fun hM ↦ ⟨⟨hM.1, hnotR⟩, hM.2⟩, fun hSF ↦ ⟨hSF.1.1, hSF.2⟩⟩
      exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans_eq hR_zero)))
  rw [hrest_eq]
  refine setLIntegral_congr_fun (hSF_meas F) fun u hu ↦ ?_
  rw [polytopeJacobian_eq_on_unique_facet P hd hF hu.2]
  intro G hG hGF huG
  exact hu.1.2 (Set.mem_iUnion₂.mpr ⟨F, hF, Set.mem_iUnion₂.mpr
    ⟨G, Finset.mem_erase.mpr ⟨hGF, hG⟩, hu.2, huG⟩⟩)

/-- Totalized wrapper for `smoothJacobian` over all $\beta \in \mathbb{R}$ so filter convergence
`atTop` is stated directly without dependent subtype indexing. -/
def smoothJacobianTotal (hd : 2 ≤ d) (β : ℝ) (u : SmoothSphere d) : ℝ :=
  if hβ : smoothBetaThreshold P < β then
    smoothJacobian P (Nat.one_le_of_lt hd) β hβ u
  else
    polytopeJacobian P hd u

theorem smoothJacobianTotal_eq_of_gt (hd : 2 ≤ d) {β : ℝ} (hβ : smoothBetaThreshold P < β) :
    smoothJacobianTotal P hd β = smoothJacobian P (Nat.one_le_of_lt hd) β hβ :=
  funext fun _ ↦ dite_eq_left hβ

/-- Almost-everywhere pointwise convergence $J_\beta(u) \to J_P(u)$ on `SmoothSphere d` as
$\beta \to \infty$. -/
theorem ae_tendsto_smoothJacobianTotal (hd : 2 ≤ d) :
    ∀ᵐ u ∂sphereRoundVolume d,
      Tendsto (fun β : ℝ ↦ smoothJacobianTotal P hd β u) atTop
        (𝓝 (polytopeJacobian P hd u)) := by
  classical
  have hd1 : 1 ≤ d := Nat.one_le_of_lt hd
  set R_all : Set (SmoothSphere d) :=
    ⋃ (F₁ ∈ P.facets) (F₂ ∈ P.facets.erase F₁),
      {u : SmoothSphere d |
        (polytopeRadialHomeomorph P hd u).val ∈ F₁.carrier ∧
          (polytopeRadialHomeomorph P hd u).val ∈ F₂.carrier}
  have hcompl_ae : ∀ᵐ u ∂sphereRoundVolume d, u ∉ R_all :=
    compl_mem_ae_iff.mpr (sphereRoundVolume_ridge_eq_zero P hd)
  refine hcompl_ae.mono fun u hu_notR ↦ ?_
  obtain ⟨F, hF, huF⟩ := Set.mem_iUnion₂.mp
    (P.frontier_eq_biUnion_facets ▸ (polytopeRadialHomeomorph P hd u).2)
  have huniq : ∀ G ∈ P.facets, G ≠ F → (polytopeRadialHomeomorph P hd u).val ∉ G.carrier :=
    fun G hG hGF huG ↦ hu_notR (Set.mem_iUnion₂.mpr ⟨F, hF, Set.mem_iUnion₂.mpr
      ⟨G, Finset.mem_erase.mpr ⟨hGF, hG⟩, huF, huG⟩⟩)
  rw [polytopeJacobian_eq_on_unique_facet P hd hF huF huniq]
  set z_P := (polytopeRadialHomeomorph P hd u).val
  set y_P := z_P - boundaryCenter P
  have hy_P_eq : y_P = polytopeRadius P hd1 u • eucSuccEquiv d hd1 u.1 := by
    dsimp only [y_P, z_P]
    rw [val_polytopeRadialHomeomorph_apply, add_sub_cancel_left]
  -- 1. `r_β(u) → r_P(u)` and `y_β(u) → y_P`:
  let r_tot : ℝ → ℝ := fun β ↦
    if hβ : smoothBetaThreshold P < β then smoothRadius P hd1 β hβ u
    else polytopeRadius P hd1 u
  have hr_tendsto : Tendsto r_tot atTop (𝓝 (polytopeRadius P hd1 u)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have h0 : Tendsto (fun β : ℝ ↦ smoothEps P β * boundaryCircumradius P) atTop (𝓝 0) := by
      simpa only [zero_mul] using (smoothEps_tendsto_zero P).mul_const (boundaryCircumradius P)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h0
    filter_upwards [eventually_gt_atTop (smoothBetaThreshold P)] with β hβ
    rw [Real.norm_eq_abs]
    simpa [r_tot, dite_eq_left hβ] using abs_smoothRadius_sub_polytopeRadius_le P hd hβ u
  let y_tot : ℝ → Euc d := fun β ↦ r_tot β • eucSuccEquiv d hd1 u.1
  have hy_tendsto : Tendsto y_tot atTop (𝓝 y_P) := by
    rw [hy_P_eq]
    exact hr_tendsto.smul_const _
  -- 2. For every `G ≠ F`, `softmaxWeight P β (y_tot β) G → 0`:
  have hwG_tendsto : ∀ G ∈ P.facets.erase F,
      Tendsto (fun β : ℝ ↦ softmaxWeight P β (y_tot β) G) atTop (𝓝 0) := by
    intro G hG_erase
    obtain ⟨hGF, hG⟩ := Finset.mem_erase.mp hG_erase
    have hzP_mem : z_P ∈ P.carrier := P.isClosed.frontier_subset (polytopeRadialHomeomorph P hd u).2
    have hle_G := inner_facetNormal_le_on_carrier P G hzP_mem
    have hlt_G : ⟪facetNormal P G, y_P⟫ < facetSupport P G :=
      lt_of_le_of_ne hle_G fun heq ↦ huniq G hG hGF ((mem_facet_iff_inner_eq P G hzP_mem).mpr heq)
    have heq_F : ⟪facetNormal P F, y_P⟫ = facetSupport P F :=
      inner_facetNormal_eq_on_facet P F huF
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
            rw [← Real.exp_sub]
            congr 1
            ring
        _ ≤ Real.exp (-(gap / 2) * β) := by
            apply Real.exp_le_exp.mpr
            nlinarith
  have hsum_zero_facets : ∀ {E' : Type} [AddCommMonoid E'] [TopologicalSpace E']
      [ContinuousAdd E'] (s : Finset P.Facet) (g : P.Facet → ℝ → E'),
      (∀ G ∈ s, Tendsto (g G) atTop (𝓝 0)) →
      Tendsto (fun β : ℝ ↦ ∑ G ∈ s, g G β) atTop (𝓝 0) := by
    intro E' _ _ _ s g hg
    induction s using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | @insert a s ha ih =>
      have h1 := hg a (Finset.mem_insert_self a s)
      have h2 := ih fun G hG ↦ hg G (Finset.mem_insert_of_mem hG)
      simpa [Finset.sum_insert ha] using h1.add h2
  have hwF_tendsto : Tendsto (fun β : ℝ ↦ softmaxWeight P β (y_tot β) F) atTop (𝓝 1) := by
    have hsum_erase : Tendsto
        (fun β : ℝ ↦ ∑ G ∈ P.facets.erase F, softmaxWeight P β (y_tot β) G) atTop (𝓝 0) :=
      hsum_zero_facets (P.facets.erase F) (fun G β ↦ softmaxWeight P β (y_tot β) G) hwG_tendsto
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
      have heq_fn : (fun β : ℝ ↦ ∑ G ∈ P.facets, softmaxWeight P β (y_tot β) G • facetNormal P G) =
          fun β : ℝ ↦ softmaxWeight P β (y_tot β) F • facetNormal P F +
            ∑ G ∈ P.facets.erase F, softmaxWeight P β (y_tot β) G • facetNormal P G :=
        funext fun _ ↦ (Finset.add_sum_erase _ _ hF).symm
      rw [heq_fn]
      have h1 : Tendsto (fun β : ℝ ↦ softmaxWeight P β (y_tot β) F • facetNormal P F)
          atTop (𝓝 ((1 : ℝ) • facetNormal P F)) := hwF_tendsto.smul_const _
      have h2 : Tendsto
          (fun β : ℝ ↦ ∑ G ∈ P.facets.erase F, softmaxWeight P β (y_tot β) G • facetNormal P G)
          atTop (𝓝 0) :=
        hsum_zero_facets (P.facets.erase F)
          (fun G β ↦ softmaxWeight P β (y_tot β) G • facetNormal P G)
          fun G hG ↦ by simpa using (hwG_tendsto G hG).smul_const (facetNormal P G)
      simpa using h1.add h2
    have hreg_zero : Tendsto (fun β : ℝ ↦ (β ^ 2)⁻¹ • y_tot β) atTop (𝓝 0) := by
      have hinv2 : Tendsto (fun β : ℝ ↦ (β ^ 2)⁻¹) atTop (𝓝 (0 : ℝ)) := by
        have : Tendsto (fun β : ℝ ↦ β⁻¹ * β⁻¹) atTop (𝓝 (0 * 0)) :=
          (tendsto_inv_atTop_zero (𝕜 := ℝ)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
        refine (by simpa using this : Tendsto (fun β : ℝ ↦ β⁻¹ * β⁻¹) atTop (𝓝 0)).congr fun β ↦ ?_
        rw [sq, mul_inv]
      simpa using hinv2.smul hy_tendsto
    simpa [lseGrad] using hsum_w.add hreg_zero
  -- 4. Combine `r_tot ^ d * ‖lseGrad‖ / ⟪lseGrad, y_tot⟫ → r_P ^ d / b_F`:
  have hnum_tendsto : Tendsto (fun β : ℝ ↦ r_tot β ^ d * ‖lseGrad P β (y_tot β)‖) atTop
      (𝓝 (polytopeRadius P hd1 u ^ d)) := by
    have hn : Tendsto (fun β : ℝ ↦ ‖lseGrad P β (y_tot β)‖) atTop (𝓝 1) := by
      simpa [norm_facetNormal] using hgrad_tendsto.norm
    simpa using (hr_tendsto.pow d).mul hn
  have hden_tendsto : Tendsto (fun β : ℝ ↦ ⟪lseGrad P β (y_tot β), y_tot β⟫) atTop
      (𝓝 (facetSupport P F)) := by
    have hpol : ∀ a b : Euc d, ⟪a, b⟫ = (‖a + b‖ ^ 2 - ‖a‖ ^ 2 - ‖b‖ ^ 2) / 2 := fun a b ↦ by
      have h := norm_add_sq_real a b
      linarith
    have hin : Tendsto
        (fun β : ℝ ↦
          (‖lseGrad P β (y_tot β) + y_tot β‖ ^ 2 - ‖lseGrad P β (y_tot β)‖ ^ 2 -
            ‖y_tot β‖ ^ 2) / 2)
        atTop
        (𝓝 ((‖facetNormal P F + y_P‖ ^ 2 - ‖facetNormal P F‖ ^ 2 - ‖y_P‖ ^ 2) / 2)) :=
      ((((hgrad_tendsto.add hy_tendsto).norm.pow 2).sub (hgrad_tendsto.norm.pow 2)).sub
        (hy_tendsto.norm.pow 2)).div_const 2
    simp_rw [← hpol] at hin
    rwa [inner_facetNormal_eq_on_facet P F huF] at hin
  have hquot_tendsto : Tendsto
      (fun β : ℝ ↦ r_tot β ^ d * ‖lseGrad P β (y_tot β)‖ / ⟪lseGrad P β (y_tot β), y_tot β⟫)
      atTop (𝓝 (polytopeRadius P hd1 u ^ d / facetSupport P F)) :=
    hnum_tendsto.div hden_tendsto (facetSupport_pos P F).ne'
  refine hquot_tendsto.congr' ?_
  filter_upwards [eventually_gt_atTop (smoothBetaThreshold P)] with β hβ
  simp only [smoothJacobianTotal, r_tot, y_tot, dite_eq_left hβ]
  exact (smoothJacobian_eq P hd hβ u).symm

/-- **$L^1(S^{d-1})$ Surface-Area Jacobian Convergence**:
$\int_{S^{d-1}} |J_\beta - J_P|\,d\mathrm{vol}_{S^{d-1}} \to 0$ as $\beta \to \infty$. -/
theorem tendsto_l1_smoothJacobian_polytopeJacobian (hd : 2 ≤ d) :
    Tendsto (fun β : ℝ ↦
      ∫ u, |smoothJacobianTotal P hd β u - polytopeJacobian P hd u| ∂sphereRoundVolume d)
      atTop (𝓝 0) := by
  let B : ℝ := 8 * boundaryCircumradius P ^ d * (1 + 2 * boundaryCircumradius P) /
      (5 * boundaryInradius P) +
    boundaryCircumradius P ^ d / boundaryInradius P
  have hmeas_β : ∀ᶠ β : ℝ in atTop,
      AEStronglyMeasurable
        (fun u ↦ |smoothJacobianTotal P hd β u - polytopeJacobian P hd u|)
        (sphereRoundVolume d) := by
    filter_upwards [eventually_gt_atTop (smoothBetaThreshold P)] with β hβ
    rw [smoothJacobianTotal_eq_of_gt P hd hβ]
    exact (((continuous_smoothJacobian P (Nat.one_le_of_lt hd) hβ).measurable.sub
      (measurable_polytopeJacobian P hd)).norm).aestronglyMeasurable
  have hbound_β : ∀ᶠ β : ℝ in atTop, ∀ᵐ u ∂sphereRoundVolume d,
      ‖|smoothJacobianTotal P hd β u - polytopeJacobian P hd u|‖ ≤ B := by
    filter_upwards [eventually_gt_atTop (smoothBetaThreshold P)] with β hβ
    refine Eventually.of_forall fun u ↦ ?_
    rw [Real.norm_eq_abs, abs_abs, smoothJacobianTotal_eq_of_gt P hd hβ]
    calc |smoothJacobian P (Nat.one_le_of_lt hd) β hβ u - polytopeJacobian P hd u|
        ≤ |smoothJacobian P (Nat.one_le_of_lt hd) β hβ u| + |polytopeJacobian P hd u| :=
          abs_sub _ _
      _ = smoothJacobian P (Nat.one_le_of_lt hd) β hβ u + polytopeJacobian P hd u := by
          rw [abs_of_pos (smoothJacobian_pos P (Nat.one_le_of_lt hd) hβ u),
            abs_of_nonneg (polytopeJacobian_nonneg P hd u)]
      _ ≤ B := add_le_add (smoothJacobian_le P hd hβ u) (polytopeJacobian_le P hd u)
  have hae_zero : ∀ᵐ u ∂sphereRoundVolume d,
      Tendsto (fun β : ℝ ↦ |smoothJacobianTotal P hd β u - polytopeJacobian P hd u|)
        atTop (𝓝 0) := by
    refine (ae_tendsto_smoothJacobianTotal P hd).mono fun u hu ↦ ?_
    simpa using (hu.sub_const (polytopeJacobian P hd u)).abs
  simpa using tendsto_integral_filter_of_dominated_convergence (fun _ ↦ B) hmeas_β hbound_β
    (integrable_const B) hae_zero

/-- Integral of `polytopeJacobian` over `SmoothSphere d` equals `(boundaryArea P).toReal`. -/
theorem integral_polytopeJacobian_eq_boundaryArea_toReal (hd : 2 ≤ d) :
    ∫ u, polytopeJacobian P hd u ∂sphereRoundVolume d = (boundaryArea P).toReal := by
  have hemb := (polytopeRadialHomeomorph P hd).measurableEmbedding
  have harea : boundaryArea P =
      ∫⁻ u, ENNReal.ofReal (polytopeJacobian P hd u) ∂sphereRoundVolume d := by
    rw [boundaryArea, boundaryHausdorffMeasure_eq_map_withDensity_polytopeJacobian P hd,
      Measure.map_apply hemb.measurable MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (polytopeJacobian P hd) (sphereRoundVolume d) := by
    refine Integrable.mono' (integrable_const (boundaryCircumradius P ^ d / boundaryInradius P))
      (measurable_polytopeJacobian P hd).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (polytopeJacobian_nonneg P hd u)]
    exact polytopeJacobian_le P hd u
  rw [harea, ← integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall (polytopeJacobian_nonneg P hd)) hint.aestronglyMeasurable]

/-- Integral of `smoothJacobian` over `SmoothSphere d` equals `smoothArea`. -/
theorem integral_smoothJacobian_eq_smoothArea (hd : 3 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) :
    ∫ u, smoothJacobian P (by omega) β hβ u ∂sphereRoundVolume d = smoothArea P hd β hβ := by
  have hemb : MeasurableEmbedding (smoothBoundaryMap P hd β hβ) :=
    TauCeti.WithMetric.measurableEmbedding_toWithMetric (smoothMetric P (by omega) β hβ)
  have hvol : TauCeti.riemannianVolume (𝓡 (d - 1)) (SmoothBoundary P hd β hβ) Set.univ =
      ∫⁻ u, ENNReal.ofReal (smoothJacobian P (by omega) β hβ u) ∂sphereRoundVolume d := by
    rw [riemannianVolume_smoothBoundary_eq_map_withDensity P hd hβ,
      Measure.map_apply hemb.measurable MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (smoothJacobian P (by omega) β hβ) (sphereRoundVolume d) :=
    (continuous_smoothJacobian P (by omega) hβ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [smoothArea, TauCeti.riemannianTotalVolume_def, Measure.real_def, hvol,
    ← integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun u ↦ (smoothJacobian_pos P (by omega) hβ u).le)
      hint.aestronglyMeasurable]

/-- Totalized wrapper for `smoothArea`. -/
def smoothAreaTotal (hd : 3 ≤ d) (β : ℝ) : ℝ :=
  if hβ : smoothBetaThreshold P < β then smoothArea P hd β hβ else (boundaryArea P).toReal

/-- **Surface Area Convergence ($\beta \to \infty$)**:
$\operatorname{Area}(M_\beta) \to \mathcal{H}^{d-1}(\partial P)$. -/
theorem tendsto_smoothAreaTotal_boundaryArea (hd : 3 ≤ d) :
    Tendsto (smoothAreaTotal P hd) atTop (𝓝 (boundaryArea P).toReal) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_l1_smoothJacobian_polytopeJacobian P (by omega))
  filter_upwards [eventually_gt_atTop (smoothBetaThreshold P)] with β hβ
  rw [Real.norm_eq_abs, smoothAreaTotal, dite_eq_left hβ,
    ← integral_smoothJacobian_eq_smoothArea P hd hβ,
    ← integral_polytopeJacobian_eq_boundaryArea_toReal P (by omega)]
  have hint_β : Integrable (smoothJacobian P (by omega) β hβ) (sphereRoundVolume d) :=
    (continuous_smoothJacobian P (by omega) hβ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_P : Integrable (polytopeJacobian P (by omega)) (sphereRoundVolume d) :=
    Integrable.mono' (integrable_const (boundaryCircumradius P ^ d / boundaryInradius P))
      (measurable_polytopeJacobian P (by omega)).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (polytopeJacobian_nonneg P (by omega) u)]
        exact polytopeJacobian_le P (by omega) u)
  rw [← integral_sub hint_β hint_P, smoothJacobianTotal_eq_of_gt P (by omega) hβ]
  exact abs_integral_le_integral_abs

/-- Normalized probability density $p_\beta := \operatorname{Area}(M_\beta)^{-1} J_\beta$ on
`SmoothSphere d`. -/
def smoothProbDensity (hd : 3 ≤ d) (β : ℝ) (hβ : smoothBetaThreshold P < β) (u : SmoothSphere d) :
    ℝ :=
  (smoothArea P hd β hβ)⁻¹ * smoothJacobian P (by omega) β hβ u

/-- Normalized probability density $p_P := \mathcal{H}^{d-1}(\partial P)^{-1} J_P$ on
`SmoothSphere d`. -/
def polytopeProbDensity (hd : 2 ≤ d) (u : SmoothSphere d) : ℝ :=
  (boundaryArea P).toReal⁻¹ * polytopeJacobian P hd u

/-- Totalized wrapper for `smoothProbDensity`. -/
def smoothProbDensityTotal (hd : 3 ≤ d) (β : ℝ) (u : SmoothSphere d) : ℝ :=
  if hβ : smoothBetaThreshold P < β then smoothProbDensity P hd β hβ u
  else polytopeProbDensity P (by omega) u

theorem smoothBoundaryMeasure_eq_map_withDensity_smoothProbDensity (hd : 3 ≤ d) {β : ℝ}
    (hβ : smoothBetaThreshold P < β) :
    smoothBoundaryMeasure P hd β hβ =
      Measure.map (smoothBoundaryMap P hd β hβ)
        ((sphereRoundVolume d).withDensity fun u ↦
          ENNReal.ofReal (smoothProbDensity P hd β hβ u)) := by
  have hemb : MeasurableEmbedding (smoothBoundaryMap P hd β hβ) :=
    TauCeti.WithMetric.measurableEmbedding_toWithMetric (smoothMetric P (by omega) β hβ)
  have hA_pos := smoothArea_pos P hd β hβ
  ext s hs
  rw [smoothBoundaryMeasure, smul_apply, smul_eq_mul,
    riemannianVolume_smoothBoundary_eq_map_withDensity P hd hβ,
    Measure.map_apply hemb.measurable hs, Measure.map_apply hemb.measurable hs,
    withDensity_apply _ (hemb.measurable hs), withDensity_apply _ (hemb.measurable hs),
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hA_pos).ne')]
  refine setLIntegral_congr_fun (hemb.measurable hs) fun u _ ↦ ?_
  rw [smoothProbDensity, ENNReal.ofReal_mul (inv_nonneg.mpr hA_pos.le),
    ENNReal.ofReal_inv_of_pos hA_pos]

theorem boundaryMeasure_eq_map_withDensity_polytopeProbDensity (hd : 2 ≤ d) :
    boundaryMeasure P =
      Measure.map (polytopeRadialHomeomorph P hd)
        ((sphereRoundVolume d).withDensity fun u ↦
          ENNReal.ofReal (polytopeProbDensity P hd u)) := by
  have hemb := (polytopeRadialHomeomorph P hd).measurableEmbedding
  have hA_pos : 0 < (boundaryArea P).toReal :=
    ENNReal.toReal_pos (boundaryArea_pos P hd).ne' (boundaryArea_lt_top P hd).ne
  have hA_ofReal : ENNReal.ofReal (boundaryArea P).toReal = boundaryArea P :=
    ENNReal.ofReal_toReal (boundaryArea_lt_top P hd).ne
  ext s hs
  rw [boundaryMeasure, smul_apply, smul_eq_mul,
    boundaryHausdorffMeasure_eq_map_withDensity_polytopeJacobian P hd,
    Measure.map_apply hemb.measurable hs, Measure.map_apply hemb.measurable hs,
    withDensity_apply _ (hemb.measurable hs), withDensity_apply _ (hemb.measurable hs),
    ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (boundaryArea_pos P hd).ne')]
  refine setLIntegral_congr_fun (hemb.measurable hs) fun u _ ↦ ?_
  rw [polytopeProbDensity, ENNReal.ofReal_mul (inv_nonneg.mpr hA_pos.le),
    ENNReal.ofReal_inv_of_pos hA_pos, hA_ofReal]

/-- **$L^1(S^{d-1})$ Convergence of Normalized Probability Densities**:
$\int_{S^{d-1}} |p_\beta - p_P|\,d\mathrm{vol}_{S^{d-1}} \to 0$ as $\beta \to \infty$. -/
theorem tendsto_l1_smoothProbDensity_polytopeProbDensity (hd : 3 ≤ d) :
    Tendsto (fun β : ℝ ↦
      ∫ u, |smoothProbDensityTotal P hd β u - polytopeProbDensity P (by omega) u|
        ∂sphereRoundVolume d) atTop (𝓝 0) := by
  have hd2 : 2 ≤ d := by omega
  have hA_pos : 0 < (boundaryArea P).toReal :=
    ENNReal.toReal_pos (boundaryArea_pos P hd2).ne' (boundaryArea_lt_top P hd2).ne
  have harea_tendsto := tendsto_smoothAreaTotal_boundaryArea P hd
  have hev_area_ge : ∀ᶠ β : ℝ in atTop, (boundaryArea P).toReal / 2 ≤ smoothAreaTotal P hd β :=
    harea_tendsto.eventually (Ici_mem_nhds (by linarith))
  -- Split `p_β - p_P = A_β⁻¹ * (J_β - J_P) + (A_β⁻¹ - A_P⁻¹) * J_P`:
  have hterm1 : Tendsto (fun β : ℝ ↦
      (2 / (boundaryArea P).toReal) *
        ∫ u, |smoothJacobianTotal P hd2 β u - polytopeJacobian P hd2 u| ∂sphereRoundVolume d)
      atTop (𝓝 0) := by
    simpa using (tendsto_l1_smoothJacobian_polytopeJacobian P hd2).const_mul _
  have hinv_tendsto : Tendsto (fun β : ℝ ↦ |(smoothAreaTotal P hd β)⁻¹ -
      (boundaryArea P).toReal⁻¹| * (boundaryArea P).toReal) atTop (𝓝 0) := by
    have hinv := harea_tendsto.inv₀ hA_pos.ne'
    simpa [sub_self] using
      ((hinv.sub_const (boundaryArea P).toReal⁻¹).abs).mul_const (boundaryArea P).toReal
  have hsum_zero : Tendsto (fun β : ℝ ↦
      (2 / (boundaryArea P).toReal) *
        (∫ u, |smoothJacobianTotal P hd2 β u - polytopeJacobian P hd2 u| ∂sphereRoundVolume d) +
      |(smoothAreaTotal P hd β)⁻¹ - (boundaryArea P).toReal⁻¹| * (boundaryArea P).toReal)
      atTop (𝓝 0) := by
    simpa using hterm1.add hinv_tendsto
  refine squeeze_zero' (Eventually.of_forall fun β ↦
    integral_nonneg fun _ ↦ abs_nonneg _) ?_ hsum_zero
  filter_upwards [eventually_gt_atTop (smoothBetaThreshold P), hev_area_ge] with β hβ hAβ_ge
  have hAβ_eq : smoothAreaTotal P hd β = smoothArea P hd β hβ := dite_eq_left hβ
  rw [hAβ_eq] at hAβ_ge ⊢
  have hAβ_pos := smoothArea_pos P hd β hβ
  have hAβ_inv_le : (smoothArea P hd β hβ)⁻¹ ≤ 2 / (boundaryArea P).toReal := by
    rw [inv_eq_one_div, div_le_div_iff₀ hAβ_pos hA_pos]
    linarith
  have hint_Jβ : Integrable (smoothJacobian P (by omega) β hβ) (sphereRoundVolume d) :=
    (continuous_smoothJacobian P (by omega) hβ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_JP : Integrable (polytopeJacobian P hd2) (sphereRoundVolume d) :=
    Integrable.mono' (integrable_const (boundaryCircumradius P ^ d / boundaryInradius P))
      (measurable_polytopeJacobian P hd2).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (polytopeJacobian_nonneg P hd2 u)]
        exact polytopeJacobian_le P hd2 u)
  have hpt : ∀ u, |smoothProbDensityTotal P hd β u - polytopeProbDensity P hd2 u| ≤
      (2 / (boundaryArea P).toReal) *
        |smoothJacobianTotal P hd2 β u - polytopeJacobian P hd2 u| +
      |(smoothArea P hd β hβ)⁻¹ - (boundaryArea P).toReal⁻¹| * polytopeJacobian P hd2 u := by
    intro u
    simp only [smoothProbDensityTotal, dite_eq_left hβ, smoothProbDensity, polytopeProbDensity,
      smoothJacobianTotal_eq_of_gt P hd2 hβ]
    set jβ := smoothJacobian P (by omega) β hβ u
    set jP := polytopeJacobian P hd2 u
    have hsplit : (smoothArea P hd β hβ)⁻¹ * jβ - (boundaryArea P).toReal⁻¹ * jP =
        (smoothArea P hd β hβ)⁻¹ * (jβ - jP) +
          ((smoothArea P hd β hβ)⁻¹ - (boundaryArea P).toReal⁻¹) * jP := by ring
    calc |(smoothArea P hd β hβ)⁻¹ * jβ - (boundaryArea P).toReal⁻¹ * jP|
        ≤ |(smoothArea P hd β hβ)⁻¹ * (jβ - jP)| +
            |((smoothArea P hd β hβ)⁻¹ - (boundaryArea P).toReal⁻¹) * jP| := by
          rw [hsplit]
          exact abs_add_le _ _
      _ = (smoothArea P hd β hβ)⁻¹ * |jβ - jP| +
            |(smoothArea P hd β hβ)⁻¹ - (boundaryArea P).toReal⁻¹| * jP := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hAβ_pos), abs_mul,
            abs_of_nonneg (polytopeJacobian_nonneg P hd2 u)]
      _ ≤ (2 / (boundaryArea P).toReal) * |jβ - jP| +
            |(smoothArea P hd β hβ)⁻¹ - (boundaryArea P).toReal⁻¹| * jP := by
          gcongr
  have hint_lhs : Integrable
      (fun u ↦ |smoothProbDensityTotal P hd β u - polytopeProbDensity P hd2 u|)
      (sphereRoundVolume d) := by
    have hfn : (fun u ↦ |smoothProbDensityTotal P hd β u - polytopeProbDensity P hd2 u|) =
        fun u ↦ |(smoothArea P hd β hβ)⁻¹ * smoothJacobian P (by omega) β hβ u -
          (boundaryArea P).toReal⁻¹ * polytopeJacobian P hd2 u| :=
      funext fun u ↦ by simp [smoothProbDensityTotal, dite_eq_left hβ, smoothProbDensity,
        polytopeProbDensity]
    rw [hfn]
    exact ((hint_Jβ.const_mul _).sub (hint_JP.const_mul _)).norm
  have hint_diff : Integrable
      (fun u ↦ |smoothJacobianTotal P hd2 β u - polytopeJacobian P hd2 u|)
      (sphereRoundVolume d) := by
    rw [smoothJacobianTotal_eq_of_gt P hd2 hβ]
    exact (hint_Jβ.sub hint_JP).norm
  calc ∫ u, |smoothProbDensityTotal P hd β u - polytopeProbDensity P hd2 u| ∂sphereRoundVolume d
      ≤ ∫ u, ((2 / (boundaryArea P).toReal) *
          |smoothJacobianTotal P hd2 β u - polytopeJacobian P hd2 u| +
          |(smoothArea P hd β hβ)⁻¹ - (boundaryArea P).toReal⁻¹| * polytopeJacobian P hd2 u)
          ∂sphereRoundVolume d :=
        integral_mono hint_lhs ((hint_diff.const_mul _).add (hint_JP.const_mul _)) hpt
    _ = (2 / (boundaryArea P).toReal) *
          (∫ u, |smoothJacobianTotal P hd2 β u - polytopeJacobian P hd2 u| ∂sphereRoundVolume d) +
        |(smoothArea P hd β hβ)⁻¹ - (boundaryArea P).toReal⁻¹| *
          (∫ u, polytopeJacobian P hd2 u ∂sphereRoundVolume d) := by
        rw [integral_add (hint_diff.const_mul _) (hint_JP.const_mul _),
          integral_const_mul, integral_const_mul]
    _ = (2 / (boundaryArea P).toReal) *
          (∫ u, |smoothJacobianTotal P hd2 β u - polytopeJacobian P hd2 u| ∂sphereRoundVolume d) +
        |(smoothArea P hd β hβ)⁻¹ - (boundaryArea P).toReal⁻¹| * (boundaryArea P).toReal := by
        rw [integral_polytopeJacobian_eq_boundaryArea_toReal P hd2]

end JacobiansAndL1

end MetricAndJacobianConvergence

end RoughRicciPolytopes
