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

public import RoughRicciPolytopes.Polytopes.RadialAndSchlegel
public import TauCeti.Geometry.Euclidean.Volume.Measure
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.Basic
public import TauCeti.Topology.MetricSpace.Intrinsic.Basic
public import TauCeti.Topology.MetricSpace.Length.Proper
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Intrinsic Polytope Boundary Metric-Measure Space $(\partial P, d_{\partial P}, \mu)$

This module implements Milestone `M2` Part 1 of `RoughRicciAlexPolyGraph-2026.tex` (§2.3):

1. **Intrinsic Boundary Carrier `BoundaryPoint P`**: 1-point wrapper around `frontier P.carrier`
   equipped with the intrinsic length metric `d_∂P(x, y) := (TauCeti.intrinsicEDist x y).toReal`
   (never colliding with Mathlib's ambient Euclidean subtype `MetricSpace` on `↥(frontier P)`).
2. **Explicit Radial Bi-Lipschitz Equivalence**: using convexity/subadditivity of the Minkowski
   gauge `gauge (polytopeGaugeSet P c)` and great-circle arcs on $S^{d-1}(c, 1)$, proves
   $\|x - y\|_2 \le d_{\partial P}(x, y) \le C_P \|x - y\|_2$, deducing compactness, completeness,
   second countability, boundedness, Borel measurability, length-space structure, and
   **proper geodesic space** (`thm_boundary_geodesic_proper`).
3. **Facet Segments and $1$-Skeleton Edges**: proves `facet_segment_boundaryDist_eq_norm`
   ($d_{\partial P}(x, y) = \|x - y\|_2$ on every facet $F \in P.\mathrm{facets}$) and
   `edge_intrinsicDist_eq_norm` ($d_{\partial P}(u, v) = \|u - v\|_2$ on every edge).
4. **Boundary $(d-1)$-Hausdorff Surface Measure and `BoundaryPolytopeMMS P`**: proves exact
   equality of intrinsic and ambient $(d-1)$-Hausdorff measure on each facet, nullity of
   codimension-$2$ facet ridges, $0 < \mathcal{H}^{d-1}(\partial P) = \sum_F \mathcal{H}^{d-1}(F)
   < \infty$, normalized probability measure `boundaryMeasure P` with `IsOpenPosMeasure`, and
   unconditional full support `(BoundaryPolytopeMMS P).support = Set.univ`.
5. **Diameters, Edge Scales, Euclidean $1$-Skeleton Path Metric, Stretch Factor, and
   `lem_comb_vs_euclideanPath_diam`**: defines `boundaryDiam`, `vertexBoundaryDiam`,
   `minEdgeLength` ($\ell_T$), `maxEdgeLength` ($L_T$), `euclideanSkeletonPathDist`
   ($d_G^{\mathrm{path}}$), `boundaryStretchFactor` ($\lambda_{\partial P} \ge 1$), and proves
   $\ell_T \cdot \Delta \le \mathrm{diam}(V, d_G^{\mathrm{path}}) \le \lambda_{\partial P} D_V$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter AffineSubspace
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Topology Pointwise Function

namespace RoughRicciPolytopes

/-! ### 1. Algebraic Helper Lemmas (`T0`) -/

-- tier: T0
theorem boundary_gauge_inv_lipschitz_bound {r R gu gv d : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hgu : 1 / R ≤ gu) (hgv : 1 / R ≤ gv)
    (hdiff : |gu - gv| ≤ d / r) :
    |gu⁻¹ - gv⁻¹| ≤ R ^ 2 / r * d := by
  have _ := hr
  have hgu_pos : 0 < gu := lt_of_lt_of_le (by positivity) hgu
  have hgv_pos : 0 < gv := lt_of_lt_of_le (by positivity) hgv
  have hprod : 1 / R ^ 2 ≤ gu * gv := by
    have := mul_le_mul hgu hgv (by positivity) hgu_pos.le
    simpa [pow_two, div_mul_div_comm] using this
  have hinv_prod : (gu * gv)⁻¹ ≤ R ^ 2 := by
    rw [inv_le_comm₀ (mul_pos hgu_pos hgv_pos) (sq_pos_of_pos hR)]
    simpa [one_div] using hprod
  have heq : gu⁻¹ - gv⁻¹ = (gv - gu) * (gu * gv)⁻¹ := by
    field_simp [hgu_pos.ne', hgv_pos.ne']
  rw [heq, abs_mul, abs_sub_comm, abs_of_pos (inv_pos.mpr (mul_pos hgu_pos hgv_pos))]
  calc |gu - gv| * (gu * gv)⁻¹
      ≤ (d / r) * R ^ 2 := mul_le_mul hdiff hinv_prod (by positivity)
        (le_trans (abs_nonneg _) hdiff)
    _ = R ^ 2 / r * d := by ring

-- tier: T0
theorem boundary_rad_lip_pos {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    0 < Real.pi / r * (R ^ 2 / r + R) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

-- tier: T0
theorem boundary_stretch_ge_one {d p : ℝ} (hd : 0 < d) (hdp : d ≤ p) :
    1 ≤ p / d :=
  (one_le_div hd).mpr hdp

-- tier: T0
theorem boundary_stretch_mul_le {d p lam : ℝ} (hd : 0 < d) (h : p / d ≤ lam) :
    p ≤ lam * d :=
  (div_le_iff₀ hd).mp h

/-! ### 2. Boundary Point Wrapper and Radial Bi-Lipschitz Equivalence -/

/-- Wrapper around `frontier P.carrier` carrying the intrinsic boundary length metric
$d_{\partial P}$ without colliding with Mathlib's ambient chordal Euclidean `MetricSpace` subtype
instance. -/
@[ext]
structure BoundaryPoint {d : ℕ} (P : ConvexPolytope d) where
  /-- Underlying ambient point in $\mathbb{R}^d$. -/
  val : Euc d
  /-- Membership in the topological boundary $\partial P$. -/
  mem_frontier : val ∈ frontier P.carrier

namespace BoundaryPoint

variable {d : ℕ} {P : ConvexPolytope d}

/-- Forgetful map to the ambient Euclidean subtype `↥(frontier P.carrier)`. -/
def toFrontier (x : BoundaryPoint P) : ↥(frontier P.carrier) :=
  ⟨x.val, x.mem_frontier⟩

/-- Constructor from the ambient Euclidean subtype `↥(frontier P.carrier)`. -/
def ofFrontier (x : ↥(frontier P.carrier)) : BoundaryPoint P :=
  ⟨x.1, x.2⟩

/-- Canonical bijection `BoundaryPoint P ≃ ↥(frontier P.carrier)`. -/
def equivFrontier (P : ConvexPolytope d) : BoundaryPoint P ≃ ↥(frontier P.carrier) where
  toFun := toFrontier
  invFun := ofFrontier
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem val_ofFrontier (x : ↥(frontier P.carrier)) : (ofFrontier x).val = x.1 := rfl

@[simp]
theorem toFrontier_ofFrontier (x : ↥(frontier P.carrier)) :
    (ofFrontier x).toFrontier = x := rfl

@[simp]
theorem ofFrontier_toFrontier (x : BoundaryPoint P) :
    ofFrontier x.toFrontier = x := rfl

theorem val_injective : Function.Injective (val : BoundaryPoint P → Euc d) :=
  fun _ _ h ↦ BoundaryPoint.ext h

theorem toFrontier_injective :
    Function.Injective (toFrontier : BoundaryPoint P → ↥(frontier P.carrier)) :=
  (equivFrontier P).injective

end BoundaryPoint

/-- Vertex of `P` viewed as a point of `BoundaryPoint P` (`1 ≤ d`). -/
def vertexBoundaryPoint {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d) (v : P.Vertex) :
    BoundaryPoint P :=
  ⟨v.1, P.vertex_mem_frontier hd v⟩

theorem vertexBoundaryPoint_injective {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d) :
    Function.Injective (vertexBoundaryPoint P hd) :=
  fun _ _ h ↦ Subtype.ext (congrArg BoundaryPoint.val h)

/-- Subset of `BoundaryPoint P` corresponding to a facet `F : P.Facet`. -/
def facetSet {d : ℕ} (P : ConvexPolytope d) (F : P.Facet) : Set (BoundaryPoint P) :=
  {x : BoundaryPoint P | x.val ∈ F.carrier}

section RadialBiLipschitz

variable {d : ℕ} (P : ConvexPolytope d)

/-- Chosen interior basepoint $c \in \mathrm{int}(P)$. -/
def boundaryCenter : Euc d :=
  P.interior_nonempty.some

theorem boundaryCenter_mem_interior : boundaryCenter P ∈ interior P.carrier :=
  P.interior_nonempty.some_mem

theorem exists_inradius_ball :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (boundaryCenter P) r ⊆ P.carrier := by
  obtain ⟨r₀, hr₀, hball⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (boundaryCenter_mem_interior P))
  refine ⟨r₀ / 2, half_pos hr₀, fun x hx ↦ hball ?_⟩
  rw [Metric.mem_ball]
  exact lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith)

/-- Positive inradius witness $r_{\mathrm{in}} > 0$ with
$\overline{B}(c, r_{\mathrm{in}}) \subseteq P$. -/
def boundaryInradius : ℝ :=
  (exists_inradius_ball P).choose

theorem boundaryInradius_pos : 0 < boundaryInradius P :=
  (exists_inradius_ball P).choose_spec.1

theorem closedBall_boundaryInradius_subset :
    Metric.closedBall (boundaryCenter P) (boundaryInradius P) ⊆ P.carrier :=
  (exists_inradius_ball P).choose_spec.2

theorem exists_circumradius_ball :
    ∃ R : ℝ, boundaryInradius P ≤ R ∧
      P.carrier ⊆ Metric.closedBall (boundaryCenter P) R := by
  obtain ⟨R₀, hR₀⟩ :=
    (Metric.isBounded_iff_subset_closedBall (boundaryCenter P)).mp P.isBounded
  refine ⟨max (boundaryInradius P) R₀, le_max_left _ _,
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_right _ _))⟩

/-- Circumradius witness $R_{\max} \ge r_{\mathrm{in}} > 0$ with
$P \subseteq \overline{B}(c, R_{\max})$. -/
def boundaryCircumradius : ℝ :=
  (exists_circumradius_ball P).choose

theorem boundaryInradius_le_circumradius : boundaryInradius P ≤ boundaryCircumradius P :=
  (exists_circumradius_ball P).choose_spec.1

theorem boundaryCircumradius_pos : 0 < boundaryCircumradius P :=
  lt_of_lt_of_le (boundaryInradius_pos P) (boundaryInradius_le_circumradius P)

theorem carrier_subset_closedBall_circumradius :
    P.carrier ⊆ Metric.closedBall (boundaryCenter P) (boundaryCircumradius P) :=
  (exists_circumradius_ball P).choose_spec.2

/-- Explicit radial bi-Lipschitz upper constant
$C_P := \frac{\pi}{r_{\mathrm{in}}}\left(\frac{R_{\max}^2}{r_{\mathrm{in}}} + R_{\max}\right)$.
-/
def boundaryLipschitzConst : ℝ :=
  Real.pi / boundaryInradius P *
    (boundaryCircumradius P ^ 2 / boundaryInradius P + boundaryCircumradius P)

theorem boundaryLipschitzConst_pos : 0 < boundaryLipschitzConst P :=
  boundary_rad_lip_pos (boundaryInradius_pos P) (boundaryCircumradius_pos P)

private theorem gauge_le_div_inradius (w : Euc d) :
    gauge (polytopeGaugeSet P (boundaryCenter P)) w ≤ ‖w‖ / boundaryInradius P := by
  have hr : 0 < boundaryInradius P := boundaryInradius_pos P
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    refine gauge_le_of_mem (div_nonneg hwn.le hr.le) ?_
    refine ⟨(boundaryInradius P / ‖w‖) • w, ?_, ?_⟩
    · show boundaryCenter P + (boundaryInradius P / ‖w‖) • w ∈ P.carrier
      apply closedBall_boundaryInradius_subset P
      rw [Metric.mem_closedBall, dist_self_add_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hr hwn), div_mul_cancel₀ _ hwn.ne']
    · simp only [smul_smul]
      have : ‖w‖ / boundaryInradius P * (boundaryInradius P / ‖w‖) = 1 := by
        field_simp [hr.ne', hwn.ne']
      rw [this, one_smul]

private theorem div_circumradius_le_gauge (w : Euc d) :
    ‖w‖ / boundaryCircumradius P ≤ gauge (polytopeGaugeSet P (boundaryCenter P)) w := by
  have hR : 0 < boundaryCircumradius P := boundaryCircumradius_pos P
  have hr : 0 < boundaryInradius P := boundaryInradius_pos P
  rw [gauge]
  refine le_csInf ?_ ?_
  · refine ⟨(‖w‖ + 1) / boundaryInradius P, by positivity, ?_⟩
    refine ⟨(boundaryInradius P / (‖w‖ + 1)) • w, ?_, ?_⟩
    · show boundaryCenter P + (boundaryInradius P / (‖w‖ + 1)) • w ∈ P.carrier
      apply closedBall_boundaryInradius_subset P
      rw [Metric.mem_closedBall, dist_self_add_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos hr (by positivity))]
      have hle : ‖w‖ ≤ ‖w‖ + 1 := by linarith
      calc boundaryInradius P / (‖w‖ + 1) * ‖w‖
          ≤ boundaryInradius P / (‖w‖ + 1) * (‖w‖ + 1) := by gcongr
        _ = boundaryInradius P := div_mul_cancel₀ _ (by positivity)
    · simp only [smul_smul]
      have h1 : (‖w‖ + 1) / boundaryInradius P * (boundaryInradius P / (‖w‖ + 1)) = 1 := by
        field_simp [hr.ne', (by positivity : (0 : ℝ) < ‖w‖ + 1).ne']
      rw [h1, one_smul]
  · rintro a ⟨ha, u, hu, rfl⟩
    have huP : boundaryCenter P + u ∈ P.carrier := hu
    have hu_norm : ‖u‖ ≤ boundaryCircumradius P := by
      have := Metric.mem_closedBall.mp (carrier_subset_closedBall_circumradius P huP)
      simpa [dist_eq_norm] using this
    rw [div_le_iff₀ hR, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    exact mul_le_mul_of_nonneg_left hu_norm ha.le

private theorem abs_gauge_sub_le (u v : Euc d) :
    |gauge (polytopeGaugeSet P (boundaryCenter P)) u -
      gauge (polytopeGaugeSet P (boundaryCenter P)) v| ≤
      ‖u - v‖ / boundaryInradius P := by
  have hc := boundaryCenter_mem_interior P
  have hconv : Convex ℝ (polytopeGaugeSet P (boundaryCenter P)) :=
    P.convex.translate_preimage_right (boundaryCenter P)
  have habs : Absorbent ℝ (polytopeGaugeSet P (boundaryCenter P)) :=
    absorbent_nhds_zero ((continuous_const_add (boundaryCenter P)).continuousAt.preimage_mem_nhds
      (by simpa using mem_interior_iff_mem_nhds.mp hc))
  have h1 : gauge (polytopeGaugeSet P (boundaryCenter P)) u -
      gauge (polytopeGaugeSet P (boundaryCenter P)) v ≤ ‖u - v‖ / boundaryInradius P := by
    have hadd : gauge (polytopeGaugeSet P (boundaryCenter P)) (v + (u - v)) ≤
        gauge (polytopeGaugeSet P (boundaryCenter P)) v +
          gauge (polytopeGaugeSet P (boundaryCenter P)) (u - v) :=
      gauge_add_le hconv habs v (u - v)
    rw [add_sub_cancel] at hadd
    linarith [gauge_le_div_inradius P (u - v)]
  have h2 : gauge (polytopeGaugeSet P (boundaryCenter P)) v -
      gauge (polytopeGaugeSet P (boundaryCenter P)) u ≤ ‖u - v‖ / boundaryInradius P := by
    have hadd : gauge (polytopeGaugeSet P (boundaryCenter P)) (u + (v - u)) ≤
        gauge (polytopeGaugeSet P (boundaryCenter P)) u +
          gauge (polytopeGaugeSet P (boundaryCenter P)) (v - u) :=
      gauge_add_le hconv habs u (v - u)
    rw [add_sub_cancel] at hadd
    have hns : ‖v - u‖ = ‖u - v‖ := norm_sub_rev v u
    linarith [hns ▸ gauge_le_div_inradius P (v - u)]
  exact abs_le.mpr ⟨by linarith, h1⟩

private theorem norm_radialBoundaryInv_sub_le (z₁ z₂ : Metric.sphere (boundaryCenter P) 1) :
    ‖radialBoundaryInv P (boundaryCenter P) z₁.1 -
        radialBoundaryInv P (boundaryCenter P) z₂.1‖ ≤
      (boundaryCircumradius P ^ 2 / boundaryInradius P + boundaryCircumradius P) *
        ‖z₁.1 - z₂.1‖ := by
  let c := boundaryCenter P
  let u : Euc d := z₁.1 - c
  let v : Euc d := z₂.1 - c
  have hu : ‖u‖ = 1 := by simpa [u, c, dist_eq_norm] using Metric.mem_sphere.mp z₁.2
  have hv : ‖v‖ = 1 := by simpa [v, c, dist_eq_norm] using Metric.mem_sphere.mp z₂.2
  let gu := gauge (polytopeGaugeSet P c) u
  let gv := gauge (polytopeGaugeSet P c) v
  have hgu_ge : 1 / boundaryCircumradius P ≤ gu := by
    simpa [gu, c, hu] using div_circumradius_le_gauge P u
  have hgv_ge : 1 / boundaryCircumradius P ≤ gv := by
    simpa [gv, c, hv] using div_circumradius_le_gauge P v
  have hgv_pos : 0 < gv := lt_of_lt_of_le (by have := boundaryCircumradius_pos P; positivity) hgv_ge
  have hgv_inv : gv⁻¹ ≤ boundaryCircumradius P := by
    rw [inv_le_comm₀ hgv_pos (boundaryCircumradius_pos P)]
    simpa [one_div] using hgv_ge
  have huv : u - v = z₁.1 - z₂.1 := by simp only [u, v]; abel
  have hinv_diff : |gu⁻¹ - gv⁻¹| ≤
      boundaryCircumradius P ^ 2 / boundaryInradius P * ‖z₁.1 - z₂.1‖ :=
    boundary_gauge_inv_lipschitz_bound (boundaryInradius_pos P) (boundaryCircumradius_pos P)
      hgu_ge hgv_ge (by simpa [gu, gv, c, huv] using abs_gauge_sub_le P u v)
  have hdiff_eq :
      radialBoundaryInv P (boundaryCenter P) z₁.1 -
          radialBoundaryInv P (boundaryCenter P) z₂.1 =
        (gu⁻¹ - gv⁻¹) • u + gv⁻¹ • (u - v) := by
    simp only [radialBoundaryInv, u, v, gu, gv, c]
    module
  calc ‖radialBoundaryInv P (boundaryCenter P) z₁.1 -
          radialBoundaryInv P (boundaryCenter P) z₂.1‖
      = ‖(gu⁻¹ - gv⁻¹) • u + gv⁻¹ • (u - v)‖ := by rw [hdiff_eq]
    _ ≤ ‖(gu⁻¹ - gv⁻¹) • u‖ + ‖gv⁻¹ • (u - v)‖ := norm_add_le _ _
    _ = |gu⁻¹ - gv⁻¹| * 1 + gv⁻¹ * ‖z₁.1 - z₂.1‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu,
          abs_of_pos (inv_pos.mpr hgv_pos), huv]
    _ ≤ (boundaryCircumradius P ^ 2 / boundaryInradius P * ‖z₁.1 - z₂.1‖) * 1 +
          boundaryCircumradius P * ‖z₁.1 - z₂.1‖ := by
        gcongr
    _ = (boundaryCircumradius P ^ 2 / boundaryInradius P + boundaryCircumradius P) *
          ‖z₁.1 - z₂.1‖ := by ring

private theorem exists_ortho_unit_decomp_euc (hd : 2 ≤ d) {u v : Euc d}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ w : Euc d, ‖w‖ = 1 ∧ ⟪u, w⟫ = 0 ∧
      v = Real.cos (InnerProductGeometry.angle u v) • u +
        Real.sin (InnerProductGeometry.angle u v) • w := by
  set θ := InnerProductGeometry.angle u v
  have hinner : ⟪u, v⟫ = Real.cos θ :=
    InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hu hv
  have hsin_nn : 0 ≤ Real.sin θ := InnerProductGeometry.sin_angle_nonneg u v
  by_cases hsin0 : Real.sin θ = 0
  · -- Pick any unit vector `w` orthogonal to `u` using `2 ≤ d`.
    have hlt : Module.finrank ℝ (ℝ ∙ u) < Module.finrank ℝ (Euc d) := by
      have h1 : Module.finrank ℝ (ℝ ∙ u) ≤ 1 :=
        (finrank_span_le_card ({u} : Set (Euc d))).trans (by simp)
      rw [finrank_euclideanSpace_fin]
      omega
    have hne_top : (ℝ ∙ u) ≠ ⊤ := fun htop ↦ by
      rw [htop, finrank_top] at hlt
      exact lt_irrefl _ hlt
    have horth_ne : (ℝ ∙ u)ᗮ ≠ ⊥ := by
      intro hbot
      exact hne_top (by
        have := Submodule.orthogonal_orthogonal (ℝ ∙ u)
        rw [hbot, Submodule.bot_orthogonal_eq_top] at this
        exact this.symm)
    obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
    have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
    refine ⟨‖w₀‖⁻¹ • w₀, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hw₀_pos.ne']
    · rw [inner_smul_right, real_inner_comm]
      have h0 : ⟪w₀, u⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hw₀_mem
      rw [h0, mul_zero]
    · rw [hsin0, zero_smul, add_zero]
      have hsq : ‖v - Real.cos θ • u‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hv, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs,
          inner_smul_right, real_inner_comm, hinner]
        have hsc := Real.sin_sq_add_cos_sq θ
        rw [hsin0, zero_pow two_ne_zero, zero_add] at hsc
        linarith
      have hsub0 : v - Real.cos θ • u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      exact sub_eq_zero.mp hsub0
  · have hsin_pos : 0 < Real.sin θ := lt_of_le_of_ne hsin_nn (Ne.symm hsin0)
    let w : Euc d := (Real.sin θ)⁻¹ • (v - Real.cos θ • u)
    have hsq : ‖v - Real.cos θ • u‖ ^ 2 = Real.sin θ ^ 2 := by
      rw [norm_sub_sq_real, hv, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs,
        inner_smul_right, real_inner_comm, hinner]
      linarith [Real.sin_sq_add_cos_sq θ]
    have hnorm_diff : ‖v - Real.cos θ • u‖ = Real.sin θ :=
      (sq_eq_sq₀ (norm_nonneg _) hsin_pos.le).mp hsq
    refine ⟨w, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsin_pos, hnorm_diff,
        inv_mul_cancel₀ hsin_pos.ne']
    · simp only [w, inner_smul_right, inner_sub_right, hinner, real_inner_self_eq_norm_sq,
        hu, one_pow, mul_one, sub_self, mul_zero]
    · simp only [w, smul_smul, mul_inv_cancel₀ hsin_pos.ne', one_smul]
      abel

private theorem angle_le_half_pi_mul_norm_sub {u v : Euc d} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    InnerProductGeometry.angle u v ≤ Real.pi / 2 * ‖u - v‖ := by
  set θ := InnerProductGeometry.angle u v
  have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg u v
  have hθpi : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi u v
  have hinner : ⟪u, v⟫ = Real.cos θ :=
    InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hu hv
  have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (θ / 2)
    have htwo : 2 * (θ / 2) = θ := by ring
    rw [htwo] at h2
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsq : ‖u - v‖ ^ 2 = (2 * Real.sin (θ / 2)) ^ 2 := by
    rw [norm_sub_sq_real, hu, hv, hinner]
    linarith
  have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hnorm_eq : ‖u - v‖ = 2 * Real.sin (θ / 2) :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hjordan : 2 / Real.pi * (θ / 2) ≤ Real.sin (θ / 2) :=
    Real.mul_le_sin (by linarith) (by linarith)
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [hnorm_eq]
  have hmul : θ / Real.pi ≤ Real.sin (θ / 2) := by
    have : 2 / Real.pi * (θ / 2) = θ / Real.pi := by ring
    linarith
  have h1 : θ ≤ Real.sin (θ / 2) * Real.pi := (div_le_iff₀ hpi).mp hmul
  linarith

private theorem norm_unit_sub_le_two_div_mul (a b : Euc d) {r : ℝ} (hr : 0 < r)
    (ha : r ≤ ‖a‖) (hb : r ≤ ‖b‖) :
    ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 / r * ‖a - b‖ := by
  have ha_pos : 0 < ‖a‖ := lt_of_lt_of_le hr ha
  have hb_pos : 0 < ‖b‖ := lt_of_lt_of_le hr hb
  have hsplit : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b =
      ‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b := by
    module
  have hinv_eq : ‖a‖⁻¹ - ‖b‖⁻¹ = (‖b‖ - ‖a‖) / (‖a‖ * ‖b‖) := by
    field_simp [ha_pos.ne', hb_pos.ne']
  have habs : |‖a‖⁻¹ - ‖b‖⁻¹| * ‖b‖ ≤ ‖a‖⁻¹ * ‖a - b‖ := by
    rw [hinv_eq, abs_div, abs_of_pos (mul_pos ha_pos hb_pos)]
    have htri : |‖b‖ - ‖a‖| ≤ ‖a - b‖ := by
      rw [abs_sub_comm]
      exact abs_norm_sub_norm_le a b
    calc |‖b‖ - ‖a‖| / (‖a‖ * ‖b‖) * ‖b‖
        = |‖b‖ - ‖a‖| / ‖a‖ := by field_simp [ha_pos.ne', hb_pos.ne']
      _ ≤ ‖a - b‖ / ‖a‖ := div_le_div_of_nonneg_right htri ha_pos.le
      _ = ‖a‖⁻¹ * ‖a - b‖ := by rw [div_eq_inv_mul]
  calc ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖
      = ‖‖a‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • b‖ := by rw [hsplit]
    _ ≤ ‖‖a‖⁻¹ • (a - b)‖ + ‖(‖a‖⁻¹ - ‖b‖⁻¹) • b‖ :=
        norm_add_le _ _
    _ = ‖a‖⁻¹ * ‖a - b‖ + |‖a‖⁻¹ - ‖b‖⁻¹| * ‖b‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr ha_pos)]
    _ ≤ ‖a‖⁻¹ * ‖a - b‖ + ‖a‖⁻¹ * ‖a - b‖ := add_le_add le_rfl habs
    _ = 2 * ‖a‖⁻¹ * ‖a - b‖ := by ring
    _ ≤ 2 * r⁻¹ * ‖a - b‖ := by
        have hinv_le : ‖a‖⁻¹ ≤ r⁻¹ := (inv_le_inv₀ ha_pos hr).mpr ha
        gcongr
    _ = 2 / r * ‖a - b‖ := by ring

private theorem boundaryInradius_le_norm_sub_center {x : Euc d} (hx : x ∈ frontier P.carrier) :
    boundaryInradius P ≤ ‖x - boundaryCenter P‖ := by
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen (Metric.ball (boundaryCenter P) (boundaryInradius P)) := isOpen_ball
  have hsub : Metric.ball (boundaryCenter P) (boundaryInradius P) ⊆ P.carrier :=
    Metric.ball_subset_closedBall.trans (closedBall_boundaryInradius_subset P)
  have hx_int : x ∈ interior P.carrier :=
    (interior_maximal hsub hopen) (by simpa [Metric.mem_ball, dist_eq_norm] using hlt)
  exact hx.2 hx_int

/-- Explicit radial bi-Lipschitz upper bound on `TauCeti.intrinsicEDist` on `frontier P.carrier`
for `2 ≤ d`. -/
theorem intrinsicEDist_frontier_le_mul_norm (hd : 2 ≤ d) (x y : ↥(frontier P.carrier)) :
    TauCeti.intrinsicEDist x y ≤
      ENNReal.ofReal (boundaryLipschitzConst P * ‖x.1 - y.1‖) := by
  set c := boundaryCenter P
  have hc := boundaryCenter_mem_interior P
  set r := boundaryInradius P
  set R := boundaryCircumradius P
  have hr : 0 < r := boundaryInradius_pos P
  have hR : 0 < R := boundaryCircumradius_pos P
  set LΨ : ℝ := R ^ 2 / r + R
  have hLΨ : 0 ≤ LΨ := by positivity
  -- Project `x` and `y` to unit sphere `Metric.sphere c 1`.
  have hx_ne : x.1 ≠ c := frontier_ne_center hc x.2
  have hy_ne : y.1 ≠ c := frontier_ne_center hc y.2
  set z₁ : Metric.sphere c 1 := ⟨radialProj c 1 x.1, radialProj_mem_sphere hx_ne one_pos⟩
  set z₂ : Metric.sphere c 1 := ⟨radialProj c 1 y.1, radialProj_mem_sphere hy_ne one_pos⟩
  set u : Euc d := z₁.1 - c
  set v : Euc d := z₂.1 - c
  have hu : ‖u‖ = 1 := by simpa [u, dist_eq_norm] using Metric.mem_sphere.mp z₁.2
  have hv : ‖v‖ = 1 := by simpa [v, dist_eq_norm] using Metric.mem_sphere.mp z₂.2
  set θ : ℝ := InnerProductGeometry.angle u v
  have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg u v
  obtain ⟨w, hw, huw, hv_eq⟩ := exists_ortho_unit_decomp_euc hd hu hv
  -- Construct great-circle arc `σ : ℝ → Metric.sphere c 1` from `z₁` to `z₂`.
  let σ_euc : ℝ → Euc d := fun t ↦ c + Real.cos (t * θ) • u + Real.sin (t * θ) • w
  have hσ_sphere (t : ℝ) : σ_euc t ∈ Metric.sphere c 1 := by
    rw [Metric.mem_sphere, dist_eq_norm]
    have hsub : σ_euc t - c = Real.cos (t * θ) • u + Real.sin (t * θ) • w := by
      simp only [σ_euc]; abel
    rw [hsub]
    have hsq : ‖Real.cos (t * θ) • u + Real.sin (t * θ) • w‖ ^ 2 = 1 ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu, hw,
        mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, inner_smul_right, huw]
      linarith [Real.sin_sq_add_cos_sq (t * θ)]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  let σ : ℝ → Metric.sphere c 1 := fun t ↦ ⟨σ_euc t, hσ_sphere t⟩
  have hσ_lip (s t : ℝ) : ‖σ_euc s - σ_euc t‖ ≤ |s - t| * θ := by
    have hdiff : σ_euc s - σ_euc t =
        (Real.cos (s * θ) - Real.cos (t * θ)) • u +
          (Real.sin (s * θ) - Real.sin (t * θ)) • w := by
      simp only [σ_euc]; module
    have hsq : ‖σ_euc s - σ_euc t‖ ^ 2 = (2 * Real.sin ((s - t) * θ / 2)) ^ 2 := by
      rw [hdiff, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        hu, hw, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, inner_smul_right, huw]
      have hsc_s := Real.sin_sq_add_cos_sq (s * θ)
      have hsc_t := Real.sin_sq_add_cos_sq (t * θ)
      have hcos_sub := Real.cos_sub (s * θ) (t * θ)
      have hcos_half := Real.cos_two_mul ((s - t) * θ / 2)
      have htwo : 2 * ((s - t) * θ / 2) = s * θ - t * θ := by ring
      rw [htwo] at hcos_half
      have hsc_h := Real.sin_sq_add_cos_sq ((s - t) * θ / 2)
      linarith
    have hnorm_eq : ‖σ_euc s - σ_euc t‖ = 2 * |Real.sin ((s - t) * θ / 2)| := by
      have hsq2 : ‖σ_euc s - σ_euc t‖ ^ 2 = (2 * |Real.sin ((s - t) * θ / 2)|) ^ 2 := by
        rw [hsq, mul_pow, mul_pow, sq_abs]
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq2
    rw [hnorm_eq]
    calc 2 * |Real.sin ((s - t) * θ / 2)|
        ≤ 2 * |(s - t) * θ / 2| :=
          mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two
      _ = |s - t| * θ := by
          rw [abs_div, abs_mul, abs_two, abs_of_nonneg hθ0]
          ring
  -- Push `σ` onto `frontier P.carrier` via `radialBoundaryHomeomorph.symm`.
  let φ := radialBoundaryHomeomorph P hc one_pos
  let γ : ℝ → ↥(frontier P.carrier) := fun t ↦ φ.symm (σ t)
  have hγ_lip : LipschitzWith (LΨ * θ).toNNReal γ := by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    rw [Real.coe_toNNReal _ (mul_nonneg hLΨ hθ0)]
    have h1 : dist (γ s) (γ t) =
        ‖radialBoundaryInv P c (σ s).1 - radialBoundaryInv P c (σ t).1‖ := by
      rw [Subtype.dist_eq, dist_eq_norm]
      simp [γ, φ, c]
    rw [h1]
    calc ‖radialBoundaryInv P c (σ s).1 - radialBoundaryInv P c (σ t).1‖
        ≤ LΨ * ‖σ_euc s - σ_euc t‖ := norm_radialBoundaryInv_sub_le P (σ s) (σ t)
      _ ≤ LΨ * (|s - t| * θ) := mul_le_mul_of_nonneg_left (hσ_lip s t) hLΨ
      _ = LΨ * θ * dist s t := by rw [Real.dist_eq]; ring
  have hγ0 : γ 0 = x := by
    have hσ0 : σ 0 = φ x := by
      apply Subtype.ext
      change σ_euc 0 = z₁.1
      simp only [σ_euc, zero_mul, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, u]
      abel
    simp [γ, hσ0]
  have hγ1 : γ 1 = y := by
    have hσ1 : σ 1 = φ y := by
      apply Subtype.ext
      change σ_euc 1 = z₂.1
      simp only [σ_euc, one_mul]
      have : c + Real.cos θ • u + Real.sin θ • w =
          c + (Real.cos θ • u + Real.sin θ • w) := by
        abel
      rw [this, ← hv_eq]
      simp only [v]
      abel
    simp [γ, hσ1]
  have hvar : TauCeti.intrinsicEDist x y ≤ ENNReal.ofReal (LΨ * θ) := by
    calc TauCeti.intrinsicEDist x y
        = TauCeti.intrinsicEDist (γ 0) (γ 1) := by rw [hγ0, hγ1]
      _ ≤ eVariationOn γ (Icc 0 1) :=
          TauCeti.intrinsicEDist_le_eVariationOn_Icc zero_le_one hγ_lip.continuous.continuousOn
      _ ≤ ((LΨ * θ).toNNReal : ℝ≥0∞) * eVariationOn id (Icc (0 : ℝ) 1) :=
          hγ_lip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_id _)
      _ = ENNReal.ofReal (LΨ * θ) := by
          rw [eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
          rfl
  -- Bound `θ ≤ (π / 2) * ‖u - v‖ ≤ (π / r) * ‖x - y‖`.
  have hθ_le : θ ≤ Real.pi / r * ‖x.1 - y.1‖ := by
    have h1 := angle_le_half_pi_mul_norm_sub hu hv
    have hu_eq : u = ‖x.1 - c‖⁻¹ • (x.1 - c) := by
      simp [u, z₁, radialProj_sub_center, one_div]
    have hv_eq2 : v = ‖y.1 - c‖⁻¹ • (y.1 - c) := by
      simp [v, z₂, radialProj_sub_center, one_div]
    have h2 : ‖u - v‖ ≤ 2 / r * ‖x.1 - y.1‖ := by
      rw [hu_eq, hv_eq2]
      have hxy : (x.1 - c) - (y.1 - c) = x.1 - y.1 := by abel
      simpa [hxy] using norm_unit_sub_le_two_div_mul (x.1 - c) (y.1 - c) hr
        (boundaryInradius_le_norm_sub_center P x.2) (boundaryInradius_le_norm_sub_center P y.2)
    calc θ ≤ Real.pi / 2 * ‖u - v‖ := h1
      _ ≤ Real.pi / 2 * (2 / r * ‖x.1 - y.1‖) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = Real.pi / r * ‖x.1 - y.1‖ := by ring
  refine hvar.trans (ENNReal.ofReal_le_ofReal ?_)
  calc LΨ * θ ≤ LΨ * (Real.pi / r * ‖x.1 - y.1‖) := mul_le_mul_of_nonneg_left hθ_le hLΨ
    _ = boundaryLipschitzConst P * ‖x.1 - y.1‖ := by
        simp only [boundaryLipschitzConst, LΨ, r, R]; ring

theorem intrinsicEDist_frontier_ne_top (hd : 2 ≤ d) (x y : ↥(frontier P.carrier)) :
    TauCeti.intrinsicEDist x y ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (intrinsicEDist_frontier_le_mul_norm P hd x y)

end RadialBiLipschitz

/-! ### 3. Intrinsic `MetricSpace`, Topology, Length Space, and Proper Geodesic Space -/

namespace BoundaryPoint

variable {d : ℕ} {P : ConvexPolytope d}

/-- Global intrinsic `MetricSpace` on `BoundaryPoint P`: for `2 ≤ d`, `dist x y` is literally
`(TauCeti.intrinsicEDist x.toFrontier y.toFrontier).toReal`; for `d < 2`, it falls back to
chordal distance `dist x.val y.val` so no side condition is needed on the instance. -/
instance instMetricSpace (P : ConvexPolytope d) : MetricSpace (BoundaryPoint P) where
  dist x y :=
    if 2 ≤ d then (TauCeti.intrinsicEDist x.toFrontier y.toFrontier).toReal
    else dist x.val y.val
  dist_self x := by
    split_ifs <;> simp
  dist_comm x y := by
    split_ifs
    · rw [TauCeti.intrinsicEDist_comm]
    · exact dist_comm x.val y.val
  dist_triangle x y z := by
    split_ifs with hd
    · have h1 := intrinsicEDist_frontier_ne_top P hd x.toFrontier y.toFrontier
      have h2 := intrinsicEDist_frontier_ne_top P hd y.toFrontier z.toFrontier
      have htri := TauCeti.intrinsicEDist_triangle x.toFrontier y.toFrontier z.toFrontier
      exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) htri).trans_eq
        (ENNReal.toReal_add h1 h2)
    · exact dist_triangle x.val y.val z.val
  eq_of_dist_eq_zero {x y} h := by
    split_ifs at h with hd
    · have hfin := intrinsicEDist_frontier_ne_top P hd x.toFrontier y.toFrontier
      have hed0 : TauCeti.intrinsicEDist x.toFrontier y.toFrontier = 0 :=
        (ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right hfin
      have hle : edist x.toFrontier y.toFrontier = 0 :=
        nonpos_iff_eq_zero.mp ((TauCeti.edist_le_intrinsicEDist _ _).trans_eq hed0)
      exact toFrontier_injective (edist_eq_zero.mp hle)
    · exact BoundaryPoint.ext (eq_of_dist_eq_zero h)

theorem boundaryDist_eq_intrinsicEDist_toReal (hd : 2 ≤ d) (x y : BoundaryPoint P) :
    dist x y = (TauCeti.intrinsicEDist x.toFrontier y.toFrontier).toReal :=
  ite_eq_left hd

theorem boundaryEDist_eq_intrinsicEDist (hd : 2 ≤ d) (x y : BoundaryPoint P) :
    edist x y = TauCeti.intrinsicEDist x.toFrontier y.toFrontier := by
  rw [edist_dist, boundaryDist_eq_intrinsicEDist_toReal hd,
    ENNReal.ofReal_toReal (intrinsicEDist_frontier_ne_top P hd x.toFrontier y.toFrontier)]

/-- Ambient Euclidean chordal distance is always bounded above by intrinsic boundary distance. -/
theorem dist_le_boundaryDist (x y : BoundaryPoint P) :
    ‖x.val - y.val‖ ≤ dist x y := by
  change ‖x.val - y.val‖ ≤
    if 2 ≤ d then (TauCeti.intrinsicEDist x.toFrontier y.toFrontier).toReal else dist x.val y.val
  split_ifs with hd
  · have hfin := intrinsicEDist_frontier_ne_top P hd x.toFrontier y.toFrontier
    have hle := TauCeti.edist_le_intrinsicEDist x.toFrontier y.toFrontier
    have hreal := ENNReal.toReal_mono hfin hle
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, Subtype.dist_eq, dist_eq_norm] at hreal
    exact hreal
  · exact (dist_eq_norm x.val y.val).ge

/-- Explicit radial bi-Lipschitz upper bound $d_{\partial P}(x, y) \le C_P \|x - y\|_2$. -/
theorem boundaryDist_le_lipschitzConst_mul_norm (hd : 2 ≤ d) (x y : BoundaryPoint P) :
    dist x y ≤ boundaryLipschitzConst P * ‖x.val - y.val‖ := by
  rw [boundaryDist_eq_intrinsicEDist_toReal hd]
  have h := intrinsicEDist_frontier_le_mul_norm P hd x.toFrontier y.toFrontier
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (boundaryLipschitzConst_pos P).le (norm_nonneg _)))

/-- Existential radial bi-Lipschitz upper bound on `BoundaryPoint P` for `2 ≤ d`. -/
theorem boundaryDist_le_mul_norm (P : ConvexPolytope d) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : BoundaryPoint P, dist x y ≤ C * ‖x.val - y.val‖ :=
  ⟨boundaryLipschitzConst P, boundaryLipschitzConst_pos P,
    boundaryDist_le_lipschitzConst_mul_norm hd⟩

theorem lipschitzWith_one_val (P : ConvexPolytope d) :
    LipschitzWith 1 (BoundaryPoint.val : BoundaryPoint P → Euc d) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm, one_mul] using dist_le_boundaryDist x y

theorem lipschitzWith_one_toFrontier (P : ConvexPolytope d) :
    LipschitzWith 1 (BoundaryPoint.toFrontier : BoundaryPoint P → ↥(frontier P.carrier)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Subtype.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
    exact dist_le_boundaryDist x y

theorem lipschitzWith_ofFrontier (P : ConvexPolytope d) (hd : 2 ≤ d) :
    LipschitzWith (boundaryLipschitzConst P).toNNReal
      (BoundaryPoint.ofFrontier : ↥(frontier P.carrier) → BoundaryPoint P) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.coe_toNNReal _ (boundaryLipschitzConst_pos P).le]
    simpa [Subtype.dist_eq, dist_eq_norm] using
      boundaryDist_le_lipschitzConst_mul_norm hd (ofFrontier x) (ofFrontier y)

/-- Bi-Lipschitz homeomorphism between `BoundaryPoint P` (intrinsic length topology) and
`↥(frontier P.carrier)` (Euclidean subspace topology). -/
def homeomorphFrontier (P : ConvexPolytope d) :
    BoundaryPoint P ≃ₜ ↥(frontier P.carrier) where
  toEquiv := equivFrontier P
  continuous_toFun := (lipschitzWith_one_toFrontier P).continuous
  continuous_invFun := by
    by_cases hd : 2 ≤ d
    · exact (lipschitzWith_ofFrontier P hd).continuous
    · refine (Isometry.of_dist_eq fun x y ↦ ?_).continuous
      change (if 2 ≤ d then _ else dist x.1 y.1) = dist x y
      rw [ite_eq_right hd]
      rfl

instance instCompactSpace (P : ConvexPolytope d) : CompactSpace (BoundaryPoint P) :=
  have hcomp : IsCompact (frontier P.carrier) :=
    P.isCompact.of_isClosed_subset isClosed_frontier
      (by rw [frontier, P.isClosed.closure_eq]; exact sdiff_subset)
  have : CompactSpace ↥(frontier P.carrier) := isCompact_iff_compactSpace.mp hcomp
  (homeomorphFrontier P).symm.compactSpace

instance instCompleteSpace (P : ConvexPolytope d) : CompleteSpace (BoundaryPoint P) :=
  completeSpace_of_isComplete_univ isCompact_univ.isComplete

instance instSecondCountableTopology (P : ConvexPolytope d) :
    SecondCountableTopology (BoundaryPoint P) :=
  (homeomorphFrontier P).secondCountableTopology

instance instBoundedSpace (P : ConvexPolytope d) : BoundedSpace (BoundaryPoint P) :=
  ⟨isCompact_univ.isBounded⟩

instance instMeasurableSpace (P : ConvexPolytope d) : MeasurableSpace (BoundaryPoint P) :=
  borel (BoundaryPoint P)

instance instBorelSpace (P : ConvexPolytope d) : BorelSpace (BoundaryPoint P) :=
  ⟨rfl⟩

theorem nonempty (P : ConvexPolytope d) (hd : 1 ≤ d) : Nonempty (BoundaryPoint P) :=
  let ⟨v⟩ := P.vertex_nonempty hd
  ⟨vertexBoundaryPoint P hd v⟩

/-- For every continuous curve on `[0, 1]` in `BoundaryPoint P` (`2 ≤ d`), total variation in the
intrinsic boundary metric equals total variation in the ambient Euclidean metric. -/
theorem eVariationOn_boundaryPoint_eq_frontier (hd : 2 ≤ d) {γ : ℝ → BoundaryPoint P}
    (hγ : ContinuousOn γ (Icc 0 1)) :
    eVariationOn γ (Icc 0 1) = eVariationOn (toFrontier ∘ γ) (Icc 0 1) := by
  apply le_antisymm
  · rw [eVariationOn]
    refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
    have hfront : ContinuousOn (toFrontier ∘ γ) (Icc 0 1) :=
      (homeomorphFrontier P).continuous.comp_continuousOn hγ
    have hsum_le : ∀ k : ℕ,
        ∑ i ∈ Finset.range k, edist (γ (u (i + 1))) (γ (u i)) ≤
          eVariationOn (toFrontier ∘ γ) (Icc (u 0) (u k)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hstep : edist (γ (u (k + 1))) (γ (u k)) ≤
            eVariationOn (toFrontier ∘ γ) (Icc (u k) (u (k + 1))) := by
          rw [boundaryEDist_eq_intrinsicEDist hd, TauCeti.intrinsicEDist_comm]
          have hsub : Icc (u k) (u (k + 1)) ⊆ Icc (0 : ℝ) 1 :=
            Icc_subset_Icc (hu_mem k).1 (hu_mem (k + 1)).2
          exact TauCeti.intrinsicEDist_le_eVariationOn_Icc (hu_mono (Nat.le_succ k))
            (hfront.mono hsub)
        have hjoin := eVariationOn.Icc_add_Icc (toFrontier ∘ γ) (s := Set.univ)
          (hu_mono (Nat.zero_le k)) (hu_mono (Nat.le_succ k)) (mem_univ _)
        simp only [univ_inter] at hjoin
        rw [← hjoin]
        exact add_le_add ih hstep
    exact (hsum_le n).trans (eVariationOn.mono _ (Icc_subset_Icc (hu_mem 0).1 (hu_mem n).2))
  · rw [eVariationOn, eVariationOn]
    refine iSup_le fun p ↦ le_iSup_of_le p (Finset.sum_le_sum fun i _ ↦ ?_)
    have h := (lipschitzWith_one_toFrontier P) (γ (p.2.1 (i + 1))) (γ (p.2.1 i))
    simpa [Function.comp_apply] using h

/-- For `2 ≤ d`, `(BoundaryPoint P, d_∂P)` is a length space. -/
theorem isLengthSpace (P : ConvexPolytope d) (hd : 2 ≤ d) :
    TauCeti.IsLengthSpace (BoundaryPoint P) where
  edist_eq_iInf x y := by
    rw [boundaryEDist_eq_intrinsicEDist hd, TauCeti.intrinsicEDist_eq_iInf_isCurveJoining]
    apply le_antisymm
    · refine le_iInf₂ fun γ hγ ↦ ?_
      have hγ' : TauCeti.IsCurveJoining (toFrontier ∘ γ) x.toFrontier y.toFrontier :=
        ⟨(homeomorphFrontier P).continuous.comp_continuousOn hγ.continuousOn,
          by simp [hγ.source], by simp [hγ.target]⟩
      rw [eVariationOn_boundaryPoint_eq_frontier hd hγ.continuousOn]
      exact iInf₂_le (toFrontier ∘ γ) hγ'
    · refine le_iInf₂ fun δ hδ ↦ ?_
      let γ : ℝ → BoundaryPoint P := ofFrontier ∘ δ
      have hγ : TauCeti.IsCurveJoining γ x y :=
        ⟨(homeomorphFrontier P).symm.continuous.comp_continuousOn hδ.continuousOn,
          by simp [γ, hδ.source], by simp [γ, hδ.target]⟩
      have hcomp : toFrontier ∘ γ = δ := by ext t; rfl
      have hvar : eVariationOn γ (Icc 0 1) = eVariationOn δ (Icc 0 1) := by
        rw [eVariationOn_boundaryPoint_eq_frontier hd hγ.continuousOn, hcomp]
      rw [← hvar]
      exact iInf₂_le γ hγ

/-- For `2 ≤ d`, `(BoundaryPoint P, d_∂P)` is a geodesic metric space. -/
theorem isGeodesicSpace (P : ConvexPolytope d) (hd : 2 ≤ d) :
    TauCeti.IsGeodesicSpace (BoundaryPoint P) := by
  have : TauCeti.IsLengthSpace (BoundaryPoint P) := isLengthSpace P hd
  exact TauCeti.isGeodesicSpace_of_properSpace

end BoundaryPoint

/-- **Proper Geodesic Space Theorem (`thm_boundary_geodesic_proper`)**: for every convex
$d$-polytope `P` (`2 ≤ d`), `(BoundaryPoint P, d_∂P)` is a proper length and geodesic space;
in particular, every pair of boundary points is joined by a minimizing geodesic curve. -/
theorem thm_boundary_geodesic_proper {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d) :
    ProperSpace (BoundaryPoint P) ∧
      TauCeti.IsLengthSpace (BoundaryPoint P) ∧
      TauCeti.IsGeodesicSpace (BoundaryPoint P) ∧
      ∀ x y : BoundaryPoint P,
        ∃ γ : ℝ → BoundaryPoint P, TauCeti.IsGeodesicSegment γ x y := by
  have hL : TauCeti.IsLengthSpace (BoundaryPoint P) := BoundaryPoint.isLengthSpace P hd
  have hG : TauCeti.IsGeodesicSpace (BoundaryPoint P) := BoundaryPoint.isGeodesicSpace P hd
  exact ⟨inferInstance, hL, hG, TauCeti.IsGeodesicSpace.exists_isGeodesicSegment⟩

/-! ### 4. Straight Segments in Facets and $1$-Skeleton Edges -/

/-- Whenever the closed Euclidean line segment `[x, y]` lies inside `frontier P.carrier`,
intrinsic boundary distance equals ambient Euclidean norm: $d_{\partial P}(x, y) = \|x - y\|_2$. -/
theorem segment_subset_frontier_boundaryDist_eq_norm {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d)
    {x y : BoundaryPoint P} (hseg : segment ℝ x.val y.val ⊆ frontier P.carrier) :
    dist x y = ‖x.val - y.val‖ := by
  apply le_antisymm _ (BoundaryPoint.dist_le_boundaryDist x y)
  rw [BoundaryPoint.boundaryDist_eq_intrinsicEDist_toReal hd]
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hclamp_mem (t : ℝ) : clamp t ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩
  have hline_mem (t : ℝ) : AffineMap.lineMap x.val y.val (clamp t) ∈ frontier P.carrier := by
    apply hseg
    rw [segment_eq_image_lineMap]
    exact mem_image_of_mem _ (hclamp_mem t)
  let γ : ℝ → ↥(frontier P.carrier) := fun t ↦
    ⟨AffineMap.lineMap x.val y.val (clamp t), hline_mem t⟩
  have hγ_lip : LipschitzOnWith ‖x.val - y.val‖.toNNReal γ (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    rw [Real.coe_toNNReal _ (norm_nonneg _)]
    have hcs : clamp s = s := by
      simp only [clamp, min_eq_right hs.2, max_eq_right hs.1]
    have hct : clamp t = t := by
      simp only [clamp, min_eq_right ht.2, max_eq_right ht.1]
    change dist (AffineMap.lineMap x.val y.val (clamp s))
      (AffineMap.lineMap x.val y.val (clamp t)) ≤ ‖x.val - y.val‖ * dist s t
    rw [hcs, hct, dist_lineMap_lineMap, dist_eq_norm x.val y.val, Real.dist_eq, mul_comm]
  have hγ0 : γ 0 = x.toFrontier := by
    apply Subtype.ext
    change AffineMap.lineMap x.val y.val (clamp 0) = x.val
    have : clamp 0 = 0 := by norm_num [clamp]
    rw [this, AffineMap.lineMap_apply_zero]
  have hγ1 : γ 1 = y.toFrontier := by
    apply Subtype.ext
    change AffineMap.lineMap x.val y.val (clamp 1) = y.val
    have : clamp 1 = 1 := by norm_num [clamp]
    rw [this, AffineMap.lineMap_apply_one]
  have hed_le :
      TauCeti.intrinsicEDist x.toFrontier y.toFrontier ≤ ENNReal.ofReal ‖x.val - y.val‖ := by
    calc TauCeti.intrinsicEDist x.toFrontier y.toFrontier
        = TauCeti.intrinsicEDist (γ 0) (γ 1) := by rw [hγ0, hγ1]
      _ ≤ eVariationOn γ (Icc 0 1) :=
          TauCeti.intrinsicEDist_le_eVariationOn_Icc zero_le_one hγ_lip.continuousOn
      _ ≤ (‖x.val - y.val‖.toNNReal : ℝ≥0∞) * eVariationOn id (Icc (0 : ℝ) 1) :=
          hγ_lip.comp_eVariationOn_le (mapsTo_id _)
      _ = ENNReal.ofReal ‖x.val - y.val‖ := by
          rw [eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
          rfl
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed_le).trans_eq
    (ENNReal.toReal_ofReal (norm_nonneg _))

/-- Straight segments inside any facet `F : P.Facet` are minimizing geodesics in
`(BoundaryPoint P, d_∂P)`: $d_{\partial P}(x, y) = \|x - y\|_2$. -/
theorem facet_segment_boundaryDist_eq_norm {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d)
    (F : P.Facet) {x y : BoundaryPoint P} (hx : x.val ∈ F.carrier) (hy : y.val ∈ F.carrier) :
    dist x y = ‖x.val - y.val‖ :=
  segment_subset_frontier_boundaryDist_eq_norm P hd
    ((F.convex.segment_subset hx hy).trans F.subset_frontier)

/-- Every $1$-skeleton edge $\{u, v\}$ satisfies $d_{\partial P}(u, v) = \|u - v\|_2$. -/
theorem edge_intrinsicDist_eq_norm {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d)
    {u v : P.Vertex} (hadj : P.oneSkeleton.Adj u v) :
    dist (vertexBoundaryPoint P (by omega) u) (vertexBoundaryPoint P (by omega) v) =
      ‖u.1 - v.1‖ :=
  segment_subset_frontier_boundaryDist_eq_norm P hd (P.edge_subset_frontier hd hadj)

/-! ### 5. Boundary $(d - 1)$-Hausdorff Surface Measure, Area, and `BoundaryPolytopeMMS P` -/

section BoundaryMeasure

variable {d : ℕ} (P : ConvexPolytope d)

/-- Intrinsic $(d - 1)$-dimensional Euclidean Hausdorff surface measure $\mathcal{H}^{d-1}$ on
`BoundaryPoint P`. -/
def boundaryHausdorffMeasure : Measure (BoundaryPoint P) :=
  μHE[d - 1]

/-- On any subset of a single facet `facetSet P F`, intrinsic and ambient $(d - 1)$-Hausdorff
measures coincide identically (because `BoundaryPoint.val` is an exact isometry on each facet). -/
theorem boundaryHausdorffMeasure_facet_subset_eq_euc (hd : 2 ≤ d) (F : P.Facet)
    {S : Set (BoundaryPoint P)} (hS : S ⊆ facetSet P F) :
    boundaryHausdorffMeasure P S = (μHE[d - 1] : Measure (Euc d)) (BoundaryPoint.val '' S) := by
  classical
  simp only [boundaryHausdorffMeasure, TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure,
    smul_apply, smul_eq_mul]
  congr 1
  have hle1 :
      (μH[(d - 1 : ℕ)] : Measure (Euc d)) (BoundaryPoint.val '' S) ≤ μH[(d - 1 : ℕ)] S := by
    have h := (BoundaryPoint.lipschitzWith_one_val P).hausdorffMeasure_image_le
      (d := (d - 1 : ℕ)) (Nat.cast_nonneg _) S
    simpa using h
  have hle2 :
      μH[(d - 1 : ℕ)] S ≤ (μH[(d - 1 : ℕ)] : Measure (Euc d)) (BoundaryPoint.val '' S) := by
    obtain ⟨x₀⟩ := BoundaryPoint.nonempty P (by omega)
    let invF : Euc d → BoundaryPoint P := fun z ↦
      if hz : z ∈ F.carrier then ⟨z, F.subset_frontier hz⟩ else x₀
    have hinv_lip : LipschitzOnWith 1 invF (BoundaryPoint.val '' S) := by
      refine LipschitzOnWith.of_dist_le_mul ?_
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      have haF : a.val ∈ F.carrier := hS ha
      have hbF : b.val ∈ F.carrier := hS hb
      simp only [invF, dite_eq_left haF, dite_eq_left hbF, NNReal.coe_one, one_mul, dist_eq_norm]
      exact (facet_segment_boundaryDist_eq_norm P hd F haF hbF).le
    have himg : invF '' (BoundaryPoint.val '' S) = S := by
      ext x
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
        have haF : a.val ∈ F.carrier := hS ha
        have heq : invF a.val = a := by
          simp only [invF, dite_eq_left haF]
        rw [heq]
        exact ha
      · intro hx
        have hxF : x.val ∈ F.carrier := hS hx
        refine ⟨x.val, ⟨x, hx, rfl⟩, ?_⟩
        simp only [invF, dite_eq_left hxF]
    have h := hinv_lip.hausdorffMeasure_image_le (d := (d - 1 : ℕ)) (Nat.cast_nonneg _)
    simpa [himg] using h
  exact le_antisymm hle2 hle1

private theorem facet_eq_carrier_inter_affineSpan (F : P.Facet) :
    F.carrier = P.carrier ∩ (affineSpan ℝ F.carrier : Set (Euc d)) := by
  apply Subset.antisymm (subset_inter F.subset_carrier (subset_affineSpan ℝ F.carrier))
  obtain ⟨c, hc⟩ := P.interior_nonempty
  obtain ⟨nF, δ, hnF, hδ, hFeq, hPle⟩ := F.exists_unit_normal hc
  obtain ⟨y₀, hy₀⟩ := F.nonempty
  -- First show `⟪nF, y - c⟫ = δ` on `affineSpan ℝ F.carrier`.
  let φ : Euc d →ᵃ[ℝ] ℝ :=
    (innerSL ℝ nF).toLinearMap.toAffineMap - AffineMap.const ℝ (Euc d) ⟪nF, c⟫
  have hφ_apply (y : Euc d) : φ y = ⟪nF, y - c⟫ := by
    simp [φ, inner_sub_right]
  have hφ_on : Set.EqOn φ (AffineMap.const ℝ (Euc d) δ) F.carrier := fun y hy ↦ by
    rw [hφ_apply, hFeq y hy]; rfl
  have hφ_span : ∀ y ∈ affineSpan ℝ F.carrier, ⟪nF, y - c⟫ = δ := fun y hy ↦ by
    rw [← hφ_apply]
    exact AffineMap.eqOn_affineSpan hφ_on hy
  -- Any exposed face `{x ∈ P | ⟪nF, x - c⟫ = δ}` equals `F.carrier` because `F` is codim 1.
  intro x ⟨hxP, hxaff⟩
  have hx_eq : ⟪nF, x - c⟫ = δ := hφ_span x hxaff
  -- Show `F.carrier` is exposed by `innerSL ℝ nF`.
  obtain ⟨ℓ, hℓ⟩ := F.isExposed F.nonempty
  have hy₀_mem :
      y₀ ∈ {z ∈ P.carrier | ∀ w ∈ P.carrier, ℓ w ≤ ℓ z} := hℓ ▸ hy₀
  have hℓ_eq (y : Euc d) (hy : y ∈ F.carrier) : ℓ y = ℓ y₀ := by
    have hy_mem : y ∈ {z ∈ P.carrier | ∀ w ∈ P.carrier, ℓ w ≤ ℓ z} := hℓ ▸ hy
    exact le_antisymm (hy₀_mem.2 y hy_mem.1) (hy_mem.2 y₀ hy₀_mem.1)
  have hℓ_on :
      Set.EqOn ℓ.toLinearMap.toAffineMap (AffineMap.const ℝ (Euc d) (ℓ y₀)) F.carrier :=
    hℓ_eq
  have hℓ_x : ℓ x = ℓ y₀ := AffineMap.eqOn_affineSpan hℓ_on hxaff
  rw [hℓ]
  exact ⟨hxP, fun w hw ↦ (hy₀_mem.2 w hw).trans_eq hℓ_x.symm⟩

/-- Every pair of distinct facets intersects in a codimension-$\ge 2$ ridge of zero
$(d - 1)$-dimensional Euclidean Hausdorff measure. -/
theorem facet_inter_euclideanHausdorffMeasure_eq_zero (hd : 2 ≤ d)
    {F₁ F₂ : P.Facet} (hne : F₁ ≠ F₂) :
    (μHE[d - 1] : Measure (Euc d)) (F₁.carrier ∩ F₂.carrier) = 0 := by
  rcases Set.eq_empty_or_nonempty (F₁.carrier ∩ F₂.carrier) with hemp | ⟨q, hq₁, hq₂⟩
  · rw [hemp, measure_empty]
  set A₁ : AffineSubspace ℝ (Euc d) := affineSpan ℝ F₁.carrier
  set A₂ : AffineSubspace ℝ (Euc d) := affineSpan ℝ F₂.carrier
  have hA₁_ne : Nonempty A₁ := ⟨⟨q, subset_affineSpan ℝ F₁.carrier hq₁⟩⟩
  have hdim₁ : Module.finrank ℝ A₁.direction = d - 1 := by
    rw [direction_affineSpan]
    have := F₁.finrank_add_one
    omega
  have hA_ne : A₁ ≠ A₂ := by
    intro heq
    apply hne
    apply ConvexPolytope.Facet.ext
    dsimp only [A₁, A₂] at heq
    rw [facet_eq_carrier_inter_affineSpan P F₁, facet_eq_carrier_inter_affineSpan P F₂, heq]
  -- Pull `A₂` back to an affine subspace `S` of `A₁.direction`;
  -- `S ≠ ⊤` because `A₁ ≠ A₂`.
  let q₁ : A₁ := ⟨q, subset_affineSpan ℝ F₁.carrier hq₁⟩
  let φ : A₁.direction →ᵃ[ℝ] Euc d :=
    A₁.direction.subtype.toAffineMap + AffineMap.const ℝ A₁.direction q
  have hφ_apply (v : A₁.direction) : φ v = ((v +ᵥ q₁ : A₁) : Euc d) := by
    simp [φ, q₁, add_comm]
  let S : AffineSubspace ℝ A₁.direction := A₂.comap φ
  have hS_ne_top : S ≠ ⊤ := by
    intro htop
    -- Then `A₁ ≤ A₂`, and since both have equal finite direction rank `d - 1`, `A₁ = A₂`.
    have hle : A₁ ≤ A₂ := by
      intro x hx
      have hv : x -ᵥ q ∈ A₁.direction := AffineSubspace.vsub_mem_direction hx q₁.2
      have hmem : (⟨x -ᵥ q, hv⟩ : A₁.direction) ∈ S :=
        htop ▸ AffineSubspace.mem_top _ _ _
      have hpx : φ ⟨x -ᵥ q, hv⟩ ∈ A₂ := hmem
      have hxeq : φ ⟨x -ᵥ q, hv⟩ = x := by
        simp [φ, vsub_eq_sub]
      exact hxeq ▸ hpx
    have hdir_le : A₁.direction ≤ A₂.direction := AffineSubspace.direction_le hle
    have hdim₂ : Module.finrank ℝ A₂.direction = d - 1 := by
      rw [direction_affineSpan]
      have := F₂.finrank_add_one
      omega
    have hdir_eq : A₁.direction = A₂.direction :=
      Submodule.eq_of_le_of_finrank_eq hdir_le (hdim₁.trans hdim₂.symm)
    exact hA_ne (AffineSubspace.ext_of_direction_eq hdir_eq
      ⟨q, subset_affineSpan ℝ F₁.carrier hq₁, subset_affineSpan ℝ F₂.carrier hq₂⟩)
  have hsub_inter :
      F₁.carrier ∩ F₂.carrier ⊆ (F₁.carrier ∩ F₂.carrier) ∩ (A₁ : Set (Euc d)) :=
    fun x hx ↦ ⟨hx, subset_affineSpan ℝ F₁.carrier hx.1⟩
  have hpre_sub :
      (fun v : A₁.direction ↦ ((v +ᵥ q₁ : A₁) : Euc d)) ⁻¹'
          (F₁.carrier ∩ F₂.carrier) ⊆
        (S : Set A₁.direction) := by
    intro v hv
    change φ v ∈ A₂
    rw [hφ_apply v]
    exact subset_affineSpan ℝ F₂.carrier hv.2
  have hvol0 : (volume : Measure A₁.direction) (S : Set A₁.direction) = 0 :=
    Measure.addHaar_affineSubspace volume S hS_ne_top
  refine nonpos_iff_eq_zero.mp ?_
  calc (μHE[d - 1] : Measure (Euc d)) (F₁.carrier ∩ F₂.carrier)
      ≤ (μHE[Module.finrank ℝ A₁.direction] : Measure (Euc d))
          ((F₁.carrier ∩ F₂.carrier) ∩ (A₁ : Set (Euc d))) := by
        rw [hdim₁]
        exact measure_mono hsub_inter
    _ = volume ((fun v : A₁.direction ↦ ((v +ᵥ q₁ : A₁) : Euc d)) ⁻¹'
          (F₁.carrier ∩ F₂.carrier)) :=
        (AffineSubspace.volume_preimage_coe_vadd A₁ q₁ _).symm
    _ ≤ volume (S : Set A₁.direction) := measure_mono hpre_sub
    _ = 0 := hvol0

/-- Codimension-2 ridges have zero intrinsic boundary $(d - 1)$-Hausdorff measure. -/
theorem boundaryHausdorffMeasure_facet_inter_eq_zero (hd : 2 ≤ d)
    {F₁ F₂ : P.Facet} (hne : F₁ ≠ F₂) :
    boundaryHausdorffMeasure P (facetSet P F₁ ∩ facetSet P F₂) = 0 := by
  rw [boundaryHausdorffMeasure_facet_subset_eq_euc P hd F₁ inter_subset_left]
  refine nonpos_iff_eq_zero.mp ?_
  calc (μHE[d - 1] : Measure (Euc d)) (BoundaryPoint.val '' (facetSet P F₁ ∩ facetSet P F₂))
      ≤ (μHE[d - 1] : Measure (Euc d)) (F₁.carrier ∩ F₂.carrier) := by
        refine measure_mono ?_
        rintro _ ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
        exact ⟨hx₁, hx₂⟩
    _ = 0 := facet_inter_euclideanHausdorffMeasure_eq_zero P hd hne

/-- Every facet subset `facetSet P F` is closed (hence Borel measurable) in `BoundaryPoint P`. -/
theorem isClosed_facetSet (F : P.Facet) : IsClosed (facetSet P F) :=
  F.isClosed.preimage (BoundaryPoint.lipschitzWith_one_val P).continuous

/-- Facet covering of `BoundaryPoint P`: `⋃ F ∈ P.facets, facetSet P F = Set.univ`. -/
theorem biUnion_facetSet_eq_univ :
    (⋃ F ∈ P.facets, facetSet P F) = Set.univ := by
  ext x
  simp only [mem_iUnion, facetSet, mem_ofPred_eq, mem_univ, iff_true]
  have hx := x.mem_frontier
  rw [P.frontier_eq_biUnion_facets] at hx
  exact Set.mem_iUnion₂.mp hx

/-- Finite additivity of `boundaryHausdorffMeasure P` across `P.facets` (for EVERY set `S`). -/
theorem boundaryHausdorffMeasure_apply_eq_sum_facets (hd : 2 ≤ d) (S : Set (BoundaryPoint P)) :
    boundaryHausdorffMeasure P S =
      ∑ F ∈ P.facets, boundaryHausdorffMeasure P (S ∩ facetSet P F) := by
  classical
  have hgen : ∀ (T : Finset P.Facet),
      boundaryHausdorffMeasure P (S ∩ ⋃ F ∈ T, facetSet P F) =
        ∑ F ∈ T, boundaryHausdorffMeasure P (S ∩ facetSet P F) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert F T hFT ih =>
      rw [Finset.set_biUnion_insert, inter_union_distrib_left, Finset.sum_insert hFT]
      set A := S ∩ facetSet P F
      set B := S ∩ ⋃ G ∈ T, facetSet P G
      have hFm : MeasurableSet (facetSet P F) := (isClosed_facetSet P F).measurableSet
      have hsplit := measure_inter_add_sdiff (A ∪ B) hFm (μ := boundaryHausdorffMeasure P)
      have hleft : (A ∪ B) ∩ facetSet P F = A := by
        ext x
        simp only [A, B, mem_inter_iff, mem_union]
        tauto
      have hright_sub : B \ facetSet P F ⊆ (A ∪ B) \ facetSet P F := by
        intro x hx
        exact ⟨Or.inr hx.1, hx.2⟩
      have hright_sup : (A ∪ B) \ facetSet P F ⊆ B \ facetSet P F := by
        rintro x ⟨hAB | hB, hxF⟩
        · exact absurd hAB.2 hxF
        · exact ⟨hB, hxF⟩
      have hright_eq : (A ∪ B) \ facetSet P F = B \ facetSet P F :=
        Subset.antisymm hright_sup hright_sub
      have hB_inter_zero : boundaryHausdorffMeasure P (B ∩ facetSet P F) = 0 := by
        have hsub : B ∩ facetSet P F ⊆ ⋃ G ∈ T, (facetSet P F ∩ facetSet P G) := by
          rintro x ⟨⟨_, hxT⟩, hxF⟩
          obtain ⟨G, hGT, hxG⟩ := Set.mem_iUnion₂.mp hxT
          exact Set.mem_iUnion₂.mpr ⟨G, hGT, hxF, hxG⟩
        refine nonpos_iff_eq_zero.mp ((measure_mono hsub).trans ?_)
        refine (measure_biUnion_finset_le T _).trans ?_
        have h0 : ∀ G ∈ T, boundaryHausdorffMeasure P (facetSet P F ∩ facetSet P G) = 0 :=
          fun G hGT ↦
            boundaryHausdorffMeasure_facet_inter_eq_zero P hd (fun h ↦ hFT (h ▸ hGT))
        simp [Finset.sum_eq_zero h0]
      have hB_diff : boundaryHausdorffMeasure P (B \ facetSet P F) =
          boundaryHausdorffMeasure P B := by
        have hB_split := measure_inter_add_sdiff B hFm (μ := boundaryHausdorffMeasure P)
        rw [hB_inter_zero, zero_add] at hB_split
        exact hB_split
      rw [← hsplit, hleft, hright_eq, hB_diff, ih]
  simpa [biUnion_facetSet_eq_univ P] using hgen P.facets

/-- Exact global identity between intrinsic and ambient $(d - 1)$-Hausdorff measures on $\partial P$
for every subset `S : Set (BoundaryPoint P)`. -/
theorem boundaryHausdorffMeasure_apply_eq_euc (hd : 2 ≤ d) (S : Set (BoundaryPoint P)) :
    boundaryHausdorffMeasure P S =
      (μHE[d - 1] : Measure (Euc d)) (BoundaryPoint.val '' S) := by
  classical
  have hgen : ∀ (T : Finset P.Facet),
      (μHE[d - 1] : Measure (Euc d)) ((BoundaryPoint.val '' S) ∩ ⋃ F ∈ T, F.carrier) =
        ∑ F ∈ T, (μHE[d - 1] : Measure (Euc d)) ((BoundaryPoint.val '' S) ∩ F.carrier) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert F T hFT ih =>
      rw [Finset.set_biUnion_insert, inter_union_distrib_left, Finset.sum_insert hFT]
      set A := (BoundaryPoint.val '' S) ∩ F.carrier
      set B := (BoundaryPoint.val '' S) ∩ ⋃ G ∈ T, G.carrier
      have hFm : MeasurableSet F.carrier := F.isClosed.measurableSet
      have hsplit := measure_inter_add_sdiff (A ∪ B) hFm (μ := (μHE[d - 1] : Measure (Euc d)))
      have hleft : (A ∪ B) ∩ F.carrier = A := by
        ext x; simp only [A, B, mem_inter_iff, mem_union]; tauto
      have hright_eq : (A ∪ B) \ F.carrier = B \ F.carrier := by
        ext x; simp only [A, B, Set.mem_sdiff, mem_union, mem_inter_iff]; tauto
      have hB_inter_zero : (μHE[d - 1] : Measure (Euc d)) (B ∩ F.carrier) = 0 := by
        have hsub : B ∩ F.carrier ⊆ ⋃ G ∈ T, (F.carrier ∩ G.carrier) := by
          rintro x ⟨⟨_, hxT⟩, hxF⟩
          obtain ⟨G, hGT, hxG⟩ := Set.mem_iUnion₂.mp hxT
          exact Set.mem_iUnion₂.mpr ⟨G, hGT, hxF, hxG⟩
        refine nonpos_iff_eq_zero.mp ((measure_mono hsub).trans ?_)
        refine (measure_biUnion_finset_le T _).trans ?_
        have h0 : ∀ G ∈ T, (μHE[d - 1] : Measure (Euc d)) (F.carrier ∩ G.carrier) = 0 :=
          fun G hGT ↦
            facet_inter_euclideanHausdorffMeasure_eq_zero P hd (fun h ↦ hFT (h ▸ hGT))
        simp [Finset.sum_eq_zero h0]
      have hB_diff : (μHE[d - 1] : Measure (Euc d)) (B \ F.carrier) =
          (μHE[d - 1] : Measure (Euc d)) B := by
        have hB_split := measure_inter_add_sdiff B hFm (μ := (μHE[d - 1] : Measure (Euc d)))
        rw [hB_inter_zero, zero_add] at hB_split
        exact hB_split
      rw [← hsplit, hleft, hright_eq, hB_diff, ih]
  have himg_sub : BoundaryPoint.val '' S ⊆ ⋃ F ∈ P.facets, F.carrier := by
    rintro _ ⟨x, _, rfl⟩
    rw [← P.frontier_eq_biUnion_facets]
    exact x.mem_frontier
  rw [boundaryHausdorffMeasure_apply_eq_sum_facets P hd S,
    ← inter_eq_left.mpr himg_sub, hgen P.facets]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [boundaryHausdorffMeasure_facet_subset_eq_euc P hd F inter_subset_right]
  congr 1
  ext y
  simp only [mem_image, mem_inter_iff, facetSet, mem_ofPred_eq]
  exact ⟨fun ⟨x, ⟨hxS, hxF⟩, hxy⟩ ↦ ⟨⟨x, hxS, hxy⟩, hxy ▸ hxF⟩,
    fun ⟨⟨x, hxS, hxy⟩, hyF⟩ ↦ ⟨x, ⟨hxS, hxy.symm ▸ hyF⟩, hxy⟩⟩

/-- Total $(d - 1)$-dimensional boundary surface area $\mathcal{H}^{d-1}(\partial P)$. -/
def boundaryArea : ℝ≥0∞ :=
  boundaryHausdorffMeasure P Set.univ

theorem boundaryArea_eq_sum_facets (hd : 2 ≤ d) :
    boundaryArea P = ∑ F ∈ P.facets, (μHE[d - 1] : Measure (Euc d)) F.carrier := by
  rw [boundaryArea, boundaryHausdorffMeasure_apply_eq_sum_facets P hd Set.univ]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  rw [univ_inter, boundaryHausdorffMeasure_facet_subset_eq_euc P hd F Subset.rfl]
  congr 1
  ext y
  simp only [mem_image, facetSet, mem_ofPred_eq]
  exact ⟨fun ⟨x, hxF, hxy⟩ ↦ hxy ▸ hxF,
    fun hyF ↦ ⟨⟨y, F.subset_frontier hyF⟩, hyF, rfl⟩⟩

private theorem facet_euclideanHausdorffMeasure_lt_top (hd : 2 ≤ d) (F : P.Facet) :
    (μHE[d - 1] : Measure (Euc d)) F.carrier < ∞ := by
  set A : AffineSubspace ℝ (Euc d) := affineSpan ℝ F.carrier
  obtain ⟨q, hq⟩ := F.nonempty
  have hA_ne : Nonempty A := ⟨⟨q, subset_affineSpan ℝ F.carrier hq⟩⟩
  let qA : A := ⟨q, subset_affineSpan ℝ F.carrier hq⟩
  have hdim : Module.finrank ℝ A.direction = d - 1 := by
    rw [direction_affineSpan]
    have := F.finrank_add_one
    omega
  have hpre_bdd : Bornology.IsBounded
      ((fun v : A.direction ↦ ((v +ᵥ qA : A) : Euc d)) ⁻¹' F.carrier) := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall q).mp F.isCompact.isBounded
    refine (Metric.isBounded_iff_subset_closedBall (0 : A.direction)).mpr ⟨R, fun v hv ↦ ?_⟩
    have hmem := Metric.mem_closedBall.mp (hR hv)
    simpa [Metric.mem_closedBall, dist_eq_norm, qA] using hmem
  have hsub : F.carrier ∩ (A : Set (Euc d)) = F.carrier :=
    inter_eq_left.mpr (subset_affineSpan ℝ F.carrier)
  rw [← hdim, ← hsub, ← AffineSubspace.volume_preimage_coe_vadd A qA F.carrier]
  exact hpre_bdd.measure_lt_top

/-- Positivity of `boundaryHausdorffMeasure P` on any nonempty open subset of `BoundaryPoint P`
(`2 ≤ d`), proved via a homothetic $(d - 1)$-ball inside a facet containing the basepoint. -/
theorem boundaryHausdorffMeasure_isOpenPosMeasure (hd : 2 ≤ d) :
    (boundaryHausdorffMeasure P).IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x₀, hx₀⟩ ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  have hx₀_fr := x₀.mem_frontier
  rw [P.frontier_eq_biUnion_facets] at hx₀_fr
  obtain ⟨F, _, hx₀F⟩ := Set.mem_iUnion₂.mp hx₀_fr
  set A : AffineSubspace ℝ (Euc d) := affineSpan ℝ F.carrier
  have hA_ne : Nonempty A := ⟨⟨x₀.val, subset_affineSpan ℝ F.carrier hx₀F⟩⟩
  -- `F.carrier` is convex and nonempty, so `intrinsicInterior ℝ F.carrier` is nonempty!
  obtain ⟨p₀, hp₀_int⟩ := (intrinsicInterior_nonempty F.convex).mpr F.nonempty
  have hp₀_mem : p₀ ∈ F.carrier := intrinsicInterior_subset hp₀_int
  obtain ⟨p₀A, hp₀A_nhds, hp₀A_eq⟩ := hp₀_int
  have hp₀A_mem : (p₀A : Euc d) ∈ F.carrier := hp₀A_eq ▸ hp₀_mem
  have hopen_pre : ((↑) : A → Euc d) ⁻¹' F.carrier ∈ 𝓝 p₀A :=
    mem_interior_iff_mem_nhds.mp hp₀A_nhds
  obtain ⟨ρ, hρ, hρ_sub⟩ := Metric.mem_nhds_iff.mp hopen_pre
  -- Pick `ε ∈ (0, 1)` small enough so the homothetic `(d-1)`-ball around `(1-ε)x₀ + εp₀`
  -- stays inside `U`.
  let ε : ℝ := min (1 / 2) (r / (2 * (‖p₀ - x₀.val‖ + ρ + 1)))
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_bound : ε * (‖p₀ - x₀.val‖ + ρ) < r := by
    have h1 : ε ≤ r / (2 * (‖p₀ - x₀.val‖ + ρ + 1)) := min_le_right _ _
    have hden : 0 < 2 * (‖p₀ - x₀.val‖ + ρ + 1) := by positivity
    have h2 : ε * (2 * (‖p₀ - x₀.val‖ + ρ + 1)) ≤ r := (le_div_iff₀ hden).mp h1
    nlinarith
  let z_val : Euc d := (1 - ε) • x₀.val + ε • p₀
  have hz_aff : z_val ∈ A := by
    have hp₀_aff : p₀ ∈ A := hp₀A_eq ▸ p₀A.2
    have hx₀_aff : x₀.val ∈ A := subset_affineSpan ℝ F.carrier hx₀F
    have hcomb : z_val = AffineMap.lineMap x₀.val p₀ ε := by
      rw [AffineMap.lineMap_apply_module]
    rw [hcomb]
    exact AffineMap.lineMap_mem ε hx₀_aff hp₀_aff
  let zA : A := ⟨z_val, hz_aff⟩
  have hdim : Module.finrank ℝ A.direction = d - 1 := by
    rw [direction_affineSpan]
    have := F.finrank_add_one
    omega
  -- Every direction `v ∈ ball (0 : A.direction) (ε * ρ)` maps into `F.carrier ∩ ball x₀ r`.
  have hball_maps :
      Metric.ball (0 : A.direction) (ε * ρ) ⊆
        (fun v : A.direction ↦ ((v +ᵥ zA : A) : Euc d)) ⁻¹' (BoundaryPoint.val '' U) := by
    intro v hv
    have hv_norm : ‖v‖ < ε * ρ := by simpa [Metric.mem_ball, dist_zero_right] using hv
    let w : Euc d := p₀ + ε⁻¹ • (v : Euc d)
    have hw_aff : w ∈ A := by
      have hp₀_aff : p₀ ∈ A := hp₀A_eq ▸ p₀A.2
      have hsmul : ε⁻¹ • (v : Euc d) ∈ A.direction := A.direction.smul_mem ε⁻¹ v.2
      simpa [w, vadd_eq_add, add_comm] using
        AffineSubspace.vadd_mem_of_mem_direction hsmul hp₀_aff
    have hw_ball : (⟨w, hw_aff⟩ : A) ∈ Metric.ball p₀A ρ := by
      rw [Metric.mem_ball, Subtype.dist_eq, hp₀A_eq, dist_eq_norm]
      have hsub : w - p₀ = ε⁻¹ • (v : Euc d) := by simp [w]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε0]
      change ε⁻¹ * ‖v‖ < ρ
      rw [inv_mul_lt_iff₀ hε0]
      exact hv_norm
    have hwF : w ∈ F.carrier := hρ_sub hw_ball
    have hy_eq : ((v +ᵥ zA : A) : Euc d) = (1 - ε) • x₀.val + ε • w := by
      change (v : Euc d) + ((1 - ε) • x₀.val + ε • p₀) =
        (1 - ε) • x₀.val + ε • (p₀ + ε⁻¹ • (v : Euc d))
      rw [smul_add, smul_smul, mul_inv_cancel₀ hε0.ne', one_smul]
      abel
    have hyF : ((v +ᵥ zA : A) : Euc d) ∈ F.carrier := by
      rw [hy_eq]
      exact F.convex hx₀F hwF (sub_nonneg.mpr hε1.le) hε0.le (sub_add_cancel 1 ε)
    let y_bp : BoundaryPoint P := ⟨((v +ᵥ zA : A) : Euc d), F.subset_frontier hyF⟩
    have hy_dist : dist y_bp x₀ < r := by
      rw [facet_segment_boundaryDist_eq_norm P hd F hyF hx₀F]
      have hsub : y_bp.val - x₀.val = ε • (p₀ - x₀.val) + (v : Euc d) := by
        change (v : Euc d) + ((1 - ε) • x₀.val + ε • p₀) - x₀.val = _
        module
      rw [hsub]
      calc ‖ε • (p₀ - x₀.val) + (v : Euc d)‖
          ≤ ‖ε • (p₀ - x₀.val)‖ + ‖(v : Euc d)‖ := norm_add_le _ _
        _ = ε * ‖p₀ - x₀.val‖ + ‖v‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε0]; rfl
        _ < ε * ‖p₀ - x₀.val‖ + ε * ρ := by linarith
        _ = ε * (‖p₀ - x₀.val‖ + ρ) := by ring
        _ < r := hε_bound
    exact ⟨y_bp, hball (Metric.mem_ball.mpr hy_dist), rfl⟩
  have hpos_vol : 0 < (volume : Measure A.direction) (Metric.ball (0 : A.direction) (ε * ρ)) :=
    Metric.measure_ball_pos volume 0 (mul_pos hε0 hρ)
  have hle : volume (Metric.ball (0 : A.direction) (ε * ρ)) ≤ boundaryHausdorffMeasure P U := by
    rw [boundaryHausdorffMeasure_apply_eq_euc P hd U]
    calc volume (Metric.ball (0 : A.direction) (ε * ρ))
        ≤ volume ((fun v : A.direction ↦ ((v +ᵥ zA : A) : Euc d)) ⁻¹'
            (BoundaryPoint.val '' U)) := measure_mono hball_maps
      _ = (μHE[Module.finrank ℝ A.direction] : Measure (Euc d))
            ((BoundaryPoint.val '' U) ∩ (A : Set (Euc d))) :=
          AffineSubspace.volume_preimage_coe_vadd A zA _
      _ ≤ (μHE[d - 1] : Measure (Euc d)) (BoundaryPoint.val '' U) := by
          rw [hdim]
          exact measure_mono inter_subset_left
  exact (lt_of_lt_of_le hpos_vol hle).ne'

theorem boundaryArea_pos (hd : 2 ≤ d) : 0 < boundaryArea P := by
  have := boundaryHausdorffMeasure_isOpenPosMeasure P hd
  obtain ⟨x₀⟩ := BoundaryPoint.nonempty P (by omega)
  exact isOpen_univ.measure_pos (boundaryHausdorffMeasure P) ⟨x₀, mem_univ x₀⟩

theorem boundaryArea_lt_top (hd : 2 ≤ d) : boundaryArea P < ∞ := by
  rw [boundaryArea_eq_sum_facets P hd]
  exact ENNReal.sum_lt_top.mpr fun F _ ↦ facet_euclideanHausdorffMeasure_lt_top P hd F

/-- Normalized boundary $(d - 1)$-Hausdorff probability measure
$\mu := \mathcal{H}^{d-1}(\partial P)^{-1}\,\mathcal{H}^{d-1}\llcorner \partial P$. -/
def boundaryMeasure : Measure (BoundaryPoint P) :=
  (boundaryArea P)⁻¹ • boundaryHausdorffMeasure P

instance instIsFiniteMeasureBoundaryMeasure : IsFiniteMeasure (boundaryMeasure P) := by
  refine ⟨?_⟩
  by_cases h0 : boundaryArea P = 0
  · have hμ0 : boundaryHausdorffMeasure P Set.univ = 0 := h0
    simp [boundaryMeasure, smul_apply, hμ0]
  · by_cases htop : boundaryArea P = ∞
    · simp [boundaryMeasure, htop]
    · simp only [boundaryMeasure, smul_apply, smul_eq_mul]
      change (boundaryArea P)⁻¹ * boundaryArea P < ∞
      rw [ENNReal.inv_mul_cancel h0 htop]
      exact ENNReal.one_lt_top

theorem isProbabilityMeasure_boundaryMeasure (hd : 2 ≤ d) :
    IsProbabilityMeasure (boundaryMeasure P) := by
  refine ⟨?_⟩
  simp only [boundaryMeasure, smul_apply, smul_eq_mul]
  change (boundaryArea P)⁻¹ * boundaryArea P = 1
  exact ENNReal.inv_mul_cancel (boundaryArea_pos P hd).ne' (boundaryArea_lt_top P hd).ne

theorem isOpenPosMeasure_boundaryMeasure (hd : 2 ≤ d) :
    (boundaryMeasure P).IsOpenPosMeasure := by
  have := boundaryHausdorffMeasure_isOpenPosMeasure P hd
  refine ⟨fun U hU hne ↦ ?_⟩
  simp only [boundaryMeasure, smul_apply, smul_eq_mul]
  exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (boundaryArea_lt_top P hd).ne)
    (hU.measure_pos (boundaryHausdorffMeasure P) hne).ne'

/-- Bundled intrinsic polytope boundary `TauCeti.MetricMeasureSpace` $(\partial P, d_{\partial P},
\mu)$ on `BoundaryPoint P`. -/
def BoundaryPolytopeMMS : TauCeti.MetricMeasureSpace (BoundaryPoint P) :=
  TauCeti.MetricMeasureSpace.ofFinite (boundaryMeasure P)

@[simp]
theorem reference_boundaryPolytopeMMS :
    (BoundaryPolytopeMMS P).reference = boundaryMeasure P :=
  TauCeti.MetricMeasureSpace.reference_ofFinite (boundaryMeasure P)

theorem support_boundaryPolytopeMMS_eq_univ (hd : 2 ≤ d) :
    (BoundaryPolytopeMMS P).support = Set.univ := by
  have := isOpenPosMeasure_boundaryMeasure P hd
  rw [TauCeti.MetricMeasureSpace.support_def, reference_boundaryPolytopeMMS]
  exact Measure.support_eq_univ

end BoundaryMeasure

/-! ### 6. Diameters, Edge Scales, Euclidean $1$-Skeleton Path Metric & Stretch Factor -/

section DiametersAndPathMetric

variable {d : ℕ} (P : ConvexPolytope d)

/-- Intrinsic boundary diameter $D_{\partial P} := \mathrm{diam}(\partial P, d_{\partial P})$. -/
def boundaryDiam : ℝ :=
  Metric.diam (Set.univ : Set (BoundaryPoint P))

/-- Set of polytope vertices viewed inside `BoundaryPoint P` (`1 ≤ d`). -/
def vertexBoundarySet (hd : 1 ≤ d) : Set (BoundaryPoint P) :=
  Set.range (vertexBoundaryPoint P hd)

/-- Intrinsic vertex diameter $D_V := \mathrm{diam}(V, d_{\partial P})$. -/
def vertexBoundaryDiam (hd : 1 ≤ d) : ℝ :=
  Metric.diam (vertexBoundarySet P hd)

theorem vertexBoundaryDiam_le_boundaryDiam (hd : 1 ≤ d) :
    vertexBoundaryDiam P hd ≤ boundaryDiam P :=
  Metric.diam_mono (subset_univ _) BoundedSpace.bounded_univ

theorem vertexBoundaryDiam_pos (hd : 2 ≤ d) :
    0 < vertexBoundaryDiam P (by omega) := by
  have hcard : 3 ≤ Fintype.card P.Vertex := P.card_vertex_ge_three hd
  have : Nontrivial P.Vertex := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne P.Vertex
  have hpos : 0 < dist (vertexBoundaryPoint P (by omega) u)
      (vertexBoundaryPoint P (by omega) v) :=
    dist_pos.mpr (fun h ↦ huv (vertexBoundaryPoint_injective P (by omega) h))
  have hbdd : Bornology.IsBounded (vertexBoundarySet P (by omega)) :=
    BoundedSpace.bounded_univ.subset (subset_univ _)
  exact lt_of_lt_of_le hpos (Metric.dist_le_diam_of_mem hbdd ⟨u, rfl⟩ ⟨v, rfl⟩)

theorem boundaryDiam_pos (hd : 2 ≤ d) : 0 < boundaryDiam P :=
  lt_of_lt_of_le (vertexBoundaryDiam_pos P hd) (vertexBoundaryDiam_le_boundaryDiam P (by omega))

/-- Finite set of oriented adjacent vertex pairs `(u, v)` of `P.oneSkeleton` (valid for all `d`).
-/
def polytopeDirectedEdges : Finset (P.Vertex × P.Vertex) :=
  @Finset.filter (P.Vertex × P.Vertex) (fun p ↦ P.oneSkeleton.Adj p.1 p.2)
    (Classical.decPred _) Finset.univ

@[simp]
theorem mem_polytopeDirectedEdges_iff (p : P.Vertex × P.Vertex) :
    p ∈ polytopeDirectedEdges P ↔ P.oneSkeleton.Adj p.1 p.2 := by
  simp [polytopeDirectedEdges]

theorem polytopeDirectedEdges_nonempty (hd : 1 ≤ d) : (polytopeDirectedEdges P).Nonempty := by
  have hcard : 2 ≤ Fintype.card P.Vertex := P.card_vertex_ge_two hd
  have : Nontrivial P.Vertex := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne P.Vertex
  obtain ⟨w⟩ := P.oneSkeleton_connected u v
  cases w with
  | nil => exact absurd rfl huv
  | @cons _ b _ hadj _ =>
    exact ⟨(u, b), (mem_polytopeDirectedEdges_iff P _).mpr hadj⟩

/-- Shortest Euclidean edge length $\ell_T := \min_{e \in E(P)} \|e\|_2$. -/
def minEdgeLength : ℝ :=
  if h : (polytopeDirectedEdges P).Nonempty then
    (polytopeDirectedEdges P).inf' h (fun p ↦ ‖p.1.1 - p.2.1‖)
  else 0

/-- Longest Euclidean edge length $L_T := \max_{e \in E(P)} \|e\|_2$. -/
def maxEdgeLength : ℝ :=
  if h : (polytopeDirectedEdges P).Nonempty then
    (polytopeDirectedEdges P).sup' h (fun p ↦ ‖p.1.1 - p.2.1‖)
  else 0

theorem minEdgeLength_pos (hd : 1 ≤ d) : 0 < minEdgeLength P := by
  have hne := polytopeDirectedEdges_nonempty P hd
  rw [minEdgeLength, dite_eq_left hne, Finset.lt_inf'_iff]
  intro p hp
  have hadj : P.oneSkeleton.Adj p.1 p.2 := (mem_polytopeDirectedEdges_iff P p).mp hp
  exact norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hadj.1))

theorem minEdgeLength_le_edge {u v : P.Vertex} (hadj : P.oneSkeleton.Adj u v) :
    minEdgeLength P ≤ ‖u.1 - v.1‖ := by
  have hmem : (u, v) ∈ polytopeDirectedEdges P := (mem_polytopeDirectedEdges_iff P _).mpr hadj
  have hne : (polytopeDirectedEdges P).Nonempty := ⟨(u, v), hmem⟩
  rw [minEdgeLength, dite_eq_left hne]
  exact Finset.inf'_le (fun p : P.Vertex × P.Vertex ↦ ‖p.1.1 - p.2.1‖) hmem

theorem edge_le_maxEdgeLength {u v : P.Vertex} (hadj : P.oneSkeleton.Adj u v) :
    ‖u.1 - v.1‖ ≤ maxEdgeLength P := by
  have hmem : (u, v) ∈ polytopeDirectedEdges P := (mem_polytopeDirectedEdges_iff P _).mpr hadj
  have hne : (polytopeDirectedEdges P).Nonempty := ⟨(u, v), hmem⟩
  rw [maxEdgeLength, dite_eq_left hne]
  exact Finset.le_sup' (fun p : P.Vertex × P.Vertex ↦ ‖p.1.1 - p.2.1‖) hmem

theorem minEdgeLength_le_maxEdgeLength (hd : 1 ≤ d) :
    minEdgeLength P ≤ maxEdgeLength P := by
  obtain ⟨⟨u, v⟩, hp⟩ := polytopeDirectedEdges_nonempty P hd
  have hadj : P.oneSkeleton.Adj u v := (mem_polytopeDirectedEdges_iff P _).mp hp
  exact (minEdgeLength_le_edge P hadj).trans (edge_le_maxEdgeLength P hadj)

theorem maxEdgeLength_pos (hd : 1 ≤ d) : 0 < maxEdgeLength P :=
  lt_of_lt_of_le (minEdgeLength_pos P hd) (minEdgeLength_le_maxEdgeLength P hd)

/-- Euclidean length of a walk in `P.oneSkeleton`: sum of Euclidean edge lengths along the walk. -/
def euclideanWalkLen : {u v : P.Vertex} → P.oneSkeleton.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, @SimpleGraph.Walk.cons _ _ _ b _ _ p => ‖u.1 - b.1‖ + euclideanWalkLen p

theorem euclideanWalkLen_nonneg {u v : P.Vertex} (w : P.oneSkeleton.Walk u v) :
    0 ≤ euclideanWalkLen P w := by
  induction w with
  | nil => exact le_rfl
  | cons _ _ ih => exact add_nonneg (norm_nonneg _) ih

theorem euclideanWalkLen_append {u v z : P.Vertex}
    (w₁ : P.oneSkeleton.Walk u v) (w₂ : P.oneSkeleton.Walk v z) :
    euclideanWalkLen P (w₁.append w₂) = euclideanWalkLen P w₁ + euclideanWalkLen P w₂ := by
  induction w₁ with
  | nil => simp [euclideanWalkLen]
  | cons _ _ ih => simp only [SimpleGraph.Walk.cons_append, euclideanWalkLen, ih]; ring

theorem euclideanWalkLen_reverse {u v : P.Vertex} (w : P.oneSkeleton.Walk u v) :
    euclideanWalkLen P w.reverse = euclideanWalkLen P w := by
  induction w with
  | nil => simp [euclideanWalkLen]
  | @cons a b c _ p ih =>
    rw [SimpleGraph.Walk.reverse_cons, euclideanWalkLen_append]
    simp only [euclideanWalkLen, add_zero, ih, norm_sub_rev]
    ring

theorem euclideanWalkLen_bypass_le {u v : P.Vertex} (w : P.oneSkeleton.Walk u v) :
    euclideanWalkLen P w.bypass ≤ euclideanWalkLen P w := by
  induction w with
  | nil => exact le_rfl
  | @cons a b c _ p ih =>
    simp only [SimpleGraph.Walk.bypass]
    split_ifs with hs
    · have hdecomp := p.bypass.take_spec hs
      have hsum : euclideanWalkLen P p.bypass =
          euclideanWalkLen P (p.bypass.takeUntil a hs) +
            euclideanWalkLen P (p.bypass.dropUntil a hs) := by
        conv_lhs => rw [← hdecomp]
        exact euclideanWalkLen_append P _ _
      have h1 := euclideanWalkLen_nonneg P (p.bypass.takeUntil a hs)
      have h2 : 0 ≤ ‖a.1 - b.1‖ := norm_nonneg _
      simp only [euclideanWalkLen]
      linarith
    · simp only [euclideanWalkLen]
      linarith

theorem boundaryDist_le_euclideanWalkLen (hd : 2 ≤ d) {u v : P.Vertex}
    (w : P.oneSkeleton.Walk u v) :
    dist (vertexBoundaryPoint P (by omega) u) (vertexBoundaryPoint P (by omega) v) ≤
      euclideanWalkLen P w := by
  induction w with
  | nil => simp [euclideanWalkLen]
  | @cons a b c hadj p ih =>
    simp only [euclideanWalkLen]
    calc dist (vertexBoundaryPoint P (by omega) a) (vertexBoundaryPoint P (by omega) c)
        ≤ dist (vertexBoundaryPoint P (by omega) a) (vertexBoundaryPoint P (by omega) b) +
            dist (vertexBoundaryPoint P (by omega) b) (vertexBoundaryPoint P (by omega) c) :=
          dist_triangle _ _ _
      _ = ‖a.1 - b.1‖ +
            dist (vertexBoundaryPoint P (by omega) b) (vertexBoundaryPoint P (by omega) c) := by
          rw [edge_intrinsicDist_eq_norm P hd hadj]
      _ ≤ ‖a.1 - b.1‖ + euclideanWalkLen P p := by gcongr

theorem minEdgeLength_mul_length_le_euclideanWalkLen {u v : P.Vertex}
    (w : P.oneSkeleton.Walk u v) :
    minEdgeLength P * (w.length : ℝ) ≤ euclideanWalkLen P w := by
  induction w with
  | nil => simp [euclideanWalkLen]
  | @cons a b c hadj p ih =>
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, euclideanWalkLen]
    linarith [minEdgeLength_le_edge P hadj]

/-- Shortest-path Euclidean $1$-skeleton graph distance $d_G^{\mathrm{path}}(u, v)$ on `P.Vertex`.
-/
def euclideanSkeletonPathDist (u v : P.Vertex) : ℝ :=
  ⨅ w : P.oneSkeleton.Walk u v, euclideanWalkLen P w

/-- On every finite polytope, `euclideanSkeletonPathDist P u v` is attained by a simple path. -/
theorem exists_isPath_euclideanWalkLen_eq (u v : P.Vertex) :
    ∃ w : P.oneSkeleton.Walk u v, w.IsPath ∧
      euclideanWalkLen P w = euclideanSkeletonPathDist P u v := by
  classical
  let ShortWalk := {p : P.oneSkeleton.Walk u v // p.length < Fintype.card P.Vertex}
  obtain ⟨w₀, hw₀_path, _⟩ := (P.oneSkeleton_connected u v).exists_path_of_dist
  have hne : (Finset.univ : Finset ShortWalk).Nonempty :=
    ⟨⟨w₀, hw₀_path.length_lt⟩, Finset.mem_univ _⟩
  obtain ⟨w_min, _, hw_min⟩ :=
    Finset.exists_min_image Finset.univ (fun p : ShortWalk ↦ euclideanWalkLen P p.1) hne
  let wb := w_min.1.bypass
  have hwb_path : wb.IsPath := w_min.1.bypass_isPath
  have hle_all (w : P.oneSkeleton.Walk u v) :
      euclideanWalkLen P wb ≤ euclideanWalkLen P w :=
    calc euclideanWalkLen P wb
        ≤ euclideanWalkLen P w_min.1 := euclideanWalkLen_bypass_le P w_min.1
      _ ≤ euclideanWalkLen P w.bypass :=
          hw_min ⟨w.bypass, w.bypass_isPath.length_lt⟩ (Finset.mem_univ _)
      _ ≤ euclideanWalkLen P w := euclideanWalkLen_bypass_le P w
  have hbnd : BddBelow (Set.range (euclideanWalkLen P : P.oneSkeleton.Walk u v → ℝ)) :=
    ⟨euclideanWalkLen P wb, by rintro _ ⟨w, rfl⟩; exact hle_all w⟩
  have : Nonempty (P.oneSkeleton.Walk u v) := ⟨wb⟩
  exact ⟨wb, hwb_path, le_antisymm (le_ciInf hle_all) (ciInf_le hbnd wb)⟩

theorem euclideanSkeletonPathDist_le_walk {u v : P.Vertex} (w : P.oneSkeleton.Walk u v) :
    euclideanSkeletonPathDist P u v ≤ euclideanWalkLen P w := by
  have hbnd : BddBelow (Set.range (euclideanWalkLen P : P.oneSkeleton.Walk u v → ℝ)) :=
    ⟨0, by rintro _ ⟨p, rfl⟩; exact euclideanWalkLen_nonneg P p⟩
  exact ciInf_le hbnd w

theorem euclideanSkeletonPathDist_nonneg (u v : P.Vertex) :
    0 ≤ euclideanSkeletonPathDist P u v := by
  obtain ⟨w, _, hw⟩ := exists_isPath_euclideanWalkLen_eq P u v
  rw [← hw]
  exact euclideanWalkLen_nonneg P w

/-- Intrinsic boundary distance is dominated by the weighted Euclidean $1$-skeleton path distance:
$d_{\partial P}(u, v) \le d_G^{\mathrm{path}}(u, v)$. -/
theorem boundaryDist_le_euclideanSkeletonPathDist (hd : 2 ≤ d) (u v : P.Vertex) :
    dist (vertexBoundaryPoint P (by omega) u) (vertexBoundaryPoint P (by omega) v) ≤
      euclideanSkeletonPathDist P u v := by
  obtain ⟨w, _, hw⟩ := exists_isPath_euclideanWalkLen_eq P u v
  rw [← hw]
  exact boundaryDist_le_euclideanWalkLen P hd w

/-- Type synonym of `P.Vertex` equipped with the weighted Euclidean $1$-skeleton shortest-path
`MetricSpace` $d_G^{\mathrm{path}}$. -/
def EuclideanSkeletonVertex (P : ConvexPolytope d) : Type :=
  P.Vertex

namespace EuclideanSkeletonVertex

variable {P}

def toVertex (u : EuclideanSkeletonVertex P) : P.Vertex := u

def ofVertex (u : P.Vertex) : EuclideanSkeletonVertex P := u

instance instFintype : Fintype (EuclideanSkeletonVertex P) :=
  ConvexPolytope.instFintypeVertex P

instance instDecidableEq : DecidableEq (EuclideanSkeletonVertex P) :=
  ConvexPolytope.instDecidableEqVertex P

instance instNonempty : Nonempty (EuclideanSkeletonVertex P) :=
  ConvexPolytope.instNonemptyVertex P

instance instMetricSpace : MetricSpace (EuclideanSkeletonVertex P) where
  dist u v := euclideanSkeletonPathDist P u v
  dist_self u := by
    apply le_antisymm
    · simpa [euclideanWalkLen] using
        euclideanSkeletonPathDist_le_walk P (SimpleGraph.Walk.nil : P.oneSkeleton.Walk u u)
    · exact euclideanSkeletonPathDist_nonneg P u u
  dist_comm u v := by
    obtain ⟨w₁, _, hw₁⟩ := exists_isPath_euclideanWalkLen_eq P u v
    obtain ⟨w₂, _, hw₂⟩ := exists_isPath_euclideanWalkLen_eq P v u
    apply le_antisymm
    · calc euclideanSkeletonPathDist P u v
          ≤ euclideanWalkLen P w₂.reverse := euclideanSkeletonPathDist_le_walk P _
        _ = euclideanWalkLen P w₂ := euclideanWalkLen_reverse P w₂
        _ = euclideanSkeletonPathDist P v u := hw₂
    · calc euclideanSkeletonPathDist P v u
          ≤ euclideanWalkLen P w₁.reverse := euclideanSkeletonPathDist_le_walk P _
        _ = euclideanWalkLen P w₁ := euclideanWalkLen_reverse P w₁
        _ = euclideanSkeletonPathDist P u v := hw₁
  dist_triangle u v z := by
    obtain ⟨w₁, _, hw₁⟩ := exists_isPath_euclideanWalkLen_eq P u v
    obtain ⟨w₂, _, hw₂⟩ := exists_isPath_euclideanWalkLen_eq P v z
    calc euclideanSkeletonPathDist P u z
        ≤ euclideanWalkLen P (w₁.append w₂) := euclideanSkeletonPathDist_le_walk P _
      _ = euclideanWalkLen P w₁ + euclideanWalkLen P w₂ := euclideanWalkLen_append P w₁ w₂
      _ = euclideanSkeletonPathDist P u v + euclideanSkeletonPathDist P v z := by rw [hw₁, hw₂]
  eq_of_dist_eq_zero {u v} h0 := by
    obtain ⟨w, -, hw⟩ := exists_isPath_euclideanWalkLen_eq P u v
    have hnorm : ‖u.1 - v.1‖ ≤ euclideanWalkLen P w := by
      clear hw h0
      induction w with
      | nil => simp [euclideanWalkLen]
      | @cons a b c _ p ih =>
        simp only [euclideanWalkLen]
        calc ‖a.1 - c.1‖ = ‖(a.1 - b.1) + (b.1 - c.1)‖ := by abel_nf
          _ ≤ ‖a.1 - b.1‖ + ‖b.1 - c.1‖ := norm_add_le _ _
          _ ≤ ‖a.1 - b.1‖ + euclideanWalkLen P p := by gcongr
    have hle0 : ‖u.1 - v.1‖ ≤ 0 := hnorm.trans (hw.trans h0).le
    have heq0 : ‖u.1 - v.1‖ = 0 := le_antisymm hle0 (norm_nonneg _)
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp heq0))

@[simp]
theorem dist_def (u v : EuclideanSkeletonVertex P) :
    dist u v = euclideanSkeletonPathDist P u v := rfl

end EuclideanSkeletonVertex

/-- Boundary stretch factor
$\lambda_{\partial P}(P) := \max_{u \neq v \in V} d_G^{\mathrm{path}}(u, v) / d_{\partial P}(u, v)$
(set to `1` in degenerate dimensions `d < 2`). -/
def boundaryStretchFactor : ℝ :=
  if hd : 2 ≤ d then
    let pairs : Finset (P.Vertex × P.Vertex) := Finset.univ.filter (fun p ↦ p.1 ≠ p.2)
    if hne : pairs.Nonempty then
      pairs.sup' hne fun p ↦
        euclideanSkeletonPathDist P p.1 p.2 /
          dist (vertexBoundaryPoint P (by omega) p.1) (vertexBoundaryPoint P (by omega) p.2)
    else 1
  else 1

theorem one_le_boundaryStretchFactor (hd : 2 ≤ d) :
    1 ≤ boundaryStretchFactor P := by
  have hcard : 3 ≤ Fintype.card P.Vertex := P.card_vertex_ge_three hd
  have : Nontrivial P.Vertex := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne P.Vertex
  let pairs : Finset (P.Vertex × P.Vertex) := Finset.univ.filter (fun p ↦ p.1 ≠ p.2)
  have hmem : (u, v) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
  have hne : pairs.Nonempty := ⟨(u, v), hmem⟩
  rw [boundaryStretchFactor, dite_eq_left hd, dite_eq_left hne]
  have hd_pos : 0 < dist (vertexBoundaryPoint P (by omega) u)
      (vertexBoundaryPoint P (by omega) v) :=
    dist_pos.mpr (fun h ↦ huv (vertexBoundaryPoint_injective P (by omega) h))
  exact (boundary_stretch_ge_one hd_pos (boundaryDist_le_euclideanSkeletonPathDist P hd u v)).trans
    (Finset.le_sup' (f := fun p : P.Vertex × P.Vertex ↦
      euclideanSkeletonPathDist P p.1 p.2 /
        dist (vertexBoundaryPoint P (by omega) p.1) (vertexBoundaryPoint P (by omega) p.2)) hmem)

theorem euclideanSkeletonPathDist_le_stretch_mul_boundaryDist (hd : 2 ≤ d) (u v : P.Vertex) :
    euclideanSkeletonPathDist P u v ≤
      boundaryStretchFactor P *
        dist (vertexBoundaryPoint P (by omega) u) (vertexBoundaryPoint P (by omega) v) := by
  by_cases huv : u = v
  · subst huv
    have h0 : euclideanSkeletonPathDist P u u = 0 :=
      dist_self (EuclideanSkeletonVertex.ofVertex u)
    simp [h0]
  · let pairs : Finset (P.Vertex × P.Vertex) := Finset.univ.filter (fun p ↦ p.1 ≠ p.2)
    have hmem : (u, v) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
    have hne : pairs.Nonempty := ⟨(u, v), hmem⟩
    have hd_pos : 0 < dist (vertexBoundaryPoint P (by omega) u)
        (vertexBoundaryPoint P (by omega) v) :=
      dist_pos.mpr (fun h ↦ huv (vertexBoundaryPoint_injective P (by omega) h))
    have hle : euclideanSkeletonPathDist P u v /
        dist (vertexBoundaryPoint P (by omega) u) (vertexBoundaryPoint P (by omega) v) ≤
        boundaryStretchFactor P := by
      rw [boundaryStretchFactor, dite_eq_left hd, dite_eq_left hne]
      exact Finset.le_sup' (f := fun p : P.Vertex × P.Vertex ↦
        euclideanSkeletonPathDist P p.1 p.2 /
          dist (vertexBoundaryPoint P (by omega) p.1) (vertexBoundaryPoint P (by omega) p.2)) hmem
    exact boundary_stretch_mul_le hd_pos hle

theorem diam_euclideanSkeletonPath_le_stretch_mul_vertexBoundaryDiam (hd : 2 ≤ d) :
    Metric.diam (Set.univ : Set (EuclideanSkeletonVertex P)) ≤
      boundaryStretchFactor P * vertexBoundaryDiam P (by omega) := by
  have hlam : 0 ≤ boundaryStretchFactor P := zero_le_one.trans (one_le_boundaryStretchFactor P hd)
  refine Metric.diam_le_of_forall_dist_le (mul_nonneg hlam Metric.diam_nonneg) fun u _ v _ ↦ ?_
  have hbdd : Bornology.IsBounded (vertexBoundarySet P (by omega)) :=
    BoundedSpace.bounded_univ.subset (subset_univ _)
  calc dist u v = euclideanSkeletonPathDist P u v := rfl
    _ ≤ boundaryStretchFactor P *
          dist (vertexBoundaryPoint P (by omega) u) (vertexBoundaryPoint P (by omega) v) :=
        euclideanSkeletonPathDist_le_stretch_mul_boundaryDist P hd u v
    _ ≤ boundaryStretchFactor P * vertexBoundaryDiam P (by omega) :=
        mul_le_mul_of_nonneg_left
          (Metric.dist_le_diam_of_mem hbdd ⟨u, rfl⟩ ⟨v, rfl⟩) hlam

/-- **Lemma (`lem:comb-vs-met-diam`, Euclidean path version)**:
$\ell_T \cdot \Delta \le \mathrm{diam}(V, d_G^{\mathrm{path}})$ for every convex $d$-polytope
($1 \le d$). -/
theorem lem_comb_vs_euclideanPath_diam (hd : 1 ≤ d) :
    minEdgeLength P * (P.combDiam : ℝ) ≤
      Metric.diam (Set.univ : Set (EuclideanSkeletonVertex P)) := by
  obtain ⟨u, v, huv⟩ := P.oneSkeleton.exists_dist_eq_diam
  obtain ⟨w, _, hw⟩ := exists_isPath_euclideanWalkLen_eq P u v
  have hlen_ge : P.combDiam ≤ w.length := by
    rw [ConvexPolytope.combDiam, ← huv]
    exact SimpleGraph.dist_le w
  have hstep1 : minEdgeLength P * (w.length : ℝ) ≤ euclideanSkeletonPathDist P u v := by
    rw [← hw]
    exact minEdgeLength_mul_length_le_euclideanWalkLen P w
  have hstep2 : euclideanSkeletonPathDist P u v ≤
      Metric.diam (Set.univ : Set (EuclideanSkeletonVertex P)) := by
    have hbdd : Bornology.IsBounded (Set.univ : Set (EuclideanSkeletonVertex P)) :=
      (Set.finite_univ : (Set.univ : Set (EuclideanSkeletonVertex P)).Finite).isBounded
    exact Metric.dist_le_diam_of_mem hbdd
      (mem_univ (EuclideanSkeletonVertex.ofVertex u))
      (mem_univ (EuclideanSkeletonVertex.ofVertex v))
  exact mul_combDiam_le_of_dist_le_len (minEdgeLength_pos P hd).le hlen_ge (hstep1.trans hstep2)

/-- Combined combinatorial-to-intrinsic-vertex-diameter lower bound:
$\ell_T \cdot \Delta \le \lambda_{\partial P}(P) \cdot D_V$. -/
theorem lem_comb_vs_vertexBoundaryDiam (hd : 2 ≤ d) :
    minEdgeLength P * (P.combDiam : ℝ) ≤
      boundaryStretchFactor P * vertexBoundaryDiam P (by omega) :=
  (lem_comb_vs_euclideanPath_diam P (by omega)).trans
    (diam_euclideanSkeletonPath_le_stretch_mul_vertexBoundaryDiam P hd)

end DiametersAndPathMetric

end RoughRicciPolytopes

end
