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

public import RoughRicciPolytopes.Polytopes.SkeletonAndFaces
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Topology.Sphere.Stereographic

/-!
# Radial Projection, Schlegel Embedding, Spherical Path Metric, Optimal Center $c^*$, & Remark 7

This module develops the spherical and Euclidean projection geometry of convex polytopes (`M2`):

1. **Radial Projection Homeomorphism** (`radialProj`, `radialBoundaryInv`,
   `radialBoundaryHomeomorph`): for $c \in \mathrm{int}(P)$ and $R > 0$, radial projection restricts
   to a homeomorphism $\partial P \simeq_t S^{N-1}(c, R)$ with explicit Minkowski-gauge inverse.
2. **Projected $1$-Skeleton & Schlegel Non-Crossing Embedding** (`edgeCentralAngle_mem_Ioo`,
   `radialProj_edge_eq_greatCircleArc`, `projected_edges_inter_subset_shared_vertices`,
   `schlegelEmbedding`, `lem_G_hyperplane_embedding`): central angles lie in $(0, \pi)$, projected
   edges are shorter great-circle arcs meeting only at shared vertices, and for $3 \le N$
   stereographic projection from a non-incident pole embeds $G(P)$ into $\mathbb{R}^{N-1}$ without
   edge crossings.
3. **Shortest-Path Spherical Graph Metric & Combinatorial-vs.-Metric Diameter**
   (`sphericalGraphPathDist`, `SphericalGraphVertex`, `sphericalGraphPathMetric`,
   `vertexSphericalDist_le_sphericalGraphPathDist`, `lem_comb_vs_met_diam`).
4. **Optimal Center $c^*$ & 4-Line Cauchy–Schwarz Facet Circumradius Bound**
   (`optimalCenter`, `optimalRadius`, `projectedFacetCircumradius`, `maxFacetCircumradius`,
   `voronoiRadius_le_maxFacetCircumradius`).
5. **Remark 7 (`rem_transversal_strip_sturmEDist_ge`)**: explicit transversal strip subdivision
   family on $[0, 1]^2$ whose Sturm transportation distance $\mathbb{D}$ stays uniformly bounded
   away from $0$ as $n \to \infty$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Topology Pointwise Function

namespace RoughRicciPolytopes

/-! ### 1. Elementary `T0` Helper Lemmas -/

-- tier: T0
theorem mul_combDiam_le_of_dist_le_len {ℓ d : ℝ} {Δ m : ℕ}
    (hℓ : 0 ≤ ℓ) (hΔ : Δ ≤ m) (hlen : ℓ * (m : ℝ) ≤ d) :
    ℓ * (Δ : ℝ) ≤ d := by
  have hm : (Δ : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hΔ
  exact (mul_le_mul_of_nonneg_left hm hℓ).trans hlen

-- tier: T0
theorem mul_combDiam_le_of_nonpos {ℓ d : ℝ} {Δ : ℕ} (hℓ : ℓ ≤ 0) (hd : 0 ≤ d) :
    ℓ * (Δ : ℝ) ≤ d := by
  have hΔ : (0 : ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg Δ
  nlinarith

-- tier: T0
theorem cycleDist_comm (a b : ℕ) :
    min a b = min b a :=
  min_comm a b

-- tier: T0
theorem strip_cross_gap_le_sum {dG dX r f1 f2 : ℝ}
    (hG : 3 / 2 ≤ dG) (hX : dX ≤ r) (htri : dG ≤ f1 + dX + f2) :
    3 / 2 - r ≤ f1 + f2 := by
  linarith

-- tier: T0
theorem sq_le_two_mul_sq_add_two_mul_sq (a b : ℝ) :
    (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-! ### 2. Radial Projection Homeomorphism $\partial P \simeq_t S^{N-1}(c, R)$ -/

/-- Radial projection $\Pi_{c, R}(x) := c + \frac{R}{\|x - c\|}(x - c)$ onto $S^{N-1}(c, R)$. -/
def radialProj {N : ℕ} (c : Euc N) (R : ℝ) (x : Euc N) : Euc N :=
  c + (R / ‖x - c‖) • (x - c)

theorem radialProj_sub_center {N : ℕ} (c : Euc N) (R : ℝ) (x : Euc N) :
    radialProj c R x - c = (R / ‖x - c‖) • (x - c) :=
  add_sub_cancel_left c _

theorem radialProj_mem_sphere {N : ℕ} {c x : Euc N} (hxc : x ≠ c) {R : ℝ} (hR : 0 < R) :
    radialProj c R x ∈ Metric.sphere c R := by
  rw [Metric.mem_sphere, dist_eq_norm, radialProj_sub_center, norm_smul, Real.norm_eq_abs]
  have hpos : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxc)
  rw [abs_of_pos (div_pos hR hpos), div_mul_cancel₀ _ hpos.ne']

theorem frontier_ne_center {N : ℕ} {P : ConvexPolytope N} {c x : Euc N}
    (hc : c ∈ interior P.carrier) (hx : x ∈ frontier P.carrier) : x ≠ c := by
  rintro rfl
  exact hx.2 hc

/-- Translated carrier `(c + ·) ⁻¹' P.carrier` centered at `0` for Minkowski gauge evaluation. -/
def polytopeGaugeSet {N : ℕ} (P : ConvexPolytope N) (c : Euc N) : Set (Euc N) :=
  (c + ·) ⁻¹' P.carrier

private theorem convex_polytopeGaugeSet {N : ℕ} (P : ConvexPolytope N) (c : Euc N) :
    Convex ℝ (polytopeGaugeSet P c) :=
  P.convex.translate_preimage_right c

private theorem isClosed_polytopeGaugeSet {N : ℕ} (P : ConvexPolytope N) (c : Euc N) :
    IsClosed (polytopeGaugeSet P c) :=
  P.isClosed.preimage (continuous_const_add c)

private theorem polytopeGaugeSet_mem_nhds_zero {N : ℕ} (P : ConvexPolytope N)
    {c : Euc N} (hc : c ∈ interior P.carrier) :
    polytopeGaugeSet P c ∈ 𝓝 (0 : Euc N) :=
  (continuous_const_add c).continuousAt.preimage_mem_nhds
    (by simpa using mem_interior_iff_mem_nhds.mp hc)

private theorem isVonNBounded_polytopeGaugeSet {N : ℕ} (P : ConvexPolytope N) (c : Euc N) :
    Bornology.IsVonNBounded ℝ (polytopeGaugeSet P c) := by
  refine NormedSpace.isVonNBounded_of_isBounded ℝ ?_
  have heq : polytopeGaugeSet P c = (-c) +ᵥ P.carrier := by
    ext y
    simp [polytopeGaugeSet, mem_vadd_set_iff_neg_vadd_mem]
  rw [heq]
  exact P.isBounded.vadd (-c)

theorem gauge_polytopeGaugeSet_pos {N : ℕ} (P : ConvexPolytope N)
    {c : Euc N} (hc : c ∈ interior P.carrier) {v : Euc N} (hv : v ≠ 0) :
    0 < gauge (polytopeGaugeSet P c) v :=
  (gauge_pos (absorbent_nhds_zero (polytopeGaugeSet_mem_nhds_zero P hc))
    (isVonNBounded_polytopeGaugeSet P c)).mpr hv

theorem mem_frontier_iff_gauge_eq_one {N : ℕ} (P : ConvexPolytope N)
    {c : Euc N} (hc : c ∈ interior P.carrier) (x : Euc N) :
    x ∈ frontier P.carrier ↔ gauge (polytopeGaugeSet P c) (x - c) = 1 := by
  have hfr : frontier (polytopeGaugeSet P c) = (c + ·) ⁻¹' frontier P.carrier :=
    ((Homeomorph.addLeft c).preimage_frontier P.carrier).symm
  rw [gauge_eq_one_iff_mem_frontier (convex_polytopeGaugeSet P c)
    (polytopeGaugeSet_mem_nhds_zero P hc), hfr]
  simp

/-- Minkowski-gauge inverse of radial projection onto `frontier P.carrier`:
$z \mapsto c + (\mathrm{gauge}_{P - c}(z - c))^{-1}(z - c)$. -/
def radialBoundaryInv {N : ℕ} (P : ConvexPolytope N) (c : Euc N) (z : Euc N) : Euc N :=
  c + (gauge (polytopeGaugeSet P c) (z - c))⁻¹ • (z - c)

theorem radialBoundaryInv_mem_frontier {N : ℕ} (P : ConvexPolytope N)
    {c : Euc N} (hc : c ∈ interior P.carrier) {z : Euc N} (hzc : z ≠ c) :
    radialBoundaryInv P c z ∈ frontier P.carrier := by
  have hg : 0 < gauge (polytopeGaugeSet P c) (z - c) :=
    gauge_polytopeGaugeSet_pos P hc (sub_ne_zero.mpr hzc)
  rw [mem_frontier_iff_gauge_eq_one P hc, radialBoundaryInv, add_sub_cancel_left,
    gauge_smul_of_nonneg (inv_nonneg.mpr hg.le), smul_eq_mul, inv_mul_cancel₀ hg.ne']

/-- **Radial Projection Homeomorphism**: for any interior point $c \in \mathrm{int}(P)$ and radius
$R > 0$, radial projection restricts to a homeomorphism `frontier P.carrier ≃ₜ Metric.sphere c R`
whose explicit inverse is `radialBoundaryInv P c`. -/
def radialBoundaryHomeomorph {N : ℕ} (P : ConvexPolytope N)
    {c : Euc N} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R) :
    frontier P.carrier ≃ₜ Metric.sphere c R where
  toFun x := ⟨radialProj c R x.1, radialProj_mem_sphere (frontier_ne_center hc x.2) hR⟩
  invFun z := ⟨radialBoundaryInv P c z.1, radialBoundaryInv_mem_frontier P hc (by
    intro hzc
    have := Metric.mem_sphere.mp z.2
    rw [hzc, dist_self] at this
    exact hR.ne this)⟩
  left_inv x := by
    apply Subtype.ext
    have hxc : x.1 ≠ c := frontier_ne_center hc x.2
    have hnorm : 0 < ‖x.1 - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxc)
    have hg1 : gauge (polytopeGaugeSet P c) (x.1 - c) = 1 :=
      (mem_frontier_iff_gauge_eq_one P hc x.1).mp x.2
    have hpos : 0 ≤ R / ‖x.1 - c‖ := (div_pos hR hnorm).le
    simp only [radialBoundaryInv, radialProj_sub_center, gauge_smul_of_nonneg hpos,
      hg1, smul_eq_mul, mul_one, inv_div, smul_smul]
    have h1 : ‖x.1 - c‖ / R * (R / ‖x.1 - c‖) = 1 := by
      field_simp [hR.ne', hnorm.ne']
    rw [h1, one_smul, add_sub_cancel]
  right_inv z := by
    apply Subtype.ext
    have hnorm_z : ‖z.1 - c‖ = R := by simpa [dist_eq_norm] using Metric.mem_sphere.mp z.2
    have hzc : z.1 - c ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hnorm_z
      exact hR.ne hnorm_z
    have hg : 0 < gauge (polytopeGaugeSet P c) (z.1 - c) :=
      gauge_polytopeGaugeSet_pos P hc hzc
    simp only [radialProj, radialBoundaryInv, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hg, hnorm_z, smul_smul]
    have hcoef : R / (gauge (polytopeGaugeSet P c) (z.1 - c))⁻¹ / R *
        (gauge (polytopeGaugeSet P c) (z.1 - c))⁻¹ = 1 := by
      have : R / ((gauge (polytopeGaugeSet P c) (z.1 - c))⁻¹ * R) *
          (gauge (polytopeGaugeSet P c) (z.1 - c))⁻¹ = 1 := by
        field_simp [hR.ne', hg.ne']
      simpa [div_mul_eq_div_div] using this
    calc c + (R / ((gauge (polytopeGaugeSet P c) (z.1 - c))⁻¹ * R) *
          (gauge (polytopeGaugeSet P c) (z.1 - c))⁻¹) • (z.1 - c)
        = c + (1 : ℝ) • (z.1 - c) := by
          have h1 : R / ((gauge (polytopeGaugeSet P c) (z.1 - c))⁻¹ * R) *
              (gauge (polytopeGaugeSet P c) (z.1 - c))⁻¹ = 1 := by
            field_simp [hR.ne', hg.ne']
          rw [h1]
      _ = z.1 := by simp
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold radialProj
    have hne : ∀ x : frontier P.carrier, ‖x.1 - c‖ ≠ 0 := fun x ↦
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (frontier_ne_center hc x.2))
    fun_prop (disch := exact hne)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    unfold radialBoundaryInv
    have hcont_g : Continuous (gauge (polytopeGaugeSet P c)) :=
      continuous_gauge (convex_polytopeGaugeSet P c) (polytopeGaugeSet_mem_nhds_zero P hc)
    have hne : ∀ z : Metric.sphere c R, gauge (polytopeGaugeSet P c) (z.1 - c) ≠ 0 := fun z ↦ by
      refine (gauge_polytopeGaugeSet_pos P hc ?_).ne'
      intro h0
      have hnorm_z : ‖z.1 - c‖ = R := by simpa [dist_eq_norm] using Metric.mem_sphere.mp z.2
      rw [h0, norm_zero] at hnorm_z
      exact hR.ne hnorm_z
    exact continuous_const.add
      (((hcont_g.comp (continuous_subtype_val.sub continuous_const)).inv₀ hne).smul
        (continuous_subtype_val.sub continuous_const))

@[simp]
theorem coe_radialBoundaryHomeomorph_apply {N : ℕ} (P : ConvexPolytope N)
    {c : Euc N} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R)
    (x : frontier P.carrier) :
    (radialBoundaryHomeomorph P hc hR x : Euc N) = radialProj c R x.1 :=
  rfl

@[simp]
theorem coe_radialBoundaryHomeomorph_symm_apply {N : ℕ} (P : ConvexPolytope N)
    {c : Euc N} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R)
    (z : Metric.sphere c R) :
    ((radialBoundaryHomeomorph P hc hR).symm z : Euc N) = radialBoundaryInv P c z.1 :=
  rfl

theorem radialProj_injOn_frontier {N : ℕ} (P : ConvexPolytope N)
    {c : Euc N} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R) :
    Set.InjOn (radialProj c R) (frontier P.carrier) := by
  intro x hx y hy hxy
  have heq : radialBoundaryHomeomorph P hc hR ⟨x, hx⟩ =
      radialBoundaryHomeomorph P hc hR ⟨y, hy⟩ := Subtype.ext hxy
  exact congrArg Subtype.val ((radialBoundaryHomeomorph P hc hR).injective heq)

/-! ### 3. Intrinsic Spherical Distance, Projected $1$-Skeleton & `lem_G_hyperplane_embedding` -/

/-- Intrinsic great-circle spherical distance $d_S(x, y) := R \cdot \angle(x - c, y - c)$ on
`Metric.sphere c R`. -/
def sphericalDist {N : ℕ} (c : Euc N) (R : ℝ) (x y : Metric.sphere c R) : ℝ :=
  R * InnerProductGeometry.angle (x.1 - c) (y.1 - c)

theorem sphericalDist_eq_mul_arccos {N : ℕ} {c : Euc N} {R : ℝ} (hR : 0 < R)
    (x y : Metric.sphere c R) :
    sphericalDist c R x y = R * Real.arccos ⟪R⁻¹ • (x.1 - c), R⁻¹ • (y.1 - c)⟫ := by
  have hx : ‖x.1 - c‖ = R := by simpa [dist_eq_norm] using Metric.mem_sphere.mp x.2
  have hy : ‖y.1 - c‖ = R := by simpa [dist_eq_norm] using Metric.mem_sphere.mp y.2
  rw [sphericalDist, InnerProductGeometry.angle, hx, hy, real_inner_smul_left,
    inner_smul_right]
  congr 2
  field_simp [hR.ne']

theorem sphericalDist_nonneg {N : ℕ} {c : Euc N} {R : ℝ} (hR : 0 ≤ R)
    (x y : Metric.sphere c R) : 0 ≤ sphericalDist c R x y :=
  mul_nonneg hR (InnerProductGeometry.angle_nonneg _ _)

theorem sphericalDist_le_mul_pi {N : ℕ} {c : Euc N} {R : ℝ} (hR : 0 ≤ R)
    (x y : Metric.sphere c R) : sphericalDist c R x y ≤ R * Real.pi :=
  mul_le_mul_of_nonneg_left (InnerProductGeometry.angle_le_pi _ _) hR

theorem sphericalDist_comm {N : ℕ} (c : Euc N) (R : ℝ) (x y : Metric.sphere c R) :
    sphericalDist c R x y = sphericalDist c R y x := by
  rw [sphericalDist, sphericalDist, InnerProductGeometry.angle_comm]

theorem sphericalDist_self {N : ℕ} {c : Euc N} {R : ℝ} (hR : 0 < R)
    (x : Metric.sphere c R) : sphericalDist c R x x = 0 := by
  have hx : x.1 - c ≠ 0 := by
    intro h0
    have hn : ‖x.1 - c‖ = R := by simpa [dist_eq_norm] using Metric.mem_sphere.mp x.2
    rw [h0, norm_zero] at hn
    exact hR.ne hn
  rw [sphericalDist, InnerProductGeometry.angle_self hx, mul_zero]

theorem sphericalDist_eq_zero_iff {N : ℕ} {c : Euc N} {R : ℝ} (hR : 0 < R)
    (x y : Metric.sphere c R) : sphericalDist c R x y = 0 ↔ x = y := by
  constructor
  · intro h
    have hang : InnerProductGeometry.angle (x.1 - c) (y.1 - c) = 0 :=
      (mul_eq_zero.mp h).resolve_left hR.ne'
    have hx : ‖x.1 - c‖ = R := by simpa [dist_eq_norm] using Metric.mem_sphere.mp x.2
    have hy : ‖y.1 - c‖ = R := by simpa [dist_eq_norm] using Metric.mem_sphere.mp y.2
    have hsub := InnerProductGeometry.eq_of_angle_eq_zero_of_norm_eq hang (hx.trans hy.symm)
    exact Subtype.ext (sub_left_inj.mp hsub)
  · rintro rfl
    exact sphericalDist_self hR x

theorem sphericalDist_triangle {N : ℕ} {c : Euc N} {R : ℝ} (hR : 0 ≤ R)
    (x y z : Metric.sphere c R) :
    sphericalDist c R x z ≤ sphericalDist c R x y + sphericalDist c R y z := by
  rw [sphericalDist, sphericalDist, sphericalDist, ← mul_add]
  exact mul_le_mul_of_nonneg_left
    (InnerProductGeometry.angle_le_angle_add_angle _ _ _) hR

/-- Chordal-vs.-spherical identity: `dist x y ^ 2 = 2 * R ^ 2 * (1 - cos (d_S(x, y) / R))`. -/
theorem dist_sq_eq_two_mul_sq_one_sub_cos {N : ℕ} {c : Euc N} {R : ℝ} (_hR : 0 < R)
    (x y : Metric.sphere c R) :
    dist x y ^ 2 =
      2 * R ^ 2 * (1 - Real.cos (InnerProductGeometry.angle (x.1 - c) (y.1 - c))) := by
  have hx : ‖x.1 - c‖ = R := by simpa [dist_eq_norm] using Metric.mem_sphere.mp x.2
  have hy : ‖y.1 - c‖ = R := by simpa [dist_eq_norm] using Metric.mem_sphere.mp y.2
  have hsub : x.1 - y.1 = (x.1 - c) - (y.1 - c) := by abel
  rw [Subtype.dist_eq, dist_eq_norm, hsub, norm_sub_sq_real, hx, hy,
    ← InnerProductGeometry.cos_angle_mul_norm_mul_norm (x.1 - c) (y.1 - c), hx, hy]
  ring

/-- Chordal Euclidean distance is bounded above by intrinsic spherical distance. -/
theorem dist_le_sphericalDist {N : ℕ} {c : Euc N} {R : ℝ} (hR : 0 < R)
    (x y : Metric.sphere c R) : dist x y ≤ sphericalDist c R x y := by
  have hsq_id := dist_sq_eq_two_mul_sq_one_sub_cos hR x y
  have hθ0 : 0 ≤ InnerProductGeometry.angle (x.1 - c) (y.1 - c) :=
    InnerProductGeometry.angle_nonneg _ _
  have hθpi : InnerProductGeometry.angle (x.1 - c) (y.1 - c) ≤ Real.pi :=
    InnerProductGeometry.angle_le_pi _ _
  rw [sphericalDist]
  generalize InnerProductGeometry.angle (x.1 - c) (y.1 - c) = θ at hsq_id hθ0 hθpi ⊢
  have hhalf : 0 ≤ θ / 2 := by linarith
  have hsin_nonneg : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hhalf (by linarith)
  have hsin_le : Real.sin (θ / 2) ≤ θ / 2 := Real.sin_le hhalf
  have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (θ / 2)
    have htwo : 2 * (θ / 2) = θ := by ring
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    rw [htwo] at h2
    linarith
  have hsq : dist x y ^ 2 ≤ (R * θ) ^ 2 := by
    rw [hsq_id, hcos]
    calc 2 * R ^ 2 * (2 * Real.sin (θ / 2) ^ 2)
        ≤ 2 * R ^ 2 * (2 * (θ / 2) ^ 2) := by gcongr
      _ = (R * θ) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (mul_nonneg hR.le hθ0)

/-- Continuity of `z ↦ sphericalDist c R z y` on `Metric.sphere c R` for fixed `y`. -/
theorem continuous_sphericalDist_left {N : ℕ} {c : Euc N} {R : ℝ} (hR : 0 < R)
    (y : Metric.sphere c R) :
    Continuous fun x : Metric.sphere c R ↦ sphericalDist c R x y := by
  have heq : (fun x : Metric.sphere c R ↦ sphericalDist c R x y) =
      fun x : Metric.sphere c R ↦
        R * Real.arccos ((innerSL ℝ (R⁻¹ • (y.1 - c))) (R⁻¹ • (x.1 - c))) := by
    ext x
    rw [sphericalDist_eq_mul_arccos hR x y, innerSL_apply_apply, real_inner_comm]
  rw [heq]
  have hsub : Continuous fun x : Metric.sphere c R ↦ x.1 - c :=
    continuous_subtype_val.sub (continuous_const : Continuous fun _ : Metric.sphere c R ↦ c)
  have h1 : Continuous fun x : Metric.sphere c R ↦ R⁻¹ • (x.1 - c) :=
    hsub.const_smul R⁻¹
  have h2 : Continuous fun x : Metric.sphere c R ↦
      (innerSL ℝ (R⁻¹ • (y.1 - c))) (R⁻¹ • (x.1 - c)) :=
    (innerSL ℝ (R⁻¹ • (y.1 - c))).continuous.comp h1
  exact continuous_const.mul (Real.continuous_arccos.comp h2)

/-- Spherical distance comparisons agree with Euclidean chordal distance comparisons on any round
sphere (`R > 0`), so Voronoi cells on `Metric.sphere c R` coincide under both metrics. -/
theorem sphericalDist_le_iff_dist_le {N : ℕ} {c : Euc N} {R : ℝ} (hR : 0 < R)
    (x y₁ y₂ : Metric.sphere c R) :
    sphericalDist c R x y₁ ≤ sphericalDist c R x y₂ ↔ dist x y₁ ≤ dist x y₂ := by
  set θ₁ := InnerProductGeometry.angle (x.1 - c) (y₁.1 - c)
  set θ₂ := InnerProductGeometry.angle (x.1 - c) (y₂.1 - c)
  have hθ₁ : θ₁ ∈ Icc 0 Real.pi :=
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  have hθ₂ : θ₂ ∈ Icc 0 Real.pi :=
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  have hsq : dist x y₁ ≤ dist x y₂ ↔ dist x y₁ ^ 2 ≤ dist x y₂ ^ 2 :=
    ⟨fun h ↦ pow_le_pow_left₀ dist_nonneg h 2, fun h ↦ le_of_sq_le_sq h dist_nonneg⟩
  rw [hsq, dist_sq_eq_two_mul_sq_one_sub_cos hR x y₁, dist_sq_eq_two_mul_sq_one_sub_cos hR x y₂,
    sphericalDist, sphericalDist, mul_le_mul_iff_right₀ hR,
    mul_le_mul_iff_right₀ (mul_pos two_pos (pow_pos hR 2)), sub_le_sub_iff_left]
  exact ⟨fun h ↦ Real.cos_le_cos_of_nonneg_of_le_pi hθ₁.1 hθ₂.2 h, fun h ↦ by
    by_contra hlt
    push Not at hlt
    have hstrict := Real.strictAntiOn_cos hθ₂ hθ₁ hlt
    linarith⟩

/-- Central angle $\theta_c(u, v) := \angle(u - c, v - c)$ subtended at $c$. -/
def edgeCentralAngle {N : ℕ} (c u v : Euc N) : ℝ :=
  InnerProductGeometry.angle (u - c) (v - c)

/-- For `2 ≤ N`, `c ∈ interior P.carrier`, and adjacent vertices `u, v`, the central angle
`edgeCentralAngle c u.1 v.1` lies strictly in `(0, π)`. -/
theorem edgeCentralAngle_mem_Ioo {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N)
    {c : Euc N} (hc : c ∈ interior P.carrier) {u v : P.Vertex}
    (hadj : P.oneSkeleton.Adj u v) :
    edgeCentralAngle c u.1 v.1 ∈ Set.Ioo 0 Real.pi := by
  have hseg_fr : segment ℝ u.1 v.1 ⊆ frontier P.carrier := P.edge_subset_frontier hN hadj
  have hu_fr : u.1 ∈ frontier P.carrier := hseg_fr (left_mem_segment ℝ u.1 v.1)
  have hv_fr : v.1 ∈ frontier P.carrier := hseg_fr (right_mem_segment ℝ u.1 v.1)
  have huc : u.1 - c ≠ 0 := sub_ne_zero.mpr (frontier_ne_center hc hu_fr)
  refine ⟨lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _) fun h0 ↦ ?_,
    lt_of_le_of_ne (InnerProductGeometry.angle_le_pi _ _) fun hpi ↦ ?_⟩
  · obtain ⟨_, r, hr, hrel⟩ := InnerProductGeometry.angle_eq_zero_iff.mp h0.symm
    have hproj_eq : radialProj c 1 v.1 = radialProj c 1 u.1 := by
      simp only [radialProj, hrel, norm_smul, Real.norm_eq_abs, abs_of_pos hr, smul_smul]
      have : 1 / (r * ‖u.1 - c‖) * r = 1 / ‖u.1 - c‖ := by field_simp [hr.ne']
      rw [this]
    have huv_eq := radialProj_injOn_frontier P hc one_pos hv_fr hu_fr hproj_eq
    exact hadj.1 (Subtype.ext huv_eq.symm)
  · obtain ⟨_, r, hr_neg, hrel⟩ := InnerProductGeometry.angle_eq_pi_iff.mp hpi
    let s : ℝ := -r
    have hs_pos : 0 < s := neg_pos.mpr hr_neg
    have hc_comb : (s / (1 + s)) • u.1 + (1 / (1 + s)) • v.1 = c := by
      have hv_eq : v.1 = c - s • (u.1 - c) := by
        have : v.1 - c = -s • (u.1 - c) := by simpa [s] using hrel
        calc v.1 = c + (v.1 - c) := (add_sub_cancel c v.1).symm
          _ = c + (-s • (u.1 - c)) := by rw [this]
          _ = c - s • (u.1 - c) := by module
      have hden : 1 + s ≠ 0 := by linarith
      rw [hv_eq]
      match_scalars <;> field_simp <;> ring
    have hc_seg : c ∈ segment ℝ u.1 v.1 :=
      ⟨s / (1 + s), 1 / (1 + s), by positivity, by positivity, by field_simp; ring, hc_comb⟩
    exact (hseg_fr hc_seg).2 hc

/-- Shorter great-circle geodesic arc on `Metric.sphere c R` joining `p` and `q`, characterized
intrinsically by metric additivity $d_S(p, z) + d_S(z, q) = d_S(p, q)$. -/
def greatCircleArc {N : ℕ} (c : Euc N) (R : ℝ) (p q : Metric.sphere c R) :
    Set (Metric.sphere c R) :=
  {z : Metric.sphere c R |
    sphericalDist c R p z + sphericalDist c R z q = sphericalDist c R p q}

private theorem cos_le_div_sqrt_combo {a b θ r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr_pos : 0 < r) (hr_sq : r ^ 2 = (a + b * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2) :
    Real.cos θ ≤ (a + b * Real.cos θ) / r := by
  rw [le_div_iff₀ hr_pos]
  have hsc := Real.sin_sq_add_cos_sq θ
  have hid : (a + b * Real.cos θ) ^ 2 - (Real.cos θ * r) ^ 2 =
      Real.sin θ ^ 2 * a * (a + 2 * b * Real.cos θ) := by
    calc (a + b * Real.cos θ) ^ 2 - (Real.cos θ * r) ^ 2
        = (a + b * Real.cos θ) ^ 2 -
            Real.cos θ ^ 2 * ((a + b * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2) := by
          rw [mul_pow, hr_sq]
      _ = Real.sin θ ^ 2 * a * (a + 2 * b * Real.cos θ) := by
          linear_combination -((a + b * Real.cos θ) ^ 2) * hsc
  rcases lt_or_ge (a + b * Real.cos θ) 0 with hneg | hnonneg
  · have hbc : b * Real.cos θ < 0 := by linarith
    have hc_neg : Real.cos θ ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have : 0 ≤ b * Real.cos θ := mul_nonneg hb hpos.le
      linarith
    have hprod_nonpos : Real.sin θ ^ 2 * a * (a + 2 * b * Real.cos θ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg _) ha) (by linarith)
    have hsq_le : (-(a + b * Real.cos θ)) ^ 2 ≤ (-(Real.cos θ * r)) ^ 2 := by linarith
    have hcr_nonneg : 0 ≤ -(Real.cos θ * r) :=
      neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hc_neg hr_pos.le)
    linarith [le_of_sq_le_sq hsq_le hcr_nonneg]
  · rcases le_or_gt (Real.cos θ) 0 with hc_nonpos | hc_pos
    · exact (mul_nonpos_of_nonpos_of_nonneg hc_nonpos hr_pos.le).trans hnonneg
    · have hbc_nonneg : 0 ≤ b * Real.cos θ := mul_nonneg hb hc_pos.le
      have hprod_nonneg : 0 ≤ Real.sin θ ^ 2 * a * (a + 2 * b * Real.cos θ) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) ha) (by linarith)
      have hsq_le : (Real.cos θ * r) ^ 2 ≤ (a + b * Real.cos θ) ^ 2 := by linarith
      exact le_of_sq_le_sq hsq_le hnonneg

/-- Each edge `segment ℝ u.1 v.1` (`2 ≤ N`, `c ∈ interior P.carrier`, `0 < R`) maps under radial
projection onto the unique shorter great-circle arc joining the projected endpoints. -/
theorem radialProj_edge_eq_greatCircleArc {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N)
    {c : Euc N} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R)
    {u v : P.Vertex} (hadj : P.oneSkeleton.Adj u v) :
    let p : Metric.sphere c R :=
      ⟨radialProj c R u.1, radialProj_mem_sphere (frontier_ne_center hc
        (P.vertex_mem_frontier (by omega) u)) hR⟩
    let q : Metric.sphere c R :=
      ⟨radialProj c R v.1, radialProj_mem_sphere (frontier_ne_center hc
        (P.vertex_mem_frontier (by omega) v)) hR⟩
    radialProj c R '' segment ℝ u.1 v.1 = Subtype.val '' greatCircleArc c R p q := by
  intro p q
  have hseg_fr : segment ℝ u.1 v.1 ⊆ frontier P.carrier := P.edge_subset_frontier hN hadj
  obtain ⟨θ, hθ_def⟩ : ∃ θ : ℝ, θ = edgeCentralAngle c u.1 v.1 := ⟨_, rfl⟩
  have hθ_mem : θ ∈ Set.Ioo 0 Real.pi := hθ_def ▸ edgeCentralAngle_mem_Ioo P hN hc hadj
  have hsinθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_mem.1 hθ_mem.2
  obtain ⟨eu, heu_def⟩ : ∃ eu : Euc N, eu = R⁻¹ • (p.1 - c) := ⟨_, rfl⟩
  obtain ⟨ev, hev_def⟩ : ∃ ev : Euc N, ev = R⁻¹ • (q.1 - c) := ⟨_, rfl⟩
  have hu_pos : 0 < ‖u.1 - c‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (frontier_ne_center hc (P.vertex_mem_frontier (by omega) u)))
  have hv_pos : 0 < ‖v.1 - c‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (frontier_ne_center hc (P.vertex_mem_frontier (by omega) v)))
  have heu_eq : eu = ‖u.1 - c‖⁻¹ • (u.1 - c) := by
    rw [heu_def]
    simp only [p, radialProj_sub_center, smul_smul]
    congr 1
    field_simp [hR.ne']
  have hev_eq : ev = ‖v.1 - c‖⁻¹ • (v.1 - c) := by
    rw [hev_def]
    simp only [q, radialProj_sub_center, smul_smul]
    congr 1
    field_simp [hR.ne']
  have heu_norm : ‖eu‖ = 1 := by
    rw [heu_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hu_pos.ne']
  have hev_norm : ‖ev‖ = 1 := by
    rw [hev_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hv_pos.ne']
  have hang_eu_ev : InnerProductGeometry.angle eu ev = θ := by
    rw [heu_eq, hev_eq, InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr hu_pos),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr hv_pos), hθ_def]
    rfl
  have hinner_eu_ev : ⟪eu, ev⟫ = Real.cos θ := by
    rw [InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one heu_norm hev_norm, hang_eu_ev]
  -- Orthonormal frame `(eu, nv)` spanning `span {eu, ev}`.
  obtain ⟨nv, hnv_def⟩ : ∃ nv : Euc N, nv = (Real.sin θ)⁻¹ • (ev - Real.cos θ • eu) := ⟨_, rfl⟩
  have horth : ⟪eu, nv⟫ = 0 := by
    rw [hnv_def]
    simp only [inner_smul_right, inner_sub_right, hinner_eu_ev,
      real_inner_self_eq_norm_sq, heu_norm, one_pow, mul_one, sub_self, mul_zero]
  have hnv_norm : ‖nv‖ = 1 := by
    have hsq : ‖ev - Real.cos θ • eu‖ ^ 2 = Real.sin θ ^ 2 := by
      rw [norm_sub_sq_real, hev_norm, norm_smul, Real.norm_eq_abs, heu_norm, mul_one,
        sq_abs, inner_smul_right, real_inner_comm eu ev, hinner_eu_ev]
      linarith [Real.sin_sq_add_cos_sq θ]
    have hn_diff : ‖ev - Real.cos θ • eu‖ = Real.sin θ :=
      (sq_eq_sq₀ (norm_nonneg _) hsinθ.le).mp hsq
    rw [hnv_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsinθ, hn_diff,
      inv_mul_cancel₀ hsinθ.ne']
  have hev_decomp : ev = Real.cos θ • eu + Real.sin θ • nv := by
    rw [hnv_def]
    simp only [smul_smul, mul_inv_cancel₀ hsinθ.ne', one_smul]
    abel
  ext z_val
  constructor
  · rintro ⟨x, hx_seg, rfl⟩
    have hx_fr : x ∈ frontier P.carrier := hseg_fr hx_seg
    have hxc : x ≠ c := frontier_ne_center hc hx_fr
    let z : Metric.sphere c R := ⟨radialProj c R x, radialProj_mem_sphere hxc hR⟩
    refine ⟨z, ?_, rfl⟩
    change sphericalDist c R p z + sphericalDist c R z q = sphericalDist c R p q
    obtain ⟨a₀, b₀, ha₀, hb₀, hab₀, rfl⟩ := hx_seg
    obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = a₀ * ‖u.1 - c‖ := ⟨_, rfl⟩
    obtain ⟨b, hb_def⟩ : ∃ b : ℝ, b = b₀ * ‖v.1 - c‖ := ⟨_, rfl⟩
    have ha : 0 ≤ a := ha_def ▸ mul_nonneg ha₀ hu_pos.le
    have hb : 0 ≤ b := hb_def ▸ mul_nonneg hb₀ hv_pos.le
    have hxc_vec : (a₀ • u.1 + b₀ • v.1) - c = a • eu + b • ev := by
      have hc1 : c = a₀ • c + b₀ • c := by rw [← add_smul, hab₀, one_smul]
      conv_lhs => rw [hc1]
      rw [heu_eq, hev_eq, ha_def, hb_def]
      simp only [smul_smul, mul_inv_cancel_right₀ hu_pos.ne',
        mul_inv_cancel_right₀ hv_pos.ne', smul_sub]
      abel
    obtain ⟨ez, hez_def⟩ : ∃ ez : Euc N, ez = R⁻¹ • (z.1 - c) := ⟨_, rfl⟩
    have hx_norm : 0 < ‖(a₀ • u.1 + b₀ • v.1) - c‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hxc)
    obtain ⟨w, hw_def⟩ : ∃ w : Euc N, w = a • eu + b • ev := ⟨_, rfl⟩
    have hw_pos : 0 < ‖w‖ := by rwa [hw_def, ← hxc_vec]
    have hez_eq : ez = ‖w‖⁻¹ • w := by
      rw [hez_def, hw_def]
      simp only [z, radialProj_sub_center, hxc_vec, smul_smul]
      congr 1
      field_simp [hR.ne']
    have hez_norm : ‖ez‖ = 1 := by
      rw [hez_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ hw_pos.ne']
    let C₁ : ℝ := (a + b * Real.cos θ) / ‖w‖
    let S₁ : ℝ := (b * Real.sin θ) / ‖w‖
    have hS₁_nonneg : 0 ≤ S₁ := div_nonneg (mul_nonneg hb hsinθ.le) hw_pos.le
    have hw_decomp : w = (a + b * Real.cos θ) • eu + (b * Real.sin θ) • nv := by
      rw [hw_def, hev_decomp]
      module
    have hez_decomp : ez = C₁ • eu + S₁ • nv := by
      calc ez = ‖w‖⁻¹ • ((a + b * Real.cos θ) • eu + (b * Real.sin θ) • nv) := by
            rw [hez_eq, ← hw_decomp]
        _ = C₁ • eu + S₁ • nv := by
            simp [smul_add, smul_smul, C₁, S₁, div_eq_inv_mul]
    obtain ⟨α, hα_def⟩ : ∃ α : ℝ, α = InnerProductGeometry.angle eu ez := ⟨_, rfl⟩
    have hα0 : 0 ≤ α := hα_def ▸ InnerProductGeometry.angle_nonneg _ _
    have hαpi : α ≤ Real.pi := hα_def ▸ InnerProductGeometry.angle_le_pi _ _
    have hcosα : Real.cos α = C₁ := by
      rw [hα_def, ← InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one heu_norm hez_norm,
        hez_decomp, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, heu_norm, horth]
      ring
    have hC₁S₁ : C₁ ^ 2 + S₁ ^ 2 = 1 := by
      have h1 : ‖ez‖ ^ 2 = 1 := by rw [hez_norm, one_pow]
      rw [hez_decomp, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, heu_norm, hnv_norm, mul_one, mul_one, sq_abs, sq_abs,
        real_inner_smul_left, inner_smul_right, horth] at h1
      linarith
    have hsinα : Real.sin α = S₁ := by
      have hsq : Real.sin α ^ 2 = S₁ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq α, hcosα ▸ hC₁S₁]
      have hsinα_nn : 0 ≤ Real.sin α := hα_def ▸ InnerProductGeometry.sin_angle_nonneg _ _
      exact (sq_eq_sq₀ hsinα_nn hS₁_nonneg).mp hsq
    have hw_sq : ‖w‖ ^ 2 = (a + b * Real.cos θ) ^ 2 + (b * Real.sin θ) ^ 2 := by
      rw [hw_decomp, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, heu_norm, hnv_norm, mul_one, mul_one, sq_abs, sq_abs,
        real_inner_smul_left, inner_smul_right, horth]
      ring
    have hcos_le : Real.cos θ ≤ Real.cos α := by
      rw [hcosα]
      exact cos_le_div_sqrt_combo ha hb hw_pos hw_sq
    have hα_le_θ : α ≤ θ := by
      by_contra hgt
      push Not at hgt
      have hstrict := Real.strictAntiOn_cos ⟨hθ_mem.1.le, hθ_mem.2.le⟩ ⟨hα0, hαpi⟩ hgt
      linarith
    have hinner_ez_ev : ⟪ez, ev⟫ = Real.cos (θ - α) := by
      rw [hez_decomp, hev_decomp, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right,
        inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        heu_norm, hnv_norm, horth, real_inner_comm eu nv, horth, Real.cos_sub,
        hcosα, hsinα]
      ring
    have hang_ez_ev : InnerProductGeometry.angle ez ev = θ - α := by
      rw [InnerProductGeometry.angle, hez_norm, hev_norm, mul_one, div_one, hinner_ez_ev,
        Real.arccos_cos (by linarith) (by linarith [hθ_mem.2])]
    have hpz : sphericalDist c R p z = R * α := by
      rw [sphericalDist, hα_def]
      congr 1
      have hp1 : p.1 - c = R • eu := by rw [heu_def, smul_inv_smul₀ hR.ne']
      have hz1 : z.1 - c = R • ez := by rw [hez_def, smul_inv_smul₀ hR.ne']
      rw [hp1, hz1, InnerProductGeometry.angle_smul_left_of_pos _ _ hR,
        InnerProductGeometry.angle_smul_right_of_pos _ _ hR]
    have hzq : sphericalDist c R z q = R * (θ - α) := by
      rw [sphericalDist, ← hang_ez_ev]
      congr 1
      have hz1 : z.1 - c = R • ez := by rw [hez_def, smul_inv_smul₀ hR.ne']
      have hq1 : q.1 - c = R • ev := by rw [hev_def, smul_inv_smul₀ hR.ne']
      rw [hz1, hq1, InnerProductGeometry.angle_smul_left_of_pos _ _ hR,
        InnerProductGeometry.angle_smul_right_of_pos _ _ hR]
    have hpq : sphericalDist c R p q = R * θ := by
      rw [sphericalDist, ← hang_eu_ev]
      congr 1
      have hp1 : p.1 - c = R • eu := by rw [heu_def, smul_inv_smul₀ hR.ne']
      have hq1 : q.1 - c = R • ev := by rw [hev_def, smul_inv_smul₀ hR.ne']
      rw [hp1, hq1, InnerProductGeometry.angle_smul_left_of_pos _ _ hR,
        InnerProductGeometry.angle_smul_right_of_pos _ _ hR]
    rw [hpz, hzq, hpq]
    ring
  · -- Converse: any `z ∈ greatCircleArc c R p q` is the radial projection of a point in `[u, v]`.
    rintro ⟨z, hz_arc, rfl⟩
    obtain ⟨ez, hez_def⟩ : ∃ ez : Euc N, ez = R⁻¹ • (z.1 - c) := ⟨_, rfl⟩
    have hz_norm_R : ‖z.1 - c‖ = R := by simpa [dist_eq_norm] using Metric.mem_sphere.mp z.2
    have hez_norm : ‖ez‖ = 1 := by
      rw [hez_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, hz_norm_R,
        inv_mul_cancel₀ hR.ne']
    obtain ⟨α, hα_def⟩ : ∃ α : ℝ, α = InnerProductGeometry.angle eu ez := ⟨_, rfl⟩
    obtain ⟨β, hβ_def⟩ : ∃ β : ℝ, β = InnerProductGeometry.angle ez ev := ⟨_, rfl⟩
    have hpz : sphericalDist c R p z = R * α := by
      rw [sphericalDist, hα_def]
      congr 1
      have hp1 : p.1 - c = R • eu := by rw [heu_def, smul_inv_smul₀ hR.ne']
      have hz1 : z.1 - c = R • ez := by rw [hez_def, smul_inv_smul₀ hR.ne']
      rw [hp1, hz1, InnerProductGeometry.angle_smul_left_of_pos _ _ hR,
        InnerProductGeometry.angle_smul_right_of_pos _ _ hR]
    have hzq : sphericalDist c R z q = R * β := by
      rw [sphericalDist, hβ_def]
      congr 1
      have hz1 : z.1 - c = R • ez := by rw [hez_def, smul_inv_smul₀ hR.ne']
      have hq1 : q.1 - c = R • ev := by rw [hev_def, smul_inv_smul₀ hR.ne']
      rw [hz1, hq1, InnerProductGeometry.angle_smul_left_of_pos _ _ hR,
        InnerProductGeometry.angle_smul_right_of_pos _ _ hR]
    have hpq : sphericalDist c R p q = R * θ := by
      rw [sphericalDist, ← hang_eu_ev]
      congr 1
      have hp1 : p.1 - c = R • eu := by rw [heu_def, smul_inv_smul₀ hR.ne']
      have hq1 : q.1 - c = R • ev := by rw [hev_def, smul_inv_smul₀ hR.ne']
      rw [hp1, hq1, InnerProductGeometry.angle_smul_left_of_pos _ _ hR,
        InnerProductGeometry.angle_smul_right_of_pos _ _ hR]
    have hsum_ang : α + β = θ := by
      have h := hz_arc
      change sphericalDist c R p z + sphericalDist c R z q = sphericalDist c R p q at h
      rw [hpz, hzq, hpq, ← mul_add] at h
      exact mul_left_cancel₀ hR.ne' h
    have hα0 : 0 ≤ α := hα_def ▸ InnerProductGeometry.angle_nonneg _ _
    have hβ0 : 0 ≤ β := hβ_def ▸ InnerProductGeometry.angle_nonneg _ _
    have hβ_eq : β = θ - α := by linarith
    -- Orthogonal decomposition `ez = x₁ • eu + x₂ • nv + w_perp` forces `x₂ = sin α`, `w_perp = 0`.
    let x₁ : ℝ := ⟪eu, ez⟫
    let x₂ : ℝ := ⟪nv, ez⟫
    obtain ⟨w_perp, hw_perp_def⟩ : ∃ wp : Euc N, wp = ez - x₁ • eu - x₂ • nv := ⟨_, rfl⟩
    have hx₁_cos : x₁ = Real.cos α := by
      dsimp only [x₁]
      rw [InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one heu_norm hez_norm, ← hα_def]
    have horth_eu : ⟪eu, w_perp⟫ = 0 := by
      rw [hw_perp_def]
      simp only [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        heu_norm, horth]
      dsimp [x₁]; ring
    have horth_nv : ⟪nv, w_perp⟫ = 0 := by
      rw [hw_perp_def]
      simp only [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        hnv_norm, real_inner_comm eu nv, horth]
      dsimp [x₂]; ring
    have hinner_ez_ev : ⟪ez, ev⟫ = x₁ * Real.cos θ + x₂ * Real.sin θ := by
      have hez_split : ez = x₁ • eu + x₂ • nv + w_perp := by rw [hw_perp_def]; abel
      rw [hez_split, hev_decomp, inner_add_left, inner_add_left, inner_add_right,
        inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, inner_smul_right, inner_smul_right,
        inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, heu_norm, hnv_norm,
        horth, real_inner_comm eu nv, horth, real_inner_comm eu w_perp, horth_eu,
        real_inner_comm nv w_perp, horth_nv]
      ring
    have hcos_β : ⟪ez, ev⟫ = Real.cos (θ - α) := by
      rw [InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hez_norm hev_norm,
        ← hβ_def, hβ_eq]
    have hx₂_sin : x₂ = Real.sin α := by
      have h1 : x₁ * Real.cos θ + x₂ * Real.sin θ =
          Real.cos α * Real.cos θ + Real.sin α * Real.sin θ := by
        rw [← hinner_ez_ev, hcos_β, Real.cos_sub, mul_comm (Real.cos θ),
          mul_comm (Real.sin θ)]
      rw [hx₁_cos] at h1
      have hmul : (x₂ - Real.sin α) * Real.sin θ = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hsinθ.ne')
    have hw_perp_zero : w_perp = 0 := by
      have hez_split : ez = (x₁ • eu + x₂ • nv) + w_perp := by rw [hw_perp_def]; abel
      have horth_sum : ⟪x₁ • eu + x₂ • nv, w_perp⟫ = 0 := by
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, horth_eu, horth_nv]
        ring
      have hnorm_sum_sq : ‖x₁ • eu + x₂ • nv‖ ^ 2 = 1 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          heu_norm, hnv_norm, mul_one, mul_one, sq_abs, sq_abs,
          real_inner_smul_left, inner_smul_right, horth, hx₁_cos, hx₂_sin]
        linarith [Real.sin_sq_add_cos_sq α]
      have hpyth : ‖ez‖ ^ 2 = ‖x₁ • eu + x₂ • nv‖ ^ 2 + ‖w_perp‖ ^ 2 := by
        rw [hez_split, norm_add_sq_real, horth_sum]
        ring
      rw [hez_norm, one_pow, hnorm_sum_sq] at hpyth
      have hw0 : ‖w_perp‖ = 0 := sq_eq_zero_iff.mp (by linarith)
      exact norm_eq_zero.mp hw0
    have hez_lin : ez = (Real.sin (θ - α) / Real.sin θ) • eu +
        (Real.sin α / Real.sin θ) • ev := by
      have hez_base : ez = Real.cos α • eu + Real.sin α • nv := by
        have hzero : ez - x₁ • eu - x₂ • nv = 0 := hw_perp_def ▸ hw_perp_zero
        rw [hx₁_cos, hx₂_sin] at hzero
        calc ez = (ez - Real.cos α • eu - Real.sin α • nv) +
              (Real.cos α • eu + Real.sin α • nv) := by abel
          _ = Real.cos α • eu + Real.sin α • nv := by rw [hzero, zero_add]
      rw [hez_base, hev_decomp, Real.sin_sub]
      have hs_ne : Real.sin θ ≠ 0 := hsinθ.ne'
      match_scalars
      · field_simp; ring
      · field_simp
    -- Express `ez` as a positive multiple of `(1 - t) • (u.1 - c) + t • (v.1 - c)`.
    let c₁ : ℝ := (Real.sin (θ - α) / Real.sin θ) * ‖u.1 - c‖⁻¹
    let c₂ : ℝ := (Real.sin α / Real.sin θ) * ‖v.1 - c‖⁻¹
    have hsin_diff : 0 ≤ Real.sin (θ - α) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hθ_mem.2])
    have hsin_α : 0 ≤ Real.sin α := hα_def ▸ InnerProductGeometry.sin_angle_nonneg _ _
    have hc₁ : 0 ≤ c₁ := by positivity
    have hc₂ : 0 ≤ c₂ := by positivity
    have hez_uv : ez = c₁ • (u.1 - c) + c₂ • (v.1 - c) := by
      rw [hez_lin, heu_eq, hev_eq, smul_smul, smul_smul]
    have hsum_pos : 0 < c₁ + c₂ := by
      by_contra hle
      push Not at hle
      have h10 : c₁ = 0 := le_antisymm (by linarith) hc₁
      have h20 : c₂ = 0 := le_antisymm (by linarith) hc₂
      rw [h10, h20, zero_smul, zero_smul, add_zero] at hez_uv
      rw [hez_uv, norm_zero] at hez_norm
      exact zero_ne_one hez_norm
    let x : Euc N := (c₁ / (c₁ + c₂)) • u.1 + (c₂ / (c₁ + c₂)) • v.1
    have hx_seg : x ∈ segment ℝ u.1 v.1 :=
      ⟨c₁ / (c₁ + c₂), c₂ / (c₁ + c₂), div_nonneg hc₁ hsum_pos.le,
        div_nonneg hc₂ hsum_pos.le, by field_simp [hsum_pos.ne'], rfl⟩
    refine ⟨x, hx_seg, ?_⟩
    have hx_sub : x - c = (c₁ + c₂)⁻¹ • ez := by
      have hc_comb : c = (c₁ / (c₁ + c₂)) • c + (c₂ / (c₁ + c₂)) • c := by
        rw [← add_smul, ← add_div, div_self hsum_pos.ne', one_smul]
      dsimp only [x]
      conv_lhs => rw [hc_comb]
      rw [hez_uv]
      simp only [div_eq_inv_mul, smul_add, smul_smul, smul_sub]
      abel
    have hx_norm : ‖x - c‖ = (c₁ + c₂)⁻¹ := by
      rw [hx_sub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsum_pos, hez_norm, mul_one]
    rw [radialProj, hx_norm, hx_sub, smul_smul]
    have hcoef : R / (c₁ + c₂)⁻¹ * (c₁ + c₂)⁻¹ = R := by
      field_simp [hsum_pos.ne']
    rw [hcoef, hez_def]
    simp [smul_inv_smul₀ hR.ne']

/-- Distinct projected edges on `Metric.sphere c R` (`2 ≤ N`) intersect at most at the radial
projection of a shared endpoint vertex. -/
theorem projected_edges_inter_subset_shared_vertices {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N)
    {c : Euc N} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R)
    {u₁ v₁ u₂ v₂ : P.Vertex} (hadj₁ : P.oneSkeleton.Adj u₁ v₁)
    (hadj₂ : P.oneSkeleton.Adj u₂ v₂)
    (hne : s(u₁, v₁) ≠ s(u₂, v₂)) :
    (radialProj c R '' segment ℝ u₁.1 v₁.1) ∩ (radialProj c R '' segment ℝ u₂.1 v₂.1) ⊆
      radialProj c R '' (({u₁.1, v₁.1} : Set (Euc N)) ∩ {u₂.1, v₂.1}) := by
  rintro z ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx₂_eq⟩⟩
  have hfr₁ := P.edge_subset_frontier hN hadj₁ hx₁
  have hfr₂ := P.edge_subset_frontier hN hadj₂ hx₂
  have hx_eq : x₁ = x₂ := radialProj_injOn_frontier P hc hR hfr₁ hfr₂ hx₂_eq.symm
  subst hx_eq
  have hexp_inter : IsExposed ℝ P.carrier (segment ℝ u₁.1 v₁.1 ∩ segment ℝ u₂.1 v₂.1) :=
    hadj₁.2.inter hadj₂.2
  have hmem_inter : x₁ ∈ segment ℝ u₁.1 v₁.1 ∩ segment ℝ u₂.1 v₂.1 := ⟨hx₁, hx₂⟩
  have hv_inter : P.vertices ∩ (segment ℝ u₁.1 v₁.1 ∩ segment ℝ u₂.1 v₂.1) =
      ({u₁.1, v₁.1} : Set (Euc N)) ∩ {u₂.1, v₂.1} := by
    calc P.vertices ∩ (segment ℝ u₁.1 v₁.1 ∩ segment ℝ u₂.1 v₂.1)
        = (P.vertices ∩ segment ℝ u₁.1 v₁.1) ∩ (P.vertices ∩ segment ℝ u₂.1 v₂.1) := by
          ext; simp only [Set.mem_inter_iff]; tauto
      _ = ({u₁.1, v₁.1} : Set (Euc N)) ∩ {u₂.1, v₂.1} := by
          rw [P.vertices_inter_edge hadj₁, P.vertices_inter_edge hadj₂]
  -- `{u₁, v₁} ≠ {u₂, v₂}` implies `({u₁.1, v₁.1} ∩ {u₂.1, v₂.1}).Subsingleton`.
  have hsub : (({u₁.1, v₁.1} : Set (Euc N)) ∩ {u₂.1, v₂.1}).Subsingleton := by
    intro a ha b hb
    by_contra hab
    -- Two distinct elements in `{u₁.1, v₁.1} ∩ {u₂.1, v₂.1}` force `{u₁, v₁} = {u₂, v₂}`!
    have ha1 : a = u₁.1 ∨ a = v₁.1 := ha.1
    have hb1 : b = u₁.1 ∨ b = v₁.1 := hb.1
    have hu₁v₁ : ({u₁.1, v₁.1} : Set (Euc N)) ⊆ {u₂.1, v₂.1} := by
      rcases ha1 with rfl | rfl <;> rcases hb1 with rfl | rfl
      · exact (hab rfl).elim
      · intro w hw; rcases hw with rfl | rfl; exacts [ha.2, hb.2]
      · intro w hw; rcases hw with rfl | rfl; exacts [hb.2, ha.2]
      · exact (hab rfl).elim
    have hu₁_in := hu₁v₁ (Or.inl rfl)
    have hv₁_in := hu₁v₁ (Or.inr rfl)
    apply hne
    rw [Sym2.eq_iff]
    rcases hu₁_in with hu₁_eq | hu₁_eq <;> rcases hv₁_in with hv₁_eq | hv₁_eq
    · exact (hadj₁.1 (Subtype.ext (hu₁_eq.trans hv₁_eq.symm))).elim
    · exact Or.inl ⟨Subtype.ext hu₁_eq, Subtype.ext hv₁_eq⟩
    · exact Or.inr ⟨Subtype.ext hu₁_eq, Subtype.ext hv₁_eq⟩
    · exact (hadj₁.1 (Subtype.ext (hu₁_eq.trans hv₁_eq.symm))).elim
  rw [P.exposed_eq_convexHull_vertices hexp_inter, hv_inter] at hmem_inter
  rcases (({u₁.1, v₁.1} : Set (Euc N)) ∩ {u₂.1, v₂.1}).eq_empty_or_nonempty with hemp | ⟨w, hw⟩
  · rw [hemp, convexHull_empty] at hmem_inter
    exact hmem_inter.elim
  · have hsing : (({u₁.1, v₁.1} : Set (Euc N)) ∩ {u₂.1, v₂.1}) = {w} :=
      hsub.eq_singleton_of_mem hw
    rw [hsing, convexHull_singleton, mem_singleton_iff] at hmem_inter
    exact ⟨w, hw, hmem_inter ▸ rfl⟩

/-- Geometric carrier of the $1$-skeleton $G(P) \subseteq \partial P \subset \mathbb{R}^N$: the
union of all vertices and closed edge segments of `P`. -/
def ConvexPolytope.skeletonSet {N : ℕ} (P : ConvexPolytope N) : Set (Euc N) :=
  P.vertices ∪ ⋃ (u : P.Vertex) (v : P.Vertex) (_ : P.oneSkeleton.Adj u v), segment ℝ u.1 v.1

theorem ConvexPolytope.vertex_mem_skeletonSet {N : ℕ} (P : ConvexPolytope N) (v : P.Vertex) :
    v.1 ∈ P.skeletonSet :=
  Or.inl v.2

theorem ConvexPolytope.edge_subset_skeletonSet {N : ℕ} (P : ConvexPolytope N)
    {u v : P.Vertex} (hadj : P.oneSkeleton.Adj u v) :
    segment ℝ u.1 v.1 ⊆ P.skeletonSet := fun _ hx ↦
  Or.inr (Set.mem_iUnion.mpr ⟨u, Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨hadj, hx⟩⟩⟩)

theorem ConvexPolytope.skeletonSet_subset_frontier {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N) :
    P.skeletonSet ⊆ frontier P.carrier := by
  rintro x (hxV | hxE)
  · exact P.vertex_mem_frontier (by omega) ⟨x, hxV⟩
  · obtain ⟨u, hxE⟩ := Set.mem_iUnion.mp hxE
    obtain ⟨v, hxE⟩ := Set.mem_iUnion.mp hxE
    obtain ⟨hadj, hxseg⟩ := Set.mem_iUnion.mp hxE
    exact P.edge_subset_frontier hN hadj hxseg

theorem ConvexPolytope.isCompact_skeletonSet {N : ℕ} (P : ConvexPolytope N) :
    IsCompact P.skeletonSet := by
  refine (P.finite_vertices.isCompact).union ?_
  refine isCompact_iUnion fun u ↦ isCompact_iUnion fun v ↦ ?_
  by_cases hadj : P.oneSkeleton.Adj u v
  · have hseg : IsCompact (segment ℝ u.1 v.1) := by
      rw [← convexHull_pair]
      exact (Set.Finite.insert u.1 (Set.finite_singleton v.1)).isCompact_convexHull ℝ
    simpa [hadj] using hseg
  · simp [hadj]

/-- Over `ℝ`, no finite family of proper linear subspaces can cover a vector space. -/
private theorem exists_notMem_submodules {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (W : ι → Submodule ℝ E) (hproper : ∀ i ∈ s, W i ≠ ⊤) :
    ∃ y : E, ∀ i ∈ s, y ∉ W i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a t ha ih =>
    obtain ⟨v, hv⟩ := ih (fun i hi ↦ hproper i (Finset.mem_insert_of_mem hi))
    by_cases hva : v ∈ W a
    · have hWa := hproper a (Finset.mem_insert_self a t)
      obtain ⟨w, hwa⟩ : ∃ w : E, w ∉ W a := by
        by_contra hall
        push Not at hall
        exact hWa (top_unique fun x _ ↦ hall x)
      -- Along `r ↦ v + r • w`, `W a` is hit only at `r = 0` and each `W i` (`i ∈ t`) at ≤ 1 pt.
      have hsub_t (i : ι) (hi : i ∈ t) : {r : ℝ | v + r • w ∈ W i}.Subsingleton := by
        intro r₁ hr₁ r₂ hr₂
        by_contra hne
        have hdiff : (r₁ - r₂) • w ∈ W i := by
          have := (W i).sub_mem hr₁ hr₂
          rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
        have hw_in : w ∈ W i := (Submodule.smul_mem_iff (W i) (sub_ne_zero.mpr hne)).mp hdiff
        have hv_in : v ∈ W i := by
          have := (W i).sub_mem hr₁ ((W i).smul_mem r₁ hw_in)
          simpa using this
        exact hv i hi hv_in
      let Bad : Set ℝ := insert 0 (⋃ i ∈ t, {r : ℝ | v + r • w ∈ W i})
      have hBad_fin : Bad.Finite :=
        (t.finite_toSet.biUnion fun i hi ↦ (hsub_t i hi).finite).insert 0
      obtain ⟨r₀, hr₀⟩ := (Set.infinite_univ.sdiff hBad_fin).nonempty
      have hr₀_not : r₀ ∉ Bad := hr₀.2
      refine ⟨v + r₀ • w, fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hit
      · intro hmem
        have hr0_ne : r₀ ≠ 0 := fun h0 ↦ hr₀_not (Or.inl h0)
        have hsmul : r₀ • w ∈ W i := by
          have := (W i).sub_mem hmem hva
          simpa using this
        exact hwa ((Submodule.smul_mem_iff (W i) hr0_ne).mp hsmul)
      · intro hmem
        exact hr₀_not (Or.inr (Set.mem_iUnion₂.mpr ⟨i, hit, hmem⟩))
    · exact ⟨v, fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hit
        · exact hva
        · exact hv i hit⟩

/-- **Pole Existence (`3 ≤ N`)**: for `3 ≤ N`, `c ∈ interior P.carrier`, and `0 < R`, the
complement `Metric.sphere c R \ (radialProj c R '' P.skeletonSet)` is nonempty. -/
theorem exists_pole_notMem_projectedSkeleton {N : ℕ} (P : ConvexPolytope N) (hN : 3 ≤ N)
    {c : Euc N} (_hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R) :
    ∃ p_N : Metric.sphere c R, (p_N : Euc N) ∉ radialProj c R '' P.skeletonSet := by
  classical
  -- Every point in `radialProj c R '' P.skeletonSet -ᵥ {c}` lies in `span {u - c, v - c}`
  -- for some pair `(u, v) : P.Vertex × P.Vertex`, each of dimension `≤ 2 < 3 ≤ N`.
  let idx := Option (P.Vertex × P.Vertex)
  let W : idx → Submodule ℝ (Euc N)
    | none => ⊥
    | some (u, v) => Submodule.span ℝ ({u.1 - c, v.1 - c} : Set (Euc N))
  have hproper (k : idx) (_ : k ∈ (Finset.univ : Finset idx)) : W k ≠ ⊤ := by
    intro htop
    have hdim_top : Module.finrank ℝ (W k) = N := by
      rw [htop, finrank_top, finrank_euclideanSpace_fin]
    rcases k with _ | ⟨u, v⟩
    · simp [W] at hdim_top; omega
    · have hle2 : Module.finrank ℝ (W (some (u, v))) ≤ 2 := by
        let S : Finset (Euc N) := {u.1 - c, v.1 - c}
        have hle_span : W (some (u, v)) ≤ Submodule.span ℝ (S : Set (Euc N)) := by
          dsimp [W]
          exact Submodule.span_mono (by simp [S])
        exact (Submodule.finrank_mono hle_span).trans
          ((finrank_span_le_card (S : Set (Euc N))).trans (by
            rw [Finset.toFinset_coe]
            exact (Finset.card_insert_le _ _).trans (by simp)))
      omega
  obtain ⟨y, hy⟩ := exists_notMem_submodules Finset.univ W hproper
  have hy_ne : y ≠ 0 := by
    have := hy none (Finset.mem_univ none)
    simpa [W] using this
  have hy_norm : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  let p_val : Euc N := c + (R / ‖y‖) • y
  have hp_mem : p_val ∈ Metric.sphere c R := by
    rw [Metric.mem_sphere, dist_eq_norm]
    simp only [p_val, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hR hy_norm), div_mul_cancel₀ _ hy_norm.ne']
  refine ⟨⟨p_val, hp_mem⟩, ?_⟩
  rintro ⟨x, hx_skel, hx_eq⟩
  have hscale_ne : R / ‖y‖ ≠ 0 := (div_pos hR hy_norm).ne'
  have hx_sub : (R / ‖y‖) • y = (R / ‖x - c‖) • (x - c) := by
    have := congrArg (· - c) hx_eq
    simpa [p_val, radialProj_sub_center] using this.symm
  -- Find `(u, v)` such that `x - c ∈ span {u.1 - c, v.1 - c}`.
  have hx_in_pair : ∃ u v : P.Vertex, x - c ∈ W (some (u, v)) := by
    rcases hx_skel with hxV | hxE
    · refine ⟨⟨x, hxV⟩, ⟨x, hxV⟩, ?_⟩
      dsimp [W]
      exact Submodule.subset_span (Or.inl rfl)
    · obtain ⟨u, hxE⟩ := Set.mem_iUnion.mp hxE
      obtain ⟨v, hxE⟩ := Set.mem_iUnion.mp hxE
      obtain ⟨_, a, b, _, _, hab, rfl⟩ := Set.mem_iUnion.mp hxE
      refine ⟨u, v, ?_⟩
      have hsub : (a • u.1 + b • v.1) - c = a • (u.1 - c) + b • (v.1 - c) := by
        have hc1 : c = a • c + b • c := by rw [← add_smul, hab, one_smul]
        conv_lhs => rw [hc1]
        simp only [smul_sub]
        abel
      rw [hsub]
      exact (W (some (u, v))).add_mem
        ((W (some (u, v))).smul_mem a (Submodule.subset_span (Or.inl rfl)))
        ((W (some (u, v))).smul_mem b (Submodule.subset_span (Or.inr (mem_singleton _))))
  obtain ⟨u, v, hxu⟩ := hx_in_pair
  have hy_in : y ∈ W (some (u, v)) :=
    (Submodule.smul_mem_iff (W (some (u, v))) hscale_ne).mp
      (hx_sub ▸ (W (some (u, v))).smul_mem (R / ‖x - c‖) hxu)
  exact hy (some (u, v)) (Finset.mem_univ _) hy_in

/-- Chosen interior center of `P` used by `schlegelEmbedding`. -/
def schlegelCenter {N : ℕ} (P : ConvexPolytope N) : Euc N :=
  P.interior_nonempty.some

theorem schlegelCenter_mem_interior {N : ℕ} (P : ConvexPolytope N) :
    schlegelCenter P ∈ interior P.carrier :=
  P.interior_nonempty.some_mem

/-- Unit-sphere radial projection `x ↦ ‖x - c‖⁻¹ • (x - c)` centered at `c`. -/
def unitRadialProj {N : ℕ} (c x : Euc N) : Euc N :=
  ‖x - c‖⁻¹ • (x - c)

theorem unitRadialProj_mem_sphere {N : ℕ} {c x : Euc N} (hxc : x ≠ c) :
    unitRadialProj c x ∈ Metric.sphere (0 : Euc N) 1 := by
  have hp : 0 < ‖x - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxc)
  rw [Metric.mem_sphere, dist_zero_right, unitRadialProj, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_norm, inv_mul_cancel₀ hp.ne']

theorem unitRadialProj_eq_radialProj_sub {N : ℕ} (c x : Euc N) :
    unitRadialProj c x = radialProj c 1 x - c := by
  simp [unitRadialProj, radialProj_sub_center, one_div]

/-- Chosen north pole `p_N ∈ S^{N-1}(0, 1)` avoiding the unit-sphere radial projection of
`P.skeletonSet` when `3 ≤ N`. -/
def schlegelPole {N : ℕ} (P : ConvexPolytope N) (hN : 3 ≤ N) :
    Metric.sphere (0 : Euc N) 1 := by
  let p_c := (exists_pole_notMem_projectedSkeleton P hN
    (schlegelCenter_mem_interior P) one_pos).choose
  refine ⟨p_c.1 - schlegelCenter P, ?_⟩
  rw [Metric.mem_sphere, dist_zero_right]
  simpa [dist_eq_norm] using Metric.mem_sphere.mp p_c.2

theorem schlegelPole_notMem_unitProjectedSkeleton {N : ℕ} (P : ConvexPolytope N) (hN : 3 ≤ N) :
    (schlegelPole P hN : Euc N) ∉ unitRadialProj (schlegelCenter P) '' P.skeletonSet := by
  have hp_spec := (exists_pole_notMem_projectedSkeleton P hN
    (schlegelCenter_mem_interior P) one_pos).choose_spec
  rintro ⟨x, hx_skel, hx_eq⟩
  apply hp_spec
  refine ⟨x, hx_skel, ?_⟩
  rw [unitRadialProj_eq_radialProj_sub] at hx_eq
  exact sub_left_inj.mp hx_eq

/-- **Schlegel Embedding (`schlegelEmbedding`)**: for `3 ≤ N`, the composition of radial projection
from `schlegelCenter P ∈ interior P.carrier` onto `S^{N-1}(0, 1)` with stereographic projection
from `schlegelPole P hN ∉ G'`, embedding `P.skeletonSet` into `Euc (N - 1)`. -/
def schlegelEmbedding {N : ℕ} (P : ConvexPolytope N) (hN : 3 ≤ N)
    (x : P.skeletonSet) : Euc (N - 1) :=
  have : Fact (Module.finrank ℝ (Euc N) = (N - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  let u : Metric.sphere (0 : Euc N) 1 :=
    ⟨unitRadialProj (schlegelCenter P) x.1,
      unitRadialProj_mem_sphere (frontier_ne_center (schlegelCenter_mem_interior P)
        (P.skeletonSet_subset_frontier (by omega) x.2))⟩
  stereographic' (N - 1) (schlegelPole P hN) u

theorem continuous_schlegelEmbedding {N : ℕ} (P : ConvexPolytope N) (hN : 3 ≤ N) :
    Continuous (schlegelEmbedding P hN) := by
  have : Fact (Module.finrank ℝ (Euc N) = (N - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  let φs := stereographic' (N - 1) (schlegelPole P hN)
  let ρ : P.skeletonSet → Metric.sphere (0 : Euc N) 1 := fun x ↦
    ⟨unitRadialProj (schlegelCenter P) x.1,
      unitRadialProj_mem_sphere (frontier_ne_center (schlegelCenter_mem_interior P)
        (P.skeletonSet_subset_frontier (by omega) x.2))⟩
  have hρ_cont : Continuous ρ := by
    refine Continuous.subtype_mk ?_ _
    unfold unitRadialProj
    have hne : ∀ x : P.skeletonSet, ‖x.1 - schlegelCenter P‖ ≠ 0 := fun x ↦
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (frontier_ne_center (schlegelCenter_mem_interior P)
        (P.skeletonSet_subset_frontier (by omega) x.2)))
    fun_prop (disch := exact hne)
  have hmaps : ∀ x : P.skeletonSet, ρ x ∈ φs.source := by
    intro x
    rw [stereographic'_source (n := N - 1)]
    intro heq
    apply schlegelPole_notMem_unitProjectedSkeleton P hN
    exact ⟨x.1, x.2, congrArg Subtype.val heq⟩
  exact φs.continuousOn.comp_continuous hρ_cont hmaps

theorem injective_schlegelEmbedding {N : ℕ} (P : ConvexPolytope N) (hN : 3 ≤ N) :
    Function.Injective (schlegelEmbedding P hN) := by
  have : Fact (Module.finrank ℝ (Euc N) = (N - 1) + 1) :=
    ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
  let φs := stereographic' (N - 1) (schlegelPole P hN)
  intro x y hxy
  let ux : Metric.sphere (0 : Euc N) 1 :=
    ⟨unitRadialProj (schlegelCenter P) x.1,
      unitRadialProj_mem_sphere (frontier_ne_center (schlegelCenter_mem_interior P)
        (P.skeletonSet_subset_frontier (by omega) x.2))⟩
  let uy : Metric.sphere (0 : Euc N) 1 :=
    ⟨unitRadialProj (schlegelCenter P) y.1,
      unitRadialProj_mem_sphere (frontier_ne_center (schlegelCenter_mem_interior P)
        (P.skeletonSet_subset_frontier (by omega) y.2))⟩
  have hux_src : ux ∈ φs.source := by
    rw [stereographic'_source (n := N - 1)]
    intro heq
    exact schlegelPole_notMem_unitProjectedSkeleton P hN ⟨x.1, x.2, congrArg Subtype.val heq⟩
  have huy_src : uy ∈ φs.source := by
    rw [stereographic'_source (n := N - 1)]
    intro heq
    exact schlegelPole_notMem_unitProjectedSkeleton P hN ⟨y.1, y.2, congrArg Subtype.val heq⟩
  have hu_eq : ux = uy := φs.injOn hux_src huy_src hxy
  have hrad_eq : radialProj (schlegelCenter P) 1 x.1 = radialProj (schlegelCenter P) 1 y.1 := by
    have hval : unitRadialProj (schlegelCenter P) x.1 =
        unitRadialProj (schlegelCenter P) y.1 := congrArg Subtype.val hu_eq
    rw [unitRadialProj_eq_radialProj_sub, unitRadialProj_eq_radialProj_sub] at hval
    exact sub_left_inj.mp hval
  exact Subtype.ext (radialProj_injOn_frontier P (schlegelCenter_mem_interior P) one_pos
    (P.skeletonSet_subset_frontier (by omega) x.2)
    (P.skeletonSet_subset_frontier (by omega) y.2) hrad_eq)

/-- Because `P.skeletonSet` is compact and `Euc (N - 1)` is Hausdorff, `schlegelEmbedding` is a
closed topological embedding (`IsClosedEmbedding`). -/
theorem isClosedEmbedding_schlegelEmbedding {N : ℕ} (P : ConvexPolytope N) (hN : 3 ≤ N) :
    Topology.IsClosedEmbedding (schlegelEmbedding P hN) := by
  have : CompactSpace P.skeletonSet := isCompact_iff_compactSpace.mp P.isCompact_skeletonSet
  exact (continuous_schlegelEmbedding P hN).isClosedEmbedding (injective_schlegelEmbedding P hN)

/-- Injective vertex embedding `P.Vertex ↪ Euc (N - 1)` induced by `schlegelEmbedding`. -/
def schlegelVertexEmbedding {N : ℕ} (P : ConvexPolytope N) (hN : 3 ≤ N) :
    P.Vertex ↪ Euc (N - 1) where
  toFun v := schlegelEmbedding P hN ⟨v.1, P.vertex_mem_skeletonSet v⟩
  inj' u v huv := by
    have h1 : u.1 = v.1 :=
      congrArg (Subtype.val : P.skeletonSet → Euc N) (injective_schlegelEmbedding P hN huv)
    exact Subtype.ext h1

/-- Image in `Euc (N - 1)` of an edge `segment ℝ u.1 v.1` under `schlegelEmbedding`. -/
def schlegelEdgeSet {N : ℕ} (P : ConvexPolytope N) (hN : 3 ≤ N)
    {u v : P.Vertex} (_hadj : P.oneSkeleton.Adj u v) : Set (Euc (N - 1)) :=
  schlegelEmbedding P hN '' {x : P.skeletonSet | x.1 ∈ segment ℝ u.1 v.1}

/-- **Lemma (`lem_G_hyperplane_embedding`)**: for every convex $N$-polytope `P` with `3 ≤ N`,
`schlegelEmbedding P hN` is a closed topological embedding of `P.skeletonSet` into `Euc (N - 1)`
such that any two distinct edges (`s(u₁, v₁) ≠ s(u₂, v₂)`) have non-crossing images
in `Euc (N - 1)` meeting at most at the image of a shared vertex. -/
theorem lem_G_hyperplane_embedding {N : ℕ} (P : ConvexPolytope N) (hN : 3 ≤ N) :
    Topology.IsClosedEmbedding (schlegelEmbedding P hN) ∧
      ∀ ⦃u₁ v₁ u₂ v₂ : P.Vertex⦄
        (hadj₁ : P.oneSkeleton.Adj u₁ v₁) (hadj₂ : P.oneSkeleton.Adj u₂ v₂),
        s(u₁, v₁) ≠ s(u₂, v₂) →
        schlegelEdgeSet P hN hadj₁ ∩ schlegelEdgeSet P hN hadj₂ ⊆
          (schlegelVertexEmbedding P hN '' ({u₁, v₁} : Set P.Vertex)) ∩
            (schlegelVertexEmbedding P hN '' ({u₂, v₂} : Set P.Vertex)) := by
  refine ⟨isClosedEmbedding_schlegelEmbedding P hN, ?_⟩
  rintro u₁ v₁ u₂ v₂ hadj₁ hadj₂ hne z ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx₂_eq⟩⟩
  have hxeq : x₁ = x₂ := injective_schlegelEmbedding P hN hx₂_eq.symm
  subst hxeq
  let c := schlegelCenter P
  have hc := schlegelCenter_mem_interior P
  have hproj_mem : radialProj c 1 x₁.1 ∈
      (radialProj c 1 '' segment ℝ u₁.1 v₁.1) ∩ (radialProj c 1 '' segment ℝ u₂.1 v₂.1) :=
    ⟨⟨x₁.1, hx₁, rfl⟩, ⟨x₁.1, hx₂, rfl⟩⟩
  obtain ⟨w, ⟨hw₁, hw₂⟩, hw_proj⟩ :=
    projected_edges_inter_subset_shared_vertices P (by omega) hc one_pos hadj₁ hadj₂ hne hproj_mem
  have hw_fr : w ∈ frontier P.carrier := by
    rcases hw₁ with rfl | rfl
    · exact P.vertex_mem_frontier (by omega) u₁
    · exact P.vertex_mem_frontier (by omega) v₁
  have hx₁_eq_w : x₁.1 = w :=
    radialProj_injOn_frontier P hc one_pos
      (P.skeletonSet_subset_frontier (by omega) x₁.2) hw_fr hw_proj.symm
  constructor
  · rcases hw₁ with hw_u₁ | hw_v₁
    · refine ⟨u₁, Or.inl rfl, ?_⟩
      change schlegelEmbedding P hN ⟨u₁.1, _⟩ = schlegelEmbedding P hN x₁
      congr 1; exact Subtype.ext (hx₁_eq_w.trans hw_u₁).symm
    · refine ⟨v₁, Or.inr rfl, ?_⟩
      change schlegelEmbedding P hN ⟨v₁.1, _⟩ = schlegelEmbedding P hN x₁
      congr 1; exact Subtype.ext (hx₁_eq_w.trans hw_v₁).symm
  · rcases hw₂ with hw_u₂ | hw_v₂
    · refine ⟨u₂, Or.inl rfl, ?_⟩
      change schlegelEmbedding P hN ⟨u₂.1, _⟩ = schlegelEmbedding P hN x₁
      congr 1; exact Subtype.ext (hx₁_eq_w.trans hw_u₂).symm
    · refine ⟨v₂, Or.inr rfl, ?_⟩
      change schlegelEmbedding P hN ⟨v₂.1, _⟩ = schlegelEmbedding P hN x₁
      congr 1; exact Subtype.ext (hx₁_eq_w.trans hw_v₂).symm

/-! ### 4. Shortest-Path Spherical Graph Metric $d_{G'}^{\mathrm{path}}$ & `lem_comb_vs_met_diam` -/

/-- Intrinsic spherical distance on $S^{N-1}(c, R)$ between the radial projections of two vertices
`u, v : P.Vertex`. -/
def vertexSphericalDist {N : ℕ} (P : ConvexPolytope N) (c : Euc N) (R : ℝ)
    (u v : P.Vertex) : ℝ :=
  R * InnerProductGeometry.angle (u.1 - c) (v.1 - c)

theorem vertexSphericalDist_eq_sphericalDist {N : ℕ} (P : ConvexPolytope N) (hN : 1 ≤ N)
    {c : Euc N} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R) (u v : P.Vertex) :
    vertexSphericalDist P c R u v =
      sphericalDist c R
        (radialBoundaryHomeomorph P hc hR ⟨u.1, P.vertex_mem_frontier hN u⟩)
        (radialBoundaryHomeomorph P hc hR ⟨v.1, P.vertex_mem_frontier hN v⟩) := by
  simp only [vertexSphericalDist, sphericalDist, coe_radialBoundaryHomeomorph_apply,
    radialProj_sub_center]
  have hu : 0 < R / ‖u.1 - c‖ := div_pos hR
    (norm_pos_iff.mpr (sub_ne_zero.mpr (frontier_ne_center hc (P.vertex_mem_frontier hN u))))
  have hv : 0 < R / ‖v.1 - c‖ := div_pos hR
    (norm_pos_iff.mpr (sub_ne_zero.mpr (frontier_ne_center hc (P.vertex_mem_frontier hN v))))
  rw [InnerProductGeometry.angle_smul_left_of_pos _ _ hu,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hv]

/-- Spherical length of a walk in `P.oneSkeleton`: sum of spherical edge lengths along the walk. -/
def sphericalWalkLen {N : ℕ} (P : ConvexPolytope N) (c : Euc N) (R : ℝ) :
    {u v : P.Vertex} → P.oneSkeleton.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, @SimpleGraph.Walk.cons _ _ _ b _ _ p =>
      vertexSphericalDist P c R u b + sphericalWalkLen P c R p

theorem sphericalWalkLen_nonneg {N : ℕ} (P : ConvexPolytope N) (c : Euc N) {R : ℝ}
    (hR : 0 ≤ R) {u v : P.Vertex} (w : P.oneSkeleton.Walk u v) :
    0 ≤ sphericalWalkLen P c R w := by
  induction w with
  | nil => exact le_rfl
  | cons _ _ ih =>
    exact add_nonneg (mul_nonneg hR (InnerProductGeometry.angle_nonneg _ _)) ih

theorem sphericalWalkLen_append {N : ℕ} (P : ConvexPolytope N) (c : Euc N) (R : ℝ)
    {u v z : P.Vertex} (w₁ : P.oneSkeleton.Walk u v) (w₂ : P.oneSkeleton.Walk v z) :
    sphericalWalkLen P c R (w₁.append w₂) =
      sphericalWalkLen P c R w₁ + sphericalWalkLen P c R w₂ := by
  induction w₁ with
  | nil => simp [sphericalWalkLen]
  | cons _ _ ih =>
    simp only [SimpleGraph.Walk.cons_append, sphericalWalkLen, ih]
    ring

@[simp]
theorem sphericalWalkLen_copy {N : ℕ} (P : ConvexPolytope N) (c : Euc N) (R : ℝ)
    {u v u' v' : P.Vertex} (w : P.oneSkeleton.Walk u v) (hu : u = u') (hv : v = v') :
    sphericalWalkLen P c R (w.copy hu hv) = sphericalWalkLen P c R w := by
  subst hu hv; rfl

theorem sphericalWalkLen_reverse {N : ℕ} (P : ConvexPolytope N) (c : Euc N) (R : ℝ)
    {u v : P.Vertex} (w : P.oneSkeleton.Walk u v) :
    sphericalWalkLen P c R w.reverse = sphericalWalkLen P c R w := by
  induction w with
  | nil => simp [sphericalWalkLen]
  | @cons a b d h p ih =>
    rw [SimpleGraph.Walk.reverse_cons, sphericalWalkLen_append]
    simp only [sphericalWalkLen, add_zero, ih, vertexSphericalDist,
      InnerProductGeometry.angle_comm]
    ring

/-- Bypassing cycles in a walk never increases its spherical length (`0 ≤ R`). -/
theorem sphericalWalkLen_bypass_le {N : ℕ} (P : ConvexPolytope N) (c : Euc N) {R : ℝ}
    (hR : 0 ≤ R) {u v : P.Vertex} (w : P.oneSkeleton.Walk u v) :
    sphericalWalkLen P c R w.bypass ≤ sphericalWalkLen P c R w := by
  induction w with
  | nil => exact le_rfl
  | @cons a b d ha p ih =>
    simp only [SimpleGraph.Walk.bypass]
    split_ifs with hs
    · have hdecomp := p.bypass.take_spec hs
      have hsum : sphericalWalkLen P c R p.bypass =
          sphericalWalkLen P c R (p.bypass.takeUntil a hs) +
            sphericalWalkLen P c R (p.bypass.dropUntil a hs) := by
        conv_lhs => rw [← hdecomp]
        exact sphericalWalkLen_append P c R _ _
      have h1 : 0 ≤ sphericalWalkLen P c R (p.bypass.takeUntil a hs) :=
        sphericalWalkLen_nonneg P c hR _
      have h2 : 0 ≤ vertexSphericalDist P c R a b :=
        mul_nonneg hR (InnerProductGeometry.angle_nonneg _ _)
      simp only [sphericalWalkLen]
      linarith
    · simp only [sphericalWalkLen]
      linarith

/-- Triangle inequality along walks: `d_S(u, v)` is at most the spherical length of any walk from
`u` to `v`. -/
theorem vertexSphericalDist_le_sphericalWalkLen {N : ℕ} (P : ConvexPolytope N) (c : Euc N)
    {R : ℝ} (hR : 0 ≤ R) {u v : P.Vertex}
    (hvert : ∀ q : P.Vertex, q.1 ≠ c) (w : P.oneSkeleton.Walk u v) :
    vertexSphericalDist P c R u v ≤ sphericalWalkLen P c R w := by
  induction w with
  | nil =>
    rename_i a
    simp only [sphericalWalkLen, vertexSphericalDist,
      InnerProductGeometry.angle_self (sub_ne_zero.mpr (hvert a)), mul_zero, le_rfl]
  | @cons a b d _ p ih =>
    simp only [sphericalWalkLen]
    calc vertexSphericalDist P c R a d
        ≤ vertexSphericalDist P c R a b + vertexSphericalDist P c R b d := by
          simp only [vertexSphericalDist, ← mul_add]
          exact mul_le_mul_of_nonneg_left
            (InnerProductGeometry.angle_le_angle_add_angle _ _ _) hR
      _ ≤ vertexSphericalDist P c R a b + sphericalWalkLen P c R p := by gcongr

/-- Lower bound on spherical walk length from a uniform edge-length lower bound `ℓ`. -/
theorem mul_length_le_sphericalWalkLen {N : ℕ} (P : ConvexPolytope N) (c : Euc N) (R : ℝ)
    {ℓ : ℝ} (hℓ : ∀ ⦃a b : P.Vertex⦄, P.oneSkeleton.Adj a b →
      ℓ ≤ vertexSphericalDist P c R a b)
    {u v : P.Vertex} (w : P.oneSkeleton.Walk u v) :
    ℓ * (w.length : ℝ) ≤ sphericalWalkLen P c R w := by
  induction w with
  | nil => simp [sphericalWalkLen]
  | @cons a b d hadj p ih =>
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one, sphericalWalkLen]
    linarith [hℓ hadj]

/-- Shortest-path spherical graph distance $d_{G'}^{\mathrm{path}}(u, v)$ on `P.Vertex`, defined
as the infimum (attained minimum!) of `sphericalWalkLen P c R` over walks in `P.oneSkeleton`. -/
def sphericalGraphPathDist {N : ℕ} (P : ConvexPolytope N) (c : Euc N) (R : ℝ)
    (u v : P.Vertex) : ℝ :=
  ⨅ w : P.oneSkeleton.Walk u v, sphericalWalkLen P c R w

/-- On a finite polytope, `sphericalGraphPathDist P c R u v` is attained by a simple path in
`P.oneSkeleton`. -/
theorem exists_isPath_sphericalWalkLen_eq {N : ℕ} (P : ConvexPolytope N) (c : Euc N)
    {R : ℝ} (hR : 0 ≤ R) (u v : P.Vertex) :
    ∃ w : P.oneSkeleton.Walk u v, w.IsPath ∧
      sphericalWalkLen P c R w = sphericalGraphPathDist P c R u v := by
  classical
  let ShortWalk := {p : P.oneSkeleton.Walk u v // p.length < Fintype.card P.Vertex}
  obtain ⟨w₀, hw₀_path, _⟩ := (P.oneSkeleton_connected u v).exists_path_of_dist
  have hne : (Finset.univ : Finset ShortWalk).Nonempty :=
    ⟨⟨w₀, hw₀_path.length_lt⟩, Finset.mem_univ _⟩
  obtain ⟨w_min, _, hw_min⟩ :=
    Finset.exists_min_image Finset.univ (fun p : ShortWalk ↦ sphericalWalkLen P c R p.1) hne
  let wb := w_min.1.bypass
  have hwb_path : wb.IsPath := w_min.1.bypass_isPath
  have hle_all (w : P.oneSkeleton.Walk u v) :
      sphericalWalkLen P c R wb ≤ sphericalWalkLen P c R w :=
    calc sphericalWalkLen P c R wb
        ≤ sphericalWalkLen P c R w_min.1 := sphericalWalkLen_bypass_le P c hR w_min.1
      _ ≤ sphericalWalkLen P c R w.bypass :=
          hw_min ⟨w.bypass, w.bypass_isPath.length_lt⟩ (Finset.mem_univ _)
      _ ≤ sphericalWalkLen P c R w := sphericalWalkLen_bypass_le P c hR w
  have hbnd : BddBelow (Set.range (sphericalWalkLen P c R : P.oneSkeleton.Walk u v → ℝ)) :=
    ⟨sphericalWalkLen P c R wb, by rintro _ ⟨w, rfl⟩; exact hle_all w⟩
  have : Nonempty (P.oneSkeleton.Walk u v) := ⟨wb⟩
  exact ⟨wb, hwb_path, le_antisymm (le_ciInf hle_all) (ciInf_le hbnd wb)⟩

theorem sphericalGraphPathDist_le_walk {N : ℕ} (P : ConvexPolytope N) (c : Euc N)
    {R : ℝ} (hR : 0 ≤ R) {u v : P.Vertex} (w : P.oneSkeleton.Walk u v) :
    sphericalGraphPathDist P c R u v ≤ sphericalWalkLen P c R w := by
  obtain ⟨wb, _, hwb⟩ := exists_isPath_sphericalWalkLen_eq P c hR u v
  have hbnd : BddBelow (Set.range (sphericalWalkLen P c R : P.oneSkeleton.Walk u v → ℝ)) :=
    ⟨0, by rintro _ ⟨p, rfl⟩; exact sphericalWalkLen_nonneg P c hR p⟩
  exact ciInf_le hbnd w

/-- `d_S ≤ d_{G'}^{\mathrm{path}}`: the restricted spherical distance on $S^{N-1}(c, R)$ is bounded
above by the shortest-path spherical graph distance. -/
theorem vertexSphericalDist_le_sphericalGraphPathDist {N : ℕ} (P : ConvexPolytope N)
    (hN : 1 ≤ N) {c : Euc N} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 ≤ R)
    (u v : P.Vertex) :
    vertexSphericalDist P c R u v ≤ sphericalGraphPathDist P c R u v := by
  obtain ⟨w, _, hw⟩ := exists_isPath_sphericalWalkLen_eq P c hR u v
  rw [← hw]
  exact vertexSphericalDist_le_sphericalWalkLen P c hR
    (fun q ↦ frontier_ne_center hc (P.vertex_mem_frontier hN q)) w

/-- Type synonym of `P.Vertex` equipped with the shortest-path spherical graph `MetricSpace`
structure $d_{G'}^{\mathrm{path}}$ (`2 ≤ N`, `c ∈ interior P.carrier`, `0 < R`). -/
def SphericalGraphVertex {N : ℕ} (P : ConvexPolytope N) (_hN : 2 ≤ N)
    {c : Euc N} (_hc : c ∈ interior P.carrier) {R : ℝ} (_hR : 0 < R) : Type :=
  P.Vertex

namespace SphericalGraphVertex

variable {N : ℕ} {P : ConvexPolytope N} {hN : 2 ≤ N} {c : Euc N}
  {hc : c ∈ interior P.carrier} {R : ℝ} {hR : 0 < R}

/-- Conversion to the underlying `P.Vertex`. -/
def toVertex (u : SphericalGraphVertex P hN hc hR) : P.Vertex := u

/-- Conversion from `P.Vertex` into `SphericalGraphVertex`. -/
def ofVertex (u : P.Vertex) : SphericalGraphVertex P hN hc hR := u

instance instFintype : Fintype (SphericalGraphVertex P hN hc hR) :=
  ConvexPolytope.instFintypeVertex P

instance instDecidableEq : DecidableEq (SphericalGraphVertex P hN hc hR) :=
  ConvexPolytope.instDecidableEqVertex P

instance instNonempty : Nonempty (SphericalGraphVertex P hN hc hR) :=
  ConvexPolytope.instNonemptyVertex P

end SphericalGraphVertex

/-- Explicit `MetricSpace` structure on `SphericalGraphVertex P hN hc hR` with distance
`sphericalGraphPathDist P c R`. -/
@[instance_reducible]
def sphericalGraphPathMetric {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N)
    {c : Euc N} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R) :
    MetricSpace (SphericalGraphVertex P hN hc hR) where
  dist u v := sphericalGraphPathDist P c R u v
  dist_self u := by
    apply le_antisymm
    · simpa [sphericalWalkLen] using
        sphericalGraphPathDist_le_walk P c hR.le (SimpleGraph.Walk.nil : P.oneSkeleton.Walk u u)
    · obtain ⟨w, _, hw⟩ := exists_isPath_sphericalWalkLen_eq P c hR.le u u
      rw [← hw]
      exact sphericalWalkLen_nonneg P c hR.le w
  dist_comm u v := by
    obtain ⟨w₁, _, hw₁⟩ := exists_isPath_sphericalWalkLen_eq P c hR.le u v
    obtain ⟨w₂, _, hw₂⟩ := exists_isPath_sphericalWalkLen_eq P c hR.le v u
    apply le_antisymm
    · calc sphericalGraphPathDist P c R u v
          ≤ sphericalWalkLen P c R w₂.reverse := sphericalGraphPathDist_le_walk P c hR.le _
        _ = sphericalWalkLen P c R w₂ := sphericalWalkLen_reverse P c R w₂
        _ = sphericalGraphPathDist P c R v u := hw₂
    · calc sphericalGraphPathDist P c R v u
          ≤ sphericalWalkLen P c R w₁.reverse := sphericalGraphPathDist_le_walk P c hR.le _
        _ = sphericalWalkLen P c R w₁ := sphericalWalkLen_reverse P c R w₁
        _ = sphericalGraphPathDist P c R u v := hw₁
  dist_triangle u v z := by
    obtain ⟨w₁, _, hw₁⟩ := exists_isPath_sphericalWalkLen_eq P c hR.le u v
    obtain ⟨w₂, _, hw₂⟩ := exists_isPath_sphericalWalkLen_eq P c hR.le v z
    calc sphericalGraphPathDist P c R u z
        ≤ sphericalWalkLen P c R (w₁.append w₂) := sphericalGraphPathDist_le_walk P c hR.le _
      _ = sphericalWalkLen P c R w₁ + sphericalWalkLen P c R w₂ :=
          sphericalWalkLen_append P c R w₁ w₂
      _ = sphericalGraphPathDist P c R u v + sphericalGraphPathDist P c R v z := by
          rw [hw₁, hw₂]
  eq_of_dist_eq_zero {u v} h0 := by
    let u' : P.Vertex := u
    let v' : P.Vertex := v
    have h0' : sphericalGraphPathDist P c R u' v' = 0 := h0
    have hle := vertexSphericalDist_le_sphericalGraphPathDist P (by omega) hc hR.le u' v'
    have hnonneg : 0 ≤ vertexSphericalDist P c R u' v' :=
      mul_nonneg hR.le (InnerProductGeometry.angle_nonneg _ _)
    have hv0 : vertexSphericalDist P c R u' v' = 0 := le_antisymm (h0' ▸ hle) hnonneg
    rw [vertexSphericalDist_eq_sphericalDist P (by omega) hc hR,
      sphericalDist_eq_zero_iff hR] at hv0
    have hinj := (radialBoundaryHomeomorph P hc hR).injective hv0
    have huv : u'.1 = v'.1 := congrArg (Subtype.val : frontier P.carrier → Euc N) hinj
    exact Subtype.ext huv

attribute [instance] sphericalGraphPathMetric

@[simp]
theorem sphericalGraphVertex_dist_def {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N)
    {c : Euc N} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R)
    (u v : SphericalGraphVertex P hN hc hR) :
    dist u v = sphericalGraphPathDist P c R u v :=
  rfl

/-- **Lemma (`lem_comb_vs_met_diam`)**: if every projected edge of `P` on $S^{N-1}(c, R)$ has
spherical length at least $\ell$, then
$\ell \cdot \Delta \le \mathrm{diam}(V', d_{G'}^{\mathrm{path}})$. -/
theorem lem_comb_vs_met_diam {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N)
    {c : Euc N} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R)
    {ℓ : ℝ} (hℓ : ∀ ⦃u v : P.Vertex⦄, P.oneSkeleton.Adj u v →
      ℓ ≤ vertexSphericalDist P c R u v) :
    ℓ * (P.combDiam : ℝ) ≤
      Metric.diam (Set.univ : Set (SphericalGraphVertex P hN hc hR)) := by
  by_cases hℓ0 : 0 ≤ ℓ
  · obtain ⟨u, v, huv⟩ := P.oneSkeleton.exists_dist_eq_diam
    obtain ⟨w, _, hw⟩ := exists_isPath_sphericalWalkLen_eq P c hR.le u v
    have hlen_ge : P.combDiam ≤ w.length := by
      rw [ConvexPolytope.combDiam, ← huv]
      exact SimpleGraph.dist_le w
    have hstep1 : ℓ * (w.length : ℝ) ≤ sphericalGraphPathDist P c R u v := by
      rw [← hw]
      exact mul_length_le_sphericalWalkLen P c R hℓ w
    have hstep2 : sphericalGraphPathDist P c R u v ≤
        Metric.diam (Set.univ : Set (SphericalGraphVertex P hN hc hR)) := by
      have hbdd : Bornology.IsBounded (Set.univ : Set (SphericalGraphVertex P hN hc hR)) :=
        (Set.finite_univ : (Set.univ : Set (SphericalGraphVertex P hN hc hR)).Finite).isBounded
      exact Metric.dist_le_diam_of_mem hbdd
        (mem_univ (SphericalGraphVertex.ofVertex u))
        (mem_univ (SphericalGraphVertex.ofVertex v))
    exact mul_combDiam_le_of_dist_le_len hℓ0 hlen_ge (hstep1.trans hstep2)
  · push Not at hℓ0
    exact mul_combDiam_le_of_nonpos hℓ0.le Metric.diam_nonneg

/-! ### 5. Optimal Center $c^*$, $\rho_0 > 0$, & 4-Line Cauchy–Schwarz Facet Circumradius Bound -/

section OptimalCenterAndFacets

/-- Half-inradius $\varepsilon_0 := \frac{1}{2}\sup\{r \ge 0 \mid \exists c,\, \overline{B}(c, r)
\subseteq P\} > 0$ defining the compact interior core $P_{\varepsilon_0}$ of an $(N + 1)$-polytope.
-/
def halfInradius {N : ℕ} (P : ConvexPolytope (N + 1)) : ℝ :=
  (sSup {r : ℝ | 0 ≤ r ∧ ∃ c : Euc (N + 1), Metric.closedBall c r ⊆ P.carrier}) / 2

private theorem bddAbove_inradiusSet {N : ℕ} (P : ConvexPolytope (N + 1)) :
    BddAbove {r : ℝ | 0 ≤ r ∧ ∃ c : Euc (N + 1), Metric.closedBall c r ⊆ P.carrier} := by
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp P.isBounded
  let e₀ : Euc (N + 1) := EuclideanSpace.single (0 : Fin (N + 1)) (1 : ℝ)
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : Euc (N + 1) ↦ x (0 : Fin (N + 1))) h
    simp [e₀] at h0
  have he₀_pos : 0 < ‖e₀‖ := norm_pos_iff.mpr he₀_ne
  let u₀ : Euc (N + 1) := ‖e₀‖⁻¹ • e₀
  have hu₀ : ‖u₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ he₀_pos.ne']
  refine ⟨max D 0, ?_⟩
  rintro r ⟨hr, c, hsub⟩
  have hc_mem : c ∈ P.carrier := hsub (Metric.mem_closedBall_self hr)
  have hy_mem : c + r • u₀ ∈ P.carrier := by
    apply hsub
    rw [Metric.mem_closedBall, dist_self_add_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hr, hu₀, mul_one]
  have hdist : dist (c + r • u₀) c = r := by
    rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hu₀, mul_one]
  have hdr : r ≤ D := hdist ▸ hD hy_mem hc_mem
  exact hdr.trans (le_max_left D 0)

theorem halfInradius_pos {N : ℕ} (P : ConvexPolytope (N + 1)) : 0 < halfInradius P := by
  obtain ⟨c₀, hc₀⟩ := P.interior_nonempty
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc₀)
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ ∃ c : Euc (N + 1), Metric.closedBall c r ⊆ P.carrier}
  have hr_mem : r₀ / 2 ∈ S := by
    refine ⟨by positivity, c₀, fun x hx ↦ hball ?_⟩
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith)
  have hle : r₀ / 2 ≤ sSup S := le_csSup (bddAbove_inradiusSet P) hr_mem
  unfold halfInradius
  linarith

/-- Compact interior core
$P_{\varepsilon_0} := \{c \mid \overline{B}(c, \varepsilon_0) \subseteq P\}$ of an
$(N + 1)$-polytope. -/
def interiorCore {N : ℕ} (P : ConvexPolytope (N + 1)) : Set (Euc (N + 1)) :=
  {c : Euc (N + 1) | Metric.closedBall c (halfInradius P) ⊆ P.carrier}

theorem interiorCore_subset_interior {N : ℕ} (P : ConvexPolytope (N + 1)) :
    interiorCore P ⊆ interior P.carrier := fun _ hc ↦
  mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr
    ⟨halfInradius P, halfInradius_pos P, Metric.ball_subset_closedBall.trans hc⟩)

theorem interiorCore_subset_carrier {N : ℕ} (P : ConvexPolytope (N + 1)) :
    interiorCore P ⊆ P.carrier :=
  (interiorCore_subset_interior P).trans interior_subset

theorem isClosed_interiorCore {N : ℕ} (P : ConvexPolytope (N + 1)) :
    IsClosed (interiorCore P) := by
  have heq : interiorCore P =
      ⋂ v ∈ Metric.closedBall (0 : Euc (N + 1)) (halfInradius P),
        (fun c : Euc (N + 1) ↦ c + v) ⁻¹' P.carrier := by
    ext c
    simp only [interiorCore, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro hc v hv
      apply hc
      rw [Metric.mem_closedBall, dist_self_add_left, ← dist_zero_right]
      exact Metric.mem_closedBall.mp hv
    · intro hv y hy
      have hmem : y - c ∈ Metric.closedBall (0 : Euc (N + 1)) (halfInradius P) := by
        rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
        exact Metric.mem_closedBall.mp hy
      simpa using hv (y - c) hmem
  rw [heq]
  exact isClosed_biInter fun v _ ↦ P.isClosed.preimage (continuous_id.add continuous_const)

theorem isCompact_interiorCore {N : ℕ} (P : ConvexPolytope (N + 1)) :
    IsCompact (interiorCore P) :=
  P.isCompact.of_isClosed_subset (isClosed_interiorCore P) (interiorCore_subset_carrier P)

theorem interiorCore_nonempty {N : ℕ} (P : ConvexPolytope (N + 1)) :
    (interiorCore P).Nonempty := by
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ ∃ c : Euc (N + 1), Metric.closedBall c r ⊆ P.carrier}
  obtain ⟨c₀, hc₀⟩ := P.nonempty
  have hSne : S.Nonempty := ⟨0, le_rfl, c₀, by simp [hc₀]⟩
  have hpos : 0 < halfInradius P := halfInradius_pos P
  have hlt : halfInradius P < sSup S := by
    unfold halfInradius at hpos ⊢
    linarith
  obtain ⟨r, ⟨_, c, hc⟩, hhr⟩ := exists_lt_of_lt_csSup hSne hlt
  exact ⟨c, (Metric.closedBall_subset_closedBall hhr.le).trans hc⟩

private theorem continuousOn_finset_inf' {α ι : Type*} [TopologicalSpace α]
    {K : Set α} {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, ContinuousOn (f i) K) :
    ContinuousOn (fun x ↦ s.inf' hs (fun i ↦ f i x)) K := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    have hstep : ∀ x, (Finset.cons a t hat).inf' (Finset.cons_nonempty hat) (fun i ↦ f i x) =
        min (f a x) (t.inf' hne (fun i ↦ f i x)) := fun x ↦ Finset.inf'_cons hne _
    simp_rw [hstep]
    exact (hf a (Finset.mem_cons_self a t)).inf
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem continuous_finset_sup' {α ι : Type*} [TopologicalSpace α]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    have hstep : ∀ x, (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) (fun i ↦ f i x) =
        max (f a x) (t.sup' hne (fun i ↦ f i x)) := fun x ↦ Finset.sup'_cons hne _
    simp_rw [hstep]
    exact (hf a (Finset.mem_cons_self a t)).max
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Finite set of oriented adjacent vertex pairs `(u, v)` of `P.oneSkeleton`. -/
def directedEdges {N : ℕ} (P : ConvexPolytope (N + 1)) : Finset (P.Vertex × P.Vertex) :=
  @Finset.filter (P.Vertex × P.Vertex) (fun p ↦ P.oneSkeleton.Adj p.1 p.2)
    (Classical.decPred _) Finset.univ

@[simp]
theorem mem_directedEdges_iff {N : ℕ} (P : ConvexPolytope (N + 1))
    (p : P.Vertex × P.Vertex) :
    p ∈ directedEdges P ↔ P.oneSkeleton.Adj p.1 p.2 := by
  simp [directedEdges]

theorem directedEdges_nonempty {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) :
    (directedEdges P).Nonempty := by
  have hcard : 3 ≤ Fintype.card P.Vertex := P.card_vertex_ge_three (by omega)
  have : Nontrivial P.Vertex := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, v, huv⟩ := exists_pair_ne P.Vertex
  obtain ⟨w, hw⟩ := (P.oneSkeleton_connected u v).exists_path_of_dist
  have hpos : 0 < w.length := hw.2 ▸ P.oneSkeleton_connected.pos_dist_of_ne huv
  cases w with
  | nil => simp at hpos
  | @cons _ b _ hadj _ =>
    exact ⟨(u, b), (mem_directedEdges_iff P (u, b)).mpr hadj⟩

/-- Minimum central angle $\Theta(c) := \min_{e \in E(P)} \theta_c(e)$ subtended at $c$. -/
def minEdgeAngle {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) (c : Euc (N + 1)) : ℝ :=
  (directedEdges P).inf' (directedEdges_nonempty P hN)
    (fun e ↦ edgeCentralAngle c e.1.1 e.2.1)

theorem continuousOn_minEdgeAngle {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) :
    ContinuousOn (minEdgeAngle P hN) (interiorCore P) := by
  refine continuousOn_finset_inf' (directedEdges_nonempty P hN) fun e _ c hc ↦ ?_
  have hc_int : c ∈ interior P.carrier := interiorCore_subset_interior P hc
  have h1 : e.1.1 - c ≠ 0 :=
    sub_ne_zero.mpr (frontier_ne_center hc_int (P.vertex_mem_frontier (by omega) e.1))
  have h2 : e.2.1 - c ≠ 0 :=
    sub_ne_zero.mpr (frontier_ne_center hc_int (P.vertex_mem_frontier (by omega) e.2))
  have hmap : Continuous (fun x : Euc (N + 1) ↦ (e.1.1 - x, e.2.1 - x)) :=
    (continuous_const.sub continuous_id).prodMk (continuous_const.sub continuous_id)
  exact ((InnerProductGeometry.continuousAt_angle h1 h2).comp hmap.continuousAt).continuousWithinAt

/-- Optimal interior projection center $c^* \in P_{\varepsilon_0} \subseteq \mathrm{int}(P)$
maximizing `minEdgeAngle P hN` over `interiorCore P`. -/
def optimalCenter {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) : Euc (N + 1) :=
  ((isCompact_interiorCore P).exists_isMaxOn (interiorCore_nonempty P)
    (continuousOn_minEdgeAngle P hN)).choose

theorem optimalCenter_mem_interiorCore {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) :
    optimalCenter P hN ∈ interiorCore P :=
  ((isCompact_interiorCore P).exists_isMaxOn (interiorCore_nonempty P)
    (continuousOn_minEdgeAngle P hN)).choose_spec.1

theorem isMaxOn_optimalCenter {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) :
    IsMaxOn (minEdgeAngle P hN) (interiorCore P) (optimalCenter P hN) :=
  ((isCompact_interiorCore P).exists_isMaxOn (interiorCore_nonempty P)
    (continuousOn_minEdgeAngle P hN)).choose_spec.2

theorem optimalCenter_mem_interior {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) :
    optimalCenter P hN ∈ interior P.carrier :=
  interiorCore_subset_interior P (optimalCenter_mem_interiorCore P hN)

/-- Optimal minimal central edge angle $\theta^* := \min_{e \in E(P)} \theta_{c^*}(e) \in (0, \pi)$.
-/
def optimalAngle {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) : ℝ :=
  minEdgeAngle P hN (optimalCenter P hN)

theorem optimalAngle_mem_Ioo {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) :
    optimalAngle P hN ∈ Set.Ioo 0 Real.pi := by
  obtain ⟨e, he_mem, he_eq⟩ := Finset.exists_mem_eq_inf' (directedEdges_nonempty P hN)
    (fun e : P.Vertex × P.Vertex ↦ edgeCentralAngle (optimalCenter P hN) e.1.1 e.2.1)
  have hadj : P.oneSkeleton.Adj e.1 e.2 := (mem_directedEdges_iff P e).mp he_mem
  change minEdgeAngle P hN (optimalCenter P hN) ∈ Set.Ioo 0 Real.pi
  unfold minEdgeAngle
  rw [he_eq]
  exact edgeCentralAngle_mem_Ioo P (by omega) (optimalCenter_mem_interior P hN) hadj

/-- Optimal projection radius $\rho_0 := (\theta^*)^{-1} > 0$ (`Theorem 3`), normalizing the minimal
projected spherical edge length on $S^N(c^*, \rho_0)$ to `1`. -/
def optimalRadius {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) : ℝ :=
  (optimalAngle P hN)⁻¹

theorem optimalRadius_pos {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) :
    0 < optimalRadius P hN :=
  inv_pos.mpr (optimalAngle_mem_Ioo P hN).1

/-- Every edge of `P` projected onto $S^N(c^*, \rho_0)$ has intrinsic spherical length at least `1`.
-/
theorem one_le_vertexSphericalDist_optimal {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N)
    ⦃u v : P.Vertex⦄ (hadj : P.oneSkeleton.Adj u v) :
    1 ≤ vertexSphericalDist P (optimalCenter P hN) (optimalRadius P hN) u v := by
  have hmem : (u, v) ∈ directedEdges P := (mem_directedEdges_iff P (u, v)).mpr hadj
  have hle : optimalAngle P hN ≤ edgeCentralAngle (optimalCenter P hN) u.1 v.1 :=
    Finset.inf'_le _ hmem
  have hpos : 0 < optimalAngle P hN := (optimalAngle_mem_Ioo P hN).1
  rw [vertexSphericalDist, optimalRadius, ← edgeCentralAngle]
  calc (1 : ℝ) = (optimalAngle P hN)⁻¹ * optimalAngle P hN := (inv_mul_cancel₀ hpos.ne').symm
    _ ≤ (optimalAngle P hN)⁻¹ * edgeCentralAngle (optimalCenter P hN) u.1 v.1 :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)

/-- Specializing `lem_comb_vs_met_diam` to $S^N(c^*, \rho_0)$ (`ℓ = 1`) yields
$\Delta \le \mathrm{diam}(V', d_{G'}^{\mathrm{path}})$. -/
theorem combDiam_le_optimalSphericalPathDiam {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) :
    (P.combDiam : ℝ) ≤
      Metric.diam (Set.univ : Set (SphericalGraphVertex P (by omega)
        (optimalCenter_mem_interior P hN) (optimalRadius_pos P hN))) := by
  simpa using lem_comb_vs_met_diam P (by omega) (optimalCenter_mem_interior P hN)
    (optimalRadius_pos P hN) (one_le_vertexSphericalDist_optimal P hN)

/-- Radial projection of a vertex `v : P.Vertex` onto `Metric.sphere c R`. -/
def projectedVertex {N : ℕ} (P : ConvexPolytope (N + 1))
    {c : Euc (N + 1)} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R)
    (v : P.Vertex) : Metric.sphere c R :=
  radialBoundaryHomeomorph P hc hR ⟨v.1, P.vertex_mem_frontier (by omega) v⟩

/-- Injective embedding `P.Vertex ↪ Metric.sphere c R` via radial projection. -/
def projectedVertexEmbedding {N : ℕ} (P : ConvexPolytope (N + 1))
    {c : Euc (N + 1)} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R) :
    P.Vertex ↪ Metric.sphere c R where
  toFun := projectedVertex P hc hR
  inj' u v huv := by
    have hinj := (radialBoundaryHomeomorph P hc hR).injective huv
    have huv_val : u.1 = v.1 :=
      congrArg (Subtype.val : frontier P.carrier → Euc (N + 1)) hinj
    exact Subtype.ext huv_val

/-- Canonical indexed finite net `Fin (Fintype.card P.Vertex) ↪ Metric.sphere c R` of radially
projected vertices of `P`. -/
def projectedVertexNet {N : ℕ} (P : ConvexPolytope (N + 1))
    {c : Euc (N + 1)} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R) :
    Fin (Fintype.card P.Vertex) ↪ Metric.sphere c R :=
  (Fintype.equivFin P.Vertex).symm.toEmbedding.trans (projectedVertexEmbedding P hc hR)

theorem exists_projectedVertexNet_eq {N : ℕ} (P : ConvexPolytope (N + 1))
    {c : Euc (N + 1)} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R) (v : P.Vertex) :
    ∃ j : Fin (Fintype.card P.Vertex),
      projectedVertexNet P hc hR j = projectedVertex P hc hR v :=
  ⟨Fintype.equivFin P.Vertex v, by simp [projectedVertexNet]; rfl⟩

/-- Maximum spherical distance from `z : Metric.sphere c R` to the projected vertices of a facet
`F : P.Facet`. -/
def facetMaxVertexDist {N : ℕ} (P : ConvexPolytope (N + 1))
    {c : Euc (N + 1)} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R)
    (F : P.Facet) (z : Metric.sphere c R) : ℝ :=
  F.vertices.sup' F.vertices_nonempty fun v ↦ sphericalDist c R z (projectedVertex P hc hR v)

theorem continuous_facetMaxVertexDist {N : ℕ} (P : ConvexPolytope (N + 1))
    {c : Euc (N + 1)} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R) (F : P.Facet) :
    Continuous (facetMaxVertexDist P hc hR F) := by
  unfold facetMaxVertexDist
  exact continuous_finset_sup' (s := F.vertices) F.vertices_nonempty
    (f := fun v z ↦ sphericalDist c R z (projectedVertex P hc hR v))
    fun v _ ↦ continuous_sphericalDist_left hR (projectedVertex P hc hR v)

/-- Spherical circumradius $W_F := \inf_{z \in S^N(c, R)} \max_{v \in V(F)} d_S(z, \Pi(v))$ of a
radially projected facet `F : P.Facet`. -/
def projectedFacetCircumradius {N : ℕ} (P : ConvexPolytope (N + 1))
    {c : Euc (N + 1)} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R)
    (F : P.Facet) : ℝ :=
  ⨅ z : Metric.sphere c R, facetMaxVertexDist P hc hR F z

/-- Compactness of `Metric.sphere c R` guarantees that `projectedFacetCircumradius` is attained at
some circumcenter `z_F : Metric.sphere c R`. -/
theorem exists_eq_projectedFacetCircumradius {N : ℕ} (P : ConvexPolytope (N + 1))
    {c : Euc (N + 1)} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R) (F : P.Facet) :
    ∃ z_F : Metric.sphere c R,
      facetMaxVertexDist P hc hR F z_F = projectedFacetCircumradius P hc hR F := by
  have : CompactSpace (Metric.sphere c R) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere c R)
  obtain ⟨v₀⟩ := (inferInstance : Nonempty P.Vertex)
  have : Nonempty (Metric.sphere c R) := ⟨projectedVertex P hc hR v₀⟩
  have hne : (Set.univ : Set (Metric.sphere c R)).Nonempty :=
    ⟨projectedVertex P hc hR v₀, Set.mem_univ _⟩
  obtain ⟨z_F, _, hz_min⟩ := isCompact_univ.exists_isMinOn hne
    (continuous_facetMaxVertexDist P hc hR F).continuousOn
  have hbnd : BddBelow (Set.range (facetMaxVertexDist P hc hR F)) :=
    ⟨facetMaxVertexDist P hc hR F z_F, by rintro _ ⟨z, rfl⟩; exact hz_min (Set.mem_univ z)⟩
  exact ⟨z_F, le_antisymm (le_ciInf fun z ↦ hz_min (Set.mem_univ z)) (ciInf_le hbnd z_F)⟩

theorem projectedFacetCircumradius_le {N : ℕ} (P : ConvexPolytope (N + 1))
    {c : Euc (N + 1)} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R)
    (F : P.Facet) (z : Metric.sphere c R) :
    projectedFacetCircumradius P hc hR F ≤ facetMaxVertexDist P hc hR F z := by
  obtain ⟨z_F, hz_F⟩ := exists_eq_projectedFacetCircumradius P hc hR F
  have hbnd : BddBelow (Set.range (facetMaxVertexDist P hc hR F)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨w, rfl⟩
    obtain ⟨v₀, hv₀⟩ := F.vertices_nonempty
    exact (sphericalDist_nonneg hR.le w _).trans
      (Finset.le_sup' (fun v ↦ sphericalDist c R w (projectedVertex P hc hR v)) hv₀)
  exact ciInf_le hbnd z

theorem projectedFacetCircumradius_nonneg {N : ℕ} (P : ConvexPolytope (N + 1))
    {c : Euc (N + 1)} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R) (F : P.Facet) :
    0 ≤ projectedFacetCircumradius P hc hR F := by
  obtain ⟨z_F, hz_F⟩ := exists_eq_projectedFacetCircumradius P hc hR F
  rw [← hz_F]
  obtain ⟨v₀, hv₀⟩ := F.vertices_nonempty
  exact (sphericalDist_nonneg hR.le z_F _).trans
    (Finset.le_sup' (fun v ↦ sphericalDist c R z_F (projectedVertex P hc hR v)) hv₀)

/-- Every projected facet lies strictly inside an open hemisphere centered at its outward normal
pole, so $W_F < \frac{\pi}{2} R$. -/
theorem projectedFacetCircumradius_lt_half_pi_mul_radius {N : ℕ} (P : ConvexPolytope (N + 1))
    {c : Euc (N + 1)} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R) (F : P.Facet) :
    projectedFacetCircumradius P hc hR F < (Real.pi / 2) * R := by
  obtain ⟨n_F, δ, hn_norm, hδ_pos, hF_eq, _⟩ := F.exists_unit_normal hc
  let z₀ : Metric.sphere c R := ⟨c + R • n_F, by
    rw [Metric.mem_sphere, dist_self_add_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hR, hn_norm, mul_one]⟩
  refine (projectedFacetCircumradius_le P hc hR F z₀).trans_lt ?_
  unfold facetMaxVertexDist
  rw [Finset.sup'_lt_iff]
  intro v hvF
  have hv_mem : v.1 ∈ F.carrier := (F.mem_vertices_iff v).mp hvF
  have hinner_pos : 0 < ⟪n_F, v.1 - c⟫ := hF_eq v.1 hv_mem ▸ hδ_pos
  have hv_pos : 0 < ‖v.1 - c‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (frontier_ne_center hc (F.subset_frontier hv_mem)))
  have hang_eq : InnerProductGeometry.angle (z₀.1 - c)
      ((projectedVertex P hc hR v : Euc (N + 1)) - c) =
        InnerProductGeometry.angle n_F (v.1 - c) := by
    have hz_sub : z₀.1 - c = R • n_F := add_sub_cancel_left c (R • n_F)
    have hv_sub : (projectedVertex P hc hR v : Euc (N + 1)) - c =
        (R / ‖v.1 - c‖) • (v.1 - c) := radialProj_sub_center c R v.1
    rw [hz_sub, hv_sub, InnerProductGeometry.angle_smul_left_of_pos _ _ hR,
      InnerProductGeometry.angle_smul_right_of_pos _ _ (div_pos hR hv_pos)]
  have hcos_pos : 0 < Real.cos (InnerProductGeometry.angle n_F (v.1 - c)) := by
    rw [InnerProductGeometry.cos_angle, hn_norm, one_mul]
    exact div_pos hinner_pos hv_pos
  have hang_lt : InnerProductGeometry.angle n_F (v.1 - c) < Real.pi / 2 := by
    by_contra hge
    push Not at hge
    have hcos_le : Real.cos (InnerProductGeometry.angle n_F (v.1 - c)) ≤
        Real.cos (Real.pi / 2) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (InnerProductGeometry.angle_le_pi _ _) hge
    rw [Real.cos_pi_div_two] at hcos_le
    linarith
  rw [sphericalDist, hang_eq, mul_comm (Real.pi / 2) R]
  exact mul_lt_mul_of_pos_left hang_lt hR

/-- **4-Line Cauchy–Schwarz Facet Circumradius Covering Lemma**: for every boundary point
`y ∈ F.carrier`, its radial projection `Π(y)` on `Metric.sphere c R` lies within intrinsic spherical
distance `projectedFacetCircumradius P hc hR F` of `projectedVertex P hc hR v` for some `v ∈ V(F)`.
-/
theorem exists_facet_vertex_sphericalDist_le_circumradius {N : ℕ} (P : ConvexPolytope (N + 1))
    {c : Euc (N + 1)} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R)
    (F : P.Facet) {y : Euc (N + 1)} (hyF : y ∈ F.carrier) :
    let x : Metric.sphere c R := radialBoundaryHomeomorph P hc hR ⟨y, F.subset_frontier hyF⟩
    ∃ v ∈ F.vertices,
      sphericalDist c R x (projectedVertex P hc hR v) ≤
        projectedFacetCircumradius P hc hR F := by
  intro x
  obtain ⟨z_F, hz_F⟩ := exists_eq_projectedFacetCircumradius P hc hR F
  set W_F := projectedFacetCircumradius P hc hR F
  have hW_nonneg : 0 ≤ W_F := projectedFacetCircumradius_nonneg P hc hR F
  have hW_lt : W_F < (Real.pi / 2) * R := projectedFacetCircumradius_lt_half_pi_mul_radius P hc hR F
  have hWR_nonneg : 0 ≤ W_F / R := div_nonneg hW_nonneg hR.le
  have hWR_lt : W_F / R < Real.pi / 2 := (div_lt_iff₀ hR).mpr hW_lt
  set γ := Real.cos (W_F / R)
  have hγ_pos : 0 < γ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hWR_lt⟩
  let u_z : Euc (N + 1) := R⁻¹ • (z_F.1 - c)
  have hz_norm : ‖z_F.1 - c‖ = R := by simpa [dist_eq_norm] using Metric.mem_sphere.mp z_F.2
  have huz_norm : ‖u_z‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR, hz_norm, inv_mul_cancel₀ hR.ne']
  let u_vert (v : P.Vertex) : Euc (N + 1) := ‖v.1 - c‖⁻¹ • (v.1 - c)
  have huv_norm (v : P.Vertex) : ‖u_vert v‖ = 1 := by
    have hv_pos : 0 < ‖v.1 - c‖ := norm_pos_iff.mpr
      (sub_ne_zero.mpr (frontier_ne_center hc (P.vertex_mem_frontier (by omega) v)))
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hv_pos.ne']
  have hinner_z_ge (v : P.Vertex) (hvF : v ∈ F.vertices) : γ ≤ ⟪u_z, u_vert v⟫ := by
    have hd_le : sphericalDist c R z_F (projectedVertex P hc hR v) ≤ W_F := by
      rw [← hz_F]
      exact Finset.le_sup' (fun q ↦ sphericalDist c R z_F (projectedVertex P hc hR q)) hvF
    have hv_pos : 0 < ‖v.1 - c‖ := norm_pos_iff.mpr
      (sub_ne_zero.mpr (frontier_ne_center hc (P.vertex_mem_frontier (by omega) v)))
    have hang_eq : InnerProductGeometry.angle (z_F.1 - c)
        ((projectedVertex P hc hR v : Euc (N + 1)) - c) =
          InnerProductGeometry.angle u_z (u_vert v) := by
      have hz_s : z_F.1 - c = R • u_z := by simp [u_z, smul_inv_smul₀ hR.ne']
      have hv_s : (projectedVertex P hc hR v : Euc (N + 1)) - c =
          R • u_vert v := by
        simp only [projectedVertex, coe_radialBoundaryHomeomorph_apply, radialProj_sub_center,
          u_vert, smul_smul, div_eq_mul_inv]
      rw [hz_s, hv_s, InnerProductGeometry.angle_smul_left_of_pos _ _ hR,
        InnerProductGeometry.angle_smul_right_of_pos _ _ hR]
    have hang_le : InnerProductGeometry.angle u_z (u_vert v) ≤ W_F / R := by
      rw [← hang_eq, le_div_iff₀ hR, mul_comm]
      exact hd_le
    rw [InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one huz_norm (huv_norm v)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi
      (InnerProductGeometry.angle_nonneg _ _) (by linarith [Real.pi_pos]) hang_le
  -- Express `y ∈ F.carrier = convexHull ℝ (Subtype.val '' F.vertices)` as a convex combination.
  have hy_hull : y ∈ convexHull ℝ ((Subtype.val : P.Vertex → Euc (N + 1)) ''
      (F.vertices : Set P.Vertex)) := F.carrier_eq_convexHull_vertices ▸ hyF
  rw [convexHull_eq] at hy_hull
  obtain ⟨ι, t, w₀, p₀, hw₀_nonneg, hw₀_sum, hp₀_mem, hy_cm⟩ := hy_hull
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw₀_sum] at hy_cm
  let v_of (i : ↥t) : P.Vertex := (hp₀_mem i.1 i.2).choose
  have hv_of_mem (i : ↥t) : v_of i ∈ F.vertices := (hp₀_mem i.1 i.2).choose_spec.1
  have hv_of_val (i : ↥t) : (v_of i).1 = p₀ i.1 := (hp₀_mem i.1 i.2).choose_spec.2
  have hy_sum : y = ∑ i : ↥t, w₀ i.1 • (v_of i).1 := by
    have hatt : (∑ i ∈ t.attach, w₀ i.1 • p₀ i.1) = ∑ x ∈ t, w₀ x • p₀ x :=
      Finset.sum_attach t (fun x ↦ w₀ x • p₀ x)
    rw [Finset.univ_eq_attach]
    calc y = ∑ i ∈ t.attach, w₀ i.1 • p₀ i.1 := by rw [hatt, hy_cm]
      _ = ∑ i ∈ t.attach, w₀ i.1 • (v_of i).1 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hv_of_val i]
  have hw_sub : ∑ i : ↥t, w₀ i.1 = 1 := by
    rw [Finset.univ_eq_attach, Finset.sum_attach, hw₀_sum]
  have ht_ne : (Finset.univ : Finset ↥t).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : (∑ i : ↥t, w₀ i.1) = 0 := by simp [hemp]
    linarith
  let wt (i : ↥t) : ℝ := w₀ i.1 * ‖(v_of i).1 - c‖
  have hwt_nonneg (i : ↥t) : 0 ≤ wt i :=
    mul_nonneg (hw₀_nonneg i.1 i.2) (norm_nonneg _)
  let S_wt : ℝ := ∑ i : ↥t, wt i
  have hS_pos : 0 < S_wt := by
    by_contra hle
    push Not at hle
    have hall0 : ∀ i : ↥t, wt i = 0 := fun i ↦
      le_antisymm ((Finset.single_le_sum (fun j _ ↦ hwt_nonneg j) (Finset.mem_univ i)).trans hle)
        (hwt_nonneg i)
    have hw0 : ∀ i : ↥t, w₀ i.1 = 0 := fun i ↦ by
      have hv_pos : 0 < ‖(v_of i).1 - c‖ := norm_pos_iff.mpr
        (sub_ne_zero.mpr (frontier_ne_center hc (P.vertex_mem_frontier (by omega) (v_of i))))
      exact (mul_eq_zero.mp (hall0 i)).resolve_right hv_pos.ne'
    have : (∑ i : ↥t, w₀ i.1) = 0 := Finset.sum_eq_zero fun i _ ↦ hw0 i
    linarith
  let α (i : ↥t) : ℝ := wt i / S_wt
  have hα_nonneg (i : ↥t) : 0 ≤ α i := div_nonneg (hwt_nonneg i) hS_pos.le
  have hα_sum : ∑ i : ↥t, α i = 1 := by
    simp only [α, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hS_pos.ne'
  let vec_y : Euc (N + 1) := ∑ i : ↥t, α i • u_vert (v_of i)
  have hy_sub_c : y - c = S_wt • vec_y := by
    have hc_comb : c = ∑ i : ↥t, w₀ i.1 • c := by
      rw [← Finset.sum_smul, hw_sub, one_smul]
    calc y - c
        = (∑ i : ↥t, w₀ i.1 • (v_of i).1) - ∑ i : ↥t, w₀ i.1 • c := by
            rw [← hy_sum, ← hc_comb]
      _ = ∑ i : ↥t, w₀ i.1 • ((v_of i).1 - c) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
      _ = ∑ i : ↥t, wt i • u_vert (v_of i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hv_pos : 0 < ‖(v_of i).1 - c‖ := norm_pos_iff.mpr
              (sub_ne_zero.mpr (frontier_ne_center hc (P.vertex_mem_frontier (by omega) (v_of i))))
            simp only [wt, u_vert, smul_smul, mul_inv_cancel_right₀ hv_pos.ne']
      _ = S_wt • vec_y := by
            simp only [vec_y, Finset.smul_sum, smul_smul, α, mul_div_cancel₀ _ hS_pos.ne']
  -- 4-line Cauchy–Schwarz chain: `γ ≤ ⟪u_z, vec_y⟫ ≤ ‖vec_y‖ = ⟪u_x, vec_y⟫ = ∑ α_i ⟪u_x, u_i⟫`.
  have h_uz_y : γ ≤ ⟪u_z, vec_y⟫ := by
    calc γ = ∑ i : ↥t, α i * γ := by rw [← Finset.sum_mul, hα_sum, one_mul]
      _ ≤ ∑ i : ↥t, α i * ⟪u_z, u_vert (v_of i)⟫ :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (hinner_z_ge (v_of i) (hv_of_mem i)) (hα_nonneg i)
      _ = ⟪u_z, vec_y⟫ := by simp only [vec_y, inner_sum, inner_smul_right]
  have h_norm_y : γ ≤ ‖vec_y‖ :=
    h_uz_y.trans ((real_inner_le_norm u_z vec_y).trans_eq (by rw [huz_norm, one_mul]))
  have hy_norm_pos : 0 < ‖vec_y‖ := hγ_pos.trans_le h_norm_y
  let u_x : Euc (N + 1) := ‖vec_y‖⁻¹ • vec_y
  have hux_norm : ‖u_x‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hy_norm_pos.ne']
  have h_ux_sum : γ ≤ ∑ i : ↥t, α i * ⟪u_x, u_vert (v_of i)⟫ := by
    have h_ux_y : ∑ i : ↥t, α i * ⟪u_x, u_vert (v_of i)⟫ = ‖vec_y‖ := by
      calc ∑ i : ↥t, α i * ⟪u_x, u_vert (v_of i)⟫
          = ⟪u_x, vec_y⟫ := by simp only [vec_y, inner_sum, inner_smul_right]
        _ = ‖vec_y‖⁻¹ * ‖vec_y‖ ^ 2 := by
            simp only [u_x, real_inner_smul_left, real_inner_self_eq_norm_sq]
        _ = ‖vec_y‖ := by field_simp [hy_norm_pos.ne']
    exact h_ux_y.symm ▸ h_norm_y
  obtain ⟨i₀, hi₀_ge⟩ : ∃ i : ↥t, γ ≤ ⟪u_x, u_vert (v_of i)⟫ := by
    by_contra hlt_all
    push Not at hlt_all
    have hstrict : ∑ i : ↥t, α i * ⟪u_x, u_vert (v_of i)⟫ < ∑ i : ↥t, α i * γ := by
      refine Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hlt_all i).le (hα_nonneg i)) ?_
      have hex_pos : ∃ i ∈ (Finset.univ : Finset ↥t), 0 < α i := by
        by_contra hnp
        push Not at hnp
        have : (∑ i : ↥t, α i) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ le_antisymm (hnp i hi) (hα_nonneg i)
        linarith
      obtain ⟨j, hj_mem, hj_pos⟩ := hex_pos
      exact ⟨j, hj_mem, mul_lt_mul_of_pos_left (hlt_all j) hj_pos⟩
    rw [← Finset.sum_mul, hα_sum, one_mul] at hstrict
    linarith
  refine ⟨v_of i₀, hv_of_mem i₀, ?_⟩
  have hx_sub : x.1 - c = R • u_x := by
    simp only [x, coe_radialBoundaryHomeomorph_apply, radialProj_sub_center, hy_sub_c,
      norm_smul, Real.norm_eq_abs, abs_of_pos hS_pos, u_x, smul_smul]
    congr 1
    field_simp [hS_pos.ne', hy_norm_pos.ne']
  have hv_sub : (projectedVertex P hc hR (v_of i₀) : Euc (N + 1)) - c =
      R • u_vert (v_of i₀) := by
    simp only [projectedVertex, coe_radialBoundaryHomeomorph_apply, radialProj_sub_center,
      u_vert, smul_smul, div_eq_mul_inv]
  have hang_eq : InnerProductGeometry.angle (x.1 - c)
      ((projectedVertex P hc hR (v_of i₀) : Euc (N + 1)) - c) =
        InnerProductGeometry.angle u_x (u_vert (v_of i₀)) := by
    rw [hx_sub, hv_sub, InnerProductGeometry.angle_smul_left_of_pos _ _ hR,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hR]
  have hang_le : InnerProductGeometry.angle u_x (u_vert (v_of i₀)) ≤ W_F / R := by
    rw [InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hux_norm
      (huv_norm (v_of i₀))] at hi₀_ge
    by_contra hgt
    push Not at hgt
    have hcos_lt := Real.strictAntiOn_cos
      ⟨hWR_nonneg, by linarith [Real.pi_pos]⟩
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ hgt
    linarith
  rw [sphericalDist, hang_eq]
  exact (mul_le_mul_of_nonneg_left hang_le hR.le).trans_eq (mul_div_cancel₀ W_F hR.ne')

/-- Maximum spherical circumradius $W := \max_{F \in \mathrm{facets}(P)} W_F$ across all projected
facets of `P` on `Metric.sphere c R`. -/
def maxFacetCircumradius {N : ℕ} (P : ConvexPolytope (N + 1))
    {c : Euc (N + 1)} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R) : ℝ :=
  P.facets.sup' (P.facets_nonempty (by omega)) (projectedFacetCircumradius P hc hR)

theorem maxFacetCircumradius_nonneg {N : ℕ} (P : ConvexPolytope (N + 1))
    {c : Euc (N + 1)} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R) :
    0 ≤ maxFacetCircumradius P hc hR := by
  obtain ⟨F₀, hF₀⟩ := P.facets_nonempty (by omega)
  exact (projectedFacetCircumradius_nonneg P hc hR F₀).trans
    (Finset.le_sup' (projectedFacetCircumradius P hc hR) hF₀)

theorem maxFacetCircumradius_lt_half_pi_mul_radius {N : ℕ} (P : ConvexPolytope (N + 1))
    {c : Euc (N + 1)} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R) :
    maxFacetCircumradius P hc hR < (Real.pi / 2) * R := by
  unfold maxFacetCircumradius
  rw [Finset.sup'_lt_iff]
  exact fun F _ ↦ projectedFacetCircumradius_lt_half_pi_mul_radius P hc hR F

/-- Every point on `Metric.sphere c R` lies within intrinsic spherical distance
`maxFacetCircumradius P hc hR` of some radially projected vertex `projectedVertex P hc hR v`. -/
theorem exists_vertex_sphericalDist_le_maxFacetCircumradius {N : ℕ} (P : ConvexPolytope (N + 1))
    {c : Euc (N + 1)} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R)
    (x : Metric.sphere c R) :
    ∃ v : P.Vertex,
      sphericalDist c R x (projectedVertex P hc hR v) ≤ maxFacetCircumradius P hc hR := by
  let y := (radialBoundaryHomeomorph P hc hR).symm x
  let y_val : Euc (N + 1) := y.1
  have hy_fr : y_val ∈ frontier P.carrier := y.2
  rw [P.frontier_eq_biUnion_facets] at hy_fr
  obtain ⟨F, hF_mem, hyF⟩ := Set.mem_iUnion₂.mp hy_fr
  obtain ⟨v, _, hv_le⟩ := exists_facet_vertex_sphericalDist_le_circumradius P hc hR F hyF
  have hy_sub : (⟨y_val, F.subset_frontier hyF⟩ : frontier P.carrier) = y := Subtype.ext rfl
  have hx_eq : radialBoundaryHomeomorph P hc hR ⟨y_val, F.subset_frontier hyF⟩ = x := by
    rw [hy_sub]
    exact (radialBoundaryHomeomorph P hc hR).apply_symm_apply x
  rw [hx_eq] at hv_le
  exact ⟨v, hv_le.trans (Finset.le_sup' (projectedFacetCircumradius P hc hR) hF_mem)⟩

/-- **Voronoi Cell Radius Bound (`voronoiRadius_le_maxFacetCircumradius`)**: for any tie-broken
Voronoi partition of `Metric.sphere c R` whose centers contain all projected vertices of `P`, every
cell has intrinsic spherical radius at most `maxFacetCircumradius P hc hR`. -/
theorem voronoiRadius_le_maxFacetCircumradius {N : ℕ} (P : ConvexPolytope (N + 1))
    {c : Euc (N + 1)} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R)
    {k : ℕ} (pts : Fin k ↪ Metric.sphere c R)
    (hcover : ∀ v : P.Vertex, ∃ j : Fin k, pts j = projectedVertex P hc hR v)
    (i : Fin k) (x : Metric.sphere c R) (hx : x ∈ voronoiCell pts i) :
    sphericalDist c R (pts i) x ≤ maxFacetCircumradius P hc hR := by
  obtain ⟨v, hv_le⟩ := exists_vertex_sphericalDist_le_maxFacetCircumradius P hc hR x
  obtain ⟨j, hj_eq⟩ := hcover v
  have hdist_le : dist x (pts i) ≤ dist x (pts j) := hx.1 j
  have hsph_le : sphericalDist c R x (pts i) ≤ sphericalDist c R x (pts j) :=
    (sphericalDist_le_iff_dist_le hR x (pts i) (pts j)).mpr hdist_le
  rw [hj_eq] at hsph_le
  rw [sphericalDist_comm]
  exact hsph_le.trans hv_le

/-- Intrinsic-metric companion to `voronoiRadius_le_maxFacetCircumradius` for any metric wrapper `X`
isometric to `(Metric.sphere c R, sphericalDist c R)` (such as `SphereMMS` in `M3`). -/
theorem voronoiRadius_le_maxFacetCircumradius_intrinsic {N : ℕ} (P : ConvexPolytope (N + 1))
    {c : Euc (N + 1)} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R)
    {X : Type*} [PseudoMetricSpace X] (toSphere : X → Metric.sphere c R)
    (hdist : ∀ x y : X, dist x y = sphericalDist c R (toSphere x) (toSphere y))
    {k : ℕ} (pts : Fin k ↪ X)
    (hcover : ∀ v : P.Vertex, ∃ j : Fin k, toSphere (pts j) = projectedVertex P hc hR v)
    (i : Fin k) (x : X) (hx : x ∈ voronoiCell pts i) :
    dist (pts i) x ≤ maxFacetCircumradius P hc hR := by
  obtain ⟨v, hv_le⟩ := exists_vertex_sphericalDist_le_maxFacetCircumradius P hc hR (toSphere x)
  obtain ⟨j, hj_eq⟩ := hcover v
  have hij : dist x (pts i) ≤ dist x (pts j) := hx.1 j
  rw [dist_comm]
  refine hij.trans ?_
  rw [hdist x (pts j), hj_eq]
  exact hv_le

end OptimalCenterAndFacets

/-! ### 6. Remark 7 (`rem_transversal_strip_sturmEDist_ge`): Transversal Strip Non-Convergence -/

section TransversalStripRemark

/-- Unit square $[0, 1]^2 \subset \mathbb{R}^2$. -/
def unitSquare2 : Set (Euc 2) :=
  {x : Euc 2 | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1}

theorem isClosed_unitSquare2 : IsClosed unitSquare2 :=
  (isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    (isClosed_Icc.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)

theorem measurableSet_unitSquare2 : MeasurableSet unitSquare2 :=
  isClosed_unitSquare2.measurableSet

private theorem measurableSet_rect2 (a₁ b₁ a₂ b₂ : ℝ) :
    MeasurableSet {x : Euc 2 | x 0 ∈ Set.Icc a₁ b₁ ∧ x 1 ∈ Set.Icc a₂ b₂} :=
  ((isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
    (isClosed_Icc.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)).measurableSet

private theorem volume_rect2 {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (_h₂ : a₂ ≤ b₂) :
    volume {x : Euc 2 | x 0 ∈ Set.Icc a₁ b₁ ∧ x 1 ∈ Set.Icc a₂ b₂} =
      ENNReal.ofReal ((b₁ - a₁) * (b₂ - a₂)) := by
  let R_pi : Set (Fin 2 → ℝ) := Set.univ.pi fun i : Fin 2 ↦
    if i = 0 then Set.Icc a₁ b₁ else Set.Icc a₂ b₂
  have hpre : (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' R_pi =
      {x : Euc 2 | x 0 ∈ Set.Icc a₁ b₁ ∧ x 1 ∈ Set.Icc a₂ b₂} := by
    ext x
    simp only [R_pi, Set.mem_preimage, Set.mem_univ_pi, Fin.forall_fin_two,
      Fin.isValue, ↓reduceIte, one_ne_zero, Set.mem_ofPred_eq]
  have hm_pi : MeasurableSet R_pi := MeasurableSet.univ_pi fun i ↦ by
    split_ifs <;> exact measurableSet_Icc
  rw [← hpre, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage hm_pi.nullMeasurableSet]
  dsimp only [R_pi]
  rw [MeasureTheory.volume_pi_pi]
  simp only [Fin.prod_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, Real.volume_Icc,
    ENNReal.ofReal_mul (sub_nonneg.mpr h₁)]

theorem volume_unitSquare2 : volume unitSquare2 = 1 := by
  simpa [unitSquare2] using volume_rect2 zero_le_one zero_le_one

/-- Probability reference measure on `[0, 1]^2`. -/
def unitSquareMeasure : Measure (Euc 2) :=
  volume.restrict unitSquare2

instance instIsProbabilityMeasureUnitSquareMeasure : IsProbabilityMeasure unitSquareMeasure :=
  ⟨by rw [unitSquareMeasure, Measure.restrict_apply_univ, volume_unitSquare2]⟩

/-- Euclidean diameter bound `dist x y ≤ √2` on `unitSquare2`. -/
theorem dist_le_sqrt_two_of_mem_unitSquare2 {x y : Euc 2}
    (hx : x ∈ unitSquare2) (hy : y ∈ unitSquare2) :
    dist x y ≤ Real.sqrt 2 := by
  have h0 : (x 0 - y 0) ^ 2 ≤ 1 := by
    have : |x 0 - y 0| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [hx.1.2, hy.1.1],
      by linarith [hy.1.2, hx.1.1]⟩
    nlinarith [abs_nonneg (x 0 - y 0), sq_abs (x 0 - y 0)]
  have h1 : (x 1 - y 1) ^ 2 ≤ 1 := by
    have : |x 1 - y 1| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [hx.2.2, hy.2.1],
      by linarith [hy.2.2, hx.2.1]⟩
    nlinarith [abs_nonneg (x 1 - y 1), sq_abs (x 1 - y 1)]
  have hsq : dist x y ^ 2 ≤ Real.sqrt 2 ^ 2 := by
    rw [Real.sq_sqrt (by positivity), dist_eq_norm, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    linarith
  exact le_of_sq_le_sq hsq (Real.sqrt_nonneg 2)

/-- Discrete `M`-cycle combinatorial distance `min |a - b| (M - |a - b|)`. -/
def cycleNatDist (M a b : ℕ) : ℕ :=
  min (Int.natAbs ((a : ℤ) - (b : ℤ))) (M - Int.natAbs ((a : ℤ) - (b : ℤ)))

private theorem cycleNatDist_self (M a : ℕ) : cycleNatDist M a a = 0 := by
  simp [cycleNatDist]

private theorem cycleNatDist_comm (M a b : ℕ) :
    cycleNatDist M a b = cycleNatDist M b a := by
  have hab : Int.natAbs ((a : ℤ) - (b : ℤ)) = Int.natAbs ((b : ℤ) - (a : ℤ)) := by omega
  simp only [cycleNatDist, hab]

private theorem cycleNatDist_triangle {M a b c : ℕ} (ha : a < M) (hb : b < M) (hc : c < M) :
    cycleNatDist M a c ≤ cycleNatDist M a b + cycleNatDist M b c := by
  unfold cycleNatDist
  omega

private theorem eq_of_cycleNatDist_eq_zero {M a b : ℕ} (ha : a < M) (hb : b < M)
    (h0 : cycleNatDist M a b = 0) : a = b := by
  unfold cycleNatDist at h0
  omega

/-- Index type of the `4 * max n 1` boundary-edge subdivision centers around `∂([0, 1]^2)`. -/
structure StripSubdivIndex (n : ℕ) where
  /-- Underlying modular index in `Fin (4 * max n 1)`. -/
  val : Fin (4 * max n 1)
  deriving DecidableEq

/-- Canonical equivalence `StripSubdivIndex n ≃ Fin (4 * max n 1)`. -/
def stripSubdivEquiv (n : ℕ) : StripSubdivIndex n ≃ Fin (4 * max n 1) where
  toFun i := i.val
  invFun k := ⟨k⟩
  left_inv i := by cases i; rfl
  right_inv _ := rfl

instance instFintypeStripSubdivIndex (n : ℕ) : Fintype (StripSubdivIndex n) :=
  Fintype.ofEquiv (Fin (4 * max n 1)) (stripSubdivEquiv n).symm

/-- Scaled boundary-graph `MetricSpace` on `StripSubdivIndex n`, with adjacent step length `1 / n`.
-/
instance instMetricSpaceStripSubdivIndex (n : ℕ) : MetricSpace (StripSubdivIndex n) where
  dist i j := (cycleNatDist (4 * max n 1) i.val.1 j.val.1 : ℝ) / (max n 1 : ℝ)
  dist_self i := by simp [cycleNatDist_self]
  dist_comm i j := by simp only [cycleNatDist_comm]
  dist_triangle i j k := by
    have hm : (0 : ℝ) < (max n 1 : ℝ) := by positivity
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hm.le
    exact_mod_cast cycleNatDist_triangle i.val.2 j.val.2 k.val.2
  eq_of_dist_eq_zero {i j} h := by
    have hm : (max n 1 : ℝ) ≠ 0 := by positivity
    have hnum : (cycleNatDist (4 * max n 1) i.val.1 j.val.1 : ℝ) = 0 :=
      (div_eq_zero_iff.mp h).resolve_right hm
    have h0 : cycleNatDist (4 * max n 1) i.val.1 j.val.1 = 0 := Nat.cast_eq_zero.mp hnum
    have heq := eq_of_cycleNatDist_eq_zero i.val.2 j.val.2 h0
    cases i; cases j
    exact congrArg StripSubdivIndex.mk (Fin.ext heq)

instance instMeasurableSpaceStripSubdivIndex (n : ℕ) :
    MeasurableSpace (StripSubdivIndex n) :=
  borel (StripSubdivIndex n)

instance instBorelSpaceStripSubdivIndex (n : ℕ) :
    BorelSpace (StripSubdivIndex n) :=
  ⟨rfl⟩

instance instDiscreteTopologyStripSubdivIndex (n : ℕ) :
    DiscreteTopology (StripSubdivIndex n) :=
  Finite.instDiscreteTopology

instance instDiscreteMeasurableSpaceStripSubdivIndex (n : ℕ) :
    DiscreteMeasurableSpace (StripSubdivIndex n) := by
  infer_instance

private theorem measurable_natFloor_real : Measurable (Nat.floor : ℝ → ℕ) := by
  intro s _
  have hs_union : (Nat.floor : ℝ → ℕ) ⁻¹' s =
      ⋃ k ∈ s, (Nat.floor : ℝ → ℕ) ⁻¹' ({k} : Set ℕ) := by
    ext t
    simp
  rw [hs_union]
  refine MeasurableSet.biUnion s.to_countable fun k _ ↦ ?_
  rcases k with _ | k
  · have h0 : Nat.floor ⁻¹' ({0} : Set ℕ) = Set.Iio (1 : ℝ) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Iio]
      rcases lt_or_ge t (0 : ℝ) with ht | ht
      · exact ⟨fun _ ↦ ht.trans zero_lt_one, fun _ ↦ Nat.floor_of_nonpos ht.le⟩
      · refine ⟨fun h ↦ ?_, fun hlt ↦ ?_⟩
        · have hlt1 := Nat.lt_floor_add_one t
          rw [h] at hlt1
          simpa using hlt1
        · have hlt1 : Nat.floor t < 1 := (Nat.floor_lt ht).mpr (by simpa using hlt)
          omega
    rw [h0]
    exact isOpen_Iio.measurableSet
  · have hk : Nat.floor ⁻¹' ({k + 1} : Set ℕ) =
        Set.Ico ((k + 1 : ℕ) : ℝ) (((k + 1) + 1 : ℕ) : ℝ) := by
      ext t
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
      rcases lt_or_ge t (0 : ℝ) with ht | ht
      · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rw [Nat.floor_of_nonpos ht.le] at h
          exact (Nat.succ_ne_zero k h.symm).elim
        · have hpos : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith [h.1]
      · refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
        · have hle := Nat.floor_le ht
          have hlt := Nat.lt_floor_add_one t
          rw [h] at hle hlt
          exact ⟨hle, by simpa [Nat.cast_add, Nat.cast_one] using hlt⟩
        · have hge : k + 1 ≤ Nat.floor t := Nat.le_floor h1
          have hlt : Nat.floor t < (k + 1) + 1 := (Nat.floor_lt ht).mpr h2
          omega
    rw [hk]
    exact measurableSet_Ico

/-- Uniform `1 / m` interval bin index `min ⌊m * max s 0⌋₊ (m - 1) ∈ {0, ..., m - 1}`. -/
def stripBinIdx (m : ℕ) (s : ℝ) : ℕ :=
  min (Nat.floor ((m : ℝ) * max s 0)) (m - 1)

theorem stripBinIdx_lt {m : ℕ} (hm : 1 ≤ m) (s : ℝ) : stripBinIdx m s < m :=
  (min_le_right _ _).trans_lt (by omega)

private theorem measurable_stripBinIdx (m : ℕ) : Measurable (stripBinIdx m) := by
  unfold stripBinIdx
  have h1 : Measurable (fun k : ℕ ↦ min k (m - 1)) := measurable_of_countable _
  have h2 : Measurable (fun s : ℝ ↦ (m : ℝ) * max s 0) :=
    (continuous_const.mul (continuous_id.max continuous_const)).measurable
  exact h1.comp (measurable_natFloor_real.comp h2)

/-- Piecewise radial-sector classifier assigning each `x ∈ [0, 1]^2` to the boundary `1 / n`
subdivision point whose transversal inward strip contains `x`. -/
def stripClassifier (n : ℕ) (x : Euc 2) : StripSubdivIndex n :=
  let m := max n 1
  have hm : 1 ≤ m := le_max_right n 1
  if x 1 < 1 / 2 ∧ |x 0 - 1 / 2| ≤ 1 / 2 - x 1 then
    ⟨⟨stripBinIdx m (1 / 2 + (x 0 - 1 / 2) / (2 * (1 / 2 - x 1))),
      (stripBinIdx_lt hm _).trans_le (by omega)⟩⟩
  else if 1 / 2 < x 0 ∧ |x 1 - 1 / 2| < x 0 - 1 / 2 then
    ⟨⟨m + stripBinIdx m (1 / 2 + (x 1 - 1 / 2) / (2 * (x 0 - 1 / 2))),
      by have := stripBinIdx_lt hm (1 / 2 + (x 1 - 1 / 2) / (2 * (x 0 - 1 / 2))); omega⟩⟩
  else if 1 / 2 < x 1 ∧ |x 0 - 1 / 2| ≤ x 1 - 1 / 2 then
    ⟨⟨2 * m + stripBinIdx m (1 / 2 - (x 0 - 1 / 2) / (2 * (x 1 - 1 / 2))),
      by have := stripBinIdx_lt hm (1 / 2 - (x 0 - 1 / 2) / (2 * (x 1 - 1 / 2))); omega⟩⟩
  else
    ⟨⟨3 * m + stripBinIdx m (1 / 2 - (x 1 - 1 / 2) / (2 * (1 / 2 - x 0))),
      by have := stripBinIdx_lt hm (1 / 2 - (x 1 - 1 / 2) / (2 * (1 / 2 - x 0))); omega⟩⟩

theorem measurable_stripClassifier (n : ℕ) : Measurable (stripClassifier n) := by
  let m := max n 1
  have hm : 1 ≤ m := le_max_right n 1
  have hc0 : Continuous (fun x : Euc 2 ↦ x 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have hc1 : Continuous (fun x : Euc 2 ↦ x 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
  have hp1 : MeasurableSet {x : Euc 2 | x 1 < 1 / 2 ∧ |x 0 - 1 / 2| ≤ 1 / 2 - x 1} :=
    (isOpen_lt hc1 continuous_const).measurableSet.inter
      (isClosed_le (hc0.sub continuous_const).abs (continuous_const.sub hc1)).measurableSet
  have hp2 : MeasurableSet {x : Euc 2 | 1 / 2 < x 0 ∧ |x 1 - 1 / 2| < x 0 - 1 / 2} :=
    (isOpen_lt continuous_const hc0).measurableSet.inter
      (isOpen_lt (hc1.sub continuous_const).abs (hc0.sub continuous_const)).measurableSet
  have hp3 : MeasurableSet {x : Euc 2 | 1 / 2 < x 1 ∧ |x 0 - 1 / 2| ≤ x 1 - 1 / 2} :=
    (isOpen_lt continuous_const hc1).measurableSet.inter
      (isClosed_le (hc0.sub continuous_const).abs (hc1.sub continuous_const)).measurableSet
  have mk_meas (offset : ℕ) (hoff : ∀ k < m, offset + k < 4 * m)
      (g : Euc 2 → ℝ) (hg : Measurable g) :
      Measurable (fun x : Euc 2 ↦
        (⟨⟨offset + stripBinIdx m (g x), hoff _ (stripBinIdx_lt hm (g x))⟩⟩ :
          StripSubdivIndex n)) := by
    let wrap : ℕ → StripSubdivIndex n := fun k ↦
      if hk : k < m then ⟨⟨offset + k, hoff k hk⟩⟩ else ⟨⟨0, by omega⟩⟩
    have hw : Measurable wrap := measurable_of_countable _
    have heq : (fun x : Euc 2 ↦
        (⟨⟨offset + stripBinIdx m (g x), hoff _ (stripBinIdx_lt hm (g x))⟩⟩ :
          StripSubdivIndex n)) = wrap ∘ stripBinIdx m ∘ g := by
      ext x
      simp [wrap, stripBinIdx_lt hm]
    rw [heq]
    exact hw.comp ((measurable_stripBinIdx m).comp hg)
  have hg1 : Measurable (fun x : Euc 2 ↦ 1 / 2 + (x 0 - 1 / 2) / (2 * (1 / 2 - x 1))) :=
    measurable_const.add ((hc0.sub continuous_const).measurable.div
      (continuous_const.mul (continuous_const.sub hc1)).measurable)
  have hg2 : Measurable (fun x : Euc 2 ↦ 1 / 2 + (x 1 - 1 / 2) / (2 * (x 0 - 1 / 2))) :=
    measurable_const.add ((hc1.sub continuous_const).measurable.div
      (continuous_const.mul (hc0.sub continuous_const)).measurable)
  have hg3 : Measurable (fun x : Euc 2 ↦ 1 / 2 - (x 0 - 1 / 2) / (2 * (x 1 - 1 / 2))) :=
    measurable_const.sub ((hc0.sub continuous_const).measurable.div
      (continuous_const.mul (hc1.sub continuous_const)).measurable)
  have hg4 : Measurable (fun x : Euc 2 ↦ 1 / 2 - (x 1 - 1 / 2) / (2 * (1 / 2 - x 0))) :=
    measurable_const.sub ((hc1.sub continuous_const).measurable.div
      (continuous_const.mul (continuous_const.sub hc0)).measurable)
  have hb1 := mk_meas 0 (fun k hk ↦ by omega) _ hg1
  simp only [zero_add] at hb1
  have hb2 := mk_meas m (fun k hk ↦ by omega) _ hg2
  have hb3 := mk_meas (2 * m) (fun k hk ↦ by omega) _ hg3
  have hb4 := mk_meas (3 * m) (fun k hk ↦ by omega) _ hg4
  unfold stripClassifier
  exact Measurable.ite hp1 hb1 (Measurable.ite hp2 hb2 (Measurable.ite hp3 hb3 hb4))

/-- Disjoint Borel transversal strip cell $A_i \subseteq [0, 1]^2$ associated to `i`. -/
def transversalStripCell (n : ℕ) (i : StripSubdivIndex n) : Set (Euc 2) :=
  unitSquare2 ∩ stripClassifier n ⁻¹' {i}

theorem measurableSet_transversalStripCell (n : ℕ) (i : StripSubdivIndex n) :
    MeasurableSet (transversalStripCell n i) :=
  measurableSet_unitSquare2.inter ((measurable_stripClassifier n) (measurableSet_singleton i))

theorem pairwise_disjoint_transversalStripCell (n : ℕ) :
    Pairwise (Disjoint on transversalStripCell n) := by
  intro i j hij
  dsimp only [Function.onFun]
  rw [Set.disjoint_left]
  intro x hxi hxj
  exact hij (hxi.2.symm.trans hxj.2)

theorem iUnion_transversalStripCell (n : ℕ) :
    (⋃ i : StripSubdivIndex n, transversalStripCell n i) = unitSquare2 := by
  ext x
  simp only [transversalStripCell, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨stripClassifier n x, hx, rfl⟩⟩

/-- Discrete transversal strip measure $m_n := \sum_i m(A_i)\,\delta_i$ on `StripSubdivIndex n`. -/
def transversalStripMeasure (n : ℕ) : Measure (StripSubdivIndex n) :=
  ∑ i : StripSubdivIndex n, unitSquareMeasure (transversalStripCell n i) • Measure.dirac i

theorem transversalStripMeasure_eq_map (n : ℕ) :
    transversalStripMeasure n = unitSquareMeasure.map (stripClassifier n) := by
  classical
  ext S _
  rw [transversalStripMeasure, VoronoiDiscretization.measure_finset_sum_apply,
    Measure.map_apply (measurable_stripClassifier n)
      (DiscreteMeasurableSpace.forall_measurableSet S)]
  have hdisj : Pairwise (Disjoint on transversalStripCell n) :=
    pairwise_disjoint_transversalStripCell n
  have hunion : unitSquare2 ∩ stripClassifier n ⁻¹' S =
      ⋃ i ∈ Finset.univ.filter (· ∈ S), transversalStripCell n i := by
    ext x
    simp [transversalStripCell]
  have hinter : unitSquareMeasure (stripClassifier n ⁻¹' S) =
      volume (unitSquare2 ∩ stripClassifier n ⁻¹' S) := by
    rw [unitSquareMeasure, Measure.restrict_apply
      ((measurable_stripClassifier n) (DiscreteMeasurableSpace.forall_measurableSet S)),
      Set.inter_comm]
  rw [hinter, hunion, measure_biUnion_finset
    (fun i _ j _ hij ↦ hdisj hij)
    (fun i _ ↦ measurableSet_transversalStripCell n i)]
  have hcell_vol (i : StripSubdivIndex n) :
      unitSquareMeasure (transversalStripCell n i) = volume (transversalStripCell n i) := by
    have hsub : transversalStripCell n i ⊆ unitSquare2 := Set.inter_subset_left
    rw [unitSquareMeasure, Measure.restrict_apply (measurableSet_transversalStripCell n i),
      Set.inter_eq_left.mpr hsub]
  simp only [smul_apply, Measure.dirac_apply' _ (DiscreteMeasurableSpace.forall_measurableSet S),
    Set.indicator_apply, Pi.one_apply, smul_eq_mul, mul_boole, hcell_vol]
  exact (Finset.sum_filter (· ∈ S) (fun i ↦ volume (transversalStripCell n i))).symm

instance instIsProbabilityMeasureTransversalStripMeasure (n : ℕ) :
    IsProbabilityMeasure (transversalStripMeasure n) := by
  refine ⟨?_⟩
  rw [transversalStripMeasure_eq_map,
    Measure.map_apply (measurable_stripClassifier n) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- Explicit uniform positive lower bound $\ell_T := \frac{3/2 - \sqrt{2}}{32768} > 0$ on the
Sturm transportation distance in Remark 7 (`rem_transversal_strip_sturmEDist_ge`). -/
def transversalStripLowerBound : ℝ :=
  (3 / 2 - Real.sqrt 2) / 32768

theorem transversalStripLowerBound_pos : 0 < transversalStripLowerBound := by
  have hsqrt : Real.sqrt 2 < 3 / 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  unfold transversalStripLowerBound
  linarith

private theorem three_halves_le_dist_bot_top {n : ℕ} (hn : 2 ≤ n)
    {i j : StripSubdivIndex n} {kb kt : ℕ}
    (hkb1 : 8 * kb ≤ 5 * n) (hkb2 : 3 * n < 8 * kb + 8) (hkb_lt : kb < n)
    (hkt1 : 8 * kt ≤ 5 * n) (hkt2 : 3 * n < 8 * kt + 8) (hkt_lt : kt < n)
    (hi : i.val.1 = kb) (hj : j.val.1 = 2 * n + kt) :
    (3 : ℝ) / 2 ≤ dist i j := by
  have hm : max n 1 = n := max_eq_left (by omega)
  let ai : ℕ := i.val.1
  let aj : ℕ := j.val.1
  have hai : ai = kb := hi
  have haj : aj = 2 * n + kt := hj
  have hcyc : 3 * n ≤ 2 * cycleNatDist (4 * max n 1) ai aj := by
    rw [hm, hai, haj]
    unfold cycleNatDist
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  change (3 : ℝ) / 2 ≤ (cycleNatDist (4 * max n 1) ai aj : ℝ) / (max n 1 : ℝ)
  have hm_real : (max n 1 : ℝ) = (n : ℝ) := by exact_mod_cast hm
  rw [hm_real, div_le_div_iff₀ two_pos hn_pos]
  have hcyc' : 3 * n ≤ cycleNatDist (4 * max n 1) ai aj * 2 := by omega
  exact_mod_cast hcyc'

private theorem stripBinIdx_bounds_of_mem_Icc {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hs1 : 3 / 8 ≤ s) (hs2 : s ≤ 5 / 8) :
    8 * stripBinIdx n s ≤ 5 * n ∧ 3 * n < 8 * stripBinIdx n s + 8 ∧ stripBinIdx n s < n := by
  have hs_nonneg : 0 ≤ s := by linarith
  have hmax : max s 0 = s := max_eq_left hs_nonneg
  have hprod_nonneg : 0 ≤ (n : ℝ) * s := mul_nonneg (Nat.cast_nonneg n) hs_nonneg
  have hlt_n : Nat.floor ((n : ℝ) * s) < n := by
    refine (Nat.floor_lt hprod_nonneg).mpr ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    nlinarith
  have hbin_eq : stripBinIdx n s = Nat.floor ((n : ℝ) * s) := by
    simp only [stripBinIdx, hmax]
    exact min_eq_left (by omega)
  rw [hbin_eq]
  set k := Nat.floor ((n : ℝ) * s)
  have hk_le : (k : ℝ) ≤ (n : ℝ) * s := Nat.floor_le hprod_nonneg
  have hk_gt : (n : ℝ) * s < (k : ℝ) + 1 := Nat.lt_floor_add_one ((n : ℝ) * s)
  have h1_real : (8 * k : ℝ) ≤ (5 * n : ℝ) := by nlinarith
  have h2_real : (3 * n : ℝ) < (8 * k + 8 : ℝ) := by nlinarith
  exact ⟨by exact_mod_cast h1_real, by exact_mod_cast h2_real, hlt_n⟩

/-- **Remark 7 (`rem_transversal_strip_sturmEDist_ge`)**: the explicit transversal strip
subdivision family `transversalStripMeasure n` on `[0, 1]^2` stays uniformly bounded away from
`unitSquareMeasure` in Sturm's transportation distance $\mathbb{D}$:
$\mathbb{D}(\mathrm{vol}|_{[0, 1]^2}, m_n) \ge \ell_T > 0$ for every $n \ge 2$. -/
theorem rem_transversal_strip_sturmEDist_ge :
    0 < transversalStripLowerBound ∧
      ∀ ⦃n : ℕ⦄, 2 ≤ n →
        ENNReal.ofReal transversalStripLowerBound ≤
          TauCeti.sturmEDist 2 unitSquareMeasure (transversalStripMeasure n) := by
  refine ⟨transversalStripLowerBound_pos, fun n hn ↦ ?_⟩
  have hm : max n 1 = n := max_eq_left (by omega)
  -- Step 1: reduce `sturmEDist 2` to `sturmEDist 1` via exponent monotonicity on probabilities.
  refine (TauCeti.le_sturmEDist fun f hf π hπ ↦ ?_).trans
    (TauCeti.sturmEDist_mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      unitSquareMeasure (transversalStripMeasure n))
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  -- Step 2: identify middle-bottom and middle-top index subsets and lower-bound their `m_n`-mass.
  let S_bot : Set (StripSubdivIndex n) :=
    {i | ∃ k : ℕ, 8 * k ≤ 5 * n ∧ 3 * n < 8 * k + 8 ∧ k < n ∧ i.val.1 = k}
  let S_top : Set (StripSubdivIndex n) :=
    {i | ∃ k : ℕ, 8 * k ≤ 5 * n ∧ 3 * n < 8 * k + 8 ∧ k < n ∧ i.val.1 = 2 * n + k}
  let R_bot : Set (Euc 2) :=
    {x : Euc 2 | x 0 ∈ Set.Icc (7 / 16) (9 / 16) ∧ x 1 ∈ Set.Icc 0 (1 / 16)}
  let R_top : Set (Euc 2) :=
    {x : Euc 2 | x 0 ∈ Set.Icc (7 / 16) (9 / 16) ∧ x 1 ∈ Set.Icc (15 / 16) 1}
  have hR_bot_sub_sq : R_bot ⊆ unitSquare2 := fun x hx ↦
    ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, ⟨hx.2.1, by linarith [hx.2.2]⟩⟩
  have hR_top_sub_sq : R_top ⊆ unitSquare2 := fun x hx ↦
    ⟨⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩, ⟨by linarith [hx.2.1], hx.2.2⟩⟩
  have hR_bot_vol : volume R_bot = ENNReal.ofReal (1 / 128) := by
    rw [volume_rect2 (by norm_num) (by norm_num)]
    norm_num
  have hR_top_vol : volume R_top = ENNReal.ofReal (1 / 128) := by
    rw [volume_rect2 (by norm_num) (by norm_num)]
    norm_num
  have hR_bot_maps : R_bot ⊆ stripClassifier n ⁻¹' S_bot := by
    intro x hx
    have hc1 : x 1 < 1 / 2 ∧ |x 0 - 1 / 2| ≤ 1 / 2 - x 1 := by
      refine ⟨by linarith [hx.2.2], abs_le.mpr ⟨by linarith [hx.1.1, hx.2.2],
        by linarith [hx.1.2, hx.2.2]⟩⟩
    set s := 1 / 2 + (x 0 - 1 / 2) / (2 * (1 / 2 - x 1)) with hs_def
    have hden : 7 / 8 ≤ 2 * (1 / 2 - x 1) := by linarith [hx.2.2]
    have hden_pos : 0 < 2 * (1 / 2 - x 1) := by linarith
    have hs1 : 3 / 8 ≤ s := by
      have : -(1 / 8) ≤ (x 0 - 1 / 2) / (2 * (1 / 2 - x 1)) := by
        rw [le_div_iff₀ hden_pos]; linarith [hx.1.1]
      linarith [hs_def]
    have hs2 : s ≤ 5 / 8 := by
      have : (x 0 - 1 / 2) / (2 * (1 / 2 - x 1)) ≤ 1 / 8 := by
        rw [div_le_iff₀ hden_pos]; linarith [hx.1.2]
      linarith [hs_def]
    obtain ⟨hb1, hb2, hblt⟩ := stripBinIdx_bounds_of_mem_Icc hn hs1 hs2
    refine ⟨stripBinIdx n s, hb1, hb2, hblt, ?_⟩
    have hcls : (stripClassifier n x).val.1 = stripBinIdx (max n 1) s := by
      unfold stripClassifier
      simp only [hc1, and_self, ↓reduceIte]
      rw [← hs_def]
    rw [hcls, hm]
  have hR_top_maps : R_top ⊆ stripClassifier n ⁻¹' S_top := by
    intro x hx
    have hnc1 : ¬ (x 1 < 1 / 2 ∧ |x 0 - 1 / 2| ≤ 1 / 2 - x 1) :=
      fun h ↦ by linarith [h.1, hx.2.1]
    have hnc2 : ¬ (1 / 2 < x 0 ∧ |x 1 - 1 / 2| < x 0 - 1 / 2) := by
      rintro ⟨_, hlt⟩
      have habs : 7 / 16 ≤ |x 1 - 1 / 2| :=
        le_trans (by linarith [hx.2.1]) (le_abs_self _)
      linarith [hx.1.2]
    have hc3 : 1 / 2 < x 1 ∧ |x 0 - 1 / 2| ≤ x 1 - 1 / 2 :=
      ⟨by linarith [hx.2.1], abs_le.mpr ⟨by linarith [hx.1.1, hx.2.1],
        by linarith [hx.1.2, hx.2.1]⟩⟩
    set s := 1 / 2 - (x 0 - 1 / 2) / (2 * (x 1 - 1 / 2)) with hs_def
    have hden : 7 / 8 ≤ 2 * (x 1 - 1 / 2) := by linarith [hx.2.1]
    have hden_pos : 0 < 2 * (x 1 - 1 / 2) := by linarith
    have hs1 : 3 / 8 ≤ s := by
      have : (x 0 - 1 / 2) / (2 * (x 1 - 1 / 2)) ≤ 1 / 8 := by
        rw [div_le_iff₀ hden_pos]; linarith [hx.1.2]
      linarith [hs_def]
    have hs2 : s ≤ 5 / 8 := by
      have : -(1 / 8) ≤ (x 0 - 1 / 2) / (2 * (x 1 - 1 / 2)) := by
        rw [le_div_iff₀ hden_pos]; linarith [hx.1.1]
      linarith [hs_def]
    obtain ⟨hb1, hb2, hblt⟩ := stripBinIdx_bounds_of_mem_Icc hn hs1 hs2
    refine ⟨stripBinIdx n s, hb1, hb2, hblt, ?_⟩
    have hcls : (stripClassifier n x).val.1 = 2 * max n 1 + stripBinIdx (max n 1) s := by
      unfold stripClassifier
      simp only [hnc1, hnc2, hc3, and_self, ↓reduceIte]
      rw [← hs_def]
    rw [hcls, hm]
  have hm_bot : ENNReal.ofReal (1 / 128) ≤ transversalStripMeasure n S_bot := by
    rw [transversalStripMeasure_eq_map,
      Measure.map_apply (measurable_stripClassifier n)
        (DiscreteMeasurableSpace.forall_measurableSet S_bot),
      ← hR_bot_vol]
    calc volume R_bot
        = unitSquareMeasure R_bot := by
            rw [unitSquareMeasure, Measure.restrict_apply (measurableSet_rect2 _ _ _ _),
              Set.inter_eq_self_of_subset_left hR_bot_sub_sq]
      _ ≤ unitSquareMeasure (stripClassifier n ⁻¹' S_bot) := measure_mono hR_bot_maps
  have hm_top : ENNReal.ofReal (1 / 128) ≤ transversalStripMeasure n S_top := by
    rw [transversalStripMeasure_eq_map,
      Measure.map_apply (measurable_stripClassifier n)
        (DiscreteMeasurableSpace.forall_measurableSet S_top),
      ← hR_top_vol]
    calc volume R_top
        = unitSquareMeasure R_top := by
            rw [unitSquareMeasure, Measure.restrict_apply (measurableSet_rect2 _ _ _ _),
              Set.inter_eq_self_of_subset_left hR_top_sub_sq]
      _ ≤ unitSquareMeasure (stripClassifier n ⁻¹' S_top) := measure_mono hR_top_maps
  -- Step 3: transfer marginal lower bounds to `π (unitSquare2 ×ˢ S_bot)` & `S_top`.
  have hπ_compl_zero : π (unitSquare2ᶜ ×ˢ Set.univ) = 0 := by
    rw [hπ.measure_prod_univ measurableSet_unitSquare2.compl, unitSquareMeasure,
      Measure.restrict_apply measurableSet_unitSquare2.compl,
      Set.compl_inter_self, measure_empty]
  have hπ_marginal (S : Set (StripSubdivIndex n)) :
      transversalStripMeasure n S ≤ π (unitSquare2 ×ˢ S) := by
    have huniv_eq : π (Set.univ ×ˢ S) = transversalStripMeasure n S :=
      hπ.measure_univ_prod (DiscreteMeasurableSpace.forall_measurableSet S)
    have hsub : (Set.univ : Set (Euc 2)) ×ˢ S ⊆
        (unitSquare2 ×ˢ S) ∪ (unitSquare2ᶜ ×ˢ Set.univ) := by
      rintro ⟨x, i⟩ ⟨_, hi⟩
      by_cases hx : x ∈ unitSquare2
      · exact Or.inl ⟨hx, hi⟩
      · exact Or.inr ⟨hx, trivial⟩
    calc transversalStripMeasure n S
        = π (Set.univ ×ˢ S) := huniv_eq.symm
      _ ≤ π ((unitSquare2 ×ˢ S) ∪ (unitSquare2ᶜ ×ˢ Set.univ)) := measure_mono hsub
      _ ≤ π (unitSquare2 ×ˢ S) + π (unitSquare2ᶜ ×ˢ Set.univ) := measure_union_le _ _
      _ = π (unitSquare2 ×ˢ S) := by rw [hπ_compl_zero, add_zero]
  let U_bot : Set (Euc 2 × StripSubdivIndex n) := unitSquare2 ×ˢ S_bot
  let U_top : Set (Euc 2 × StripSubdivIndex n) := unitSquare2 ×ˢ S_top
  have hU_bot_meas : MeasurableSet U_bot :=
    measurableSet_unitSquare2.prod (DiscreteMeasurableSpace.forall_measurableSet S_bot)
  have hU_top_meas : MeasurableSet U_top :=
    measurableSet_unitSquare2.prod (DiscreteMeasurableSpace.forall_measurableSet S_top)
  have hprod_mass : ENNReal.ofReal (1 / 16384) ≤ (π.prod π) (U_bot ×ˢ U_top) := by
    have hmul : ENNReal.ofReal (1 / 16384) =
        ENNReal.ofReal (1 / 128) * ENNReal.ofReal (1 / 128) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      norm_num
    rw [Measure.prod_prod, hmul]
    exact mul_le_mul' (hm_bot.trans (hπ_marginal S_bot)) (hm_top.trans (hπ_marginal S_top))
  -- Step 4: pointwise metric-coupling lower bound on `U_bot ×ˢ U_top` and product integration.
  let F_cross : Euc 2 × StripSubdivIndex n → ℝ≥0∞ := fun z ↦ f z.1 z.2
  have hF_meas : Measurable F_cross := hf.continuous.measurable
  have hgap_pt : ∀ p ∈ U_bot ×ˢ U_top,
      ENNReal.ofReal (3 / 2 - Real.sqrt 2) ≤ F_cross p.1 + F_cross p.2 := by
    rintro ⟨⟨x₁, i₁⟩, ⟨x₂, i₂⟩⟩ ⟨⟨hx₁, kb, hkb1, hkb2, hkb_lt, hi₁⟩,
      ⟨hx₂, kt, hkt1, hkt2, hkt_lt, hi₂⟩⟩
    have hd_ij : ENNReal.ofReal (3 / 2) ≤ edist i₁ i₂ := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal
        (three_halves_le_dist_bot_top hn hkb1 hkb2 hkb_lt hkt1 hkt2 hkt_lt hi₁ hi₂)
    have hd_xy : edist x₁ x₂ ≤ ENNReal.ofReal (Real.sqrt 2) := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (dist_le_sqrt_two_of_mem_unitSquare2 hx₁ hx₂)
    have htri : edist i₁ i₂ ≤ edist x₁ x₂ + (F_cross (x₁, i₁) + F_cross (x₂, i₂)) := by
      have hstep : f x₁ i₂ ≤ edist x₁ x₂ + f x₂ i₂ := hf.le_edist_add_left x₁ x₂ i₂
      calc edist i₁ i₂
          ≤ f x₁ i₁ + f x₁ i₂ := hf.edist_right_le x₁ i₁ i₂
        _ ≤ f x₁ i₁ + (edist x₁ x₂ + f x₂ i₂) := by gcongr
        _ = edist x₁ x₂ + (F_cross (x₁, i₁) + F_cross (x₂, i₂)) := by ac_rfl
    have hsum : ENNReal.ofReal (Real.sqrt 2) + ENNReal.ofReal (3 / 2 - Real.sqrt 2) ≤
        ENNReal.ofReal (Real.sqrt 2) + (F_cross (x₁, i₁) + F_cross (x₂, i₂)) := by
      have hsplit : ENNReal.ofReal (Real.sqrt 2) + ENNReal.ofReal (3 / 2 - Real.sqrt 2) =
          ENNReal.ofReal (3 / 2) := by
        have hsqrt : Real.sqrt 2 ≤ 3 / 2 :=
          ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)).le
        rw [← ENNReal.ofReal_add (Real.sqrt_nonneg 2) (by linarith)]
        ring_nf
      rw [hsplit]
      refine hd_ij.trans (htri.trans ?_)
      gcongr
    exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hsum
  have hint_fst : ∫⁻ p, F_cross p.1 ∂(π.prod π) = ∫⁻ z, F_cross z ∂π := by
    rw [lintegral_prod (fun p ↦ F_cross p.1) (hF_meas.comp measurable_fst).aemeasurable]
    simp [lintegral_const, measure_univ]
  have hint_snd : ∫⁻ p, F_cross p.2 ∂(π.prod π) = ∫⁻ z, F_cross z ∂π := by
    rw [lintegral_prod (fun p ↦ F_cross p.2) (hF_meas.comp measurable_snd).aemeasurable]
    simp [lintegral_const, measure_univ]
  let P2 := (Euc 2 × StripSubdivIndex n) × (Euc 2 × StripSubdivIndex n)
  have htwo_int : 2 * ∫⁻ z, F_cross z ∂π =
      ∫⁻ p : P2, (F_cross p.1 + F_cross p.2) ∂(π.prod π) := by
    rw [lintegral_add_left (f := fun p : P2 ↦ F_cross p.1) (hF_meas.comp measurable_fst),
      hint_fst, hint_snd, two_mul]
  have htwo_lb : 2 * ENNReal.ofReal transversalStripLowerBound ≤
      2 * ∫⁻ z, F_cross z ∂π := by
    have hconst : 2 * ENNReal.ofReal transversalStripLowerBound =
        ENNReal.ofReal (3 / 2 - Real.sqrt 2) * ENNReal.ofReal (1 / 16384) := by
      have hsqrt : Real.sqrt 2 ≤ 3 / 2 :=
        ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num)).le
      have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
      rw [h2, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_mul (by linarith)]
      unfold transversalStripLowerBound
      congr 1
      ring
    rw [hconst, htwo_int]
    calc ENNReal.ofReal (3 / 2 - Real.sqrt 2) * ENNReal.ofReal (1 / 16384)
        ≤ ENNReal.ofReal (3 / 2 - Real.sqrt 2) * (π.prod π) (U_bot ×ˢ U_top) := by gcongr
      _ = ∫⁻ _ in U_bot ×ˢ U_top, ENNReal.ofReal (3 / 2 - Real.sqrt 2) ∂(π.prod π) := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ p in U_bot ×ˢ U_top, (F_cross p.1 + F_cross p.2) ∂(π.prod π) :=
          setLIntegral_mono' (hU_bot_meas.prod hU_top_meas) hgap_pt
      _ ≤ ∫⁻ p, (F_cross p.1 + F_cross p.2) ∂(π.prod π) :=
          setLIntegral_le_lintegral _ _
  have h1_lb : ENNReal.ofReal transversalStripLowerBound ≤ ∫⁻ z, F_cross z ∂π := by
    calc ENNReal.ofReal transversalStripLowerBound
        = (2 : ℝ≥0∞)⁻¹ * (2 * ENNReal.ofReal transversalStripLowerBound) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ (2 : ℝ≥0∞)⁻¹ * (2 * ∫⁻ z, F_cross z ∂π) := by gcongr
      _ = ∫⁻ z, F_cross z ∂π := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
  refine h1_lb.trans ?_
  simpa only [eNorm_eq_self, F_cross] using
    (lintegral_eNorm_le_eLpNorm_one (μ := π) (f := F_cross))

end TransversalStripRemark

end RoughRicciPolytopes

end
