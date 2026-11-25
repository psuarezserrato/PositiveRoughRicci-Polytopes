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
public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.Geometry.Manifold.Riemannian.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius
public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.CurvatureDimension.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.BoltzmannEntropy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Intrinsic Spherical Metric-Measure Spaces and Homothetic Curvature Scaling (`M3`)

This module constructs the intrinsic spherical metric-measure spaces
$(S^N(c, r), d_S, \sigma_{c,r})$
without colliding with Mathlib's ambient Euclidean chordal `MetricSpace` instance on
`Metric.sphere c r`, proves compatibility with `TauCeti.Manifold.riemannianEDist` and with the
intrinsic Voronoi radius bounds from `M2`, and establishes isometric/homothetic scaling of
`CurvatureDimension` and `CurvatureDimensionInfinity` together with the finite-to-infinite dimension
passage `CD(K, N) → CD(K, ∞)` on bounded finite-measure spaces:

1. `RoundSphere N c r` (`SphereCarrier N c r`): intrinsic geodesic `MetricSpace` wrapper around
   `Metric.sphere c r` with
   $d_S(x, y) = r \arccos(\max(-1, \min(1, \langle (x-c)/r, (y-c)/r\rangle)))$,
   homeomorphic to `Metric.sphere c r`, compact, complete, second countable, Borel, bounded, and
   `IsGeodesicSpace` for `1 ≤ N` and `0 < r`.
2. Equality of `ENNReal.ofReal (dist x y)` with `TauCeti.Manifold.riemannianEDist` on both
   `TauCeti.sphereRoundMetric` and `TauCeti.sphereRoundMetricOfRadius`.
3. `roundSphereMeasure N c r` and `SphereMMS N c r hr`: bundled `TauCeti.MetricMeasureSpace`
   equipped with $N$-dimensional round Hausdorff/surface measure (`IsFiniteMeasure`,
   `IsOpenPosMeasure`, `support = Set.univ`, and `LinearIsometryEquiv` invariance).
4. Measure-scaling and homothetic metric-scaling (`d ↦ r · d`, `K ↦ K / r ^ 2`) for both
   `CurvatureDimension` and `CurvatureDimensionInfinity`, plus `MeasurePreservingIsometry`
   transfer.
5. `curvatureDimensionInfinity_of_curvatureDimension`: unconditional implication
   `CD(K, N) → CD(K, ∞)` (`1 ≤ N`) on bounded finite-measure full-support spaces via
   `TauCeti.tendsto_mul_renyiEntropy_add_measureReal_univ_nhds_boltzmannEntropy`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Module Bundle
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace Manifold Pointwise

namespace RoughRicciPolytopes

/-! ### 1. Algebraic Helper Lemmas (`T0`) -/

-- tier: T0
theorem homothetic_curv_quad_eq {K r t d : ℝ} (hr : r ≠ 0) :
    (K / r ^ 2) / 2 * t * (1 - t) * (r * d) ^ 2 = K / 2 * t * (1 - t) * d ^ 2 := by
  field_simp [hr]

-- tier: T0
theorem distortion_quad_sum_weights (t : ℝ) :
    (1 - t) * (1 - (1 - t) ^ 2) / 6 + t * (1 - t ^ 2) / 6 = t * (1 - t) / 2 := by
  ring

-- tier: T0
theorem circle_curv_div_sq (r : ℝ) :
    (((1 : ℕ) : ℝ) - 1) / r ^ 2 = 0 :=
  by
  simp

/-! ### 2. Intrinsic Spherical Carrier `RoundSphere N c r` and Geodesic Metric -/

/-- Intrinsic round $N$-sphere carrier wrapping `Metric.sphere c r` in `Euc (N + 1)` so its
great-circle `MetricSpace` instance does not collide with the ambient chordal `MetricSpace` on
`Metric.sphere c r`. -/
structure RoundSphere (N : ℕ) (c : Euc (N + 1)) (r : ℝ) where
  /-- Construct a point of `RoundSphere N c r` from `Metric.sphere c r`. -/
  ofSphere ::
  /-- Underlying point in `Metric.sphere c r`. -/
  toSphere : Metric.sphere c r

/-- Alias `SphereCarrier` for `RoundSphere`. -/
abbrev SphereCarrier (N : ℕ) (c : Euc (N + 1)) (r : ℝ) : Type :=
  RoundSphere N c r

namespace RoundSphere

variable {N : ℕ} {c : Euc (N + 1)} {r : ℝ}

@[ext]
theorem ext {x y : RoundSphere N c r} (h : x.toSphere = y.toSphere) : x = y := by
  cases x; cases y; congr

/-- Canonical bijection with `Metric.sphere c r`. -/
def equivSphere (N : ℕ) (c : Euc (N + 1)) (r : ℝ) :
    RoundSphere N c r ≃ Metric.sphere c r where
  toFun := toSphere
  invFun := ofSphere
  left_inv x := by cases x; rfl
  right_inv _ := rfl

@[simp]
theorem equivSphere_apply (x : RoundSphere N c r) : equivSphere N c r x = x.toSphere := rfl

@[simp]
theorem equivSphere_symm_apply (x : Metric.sphere c r) :
    (equivSphere N c r).symm x = ofSphere x := rfl

/-- Ambient vector in `Euc (N + 1)` of a point on `RoundSphere N c r`. -/
def val (x : RoundSphere N c r) : Euc (N + 1) :=
  x.toSphere.1

theorem norm_val_sub_center (x : RoundSphere N c r) : ‖x.val - c‖ = r := by
  simpa [val, dist_eq_norm] using Metric.mem_sphere.mp x.toSphere.2

/-- Unit direction vector $r^{-1} (x - c) \in S^N(0, 1)$ for `0 < r`. -/
def unitDir (hr : 0 < r) (x : RoundSphere N c r) : Metric.sphere (0 : Euc (N + 1)) 1 :=
  ⟨r⁻¹ • (x.val - c), by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hr, x.norm_val_sub_center, inv_mul_cancel₀ hr.ne']⟩

@[simp]
theorem coe_unitDir (hr : 0 < r) (x : RoundSphere N c r) :
    (x.unitDir hr : Euc (N + 1)) = r⁻¹ • (x.val - c) := rfl

theorem norm_unitDir_coe (hr : 0 < r) (x : RoundSphere N c r) :
    ‖(x.unitDir hr : Euc (N + 1))‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (x.unitDir hr).2

/-- Intrinsic geodesic `MetricSpace` on `RoundSphere N c r`: for `0 < r`, the distance is
`sphericalDist c r x.toSphere y.toSphere = r * angle (x - c) (y - c)`; for `r ≤ 0`, it falls back
to `dist x.toSphere y.toSphere` so no `[Fact (0 < r)]` binder is required on the global instance. -/
instance instMetricSpace (N : ℕ) (c : Euc (N + 1)) (r : ℝ) :
    MetricSpace (RoundSphere N c r) where
  dist x y := if 0 < r then sphericalDist c r x.toSphere y.toSphere else dist x.toSphere y.toSphere
  dist_self x := by
    split_ifs with hr
    · exact sphericalDist_self hr x.toSphere
    · exact dist_self x.toSphere
  dist_comm x y := by
    split_ifs with hr
    · exact sphericalDist_comm c r x.toSphere y.toSphere
    · exact dist_comm x.toSphere y.toSphere
  dist_triangle x y z := by
    split_ifs with hr
    · exact sphericalDist_triangle hr.le x.toSphere y.toSphere z.toSphere
    · exact dist_triangle x.toSphere y.toSphere z.toSphere
  eq_of_dist_eq_zero {x y} h := by
    split_ifs at h with hr
    · exact ext ((sphericalDist_eq_zero_iff hr x.toSphere y.toSphere).mp h)
    · exact ext (eq_of_dist_eq_zero h)

@[simp]
theorem dist_eq_sphericalDist (hr : 0 < r) (x y : RoundSphere N c r) :
    dist x y = sphericalDist c r x.toSphere y.toSphere :=
  ite_eq_left hr

theorem dist_eq_mul_angle (hr : 0 < r) (x y : RoundSphere N c r) :
    dist x y = r * InnerProductGeometry.angle (x.val - c) (y.val - c) :=
  ite_eq_left hr

/-- Intrinsic distance formula $d_S(x, y) = r \arccos(\max(-1, \min(1, \langle (x-c)/r,
(y-c)/r \rangle)))$ with clamped inner product. -/
theorem dist_eq_mul_arccos_clamp (hr : 0 < r) (x y : RoundSphere N c r) :
    dist x y =
      r * Real.arccos (max (-1) (min 1 ⟪r⁻¹ • (x.val - c), r⁻¹ • (y.val - c)⟫)) := by
  rw [dist_eq_sphericalDist hr, sphericalDist_eq_mul_arccos hr]
  have hu : ‖r⁻¹ • (x.val - c)‖ = 1 := x.norm_unitDir_coe hr
  have hv : ‖r⁻¹ • (y.val - c)‖ = 1 := y.norm_unitDir_coe hr
  have habs : |⟪r⁻¹ • (x.val - c), r⁻¹ • (y.val - c)⟫| ≤ 1 := by
    simpa [hu, hv] using abs_real_inner_le_norm (r⁻¹ • (x.val - c)) (r⁻¹ • (y.val - c))
  obtain ⟨hlow, hhigh⟩ := abs_le.mp habs
  have hmin : min 1 ⟪r⁻¹ • (x.val - c), r⁻¹ • (y.val - c)⟫ =
      ⟪r⁻¹ • (x.val - c), r⁻¹ • (y.val - c)⟫ := min_eq_right hhigh
  have hmax : max (-1) ⟪r⁻¹ • (x.val - c), r⁻¹ • (y.val - c)⟫ =
      ⟪r⁻¹ • (x.val - c), r⁻¹ • (y.val - c)⟫ := max_eq_right hlow
  dsimp only [val] at hmin hmax ⊢
  rw [hmin, hmax]

theorem dist_eq_mul_arccos (hr : 0 < r) (x y : RoundSphere N c r) :
    dist x y = r * Real.arccos ⟪r⁻¹ • (x.val - c), r⁻¹ • (y.val - c)⟫ := by
  rw [dist_eq_sphericalDist hr, sphericalDist_eq_mul_arccos hr]
  rfl

theorem dist_le_pi_mul_radius (hr : 0 ≤ r) (x y : RoundSphere N c r) :
    dist x y ≤ r * Real.pi := by
  rcases hr.eq_or_lt with rfl | hpos
  · have hx : x.toSphere.1 = c := by simpa using x.toSphere.2
    have hy : y.toSphere.1 = c := by simpa using y.toSphere.2
    have hxy : x.toSphere = y.toSphere := Subtype.ext (hx.trans hy.symm)
    simp [dist, hxy]
  · rw [dist_eq_sphericalDist hpos]
    exact sphericalDist_le_mul_pi hpos.le x.toSphere y.toSphere

theorem chordal_dist_le_dist (hr : 0 < r) (x y : RoundSphere N c r) :
    dist x.toSphere y.toSphere ≤ dist x y := by
  rw [dist_eq_sphericalDist hr]
  exact dist_le_sphericalDist hr x.toSphere y.toSphere

theorem continuous_toSphere : Continuous (toSphere : RoundSphere N c r → Metric.sphere c r) := by
  by_cases hr : 0 < r
  · have hlip : LipschitzWith 1 (toSphere : RoundSphere N c r → Metric.sphere c r) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [one_mul] using chordal_dist_le_dist hr x y
    exact hlip.continuous
  · refine (Isometry.of_dist_eq fun x y ↦ ?_).continuous
    change dist x.toSphere y.toSphere =
      if 0 < r then sphericalDist c r x.toSphere y.toSphere else dist x.toSphere y.toSphere
    rw [ite_eq_right hr]

theorem continuous_ofSphere : Continuous (ofSphere : Metric.sphere c r → RoundSphere N c r) := by
  by_cases hr : 0 < r
  · rw [Metric.continuous_iff]
    intro a ε hε
    have hc : Continuous fun b : Metric.sphere c r ↦ sphericalDist c r b a :=
      continuous_sphericalDist_left hr a
    have h0 : sphericalDist c r a a = 0 := sphericalDist_self hr a
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc.continuousAt ε hε
    refine ⟨δ, hδ, fun b hb ↦ ?_⟩
    have hb' := hball hb
    rw [h0, Real.dist_0_eq_abs, abs_of_nonneg (sphericalDist_nonneg hr.le b a)] at hb'
    rwa [dist_eq_sphericalDist hr]
  · refine (Isometry.of_dist_eq fun x y ↦ ?_).continuous
    change (if 0 < r then sphericalDist c r x y else dist x y) = dist x y
    rw [ite_eq_right hr]

/-- Homeomorphism between `RoundSphere N c r` (intrinsic geodesic topology) and
`Metric.sphere c r` (Euclidean subspace topology). -/
def homeomorphSphere (N : ℕ) (c : Euc (N + 1)) (r : ℝ) :
    RoundSphere N c r ≃ₜ Metric.sphere c r where
  toEquiv := equivSphere N c r
  continuous_toFun := continuous_toSphere
  continuous_invFun := continuous_ofSphere

instance instCompactSpace (N : ℕ) (c : Euc (N + 1)) (r : ℝ) :
    CompactSpace (RoundSphere N c r) :=
  have : CompactSpace (Metric.sphere c r) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere c r)
  (homeomorphSphere N c r).symm.compactSpace

instance instCompleteSpace (N : ℕ) (c : Euc (N + 1)) (r : ℝ) :
    CompleteSpace (RoundSphere N c r) :=
  completeSpace_of_isComplete_univ isCompact_univ.isComplete

instance instSecondCountableTopology (N : ℕ) (c : Euc (N + 1)) (r : ℝ) :
    SecondCountableTopology (RoundSphere N c r) :=
  (homeomorphSphere N c r).secondCountableTopology

instance instBoundedSpace (N : ℕ) (c : Euc (N + 1)) (r : ℝ) :
    BoundedSpace (RoundSphere N c r) :=
  ⟨isCompact_univ.isBounded⟩

instance instMeasurableSpace (N : ℕ) (c : Euc (N + 1)) (r : ℝ) :
    MeasurableSpace (RoundSphere N c r) :=
  borel (RoundSphere N c r)

instance instBorelSpace (N : ℕ) (c : Euc (N + 1)) (r : ℝ) :
    BorelSpace (RoundSphere N c r) :=
  ⟨rfl⟩

/-- Borel measurable equivalence `RoundSphere N c r ≃ᵐ Metric.sphere c r`. -/
def measurableEquivSphere (N : ℕ) (c : Euc (N + 1)) (r : ℝ) :
    RoundSphere N c r ≃ᵐ Metric.sphere c r :=
  (homeomorphSphere N c r).toMeasurableEquiv

theorem nonempty_of_nonneg (hr : 0 ≤ r) : Nonempty (RoundSphere N c r) := by
  let e₀ : Euc (N + 1) := EuclideanSpace.single (0 : Fin (N + 1)) (1 : ℝ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  refine ⟨ofSphere ⟨c + r • e₀, ?_⟩⟩
  rw [Metric.mem_sphere, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
    he₀, mul_one]

/-- Compatibility with `M2`: Voronoi cell radii on `RoundSphere N c r` around projected vertices of
any convex $(N + 1)$-polytope are bounded by `maxFacetCircumradius P hc hr`. -/
theorem voronoiRadius_le_maxFacetCircumradius_roundSphere (P : ConvexPolytope (N + 1))
    (hc : c ∈ interior P.carrier) (hr : 0 < r) {k : ℕ} (pts : Fin k ↪ RoundSphere N c r)
    (hcover : ∀ v : P.Vertex, ∃ j : Fin k, (pts j).toSphere = projectedVertex P hc hr v)
    (i : Fin k) (x : RoundSphere N c r) (hx : x ∈ voronoiCell pts i) :
    dist (pts i) x ≤ maxFacetCircumradius P hc hr :=
  voronoiRadius_le_maxFacetCircumradius_intrinsic P hc hr toSphere (dist_eq_sphericalDist hr)
    pts hcover i x hx

/-! ### 3. Geodesic Space Structure and Equality with Riemannian Distance -/

/-- Auxiliary orthogonal unit vector decomposition on `Euc (N + 1)` (`1 ≤ N`): for any two unit
vectors `u, v`, there is a unit vector `w` orthogonal to `u` with
`v = cos (angle u v) • u + sin (angle u v) • w`. -/
theorem exists_ortho_unit_decomp (hN : 1 ≤ N) {u v : Euc (N + 1)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ w : Euc (N + 1), ‖w‖ = 1 ∧ ⟪u, w⟫ = 0 ∧
      v = Real.cos (InnerProductGeometry.angle u v) • u +
        Real.sin (InnerProductGeometry.angle u v) • w := by
  set θ := InnerProductGeometry.angle u v
  have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg u v
  have hθpi : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi u v
  have hinner : ⟪u, v⟫ = Real.cos θ :=
    InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hu hv
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi
  rcases hsin_nn.eq_or_lt with hsin0 | hsin_pos
  · have hdim : Module.finrank ℝ (ℝ ∙ u)ᗮ = N := by
      have h1 := (ℝ ∙ u).finrank_add_finrank_orthogonal
      have hu_ne : u ≠ 0 := by intro h; simp [h] at hu
      rw [finrank_span_singleton hu_ne, finrank_euclideanSpace_fin] at h1
      omega
    have : Nontrivial (ℝ ∙ u)ᗮ := Module.nontrivial_of_finrank_pos (by rw [hdim]; omega)
    obtain ⟨w₀, hw₀⟩ := exists_norm_eq (ℝ ∙ u)ᗮ zero_le_one
    refine ⟨w₀.1, hw₀, (Submodule.mem_orthogonal_singleton_iff_inner_right.mp w₀.2), ?_⟩
    rw [← hsin0, zero_smul, add_zero]
    have hsq : ‖v - Real.cos θ • u‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hv, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs,
        inner_smul_right, real_inner_comm u v, hinner]
      have hsc := Real.sin_sq_add_cos_sq θ
      rw [← hsin0] at hsc
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · let w : Euc (N + 1) := (Real.sin θ)⁻¹ • (v - Real.cos θ • u)
    have hnorm_diff : ‖v - Real.cos θ • u‖ = Real.sin θ := by
      have hsq : ‖v - Real.cos θ • u‖ ^ 2 = Real.sin θ ^ 2 := by
        rw [norm_sub_sq_real, hv, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs,
          inner_smul_right, real_inner_comm u v, hinner]
        linarith [Real.sin_sq_add_cos_sq θ]
      exact (sq_eq_sq₀ (norm_nonneg _) hsin_pos.le).mp hsq
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hsin_pos, hnorm_diff,
        inv_mul_cancel₀ hsin_pos.ne']
    have hw_orth : ⟪u, w⟫ = 0 := by
      dsimp only [w]
      rw [inner_smul_right, inner_sub_right, hinner, inner_smul_right,
        real_inner_self_eq_norm_sq, hu]
      ring
    refine ⟨w, hw_norm, hw_orth, ?_⟩
    dsimp only [w]
    rw [smul_inv_smul₀ hsin_pos.ne']
    abel

/-- Every pair of points on `RoundSphere N c r` (`1 ≤ N`, `0 < r`) is joined by a constant-speed
great-circle geodesic segment. -/
theorem isGeodesicSpace_of_pos (hN : 1 ≤ N) (c : Euc (N + 1)) (hr : 0 < r) :
    TauCeti.IsGeodesicSpace (RoundSphere N c r) := by
  refine ⟨fun x y ↦ ?_⟩
  let u : Euc (N + 1) := (x.unitDir hr : Euc (N + 1))
  let v : Euc (N + 1) := (y.unitDir hr : Euc (N + 1))
  have hu : ‖u‖ = 1 := x.norm_unitDir_coe hr
  have hv : ‖v‖ = 1 := y.norm_unitDir_coe hr
  obtain ⟨w, hw, horth, hv_eq⟩ := exists_ortho_unit_decomp hN hu hv
  set θ := InnerProductGeometry.angle u v
  have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg u v
  have hθpi : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi u v
  let dirAt (t : ℝ) : Euc (N + 1) := Real.cos (t * θ) • u + Real.sin (t * θ) • w
  have hdir_norm (t : ℝ) : ‖dirAt t‖ = 1 := by
    have hsq : ‖dirAt t‖ ^ 2 = 1 := by
      dsimp only [dirAt]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        hu, hw, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, inner_smul_right, horth]
      linarith [Real.sin_sq_add_cos_sq (t * θ)]
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (dirAt t)])
  let γ (t : ℝ) : RoundSphere N c r :=
    ofSphere ⟨c + r • dirAt t, by
      rw [Metric.mem_sphere, dist_self_add_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, hdir_norm t, mul_one]⟩
  have hx_eq : c + r • u = x.val := by
    dsimp only [u, coe_unitDir]
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
  have hy_eq : c + r • v = y.val := by
    dsimp only [v, coe_unitDir]
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
  have hdist_xy : dist x y = r * θ := by
    rw [dist_eq_mul_angle hr]
    have hxu : x.val - c = r • u := by rw [← hx_eq, add_sub_cancel_left]
    have hyv : y.val - c = r • v := by rw [← hy_eq, add_sub_cancel_left]
    rw [hxu, hyv, InnerProductGeometry.angle_smul_left_of_pos _ _ hr,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hr]
  refine ⟨γ, ?_, ?_, fun s hs t ht ↦ ?_⟩
  · apply ext; apply Subtype.ext
    simp [γ, dirAt, hx_eq, val]
  · apply ext; apply Subtype.ext
    simp [γ, dirAt, ← hv_eq, hy_eq, val]
  · rw [dist_eq_mul_angle hr, hdist_xy]
    have hsub (τ : ℝ) : (γ τ).val - c = r • dirAt τ := by
      simp [γ, val]
    rw [hsub s, hsub t, InnerProductGeometry.angle_smul_left_of_pos _ _ hr,
      InnerProductGeometry.angle_smul_right_of_pos _ _ hr]
    have hinner_st : ⟪dirAt s, dirAt t⟫ = Real.cos (|s - t| * θ) := by
      dsimp only [dirAt]
      rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, inner_smul_right,
        inner_smul_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, hu, hw, horth, real_inner_comm u w, horth]
      have hcos_diff : Real.cos (s * θ) * Real.cos (t * θ) +
          Real.sin (s * θ) * Real.sin (t * θ) = Real.cos ((s - t) * θ) := by
        rw [sub_mul, Real.cos_sub]
      have habs_cos : Real.cos (|s - t| * θ) = Real.cos ((s - t) * θ) := by
        rcases le_or_gt 0 (s - t) with hst | hst
        · rw [abs_of_nonneg hst]
        · rw [abs_of_neg hst, neg_mul, Real.cos_neg]
      linarith
    have habs_le_one : |s - t| ≤ 1 :=
      abs_sub_le_iff.mpr ⟨by linarith [hs.2, ht.1], by linarith [ht.2, hs.1]⟩
    have hang_st : InnerProductGeometry.angle (dirAt s) (dirAt t) = |s - t| * θ := by
      rw [InnerProductGeometry.angle, hdir_norm s, hdir_norm t, mul_one, div_one, hinner_st,
        Real.arccos_cos (mul_nonneg (abs_nonneg _) hθ0)
          ((mul_le_of_le_one_left hθ0 habs_le_one).trans hθpi)]
    rw [hang_st]
    ring

instance instIsGeodesicSpace [NeZero N] [Fact (0 < r)] :
    TauCeti.IsGeodesicSpace (RoundSphere N c r) :=
  isGeodesicSpace_of_pos (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)) c Fact.out

/-- **Riemannian Distance on the Unit Sphere**: on `Metric.sphere (0 : Euc (N + 1)) 1` (`1 ≤ N`)
with `TauCeti.sphereRoundMetric`, `Manifold.riemannianEDist` coincides identically with
`ENNReal.ofReal (InnerProductGeometry.angle x y)`. -/
theorem riemannianEDist_unitSphere_eq_angle (hN : 1 ≤ N)
    (x y : Metric.sphere (0 : Euc (N + 1)) 1) :
    let : Fact (Module.finrank ℝ (Euc (N + 1)) = N + 1) := ⟨finrank_euclideanSpace_fin⟩
    Manifold.riemannianEDist (𝓡 N) x y =
      ENNReal.ofReal (InnerProductGeometry.angle (x : Euc (N + 1)) (y : Euc (N + 1))) := by
  let : Fact (Module.finrank ℝ (Euc (N + 1)) = N + 1) := ⟨finrank_euclideanSpace_fin⟩
  set θ := InnerProductGeometry.angle (x : Euc (N + 1)) (y : Euc (N + 1))
  have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg _ _
  have hx1 : ‖(x : Euc (N + 1))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hy1 : ‖(y : Euc (N + 1))‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  apply le_antisymm
  · -- Upper bound: reparametrize `TauCeti.sphereGreatCircle` on `[0, 1]`.
    obtain ⟨w, hw, horth, hy_eq⟩ := exists_ortho_unit_decomp hN hx1 hy1
    let q : Metric.sphere (0 : Euc (N + 1)) 1 := ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩
    let lin : ℝ → ℝ := fun τ ↦ τ * θ
    have hlin : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 lin :=
      (contDiff_id.mul contDiff_const).contMDiff
    let γ : ℝ → Metric.sphere (0 : Euc (N + 1)) 1 := TauCeti.sphereGreatCircle x q horth ∘ lin
    have hγ : ContMDiff 𝓘(ℝ) (𝓡 N) 1 γ :=
      ((TauCeti.contMDiff_sphereGreatCircle (n := N) x q horth).of_le le_top).comp hlin
    have h0 : γ 0 = x := by simp [γ, lin]
    have h1 : γ 1 = y := by
      apply Subtype.ext
      simpa [γ, lin, q] using hy_eq.symm
    refine (Manifold.riemannianEDist_le_pathELength hγ.contMDiffOn h0 h1 zero_le_one).trans ?_
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
    calc ∫⁻ τ in Ioo (0 : ℝ) 1, ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 N) γ τ (1 : ℝ)‖ₑ
        ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal θ := by
          refine setLIntegral_mono' measurableSet_Ioo fun τ _ ↦ ?_
          have hd_lin : HasDerivAt lin θ τ := by simpa [lin] using (hasDerivAt_id τ).mul_const θ
          have hgc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 N) (TauCeti.sphereGreatCircle x q horth)
              (lin τ) :=
            ((TauCeti.contMDiff_sphereGreatCircle (n := N) x q horth).of_le le_top
              (lin τ)).mdifferentiableAt one_ne_zero
          rw [← TauCeti.Manifold.curveVelocity_apply,
            TauCeti.Manifold.curveVelocity_comp hd_lin hgc, ← ofReal_norm, norm_smul,
            TauCeti.norm_curveVelocity_sphereGreatCircle, mul_one, Real.norm_of_nonneg hθ0]
      _ = ENNReal.ofReal θ := by simp
  · -- Lower bound: smooth regularized angle `t ↦ arccos ((1 - ε) ⟪x, γ t⟫)` along any `C¹` curve.
    refine TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength fun γ h0 h1 hγ ↦ ?_
    have hlim : Tendsto (fun ε : ℝ ↦
        ENNReal.ofReal (Real.arccos ((1 - ε) * ⟪(x : Euc (N + 1)), (y : Euc (N + 1))⟫) -
          Real.arccos (1 - ε))) (𝓝[>] 0) (𝓝 (ENNReal.ofReal θ)) := by
      have hc1 : Continuous fun ε : ℝ ↦
          ENNReal.ofReal (Real.arccos ((1 - ε) * ⟪(x : Euc (N + 1)), (y : Euc (N + 1))⟫) -
            Real.arccos (1 - ε)) :=
        ENNReal.continuous_ofReal.comp
          ((Real.continuous_arccos.comp
              ((continuous_const.sub continuous_id).mul continuous_const)).sub
            (Real.continuous_arccos.comp (continuous_const.sub continuous_id)))
      have hval : Real.arccos ((1 - (0 : ℝ)) * ⟪(x : Euc (N + 1)), (y : Euc (N + 1))⟫) -
          Real.arccos (1 - (0 : ℝ)) = θ := by
        simp [θ, InnerProductGeometry.angle, hx1, hy1]
      exact (hc1.tendsto' 0 (ENNReal.ofReal θ) (by rw [hval])).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε ⟨hε, hε1⟩ ↦ ?_)
    let c_curve : ℝ → Euc (N + 1) := fun t ↦ (γ t : Euc (N + 1))
    have hc_diff : ContDiffOn ℝ 1 c_curve (Icc 0 1) :=
      contMDiffOn_iff_contDiffOn.mp (((contMDiff_coe_sphere (E := Euc (N + 1)) (n := N)
        (m := 1)).contMDiffOn (s := univ)).comp hγ (fun x _ ↦ mem_univ (γ x)))
    let u_fn : ℝ → ℝ := fun t ↦ (1 - ε) * ⟪(x : Euc (N + 1)), c_curve t⟫
    have hu_diff : ContDiffOn ℝ 1 u_fn (Icc 0 1) :=
      contDiffOn_const.mul ((innerSL ℝ (x : Euc (N + 1))).contDiff.comp_contDiffOn hc_diff)
    have hu_abs (t : ℝ) : |u_fn t| ≤ 1 - ε := by
      dsimp only [u_fn, c_curve]
      rw [abs_mul, abs_of_pos (by linarith)]
      have hgt : ‖(γ t : Euc (N + 1))‖ = 1 := mem_sphere_zero_iff_norm.mp (γ t).2
      have hcs : |⟪(x : Euc (N + 1)), (γ t : Euc (N + 1))⟫| ≤ 1 := by
        simpa [hx1, hgt] using abs_real_inner_le_norm (x : Euc (N + 1)) (γ t : Euc (N + 1))
      exact mul_le_of_le_one_right (by linarith) hcs
    have hu_ne_neg (t : ℝ) : u_fn t ≠ -1 := by linarith [(abs_le.mp (hu_abs t)).1]
    have hu_ne_pos (t : ℝ) : u_fn t ≠ 1 := by linarith [(abs_le.mp (hu_abs t)).2]
    let g : ℝ → ℝ := fun t ↦ Real.arccos (u_fn t)
    have hg_diff : ContDiffOn ℝ 1 g (Icc 0 1) := fun t ht ↦
      (Real.contDiffAt_arccos (hu_ne_neg t) (hu_ne_pos t)).comp_contDiffWithinAt t (hu_diff t ht)
    have hg0 : g 0 = Real.arccos (1 - ε) := by
      simp [g, u_fn, c_curve, h0, hx1]
    have hg1 : g 1 = Real.arccos ((1 - ε) * ⟪(x : Euc (N + 1)), (y : Euc (N + 1))⟫) := by
      simp [g, u_fn, c_curve, h1]
    have hftc := eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hg_diff zero_le_one
    have hle_enorm : ENNReal.ofReal (g 1 - g 0) ≤ ‖g 1 - g 0‖ₑ := by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    rw [← hg1, ← hg0]
    refine (hle_enorm.trans hftc).trans ?_
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
      Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
    refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
    have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hγ_mdiff := (hγ.contMDiffAt hnhds).mdifferentiableAt one_ne_zero
    have hc_hasDeriv : HasDerivAt c_curve
        (mvfderiv (𝓡 N) ((↑) : Metric.sphere (0 : Euc (N + 1)) 1 → Euc (N + 1)) (γ t)
          (TauCeti.Manifold.curveVelocity (𝓡 N) γ t)) t :=
      TauCeti.Manifold.hasDerivAt_comp_curve
        ((contMDiff_coe_sphere (E := Euc (N + 1)) (n := N) (m := 1)).mdifferentiableAt one_ne_zero)
        (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ_mdiff)
    set vel := mvfderiv (𝓡 N) ((↑) : Metric.sphere (0 : Euc (N + 1)) 1 → Euc (N + 1)) (γ t)
      (TauCeti.Manifold.curveVelocity (𝓡 N) γ t)
    have hu_hasDeriv : HasDerivAt u_fn ((1 - ε) * ⟪(x : Euc (N + 1)), vel⟫) t := by
      have hin : HasDerivAt (fun s ↦ ⟪(x : Euc (N + 1)), c_curve s⟫)
          ⟪(x : Euc (N + 1)), vel⟫ t :=
        ((innerSL ℝ (x : Euc (N + 1))).hasFDerivAt.comp_hasDerivAt t hc_hasDeriv)
      exact hin.const_mul (1 - ε)
    have hg_hasDeriv : HasDerivAt g
        (-(1 / Real.sqrt (1 - u_fn t ^ 2)) * ((1 - ε) * ⟪(x : Euc (N + 1)), vel⟫)) t :=
      (Real.hasDerivAt_arccos (hu_ne_neg t) (hu_ne_pos t)).comp t hu_hasDeriv
    have hderiv_eq : derivWithin g (Icc 0 1) t =
        -(1 / Real.sqrt (1 - u_fn t ^ 2)) * ((1 - ε) * ⟪(x : Euc (N + 1)), vel⟫) := by
      rw [derivWithin_of_mem_nhds hnhds, hg_hasDeriv.deriv]
    -- Orthogonal Cauchy–Schwarz bound: `|⟪x, vel⟫| ≤ √(1 - ⟪x, γ t⟫ ^ 2) * ‖vel‖`.
    have horth_vel : ⟪(γ t : Euc (N + 1)), vel⟫ = 0 :=
      TauCeti.inner_coe_mvfderiv_subtypeVal_sphere (γ t) (TauCeti.Manifold.curveVelocity (𝓡 N) γ t)
    have hgt_norm : ‖(γ t : Euc (N + 1))‖ = 1 := mem_sphere_zero_iff_norm.mp (γ t).2
    set α := ⟪(x : Euc (N + 1)), (γ t : Euc (N + 1))⟫
    let x_perp : Euc (N + 1) := (x : Euc (N + 1)) - α • (γ t : Euc (N + 1))
    have hx_perp_vel : ⟪x_perp, vel⟫ = ⟪(x : Euc (N + 1)), vel⟫ := by
      simp [x_perp, inner_sub_left, real_inner_smul_left, horth_vel]
    have hx_perp_sq : ‖x_perp‖ ^ 2 = 1 - α ^ 2 := by
      dsimp only [x_perp]
      rw [norm_sub_sq_real, hx1, norm_smul, Real.norm_eq_abs, hgt_norm, mul_one, sq_abs,
        inner_smul_right]
      ring
    have h1ma : 0 ≤ 1 - α ^ 2 := hx_perp_sq ▸ sq_nonneg ‖x_perp‖
    have hx_perp_norm : ‖x_perp‖ = Real.sqrt (1 - α ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg x_perp), hx_perp_sq]
    have hcs_vel : |⟪(x : Euc (N + 1)), vel⟫| ≤ Real.sqrt (1 - α ^ 2) * ‖vel‖ := by
      rw [← hx_perp_vel, ← hx_perp_norm]
      exact abs_real_inner_le_norm x_perp vel
    have h1mu : 0 < 1 - u_fn t ^ 2 := by
      have habs_u := hu_abs t
      have hsq_u : u_fn t ^ 2 ≤ (1 - ε) ^ 2 := by
        rw [← sq_abs (u_fn t)]
        exact pow_le_pow_left₀ (abs_nonneg _) habs_u 2
      nlinarith
    have hnum_le_den : (1 - ε) * Real.sqrt (1 - α ^ 2) ≤ Real.sqrt (1 - u_fn t ^ 2) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - ε), ← Real.sqrt_mul (sq_nonneg _)]
      refine Real.sqrt_le_sqrt ?_
      have hu_eq : u_fn t = (1 - ε) * α := rfl
      rw [hu_eq]
      have hle1 : (1 - ε) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hnorm_deriv : ‖derivWithin g (Icc 0 1) t‖ ≤ ‖vel‖ := by
      rw [hderiv_eq, Real.norm_eq_abs, abs_mul, abs_neg, abs_one_div,
        abs_of_pos (Real.sqrt_pos.mpr h1mu), abs_mul, abs_of_pos (by linarith),
        one_div_mul_eq_div, div_le_iff₀ (Real.sqrt_pos.mpr h1mu)]
      calc (1 - ε) * |⟪(x : Euc (N + 1)), vel⟫|
          ≤ (1 - ε) * (Real.sqrt (1 - α ^ 2) * ‖vel‖) :=
            mul_le_mul_of_nonneg_left hcs_vel (by linarith)
        _ = ((1 - ε) * Real.sqrt (1 - α ^ 2)) * ‖vel‖ := by ring
        _ ≤ Real.sqrt (1 - u_fn t ^ 2) * ‖vel‖ :=
            mul_le_mul_of_nonneg_right hnum_le_den (norm_nonneg vel)
        _ = ‖vel‖ * Real.sqrt (1 - u_fn t ^ 2) := mul_comm _ _
    have hvel_eq : ‖vel‖ = ‖mfderiv 𝓘(ℝ, ℝ) (𝓡 N) γ t (1 : ℝ)‖ := by
      rw [← TauCeti.Manifold.curveVelocity_apply, ← TauCeti.norm_tangentSpace_sphere]
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hnorm_deriv.trans_eq hvel_eq)

private def sphereTangentNorm {N : ℕ} [Fact (Module.finrank ℝ (Euc (N + 1)) = N + 1)]
    [B : RiemannianBundle (fun p : Metric.sphere (0 : Euc (N + 1)) 1 ↦ TangentSpace (𝓡 N) p)]
    (p : Metric.sphere (0 : Euc (N + 1)) 1) (v : TangentSpace (𝓡 N) p) : ℝ :=
  ‖v‖

private def sphereTangentENorm {N : ℕ} [Fact (Module.finrank ℝ (Euc (N + 1)) = N + 1)]
    [B : RiemannianBundle (fun p : Metric.sphere (0 : Euc (N + 1)) 1 ↦ TangentSpace (𝓡 N) p)]
    (p : Metric.sphere (0 : Euc (N + 1)) 1) (v : TangentSpace (𝓡 N) p) : ℝ≥0∞ :=
  ‖v‖ₑ

private def spherePathELength {N : ℕ} [Fact (Module.finrank ℝ (Euc (N + 1)) = N + 1)]
    [B : RiemannianBundle (fun p : Metric.sphere (0 : Euc (N + 1)) 1 ↦ TangentSpace (𝓡 N) p)]
    (γ : ℝ → Metric.sphere (0 : Euc (N + 1)) 1) : ℝ≥0∞ :=
  Manifold.pathELength (𝓡 N) γ 0 1

private def sphereRiemEDist {N : ℕ} [Fact (Module.finrank ℝ (Euc (N + 1)) = N + 1)]
    [B : RiemannianBundle (fun p : Metric.sphere (0 : Euc (N + 1)) 1 ↦ TangentSpace (𝓡 N) p)]
    (p q : Metric.sphere (0 : Euc (N + 1)) 1) : ℝ≥0∞ :=
  Manifold.riemannianEDist (𝓡 N) p q

private theorem sphereTangentNorm_eq_sqrt {N : ℕ} [Fact (Module.finrank ℝ (Euc (N + 1)) = N + 1)]
    [B : RiemannianBundle (fun p : Metric.sphere (0 : Euc (N + 1)) 1 ↦ TangentSpace (𝓡 N) p)]
    (p : Metric.sphere (0 : Euc (N + 1)) 1) (v : TangentSpace (𝓡 N) p) :
    sphereTangentNorm (B := B) p v = Real.sqrt (inner ℝ v v) :=
  norm_eq_sqrt_real_inner v

private theorem sphereTangentENorm_eq_ofReal {N : ℕ}
    [Fact (Module.finrank ℝ (Euc (N + 1)) = N + 1)]
    [B : RiemannianBundle (fun p : Metric.sphere (0 : Euc (N + 1)) 1 ↦ TangentSpace (𝓡 N) p)]
    (p : Metric.sphere (0 : Euc (N + 1)) 1) (v : TangentSpace (𝓡 N) p) :
    sphereTangentENorm (B := B) p v = ENNReal.ofReal (sphereTangentNorm (B := B) p v) :=
  (ofReal_norm v).symm

private theorem spherePathELength_eq_lintegral {N : ℕ}
    [Fact (Module.finrank ℝ (Euc (N + 1)) = N + 1)]
    [B : RiemannianBundle (fun p : Metric.sphere (0 : Euc (N + 1)) 1 ↦ TangentSpace (𝓡 N) p)]
    (γ : ℝ → Metric.sphere (0 : Euc (N + 1)) 1) :
    spherePathELength (B := B) γ =
      ∫⁻ t in Ioo (0 : ℝ) 1,
        sphereTangentENorm (B := B) (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 N) γ t (1 : ℝ)) :=
  Manifold.pathELength_eq_lintegral_mfderiv_Ioo

private theorem le_sphereRiemEDist {N : ℕ} [Fact (Module.finrank ℝ (Euc (N + 1)) = N + 1)]
    [B : RiemannianBundle (fun p : Metric.sphere (0 : Euc (N + 1)) 1 ↦ TangentSpace (𝓡 N) p)]
    {p q : Metric.sphere (0 : Euc (N + 1)) 1} {a : ℝ≥0∞}
    (h : ∀ γ : ℝ → Metric.sphere (0 : Euc (N + 1)) 1,
      γ 0 = p → γ 1 = q → ContMDiffOn 𝓘(ℝ) (𝓡 N) 1 γ (Icc 0 1) →
        a ≤ spherePathELength (B := B) γ) :
    a ≤ sphereRiemEDist (B := B) p q :=
  TauCeti.Manifold.le_riemannianEDist_of_forall_le_pathELength h

private theorem sphereRiemEDist_le_pathELength {N : ℕ}
    [Fact (Module.finrank ℝ (Euc (N + 1)) = N + 1)]
    [B : RiemannianBundle (fun p : Metric.sphere (0 : Euc (N + 1)) 1 ↦ TangentSpace (𝓡 N) p)]
    {γ : ℝ → Metric.sphere (0 : Euc (N + 1)) 1} {p q : Metric.sphere (0 : Euc (N + 1)) 1}
    (hγ : ContMDiffOn 𝓘(ℝ) (𝓡 N) 1 γ (Icc 0 1)) (h0 : γ 0 = p) (h1 : γ 1 = q) :
    sphereRiemEDist (B := B) p q ≤ spherePathELength (B := B) γ :=
  Manifold.riemannianEDist_le_pathELength hγ h0 h1 zero_le_one

/-- **Riemannian Distance on Spheres of Arbitrary Radius `r > 0`**: under
`TauCeti.sphereRoundMetricOfRadius r hr`, the Riemannian extended distance between the unit
directions of `x, y : RoundSphere N c r` (`1 ≤ N`) equals `ENNReal.ofReal (dist x y)`. -/
theorem riemannianEDist_sphereRoundMetricOfRadius_eq_dist (hN : 1 ≤ N)
    (c : Euc (N + 1)) (hr : 0 < r) (x y : RoundSphere N c r) :
    let : Fact (Module.finrank ℝ (Euc (N + 1)) = N + 1) := ⟨finrank_euclideanSpace_fin⟩
    letI : RiemannianBundle (fun p : Metric.sphere (0 : Euc (N + 1)) 1 ↦ TangentSpace (𝓡 N) p) :=
      ⟨(TauCeti.sphereRoundMetricOfRadius (E := Euc (N + 1)) (n := N) r hr).toRiemannianMetric⟩
    Manifold.riemannianEDist (𝓡 N) (x.unitDir hr) (y.unitDir hr) = ENNReal.ofReal (dist x y) := by
  let : Fact (Module.finrank ℝ (Euc (N + 1)) = N + 1) := ⟨finrank_euclideanSpace_fin⟩
  let B₁ : RiemannianBundle (fun p : Metric.sphere (0 : Euc (N + 1)) 1 ↦ TangentSpace (𝓡 N) p) :=
    TauCeti.instRiemannianBundleSphere
  let Bᵣ : RiemannianBundle (fun p : Metric.sphere (0 : Euc (N + 1)) 1 ↦ TangentSpace (𝓡 N) p) :=
    ⟨(TauCeti.sphereRoundMetricOfRadius (E := Euc (N + 1)) (n := N) r hr).toRiemannianMetric⟩
  -- Every tangent vector's `eNorm` under `Bᵣ` is `ENNReal.ofReal r` times its `eNorm` under `B₁`.
  have henorm_eq (p : Metric.sphere (0 : Euc (N + 1)) 1) (v : TangentSpace (𝓡 N) p) :
      sphereTangentENorm (B := Bᵣ) p v =
        ENNReal.ofReal r * sphereTangentENorm (B := B₁) p v := by
    have hinner_r : (TauCeti.sphereRoundMetricOfRadius (E := Euc (N + 1)) (n := N) r hr).inner
        p v v = r ^ 2 * @inner ℝ _ (letI := B₁; inferInstance) v v :=
      TauCeti.sphereRoundMetricOfRadius_inner hr p v v
    have hnorm_r : sphereTangentNorm (B := Bᵣ) p v = r * sphereTangentNorm (B := B₁) p v := by
      rw [sphereTangentNorm_eq_sqrt (B := Bᵣ), sphereTangentNorm_eq_sqrt (B := B₁)]
      change Real.sqrt ((TauCeti.sphereRoundMetricOfRadius (E := Euc (N + 1))
          (n := N) r hr).inner p v v) =
        r * Real.sqrt (@inner ℝ _ (letI := B₁; inferInstance) v v)
      rw [hinner_r, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
    rw [sphereTangentENorm_eq_ofReal (B := Bᵣ), sphereTangentENorm_eq_ofReal (B := B₁),
      hnorm_r, ENNReal.ofReal_mul hr.le]
  have hpath_eq (γ : ℝ → Metric.sphere (0 : Euc (N + 1)) 1) :
      spherePathELength (B := Bᵣ) γ =
        ENNReal.ofReal r * spherePathELength (B := B₁) γ := by
    rw [spherePathELength_eq_lintegral (B := Bᵣ), spherePathELength_eq_lintegral (B := B₁),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦
      henorm_eq (γ t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 N) γ t (1 : ℝ))
  have hedist_eq : sphereRiemEDist (B := Bᵣ) (x.unitDir hr) (y.unitDir hr) =
      ENNReal.ofReal r * sphereRiemEDist (B := B₁) (x.unitDir hr) (y.unitDir hr) := by
    apply le_antisymm
    · rw [← ENNReal.div_le_iff' (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top]
      refine le_sphereRiemEDist (B := B₁) fun γ h0 h1 hγ ↦ ?_
      rw [ENNReal.div_le_iff' (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top, ← hpath_eq]
      exact sphereRiemEDist_le_pathELength (B := Bᵣ) hγ h0 h1
    · refine le_sphereRiemEDist (B := Bᵣ) fun γ h0 h1 hγ ↦ ?_
      rw [hpath_eq]
      exact mul_le_mul_right (sphereRiemEDist_le_pathELength (B := B₁) hγ h0 h1) _
  have hang_eq : InnerProductGeometry.angle
      ((x.unitDir hr : Euc (N + 1))) ((y.unitDir hr : Euc (N + 1))) =
        InnerProductGeometry.angle (x.val - c) (y.val - c) := by
    simp only [coe_unitDir, InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr hr),
      InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr hr)]
  change sphereRiemEDist (B := Bᵣ) (x.unitDir hr) (y.unitDir hr) = ENNReal.ofReal (dist x y)
  have hunit : sphereRiemEDist (B := B₁) (x.unitDir hr) (y.unitDir hr) =
      ENNReal.ofReal (InnerProductGeometry.angle
        ((x.unitDir hr : Euc (N + 1))) ((y.unitDir hr : Euc (N + 1)))) :=
    riemannianEDist_unitSphere_eq_angle hN (x.unitDir hr) (y.unitDir hr)
  rw [hedist_eq, hunit, hang_eq, ← ENNReal.ofReal_mul hr.le, dist_eq_mul_angle hr]

end RoundSphere

/-! ### 4. Round Spherical Measure `roundSphereMeasure` and `SphereMMS` -/

/-- Ambient inclusion `RoundSphere N c r → Euc (N + 1)`. -/
def RoundSphere.coeEuc {N : ℕ} {c : Euc (N + 1)} {r : ℝ} (x : RoundSphere N c r) : Euc (N + 1) :=
  x.toSphere.1

theorem RoundSphere.measurableEmbedding_coeEuc {N : ℕ} {c : Euc (N + 1)} {r : ℝ} :
    MeasurableEmbedding (RoundSphere.coeEuc (N := N) (c := c) (r := r)) :=
  (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).comp
    (RoundSphere.measurableEquivSphere N c r).measurableEmbedding

/-- The $N$-dimensional round Hausdorff/surface measure on `RoundSphere N c r`. -/
def roundSphereMeasure (N : ℕ) (c : Euc (N + 1)) (r : ℝ) : Measure (RoundSphere N c r) :=
  (μHE[N] : Measure (Euc (N + 1))).comap RoundSphere.coeEuc

theorem roundSphereMeasure_apply {N : ℕ} {c : Euc (N + 1)} {r : ℝ}
    (s : Set (RoundSphere N c r)) :
    roundSphereMeasure N c r s = μHE[N] (RoundSphere.coeEuc '' s) :=
  RoundSphere.measurableEmbedding_coeEuc.comap_apply _ _

theorem map_coeEuc_roundSphereMeasure (N : ℕ) (c : Euc (N + 1)) (r : ℝ) :
    (roundSphereMeasure N c r).map RoundSphere.coeEuc =
      (μHE[N] : Measure (Euc (N + 1))).restrict (Metric.sphere c r) := by
  have hrange : Set.range (RoundSphere.coeEuc (N := N) (c := c) (r := r)) = Metric.sphere c r := by
    ext z
    simp only [Set.mem_range]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.toSphere.2, fun hz ↦ ⟨RoundSphere.ofSphere ⟨z, hz⟩, rfl⟩⟩
  rw [roundSphereMeasure, RoundSphere.measurableEmbedding_coeEuc.map_comap, hrange]

/-- On the unit sphere `RoundSphere N 0 1`, `roundSphereMeasure N 0 1` coincides with Mathlib's
cone surface measure `(volume : Measure (Euc (N + 1))).toSphere` pulled back along `toSphere`. -/
theorem roundSphereMeasure_zero_one_eq_map_toSphere (N : ℕ) :
    roundSphereMeasure N 0 1 =
      (volume : Measure (Euc (N + 1))).toSphere.map
        (RoundSphere.measurableEquivSphere N 0 1).symm := by
  have hts : (volume : Measure (Euc (N + 1))).toSphere =
      (μHE[N] : Measure (Euc (N + 1))).comap Subtype.val := by
    simpa [finrank_euclideanSpace_fin] using
      (TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure (E := Euc (N + 1)))
  ext s hs
  rw [roundSphereMeasure_apply,
    (RoundSphere.measurableEquivSphere N 0 1).symm.map_apply s, hts,
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).comap_apply]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨x, hxs, hxz⟩
    subst hxz
    refine ⟨x.toSphere, ?_, rfl⟩
    change RoundSphere.ofSphere x.toSphere ∈ s
    rwa [show RoundSphere.ofSphere x.toSphere = x by cases x; rfl]
  · rintro ⟨y, hys, rfl⟩
    exact ⟨RoundSphere.ofSphere y, hys, rfl⟩

/-- Homothetic bijection `RoundSphere N 0 1 ≃ RoundSphere N c r` (`0 < r`) sending `u` to
`c + r • u`. -/
def RoundSphere.scaleEquiv (N : ℕ) (c : Euc (N + 1)) {r : ℝ} (hr : 0 < r) :
    RoundSphere N 0 1 ≃ RoundSphere N c r where
  toFun u := ofSphere ⟨c + r • u.val, by
    have hu : ‖u.val‖ = 1 := mem_sphere_zero_iff_norm.mp u.toSphere.2
    rw [Metric.mem_sphere, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr,
      hu, mul_one]⟩
  invFun x := ofSphere (x.unitDir hr)
  left_inv u := by
    apply ext; apply Subtype.ext
    simp [unitDir, val, smul_smul, inv_mul_cancel₀ hr.ne']
  right_inv x := by
    apply ext; apply Subtype.ext
    simp [unitDir, val, smul_inv_smul₀ hr.ne']

@[simp]
theorem RoundSphere.coeEuc_scaleEquiv {N : ℕ} {c : Euc (N + 1)} {r : ℝ} (hr : 0 < r)
    (u : RoundSphere N 0 1) :
    (RoundSphere.scaleEquiv N c hr u).coeEuc = c + r • u.coeEuc := rfl

theorem RoundSphere.dist_scaleEquiv {N : ℕ} {c : Euc (N + 1)} {r : ℝ} (hr : 0 < r)
    (u₁ u₂ : RoundSphere N 0 1) :
    dist (RoundSphere.scaleEquiv N c hr u₁) (RoundSphere.scaleEquiv N c hr u₂) =
      r * dist u₁ u₂ := by
  rw [dist_eq_mul_angle hr, dist_eq_mul_angle one_pos, one_mul]
  have h1 : (scaleEquiv N c hr u₁).val - c = r • (u₁.val - 0) := by simp [scaleEquiv, val]
  have h2 : (scaleEquiv N c hr u₂).val - c = r • (u₂.val - 0) := by simp [scaleEquiv, val]
  rw [h1, h2, InnerProductGeometry.angle_smul_left_of_pos _ _ hr,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hr]

/-- Homeomorphism `RoundSphere N 0 1 ≃ₜ RoundSphere N c r` (`0 < r`). -/
def RoundSphere.scaleHomeomorph (N : ℕ) (c : Euc (N + 1)) {r : ℝ} (hr : 0 < r) :
    RoundSphere N 0 1 ≃ₜ RoundSphere N c r where
  toEquiv := RoundSphere.scaleEquiv N c hr
  continuous_toFun := by
    have hlip : LipschitzWith ⟨r, hr.le⟩ (RoundSphere.scaleEquiv N c hr) :=
      LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ by
        change dist _ _ ≤ r * dist u₁ u₂
        rw [RoundSphere.dist_scaleEquiv hr]
    exact hlip.continuous
  continuous_invFun := by
    have hlip : LipschitzWith ⟨r⁻¹, inv_nonneg.mpr hr.le⟩ (RoundSphere.scaleEquiv N c hr).symm :=
      LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
        change dist _ _ ≤ r⁻¹ * dist x₁ x₂
        have hd := RoundSphere.dist_scaleEquiv (N := N) (c := c) hr
          ((RoundSphere.scaleEquiv N c hr).symm x₁) ((RoundSphere.scaleEquiv N c hr).symm x₂)
        simp only [Equiv.apply_symm_apply] at hd
        rw [hd, inv_mul_cancel_left₀ hr.ne']
    exact hlip.continuous

/-- Rescaling identity for `roundSphereMeasure`: `σ_{c, r} = r ^ N • (scaleEquiv)_# σ_{0, 1}`. -/
theorem roundSphereMeasure_eq_smul_map (N : ℕ) (c : Euc (N + 1)) {r : ℝ} (hr : 0 < r) :
    roundSphereMeasure N c r =
      ENNReal.ofReal (r ^ N) •
        (roundSphereMeasure N 0 1).map (RoundSphere.scaleHomeomorph N c hr) := by
  have hinj : Function.Injective (RoundSphere.coeEuc (N := N) (c := c) (r := r)) :=
    RoundSphere.measurableEmbedding_coeEuc.injective
  have haff : Measurable fun z : Euc (N + 1) ↦ c + r • z :=
    (measurable_id.const_smul r).const_add c
  ext s hs
  have hmap_lhs : roundSphereMeasure N c r s =
      ((μHE[N] : Measure (Euc (N + 1))).restrict (Metric.sphere c r))
        (RoundSphere.coeEuc '' s) := by
    rw [← map_coeEuc_roundSphereMeasure,
      RoundSphere.measurableEmbedding_coeEuc.map_apply]
    congr 1
    exact (Set.preimage_image_eq s hinj).symm
  rw [hmap_lhs, TauCeti.euclideanHausdorffMeasure_restrict_sphere_eq_smul_map N c hr,
    ← map_coeEuc_roundSphereMeasure N 0 1, smul_apply, smul_apply,
    ENNReal.ofReal_pow hr.le]
  congr 1
  rw [Measure.map_map haff RoundSphere.measurableEmbedding_coeEuc.measurable,
    Measure.map_apply (RoundSphere.scaleHomeomorph N c hr).continuous.measurable hs,
    Measure.map_apply (haff.comp RoundSphere.measurableEmbedding_coeEuc.measurable)
      (RoundSphere.measurableEmbedding_coeEuc.measurableSet_image.mpr hs)]
  congr 1
  ext u
  simp only [Function.comp_apply, Set.mem_preimage, Set.mem_image]
  constructor
  · rintro ⟨x, hxs, hxu⟩
    have heq : RoundSphere.scaleHomeomorph N c hr u = x := hinj hxu.symm
    exact heq ▸ hxs
  · intro hus
    exact ⟨RoundSphere.scaleHomeomorph N c hr u, hus, rfl⟩

theorem roundSphereMeasure_univ (N : ℕ) (c : Euc (N + 1)) {r : ℝ} (hr : 0 < r) :
    roundSphereMeasure N c r Set.univ =
      ENNReal.ofReal (r ^ N * TauCeti.roundSphereVolume N) := by
  rw [roundSphereMeasure_eq_smul_map N c hr, smul_apply,
    Measure.map_apply (RoundSphere.scaleHomeomorph N c hr).continuous.measurable
      MeasurableSet.univ, Set.preimage_univ,
    roundSphereMeasure_apply, Set.image_univ]
  have hrange : Set.range (RoundSphere.coeEuc (N := N) (c := 0) (r := 1)) =
      Metric.sphere (0 : Euc (N + 1)) 1 := by
    ext z
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.toSphere.2, fun hz ↦ ⟨RoundSphere.ofSphere ⟨z, hz⟩, rfl⟩⟩
  rw [hrange, TauCeti.euclideanHausdorffMeasure_sphere_eq_ofReal_roundSphereVolume
    finrank_euclideanSpace_fin, smul_eq_mul,
    ← ENNReal.ofReal_mul (pow_nonneg hr.le N)]

theorem isFiniteMeasure_roundSphereMeasure (N : ℕ) (c : Euc (N + 1)) {r : ℝ} (hr : 0 < r) :
    IsFiniteMeasure (roundSphereMeasure N c r) :=
  ⟨by rw [roundSphereMeasure_univ N c hr]; exact ENNReal.ofReal_lt_top⟩

theorem isOpenPosMeasure_roundSphereMeasure_zero_one (N : ℕ) :
    (roundSphereMeasure N 0 1).IsOpenPosMeasure := by
  refine ⟨fun U hU ⟨x₀, hx₀⟩ ↦ ?_⟩
  rw [roundSphereMeasure_zero_one_eq_map_toSphere,
    (RoundSphere.measurableEquivSphere N 0 1).symm.map_apply]
  set S : Set (Metric.sphere (0 : Euc (N + 1)) 1) :=
    (RoundSphere.homeomorphSphere N 0 1).symm ⁻¹' U
  have hS_open : IsOpen S := hU.preimage (RoundSphere.homeomorphSphere N 0 1).symm.continuous
  have hy₀_mem : x₀.toSphere ∈ S := by
    change (RoundSphere.homeomorphSphere N 0 1).symm x₀.toSphere ∈ U
    simpa [RoundSphere.homeomorphSphere, RoundSphere.equivSphere] using hx₀
  change (volume : Measure (Euc (N + 1))).toSphere S ≠ 0
  rw [Measure.toSphere_apply' _ hS_open.measurableSet]
  obtain ⟨V, hV_open, hSV⟩ := isOpen_induced_iff.mp hS_open
  have hy₀V : (x₀.toSphere : Euc (N + 1)) ∈ V := by
    have : x₀.toSphere ∈ Subtype.val ⁻¹' V := hSV ▸ hy₀_mem
    exact this
  -- Construct an open nonempty subset `W ⊆ Ioo 0 1 • (Subtype.val '' S)` in `Euc (N + 1)`.
  let U_nz : Set (Euc (N + 1)) := {z : Euc (N + 1) | z ≠ 0}
  have hUnz : IsOpen U_nz := isOpen_ne
  let f_rad : U_nz → ℝ × Euc (N + 1) := fun z ↦ (‖z.1‖, ‖z.1‖⁻¹ • z.1)
  have hf_cont : Continuous f_rad := by
    have hnorm_ne : ∀ z : U_nz, ‖z.1‖ ≠ 0 := fun z ↦ norm_ne_zero_iff.mpr z.2
    refine Continuous.prodMk continuous_subtype_val.norm ?_
    exact (continuous_subtype_val.norm.inv₀ hnorm_ne).smul continuous_subtype_val
  let W_sub : Set U_nz := f_rad ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ V)
  have hW_open : IsOpen (Subtype.val '' W_sub) :=
    hUnz.isOpenMap_subtype_val _ ((isOpen_Ioo.prod hV_open).preimage hf_cont)
  let z₀ : Euc (N + 1) := (1 / 2 : ℝ) • (x₀.toSphere : Euc (N + 1))
  have hx₀_norm : ‖(x₀.toSphere : Euc (N + 1))‖ = 1 :=
    mem_sphere_zero_iff_norm.mp x₀.toSphere.2
  have hz₀_norm : ‖z₀‖ = 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, hx₀_norm]; norm_num
  have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hz₀_norm]; norm_num)
  have hz₀_mem : z₀ ∈ Subtype.val '' W_sub := by
    refine ⟨⟨z₀, hz₀_ne⟩, ?_, rfl⟩
    simp only [W_sub, f_rad, Set.mem_preimage, Set.mem_prod, hz₀_norm]
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    have : (1 / 2 : ℝ)⁻¹ • z₀ = (x₀.toSphere : Euc (N + 1)) := by
      dsimp only [z₀]; rw [smul_smul]; norm_num
    rw [this]
    exact hy₀V
  have hW_sub_cone : Subtype.val '' W_sub ⊆
      Ioo (0 : ℝ) 1 • ((Subtype.val : Metric.sphere (0 : Euc (N + 1)) 1 → Euc (N + 1)) '' S) := by
    rintro _ ⟨⟨z, hz⟩, ⟨ht_mem, huV⟩, rfl⟩
    let u_sph : Metric.sphere (0 : Euc (N + 1)) 1 := ⟨‖z‖⁻¹ • z, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]⟩
    have huS : u_sph ∈ S := by
      rw [← hSV]
      exact huV
    refine ⟨‖z‖, ht_mem, (u_sph : Euc (N + 1)), ⟨u_sph, huS, rfl⟩, ?_⟩
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) z
  have hvol_pos : 0 < volume (Subtype.val '' W_sub) :=
    hW_open.measure_pos volume ⟨z₀, hz₀_mem⟩
  have hcone_pos : 0 < volume
      (Ioo (0 : ℝ) 1 • ((Subtype.val : Metric.sphere (0 : Euc (N + 1)) 1 → Euc (N + 1)) '' S)) :=
    lt_of_lt_of_le hvol_pos (measure_mono hW_sub_cone)
  have hdim_ne : (Module.finrank ℝ (Euc (N + 1)) : ℝ≥0∞) ≠ 0 := by
    rw [finrank_euclideanSpace_fin]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
  exact (ENNReal.mul_pos hdim_ne hcone_pos.ne').ne'

theorem isOpenPosMeasure_roundSphereMeasure (N : ℕ) (c : Euc (N + 1)) {r : ℝ} (hr : 0 < r) :
    (roundSphereMeasure N c r).IsOpenPosMeasure := by
  have := isOpenPosMeasure_roundSphereMeasure_zero_one N
  refine ⟨fun U hU hUne ↦ ?_⟩
  rw [roundSphereMeasure_eq_smul_map N c hr, smul_apply, smul_eq_mul,
    Measure.map_apply (RoundSphere.scaleHomeomorph N c hr).continuous.measurable hU.measurableSet]
  have hpre_open : IsOpen ((RoundSphere.scaleHomeomorph N c hr) ⁻¹' U) :=
    hU.preimage (RoundSphere.scaleHomeomorph N c hr).continuous
  obtain ⟨x, hx⟩ := hUne
  have hpre_ne : ((RoundSphere.scaleHomeomorph N c hr) ⁻¹' U).Nonempty :=
    ⟨(RoundSphere.scaleHomeomorph N c hr).symm x, by simpa using hx⟩
  exact mul_ne_zero (ENNReal.ofReal_pos.mpr (pow_pos hr N)).ne'
    (hpre_open.measure_pos (roundSphereMeasure N 0 1) hpre_ne).ne'

theorem support_roundSphereMeasure_eq_univ (N : ℕ) (c : Euc (N + 1)) {r : ℝ} (hr : 0 < r) :
    (roundSphereMeasure N c r).support = Set.univ := by
  have := isOpenPosMeasure_roundSphereMeasure N c hr
  exact Measure.support_eq_univ

/-- **Bundled Round Spherical Metric-Measure Space (`SphereMMS`)**: equips `RoundSphere N c r`
(`0 < r`) with `roundSphereMeasure N c r`. -/
def SphereMMS (N : ℕ) (c : Euc (N + 1)) (r : ℝ) (hr : 0 < r) :
    TauCeti.MetricMeasureSpace (RoundSphere N c r) where
  reference := roundSphereMeasure N c r
  finite_bounded s _ :=
    have := isFiniteMeasure_roundSphereMeasure N c hr
    measure_lt_top (roundSphereMeasure N c r) s

@[simp]
theorem SphereMMS_reference (N : ℕ) (c : Euc (N + 1)) (r : ℝ) (hr : 0 < r) :
    (SphereMMS N c r hr).reference = roundSphereMeasure N c r :=
  rfl

instance instIsFiniteMeasureSphereMMS (N : ℕ) (c : Euc (N + 1)) (r : ℝ) (hr : 0 < r) :
    IsFiniteMeasure (SphereMMS N c r hr).reference :=
  isFiniteMeasure_roundSphereMeasure N c hr

instance instIsOpenPosMeasureSphereMMS (N : ℕ) (c : Euc (N + 1)) (r : ℝ) (hr : 0 < r) :
    (SphereMMS N c r hr).reference.IsOpenPosMeasure :=
  isOpenPosMeasure_roundSphereMeasure N c hr

@[simp]
theorem SphereMMS_support_eq_univ (N : ℕ) (c : Euc (N + 1)) (r : ℝ) (hr : 0 < r) :
    (SphereMMS N c r hr).support = Set.univ := by
  rw [TauCeti.MetricMeasureSpace.support_def]
  exact support_roundSphereMeasure_eq_univ N c hr

/-- Every orthogonal transformation `L : Euc (N + 1) ≃ₗᵢ[ℝ] Euc (N + 1)` induces a
`TauCeti.MeasurePreservingIsometry` of `SphereMMS N 0 1 one_pos`. -/
def RoundSphere.mapLinearIsometryEquiv {N : ℕ} (L : Euc (N + 1) ≃ₗᵢ[ℝ] Euc (N + 1)) :
    TauCeti.MeasurePreservingIsometry (SphereMMS N 0 1 one_pos) (SphereMMS N 0 1 one_pos) where
  toFun u := ofSphere ⟨L u.val, by
    rw [mem_sphere_zero_iff_norm, L.norm_map]
    exact mem_sphere_zero_iff_norm.mp u.toSphere.2⟩
  isometry := Isometry.of_dist_eq fun u₁ u₂ ↦ by
    simp only [dist_eq_mul_angle one_pos, one_mul, sub_zero, val, InnerProductGeometry.angle,
      L.inner_map_map, L.norm_map]
  measurePreserving := by
    let f : RoundSphere N 0 1 → RoundSphere N 0 1 := fun u ↦ ofSphere ⟨L u.val, by
      rw [mem_sphere_zero_iff_norm, L.norm_map]
      exact mem_sphere_zero_iff_norm.mp u.toSphere.2⟩
    have hiso : Isometry f := Isometry.of_dist_eq fun u₁ u₂ ↦ by
      simp only [f, dist_eq_mul_angle one_pos, one_mul, sub_zero, val,
        InnerProductGeometry.angle, L.inner_map_map, L.norm_map]
    let g : RoundSphere N 0 1 → RoundSphere N 0 1 := fun u ↦ ofSphere ⟨L.symm u.val, by
      rw [mem_sphere_zero_iff_norm, L.symm.norm_map]
      exact mem_sphere_zero_iff_norm.mp u.toSphere.2⟩
    refine ⟨hiso.continuous.measurable, ?_⟩
    ext s hs
    have heq_pre : f ⁻¹' s = g '' s := by
      ext u
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hu
        refine ⟨f u, hu, ?_⟩
        apply ext; apply Subtype.ext; simp [f, g, val]
      · rintro ⟨w, hw, rfl⟩
        have hfw : f (g w) = w := by
          apply ext; apply Subtype.ext; simp [f, g, val]
        rwa [hfw]
    rw [Measure.map_apply hiso.continuous.measurable hs, SphereMMS_reference,
      roundSphereMeasure_apply, roundSphereMeasure_apply, heq_pre]
    have himg : RoundSphere.coeEuc '' (g '' s) =
          L.symm '' (RoundSphere.coeEuc '' s) := by
      ext z
      simp [g, RoundSphere.coeEuc, val]
    rw [himg, L.symm.isometry.euclideanHausdorffMeasure_image]

/-! ### 5. Homothetic & Isometric Scaling of `CurvatureDimension` and `CurvatureDimensionInfinity`
-/

section HomotheticScaling

private theorem distortionSigma_eq_cases {K m t θ : ℝ} (hm : 0 < m) :
    TauCeti.distortionSigma K m t θ =
      if m * Real.pi ^ 2 ≤ K * θ ^ 2 then ⊤
      else if 0 < K * θ ^ 2 then
        ENNReal.ofReal (Real.sin (t * Real.sqrt (K * θ ^ 2 / m)) /
          Real.sin (Real.sqrt (K * θ ^ 2 / m)))
      else if K * θ ^ 2 = 0 then ENNReal.ofReal t
      else ENNReal.ofReal (Real.sinh (t * Real.sqrt (-(K * θ ^ 2 / m))) /
        Real.sinh (Real.sqrt (-(K * θ ^ 2 / m)))) := by
  split_ifs with h1 h2 h3
  · exact TauCeti.distortionSigma_eq_top_of_le hm h1
  · exact TauCeti.distortionSigma_of_pos h2 (lt_of_not_ge h1)
  · rcases mul_eq_zero.mp h3 with rfl | hθ0
    · exact TauCeti.distortionSigma_zero_left
    · rw [sq_eq_zero_iff.mp hθ0]
      exact TauCeti.distortionSigma_zero_right
  · exact TauCeti.distortionSigma_of_neg hm (lt_of_le_of_ne (le_of_not_gt h2) h3)

private theorem distortionTau_eq_cases {K N' t θ : ℝ} (hN' : 1 ≤ N') :
    TauCeti.distortionTau K N' t θ =
      if 1 < N' then
        if (N' - 1) * Real.pi ^ 2 ≤ K * θ ^ 2 then ⊤
        else ENNReal.ofReal t ^ (1 / N') *
          TauCeti.distortionSigma K (N' - 1) t θ ^ (1 - 1 / N')
      else if 0 < K * θ ^ 2 then ⊤ else ENNReal.ofReal t := by
  rcases hN'.eq_or_lt with rfl | hlt
  · rw [ite_eq_right (lt_irrefl 1)]
    split_ifs with hpos
    · exact TauCeti.distortionTau_one_eq_top_of_pos hpos
    · exact TauCeti.distortionTau_one_of_nonpos (le_of_not_gt hpos)
  · rw [ite_eq_left hlt]
    split_ifs with hpi
    · exact TauCeti.distortionTau_eq_top_of_le hlt hpi
    · exact TauCeti.distortionTau_of_one_lt hlt (lt_of_not_ge hpi)

private theorem measurable_distortionSigma_right {K m s : ℝ} (hm : 0 < m) :
    Measurable fun θ : ℝ ↦ TauCeti.distortionSigma K m s θ := by
  have hq_m : Measurable fun θ : ℝ ↦ K * θ ^ 2 :=
    (continuous_const.mul (continuous_pow 2)).measurable
  simp_rw [distortionSigma_eq_cases hm]
  have hr_pos : Measurable fun θ : ℝ ↦ Real.sqrt (K * θ ^ 2 / m) :=
    (Real.continuous_sqrt.comp ((continuous_const.mul (continuous_pow 2)).div_const m)).measurable
  have hr_neg : Measurable fun θ : ℝ ↦ Real.sqrt (-(K * θ ^ 2 / m)) :=
    (Real.continuous_sqrt.comp
      (((continuous_const.mul (continuous_pow 2)).div_const m).neg)).measurable
  have hb_pos : Measurable fun θ : ℝ ↦
      ENNReal.ofReal (Real.sin (s * Real.sqrt (K * θ ^ 2 / m)) /
        Real.sin (Real.sqrt (K * θ ^ 2 / m))) :=
    ENNReal.measurable_ofReal.comp
      (((Real.continuous_sin.measurable.comp (measurable_const.mul hr_pos))).div
        (Real.continuous_sin.measurable.comp hr_pos))
  have hb_neg : Measurable fun θ : ℝ ↦
      ENNReal.ofReal (Real.sinh (s * Real.sqrt (-(K * θ ^ 2 / m))) /
        Real.sinh (Real.sqrt (-(K * θ ^ 2 / m)))) :=
    ENNReal.measurable_ofReal.comp
      (((Real.continuous_sinh.measurable.comp (measurable_const.mul hr_neg))).div
        (Real.continuous_sinh.measurable.comp hr_neg))
  exact Measurable.ite (measurableSet_le measurable_const hq_m) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const hq_m) hb_pos
      (Measurable.ite (measurableSet_eq_fun hq_m measurable_const) measurable_const hb_neg))

private theorem measurable_distortionTau_right {K N' s : ℝ} (hN' : 1 ≤ N') :
    Measurable fun θ : ℝ ↦ TauCeti.distortionTau K N' s θ := by
  have hq_m : Measurable fun θ : ℝ ↦ K * θ ^ 2 :=
    (continuous_const.mul (continuous_pow 2)).measurable
  simp_rw [distortionTau_eq_cases hN']
  rcases hN'.eq_or_lt with rfl | hlt
  · simp only [lt_self_iff_false, ↓reduceIte]
    exact Measurable.ite (measurableSet_lt measurable_const hq_m) measurable_const measurable_const
  · simp only [hlt, ↓reduceIte]
    exact Measurable.ite (measurableSet_le measurable_const hq_m) measurable_const
      (measurable_const.mul ((measurable_distortionSigma_right (sub_pos.mpr hlt)).pow_const _))

/-- Distortion coefficient `σ` is invariant under `(K, θ) ↦ (K / r ^ 2, r * θ)`
(`0 < m`, `r ≠ 0`). -/
theorem distortionSigma_div_sq_mul {K m t θ r : ℝ} (hm : 0 < m) (hr : r ≠ 0) :
    TauCeti.distortionSigma (K / r ^ 2) m t (r * θ) = TauCeti.distortionSigma K m t θ := by
  have hprod : (K / r ^ 2) * (r * θ) ^ 2 = K * θ ^ 2 := by field_simp [hr]
  rw [distortionSigma_eq_cases hm, distortionSigma_eq_cases hm, hprod]

/-- Distortion coefficient `τ` is invariant under `(K, θ) ↦ (K / r ^ 2, r * θ)`
(`1 ≤ N'`, `r ≠ 0`). -/
theorem distortionTau_div_sq_mul {K N' t θ r : ℝ} (hN' : 1 ≤ N') (hr : r ≠ 0) :
    TauCeti.distortionTau (K / r ^ 2) N' t (r * θ) = TauCeti.distortionTau K N' t θ := by
  have hprod : (K / r ^ 2) * (r * θ) ^ 2 = K * θ ^ 2 := by field_simp [hr]
  rw [distortionTau_eq_cases hN', distortionTau_eq_cases hN', hprod]
  rcases hN'.eq_or_lt with rfl | hlt
  · rw [ite_eq_right (lt_irrefl 1), ite_eq_right (lt_irrefl 1)]
  · rw [ite_eq_left hlt, ite_eq_left hlt, distortionSigma_div_sq_mul (sub_pos.mpr hlt) hr]

/-- A homothetic similarity equivalence between two metric-measure spaces `(X, M₁)` and `(Y, M₂)`
with distance scale `r > 0` and measure scale `c > 0`. -/
structure HomotheticMMSEquiv {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y]
    [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
    (M₁ : TauCeti.MetricMeasureSpace X) (M₂ : TauCeti.MetricMeasureSpace Y)
    (r c : ℝ) where
  /-- Underlying bijection `X ≃ Y`. -/
  equiv : X ≃ Y
  /-- Strict positivity of the distance scale `r`. -/
  hr : 0 < r
  /-- Strict positivity of the measure scale `c`. -/
  hc : 0 < c
  /-- Distances scale uniformly by `r`. -/
  dist_map : ∀ x₁ x₂ : X, dist (equiv x₁) (equiv x₂) = r * dist x₁ x₂
  /-- The target reference measure is `ENNReal.ofReal c` times the pushforward of `M₁.reference`. -/
  reference_eq : M₂.reference = ENNReal.ofReal c • M₁.reference.map equiv

namespace HomotheticMMSEquiv

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
  [SecondCountableTopology X] [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y]
  [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
  {M₁ : TauCeti.MetricMeasureSpace X} {M₂ : TauCeti.MetricMeasureSpace Y}
  {r c : ℝ}

theorem lipschitz_toFun (E : HomotheticMMSEquiv M₁ M₂ r c) :
    LipschitzWith ⟨r, E.hr.le⟩ E.equiv :=
  LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    change dist _ _ ≤ r * dist x₁ x₂
    rw [E.dist_map]

theorem dist_symm (E : HomotheticMMSEquiv M₁ M₂ r c) (y₁ y₂ : Y) :
    dist (E.equiv.symm y₁) (E.equiv.symm y₂) = r⁻¹ * dist y₁ y₂ := by
  have hd := E.dist_map (E.equiv.symm y₁) (E.equiv.symm y₂)
  simp only [Equiv.apply_symm_apply] at hd
  rw [hd, inv_mul_cancel_left₀ E.hr.ne']

theorem lipschitz_invFun (E : HomotheticMMSEquiv M₁ M₂ r c) :
    LipschitzWith ⟨r⁻¹, inv_nonneg.mpr E.hr.le⟩ E.equiv.symm :=
  LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    change dist _ _ ≤ r⁻¹ * dist y₁ y₂
    rw [E.dist_symm]

/-- Induced `Homeomorph X Y`. -/
def toHomeomorph (E : HomotheticMMSEquiv M₁ M₂ r c) : X ≃ₜ Y where
  toEquiv := E.equiv
  continuous_toFun := E.lipschitz_toFun.continuous
  continuous_invFun := E.lipschitz_invFun.continuous

/-- Induced Borel `MeasurableEquiv X Y`. -/
def toMeasurableEquiv (E : HomotheticMMSEquiv M₁ M₂ r c) : X ≃ᵐ Y :=
  E.toHomeomorph.toMeasurableEquiv

theorem measurable_equiv (E : HomotheticMMSEquiv M₁ M₂ r c) : Measurable E.equiv :=
  E.toHomeomorph.continuous.measurable

theorem measurable_equiv_symm (E : HomotheticMMSEquiv M₁ M₂ r c) : Measurable E.equiv.symm :=
  E.toHomeomorph.symm.continuous.measurable

/-- Inverse homothetic equivalence with scales `r⁻¹` and `c⁻¹`. -/
def symm (E : HomotheticMMSEquiv M₁ M₂ r c) : HomotheticMMSEquiv M₂ M₁ r⁻¹ c⁻¹ where
  equiv := E.equiv.symm
  hr := inv_pos.mpr E.hr
  hc := inv_pos.mpr E.hc
  dist_map := E.dist_symm
  reference_eq := by
    ext s hs
    have hmap : (M₂.reference.map E.equiv.symm) s = M₂.reference (E.equiv '' s) := by
      rw [Measure.map_apply E.measurable_equiv_symm hs]
      congr 1
      ext y
      simp
    have hs_img : MeasurableSet (E.equiv '' s) :=
      E.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hs
    rw [smul_apply, hmap, E.reference_eq, smul_apply,
      Measure.map_apply E.measurable_equiv hs_img]
    have hpre : E.equiv ⁻¹' (E.equiv '' s) = s :=
      Set.preimage_image_eq s E.equiv.injective
    rw [hpre, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr E.hc.le),
      inv_mul_cancel₀ E.hc.ne', ENNReal.ofReal_one, one_mul]

@[simp]
theorem symm_equiv (E : HomotheticMMSEquiv M₁ M₂ r c) : E.symm.equiv = E.equiv.symm :=
  rfl

/-- Every bijective `MeasurePreservingIsometry` gives a `HomotheticMMSEquiv` with `r = 1, c = 1`.
-/
def ofMeasurePreservingIsometry (f : TauCeti.MeasurePreservingIsometry M₁ M₂)
    (hbij : Function.Bijective f) : HomotheticMMSEquiv M₁ M₂ 1 1 where
  equiv := Equiv.ofBijective f hbij
  hr := one_pos
  hc := one_pos
  dist_map x₁ x₂ := by
    change dist (f x₁) (f x₂) = 1 * dist x₁ x₂
    rw [one_mul]
    exact f.isometry.dist_eq x₁ x₂
  reference_eq := by
    have heq : (Equiv.ofBijective f hbij : X → Y) = f := rfl
    rw [ENNReal.ofReal_one, one_smul, heq]
    exact f.measurePreserving.map_eq.symm

theorem edist_map (E : HomotheticMMSEquiv M₁ M₂ r c) (x₁ x₂ : X) :
    edist (E.equiv x₁) (E.equiv x₂) = ENNReal.ofReal r * edist x₁ x₂ := by
  rw [edist_dist, edist_dist, E.dist_map, ENNReal.ofReal_mul E.hr.le]

theorem isBounded_image_iff (E : HomotheticMMSEquiv M₁ M₂ r c) {s : Set X} :
    Bornology.IsBounded (E.equiv '' s) ↔ Bornology.IsBounded s := by
  refine ⟨fun h ↦ ?_, E.lipschitz_toFun.isBounded_image⟩
  have himg : E.equiv.symm '' (E.equiv '' s) = s := Set.image_image E.equiv.symm E.equiv s ▸ by simp
  exact himg ▸ E.lipschitz_invFun.isBounded_image h

theorem absCont_map_iff (E : HomotheticMMSEquiv M₁ M₂ r c) {μ : Measure X} :
    μ.map E.equiv ≪ M₂.reference ↔ μ ≪ M₁.reference := by
  have heq_fn : (E.equiv : X → Y) = E.toMeasurableEquiv := rfl
  constructor
  · intro hac s hs0
    have h1 : M₂.reference (E.equiv '' s) = 0 := by
      rw [E.reference_eq, smul_apply, heq_fn, E.toMeasurableEquiv.map_apply]
      have hpre : E.toMeasurableEquiv ⁻¹' (E.toMeasurableEquiv '' s) = s :=
        Set.preimage_image_eq s E.equiv.injective
      simp [hpre, hs0]
    have h2 : (μ.map E.equiv) (E.equiv '' s) = 0 := hac h1
    rw [heq_fn, E.toMeasurableEquiv.map_apply] at h2
    have hpre : E.toMeasurableEquiv ⁻¹' (E.toMeasurableEquiv '' s) = s :=
      Set.preimage_image_eq s E.equiv.injective
    rwa [hpre] at h2
  · intro hac A hA0
    rw [E.reference_eq, smul_apply, smul_eq_mul, mul_eq_zero] at hA0
    have hmap0 := hA0.resolve_left (ENNReal.ofReal_pos.mpr E.hc).ne'
    rw [heq_fn, E.toMeasurableEquiv.map_apply] at hmap0 ⊢
    exact hac hmap0

theorem support_map (E : HomotheticMMSEquiv M₁ M₂ r c) (μ : Measure X) :
    (μ.map E.equiv).support = E.equiv '' μ.support := by
  ext y
  simp only [Measure.mem_support_iff_forall, Set.mem_image]
  constructor
  · intro hy
    refine ⟨E.equiv.symm y, fun U hU ↦ ?_, E.equiv.apply_symm_apply y⟩
    have himg : E.toHomeomorph '' U ∈ 𝓝 y := by
      have : E.toHomeomorph (E.equiv.symm y) = y := E.equiv.apply_symm_apply y
      rw [← this]
      exact E.toHomeomorph.isOpenMap.image_mem_nhds hU
    have hpos := hy (E.toHomeomorph '' U) himg
    have heq : (μ.map E.equiv) (E.toHomeomorph '' U) = μ U := by
      change (μ.map E.toMeasurableEquiv) (E.toHomeomorph '' U) = μ U
      rw [E.toMeasurableEquiv.map_apply]
      congr 1
      exact Set.preimage_image_eq U E.equiv.injective
    rwa [heq] at hpos
  · rintro ⟨x, hx, rfl⟩ V hV
    have hpre : E.equiv ⁻¹' V ∈ 𝓝 x := E.toHomeomorph.continuous.continuousAt hV
    have heq : (μ.map E.equiv) V = μ (E.equiv ⁻¹' V) := by
      change (μ.map E.toMeasurableEquiv) V = μ (E.toMeasurableEquiv ⁻¹' V)
      exact E.toMeasurableEquiv.map_apply V
    rw [heq]
    exact hx _ hpre

/-- Pushforward of probability measures along `E`. -/
def mapProb (E : HomotheticMMSEquiv M₁ M₂ r c) (μ : ProbabilityMeasure X) : ProbabilityMeasure Y :=
  ⟨(μ : Measure X).map E.equiv,
    ⟨by rw [Measure.map_apply E.measurable_equiv MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩⟩

@[simp]
theorem coe_mapProb (E : HomotheticMMSEquiv M₁ M₂ r c) (μ : ProbabilityMeasure X) :
    ((E.mapProb μ : ProbabilityMeasure Y) : Measure Y) = (μ : Measure X).map E.equiv :=
  rfl

theorem wassersteinEDist_map (E : HomotheticMMSEquiv M₁ M₂ r c) (p : ℝ≥0∞)
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) (μ ν : Measure X) :
    TauCeti.wassersteinEDist p (μ.map E.equiv) (ν.map E.equiv) =
      ENNReal.ofReal r * TauCeti.wassersteinEDist p μ ν := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let eProd : X × X ≃ᵐ Y × Y := E.toMeasurableEquiv.prodCongr E.toMeasurableEquiv
  have hcoup_iff (q₀ : Measure (X × X)) :
      TauCeti.IsCoupling (q₀.map eProd) (μ.map E.equiv) (ν.map E.equiv) ↔
        TauCeti.IsCoupling q₀ μ ν := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · have h1 := congrArg (Measure.map E.equiv.symm) h.fst_eq
        rw [Measure.fst, Measure.map_map measurable_fst eProd.measurable,
          Measure.map_map E.measurable_equiv_symm (measurable_fst.comp eProd.measurable),
          Measure.map_map E.measurable_equiv_symm E.measurable_equiv] at h1
        have hcomp1 : (E.equiv.symm ∘ Prod.fst ∘ eProd : X × X → X) = Prod.fst := by
          ext z
          change E.equiv.symm (E.equiv z.1) = z.1
          exact E.equiv.symm_apply_apply z.1
        have hcomp2 : (E.equiv.symm ∘ E.equiv : X → X) = id := funext E.equiv.symm_apply_apply
        rw [hcomp1, hcomp2, Measure.map_id] at h1
        exact h1
      · have h1 := congrArg (Measure.map E.equiv.symm) h.snd_eq
        rw [Measure.snd, Measure.map_map measurable_snd eProd.measurable,
          Measure.map_map E.measurable_equiv_symm (measurable_snd.comp eProd.measurable),
          Measure.map_map E.measurable_equiv_symm E.measurable_equiv] at h1
        have hcomp1 : (E.equiv.symm ∘ Prod.snd ∘ eProd : X × X → X) = Prod.snd := by
          ext z
          change E.equiv.symm (E.equiv z.2) = z.2
          exact E.equiv.symm_apply_apply z.2
        have hcomp2 : (E.equiv.symm ∘ E.equiv : X → X) = id := funext E.equiv.symm_apply_apply
        rw [hcomp1, hcomp2, Measure.map_id] at h1
        exact h1
    · intro h
      refine ⟨?_, ?_⟩
      · rw [Measure.fst, Measure.map_map measurable_fst eProd.measurable]
        have hcomp : (Prod.fst ∘ eProd : X × X → Y) = E.equiv ∘ Prod.fst := rfl
        rw [hcomp, ← Measure.map_map E.measurable_equiv measurable_fst,
          ← Measure.fst, h.fst_eq]
      · rw [Measure.snd, Measure.map_map measurable_snd eProd.measurable]
        have hcomp : (Prod.snd ∘ eProd : X × X → Y) = E.equiv ∘ Prod.snd := rfl
        rw [hcomp, ← Measure.map_map E.measurable_equiv measurable_snd,
          ← Measure.snd, h.snd_eq]
  have hcost_map (q₀ : Measure (X × X)) :
      ∫⁻ w, edist w.1 w.2 ^ p.toReal ∂(q₀.map eProd) =
        ENNReal.ofReal r ^ p.toReal * ∫⁻ z, edist z.1 z.2 ^ p.toReal ∂q₀ := by
    rw [MeasureTheory.lintegral_map_equiv _ eProd]
    have hpt (z : X × X) : edist (eProd z).1 (eProd z).2 ^ p.toReal =
        ENNReal.ofReal r ^ p.toReal * edist z.1 z.2 ^ p.toReal := by
      change edist (E.equiv z.1) (E.equiv z.2) ^ p.toReal = _
      rw [E.edist_map, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
    simp_rw [hpt]
    exact lintegral_const_mul _ (measurable_edist.pow_const _)
  have htc : TauCeti.transportCost (fun w : Y × Y ↦ edist w.1 w.2 ^ p.toReal)
      (μ.map E.equiv) (ν.map E.equiv) =
      ENNReal.ofReal r ^ p.toReal *
        TauCeti.transportCost (fun z : X × X ↦ edist z.1 z.2 ^ p.toReal) μ ν := by
    apply le_antisymm
    · rw [← ENNReal.div_le_iff'
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr E.hr) ENNReal.ofReal_ne_top).ne'
        (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top)]
      refine TauCeti.le_transportCost fun q₀ hq₀ ↦ ?_
      rw [ENNReal.div_le_iff'
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr E.hr) ENNReal.ofReal_ne_top).ne'
        (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top), ← hcost_map]
      exact TauCeti.transportCost_le_lintegral ((hcoup_iff q₀).mpr hq₀) _
    · refine TauCeti.le_transportCost fun q' hq' ↦ ?_
      let q₀ : Measure (X × X) := q'.map eProd.symm
      have hq_eq : q₀.map eProd = q' := by
        dsimp only [q₀]
        rw [Measure.map_map eProd.measurable eProd.symm.measurable]
        simp
      have hq₀ : TauCeti.IsCoupling q₀ μ ν := (hcoup_iff q₀).mp (hq_eq ▸ hq')
      rw [← hq_eq, hcost_map]
      exact mul_le_mul_right (TauCeti.transportCost_le_lintegral hq₀ _) _
  have hrpow : (TauCeti.wassersteinEDist p (μ.map E.equiv) (ν.map E.equiv)) ^ p.toReal =
      (ENNReal.ofReal r * TauCeti.wassersteinEDist p μ ν) ^ p.toReal := by
    rw [TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hp_top,
      ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
      TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hp_top, htc]
  have h1 := congrArg (fun u : ℝ≥0∞ ↦ u ^ p.toReal⁻¹) hrpow
  simpa only [← ENNReal.rpow_mul, mul_inv_cancel₀ hp_pos.ne', ENNReal.rpow_one] using h1

/-- Induced map on `WassersteinSpace 2`. -/
def mapW2 (E : HomotheticMMSEquiv M₁ M₂ r c)
    (μ : TauCeti.WassersteinSpace 2 X) : TauCeti.WassersteinSpace 2 Y :=
  TauCeti.WassersteinSpace.mk (E.mapProb μ) (by
    let x₀ : X := Classical.choice (μ : ProbabilityMeasure X).nonempty
    have hμ_fin : TauCeti.wassersteinEDist 2 (Measure.dirac x₀)
        ((μ : ProbabilityMeasure X) : Measure X) ≠ ∞ :=
      (TauCeti.hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top measurable_edist x₀ _).mp
        μ.hasFiniteMoment
    have hdir : Measure.dirac (E.equiv x₀) = (Measure.dirac x₀).map E.equiv := by
      ext s hs
      rw [Measure.map_apply E.measurable_equiv hs]
      by_cases hx : E.equiv x₀ ∈ s <;> simp [hx]
    have hfin : TauCeti.wassersteinEDist 2 (Measure.dirac (E.equiv x₀))
        (((E.mapProb μ : ProbabilityMeasure Y) : Measure Y)) ≠ ∞ := by
      rw [hdir, E.coe_mapProb,
        E.wassersteinEDist_map 2 two_ne_zero ENNReal.ofNat_ne_top]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ_fin
    exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_dirac_ne_top measurable_edist
      (E.equiv x₀) _).mpr hfin)

@[simp]
theorem coe_mapW2 (E : HomotheticMMSEquiv M₁ M₂ r c) (μ : TauCeti.WassersteinSpace 2 X) :
    ((E.mapW2 μ : ProbabilityMeasure Y) : Measure Y) =
      ((μ : ProbabilityMeasure X) : Measure X).map E.equiv := by
  simp [mapW2]

theorem dist_mapW2 (E : HomotheticMMSEquiv M₁ M₂ r c) (μ ν : TauCeti.WassersteinSpace 2 X) :
    dist (E.mapW2 μ) (E.mapW2 ν) = r * dist μ ν := by
  have hed : edist (E.mapW2 μ) (E.mapW2 ν) = ENNReal.ofReal (r * dist μ ν) := by
    rw [TauCeti.WassersteinSpace.edist_def, E.coe_mapW2, E.coe_mapW2,
      E.wassersteinEDist_map 2 two_ne_zero ENNReal.ofNat_ne_top,
      ← TauCeti.WassersteinSpace.edist_def, edist_dist,
      ENNReal.ofReal_mul E.hr.le]
  rw [edist_dist] at hed
  exact (ENNReal.ofReal_eq_ofReal_iff dist_nonneg (mul_nonneg E.hr.le dist_nonneg)).mp hed

theorem isGeodesicSegment_mapW2 (E : HomotheticMMSEquiv M₁ M₂ r c)
    {γ : ℝ → TauCeti.WassersteinSpace 2 X}
    {μ₀ μ₁ : TauCeti.WassersteinSpace 2 X} (hγ : TauCeti.IsGeodesicSegment γ μ₀ μ₁) :
    TauCeti.IsGeodesicSegment (fun t ↦ E.mapW2 (γ t)) (E.mapW2 μ₀) (E.mapW2 μ₁) := by
  refine ⟨by rw [hγ.source], by rw [hγ.target], fun s hs t ht ↦ ?_⟩
  rw [E.dist_mapW2, E.dist_mapW2, hγ.dist_eq s hs t ht]
  ring

theorem isOptimalCoupling_map (E : HomotheticMMSEquiv M₁ M₂ r c)
    {μ ν : Measure X} {q : Measure (X × X)}
    (hq : TauCeti.IsOptimalCoupling (fun z : X × X ↦ edist z.1 z.2 ^ (2 : ℝ)) q μ ν) :
    TauCeti.IsOptimalCoupling (fun w : Y × Y ↦ edist w.1 w.2 ^ (2 : ℝ))
      (q.map (E.toMeasurableEquiv.prodCongr E.toMeasurableEquiv))
      (μ.map E.equiv) (ν.map E.equiv) := by
  let eProd := E.toMeasurableEquiv.prodCongr E.toMeasurableEquiv
  have hcoup : TauCeti.IsCoupling (q.map eProd) (μ.map E.equiv) (ν.map E.equiv) := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst, Measure.map_map measurable_fst eProd.measurable]
      have hcomp : (Prod.fst ∘ eProd : X × X → Y) = E.equiv ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map E.measurable_equiv measurable_fst,
        ← Measure.fst, hq.toIsCoupling.fst_eq]
    · rw [Measure.snd, Measure.map_map measurable_snd eProd.measurable]
      have hcomp : (Prod.snd ∘ eProd : X × X → Y) = E.equiv ∘ Prod.snd := rfl
      rw [hcomp, ← Measure.map_map E.measurable_equiv measurable_snd,
        ← Measure.snd, hq.toIsCoupling.snd_eq]
  refine TauCeti.isOptimalCoupling_iff.mpr ⟨hcoup, fun σ hσ ↦ ?_⟩
  let σ₀ : Measure (X × X) := σ.map eProd.symm
  have hσ_eq : σ₀.map eProd = σ := by
    dsimp only [σ₀]
    rw [Measure.map_map eProd.measurable eProd.symm.measurable]; simp
  have hσ₀ : TauCeti.IsCoupling σ₀ μ ν := by
    refine ⟨?_, ?_⟩
    · have h1 := congrArg (Measure.map E.equiv.symm) hσ.fst_eq
      rw [Measure.fst, Measure.map_map E.measurable_equiv_symm measurable_fst,
        Measure.map_map E.measurable_equiv_symm E.measurable_equiv] at h1
      have hcomp2 : (E.equiv.symm ∘ E.equiv : X → X) = id := funext E.equiv.symm_apply_apply
      rw [hcomp2, Measure.map_id] at h1
      rw [Measure.fst, Measure.map_map measurable_fst eProd.symm.measurable]
      exact h1
    · have h1 := congrArg (Measure.map E.equiv.symm) hσ.snd_eq
      rw [Measure.snd, Measure.map_map E.measurable_equiv_symm measurable_snd,
        Measure.map_map E.measurable_equiv_symm E.measurable_equiv] at h1
      have hcomp2 : (E.equiv.symm ∘ E.equiv : X → X) = id := funext E.equiv.symm_apply_apply
      rw [hcomp2, Measure.map_id] at h1
      rw [Measure.snd, Measure.map_map measurable_snd eProd.symm.measurable]
      exact h1
  have hscale (q₀ : Measure (X × X)) :
      ∫⁻ w, edist w.1 w.2 ^ (2 : ℝ) ∂(q₀.map eProd) =
        ENNReal.ofReal r ^ (2 : ℝ) * ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂q₀ := by
    rw [MeasureTheory.lintegral_map_equiv _ eProd]
    have hpt (z : X × X) : edist (eProd z).1 (eProd z).2 ^ (2 : ℝ) =
        ENNReal.ofReal r ^ (2 : ℝ) * edist z.1 z.2 ^ (2 : ℝ) := by
      change edist (E.equiv z.1) (E.equiv z.2) ^ (2 : ℝ) = _
      rw [E.edist_map, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two]
    simp_rw [hpt]
    exact lintegral_const_mul _ (measurable_edist.pow_const _)
  rw [← hσ_eq, hscale q, hscale σ₀]
  exact mul_le_mul_right (hq.lintegral_le hσ₀) _

/-- Radon–Nikodym derivative under `E`: for `μ ≪ M₁.reference`,
`(μ.map E.equiv).rnDeriv M₂.reference (E.equiv x) = c⁻¹ * μ.rnDeriv M₁.reference x`
`M₁.reference`-a.e. -/
theorem ae_rnDeriv_map (E : HomotheticMMSEquiv M₁ M₂ r c) {μ : Measure X} [SFinite μ]
    (hμ : μ ≪ M₁.reference) :
    ∀ᵐ x ∂M₁.reference,
      (μ.map E.equiv).rnDeriv M₂.reference (E.equiv x) =
        ENNReal.ofReal c⁻¹ * μ.rnDeriv M₁.reference x := by
  let g : Y → ℝ≥0∞ := fun y ↦ ENNReal.ofReal c⁻¹ * μ.rnDeriv M₁.reference (E.equiv.symm y)
  have hg_meas : Measurable g :=
    measurable_const.mul ((Measure.measurable_rnDeriv μ M₁.reference).comp
      E.measurable_equiv_symm)
  have hwd : M₂.reference.withDensity g = μ.map E.equiv := by
    ext A hA
    rw [withDensity_apply _ hA, E.reference_eq, Measure.restrict_smul, lintegral_smul_measure,
      smul_eq_mul, Measure.map_apply E.measurable_equiv hA]
    have hmap_eq : (M₁.reference.map E.equiv).restrict A =
        ((M₁.reference.restrict (E.equiv ⁻¹' A)).map E.toMeasurableEquiv) := by
      ext B hB
      have hpreB : MeasurableSet (E.toMeasurableEquiv ⁻¹' B) := E.measurable_equiv hB
      rw [Measure.restrict_apply hB, Measure.map_apply E.measurable_equiv (hB.inter hA),
        E.toMeasurableEquiv.map_apply, Measure.restrict_apply hpreB]
      rfl
    rw [hmap_eq, MeasureTheory.lintegral_map_equiv _ E.toMeasurableEquiv]
    have hpt (x : X) :
        g (E.toMeasurableEquiv x) = ENNReal.ofReal c⁻¹ * μ.rnDeriv M₁.reference x := by
      simp [g, toMeasurableEquiv, toHomeomorph]
    simp_rw [hpt]
    rw [lintegral_const_mul _ (Measure.measurable_rnDeriv _ _), ← mul_assoc,
      ← ENNReal.ofReal_mul E.hc.le, mul_inv_cancel₀ E.hc.ne', ENNReal.ofReal_one, one_mul,
      ← withDensity_apply _ (E.measurable_equiv hA),
      Measure.withDensity_rnDeriv_eq _ _ hμ]
  have hrn_y := Measure.rnDeriv_withDensity M₂.reference hg_meas
  rw [hwd] at hrn_y
  -- Pull back the `M₂.reference`-a.e. equality along `E.equiv`.
  have hmeas_bad : MeasurableSet {y : Y | (μ.map E.equiv).rnDeriv M₂.reference y ≠ g y} :=
    (measurableSet_eq_fun (Measure.measurable_rnDeriv _ _) hg_meas).compl
  have hnull : M₂.reference {y : Y | (μ.map E.equiv).rnDeriv M₂.reference y ≠ g y} = 0 :=
    ae_iff.mp hrn_y
  have hsmul_null : (ENNReal.ofReal c • M₁.reference.map E.equiv)
      {y : Y | (μ.map E.equiv).rnDeriv M₂.reference y ≠ g y} = 0 := by
    rwa [← E.reference_eq]
  rw [smul_apply, smul_eq_mul, mul_eq_zero] at hsmul_null
  have hmap_null := hsmul_null.resolve_left (ENNReal.ofReal_pos.mpr E.hc).ne'
  rw [Measure.map_apply E.measurable_equiv hmeas_bad] at hmap_null
  refine ae_iff.mpr ?_
  rw [← hmap_null]
  congr 1
  ext x
  simp [g]

/-- Rényi entropy scaling under `E` (`0 < N'`):
`S_{N'}(μ.map E.equiv | M₂) = c ^ (1 / N') * S_{N'}(μ | M₁)` for `μ ≪ M₁.reference`. -/
theorem renyiEntropy_map (E : HomotheticMMSEquiv M₁ M₂ r c) {N' : ℝ} (hN' : 0 < N')
    {μ : Measure X} [IsFiniteMeasure μ] (hμ : μ ≪ M₁.reference) :
    TauCeti.renyiEntropy N' M₂.reference (μ.map E.equiv) =
      ((ENNReal.ofReal (c ^ N'⁻¹) : ℝ≥0∞) : EReal) * TauCeti.renyiEntropy N' M₁.reference μ := by
  rw [TauCeti.renyiEntropy_eq_neg_lintegral hN', TauCeti.renyiEntropy_eq_neg_lintegral hN',
    E.reference_eq, lintegral_smul_measure, smul_eq_mul]
  have hmap_int : ∫⁻ y, (μ.map E.equiv).rnDeriv (ENNReal.ofReal c • M₁.reference.map E.equiv) y *
      (μ.map E.equiv).rnDeriv (ENNReal.ofReal c • M₁.reference.map E.equiv) y ^ (-N'⁻¹)
      ∂(M₁.reference.map E.equiv) =
    ∫⁻ x, (μ.map E.equiv).rnDeriv M₂.reference (E.equiv x) *
      (μ.map E.equiv).rnDeriv M₂.reference (E.equiv x) ^ (-N'⁻¹) ∂M₁.reference := by
    rw [← E.reference_eq]
    exact MeasureTheory.lintegral_map_equiv _ E.toMeasurableEquiv
  rw [hmap_int]
  have hcongr : ∫⁻ x, (μ.map E.equiv).rnDeriv M₂.reference (E.equiv x) *
      (μ.map E.equiv).rnDeriv M₂.reference (E.equiv x) ^ (-N'⁻¹) ∂M₁.reference =
    (ENNReal.ofReal c⁻¹ * ENNReal.ofReal c⁻¹ ^ (-N'⁻¹)) *
      ∫⁻ x, μ.rnDeriv M₁.reference x * μ.rnDeriv M₁.reference x ^ (-N'⁻¹) ∂M₁.reference := by
    rw [← lintegral_const_mul (ENNReal.ofReal c⁻¹ * ENNReal.ofReal c⁻¹ ^ (-N'⁻¹))
      (f := fun x ↦ μ.rnDeriv M₁.reference x * μ.rnDeriv M₁.reference x ^ (-N'⁻¹))
      ((Measure.measurable_rnDeriv _ _).mul
        ((Measure.measurable_rnDeriv _ _).pow_const _))]
    refine lintegral_congr_ae ((E.ae_rnDeriv_map hμ).mono fun x hx ↦ ?_)
    dsimp only
    rw [hx]
    rcases eq_or_ne (μ.rnDeriv M₁.reference x) 0 with h0 | h0
    · simp [h0]
    rcases eq_or_ne (μ.rnDeriv M₁.reference x) ∞ with htop | htop
    · have hneg : -N'⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr hN')
      simp [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr E.hc)).ne',
        ENNReal.top_rpow_of_neg hneg]
    rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top htop]
    ring
  rw [hcongr, ← mul_assoc]
  have hc_pow : ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * ENNReal.ofReal c⁻¹ ^ (-N'⁻¹)) =
      ENNReal.ofReal (c ^ N'⁻¹) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul E.hc.le, mul_inv_cancel₀ E.hc.ne',
      ENNReal.ofReal_one, one_mul, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr E.hc),
      Real.inv_rpow E.hc.le, Real.rpow_neg E.hc.le, inv_inv]
  rw [hc_pow, EReal.coe_ennreal_mul, mul_neg]

/-- **Homothetic Scaling of `CurvatureDimension`**: if `M₁` satisfies `CD(K, N)` (`1 ≤ N`), then
`M₂` satisfies `CD(K / r ^ 2, N)`. -/
theorem curvatureDimension (E : HomotheticMMSEquiv M₁ M₂ r c) {K N : ℝ} (hN : 1 ≤ N)
    (hCD : M₁.CurvatureDimension K N) :
    M₂.CurvatureDimension (K / r ^ 2) N := by
  rw [TauCeti.MetricMeasureSpace.curvatureDimension_iff] at hCD ⊢
  intro ν₀ ν₁ hac₀ hac₁ hb₀ hb₁
  let μ₀ : TauCeti.WassersteinSpace 2 X := E.symm.mapW2 ν₀
  let μ₁ : TauCeti.WassersteinSpace 2 X := E.symm.mapW2 ν₁
  have hcomp_id : (E.equiv ∘ E.equiv.symm : Y → Y) = id := funext E.equiv.apply_symm_apply
  have hν₀_eq : E.mapW2 μ₀ = ν₀ := by
    apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
    rw [E.coe_mapW2, E.symm.coe_mapW2]
    change (((ν₀ : ProbabilityMeasure Y) : Measure Y).map E.equiv.symm).map E.equiv = _
    rw [Measure.map_map E.measurable_equiv E.measurable_equiv_symm, hcomp_id, Measure.map_id]
  have hν₁_eq : E.mapW2 μ₁ = ν₁ := by
    apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
    rw [E.coe_mapW2, E.symm.coe_mapW2]
    change (((ν₁ : ProbabilityMeasure Y) : Measure Y).map E.equiv.symm).map E.equiv = _
    rw [Measure.map_map E.measurable_equiv E.measurable_equiv_symm, hcomp_id, Measure.map_id]
  have hac_μ₀ : ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ M₁.reference := by
    rw [← E.absCont_map_iff, ← E.coe_mapW2, hν₀_eq]; exact hac₀
  have hac_μ₁ : ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ M₁.reference := by
    rw [← E.absCont_map_iff, ← E.coe_mapW2, hν₁_eq]; exact hac₁
  have hb_μ₀ : Bornology.IsBounded ((μ₀ : ProbabilityMeasure X) : Measure X).support := by
    rw [← E.isBounded_image_iff, ← E.support_map, ← E.coe_mapW2, hν₀_eq]; exact hb₀
  have hb_μ₁ : Bornology.IsBounded ((μ₁ : ProbabilityMeasure X) : Measure X).support := by
    rw [← E.isBounded_image_iff, ← E.support_map, ← E.coe_mapW2, hν₁_eq]; exact hb₁
  obtain ⟨q, hq, γ, hγ, hall⟩ := hCD hac_μ₀ hac_μ₁ hb_μ₀ hb_μ₁
  let eProd := E.toMeasurableEquiv.prodCongr E.toMeasurableEquiv
  refine ⟨q.map eProd, ?_, fun t ↦ E.mapW2 (γ t), ?_, fun t ht ↦ ?_⟩
  · have hq' := E.isOptimalCoupling_map hq
    rwa [← E.coe_mapW2 μ₀, ← E.coe_mapW2 μ₁, hν₀_eq, hν₁_eq] at hq'
  · have hγ' := E.isGeodesicSegment_mapW2 hγ
    rwa [hν₀_eq, hν₁_eq] at hγ'
  · obtain ⟨hac_t, hb_t, hS⟩ := hall t ht
    refine ⟨by rw [E.coe_mapW2, E.absCont_map_iff]; exact hac_t,
      by rw [E.coe_mapW2, E.support_map, E.isBounded_image_iff]; exact hb_t, fun N' hN' ↦ ?_⟩
    have hN'1 : 1 ≤ N' := hN.trans hN'
    have hN'0 : 0 < N' := zero_lt_one.trans_le hN'1
    rw [E.coe_mapW2, E.renyiEntropy_map hN'0 hac_t, MeasureTheory.lintegral_map_equiv _ eProd]
    -- Identify the `q`-a.e. Radon–Nikodym factors on `X × X`.
    have hfst_eq : q.map Prod.fst = ((μ₀ : ProbabilityMeasure X) : Measure X) := by
      rw [← hq.toIsCoupling.fst_eq, Measure.fst]
    have hsnd_eq : q.map Prod.snd = ((μ₁ : ProbabilityMeasure X) : Measure X) := by
      rw [← hq.toIsCoupling.snd_eq, Measure.snd]
    have hae₀ : ∀ᵐ z ∂q, ((ν₀ : ProbabilityMeasure Y) : Measure Y).rnDeriv M₂.reference
        (E.equiv z.1) ^ (-N'⁻¹) =
        ENNReal.ofReal (c ^ N'⁻¹) *
          ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.1 ^ (-N'⁻¹) := by
      have hae_x := hac_μ₀.ae_le (E.ae_rnDeriv_map hac_μ₀)
      have hae_z : ∀ᵐ z ∂q,
          (((μ₀ : ProbabilityMeasure X) : Measure X).map E.equiv).rnDeriv M₂.reference
            (E.equiv z.1) =
            ENNReal.ofReal c⁻¹ * ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv
              M₁.reference z.1 :=
        ae_of_ae_map measurable_fst.aemeasurable (by rwa [hfst_eq])
      have hae_fin : ∀ᵐ z ∂q,
          ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.1 < ∞ :=
        ae_of_ae_map measurable_fst.aemeasurable (by
          rw [hfst_eq]
          exact hac_μ₀.ae_le
            (((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv_lt_top M₁.reference))
      filter_upwards [hae_z, hae_fin] with z hz hfin
      have hν_map : ((ν₀ : ProbabilityMeasure Y) : Measure Y) =
          ((μ₀ : ProbabilityMeasure X) : Measure X).map E.equiv := by
        rw [← hν₀_eq, E.coe_mapW2]
      rw [hν_map, hz]
      rcases eq_or_ne (((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.1) 0
        with h0 | h0
      · have hneg : -N'⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr hN'0)
        rw [h0, mul_zero, ENNReal.zero_rpow_of_neg hneg,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos E.hc _)).ne']
      rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hfin.ne,
        ENNReal.ofReal_rpow_of_pos (inv_pos.mpr E.hc), Real.inv_rpow E.hc.le,
        Real.rpow_neg E.hc.le, inv_inv]
    have hae₁ : ∀ᵐ z ∂q, ((ν₁ : ProbabilityMeasure Y) : Measure Y).rnDeriv M₂.reference
        (E.equiv z.2) ^ (-N'⁻¹) =
        ENNReal.ofReal (c ^ N'⁻¹) *
          ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.2 ^ (-N'⁻¹) := by
      have hae_y := hac_μ₁.ae_le (E.ae_rnDeriv_map hac_μ₁)
      have hae_z : ∀ᵐ z ∂q,
          (((μ₁ : ProbabilityMeasure X) : Measure X).map E.equiv).rnDeriv M₂.reference
            (E.equiv z.2) =
            ENNReal.ofReal c⁻¹ * ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv
              M₁.reference z.2 :=
        ae_of_ae_map measurable_snd.aemeasurable (by rwa [hsnd_eq])
      have hae_fin : ∀ᵐ z ∂q,
          ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.2 < ∞ :=
        ae_of_ae_map measurable_snd.aemeasurable (by
          rw [hsnd_eq]
          exact hac_μ₁.ae_le
            (((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv_lt_top M₁.reference))
      filter_upwards [hae_z, hae_fin] with z hz hfin
      have hν_map : ((ν₁ : ProbabilityMeasure Y) : Measure Y) =
          ((μ₁ : ProbabilityMeasure X) : Measure X).map E.equiv := by
        rw [← hν₁_eq, E.coe_mapW2]
      rw [hν_map, hz]
      rcases eq_or_ne (((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.2) 0
        with h0 | h0
      · have hneg : -N'⁻¹ < 0 := neg_neg_of_pos (inv_pos.mpr hN'0)
        rw [h0, mul_zero, ENNReal.zero_rpow_of_neg hneg,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos E.hc _)).ne']
      rw [ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hfin.ne,
        ENNReal.ofReal_rpow_of_pos (inv_pos.mpr E.hc), Real.inv_rpow E.hc.le,
        Real.rpow_neg E.hc.le, inv_inv]
    have hint_eq : ∫⁻ z, (TauCeti.distortionTau (K / r ^ 2) N' (1 - t)
          (dist (eProd z).1 (eProd z).2) *
          ((ν₀ : ProbabilityMeasure Y) : Measure Y).rnDeriv M₂.reference (eProd z).1 ^ (-N'⁻¹) +
        TauCeti.distortionTau (K / r ^ 2) N' t (dist (eProd z).1 (eProd z).2) *
          ((ν₁ : ProbabilityMeasure Y) : Measure Y).rnDeriv M₂.reference (eProd z).2 ^ (-N'⁻¹))
        ∂q =
      ENNReal.ofReal (c ^ N'⁻¹) * ∫⁻ z, (TauCeti.distortionTau K N' (1 - t) (dist z.1 z.2) *
          ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.1 ^ (-N'⁻¹) +
        TauCeti.distortionTau K N' t (dist z.1 z.2) *
          ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.2 ^ (-N'⁻¹)) ∂q := by
      have hm_tau (s : ℝ) : Measurable fun z : X × X ↦
          TauCeti.distortionTau K N' s (dist z.1 z.2) :=
        (measurable_distortionTau_right hN'1).comp (continuous_fst.dist continuous_snd).measurable
      have hm1 := hm_tau (1 - t)
      have hm2 := hm_tau t
      have hm_sum : Measurable fun z : X × X ↦
          TauCeti.distortionTau K N' (1 - t) (dist z.1 z.2) *
            ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.1 ^ (-N'⁻¹) +
          TauCeti.distortionTau K N' t (dist z.1 z.2) *
            ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.2 ^ (-N'⁻¹) :=
        (hm1.mul (((Measure.measurable_rnDeriv _ _).comp measurable_fst).pow_const _)).add
          (hm2.mul (((Measure.measurable_rnDeriv _ _).comp measurable_snd).pow_const _))
      rw [← lintegral_const_mul (ENNReal.ofReal (c ^ N'⁻¹)) (f := fun z : X × X ↦
          TauCeti.distortionTau K N' (1 - t) (dist z.1 z.2) *
            ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.1 ^ (-N'⁻¹) +
          TauCeti.distortionTau K N' t (dist z.1 z.2) *
            ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv M₁.reference z.2 ^ (-N'⁻¹)) hm_sum]
      refine lintegral_congr_ae ((hae₀.and hae₁).mono fun z ⟨hz₀, hz₁⟩ ↦ ?_)
      have hd : dist (eProd z).1 (eProd z).2 = r * dist z.1 z.2 := E.dist_map z.1 z.2
      change TauCeti.distortionTau (K / r ^ 2) N' (1 - t) (dist (eProd z).1 (eProd z).2) *
          ((ν₀ : ProbabilityMeasure Y) : Measure Y).rnDeriv M₂.reference (E.equiv z.1) ^ (-N'⁻¹) +
        TauCeti.distortionTau (K / r ^ 2) N' t (dist (eProd z).1 (eProd z).2) *
          ((ν₁ : ProbabilityMeasure Y) : Measure Y).rnDeriv M₂.reference (E.equiv z.2) ^ (-N'⁻¹) = _
      rw [hd, distortionTau_div_sq_mul hN'1 E.hr.ne',
        distortionTau_div_sq_mul hN'1 E.hr.ne', hz₀, hz₁]
      ring
    rw [hint_eq, EReal.coe_ennreal_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (hS N' hN') (EReal.coe_ennreal_nonneg _)

/-- Boltzmann entropy scaling under `E`: for any probability measure `μ` on `X`,
`Ent_{M₂}(μ.map E.equiv) = Ent_{M₁}(μ) - Real.log c`. -/
theorem boltzmannEntropy_map (E : HomotheticMMSEquiv M₁ M₂ r c) (μ : ProbabilityMeasure X) :
    TauCeti.boltzmannEntropy M₂.reference ((E.mapProb μ : ProbabilityMeasure Y) : Measure Y) =
      TauCeti.boltzmannEntropy M₁.reference (μ : Measure X) - ((Real.log c : ℝ) : EReal) := by
  rw [E.coe_mapProb]
  by_cases hac : (μ : Measure X) ≪ M₁.reference
  · have hac₂ : (μ : Measure X).map E.equiv ≪ M₂.reference := E.absCont_map_iff.mpr hac
    rw [TauCeti.boltzmannEntropy_eq_potentialEnergy_llr hac₂,
      TauCeti.boltzmannEntropy_eq_potentialEnergy_llr hac]
    -- Pull back `potentialEnergy` along `E.toMeasurableEquiv`.
    have hpe : TauCeti.potentialEnergy (MeasureTheory.llr ((μ : Measure X).map E.equiv)
        M₂.reference) ((μ : Measure X).map E.equiv) =
      TauCeti.potentialEnergy (fun x ↦ MeasureTheory.llr ((μ : Measure X).map E.equiv)
        M₂.reference (E.equiv x)) (μ : Measure X) := by
      have hpos : ∫⁻ y, ENNReal.ofReal (MeasureTheory.llr ((μ : Measure X).map E.equiv)
          M₂.reference y) ∂((μ : Measure X).map E.equiv) =
        ∫⁻ x, ENNReal.ofReal (MeasureTheory.llr ((μ : Measure X).map E.equiv)
          M₂.reference (E.equiv x)) ∂(μ : Measure X) :=
        MeasureTheory.lintegral_map_equiv _ E.toMeasurableEquiv
      have hneg : ∫⁻ y, ENNReal.ofReal (-MeasureTheory.llr ((μ : Measure X).map E.equiv)
          M₂.reference y) ∂((μ : Measure X).map E.equiv) =
        ∫⁻ x, ENNReal.ofReal (-MeasureTheory.llr ((μ : Measure X).map E.equiv)
          M₂.reference (E.equiv x)) ∂(μ : Measure X) :=
        MeasureTheory.lintegral_map_equiv _ E.toMeasurableEquiv
      by_cases htop : ∫⁻ y, ENNReal.ofReal (MeasureTheory.llr ((μ : Measure X).map E.equiv)
          M₂.reference y) ∂((μ : Measure X).map E.equiv) = ∞
      · rw [TauCeti.potentialEnergy_eq_top_iff.mpr htop,
          TauCeti.potentialEnergy_eq_top_iff.mpr (hpos ▸ htop)]
      · rw [TauCeti.potentialEnergy_of_lintegral_ne_top htop,
          TauCeti.potentialEnergy_of_lintegral_ne_top (hpos ▸ htop), hpos, hneg]
    rw [hpe]
    -- On `μ`-a.e. `x`, `0 < rnDeriv < ∞`, so `llr (E.equiv x) = llr x - log c`.
    have hpos_rn : ∀ᵐ x ∂(μ : Measure X), 0 < ((μ : Measure X).rnDeriv M₁.reference x).toReal := by
      have hfin := hac.ae_le ((μ : Measure X).rnDeriv_lt_top M₁.reference)
      have hnz : (μ : Measure X) {x | (μ : Measure X).rnDeriv M₁.reference x = 0} = 0 := by
        have hm0 : MeasurableSet {x | (μ : Measure X).rnDeriv M₁.reference x = 0} :=
          measurableSet_eq_fun (Measure.measurable_rnDeriv _ _) measurable_const
        have h1 : (M₁.reference.withDensity ((μ : Measure X).rnDeriv M₁.reference))
            {x | (μ : Measure X).rnDeriv M₁.reference x = 0} = 0 := by
          rw [withDensity_apply _ hm0, setLIntegral_congr_fun hm0 (fun _ hx ↦ hx), lintegral_zero]
        rwa [Measure.withDensity_rnDeriv_eq _ _ hac] at h1
      have hae_nz : ∀ᵐ x ∂(μ : Measure X), (μ : Measure X).rnDeriv M₁.reference x ≠ 0 :=
        ae_iff.mpr (by simpa only [not_ne_iff] using hnz)
      filter_upwards [hfin, hae_nz] with x hx_lt hx_nz
      exact ENNReal.toReal_pos hx_nz hx_lt.ne
    have hae_llr : (fun x ↦ MeasureTheory.llr ((μ : Measure X).map E.equiv)
        M₂.reference (E.equiv x)) =ᵐ[(μ : Measure X)]
        fun x ↦ MeasureTheory.llr (μ : Measure X) M₁.reference x + (-Real.log c) := by
      filter_upwards [hac.ae_le (E.ae_rnDeriv_map hac),
        hac.ae_le ((μ : Measure X).rnDeriv_lt_top M₁.reference), hpos_rn] with x hrn hfin hpos
      simp only [MeasureTheory.llr_def, hrn, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (inv_nonneg.mpr E.hc.le)]
      rw [Real.log_mul (inv_pos.mpr E.hc).ne' hpos.ne', Real.log_inv]
      ring
    rw [TauCeti.potentialEnergy_congr_ae hae_llr,
      TauCeti.potentialEnergy_add_of_integrable
        (MeasureTheory.measurable_llr _ _).aestronglyMeasurable
        (integrable_const (-Real.log c)),
      integral_const, probReal_univ, one_smul, EReal.coe_neg, sub_eq_add_neg]
  · have hac₂ : ¬ (μ : Measure X).map E.equiv ≪ M₂.reference := mt E.absCont_map_iff.mp hac
    rw [TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac₂,
      TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hac, EReal.top_sub_coe]

/-- **Homothetic Scaling of `CurvatureDimensionInfinity`**: if `M₁` satisfies `CD(K, ∞)`, then
`M₂` satisfies `CD(K / r ^ 2, ∞)`. -/
theorem curvatureDimensionInfinity (E : HomotheticMMSEquiv M₁ M₂ r c) {K : ℝ}
    (hCD : M₁.CurvatureDimensionInfinity K) :
    M₂.CurvatureDimensionInfinity (K / r ^ 2) := by
  refine ⟨?_, fun ν₀ ν₁ hE₀ hE₁ ↦ ?_⟩
  · have hsmul_supp : (ENNReal.ofReal c • M₁.reference.map E.equiv).support =
        (M₁.reference.map E.equiv).support := by
      ext y
      simp [Measure.mem_support_iff_forall, E.hc]
    rw [TauCeti.MetricMeasureSpace.support_def, E.reference_eq, hsmul_supp,
      E.support_map, ← TauCeti.MetricMeasureSpace.support_def, hCD.support_eq_univ,
      Set.image_univ, E.equiv.surjective.range_eq]
  · let μ₀ : TauCeti.WassersteinSpace 2 X := E.symm.mapW2 ν₀
    let μ₁ : TauCeti.WassersteinSpace 2 X := E.symm.mapW2 ν₁
    have hcomp_id : (E.equiv ∘ E.equiv.symm : Y → Y) = id := funext E.equiv.apply_symm_apply
    have hν₀_eq : E.mapW2 μ₀ = ν₀ := by
      apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
      rw [E.coe_mapW2, E.symm.coe_mapW2]
      change (((ν₀ : ProbabilityMeasure Y) : Measure Y).map E.equiv.symm).map E.equiv = _
      rw [Measure.map_map E.measurable_equiv E.measurable_equiv_symm, hcomp_id, Measure.map_id]
    have hν₁_eq : E.mapW2 μ₁ = ν₁ := by
      apply TauCeti.WassersteinSpace.ext; apply ProbabilityMeasure.toMeasure_injective
      rw [E.coe_mapW2, E.symm.coe_mapW2]
      change (((ν₁ : ProbabilityMeasure Y) : Measure Y).map E.equiv.symm).map E.equiv = _
      rw [Measure.map_map E.measurable_equiv E.measurable_equiv_symm, hcomp_id, Measure.map_id]
    have hent_w2 (μ : TauCeti.WassersteinSpace 2 X) :
        TauCeti.boltzmannEntropy M₂.reference ((E.mapW2 μ : ProbabilityMeasure Y) : Measure Y) =
          TauCeti.boltzmannEntropy M₁.reference ((μ : ProbabilityMeasure X) : Measure X) -
            ((Real.log c : ℝ) : EReal) := by
      rw [E.coe_mapW2, ← E.coe_mapProb]
      exact E.boltzmannEntropy_map (μ : ProbabilityMeasure X)
    have hE_μ₀ : TauCeti.boltzmannEntropy M₁.reference
        ((μ₀ : ProbabilityMeasure X) : Measure X) ≠ ⊤ := by
      intro htop
      apply hE₀
      rw [← hν₀_eq, hent_w2, htop, EReal.top_sub_coe]
    have hE_μ₁ : TauCeti.boltzmannEntropy M₁.reference
        ((μ₁ : ProbabilityMeasure X) : Measure X) ≠ ⊤ := by
      intro htop
      apply hE₁
      rw [← hν₁_eq, hent_w2, htop, EReal.top_sub_coe]
    obtain ⟨γ, hγ, hconv⟩ := hCD.exists_isGeodesicSegment_convexAlong hE_μ₀ hE_μ₁
    have hγ' : TauCeti.IsGeodesicSegment (fun t ↦ E.mapW2 (γ t)) ν₀ ν₁ := by
      simpa only [hν₀_eq, hν₁_eq] using E.isGeodesicSegment_mapW2 hγ
    refine ⟨fun t ↦ E.mapW2 (γ t), hγ', ?_⟩
    rw [hγ'.convexAlong_iff]
    rw [hγ.convexAlong_iff] at hconv
    intro t ht
    have ht_step := hconv t ht
    rw [← hν₀_eq, ← hν₁_eq, hent_w2 (γ t), hent_w2 μ₀, hent_w2 μ₁, E.dist_mapW2,
      homothetic_curv_quad_eq E.hr.ne']
    -- Subtract `Real.log c` from both sides via `EReal.coe_mul_add_coe_mul_sub_add_sub_comm`.
    set A₀ := TauCeti.boltzmannEntropy M₁.reference ((μ₀ : ProbabilityMeasure X) : Measure X)
    set A₁ := TauCeti.boltzmannEntropy M₁.reference ((μ₁ : ProbabilityMeasure X) : Measure X)
    set Q := K / 2 * t * (1 - t) * dist μ₀ μ₁ ^ 2
    set L := Real.log c
    have hsub_le : TauCeti.boltzmannEntropy M₁.reference
        ((γ t : ProbabilityMeasure X) : Measure X) - (L : EReal) ≤
        (((1 - t : ℝ) : EReal) * A₀ + (t : EReal) * A₁ - (Q : EReal)) + ((-L : ℝ) : EReal) := by
      rw [EReal.coe_neg, ← sub_eq_add_neg]
      exact EReal.sub_le_sub ht_step le_rfl
    refine hsub_le.trans_eq ?_
    have hL_split : ((-L : ℝ) : EReal) =
        ((1 - t : ℝ) : EReal) * ((-L : ℝ) : EReal) +
          (t : EReal) * ((-L : ℝ) : EReal) - ((0 : ℝ) : EReal) := by
      norm_cast; ring
    rw [hL_split, EReal.coe_mul_add_coe_mul_sub_add_sub_comm A₀ A₁ ((-L : ℝ) : EReal)
      ((-L : ℝ) : EReal) (sub_nonneg.mpr ht.2) ht.1 Q 0, add_zero, EReal.coe_neg,
      ← sub_eq_add_neg, ← sub_eq_add_neg]

end HomotheticMMSEquiv

/-- Canonical `HomotheticMMSEquiv` from the unit sphere `SphereMMS N 0 1 one_pos` to
`SphereMMS N c r hr` (`0 < r`), scaling distances by `r` and reference measure by `r ^ N`. -/
def sphereScaleEquiv (N : ℕ) (c : Euc (N + 1)) {r : ℝ} (hr : 0 < r) :
    HomotheticMMSEquiv (SphereMMS N 0 1 one_pos) (SphereMMS N c r hr) r (r ^ N) where
  equiv := RoundSphere.scaleEquiv N c hr
  hr := hr
  hc := pow_pos hr N
  dist_map := RoundSphere.dist_scaleEquiv hr
  reference_eq := roundSphereMeasure_eq_smul_map N c hr

/-- **MeasurePreservingIsometry Transfer of `CurvatureDimension`**: a bijective
`MeasurePreservingIsometry` preserves `CD(K, N)` (`1 ≤ N`). -/
theorem curvatureDimension_of_measurePreservingIsometry {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
    {M₁ : TauCeti.MetricMeasureSpace X} {M₂ : TauCeti.MetricMeasureSpace Y}
    (f : TauCeti.MeasurePreservingIsometry M₁ M₂) (hbij : Function.Bijective f)
    {K N : ℝ} (hN : 1 ≤ N) (hCD : M₁.CurvatureDimension K N) :
    M₂.CurvatureDimension K N := by
  simpa using (HomotheticMMSEquiv.ofMeasurePreservingIsometry f hbij).curvatureDimension hN hCD

/-- **MeasurePreservingIsometry Transfer of `CurvatureDimensionInfinity`**: a bijective
`MeasurePreservingIsometry` preserves `CD(K, ∞)`. -/
theorem curvatureDimensionInfinity_of_measurePreservingIsometry {X Y : Type*}
    [MetricSpace X] [MeasurableSpace X] [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [CompleteSpace Y] [SecondCountableTopology Y] [BorelSpace Y]
    {M₁ : TauCeti.MetricMeasureSpace X} {M₂ : TauCeti.MetricMeasureSpace Y}
    (f : TauCeti.MeasurePreservingIsometry M₁ M₂) (hbij : Function.Bijective f)
    {K : ℝ} (hCD : M₁.CurvatureDimensionInfinity K) :
    M₂.CurvatureDimensionInfinity K := by
  simpa using (HomotheticMMSEquiv.ofMeasurePreservingIsometry f hbij).curvatureDimensionInfinity hCD

/-- **Homothetic Scaling of `CurvatureDimension` on Round Spheres**: if `SphereMMS N 0 1 one_pos`
satisfies `CD(K, N')` (`1 ≤ N'`), then `SphereMMS N c r hr` satisfies `CD(K / r ^ 2, N')`. -/
theorem sphereMMS_curvatureDimension_of_unitSphere {N : ℕ} (c : Euc (N + 1)) {r : ℝ} (hr : 0 < r)
    {K N' : ℝ} (hN' : 1 ≤ N') (hCD : (SphereMMS N 0 1 one_pos).CurvatureDimension K N') :
    (SphereMMS N c r hr).CurvatureDimension (K / r ^ 2) N' :=
  (sphereScaleEquiv N c hr).curvatureDimension hN' hCD

/-- **Homothetic Scaling of `CurvatureDimensionInfinity` on Round Spheres**: if
`SphereMMS N 0 1 one_pos` satisfies `CD(K, ∞)`, then `SphereMMS N c r hr` satisfies
`CD(K / r ^ 2, ∞)`. -/
theorem sphereMMS_curvatureDimensionInfinity_of_unitSphere {N : ℕ} (c : Euc (N + 1)) {r : ℝ}
    (hr : 0 < r) {K : ℝ} (hCD : (SphereMMS N 0 1 one_pos).CurvatureDimensionInfinity K) :
    (SphereMMS N c r hr).CurvatureDimensionInfinity (K / r ^ 2) :=
  (sphereScaleEquiv N c hr).curvatureDimensionInfinity hCD

end HomotheticScaling

/-! ### 6. Passage from `CD(K, N)` to `CD(K, ∞)` on Bounded Finite-Measure Spaces -/

section FiniteToInfiniteCD

private theorem sin_ge_cubic {w : ℝ} (hw : 0 ≤ w) : w - w ^ 3 / 6 ≤ Real.sin w := by
  have hmem0 : (0 : ℝ) ∈ Ici (0 : ℝ) := le_rfl
  have hf1 : ∀ u, 0 ≤ u → 1 - u ^ 2 / 2 ≤ Real.cos u := fun u hu ↦ by
    have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun x ↦ Real.cos x - (1 - x ^ 2 / 2))
        (x - Real.sin x) x := fun x _ ↦
      ((Real.hasDerivAt_cos x).sub ((hasDerivAt_const x 1).sub
        ((hasDerivAt_pow 2 x).div_const 2))).congr_deriv (by ring)
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hd x (interior_subset hx)).deriv]
        rw [interior_Ici] at hx
        linarith [Real.sin_le (le_of_lt hx)])
    have h0 := hm hmem0 hu hu
    simp only [Real.cos_zero] at h0
    linarith
  have hd2 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun x ↦ Real.sin x - (x - x ^ 3 / 6))
      (Real.cos x - (1 - x ^ 2 / 2)) x := fun x _ ↦
    ((Real.hasDerivAt_sin x).sub ((hasDerivAt_id' x).sub
      ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv (by ring)
  have hm2 := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x hx ↦ (hd2 x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd2 x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [(hd2 x (interior_subset hx)).deriv]
      rw [interior_Ici] at hx
      linarith [hf1 x (le_of_lt hx)])
  have h0 := hm2 hmem0 hw hw
  simp only [Real.sin_zero] at h0
  linarith

private theorem sin_le_quintic {w : ℝ} (hw : 0 ≤ w) :
    Real.sin w ≤ w - w ^ 3 / 6 + w ^ 5 / 120 := by
  have hmem0 : (0 : ℝ) ∈ Ici (0 : ℝ) := le_rfl
  have hf3 : ∀ u, 0 ≤ u → Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := fun u hu ↦ by
    have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun x ↦ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
        (Real.sin x - (x - x ^ 3 / 6)) x := fun x _ ↦
      ((((hasDerivAt_const x 1).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x)).congr_deriv (by ring)
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hd x (interior_subset hx)).deriv]
        rw [interior_Ici] at hx
        linarith [sin_ge_cubic (le_of_lt hx)])
    have h0 := hm hmem0 hu hu
    simp only [Real.cos_zero] at h0
    linarith
  have hd4 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun x ↦ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x)
      ((1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) x := fun x _ ↦
    ((((hasDerivAt_id' x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
      ((hasDerivAt_pow 5 x).div_const 120)).sub (Real.hasDerivAt_sin x)).congr_deriv (by ring)
  have hm4 := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x hx ↦ (hd4 x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd4 x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [(hd4 x (interior_subset hx)).deriv]
      rw [interior_Ici] at hx
      linarith [hf3 x (le_of_lt hx)])
  have h0 := hm4 hmem0 hw hw
  simp only [Real.sin_zero] at h0
  linarith

private theorem sinh_ge_cubic {w : ℝ} (hw : 0 ≤ w) : w + w ^ 3 / 6 ≤ Real.sinh w := by
  have hmem0 : (0 : ℝ) ∈ Ici (0 : ℝ) := le_rfl
  have hg1 : ∀ u, 0 ≤ u → u ≤ Real.sinh u := fun u hu ↦ by
    have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun x ↦ Real.sinh x - x)
        (Real.cosh x - 1) x := fun x _ ↦ (Real.hasDerivAt_sinh x).sub (hasDerivAt_id' x)
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hd x (interior_subset hx)).deriv]
        linarith [Real.one_le_cosh x])
    have h0 := hm hmem0 hu hu
    simp only [Real.sinh_zero] at h0
    linarith
  have hg2 : ∀ u, 0 ≤ u → 1 + u ^ 2 / 2 ≤ Real.cosh u := fun u hu ↦ by
    have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun x ↦ Real.cosh x - (1 + x ^ 2 / 2))
        (Real.sinh x - x) x := fun x _ ↦
      ((Real.hasDerivAt_cosh x).sub ((hasDerivAt_const x 1).add
        ((hasDerivAt_pow 2 x).div_const 2))).congr_deriv (by ring)
    have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hd x (interior_subset hx)).deriv]
        rw [interior_Ici] at hx
        linarith [hg1 x (le_of_lt hx)])
    have h0 := hm hmem0 hu hu
    simp only [Real.cosh_zero] at h0
    linarith
  have hd3 : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (fun x ↦ Real.sinh x - (x + x ^ 3 / 6))
      (Real.cosh x - (1 + x ^ 2 / 2)) x := fun x _ ↦
    ((Real.hasDerivAt_sinh x).sub ((hasDerivAt_id' x).add
      ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv (by ring)
  have hm3 := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x hx ↦ (hd3 x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd3 x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [(hd3 x (interior_subset hx)).deriv]
      rw [interior_Ici] at hx
      linarith [hg2 x (le_of_lt hx)])
  have h0 := hm3 hmem0 hw hw
  simp only [Real.sinh_zero] at h0
  linarith

private theorem sinh_le_quintic {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    Real.sinh w ≤ w + w ^ 3 / 6 + w ^ 5 / 40 := by
  have hcosh_le_three : ∀ u ∈ Icc (0 : ℝ) 1, Real.cosh u ≤ 3 := fun u hu ↦ by
    rw [Real.cosh_eq]
    have he1 : Real.exp u ≤ Real.exp 1 := Real.exp_le_exp.mpr hu.2
    have he2 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.1])
    have hexp1 : Real.exp 1 ≤ 3 := by
      have h := Real.exp_bound (x := 1) (n := 3) (by norm_num) (by norm_num)
      simp [Finset.sum_range_succ] at h
      linarith [abs_le.mp h]
    linarith
  have hg1 : ∀ u ∈ Icc (0 : ℝ) 1, Real.sinh u ≤ 3 * u := fun u hu ↦ by
    have hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun x ↦ 3 * x - Real.sinh x)
        (3 - Real.cosh x) x := fun x _ ↦
      (((hasDerivAt_id' x).const_mul 3).sub (Real.hasDerivAt_sinh x)).congr_deriv (by ring)
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hd x (interior_subset hx)).deriv]
        rw [interior_Icc] at hx
        linarith [hcosh_le_three x ⟨hx.1.le, hx.2.le⟩])
    have h0 := hm ⟨le_rfl, zero_le_one⟩ hu hu.1
    simp only [Real.sinh_zero, mul_zero] at h0
    linarith
  have hg2 : ∀ u ∈ Icc (0 : ℝ) 1, Real.cosh u ≤ 1 + 3 * u ^ 2 / 2 := fun u hu ↦ by
    have hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun x ↦ 1 + 3 * x ^ 2 / 2 - Real.cosh x)
        (3 * x - Real.sinh x) x := fun x _ ↦
      (((hasDerivAt_const x 1).add (((hasDerivAt_pow 2 x).const_mul 3).div_const 2)).sub
        (Real.hasDerivAt_cosh x)).congr_deriv (by ring)
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hd x (interior_subset hx)).deriv]
        rw [interior_Icc] at hx
        linarith [hg1 x ⟨hx.1.le, hx.2.le⟩])
    have h0 := hm ⟨le_rfl, zero_le_one⟩ hu hu.1
    simp only [Real.cosh_zero] at h0
    linarith
  have hg3 : ∀ u ∈ Icc (0 : ℝ) 1, Real.sinh u ≤ u + u ^ 3 / 2 := fun u hu ↦ by
    have hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun x ↦ x + x ^ 3 / 2 - Real.sinh x)
        (1 + 3 * x ^ 2 / 2 - Real.cosh x) x := fun x _ ↦
      (((hasDerivAt_id' x).add ((hasDerivAt_pow 3 x).div_const 2)).sub
        (Real.hasDerivAt_sinh x)).congr_deriv (by ring)
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hd x (interior_subset hx)).deriv]
        rw [interior_Icc] at hx
        linarith [hg2 x ⟨hx.1.le, hx.2.le⟩])
    have h0 := hm ⟨le_rfl, zero_le_one⟩ hu hu.1
    simp only [Real.sinh_zero] at h0
    linarith
  have hg4 : ∀ u ∈ Icc (0 : ℝ) 1, Real.cosh u ≤ 1 + u ^ 2 / 2 + u ^ 4 / 8 := fun u hu ↦ by
    have hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun x ↦ 1 + x ^ 2 / 2 + x ^ 4 / 8 - Real.cosh x)
        (x + x ^ 3 / 2 - Real.sinh x) x := fun x _ ↦
      ((((hasDerivAt_const x 1).add ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 8)).sub (Real.hasDerivAt_cosh x)).congr_deriv (by ring)
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hd x (interior_subset hx)).deriv]
        rw [interior_Icc] at hx
        linarith [hg3 x ⟨hx.1.le, hx.2.le⟩])
    have h0 := hm ⟨le_rfl, zero_le_one⟩ hu hu.1
    simp only [Real.cosh_zero] at h0
    linarith
  have hd5 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt (fun x ↦ x + x ^ 3 / 6 + x ^ 5 / 40 - Real.sinh x)
      (1 + x ^ 2 / 2 + x ^ 4 / 8 - Real.cosh x) x := fun x _ ↦
    ((((hasDerivAt_id' x).add ((hasDerivAt_pow 3 x).div_const 6)).add
      ((hasDerivAt_pow 5 x).div_const 40)).sub (Real.hasDerivAt_sinh x)).congr_deriv (by ring)
  have hm5 := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun x hx ↦ (hd5 x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hd5 x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [(hd5 x (interior_subset hx)).deriv]
      rw [interior_Icc] at hx
      linarith [hg4 x ⟨hx.1.le, hx.2.le⟩])
  have h0 := hm5 ⟨le_rfl, zero_le_one⟩ ⟨hw0, hw1⟩ hw0
  simp only [Real.sinh_zero] at h0
  linarith

/-- Uniform second-order asymptotic lower bound on `(distortionSigma K m s θ).toReal / s` when
`0 < m`, `0 < s < 1`, and `|K * θ ^ 2 / m| ≤ 1 / 4`. -/
private theorem distortionSigma_ratio_lower_bound {K m s θ : ℝ} (hm : 0 < m)
    (hs0 : 0 < s) (hs1 : s < 1) (hD_abs : |K * θ ^ 2 / m| ≤ 1 / 4) :
    let D := K * θ ^ 2 / m
    TauCeti.distortionSigma K m s θ =
        ENNReal.ofReal ((TauCeti.distortionSigma K m s θ).toReal) ∧
      1 + (1 - s ^ 2) / 6 * D - D ^ 2 ≤ (TauCeti.distortionSigma K m s θ).toReal / s := by
  intro D
  have hD_bounds := abs_le.mp hD_abs
  have hpi_ge : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hD_lt_pi : D < Real.pi ^ 2 := by nlinarith
  rcases lt_trichotomy D 0 with hD_neg | hD_zero | hD_pos
  · -- Hyperbolic regime `D < 0`.
    have hKθ_neg : K * θ ^ 2 < 0 := by
      have hmul := mul_neg_of_neg_of_pos hD_neg hm
      dsimp only [D] at hmul
      rwa [div_mul_cancel₀ _ hm.ne'] at hmul
    set u := Real.sqrt (-D)
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (neg_pos.mpr hD_neg)
    have hu_sq : u ^ 2 = -D := Real.sq_sqrt (neg_nonneg.mpr hD_neg.le)
    have hu_le : u ≤ 1 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by linarith [hD_bounds.1])
    have hsu0 : 0 ≤ s * u := mul_nonneg hs0.le hu_pos.le
    have hsinh_pos : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu_pos
    have hsinh_su_pos : 0 < Real.sinh (s * u) := Real.sinh_pos_iff.mpr (mul_pos hs0 hu_pos)
    have hval_pos : 0 < Real.sinh (s * u) / Real.sinh u := div_pos hsinh_su_pos hsinh_pos
    have hsig_eq : TauCeti.distortionSigma K m s θ =
        ENNReal.ofReal (Real.sinh (s * u) / Real.sinh u) := by
      rw [TauCeti.distortionSigma_of_neg hm hKθ_neg]
    refine ⟨by rw [hsig_eq, ENNReal.toReal_ofReal hval_pos.le], ?_⟩
    rw [hsig_eq, ENNReal.toReal_ofReal hval_pos.le, div_div, le_div_iff₀ (mul_pos hsinh_pos hs0)]
    have hlow := sinh_ge_cubic hsu0
    have hhigh := sinh_le_quintic hu_pos.le (hu_le.trans (by norm_num))
    have hpoly_pos : 0 ≤ 1 - (1 - s ^ 2) / 6 * u ^ 2 - u ^ 4 := by
      have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
      have hs2_1 : s ^ 2 ≤ 1 := by nlinarith
      have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
      have hu4 : u ^ 4 ≤ 1 / 16 := by
        have : u ^ 4 = (u ^ 2) ^ 2 := by ring
        rw [this]; nlinarith [sq_nonneg u]
      nlinarith
    have hstep1 : (1 + (1 - s ^ 2) / 6 * D - D ^ 2) * (Real.sinh u * s) ≤
        (1 - (1 - s ^ 2) / 6 * u ^ 2 - u ^ 4) * ((u + u ^ 3 / 6 + u ^ 5 / 40) * s) := by
      have hD_u : D = -u ^ 2 := by linarith [hu_sq]
      rw [hD_u]
      have h1 : 1 + (1 - s ^ 2) / 6 * (-u ^ 2) - (-u ^ 2) ^ 2 =
          1 - (1 - s ^ 2) / 6 * u ^ 2 - u ^ 4 := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhigh hs0.le) hpoly_pos
    refine hstep1.trans (le_trans ?_ hlow)
    have hs2_1 : s ^ 2 ≤ 1 := by nlinarith
    have hdiff : (s * u + (s * u) ^ 3 / 6) -
        (1 - (1 - s ^ 2) / 6 * u ^ 2 - u ^ 4) * ((u + u ^ 3 / 6 + u ^ 5 / 40) * s) =
        (s * u ^ 5) * (39 / 40 + (1 - s ^ 2) / 36 + u ^ 2 * (1 / 6 + (1 - s ^ 2) / 240) +
          u ^ 4 / 40) := by
      ring
    have hu5 : 0 ≤ s * u ^ 5 := mul_nonneg hs0.le (pow_nonneg hu_pos.le 5)
    have hfac_nn : 0 ≤ 39 / 40 + (1 - s ^ 2) / 36 + u ^ 2 * (1 / 6 + (1 - s ^ 2) / 240) +
        u ^ 4 / 40 := by
      have h1ms : 0 ≤ 1 - s ^ 2 := sub_nonneg.mpr hs2_1
      have hmid : 0 ≤ u ^ 2 * (1 / 6 + (1 - s ^ 2) / 240) :=
        mul_nonneg (sq_nonneg u) (by linarith)
      have hu4 : 0 ≤ u ^ 4 / 40 := div_nonneg (pow_nonneg hu_pos.le 4) (by norm_num)
      linarith
    exact sub_nonneg.mp (hdiff ▸ mul_nonneg hu5 hfac_nn)
  · -- Flat regime `D = 0`.
    have hKθ0 : K * θ ^ 2 = 0 := (div_eq_zero_iff.mp hD_zero).resolve_right hm.ne'
    have hsig_eq : TauCeti.distortionSigma K m s θ = ENNReal.ofReal s := by
      rw [distortionSigma_eq_cases hm, hKθ0, ite_eq_right (not_le.mpr (by positivity)),
        ite_eq_right (lt_irrefl 0), ite_eq_left rfl]
    refine ⟨by rw [hsig_eq, ENNReal.toReal_ofReal hs0.le], ?_⟩
    rw [hsig_eq, ENNReal.toReal_ofReal hs0.le, div_self hs0.ne', hD_zero]
    norm_num
  · -- Spherical regime `0 < D ≤ 1 / 4 < π ^ 2`.
    have hKθ_pos : 0 < K * θ ^ 2 := by
      have hmul := mul_pos hD_pos hm
      dsimp only [D] at hmul
      rwa [div_mul_cancel₀ _ hm.ne'] at hmul
    have hKθ_lt : K * θ ^ 2 < m * Real.pi ^ 2 := (div_lt_iff₀' hm).mp hD_lt_pi
    set u := Real.sqrt D
    have hu_pos : 0 < u := Real.sqrt_pos.mpr hD_pos
    have hu_sq : u ^ 2 = D := Real.sq_sqrt hD_pos.le
    have hu_le : u ≤ 1 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by linarith [hD_bounds.2])
    have hu_lt_pi : u < Real.pi := by linarith
    have hsin_pos : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu_pos hu_lt_pi
    have hsu_pos : 0 < s * u := mul_pos hs0 hu_pos
    have hsu_lt_pi : s * u < Real.pi :=
      (mul_lt_of_lt_one_left hu_pos hs1).trans hu_lt_pi
    have hsin_su_pos : 0 < Real.sin (s * u) := Real.sin_pos_of_pos_of_lt_pi hsu_pos hsu_lt_pi
    have hval_pos : 0 < Real.sin (s * u) / Real.sin u := div_pos hsin_su_pos hsin_pos
    have hsig_eq : TauCeti.distortionSigma K m s θ =
        ENNReal.ofReal (Real.sin (s * u) / Real.sin u) :=
      TauCeti.distortionSigma_of_pos hKθ_pos hKθ_lt
    refine ⟨by rw [hsig_eq, ENNReal.toReal_ofReal hval_pos.le], ?_⟩
    rw [hsig_eq, ENNReal.toReal_ofReal hval_pos.le, div_div, le_div_iff₀ (mul_pos hsin_pos hs0)]
    have hlow := sin_ge_cubic hsu_pos.le
    have hhigh := sin_le_quintic hu_pos.le
    have hpoly_pos : 0 ≤ 1 + (1 - s ^ 2) / 6 * u ^ 2 - u ^ 4 := by
      have hs2_1 : s ^ 2 ≤ 1 := by nlinarith
      have hu2 : u ^ 2 ≤ 1 / 4 := by nlinarith
      have hu4 : u ^ 4 ≤ 1 / 16 := by
        have : u ^ 4 = (u ^ 2) ^ 2 := by ring
        rw [this]; nlinarith [sq_nonneg u]
      have hterm_nn : 0 ≤ (1 - s ^ 2) / 6 * u ^ 2 :=
        mul_nonneg (div_nonneg (sub_nonneg.mpr hs2_1) (by norm_num)) (sq_nonneg u)
      linarith
    have hstep1 : (1 + (1 - s ^ 2) / 6 * D - D ^ 2) * (Real.sin u * s) ≤
        (1 + (1 - s ^ 2) / 6 * u ^ 2 - u ^ 4) * ((u - u ^ 3 / 6 + u ^ 5 / 120) * s) := by
      rw [← hu_sq]
      have h1 : 1 + (1 - s ^ 2) / 6 * u ^ 2 - (u ^ 2) ^ 2 =
          1 + (1 - s ^ 2) / 6 * u ^ 2 - u ^ 4 := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhigh hs0.le) hpoly_pos
    refine hstep1.trans (le_trans ?_ hlow)
    have hs2_1 : s ^ 2 ≤ 1 := by nlinarith
    have hu2_le : u ^ 2 ≤ 1 / 4 := by nlinarith
    have hdiff : (s * u - (s * u) ^ 3 / 6) -
        (1 + (1 - s ^ 2) / 6 * u ^ 2 - u ^ 4) * ((u - u ^ 3 / 6 + u ^ 5 / 120) * s) =
        (s * u ^ 5) * (119 / 120 + (1 - s ^ 2) / 36 -
          u ^ 2 * (1 / 6 + (1 - s ^ 2) / 720) + u ^ 4 / 120) := by
      ring
    have hu5 : 0 ≤ s * u ^ 5 := mul_nonneg hs0.le (pow_nonneg hu_pos.le 5)
    have hfac_nn : 0 ≤ 119 / 120 + (1 - s ^ 2) / 36 -
        u ^ 2 * (1 / 6 + (1 - s ^ 2) / 720) + u ^ 4 / 120 := by
      have h1ms : 0 ≤ 1 - s ^ 2 := sub_nonneg.mpr hs2_1
      have h1ms_le : 1 - s ^ 2 ≤ 1 := by linarith [sq_nonneg s]
      have hsub_le : u ^ 2 * (1 / 6 + (1 - s ^ 2) / 720) ≤ 1 / 4 * (1 / 6 + 1 / 720) :=
        mul_le_mul hu2_le (by linarith) (by linarith) (by norm_num)
      have hu4 : 0 ≤ u ^ 4 / 120 := div_nonneg (pow_nonneg hu_pos.le 4) (by norm_num)
      linarith
    exact sub_nonneg.mp (hdiff ▸ mul_nonneg hu5 hfac_nn)

private theorem log_one_add_ge_sub_two_sq {w : ℝ} (hw : -1 / 2 ≤ w) :
    w - 2 * w ^ 2 ≤ Real.log (1 + w) := by
  have h1w : 1 / 2 ≤ 1 + w := by linarith
  have hpos : 0 < 1 + w := by linarith
  have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog_inv
  have h1 : w / (1 + w) ≤ Real.log (1 + w) := by
    have : 1 - (1 + w)⁻¹ = w / (1 + w) := by field_simp [hpos.ne']; ring
    linarith
  have h2 : w - 2 * w ^ 2 ≤ w / (1 + w) := by
    rw [le_div_iff₀ hpos]
    have : w - (w - 2 * w ^ 2) * (1 + w) = w ^ 2 * (1 + 2 * w) := by ring
    nlinarith [sq_nonneg w]
  exact h2.trans h1

private theorem quad_perturbation_bounds {s D : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hD : |D| ≤ 1 / 4) :
    |(1 - s ^ 2) / 6 * D - D ^ 2| ≤ |D| ∧ -1 / 2 ≤ (1 - s ^ 2) / 6 * D - D ^ 2 := by
  have hs_nn : 0 ≤ (1 - s ^ 2) / 6 := by
    have : s ^ 2 ≤ 1 := by nlinarith
    linarith
  have hs_le : (1 - s ^ 2) / 6 ≤ 1 / 6 := by linarith [sq_nonneg s]
  have hlin_abs : |(1 - s ^ 2) / 6 * D| ≤ 1 / 6 * |D| := by
    rw [abs_mul, abs_of_nonneg hs_nn]
    exact mul_le_mul_of_nonneg_right hs_le (abs_nonneg D)
  have hD2_le : D ^ 2 ≤ 1 / 4 * |D| := by
    have hsq : D ^ 2 = |D| * |D| := by rw [← sq_abs, sq]
    rw [hsq]
    exact mul_le_mul_of_nonneg_right hD (abs_nonneg D)
  have hw_abs : |(1 - s ^ 2) / 6 * D - D ^ 2| ≤ 5 / 12 * |D| := by
    have htri := abs_sub ((1 - s ^ 2) / 6 * D) (D ^ 2)
    rw [abs_of_nonneg (sq_nonneg D)] at htri
    linarith
  refine ⟨hw_abs.trans (by linarith [abs_nonneg D]), ?_⟩
  have hlow := neg_abs_le ((1 - s ^ 2) / 6 * D - D ^ 2)
  linarith

private theorem distortionTau_sum_eq_ofReal {K N' t θ : ℝ} {r₀ r₁ : ℝ≥0∞}
    (hm0 : 0 < N' - 1) (ht0 : 0 < t) (ht1 : t < 1)
    (hD_abs : |K * θ ^ 2 / (N' - 1)| ≤ 1 / 4)
    (hr0_pos : 0 < r₀.toReal) (hr0_lt : r₀ < ∞)
    (hr1_pos : 0 < r₁.toReal) (hr1_lt : r₁ < ∞) :
    TauCeti.distortionTau K N' (1 - t) θ * r₀ ^ (-N'⁻¹) +
      TauCeti.distortionTau K N' t θ * r₁ ^ (-N'⁻¹) =
      ENNReal.ofReal
        ((1 - t) * ((TauCeti.distortionSigma K (N' - 1) (1 - t) θ).toReal / (1 - t)) ^
            ((N' - 1) / N') * r₀.toReal ^ (-N'⁻¹) +
          t * ((TauCeti.distortionSigma K (N' - 1) t θ).toReal / t) ^
            ((N' - 1) / N') * r₁.toReal ^ (-N'⁻¹)) := by
  have hm_gt1 : 1 < N' := by linarith
  have hN'0 : 0 < N' := by linarith
  have ht1' : 0 < 1 - t := sub_pos.mpr ht1
  have ht1_lt : 1 - t < 1 := by linarith
  have hK_lt_pi : K * θ ^ 2 < (N' - 1) * Real.pi ^ 2 := by
    have h1 : K * θ ^ 2 / (N' - 1) ≤ 1 / 4 := (abs_le.mp hD_abs).2
    have h2 : K * θ ^ 2 ≤ (1 / 4) * (N' - 1) := (div_le_iff₀ hm0).mp h1
    have hpi2 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
    nlinarith
  obtain ⟨hsig0_eq, hR0_lb⟩ := distortionSigma_ratio_lower_bound hm0 ht1' ht1_lt hD_abs
  obtain ⟨hsig1_eq, hR1_lb⟩ := distortionSigma_ratio_lower_bound hm0 ht0 ht1 hD_abs
  have hw0 := (quad_perturbation_bounds ht1' ht1_lt hD_abs).2
  have hw1 := (quad_perturbation_bounds ht0 ht1 hD_abs).2
  have hR0_pos : 0 < (TauCeti.distortionSigma K (N' - 1) (1 - t) θ).toReal / (1 - t) := by
    linarith
  have hR1_pos : 0 < (TauCeti.distortionSigma K (N' - 1) t θ).toReal / t := by
    linarith
  conv_lhs =>
    rw [TauCeti.distortionTau_of_one_lt hm_gt1 hK_lt_pi,
      TauCeti.distortionTau_of_one_lt hm_gt1 hK_lt_pi, hsig0_eq, hsig1_eq]
  have hexp_eq : 1 - 1 / N' = (N' - 1) / N' := by field_simp [hN'0.ne']
  have hterm (s : ℝ) (hs : 0 < s) (σ : ℝ) (hσ : 0 < σ) (r_val : ℝ≥0∞)
      (hr_pos : 0 < r_val.toReal) (hr_lt : r_val < ∞) :
      ENNReal.ofReal s ^ (1 / N') * ENNReal.ofReal σ ^ (1 - 1 / N') * r_val ^ (-N'⁻¹) =
        ENNReal.ofReal (s * (σ / s) ^ ((N' - 1) / N') * r_val.toReal ^ (-N'⁻¹)) := by
    have hr_eq : r_val = ENNReal.ofReal r_val.toReal := (ENNReal.ofReal_toReal hr_lt.ne).symm
    conv_lhs => rw [hr_eq]
    rw [ENNReal.ofReal_rpow_of_pos hs, ENNReal.ofReal_rpow_of_pos hσ,
      ENNReal.ofReal_rpow_of_pos hr_pos,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hs.le _),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hdiv_pow : (σ / s) ^ ((N' - 1) / N') =
        σ ^ ((N' - 1) / N') * (s ^ ((N' - 1) / N'))⁻¹ := by
      rw [div_eq_mul_inv, Real.mul_rpow hσ.le (inv_nonneg.mpr hs.le), Real.inv_rpow hs.le]
    have hs_split : s ^ (1 / N') * s ^ ((N' - 1) / N') = s := by
      rw [← Real.rpow_add hs]
      have : 1 / N' + (N' - 1) / N' = 1 := by field_simp [hN'0.ne']; ring
      rw [this, Real.rpow_one]
    have hs_ne : s ^ ((N' - 1) / N') ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
    have hs_inv : s * (s ^ ((N' - 1) / N'))⁻¹ = s ^ (1 / N') := by
      calc s * (s ^ ((N' - 1) / N'))⁻¹
          = (s ^ (1 / N') * s ^ ((N' - 1) / N')) * (s ^ ((N' - 1) / N'))⁻¹ := by rw [hs_split]
        _ = s ^ (1 / N') * (s ^ ((N' - 1) / N') * (s ^ ((N' - 1) / N'))⁻¹) := by ring
        _ = s ^ (1 / N') := by rw [mul_inv_cancel₀ hs_ne, mul_one]
    rw [hexp_eq, hdiv_pow]
    calc s ^ (1 / N') * σ ^ ((N' - 1) / N') * r_val.toReal ^ (-N'⁻¹)
        = (s * (s ^ ((N' - 1) / N'))⁻¹) * σ ^ ((N' - 1) / N') * r_val.toReal ^ (-N'⁻¹) := by
          rw [hs_inv]
      _ = s * (σ ^ ((N' - 1) / N') * (s ^ ((N' - 1) / N'))⁻¹) * r_val.toReal ^ (-N'⁻¹) := by
          ring
  have hσ0_pos : 0 < (TauCeti.distortionSigma K (N' - 1) (1 - t) θ).toReal := by
    have hmul := mul_pos hR0_pos ht1'
    rwa [div_mul_cancel₀ _ ht1'.ne'] at hmul
  have hσ1_pos : 0 < (TauCeti.distortionSigma K (N' - 1) t θ).toReal := by
    have hmul := mul_pos hR1_pos ht0
    rwa [div_mul_cancel₀ _ ht0.ne'] at hmul
  rw [hterm (1 - t) ht1' _ hσ0_pos _ hr0_pos hr0_lt,
    hterm t ht0 _ hσ1_pos _ hr1_pos hr1_lt,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

private theorem distortion_integrand_upper_bound {K N' t θ r₀ r₁ M_cap : ℝ}
    (hm0 : 0 < N' - 1) (ht0 : 0 < t) (ht1 : t < 1)
    (hD_abs : |K * θ ^ 2 / (N' - 1)| ≤ 1 / 4)
    (hKD_le : |K * θ ^ 2| ≤ M_cap) (hM_pos : 0 < M_cap)
    (hr0_pos : 0 < r₀) (hr1_pos : 0 < r₁) :
    N' * (1 -
      ((1 - t) * ((TauCeti.distortionSigma K (N' - 1) (1 - t) θ).toReal / (1 - t)) ^
          ((N' - 1) / N') * r₀ ^ (-N'⁻¹) +
        t * ((TauCeti.distortionSigma K (N' - 1) t θ).toReal / t) ^
          ((N' - 1) / N') * r₁ ^ (-N'⁻¹))) ≤
      (1 - t) * Real.log r₀ + t * Real.log r₁ - K / 2 * t * (1 - t) * θ ^ 2 +
        3 * M_cap ^ 2 / (N' - 1) := by
  have hN'0 : 0 < N' := by linarith
  have ht1' : 0 < 1 - t := sub_pos.mpr ht1
  have ht1_lt : 1 - t < 1 := by linarith
  set D := K * θ ^ 2 / (N' - 1)
  set R₀ := (TauCeti.distortionSigma K (N' - 1) (1 - t) θ).toReal / (1 - t)
  set R₁ := (TauCeti.distortionSigma K (N' - 1) t θ).toReal / t
  obtain ⟨_, hR0_lb⟩ := distortionSigma_ratio_lower_bound hm0 ht1' ht1_lt hD_abs
  obtain ⟨_, hR1_lb⟩ := distortionSigma_ratio_lower_bound hm0 ht0 ht1 hD_abs
  set w₀ := (1 - (1 - t) ^ 2) / 6 * D - D ^ 2
  set w₁ := (1 - t ^ 2) / 6 * D - D ^ 2
  obtain ⟨hw₀_abs, hw₀_ge⟩ := quad_perturbation_bounds ht1' ht1_lt hD_abs
  obtain ⟨hw₁_abs, hw₁_ge⟩ := quad_perturbation_bounds ht0 ht1 hD_abs
  have hR0_pos : 0 < R₀ := by dsimp only [R₀]; linarith
  have hR1_pos : 0 < R₁ := by dsimp only [R₁]; linarith
  set u₀ := R₀ ^ ((N' - 1) / N') * r₀ ^ (-N'⁻¹)
  set u₁ := R₁ ^ ((N' - 1) / N') * r₁ ^ (-N'⁻¹)
  have hu₀_pos : 0 < u₀ := mul_pos (Real.rpow_pos_of_pos hR0_pos _) (Real.rpow_pos_of_pos hr0_pos _)
  have hu₁_pos : 0 < u₁ := mul_pos (Real.rpow_pos_of_pos hR1_pos _) (Real.rpow_pos_of_pos hr1_pos _)
  have hlog_u₀ : N' * (1 - u₀) ≤ Real.log r₀ - (N' - 1) * Real.log R₀ := by
    have h1 := Real.log_le_sub_one_of_pos hu₀_pos
    rw [Real.log_mul (Real.rpow_pos_of_pos hR0_pos _).ne' (Real.rpow_pos_of_pos hr0_pos _).ne',
      Real.log_rpow hR0_pos, Real.log_rpow hr0_pos] at h1
    have hmul := mul_le_mul_of_nonneg_left (neg_le_neg h1) hN'0.le
    have hsimp : N' * -((N' - 1) / N' * Real.log R₀ + -N'⁻¹ * Real.log r₀) =
        Real.log r₀ - (N' - 1) * Real.log R₀ := by field_simp [hN'0.ne']; ring
    linarith
  have hlog_u₁ : N' * (1 - u₁) ≤ Real.log r₁ - (N' - 1) * Real.log R₁ := by
    have h1 := Real.log_le_sub_one_of_pos hu₁_pos
    rw [Real.log_mul (Real.rpow_pos_of_pos hR1_pos _).ne' (Real.rpow_pos_of_pos hr1_pos _).ne',
      Real.log_rpow hR1_pos, Real.log_rpow hr1_pos] at h1
    have hmul := mul_le_mul_of_nonneg_left (neg_le_neg h1) hN'0.le
    have hsimp : N' * -((N' - 1) / N' * Real.log R₁ + -N'⁻¹ * Real.log r₁) =
        Real.log r₁ - (N' - 1) * Real.log R₁ := by field_simp [hN'0.ne']; ring
    linarith
  have hlog_R₀ : w₀ - 2 * w₀ ^ 2 ≤ Real.log R₀ :=
    (log_one_add_ge_sub_two_sq hw₀_ge).trans
      (Real.log_le_log (by linarith) (by dsimp only [w₀, R₀]; linarith [hR0_lb]))
  have hlog_R₁ : w₁ - 2 * w₁ ^ 2 ≤ Real.log R₁ :=
    (log_one_add_ge_sub_two_sq hw₁_ge).trans
      (Real.log_le_log (by linarith) (by dsimp only [w₁, R₁]; linarith [hR1_lb]))
  have hw₀_sq : w₀ ^ 2 ≤ D ^ 2 := sq_le_sq.mpr hw₀_abs
  have hw₁_sq : w₁ ^ 2 ≤ D ^ 2 := sq_le_sq.mpr hw₁_abs
  have hquad_sum : (N' - 1) * ((1 - t) * (w₀ - 2 * w₀ ^ 2) + t * (w₁ - 2 * w₁ ^ 2)) ≥
      K / 2 * t * (1 - t) * θ ^ 2 - 3 * (N' - 1) * D ^ 2 := by
    have hw_comb : (1 - t) * w₀ + t * w₁ = t * (1 - t) / 2 * D - D ^ 2 := by
      dsimp only [w₀, w₁]
      have hwt := distortion_quad_sum_weights t
      linear_combination D * hwt
    have hKD : (N' - 1) * (t * (1 - t) / 2 * D) = K / 2 * t * (1 - t) * θ ^ 2 := by
      dsimp only [D]; field_simp [hm0.ne']
    have hw_sq_comb : (1 - t) * w₀ ^ 2 + t * w₁ ^ 2 ≤ D ^ 2 := by
      have h0 := mul_le_mul_of_nonneg_left hw₀_sq ht1'.le
      have h1 := mul_le_mul_of_nonneg_left hw₁_sq ht0.le
      linarith
    have hexpand : (N' - 1) * ((1 - t) * (w₀ - 2 * w₀ ^ 2) + t * (w₁ - 2 * w₁ ^ 2)) =
        (N' - 1) * ((1 - t) * w₀ + t * w₁) - 2 * (N' - 1) * ((1 - t) * w₀ ^ 2 + t * w₁ ^ 2) := by
      ring
    have hmul_sq := mul_le_mul_of_nonneg_left hw_sq_comb (by linarith : 0 ≤ 2 * (N' - 1))
    rw [hexpand, hw_comb]
    linarith
  have hD_sq_bound : 3 * (N' - 1) * D ^ 2 ≤ 3 * M_cap ^ 2 / (N' - 1) := by
    have hsq_le : (K * θ ^ 2) ^ 2 ≤ M_cap ^ 2 :=
      sq_le_sq.mpr (by rwa [abs_of_pos hM_pos])
    have hlhs : 3 * (N' - 1) * D ^ 2 = 3 * (K * θ ^ 2) ^ 2 / (N' - 1) := by
      dsimp only [D]; field_simp [hm0.ne']
    rw [hlhs, div_le_div_iff_of_pos_right hm0]
    linarith
  have hF_split : N' * (1 -
      ((1 - t) * R₀ ^ ((N' - 1) / N') * r₀ ^ (-N'⁻¹) +
        t * R₁ ^ ((N' - 1) / N') * r₁ ^ (-N'⁻¹))) =
      (1 - t) * (N' * (1 - u₀)) + t * (N' * (1 - u₁)) := by
    dsimp only [u₀, u₁]; ring
  rw [hF_split]
  have h1 := mul_le_mul_of_nonneg_left hlog_u₀ ht1'.le
  have h2 := mul_le_mul_of_nonneg_left hlog_u₁ ht0.le
  have h3 := mul_le_mul_of_nonneg_left hlog_R₀ (mul_nonneg hm0.le ht1'.le)
  have h4 := mul_le_mul_of_nonneg_left hlog_R₁ (mul_nonneg hm0.le ht0.le)
  linarith

/-- **Finite-to-Infinite Curvature-Dimension Theorem (`CD(K, N) → CD(K, ∞)`)**: on any bounded
complete separable Borel metric-measure space `M` with finite full-support reference measure,
`M.CurvatureDimension K N` (`1 ≤ N`) unconditionally implies `M.CurvatureDimensionInfinity K`. -/
theorem curvatureDimensionInfinity_of_curvatureDimension {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [CompleteSpace X] [SecondCountableTopology X] [BorelSpace X]
    [BoundedSpace X] (M : TauCeti.MetricMeasureSpace X) [IsFiniteMeasure M.reference]
    (hsupp : M.support = Set.univ) {K N : ℝ} (hN : 1 ≤ N) (hCD : M.CurvatureDimension K N) :
    M.CurvatureDimensionInfinity K := by
  set m := M.reference
  refine ⟨hsupp, fun μ₀ μ₁ hE₀ hE₁ ↦ ?_⟩
  have hac₀ : ((μ₀ : ProbabilityMeasure X) : Measure X) ≪ m := by
    by_contra h
    exact hE₀ (TauCeti.boltzmannEntropy_of_not_absolutelyContinuous h)
  have hac₁ : ((μ₁ : ProbabilityMeasure X) : Measure X) ≪ m := by
    by_contra h
    exact hE₁ (TauCeti.boltzmannEntropy_of_not_absolutelyContinuous h)
  have hb₀ : Bornology.IsBounded ((μ₀ : ProbabilityMeasure X) : Measure X).support :=
    BoundedSpace.bounded_univ.subset (subset_univ _)
  have hb₁ : Bornology.IsBounded ((μ₁ : ProbabilityMeasure X) : Measure X).support :=
    BoundedSpace.bounded_univ.subset (subset_univ _)
  rw [TauCeti.MetricMeasureSpace.curvatureDimension_iff] at hCD
  obtain ⟨q, hq, γ, hγ, hall⟩ := hCD hac₀ hac₁ hb₀ hb₁
  have : IsProbabilityMeasure q := hq.toIsCoupling.isProbabilityMeasure
  -- Both endpoint Boltzmann entropies are finite real numbers.
  have hE₀_bot : TauCeti.boltzmannEntropy m ((μ₀ : ProbabilityMeasure X) : Measure X) ≠ ⊥ :=
    TauCeti.boltzmannEntropy_ne_bot
  have hE₁_bot : TauCeti.boltzmannEntropy m ((μ₁ : ProbabilityMeasure X) : Measure X) ≠ ⊥ :=
    TauCeti.boltzmannEntropy_ne_bot
  have hi₀ : Integrable (fun x ↦ (((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv m x).toReal *
      Real.log (((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv m x).toReal) m :=
    (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hac₀).mpr ⟨hE₀, hE₀_bot⟩
  have hi₁ : Integrable (fun x ↦ (((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv m x).toReal *
      Real.log (((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv m x).toReal) m :=
    (TauCeti.integrable_mul_log_iff_boltzmannEntropy_ne_top_and_ne_bot hac₁).mpr ⟨hE₁, hE₁_bot⟩
  set E₀ : ℝ := ∫ x, (((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv m x).toReal *
      Real.log (((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv m x).toReal ∂m
  set E₁ : ℝ := ∫ x, (((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv m x).toReal *
      Real.log (((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv m x).toReal ∂m
  have hEnt₀ : TauCeti.boltzmannEntropy m ((μ₀ : ProbabilityMeasure X) : Measure X) =
      (E₀ : EReal) := TauCeti.boltzmannEntropy_of_integrable hac₀ hi₀
  have hEnt₁ : TauCeti.boltzmannEntropy m ((μ₁ : ProbabilityMeasure X) : Measure X) =
      (E₁ : EReal) := TauCeti.boltzmannEntropy_of_integrable hac₁ hi₁
  refine ⟨γ, hγ, ?_⟩
  rw [hγ.convexAlong_iff]
  intro t ht
  rcases ht.1.eq_or_lt with rfl | ht0
  · rw [hγ.source, hEnt₀, hEnt₁]; norm_cast; simp
  rcases ht.2.eq_or_lt with rfl | ht1
  · rw [hγ.target, hEnt₀, hEnt₁]; norm_cast; simp
  have ht1' : 0 < 1 - t := sub_pos.mpr ht1
  obtain ⟨hac_t, _, hS_t⟩ := hall t ht
  -- Express `dist μ₀ μ₁ ^ 2` as `∫ z, dist z.1 z.2 ^ 2 ∂q`.
  obtain ⟨D_max, hD_max⟩ := Metric.isBounded_iff.mp (BoundedSpace.bounded_univ (α := X))
  set B_d : ℝ := max D_max 0
  have hdist_le (z : X × X) : dist z.1 z.2 ≤ B_d :=
    (hD_max (mem_univ z.1) (mem_univ z.2)).trans (le_max_left _ _)
  have hB_d_nn : 0 ≤ B_d := le_max_right _ _
  have hint_dsq : Integrable (fun z : X × X ↦ dist z.1 z.2 ^ 2) q :=
    Integrable.of_bound ((continuous_fst.dist continuous_snd).pow 2).aestronglyMeasurable
      (B_d ^ 2) (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ dist_nonneg (hdist_le z) 2)
  have hW_sq : dist μ₀ μ₁ ^ 2 = ∫ z, dist z.1 z.2 ^ 2 ∂q := by
    have hopt := hq.lintegral_eq
    have htc := TauCeti.wassersteinEDist_rpow_eq_transportCost measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top ((μ₀ : ProbabilityMeasure X) : Measure X)
      ((μ₁ : ProbabilityMeasure X) : Measure X)
    simp only [ENNReal.toReal_ofNat] at htc
    rw [← htc, ← TauCeti.WassersteinSpace.edist_def, edist_dist,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two] at hopt
    have hlint_eq : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂q =
        ENNReal.ofReal (∫ z, dist z.1 z.2 ^ 2 ∂q) := by
      refine (lintegral_congr fun z ↦ ?_).trans
        (ofReal_integral_eq_lintegral_ofReal hint_dsq (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
      rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg zero_le_two, Real.rpow_two]
    rw [hlint_eq] at hopt
    exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _)).mp hopt.symm
  -- Log-likelihood integrability and integral identity on `q`.
  have hq_fst : q.map Prod.fst = ((μ₀ : ProbabilityMeasure X) : Measure X) := by
    rw [← hq.toIsCoupling.fst_eq, Measure.fst]
  have hq_snd : q.map Prod.snd = ((μ₁ : ProbabilityMeasure X) : Measure X) := by
    rw [← hq.toIsCoupling.snd_eq, Measure.snd]
  have hllr₀ : Integrable (fun z : X × X ↦
      MeasureTheory.llr ((μ₀ : ProbabilityMeasure X) : Measure X) m z.1) q ∧
      ∫ z, MeasureTheory.llr ((μ₀ : ProbabilityMeasure X) : Measure X) m z.1 ∂q = E₀ := by
    have hi_llr₀ := (MeasureTheory.integrable_rnDeriv_mul_log_iff hac₀).mp hi₀
    have hi_map : Integrable (MeasureTheory.llr ((μ₀ : ProbabilityMeasure X) : Measure X) m)
        (q.map Prod.fst) := hq_fst.symm ▸ hi_llr₀
    have hi_comp : Integrable (fun z : X × X ↦
        MeasureTheory.llr ((μ₀ : ProbabilityMeasure X) : Measure X) m z.1) q :=
      hi_map.comp_measurable measurable_fst
    refine ⟨hi_comp, ?_⟩
    have hint_eq : ∫ z, MeasureTheory.llr ((μ₀ : ProbabilityMeasure X) : Measure X) m z.1 ∂q =
        ∫ x, MeasureTheory.llr ((μ₀ : ProbabilityMeasure X) : Measure X) m x
          ∂((μ₀ : ProbabilityMeasure X) : Measure X) := by
      rw [← hq_fst, integral_map measurable_fst.aemeasurable
        (MeasureTheory.measurable_llr _ _).aestronglyMeasurable]
    rw [hint_eq, ← MeasureTheory.integral_rnDeriv_smul hac₀]
    simp only [smul_eq_mul]
    rfl
  have hllr₁ : Integrable (fun z : X × X ↦
      MeasureTheory.llr ((μ₁ : ProbabilityMeasure X) : Measure X) m z.2) q ∧
      ∫ z, MeasureTheory.llr ((μ₁ : ProbabilityMeasure X) : Measure X) m z.2 ∂q = E₁ := by
    have hi_llr₁ := (MeasureTheory.integrable_rnDeriv_mul_log_iff hac₁).mp hi₁
    have hi_map : Integrable (MeasureTheory.llr ((μ₁ : ProbabilityMeasure X) : Measure X) m)
        (q.map Prod.snd) := hq_snd.symm ▸ hi_llr₁
    have hi_comp : Integrable (fun z : X × X ↦
        MeasureTheory.llr ((μ₁ : ProbabilityMeasure X) : Measure X) m z.2) q :=
      hi_map.comp_measurable measurable_snd
    refine ⟨hi_comp, ?_⟩
    have hint_eq : ∫ z, MeasureTheory.llr ((μ₁ : ProbabilityMeasure X) : Measure X) m z.2 ∂q =
        ∫ y, MeasureTheory.llr ((μ₁ : ProbabilityMeasure X) : Measure X) m y
          ∂((μ₁ : ProbabilityMeasure X) : Measure X) := by
      rw [← hq_snd, integral_map measurable_snd.aemeasurable
        (MeasureTheory.measurable_llr _ _).aestronglyMeasurable]
    rw [hint_eq, ← MeasureTheory.integral_rnDeriv_smul hac₁]
    simp only [smul_eq_mul]
    rfl
  -- `q`-a.e. positivity and finiteness of `rnDeriv`.
  have hae_pos₀ : ∀ᵐ z ∂q,
      0 < (((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv m z.1).toReal ∧
      ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv m z.1 < ∞ := by
    have hnz : ((μ₀ : ProbabilityMeasure X) : Measure X)
        {x | ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv m x = 0} = 0 := by
      have hm0 : MeasurableSet {x | ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv m x = 0} :=
        measurableSet_eq_fun (Measure.measurable_rnDeriv _ _) measurable_const
      have h1 : (m.withDensity (((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv m))
          {x | ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv m x = 0} = 0 := by
        rw [withDensity_apply _ hm0, setLIntegral_congr_fun hm0 (fun _ hx ↦ hx), lintegral_zero]
      rwa [Measure.withDensity_rnDeriv_eq _ _ hac₀] at h1
    have hae_nz : ∀ᵐ x ∂((μ₀ : ProbabilityMeasure X) : Measure X),
        ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv m x ≠ 0 :=
      ae_iff.mpr (by simpa only [not_ne_iff] using hnz)
    have hae_x : ∀ᵐ x ∂((μ₀ : ProbabilityMeasure X) : Measure X),
        0 < (((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv m x).toReal ∧
        ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv m x < ∞ := by
      filter_upwards [hac₀.ae_le (((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv_lt_top m),
        hae_nz] with x hlt hne
      exact ⟨ENNReal.toReal_pos hne hlt.ne, hlt⟩
    exact ae_of_ae_map measurable_fst.aemeasurable (by rwa [hq_fst])
  have hae_pos₁ : ∀ᵐ z ∂q,
      0 < (((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv m z.2).toReal ∧
      ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv m z.2 < ∞ := by
    have hnz : ((μ₁ : ProbabilityMeasure X) : Measure X)
        {y | ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv m y = 0} = 0 := by
      have hm0 : MeasurableSet {y | ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv m y = 0} :=
        measurableSet_eq_fun (Measure.measurable_rnDeriv _ _) measurable_const
      have h1 : (m.withDensity (((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv m))
          {y | ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv m y = 0} = 0 := by
        rw [withDensity_apply _ hm0, setLIntegral_congr_fun hm0 (fun _ hy ↦ hy), lintegral_zero]
      rwa [Measure.withDensity_rnDeriv_eq _ _ hac₁] at h1
    have hae_nz : ∀ᵐ y ∂((μ₁ : ProbabilityMeasure X) : Measure X),
        ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv m y ≠ 0 :=
      ae_iff.mpr (by simpa only [not_ne_iff] using hnz)
    have hae_y : ∀ᵐ y ∂((μ₁ : ProbabilityMeasure X) : Measure X),
        0 < (((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv m y).toReal ∧
        ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv m y < ∞ := by
      filter_upwards [hac₁.ae_le (((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv_lt_top m),
        hae_nz] with y hlt hne
      exact ⟨ENNReal.toReal_pos hne hlt.ne, hlt⟩
    exact ae_of_ae_map measurable_snd.aemeasurable (by rwa [hq_snd])
  -- Pass `N' → ∞` along `tendsto_mul_renyiEntropy_add_measureReal_univ_nhds_boltzmannEntropy`.
  set M_cap : ℝ := (|K| + 1) * (B_d ^ 2 + 1)
  have hM_cap_pos : 1 ≤ M_cap := by
    have : 0 ≤ |K| * B_d ^ 2 + |K| + B_d ^ 2 := by positivity
    dsimp only [M_cap]; nlinarith
  set N_start : ℝ := max N (2 + 4 * M_cap)
  set C_err : ℝ := 3 * M_cap ^ 2
  have hlim_lhs : Tendsto (fun N' : ℝ ↦
      (N' : EReal) * (TauCeti.renyiEntropy N' m ((γ t : ProbabilityMeasure X) : Measure X) +
        ((γ t : ProbabilityMeasure X) : Measure X).real univ))
      atTop (𝓝 (TauCeti.boltzmannEntropy m ((γ t : ProbabilityMeasure X) : Measure X))) :=
    TauCeti.tendsto_mul_renyiEntropy_add_measureReal_univ_nhds_boltzmannEntropy
      (A := univ) (by simp) (measure_ne_top m univ)
  set target_real : ℝ := (1 - t) * E₀ + t * E₁ - K / 2 * t * (1 - t) * dist μ₀ μ₁ ^ 2
  have htarget_eq : ((1 - t : ℝ) : EReal) *
        TauCeti.boltzmannEntropy m ((μ₀ : ProbabilityMeasure X) : Measure X) +
      (t : EReal) * TauCeti.boltzmannEntropy m ((μ₁ : ProbabilityMeasure X) : Measure X) -
      ((K / 2 * t * (1 - t) * dist μ₀ μ₁ ^ 2 : ℝ) : EReal) = (target_real : EReal) := by
    rw [hEnt₀, hEnt₁]; norm_cast
  rw [htarget_eq]
  have hlim_rhs : Tendsto (fun N' : ℝ ↦ ((target_real + C_err / (N' - 1) : ℝ) : EReal))
      atTop (𝓝 (target_real : EReal)) := by
    refine EReal.tendsto_coe.mpr ?_
    have h0 : Tendsto (fun N' : ℝ ↦ C_err / (N' - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ (-1) tendsto_id)
    simpa using tendsto_const_nhds.add h0
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
  filter_upwards [eventually_ge_atTop N_start] with N' hN'_ge
  have hN'_N : N ≤ N' := (le_max_left _ _).trans hN'_ge
  have hN'_4M : 2 + 4 * M_cap ≤ N' := (le_max_right _ _).trans hN'_ge
  have hm_pos : 4 * M_cap ≤ N' - 1 := by linarith
  have hm_gt1 : 1 < N' := by linarith
  have hN'0 : 0 < N' := by linarith
  have hm0 : 0 < N' - 1 := by linarith
  -- Evaluate `hS_t N' hN'_N` and convert to a real inequality.
  have hstep := hS_t N' hN'_N
  have hbot_t : TauCeti.renyiEntropy N' m ((γ t : ProbabilityMeasure X) : Measure X) ≠ ⊥ :=
    TauCeti.renyiEntropy_ne_bot (one_le_two.trans (by linarith))
  rw [TauCeti.renyiEntropy_eq_neg_lintegral hN'0] at hstep hbot_t
  set I_lhs := ∫⁻ x, ((γ t : ProbabilityMeasure X) : Measure X).rnDeriv m x *
    ((γ t : ProbabilityMeasure X) : Measure X).rnDeriv m x ^ (-N'⁻¹) ∂m
  set I_rhs := ∫⁻ z, (TauCeti.distortionTau K N' (1 - t) (dist z.1 z.2) *
      ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv m z.1 ^ (-N'⁻¹) +
    TauCeti.distortionTau K N' t (dist z.1 z.2) *
      ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv m z.2 ^ (-N'⁻¹)) ∂q
  have hI_lhs_fin : I_lhs ≠ ∞ := by
    intro htop; exact hbot_t (by simp [htop])
  have hI_rhs_le : I_rhs ≤ I_lhs := by
    rwa [EReal.neg_le_neg_iff, EReal.coe_ennreal_le_coe_ennreal_iff] at hstep
  have hI_rhs_fin : I_rhs ≠ ∞ := ne_top_of_le_ne_top hI_lhs_fin hI_rhs_le
  -- Rewrite LHS as `((N' * (1 - I_lhs.toReal) : ℝ) : EReal)`.
  have hlhs_eq : (N' : EReal) * (-(I_lhs : EReal) +
      (((γ t : ProbabilityMeasure X) : Measure X).real univ : EReal)) =
      ((N' * (1 - I_lhs.toReal) : ℝ) : EReal) := by
    rw [probReal_univ, ← EReal.coe_ennreal_toReal hI_lhs_fin]
    norm_cast; ring
  rw [TauCeti.renyiEntropy_eq_neg_lintegral hN'0, hlhs_eq, EReal.coe_le_coe_iff]
  have htoReal_le : I_rhs.toReal ≤ I_lhs.toReal :=
    ENNReal.toReal_mono hI_lhs_fin hI_rhs_le
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left htoReal_le 1) hN'0.le).trans ?_
  -- Identify `I_rhs.toReal` as `∫ z, F z ∂q` and bound `N' * (1 - F z)` pointwise `q`-a.e.
  let R₀_fn (z : X × X) : ℝ := (TauCeti.distortionSigma K (N' - 1) (1 - t) (dist z.1 z.2)).toReal /
    (1 - t)
  let R₁_fn (z : X × X) : ℝ := (TauCeti.distortionSigma K (N' - 1) t (dist z.1 z.2)).toReal / t
  let r₀_fn (z : X × X) : ℝ := (((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv m z.1).toReal
  let r₁_fn (z : X × X) : ℝ := (((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv m z.2).toReal
  let F_fn (z : X × X) : ℝ :=
    (1 - t) * R₀_fn z ^ ((N' - 1) / N') * r₀_fn z ^ (-N'⁻¹) +
      t * R₁_fn z ^ ((N' - 1) / N') * r₁_fn z ^ (-N'⁻¹)
  have hD_small (z : X × X) : |K * dist z.1 z.2 ^ 2 / (N' - 1)| ≤ 1 / 4 := by
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (dist z.1 z.2)), abs_of_pos hm0,
      div_le_iff₀ hm0]
    have hd2 : dist z.1 z.2 ^ 2 ≤ B_d ^ 2 := pow_le_pow_left₀ dist_nonneg (hdist_le z) 2
    have hnum : |K| * dist z.1 z.2 ^ 2 ≤ M_cap := by
      dsimp only [M_cap]
      calc |K| * dist z.1 z.2 ^ 2 ≤ |K| * B_d ^ 2 := mul_le_mul_of_nonneg_left hd2 (abs_nonneg K)
        _ ≤ (|K| + 1) * (B_d ^ 2 + 1) := by nlinarith [abs_nonneg K, sq_nonneg B_d]
    linarith
  have hK_lt_pi (z : X × X) : K * dist z.1 z.2 ^ 2 < (N' - 1) * Real.pi ^ 2 := by
    have h1 : K * dist z.1 z.2 ^ 2 / (N' - 1) ≤ 1 / 4 := (abs_le.mp (hD_small z)).2
    have h2 : K * dist z.1 z.2 ^ 2 ≤ (1 / 4) * (N' - 1) := (div_le_iff₀ hm0).mp h1
    have hpi2 : (4 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
    nlinarith
  have hF_nonneg (z : X × X) : 0 ≤ F_fn z := by
    dsimp only [F_fn, R₀_fn, R₁_fn, r₀_fn, r₁_fn]
    positivity
  have hF_meas : Measurable F_fn := by
    have hm_sig (s : ℝ) : Measurable fun z : X × X ↦
        (TauCeti.distortionSigma K (N' - 1) s (dist z.1 z.2)).toReal :=
      ((measurable_distortionSigma_right hm0).comp
        (continuous_fst.dist continuous_snd).measurable).ennreal_toReal
    have hm_r0 : Measurable r₀_fn :=
      ((Measure.measurable_rnDeriv _ _).comp measurable_fst).ennreal_toReal
    have hm_r1 : Measurable r₁_fn :=
      ((Measure.measurable_rnDeriv _ _).comp measurable_snd).ennreal_toReal
    dsimp only [F_fn, R₀_fn, R₁_fn]
    exact ((measurable_const.mul (((hm_sig (1 - t)).div_const (1 - t)).pow_const _)).mul
      (hm_r0.pow_const _)).add
      ((measurable_const.mul (((hm_sig t).div_const t).pow_const _)).mul (hm_r1.pow_const _))
  have hae_ofReal_F : (fun z : X × X ↦
      TauCeti.distortionTau K N' (1 - t) (dist z.1 z.2) *
        ((μ₀ : ProbabilityMeasure X) : Measure X).rnDeriv m z.1 ^ (-N'⁻¹) +
      TauCeti.distortionTau K N' t (dist z.1 z.2) *
        ((μ₁ : ProbabilityMeasure X) : Measure X).rnDeriv m z.2 ^ (-N'⁻¹)) =ᵐ[q]
      fun z ↦ ENNReal.ofReal (F_fn z) := by
    filter_upwards [hae_pos₀, hae_pos₁] with z ⟨hr0_pos, hr0_lt⟩ ⟨hr1_pos, hr1_lt⟩
    exact distortionTau_sum_eq_ofReal hm0 ht0 ht1 (hD_small z) hr0_pos hr0_lt hr1_pos hr1_lt
  have hlint_F : I_rhs = ∫⁻ z, ENNReal.ofReal (F_fn z) ∂q := lintegral_congr_ae hae_ofReal_F
  have hint_F : Integrable F_fn q := by
    refine ⟨hF_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have heq : (fun z ↦ ENNReal.ofReal ‖F_fn z‖) = fun z ↦ ENNReal.ofReal (F_fn z) := by
      ext z; rw [Real.norm_of_nonneg (hF_nonneg z)]
    rw [heq, ← hlint_F]
    exact lt_top_iff_ne_top.mpr hI_rhs_fin
  have htoReal_F : I_rhs.toReal = ∫ z, F_fn z ∂q := by
    rw [hlint_F, ← ofReal_integral_eq_lintegral_ofReal hint_F (ae_of_all _ hF_nonneg),
      ENNReal.toReal_ofReal (integral_nonneg hF_nonneg)]
  rw [htoReal_F]
  -- Pointwise bound on `N' * (1 - F_fn z)` up to `O(1 / (N' - 1))`.
  have hae_pt : ∀ᵐ z ∂q, N' * (1 - F_fn z) ≤
      (1 - t) * MeasureTheory.llr ((μ₀ : ProbabilityMeasure X) : Measure X) m z.1 +
      t * MeasureTheory.llr ((μ₁ : ProbabilityMeasure X) : Measure X) m z.2 -
      K / 2 * t * (1 - t) * dist z.1 z.2 ^ 2 + C_err / (N' - 1) := by
    filter_upwards [hae_pos₀, hae_pos₁] with z ⟨hr0_pos, _⟩ ⟨hr1_pos, _⟩
    have hKD_abs : |K * dist z.1 z.2 ^ 2| ≤ M_cap := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (dist z.1 z.2))]
      have hd2 : dist z.1 z.2 ^ 2 ≤ B_d ^ 2 := pow_le_pow_left₀ dist_nonneg (hdist_le z) 2
      calc |K| * dist z.1 z.2 ^ 2 ≤ |K| * B_d ^ 2 := mul_le_mul_of_nonneg_left hd2 (abs_nonneg K)
        _ ≤ M_cap := by dsimp only [M_cap]; nlinarith [abs_nonneg K, sq_nonneg B_d]
    exact distortion_integrand_upper_bound hm0 ht0 ht1 (hD_small z) hKD_abs
      (zero_lt_one.trans_le hM_cap_pos) hr0_pos hr1_pos
  -- Integrate `hae_pt` against the probability coupling `q`.
  have hint_lhs : Integrable (fun z ↦ N' * (1 - F_fn z)) q :=
    ((integrable_const 1).sub hint_F).const_mul N'
  have hint_rhs : Integrable (fun z ↦
      (1 - t) * MeasureTheory.llr ((μ₀ : ProbabilityMeasure X) : Measure X) m z.1 +
      t * MeasureTheory.llr ((μ₁ : ProbabilityMeasure X) : Measure X) m z.2 -
      K / 2 * t * (1 - t) * dist z.1 z.2 ^ 2 + C_err / (N' - 1)) q :=
    (((hllr₀.1.const_mul (1 - t)).add (hllr₁.1.const_mul t)).sub
      (hint_dsq.const_mul (K / 2 * t * (1 - t)))).add (integrable_const _)
  have hint_mono := integral_mono_ae hint_lhs hint_rhs hae_pt
  have hlhs_int : ∫ z, N' * (1 - F_fn z) ∂q = N' * (1 - ∫ z, F_fn z ∂q) := by
    rw [integral_const_mul, integral_sub (integrable_const 1) hint_F, integral_const,
      probReal_univ, one_smul]
  have hrhs_int : ∫ z,
      ((1 - t) * MeasureTheory.llr ((μ₀ : ProbabilityMeasure X) : Measure X) m z.1 +
        t * MeasureTheory.llr ((μ₁ : ProbabilityMeasure X) : Measure X) m z.2 -
        K / 2 * t * (1 - t) * dist z.1 z.2 ^ 2 + C_err / (N' - 1)) ∂q =
      target_real + C_err / (N' - 1) := by
    have hi1 : Integrable (fun z : X × X ↦
        (1 - t) * MeasureTheory.llr ((μ₀ : ProbabilityMeasure X) : Measure X) m z.1) q :=
      hllr₀.1.const_mul (1 - t)
    have hi2 : Integrable (fun z : X × X ↦
        t * MeasureTheory.llr ((μ₁ : ProbabilityMeasure X) : Measure X) m z.2) q :=
      hllr₁.1.const_mul t
    have hi3 : Integrable (fun z : X × X ↦ K / 2 * t * (1 - t) * dist z.1 z.2 ^ 2) q :=
      hint_dsq.const_mul (K / 2 * t * (1 - t))
    have hi12 : Integrable (fun z : X × X ↦
        (1 - t) * MeasureTheory.llr ((μ₀ : ProbabilityMeasure X) : Measure X) m z.1 +
          t * MeasureTheory.llr ((μ₁ : ProbabilityMeasure X) : Measure X) m z.2) q :=
      hi1.add hi2
    have hi123 : Integrable (fun z : X × X ↦
        (1 - t) * MeasureTheory.llr ((μ₀ : ProbabilityMeasure X) : Measure X) m z.1 +
          t * MeasureTheory.llr ((μ₁ : ProbabilityMeasure X) : Measure X) m z.2 -
          K / 2 * t * (1 - t) * dist z.1 z.2 ^ 2) q :=
      hi12.sub hi3
    rw [integral_add hi123 (integrable_const _), integral_sub hi12 hi3, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
      probReal_univ, one_smul, hllr₀.2, hllr₁.2, ← hW_sq]
  rwa [hlhs_int, hrhs_int] at hint_mono

end FiniteToInfiniteCD

end RoughRicciPolytopes

end
