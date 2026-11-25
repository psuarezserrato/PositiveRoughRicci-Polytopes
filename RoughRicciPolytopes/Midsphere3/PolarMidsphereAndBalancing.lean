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

public import RoughRicciPolytopes.Midsphere3.PlanarThreeConnected
public import RoughRicciPolytopes.SphereCD.SphericalMetricMeasure
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Canonical $3$-Polytope Midsphere Witness and Spherical Voronoi Discretization (`M4`)

This module packages canonical midsphere realizations of full-dimensional convex $3$-polytopes via
the explicit geometric witness structure `CanonicalMidsphere3 P` and constructs the associated
spherical Voronoi discretization on `SphereMMS 2 C.c C.r_mid C.r_mid_pos` entering Theorem 1
(`thm_pos_roughBS_3polyhedra`) and Corollary 2 (`cor_BM_roughBS_diam_bd`):

1. **`CanonicalMidsphere3 P`**: bundles a combinatorially isomorphic canonical $3$-polytope
   `P_can : ConvexPolytope 3` (`iso : P_can.oneSkeleton ≃g P.oneSkeleton`), interior midsphere
   center `c ∈ interior P_can.carrier`, midsphere radius `0 < r_mid`, edge-line orthogonal tangency
   points `tangencyPoint e ∈ Metric.sphere c r_mid` on `affineSpan ℝ {u.1, v.1}`, and Springborn
   centroid balance `∑ e ∈ P_can.oneSkeleton.edgeFinset, (tangencyPoint e - c) = 0` (leaving the
   converse circle-packing direction of Steinitz / Koebe–Andreev–Thurston as future work).
2. **Orthogonal & Polar Tangency Consequences**: proves that for every edge `s(u, v)`,
   `tangencyPoint s(u, v)` is the unique closest point to `c` on `affineSpan ℝ {u.1, v.1}` and that
   the edge line lies inside the polar tangent plane `{z | ⟪tangencyPoint e - c, z - c⟫ = r_mid^2}`,
   with the literal centroid of all edge tangency points equal to `c`.
3. **Spherical Voronoi Discretization (`canonicalVoronoiDiscretization`, `maxVoronoiRadius`,
   `canonicalSkeletonSphereSpace`)**: projects the vertices of `P_can` radially onto
   `RoundSphere 2 C.c C.r_mid`, proves strict positivity and sharp hemisphere/diameter bounds
   `0 < maxVoronoiRadius C < (π / 2) * C.r_mid < π * C.r_mid`, constructs the tie-broken
   `VoronoiDiscretization (SphereMMS 2 C.c C.r_mid C.r_mid_pos)`, and proves unconditional full
   support `(canonicalSkeletonSphereSpace C).support = Set.univ` and diameter bound
   `Metric.diam Set.univ ≤ Real.pi * C.r_mid`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric AffineSubspace
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Topology

namespace RoughRicciPolytopes

/-! ### 1. Midsphere Discretization Scale `T0` Helpers -/

-- tier: T0
theorem four_mul_radius_add_pos {r ε : ℝ} (hr : 0 < r) (hε : 0 ≤ ε) :
    0 < 4 * r + ε :=
  by
  linarith

-- tier: T0
theorem radius_le_quarter_four_mul_add {r ε : ℝ} (hε : 0 ≤ ε) :
    r ≤ (4 * r + ε) / 4 :=
  by
  linarith

-- tier: T0
theorem lt_pi_mul_of_lt_half_pi_mul {w r : ℝ} (hr : 0 < r)
    (hw : w < (Real.pi / 2) * r) :
    w < Real.pi * r :=
  hw.trans (mul_lt_mul_of_pos_right (half_lt_self Real.pi_pos) hr)

-- tier: T0
theorem midsphere_curv_pos {r : ℝ} (hr : 0 < r) :
    0 < 1 / r ^ 2 :=
  by
  field_simp [hr]
  linarith

/-! ### 2. `CanonicalMidsphere3` Witness Structure and Polar/Orthogonal Tangency -/

/-- Classical decidability of adjacency in `P.oneSkeleton`, enabling `P.oneSkeleton.edgeFinset`
synthesis without site-local `Classical` instances. -/
instance ConvexPolytope.instDecidableRelOneSkeletonAdj {N : ℕ} (P : ConvexPolytope N) :
    DecidableRel P.oneSkeleton.Adj :=
  Classical.decRel P.oneSkeleton.Adj

/-- Explicit geometric witness structure for a canonical midsphere realization of a convex
$3$-polytope `P : ConvexPolytope 3` (Ziegler 1995, Ch. 4; Springborn 2005):
a combinatorially isomorphic convex $3$-polytope `P_can` whose edge lines are orthogonally tangent
to a sphere $S^2(c, r_{\mathrm{mid}})$ centered at `c ∈ interior P_can.carrier` with
centroid-balanced tangency points $\sum_{e \in E} (p_e - c) = 0$. -/
structure CanonicalMidsphere3 (P : ConvexPolytope 3) where
  /-- Canonical convex $3$-polytope realizing the combinatorial $1$-skeleton of `P`. -/
  P_can : ConvexPolytope 3
  /-- Combinatorial $1$-skeleton isomorphism `G(P_can) ≃g G(P)`. -/
  iso : P_can.oneSkeleton ≃g P.oneSkeleton
  /-- Center $c \in \mathbb{R}^3$ of the midsphere. -/
  c : Euc 3
  /-- The midsphere center lies strictly in the interior of `P_can`. -/
  c_mem_interior : c ∈ interior P_can.carrier
  /-- Radius $r_{\mathrm{mid}} > 0$ of the midsphere. -/
  r_mid : ℝ
  /-- Strict positivity of the midsphere radius. -/
  r_mid_pos : 0 < r_mid
  /-- Tangency point $p_e \in \mathbb{R}^3$ assigned to each unordered vertex pair `e`. -/
  tangencyPoint : Sym2 P_can.Vertex → Euc 3
  /-- Every edge `e ∈ P_can.oneSkeleton.edgeSet` meets $S^2(c, r_{\mathrm{mid}})$ at
  `tangencyPoint e`. -/
  tangency_mem_sphere :
    ∀ ⦃e : Sym2 P_can.Vertex⦄, e ∈ P_can.oneSkeleton.edgeSet →
      tangencyPoint e ∈ Metric.sphere c r_mid
  /-- Orthogonal edge-line tangency: for every adjacent pair `u, v`, `tangencyPoint s(u, v)` lies
  on the affine line `affineSpan ℝ {u.1, v.1}` and `tangencyPoint s(u, v) - c` is orthogonal to the
  edge direction `v.1 - u.1`. -/
  tangency_on_edge_line_orth :
    ∀ ⦃u v : P_can.Vertex⦄, P_can.oneSkeleton.Adj u v →
      tangencyPoint s(u, v) ∈ affineSpan ℝ ({u.1, v.1} : Set (Euc 3)) ∧
        ⟪tangencyPoint s(u, v) - c, v.1 - u.1⟫ = 0
  /-- Springborn centroid balance: the midsphere center `c` is the centroid of the edge tangency
  points ($\sum_{e \in E(P_{\mathrm{can}})} (p_e - c) = 0$). -/
  centroid_balanced :
    ∑ e ∈ P_can.oneSkeleton.edgeFinset, (tangencyPoint e - c) = 0

namespace CanonicalMidsphere3

variable {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P)

/-- Both `P.oneSkeleton` and `C.P_can.oneSkeleton` are $3$-connected. -/
theorem oneSkeleton_isThreeConnected : C.P_can.oneSkeleton.IsThreeConnected :=
  C.P_can.oneSkeleton_isThreeConnected

/-- For any adjacent `u, v : C.P_can.Vertex`, `C.tangencyPoint s(u, v)` lies on
`Metric.sphere C.c C.r_mid`. -/
theorem tangencyPoint_adj_mem_sphere {u v : C.P_can.Vertex}
    (hadj : C.P_can.oneSkeleton.Adj u v) :
    C.tangencyPoint s(u, v) ∈ Metric.sphere C.c C.r_mid :=
  C.tangency_mem_sphere (C.P_can.oneSkeleton.mem_edgeSet.mpr hadj)

/-- Norm identity `‖C.tangencyPoint e - C.c‖ = C.r_mid` for every edge `e`. -/
theorem norm_tangencyPoint_sub_center {e : Sym2 C.P_can.Vertex}
    (he : e ∈ C.P_can.oneSkeleton.edgeSet) :
    ‖C.tangencyPoint e - C.c‖ = C.r_mid := by
  simpa [dist_eq_norm] using Metric.mem_sphere.mp (C.tangency_mem_sphere he)

private theorem sub_tangency_mem_span_edge {u v : C.P_can.Vertex}
    (hadj : C.P_can.oneSkeleton.Adj u v) {y : Euc 3}
    (hy : y ∈ affineSpan ℝ ({u.1, v.1} : Set (Euc 3))) :
    y - C.tangencyPoint s(u, v) ∈ (ℝ ∙ (v.1 - u.1)) := by
  have hp_aff : C.tangencyPoint s(u, v) ∈ affineSpan ℝ ({u.1, v.1} : Set (Euc 3)) :=
    (C.tangency_on_edge_line_orth hadj).1
  have hvsub : y -ᵥ C.tangencyPoint s(u, v) ∈ vectorSpan ℝ ({u.1, v.1} : Set (Euc 3)) := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction hy hp_aff
  have hspan_sub : vectorSpan ℝ ({u.1, v.1} : Set (Euc 3)) ≤ (ℝ ∙ (v.1 - u.1)) := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert u.1 {v.1}), Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    dsimp only
    rcases Set.mem_insert_iff.mp hw with rfl | hw_v
    · simp
    · rw [Set.mem_singleton_iff.mp hw_v, vsub_eq_sub]
      exact Submodule.mem_span_singleton_self _
  simpa only [vsub_eq_sub] using hspan_sub hvsub

/-- **Pythagorean Edge-Line Identity**: for every point `y` on the affine line of an edge `s(u, v)`,
`dist y C.c ^ 2 = C.r_mid ^ 2 + dist y (C.tangencyPoint s(u, v)) ^ 2`. -/
theorem dist_sq_center_eq_of_mem_edge_line {u v : C.P_can.Vertex}
    (hadj : C.P_can.oneSkeleton.Adj u v) {y : Euc 3}
    (hy : y ∈ affineSpan ℝ ({u.1, v.1} : Set (Euc 3))) :
    dist y C.c ^ 2 = C.r_mid ^ 2 + dist y (C.tangencyPoint s(u, v)) ^ 2 := by
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (C.sub_tangency_mem_span_edge hadj hy)
  have horth : ⟪C.tangencyPoint s(u, v) - C.c, y - C.tangencyPoint s(u, v)⟫ = 0 := by
    rw [← ht, inner_smul_right, (C.tangency_on_edge_line_orth hadj).2, mul_zero]
  have hnorm_p : ‖C.tangencyPoint s(u, v) - C.c‖ = C.r_mid :=
    C.norm_tangencyPoint_sub_center (C.P_can.oneSkeleton.mem_edgeSet.mpr hadj)
  have hsplit : y - C.c =
      (C.tangencyPoint s(u, v) - C.c) + (y - C.tangencyPoint s(u, v)) := by abel
  rw [dist_eq_norm, dist_eq_norm, hsplit, norm_add_sq_real, hnorm_p, horth]
  ring

/-- Every affine edge line of `C.P_can` stays at distance at least `C.r_mid` from `C.c` (so no edge
line enters the open ball `Metric.ball C.c C.r_mid`). -/
theorem r_mid_le_dist_center_of_mem_edge_line {u v : C.P_can.Vertex}
    (hadj : C.P_can.oneSkeleton.Adj u v) {y : Euc 3}
    (hy : y ∈ affineSpan ℝ ({u.1, v.1} : Set (Euc 3))) :
    C.r_mid ≤ dist y C.c := by
  have hsq : C.r_mid ^ 2 ≤ dist y C.c ^ 2 := by
    rw [C.dist_sq_center_eq_of_mem_edge_line hadj hy]
    linarith [sq_nonneg (dist y (C.tangencyPoint s(u, v)))]
  exact le_of_sq_le_sq hsq dist_nonneg

/-- **Unique Closest-Point Tangency Theorem**: on the affine line `affineSpan ℝ {u.1, v.1}` of an
edge `s(u, v)`, `C.tangencyPoint s(u, v)` is the unique point at distance `C.r_mid` from `C.c`
(and the unique closest point to `C.c`). -/
theorem dist_center_eq_r_mid_iff_eq_tangencyPoint {u v : C.P_can.Vertex}
    (hadj : C.P_can.oneSkeleton.Adj u v) {y : Euc 3}
    (hy : y ∈ affineSpan ℝ ({u.1, v.1} : Set (Euc 3))) :
    dist y C.c = C.r_mid ↔ y = C.tangencyPoint s(u, v) := by
  constructor
  · intro hd
    have hpyth := C.dist_sq_center_eq_of_mem_edge_line hadj hy
    rw [hd] at hpyth
    have hd0 : dist y (C.tangencyPoint s(u, v)) = 0 := sq_eq_zero_iff.mp (by linarith)
    exact dist_eq_zero.mp hd0
  · rintro rfl
    exact Metric.mem_sphere.mp (C.tangencyPoint_adj_mem_sphere hadj)

/-- **Polar Tangent-Plane Identity**: for every edge `s(u, v)` and every point `y` on
`affineSpan ℝ {u.1, v.1}`, `⟪C.tangencyPoint s(u, v) - C.c, y - C.c⟫ = C.r_mid ^ 2`. -/
theorem inner_tangencyPoint_eq_sq_of_mem_edge_line {u v : C.P_can.Vertex}
    (hadj : C.P_can.oneSkeleton.Adj u v) {y : Euc 3}
    (hy : y ∈ affineSpan ℝ ({u.1, v.1} : Set (Euc 3))) :
    ⟪C.tangencyPoint s(u, v) - C.c, y - C.c⟫ = C.r_mid ^ 2 := by
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (C.sub_tangency_mem_span_edge hadj hy)
  have horth : ⟪C.tangencyPoint s(u, v) - C.c, y - C.tangencyPoint s(u, v)⟫ = 0 := by
    rw [← ht, inner_smul_right, (C.tangency_on_edge_line_orth hadj).2, mul_zero]
  have hnorm_p : ‖C.tangencyPoint s(u, v) - C.c‖ = C.r_mid :=
    C.norm_tangencyPoint_sub_center (C.P_can.oneSkeleton.mem_edgeSet.mpr hadj)
  have hsplit : y - C.c =
      (C.tangencyPoint s(u, v) - C.c) + (y - C.tangencyPoint s(u, v)) := by abel
  rw [hsplit, inner_add_right, real_inner_self_eq_norm_sq, hnorm_p, horth, add_zero]

/-- `C.P_can.oneSkeleton.edgeFinset` is nonempty (in fact $|E| \ge 6$ for every $3$-polytope). -/
theorem edgeFinset_nonempty : C.P_can.oneSkeleton.edgeFinset.Nonempty := by
  obtain ⟨⟨u, v⟩, he⟩ := directedEdges_nonempty (N := 2) C.P_can (by omega)
  have hadj : C.P_can.oneSkeleton.Adj u v := (mem_directedEdges_iff C.P_can (u, v)).mp he
  exact ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr (C.P_can.oneSkeleton.mem_edgeSet.mpr hadj)⟩

/-- Normalized centroid identity: the arithmetic mean of `C.tangencyPoint e` over all edges of
`C.P_can` equals the midsphere center `C.c`. -/
theorem centroid_tangencyPoints_eq_center :
    (C.P_can.oneSkeleton.edgeFinset.card : ℝ)⁻¹ •
      ∑ e ∈ C.P_can.oneSkeleton.edgeFinset, C.tangencyPoint e = C.c := by
  have hpos : (0 : ℝ) < (C.P_can.oneSkeleton.edgeFinset.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr C.edgeFinset_nonempty)
  have hbal := C.centroid_balanced
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ] at hbal
  have hsum_eq : ∑ e ∈ C.P_can.oneSkeleton.edgeFinset, C.tangencyPoint e =
      (C.P_can.oneSkeleton.edgeFinset.card : ℝ) • C.c := sub_eq_zero.mp hbal
  rw [hsum_eq, inv_smul_smul₀ hpos.ne']

end CanonicalMidsphere3

/-! ### 3. Radially Projected Vertex Net & Spherical Voronoi Discretization -/

section CanonicalSphericalVoronoi

variable {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P)

/-- Positivity of the vertex count `0 < Fintype.card C.P_can.Vertex` (`4 ≤ |V|`). -/
theorem card_can_vertex_pos : 0 < Fintype.card C.P_can.Vertex := by
  have h4 : 4 ≤ Fintype.card C.P_can.Vertex :=
    vertex_card_ge_four_of_three_le (le_refl 3) C.P_can.card_vertex_ge_succ
  omega

/-- Radial projection of a canonical vertex `v : C.P_can.Vertex` onto `RoundSphere 2 C.c C.r_mid`.
-/
def canonicalProjectedVertex (v : C.P_can.Vertex) : RoundSphere 2 C.c C.r_mid :=
  RoundSphere.ofSphere (projectedVertex (N := 2) C.P_can C.c_mem_interior C.r_mid_pos v)

/-- Injective embedding `C.P_can.Vertex ↪ RoundSphere 2 C.c C.r_mid` via radial projection. -/
def canonicalProjectedVertexEmbedding :
    C.P_can.Vertex ↪ RoundSphere 2 C.c C.r_mid :=
  (projectedVertexEmbedding (N := 2) C.P_can C.c_mem_interior C.r_mid_pos).trans
    (RoundSphere.equivSphere 2 C.c C.r_mid).symm.toEmbedding

/-- Indexed finite net `Fin (Fintype.card C.P_can.Vertex) ↪ RoundSphere 2 C.c C.r_mid` of radially
projected vertices of `C.P_can` on the midsphere. -/
def canonicalProjectedVertexNet :
    Fin (Fintype.card C.P_can.Vertex) ↪ RoundSphere 2 C.c C.r_mid :=
  (projectedVertexNet (N := 2) C.P_can C.c_mem_interior C.r_mid_pos).trans
    (RoundSphere.equivSphere 2 C.c C.r_mid).symm.toEmbedding

@[simp]
theorem toSphere_canonicalProjectedVertexNet (i : Fin (Fintype.card C.P_can.Vertex)) :
    (canonicalProjectedVertexNet C i).toSphere =
      projectedVertexNet (N := 2) C.P_can C.c_mem_interior C.r_mid_pos i :=
  rfl

/-- Every projected vertex of `C.P_can` occurs in `canonicalProjectedVertexNet C`. -/
theorem exists_canonicalProjectedVertexNet_eq (v : C.P_can.Vertex) :
    ∃ j : Fin (Fintype.card C.P_can.Vertex),
      (canonicalProjectedVertexNet C j).toSphere =
        projectedVertex (N := 2) C.P_can C.c_mem_interior C.r_mid_pos v :=
  exists_projectedVertexNet_eq (N := 2) C.P_can C.c_mem_interior C.r_mid_pos v

/-- Every point in the $i$-th tie-broken Voronoi cell around `canonicalProjectedVertexNet C` lies
within intrinsic spherical distance `maxFacetCircumradius C.P_can C.c_mem_interior C.r_mid_pos`
of its cell center. -/
theorem dist_voronoiCell_le_maxFacetCircumradius (i : Fin (Fintype.card C.P_can.Vertex))
    (x : RoundSphere 2 C.c C.r_mid) (hx : x ∈ voronoiCell (canonicalProjectedVertexNet C) i) :
    dist (canonicalProjectedVertexNet C i) x ≤
      maxFacetCircumradius (N := 2) C.P_can C.c_mem_interior C.r_mid_pos :=
  RoundSphere.voronoiRadius_le_maxFacetCircumradius_roundSphere C.P_can C.c_mem_interior
    C.r_mid_pos (canonicalProjectedVertexNet C) (exists_canonicalProjectedVertexNet_eq C) i x hx

/-- Exact spherical radius $\sup_{x \in A_i} d_S(v_i, x)$ of the $i$-th tie-broken Voronoi cell on
`RoundSphere 2 C.c C.r_mid`. -/
def canonicalVoronoiCellRadius (i : Fin (Fintype.card C.P_can.Vertex)) : ℝ :=
  sSup ((dist (canonicalProjectedVertexNet C i)) '' voronoiCell (canonicalProjectedVertexNet C) i)

private theorem bddAbove_canonicalVoronoiCellDist (i : Fin (Fintype.card C.P_can.Vertex)) :
    BddAbove ((dist (canonicalProjectedVertexNet C i)) ''
      voronoiCell (canonicalProjectedVertexNet C) i) := by
  refine ⟨maxFacetCircumradius (N := 2) C.P_can C.c_mem_interior C.r_mid_pos, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact dist_voronoiCell_le_maxFacetCircumradius C i x hx

theorem dist_le_canonicalVoronoiCellRadius (i : Fin (Fintype.card C.P_can.Vertex))
    {x : RoundSphere 2 C.c C.r_mid} (hx : x ∈ voronoiCell (canonicalProjectedVertexNet C) i) :
    dist (canonicalProjectedVertexNet C i) x ≤ canonicalVoronoiCellRadius C i :=
  le_csSup (bddAbove_canonicalVoronoiCellDist C i) ⟨x, hx, rfl⟩

theorem canonicalVoronoiCellRadius_le_maxFacetCircumradius
    (i : Fin (Fintype.card C.P_can.Vertex)) :
    canonicalVoronoiCellRadius C i ≤
      maxFacetCircumradius (N := 2) C.P_can C.c_mem_interior C.r_mid_pos := by
  refine csSup_le ⟨0, canonicalProjectedVertexNet C i,
    pts_mem_voronoiCell (canonicalProjectedVertexNet C) i, dist_self _⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact dist_voronoiCell_le_maxFacetCircumradius C i x hx

/-- Every Voronoi cell on `RoundSphere 2 C.c C.r_mid` contains a nontrivial geodesic arc around its
center, so its spherical radius is strictly positive (`0 < canonicalVoronoiCellRadius C i`). -/
theorem canonicalVoronoiCellRadius_pos (i : Fin (Fintype.card C.P_can.Vertex)) :
    0 < canonicalVoronoiCellRadius C i := by
  obtain ⟨δ, hδ_pos, hball⟩ := exists_ball_subset_voronoiCell (canonicalProjectedVertexNet C) i
  have hcard4 : 4 ≤ Fintype.card C.P_can.Vertex :=
    vertex_card_ge_four_of_three_le (le_refl 3) C.P_can.card_vertex_ge_succ
  have : Nontrivial (Fin (Fintype.card C.P_can.Vertex)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_fin]; omega)
  obtain ⟨j, hji⟩ := exists_ne i
  let x₀ := canonicalProjectedVertexNet C i
  let y₀ := canonicalProjectedVertexNet C j
  have hd_pos : 0 < dist x₀ y₀ :=
    dist_pos.mpr ((canonicalProjectedVertexNet C).injective.ne hji.symm)
  obtain ⟨hgeo⟩ := RoundSphere.isGeodesicSpace_of_pos (by omega : 1 ≤ 2) C.c C.r_mid_pos
  obtain ⟨γ, hγ⟩ := hgeo x₀ y₀
  let t : ℝ := min (1 / 2) (δ / (2 * dist x₀ y₀))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ_pos (mul_pos two_pos hd_pos))
  have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht_pos.le, ht_le1⟩
  have hdist_γt : dist x₀ (γ t) = t * dist x₀ y₀ := by
    calc dist x₀ (γ t) = dist (γ 0) (γ t) := by rw [hγ.source]
      _ = |(0 : ℝ) - t| * dist x₀ y₀ := hγ.dist_eq 0 ⟨le_rfl, zero_le_one⟩ t ht_Icc
      _ = t * dist x₀ y₀ := by rw [zero_sub, abs_neg, abs_of_pos ht_pos]
  have hγt_ball : γ t ∈ Metric.ball x₀ δ := by
    rw [Metric.mem_ball, dist_comm, hdist_γt]
    have ht_le_div : t ≤ δ / (2 * dist x₀ y₀) := min_le_right _ _
    have hmul : t * dist x₀ y₀ ≤ δ / 2 := by
      have h1 := mul_le_mul_of_nonneg_right ht_le_div hd_pos.le
      have h2 : δ / (2 * dist x₀ y₀) * dist x₀ y₀ = δ / 2 := by field_simp [hd_pos.ne']
      linarith
    linarith
  exact lt_of_lt_of_le (hdist_γt ▸ mul_pos ht_pos hd_pos)
    (dist_le_canonicalVoronoiCellRadius C i (hball hγt_ball))

/-- **Maximal Spherical Voronoi Cell Radius** $r_{\max} := \max_i \sup_{x \in A_i} d_S(v_i, x) > 0$
on `RoundSphere 2 C.c C.r_mid` (`thm:pos-roughBS-3polyhedra`, `cor:BM-roughBS-diam-bd`). -/
def maxVoronoiRadius {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, card_can_vertex_pos C⟩⟩)
    (canonicalVoronoiCellRadius C)

/-- Strict positivity `0 < maxVoronoiRadius C` (`r_max > 0`). -/
theorem maxVoronoiRadius_pos : 0 < maxVoronoiRadius C := by
  let i₀ : Fin (Fintype.card C.P_can.Vertex) := ⟨0, card_can_vertex_pos C⟩
  exact (canonicalVoronoiCellRadius_pos C i₀).trans_le
    (Finset.le_sup' (canonicalVoronoiCellRadius C) (Finset.mem_univ i₀))

/-- Nonnegativity `0 ≤ maxVoronoiRadius C`. -/
theorem maxVoronoiRadius_nonneg : 0 ≤ maxVoronoiRadius C :=
  (maxVoronoiRadius_pos C).le

/-- Every point in the $i$-th Voronoi cell lies within spherical distance `maxVoronoiRadius C` of
`canonicalProjectedVertexNet C i`. -/
theorem dist_le_maxVoronoiRadius (i : Fin (Fintype.card C.P_can.Vertex))
    (x : RoundSphere 2 C.c C.r_mid) (hx : x ∈ voronoiCell (canonicalProjectedVertexNet C) i) :
    dist (canonicalProjectedVertexNet C i) x ≤ maxVoronoiRadius C :=
  (dist_le_canonicalVoronoiCellRadius C i hx).trans
    (Finset.le_sup' (canonicalVoronoiCellRadius C) (Finset.mem_univ i))

/-- `maxVoronoiRadius C` is bounded above by the maximum projected facet spherical circumradius. -/
theorem maxVoronoiRadius_le_maxFacetCircumradius :
    maxVoronoiRadius C ≤ maxFacetCircumradius (N := 2) C.P_can C.c_mem_interior C.r_mid_pos := by
  unfold maxVoronoiRadius
  rw [Finset.sup'_le_iff]
  exact fun i _ ↦ canonicalVoronoiCellRadius_le_maxFacetCircumradius C i

/-- Sharp open-hemisphere bound `maxVoronoiRadius C < (Real.pi / 2) * C.r_mid`. -/
theorem maxVoronoiRadius_lt_half_pi_mul_r_mid :
    maxVoronoiRadius C < (Real.pi / 2) * C.r_mid :=
  (maxVoronoiRadius_le_maxFacetCircumradius C).trans_lt
    (maxFacetCircumradius_lt_half_pi_mul_radius (N := 2) C.P_can C.c_mem_interior C.r_mid_pos)

/-- Strict spherical diameter bound `maxVoronoiRadius C < Real.pi * C.r_mid`. -/
theorem maxVoronoiRadius_lt_pi_mul_r_mid :
    maxVoronoiRadius C < Real.pi * C.r_mid :=
  lt_pi_mul_of_lt_half_pi_mul C.r_mid_pos (maxVoronoiRadius_lt_half_pi_mul_r_mid C)

/-- Positivity of the weak rough scale `h₀ = 4 * maxVoronoiRadius C + ε` for any `0 ≤ ε`. -/
theorem four_mul_maxVoronoiRadius_add_pos {ε : ℝ} (hε : 0 ≤ ε) :
    0 < 4 * maxVoronoiRadius C + ε :=
  four_mul_radius_add_pos (maxVoronoiRadius_pos C) hε

/-- Scale consistency `maxVoronoiRadius C ≤ (4 * maxVoronoiRadius C + ε) / 4` for `0 ≤ ε`. -/
theorem maxVoronoiRadius_le_quarter_four_mul_add {ε : ℝ} (hε : 0 ≤ ε) :
    maxVoronoiRadius C ≤ (4 * maxVoronoiRadius C + ε) / 4 :=
  radius_le_quarter_four_mul_add hε

/-- Positivity of the canonical midsphere Ricci curvature `0 < 1 / C.r_mid ^ 2`. -/
theorem canonicalMidsphere_curv_pos : 0 < 1 / C.r_mid ^ 2 :=
  midsphere_curv_pos C.r_mid_pos

/-- **Canonical Tie-Broken Spherical Voronoi Discretization** of `SphereMMS 2 C.c C.r_mid`
centered at the radially projected vertices of `C.P_can`. -/
def canonicalVoronoiDiscretization {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P) :
    VoronoiDiscretization (SphereMMS 2 C.c C.r_mid C.r_mid_pos) where
  k := Fintype.card C.P_can.Vertex
  hk := card_can_vertex_pos C
  pts := canonicalProjectedVertexNet C
  radius := maxVoronoiRadius C
  radius_nonneg := maxVoronoiRadius_nonneg C
  dist_le_radius := dist_le_maxVoronoiRadius C

@[simp]
theorem canonicalVoronoiDiscretization_radius :
    (canonicalVoronoiDiscretization C).radius = maxVoronoiRadius C :=
  rfl

theorem maxVoronoiRadius_le_canonicalVoronoiRadius :
    maxVoronoiRadius C ≤ (canonicalVoronoiDiscretization C).radius :=
  le_rfl

/-- `BoundedSpace` instance on `(canonicalVoronoiDiscretization C).NetCarrier` for weak-to-strong
rough curvature bridging (`roughCDs_of_roughCD_of_diam_le`). -/
instance instBoundedSpaceCanonicalNetCarrier {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P) :
    BoundedSpace (canonicalVoronoiDiscretization C).NetCarrier where
  bounded_univ :=
    (Set.toFinite (Set.univ : Set (canonicalVoronoiDiscretization C).NetCarrier)).isBounded

/-- **Canonical Projected $1$-Skeleton Metric-Measure Space (`canonicalSkeletonSphereSpace C`)**:
the discrete `TauCeti.MetricMeasureSpace` $(V', d_S, m_h)$ on the radially projected vertices of
`C.P_can` on $S^2(C.c, C.r_{\mathrm{mid}})$ equipped with restricted intrinsic spherical distance
and Voronoi cell areas (`thm:pos-roughBS-3polyhedra`, `cor:BM-roughBS-diam-bd`). -/
def canonicalSkeletonSphereSpace {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P) :
    TauCeti.MetricMeasureSpace (canonicalVoronoiDiscretization C).NetCarrier :=
  (canonicalVoronoiDiscretization C).discreteMMS

theorem canonicalSkeletonSphereSpace_eq_discreteMMS :
    canonicalSkeletonSphereSpace C = (canonicalVoronoiDiscretization C).discreteMMS :=
  rfl

/-- **Unconditional Full-Support Theorem**: every radially projected vertex in
`(canonicalVoronoiDiscretization C).NetCarrier` belongs to the topological support of
`canonicalSkeletonSphereSpace C` (`supp m_h = V'`). -/
@[simp]
theorem canonicalSkeletonSphereSpace_support_eq_univ :
    (canonicalSkeletonSphereSpace C).support = Set.univ :=
  (canonicalVoronoiDiscretization C).support_discreteMMS_eq_univ

/-- Full support of the underlying discrete Voronoi measure `m_h`. -/
@[simp]
theorem canonicalSkeletonDiscreteMeasure_support_eq_univ :
    (canonicalVoronoiDiscretization C).discreteMeasure.support = Set.univ :=
  (canonicalVoronoiDiscretization C).support_discreteMeasure_eq_univ

/-- Pairwise intrinsic spherical distance bound `dist u v ≤ Real.pi * C.r_mid` on the projected
vertex carrier. -/
theorem canonicalSkeleton_dist_le_pi_mul_r_mid
    (u v : (canonicalVoronoiDiscretization C).NetCarrier) :
    dist u v ≤ Real.pi * C.r_mid := by
  change dist (u : RoundSphere 2 C.c C.r_mid) (v : RoundSphere 2 C.c C.r_mid) ≤ Real.pi * C.r_mid
  rw [mul_comm]
  exact RoundSphere.dist_le_pi_mul_radius C.r_mid_pos.le u.1 v.1

/-- Intrinsic spherical diameter bound `diam(V', d_S) ≤ Real.pi * C.r_mid` (`= C.r_mid * Real.pi`).
-/
theorem canonicalSkeleton_diam_univ_le :
    Metric.diam (Set.univ : Set (canonicalVoronoiDiscretization C).NetCarrier) ≤
      Real.pi * C.r_mid :=
  Metric.diam_le_of_forall_dist_le (mul_nonneg Real.pi_pos.le C.r_mid_pos.le)
    fun u _ v _ ↦ canonicalSkeleton_dist_le_pi_mul_r_mid C u v

/-- Equality of `Metric.diam (canonicalSkeletonSphereSpace C).support` with the full projected
vertex diameter `Metric.diam Set.univ`. -/
theorem canonicalSkeleton_diam_support_eq_diam_univ :
    Metric.diam (canonicalSkeletonSphereSpace C).support =
      Metric.diam (Set.univ : Set (canonicalVoronoiDiscretization C).NetCarrier) := by
  rw [canonicalSkeletonSphereSpace_support_eq_univ]

/-- Canonical bijection `P.Vertex ≃ (canonicalVoronoiDiscretization C).NetCarrier` identifying the
vertices of `P` with the radially projected canonical vertices
$V' \subset S^2(C.c, C.r_{\mathrm{mid}})$. -/
def canonicalVertexEquivNet {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P) :
    P.Vertex ≃ (canonicalVoronoiDiscretization C).NetCarrier :=
  C.iso.symm.toEquiv.trans
    ((Fintype.equivFin C.P_can.Vertex).trans (canonicalVoronoiDiscretization C).netEquiv)

/-- Induced combinatorial $1$-skeleton graph on `(canonicalVoronoiDiscretization C).NetCarrier`. -/
def canonicalProjectedGraph {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P) :
    SimpleGraph (canonicalVoronoiDiscretization C).NetCarrier :=
  P.oneSkeleton.comap (canonicalVertexEquivNet C).symm

/-- Explicit graph isomorphism `(canonicalProjectedGraph C) ≃g P.oneSkeleton` confirming that the
carrier $V'$ of `canonicalSkeletonSphereSpace C` realizes the $1$-skeleton of `P`. -/
def canonicalProjectedGraphIso {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P) :
    canonicalProjectedGraph C ≃g P.oneSkeleton where
  toEquiv := (canonicalVertexEquivNet C).symm
  map_rel_iff' := Iff.rfl

end CanonicalSphericalVoronoi

end RoughRicciPolytopes

end
