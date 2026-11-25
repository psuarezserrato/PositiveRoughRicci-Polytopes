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

public import RoughRicciPolytopes.RoughTransport.DiscretizationStability
public import RoughRicciPolytopes.SphereCD.McCannSphereCD

/-!
# Spherical $1$-Skeleton Discretization and Positive Facet Curvature (`M5`, §2.3 & §2.4)

This module proves the unit-sphere discretization lemmas and positive rough Ricci curvature of
polytope facet complexes from §2.3 and §2.4 of Pablo Suárez-Serrato, *"Positive rough Ricci
curvature on polytopal graphs"* (`RoughRicciPolytopal-Nov26.tex`, November 2026):

1. **Unit-Sphere Projected $1$-Skeleton (`lem_G_hCDsKN`, `lem:G'-hCDsKN`)**: for any
   `P : ConvexPolytope (N + 1)` (`1 ≤ N`), interior center `p₀ ∈ interior P.carrier`, and `ε > 0`,
   the Voronoi discretization of `SphereMMS N p₀ 1 one_pos` at the radially projected vertices of
   `P` has full support `Set.univ`, Voronoi cell radius `0 < R₀ < π / 2`, weak
   `RoughCD ... (4 * R₀ + ε) (N - 1) N`, and strong
   `RoughCDs ... √(2 * π * (4 * R₀ + ε)) (N - 1) N`.
2. **Facet-Centroid Spherical Discretization & Consistent Scale (`lem_consistent_scale`,
   `lem:consistent-scale`)**: defines the literal vertex centroid `F.centroid ∈ F.carrier` of every
   facet `F : P.Facet` (`2 ≤ N`), proves injectivity of radial projection `F ↦ Π_{c, 1}(F.centroid)`
   onto $S^{N-1}(c, 1)$, proves `2 ≤ Fintype.card P.Facet`, and establishes `0 < R₀ < π`, hence
   `4 * R₀ < 4 * π` and nonemptiness of `[4 * R₀, 4 * π)`.
3. **Positive Rough Ricci Curvature on Facet Complexes (`prop_polytope_facet_positive_roughRicci`,
   `prop:polytope-facet-positive-roughRicci`)**: for `3 ≤ N` and `4 * R₀ ≤ h`, combines
   `sphere_curvatureDimensionInfinity` on $S^{N-1}(c, 1)$ with `thm_BS_Stability` to obtain strictly
   positive rough Boltzmann curvature `RoughCurv (facetCentroidSpace P _ hc) h (N - 2)`
   (`N - 2 > 0`) with unconditional full support.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric AffineSubspace
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace

namespace RoughRicciPolytopes

/-! ### 1. Elementary `T0` Helper Lemmas -/

-- tier: T0
theorem four_mul_lt_four_pi {R₀ : ℝ} (hR₀ : R₀ < Real.pi) :
    4 * R₀ < 4 * Real.pi := by
  linarith

-- tier: T0
theorem facet_curv_pos_of_three_le {N : ℕ} (hN : 3 ≤ N) :
    (0 : ℝ) < (N : ℝ) - 2 := by
  have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

-- tier: T0
theorem pred_sub_one_div_one_sq {N : ℕ} (hN : 1 ≤ N) :
    (((N - 1 : ℕ) : ℝ) - 1) / (1 : ℝ) ^ 2 = (N : ℝ) - 2 := by
  rw [Nat.cast_sub hN]
  ring

-- tier: T0
theorem two_mul_le_two_pi_mul_add {D R₀ ε : ℝ} (hDpi : D ≤ Real.pi)
    (hR₀ : 0 ≤ R₀) (hε : 0 ≤ ε) :
    2 * D * (4 * R₀ + ε) ≤ 2 * Real.pi * (4 * R₀ + ε) := by
  have hpos : 0 ≤ 4 * R₀ + ε := by linarith
  nlinarith

/-! ### 2. Unit-Sphere Projected $1$-Skeleton (`lem_G_hCDsKN`, §2.3) -/

section UnitSphereSkeleton

/-- Radially projected vertex net of `P : ConvexPolytope (N + 1)` on `RoundSphere N p₀ 1`. -/
def unitSphereVertexNet {N : ℕ} (P : ConvexPolytope (N + 1))
    {p₀ : Euc (N + 1)} (hp₀ : p₀ ∈ interior P.carrier) :
    Fin (Fintype.card P.Vertex) ↪ RoundSphere N p₀ 1 :=
  (projectedVertexNet P hp₀ one_pos).trans (RoundSphere.equivSphere N p₀ 1).symm.toEmbedding

/-- Voronoi cell radius bound `R₀ := maxFacetCircumradius P hp₀ one_pos` on `RoundSphere N p₀ 1`.
-/
def unitSphereVoronoiRadius {N : ℕ} (P : ConvexPolytope (N + 1))
    {p₀ : Euc (N + 1)} (hp₀ : p₀ ∈ interior P.carrier) : ℝ :=
  maxFacetCircumradius P hp₀ one_pos

theorem unitSphereVoronoiRadius_pos {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N)
    {p₀ : Euc (N + 1)} (hp₀ : p₀ ∈ interior P.carrier) :
    0 < unitSphereVoronoiRadius P hp₀ := by
  obtain ⟨F₀, hF₀⟩ := P.facets_nonempty (by omega)
  obtain ⟨v₀, hv₀⟩ := F₀.vertices_nonempty
  have hex_v₁ : ∃ v₁ ∈ F₀.vertices, v₁ ≠ v₀ := by
    by_contra hall
    push Not at hall
    have hsub : ((Subtype.val : P.Vertex → Euc (N + 1)) ''
        (F₀.vertices : Set P.Vertex)) ⊆ {v₀.1} := by
      rintro _ ⟨v, hv, rfl⟩
      exact mem_singleton_iff.mpr (congrArg Subtype.val (hall v hv))
    have hcarr : F₀.carrier ⊆ {v₀.1} := by
      rw [F₀.carrier_eq_convexHull_vertices]
      exact (convexHull_mono hsub).trans (by simp)
    have hspan : vectorSpan ℝ F₀.carrier ≤ ⊥ := by
      have hv₀_F : v₀.1 ∈ F₀.carrier := (F₀.mem_vertices_iff v₀).mp hv₀
      rw [vectorSpan_eq_span_vsub_set_right ℝ hv₀_F, Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      dsimp only
      rw [mem_singleton_iff.mp (hcarr hy), vsub_self]
      exact Submodule.zero_mem ⊥
    have hdim0 : Module.finrank ℝ (vectorSpan ℝ F₀.carrier) = 0 :=
      Nat.eq_zero_of_le_zero ((Submodule.finrank_mono hspan).trans (by simp))
    have hdim := F₀.finrank_add_one
    omega
  obtain ⟨v₁, hv₁, hne⟩ := hex_v₁
  let q₀ := projectedVertex P hp₀ one_pos v₀
  let q₁ := projectedVertex P hp₀ one_pos v₁
  have hq_ne : q₀ ≠ q₁ := (projectedVertexEmbedding P hp₀ one_pos).injective.ne hne.symm
  have hd_pos : 0 < sphericalDist p₀ 1 q₀ q₁ :=
    lt_of_le_of_ne (sphericalDist_nonneg zero_le_one q₀ q₁)
      (fun h0 ↦ hq_ne ((sphericalDist_eq_zero_iff one_pos q₀ q₁).mp h0.symm))
  obtain ⟨z_F, hz_F⟩ := exists_eq_projectedFacetCircumradius P hp₀ one_pos F₀
  have hle₀ : sphericalDist p₀ 1 z_F q₀ ≤ projectedFacetCircumradius P hp₀ one_pos F₀ := by
    rw [← hz_F]
    exact Finset.le_sup' (fun q ↦ sphericalDist p₀ 1 z_F (projectedVertex P hp₀ one_pos q)) hv₀
  have hle₁ : sphericalDist p₀ 1 z_F q₁ ≤ projectedFacetCircumradius P hp₀ one_pos F₀ := by
    rw [← hz_F]
    exact Finset.le_sup' (fun q ↦ sphericalDist p₀ 1 z_F (projectedVertex P hp₀ one_pos q)) hv₁
  have htri : sphericalDist p₀ 1 q₀ q₁ ≤
      sphericalDist p₀ 1 q₀ z_F + sphericalDist p₀ 1 z_F q₁ :=
    sphericalDist_triangle zero_le_one q₀ z_F q₁
  rw [sphericalDist_comm p₀ 1 q₀ z_F] at htri
  have hW₀_pos : 0 < projectedFacetCircumradius P hp₀ one_pos F₀ := by linarith
  exact hW₀_pos.trans_le (Finset.le_sup' (projectedFacetCircumradius P hp₀ one_pos) hF₀)

theorem unitSphereVoronoiRadius_lt_half_pi {N : ℕ} (P : ConvexPolytope (N + 1))
    {p₀ : Euc (N + 1)} (hp₀ : p₀ ∈ interior P.carrier) :
    unitSphereVoronoiRadius P hp₀ < Real.pi / 2 := by
  simpa [unitSphereVoronoiRadius] using maxFacetCircumradius_lt_half_pi_mul_radius P hp₀ one_pos

/-- Tie-broken Voronoi discretization of `SphereMMS N p₀ 1 one_pos` at the projected vertices of
`P`. -/
def unitSphereSkeletonVoronoi {N : ℕ} (P : ConvexPolytope (N + 1)) (_hN : 1 ≤ N)
    {p₀ : Euc (N + 1)} (hp₀ : p₀ ∈ interior P.carrier) :
    VoronoiDiscretization (SphereMMS N p₀ 1 one_pos) where
  k := Fintype.card P.Vertex
  hk := lt_of_lt_of_le (by omega : 0 < 2) (P.card_vertex_ge_two (by omega))
  pts := unitSphereVertexNet P hp₀
  radius := unitSphereVoronoiRadius P hp₀
  radius_nonneg := maxFacetCircumradius_nonneg P hp₀ one_pos
  dist_le_radius := fun i x hx ↦
    RoundSphere.voronoiRadius_le_maxFacetCircumradius_roundSphere P hp₀ one_pos
      (unitSphereVertexNet P hp₀)
      (fun v ↦ ⟨Fintype.equivFin P.Vertex v, by
        simp [unitSphereVertexNet, projectedVertexNet]
        rfl⟩)
      i x hx

/-- Discretized unit-sphere projected $1$-skeleton space $(V', d_{S^N}, m_h)$. -/
def unitSphereSkeletonMMS {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N)
    {p₀ : Euc (N + 1)} (hp₀ : p₀ ∈ interior P.carrier) :
    TauCeti.MetricMeasureSpace (unitSphereSkeletonVoronoi P hN hp₀).NetCarrier :=
  (unitSphereSkeletonVoronoi P hN hp₀).discreteMMS

instance instBoundedSpaceUnitSphereSkeletonCarrier {N : ℕ} (P : ConvexPolytope (N + 1))
    (hN : 1 ≤ N) {p₀ : Euc (N + 1)} (hp₀ : p₀ ∈ interior P.carrier) :
    BoundedSpace (unitSphereSkeletonVoronoi P hN hp₀).NetCarrier :=
  ⟨(Set.toFinite (Set.univ : Set (unitSphereSkeletonVoronoi P hN hp₀).NetCarrier)).isBounded⟩

theorem unitSphereSkeleton_diam_le_pi {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N)
    {p₀ : Euc (N + 1)} (hp₀ : p₀ ∈ interior P.carrier) :
    Metric.diam (Set.univ : Set (unitSphereSkeletonVoronoi P hN hp₀).NetCarrier) ≤ Real.pi := by
  refine Metric.diam_le_of_forall_dist_le Real.pi_pos.le fun x _ y _ ↦ ?_
  exact (RoundSphere.dist_le_pi_mul_radius zero_le_one x.1 y.1).trans_eq (one_mul Real.pi)

/-- **Lemma (`lem_G_hCDsKN`, `lem:G'-hCDsKN`)**:
Let `P : ConvexPolytope (N + 1)` (`1 ≤ N`), `p₀ ∈ interior P.carrier`, and `ε > 0`. Setting
`R₀ := unitSphereVoronoiRadius P hp₀`, `h₀ := 4 * R₀ + ε`, and
`h := Real.sqrt (2 * Real.pi * (4 * R₀ + ε))`, the projected vertex discretization
`unitSphereSkeletonMMS P hN hp₀` satisfies:
1. `0 < R₀` and `R₀ < π / 2`,
2. `(unitSphereSkeletonMMS P hN hp₀).support = Set.univ`,
3. weak `RoughCD (unitSphereSkeletonMMS P hN hp₀) h₀ ((N : ℝ) - 1) N`, and
4. strong `RoughCDs (unitSphereSkeletonMMS P hN hp₀) h ((N : ℝ) - 1) N`. -/
theorem lem_G_hCDsKN {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N)
    {p₀ : Euc (N + 1)} (hp₀ : p₀ ∈ interior P.carrier) {ε : ℝ} (hε : 0 < ε) :
    let R₀ := unitSphereVoronoiRadius P hp₀
    let h₀ := 4 * R₀ + ε
    let h := Real.sqrt (2 * Real.pi * (4 * R₀ + ε))
    0 < R₀ ∧ R₀ < Real.pi / 2 ∧
      (unitSphereSkeletonMMS P hN hp₀).support = Set.univ ∧
      RoughCD (unitSphereSkeletonMMS P hN hp₀) h₀ ((N : ℝ) - 1) (N : ℝ) ∧
      RoughCDs (unitSphereSkeletonMMS P hN hp₀) h ((N : ℝ) - 1) (N : ℝ) := by
  dsimp only
  set R₀ := unitSphereVoronoiRadius P hp₀
  have hR₀_pos : 0 < R₀ := unitSphereVoronoiRadius_pos P hN hp₀
  have hR₀_lt : R₀ < Real.pi / 2 := unitSphereVoronoiRadius_lt_half_pi P hp₀
  have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hK_nn : 0 ≤ (N : ℝ) - 1 := sub_nonneg.mpr hN_real
  have hCD_sph : (SphereMMS N p₀ 1 one_pos).CurvatureDimension ((N : ℝ) - 1) (N : ℝ) := by
    simpa using sphere_curvatureDimension hN p₀ one_pos
  have hweak : RoughCD (unitSphereSkeletonMMS P hN hp₀) (4 * R₀ + ε) ((N : ℝ) - 1) (N : ℝ) :=
    roughCD_of_voronoiDiscretization hN_real hCD_sph (unitSphereSkeletonVoronoi P hN hp₀)
      (by change 4 * R₀ ≤ 4 * R₀ + ε; linarith)
  set D := Metric.diam (Set.univ : Set (unitSphereSkeletonVoronoi P hN hp₀).NetCarrier)
  have hD_le_pi : D ≤ Real.pi := unitSphereSkeleton_diam_le_pi P hN hp₀
  have hstrong_D : RoughCDs (unitSphereSkeletonMMS P hN hp₀)
      (Real.sqrt (2 * D * (4 * R₀ + ε))) ((N : ℝ) - 1) (N : ℝ) :=
    roughCDs_of_roughCD_of_diam_le Metric.diam_nonneg (by positivity) hK_nn hN_real le_rfl hweak
  have hsqrt_le : Real.sqrt (2 * D * (4 * R₀ + ε)) ≤
      Real.sqrt (2 * Real.pi * (4 * R₀ + ε)) :=
    Real.sqrt_le_sqrt (two_mul_le_two_pi_mul_add hD_le_pi hR₀_pos.le hε.le)
  refine ⟨hR₀_pos, hR₀_lt, (unitSphereSkeletonVoronoi P hN hp₀).support_discreteMMS_eq_univ,
    hweak, hstrong_D.mono_h hN_real (Real.sqrt_nonneg _) hsqrt_le⟩

end UnitSphereSkeleton

/-! ### 3. Facet Centroids, `lem_consistent_scale`, and `prop_polytope_facet_positive_roughRicci` -/

section FacetCentroidCurvature

def eucEqCast {a b : ℕ} (hab : a = b) : Euc a ≃ₗᵢ[ℝ] Euc b := by
  subst hab
  exact LinearIsometryEquiv.refl ℝ (Euc a)

/-- Canonical linear isometry `Euc N ≃ₗᵢ[ℝ] Euc ((N - 1) + 1)` for `1 ≤ N`. -/
def eucPredSuccEquiv {N : ℕ} (hN : 1 ≤ N) : Euc N ≃ₗᵢ[ℝ] Euc ((N - 1) + 1) :=
  eucEqCast (Nat.sub_add_cancel hN).symm

/-- Literal vertex centroid $\mathrm{cent}(F) := |V(F)|^{-1} \sum_{v \in V(F)} v \in F$ of a facet
`F : P.Facet`. -/
def ConvexPolytope.Facet.centroid {N : ℕ} {P : ConvexPolytope N} (F : P.Facet) : Euc N :=
  (F.vertices.card : ℝ)⁻¹ • ∑ v ∈ F.vertices, v.1

theorem ConvexPolytope.Facet.centroid_mem {N : ℕ} {P : ConvexPolytope N} (F : P.Facet) :
    F.centroid ∈ F.carrier := by
  have hcard_pos : (0 : ℝ) < (F.vertices.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr F.vertices_nonempty)
  let w : P.Vertex → ℝ := fun _ ↦ (F.vertices.card : ℝ)⁻¹
  have hw_nn : ∀ v ∈ F.vertices, 0 ≤ w v := fun _ _ ↦ inv_nonneg.mpr hcard_pos.le
  have hw_sum : ∑ v ∈ F.vertices, w v = 1 := by
    simp [w, mul_inv_cancel₀ hcard_pos.ne']
  have hcm : F.vertices.centerMass w (fun v : P.Vertex ↦ v.1) = F.centroid := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
    simp [ConvexPolytope.Facet.centroid, w, Finset.smul_sum]
  rw [← hcm]
  exact F.convex.centerMass_mem hw_nn (by linarith) fun v hv ↦ (F.mem_vertices_iff v).mp hv

/-- Distinct facets of `P` have distinct vertex centroids (`F₁.centroid = F₂.centroid → F₁ = F₂`).
-/
theorem ConvexPolytope.Facet.centroid_injective {N : ℕ} (P : ConvexPolytope N) :
    Function.Injective (ConvexPolytope.Facet.centroid (P := P)) := by
  have hsub_of_mem : ∀ {F₁ F₂ : P.Facet}, F₂.centroid ∈ F₁.carrier → F₂.carrier ⊆ F₁.carrier := by
    intro F₁ F₂ hmem
    obtain ⟨ℓ, hℓ⟩ := F₁.isExposed F₁.nonempty
    have hc_max : F₂.centroid ∈ {x ∈ P.carrier | ∀ z ∈ P.carrier, ℓ z ≤ ℓ x} := hℓ ▸ hmem
    have hcard_pos : (0 : ℝ) < (F₂.vertices.card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr F₂.vertices_nonempty)
    have hsum_eq : ∑ v ∈ F₂.vertices, ℓ v.1 = (F₂.vertices.card : ℝ) * ℓ F₂.centroid := by
      have hmap : ℓ F₂.centroid = (F₂.vertices.card : ℝ)⁻¹ * ∑ v ∈ F₂.vertices, ℓ v.1 := by
        simp [ConvexPolytope.Facet.centroid, map_sum]
      exact (eq_inv_mul_iff_mul_eq₀ hcard_pos.ne').mp hmap |>.symm
    have hvert_in : ∀ v ∈ F₂.vertices, v.1 ∈ F₁.carrier := by
      intro v hv
      have hle_all : ∀ q ∈ F₂.vertices, ℓ q.1 ≤ ℓ F₂.centroid :=
        fun q _ ↦ hc_max.2 q.1 q.2.1
      have hv_eq : ℓ v.1 = ℓ F₂.centroid := by
        by_contra hne
        have hlt_sum : ∑ q ∈ F₂.vertices, ℓ q.1 < ∑ _q ∈ F₂.vertices, ℓ F₂.centroid :=
          Finset.sum_lt_sum hle_all ⟨v, hv, lt_of_le_of_ne (hle_all v hv) hne⟩
        simp only [Finset.sum_const, nsmul_eq_mul] at hlt_sum
        linarith
      rw [hℓ]
      exact ⟨v.2.1, fun z hz ↦ (hc_max.2 z hz).trans_eq hv_eq.symm⟩
    rw [F₂.carrier_eq_convexHull_vertices]
    refine convexHull_min ?_ F₁.convex
    rintro _ ⟨v, hv, rfl⟩
    exact hvert_in v hv
  intro F₁ F₂ heq
  exact ConvexPolytope.Facet.ext (Subset.antisymm
    (hsub_of_mem (heq ▸ F₂.centroid_mem))
    (hsub_of_mem (heq.symm ▸ F₁.centroid_mem)))

/-- Every full-dimensional `ConvexPolytope N` (`1 ≤ N`) has at least two distinct facets. -/
theorem ConvexPolytope.card_facet_ge_two {N : ℕ} (P : ConvexPolytope N) (hN : 1 ≤ N) :
    2 ≤ Fintype.card P.Facet := by
  obtain ⟨c, hc⟩ := P.interior_nonempty
  obtain ⟨F₀, _⟩ := P.facets_nonempty hN
  obtain ⟨n₀, δ, hn₀_norm, hδ_pos, hF₀_eq, _⟩ := F₀.exists_unit_normal hc
  have hne_c : c - n₀ ≠ c := by
    intro h
    have hn0 : n₀ = 0 := sub_eq_self.mp h
    rw [hn0, norm_zero] at hn₀_norm
    exact zero_ne_one hn₀_norm
  let y₁ : Euc N := radialBoundaryInv P c (c - n₀)
  have hy₁_fr : y₁ ∈ frontier P.carrier := radialBoundaryInv_mem_frontier P hc hne_c
  rw [P.frontier_eq_biUnion_facets] at hy₁_fr
  obtain ⟨F₁, _, hy₁_F₁⟩ := Set.mem_iUnion₂.mp hy₁_fr
  have hne_F : F₀ ≠ F₁ := by
    rintro rfl
    have hg_pos : 0 < gauge (polytopeGaugeSet P c) ((c - n₀) - c) :=
      gauge_polytopeGaugeSet_pos P hc (sub_ne_zero.mpr hne_c)
    have hinner_neg : ⟪n₀, y₁ - c⟫ < 0 := by
      have hsub : y₁ - c = -(gauge (polytopeGaugeSet P c) (-n₀))⁻¹ • n₀ := by
        simp [y₁, radialBoundaryInv]
      rw [hsub, inner_smul_right, real_inner_self_eq_norm_sq, hn₀_norm, one_pow, mul_one]
      have hg' : 0 < gauge (polytopeGaugeSet P c) (-n₀) := by simpa using hg_pos
      exact neg_lt_zero.mpr (inv_pos.mpr hg')
    linarith [hF₀_eq y₁ hy₁_F₁]
  have : Nontrivial P.Facet := ⟨⟨F₀, F₁, hne_F⟩⟩
  exact Fintype.one_lt_card_iff_nontrivial.mpr inferInstance

/-- Injective radial projection of facet centroids of `P` (`2 ≤ N`) onto
`RoundSphere (N - 1) (eucPredSuccEquiv _ c) 1`. -/
def facetCentroidSphereEmbedding {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N)
    {c : Euc N} (hc : c ∈ interior P.carrier) :
    P.Facet ↪ RoundSphere (N - 1) (eucPredSuccEquiv (by omega : 1 ≤ N) c) 1 :=
  let L := eucPredSuccEquiv (by omega : 1 ≤ N)
  { toFun := fun F ↦
      RoundSphere.ofSphere ⟨L (radialProj c 1 F.centroid), by
        have hmem := radialProj_mem_sphere
          (frontier_ne_center hc (F.subset_frontier F.centroid_mem)) one_pos
        rw [Metric.mem_sphere, dist_eq_norm, ← L.map_sub, L.norm_map]
        simpa [dist_eq_norm] using Metric.mem_sphere.mp hmem⟩
    inj' := fun F₁ F₂ h ↦ by
      have h1 : radialProj c 1 F₁.centroid = radialProj c 1 F₂.centroid :=
        L.injective (congrArg (fun p : RoundSphere _ _ _ ↦ p.toSphere.1) h)
      have h2 : F₁.centroid = F₂.centroid :=
        radialProj_injOn_frontier P hc one_pos
          (F₁.subset_frontier F₁.centroid_mem)
          (F₂.subset_frontier F₂.centroid_mem) h1
      exact ConvexPolytope.Facet.centroid_injective P h2 }

/-- Indexed finite net `Fin (Fintype.card P.Facet) ↪ RoundSphere (N - 1) (L c) 1` of projected
facet centroids. -/
def facetCentroidNet {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N)
    {c : Euc N} (hc : c ∈ interior P.carrier) :
    Fin (Fintype.card P.Facet) ↪ RoundSphere (N - 1) (eucPredSuccEquiv (by omega : 1 ≤ N) c) 1 :=
  (Fintype.equivFin P.Facet).symm.toEmbedding.trans (facetCentroidSphereEmbedding P hN hc)

private theorem continuous_finset_inf_dist {X : Type*} [PseudoMetricSpace X] {k : ℕ}
    (hk : 0 < k) (pts : Fin k → X) :
    Continuous fun x : X ↦
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
        (fun j : Fin k ↦ dist x (pts j)) := by
  have haux : ∀ (s : Finset (Fin k)) (hs : s.Nonempty),
      Continuous fun x : X ↦ s.inf' hs (fun j ↦ dist x (pts j)) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a => exact continuous_id.dist continuous_const
    | cons a t hat hne ih =>
      have hstep : (fun x : X ↦ (Finset.cons a t hat).inf' (Finset.cons_nonempty hat)
          (fun j ↦ dist x (pts j))) =
          fun x ↦ min (dist x (pts a)) (t.inf' hne (fun j ↦ dist x (pts j))) := by
        ext x; exact Finset.inf'_cons hne _
      rw [hstep]
      exact (continuous_id.dist continuous_const).min ih
  exact haux Finset.univ _

/-- Exact spherical covering radius $R_0 = \max_{x \in S^{N-1}} \min_F d_S(x, x_F)$ of the
projected facet-centroid Voronoi cells on $S^{N-1}(c, 1)$. -/
def facetCentroidVoronoiRadius {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N)
    {c : Euc N} (hc : c ∈ interior P.carrier) : ℝ :=
  let hk : 0 < Fintype.card P.Facet :=
    lt_of_lt_of_le (by omega : 0 < 2) (P.card_facet_ge_two (by omega))
  let pts := facetCentroidNet P hN hc
  sSup (Set.range fun x : RoundSphere (N - 1) (eucPredSuccEquiv (by omega : 1 ≤ N) c) 1 ↦
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) (fun j ↦ dist x (pts j)))

theorem facetCentroidVoronoiRadius_bounds {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N)
    {c : Euc N} (hc : c ∈ interior P.carrier) :
    let R₀ := facetCentroidVoronoiRadius P hN hc
    let pts := facetCentroidNet P hN hc
    0 < R₀ ∧ R₀ < Real.pi ∧
      ∀ (i : Fin (Fintype.card P.Facet))
        (x : RoundSphere (N - 1) (eucPredSuccEquiv (by omega : 1 ≤ N) c) 1),
        x ∈ voronoiCell pts i → dist (pts i) x ≤ R₀ := by
  dsimp only
  set k := Fintype.card P.Facet
  have hk2 : 2 ≤ k := P.card_facet_ge_two (by omega)
  have hk : 0 < k := by omega
  set c' := eucPredSuccEquiv (by omega : 1 ≤ N) c
  set pts := facetCentroidNet P hN hc
  have : Nonempty (RoundSphere (N - 1) c' 1) := ⟨pts ⟨0, hk⟩⟩
  let minD (x : RoundSphere (N - 1) c' 1) : ℝ :=
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩) (fun j : Fin k ↦ dist x (pts j))
  have hcont : Continuous minD := continuous_finset_inf_dist hk pts
  have hne_univ : (Set.univ : Set (RoundSphere (N - 1) c' 1)).Nonempty :=
    ⟨pts ⟨0, hk⟩, mem_univ _⟩
  obtain ⟨x_max, _, hx_max⟩ := isCompact_univ.exists_isMaxOn hne_univ hcont.continuousOn
  have hbnd : BddAbove (Set.range minD) :=
    ⟨minD x_max, by rintro _ ⟨x, rfl⟩; exact hx_max (mem_univ x)⟩
  have hR₀_eq : facetCentroidVoronoiRadius P hN hc = minD x_max :=
    le_antisymm
      (csSup_le (Set.range_nonempty minD) (by rintro _ ⟨x, rfl⟩; exact hx_max (mem_univ x)))
      (le_csSup hbnd ⟨x_max, rfl⟩)
  -- Step 1: `0 < R₀` by taking a geodesic point at positive distance from all `k` centers.
  have hR₀_pos : 0 < facetCentroidVoronoiRadius P hN hc := by
    let i₀ : Fin k := ⟨0, by omega⟩
    let i₁ : Fin k := ⟨1, by omega⟩
    have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁]
    let others : Finset (Fin k) := Finset.univ.erase i₀
    have hothers_ne : others.Nonempty := ⟨i₁, Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩⟩
    let d_min : ℝ := others.inf' hothers_ne (fun j ↦ dist (pts i₀) (pts j))
    have hd_min_pos : 0 < d_min :=
      (Finset.lt_inf'_iff hothers_ne).mpr fun j hj ↦
        dist_pos.mpr (pts.injective.ne (Finset.ne_of_mem_erase hj).symm)
    have hd₀₁_pos : 0 < dist (pts i₀) (pts i₁) :=
      dist_pos.mpr (pts.injective.ne hi₀₁)
    have hd_le_01 : d_min ≤ dist (pts i₀) (pts i₁) :=
      Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩)
    have hgeod := RoundSphere.isGeodesicSpace_of_pos (by omega : 1 ≤ N - 1) c' one_pos
    obtain ⟨γ, hγ⟩ := hgeod.exists_isGeodesicSegment (pts i₀) (pts i₁)
    set t_mid : ℝ := (d_min / 2) / dist (pts i₀) (pts i₁)
    have ht_Icc : t_mid ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hd₀₁_pos).mpr (by linarith)⟩
    have hd_γ0 : dist (pts i₀) (γ t_mid) = d_min / 2 := by
      rw [hγ.dist_source_apply ht_Icc, div_mul_cancel₀ _ hd₀₁_pos.ne']
    have hpos_γ : d_min / 2 ≤ minD (γ t_mid) := by
      refine (Finset.le_inf'_iff _ (fun j : Fin k ↦ dist (γ t_mid) (pts j))).mpr fun j _ ↦ ?_
      by_cases hj0 : j = i₀
      · subst hj0; rw [dist_comm, hd_γ0]
      · have hj_ge : d_min ≤ dist (pts i₀) (pts j) :=
          Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩)
        have htri := dist_triangle (pts i₀) (γ t_mid) (pts j)
        linarith
    rw [hR₀_eq]
    exact (half_pos hd_min_pos).trans_le (hpos_γ.trans (hx_max (mem_univ _)))
  -- Step 2: `R₀ < π` since `2 ≤ k` distinct centers cannot all be antipodal to `x_max`.
  have hR₀_lt : facetCentroidVoronoiRadius P hN hc < Real.pi := by
    rw [hR₀_eq]
    have hpi1 : ∀ y : RoundSphere (N - 1) c' 1, dist x_max y ≤ Real.pi := fun y ↦
      (RoundSphere.dist_le_pi_mul_radius zero_le_one x_max y).trans_eq (one_mul Real.pi)
    have hle_pi : minD x_max ≤ Real.pi :=
      (Finset.inf'_le _ (Finset.mem_univ ⟨0, hk⟩)).trans (hpi1 (pts ⟨0, hk⟩))
    refine lt_of_le_of_ne hle_pi fun heq_pi ↦ ?_
    have hall_antip (j : Fin k) : (pts j).val = c' - (x_max.val - c') := by
      have hge : Real.pi ≤ dist x_max (pts j) :=
        heq_pi ▸ Finset.inf'_le _ (Finset.mem_univ j)
      have hd_eq : dist x_max (pts j) = Real.pi := le_antisymm (hpi1 (pts j)) hge
      rw [RoundSphere.dist_eq_mul_angle one_pos, one_mul] at hd_eq
      obtain ⟨_, r, hr_neg, hrel⟩ := InnerProductGeometry.angle_eq_pi_iff.mp hd_eq
      have hx_n : ‖x_max.val - c'‖ = 1 := x_max.norm_val_sub_center
      have hj_n : ‖(pts j).val - c'‖ = 1 := (pts j).norm_val_sub_center
      have hr_eq : r = -1 := by
        have hn := congrArg norm hrel
        rw [hj_n, norm_smul, Real.norm_eq_abs, abs_of_neg hr_neg, hx_n, mul_one] at hn
        linarith
      rw [hr_eq, neg_one_smul] at hrel
      calc (pts j).val = c' + ((pts j).val - c') := (add_sub_cancel c' _).symm
        _ = c' - (x_max.val - c') := by rw [hrel]; abel
    have h01_eq : pts ⟨0, by omega⟩ = pts ⟨1, by omega⟩ :=
      RoundSphere.ext (Subtype.ext ((hall_antip ⟨0, by omega⟩).trans
        (hall_antip ⟨1, by omega⟩).symm))
    have hidx := pts.injective h01_eq
    simp at hidx
  -- Step 3: Every tie-broken Voronoi cell has radius `≤ minD x_max = R₀`.
  refine ⟨hR₀_pos, hR₀_lt, fun i x hx ↦ ?_⟩
  have hmin_x : dist (pts i) x ≤ minD x := by
    rw [dist_comm]
    exact (Finset.le_inf'_iff _ (fun j : Fin k ↦ dist x (pts j))).mpr fun j _ ↦ hx.1 j
  rw [hR₀_eq]
  exact hmin_x.trans (hx_max (mem_univ x))

/-- Tie-broken Voronoi discretization of $S^{N-1}(c, 1)$ at the radially projected facet centroids
of `P` (`2 ≤ N`). -/
def facetCentroidVoronoiDiscretization {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N)
    {c : Euc N} (hc : c ∈ interior P.carrier) :
    VoronoiDiscretization
      (SphereMMS (N - 1) (eucPredSuccEquiv (by omega : 1 ≤ N) c) 1 one_pos) where
  k := Fintype.card P.Facet
  hk := lt_of_lt_of_le (by omega : 0 < 2) (P.card_facet_ge_two (by omega))
  pts := facetCentroidNet P hN hc
  radius := facetCentroidVoronoiRadius P hN hc
  radius_nonneg := (facetCentroidVoronoiRadius_bounds P hN hc).1.le
  dist_le_radius := (facetCentroidVoronoiRadius_bounds P hN hc).2.2

/-- Bundled facet-centroid discretized spherical metric-measure space $(F', d_{S^{N-1}}, m_h)$. -/
def facetCentroidSpace {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N)
    {c : Euc N} (hc : c ∈ interior P.carrier) :
    TauCeti.MetricMeasureSpace (facetCentroidVoronoiDiscretization P hN hc).NetCarrier :=
  (facetCentroidVoronoiDiscretization P hN hc).discreteMMS

/-- **Lemma (`lem_consistent_scale`, `lem:consistent-scale`)**:
For every full-dimensional convex $N$-polytope `P` (`2 ≤ N`) and interior center
`c ∈ interior P.carrier`, the facet-centroid Voronoi cell radius
`R₀ := facetCentroidVoronoiRadius P hN hc` satisfies `0 < R₀ < π`, hence `4 * R₀ < 4 * π` and the
consistent roughness interval `[4 * R₀, 4 * π)` is nonempty. -/
theorem lem_consistent_scale {N : ℕ} (P : ConvexPolytope N) (hN : 2 ≤ N)
    {c : Euc N} (hc : c ∈ interior P.carrier) :
    let R₀ := facetCentroidVoronoiRadius P hN hc
    0 < R₀ ∧ R₀ < Real.pi ∧ 4 * R₀ < 4 * Real.pi ∧
      (Set.Ico (4 * R₀) (4 * Real.pi)).Nonempty := by
  dsimp only
  obtain ⟨hpos, hlt, _⟩ := facetCentroidVoronoiRadius_bounds P hN hc
  have h4 := four_mul_lt_four_pi hlt
  exact ⟨hpos, hlt, h4, ⟨4 * facetCentroidVoronoiRadius P hN hc, left_mem_Ico.mpr h4⟩⟩

/-- **Proposition (`prop_polytope_facet_positive_roughRicci`,
`prop:polytope-facet-positive-roughRicci`)**:
For every full-dimensional convex $N$-polytope `P` in dimension `3 ≤ N`, interior center
`c ∈ interior P.carrier`, and rough scale `h` with `4 * facetCentroidVoronoiRadius P _ hc ≤ h`:
1. `(N : ℝ) - 2 > 0`,
2. `(facetCentroidSpace P _ hc).support = Set.univ`, and
3. `facetCentroidSpace P _ hc` satisfies strictly positive Bonciocat–Sturm rough Ricci curvature
   `RoughCurv (facetCentroidSpace P _ hc) h ((N : ℝ) - 2)`. -/
theorem prop_polytope_facet_positive_roughRicci {N : ℕ} (hN : 3 ≤ N) (P : ConvexPolytope N)
    {c : Euc N} (hc : c ∈ interior P.carrier)
    {h : ℝ} (hh : 4 * facetCentroidVoronoiRadius P (by omega) hc ≤ h) :
    0 < (N : ℝ) - 2 ∧
      (facetCentroidSpace P (by omega) hc).support = Set.univ ∧
      RoughCurv (facetCentroidSpace P (by omega) hc) h ((N : ℝ) - 2) := by
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hm1 : 1 ≤ N - 1 := by omega
  have hcurv_pos : 0 < (N : ℝ) - 2 := facet_curv_pos_of_three_le hN
  have hR₀_pos : 0 < facetCentroidVoronoiRadius P hN2 hc :=
    (facetCentroidVoronoiRadius_bounds P hN2 hc).1
  have hh_nn : 0 ≤ h := (by positivity : 0 ≤ 4 * facetCentroidVoronoiRadius P hN2 hc).trans hh
  have hCD_inf :
      (SphereMMS (N - 1) (eucPredSuccEquiv hN1 c) 1 one_pos).CurvatureDimensionInfinity
        ((N : ℝ) - 2) := by
    have hraw := sphere_curvatureDimensionInfinity hm1 (eucPredSuccEquiv hN1 c) one_pos
    rwa [pred_sub_one_div_one_sq hN1] at hraw
  have hcurv : RoughCurv (facetCentroidSpace P hN2 hc) h ((N : ℝ) - 2) :=
    thm_BS_Stability
      (SphereMMS (N - 1) (eucPredSuccEquiv hN1 c) 1 one_pos)
      hh_nn hCD_inf (facetCentroidVoronoiDiscretization P hN2 hc)
      (by
        change facetCentroidVoronoiRadius P hN2 hc ≤ h / 4
        linarith)
  exact ⟨hcurv_pos, (facetCentroidVoronoiDiscretization P hN2 hc).support_discreteMMS_eq_univ,
    hcurv⟩

end FacetCentroidCurvature

end RoughRicciPolytopes

end
