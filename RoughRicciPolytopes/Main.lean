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

public import RoughRicciPolytopes.Curvature.NonnegPolytopalGraphs
public import RoughRicciPolytopes.Curvature.SphericalSkeletonAndFacets
public import RoughRicciPolytopes.Midsphere3.PolarMidsphereAndBalancing
public import RoughRicciPolytopes.RoughTransport.RoughBonnetMyers

/-!
# Positive Rough Ricci Curvature on Polytopal Graphs — Main Theorems & Remarks (`M6`)

This module assembles the headline theorems, corollaries, and remarks of Pablo Suárez-Serrato,
*"Positive rough Ricci curvature on polytopal graphs"* (`RoughRicciPolytopal-Nov26.tex`,
November 2026), with **zero** conditional geometric typeclasses (`[class]` or `variable [...]`):

1. **Geometric Steinitz Re-Export (`thm_Steinitz_geometric`)**: re-exported unconditionally from
   `RoughRicciPolytopes.Midsphere3.PlanarThreeConnected` (every full-dimensional convex
   $3$-polytope has a planar non-crossing $3$-connected $1$-skeleton).
2. **Theorem 1 (`thm_pos_roughBS_3polyhedra`, `thm:pos-roughBS-3polyhedra`)**: for any
   `P : ConvexPolytope 3` equipped with an explicit canonical midsphere witness
   `(C : CanonicalMidsphere3 P)` (leaving the converse circle-packing direction of Steinitz /
   Koebe–Andreev–Thurston as future work) and any `ε > 0`, `canonicalSkeletonSphereSpace C`
   satisfies weak `(4 * r_max + ε)-CD(1 / r_mid ^ 2, 2)` and strong
   `√(2 * π * r_mid * (4 * r_max + ε))-CD^s(1 / r_mid ^ 2, 2)`.
3. **Corollary 2 (`cor_BM_roughBS_diam_bd` & `cor_BM_roughBS_diam_bd_sharp`,
   `cor:BM-roughBS-diam-bd`)**: rough Bonnet–Myers metric diameter bound
   `diam(V', d_S) ≤ r_mid * π + √(2 * π * r_mid * (4 * r_max + ε))` for all `ε > 0`, together with
   its sharp `ε ↓ 0` limit `diam(V', d_S) ≤ r_mid * π + √(8 * π * r_mid * r_max)`.
4. **Theorem 3 (`thm_LinearHirsch_BS` for all `1 ≤ N`, & `thm_LinearHirsch_BS_curvatureForm`
   guarded by `2 ≤ N`, `thm:LinearHirsch-BS`)**: on any convex `(N + 1)`-polytope `P`, the
   shortest-path spherical discretization `(V', d_{G'}^{path}, m_h)` on `S^N(c*, ρ₀)` satisfies
   strong `δ-CD^s((N - 1) / ρ₀ ^ 2, N)` with unconditional full support and combinatorial diameter
   bound `(P.combDiam : ℝ) ≤ ρ₀ * π + δ`, rewritten for `2 ≤ N` (`K = (N - 1) / ρ₀ ^ 2 > 0`) as
   `(P.combDiam : ℝ) ≤ √((N - 1) / K) * π + √(2 * π * δ₀) * ((N - 1) / K) ^ (1 / 4 : ℝ)`.
5. **Remarks 11, 12, 13**: parametric `Hypercube d` (`[-1, 1]^d`) and `Cube3` witnessing
   `diam(V', d_S) = π / arccos(1/3) < 3 = Cube3.combDiam = diam(V', d_{G'}^{path})`
   (`rem_cube_sphericalDiam_lt_combDiam`), multiplicative stretch bound
   (`rem_LinearHirsch_multiplicativeStretch`), and exact dimensional scaling regimes
   (`rem_asymptotic_scaling`).

Note on measure domains: on all compact and finite spaces appearing here ($S^N$, compact boxes
$B \subset \mathbb{R}^{N-1}$, and finite vertex carriers $V'$), Sturm's bounded-support domain
$\mathcal{P}_\infty(M)$ coincides identically with $\mathcal{P}_2^{\mathrm{ac}}(M)$
(`isBoundedSupportAbsCont_iff_absCont_of_boundedSpace`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Topology Function

namespace RoughRicciPolytopes

/-! ### 1. Theorem 1 & Corollary 2: $3$-Polytopes via `CanonicalMidsphere3` -/

/-- **Theorem 1 (`thm_pos_roughBS_3polyhedra`, `thm:pos-roughBS-3polyhedra`)**:
Let `P : ConvexPolytope 3` be a full-dimensional convex $3$-polytope equipped with an explicit
canonical midsphere realization witness `(C : CanonicalMidsphere3 P)` of midsphere radius
`C.r_mid > 0` and maximal spherical Voronoi cell radius `r_max = maxVoronoiRadius C > 0`
(the converse circle-packing existence direction of Steinitz / Koebe–Andreev–Thurston is left as
future work). On compact/finite spaces $\mathcal{P}_\infty = \mathcal{P}_2^{\mathrm{ac}}$
(`isBoundedSupportAbsCont_iff_absCont_of_boundedSpace`). For every `ε > 0`, setting
`h₀ := 4 * maxVoronoiRadius C + ε` and
`h := Real.sqrt (2 * Real.pi * C.r_mid * (4 * maxVoronoiRadius C + ε))`, the projected $1$-skeleton
space `canonicalSkeletonSphereSpace C` (`supp m_h = V'`) satisfies weak
`RoughCD (canonicalSkeletonSphereSpace C) h₀ (1 / C.r_mid ^ 2) 2` and strong
`RoughCDs (canonicalSkeletonSphereSpace C) h (1 / C.r_mid ^ 2) 2`. -/
theorem thm_pos_roughBS_3polyhedra (P : ConvexPolytope 3) (C : CanonicalMidsphere3 P)
    {ε : ℝ} (hε : 0 < ε) :
    let h₀ := 4 * maxVoronoiRadius C + ε
    let h := Real.sqrt (2 * Real.pi * C.r_mid * (4 * maxVoronoiRadius C + ε))
    RoughCD (canonicalSkeletonSphereSpace C) h₀ (1 / C.r_mid ^ 2) 2 ∧
      RoughCDs (canonicalSkeletonSphereSpace C) h (1 / C.r_mid ^ 2) 2 := by
  dsimp only
  have hCD_sph : (SphereMMS 2 C.c C.r_mid C.r_mid_pos).CurvatureDimension
      (1 / C.r_mid ^ 2) 2 := by
    have h := sphere_curvatureDimension (by decide : 1 ≤ 2) C.c C.r_mid_pos
    norm_num at h
    rw [one_div]
    exact h
  have hweak_disc : RoughCD (canonicalVoronoiDiscretization C).discreteMMS
      (4 * maxVoronoiRadius C + ε) (1 / C.r_mid ^ 2) 2 :=
    roughCD_of_voronoiDiscretization (by norm_num : (1 : ℝ) ≤ 2) hCD_sph
      (canonicalVoronoiDiscretization C) (by
        rw [canonicalVoronoiDiscretization_radius]
        linarith)
  have hweak : RoughCD (canonicalSkeletonSphereSpace C)
      (4 * maxVoronoiRadius C + ε) (1 / C.r_mid ^ 2) 2 :=
    (canonicalSkeletonSphereSpace_eq_discreteMMS C).symm ▸ hweak_disc
  have hstrong_raw := roughCDs_of_roughCD_of_diam_le
    (mul_nonneg Real.pi_pos.le C.r_mid_pos.le)
    (four_mul_maxVoronoiRadius_add_pos C hε.le).le
    (canonicalMidsphere_curv_pos C).le
    (by norm_num : (1 : ℝ) ≤ 2)
    (canonicalSkeleton_diam_univ_le C)
    hweak
  have hmul : 2 * (Real.pi * C.r_mid) * (4 * maxVoronoiRadius C + ε) =
      2 * Real.pi * C.r_mid * (4 * maxVoronoiRadius C + ε) := by ring
  exact ⟨hweak, hmul ▸ hstrong_raw⟩

/-- **Corollary 2 (`cor_BM_roughBS_diam_bd`, `cor:BM-roughBS-diam-bd`)**:
For any `P : ConvexPolytope 3`, explicit canonical midsphere witness `(C : CanonicalMidsphere3 P)`
(with the hard direction of Steinitz / Koebe–Andreev–Thurston left as future work), and `ε > 0`,
combining `thm_pos_roughBS_3polyhedra`, unconditional full support
`(canonicalSkeletonSphereSpace C).support = Set.univ`, and `thm_Bonciocat_BM` yields
`diam(V', d_S) ≤ C.r_mid * π + √(2 * π * C.r_mid * (4 * maxVoronoiRadius C + ε))`. -/
theorem cor_BM_roughBS_diam_bd (P : ConvexPolytope 3) (C : CanonicalMidsphere3 P)
    {ε : ℝ} (hε : 0 < ε) :
    Metric.diam (Set.univ : Set (canonicalVoronoiDiscretization C).NetCarrier) ≤
      C.r_mid * Real.pi +
        Real.sqrt (2 * Real.pi * C.r_mid * (4 * maxVoronoiRadius C + ε)) := by
  have hCDs := (thm_pos_roughBS_3polyhedra P C hε).2
  have hh_pos : 0 < Real.sqrt (2 * Real.pi * C.r_mid * (4 * maxVoronoiRadius C + ε)) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) C.r_mid_pos)
      (four_mul_maxVoronoiRadius_add_pos C hε.le))
  have hK_pos : 0 < 1 / C.r_mid ^ 2 := canonicalMidsphere_curv_pos C
  have hbm := thm_Bonciocat_BM (canonicalSkeletonSphereSpace C) hh_pos hK_pos
    (by norm_num : (1 : ℝ) ≤ 2) hCDs
  rw [canonicalSkeletonSphereSpace_support_eq_univ C] at hbm
  have hrad : Real.sqrt (((2 : ℝ) - 1) / (1 / C.r_mid ^ 2)) = C.r_mid := by
    have hne : C.r_mid ≠ 0 := C.r_mid_pos.ne'
    have hsq : ((2 : ℝ) - 1) / (1 / C.r_mid ^ 2) = C.r_mid ^ 2 := by
      field_simp [hne]
      norm_num
    rw [hsq, Real.sqrt_sq C.r_mid_pos.le]
  rwa [hrad] at hbm

/-- **Sharp `ε ↓ 0` Form of Corollary 2 (`cor_BM_roughBS_diam_bd_sharp`)**:
passing to the `ε → 0⁺` limit in `cor_BM_roughBS_diam_bd` yields
`diam(V', d_S) ≤ C.r_mid * π + √(8 * π * C.r_mid * maxVoronoiRadius C)`. -/
theorem cor_BM_roughBS_diam_bd_sharp (P : ConvexPolytope 3) (C : CanonicalMidsphere3 P) :
    Metric.diam (Set.univ : Set (canonicalVoronoiDiscretization C).NetCarrier) ≤
      C.r_mid * Real.pi + Real.sqrt (8 * Real.pi * C.r_mid * maxVoronoiRadius C) := by
  let g : ℝ → ℝ := fun ε ↦
    C.r_mid * Real.pi + Real.sqrt (2 * Real.pi * C.r_mid * (4 * maxVoronoiRadius C + ε))
  have hg_cont : Continuous g :=
    continuous_const.add
      (Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.add continuous_id)))
  have hg0 : g 0 =
      C.r_mid * Real.pi + Real.sqrt (8 * Real.pi * C.r_mid * maxVoronoiRadius C) := by
    dsimp only [g]
    congr 2
    ring
  have hlim : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
    hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact (ge_of_tendsto hlim
    (eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
      cor_BM_roughBS_diam_bd P C hε)).trans_eq hg0

/-! ### 2. Optimal Sphere Discretization & Polygon Arc Lemma for Theorem 3 -/

section OptimalSphereDiscretization

/-- Bridge from `voronoiRadius_le_maxFacetCircumradius` on `Metric.sphere c R` to
`RoundSphere N c R` via `sphericalDist_le_iff_dist_le`. -/
theorem roundSphere_voronoiRadius_le_maxFacetCircumradius {N : ℕ} (P : ConvexPolytope (N + 1))
    {c : Euc (N + 1)} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R)
    {k : ℕ} (pts : Fin k ↪ RoundSphere N c R)
    (hcover : ∀ v : P.Vertex, ∃ j : Fin k, (pts j).toSphere = projectedVertex P hc hR v)
    (i : Fin k) (x : RoundSphere N c R) (hx : x ∈ voronoiCell pts i) :
    dist (pts i) x ≤ maxFacetCircumradius P hc hR := by
  let pts_s : Fin k ↪ Metric.sphere c R :=
    pts.trans (RoundSphere.equivSphere N c R).toEmbedding
  have hx_s : x.toSphere ∈ voronoiCell pts_s i := by
    refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
    · have hle := hx.1 j
      rw [RoundSphere.dist_eq_sphericalDist hR, RoundSphere.dist_eq_sphericalDist hR] at hle
      exact (sphericalDist_le_iff_dist_le hR x.toSphere (pts_s i) (pts_s j)).mp hle
    · have hlt := hx.2 j hj
      rw [RoundSphere.dist_eq_sphericalDist hR, RoundSphere.dist_eq_sphericalDist hR] at hlt
      exact (lt_iff_lt_of_le_iff_le
        (sphericalDist_le_iff_dist_le hR x.toSphere (pts_s j) (pts_s i))).mp hlt
  rw [RoundSphere.dist_eq_sphericalDist hR]
  exact voronoiRadius_le_maxFacetCircumradius P hc hR pts_s hcover i x.toSphere hx_s

/-- Strict positivity `0 < maxFacetCircumradius P hc hR` whenever `1 ≤ N`, since every facet of an
`(N + 1)`-polytope has dimension `N ≥ 1` and therefore at least two distinct vertices. -/
theorem maxFacetCircumradius_pos {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N)
    {c : Euc (N + 1)} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R) :
    0 < maxFacetCircumradius P hc hR := by
  obtain ⟨F₀, hF₀⟩ := P.facets_nonempty (by omega)
  obtain ⟨v₀, hv₀⟩ := F₀.vertices_nonempty
  have hex_v₁ : ∃ v₁ ∈ F₀.vertices, v₁ ≠ v₀ := by
    by_contra hall
    push Not at hall
    have hsub_sing : ((Subtype.val : P.Vertex → Euc (N + 1)) ''
        (F₀.vertices : Set P.Vertex)) ⊆ {v₀.1} := by
      rintro _ ⟨v, hv, rfl⟩
      rw [mem_singleton_iff]
      exact congrArg Subtype.val (hall v hv)
    have hcarr_sub : F₀.carrier ⊆ {v₀.1} := by
      rw [F₀.carrier_eq_convexHull_vertices]
      exact (convexHull_mono hsub_sing).trans (by simp)
    have hcarr_eq : F₀.carrier = {v₀.1} :=
      Subset.antisymm hcarr_sub
        (Set.singleton_subset_iff.mpr ((F₀.mem_vertices_iff v₀).mp hv₀))
    have hdim0 : Module.finrank ℝ (vectorSpan ℝ F₀.carrier) = 0 := by
      rw [hcarr_eq, vectorSpan_singleton, finrank_bot]
    have hdim := F₀.finrank_add_one
    omega
  obtain ⟨v₁, hv₁, hne⟩ := hex_v₁
  let p₀ := projectedVertex P hc hR v₀
  let p₁ := projectedVertex P hc hR v₁
  have hp_ne : p₀ ≠ p₁ := (projectedVertexEmbedding P hc hR).injective.ne hne.symm
  have hd_pos : 0 < sphericalDist c R p₀ p₁ :=
    lt_of_le_of_ne (sphericalDist_nonneg hR.le p₀ p₁)
      (fun h0 ↦ hp_ne ((sphericalDist_eq_zero_iff hR p₀ p₁).mp h0.symm))
  obtain ⟨z_F, hz_F⟩ := exists_eq_projectedFacetCircumradius P hc hR F₀
  have hle₀ : sphericalDist c R z_F p₀ ≤ projectedFacetCircumradius P hc hR F₀ := by
    rw [← hz_F]
    exact Finset.le_sup' (fun q ↦ sphericalDist c R z_F (projectedVertex P hc hR q)) hv₀
  have hle₁ : sphericalDist c R z_F p₁ ≤ projectedFacetCircumradius P hc hR F₀ := by
    rw [← hz_F]
    exact Finset.le_sup' (fun q ↦ sphericalDist c R z_F (projectedVertex P hc hR q)) hv₁
  have htri : sphericalDist c R p₀ p₁ ≤
      sphericalDist c R p₀ z_F + sphericalDist c R z_F p₁ :=
    sphericalDist_triangle hR.le p₀ z_F p₁
  rw [sphericalDist_comm c R p₀ z_F] at htri
  have hW₀_pos : 0 < projectedFacetCircumradius P hc hR F₀ := by linarith
  exact hW₀_pos.trans_le (Finset.le_sup' (projectedFacetCircumradius P hc hR) hF₀)

/-- Optimal projected facet spherical circumradius $W > 0$ on $S^N(c^*, \rho_0)$. -/
def optimalFacetCircumradius {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) : ℝ :=
  maxFacetCircumradius P (optimalCenter_mem_interior P hN) (optimalRadius_pos P hN)

theorem optimalFacetCircumradius_pos {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) :
    0 < optimalFacetCircumradius P hN :=
  maxFacetCircumradius_pos P hN (optimalCenter_mem_interior P hN) (optimalRadius_pos P hN)

/-- Additive path-to-sphere defect
$\eta_P := \max_{u, v \in V'}(d_{G'}^{\mathrm{path}}(u, v) - d_S(u, v)) \ge 0$ on
$S^N(c^*, \rho_0)$. -/
def optimalPathDefect {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : P.Vertex × P.Vertex ↦
    sphericalGraphPathDist P (optimalCenter P hN) (optimalRadius P hN) p.1 p.2 -
      vertexSphericalDist P (optimalCenter P hN) (optimalRadius P hN) p.1 p.2

theorem optimalPathDefect_nonneg {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) :
    0 ≤ optimalPathDefect P hN := by
  obtain ⟨v₀⟩ := (inferInstance : Nonempty P.Vertex)
  have h0 : 0 ≤ sphericalGraphPathDist P (optimalCenter P hN) (optimalRadius P hN) v₀ v₀ -
      vertexSphericalDist P (optimalCenter P hN) (optimalRadius P hN) v₀ v₀ :=
    sub_nonneg.mpr (vertexSphericalDist_le_sphericalGraphPathDist P (by omega)
      (optimalCenter_mem_interior P hN) (optimalRadius_pos P hN).le v₀ v₀)
  exact h0.trans (Finset.le_sup'
    (fun p : P.Vertex × P.Vertex ↦
      sphericalGraphPathDist P (optimalCenter P hN) (optimalRadius P hN) p.1 p.2 -
        vertexSphericalDist P (optimalCenter P hN) (optimalRadius P hN) p.1 p.2)
    (Finset.mem_univ (v₀, v₀)))

theorem sphericalGraphPathDist_le_add_optimalPathDefect {N : ℕ} (P : ConvexPolytope (N + 1))
    (hN : 1 ≤ N) (u v : P.Vertex) :
    sphericalGraphPathDist P (optimalCenter P hN) (optimalRadius P hN) u v ≤
      vertexSphericalDist P (optimalCenter P hN) (optimalRadius P hN) u v +
        optimalPathDefect P hN := by
  have hle : sphericalGraphPathDist P (optimalCenter P hN) (optimalRadius P hN) u v -
      vertexSphericalDist P (optimalCenter P hN) (optimalRadius P hN) u v ≤
        optimalPathDefect P hN :=
    Finset.le_sup'
      (fun p : P.Vertex × P.Vertex ↦
        sphericalGraphPathDist P (optimalCenter P hN) (optimalRadius P hN) p.1 p.2 -
          vertexSphericalDist P (optimalCenter P hN) (optimalRadius P hN) p.1 p.2)
      (Finset.mem_univ (u, v))
  linarith

/-- Weak discretization scale $\tilde{\delta}_0 := 4W + 2\eta_P > 0$ (`Theorem 3`). -/
def optimalWeakScale {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) : ℝ :=
  4 * optimalFacetCircumradius P hN + 2 * optimalPathDefect P hN

theorem optimalWeakScale_pos {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) :
    0 < optimalWeakScale P hN := by
  have hW := optimalFacetCircumradius_pos P hN
  have hη := optimalPathDefect_nonneg P hN
  unfold optimalWeakScale
  linarith

/-- Rescaled discretization parameter
$\delta_0 := (1 + \frac{\eta_P}{\rho_0 \pi})(4W + 2\eta_P) > 0$ (`Theorem 3`). -/
def optimalDiscretizationScale {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) : ℝ :=
  (1 + optimalPathDefect P hN / (optimalRadius P hN * Real.pi)) * optimalWeakScale P hN

theorem optimalDiscretizationScale_pos {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) :
    0 < optimalDiscretizationScale P hN := by
  have hρ := optimalRadius_pos P hN
  have hη := optimalPathDefect_nonneg P hN
  have hw := optimalWeakScale_pos P hN
  have hfac : 0 < 1 + optimalPathDefect P hN / (optimalRadius P hN * Real.pi) :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg hη (mul_pos hρ Real.pi_pos).le)
  exact mul_pos hfac hw

/-- Strong rough geodesic scale $\delta := \sqrt{2 \rho_0 \pi \delta_0} > 0$ (`Theorem 3`). -/
def optimalRoughScale {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) : ℝ :=
  Real.sqrt (2 * optimalRadius P hN * Real.pi * optimalDiscretizationScale P hN)

theorem optimalRoughScale_pos {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) :
    0 < optimalRoughScale P hN := by
  have hρ := optimalRadius_pos P hN
  have hδ₀ := optimalDiscretizationScale_pos P hN
  exact Real.sqrt_pos.mpr (mul_pos (mul_pos (mul_pos two_pos hρ) Real.pi_pos) hδ₀)

/-- Carrier type `(V', d_{G'}^{path})` on $S^N(c^*, \rho_0)$. -/
abbrev OptimalPathCarrier {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) : Type :=
  SphericalGraphVertex P (by omega) (optimalCenter_mem_interior P hN) (optimalRadius_pos P hN)

instance instCompactSpaceOptimalPathCarrier {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) :
    CompactSpace (OptimalPathCarrier P hN) :=
  ⟨(Set.toFinite (Set.univ : Set (OptimalPathCarrier P hN))).isCompact⟩

instance instCompleteSpaceOptimalPathCarrier {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) :
    CompleteSpace (OptimalPathCarrier P hN) :=
  completeSpace_of_isComplete_univ isCompact_univ.isComplete

instance instSecondCountableOptimalPathCarrier {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) :
    SecondCountableTopology (OptimalPathCarrier P hN) :=
  letI : TopologicalSpace.SeparableSpace (OptimalPathCarrier P hN) :=
    ⟨⟨Set.univ, Set.to_countable Set.univ, dense_univ⟩⟩
  UniformSpace.secondCountable_of_separable (OptimalPathCarrier P hN)

instance instBoundedSpaceOptimalPathCarrier {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) :
    BoundedSpace (OptimalPathCarrier P hN) :=
  ⟨(Set.finite_univ : (Set.univ : Set (OptimalPathCarrier P hN)).Finite).isBounded⟩

instance instMeasurableSpaceOptimalPathCarrier {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) :
    MeasurableSpace (OptimalPathCarrier P hN) :=
  borel (OptimalPathCarrier P hN)

instance instBorelSpaceOptimalPathCarrier {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) :
    BorelSpace (OptimalPathCarrier P hN) :=
  ⟨rfl⟩

/-- Indexed finite net of projected vertices on `RoundSphere N c* ρ₀`. -/
def optimalProjectedVertexNet {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) :
    Fin (Fintype.card P.Vertex) ↪
      RoundSphere N (optimalCenter P hN) (optimalRadius P hN) :=
  (projectedVertexNet P (optimalCenter_mem_interior P hN) (optimalRadius_pos P hN)).trans
    (RoundSphere.equivSphere N (optimalCenter P hN) (optimalRadius P hN)).symm.toEmbedding

/-- Tie-broken spherical Voronoi discretization of `SphereMMS N c* ρ₀` with cell radius bound
`optimalFacetCircumradius P hN`. -/
def optimalSphereVoronoi {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) :
    VoronoiDiscretization
      (SphereMMS N (optimalCenter P hN) (optimalRadius P hN) (optimalRadius_pos P hN)) where
  k := Fintype.card P.Vertex
  hk := lt_of_lt_of_le (by omega : 0 < 2) (P.card_vertex_ge_two (by omega))
  pts := optimalProjectedVertexNet P hN
  radius := optimalFacetCircumradius P hN
  radius_nonneg := (optimalFacetCircumradius_pos P hN).le
  dist_le_radius := fun i x hx ↦
    roundSphere_voronoiRadius_le_maxFacetCircumradius P (optimalCenter_mem_interior P hN)
      (optimalRadius_pos P hN) (optimalProjectedVertexNet P hN)
      (exists_projectedVertexNet_eq P (optimalCenter_mem_interior P hN) (optimalRadius_pos P hN))
      i x hx

/-- Voronoi partition of `RoundSphere N c* ρ₀` indexed directly by `u : OptimalPathCarrier P hN`.
-/
def optimalVertexCell {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N)
    (u : OptimalPathCarrier P hN) :
    Set (RoundSphere N (optimalCenter P hN) (optimalRadius P hN)) :=
  (optimalSphereVoronoi P hN).cell (Fintype.equivFin P.Vertex u.toVertex)

theorem measurableSet_optimalVertexCell {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N)
    (u : OptimalPathCarrier P hN) :
    MeasurableSet (optimalVertexCell P hN u) :=
  (optimalSphereVoronoi P hN).measurableSet_cell _

theorem pairwise_disjoint_optimalVertexCell {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) :
    Pairwise (Disjoint on optimalVertexCell P hN) :=
  fun _ _ hne ↦ (optimalSphereVoronoi P hN).pairwise_disjoint_cell
    ((Fintype.equivFin P.Vertex).injective.ne hne)

theorem iUnion_optimalVertexCell {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) :
    (⋃ u : OptimalPathCarrier P hN, optimalVertexCell P hN u) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  obtain ⟨i, hi⟩ := mem_iUnion.mp ((optimalSphereVoronoi P hN).iUnion_cell ▸ mem_univ x)
  let i' : Fin (Fintype.card P.Vertex) := i
  refine ⟨SphericalGraphVertex.ofVertex ((Fintype.equivFin P.Vertex).symm i'), ?_⟩
  change x ∈ (optimalSphereVoronoi P hN).cell
    ((Fintype.equivFin P.Vertex) ((Fintype.equivFin P.Vertex).symm i'))
  rw [Equiv.apply_symm_apply]
  exact hi

theorem optimalVertexCell_mass_pos {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N)
    (u : OptimalPathCarrier P hN) :
    0 < (SphereMMS N (optimalCenter P hN) (optimalRadius P hN)
      (optimalRadius_pos P hN)).reference (optimalVertexCell P hN u) :=
  (optimalSphereVoronoi P hN).cellMass_pos (Fintype.equivFin P.Vertex u.toVertex)

/-- Discrete Voronoi reference measure on `OptimalPathCarrier P hN`. -/
def optimalPathMeasure {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) :
    Measure (OptimalPathCarrier P hN) :=
  ∑ u : OptimalPathCarrier P hN,
    (SphereMMS N (optimalCenter P hN) (optimalRadius P hN)
      (optimalRadius_pos P hN)).reference (optimalVertexCell P hN u) • Measure.dirac u

instance instIsFiniteMeasureOptimalPathMeasure {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) :
    IsFiniteMeasure (optimalPathMeasure P hN) :=
  isFiniteMeasure_sum_smul_dirac _ (optimalVertexCell P hN)

/-- Bundled shortest-path spherical discretization $\mathscr{G}_{\tilde{\delta}_0} =
(V', d_{G'}^{\mathrm{path}}, m_{\tilde{\delta}_0})$ entering Theorem 3 (`thm_LinearHirsch_BS`). -/
def optimalPathMMS {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) :
    TauCeti.MetricMeasureSpace (OptimalPathCarrier P hN) :=
  TauCeti.MetricMeasureSpace.ofFinite (optimalPathMeasure P hN)

/-- Unconditional full support `(optimalPathMMS P hN).support = Set.univ`. -/
@[simp]
theorem optimalPathMMS_support_eq_univ {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) :
    (optimalPathMMS P hN).support = Set.univ := by
  rw [TauCeti.MetricMeasureSpace.support_def, optimalPathMMS,
    TauCeti.MetricMeasureSpace.reference_ofFinite]
  ext u
  simp only [mem_univ, iff_true, Measure.mem_support_iff_forall]
  intro U hU
  have huU : u ∈ U := mem_of_mem_nhds hU
  have hU_meas : MeasurableSet U :=
    compl_compl U ▸ (Finite.isClosed (s := Uᶜ) (Set.toFinite Uᶜ)).isOpen_compl.measurableSet
  have hpos := optimalVertexCell_mass_pos P hN u
  have hle : (SphereMMS N (optimalCenter P hN) (optimalRadius P hN)
      (optimalRadius_pos P hN)).reference (optimalVertexCell P hN u) ≤
        optimalPathMeasure P hN U := by
    have hterm : (SphereMMS N (optimalCenter P hN) (optimalRadius P hN)
        (optimalRadius_pos P hN)).reference (optimalVertexCell P hN u) =
          ((SphereMMS N (optimalCenter P hN) (optimalRadius P hN)
            (optimalRadius_pos P hN)).reference (optimalVertexCell P hN u) •
              Measure.dirac u) U := by
      simp [Measure.dirac_apply' u hU_meas, huU]
    rw [hterm, optimalPathMeasure, VoronoiDiscretization.measure_finset_sum_apply]
    exact Finset.single_le_sum
      (f := fun v : OptimalPathCarrier P hN ↦
        ((SphereMMS N (optimalCenter P hN) (optimalRadius P hN)
          (optimalRadius_pos P hN)).reference (optimalVertexCell P hN v) •
            Measure.dirac v) U)
      (fun _ _ ↦ zero_le) (Finset.mem_univ u)
  exact lt_of_lt_of_le hpos hle

private theorem optimalNet_center_eq {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N)
    (u : OptimalPathCarrier P hN) :
    optimalProjectedVertexNet P hN (Fintype.equivFin P.Vertex u.toVertex) =
      RoundSphere.ofSphere
        (projectedVertex P (optimalCenter_mem_interior P hN)
          (optimalRadius_pos P hN) u.toVertex) := by
  simp [optimalProjectedVertexNet, projectedVertexNet]
  rfl

private theorem dist_optimalCenter_pt {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N)
    (u v : OptimalPathCarrier P hN) :
    dist (optimalProjectedVertexNet P hN (Fintype.equivFin P.Vertex u.toVertex))
      (optimalProjectedVertexNet P hN (Fintype.equivFin P.Vertex v.toVertex)) =
        vertexSphericalDist P (optimalCenter P hN) (optimalRadius P hN) u.toVertex v.toVertex := by
  rw [optimalNet_center_eq, optimalNet_center_eq,
    RoundSphere.dist_eq_sphericalDist (optimalRadius_pos P hN),
    vertexSphericalDist_eq_sphericalDist P (by omega) (optimalCenter_mem_interior P hN)
      (optimalRadius_pos P hN)]
  rfl

private theorem optimalPath_diam_univ_le {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) :
    Metric.diam (Set.univ : Set (OptimalPathCarrier P hN)) ≤
      optimalRadius P hN * Real.pi + optimalPathDefect P hN := by
  have hρ := optimalRadius_pos P hN
  have hη := optimalPathDefect_nonneg P hN
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun u _ v _ ↦ ?_
  calc dist u v
      = sphericalGraphPathDist P (optimalCenter P hN) (optimalRadius P hN)
          u.toVertex v.toVertex := rfl
    _ ≤ vertexSphericalDist P (optimalCenter P hN) (optimalRadius P hN)
          u.toVertex v.toVertex + optimalPathDefect P hN :=
        sphericalGraphPathDist_le_add_optimalPathDefect P hN u.toVertex v.toVertex
    _ ≤ optimalRadius P hN * Real.pi + optimalPathDefect P hN := by
        gcongr
        rw [vertexSphericalDist_eq_sphericalDist P (by omega)
          (optimalCenter_mem_interior P hN) hρ]
        exact sphericalDist_le_mul_pi hρ.le _ _

private def euc2Rot90 (a : Euc 2) : Euc 2 :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then -(a 1) else a 0)

private theorem euc2Rot90_orth (a : Euc 2) : ⟪a, euc2Rot90 a⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [euc2Rot90]
  ring

private theorem euc2Rot90_norm (a : Euc 2) : ‖euc2Rot90 a‖ = ‖a‖ := by
  have hsq : ‖euc2Rot90 a‖ ^ 2 = ‖a‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [euc2Rot90]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem euc2_orthonormal_decomp {e f : Euc 2} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hef : ⟪e, f⟫ = 0) (z : Euc 2) : z = ⟪z, e⟫ • e + ⟪z, f⟫ • f := by
  have h00 : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have := congrArg (· ^ 2) he
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, one_pow] at this
  have h11 : f 0 ^ 2 + f 1 ^ 2 = 1 := by
    have := congrArg (· ^ 2) hf
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, one_pow] at this
  have h01 : e 0 * f 0 + e 1 * f 1 = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hef
    simpa [mul_comm] using hef
  have hdet : (e 0 * f 1 - e 1 * f 0) ^ 2 = 1 := by
    nlinarith [h00, h11, sq_eq_zero_iff.mpr h01]
  have hcol0 : e 0 ^ 2 + f 0 ^ 2 = 1 := by
    have hm : (e 0 * f 0 + e 1 * f 1) * (e 0 * f 0 - e 1 * f 1) = 0 := by rw [h01, zero_mul]
    nlinarith [h00, h11, hm]
  have hcol1 : e 1 ^ 2 + f 1 ^ 2 = 1 := by linarith [h00, h11, hcol0]
  have hcol01 : e 0 * e 1 + f 0 * f 1 = 0 := by
    have hsq0 : (e 0 * e 1 + f 0 * f 1) ^ 2 = 0 := by
      have hid : (e 0 * e 1 + f 0 * f 1) ^ 2 =
          (e 0 ^ 2 + f 0 ^ 2) * (e 1 ^ 2 + f 1 ^ 2) - (e 0 * f 1 - e 1 * f 0) ^ 2 := by ring
      rw [hid, hcol0, hcol1, hdet]
      ring
    exact sq_eq_zero_iff.mp hsq0
  have hparseval : ⟪z, e⟫ ^ 2 + ⟪z, f⟫ ^ 2 = ‖z‖ ^ 2 := by
    rw [PiLp.inner_apply, PiLp.inner_apply, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, RCLike.conj_to_real, Real.norm_eq_abs, sq_abs]
    have hid : (e 0 * z 0 + e 1 * z 1) ^ 2 + (f 0 * z 0 + f 1 * z 1) ^ 2 =
        (e 0 ^ 2 + f 0 ^ 2) * z 0 ^ 2 + 2 * (e 0 * e 1 + f 0 * f 1) * (z 0 * z 1) +
          (e 1 ^ 2 + f 1 ^ 2) * z 1 ^ 2 := by ring
    rw [hid, hcol0, hcol1, hcol01]
    ring
  have hdiff_zero : ‖z - (⟪z, e⟫ • e + ⟪z, f⟫ • f)‖ ^ 2 = 0 := by
    have hnorm_comb : ‖⟪z, e⟫ • e + ⟪z, f⟫ • f‖ ^ 2 = ⟪z, e⟫ ^ 2 + ⟪z, f⟫ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        he, hf, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, inner_smul_right, hef]
      ring
    have hinn_comb : ⟪z, ⟪z, e⟫ • e + ⟪z, f⟫ • f⟫ = ⟪z, e⟫ ^ 2 + ⟪z, f⟫ ^ 2 := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      ring
    rw [norm_sub_sq_real, hnorm_comb, hinn_comb, hparseval]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_zero))

private def polyUnitDir {P : ConvexPolytope 2} (c : Euc 2) (q : P.Vertex) : Euc 2 :=
  ‖q.1 - c‖⁻¹ • (q.1 - c)

private theorem polyUnitDir_norm {P : ConvexPolytope 2} {c : Euc 2}
    (hc : c ∈ interior P.carrier) (q : P.Vertex) :
    ‖polyUnitDir c q‖ = 1 := by
  have hpos : 0 < ‖q.1 - c‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (frontier_ne_center hc
      (P.vertex_mem_frontier (by decide) q)))
  rw [polyUnitDir, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hpos.ne']

private theorem polyUnitDir_angle {P : ConvexPolytope 2} {c : Euc 2}
    (hc : c ∈ interior P.carrier) (q₁ q₂ : P.Vertex) :
    InnerProductGeometry.angle (polyUnitDir c q₁) (polyUnitDir c q₂) =
      InnerProductGeometry.angle (q₁.1 - c) (q₂.1 - c) := by
  have h1 : 0 < ‖q₁.1 - c‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (frontier_ne_center hc
      (P.vertex_mem_frontier (by decide) q₁)))
  have h2 : 0 < ‖q₂.1 - c‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (frontier_ne_center hc
      (P.vertex_mem_frontier (by decide) q₂)))
  rw [polyUnitDir, polyUnitDir]
  exact (InnerProductGeometry.angle_smul_left_of_pos _ _ (inv_pos.mpr h1)).trans
    (InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr h2))

private def polyAng {P : ConvexPolytope 2} (c eu : Euc 2) (q : P.Vertex) : ℝ :=
  InnerProductGeometry.angle eu (polyUnitDir c q)

/-- **2D Polygon Shorter-Arc Walk Lemma (`N = 1`)**: for any convex polygon
`P : ConvexPolytope 2`, interior center `c ∈ interior P.carrier`, and radius `R > 0`, every pair
of vertices `u, v : P.Vertex` is joined by a $1$-skeleton walk whose spherical length equals the
intrinsic circular distance `vertexSphericalDist P c R u v ≤ R * π`. -/
theorem polygon_sphericalGraphPathDist_eq_vertexSphericalDist (P : ConvexPolytope 2)
    {c : Euc 2} (hc : c ∈ interior P.carrier) {R : ℝ} (hR : 0 < R) (u v : P.Vertex) :
    sphericalGraphPathDist P c R u v = vertexSphericalDist P c R u v := by
  apply le_antisymm _ (vertexSphericalDist_le_sphericalGraphPathDist P (by decide) hc hR.le u v)
  by_cases huv : u = v
  · subst huv
    have hu_ne : u.1 - c ≠ 0 :=
      sub_ne_zero.mpr (frontier_ne_center hc (P.vertex_mem_frontier (by decide) u))
    have h0 : vertexSphericalDist P c R u u = 0 := by
      simp [vertexSphericalDist, InnerProductGeometry.angle_self hu_ne]
    rw [h0]
    simpa [sphericalWalkLen] using
      sphericalGraphPathDist_le_walk P c hR.le (SimpleGraph.Walk.nil : P.oneSkeleton.Walk u u)
  obtain ⟨eu, heu_def⟩ : ∃ w : Euc 2, w = polyUnitDir c u := ⟨_, rfl⟩
  have heu_norm : ‖eu‖ = 1 := heu_def ▸ polyUnitDir_norm hc u
  obtain ⟨n, hn_def⟩ : ∃ w : Euc 2,
      w = (if 0 ≤ ⟪polyUnitDir c v, euc2Rot90 eu⟫ then euc2Rot90 eu else -euc2Rot90 eu) :=
    ⟨_, rfl⟩
  have hn_norm : ‖n‖ = 1 := by
    rw [hn_def]
    split_ifs <;> simp [euc2Rot90_norm, heu_norm]
  have heun : ⟪eu, n⟫ = 0 := by
    rw [hn_def]
    split_ifs <;> simp [euc2Rot90_orth]
  have hneu : ⟪n, eu⟫ = 0 := by rw [real_inner_comm, heun]
  have hev_n_nn : 0 ≤ ⟪polyUnitDir c v, n⟫ := by
    rw [hn_def]
    split_ifs with h
    · exact h
    · rw [inner_neg_right]; linarith
  have udir_decomp {q : P.Vertex} (hq : 0 ≤ ⟪polyUnitDir c q, n⟫) :
      polyUnitDir c q = Real.cos (polyAng c eu q) • eu + Real.sin (polyAng c eu q) • n := by
    have hframe := euc2_orthonormal_decomp heu_norm hn_norm heun (polyUnitDir c q)
    have hcos : ⟪polyUnitDir c q, eu⟫ = Real.cos (polyAng c eu q) := by
      rw [real_inner_comm, polyAng,
        InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one heu_norm (polyUnitDir_norm hc q)]
    have hsq : ⟪polyUnitDir c q, eu⟫ ^ 2 + ⟪polyUnitDir c q, n⟫ ^ 2 = 1 := by
      have h1 := congrArg (· ^ 2) (polyUnitDir_norm hc q)
      rw [hframe, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        heu_norm, hn_norm, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left,
        inner_smul_right, heun, one_pow] at h1
      linarith
    have hsin_sq : ⟪polyUnitDir c q, n⟫ ^ 2 = Real.sin (polyAng c eu q) ^ 2 := by
      rw [hcos] at hsq
      linarith [Real.sin_sq_add_cos_sq (polyAng c eu q)]
    have hsin_nn : 0 ≤ Real.sin (polyAng c eu q) := InnerProductGeometry.sin_angle_nonneg _ _
    have hsin : ⟪polyUnitDir c q, n⟫ = Real.sin (polyAng c eu q) :=
      (sq_eq_sq₀ hq hsin_nn).mp hsin_sq
    rwa [hcos, hsin] at hframe
  -- Walk induction along vertices `x` in `{q | 0 ≤ ⟪polyUnitDir c q, n⟫ ∧ ang q ≤ ang v}`.
  let remCount (x : P.Vertex) : ℕ :=
    (Finset.univ.filter fun q : P.Vertex ↦
      0 ≤ ⟪polyUnitDir c q, n⟫ ∧ polyAng c eu x < polyAng c eu q).card
  have walk_from : ∀ (k : ℕ) (x : P.Vertex), remCount x = k →
      0 ≤ ⟪polyUnitDir c x, n⟫ → polyAng c eu x ≤ polyAng c eu v →
      ∃ w : P.oneSkeleton.Walk x v,
        sphericalWalkLen P c R w = R * (polyAng c eu v - polyAng c eu x) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hk hx_n hx_le
      rcases hx_le.eq_or_lt with hx_eq | hx_lt
      · have hud_eq : polyUnitDir c x = polyUnitDir c v := by
          rw [udir_decomp hx_n, udir_decomp hev_n_nn, hx_eq]
        have hproj_eq : radialProj c 1 x.1 = radialProj c 1 v.1 := by
          simp only [radialProj, one_div]
          rw [polyUnitDir, polyUnitDir] at hud_eq
          exact congrArg (c + ·) hud_eq
        have hxv : x = v := Subtype.ext (radialProj_injOn_frontier P hc one_pos
          (P.vertex_mem_frontier (by decide) x) (P.vertex_mem_frontier (by decide) v) hproj_eq)
        subst hxv
        exact ⟨.nil, by simp [sphericalWalkLen]⟩
      · obtain ⟨tx, htx_def⟩ : ∃ w : Euc 2,
            w = -Real.sin (polyAng c eu x) • eu + Real.cos (polyAng c eu x) • n := ⟨_, rfl⟩
        have htx_norm : ‖tx‖ = 1 := by
          have hsq : ‖tx‖ ^ 2 = 1 := by
            rw [htx_def, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
              Real.norm_eq_abs, heu_norm, hn_norm, mul_one, mul_one, sq_abs, sq_abs,
              real_inner_smul_left, inner_smul_right, heun]
            linarith [Real.sin_sq_add_cos_sq (polyAng c eu x)]
          exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg tx])
        have hex_tx : ⟪polyUnitDir c x, tx⟫ = 0 := by
          rw [udir_decomp hx_n, htx_def, inner_add_left, inner_add_right, inner_add_right,
            real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
            real_inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right,
            inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
            heu_norm, hn_norm, heun, hneu]
          ring
        have htx_x : ⟪tx, polyUnitDir c x⟫ = 0 := by rw [real_inner_comm, hex_tx]
        have hx_tx0 : ⟪x.1 - c, tx⟫ = 0 := by
          have hx_pos : 0 < ‖x.1 - c‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr (frontier_ne_center hc
              (P.vertex_mem_frontier (by decide) x)))
          have heq : x.1 - c = ‖x.1 - c‖ • polyUnitDir c x := by
            rw [polyUnitDir]
            exact (smul_inv_smul₀ hx_pos.ne' _).symm
          rw [heq, real_inner_smul_left, hex_tx, mul_zero]
        have hex_pos_tx : ∃ q₀ : P.Vertex, ⟪x.1, tx⟫ < ⟪q₀.1, tx⟫ := by
          by_cases hdiff_pi : polyAng c eu v - polyAng c eu x < Real.pi
          · refine ⟨v, ?_⟩
            have hv_pos : 0 < ‖v.1 - c‖ :=
              norm_pos_iff.mpr (sub_ne_zero.mpr (frontier_ne_center hc
                (P.vertex_mem_frontier (by decide) v)))
            have hv_tx : ⟪polyUnitDir c v, tx⟫ = Real.sin (polyAng c eu v - polyAng c eu x) := by
              rw [udir_decomp hev_n_nn, htx_def, inner_add_left, inner_add_right, inner_add_right,
                real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
                real_inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right,
                inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
                heu_norm, hn_norm, heun, hneu, Real.sin_sub]
              ring
            have hsin_pos : 0 < Real.sin (polyAng c eu v - polyAng c eu x) :=
              Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hx_lt) hdiff_pi
            have hv_c_pos : 0 < ⟪v.1 - c, tx⟫ := by
              have heq : v.1 - c = ‖v.1 - c‖ • polyUnitDir c v := by
                rw [polyUnitDir]
                exact (smul_inv_smul₀ hv_pos.ne' _).symm
              rw [heq, real_inner_smul_left, hv_tx]
              exact mul_pos hv_pos hsin_pos
            linarith [inner_sub_left (𝕜 := ℝ) x.1 c tx, inner_sub_left (𝕜 := ℝ) v.1 c tx]
          · obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hc)
            have hpt_P : c + (r₀ / 2) • tx ∈ P.carrier := by
              apply hball
              rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs,
                abs_of_pos (half_pos hr₀), htx_norm, mul_one]
              linarith
            by_contra hall_le
            push Not at hall_le
            let L : Euc 2 →L[ℝ] ℝ := innerSL ℝ tx
            have hle_pt : L (c + (r₀ / 2) • tx) ≤ ⟪x.1, tx⟫ := by
              rw [P.carrier_eq_convexHull_vertices] at hpt_P
              exact TauCeti.le_of_forall_le_of_mem_convexHull
                (a := L.toLinearMap.toAffineMap)
                (b := AffineMap.const ℝ (Euc 2) ⟪x.1, tx⟫)
                (fun p hp ↦ by simpa [L, real_inner_comm] using hall_le ⟨p, hp⟩) hpt_P
            have hval : L (c + (r₀ / 2) • tx) = ⟪c, tx⟫ + r₀ / 2 := by
              simp only [L, innerSL_apply_apply, inner_add_right, inner_smul_right,
                real_inner_self_eq_norm_sq, htx_norm, real_inner_comm tx c]
              ring
            have hxc : ⟪x.1, tx⟫ = ⟪c, tx⟫ := by
              linarith [inner_sub_left (𝕜 := ℝ) x.1 c tx, hx_tx0]
            linarith
        obtain ⟨q₀, hq₀⟩ := hex_pos_tx
        obtain ⟨y, _, hadj_xy, hxy_L⟩ := P.exists_adj_gt_of_lt (IsExposed.refl P.carrier)
          x.2.1 (innerSL ℝ tx) ⟨q₀, q₀.2.1, by simpa [real_inner_comm] using hq₀⟩
        have hy_tx_pos : 0 < ⟪polyUnitDir c y, tx⟫ := by
          have hy_pos : 0 < ‖y.1 - c‖ :=
            norm_pos_iff.mpr (sub_ne_zero.mpr (frontier_ne_center hc
              (P.vertex_mem_frontier (by decide) y)))
          have hyc_pos : 0 < ⟪y.1 - c, tx⟫ := by
            simp only [innerSL_apply_apply] at hxy_L
            have hc1 : ⟪tx, x.1⟫ = ⟪x.1, tx⟫ := real_inner_comm _ _
            have hc2 : ⟪tx, y.1⟫ = ⟪y.1, tx⟫ := real_inner_comm _ _
            linarith [inner_sub_left (𝕜 := ℝ) x.1 c tx, inner_sub_left (𝕜 := ℝ) y.1 c tx,
              hx_tx0, hc1, hc2]
          rw [polyUnitDir, real_inner_smul_left]
          exact mul_pos (inv_pos.mpr hy_pos) hyc_pos
        set γ := edgeCentralAngle c x.1 y.1
        have hγ_Ioo : γ ∈ Set.Ioo 0 Real.pi := edgeCentralAngle_mem_Ioo P (by decide) hc hadj_xy
        have hγ_ang : InnerProductGeometry.angle (polyUnitDir c x) (polyUnitDir c y) = γ :=
          polyUnitDir_angle hc x y
        have hy_frame : polyUnitDir c y = Real.cos γ • polyUnitDir c x + Real.sin γ • tx := by
          have hf := euc2_orthonormal_decomp (polyUnitDir_norm hc x) htx_norm hex_tx
            (polyUnitDir c y)
          have hcos : ⟪polyUnitDir c y, polyUnitDir c x⟫ = Real.cos γ := by
            rw [real_inner_comm,
              InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one (polyUnitDir_norm hc x)
                (polyUnitDir_norm hc y),
              hγ_ang]
          have hsq : ⟪polyUnitDir c y, polyUnitDir c x⟫ ^ 2 + ⟪polyUnitDir c y, tx⟫ ^ 2 = 1 := by
            have h1 := congrArg (· ^ 2) (polyUnitDir_norm hc y)
            rw [hf, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              polyUnitDir_norm hc x, htx_norm, mul_one, mul_one, sq_abs, sq_abs,
              real_inner_smul_left, inner_smul_right, hex_tx, one_pow] at h1
            linarith
          have hsin_pos : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ_Ioo.1 hγ_Ioo.2
          have hsin : ⟪polyUnitDir c y, tx⟫ = Real.sin γ := by
            have hss : ⟪polyUnitDir c y, tx⟫ ^ 2 = Real.sin γ ^ 2 := by
              rw [hcos] at hsq
              linarith [Real.sin_sq_add_cos_sq γ]
            exact (sq_eq_sq₀ hy_tx_pos.le hsin_pos.le).mp hss
          rwa [hcos, hsin] at hf
        have hy_eu_n : polyUnitDir c y =
            Real.cos (polyAng c eu x + γ) • eu + Real.sin (polyAng c eu x + γ) • n := by
          rw [hy_frame, udir_decomp hx_n, htx_def, Real.cos_add, Real.sin_add]
          module
        have hsum_le_v : polyAng c eu x + γ ≤ polyAng c eu v := by
          by_contra hgt
          push Not at hgt
          set β := polyAng c eu v - polyAng c eu x
          have hβ_pos : 0 < β := sub_pos.mpr hx_lt
          have hβ_lt_γ : β < γ := by linarith
          have hev_xt' : polyUnitDir c v = Real.cos β • polyUnitDir c x + Real.sin β • tx := by
            have hf := euc2_orthonormal_decomp (polyUnitDir_norm hc x) htx_norm hex_tx
              (polyUnitDir c v)
            have h1 : ⟪polyUnitDir c v, polyUnitDir c x⟫ = Real.cos β := by
              dsimp only [β]
              rw [udir_decomp hev_n_nn, udir_decomp hx_n, inner_add_left, inner_add_right,
                inner_add_right, real_inner_smul_left, real_inner_smul_left,
                real_inner_smul_left, real_inner_smul_left, inner_smul_right, inner_smul_right,
                inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
                real_inner_self_eq_norm_sq, heu_norm, hn_norm, heun, hneu, Real.cos_sub]
              ring
            have h2 : ⟪polyUnitDir c v, tx⟫ = Real.sin β := by
              dsimp only [β]
              rw [udir_decomp hev_n_nn, htx_def, inner_add_left, inner_add_right, inner_add_right,
                real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
                real_inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right,
                inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
                heu_norm, hn_norm, heun, hneu, Real.sin_sub]
              ring
            rwa [h1, h2] at hf
          have hang_xv : InnerProductGeometry.angle (polyUnitDir c x) (polyUnitDir c v) = β := by
            have hinn : ⟪polyUnitDir c x, polyUnitDir c v⟫ = Real.cos β := by
              rw [hev_xt', inner_add_right, inner_smul_right, inner_smul_right,
                real_inner_self_eq_norm_sq, polyUnitDir_norm hc x, hex_tx]
              ring
            rw [InnerProductGeometry.angle, polyUnitDir_norm hc x, polyUnitDir_norm hc v,
              mul_one, div_one, hinn, Real.arccos_cos hβ_pos.le (hβ_lt_γ.le.trans hγ_Ioo.2.le)]
          have hang_vy :
              InnerProductGeometry.angle (polyUnitDir c v) (polyUnitDir c y) = γ - β := by
            have hinn : ⟪polyUnitDir c v, polyUnitDir c y⟫ = Real.cos (γ - β) := by
              rw [hev_xt', hy_frame, inner_add_left, inner_add_right, inner_add_right,
                real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
                real_inner_smul_left, inner_smul_right, inner_smul_right, inner_smul_right,
                inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
                polyUnitDir_norm hc x, htx_norm, hex_tx, htx_x, Real.cos_sub γ β]
              ring
            rw [InnerProductGeometry.angle, polyUnitDir_norm hc v, polyUnitDir_norm hc y,
              mul_one, div_one, hinn, Real.arccos_cos (by linarith) (by linarith [hγ_Ioo.2])]
          let px : Metric.sphere c 1 :=
            ⟨radialProj c 1 x.1, radialProj_mem_sphere (frontier_ne_center hc
              (P.vertex_mem_frontier (by decide) x)) one_pos⟩
          let py : Metric.sphere c 1 :=
            ⟨radialProj c 1 y.1, radialProj_mem_sphere (frontier_ne_center hc
              (P.vertex_mem_frontier (by decide) y)) one_pos⟩
          let pv : Metric.sphere c 1 :=
            ⟨radialProj c 1 v.1, radialProj_mem_sphere (frontier_ne_center hc
              (P.vertex_mem_frontier (by decide) v)) one_pos⟩
          have hsub_u (q : P.Vertex) : radialProj c 1 q.1 - c = polyUnitDir c q := by
            simp [radialProj_sub_center, polyUnitDir, one_div]
          have hv_arc : pv ∈ greatCircleArc c 1 px py := by
            change sphericalDist c 1 px pv + sphericalDist c 1 pv py = sphericalDist c 1 px py
            simp only [sphericalDist, one_mul, px, py, pv, hsub_u]
            rw [hang_xv, hang_vy, hγ_ang]
            ring
          have hv_img : (pv : Euc 2) ∈ Subtype.val '' greatCircleArc c 1 px py := ⟨pv, hv_arc, rfl⟩
          have hedge := radialProj_edge_eq_greatCircleArc P (by decide) hc one_pos hadj_xy
          dsimp only at hedge
          rw [← hedge] at hv_img
          obtain ⟨z, hz_seg, hz_proj⟩ := hv_img
          have hz_fr : z ∈ frontier P.carrier := P.edge_subset_frontier (by decide) hadj_xy hz_seg
          have hzv : z = v.1 := radialProj_injOn_frontier P hc one_pos hz_fr
            (P.vertex_mem_frontier (by decide) v) hz_proj
          have hv_inter : v.1 ∈ P.vertices ∩ segment ℝ x.1 y.1 := ⟨v.2, hzv ▸ hz_seg⟩
          rw [P.vertices_inter_edge hadj_xy] at hv_inter
          rcases hv_inter with hvx | hvy
          · have : x = v := Subtype.ext hvx.symm
            subst this; exact lt_irrefl _ hx_lt
          · have : y = v := Subtype.ext hvy.symm
            subst this
            have : polyAng c eu y = polyAng c eu x + γ := by
              have hinn : ⟪eu, polyUnitDir c y⟫ = Real.cos (polyAng c eu x + γ) := by
                rw [hy_eu_n, inner_add_right, inner_smul_right, inner_smul_right,
                  real_inner_self_eq_norm_sq, heu_norm, heun]
                ring
              rw [polyAng, InnerProductGeometry.angle, heu_norm, polyUnitDir_norm hc y, mul_one,
                div_one, hinn, Real.arccos_cos
                  (by linarith [InnerProductGeometry.angle_nonneg eu (polyUnitDir c x), hγ_Ioo.1])
                  (by linarith [InnerProductGeometry.angle_le_pi eu (polyUnitDir c y)])]
            linarith
        have hy_sum_pi : polyAng c eu x + γ ≤ Real.pi :=
          hsum_le_v.trans (InnerProductGeometry.angle_le_pi _ _)
        have hx_nn : 0 ≤ polyAng c eu x := InnerProductGeometry.angle_nonneg _ _
        have hy_n_nn : 0 ≤ ⟪polyUnitDir c y, n⟫ := by
          rw [hy_eu_n, inner_add_left, real_inner_smul_left, real_inner_smul_left,
            heun, real_inner_self_eq_norm_sq, hn_norm]
          have hs := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hγ_Ioo.1]) hy_sum_pi
          linarith
        have hang_y : polyAng c eu y = polyAng c eu x + γ := by
          have hinn : ⟪eu, polyUnitDir c y⟫ = Real.cos (polyAng c eu x + γ) := by
            rw [hy_eu_n, inner_add_right, inner_smul_right, inner_smul_right,
              real_inner_self_eq_norm_sq, heu_norm, heun]
            ring
          rw [polyAng, InnerProductGeometry.angle, heu_norm, polyUnitDir_norm hc y, mul_one,
            div_one, hinn, Real.arccos_cos (by linarith [hγ_Ioo.1]) hy_sum_pi]
        have hlt_ang : polyAng c eu x < polyAng c eu y := by linarith [hγ_Ioo.1]
        have hssub :
            (Finset.univ.filter fun q : P.Vertex ↦
              0 ≤ ⟪polyUnitDir c q, n⟫ ∧ polyAng c eu y < polyAng c eu q) ⊂
            (Finset.univ.filter fun q : P.Vertex ↦
              0 ≤ ⟪polyUnitDir c q, n⟫ ∧ polyAng c eu x < polyAng c eu q) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun q hq ↦ ?_, fun heq ↦ ?_⟩
          · obtain ⟨_, hqn, hqy⟩ := Finset.mem_filter.mp hq
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, hqn, hlt_ang.trans hqy⟩
          · have hy_mem : y ∈ Finset.univ.filter fun q : P.Vertex ↦
                0 ≤ ⟪polyUnitDir c q, n⟫ ∧ polyAng c eu x < polyAng c eu q :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy_n_nn, hlt_ang⟩
            rw [← heq] at hy_mem
            exact lt_irrefl _ (Finset.mem_filter.mp hy_mem).2.2
        have hrem_lt : remCount y < k := hk ▸ Finset.card_lt_card hssub
        obtain ⟨p_rest, hp_rest⟩ := ih _ hrem_lt y rfl hy_n_nn (hang_y.trans_le hsum_le_v)
        refine ⟨.cons hadj_xy p_rest, ?_⟩
        have hxy_dist : vertexSphericalDist P c R x y = R * γ := rfl
        simp only [sphericalWalkLen, hxy_dist, hp_rest, hang_y]
        ring
  have hu_n_nn : 0 ≤ ⟪polyUnitDir c u, n⟫ := by rw [← heu_def, heun]
  have hang_u : polyAng c eu u = 0 := by
    rw [polyAng, ← heu_def]
    exact InnerProductGeometry.angle_self
      (norm_ne_zero_iff.mp (by rw [heu_norm]; exact one_ne_zero))
  obtain ⟨w, hw⟩ := walk_from (remCount u) u rfl hu_n_nn
    (by rw [hang_u]; exact InnerProductGeometry.angle_nonneg _ _)
  refine (sphericalGraphPathDist_le_walk P c hR.le w).trans_eq ?_
  rw [hw, hang_u, sub_zero, polyAng, heu_def, polyUnitDir_angle hc u v]
  rfl

end OptimalSphereDiscretization

/-! ### 3. Theorem 3 (`thm_LinearHirsch_BS` & `thm_LinearHirsch_BS_curvatureForm`) -/

/-- **Theorem 3 (`thm_LinearHirsch_BS`, `thm:LinearHirsch-BS`, General `1 ≤ N` Form)**:
For every full-dimensional convex `(N + 1)`-polytope `P` with `1 ≤ N`, optimal interior center
`c* = optimalCenter P hN`, optimal radius `ρ₀ = optimalRadius P hN > 0`, maximum projected facet
circumradius `W = optimalFacetCircumradius P hN > 0`, path-to-sphere defect
`η_P = optimalPathDefect P hN ≥ 0`, `δ₀ = optimalDiscretizationScale P hN > 0`, and
`δ = optimalRoughScale P hN = √(2 * ρ₀ * π * δ₀) > 0`:
1. `(optimalPathMMS P hN).support = Set.univ`,
2. `optimalPathMMS P hN` satisfies strong
   `RoughCDs (optimalPathMMS P hN) δ (((N : ℝ) - 1) / ρ₀ ^ 2) N`, and
3. `(P.combDiam : ℝ) ≤ ρ₀ * Real.pi + δ` unconditionally for **all `1 ≤ N`** (handling `2 ≤ N` via
   `thm_Bonciocat_BM` + `lem_comb_vs_met_diam` and `N = 1` via 2D polygon boundary walks on
   `S^1(c*, ρ₀)`). -/
theorem thm_LinearHirsch_BS {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) :
    let ρ₀ := optimalRadius P hN
    let δ := optimalRoughScale P hN
    0 < ρ₀ ∧ 0 < δ ∧
      (optimalPathMMS P hN).support = Set.univ ∧
      RoughCDs (optimalPathMMS P hN) δ (((N : ℝ) - 1) / ρ₀ ^ 2) (N : ℝ) ∧
      (P.combDiam : ℝ) ≤ ρ₀ * Real.pi + δ := by
  dsimp only
  set c_star := optimalCenter P hN
  set ρ₀ := optimalRadius P hN
  have hρ₀ : 0 < ρ₀ := optimalRadius_pos P hN
  set W := optimalFacetCircumradius P hN
  have hW : 0 < W := optimalFacetCircumradius_pos P hN
  set η_P := optimalPathDefect P hN
  have hη : 0 ≤ η_P := optimalPathDefect_nonneg P hN
  set δ_tilde := optimalWeakScale P hN
  set δ₀ := optimalDiscretizationScale P hN
  set δ := optimalRoughScale P hN
  have hδ : 0 < δ := optimalRoughScale_pos P hN
  have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set K := ((N : ℝ) - 1) / ρ₀ ^ 2
  have hK_nn : 0 ≤ K := div_nonneg (by linarith) (sq_nonneg ρ₀)
  have hCD_sph : (SphereMMS N c_star ρ₀ hρ₀).CurvatureDimension K (N : ℝ) :=
    sphere_curvatureDimension hN c_star hρ₀
  -- Step 1: Weak `δ_tilde-CD(K, N)` on `optimalPathMMS P hN` via metric-coupling stability.
  have hcell_dist (u : OptimalPathCarrier P hN)
      {x : RoundSphere N c_star ρ₀} (hx : x ∈ optimalVertexCell P hN u) :
      dist (optimalProjectedVertexNet P hN (Fintype.equivFin P.Vertex u.toVertex)) x ≤ W :=
    (optimalSphereVoronoi P hN).dist_le_radius (Fintype.equivFin P.Vertex u.toVertex) x hx
  have hlift (u v : OptimalPathCarrier P hN)
      (x₁ : RoundSphere N c_star ρ₀) (hx₁ : x₁ ∈ optimalVertexCell P hN u)
      (x₂ : RoundSphere N c_star ρ₀) (hx₂ : x₂ ∈ optimalVertexCell P hN v) :
      dist x₁ x₂ ≤ dist u v + 2 * W := by
    set pu := optimalProjectedVertexNet P hN (Fintype.equivFin P.Vertex u.toVertex)
    set pv := optimalProjectedVertexNet P hN (Fintype.equivFin P.Vertex v.toVertex)
    have h1 : dist x₁ pu ≤ W := by rw [dist_comm]; exact hcell_dist u hx₁
    have h2 : dist pv x₂ ≤ W := hcell_dist v hx₂
    have htri := dist_triangle4 x₁ pu pv x₂
    have hpuv : dist pu pv ≤ dist u v := by
      rw [dist_optimalCenter_pt P hN u v]
      exact vertexSphericalDist_le_sphericalGraphPathDist P (by omega)
        (optimalCenter_mem_interior P hN) hρ₀.le u.toVertex v.toVertex
    linarith
  have hpush (u v : OptimalPathCarrier P hN)
      (x₁ : RoundSphere N c_star ρ₀) (hx₁ : x₁ ∈ optimalVertexCell P hN u)
      (x₂ : RoundSphere N c_star ρ₀) (hx₂ : x₂ ∈ optimalVertexCell P hN v) :
      dist u v ≤ dist x₁ x₂ + (2 * W + η_P) := by
    set pu := optimalProjectedVertexNet P hN (Fintype.equivFin P.Vertex u.toVertex)
    set pv := optimalProjectedVertexNet P hN (Fintype.equivFin P.Vertex v.toVertex)
    have h1 : dist pu x₁ ≤ W := hcell_dist u hx₁
    have h2 : dist x₂ pv ≤ W := by rw [dist_comm]; exact hcell_dist v hx₂
    have htri := dist_triangle4 pu x₁ x₂ pv
    have hpath : dist u v ≤ dist pu pv + η_P := by
      rw [dist_optimalCenter_pt P hN u v]
      exact sphericalGraphPathDist_le_add_optimalPathDefect P hN u.toVertex v.toVertex
    linarith
  have hweak : RoughCD (optimalPathMMS P hN) δ_tilde K (N : ℝ) :=
    roughCD_of_metricCoupling_partition
      (SphereMMS N c_star ρ₀ hρ₀) hN_real hCD_sph
      (optimalVertexCell P hN) (measurableSet_optimalVertexCell P hN)
      (pairwise_disjoint_optimalVertexCell P hN) (iUnion_optimalVertexCell P hN)
      (optimalVertexCell_mass_pos P hN)
      (by positivity : 0 ≤ 2 * W) (by positivity : 0 ≤ 2 * W + η_P)
      (by dsimp [δ_tilde, optimalWeakScale]; linarith)
      hlift hpush
  -- Step 2: Weak-to-strong bridge to `δ-CD^s(K, N)` using `D = ρ₀ * π + η_P`.
  have hD_nn : 0 ≤ ρ₀ * Real.pi + η_P := add_nonneg (mul_nonneg hρ₀.le Real.pi_pos.le) hη
  have hstrong_raw := roughCDs_of_roughCD_of_diam_le hD_nn (optimalWeakScale_pos P hN).le
    hK_nn hN_real (optimalPath_diam_univ_le P hN) hweak
  have hδ_eq : Real.sqrt (2 * (ρ₀ * Real.pi + η_P) * δ_tilde) = δ := by
    dsimp only [δ, optimalRoughScale, δ₀, optimalDiscretizationScale, ρ₀, η_P, δ_tilde]
    congr 1
    have hρ_ne : optimalRadius P hN ≠ 0 := hρ₀.ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hρ_ne, hpi_ne]
  have hstrong : RoughCDs (optimalPathMMS P hN) δ K (N : ℝ) := hδ_eq ▸ hstrong_raw
  -- Step 3: Combinatorial diameter bound `(P.combDiam : ℝ) ≤ ρ₀ * π + δ` for all `1 ≤ N`.
  have hcomb_le_path : (P.combDiam : ℝ) ≤
      Metric.diam (Set.univ : Set (OptimalPathCarrier P hN)) :=
    combDiam_le_optimalSphericalPathDiam P hN
  refine ⟨hρ₀, hδ, optimalPathMMS_support_eq_univ P hN, hstrong, ?_⟩
  rcases eq_or_lt_of_le hN with rfl | hN2
  · -- `N = 1` (convex polygon `P ⊂ ℝ^2`): `d_path = d_S ≤ ρ₀ * π ≤ ρ₀ * π + δ`.
    have hdiam_le : Metric.diam (Set.univ : Set (OptimalPathCarrier P (le_refl 1))) ≤
        ρ₀ * Real.pi := by
      refine Metric.diam_le_of_forall_dist_le (mul_nonneg hρ₀.le Real.pi_pos.le) fun u _ v _ ↦ ?_
      change sphericalGraphPathDist P c_star ρ₀ u.toVertex v.toVertex ≤ ρ₀ * Real.pi
      rw [polygon_sphericalGraphPathDist_eq_vertexSphericalDist P
        (optimalCenter_mem_interior P (le_refl 1)) hρ₀ u.toVertex v.toVertex,
        vertexSphericalDist_eq_sphericalDist P (by decide)
          (optimalCenter_mem_interior P (le_refl 1)) hρ₀ u.toVertex v.toVertex]
      exact sphericalDist_le_mul_pi hρ₀.le _ _
    exact (hcomb_le_path.trans hdiam_le).trans (by linarith)
  · -- `2 ≤ N`: `0 < K = (N - 1) / ρ₀ ^ 2`, apply `thm_Bonciocat_BM`.
    have hN2_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    have hK_pos : 0 < K := div_pos (by linarith) (pow_pos hρ₀ 2)
    have hbm := thm_Bonciocat_BM (optimalPathMMS P hN) hδ hK_pos hN_real hstrong
    rw [optimalPathMMS_support_eq_univ P hN] at hbm
    have hrad : Real.sqrt (((N : ℝ) - 1) / K) = ρ₀ := by
      have hnum_ne : (N : ℝ) - 1 ≠ 0 := by linarith
      have hρ_ne : ρ₀ ≠ 0 := hρ₀.ne'
      have hsq : ((N : ℝ) - 1) / K = ρ₀ ^ 2 := by
        dsimp only [K]
        field_simp [hnum_ne, hρ_ne]
      rw [hsq, Real.sqrt_sq hρ₀.le]
    rw [hrad] at hbm
    exact hcomb_le_path.trans hbm

/-- **Theorem 3 — Strictly Positive Curvature Form (`thm_LinearHirsch_BS_curvatureForm`,
guarded by `2 ≤ N`)**:
When `2 ≤ N`, the auxiliary sphere $S^N(c^*, \rho_0)$ has strictly positive synthetic Ricci
curvature `K := ((N : ℝ) - 1) / ρ₀ ^ 2 > 0` (avoiding division by `0` at `N = 1`, where
`(1 - 1) / ρ₀ ^ 2 = 0`), and substituting `ρ₀ = √((N - 1) / K)` into `thm_LinearHirsch_BS` yields
`(P.combDiam : ℝ) ≤ √((N - 1) / K) * π + √(2 * π * δ₀) * ((N - 1) / K) ^ (1 / 4 : ℝ)`. -/
theorem thm_LinearHirsch_BS_curvatureForm {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 2 ≤ N) :
    let hN1 : 1 ≤ N := by omega
    let ρ₀ := optimalRadius P hN1
    let δ₀ := optimalDiscretizationScale P hN1
    let K := ((N : ℝ) - 1) / ρ₀ ^ 2
    0 < K ∧ 0 < δ₀ ∧
      RoughCDs (optimalPathMMS P hN1) (optimalRoughScale P hN1) K (N : ℝ) ∧
      (P.combDiam : ℝ) ≤
        Real.sqrt (((N : ℝ) - 1) / K) * Real.pi +
          Real.sqrt (2 * Real.pi * δ₀) * (((N : ℝ) - 1) / K) ^ (1 / 4 : ℝ) := by
  dsimp only
  have hN1 : 1 ≤ N := by omega
  set ρ₀ := optimalRadius P hN1
  set δ₀ := optimalDiscretizationScale P hN1
  set K := ((N : ℝ) - 1) / ρ₀ ^ 2
  obtain ⟨hρ₀, _, _, hCDs, hbd⟩ := thm_LinearHirsch_BS P hN1
  have hN2_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hnum_pos : 0 < (N : ℝ) - 1 := by linarith
  have hK_pos : 0 < K := div_pos hnum_pos (pow_pos hρ₀ 2)
  have hδ₀_pos : 0 < δ₀ := optimalDiscretizationScale_pos P hN1
  have hquot : ((N : ℝ) - 1) / K = ρ₀ ^ 2 := by
    dsimp only [K]
    have h1 : (N : ℝ) - 1 ≠ 0 := hnum_pos.ne'
    have h2 : ρ₀ ≠ 0 := hρ₀.ne'
    field_simp [h1, h2]
  have hsqrt_ρ : Real.sqrt (((N : ℝ) - 1) / K) = ρ₀ := by
    rw [hquot, Real.sqrt_sq hρ₀.le]
  have hfourth : (((N : ℝ) - 1) / K) ^ (1 / 4 : ℝ) = Real.sqrt ρ₀ := by
    rw [hquot, ← Real.rpow_natCast ρ₀ 2, ← Real.rpow_mul hρ₀.le,
      show (2 : ℕ) * (1 / 4 : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have hδ_eq : optimalRoughScale P hN1 =
      Real.sqrt (2 * Real.pi * δ₀) * (((N : ℝ) - 1) / K) ^ (1 / 4 : ℝ) := by
    rw [hfourth]
    dsimp only [optimalRoughScale]
    rw [← Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi * δ₀)]
    congr 1
    ring
  refine ⟨hK_pos, hδ₀_pos, hCDs, ?_⟩
  rw [hsqrt_ρ, ← hδ_eq]
  exact hbd

/-! ### 4. Parametric Hypercube `[-1, 1]^d` and Remark 11 (`rem_cube_sphericalDiam_lt_combDiam`) -/

section HypercubeAndRemarks

/-- Sign-vector corner `(±1, ..., ±1) ∈ Euc d` indexed by `σ : Fin d → Bool`. -/
def cubeCorner {d : ℕ} (σ : Fin d → Bool) : Euc d :=
  WithLp.toLp 2 (fun i : Fin d ↦ if σ i then (1 : ℝ) else (-1 : ℝ))

@[simp]
theorem cubeCorner_apply {d : ℕ} (σ : Fin d → Bool) (i : Fin d) :
    cubeCorner σ i = if σ i then (1 : ℝ) else (-1 : ℝ) :=
  rfl

theorem injective_cubeCorner (d : ℕ) : Function.Injective (cubeCorner (d := d)) := by
  intro σ₁ σ₂ h
  ext i
  have hi := congrArg (· i) h
  simp only [cubeCorner_apply] at hi
  cases h₁ : σ₁ i <;> cases h₂ : σ₂ i <;> simp_all <;> norm_num at hi

/-- Finite spanning corner set `{±1}^d` in `Euc d`. -/
def cubePts (d : ℕ) : Finset (Euc d) :=
  Finset.univ.image cubeCorner

private theorem sum_prod_bool : ∀ (m : ℕ) (g : Fin m → Bool → ℝ),
    (∑ σ : Fin m → Bool, ∏ i : Fin m, g i (σ i)) =
      ∏ i : Fin m, (g i true + g i false)
  | 0, _ => by simp
  | m + 1, g => by
    let e : (Bool × (Fin m → Bool)) ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun σ ↦ (σ 0, Fin.tail σ)
        left_inv := fun ⟨b, τ⟩ ↦ by ext <;> simp
        right_inv := fun σ ↦ Fin.cons_self_tail σ }
    rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [← Finset.mul_sum, ← Finset.mul_sum, sum_prod_bool m fun i b ↦ g i.succ b]
    ring

/-- Exact coordinate description `convexHull ℝ (cubePts d) = [-1, 1]^d`. -/
theorem convexHull_cubePts_eq (d : ℕ) :
    convexHull ℝ (cubePts d : Set (Euc d)) =
      {x : Euc d | ∀ i : Fin d, x i ∈ Set.Icc (-1) 1} := by
  apply Subset.antisymm
  · refine convexHull_min ?_ ?_
    · intro z hz i
      rw [cubePts, Finset.coe_image, Finset.coe_univ, Set.image_univ] at hz
      obtain ⟨σ, rfl⟩ := hz
      simp only [cubeCorner_apply]
      split_ifs <;> constructor <;> norm_num
    · intro x hx y hy a b ha hb hab i
      change a * x i + b * y i ∈ Set.Icc (-1) 1
      exact (convex_Icc (-1 : ℝ) 1) (hx i) (hy i) ha hb hab
  · intro x hx
    let w (σ : Fin d → Bool) : ℝ :=
      ∏ i : Fin d, (if σ i then (1 + x i) / 2 else (1 - x i) / 2)
    have hw_nn (σ : Fin d → Bool) : 0 ≤ w σ := by
      refine Finset.prod_nonneg fun i _ ↦ ?_
      split_ifs <;> linarith [(hx i).1, (hx i).2]
    have hw_sum : ∑ σ : Fin d → Bool, w σ = 1 := by
      dsimp only [w]
      rw [sum_prod_bool d (fun i (b : Bool) ↦ if b then (1 + x i) / 2 else (1 - x i) / 2)]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      simp
      ring
    have hx_eq : ∑ σ : Fin d → Bool, w σ • cubeCorner σ = x := by
      ext j
      have hsum_apply (s : Finset (Fin d → Bool)) (F : (Fin d → Bool) → Euc d) :
          (∑ σ ∈ s, F σ) j = ∑ σ ∈ s, F σ j := by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert _ _ hni ih => simp [Finset.sum_insert hni, ih]
      rw [hsum_apply]
      simp only [PiLp.smul_apply, smul_eq_mul]
      have hterm (σ : Fin d → Bool) :
          w σ * cubeCorner σ j =
            ∏ i : Fin d, (if i = j then
              (if σ i then (1 + x i) / 2 else -((1 - x i) / 2))
            else (if σ i then (1 + x i) / 2 else (1 - x i) / 2)) := by
        dsimp only [w]
        rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
          ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
        have hrest : (∏ i ∈ Finset.univ.erase j,
            (if σ i then (1 + x i) / 2 else (1 - x i) / 2)) =
          ∏ i ∈ Finset.univ.erase j,
            (if i = j then (if σ i then (1 + x i) / 2 else -((1 - x i) / 2))
            else (if σ i then (1 + x i) / 2 else (1 - x i) / 2)) :=
          Finset.prod_congr rfl fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
        rw [hrest, mul_assoc]
        congr 1
        cases hσ : σ j <;> simp [cubeCorner_apply, hσ]
      simp_rw [hterm]
      rw [sum_prod_bool d (fun i (b : Bool) ↦
        if i = j then (if b then (1 + x i) / 2 else -((1 - x i) / 2))
        else (if b then (1 + x i) / 2 else (1 - x i) / 2)),
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hrest1 : (∏ i ∈ Finset.univ.erase j,
          ((if i = j then (1 + x i) / 2 else (1 + x i) / 2) +
            if i = j then -((1 - x i) / 2) else (1 - x i) / 2)) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]; ring
      rw [hrest1, one_mul]
      ring
    rw [← hx_eq, ← Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
    exact Finset.centerMass_mem_convexHull Finset.univ (fun σ _ ↦ hw_nn σ) (by linarith)
      fun σ _ ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem cubeCorner (Finset.mem_univ σ))

theorem zero_mem_interior_cubeSet (d : ℕ) :
    (0 : Euc d) ∈ interior {x : Euc d | ∀ i : Fin d, x i ∈ Set.Icc (-1) 1} := by
  refine mem_interior_iff_mem_nhds.mpr
    (Metric.mem_nhds_iff.mpr ⟨1 / 2, by norm_num, fun z hz i ↦ ?_⟩)
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hzi : |z i| < 1 / 2 := (PiLp.norm_apply_le z i).trans_lt hz
  obtain ⟨h1, h2⟩ := abs_lt.mp hzi
  exact ⟨by linarith, by linarith⟩

/-- **Parametric $d$-Hypercube (`Hypercube d hd`)**: the standard full-dimensional hypercube
$[-1, 1]^d \subset \mathbb{R}^d$ (`1 ≤ d`). -/
def Hypercube (d : ℕ) (_hd : 1 ≤ d) : ConvexPolytope d where
  carrier := {x : Euc d | ∀ i : Fin d, x i ∈ Set.Icc (-1) 1}
  pts := cubePts d
  carrier_eq_convexHull := (convexHull_cubePts_eq d).symm
  interior_nonempty := ⟨0, zero_mem_interior_cubeSet d⟩

/-- The origin `0` lies strictly in the interior of `Hypercube d hd`. -/
theorem hypercube_zero_mem_interior (d : ℕ) (hd : 1 ≤ d) :
    (0 : Euc d) ∈ interior (Hypercube d hd).carrier :=
  zero_mem_interior_cubeSet d

/-- Every corner `cubeCorner σ` is an exposed singleton face (hence extreme vertex) of
`Hypercube d hd`. -/
theorem isExposed_cubeCorner (d : ℕ) (hd : 1 ≤ d) (σ : Fin d → Bool) :
    IsExposed ℝ (Hypercube d hd).carrier {cubeCorner σ} := by
  intro _
  refine ⟨innerSL ℝ (cubeCorner σ), ?_⟩
  ext x
  simp only [Set.mem_singleton_iff, innerSL_apply_apply, Set.mem_ofPred_eq]
  constructor
  · rintro rfl
    refine ⟨fun i ↦ by simp only [cubeCorner_apply]; split_ifs <;> constructor <;> norm_num,
      fun z hz ↦ ?_⟩
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [RCLike.inner_apply, RCLike.conj_to_real, cubeCorner_apply]
    split_ifs <;> linarith [(hz i).1, (hz i).2]
  · rintro ⟨hx, hmax⟩
    have hc_mem : cubeCorner σ ∈ (Hypercube d hd).carrier := fun i ↦ by
      simp only [cubeCorner_apply]; split_ifs <;> constructor <;> norm_num
    have hge := hmax (cubeCorner σ) hc_mem
    rw [PiLp.inner_apply, PiLp.inner_apply] at hge
    have hterm_le (i : Fin d) :
        cubeCorner σ i * x i ≤ cubeCorner σ i * cubeCorner σ i := by
      simp only [cubeCorner_apply]
      split_ifs <;> linarith [(hx i).1, (hx i).2]
    have hall_eq : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        cubeCorner σ i * x i = cubeCorner σ i * cubeCorner σ i := by
      by_contra hnot
      push Not at hnot
      obtain ⟨j, hj, hne⟩ := hnot
      have hlt : ∑ i : Fin d, cubeCorner σ i * x i <
          ∑ i : Fin d, cubeCorner σ i * cubeCorner σ i :=
        Finset.sum_lt_sum (fun i _ ↦ hterm_le i)
          ⟨j, hj, lt_of_le_of_ne (hterm_le j) hne⟩
      simp only [RCLike.inner_apply, RCLike.conj_to_real, mul_comm (x _)] at hge
      linarith
    ext i
    have hi := hall_eq i (Finset.mem_univ i)
    simp only [cubeCorner_apply] at hi ⊢
    split_ifs at hi ⊢ <;> linarith

/-- Exact vertex set `(Hypercube d hd).vertices = Set.range cubeCorner`. -/
theorem hypercube_vertices_eq_range (d : ℕ) (hd : 1 ≤ d) :
    (Hypercube d hd).vertices = Set.range (cubeCorner (d := d)) := by
  apply Subset.antisymm
  · intro x hx
    have hsub : (Hypercube d hd).vertices ⊆ (cubePts d : Set (Euc d)) := by
      rw [ConvexPolytope.vertices, (Hypercube d hd).carrier_eq_convexHull]
      exact extremePoints_convexHull_subset
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp (hsub hx)
    exact ⟨σ, rfl⟩
  · rintro _ ⟨σ, rfl⟩
    exact isExtreme_singleton.mp (isExposed_cubeCorner d hd σ).isExtreme

/-- Canonical bijection `(Fin d → Bool) ≃ (Hypercube d hd).Vertex`. -/
def cubeVertexEquiv (d : ℕ) (hd : 1 ≤ d) : (Fin d → Bool) ≃ (Hypercube d hd).Vertex :=
  Equiv.ofBijective
    (fun σ ↦ ⟨cubeCorner σ,
      isExtreme_singleton.mp (isExposed_cubeCorner d hd σ).isExtreme⟩)
    ⟨fun _ _ h ↦ injective_cubeCorner d (congrArg Subtype.val h),
     fun v ↦ by
       have hv : v.1 ∈ Set.range (cubeCorner (d := d)) :=
         hypercube_vertices_eq_range d hd ▸ v.2
       obtain ⟨σ, hσ⟩ := hv
       exact ⟨σ, Subtype.ext hσ⟩⟩

@[simp]
theorem coe_cubeVertexEquiv (d : ℕ) (hd : 1 ≤ d) (σ : Fin d → Bool) :
    (cubeVertexEquiv d hd σ : Euc d) = cubeCorner σ :=
  rfl

/-- `Hypercube d hd` has `2 ^ d` vertices. -/
theorem hypercube_card_vertex (d : ℕ) (hd : 1 ≤ d) :
    Fintype.card (Hypercube d hd).Vertex = 2 ^ d := by
  rw [← Fintype.card_congr (cubeVertexEquiv d hd)]
  simp

/-- Differing coordinate set between two sign vectors `σ₁, σ₂ : Fin d → Bool`. -/
def boolDiffFinset {d : ℕ} (σ₁ σ₂ : Fin d → Bool) : Finset (Fin d) :=
  Finset.univ.filter fun i : Fin d ↦ σ₁ i ≠ σ₂ i

/-- Two corners of `Hypercube d hd` are adjacent in `oneSkeleton` iff they differ in exactly one
coordinate (`(boolDiffFinset σ₁ σ₂).card = 1`). -/
theorem hypercube_adj_iff_card_diff_eq_one (d : ℕ) (hd : 1 ≤ d) (σ₁ σ₂ : Fin d → Bool) :
    (Hypercube d hd).oneSkeleton.Adj (cubeVertexEquiv d hd σ₁) (cubeVertexEquiv d hd σ₂) ↔
      (boolDiffFinset σ₁ σ₂).card = 1 := by
  constructor
  · intro hadj
    have hne_σ : σ₁ ≠ σ₂ := fun h ↦ hadj.1 (congrArg (cubeVertexEquiv d hd) h)
    have hpos : 0 < (boolDiffFinset σ₁ σ₂).card := by
      rw [Finset.card_pos]
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hne_σ
      ext i
      by_contra hi
      have : i ∈ boolDiffFinset σ₁ σ₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hemp] at this
      exact Finset.notMem_empty i this
    by_contra hne1
    have hge2 : 2 ≤ (boolDiffFinset σ₁ σ₂).card := by omega
    obtain ⟨i₁, hi₁, i₂, hi₂, hi₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 <
      (boolDiffFinset σ₁ σ₂).card)
    have hdiff₁ : σ₁ i₁ ≠ σ₂ i₁ := (Finset.mem_filter.mp hi₁).2
    have hdiff₂ : σ₁ i₂ ≠ σ₂ i₂ := (Finset.mem_filter.mp hi₂).2
    let τ₁ : Fin d → Bool := Function.update σ₁ i₁ (σ₂ i₁)
    let τ₂ : Fin d → Bool := fun i ↦ if i = i₁ then σ₁ i₁ else σ₂ i
    let m : Euc d := (1 / 2 : ℝ) • cubeCorner σ₁ + (1 / 2 : ℝ) • cubeCorner σ₂
    have hm_seg : m ∈ segment ℝ (cubeVertexEquiv d hd σ₁).1 (cubeVertexEquiv d hd σ₂).1 :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have hm_open : m ∈ openSegment ℝ (cubeCorner τ₁) (cubeCorner τ₂) := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext i
      change (1 / 2 : ℝ) * cubeCorner τ₁ i + (1 / 2 : ℝ) * cubeCorner τ₂ i =
        (1 / 2 : ℝ) * cubeCorner σ₁ i + (1 / 2 : ℝ) * cubeCorner σ₂ i
      by_cases hi : i = i₁
      · subst i
        simp only [τ₁, τ₂, cubeCorner_apply, Function.update_self, ↓reduceIte]
        ring
      · simp [τ₁, τ₂, hi]
    have hτ₁_P : cubeCorner τ₁ ∈ (Hypercube d hd).carrier :=
      (cubeVertexEquiv d hd τ₁).2.1
    have hτ₂_P : cubeCorner τ₂ ∈ (Hypercube d hd).carrier :=
      (cubeVertexEquiv d hd τ₂).2.1
    have hτ₁_seg : cubeCorner τ₁ ∈
        segment ℝ (cubeVertexEquiv d hd σ₁).1 (cubeVertexEquiv d hd σ₂).1 :=
      hadj.2.isExtreme.left_mem_of_mem_openSegment hτ₁_P hτ₂_P hm_seg hm_open
    have hτ₁_inter : cubeCorner τ₁ ∈ (Hypercube d hd).vertices ∩
        segment ℝ (cubeVertexEquiv d hd σ₁).1 (cubeVertexEquiv d hd σ₂).1 :=
      ⟨(cubeVertexEquiv d hd τ₁).2, hτ₁_seg⟩
    rw [(Hypercube d hd).vertices_inter_edge hadj] at hτ₁_inter
    rcases hτ₁_inter with h1 | h2
    · have hτ₁_eq : τ₁ = σ₁ := injective_cubeCorner d h1
      have := congrArg (· i₁) hτ₁_eq
      simp only [τ₁, Function.update_self] at this
      exact hdiff₁ this.symm
    · have hτ₁_eq : τ₁ = σ₂ := injective_cubeCorner d h2
      have := congrArg (· i₂) hτ₁_eq
      simp only [τ₁, Function.update_of_ne hi₁₂.symm] at this
      exact hdiff₂ this
  · intro hcard1
    obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hcard1
    have hi₀_mem : i₀ ∈ boolDiffFinset σ₁ σ₂ := hi₀_eq ▸ Finset.mem_singleton_self i₀
    have hdiff₀ : σ₁ i₀ ≠ σ₂ i₀ := (Finset.mem_filter.mp hi₀_mem).2
    have hsame (i : Fin d) (hi : i ≠ i₀) : σ₁ i = σ₂ i := by
      by_contra hne
      have hm : i ∈ boolDiffFinset σ₁ σ₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hi₀_eq] at hm
      exact hi (Finset.mem_singleton.mp hm)
    refine ⟨fun heq ↦ hdiff₀ (congrArg (· i₀) ((cubeVertexEquiv d hd).injective heq)), ?_⟩
    intro _
    let w : Euc d := WithLp.toLp 2 fun i : Fin d ↦ if i = i₀ then 0 else cubeCorner σ₁ i
    refine ⟨innerSL ℝ w, ?_⟩
    ext x
    simp only [innerSL_apply_apply, Set.mem_ofPred_eq, coe_cubeVertexEquiv]
    constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      refine ⟨(Hypercube d hd).convex (cubeVertexEquiv d hd σ₁).2.1
        (cubeVertexEquiv d hd σ₂).2.1 ha hb hab, fun z hz ↦ ?_⟩
      rw [PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [RCLike.inner_apply, RCLike.conj_to_real, w]
      by_cases hi : i = i₀
      · subst hi; simp
      · simp only [hi, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          hsame i hi, ← add_mul, hab, one_mul, cubeCorner_apply]
        split_ifs <;> linarith [(hz i).1, (hz i).2]
    · rintro ⟨hx, hmax⟩
      have hge := hmax (cubeCorner σ₁) (cubeVertexEquiv d hd σ₁).2.1
      rw [PiLp.inner_apply, PiLp.inner_apply] at hge
      have hterm_le (i : Fin d) :
          (if i = i₀ then (0 : ℝ) else cubeCorner σ₁ i) * x i ≤
            (if i = i₀ then (0 : ℝ) else cubeCorner σ₁ i) * cubeCorner σ₁ i := by
        by_cases hi : i = i₀
        · simp [hi]
        · simp only [hi, ↓reduceIte, cubeCorner_apply]
          split_ifs <;> linarith [(hx i).1, (hx i).2]
      have hall_eq : ∀ i : Fin d, i ≠ i₀ → x i = cubeCorner σ₁ i := by
        intro j hj
        by_contra hne
        have hstrict_j : (if j = i₀ then (0 : ℝ) else cubeCorner σ₁ j) * x j <
            (if j = i₀ then (0 : ℝ) else cubeCorner σ₁ j) * cubeCorner σ₁ j := by
          simp only [hj, ↓reduceIte, cubeCorner_apply] at hne ⊢
          split_ifs at hne ⊢
          · exact lt_of_le_of_ne (by linarith [(hx j).2]) (fun h ↦ hne (by linarith))
          · exact lt_of_le_of_ne (by linarith [(hx j).1]) (fun h ↦ hne (by linarith))
        have hlt : ∑ i : Fin d, (if i = i₀ then (0 : ℝ) else cubeCorner σ₁ i) * x i <
            ∑ i : Fin d, (if i = i₀ then (0 : ℝ) else cubeCorner σ₁ i) * cubeCorner σ₁ i :=
          Finset.sum_lt_sum (fun i _ ↦ hterm_le i) ⟨j, Finset.mem_univ j, hstrict_j⟩
        simp only [w, RCLike.inner_apply, RCLike.conj_to_real, mul_comm (x _),
          mul_comm (cubeCorner σ₁ _)] at hge
        linarith
      -- Express `x` along the `[cubeCorner σ₁, cubeCorner σ₂]` coordinate `i₀`.
      let t : ℝ := if σ₁ i₀ then (1 - x i₀) / 2 else (1 + x i₀) / 2
      have ht0 : 0 ≤ t := by
        dsimp only [t]; split_ifs <;> linarith [(hx i₀).1, (hx i₀).2]
      have ht1 : 0 ≤ 1 - t := by
        dsimp only [t]; split_ifs <;> linarith [(hx i₀).1, (hx i₀).2]
      refine ⟨1 - t, t, ht1, ht0, sub_add_cancel 1 t, ?_⟩
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      by_cases hi : i = i₀
      · subst i
        dsimp only [t, cubeCorner_apply]
        cases h₁ : σ₁ i₀ <;> cases h₂ : σ₂ i₀
        · exact (hdiff₀ (h₁.trans h₂.symm)).elim
        · simp only [Bool.false_eq_true, ↓reduceIte]; ring
        · simp only [↓reduceIte, Bool.false_eq_true]; ring
        · exact (hdiff₀ (h₁.trans h₂.symm)).elim
      · rw [hall_eq i hi]
        simp only [cubeCorner_apply, ← hsame i hi]
        ring

private theorem boolDiffFinset_triangle {d : ℕ} (σ₁ σ₂ σ₃ : Fin d → Bool) :
    (boolDiffFinset σ₁ σ₃).card ≤
      (boolDiffFinset σ₁ σ₂).card + (boolDiffFinset σ₂ σ₃).card := by
  have hsub : boolDiffFinset σ₁ σ₃ ⊆ boolDiffFinset σ₁ σ₂ ∪ boolDiffFinset σ₂ σ₃ := by
    intro i hi
    simp only [boolDiffFinset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hi ⊢
    by_contra hnot
    push Not at hnot
    exact hi (hnot.1.trans hnot.2)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Shortest-path distance in `(Hypercube d hd).oneSkeleton` equals Hamming distance. -/
theorem hypercube_dist_eq_card_diff (d : ℕ) (hd : 1 ≤ d) (σ₁ σ₂ : Fin d → Bool) :
    (Hypercube d hd).oneSkeleton.dist
      (cubeVertexEquiv d hd σ₁) (cubeVertexEquiv d hd σ₂) =
        (boolDiffFinset σ₁ σ₂).card := by
  apply le_antisymm
  · -- Upper bound by induction on `(boolDiffFinset σ₁ σ₂).card`.
    suffices hrec : ∀ (k : ℕ) (a b : Fin d → Bool), (boolDiffFinset a b).card = k →
        (Hypercube d hd).oneSkeleton.dist
          (cubeVertexEquiv d hd a) (cubeVertexEquiv d hd b) ≤ k from
      hrec _ σ₁ σ₂ rfl
    intro k
    induction k with
    | zero =>
      intro a b hk
      have hab : a = b := by
        ext i
        by_contra hne
        have hm : i ∈ boolDiffFinset a b := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        rw [Finset.card_eq_zero.mp hk] at hm
        exact Finset.notMem_empty i hm
      subst hab
      simp
    | succ k ih =>
      intro a b hk
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < (boolDiffFinset a b).card)
      have hdiff₀ : a i₀ ≠ b i₀ := (Finset.mem_filter.mp hi₀).2
      let a' : Fin d → Bool := Function.update a i₀ (b i₀)
      have hcard_aa' : (boolDiffFinset a a').card = 1 := by
        have heq : boolDiffFinset a a' = {i₀} := by
          ext i
          simp only [boolDiffFinset, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          by_cases hi : i = i₀
          · subst hi; simp [a', hdiff₀]
          · simp [a', hi]
        rw [heq, Finset.card_singleton]
      have hadj : (Hypercube d hd).oneSkeleton.Adj
          (cubeVertexEquiv d hd a) (cubeVertexEquiv d hd a') :=
        (hypercube_adj_iff_card_diff_eq_one d hd a a').mpr hcard_aa'
      have herase : boolDiffFinset a' b = (boolDiffFinset a b).erase i₀ := by
        ext i
        simp only [boolDiffFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase]
        by_cases hi : i = i₀
        · subst hi; simp [a']
        · simp [a', hi]
      have hcard_a'b : (boolDiffFinset a' b).card = k := by
        have h1 : (boolDiffFinset a' b).card + 1 = (boolDiffFinset a b).card := by
          rw [herase]
          exact Finset.card_erase_add_one hi₀
        omega
      calc (Hypercube d hd).oneSkeleton.dist
            (cubeVertexEquiv d hd a) (cubeVertexEquiv d hd b)
          ≤ (Hypercube d hd).oneSkeleton.dist
              (cubeVertexEquiv d hd a) (cubeVertexEquiv d hd a') +
            (Hypercube d hd).oneSkeleton.dist
              (cubeVertexEquiv d hd a') (cubeVertexEquiv d hd b) :=
            (Hypercube d hd).oneSkeleton_connected.dist_triangle
        _ ≤ 1 + k := add_le_add (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le (ih a' b hcard_a'b)
        _ = k + 1 := Nat.add_comm 1 k
  · -- Lower bound along any shortest walk.
    obtain ⟨w, hw⟩ := (Hypercube d hd).oneSkeleton_connected.exists_walk_length_eq_dist
      (cubeVertexEquiv d hd σ₁) (cubeVertexEquiv d hd σ₂)
    rw [← hw]
    have hwalk : ∀ {u v : (Hypercube d hd).Vertex}
        (p : (Hypercube d hd).oneSkeleton.Walk u v),
        (boolDiffFinset ((cubeVertexEquiv d hd).symm u)
          ((cubeVertexEquiv d hd).symm v)).card ≤ p.length := by
      intro u v p
      induction p with
      | nil => simp [boolDiffFinset]
      | @cons a b q hadj p' ih =>
        have hadj' : (Hypercube d hd).oneSkeleton.Adj
            (cubeVertexEquiv d hd ((cubeVertexEquiv d hd).symm a))
            (cubeVertexEquiv d hd ((cubeVertexEquiv d hd).symm b)) := by
          simpa using hadj
        have h1 := (hypercube_adj_iff_card_diff_eq_one d hd _ _).mp hadj'
        calc (boolDiffFinset ((cubeVertexEquiv d hd).symm a)
              ((cubeVertexEquiv d hd).symm q)).card
            ≤ (boolDiffFinset ((cubeVertexEquiv d hd).symm a)
                ((cubeVertexEquiv d hd).symm b)).card +
              (boolDiffFinset ((cubeVertexEquiv d hd).symm b)
                ((cubeVertexEquiv d hd).symm q)).card := boolDiffFinset_triangle _ _ _
          _ ≤ 1 + p'.length := by omega
          _ = (SimpleGraph.Walk.cons hadj p').length := by simp [Nat.add_comm]
    simpa using hwalk w

/-- Exact combinatorial diameter `(Hypercube d hd).combDiam = d`. -/
theorem hypercube_combDiam (d : ℕ) (hd : 1 ≤ d) :
    (Hypercube d hd).combDiam = d := by
  have hediam : (Hypercube d hd).oneSkeleton.ediam ≠ ⊤ :=
    SimpleGraph.connected_iff_ediam_ne_top.mp (Hypercube d hd).oneSkeleton_connected
  apply le_antisymm
  · obtain ⟨u, v, huv⟩ := (Hypercube d hd).oneSkeleton.exists_dist_eq_diam
    rw [ConvexPolytope.combDiam, ← huv]
    have heq := hypercube_dist_eq_card_diff d hd
      ((cubeVertexEquiv d hd).symm u) ((cubeVertexEquiv d hd).symm v)
    simp only [Equiv.apply_symm_apply] at heq
    rw [heq]
    exact (Finset.card_le_univ _).trans (by simp)
  · let σ₀ : Fin d → Bool := fun _ ↦ false
    let σ₁ : Fin d → Bool := fun _ ↦ true
    have hcard_d : (boolDiffFinset σ₀ σ₁).card = d := by
      have huniv : boolDiffFinset σ₀ σ₁ = Finset.univ := by
        ext i; simp [boolDiffFinset, σ₀, σ₁]
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    calc d = (boolDiffFinset σ₀ σ₁).card := hcard_d.symm
      _ = (Hypercube d hd).oneSkeleton.dist
            (cubeVertexEquiv d hd σ₀) (cubeVertexEquiv d hd σ₁) :=
          (hypercube_dist_eq_card_diff d hd σ₀ σ₁).symm
      _ ≤ (Hypercube d hd).combDiam := SimpleGraph.dist_le_diam hediam

/-- Standard $3$-cube $P = [-1, 1]^3 \subset \mathbb{R}^3$. -/
abbrev Cube3 : ConvexPolytope 3 :=
  Hypercube 3 (by decide)

/-- Normalization radius `cubeZeroRadius := (arccos(1/3))⁻¹ > 0` of `Cube3` centered at `0`. -/
def cubeZeroRadius : ℝ :=
  (Real.arccos (1 / 3))⁻¹

theorem arccos_one_third_pos : 0 < Real.arccos (1 / 3) := by
  have hlt : Real.cos (Real.arccos (1 / 3)) < Real.cos 0 := by
    rw [Real.cos_arccos (by norm_num) (by norm_num), Real.cos_zero]
    norm_num
  by_contra hle
  push Not at hle
  have heq : Real.arccos (1 / 3) = 0 :=
    le_antisymm hle (Real.arccos_nonneg (1 / 3))
  rw [heq] at hlt
  exact lt_irrefl _ hlt

theorem cubeZeroRadius_pos : 0 < cubeZeroRadius :=
  inv_pos.mpr arccos_one_third_pos

/-- Projected vertex net of `Cube3` on `RoundSphere 2 0 cubeZeroRadius`. -/
abbrev cube3ProjectedCarrier : Type :=
  ↥(Set.range ((projectedVertexEmbedding (N := 2) Cube3
    (hypercube_zero_mem_interior 3 (by decide)) cubeZeroRadius_pos).trans
      (RoundSphere.equivSphere 2 0 cubeZeroRadius).symm.toEmbedding))

instance instBoundedSpaceCube3ProjectedCarrier : BoundedSpace cube3ProjectedCarrier :=
  ⟨Set.finite_univ.isBounded⟩

/-- **Remark 11 (`rem_cube_sphericalDiam_lt_combDiam`, `rem:path-vs-spherical-metric`)**:
On the standard $3$-cube `Cube3 = [-1, 1]^3` centered at `c = 0 ∈ interior Cube3.carrier`:
1. Every edge subtends central angle `θ₀(e) = arccos(1 / 3)` at `0`, so `cubeZeroRadius =
   (arccos(1 / 3))⁻¹` normalizes all projected spherical edge lengths on `S^2(0, cubeZeroRadius)`
   to `1`.
2. The restricted spherical diameter of the projected vertex set `V'` equals
   `π / arccos(1 / 3) < 3 = Cube3.combDiam`.
3. By contrast, the shortest-path spherical graph diameter equals
   `diam(V', d_{G'}^{path}) = 3 = Cube3.combDiam`, demonstrating why `d_{G'}^{path}` is
   indispensable in Theorem 3 (`thm_LinearHirsch_BS`). -/
theorem rem_cube_sphericalDiam_lt_combDiam :
    (∀ ⦃u v : Cube3.Vertex⦄, Cube3.oneSkeleton.Adj u v →
      edgeCentralAngle 0 u.1 v.1 = Real.arccos (1 / 3)) ∧
    Metric.diam (Set.univ : Set cube3ProjectedCarrier) = Real.pi / Real.arccos (1 / 3) ∧
    Real.pi / Real.arccos (1 / 3) < (Cube3.combDiam : ℝ) ∧
    Cube3.combDiam = 3 ∧
    Metric.diam (Set.univ : Set (SphericalGraphVertex Cube3 (by decide)
      (hypercube_zero_mem_interior 3 (by decide)) cubeZeroRadius_pos)) = 3 := by
  have hnorm_corner (σ : Fin 3 → Bool) : ‖cubeCorner σ‖ = Real.sqrt 3 := by
    have hsq : ‖cubeCorner σ‖ ^ 2 = 3 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      have hterm (i : Fin 3) : ‖cubeCorner σ i‖ ^ 2 = 1 := by
        simp only [cubeCorner_apply, Real.norm_eq_abs, sq_abs]
        split_ifs <;> norm_num
      rw [hterm 0, hterm 1, hterm 2]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hadj_angle : ∀ ⦃u v : Cube3.Vertex⦄, Cube3.oneSkeleton.Adj u v →
      edgeCentralAngle 0 u.1 v.1 = Real.arccos (1 / 3) := by
    intro u v hadj
    let σ₁ := (cubeVertexEquiv 3 (by decide)).symm u
    let σ₂ := (cubeVertexEquiv 3 (by decide)).symm v
    have hu_eq : u = cubeVertexEquiv 3 (by decide) σ₁ :=
      ((cubeVertexEquiv 3 (by decide)).apply_symm_apply u).symm
    have hv_eq : v = cubeVertexEquiv 3 (by decide) σ₂ :=
      ((cubeVertexEquiv 3 (by decide)).apply_symm_apply v).symm
    have hadj' : Cube3.oneSkeleton.Adj (cubeVertexEquiv 3 (by decide) σ₁)
        (cubeVertexEquiv 3 (by decide) σ₂) := hu_eq ▸ hv_eq ▸ hadj
    obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp
      ((hypercube_adj_iff_card_diff_eq_one 3 (by decide) σ₁ σ₂).mp hadj')
    have hi₀_mem : i₀ ∈ boolDiffFinset σ₁ σ₂ := hi₀_eq ▸ Finset.mem_singleton_self i₀
    have hdiff₀ : σ₁ i₀ ≠ σ₂ i₀ := (Finset.mem_filter.mp hi₀_mem).2
    have hsame (i : Fin 3) (hi : i ≠ i₀) : σ₁ i = σ₂ i := by
      by_contra hne
      have hm : i ∈ boolDiffFinset σ₁ σ₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hi₀_eq] at hm
      exact hi (Finset.mem_singleton.mp hm)
    have hinner_one : ⟪cubeCorner σ₁, cubeCorner σ₂⟫ = 1 := by
      rw [PiLp.inner_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have h0 : inner ℝ (cubeCorner σ₁ i₀) (cubeCorner σ₂ i₀) = -1 := by
        simp only [RCLike.inner_apply, RCLike.conj_to_real, cubeCorner_apply]
        cases h₁ : σ₁ i₀ <;> cases h₂ : σ₂ i₀
        · exact (hdiff₀ (h₁.trans h₂.symm)).elim
        · norm_num
        · norm_num
        · exact (hdiff₀ (h₁.trans h₂.symm)).elim
      have hrest : (∑ i ∈ Finset.univ.erase i₀,
          inner ℝ (cubeCorner σ₁ i) (cubeCorner σ₂ i)) = 2 := by
        have hconst : ∀ i ∈ Finset.univ.erase i₀,
            inner ℝ (cubeCorner σ₁ i) (cubeCorner σ₂ i) = (1 : ℝ) := by
          intro i hi
          simp only [RCLike.inner_apply, RCLike.conj_to_real, cubeCorner_apply,
            hsame i (Finset.ne_of_mem_erase hi)]
          split_ifs <;> norm_num
        rw [Finset.sum_congr rfl hconst, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
        norm_num
      linarith
    rw [hu_eq, hv_eq, coe_cubeVertexEquiv, coe_cubeVertexEquiv, edgeCentralAngle, sub_zero,
      sub_zero, InnerProductGeometry.angle, hinner_one, hnorm_corner σ₁, hnorm_corner σ₂,
      Real.mul_self_sqrt (by norm_num)]
  -- `diam(V', d_S) = π / arccos(1 / 3)`.
  let embS := (projectedVertexEmbedding (N := 2) Cube3
    (hypercube_zero_mem_interior 3 (by decide)) cubeZeroRadius_pos).trans
      (RoundSphere.equivSphere 2 0 cubeZeroRadius).symm.toEmbedding
  have hdiam_S : Metric.diam (Set.univ : Set cube3ProjectedCarrier) =
      Real.pi / Real.arccos (1 / 3) := by
    have hr_pi : cubeZeroRadius * Real.pi = Real.pi / Real.arccos (1 / 3) := by
      rw [cubeZeroRadius, inv_mul_eq_div]
    apply le_antisymm
    · refine Metric.diam_le_of_forall_dist_le
        (div_nonneg Real.pi_pos.le arccos_one_third_pos.le) fun x _ y _ ↦ ?_
      rw [← hr_pi]
      exact RoundSphere.dist_le_pi_mul_radius cubeZeroRadius_pos.le x.1 y.1
    · let u₀ := cubeVertexEquiv 3 (by decide) (fun _ ↦ false)
      let u₁ := cubeVertexEquiv 3 (by decide) (fun _ ↦ true)
      let p₀ : cube3ProjectedCarrier := ⟨embS u₀, ⟨u₀, rfl⟩⟩
      let p₁ : cube3ProjectedCarrier := ⟨embS u₁, ⟨u₁, rfl⟩⟩
      have hdist_antip : dist p₀ p₁ = Real.pi / Real.arccos (1 / 3) := by
        change dist (embS u₀) (embS u₁) = _
        have hemb (q : Cube3.Vertex) : (embS q).toSphere =
            radialBoundaryHomeomorph Cube3 (hypercube_zero_mem_interior 3 (by decide))
              cubeZeroRadius_pos ⟨q.1, Cube3.vertex_mem_frontier (by decide) q⟩ := rfl
        rw [RoundSphere.dist_eq_sphericalDist cubeZeroRadius_pos, hemb u₀, hemb u₁,
          ← vertexSphericalDist_eq_sphericalDist Cube3 (by decide)
            (hypercube_zero_mem_interior 3 (by decide)) cubeZeroRadius_pos u₀ u₁]
        have hneg : u₁.1 = -u₀.1 := by
          ext i
          simp [u₀, u₁, cubeCorner]
        have hu₀_ne : u₀.1 ≠ 0 :=
          norm_ne_zero_iff.mp (by rw [coe_cubeVertexEquiv, hnorm_corner]; positivity)
        rw [vertexSphericalDist, sub_zero, sub_zero, hneg,
          InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_self hu₀_ne,
          sub_zero, hr_pi]
      rw [← hdist_antip]
      exact Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ (mem_univ p₀) (mem_univ p₁)
  -- `π / arccos(1 / 3) < 3` via `cos(arccos(1 / 3)) = 1 / 3 < 1 / 2 = cos(π / 3)`.
  have hdiam_comb : Cube3.combDiam = 3 := hypercube_combDiam 3 (by decide)
  have hlt_three : Real.pi / Real.arccos (1 / 3) < (Cube3.combDiam : ℝ) := by
    rw [hdiam_comb, Nat.cast_ofNat, div_lt_iff₀ arccos_one_third_pos]
    have hlt_div : Real.pi / 3 < Real.arccos (1 / 3) := by
      by_contra hge
      push Not at hge
      have hcos_le := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
        (by linarith [Real.pi_pos]) hge
      rw [Real.cos_arccos (by norm_num) (by norm_num), Real.cos_pi_div_three] at hcos_le
      norm_num at hcos_le
    linarith
  -- `diam(V', d_{G'}^{path}) = 3`.
  have hedge_unit : ∀ ⦃u v : Cube3.Vertex⦄, Cube3.oneSkeleton.Adj u v →
      vertexSphericalDist Cube3 0 cubeZeroRadius u v = 1 := by
    intro u v hadj
    rw [vertexSphericalDist, ← edgeCentralAngle, hadj_angle hadj, cubeZeroRadius,
      inv_mul_cancel₀ arccos_one_third_pos.ne']
  have hwalk_eq : ∀ {u v : Cube3.Vertex} (w : Cube3.oneSkeleton.Walk u v),
      sphericalWalkLen Cube3 0 cubeZeroRadius w = (w.length : ℝ) := by
    intro u v w
    induction w with
    | nil => simp [sphericalWalkLen]
    | @cons a b q hadj p ih =>
      simp only [sphericalWalkLen, hedge_unit hadj, ih, SimpleGraph.Walk.length_cons,
        Nat.cast_add, Nat.cast_one]
      ring
  have hpath_eq_comb : ∀ u v : Cube3.Vertex,
      sphericalGraphPathDist Cube3 0 cubeZeroRadius u v = (Cube3.oneSkeleton.dist u v : ℝ) := by
    intro u v
    apply le_antisymm
    · obtain ⟨w, hw⟩ := Cube3.oneSkeleton_connected.exists_walk_length_eq_dist u v
      calc sphericalGraphPathDist Cube3 0 cubeZeroRadius u v
          ≤ sphericalWalkLen Cube3 0 cubeZeroRadius w :=
            sphericalGraphPathDist_le_walk Cube3 0 cubeZeroRadius_pos.le w
        _ = (Cube3.oneSkeleton.dist u v : ℝ) := by rw [hwalk_eq, hw]
    · obtain ⟨w, _, hw⟩ := exists_isPath_sphericalWalkLen_eq Cube3 0 cubeZeroRadius_pos.le u v
      rw [← hw, hwalk_eq]
      exact_mod_cast SimpleGraph.dist_le w
  have hdiam_path : Metric.diam (Set.univ : Set (SphericalGraphVertex Cube3 (by decide)
      (hypercube_zero_mem_interior 3 (by decide)) cubeZeroRadius_pos)) = 3 := by
    apply le_antisymm
    · refine Metric.diam_le_of_forall_dist_le (by norm_num) fun u _ v _ ↦ ?_
      change sphericalGraphPathDist Cube3 0 cubeZeroRadius u.toVertex v.toVertex ≤ 3
      rw [hpath_eq_comb]
      have hediam : Cube3.oneSkeleton.ediam ≠ ⊤ :=
        SimpleGraph.connected_iff_ediam_ne_top.mp Cube3.oneSkeleton_connected
      have hle : Cube3.oneSkeleton.dist u.toVertex v.toVertex ≤ 3 :=
        (SimpleGraph.dist_le_diam hediam).trans_eq hdiam_comb
      exact_mod_cast hle
    · have h1 := lem_comb_vs_met_diam Cube3 (by decide)
        (hypercube_zero_mem_interior 3 (by decide)) cubeZeroRadius_pos
        (ℓ := 1) (fun u v hadj ↦ (hedge_unit hadj).ge)
      rw [one_mul, hdiam_comb, Nat.cast_ofNat] at h1
      exact h1
  exact ⟨hadj_angle, hdiam_S, hlt_three, hdiam_comb, hdiam_path⟩

/-! ### 5. Remarks 12 & 13: Multiplicative Stretch and Dimensional Scaling -/

def offDiagPairs {N : ℕ} (P : ConvexPolytope (N + 1)) : Finset (P.Vertex × P.Vertex) :=
  Finset.univ.filter fun p : P.Vertex × P.Vertex ↦ p.1 ≠ p.2

theorem offDiagPairs_nonempty {N : ℕ} (P : ConvexPolytope (N + 1)) :
    (offDiagPairs P).Nonempty := by
  have : Nontrivial P.Vertex :=
    Fintype.one_lt_card_iff_nontrivial.mp
      (lt_of_lt_of_le (by omega : 1 < 2) (P.card_vertex_ge_two (by omega)))
  obtain ⟨u, v, huv⟩ := exists_pair_ne P.Vertex
  exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩

def stretchRatio {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N)
    (p : P.Vertex × P.Vertex) : ℝ :=
  sphericalGraphPathDist P (optimalCenter P hN) (optimalRadius P hN) p.1 p.2 /
    vertexSphericalDist P (optimalCenter P hN) (optimalRadius P hN) p.1 p.2

/-- Multiplicative $1$-skeleton stretch (spanning ratio)
$\lambda_P := \max_{u \neq v \in V'} \frac{d_{G'}^{\mathrm{path}}(u, v)}{d_S(u, v)} \ge 1$ on
$S^N(c^*, \rho_0)$ (`Remark 12`, `rem:multiplicative-stretch`). -/
def multiplicativeStretch {N : ℕ} (P : ConvexPolytope (N + 1)) (hN : 1 ≤ N) : ℝ :=
  (offDiagPairs P).sup' (offDiagPairs_nonempty P) (stretchRatio P hN)

/-- **Remark 12 (`rem_LinearHirsch_multiplicativeStretch`, `rem:multiplicative-stretch`)**:
working directly on the restricted spherical discretization `(V', d_S, m_h)` of `S^N(c*, ρ₀)`
(`δ* = √(8 * ρ₀ * π * W)`), the multiplicative $1$-skeleton stretch
`lam_P = multiplicativeStretch P hN` satisfies `1 ≤ lam_P` and
`(P.combDiam : ℝ) ≤ lam_P * (ρ₀ * Real.pi + Real.sqrt (8 * ρ₀ * Real.pi * W))`. -/
theorem rem_LinearHirsch_multiplicativeStretch {N : ℕ} (P : ConvexPolytope (N + 1))
    (hN : 1 ≤ N) :
    let ρ₀ := optimalRadius P hN
    let W := optimalFacetCircumradius P hN
    let lam_P := multiplicativeStretch P hN
    1 ≤ lam_P ∧
      (P.combDiam : ℝ) ≤ lam_P * (ρ₀ * Real.pi + Real.sqrt (8 * ρ₀ * Real.pi * W)) := by
  dsimp only
  set c_star := optimalCenter P hN
  set ρ₀ := optimalRadius P hN
  have hρ₀ : 0 < ρ₀ := optimalRadius_pos P hN
  set W := optimalFacetCircumradius P hN
  have hW : 0 < W := optimalFacetCircumradius_pos P hN
  set lam_P := multiplicativeStretch P hN
  have : Nontrivial P.Vertex :=
    Fintype.one_lt_card_iff_nontrivial.mp
      (lt_of_lt_of_le (by omega : 1 < 2) (P.card_vertex_ge_two (by omega)))
  obtain ⟨u₀, v₀, huv₀⟩ := exists_pair_ne P.Vertex
  have hd_pos {u v : P.Vertex} (hne : u ≠ v) :
      0 < vertexSphericalDist P c_star ρ₀ u v := by
    rw [vertexSphericalDist_eq_sphericalDist P (by omega)
      (optimalCenter_mem_interior P hN) hρ₀ u v]
    refine lt_of_le_of_ne (sphericalDist_nonneg hρ₀.le _ _) fun h0 ↦ ?_
    exact hne ((projectedVertexEmbedding P (optimalCenter_mem_interior P hN) hρ₀).injective
      ((sphericalDist_eq_zero_iff hρ₀ _ _).mp h0.symm))
  have h1_le_lam : 1 ≤ lam_P := by
    have hrat : 1 ≤ stretchRatio P hN (u₀, v₀) :=
      (one_le_div (hd_pos huv₀)).mpr
        (vertexSphericalDist_le_sphericalGraphPathDist P (by omega)
          (optimalCenter_mem_interior P hN) hρ₀.le u₀ v₀)
    have hmem : (u₀, v₀) ∈ offDiagPairs P :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv₀⟩
    exact hrat.trans (Finset.le_sup' (stretchRatio P hN) hmem)
  have hstretch (u v : P.Vertex) :
      sphericalGraphPathDist P c_star ρ₀ u v ≤
        lam_P * vertexSphericalDist P c_star ρ₀ u v := by
    by_cases hne : u = v
    · subst hne
      have h0 : dist (SphericalGraphVertex.ofVertex u : OptimalPathCarrier P hN)
          (SphericalGraphVertex.ofVertex u) = 0 := dist_self _
      change sphericalGraphPathDist P c_star ρ₀ u u ≤ _
      rw [show sphericalGraphPathDist P c_star ρ₀ u u = 0 from h0]
      exact mul_nonneg (zero_le_one.trans h1_le_lam)
        (mul_nonneg hρ₀.le (InnerProductGeometry.angle_nonneg _ _))
    · have hmem : (u, v) ∈ offDiagPairs P :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      have hle_sup : stretchRatio P hN (u, v) ≤ lam_P :=
        Finset.le_sup' (stretchRatio P hN) hmem
      exact (div_le_iff₀ (hd_pos hne)).mp hle_sup
  have hdS_le (u v : P.Vertex) :
      vertexSphericalDist P c_star ρ₀ u v ≤
        ρ₀ * Real.pi + Real.sqrt (8 * ρ₀ * Real.pi * W) := by
    have h1 : vertexSphericalDist P c_star ρ₀ u v ≤ ρ₀ * Real.pi := by
      rw [vertexSphericalDist_eq_sphericalDist P (by omega)
        (optimalCenter_mem_interior P hN) hρ₀ u v]
      exact sphericalDist_le_mul_pi hρ₀.le _ _
    linarith [Real.sqrt_nonneg (8 * ρ₀ * Real.pi * W)]
  have hdiam_path_le : Metric.diam (Set.univ : Set (OptimalPathCarrier P hN)) ≤
      lam_P * (ρ₀ * Real.pi + Real.sqrt (8 * ρ₀ * Real.pi * W)) := by
    have hnn : 0 ≤ lam_P * (ρ₀ * Real.pi + Real.sqrt (8 * ρ₀ * Real.pi * W)) :=
      mul_nonneg (zero_le_one.trans h1_le_lam) (by positivity)
    refine Metric.diam_le_of_forall_dist_le hnn fun u _ v _ ↦ ?_
    exact (hstretch u.toVertex v.toVertex).trans
      (mul_le_mul_of_nonneg_left (hdS_le u.toVertex v.toVertex) (zero_le_one.trans h1_le_lam))
  exact ⟨h1_le_lam, (combDiam_le_optimalSphericalPathDiam P hN).trans hdiam_path_le⟩

/-- Upper-bound expression from Theorem 3 (`thm_LinearHirsch_BS_curvatureForm`):
$B(N, K, \delta_0) := \sqrt{(N - 1) / K}\,\pi + \sqrt{2\pi\delta_0}\,((N - 1) / K)^{1/4}$. -/
def linearHirschCurvatureBound (N K δ₀ : ℝ) : ℝ :=
  Real.sqrt ((N - 1) / K) * Real.pi +
    Real.sqrt (2 * Real.pi * δ₀) * ((N - 1) / K) ^ (1 / 4 : ℝ)

/-- **Remark 13 (`rem_asymptotic_scaling`, `rem:asymptotics`)**:
Exact dimensional scaling regimes of `linearHirschCurvatureBound N K δ₀`:
1. **Fixed curvature $K = c_K > 0, \delta_0 = c_\delta \ge 0$ ($\Theta(\sqrt{N})$)**:
   for `2 ≤ N`, `(π / √(2 * c_K)) * √N ≤ B(N, c_K, c_δ) ≤
   (π / √c_K + √(2 * π * c_δ) / c_K ^ (1/4)) * √N`.
2. **Linear curvature $K = c_K * (N - 1), \delta_0 = c_\delta$ (unit-sphere scaling, $\Theta(1)$)**:
   for `1 < N`, `B(N, c_K * (N - 1), c_δ) = π / √c_K + √(2 * π * c_δ) / c_K ^ (1/4)`.
3. **Quadratic curvature $K = c_K * (N - 1)^2, \delta_0 = c_\delta * (N - 1)^{-1/2}$
   (unit-diameter sphere scaling, $\Theta((N - 1)^{-1/2})$)**:
   for `1 < N`, `B(N, c_K * (N - 1)^2, c_δ * (N - 1)^{-1/2}) =
   (π / √c_K + √(2 * π * c_δ) / c_K ^ (1/4)) * (N - 1) ^ (-1 / 2 : ℝ)`. -/
theorem rem_asymptotic_scaling {c_K c_δ : ℝ} (hc_K : 0 < c_K) (hc_δ : 0 ≤ c_δ) :
    (∀ ⦃N : ℝ⦄, 2 ≤ N →
      (Real.pi / Real.sqrt (2 * c_K)) * Real.sqrt N ≤
          linearHirschCurvatureBound N c_K c_δ ∧
        linearHirschCurvatureBound N c_K c_δ ≤
          (Real.pi / Real.sqrt c_K + Real.sqrt (2 * Real.pi * c_δ) / c_K ^ (1 / 4 : ℝ)) *
            Real.sqrt N) ∧
    (∀ ⦃N : ℝ⦄, 1 < N →
      linearHirschCurvatureBound N (c_K * (N - 1)) c_δ =
        Real.pi / Real.sqrt c_K + Real.sqrt (2 * Real.pi * c_δ) / c_K ^ (1 / 4 : ℝ)) ∧
    (∀ ⦃N : ℝ⦄, 1 < N →
      linearHirschCurvatureBound N (c_K * (N - 1) ^ 2) (c_δ * (N - 1) ^ (-1 / 2 : ℝ)) =
        (Real.pi / Real.sqrt c_K + Real.sqrt (2 * Real.pi * c_δ) / c_K ^ (1 / 4 : ℝ)) *
          (N - 1) ^ (-1 / 2 : ℝ)) := by
  refine ⟨fun N hN2 ↦ ?_, fun N hN1 ↦ ?_, fun N hN1 ↦ ?_⟩
  · have hN_pos : 0 < N := by linarith
    have hm_pos : 0 < N - 1 := by linarith
    refine ⟨?_, ?_⟩
    · -- Lower bound: `N / 2 ≤ N - 1` for `2 ≤ N`, and drop the nonnegative `N^(1/4)` term.
      have hhalf : N / (2 * c_K) ≤ (N - 1) / c_K := by
        rw [div_le_div_iff₀ (mul_pos two_pos hc_K) hc_K]
        nlinarith
      have hsq : Real.sqrt (N / (2 * c_K)) ≤ Real.sqrt ((N - 1) / c_K) :=
        Real.sqrt_le_sqrt hhalf
      have hlhs : (Real.pi / Real.sqrt (2 * c_K)) * Real.sqrt N =
          Real.sqrt (N / (2 * c_K)) * Real.pi := by
        rw [Real.sqrt_div hN_pos.le]
        ring
      rw [hlhs]
      unfold linearHirschCurvatureBound
      have h2_nn : 0 ≤ Real.sqrt (2 * Real.pi * c_δ) * ((N - 1) / c_K) ^ (1 / 4 : ℝ) := by
        positivity
      nlinarith [Real.pi_pos]
    · -- Upper bound: `N - 1 ≤ N` and `1 ≤ N` implies `(N - 1)^(1/4) ≤ N^(1/4) ≤ N^(1/2)`.
      have h1 : Real.sqrt ((N - 1) / c_K) ≤ Real.sqrt N / Real.sqrt c_K := by
        rw [Real.sqrt_div hm_pos.le]
        exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
      have hfourth_le : ((N - 1) / c_K) ^ (1 / 4 : ℝ) ≤ Real.sqrt N / c_K ^ (1 / 4 : ℝ) := by
        rw [Real.div_rpow hm_pos.le hc_K.le]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        calc (N - 1) ^ (1 / 4 : ℝ)
            ≤ N ^ (1 / 4 : ℝ) := Real.rpow_le_rpow hm_pos.le (by linarith) (by norm_num)
          _ ≤ N ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          _ = Real.sqrt N := (Real.sqrt_eq_rpow N).symm
      unfold linearHirschCurvatureBound
      calc Real.sqrt ((N - 1) / c_K) * Real.pi +
            Real.sqrt (2 * Real.pi * c_δ) * ((N - 1) / c_K) ^ (1 / 4 : ℝ)
          ≤ (Real.sqrt N / Real.sqrt c_K) * Real.pi +
              Real.sqrt (2 * Real.pi * c_δ) * (Real.sqrt N / c_K ^ (1 / 4 : ℝ)) := by
            gcongr
        _ = (Real.pi / Real.sqrt c_K + Real.sqrt (2 * Real.pi * c_δ) / c_K ^ (1 / 4 : ℝ)) *
              Real.sqrt N := by ring
  · have hm_ne : N - 1 ≠ 0 := (sub_pos.mpr hN1).ne'
    have hdiv : (N - 1) / (c_K * (N - 1)) = 1 / c_K := by field_simp [hm_ne]
    unfold linearHirschCurvatureBound
    rw [hdiv, Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.div_rpow zero_le_one hc_K.le, Real.one_rpow]
    ring
  · have hm_pos : 0 < N - 1 := sub_pos.mpr hN1
    have hm_ne : N - 1 ≠ 0 := hm_pos.ne'
    have hdiv : (N - 1) / (c_K * (N - 1) ^ 2) = (1 / c_K) * ((N - 1) ^ (-1 : ℝ)) := by
      rw [Real.rpow_neg_one]
      field_simp [hm_ne, hc_K.ne']
    have hsqrt_part : Real.sqrt ((N - 1) / (c_K * (N - 1) ^ 2)) =
        (1 / Real.sqrt c_K) * (N - 1) ^ (-1 / 2 : ℝ) := by
      rw [hdiv, Real.sqrt_mul (by positivity), Real.sqrt_div zero_le_one, Real.sqrt_one,
        Real.sqrt_eq_rpow ((N - 1) ^ (-1 : ℝ)), ← Real.rpow_mul hm_pos.le]
      norm_num
    have hfourth_part : ((N - 1) / (c_K * (N - 1) ^ 2)) ^ (1 / 4 : ℝ) =
        (1 / c_K ^ (1 / 4 : ℝ)) * (N - 1) ^ (-1 / 4 : ℝ) := by
      rw [hdiv, Real.mul_rpow (by positivity) (by positivity),
        Real.div_rpow zero_le_one hc_K.le, Real.one_rpow, ← Real.rpow_mul hm_pos.le]
      norm_num
    have hsqrt_δ : Real.sqrt (2 * Real.pi * (c_δ * (N - 1) ^ (-1 / 2 : ℝ))) =
        Real.sqrt (2 * Real.pi * c_δ) * (N - 1) ^ (-1 / 4 : ℝ) := by
      have heq : 2 * Real.pi * (c_δ * (N - 1) ^ (-1 / 2 : ℝ)) =
          (2 * Real.pi * c_δ) * (N - 1) ^ (-1 / 2 : ℝ) := by ring
      rw [heq, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow ((N - 1) ^ (-1 / 2 : ℝ)),
        ← Real.rpow_mul hm_pos.le]
      norm_num
    have hmul_quarter : (N - 1) ^ (-1 / 4 : ℝ) * (N - 1) ^ (-1 / 4 : ℝ) =
        (N - 1) ^ (-1 / 2 : ℝ) := by
      rw [← Real.rpow_add hm_pos]
      norm_num
    unfold linearHirschCurvatureBound
    rw [hsqrt_part, hfourth_part, hsqrt_δ]
    calc (1 / Real.sqrt c_K) * (N - 1) ^ (-1 / 2 : ℝ) * Real.pi +
          Real.sqrt (2 * Real.pi * c_δ) * (N - 1) ^ (-1 / 4 : ℝ) *
            (1 / c_K ^ (1 / 4 : ℝ) * (N - 1) ^ (-1 / 4 : ℝ))
        = (Real.pi / Real.sqrt c_K) * (N - 1) ^ (-1 / 2 : ℝ) +
            (Real.sqrt (2 * Real.pi * c_δ) / c_K ^ (1 / 4 : ℝ)) *
              ((N - 1) ^ (-1 / 4 : ℝ) * (N - 1) ^ (-1 / 4 : ℝ)) := by ring
      _ = (Real.pi / Real.sqrt c_K + Real.sqrt (2 * Real.pi * c_δ) / c_K ^ (1 / 4 : ℝ)) *
            (N - 1) ^ (-1 / 2 : ℝ) := by rw [hmul_quarter]; ring

end HypercubeAndRemarks

end RoughRicciPolytopes

end
