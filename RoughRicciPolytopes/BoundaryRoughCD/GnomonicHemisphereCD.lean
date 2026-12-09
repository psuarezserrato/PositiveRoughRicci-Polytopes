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

public import RoughRicciPolytopes.BoundaryAlexandrov.SphericalSmoothHypersurfaceCD
public import RoughRicciPolytopes.BoundaryRoughCD.PositiveGraphTransfer
public import RoughRicciPolytopes.Midsphere3.MidsphereConsequences
public import RoughRicciPolytopes.RoughTransport.WeakAndLogBonnetMyers
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Inradius-Free Gnomonic Hemisphere Rough Curvature and 2026 Sharpenings

This module completes the wave `P2-W3` deliverables corresponding to
`PositiveRoughRicciPolytopes-2026.tex`:

1. **Theorem 21 Parts (2)–(3) (`thm_gnomonic_hemisphere_rough_cd`)**: index-ordered Borel Voronoi
   discretization `gnomonicVoronoiDiscretization` on `(∂P̃, d_{∂P̃}, μ̃)`,
   pullback `m̃_V` to `(V, d_{∂P}, m̃_V)` and `(V, d_G, m̃_V)`,
   proving `0 < R_{∂P̃} ≤ R_{∂P}(P)`,
   `diam(∂P̃) < π * R_out`, weak/strong `RoughLambdaCDGen`/`s` and `RoughLambdaCurv` on both
   `(V, d_{∂P}, m̃_V)` and `(V, d_G, m̃_V)`, and all five inradius-free consequences via
   `thm_BS_B_positive_consequences_lambda`, `thm_weak_lambda_bonnet_myers`, and
   `thm_weak_lambda_bonnet_myers_finite_arcsin` with prefactor
   `2 * ς_{∂P}(P) * R_out / (√(d - 2) * ℓ_min)` (zero `r_in`).
2. **Corollary 14(5) (`cor_pos_roughBS_consequences_2026`)**: adds the sharpened weak
   `arcsin(m_{V, min})` Bonnet–Myers bound directly from `h₀ = 4 * r_max` (eliminating `h_s`) to
   `cor_pos_roughBS_consequences`.
3. **Remark 3 (`rem_pushforward_vs_rough_cd`)**: direct Voronoi pushforward
   `T : S^{d-1}(p₀, ρ) → V'` with `2 R_S` error comparison
   (Talagrand, Lévy–Gromov concentration, McShane exponential
   integrability, and ambient diameter `diam ≤ π ρ`).
4. **Theorem 19 (`thm_graph_positive_rough_cd_2026`)**: extends
   `cor_graph_multiplicative_rough_cd_v7` by bundling `RoughLambdaCurv` alongside weak/strong
   `RoughLambdaCDGen`/`s` across Parts `(1)`, `(2)`, `(3a)`, `(3b)`, and `(3c)`.
5. **Corollary 20 (`cor_spherical_and_graph_consequences_2026`)**: Parts `(1a)–(1e)` (adding the
   weak `arcsin` sharpening in `(1e)` on `(V', d_S, m_V^S)`) and Parts `(2a)–(2e)` (all five
   intrinsic `(Λ_G^S, h_{G,•}^S, K_G^S)` inequalities on `(V, d_G, m_V^S)`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

namespace RoughRicciPolytopes

/-! ### 1. Pure Algebraic Helpers (`tier: T0`) -/

section GnomonicAlgebraT0

-- tier: T0
theorem gnomonic_four_mul_lt_sqrt_eight_pi {ρ R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hR_lt : R < (Real.pi / 2) * ρ) :
    4 * R < Real.sqrt (8 * Real.pi * ρ * R) := by
  have h1 : 16 * R ^ 2 < 8 * Real.pi * ρ * R := by
    have h2 : 2 * R < Real.pi * ρ := by linarith
    nlinarith [mul_pos (by norm_num : (0 : ℝ) < 8) hR]
  have hsq : (4 * R) ^ 2 < (Real.sqrt (8 * Real.pi * ρ * R)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    linarith
  nlinarith [Real.sqrt_nonneg (8 * Real.pi * ρ * R)]

-- tier: T0
theorem gnomonic_graph_prefactor_eq {d : ℕ} {ς R_out ℓ_min ℓ_max : ℝ} (hd : 3 ≤ d)
    (hR : 0 < R_out) (hlmin : 0 < ℓ_min) (hlmax : 0 < ℓ_max) :
    2 * (ℓ_max / ℓ_min) * ς / Real.sqrt (((d : ℝ) - 2) * ℓ_max ^ 2 / R_out ^ 2) =
      2 * ς * R_out / (Real.sqrt ((d : ℝ) - 2) * ℓ_min) := by
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hsq : Real.sqrt (((d : ℝ) - 2) * ℓ_max ^ 2 / R_out ^ 2) =
      Real.sqrt ((d : ℝ) - 2) * ℓ_max / R_out := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hd2.le, Real.sqrt_sq hlmax.le,
      Real.sqrt_sq hR.le]
  rw [hsq]
  have hsqrt_ne : Real.sqrt ((d : ℝ) - 2) ≠ 0 := (Real.sqrt_pos.mpr hd2).ne'
  field_simp [hlmin.ne', hlmax.ne', hR.ne', hsqrt_ne]

end GnomonicAlgebraT0

/-! ### 2. Gnomonic Hemisphere Voronoi Discretization & Theorem 21 Parts (2)–(3) -/

section GnomonicVoronoiDiscretization

/-- Gnomonic lift of the polytope vertex `v : P.Vertex` to `GnomonicBoundaryPoint P p₀ R_out`. -/
def gnomonicVertexPoint {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    (p₀ : Euc d) (R_out : ℝ) (v : P.Vertex) : GnomonicBoundaryPoint P p₀ R_out :=
  GnomonicBoundaryPoint.fromBoundaryPoint P p₀ R_out (vertexBoundaryPoint P hd v)

-- tier: T1
theorem gnomonicVertexPoint_injective {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    (p₀ : Euc d) {R_out : ℝ} (hR : 0 < R_out) :
    Function.Injective (gnomonicVertexPoint P hd p₀ R_out) := by
  intro u v huv
  have hb := (GnomonicBoundaryPoint.homeomorphBoundaryPoint P p₀ hR).injective huv
  exact Subtype.ext (congrArg BoundaryPoint.val hb)

/-- Fin-indexed embedding of `V(P)` into `GnomonicBoundaryPoint P p₀ R_out`. -/
def gnomonicVertexEmbedding {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    (p₀ : Euc d) {R_out : ℝ} (hR : 0 < R_out) :
    Fin (Fintype.card P.Vertex) ↪ GnomonicBoundaryPoint P p₀ R_out :=
  ⟨fun i ↦ gnomonicVertexPoint P hd p₀ R_out ((Fintype.equivFin P.Vertex).symm i),
    (gnomonicVertexPoint_injective P hd p₀ hR).comp
      (Fintype.equivFin P.Vertex).symm.injective⟩

/-- Intrinsic gnomonic boundary distance from `y ∈ ∂P̃` to the nearest lifted vertex
in `Ψ(V)`. -/
def nearestGnomonicVertexDist {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    (p₀ : Euc d) (R_out : ℝ) (y : GnomonicBoundaryPoint P p₀ R_out) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun v : P.Vertex ↦ dist (gnomonicVertexPoint P hd p₀ R_out v) y)

-- tier: T1
theorem nearestGnomonicVertexDist_nonneg {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    (p₀ : Euc d) (R_out : ℝ) (y : GnomonicBoundaryPoint P p₀ R_out) :
    0 ≤ nearestGnomonicVertexDist P hd p₀ R_out y := by
  unfold nearestGnomonicVertexDist
  rw [Finset.le_inf'_iff]
  intro _ _
  exact dist_nonneg

-- tier: T1
theorem nearestGnomonicVertexDist_le_vertex {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    (p₀ : Euc d) (R_out : ℝ) (y : GnomonicBoundaryPoint P p₀ R_out) (v : P.Vertex) :
    nearestGnomonicVertexDist P hd p₀ R_out y ≤
      dist (gnomonicVertexPoint P hd p₀ R_out v) y :=
  Finset.inf'_le (f := fun w : P.Vertex ↦ dist (gnomonicVertexPoint P hd p₀ R_out w) y)
    (Finset.mem_univ v)

-- tier: T1
theorem exists_vertex_dist_eq_nearestGnomonicVertexDist {d : ℕ} (P : ConvexPolytope d)
    (hd : 1 ≤ d) (p₀ : Euc d) (R_out : ℝ) (y : GnomonicBoundaryPoint P p₀ R_out) :
    ∃ v : P.Vertex,
      dist (gnomonicVertexPoint P hd p₀ R_out v) y =
        nearestGnomonicVertexDist P hd p₀ R_out y := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun w : P.Vertex ↦ dist (gnomonicVertexPoint P hd p₀ R_out w) y)
  exact ⟨v, hv.symm⟩

-- tier: T1
theorem continuous_nearestGnomonicVertexDist {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    (p₀ : Euc d) (R_out : ℝ) :
    Continuous (nearestGnomonicVertexDist P hd p₀ R_out) := by
  have hlip : LipschitzWith 1 (nearestGnomonicVertexDist P hd p₀ R_out) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_sub_le_iff]
    constructor
    · obtain ⟨v, hv⟩ := exists_vertex_dist_eq_nearestGnomonicVertexDist P hd p₀ R_out y
      have h1 := nearestGnomonicVertexDist_le_vertex P hd p₀ R_out x v
      have h2 := dist_triangle (gnomonicVertexPoint P hd p₀ R_out v) y x
      rw [dist_comm y x] at h2
      linarith
    · obtain ⟨v, hv⟩ := exists_vertex_dist_eq_nearestGnomonicVertexDist P hd p₀ R_out x
      have h1 := nearestGnomonicVertexDist_le_vertex P hd p₀ R_out y v
      have h2 := dist_triangle (gnomonicVertexPoint P hd p₀ R_out v) x y
      linarith
  exact hlip.continuous

-- tier: T1
theorem dist_eq_nearestGnomonicVertexDist_of_mem_voronoiCell {d : ℕ} (P : ConvexPolytope d)
    (hd : 1 ≤ d) (p₀ : Euc d) {R_out : ℝ} (hR : 0 < R_out)
    {i : Fin (Fintype.card P.Vertex)} {y : GnomonicBoundaryPoint P p₀ R_out}
    (hy : y ∈ voronoiCell (gnomonicVertexEmbedding P hd p₀ hR) i) :
    dist (gnomonicVertexEmbedding P hd p₀ hR i) y =
      nearestGnomonicVertexDist P hd p₀ R_out y := by
  apply le_antisymm
  · unfold nearestGnomonicVertexDist
    rw [Finset.le_inf'_iff]
    intro v _
    have hle := hy.1 (Fintype.equivFin P.Vertex v)
    rw [dist_comm y, dist_comm y] at hle
    simpa [gnomonicVertexEmbedding] using hle
  · exact nearestGnomonicVertexDist_le_vertex P hd p₀ R_out y
      ((Fintype.equivFin P.Vertex).symm i)

/-- Covering radius $R_{\partial\tilde{P}} := \sup_{y \in \partial\tilde{P}}
\min_{v \in V(P)} d_{\partial\tilde{P}}(\Psi(v), y)$ of the gnomonic boundary Voronoi partition. -/
def gnomonicVoronoiRadius {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    (p₀ : Euc d) (R_out : ℝ) : ℝ :=
  sSup (Set.range (nearestGnomonicVertexDist P hd p₀ R_out))

-- tier: T1
theorem nearestGnomonicVertexDist_le_gnomonicVoronoiRadius {d : ℕ} (P : ConvexPolytope d)
    (hd : 2 ≤ d) (p₀ : Euc d) (R_out : ℝ) (y : GnomonicBoundaryPoint P p₀ R_out) :
    nearestGnomonicVertexDist P (by omega) p₀ R_out y ≤
      gnomonicVoronoiRadius P (by omega) p₀ R_out := by
  have hbdd : BddAbove (Set.range (nearestGnomonicVertexDist P (by omega) p₀ R_out)) :=
    (isCompact_range (continuous_nearestGnomonicVertexDist P (by omega) p₀ R_out)).bddAbove
  exact le_csSup hbdd ⟨y, rfl⟩

-- tier: T1
theorem gnomonicVoronoiRadius_nonneg {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d)
    (p₀ : Euc d) (R_out : ℝ) :
    0 ≤ gnomonicVoronoiRadius P (by omega) p₀ R_out := by
  obtain ⟨x₀⟩ := BoundaryPoint.nonempty P (by omega)
  let y₀ := GnomonicBoundaryPoint.fromBoundaryPoint P p₀ R_out x₀
  exact (nearestGnomonicVertexDist_nonneg P (by omega) p₀ R_out y₀).trans
    (nearestGnomonicVertexDist_le_gnomonicVoronoiRadius P hd p₀ R_out y₀)

-- tier: T1
theorem dist_le_gnomonicVoronoiRadius {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d)
    (p₀ : Euc d) {R_out : ℝ} (hR : 0 < R_out)
    (i : Fin (Fintype.card P.Vertex)) (y : GnomonicBoundaryPoint P p₀ R_out)
    (hy : y ∈ voronoiCell (gnomonicVertexEmbedding P (by omega) p₀ hR) i) :
    dist (gnomonicVertexEmbedding P (by omega) p₀ hR i) y ≤
      gnomonicVoronoiRadius P (by omega) p₀ R_out := by
  rw [dist_eq_nearestGnomonicVertexDist_of_mem_voronoiCell P (by omega) p₀ hR hy]
  exact nearestGnomonicVertexDist_le_gnomonicVoronoiRadius P hd p₀ R_out y

-- tier: T1
theorem gnomonicVoronoiRadius_pos {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d)
    (p₀ : Euc d) {R_out : ℝ} (hR : 0 < R_out) :
    0 < gnomonicVoronoiRadius P (by omega) p₀ R_out := by
  obtain ⟨⟨u, v⟩, huv⟩ := polytopeDirectedEdges_nonempty P (by omega)
  have hadj : P.oneSkeleton.Adj u v := (mem_polytopeDirectedEdges_iff P (u, v)).mp huv
  have hne : u.1 ≠ v.1 := fun h ↦ hadj.1 (Subtype.ext h)
  let mid : Euc d := (1 / 2 : ℝ) • u.1 + (1 / 2 : ℝ) • v.1
  have hmid_seg : mid ∈ segment ℝ u.1 v.1 :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hmid_front : mid ∈ frontier P.carrier := P.edge_subset_frontier hd hadj hmid_seg
  let x_mid : BoundaryPoint P := ⟨mid, hmid_front⟩
  have hnot_vert : ∀ w : P.Vertex, vertexBoundaryPoint P (by omega) w ≠ x_mid := by
    intro w heq
    have hw_eq : w.1 = mid := congrArg BoundaryPoint.val heq
    have hmem : mid ∈ P.vertices ∩ segment ℝ u.1 v.1 := ⟨hw_eq ▸ w.2, hmid_seg⟩
    rw [P.vertices_inter_edge hadj] at hmem
    rcases hmem with hmu | hmv
    · apply hne
      have hsub : (1 / 2 : ℝ) • (v.1 - u.1) = 0 := by
        calc (1 / 2 : ℝ) • (v.1 - u.1) = mid - u.1 := by dsimp only [mid]; module
          _ = 0 := by rw [hmu, sub_self]
      have hv0 : v.1 - u.1 = 0 := (smul_eq_zero.mp hsub).resolve_left (by norm_num)
      exact (sub_eq_zero.mp hv0).symm
    · apply hne
      have hsub : (1 / 2 : ℝ) • (u.1 - v.1) = 0 := by
        calc (1 / 2 : ℝ) • (u.1 - v.1) = mid - v.1 := by dsimp only [mid]; module
          _ = 0 := by rw [hmv, sub_self]
      have hv0 : u.1 - v.1 = 0 := (smul_eq_zero.mp hsub).resolve_left (by norm_num)
      exact sub_eq_zero.mp hv0
  let y_mid := GnomonicBoundaryPoint.fromBoundaryPoint P p₀ R_out x_mid
  have hnot_gvert : ∀ w : P.Vertex, gnomonicVertexPoint P (by omega) p₀ R_out w ≠ y_mid := by
    intro w heq
    exact hnot_vert w ((GnomonicBoundaryPoint.homeomorphBoundaryPoint P p₀ hR).injective heq)
  have hpos_mid : 0 < nearestGnomonicVertexDist P (by omega) p₀ R_out y_mid := by
    obtain ⟨w, hw⟩ :=
      exists_vertex_dist_eq_nearestGnomonicVertexDist P (by omega) p₀ R_out y_mid
    rw [← hw]
    exact dist_pos.mpr (hnot_gvert w)
  exact hpos_mid.trans_le (nearestGnomonicVertexDist_le_gnomonicVoronoiRadius P hd p₀ R_out y_mid)

-- tier: T1
theorem gnomonicVoronoiRadius_le_boundaryVoronoiRadius {d : ℕ} (P : ConvexPolytope d)
    (hd : 2 ≤ d) (p₀ : Euc d) {R_out : ℝ} (hR : 0 < R_out)
    (hP_sub : P.carrier ⊆ Metric.closedBall p₀ R_out) :
    gnomonicVoronoiRadius P (by omega) p₀ R_out ≤ boundaryVoronoiRadius P (by omega) := by
  obtain ⟨x₀⟩ := BoundaryPoint.nonempty P (by omega)
  let y₀ := GnomonicBoundaryPoint.fromBoundaryPoint P p₀ R_out x₀
  refine csSup_le ⟨nearestGnomonicVertexDist P (by omega) p₀ R_out y₀, ⟨y₀, rfl⟩⟩ ?_
  rintro _ ⟨y, rfl⟩
  let e := GnomonicBoundaryPoint.homeomorphBoundaryPoint P p₀ hR
  let x : BoundaryPoint P := e.symm y
  have hy_eq : GnomonicBoundaryPoint.fromBoundaryPoint P p₀ R_out x = y := e.apply_symm_apply y
  have hxU : x ∈ ⋃ i : Fin (Fintype.card P.Vertex),
      voronoiCell (vertexBoundaryEmbedding P (by omega)) i := by
    rw [iUnion_voronoiCell Fintype.card_pos]
    exact Set.mem_univ x
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxU
  let v : P.Vertex := (Fintype.equivFin P.Vertex).symm i
  have hv_le : dist (vertexBoundaryPoint P (by omega) v) x ≤
      boundaryVoronoiRadius P (by omega) := by
    have h1 := dist_le_boundaryVoronoiRadius P (by omega) i x hi
    simpa [v, vertexBoundaryEmbedding] using h1
  have hbi := (GnomonicBoundaryPoint.dist_fromBoundaryPoint_bilipschitz P p₀ hd hR hP_sub
    (vertexBoundaryPoint P (by omega) v) x).2
  rw [hy_eq] at hbi
  exact (nearestGnomonicVertexDist_le_vertex P (by omega) p₀ R_out y v).trans
    (hbi.trans hv_le)

/-- Canonical index-ordered Borel Voronoi discretization of
`gnomonicBoundaryMMS P hd2 p₀ hR hP_sub` around the lifted polytope vertices `Ψ(V)`. -/
def gnomonicVoronoiDiscretization {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (p₀ : Euc d) {R_out : ℝ} (hR : 0 < R_out)
    (hP_sub : P.carrier ⊆ Metric.closedBall p₀ R_out) :
    VoronoiDiscretization (gnomonicBoundaryMMS P (by omega) p₀ hR hP_sub) where
  k := Fintype.card P.Vertex
  hk := Fintype.card_pos
  pts := gnomonicVertexEmbedding P (by omega) p₀ hR
  radius := gnomonicVoronoiRadius P (by omega) p₀ R_out
  radius_nonneg := gnomonicVoronoiRadius_nonneg P (by omega) p₀ R_out
  dist_le_radius := dist_le_gnomonicVoronoiRadius P (by omega) p₀ hR

/-- Probability-normalized discrete gnomonic vertex metric-measure space
`(Ψ(V), d_{∂P̃}, m̃_V)`. -/
def gnomonicVoronoiMMS {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (p₀ : Euc d) {R_out : ℝ} (hR : 0 < R_out)
    (hP_sub : P.carrier ⊆ Metric.closedBall p₀ R_out) :
    TauCeti.MetricMeasureSpace (gnomonicVoronoiDiscretization P hd p₀ hR hP_sub).NetCarrier :=
  (gnomonicVoronoiDiscretization P hd p₀ hR hP_sub).discreteMMS

-- tier: T1
theorem isProbabilityMeasure_gnomonicVoronoiMMS {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (p₀ : Euc d) {R_out : ℝ} (hR : 0 < R_out)
    (hP_sub : P.carrier ⊆ Metric.closedBall p₀ R_out) :
    IsProbabilityMeasure (gnomonicVoronoiMMS P hd p₀ hR hP_sub).reference := by
  let D := gnomonicVoronoiDiscretization P hd p₀ hR hP_sub
  have : IsProbabilityMeasure (gnomonicBoundaryMMS P (by omega) p₀ hR hP_sub).reference := by
    rw [gnomonicBoundaryMMS, TauCeti.MetricMeasureSpace.reference_ofFinite]
    exact gnomonicBoundaryMeasure_isProbability P (by omega) p₀ hR hP_sub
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

/-- Canonical bijection between `P.Vertex` and `(gnomonicVoronoiDiscretization ...).NetCarrier`. -/
def vertexEquivGnomonicNetCarrier {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (p₀ : Euc d) {R_out : ℝ} (hR : 0 < R_out)
    (hP_sub : P.carrier ⊆ Metric.closedBall p₀ R_out) :
    P.Vertex ≃ (gnomonicVoronoiDiscretization P hd p₀ hR hP_sub).NetCarrier :=
  (Fintype.equivFin P.Vertex).trans
    (gnomonicVoronoiDiscretization P hd p₀ hR hP_sub).netEquiv

-- tier: T1
@[simp]
theorem coe_vertexEquivGnomonicNetCarrier {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (p₀ : Euc d) {R_out : ℝ} (hR : 0 < R_out)
    (hP_sub : P.carrier ⊆ Metric.closedBall p₀ R_out) (v : P.Vertex) :
    ((vertexEquivGnomonicNetCarrier P hd p₀ hR hP_sub v :
        (gnomonicVoronoiDiscretization P hd p₀ hR hP_sub).NetCarrier) :
      GnomonicBoundaryPoint P p₀ R_out) =
      gnomonicVertexPoint P (by omega) p₀ R_out v := by
  change gnomonicVertexEmbedding P (by omega) p₀ hR (Fintype.equivFin P.Vertex v) = _
  simp [gnomonicVertexEmbedding]

/-- Canonical bijection from `(gnomonicVoronoiDiscretization ...).NetCarrier` to
`(boundaryVoronoiDiscretization P _).NetCarrier`. -/
def gnomonicNetEquivBoundaryNet {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (p₀ : Euc d) {R_out : ℝ} (hR : 0 < R_out)
    (hP_sub : P.carrier ⊆ Metric.closedBall p₀ R_out) :
    (gnomonicVoronoiDiscretization P hd p₀ hR hP_sub).NetCarrier ≃
      (boundaryVoronoiDiscretization P (by omega)).NetCarrier :=
  (vertexEquivGnomonicNetCarrier P hd p₀ hR hP_sub).symm.trans
    (vertexEquivBoundaryNetCarrier P (by omega))

/-- Canonical bijection from `(gnomonicVoronoiDiscretization ...).NetCarrier` to
`CombGraphVertex P`. -/
def gnomonicNetEquivCombGraph {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (p₀ : Euc d) {R_out : ℝ} (hR : 0 < R_out)
    (hP_sub : P.carrier ⊆ Metric.closedBall p₀ R_out) :
    (gnomonicVoronoiDiscretization P hd p₀ hR hP_sub).NetCarrier ≃ CombGraphVertex P :=
  (vertexEquivGnomonicNetCarrier P hd p₀ hR hP_sub).symm.trans
    { toFun := CombGraphVertex.ofVertex
      invFun := CombGraphVertex.toVertex
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Pulled-back gnomonic vertex metric-measure space `(V, d_{∂P}, m̃_V)` on
`(boundaryVoronoiDiscretization P _).NetCarrier`. -/
def gnomonicBoundaryVertexMMS {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (p₀ : Euc d) {R_out : ℝ} (hR : 0 < R_out)
    (hP_sub : P.carrier ⊆ Metric.closedBall p₀ R_out) :
    TauCeti.MetricMeasureSpace (boundaryVoronoiDiscretization P (by omega)).NetCarrier :=
  let e := gnomonicNetEquivBoundaryNet P hd p₀ hR hP_sub
  have : IsFiniteMeasure ((gnomonicVoronoiMMS P hd p₀ hR hP_sub).reference.map e) :=
    ⟨by
      have hprob :
          IsProbabilityMeasure (gnomonicBoundaryMMS P (by omega) p₀ hR hP_sub).reference := by
        rw [gnomonicBoundaryMMS, TauCeti.MetricMeasureSpace.reference_ofFinite]
        exact gnomonicBoundaryMeasure_isProbability P (by omega) p₀ hR hP_sub
      have h1 : IsProbabilityMeasure (gnomonicVoronoiMMS P hd p₀ hR hP_sub).reference :=
        isProbabilityMeasure_gnomonicVoronoiMMS P hd p₀ hR hP_sub
      rw [Measure.map_apply (measurable_of_countable e) MeasurableSet.univ, Set.preimage_univ,
        measure_univ]
      exact ENNReal.one_lt_top⟩
  TauCeti.MetricMeasureSpace.ofFinite ((gnomonicVoronoiMMS P hd p₀ hR hP_sub).reference.map e)

/-- Pulled-back gnomonic vertex metric-measure space `(V, d_G, m̃_V)` on `CombGraphVertex P`. -/
def gnomonicCombSkeletonVertexMMS {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (p₀ : Euc d) {R_out : ℝ} (hR : 0 < R_out)
    (hP_sub : P.carrier ⊆ Metric.closedBall p₀ R_out) :
    TauCeti.MetricMeasureSpace (CombGraphVertex P) :=
  let e := gnomonicNetEquivCombGraph P hd p₀ hR hP_sub
  have : IsFiniteMeasure ((gnomonicVoronoiMMS P hd p₀ hR hP_sub).reference.map e) :=
    ⟨by
      have hprob :
          IsProbabilityMeasure (gnomonicBoundaryMMS P (by omega) p₀ hR hP_sub).reference := by
        rw [gnomonicBoundaryMMS, TauCeti.MetricMeasureSpace.reference_ofFinite]
        exact gnomonicBoundaryMeasure_isProbability P (by omega) p₀ hR hP_sub
      have h1 : IsProbabilityMeasure (gnomonicVoronoiMMS P hd p₀ hR hP_sub).reference :=
        isProbabilityMeasure_gnomonicVoronoiMMS P hd p₀ hR hP_sub
      rw [Measure.map_apply (measurable_of_countable e) MeasurableSet.univ, Set.preimage_univ,
        measure_univ]
      exact ENNReal.one_lt_top⟩
  TauCeti.MetricMeasureSpace.ofFinite ((gnomonicVoronoiMMS P hd p₀ hR hP_sub).reference.map e)

/-- Inradius-free combinatorial curvature $K_G^{\mathrm{gnom}} := (d - 2)\,\ell_{\max}^2 /
R_{\mathrm{out}}^2 > 0$ (`thm:gnomonic-hemisphere-rough-cd` Part 2). -/
def gnomonicGraphCurvature {d : ℕ} (P : ConvexPolytope d) (d_dim : ℕ) (R_out : ℝ) : ℝ :=
  ((d_dim : ℝ) - 2) * maxEdgeLength P ^ 2 / R_out ^ 2

/-- Inradius-free multiplicative distortion $\Lambda_G^{\mathrm{gnom}} := 2(\ell_{\max} /
\ell_{\min})\,\varsigma_{\partial P}(P)$. -/
def gnomonicGraphLambdaScale {d : ℕ} (P : ConvexPolytope d) : ℝ :=
  2 * (maxEdgeLength P / minEdgeLength P) * boundaryStretchFactor P

/-- Inradius-free weak combinatorial roughness $h_{G, 0}^{\mathrm{gnom}} :=
8\,\varsigma_{\partial P}(P)\,R_{\partial\tilde{P}} / \ell_{\min}$. -/
def gnomonicGraphWeakScale {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (p₀ : Euc d) (R_out : ℝ) : ℝ :=
  8 * boundaryStretchFactor P * gnomonicVoronoiRadius P (by omega) p₀ R_out / minEdgeLength P

/-- Inradius-free strong combinatorial roughness $h_{G, s}^{\mathrm{gnom}} :=
2(\varsigma_{\partial P}(P) / \ell_{\min})\sqrt{8\pi R_{\mathrm{out}}\,R_{\partial\tilde{P}}}$. -/
def gnomonicGraphStrongScale {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (p₀ : Euc d) (R_out : ℝ) : ℝ :=
  2 * (boundaryStretchFactor P / minEdgeLength P) *
    Real.sqrt (8 * Real.pi * R_out * gnomonicVoronoiRadius P (by omega) p₀ R_out)

-- tier: T1
private theorem gnomonic_pushforward_l4 {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (p₀ : Euc d) {R_out : ℝ} (hR : 0 < R_out)
    (hP_sub : P.carrier ⊆ Metric.closedBall p₀ R_out)
    (hpos_g : ∀ y : (gnomonicVoronoiDiscretization P hd p₀ hR hP_sub).NetCarrier,
      0 < (gnomonicVoronoiMMS P hd p₀ hR hP_sub).reference {y})
    (hprob_g : IsProbabilityMeasure (gnomonicVoronoiMMS P hd p₀ hR hP_sub).reference)
    {Y : Type*} [Fintype Y] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (M_Y : TauCeti.MetricMeasureSpace Y)
    (e : (gnomonicVoronoiDiscretization P hd p₀ hR hP_sub).NetCarrier ≃ Y)
    (hmap : M_Y.reference = (gnomonicVoronoiMMS P hd p₀ hR hP_sub).reference.map e) :
    M_Y.support = Set.univ ∧ (∀ y : Y, 0 < M_Y.reference {y}) ∧
      IsProbabilityMeasure M_Y.reference := by
  have he : Measurable e := measurable_of_countable e
  have hpos : ∀ y : Y, 0 < M_Y.reference {y} := fun y ↦ by
    have hpre : e ⁻¹' ({y} : Set Y) = {e.symm y} := by ext z; simp [Equiv.eq_symm_apply]
    rw [hmap, Measure.map_apply he (measurableSet_singleton y), hpre]
    exact hpos_g (e.symm y)
  have hsupp : M_Y.support = Set.univ := by
    rw [TauCeti.MetricMeasureSpace.support_def]
    refine Set.eq_univ_of_forall fun y ↦ ?_
    rw [Measure.mem_support_iff_forall]
    intro U hU
    exact (hpos y).trans_le (measure_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
  have hprob : IsProbabilityMeasure M_Y.reference :=
    ⟨by rw [hmap, Measure.map_apply he MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  exact ⟨hsupp, hpos, hprob⟩

-- tier: T1
private theorem gnomonicVoronoi_l4_props {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (p₀ : Euc d) {R_out : ℝ} (hR : 0 < R_out)
    (hP_sub : P.carrier ⊆ Metric.closedBall p₀ R_out) :
    let M_g := gnomonicVoronoiMMS P hd p₀ hR hP_sub
    let M_bd := gnomonicBoundaryVertexMMS P hd p₀ hR hP_sub
    let M_comb := gnomonicCombSkeletonVertexMMS P hd p₀ hR hP_sub
    (M_g.support = Set.univ ∧ (∀ y, 0 < M_g.reference {y}) ∧
      IsProbabilityMeasure M_g.reference) ∧
    (M_bd.support = Set.univ ∧ (∀ y, 0 < M_bd.reference {y}) ∧
      IsProbabilityMeasure M_bd.reference) ∧
    (M_comb.support = Set.univ ∧ (∀ y, 0 < M_comb.reference {y}) ∧
      IsProbabilityMeasure M_comb.reference) := by
  dsimp only
  have hd2 : 2 ≤ d := by omega
  have : (gnomonicBoundaryMMS P hd2 p₀ hR hP_sub).reference.IsOpenPosMeasure := by
    rw [gnomonicBoundaryMMS, TauCeti.MetricMeasureSpace.reference_ofFinite]
    exact gnomonicBoundaryMeasure_isOpenPosMeasure P hd2 p₀ hR hP_sub
  have : IsProbabilityMeasure (gnomonicBoundaryMMS P hd2 p₀ hR hP_sub).reference := by
    rw [gnomonicBoundaryMMS, TauCeti.MetricMeasureSpace.reference_ofFinite]
    exact gnomonicBoundaryMeasure_isProbability P hd2 p₀ hR hP_sub
  set D_g := gnomonicVoronoiDiscretization P hd p₀ hR hP_sub
  set M_g := gnomonicVoronoiMMS P hd p₀ hR hP_sub
  have hsupp_g : M_g.support = Set.univ := D_g.support_discreteMMS_eq_univ
  have hpos_g : ∀ y : D_g.NetCarrier, 0 < M_g.reference {y} := fun y ↦ by
    obtain ⟨i, rfl⟩ : ∃ i : Fin D_g.k, D_g.netPoint i = y := by
      rcases y with ⟨_, ⟨i, rfl⟩⟩; exact ⟨i, rfl⟩
    change 0 < D_g.discreteMMS.reference {D_g.netPoint i}
    rw [VoronoiDiscretization.discreteMMS, TauCeti.MetricMeasureSpace.reference_ofFinite,
      VoronoiDiscretization.discreteMeasure, VoronoiDiscretization.measure_finset_sum_apply]
    have hterm : D_g.cellMass i =
        (D_g.cellMass i • Measure.dirac (D_g.netPoint i)) {D_g.netPoint i} := by
      simp [Measure.dirac_apply' (D_g.netPoint i) (measurableSet_singleton _)]
    refine lt_of_lt_of_le (D_g.cellMass_pos i) ?_
    rw [hterm]
    exact Finset.single_le_sum
      (f := fun j : Fin D_g.k ↦ (D_g.cellMass j • Measure.dirac (D_g.netPoint j)) {D_g.netPoint i})
      (fun _ _ ↦ zero_le) (Finset.mem_univ i)
  have hprob_g : IsProbabilityMeasure M_g.reference :=
    isProbabilityMeasure_gnomonicVoronoiMMS P hd p₀ hR hP_sub
  have hmap_bd : (gnomonicBoundaryVertexMMS P hd p₀ hR hP_sub).reference =
      M_g.reference.map (gnomonicNetEquivBoundaryNet P hd p₀ hR hP_sub) := by
    dsimp only [gnomonicBoundaryVertexMMS]
    exact TauCeti.MetricMeasureSpace.reference_ofFinite _
  have hmap_comb : (gnomonicCombSkeletonVertexMMS P hd p₀ hR hP_sub).reference =
      M_g.reference.map (gnomonicNetEquivCombGraph P hd p₀ hR hP_sub) := by
    dsimp only [gnomonicCombSkeletonVertexMMS]
    exact TauCeti.MetricMeasureSpace.reference_ofFinite _
  exact ⟨⟨hsupp_g, hpos_g, hprob_g⟩,
    gnomonic_pushforward_l4 P hd p₀ hR hP_sub hpos_g hprob_g
      (gnomonicBoundaryVertexMMS P hd p₀ hR hP_sub)
      (gnomonicNetEquivBoundaryNet P hd p₀ hR hP_sub) hmap_bd,
    gnomonic_pushforward_l4 P hd p₀ hR hP_sub hpos_g hprob_g
      (gnomonicCombSkeletonVertexMMS P hd p₀ hR hP_sub)
      (gnomonicNetEquivCombGraph P hd p₀ hR hP_sub) hmap_comb⟩

-- tier: T1
private theorem combGraph_lipschitz_of_adj_le {d : ℕ} (P : ConvexPolytope d)
    {φ : CombGraphVertex P → ℝ} {L : ℝ} (_hL : 0 ≤ L)
    (hAdj : ∀ u v : P.Vertex, P.oneSkeleton.Adj u v →
      |φ (CombGraphVertex.ofVertex u) - φ (CombGraphVertex.ofVertex v)| ≤ L) :
    ∀ x y : CombGraphVertex P, |φ x - φ y| ≤ L * dist x y := by
  intro x y
  set u : P.Vertex := CombGraphVertex.toVertex x
  set v : P.Vertex := CombGraphVertex.toVertex y
  have hwalk_le : ∀ {a b : P.Vertex} (w : P.oneSkeleton.Walk a b),
      |φ (CombGraphVertex.ofVertex a) - φ (CombGraphVertex.ofVertex b)| ≤
        L * (w.length : ℝ) := by
    intro a b w
    induction w with
    | nil => simp
    | @cons a b c hadj p ih =>
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 := hAdj a b hadj
      calc |φ (CombGraphVertex.ofVertex a) - φ (CombGraphVertex.ofVertex c)|
          ≤ |φ (CombGraphVertex.ofVertex a) - φ (CombGraphVertex.ofVertex b)| +
              |φ (CombGraphVertex.ofVertex b) - φ (CombGraphVertex.ofVertex c)| :=
            abs_sub_le _ _ _
        _ ≤ L + L * (p.length : ℝ) := add_le_add h1 ih
        _ = L * ((p.length : ℝ) + 1) := by ring
  obtain ⟨w, hw⟩ := P.oneSkeleton_connected.exists_walk_length_eq_dist u v
  have h1 := hwalk_le w
  rw [hw] at h1
  rw [CombGraphVertex.dist_eq]
  exact h1

/-- **Theorem 21 Parts (2)–(3) (`thm_gnomonic_hemisphere_rough_cd`,
`thm:gnomonic-hemisphere-rough-cd` Parts 2–3)**:
for every full-dimensional compact convex $d$-polytope $P \subset \mathbb{R}^d$ ($d \ge 3$),
$p_0 \in \mathbb{R}^d$, and $R_{\mathrm{out}} > 0$ with
$P \subseteq \overline{B}^d(p_0, R_{\mathrm{out}})$
(with ZERO inradius $r_{\mathrm{in}}$ assumption):
- **Part (2)**: the index-ordered Borel Voronoi discretization around $\Psi(V)$ has covering radius
  $0 < R_{\partial\tilde{P}} \le R_{\partial P}(P)$, strict hemisphere diameter
  $\operatorname{diam}(\partial\tilde{P}) < \pi R_{\mathrm{out}}$, weak/strong rough curvature and
  `RoughLambdaCurv` on `(V, d_{∂P}, m̃_V)` at $(\Lambda, h_0, h_s, K) =
  (2, 8 R_{\partial\tilde{P}}, 2\sqrt{8\pi R_{\mathrm{out}} R_{\partial\tilde{P}}},
  (d - 2)/R_{\mathrm{out}}^2)$,
  and weak/strong rough curvature and `RoughLambdaCurv` on `(V, d_G, m̃_V)` at
  $(\Lambda_G^{\mathrm{gnom}}, h_{G,0}^{\mathrm{gnom}}, h_{G,s}^{\mathrm{gnom}},
  K_G^{\mathrm{gnom}}, d - 1)$;
- **Part (3)**: `(V, d_G, m̃_V)` satisfies all five inradius-free
  `thm_BS_B_positive_consequences_lambda` + `thm_weak_lambda_bonnet_myers_finite_arcsin`
  inequalities with prefactor
  $\Lambda_G^{\mathrm{gnom}} / \sqrt{K_G^{\mathrm{gnom}}} =
  2\varsigma_{\partial P}(P) R_{\mathrm{out}} / (\sqrt{d - 2}\,\ell_{\min})$, plus non-spuriousness
  when $\Lambda_G^{\mathrm{gnom}} h_{G,0}^{\mathrm{gnom}} < \Delta(P)$. -/
theorem thm_gnomonic_hemisphere_rough_cd {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (p₀ : Euc d) {R_out : ℝ} (hR : 0 < R_out)
    (hP_sub : P.carrier ⊆ Metric.closedBall p₀ R_out) :
    let hd1 : 1 ≤ d := by omega
    let ς := boundaryStretchFactor P
    let R_gnom := gnomonicVoronoiRadius P hd1 p₀ R_out
    let K_gnom := ((d : ℝ) - 2) / R_out ^ 2
    let h_bd0 := 8 * R_gnom
    let h_bds := 2 * Real.sqrt (8 * Real.pi * R_out * R_gnom)
    let M_bd := gnomonicBoundaryVertexMMS P hd p₀ hR hP_sub
    let M_comb := gnomonicCombSkeletonVertexMMS P hd p₀ hR hP_sub
    let Λ_G := gnomonicGraphLambdaScale P
    let K_G := gnomonicGraphCurvature P d R_out
    let h_G0 := gnomonicGraphWeakScale P hd p₀ R_out
    let h_Gs := gnomonicGraphStrongScale P hd p₀ R_out
    -- Radius, diameter, and boundary transfer `(V, d_{∂P}, m̃_V)`:
    (0 < R_gnom ∧ R_gnom ≤ boundaryVoronoiRadius P hd1) ∧
    gnomonicBoundaryDiam P p₀ R_out < Real.pi * R_out ∧
    (RoughLambdaCDGen M_bd 2 h_bd0 K_gnom ((d : ℝ) - 1) ∧
      RoughLambdaCDsGen M_bd 2 h_bds K_gnom ((d : ℝ) - 1) ∧
      RoughLambdaCurv M_bd 2 h_bd0 K_gnom) ∧
    -- Combinatorial `1`-skeleton transfer `(V, d_G, m̃_V)`:
    (0 < K_G ∧ 1 ≤ Λ_G ∧
      RoughLambdaCDGen M_comb Λ_G h_G0 K_G ((d : ℝ) - 1) ∧
      RoughLambdaCDsGen M_comb Λ_G h_Gs K_G ((d : ℝ) - 1) ∧
      RoughLambdaCurv M_comb Λ_G h_G0 K_G) ∧
    -- Part (3): Prefactor & all 5 inradius-free functional inequalities on `(V, d_G, m̃_V)`:
    (Λ_G / Real.sqrt K_G =
        2 * ς * R_out / (Real.sqrt ((d : ℝ) - 2) * minEdgeLength P)) ∧
    ((∀ (ν : Measure (CombGraphVertex P)) [IsProbabilityMeasure ν],
        Λ_G * perturbedWassersteinLambdaPlus Λ_G h_G0 ν M_comb.reference ≤
          Λ_G * Real.sqrt (2 * (TauCeti.boltzmannEntropy M_comb.reference ν).toReal / K_G)) ∧
      ((∀ {A : Set (CombGraphVertex P)}, 1 / 2 ≤ (M_comb.reference A).toReal → ∀ r : ℝ,
          1 - (M_comb.reference (Metric.thickening r A)).toReal ≤
            Real.exp (-(K_G / (2 * Λ_G ^ 2)) *
              (max 0 (r - 2 * (Λ_G * h_G0) - Λ_G * Real.sqrt (2 * Real.log 2 / K_G))) ^ 2)) ∧
        (∀ {r : ℝ}, 2 * Λ_G * Real.sqrt (2 * Real.log 2 / K_G) + 4 * Λ_G * h_G0 ≤ r →
          roughConcentrationFn M_comb r ≤ Real.exp (-K_G * r ^ 2 / (8 * Λ_G ^ 2)))) ∧
      (∀ {φ : CombGraphVertex P → ℝ} {L : ℝ}, 0 ≤ L →
        (∀ u v : P.Vertex, P.oneSkeleton.Adj u v →
          |φ (CombGraphVertex.ofVertex u) - φ (CombGraphVertex.ofVertex v)| ≤ L) →
        ∀ {ξ : ℝ}, 0 < ξ →
          ∫ x, Real.exp (ξ * φ x) ∂M_comb.reference ≤
            Real.exp (ξ * ∫ x, φ x ∂M_comb.reference +
              Λ_G ^ 2 * ξ ^ 2 * L ^ 2 / (2 * K_G) + Λ_G * h_G0 * ξ * L)) ∧
      (∀ {A₀ A₁ : Set (CombGraphVertex P)}, A₀.Nonempty → A₁.Nonempty →
        ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ∀ {N' : ℝ}, (d : ℝ) - 1 ≤ N' →
        ∀ {ζ : ℝ}, sigmaLambda Λ_G h_Gs t A₀ A₁ < ζ →
          (TauCeti.distortionTau K_G N' (1 - t)
              (roughThetaLambdaSet K_G Λ_G h_Gs A₀ A₁)).toReal *
              (M_comb.reference A₀).toReal ^ (1 / N') +
            (TauCeti.distortionTau K_G N' t (roughThetaLambdaSet K_G Λ_G h_Gs A₀ A₁)).toReal *
              (M_comb.reference A₁).toReal ^ (1 / N') ≤
            (M_comb.reference (roughIntermediateSet t ζ A₀ A₁)).toReal ^ (1 / N') +
              (sigmaLambda Λ_G h_Gs t A₀ A₁ / ζ) ^ (2 * (1 - 1 / N'))) ∧
      (let m_min := Finset.univ.inf' Finset.univ_nonempty
          (fun v : CombGraphVertex P ↦ (M_comb.reference {v}).toReal)
        let π_gnom := Real.pi - 2 * Real.arcsin (m_min ^ (1 / ((d : ℝ) - 2)))
        (P.combDiam : ℝ) ≤ Λ_G * (Real.pi * R_out / maxEdgeLength P + h_G0) ∧
        (∀ u v : CombGraphVertex P, u ≠ v →
          dist u v ≤ Λ_G * (R_out / maxEdgeLength P * π_gnom + h_G0)) ∧
        (P.combDiam : ℝ) < Λ_G * (Real.pi * R_out / maxEdgeLength P + h_G0) ∧
        (Λ_G * h_G0 < (P.combDiam : ℝ) →
          h_G0 < (P.combDiam : ℝ) / Λ_G))) := by
  dsimp only
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hN_gt1 : (1 : ℝ) < (d : ℝ) - 1 := by linarith
  have hN_ge1 : (1 : ℝ) ≤ (d : ℝ) - 1 := hN_gt1.le
  have hς_ge1 : 1 ≤ boundaryStretchFactor P := one_le_boundaryStretchFactor P hd2
  have hς_pos : 0 < boundaryStretchFactor P := zero_lt_one.trans_le hς_ge1
  have hlmin_pos : 0 < minEdgeLength P := minEdgeLength_pos P hd1
  have hlmax_pos : 0 < maxEdgeLength P := maxEdgeLength_pos P hd1
  have hlmin_le_lmax : minEdgeLength P ≤ maxEdgeLength P := minEdgeLength_le_maxEdgeLength P hd1
  obtain ⟨hCD_g, hCDinf_g, hbi_g, hdiam_lt⟩ :=
    thm_gnomonic_hemisphere_boundary_cd P hd p₀ hR hP_sub
  have hCD_g' : (gnomonicBoundaryMMS P hd2 p₀ hR hP_sub).CurvatureDimension
      (((d : ℝ) - 2) / R_out ^ 2) ((d : ℝ) - 1) := by
    simpa [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] using hCD_g
  set D_g := gnomonicVoronoiDiscretization P hd p₀ hR hP_sub
  set M_g := gnomonicVoronoiMMS P hd p₀ hR hP_sub
  set R_gnom := gnomonicVoronoiRadius P hd1 p₀ R_out
  set K_gnom := ((d : ℝ) - 2) / R_out ^ 2
  have hK_gnom_pos : 0 < K_gnom := div_pos hd_sub_pos (sq_pos_of_pos hR)
  have hR_pos : 0 < R_gnom := gnomonicVoronoiRadius_pos P hd2 p₀ hR
  have hR_le : R_gnom ≤ boundaryVoronoiRadius P hd1 :=
    gnomonicVoronoiRadius_le_boundaryVoronoiRadius P hd2 p₀ hR hP_sub
  have : (gnomonicBoundaryMMS P hd2 p₀ hR hP_sub).reference.IsOpenPosMeasure := by
    rw [gnomonicBoundaryMMS, TauCeti.MetricMeasureSpace.reference_ofFinite]
    exact gnomonicBoundaryMeasure_isOpenPosMeasure P hd2 p₀ hR hP_sub
  have : IsProbabilityMeasure (gnomonicBoundaryMMS P hd2 p₀ hR hP_sub).reference := by
    rw [gnomonicBoundaryMMS, TauCeti.MetricMeasureSpace.reference_ofFinite]
    exact gnomonicBoundaryMeasure_isProbability P hd2 p₀ hR hP_sub
  have hweak_g : RoughCD M_g (4 * R_gnom) K_gnom ((d : ℝ) - 1) := by
    simpa [M_g, gnomonicVoronoiMMS, D_g, gnomonicVoronoiDiscretization, R_gnom] using
      roughCD_of_voronoiDiscretization hN_ge1 hCD_g' D_g le_rfl
  have hcurv_g : RoughCurv M_g (4 * R_gnom) K_gnom :=
    thm_BS_Stability (gnomonicBoundaryMMS P hd2 p₀ hR hP_sub) (by linarith) hCDinf_g D_g
      (by change R_gnom ≤ (4 * R_gnom) / 4; linarith)
  have hdiam_g : Metric.diam (Set.univ : Set D_g.NetCarrier) ≤ Real.pi * R_out := by
    have hbd : Bornology.IsBounded (Set.univ : Set (GnomonicBoundaryPoint P p₀ R_out)) :=
      Metric.isBounded_of_compactSpace
    refine Metric.diam_le_of_forall_dist_le (mul_nonneg Real.pi_pos.le hR.le) fun a b _ _ ↦ ?_
    exact (Metric.dist_le_diam_of_mem hbd (Set.mem_univ _) (Set.mem_univ _)).trans hdiam_lt.le
  have hstrong_g :
      RoughCDs M_g (Real.sqrt (8 * Real.pi * R_out * R_gnom)) K_gnom ((d : ℝ) - 1) := by
    have hs := roughCDs_of_roughCD_of_diam_le (mul_nonneg Real.pi_pos.le hR.le)
      (by linarith) hK_gnom_pos.le hN_ge1 hdiam_g hweak_g
    have hmul : 2 * (Real.pi * R_out) * (4 * R_gnom) = 8 * Real.pi * R_out * R_gnom := by ring
    rwa [hmul] at hs
  obtain ⟨⟨hsupp_g, hpos_g, hprob_g⟩, ⟨hsupp_bd, hpos_bd, hprob_bd⟩,
    ⟨hsupp_comb, hpos_comb, hprob_comb⟩⟩ := gnomonicVoronoi_l4_props P hd p₀ hR hP_sub
  -- Transfer to `(V, d_{∂P}, m̃_V)` with `α = 1`, `β = 2`:
  let e_bd := gnomonicNetEquivBoundaryNet P hd p₀ hR hP_sub
  have hdist_bd : ∀ x₁ x₂ : D_g.NetCarrier,
      (1 : ℝ) * dist x₁ x₂ ≤ dist (e_bd x₁) (e_bd x₂) ∧
        dist (e_bd x₁) (e_bd x₂) ≤ (2 : ℝ) * dist x₁ x₂ := fun x₁ x₂ ↦ by
    set u₁ := (vertexEquivGnomonicNetCarrier P hd p₀ hR hP_sub).symm x₁
    set u₂ := (vertexEquivGnomonicNetCarrier P hd p₀ hR hP_sub).symm x₂
    have hx₁_eq : vertexEquivGnomonicNetCarrier P hd p₀ hR hP_sub u₁ = x₁ :=
      (vertexEquivGnomonicNetCarrier P hd p₀ hR hP_sub).apply_symm_apply x₁
    have hx₂_eq : vertexEquivGnomonicNetCarrier P hd p₀ hR hP_sub u₂ = x₂ :=
      (vertexEquivGnomonicNetCarrier P hd p₀ hR hP_sub).apply_symm_apply x₂
    have hb₁ : (e_bd x₁ : BoundaryPoint P) = vertexBoundaryPoint P hd1 u₁ := by
      dsimp [e_bd, gnomonicNetEquivBoundaryNet]
      exact vertexEquivBoundaryNetCarrier_val P (by omega) u₁
    have hb₂ : (e_bd x₂ : BoundaryPoint P) = vertexBoundaryPoint P hd1 u₂ := by
      dsimp [e_bd, gnomonicNetEquivBoundaryNet]
      exact vertexEquivBoundaryNetCarrier_val P (by omega) u₂
    have hg₁ : (x₁ : GnomonicBoundaryPoint P p₀ R_out) =
        GnomonicBoundaryPoint.fromBoundaryPoint P p₀ R_out (vertexBoundaryPoint P hd1 u₁) := by
      rw [← hx₁_eq, coe_vertexEquivGnomonicNetCarrier]; rfl
    have hg₂ : (x₂ : GnomonicBoundaryPoint P p₀ R_out) =
        GnomonicBoundaryPoint.fromBoundaryPoint P p₀ R_out (vertexBoundaryPoint P hd1 u₂) := by
      rw [← hx₂_eq, coe_vertexEquivGnomonicNetCarrier]; rfl
    have hbi := hbi_g (vertexBoundaryPoint P hd1 u₁) (vertexBoundaryPoint P hd1 u₂)
    change 1 * dist (x₁ : GnomonicBoundaryPoint P p₀ R_out)
          (x₂ : GnomonicBoundaryPoint P p₀ R_out) ≤
        dist (e_bd x₁ : BoundaryPoint P) (e_bd x₂ : BoundaryPoint P) ∧
      dist (e_bd x₁ : BoundaryPoint P) (e_bd x₂ : BoundaryPoint P) ≤
        2 * dist (x₁ : GnomonicBoundaryPoint P p₀ R_out)
          (x₂ : GnomonicBoundaryPoint P p₀ R_out)
    rw [hb₁, hb₂, hg₁, hg₂]
    exact ⟨by linarith, by linarith⟩
  have htr_bd := lem_bilipschitz_rough_cd_and_curv_transfer M_g
    (gnomonicBoundaryVertexMMS P hd p₀ hR hP_sub) hsupp_g e_bd
    (TauCeti.MetricMeasureSpace.reference_ofFinite _)
    one_pos (by norm_num : (1 : ℝ) ≤ 2) (h := 4 * R_gnom) (by positivity)
    (h_s := Real.sqrt (8 * Real.pi * R_out * R_gnom)) (Real.sqrt_nonneg _)
    hK_gnom_pos.le hN_ge1
    (fun x₁ x₂ ↦ (hdist_bd x₁ x₂).1) (fun x₁ x₂ ↦ (hdist_bd x₁ x₂).2)
  have hbd_weak := htr_bd.1 hweak_g
  have hbd_strong := htr_bd.2.1 hstrong_g
  have hbd_curv := htr_bd.2.2 hcurv_g
  have hdiv1 : (2 : ℝ) / 1 = 2 := by norm_num
  have hK1 : K_gnom / (1 : ℝ) ^ 2 = K_gnom := by norm_num
  have h24 : (2 : ℝ) * (4 * R_gnom) = 8 * R_gnom := by ring
  rw [hdiv1, hK1, h24] at hbd_weak hbd_curv
  rw [hdiv1, hK1] at hbd_strong
  -- Transfer to `(V, d_G, m̃_V)` with `α_G = 1 / ℓ_max`, `β_G = 2 * ς / ℓ_min`:
  set α_G : ℝ := 1 / maxEdgeLength P
  set β_G : ℝ := 2 * boundaryStretchFactor P / minEdgeLength P
  have hα_G_pos : 0 < α_G := div_pos one_pos hlmax_pos
  have hαβ_G : α_G ≤ β_G := by
    have h1 : 1 / maxEdgeLength P ≤ 1 / minEdgeLength P :=
      one_div_le_one_div_of_le hlmin_pos hlmin_le_lmax
    have h2 : 1 / minEdgeLength P ≤ 2 * boundaryStretchFactor P / minEdgeLength P :=
      div_le_div_of_nonneg_right (by linarith) hlmin_pos.le
    exact h1.trans h2
  let e_comb := gnomonicNetEquivCombGraph P hd p₀ hR hP_sub
  have hdist_comb : ∀ x₁ x₂ : D_g.NetCarrier,
      α_G * dist x₁ x₂ ≤ dist (e_comb x₁) (e_comb x₂) ∧
        dist (e_comb x₁) (e_comb x₂) ≤ β_G * dist x₁ x₂ := fun x₁ x₂ ↦ by
    set u₁ := (vertexEquivGnomonicNetCarrier P hd p₀ hR hP_sub).symm x₁
    set u₂ := (vertexEquivGnomonicNetCarrier P hd p₀ hR hP_sub).symm x₂
    have hx₁_eq : vertexEquivGnomonicNetCarrier P hd p₀ hR hP_sub u₁ = x₁ :=
      (vertexEquivGnomonicNetCarrier P hd p₀ hR hP_sub).apply_symm_apply x₁
    have hx₂_eq : vertexEquivGnomonicNetCarrier P hd p₀ hR hP_sub u₂ = x₂ :=
      (vertexEquivGnomonicNetCarrier P hd p₀ hR hP_sub).apply_symm_apply x₂
    have hbd_bi := hdist_bd x₁ x₂
    have hb₁ : (e_bd x₁ : BoundaryPoint P) = vertexBoundaryPoint P hd1 u₁ := by
      dsimp [e_bd, gnomonicNetEquivBoundaryNet]
      exact vertexEquivBoundaryNetCarrier_val P (by omega) u₁
    have hb₂ : (e_bd x₂ : BoundaryPoint P) = vertexBoundaryPoint P hd1 u₂ := by
      dsimp [e_bd, gnomonicNetEquivBoundaryNet]
      exact vertexEquivBoundaryNetCarrier_val P (by omega) u₂
    have hbd_eq : dist (e_bd x₁) (e_bd x₂) =
        dist (vertexBoundaryPoint P hd1 u₁) (vertexBoundaryPoint P hd1 u₂) := by
      change dist (e_bd x₁ : BoundaryPoint P) (e_bd x₂ : BoundaryPoint P) = _
      rw [hb₁, hb₂]
    obtain ⟨hc_lo, hc_hi⟩ := combDist_sandwich_euclideanSkeletonPathDist P hd1 u₁ u₂
    have hp_lo := boundaryDist_le_euclideanSkeletonPathDist P hd2 u₁ u₂
    have hp_hi := euclideanSkeletonPathDist_le_stretch_mul_boundaryDist P hd2 u₁ u₂
    have hc₁ : (e_comb x₁).toVertex = u₁ := by
      dsimp [e_comb, gnomonicNetEquivCombGraph]
      rfl
    have hc₂ : (e_comb x₂).toVertex = u₂ := by
      dsimp [e_comb, gnomonicNetEquivCombGraph]
      rfl
    change α_G * dist x₁ x₂ ≤
        (P.oneSkeleton.dist (e_comb x₁).toVertex (e_comb x₂).toVertex : ℝ) ∧
      (P.oneSkeleton.dist (e_comb x₁).toVertex (e_comb x₂).toVertex : ℝ) ≤
        β_G * dist x₁ x₂
    rw [hc₁, hc₂]
    refine ⟨?_, ?_⟩
    · have hm : 1 * dist x₁ x₂ ≤ maxEdgeLength P * (P.oneSkeleton.dist u₁ u₂ : ℝ) := by
        calc 1 * dist x₁ x₂ ≤ dist (e_bd x₁) (e_bd x₂) := hbd_bi.1
          _ = dist (vertexBoundaryPoint P hd1 u₁) (vertexBoundaryPoint P hd1 u₂) := hbd_eq
          _ ≤ euclideanSkeletonPathDist P u₁ u₂ := hp_lo
          _ ≤ maxEdgeLength P * (P.oneSkeleton.dist u₁ u₂ : ℝ) := hc_hi
      have hdiv := (div_le_iff₀' hlmax_pos).mpr hm
      rwa [show 1 * dist x₁ x₂ / maxEdgeLength P = α_G * dist x₁ x₂ by dsimp [α_G]; ring] at hdiv
    · have hm : minEdgeLength P * (P.oneSkeleton.dist u₁ u₂ : ℝ) ≤
          2 * boundaryStretchFactor P * dist x₁ x₂ := by
        calc minEdgeLength P * (P.oneSkeleton.dist u₁ u₂ : ℝ)
            ≤ euclideanSkeletonPathDist P u₁ u₂ := hc_lo
          _ ≤ boundaryStretchFactor P *
                dist (vertexBoundaryPoint P hd1 u₁) (vertexBoundaryPoint P hd1 u₂) := hp_hi
          _ = boundaryStretchFactor P * dist (e_bd x₁) (e_bd x₂) := by rw [hbd_eq]
          _ ≤ boundaryStretchFactor P * (2 * dist x₁ x₂) :=
              mul_le_mul_of_nonneg_left hbd_bi.2 hς_pos.le
          _ = 2 * boundaryStretchFactor P * dist x₁ x₂ := by ring
      have hdiv := (le_div_iff₀' hlmin_pos).mpr hm
      rwa [show 2 * boundaryStretchFactor P * dist x₁ x₂ / minEdgeLength P =
        β_G * dist x₁ x₂ by dsimp [β_G]; ring] at hdiv
  set M_comb := gnomonicCombSkeletonVertexMMS P hd p₀ hR hP_sub
  have htr_comb := lem_bilipschitz_rough_cd_and_curv_transfer M_g M_comb hsupp_g e_comb
    (TauCeti.MetricMeasureSpace.reference_ofFinite _)
    hα_G_pos hαβ_G (h := 4 * R_gnom) (mul_nonneg (by norm_num) hR_pos.le)
    (h_s := Real.sqrt (8 * Real.pi * R_out * R_gnom)) (Real.sqrt_nonneg _)
    hK_gnom_pos.le hN_ge1
    (fun x₁ x₂ ↦ (hdist_comb x₁ x₂).1) (fun x₁ x₂ ↦ (hdist_comb x₁ x₂).2)
  have hcomb_weak := htr_comb.1 hweak_g
  have hcomb_strong := htr_comb.2.1 hstrong_g
  have hcomb_curv := htr_comb.2.2 hcurv_g
  have hΛ_G_eq : β_G / α_G = gnomonicGraphLambdaScale P := by
    dsimp [β_G, α_G, gnomonicGraphLambdaScale]
    field_simp [hlmin_pos.ne', hlmax_pos.ne']
  have hK_G_eq : K_gnom / α_G ^ 2 = gnomonicGraphCurvature P d R_out := by
    dsimp [K_gnom, α_G, gnomonicGraphCurvature]
    field_simp [hR.ne', hlmax_pos.ne']
  have hh_G0_eq : β_G * (4 * R_gnom) = gnomonicGraphWeakScale P hd p₀ R_out := by
    dsimp [β_G, R_gnom, gnomonicGraphWeakScale]; ring
  have hh_Gs_eq : β_G * Real.sqrt (8 * Real.pi * R_out * R_gnom) =
      gnomonicGraphStrongScale P hd p₀ R_out := by
    dsimp [β_G, R_gnom, gnomonicGraphStrongScale]; ring
  rw [hΛ_G_eq, hK_G_eq, hh_G0_eq] at hcomb_weak hcomb_curv
  rw [hΛ_G_eq, hK_G_eq, hh_Gs_eq] at hcomb_strong
  have hKG_pos : 0 < gnomonicGraphCurvature P d R_out := by
    dsimp [gnomonicGraphCurvature]; positivity
  have hΛG_ge1 : 1 ≤ gnomonicGraphLambdaScale P := by
    dsimp [gnomonicGraphLambdaScale]
    have hrat : 1 ≤ maxEdgeLength P / minEdgeLength P := (one_le_div hlmin_pos).mpr hlmin_le_lmax
    nlinarith
  have hΛG_pos : 0 < gnomonicGraphLambdaScale P := zero_lt_one.trans_le hΛG_ge1
  have hhG0_nn : 0 ≤ gnomonicGraphWeakScale P hd p₀ R_out := by
    dsimp [gnomonicGraphWeakScale, R_gnom]; positivity
  have hhGs_nn : 0 ≤ gnomonicGraphStrongScale P hd p₀ R_out := by
    dsimp [gnomonicGraphStrongScale, R_gnom]; positivity
  have hpref : gnomonicGraphLambdaScale P / Real.sqrt (gnomonicGraphCurvature P d R_out) =
      2 * boundaryStretchFactor P * R_out /
        (Real.sqrt ((d : ℝ) - 2) * minEdgeLength P) :=
    gnomonic_graph_prefactor_eq hd hR hlmin_pos hlmax_pos
  have : IsProbabilityMeasure M_comb.reference := hprob_comb
  have hcurv_P2 : RoughLambdaCurvP2 M_comb (gnomonicGraphLambdaScale P)
      (gnomonicGraphWeakScale P hd p₀ R_out) (gnomonicGraphCurvature P d R_out) :=
    (roughLambdaCurvP2_iff_roughLambdaCurv_of_isBounded M_comb
      (BoundedSpace.bounded_univ.subset (Set.subset_univ _)) _ _ _).mpr hcomb_curv
  have hBS := thm_BS_B_positive_consequences_lambda M_comb
  have hm_min_pos : 0 < Finset.univ.inf' Finset.univ_nonempty
      (fun v : CombGraphVertex P ↦ (M_comb.reference {v}).toReal) := by
    rw [Finset.lt_inf'_iff]
    intro v _
    exact ENNReal.toReal_pos (hpos_comb v).ne' (measure_ne_top _ _)
  have hm_lb : ∀ v ∈ M_comb.support,
      Finset.univ.inf' Finset.univ_nonempty
        (fun w : CombGraphVertex P ↦ (M_comb.reference {w}).toReal) ≤
        (M_comb.reference {v}).toReal := fun v _ ↦
    Finset.inf'_le (f := fun w : CombGraphVertex P ↦ (M_comb.reference {w}).toReal)
      (Finset.mem_univ v)
  have hsqrt_rad : Real.sqrt (((d : ℝ) - 1 - 1) / gnomonicGraphCurvature P d R_out) =
      R_out / maxEdgeLength P := by
    have hdiv : ((d : ℝ) - 1 - 1) / gnomonicGraphCurvature P d R_out =
        (R_out / maxEdgeLength P) ^ 2 := by
      dsimp [gnomonicGraphCurvature]
      field_simp [hd_sub_pos.ne', hR.ne', hlmax_pos.ne']
      ring
    rw [hdiv, Real.sqrt_sq (div_nonneg hR.le hlmax_pos.le)]
  have hbm_lt := roughLambdaCDGen_diam_lt_of_fintype hsupp_comb hΛG_pos hKG_pos hN_gt1 hcomb_weak
  rw [CombGraphVertex.diam_univ_eq_combDiam, hsqrt_rad, ← mul_div_assoc] at hbm_lt
  refine ⟨⟨hR_pos, hR_le⟩, hdiam_lt, ⟨hbd_weak, hbd_strong, hbd_curv⟩,
    ⟨hKG_pos, hΛG_ge1, hcomb_weak, hcomb_strong, hcomb_curv⟩, hpref, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ν _
    have hne_top : TauCeti.boltzmannEntropy M_comb.reference ν ≠ ⊤ := by
      rw [(finite_discrete_entropies M_comb.reference ν hpos_comb).2.2.2]
      exact EReal.coe_ne_top _
    exact (hBS.1 hΛG_ge1 hhG0_nn hKG_pos hcurv_P2 ν hne_top).2.2
  · obtain ⟨hM, hA⟩ := hBS.2.1 hΛG_ge1 hhG0_nn hKG_pos hcurv_P2
    exact ⟨fun {A} hA2 r ↦ hM (DiscreteMeasurableSpace.forall_measurableSet A) hA2 r,
      fun hr ↦ hA hr⟩
  · intro φ L hL hAdj ξ hξ
    exact (hBS.2.2.1 hΛG_ge1 hhG0_nn hKG_pos hcurv_P2 hL
      (combGraph_lipschitz_of_adj_le P hL hAdj) hξ).2
  · intro A₀ A₁ ⟨x₀, hx₀⟩ ⟨x₁, hx₁⟩ t ht N' hN' ζ hζ
    have hm₀ : M_comb.reference A₀ ≠ 0 :=
      ((hpos_comb x₀).trans_le (measure_mono (Set.singleton_subset_iff.mpr hx₀))).ne'
    have hm₁ : M_comb.reference A₁ ≠ 0 :=
      ((hpos_comb x₁).trans_le (measure_mono (Set.singleton_subset_iff.mpr hx₁))).ne'
    exact hBS.2.2.2 hΛG_ge1 hhGs_nn hN_ge1 hcomb_strong
      A₀.toFinite.isCompact A₁.toFinite.isCompact hm₀ hm₁ ht hN' hζ
  · have hm_fin : M_comb.reference Set.univ < ∞ := measure_lt_top _ _
    have hm_univ_one : (M_comb.reference Set.univ).toReal = 1 := by simp [measure_univ]
    have hN_sub : ((d : ℝ) - 1) - 1 = (d : ℝ) - 2 := by ring
    refine ⟨hbm_lt.le, fun u v huv ↦ ?_, hbm_lt, fun hlt ↦ ?_⟩
    · have harc := (thm_weak_lambda_bonnet_myers_finite_arcsin M_comb hΛG_pos hhG0_nn hKG_pos
        hN_gt1 hm_fin hm_min_pos hm_lb hcomb_weak.toWeak
        (hsupp_comb ▸ Set.mem_univ u) (hsupp_comb ▸ Set.mem_univ v) huv).1
      rw [hm_univ_one, div_one, hsqrt_rad, hN_sub] at harc
      exact harc
    · exact (lt_div_iff₀' hΛG_pos).mpr hlt

end GnomonicVoronoiDiscretization

/-! ### 3. Corollary 14(5) (`cor_pos_roughBS_consequences_2026`) -/

section CanonicalMidsphere2026

/-- **Corollary 14(5) (`cor_pos_roughBS_consequences_2026`, `cor:pos-roughBS-consequences`)**:
extends `cor_pos_roughBS_consequences` on every canonical midsphere witness
`C : CanonicalMidsphere3 P`
with the sharpened weak `arcsin(m_{V, min})` Bonnet–Myers bound directly from weak
`h₀ = 4 r_max` (eliminating `h_s`), together with strict improvements `< π r_mid + 4 r_max` and
`< π r_mid + h_s`. -/
theorem cor_pos_roughBS_consequences_2026 (P : ConvexPolytope 3) (C : CanonicalMidsphere3 P) :
    let r_mid := C.r_mid
    let r_max := maxVoronoiRadius C
    let K := 1 / r_mid ^ 2
    let h₀ := 4 * r_max
    let h_s := Real.sqrt (8 * Real.pi * r_mid * r_max)
    let M_V := canonicalProbSkeletonSphereSpace C
    let m_min := Finset.univ.inf' Finset.univ_nonempty
      (fun v : (canonicalProbVoronoiDiscretization C).NetCarrier ↦ (M_V.reference {v}).toReal)
    -- Parts (1)–(5) of `cor_pos_roughBS_consequences`:
    (∀ {h : ℝ}, h₀ ≤ h →
      ∀ (ν : Measure (canonicalProbVoronoiDiscretization C).NetCarrier)
        [IsProbabilityMeasure ν],
        perturbedWassersteinPlus h ν M_V.reference ≤
          r_mid * Real.sqrt (2 * (TauCeti.boltzmannEntropy M_V.reference ν).toReal)) ∧
    ((∀ {h : ℝ}, h₀ ≤ h →
        ∀ {A : Set (canonicalProbVoronoiDiscretization C).NetCarrier},
          1 / 2 ≤ (M_V.reference A).toReal → ∀ r : ℝ,
            1 - (M_V.reference (Metric.thickening r A)).toReal ≤
              Real.exp (-(1 / (2 * r_mid ^ 2)) *
                (max 0 (r - 2 * h - r_mid * Real.sqrt (2 * Real.log 2))) ^ 2)) ∧
      (∀ {r : ℝ}, 2 * r_mid * Real.sqrt (2 * Real.log 2) + 16 * r_max ≤ r →
        roughConcentrationFn M_V r ≤ Real.exp (-r ^ 2 / (8 * r_mid ^ 2))) ∧
      (r_max / r_mid < (Real.pi - Real.sqrt (2 * Real.log 2)) / 8 →
        ∃ r ∈ Ioo (2 * h₀) (Real.pi * r_mid),
          Real.exp (-(1 / (2 * r_mid ^ 2)) *
            (max 0 (r - 2 * h₀ - r_mid * Real.sqrt (2 * Real.log 2))) ^ 2) < 1) ∧
      (r_max / r_mid < Real.pi / 32 → h_s / (Real.pi * r_mid) < 1 / 2) ∧
      (r_max / r_mid < (Real.pi - 2 * Real.sqrt (2 * Real.log 2)) / 16 →
        ∃ r ∈ Ioo 0 (Real.pi * r_mid),
          2 * r_mid * Real.sqrt (2 * Real.log 2) + 4 * h₀ ≤ r ∧
          roughConcentrationFn M_V r ≤ Real.exp (-r ^ 2 / (8 * r_mid ^ 2)) ∧
          Real.exp (-r ^ 2 / (8 * r_mid ^ 2)) < 1)) ∧
    (∀ {h : ℝ}, h₀ ≤ h →
      ∀ {φ : (canonicalProbVoronoiDiscretization C).NetCarrier → ℝ} {L : ℝ},
        0 ≤ L → (∀ x y, |φ x - φ y| ≤ L * dist x y) → ∀ {ξ : ℝ}, 0 < ξ →
          ∫ x, Real.exp (ξ * φ x) ∂M_V.reference ≤
            Real.exp (ξ * ∫ x, φ x ∂M_V.reference +
              (r_mid ^ 2 * ξ ^ 2 / 2) * L ^ 2 + h * ξ * L)) ∧
    (∀ {A₀ A₁ : Set (canonicalProbVoronoiDiscretization C).NetCarrier},
      A₀.Nonempty → A₁.Nonempty →
      ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ∀ {N' : ℝ}, 2 ≤ N' →
        ∀ {ζ : ℝ}, h_s < ζ →
        (TauCeti.distortionTau K N' (1 - t) (roughThetaSet K h_s A₀ A₁)).toReal *
            (M_V.reference A₀).toReal ^ (1 / N') +
          (TauCeti.distortionTau K N' t (roughThetaSet K h_s A₀ A₁)).toReal *
            (M_V.reference A₁).toReal ^ (1 / N') ≤
          (M_V.reference (roughIntermediateSet t ζ A₀ A₁)).toReal ^ (1 / N') +
            (h_s / ζ) ^ (2 * (1 - 1 / N'))) ∧
    -- Sharpened weak `arcsin` Bonnet–Myers directly from `h₀ = 4 r_max` (without `h_s`):
    (Metric.diam (Set.univ : Set (canonicalProbVoronoiDiscretization C).NetCarrier) ≤
        Real.pi * r_mid + h_s ∧
      maxVoronoiRadius canonicalIcosahedronI1_midsphere /
          canonicalIcosahedronI1_midsphere.r_mid < Real.pi / 8 ∧
      0 < m_min ∧
      Metric.diam (Set.univ : Set (canonicalProbVoronoiDiscretization C).NetCarrier) ≤
        (Real.pi - 2 * Real.arcsin m_min) * r_mid + h₀ ∧
      Metric.diam (Set.univ : Set (canonicalProbVoronoiDiscretization C).NetCarrier) <
        Real.pi * r_mid + h₀ ∧
      h₀ < h_s ∧
      Metric.diam (Set.univ : Set (canonicalProbVoronoiDiscretization C).NetCarrier) <
        Real.pi * r_mid + h_s) := by
  dsimp only
  have hcor := cor_pos_roughBS_consequences P C
  obtain ⟨_, hweak, _, hs_prob, _⟩ := prop_pos_roughBS_3polyhedra_sharp P C
  set M_V := canonicalProbSkeletonSphereSpace C
  set m_min := Finset.univ.inf' Finset.univ_nonempty
    (fun v : (canonicalProbVoronoiDiscretization C).NetCarrier ↦ (M_V.reference {v}).toReal)
  have hmid := C.r_mid_pos
  have hrmax := maxVoronoiRadius_pos C
  have hrmax_lt : maxVoronoiRadius C < (Real.pi / 2) * C.r_mid :=
    maxVoronoiRadius_lt_half_pi_mul_r_mid C
  have hh0_lt_hs : 4 * maxVoronoiRadius C <
      Real.sqrt (8 * Real.pi * C.r_mid * maxVoronoiRadius C) :=
    gnomonic_four_mul_lt_sqrt_eight_pi hmid hrmax hrmax_lt
  have hK_pos : 0 < 1 / C.r_mid ^ 2 := canonicalMidsphere_curv_pos C
  have hweak_0 : RoughCD M_V (4 * maxVoronoiRadius C) (1 / C.r_mid ^ 2) 2 :=
    (hweak (4 * maxVoronoiRadius C) le_rfl).2.2.1
  have hweak_lam : RoughLambdaCDWeak M_V 1 (4 * maxVoronoiRadius C) (1 / C.r_mid ^ 2) 2 :=
    ((roughLambdaCDGen_one_iff_roughCD M_V _ _ _).mpr hweak_0).toWeak
  have hpos_sing : ∀ v : (canonicalProbVoronoiDiscretization C).NetCarrier,
      0 < M_V.reference {v} := fun v ↦ by
    have hsupp := canonicalProbSkeletonSphereSpace_support_eq_univ C
    exact (M_V.mem_support_iff v).mp (hsupp ▸ Set.mem_univ v) {v}
      ((isOpen_discrete {v}).mem_nhds rfl)
  have hm_min_pos : 0 < m_min := by
    rw [Finset.lt_inf'_iff]
    intro v _
    exact ENNReal.toReal_pos (hpos_sing v).ne' (measure_ne_top _ _)
  have hm_lb : ∀ v ∈ M_V.support, m_min ≤ (M_V.reference {v}).toReal := fun v _ ↦
    Finset.inf'_le (f := fun w ↦ (M_V.reference {w}).toReal) (Finset.mem_univ v)
  have hm_fin : M_V.reference Set.univ < ∞ := measure_lt_top _ _
  have hm_univ : (M_V.reference Set.univ).toReal = 1 := by
    simp [M_V, measure_univ]
  have hsqrt_rad : Real.sqrt (((2 : ℝ) - 1) / (1 / C.r_mid ^ 2)) = C.r_mid := by
    have h1 : ((2 : ℝ) - 1) / (1 / C.r_mid ^ 2) = C.r_mid ^ 2 := by
      field_simp [hmid.ne']; ring
    rw [h1, Real.sqrt_sq hmid.le]
  have harcsin_pair : ∀ x₀ x₁ : (canonicalProbVoronoiDiscretization C).NetCarrier,
      dist x₀ x₁ ≤ (Real.pi - 2 * Real.arcsin m_min) * C.r_mid + 4 * maxVoronoiRadius C ∧
      dist x₀ x₁ < Real.pi * C.r_mid + 4 * maxVoronoiRadius C := fun x₀ x₁ ↦ by
    by_cases heq : x₀ = x₁
    · subst heq
      have hm_le_half : m_min ≤ 1 / 2 := by
        have h4 : 4 ≤ Fintype.card C.P_can.Vertex :=
          vertex_card_ge_four_of_three_le (le_refl 3) C.P_can.card_vertex_ge_succ
        have hcard : 1 < Fintype.card (canonicalProbVoronoiDiscretization C).NetCarrier := by
          rw [Fintype.card_congr (canonicalProbVoronoiDiscretization C).netEquiv.symm,
            Fintype.card_fin]
          change 1 < Fintype.card C.P_can.Vertex
          omega
        obtain ⟨y₀, y₁, hy_ne⟩ := Fintype.exists_pair_of_one_lt_card hcard
        have hsum : M_V.reference {y₀} + M_V.reference {y₁} ≤ M_V.reference Set.univ := by
          rw [← measure_union (Set.disjoint_singleton.mpr hy_ne) (measurableSet_singleton y₁)]
          exact measure_mono (Set.subset_univ _)
        have h1 : (M_V.reference {y₀}).toReal + (M_V.reference {y₁}).toReal ≤ 1 := by
          rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← hm_univ]
          exact ENNReal.toReal_mono hm_fin.ne hsum
        have hle0 := hm_lb y₀
          (by rw [canonicalProbSkeletonSphereSpace_support_eq_univ C]; exact Set.mem_univ _)
        have hle1 := hm_lb y₁
          (by rw [canonicalProbSkeletonSphereSpace_support_eq_univ C]; exact Set.mem_univ _)
        linarith
      have harcsin_le : Real.arcsin m_min ≤ Real.pi / 6 := by
        have h := Real.arcsin_le_arcsin hm_le_half
        have hhalf : Real.arcsin (1 / 2 : ℝ) = Real.pi / 6 := by
          rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos])
            (by linarith [Real.pi_pos])]
        rwa [hhalf] at h
      have hnonneg :
          0 ≤ (Real.pi - 2 * Real.arcsin m_min) * C.r_mid + 4 * maxVoronoiRadius C := by
        nlinarith [Real.pi_pos]
      rw [dist_self]
      exact ⟨hnonneg, by positivity⟩
    · have hbm := thm_weak_lambda_bonnet_myers_finite_arcsin M_V one_pos (by positivity) hK_pos
        (by norm_num : (1 : ℝ) < 2) hm_fin hm_min_pos hm_lb hweak_lam
        (by rw [canonicalProbSkeletonSphereSpace_support_eq_univ C]; exact Set.mem_univ _)
        (by rw [canonicalProbSkeletonSphereSpace_support_eq_univ C]; exact Set.mem_univ _) heq
      dsimp only at hbm
      have h21 : (2 : ℝ) - 1 = 1 := by norm_num
      have hsq1 : Real.sqrt ((1 : ℝ) / (1 / C.r_mid ^ 2)) = C.r_mid := by
        rw [div_div_eq_mul_div, one_mul, div_one, Real.sqrt_sq hmid.le]
      simp only [hm_univ, div_one, h21, hsq1, Real.rpow_one, one_mul] at hbm
      exact ⟨hbm.1.trans_eq (by ring), hbm.2.trans_eq (by ring)⟩
  have hdiam_arc :
      Metric.diam (Set.univ : Set (canonicalProbVoronoiDiscretization C).NetCarrier) ≤
      (Real.pi - 2 * Real.arcsin m_min) * C.r_mid + 4 * maxVoronoiRadius C :=
    Metric.diam_le_of_forall_dist_le (by
      obtain ⟨v₀⟩ :=
        (inferInstance : Nonempty (canonicalProbVoronoiDiscretization C).NetCarrier)
      exact dist_nonneg.trans (harcsin_pair v₀ v₀).1)
    fun x₀ _ x₁ _ ↦ (harcsin_pair x₀ x₁).1
  have hdiam_strict_0 :
      Metric.diam (Set.univ : Set (canonicalProbVoronoiDiscretization C).NetCarrier) <
      Real.pi * C.r_mid + 4 * maxVoronoiRadius C := by
    have harc_pos : 0 < Real.arcsin m_min := Real.arcsin_pos.mpr hm_min_pos
    calc Metric.diam (Set.univ : Set (canonicalProbVoronoiDiscretization C).NetCarrier)
        ≤ (Real.pi - 2 * Real.arcsin m_min) * C.r_mid + 4 * maxVoronoiRadius C := hdiam_arc
      _ < Real.pi * C.r_mid + 4 * maxVoronoiRadius C := by nlinarith
  have hdiam_strict_s :
      Metric.diam (Set.univ : Set (canonicalProbVoronoiDiscretization C).NetCarrier) <
      Real.pi * C.r_mid + Real.sqrt (8 * Real.pi * C.r_mid * maxVoronoiRadius C) := by
    linarith [hdiam_strict_0, hh0_lt_hs]
  exact ⟨hcor.1, hcor.2.1, hcor.2.2.1, hcor.2.2.2.1,
    ⟨hcor.2.2.2.2.1, hcor.2.2.2.2.2, hm_min_pos, hdiam_arc, hdiam_strict_0, hh0_lt_hs,
      hdiam_strict_s⟩⟩

end CanonicalMidsphere2026

/-! ### 4. Remark 3 (`rem_pushforward_vs_rough_cd`): Direct Voronoi Pushforward Comparison -/

section PushforwardVsRoughCD

open Function

-- tier: T1
private theorem boltzmannEntropy_liftMeasure_sphere {X Y : Type*}
    [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y] [DiscreteMeasurableSpace Y]
    {m : Measure X} [IsProbabilityMeasure m]
    (A : Y → Set X) (hAm : ∀ y, MeasurableSet (A y))
    (hAd : Pairwise (Disjoint on A)) (hAu : (⋃ y, A y) = Set.univ)
    (hApos : ∀ y, 0 < m (A y))
    (ν : Measure Y) [IsProbabilityMeasure ν] :
    let Φ := partProj A hAu
    let m_Y := ∑ y : Y, m (A y) • Measure.dirac y
    let ν_lift := liftMeasure m A ν
    IsProbabilityMeasure ν_lift ∧
    ν_lift.map Φ = ν ∧
    TauCeti.boltzmannEntropy m ν_lift = TauCeti.boltzmannEntropy m_Y ν := by
  classical
  dsimp only
  set Φ := partProj A hAu
  set m_Y : Measure Y := ∑ y : Y, m (A y) • Measure.dirac y
  set ν_lift := liftMeasure m A ν
  have hΦ_meas : Measurable Φ := measurable_partProj hAm hAd hAu
  have hcell : ∀ y, ν_lift (A y) = ν {y} := fun y ↦ by
    dsimp only [ν_lift]
    rw [liftMeasure, withDensity_apply _ (hAm y)]
    have heq : ∀ x ∈ A y, liftDensity m A ν x = ν {y} / m (A y) := fun x hx ↦ by
      unfold liftDensity
      rw [Finset.sum_eq_single y (fun y' _ hy' ↦
        Set.indicator_of_notMem (Set.disjoint_left.mp (hAd hy'.symm) hx) _)
        (fun hy ↦ (hy (Finset.mem_univ y)).elim), Set.indicator_of_mem hx]
    rw [setLIntegral_congr_fun (hAm y) heq, setLIntegral_const,
      ENNReal.div_mul_cancel (hApos y).ne' (measure_ne_top m (A y))]
  have hmap_ν : ν_lift.map Φ = ν := by
    ext S hS
    rw [Measure.map_apply hΦ_meas hS]
    have hpre_union : Φ ⁻¹' S = ⋃ y ∈ S.toFinset, A y := by
      ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_toFinset, exists_prop]
      constructor
      · intro hx; exact ⟨Φ x, hx, partProj_mem hAu x⟩
      · rintro ⟨y, hyS, hxy⟩
        have heq : Φ x = y := by
          have hx1 := partProj_mem hAu x
          by_contra hne
          exact (Set.disjoint_left.mp (hAd hne) hx1) hxy
        rwa [heq]
    rw [hpre_union, measure_biUnion_finset (fun y₁ _ y₂ _ hne ↦ hAd hne) (fun y _ ↦ hAm y)]
    have hsum_dirac : (∑ y : Y, (ν {y} • Measure.dirac y) S) = ∑ y ∈ S.toFinset, ν {y} := by
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hS, Set.indicator_apply,
        Pi.one_apply, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext y; simp) fun _ _ ↦ rfl
    have hs := congrArg (fun μ : Measure Y ↦ μ S) (Measure.sum_smul_dirac ν)
    have hsum_univ : (∑ y : Y, (ν {y} • Measure.dirac y) S) = ν S := by
      rw [← VoronoiDiscretization.measure_finset_sum_apply Finset.univ _ S]
      simpa [tsum_fintype] using hs
    rw [Finset.sum_congr rfl (fun y _ ↦ hcell y), ← hsum_dirac, hsum_univ]
  have hprob_lift : IsProbabilityMeasure ν_lift := by
    refine ⟨?_⟩
    have h1 := congrArg (fun μ : Measure Y ↦ μ Set.univ) hmap_ν
    rw [Measure.map_apply hΦ_meas MeasurableSet.univ, Set.preimage_univ,
      measure_univ (μ := ν)] at h1
    exact h1
  have hac_lift : ν_lift ≪ m := withDensity_absolutelyContinuous m (liftDensity m A ν)
  have hrn_lift : ν_lift.rnDeriv m =ᵐ[m] liftDensity m A ν :=
    Measure.rnDeriv_withDensity m (Finset.measurable_sum Finset.univ fun y _ ↦
      measurable_const.indicator (hAm y))
  have hmY_eq_map : m_Y = m.map Φ := by
    ext S hS
    rw [Measure.map_apply hΦ_meas hS]
    have hpre_union : Φ ⁻¹' S = ⋃ y ∈ S.toFinset, A y := by
      ext x; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_toFinset, exists_prop]
      constructor
      · intro hx; exact ⟨Φ x, hx, partProj_mem hAu x⟩
      · rintro ⟨y, hyS, hxy⟩
        have heq : Φ x = y := by
          have hx1 := partProj_mem hAu x
          by_contra hne
          exact (Set.disjoint_left.mp (hAd hne) hx1) hxy
        rwa [heq]
    rw [hpre_union, measure_biUnion_finset (fun y₁ _ y₂ _ hne ↦ hAd hne) (fun y _ ↦ hAm y)]
    simp only [m_Y, VoronoiDiscretization.measure_finset_sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hS]
    rw [← Finset.sum_subset (Finset.subset_univ S.toFinset) fun y _ hy ↦ by
      have hy' : y ∉ S := by simpa using hy
      simp [hy']]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    simp [Set.mem_toFinset.mp hy]
  have hm_Y_pos : ∀ y : Y, 0 < m_Y {y} := fun y ↦ by
    simp only [m_Y, VoronoiDiscretization.measure_finset_sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply]
    rw [Finset.sum_eq_single y (fun y' _ hy' ↦ by simp [hy'.symm])
      (fun hy ↦ (hy (Finset.mem_univ y)).elim)]
    simpa using hApos y
  have hm_Y_sing : ∀ y : Y, m_Y {y} = m (A y) := fun y ↦ by
    simp only [m_Y, VoronoiDiscretization.measure_finset_sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply]
    rw [Finset.sum_eq_single y (fun y' _ hy' ↦ by simp [hy'.symm])
      (fun hy ↦ (hy (Finset.mem_univ y)).elim)]
    simp
  have : IsFiniteMeasure m_Y := isFiniteMeasure_sum_smul_dirac m A
  have hac_Y : ν ≪ m_Y := by
    intro S hmS
    have hS_meas : MeasurableSet S := DiscreteMeasurableSpace.forall_measurableSet S
    have hzero : ∀ y ∈ S, ν {y} = 0 := fun y hyS ↦ by
      exfalso
      have hm0 : m_Y {y} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hyS) hmS
      exact (hm_Y_pos y).ne' hm0
    have hs := congrArg (fun μ : Measure Y ↦ μ S) (Measure.sum_smul_dirac ν)
    rw [Measure.sum_apply _ hS_meas, tsum_fintype] at hs
    rw [← hs]
    exact Finset.sum_eq_zero fun y _ ↦ by
      by_cases hy : y ∈ S
      · simp [hzero y hy]
      · simp [smul_apply, Measure.dirac_apply' y hS_meas, hy]
  have hrn_Y : ∀ y : Y, ν.rnDeriv m_Y y = ν {y} / m (A y) := fun y ↦ by
    have hwd := congrArg (fun μ : Measure Y ↦ μ {y}) (Measure.withDensity_rnDeriv_eq ν m_Y hac_Y)
    rw [withDensity_apply _ (measurableSet_singleton y), Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac' _ (Measure.measurable_rnDeriv ν m_Y),
      smul_eq_mul, mul_comm] at hwd
    rw [← hm_Y_sing y, ← hwd, div_eq_mul_inv, mul_assoc,
      ENNReal.mul_inv_cancel (hm_Y_pos y).ne' (measure_ne_top m_Y {y}), mul_one]
  have hrn_comp : ν_lift.rnDeriv m =ᵐ[m] fun x ↦ ν.rnDeriv m_Y (Φ x) := by
    filter_upwards [hrn_lift] with x hx
    rw [hx]
    have hxU : x ∈ ⋃ y, A y := hAu ▸ Set.mem_univ x
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hxU
    have hΦx : Φ x = y := by
      have hx1 := partProj_mem hAu x
      by_contra hne
      exact (Set.disjoint_left.mp (hAd hne) hx1) hy
    have hld : liftDensity m A ν x = ν {y} / m (A y) := by
      unfold liftDensity
      rw [Finset.sum_eq_single y (fun y' _ hy' ↦
        Set.indicator_of_notMem (Set.disjoint_left.mp (hAd hy'.symm) hy) _)
        (fun h ↦ (h (Finset.mem_univ y)).elim), Set.indicator_of_mem hy]
    rw [hΦx, hld, hrn_Y y]
  have hEnt_eq : TauCeti.boltzmannEntropy m ν_lift = TauCeti.boltzmannEntropy m_Y ν := by
    rw [TauCeti.boltzmannEntropy_of_absolutelyContinuous hac_lift,
      TauCeti.boltzmannEntropy_of_absolutelyContinuous hac_Y]
    let g_pos : Y → ℝ≥0∞ := fun y ↦
      ENNReal.ofReal ((ν.rnDeriv m_Y y).toReal * Real.log (ν.rnDeriv m_Y y).toReal)
    let g_neg : Y → ℝ≥0∞ := fun y ↦
      ENNReal.ofReal (-((ν.rnDeriv m_Y y).toReal * Real.log (ν.rnDeriv m_Y y).toReal))
    have hg_pos : Measurable g_pos := measurable_of_countable g_pos
    have hg_neg : Measurable g_neg := measurable_of_countable g_neg
    have hpos : ∫⁻ x, ENNReal.ofReal
        (((ν_lift.rnDeriv m x).toReal * Real.log (ν_lift.rnDeriv m x).toReal)) ∂m =
        ∫⁻ y, g_pos y ∂m_Y := by
      calc _ = ∫⁻ x, g_pos (Φ x) ∂m :=
            lintegral_congr_ae (hrn_comp.mono fun x hx ↦ by dsimp only [g_pos]; rw [hx])
        _ = ∫⁻ y, g_pos y ∂(m.map Φ) := (lintegral_map hg_pos hΦ_meas).symm
        _ = ∫⁻ y, g_pos y ∂m_Y := by rw [hmY_eq_map]
    have hneg : ∫⁻ x, ENNReal.ofReal
        (-(((ν_lift.rnDeriv m x).toReal * Real.log (ν_lift.rnDeriv m x).toReal))) ∂m =
        ∫⁻ y, g_neg y ∂m_Y := by
      calc _ = ∫⁻ x, g_neg (Φ x) ∂m :=
            lintegral_congr_ae (hrn_comp.mono fun x hx ↦ by dsimp only [g_neg]; rw [hx])
        _ = ∫⁻ y, g_neg y ∂(m.map Φ) := (lintegral_map hg_neg hΦ_meas).symm
        _ = ∫⁻ y, g_neg y ∂m_Y := by rw [hmY_eq_map]
    by_cases htop : ∫⁻ y, ENNReal.ofReal
        ((ν.rnDeriv m_Y y).toReal * Real.log (ν.rnDeriv m_Y y).toReal) ∂m_Y = ∞
    · rw [TauCeti.potentialEnergy_eq_top_iff.mpr (hpos.trans htop),
        TauCeti.potentialEnergy_eq_top_iff.mpr htop]
    · rw [TauCeti.potentialEnergy_of_lintegral_ne_top (hpos ▸ htop),
        TauCeti.potentialEnergy_of_lintegral_ne_top htop, hpos, hneg]
  exact ⟨hprob_lift, hmap_ν, hEnt_eq⟩

-- tier: T1
private theorem curvatureDimensionInfinity_to_roughLambdaCurvP2
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [BorelSpace X]
    (M : TauCeti.MetricMeasureSpace X) [IsProbabilityMeasure M.reference]
    {K : ℝ} (hK : 0 ≤ K) (hCD : M.CurvatureDimensionInfinity K) :
    RoughLambdaCurvP2 M 1 0 K := by
  intro μ₀ μ₁ _ _ hE₀ hE₁ t ht
  obtain ⟨γ, hγ_geod, hγ_conv⟩ := hCD.exists_isGeodesicSegment_convexAlong hE₀ hE₁
  have hconv_ineq := TauCeti.convexAlong_def.mp hγ_conv t ht
  rw [hγ_geod.source, hγ_geod.target] at hconv_ineq
  have hEt_ne_top :
      TauCeti.boltzmannEntropy M.reference ((γ t : ProbabilityMeasure X) : Measure X) ≠ ⊤ := by
    intro htop
    have hbot0 := TauCeti.boltzmannEntropy_ne_bot (m := M.reference)
      (μ := ((μ₀ : ProbabilityMeasure X) : Measure X))
    have hbot1 := TauCeti.boltzmannEntropy_ne_bot (m := M.reference)
      (μ := ((μ₁ : ProbabilityMeasure X) : Measure X))
    cases ha : TauCeti.boltzmannEntropy M.reference ((μ₀ : ProbabilityMeasure X) : Measure X) with
    | bot => exact absurd ha hbot0
    | top => exact absurd ha hE₀
    | coe a =>
      cases hb : TauCeti.boltzmannEntropy M.reference ((μ₁ : ProbabilityMeasure X) : Measure X) with
      | bot => exact absurd hb hbot1
      | top => exact absurd hb hE₁
      | coe b =>
        rw [htop, ha, hb] at hconv_ineq
        norm_cast at hconv_ineq
  have hac_t : ((γ t : ProbabilityMeasure X) : Measure X) ≪ M.reference := by
    by_contra hnot
    exact hEt_ne_top (TauCeti.boltzmannEntropy_of_not_absolutelyContinuous hnot)
  have hmid : IsLambdaRoughIntermediate 1 0 μ₀ μ₁ t (γ t) := by
    rw [isLambdaRoughIntermediate_one_iff]
    refine ⟨?_, ?_⟩
    · rw [hγ_geod.dist_source_apply ht, add_zero]
    · rw [hγ_geod.dist_apply_target ht, add_zero]
  have hW_le : perturbedWassersteinLambdaSigned K 1 0
      ((μ₀ : ProbabilityMeasure X) : Measure X)
      ((μ₁ : ProbabilityMeasure X) : Measure X) ≤ dist μ₀ μ₁ := by
    rw [perturbedWassersteinLambdaSigned, ite_eq_left hK, perturbedWassersteinLambdaPlus_one]
    exact perturbedWassersteinPlus_le le_rfl μ₀ μ₁
  have hW_sq_le : perturbedWassersteinLambdaSigned K 1 0
      ((μ₀ : ProbabilityMeasure X) : Measure X)
      ((μ₁ : ProbabilityMeasure X) : Measure X) ^ 2 ≤ dist μ₀ μ₁ ^ 2 := by
    apply pow_le_pow_left₀ _ hW_le 2
    rw [perturbedWassersteinLambdaSigned, ite_eq_left hK]
    exact ENNReal.toReal_nonneg
  have hfac : 0 ≤ K / 2 * t * (1 - t) := by
    have ht01 : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
    have : K / 2 * t * (1 - t) = K / 2 * (t * (1 - t)) := by ring
    rw [this]
    exact mul_nonneg (div_nonneg hK zero_le_two) ht01
  have hpen_le : ((K / 2 * t * (1 - t) *
      (perturbedWassersteinLambdaSigned K 1 0
        ((μ₀ : ProbabilityMeasure X) : Measure X)
        ((μ₁ : ProbabilityMeasure X) : Measure X)) ^ 2 : ℝ) : EReal) ≤
      ((K / 2 * t * (1 - t) * dist μ₀ μ₁ ^ 2 : ℝ) : EReal) := by
    rw [EReal.coe_le_coe_iff]
    exact mul_le_mul_of_nonneg_left hW_sq_le hfac
  exact ⟨γ t, hac_t, hmid, hconv_ineq.trans (EReal.sub_le_sub le_rfl hpen_le)⟩

/-- **Remark 3 (`rem_pushforward_vs_rough_cd`, `rem:pushforward-vs-rough-cd`)**:
on `(V', d_S, m_V^S)`, the Voronoi map `T : S^{d-1}(p₀, ρ) → V'` sending each `A_v^S` to `v`
moves points by at most `R_S` and satisfies `T_# m_S = m_V^S`; lifting `ν` to `ν̃` preserves
Boltzmann entropy and transfers the continuum spherical bounds of `SphereProbMMS` with `2 R_S`
error (Talagrand, Lévy–Gromov concentration, McShane exponential integrability, and ambient
diameter `diam(V', d_S) ≤ π ρ`). -/
theorem rem_pushforward_vs_rough_cd {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {ρ : ℝ} (hρ : 0 < ρ) :
    let hd1 : 1 ≤ d := by omega
    let c' := sphereCenterDim hd1 p₀
    let M_sph := SphereProbMMS (d - 1) c' ρ hρ
    let D_disc := sphericalVoronoiDiscretization P hd hp₀ hρ
    let M_S := sphericalVertexMMS P hd hp₀ hρ
    let R_S := sphericalVoronoiRadius P hd hp₀ hρ
    let K_S := ((d : ℝ) - 2) / ρ ^ 2
    let T : RoundSphere (d - 1) c' ρ → D_disc.NetCarrier :=
      partProj D_disc.carrierCell D_disc.iUnion_carrierCell
    Measurable T ∧
    (∀ u : RoundSphere (d - 1) c' ρ, dist u (T u : RoundSphere (d - 1) c' ρ) ≤ R_S) ∧
    M_sph.reference.map T = M_S.reference ∧
    (∀ (ν : Measure D_disc.NetCarrier) [IsProbabilityMeasure ν],
      let ν_lift := liftMeasure M_sph.reference D_disc.carrierCell ν
      IsProbabilityMeasure ν_lift ∧
      ν_lift.map T = ν ∧
      TauCeti.boltzmannEntropy M_sph.reference ν_lift =
        TauCeti.boltzmannEntropy M_S.reference ν ∧
      (TauCeti.wassersteinEDist 2 ν M_S.reference).toReal ≤
        Real.sqrt (2 * (TauCeti.boltzmannEntropy M_S.reference ν).toReal / K_S) + 2 * R_S) ∧
    (∀ {A : Set D_disc.NetCarrier}, 1 / 2 ≤ (M_S.reference A).toReal → ∀ r : ℝ,
      1 - (M_S.reference (Metric.thickening r A)).toReal ≤
        roughConcentrationFn M_sph (r - 2 * R_S)) ∧
    (∀ {φ : D_disc.NetCarrier → ℝ} {L : ℝ}, 0 ≤ L →
      (∀ x y : D_disc.NetCarrier, |φ x - φ y| ≤ L * dist x y) →
      ∀ {ξ : ℝ}, 0 < ξ →
        ∫ v, Real.exp (ξ * φ v) ∂M_S.reference ≤
          Real.exp (ξ * ∫ v, φ v ∂M_S.reference + ξ ^ 2 * L ^ 2 / (2 * K_S) +
            2 * ξ * L * R_S)) ∧
    Metric.diam (Set.univ : Set D_disc.NetCarrier) ≤ Real.pi * ρ := by
  dsimp only
  have hd1 : 1 ≤ d := by omega
  set c' := sphereCenterDim hd1 p₀
  set M_sph := SphereProbMMS (d - 1) c' ρ hρ
  set D_disc := sphericalVoronoiDiscretization P hd hp₀ hρ
  set M_S := sphericalVertexMMS P hd hp₀ hρ
  set R_S := sphericalVoronoiRadius P hd hp₀ hρ
  set K_S := ((d : ℝ) - 2) / ρ ^ 2
  set T : RoundSphere (d - 1) c' ρ → D_disc.NetCarrier :=
    partProj D_disc.carrierCell D_disc.iUnion_carrierCell
  have hT_meas : Measurable T := measurable_partProj D_disc.measurableSet_carrierCell
    D_disc.pairwise_disjoint_carrierCell D_disc.iUnion_carrierCell
  have hT_dist : ∀ u : RoundSphere (d - 1) c' ρ,
      dist u (T u : RoundSphere (d - 1) c' ρ) ≤ R_S := fun u ↦ by
    have hu := partProj_mem D_disc.iUnion_carrierCell u
    obtain ⟨i, hi_eq⟩ : ∃ i : Fin D_disc.k, D_disc.netPoint i = T u := by
      rcases T u with ⟨_, ⟨i, rfl⟩⟩; exact ⟨i, rfl⟩
    rw [dist_comm]
    change dist ((T u : D_disc.NetCarrier) : RoundSphere (d - 1) c' ρ) u ≤ R_S
    rw [← hi_eq]
    change u ∈ D_disc.cell (D_disc.netEquiv.symm (T u)) at hu
    rw [D_disc.netEquiv.symm_apply_eq.mpr hi_eq.symm] at hu
    exact D_disc.dist_le_radius i u hu
  have hmap_ref : M_sph.reference.map T = M_S.reference := by
    rw [show M_S.reference = D_disc.discreteMeasure from
      TauCeti.MetricMeasureSpace.reference_ofFinite _, D_disc.discreteMeasure_eq_sum_carrierCell]
    exact map_partProj_eq_sum_smul_dirac M_sph.reference D_disc.measurableSet_carrierCell
      D_disc.pairwise_disjoint_carrierCell D_disc.iUnion_carrierCell
  have hprob_sph : IsProbabilityMeasure M_sph.reference :=
    isProbabilityMeasure_roundSphereProbMeasure (d - 1) c' hρ
  have hApos : ∀ y : D_disc.NetCarrier, 0 < M_sph.reference (D_disc.carrierCell y) := fun y ↦
    D_disc.cellMass_pos (D_disc.netEquiv.symm y)
  obtain ⟨hCD_sph, hCDinf_sph⟩ := sphereProbMMS_dim_curvatureDimension hd p₀ hρ
  obtain ⟨hK_pos, hRS_bd, hDS_bd, _, _, _, _, _, _, _, _⟩ :=
    (thm_calibrated_rough_curvature_v7 P hd).2 hp₀ hρ
  have hR_nn : 0 ≤ R_S := hRS_bd.1.le
  have hcurv_sph : RoughLambdaCurvP2 M_sph 1 0 K_S :=
    curvatureDimensionInfinity_to_roughLambdaCurvP2 M_sph hK_pos.le hCDinf_sph
  have hBS_sph := thm_BS_B_positive_consequences_lambda M_sph
  let _ : BoundedSpace (RoundSphere (d - 1) c' ρ) := ⟨isCompact_univ.isBounded⟩
  refine ⟨hT_meas, hT_dist, hmap_ref, ?_, ?_, ?_, hDS_bd.2⟩
  · -- (1) Lifting `ν` & `2 R_S`-Talagrand:
    intro ν _
    have hl :=
      boltzmannEntropy_liftMeasure_sphere D_disc.carrierCell D_disc.measurableSet_carrierCell
      D_disc.pairwise_disjoint_carrierCell D_disc.iUnion_carrierCell hApos ν
    have hM_S_eq : (∑ y : D_disc.NetCarrier,
        M_sph.reference (D_disc.carrierCell y) • Measure.dirac y) = M_S.reference := by
      rw [show M_S.reference = D_disc.discreteMeasure from
        TauCeti.MetricMeasureSpace.reference_ofFinite _,
        D_disc.discreteMeasure_eq_sum_carrierCell]
    rw [hM_S_eq] at hl
    obtain ⟨hprob_lift, hmap_lift, hEnt_lift⟩ := hl
    set ν_lift := liftMeasure M_sph.reference D_disc.carrierCell ν
    have hne_top : TauCeti.boltzmannEntropy M_sph.reference ν_lift ≠ ⊤ := by
      rw [hEnt_lift, (finite_discrete_entropies M_S.reference ν
        (sphericalVertexMMS_singleton_pos P hd hp₀ hρ)).2.2.2]
      exact EReal.coe_ne_top _
    have hT_sph := (hBS_sph.1 le_rfl le_rfl hK_pos hcurv_sph ν_lift hne_top).2.2
    rw [one_mul, one_mul, perturbedWassersteinLambdaPlus_one] at hT_sph
    let u₀ : RoundSphere (d - 1) c' ρ := D_disc.pts ⟨0, D_disc.hk⟩
    have hfm_ν : TauCeti.HasFiniteMoment 2 ν_lift :=
      TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded u₀ isCompact_univ.isBounded
        (ae_of_all _ fun _ ↦ Set.mem_univ _)
    have hfm_m : TauCeti.HasFiniteMoment 2 M_sph.reference :=
      TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded u₀ isCompact_univ.isBounded
        (ae_of_all _ fun _ ↦ Set.mem_univ _)
    let νW : TauCeti.WassersteinSpace 2 (RoundSphere (d - 1) c' ρ) :=
      TauCeti.WassersteinSpace.mk ⟨ν_lift, hprob_lift⟩ hfm_ν
    let mW : TauCeti.WassersteinSpace 2 (RoundSphere (d - 1) c' ρ) :=
      TauCeti.WassersteinSpace.mk ⟨M_sph.reference, hprob_sph⟩ hfm_m
    have hνW_eq :
        ((νW : ProbabilityMeasure (RoundSphere (d - 1) c' ρ)) : Measure _) = ν_lift :=
      congrArg ProbabilityMeasure.toMeasure
        (TauCeti.WassersteinSpace.coe_mk ⟨ν_lift, hprob_lift⟩ hfm_ν)
    have hmW_eq :
        ((mW : ProbabilityMeasure (RoundSphere (d - 1) c' ρ)) : Measure _) = M_sph.reference :=
      congrArg ProbabilityMeasure.toMeasure
        (TauCeti.WassersteinSpace.coe_mk ⟨M_sph.reference, hprob_sph⟩ hfm_m)
    have hfin_W : TauCeti.wassersteinEDist 2 ν_lift M_sph.reference ≠ ⊤ := by
      have hne := TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist νW mW
      rwa [hνW_eq, hmW_eq] at hne
    have hW0_eq : (TauCeti.wassersteinEDist 2 ν_lift M_sph.reference).toReal ≤
        perturbedWassersteinPlus 0 ν_lift M_sph.reference := by
      have h1 := le_perturbedWassersteinPlus_add (X := RoundSphere (d - 1) c' ρ) le_rfl νW mW
      rw [TauCeti.WassersteinSpace.dist_def, hνW_eq, hmW_eq, add_zero] at h1
      exact h1
    have hW_lift_bd : (TauCeti.wassersteinEDist 2 ν_lift M_sph.reference).toReal ≤
        Real.sqrt (2 * (TauCeti.boltzmannEntropy M_S.reference ν).toReal / K_S) := by
      rw [← hEnt_lift]
      exact hW0_eq.trans hT_sph
    obtain ⟨q_opt, hq_coup_opt, hq_opt_eq⟩ :=
      TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist (p := (2 : ℝ≥0∞))
        (by norm_num) (by norm_num) ν_lift M_sph.reference
        ⟨ν_lift.prod M_sph.reference, TauCeti.isCoupling_prod _ _⟩
    have hq_coup : TauCeti.IsCoupling (q_opt.map (Prod.map T T)) ν M_S.reference := by
      refine ⟨?_, ?_⟩
      · rw [Measure.fst, Measure.map_map measurable_fst (hT_meas.prodMap hT_meas)]
        change (q_opt.map (T ∘ Prod.fst)) = ν
        rw [← Measure.map_map hT_meas measurable_fst, ← Measure.fst, hq_coup_opt.fst_eq,
          hmap_lift]
      · rw [Measure.snd, Measure.map_map measurable_snd (hT_meas.prodMap hT_meas)]
        change (q_opt.map (T ∘ Prod.snd)) = M_S.reference
        rw [← Measure.map_map hT_meas measurable_snd, ← Measure.snd, hq_coup_opt.snd_eq,
          hmap_ref]
    have hW_ed_le : TauCeti.wassersteinEDist 2 ν M_S.reference ≤
        TauCeti.wassersteinEDist 2 ν_lift M_sph.reference + ENNReal.ofReal (2 * R_S) := by
      have h1 := TauCeti.wassersteinEDist_le hq_coup 2
      have hmap_lp : eLpNorm (fun z : D_disc.NetCarrier × D_disc.NetCarrier ↦ edist z.1 z.2) 2
          (q_opt.map (Prod.map T T)) =
          eLpNorm (fun w : RoundSphere (d - 1) c' ρ × RoundSphere (d - 1) c' ρ ↦
            edist (T w.1) (T w.2)) 2 q_opt :=
        eLpNorm_map_measure measurable_edist.aestronglyMeasurable
          (hT_meas.prodMap hT_meas).aemeasurable
      have hpt : ∀ w : RoundSphere (d - 1) c' ρ × RoundSphere (d - 1) c' ρ,
          edist (T w.1) (T w.2) ≤ edist w.1 w.2 + ENNReal.ofReal (2 * R_S) := fun w ↦ by
        rw [edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have htri : dist (T w.1 : RoundSphere (d - 1) c' ρ) (T w.2 : RoundSphere (d - 1) c' ρ) ≤
            dist w.1 w.2 + 2 * R_S := by
          have d1 := hT_dist w.1
          have d2 := hT_dist w.2
          rw [dist_comm] at d1
          calc dist (T w.1 : RoundSphere (d - 1) c' ρ) (T w.2 : RoundSphere (d - 1) c' ρ)
              ≤ dist (T w.1 : RoundSphere (d - 1) c' ρ) w.1 + dist w.1 w.2 +
                  dist w.2 (T w.2 : RoundSphere (d - 1) c' ρ) := dist_triangle4 _ _ _ _
            _ ≤ R_S + dist w.1 w.2 + R_S := add_le_add (add_le_add d1 le_rfl) d2
            _ = dist w.1 w.2 + 2 * R_S := by ring
        exact htri
      have hT_edist_aesm : AEStronglyMeasurable
          (fun w : RoundSphere (d - 1) c' ρ × RoundSphere (d - 1) c' ρ ↦ edist (T w.1) (T w.2))
          q_opt :=
        (measurable_edist.comp (hT_meas.prodMap hT_meas)).aestronglyMeasurable
      have hprob_q : IsProbabilityMeasure q_opt := hq_coup_opt.isProbabilityMeasure
      have hconst : eLpNorm (fun _ : RoundSphere (d - 1) c' ρ × RoundSphere (d - 1) c' ρ ↦
          ENNReal.ofReal (2 * R_S)) 2 q_opt = ENNReal.ofReal (2 * R_S) := by
        rw [eLpNorm_const _ (by norm_num : (2 : ℝ≥0∞) ≠ 0) (IsProbabilityMeasure.ne_zero _)]
        simp
      have hopt_lp : eLpNorm (fun w : RoundSphere (d - 1) c' ρ × RoundSphere (d - 1) c' ρ ↦
          edist w.1 w.2) 2 q_opt = TauCeti.wassersteinEDist 2 ν_lift M_sph.reference :=
        hq_opt_eq
      calc TauCeti.wassersteinEDist 2 ν M_S.reference
          ≤ eLpNorm (fun z : D_disc.NetCarrier × D_disc.NetCarrier ↦ edist z.1 z.2) 2
              (q_opt.map (Prod.map T T)) := h1
        _ = eLpNorm (fun w ↦ edist (T w.1) (T w.2)) 2 q_opt := hmap_lp
        _ ≤ eLpNorm (fun w ↦ edist w.1 w.2) 2 q_opt +
              eLpNorm (fun _ ↦ ENNReal.ofReal (2 * R_S)) 2 q_opt := by
            refine (eLpNorm_mono_eNorm hT_edist_aesm fun w ↦ ?_).trans
              (eLpNorm_add_le one_le_two)
            simp only [eNorm_eq_self, Pi.add_apply]
            exact hpt w
        _ = TauCeti.wassersteinEDist 2 ν_lift M_sph.reference + ENNReal.ofReal (2 * R_S) := by
            rw [hopt_lp, hconst]
    have hW_real_le : (TauCeti.wassersteinEDist 2 ν M_S.reference).toReal ≤
        (TauCeti.wassersteinEDist 2 ν_lift M_sph.reference).toReal + 2 * R_S := by
      have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_W, ENNReal.ofReal_ne_top⟩)
        hW_ed_le
      rwa [ENNReal.toReal_add hfin_W ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)] at h1
    exact ⟨hprob_lift, hmap_lift, hEnt_lift,
      hW_real_le.trans (add_le_add hW_lift_bd le_rfl)⟩
  · -- (2) Lévy–Gromov `2 R_S` concentration:
    intro A hA2 r
    let A_sph : Set (RoundSphere (d - 1) c' ρ) := T ⁻¹' A
    have hA_sph_meas : MeasurableSet A_sph :=
      (DiscreteMeasurableSpace.forall_measurableSet A).preimage hT_meas
    have hA_sph_half : 1 / 2 ≤ (M_sph.reference A_sph).toReal := by
      have heq : M_sph.reference A_sph = M_S.reference A := by
        rw [← hmap_ref,
          Measure.map_apply hT_meas (DiscreteMeasurableSpace.forall_measurableSet A)]
      rwa [heq]
    have hthick_sub :
        Metric.thickening (r - 2 * R_S) A_sph ⊆ T ⁻¹' (Metric.thickening r A) := by
      intro u hu
      obtain ⟨u₀, hu₀, hdist_u⟩ := Metric.mem_thickening_iff.mp hu
      refine Metric.mem_thickening_iff.mpr ⟨T u₀, hu₀, ?_⟩
      change dist (T u : RoundSphere (d - 1) c' ρ) (T u₀ : RoundSphere (d - 1) c' ρ) < r
      have d1 := hT_dist u
      have d2 := hT_dist u₀
      rw [dist_comm] at d1
      linarith [dist_triangle4 (T u : RoundSphere (d - 1) c' ρ) u u₀
        (T u₀ : RoundSphere (d - 1) c' ρ)]
    have hm_le : M_sph.reference (Metric.thickening (r - 2 * R_S) A_sph) ≤
        M_S.reference (Metric.thickening r A) := by
      have heq : M_S.reference (Metric.thickening r A) =
          M_sph.reference (T ⁻¹' Metric.thickening r A) := by
        rw [← hmap_ref, Measure.map_apply hT_meas
          (DiscreteMeasurableSpace.forall_measurableSet _)]
      rw [heq]
      exact measure_mono hthick_sub
    have hsub_le : 1 - (M_S.reference (Metric.thickening r A)).toReal ≤
        1 - (M_sph.reference (Metric.thickening (r - 2 * R_S) A_sph)).toReal := by
      have h1 := ENNReal.toReal_mono (measure_ne_top _ _) hm_le
      linarith
    have hbdd : BddAbove {x : ℝ | ∃ B : Set (RoundSphere (d - 1) c' ρ),
        MeasurableSet B ∧ 1 / 2 ≤ (M_sph.reference B).toReal ∧
        x = 1 - (M_sph.reference (Metric.thickening (r - 2 * R_S) B)).toReal} := by
      refine ⟨1, ?_⟩
      rintro _ ⟨B, _, _, rfl⟩
      linarith [ENNReal.toReal_nonneg (a := M_sph.reference (Metric.thickening (r - 2 * R_S) B))]
    exact hsub_le.trans (le_csSup hbdd ⟨A_sph, hA_sph_meas, hA_sph_half, rfl⟩)
  · -- (3) McShane `2 * ξ * L * R_S` exponential integrability:
    intro φ L hL hφ_lip ξ hξ
    let φ_tilde : RoundSphere (d - 1) c' ρ → ℝ := fun u ↦
      Finset.univ.inf' Finset.univ_nonempty
        (fun v : D_disc.NetCarrier ↦ φ v + L * dist u (v : RoundSphere (d - 1) c' ρ))
    have hφ_tilde_lip : ∀ u₁ u₂ : RoundSphere (d - 1) c' ρ,
        |φ_tilde u₁ - φ_tilde u₂| ≤ L * dist u₁ u₂ := fun u₁ u₂ ↦ by
      rw [abs_sub_le_iff]
      constructor
      · obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun w : D_disc.NetCarrier ↦ φ w + L * dist u₂ (w : RoundSphere (d - 1) c' ρ))
        have h1 : φ_tilde u₁ ≤ φ v + L * dist u₁ (v : RoundSphere (d - 1) c' ρ) :=
          Finset.inf'_le _ (Finset.mem_univ v)
        have htri := dist_triangle u₁ u₂ (v : RoundSphere (d - 1) c' ρ)
        nlinarith
      · obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
          (fun w : D_disc.NetCarrier ↦ φ w + L * dist u₁ (w : RoundSphere (d - 1) c' ρ))
        have h1 : φ_tilde u₂ ≤ φ v + L * dist u₂ (v : RoundSphere (d - 1) c' ρ) :=
          Finset.inf'_le _ (Finset.mem_univ v)
        have htri := dist_triangle u₂ u₁ (v : RoundSphere (d - 1) c' ρ)
        rw [dist_comm u₂ u₁] at htri
        nlinarith
    have hφ_tilde_cont : Continuous φ_tilde :=
      (LipschitzWith.of_dist_le_mul (K := ⟨L, hL⟩) fun u₁ u₂ ↦ by
        rw [Real.dist_eq]; exact hφ_tilde_lip u₁ u₂).continuous
    have hφ_ub : ∀ u, φ_tilde u ≤ φ (T u) + L * R_S := fun u ↦ by
      have h1 : φ_tilde u ≤ φ (T u) + L * dist u (T u : RoundSphere (d - 1) c' ρ) :=
        Finset.inf'_le _ (Finset.mem_univ (T u))
      nlinarith [hT_dist u]
    have hφ_lb : ∀ u, φ (T u) ≤ φ_tilde u + L * R_S := fun u ↦ by
      have h2 : φ (T u) - L * R_S ≤ φ_tilde u := by
        unfold φ_tilde
        rw [Finset.le_inf'_iff]
        intro v _
        have hv_lip := (abs_sub_le_iff.mp (hφ_lip (T u) v)).1
        have htri := dist_triangle (T u : RoundSphere (d - 1) c' ρ) u
          (v : RoundSphere (d - 1) c' ρ)
        have hd1 := hT_dist u
        rw [dist_comm] at hd1
        change φ (T u) - φ v ≤ L * dist (T u : RoundSphere (d - 1) c' ρ)
          (v : RoundSphere (d - 1) c' ρ) at hv_lip
        nlinarith
      linarith
    have hMGF_sph := hBS_sph.2.2.1 le_rfl le_rfl hK_pos hcurv_sph hL hφ_tilde_lip hξ
    rw [one_pow, one_mul, one_mul, zero_mul, zero_mul, add_zero] at hMGF_sph
    have hprob_S : IsProbabilityMeasure M_S.reference :=
      isProbabilityMeasure_sphericalVertexMMS P hd hp₀ hρ
    have hint_exp_S : Integrable (fun v ↦ Real.exp (ξ * φ v)) M_S.reference :=
      Integrable.of_finite
    have hint_exp_comp : Integrable (fun u ↦ Real.exp (ξ * φ (T u))) M_sph.reference := by
      rwa [← hmap_ref, integrable_map_measure hint_exp_S.aestronglyMeasurable
        hT_meas.aemeasurable] at hint_exp_S
    have hint_rhs_scale :
        Integrable (fun u ↦ Real.exp (ξ * L * R_S) * Real.exp (ξ * φ_tilde u))
        M_sph.reference :=
      hMGF_sph.1.const_mul _
    have hpt_exp : ∀ u, Real.exp (ξ * φ (T u)) ≤
        Real.exp (ξ * L * R_S) * Real.exp (ξ * φ_tilde u) := fun u ↦ by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [hφ_lb u])
    have hint_mean_S : Integrable φ M_S.reference := Integrable.of_finite
    have hint_mean_comp : Integrable (fun u ↦ φ (T u)) M_sph.reference := by
      rwa [← hmap_ref, integrable_map_measure hint_mean_S.aestronglyMeasurable
        hT_meas.aemeasurable] at hint_mean_S
    have hint_tilde : Integrable φ_tilde M_sph.reference :=
      hφ_tilde_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hmean_le :
        ∫ u, φ_tilde u ∂M_sph.reference ≤ ∫ v, φ v ∂M_S.reference + L * R_S := by
      have hsm_mean : AEStronglyMeasurable φ (M_sph.reference.map T) :=
        hmap_ref ▸ hint_mean_S.aestronglyMeasurable
      have h1 : ∫ v, φ v ∂M_S.reference = ∫ u, φ (T u) ∂M_sph.reference := by
        rw [← hmap_ref, integral_map hT_meas.aemeasurable hsm_mean]
      rw [h1]
      calc ∫ u, φ_tilde u ∂M_sph.reference
          ≤ ∫ u, (φ (T u) + L * R_S) ∂M_sph.reference :=
            integral_mono hint_tilde (hint_mean_comp.add (integrable_const _)) hφ_ub
        _ = ∫ u, φ (T u) ∂M_sph.reference + L * R_S := by
            rw [integral_add hint_mean_comp (integrable_const _), integral_const]
            simp
    have hsm_exp : AEStronglyMeasurable (fun v ↦ Real.exp (ξ * φ v)) (M_sph.reference.map T) :=
      hmap_ref ▸ hint_exp_S.aestronglyMeasurable
    calc ∫ v, Real.exp (ξ * φ v) ∂M_S.reference
        = ∫ u, Real.exp (ξ * φ (T u)) ∂M_sph.reference := by
          rw [← hmap_ref, integral_map hT_meas.aemeasurable hsm_exp]
      _ ≤ ∫ u, Real.exp (ξ * L * R_S) * Real.exp (ξ * φ_tilde u) ∂M_sph.reference :=
          integral_mono hint_exp_comp hint_rhs_scale hpt_exp
      _ = Real.exp (ξ * L * R_S) * ∫ u, Real.exp (ξ * φ_tilde u) ∂M_sph.reference :=
          integral_const_mul _ _
      _ ≤ Real.exp (ξ * L * R_S) *
            Real.exp (ξ * ∫ u, φ_tilde u ∂M_sph.reference + ξ ^ 2 * L ^ 2 / (2 * K_S)) :=
          mul_le_mul_of_nonneg_left hMGF_sph.2 (Real.exp_pos _).le
      _ = Real.exp (ξ * L * R_S +
            (ξ * ∫ u, φ_tilde u ∂M_sph.reference + ξ ^ 2 * L ^ 2 / (2 * K_S))) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (ξ * ∫ v, φ v ∂M_S.reference + ξ ^ 2 * L ^ 2 / (2 * K_S) +
            2 * ξ * L * R_S) := by
          apply Real.exp_le_exp.mpr
          nlinarith [hmean_le]

end PushforwardVsRoughCD

/-! ### 5. Theorem 19 (`thm_graph_positive_rough_cd_2026`): Bundled `RoughLambdaCurv` Transfer -/

section GraphPositiveRoughCD2026

-- tier: T1
private theorem gnomonic_vertex_radial_bilipschitz_net {d : ℕ} (P : ConvexPolytope d)
    (hd : 3 ≤ d) {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {r_in R_out ρ : ℝ}
    (hr : 0 < r_in) (hrR : r_in ≤ R_out)
    (h_in : Metric.closedBall p₀ r_in ⊆ P.carrier)
    (h_out : P.carrier ⊆ Metric.closedBall p₀ R_out) (hρ : 0 < ρ)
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

/-- **Theorem 19 (`thm_graph_positive_rough_cd_2026`, `thm:graph-positive-rough-cd`)**:
extends `cor_graph_multiplicative_rough_cd_v7` by bundling `RoughLambdaCurv` alongside weak/strong
`RoughLambdaCDGen`/`s` across Parts `(1)`, `(2)`, `(3a)`, `(3b)`, and `(3c)`. -/
theorem thm_graph_positive_rough_cd_2026 {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d) :
    let hd1 : 1 ≤ d := by omega
    let ς := boundaryStretchFactor P
    let R := boundaryVoronoiRadius P hd1
    let h_path := 4 * ς * R
    let Λ_G := graphLambdaScale P
    let h_G := graphAdditiveScale P hd1
    -- Part (1): `K = 0` weighted `1`-skeleton path metric `(V, d_G^{path}, m_V)`
    (RoughLambdaCD (skeletonPathVertexMMS P hd1) ς h_path ((d : ℝ) - 1) ∧
      RoughLambdaCurv (skeletonPathVertexMMS P hd1) ς h_path 0 ∧
      Metric.diam (skeletonPathVertexMMS P hd1).support =
        Metric.diam (Set.univ : Set (EuclideanSkeletonVertex P)) ∧
      (h_path < Metric.diam (skeletonPathVertexMMS P hd1).support / (4 * ς) ↔
        16 * ς ^ 2 * R < Metric.diam (Set.univ : Set (EuclideanSkeletonVertex P)))) ∧
    -- Part (2): `K = 0` unweighted combinatorial graph metric `(V, d_G, m_V)`
    (RoughLambdaCD (combSkeletonVertexMMS P hd1) Λ_G h_G ((d : ℝ) - 1) ∧
      RoughLambdaCurv (combSkeletonVertexMMS P hd1) Λ_G h_G 0 ∧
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
    -- Part (3): Strictly positive rough Ricci curvature transfer (including `RoughLambdaCurv`)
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
          RoughLambdaCDsGen M_bd Λ_bd h_bds K_path ((d : ℝ) - 1) ∧
          RoughLambdaCurv M_bd Λ_bd h_bd0 K_path) ∧
        (RoughLambdaCDGen M_path Λ_pathS h_path0S K_path ((d : ℝ) - 1) ∧
          RoughLambdaCDsGen M_path Λ_pathS h_pathsS K_path ((d : ℝ) - 1) ∧
          RoughLambdaCurv M_path Λ_pathS h_path0S K_path) ∧
        (RoughLambdaCDGen M_comb Λ_GS h_G0S K_GS ((d : ℝ) - 1) ∧
          RoughLambdaCDsGen M_comb Λ_GS h_GsS K_GS ((d : ℝ) - 1) ∧
          RoughLambdaCurv M_comb Λ_GS h_G0S K_GS) ∧
        ((P.combDiam : ℝ) < Λ_GS * (Real.pi * Real.sqrt (((d : ℝ) - 2) / K_GS) + h_G0S) ∧
          (P.combDiam : ℝ) < Λ_GS * (Real.pi * r_in / maxEdgeLength P + h_G0S)) ∧
        (Λ_GS * h_G0S < (P.combDiam : ℝ) ↔
          R_S < (P.combDiam : ℝ) * ρ * r_in ^ 3 * minEdgeLength P ^ 2 /
            (4 * ς ^ 2 * maxEdgeLength P * R_out ^ 4))) := by
  dsimp only
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hς_ge1 : 1 ≤ boundaryStretchFactor P := one_le_boundaryStretchFactor P hd2
  have hς_pos : 0 < boundaryStretchFactor P := zero_lt_one.trans_le hς_ge1
  have hlmin_pos : 0 < minEdgeLength P := minEdgeLength_pos P hd1
  have hlmax_pos : 0 < maxEdgeLength P := maxEdgeLength_pos P hd1
  have hlmin_le_lmax : minEdgeLength P ≤ maxEdgeLength P := minEdgeLength_le_maxEdgeLength P hd1
  have hN_ge1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨hp1, hp2, hp3⟩ := cor_graph_multiplicative_rough_cd_v7 P hd
  obtain ⟨_, _, hCurv_bd0, _⟩ := (thm_calibrated_rough_curvature_v7 P hd).1
  have hsupp_V : (boundaryVertexMMS P hd1).support = Set.univ :=
    support_boundaryVertexMMS_eq_univ P hd2
  have hR_nn : 0 ≤ boundaryVoronoiRadius P hd1 := boundaryVoronoiRadius_nonneg P hd1
  have hm_V : ∀ x, 0 < (boundaryVertexMMS P hd1).reference {x} :=
    boundaryVertexMMS_singleton_pos P hd2
  -- Part (1) `RoughLambdaCurv`:
  have hcurv_path0 :
      RoughLambdaCurv (skeletonPathVertexMMS P hd1) (boundaryStretchFactor P)
        (4 * boundaryStretchFactor P * boundaryVoronoiRadius P hd1) 0 := by
    let e_p := boundaryNetEquivSkeletonPath P hd1
    have hb_ep : ∀ x : (boundaryVoronoiDiscretization P hd1).NetCarrier,
        (x : BoundaryPoint P) = vertexBoundaryPoint P hd1 (e_p x).toVertex := fun x ↦ by
      rw [← boundaryNetEquivSkeletonPath_symm_toVertex P hd1 (e_p x), Equiv.symm_apply_apply,
        ← vertexEquivBoundaryNetCarrier_val P hd1, Equiv.apply_symm_apply]
    have htr := lem_bilipschitz_rough_curv_transfer (boundaryVertexMMS P hd1)
      (skeletonPathVertexMMS P hd1) hm_V e_p (skeletonPathVertexMMS_mass_eq_boundary P hd1)
      one_pos hς_ge1 (h := 4 * boundaryVoronoiRadius P hd1)
      (mul_nonneg (by norm_num) hR_nn) le_rfl
      (fun x₁ x₂ ↦ by
        change (1 : ℝ) * dist (x₁ : BoundaryPoint P) (x₂ : BoundaryPoint P) ≤
          euclideanSkeletonPathDist P (e_p x₁).toVertex (e_p x₂).toVertex
        rw [one_mul, hb_ep x₁, hb_ep x₂]
        exact boundaryDist_le_euclideanSkeletonPathDist P hd2 _ _)
      (fun x₁ x₂ ↦ by
        change euclideanSkeletonPathDist P (e_p x₁).toVertex (e_p x₂).toVertex ≤
          boundaryStretchFactor P * dist (x₁ : BoundaryPoint P) (x₂ : BoundaryPoint P)
        rw [hb_ep x₁, hb_ep x₂]
        exact euclideanSkeletonPathDist_le_stretch_mul_boundaryDist P hd2 _ _)
      (hCurv_bd0 le_rfl)
    rw [show boundaryStretchFactor P * (4 * boundaryVoronoiRadius P hd1) =
      4 * boundaryStretchFactor P * boundaryVoronoiRadius P hd1 by ring] at htr
    simpa [div_one] using htr
  -- Part (2) `RoughLambdaCurv`:
  have hcurv_comb0 :
      RoughLambdaCurv (combSkeletonVertexMMS P hd1) (graphLambdaScale P)
        (graphAdditiveScale P hd1) 0 := by
    let e_c := boundaryNetEquivCombGraph P hd1
    have hb_ec : ∀ x : (boundaryVoronoiDiscretization P hd1).NetCarrier,
        (x : BoundaryPoint P) = vertexBoundaryPoint P hd1 (e_c x).toVertex := fun x ↦ by
      rw [← boundaryNetEquivCombGraph_symm_toVertex P hd1 (e_c x), Equiv.symm_apply_apply,
        ← vertexEquivBoundaryNetCarrier_val P hd1, Equiv.apply_symm_apply]
    set α₀ := 1 / maxEdgeLength P
    set β₀ := boundaryStretchFactor P / minEdgeLength P
    have hα₀ : 0 < α₀ := div_pos one_pos hlmax_pos
    have hαβ₀ : α₀ ≤ β₀ :=
      (one_div_le_one_div_of_le hlmin_pos hlmin_le_lmax).trans
        (div_le_div_of_nonneg_right hς_ge1 hlmin_pos.le)
    have htr := lem_bilipschitz_rough_curv_transfer (boundaryVertexMMS P hd1)
      (combSkeletonVertexMMS P hd1) hm_V e_c (combSkeletonVertexMMS_mass_eq_boundary P hd1)
      hα₀ hαβ₀ (h := 4 * boundaryVoronoiRadius P hd1)
      (mul_nonneg (by norm_num) hR_nn) le_rfl
      (fun x₁ x₂ ↦ by
        have h1 :=
          boundaryDist_le_euclideanSkeletonPathDist P hd2 (e_c x₁).toVertex (e_c x₂).toVertex
        have h2 :=
          (combDist_sandwich_euclideanSkeletonPathDist P hd1 (e_c x₁).toVertex
            (e_c x₂).toVertex).2
        have hm : 1 * dist x₁ x₂ ≤ maxEdgeLength P *
            (P.oneSkeleton.dist (e_c x₁).toVertex (e_c x₂).toVertex : ℝ) := by
          calc 1 * dist x₁ x₂
              = dist (x₁ : BoundaryPoint P) (x₂ : BoundaryPoint P) := one_mul _
            _ = dist (vertexBoundaryPoint P hd1 (e_c x₁).toVertex)
                  (vertexBoundaryPoint P hd1 (e_c x₂).toVertex) := by rw [hb_ec x₁, hb_ec x₂]
            _ ≤ euclideanSkeletonPathDist P (e_c x₁).toVertex (e_c x₂).toVertex := h1
            _ ≤ maxEdgeLength P *
                (P.oneSkeleton.dist (e_c x₁).toVertex (e_c x₂).toVertex : ℝ) := h2
        have hdiv := (div_le_iff₀' hlmax_pos).mpr hm
        change α₀ * dist x₁ x₂ ≤ (P.oneSkeleton.dist (e_c x₁).toVertex (e_c x₂).toVertex : ℝ)
        rwa [show 1 * dist x₁ x₂ / maxEdgeLength P = α₀ * dist x₁ x₂ by
          dsimp [α₀]; ring] at hdiv)
      (fun x₁ x₂ ↦ by
        have h1 :=
          (combDist_sandwich_euclideanSkeletonPathDist P hd1 (e_c x₁).toVertex
            (e_c x₂).toVertex).1
        have h2 :=
          euclideanSkeletonPathDist_le_stretch_mul_boundaryDist P hd2 (e_c x₁).toVertex
            (e_c x₂).toVertex
        have hm :
            minEdgeLength P * (P.oneSkeleton.dist (e_c x₁).toVertex (e_c x₂).toVertex : ℝ) ≤
            boundaryStretchFactor P * dist x₁ x₂ := by
          calc minEdgeLength P * (P.oneSkeleton.dist (e_c x₁).toVertex (e_c x₂).toVertex : ℝ)
              ≤ euclideanSkeletonPathDist P (e_c x₁).toVertex (e_c x₂).toVertex := h1
            _ ≤ boundaryStretchFactor P * dist (vertexBoundaryPoint P hd1 (e_c x₁).toVertex)
                  (vertexBoundaryPoint P hd1 (e_c x₂).toVertex) := h2
            _ = boundaryStretchFactor P * dist (x₁ : BoundaryPoint P) (x₂ : BoundaryPoint P) := by
                rw [hb_ec x₁, hb_ec x₂]
            _ = boundaryStretchFactor P * dist x₁ x₂ := rfl
        have hdiv := (le_div_iff₀' hlmin_pos).mpr hm
        change (P.oneSkeleton.dist (e_c x₁).toVertex (e_c x₂).toVertex : ℝ) ≤ β₀ * dist x₁ x₂
        rwa [show boundaryStretchFactor P * dist x₁ x₂ / minEdgeLength P = β₀ * dist x₁ x₂ by
          dsimp [β₀]; ring] at hdiv)
      (hCurv_bd0 le_rfl)
    have hΛ_eq : β₀ / α₀ = graphLambdaScale P := by
      dsimp [β₀, α₀, graphLambdaScale]; field_simp [hlmin_pos.ne', hlmax_pos.ne']
    have hh_eq : β₀ * (4 * boundaryVoronoiRadius P hd1) = graphAdditiveScale P hd1 := by
      dsimp [β₀, graphAdditiveScale]; ring
    have hK_eq : (0 : ℝ) / α₀ ^ 2 = 0 := zero_div _
    rwa [hΛ_eq, hh_eq, hK_eq] at htr
  refine ⟨⟨hp1.1, hcurv_path0, hp1.2.1, hp1.2.2⟩,
    ⟨hp2.1, hcurv_comb0, hp2.2.1, hp2.2.2.1, hp2.2.2.2.1, hp2.2.2.2.2.1, hp2.2.2.2.2.2⟩,
    fun {p₀} hp₀ {r_in R_out ρ} hr hrR h_in h_out hρ ↦ ?_⟩
  have hR_out : 0 < R_out := hr.trans_le hrR
  obtain ⟨hK_pos_pair, ⟨hbd_w, hbd_s⟩, ⟨hp_w, hp_s⟩, ⟨hc_w, hc_s⟩, hbm, hnonvac⟩ :=
    hp3 hp₀ hr hrR h_in h_out hρ
  obtain ⟨hKS_pos, hRS_bd, _, _, _, _, hCurv_S, _, _, _, _⟩ :=
    (thm_calibrated_rough_curvature_v7 P hd).2 hp₀ hρ
  set M_S := sphericalVertexMMS P hd hp₀ hρ
  set R_S := sphericalVoronoiRadius P hd hp₀ hρ
  set K_S := ((d : ℝ) - 2) / ρ ^ 2
  have hsupp_S : M_S.support = Set.univ := support_sphericalVertexMMS_eq_univ P hd hp₀ hρ
  have hh0_nn : 0 ≤ 4 * R_S := by linarith [hRS_bd.1]
  set α_bd := r_in / ρ
  set β_bd := R_out ^ 2 / (ρ * r_in)
  have hα_bd_pos : 0 < α_bd := v7_radialBiLipLower_div_pos hr hρ
  have hαβ_bd : α_bd ≤ β_bd := v7_radialBiLipLower_le_upper hr hrR hρ
  let e_bd := sphericalNetEquivBoundaryNet P hd hp₀ hρ
  have hdist_bd : ∀ x₁ x₂ : (sphericalVoronoiDiscretization P hd hp₀ hρ).NetCarrier,
      α_bd * dist x₁ x₂ ≤ dist (e_bd x₁) (e_bd x₂) ∧
        dist (e_bd x₁) (e_bd x₂) ≤ β_bd * dist x₁ x₂ := fun x₁ x₂ ↦ by
    have hbi := gnomonic_vertex_radial_bilipschitz_net P hd hp₀ hr hrR h_in h_out hρ x₁ x₂
    have hv₁ := vertexEquivBoundaryNetCarrier_val P hd1
      ((vertexEquivSphericalNetCarrier P hd hp₀ hρ).symm x₁)
    have hv₂ := vertexEquivBoundaryNetCarrier_val P hd1
      ((vertexEquivSphericalNetCarrier P hd hp₀ hρ).symm x₂)
    change α_bd * dist x₁ x₂ ≤ dist (e_bd x₁).1 (e_bd x₂).1 ∧
      dist (e_bd x₁).1 (e_bd x₂).1 ≤ β_bd * dist x₁ x₂
    dsimp [e_bd, sphericalNetEquivBoundaryNet]
    rwa [hv₁, hv₂]
  have hcurv_bdS : RoughLambdaCurv (sphericalBoundaryVertexMMS P hd hp₀ hρ)
      (posBoundaryLambdaScale r_in R_out) (4 * (R_out ^ 2 / (ρ * r_in)) * R_S)
      (posSkeletonPathCurvature d r_in) := by
    have htr := (lem_bilipschitz_rough_cd_and_curv_transfer M_S
      (sphericalBoundaryVertexMMS P hd hp₀ hρ) hsupp_S e_bd
      (TauCeti.MetricMeasureSpace.reference_ofFinite _)
      hα_bd_pos hαβ_bd hh0_nn le_rfl hKS_pos.le hN_ge1
      (fun x₁ x₂ ↦ (hdist_bd x₁ x₂).1) (fun x₁ x₂ ↦ (hdist_bd x₁ x₂).2)).2.2
      hCurv_S
    have hΛ_eq : β_bd / α_bd = posBoundaryLambdaScale r_in R_out :=
      v7_radialBiLipRatio_eq hr hρ
    have hK_eq : K_S / α_bd ^ 2 = posSkeletonPathCurvature d r_in := by
      dsimp [K_S, α_bd, posSkeletonPathCurvature]; field_simp [hρ.ne', hr.ne']
    have hh_eq : β_bd * (4 * R_S) = 4 * (R_out ^ 2 / (ρ * r_in)) * R_S := by dsimp [β_bd]; ring
    rwa [hΛ_eq, hK_eq, hh_eq] at htr
  set β_p := boundaryStretchFactor P * R_out ^ 2 / (ρ * r_in)
  have hαβ_p : α_bd ≤ β_p := by
    calc α_bd ≤ 1 * β_bd := by rw [one_mul]; exact hαβ_bd
      _ ≤ boundaryStretchFactor P * β_bd :=
          mul_le_mul_of_nonneg_right hς_ge1 (by dsimp [β_bd]; positivity)
      _ = β_p := by dsimp [β_bd, β_p]; ring
  let e_path := sphericalNetEquivSkeletonPath P hd hp₀ hρ
  have hdist_path : ∀ x₁ x₂ : (sphericalVoronoiDiscretization P hd hp₀ hρ).NetCarrier,
      α_bd * dist x₁ x₂ ≤ dist (e_path x₁) (e_path x₂) ∧
        dist (e_path x₁) (e_path x₂) ≤ β_p * dist x₁ x₂ := fun x₁ x₂ ↦ by
    obtain ⟨hlo, hhi⟩ :=
      gnomonic_vertex_radial_bilipschitz_net P hd hp₀ hr hrR h_in h_out hρ x₁ x₂
    set u₁ := (vertexEquivSphericalNetCarrier P hd hp₀ hρ).symm x₁
    set u₂ := (vertexEquivSphericalNetCarrier P hd hp₀ hρ).symm x₂
    change α_bd * dist x₁ x₂ ≤ euclideanSkeletonPathDist P u₁ u₂ ∧
      euclideanSkeletonPathDist P u₁ u₂ ≤ β_p * dist x₁ x₂
    refine ⟨hlo.trans (boundaryDist_le_euclideanSkeletonPathDist P hd2 u₁ u₂), ?_⟩
    calc euclideanSkeletonPathDist P u₁ u₂
        ≤ boundaryStretchFactor P *
            dist (vertexBoundaryPoint P hd1 u₁) (vertexBoundaryPoint P hd1 u₂) :=
          euclideanSkeletonPathDist_le_stretch_mul_boundaryDist P hd2 u₁ u₂
      _ ≤ boundaryStretchFactor P * ((R_out ^ 2 / (ρ * r_in)) * dist x₁ x₂) :=
          mul_le_mul_of_nonneg_left hhi hς_pos.le
      _ = β_p * dist x₁ x₂ := by dsimp [β_p]; ring
  have hcurv_pathS : RoughLambdaCurv (sphericalSkeletonPathVertexMMS P hd hp₀ hρ)
      (posSkeletonPathLambdaScale P r_in R_out)
      (4 * boundaryStretchFactor P * (R_out ^ 2 / (ρ * r_in)) * R_S)
      (posSkeletonPathCurvature d r_in) := by
    have htr := (lem_bilipschitz_rough_cd_and_curv_transfer M_S
      (sphericalSkeletonPathVertexMMS P hd hp₀ hρ) hsupp_S e_path
      (TauCeti.MetricMeasureSpace.reference_ofFinite _)
      hα_bd_pos hαβ_p hh0_nn le_rfl hKS_pos.le hN_ge1
      (fun x₁ x₂ ↦ (hdist_path x₁ x₂).1) (fun x₁ x₂ ↦ (hdist_path x₁ x₂).2)).2.2
      hCurv_S
    have hΛ_eq : β_p / α_bd = posSkeletonPathLambdaScale P r_in R_out := by
      dsimp [β_p, α_bd, posSkeletonPathLambdaScale]; field_simp [hρ.ne', hr.ne']
    have hK_eq : K_S / α_bd ^ 2 = posSkeletonPathCurvature d r_in := by
      dsimp [K_S, α_bd, posSkeletonPathCurvature]; field_simp [hρ.ne', hr.ne']
    have hh_eq :
        β_p * (4 * R_S) = 4 * boundaryStretchFactor P * (R_out ^ 2 / (ρ * r_in)) * R_S := by
      dsimp [β_p]; ring
    rwa [hΛ_eq, hK_eq, hh_eq] at htr
  set α_G := r_in / (ρ * maxEdgeLength P)
  set β_G := boundaryStretchFactor P * R_out ^ 2 / (ρ * r_in * minEdgeLength P)
  have hα_G_pos : 0 < α_G := div_pos hr (mul_pos hρ hlmax_pos)
  have hαβ_G : α_G ≤ β_G := by
    have h1 := div_le_div_of_nonneg_left hr.le (mul_pos hρ hlmin_pos)
      (mul_le_mul_of_nonneg_left hlmin_le_lmax hρ.le)
    have h2 : r_in / (ρ * minEdgeLength P) ≤
        boundaryStretchFactor P * R_out ^ 2 / (ρ * r_in * minEdgeLength P) := by
      have hp := div_le_div_of_nonneg_right hαβ_p hlmin_pos.le
      rwa [show α_bd / minEdgeLength P = r_in / (ρ * minEdgeLength P) by dsimp [α_bd]; ring,
        show β_p / minEdgeLength P =
          boundaryStretchFactor P * R_out ^ 2 / (ρ * r_in * minEdgeLength P) by dsimp [β_p]; ring]
        at hp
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
    · have hm := hlo_p.trans hc_hi
      have hdiv := (div_le_iff₀' hlmax_pos).mpr hm
      rwa [show α_bd * dist x₁ x₂ / maxEdgeLength P = α_G * dist x₁ x₂ by
          dsimp [α_bd, α_G]; ring] at hdiv
    · have hm := hc_lo.trans hhi_p
      have hdiv := (le_div_iff₀' hlmin_pos).mpr hm
      rwa [show β_p * dist x₁ x₂ / minEdgeLength P = β_G * dist x₁ x₂ by
          dsimp [β_p, β_G]; ring] at hdiv
  have hcurv_combS : RoughLambdaCurv (sphericalCombSkeletonVertexMMS P hd hp₀ hρ)
      (posGraphLambdaScale P r_in R_out) (posGraphWeakScale P hd hp₀ r_in R_out hρ)
      (posGraphCurvature P d r_in) := by
    have htr := (lem_bilipschitz_rough_cd_and_curv_transfer M_S
      (sphericalCombSkeletonVertexMMS P hd hp₀ hρ) hsupp_S e_comb
      (TauCeti.MetricMeasureSpace.reference_ofFinite _)
      hα_G_pos hαβ_G hh0_nn le_rfl hKS_pos.le hN_ge1
      (fun x₁ x₂ ↦ (hdist_comb x₁ x₂).1) (fun x₁ x₂ ↦ (hdist_comb x₁ x₂).2)).2.2
      hCurv_S
    have hΛ_eq : β_G / α_G = posGraphLambdaScale P r_in R_out :=
      v7_pos_graph_lambda_eq hr.ne' hρ.ne' hlmin_pos.ne' hlmax_pos.ne'
    have hK_eq : K_S / α_G ^ 2 = posGraphCurvature P d r_in :=
      v7_pos_graph_curv_eq hρ.ne' hr.ne' hlmax_pos.ne'
    have hh_eq : β_G * (4 * R_S) = posGraphWeakScale P hd hp₀ r_in R_out hρ := by
      dsimp [β_G, R_S, posGraphWeakScale]; ring
    rwa [hΛ_eq, hK_eq, hh_eq] at htr
  exact ⟨hK_pos_pair, ⟨hbd_w, hbd_s, hcurv_bdS⟩, ⟨hp_w, hp_s, hcurv_pathS⟩,
    ⟨hc_w, hc_s, hcurv_combS⟩, hbm, hnonvac⟩

end GraphPositiveRoughCD2026

/-! ### 6. Corollary 20 (`cor_spherical_and_graph_consequences_2026`) -/

section SphericalAndGraphConsequences2026

-- tier: T1
private theorem cor_spherical_consequences_part1_2026 {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {r_in R_out ρ : ℝ}
    (hr : 0 < r_in) (hrR : r_in ≤ R_out)
    (h_in : Metric.closedBall p₀ r_in ⊆ P.carrier)
    (h_out : P.carrier ⊆ Metric.closedBall p₀ R_out)
    (hρ : 0 < ρ) :
    let D_disc := sphericalVoronoiDiscretization P hd hp₀ hρ
    let M_S := sphericalVertexMMS P hd hp₀ hρ
    let R_S := sphericalVoronoiRadius P hd hp₀ hρ
    let K_S := ((d : ℝ) - 2) / ρ ^ 2
    let h_S0 := 4 * R_S
    let h_Ss := Real.sqrt (8 * Real.pi * ρ * R_S)
    let m_minS := Finset.univ.inf' Finset.univ_nonempty
      (fun v : D_disc.NetCarrier ↦ (M_S.reference {v}).toReal)
    let π_S := Real.pi - 2 * Real.arcsin (m_minS ^ (1 / ((d : ℝ) - 2)))
    (∀ (ν : Measure D_disc.NetCarrier) [IsProbabilityMeasure ν],
      perturbedWassersteinPlus h_S0 ν M_S.reference ≤
        Real.sqrt (2 * (TauCeti.boltzmannEntropy M_S.reference ν).toReal / K_S)) ∧
    ((∀ {A : Set D_disc.NetCarrier}, 1 / 2 ≤ (M_S.reference A).toReal → ∀ r : ℝ,
        1 - (M_S.reference (Metric.thickening r A)).toReal ≤
          Real.exp (-(K_S / 2) *
            (max 0 (r - 8 * R_S - Real.sqrt (2 * Real.log 2 / K_S))) ^ 2)) ∧
      (∀ {r : ℝ}, 2 * Real.sqrt (2 * Real.log 2 / K_S) + 16 * R_S ≤ r →
        roughConcentrationFn M_S r ≤ Real.exp (-K_S * r ^ 2 / 8))) ∧
    (∀ {φ : D_disc.NetCarrier → ℝ} {L : ℝ}, 0 ≤ L →
      (∀ x y : D_disc.NetCarrier, |φ x - φ y| ≤ L * dist x y) →
      ∀ {ξ : ℝ}, 0 < ξ →
        ∫ x, Real.exp (ξ * φ x) ∂M_S.reference ≤
          Real.exp
            (ξ * ∫ x, φ x ∂M_S.reference + ξ ^ 2 / (2 * K_S) * L ^ 2 + h_S0 * ξ * L)) ∧
    (∀ {A₀ A₁ : Set D_disc.NetCarrier}, A₀.Nonempty → A₁.Nonempty →
      ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ∀ {N' : ℝ}, (d : ℝ) - 1 ≤ N' →
      ∀ {ζ : ℝ}, h_Ss < ζ →
        (TauCeti.distortionTau K_S N' (1 - t) (roughThetaSet K_S h_Ss A₀ A₁)).toReal *
            (M_S.reference A₀).toReal ^ (1 / N') +
          (TauCeti.distortionTau K_S N' t (roughThetaSet K_S h_Ss A₀ A₁)).toReal *
            (M_S.reference A₁).toReal ^ (1 / N') ≤
          (M_S.reference (roughIntermediateSet t ζ A₀ A₁)).toReal ^ (1 / N') +
            (h_Ss / ζ) ^ (2 * (1 - 1 / N'))) ∧
    (0 < m_minS ∧ π_S < Real.pi ∧
      Metric.diam M_S.support ≤ π_S * ρ + 4 * R_S ∧
      Metric.diam M_S.support < Real.pi * ρ + 4 * R_S ∧
      Metric.diam M_S.support < Real.pi * ρ + h_Ss) := by
  have _ := hr; have _ := hrR; have _ := h_in; have _ := h_out
  dsimp only
  have hd2 : 2 ≤ d := by omega
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hN_gt1 : (1 : ℝ) < (d : ℝ) - 1 := by linarith
  have hS_cor := cor_spherical_proj_consequences P hd hp₀ hρ
  obtain ⟨hK_pos, hRS_bd, _, _, _, hWeak_S, _, _, _, _, _⟩ :=
    (thm_calibrated_rough_curvature_v7 P hd).2 hp₀ hρ
  set D_disc := sphericalVoronoiDiscretization P hd hp₀ hρ
  set M_S := sphericalVertexMMS P hd hp₀ hρ
  set R_S := sphericalVoronoiRadius P hd hp₀ hρ
  set K_S := ((d : ℝ) - 2) / ρ ^ 2
  set m_minS := Finset.univ.inf' Finset.univ_nonempty
    (fun v : D_disc.NetCarrier ↦ (M_S.reference {v}).toReal)
  set π_S := Real.pi - 2 * Real.arcsin (m_minS ^ (1 / ((d : ℝ) - 2)))
  have hsupp_S : M_S.support = Set.univ := support_sphericalVertexMMS_eq_univ P hd hp₀ hρ
  have hm_S_pos : 0 < m_minS := by
    rw [Finset.lt_inf'_iff]
    intro v _
    exact ENNReal.toReal_pos (sphericalVertexMMS_singleton_pos P hd hp₀ hρ v).ne'
      (measure_ne_top _ _)
  have hm_S_lb : ∀ v ∈ M_S.support, m_minS ≤ (M_S.reference {v}).toReal := fun v _ ↦
    Finset.inf'_le (f := fun w : D_disc.NetCarrier ↦ (M_S.reference {w}).toReal)
      (Finset.mem_univ v)
  have hm_S_fin : M_S.reference Set.univ < ∞ := measure_lt_top _ _
  have : IsProbabilityMeasure M_S.reference := isProbabilityMeasure_sphericalVertexMMS P hd hp₀ hρ
  have hm_S_univ : (M_S.reference Set.univ).toReal = 1 := by simp [measure_univ]
  have hA_pos : 0 < m_minS ^ (1 / ((d : ℝ) - 2)) := Real.rpow_pos_of_pos hm_S_pos _
  have hm_S_le_half : m_minS ≤ 1 / 2 := by
    have h3 : 3 ≤ Fintype.card P.Vertex := P.card_vertex_ge_three hd2
    have hcard : 1 < Fintype.card D_disc.NetCarrier := by
      rw [Fintype.card_congr (vertexEquivSphericalNetCarrier P hd hp₀ hρ).symm]
      omega
    obtain ⟨y₀, y₁, hy_ne⟩ := Fintype.exists_pair_of_one_lt_card hcard
    have hsum : M_S.reference {y₀} + M_S.reference {y₁} ≤ M_S.reference Set.univ := by
      rw [← measure_union (Set.disjoint_singleton.mpr hy_ne) (measurableSet_singleton y₁)]
      exact measure_mono (Set.subset_univ _)
    have h1 : (M_S.reference {y₀}).toReal + (M_S.reference {y₁}).toReal ≤ 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← hm_S_univ]
      exact ENNReal.toReal_mono hm_S_fin.ne hsum
    linarith [hm_S_lb y₀ (hsupp_S ▸ Set.mem_univ _), hm_S_lb y₁ (hsupp_S ▸ Set.mem_univ _)]
  have hA_le_1 : m_minS ^ (1 / ((d : ℝ) - 2)) ≤ 1 :=
    Real.rpow_le_one hm_S_pos.le (hm_S_le_half.trans (by norm_num))
      (div_nonneg zero_le_one hd_sub_pos.le)
  have harcsin_pos : 0 < Real.arcsin (m_minS ^ (1 / ((d : ℝ) - 2))) :=
    Real.arcsin_pos.mpr hA_pos
  have harcsin_le : Real.arcsin (m_minS ^ (1 / ((d : ℝ) - 2))) ≤ Real.pi / 2 :=
    Real.arcsin_le_pi_div_two _
  have hπ_S_lt : π_S < Real.pi := by dsimp [π_S]; linarith
  have harcsin_le : Real.arcsin (m_minS ^ (1 / ((d : ℝ) - 2))) ≤ Real.pi / 2 :=
    Real.arcsin_le_pi_div_two _
  have hπ_S_nn : 0 ≤ π_S := by dsimp [π_S]; linarith
  have hπ_S_nn : 0 ≤ π_S := by dsimp [π_S]; linarith
  have hrad_S_eq : Real.sqrt (((d : ℝ) - 2) / K_S) = ρ := by
    have hdiv : ((d : ℝ) - 2) / K_S = ρ ^ 2 := by
      dsimp [K_S]; field_simp [hd_sub_pos.ne', hρ.ne']
    rw [hdiv, Real.sqrt_sq hρ.le]
  have hh0_lt_hs : 4 * R_S < Real.sqrt (8 * Real.pi * ρ * R_S) :=
    gnomonic_four_mul_lt_sqrt_eight_pi hρ hRS_bd.1 hRS_bd.2
  have hweak_S_lam : RoughLambdaCDWeak M_S 1 (4 * R_S) K_S ((d : ℝ) - 1) :=
    ((roughLambdaCDGen_one_iff_roughCD M_S _ _ _).mpr hWeak_S).toWeak
  have hpair_S : ∀ x₀ x₁ : D_disc.NetCarrier,
      dist x₀ x₁ ≤ π_S * ρ + 4 * R_S := fun x₀ x₁ ↦ by
    by_cases heq : x₀ = x₁
    · subst heq; rw [dist_self]
      exact add_nonneg (mul_nonneg hπ_S_nn hρ.le) (by linarith [hRS_bd.1])
    · have hbm := (thm_weak_lambda_bonnet_myers_finite_arcsin M_S one_pos (by linarith [hRS_bd.1])
        hK_pos hN_gt1 hm_S_fin hm_S_pos hm_S_lb hweak_S_lam
        (hsupp_S ▸ Set.mem_univ _) (hsupp_S ▸ Set.mem_univ _) heq).1
      have hsub_eq : (d : ℝ) - 1 - 1 = (d : ℝ) - 2 := by ring
      rw [hm_S_univ, div_one, hsub_eq, hrad_S_eq, one_mul, mul_comm ρ π_S] at hbm
      exact hbm
  have hdiam_S_arc : Metric.diam M_S.support ≤ π_S * ρ + 4 * R_S := by
    rw [hsupp_S]
    exact Metric.diam_le_of_forall_dist_le
      (add_nonneg (mul_nonneg hπ_S_nn hρ.le) (by linarith [hRS_bd.1]))
      fun x₀ _ x₁ _ ↦ hpair_S x₀ x₁
  have hdiam_S_strict0 : Metric.diam M_S.support < Real.pi * ρ + 4 * R_S :=
    hdiam_S_arc.trans_lt (by nlinarith)
  have hdiam_S_stricts :
      Metric.diam M_S.support < Real.pi * ρ + Real.sqrt (8 * Real.pi * ρ * R_S) := by
    linarith [hdiam_S_strict0, hh0_lt_hs]
  exact ⟨hS_cor.1, hS_cor.2.1, hS_cor.2.2.1, hS_cor.2.2.2.1,
    ⟨hm_S_pos, hπ_S_lt, hdiam_S_arc, hdiam_S_strict0, hdiam_S_stricts⟩⟩

-- tier: T1
private theorem cor_spherical_and_graph_consequences_part2_2026 {d : ℕ} (P : ConvexPolytope d)
    (hd : 3 ≤ d) {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {r_in R_out ρ : ℝ}
    (hr : 0 < r_in) (hrR : r_in ≤ R_out)
    (h_in : Metric.closedBall p₀ r_in ⊆ P.carrier)
    (h_out : P.carrier ⊆ Metric.closedBall p₀ R_out)
    (hρ : 0 < ρ) :
    let D_disc := sphericalVoronoiDiscretization P hd hp₀ hρ
    let M_S := sphericalVertexMMS P hd hp₀ hρ
    let m_minS := Finset.univ.inf' Finset.univ_nonempty
      (fun v : D_disc.NetCarrier ↦ (M_S.reference {v}).toReal)
    let π_S := Real.pi - 2 * Real.arcsin (m_minS ^ (1 / ((d : ℝ) - 2)))
    let M_comb := sphericalCombSkeletonVertexMMS P hd hp₀ hρ
    let Λ_GS := posGraphLambdaScale P r_in R_out
    let K_GS := posGraphCurvature P d r_in
    let h_G0S := posGraphWeakScale P hd hp₀ r_in R_out hρ
    let h_GsS := posGraphStrongScale P hd hp₀ r_in R_out hρ
    (Λ_GS / Real.sqrt K_GS =
        boundaryStretchFactor P * R_out ^ 2 /
          (Real.sqrt ((d : ℝ) - 2) * r_in * minEdgeLength P)) ∧
    ((∀ (ν : Measure (CombGraphVertex P)) [IsProbabilityMeasure ν],
        Λ_GS * perturbedWassersteinLambdaPlus Λ_GS h_G0S ν M_comb.reference ≤
          Λ_GS * Real.sqrt (2 * (TauCeti.boltzmannEntropy M_comb.reference ν).toReal / K_GS)) ∧
      ((∀ {A : Set (CombGraphVertex P)}, 1 / 2 ≤ (M_comb.reference A).toReal → ∀ r : ℝ,
          1 - (M_comb.reference (Metric.thickening r A)).toReal ≤
            Real.exp (-(K_GS / (2 * Λ_GS ^ 2)) *
              (max 0 (r - 2 * (Λ_GS * h_G0S) -
                Λ_GS * Real.sqrt (2 * Real.log 2 / K_GS))) ^ 2)) ∧
        (∀ {r : ℝ}, 2 * Λ_GS * Real.sqrt (2 * Real.log 2 / K_GS) + 4 * Λ_GS * h_G0S ≤ r →
          roughConcentrationFn M_comb r ≤ Real.exp (-K_GS * r ^ 2 / (8 * Λ_GS ^ 2)))) ∧
      (∀ {φ : CombGraphVertex P → ℝ} {L : ℝ}, 0 ≤ L →
        (∀ u v : P.Vertex, P.oneSkeleton.Adj u v →
          |φ (CombGraphVertex.ofVertex u) - φ (CombGraphVertex.ofVertex v)| ≤ L) →
        ∀ {ξ : ℝ}, 0 < ξ →
          ∫ x, Real.exp (ξ * φ x) ∂M_comb.reference ≤
            Real.exp (ξ * ∫ x, φ x ∂M_comb.reference +
              Λ_GS ^ 2 * ξ ^ 2 * L ^ 2 / (2 * K_GS) + Λ_GS * h_G0S * ξ * L)) ∧
      (∀ {A₀ A₁ : Set (CombGraphVertex P)}, A₀.Nonempty → A₁.Nonempty →
        ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ∀ {N' : ℝ}, (d : ℝ) - 1 ≤ N' →
        ∀ {ζ : ℝ}, sigmaLambda Λ_GS h_GsS t A₀ A₁ < ζ →
          (TauCeti.distortionTau K_GS N' (1 - t)
              (roughThetaLambdaSet K_GS Λ_GS h_GsS A₀ A₁)).toReal *
              (M_comb.reference A₀).toReal ^ (1 / N') +
            (TauCeti.distortionTau K_GS N' t
              (roughThetaLambdaSet K_GS Λ_GS h_GsS A₀ A₁)).toReal *
              (M_comb.reference A₁).toReal ^ (1 / N') ≤
            (M_comb.reference (roughIntermediateSet t ζ A₀ A₁)).toReal ^ (1 / N') +
              (sigmaLambda Λ_GS h_GsS t A₀ A₁ / ζ) ^ (2 * (1 - 1 / N'))) ∧
      ((∀ u v : CombGraphVertex P, u ≠ v →
          dist u v ≤ π_S * boundaryStretchFactor P * R_out ^ 2 / (r_in * minEdgeLength P) +
            Λ_GS * h_G0S) ∧
        (P.combDiam : ℝ) ≤
          π_S * boundaryStretchFactor P * R_out ^ 2 / (r_in * minEdgeLength P) + Λ_GS * h_G0S ∧
        (P.combDiam : ℝ) <
          Real.pi * boundaryStretchFactor P * R_out ^ 2 / (r_in * minEdgeLength P) +
            Λ_GS * h_G0S)) := by
  dsimp only
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hR_out : 0 < R_out := hr.trans_le hrR
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hN_gt1 : (1 : ℝ) < (d : ℝ) - 1 := by linarith
  have hN_ge1 : (1 : ℝ) ≤ (d : ℝ) - 1 := hN_gt1.le
  have hlmin_pos : 0 < minEdgeLength P := minEdgeLength_pos P hd1
  have hlmax_pos : 0 < maxEdgeLength P := maxEdgeLength_pos P hd1
  have hς_ge1 : 1 ≤ boundaryStretchFactor P := one_le_boundaryStretchFactor P hd2
  set D_disc := sphericalVoronoiDiscretization P hd hp₀ hρ
  set M_S := sphericalVertexMMS P hd hp₀ hρ
  set m_minS := Finset.univ.inf' Finset.univ_nonempty
    (fun v : D_disc.NetCarrier ↦ (M_S.reference {v}).toReal)
  set π_S := Real.pi - 2 * Real.arcsin (m_minS ^ (1 / ((d : ℝ) - 2)))
  have hsupp_S : M_S.support = Set.univ := support_sphericalVertexMMS_eq_univ P hd hp₀ hρ
  have hm_S_pos : 0 < m_minS := by
    rw [Finset.lt_inf'_iff]
    intro v _
    exact ENNReal.toReal_pos (sphericalVertexMMS_singleton_pos P hd hp₀ hρ v).ne'
      (measure_ne_top _ _)
  have hm_S_lb : ∀ v ∈ M_S.support, m_minS ≤ (M_S.reference {v}).toReal := fun v _ ↦
    Finset.inf'_le (f := fun w : D_disc.NetCarrier ↦ (M_S.reference {w}).toReal)
      (Finset.mem_univ v)
  have hm_S_fin : M_S.reference Set.univ < ∞ := measure_lt_top _ _
  have : IsProbabilityMeasure M_S.reference := isProbabilityMeasure_sphericalVertexMMS P hd hp₀ hρ
  have hm_S_univ : (M_S.reference Set.univ).toReal = 1 := by simp [measure_univ]
  have hm_S_le_half : m_minS ≤ 1 / 2 := by
    have h3 : 3 ≤ Fintype.card P.Vertex := P.card_vertex_ge_three hd2
    have hcard : 1 < Fintype.card D_disc.NetCarrier := by
      rw [Fintype.card_congr (vertexEquivSphericalNetCarrier P hd hp₀ hρ).symm]
      omega
    obtain ⟨y₀, y₁, hy_ne⟩ := Fintype.exists_pair_of_one_lt_card hcard
    have hsum : M_S.reference {y₀} + M_S.reference {y₁} ≤ M_S.reference Set.univ := by
      rw [← measure_union (Set.disjoint_singleton.mpr hy_ne) (measurableSet_singleton y₁)]
      exact measure_mono (Set.subset_univ _)
    have h1 : (M_S.reference {y₀}).toReal + (M_S.reference {y₁}).toReal ≤ 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ← hm_S_univ]
      exact ENNReal.toReal_mono hm_S_fin.ne hsum
    linarith [hm_S_lb y₀ (hsupp_S ▸ Set.mem_univ _), hm_S_lb y₁ (hsupp_S ▸ Set.mem_univ _)]
  have hA_pos : 0 < m_minS ^ (1 / ((d : ℝ) - 2)) := Real.rpow_pos_of_pos hm_S_pos _
  have hA_le_1 : m_minS ^ (1 / ((d : ℝ) - 2)) ≤ 1 :=
    Real.rpow_le_one hm_S_pos.le (hm_S_le_half.trans (by norm_num))
      (div_nonneg zero_le_one hd_sub_pos.le)
  have harcsin_pos : 0 < Real.arcsin (m_minS ^ (1 / ((d : ℝ) - 2))) :=
    Real.arcsin_pos.mpr hA_pos
  have hπ_S_lt : π_S < Real.pi := by dsimp [π_S]; linarith
  have harcsin_le : Real.arcsin (m_minS ^ (1 / ((d : ℝ) - 2))) ≤ Real.pi / 2 :=
    Real.arcsin_le_pi_div_two _
  have hπ_S_nn : 0 ≤ π_S := by dsimp [π_S]; linarith
  obtain ⟨_, _, hp3⟩ := thm_graph_positive_rough_cd_2026 P hd
  obtain ⟨⟨_, hKGS_pos⟩, _, _, ⟨hcomb_w, hcomb_s, hcomb_curv⟩, _, _⟩ :=
    hp3 hp₀ hr hrR h_in h_out hρ
  set M_comb := sphericalCombSkeletonVertexMMS P hd hp₀ hρ
  set Λ_GS := posGraphLambdaScale P r_in R_out
  set K_GS := posGraphCurvature P d r_in
  set h_G0S := posGraphWeakScale P hd hp₀ r_in R_out hρ
  set h_GsS := posGraphStrongScale P hd hp₀ r_in R_out hρ
  have hΛGS_ge1 : 1 ≤ Λ_GS := by
    dsimp [Λ_GS, posGraphLambdaScale]
    have hlmin_le : minEdgeLength P ≤ maxEdgeLength P := minEdgeLength_le_maxEdgeLength P hd1
    have hrat1 : 1 ≤ maxEdgeLength P / minEdgeLength P := (one_le_div hlmin_pos).mpr hlmin_le
    have hrat2 : 1 ≤ R_out / r_in := (one_le_div hr).mpr hrR
    have hsq : 1 ≤ (R_out / r_in) ^ 2 := by
      simpa only [sq] using one_le_mul_of_one_le_of_one_le hrat2 hrat2
    have h12 : 1 ≤ (maxEdgeLength P / minEdgeLength P) * boundaryStretchFactor P :=
      one_le_mul_of_one_le_of_one_le hrat1 hς_ge1
    exact one_le_mul_of_one_le_of_one_le h12 hsq
  have hΛGS_pos : 0 < Λ_GS := zero_lt_one.trans_le hΛGS_ge1
  have hhG0S_nn : 0 ≤ h_G0S := by
    dsimp [h_G0S, posGraphWeakScale]
    have hRS_nn := sphericalVoronoiRadius_nonneg P hd hp₀ hρ
    positivity
  have hhGsS_nn : 0 ≤ h_GsS := by dsimp [h_GsS, posGraphStrongScale]; positivity
  have hpref_S : Λ_GS / Real.sqrt K_GS =
      boundaryStretchFactor P * R_out ^ 2 /
        (Real.sqrt ((d : ℝ) - 2) * r_in * minEdgeLength P) := by
    dsimp [Λ_GS, K_GS, posGraphLambdaScale, posGraphCurvature]
    have hsq : Real.sqrt (((d : ℝ) - 2) * maxEdgeLength P ^ 2 / r_in ^ 2) =
        Real.sqrt ((d : ℝ) - 2) * maxEdgeLength P / r_in := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul hd_sub_pos.le, Real.sqrt_sq hlmax_pos.le,
        Real.sqrt_sq hr.le]
    rw [hsq]
    have hsqrt_ne : Real.sqrt ((d : ℝ) - 2) ≠ 0 := (Real.sqrt_pos.mpr hd_sub_pos).ne'
    field_simp [hlmin_pos.ne', hlmax_pos.ne', hr.ne', hsqrt_ne]
  have hrad_comb : Real.sqrt (((d : ℝ) - 2) / K_GS) = r_in / maxEdgeLength P := by
    have hdiv : ((d : ℝ) - 2) / K_GS = (r_in / maxEdgeLength P) ^ 2 := by
      dsimp [K_GS, posGraphCurvature]
      field_simp [hd_sub_pos.ne', hr.ne', hlmax_pos.ne']
    rw [hdiv, Real.sqrt_sq (div_nonneg hr.le hlmax_pos.le)]
  rcases sphericalGraphVertexMMS_l4_props P hd hp₀ hρ with
    ⟨_, _, hsupp_comb, hpos_comb, hprob_comb⟩
  have : IsProbabilityMeasure M_comb.reference := hprob_comb
  have hcurv_P2 : RoughLambdaCurvP2 M_comb Λ_GS h_G0S K_GS :=
    (roughLambdaCurvP2_iff_roughLambdaCurv_of_isBounded M_comb
      (BoundedSpace.bounded_univ.subset (Set.subset_univ _)) _ _ _).mpr hcomb_curv
  have hBS := thm_BS_B_positive_consequences_lambda M_comb
  have hm_comb_lb :
      ∀ v ∈ M_comb.support, m_minS ≤ (M_comb.reference {v}).toReal := fun v _ ↦ by
    set e := sphericalNetEquivCombGraph P hd hp₀ hρ
    have he_eq : M_comb.reference {v} = M_S.reference {e.symm v} := by
      have hmap : M_comb.reference = M_S.reference.map e :=
        TauCeti.MetricMeasureSpace.reference_ofFinite _
      have hpre : e ⁻¹' ({v} : Set (CombGraphVertex P)) = {e.symm v} := by
        ext z; simp [Equiv.eq_symm_apply]
      rw [hmap, Measure.map_apply (measurable_of_countable e) (measurableSet_singleton v), hpre]
    rw [he_eq]
    exact hm_S_lb (e.symm v) (hsupp_S ▸ Set.mem_univ _)
  have hm_comb_fin : M_comb.reference Set.univ < ∞ := measure_lt_top _ _
  have hm_comb_univ : (M_comb.reference Set.univ).toReal = 1 := by simp [measure_univ]
  have hcomb_pair : ∀ u v : CombGraphVertex P, u ≠ v →
      dist u v ≤ π_S * boundaryStretchFactor P * R_out ^ 2 / (r_in * minEdgeLength P) +
        Λ_GS * h_G0S := fun u v huv ↦ by
    have harc := (thm_weak_lambda_bonnet_myers_finite_arcsin M_comb hΛGS_pos hhG0S_nn hKGS_pos
      hN_gt1 hm_comb_fin hm_S_pos hm_comb_lb hcomb_w.toWeak
      (hsupp_comb ▸ Set.mem_univ u) (hsupp_comb ▸ Set.mem_univ v) huv).1
    have hsub_eq : (d : ℝ) - 1 - 1 = (d : ℝ) - 2 := by ring
    rw [hm_comb_univ, div_one, hsub_eq, hrad_comb] at harc
    have hrew : Λ_GS * (r_in / maxEdgeLength P * π_S + h_G0S) =
        π_S * boundaryStretchFactor P * R_out ^ 2 / (r_in * minEdgeLength P) +
          Λ_GS * h_G0S := by
      dsimp [Λ_GS, posGraphLambdaScale]
      field_simp [hlmin_pos.ne', hlmax_pos.ne', hr.ne']
    rwa [hrew] at harc
  have hcomb_diam_arc : (P.combDiam : ℝ) ≤
      π_S * boundaryStretchFactor P * R_out ^ 2 / (r_in * minEdgeLength P) + Λ_GS * h_G0S := by
    rw [← CombGraphVertex.diam_univ_eq_combDiam]
    refine Metric.diam_le_of_forall_dist_le
      (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hπ_S_nn (zero_le_one.trans hς_ge1))
        (sq_nonneg R_out)) (by positivity)) (mul_nonneg hΛGS_pos.le hhG0S_nn)) fun u _ v _ ↦ ?_
    by_cases huv : u = v
    · subst huv; rw [dist_self]
      exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hπ_S_nn (zero_le_one.trans hς_ge1))
        (sq_nonneg R_out)) (by positivity)) (mul_nonneg hΛGS_pos.le hhG0S_nn)
    · exact hcomb_pair u v huv
  have hcomb_diam_strict : (P.combDiam : ℝ) <
      Real.pi * boundaryStretchFactor P * R_out ^ 2 / (r_in * minEdgeLength P) + Λ_GS * h_G0S := by
    have h1 : π_S * boundaryStretchFactor P * R_out ^ 2 / (r_in * minEdgeLength P) <
        Real.pi * boundaryStretchFactor P * R_out ^ 2 / (r_in * minEdgeLength P) := by
      have hς_pos : 0 < boundaryStretchFactor P := zero_lt_one.trans_le hς_ge1
      have hpos : 0 < boundaryStretchFactor P * R_out ^ 2 / (r_in * minEdgeLength P) := by
        positivity
      calc π_S * boundaryStretchFactor P * R_out ^ 2 / (r_in * minEdgeLength P)
          = π_S * (boundaryStretchFactor P * R_out ^ 2 / (r_in * minEdgeLength P)) := by ring
        _ < Real.pi * (boundaryStretchFactor P * R_out ^ 2 / (r_in * minEdgeLength P)) :=
            mul_lt_mul_of_pos_right hπ_S_lt hpos
        _ = Real.pi * boundaryStretchFactor P * R_out ^ 2 / (r_in * minEdgeLength P) := by ring
    linarith
  refine ⟨hpref_S, ?_, ?_, ?_, ?_, ⟨hcomb_pair, hcomb_diam_arc, hcomb_diam_strict⟩⟩
  · intro ν _
    have hne_top : TauCeti.boltzmannEntropy M_comb.reference ν ≠ ⊤ := by
      rw [(finite_discrete_entropies M_comb.reference ν hpos_comb).2.2.2]
      exact EReal.coe_ne_top _
    exact (hBS.1 hΛGS_ge1 hhG0S_nn hKGS_pos hcurv_P2 ν hne_top).2.2
  · obtain ⟨hM, hA⟩ := hBS.2.1 hΛGS_ge1 hhG0S_nn hKGS_pos hcurv_P2
    exact ⟨fun {A} hA2 r ↦ hM (DiscreteMeasurableSpace.forall_measurableSet A) hA2 r,
      fun hr_bd ↦ hA hr_bd⟩
  · intro φ L hL hAdj ξ hξ
    exact (hBS.2.2.1 hΛGS_ge1 hhG0S_nn hKGS_pos hcurv_P2 hL
      (combGraph_lipschitz_of_adj_le P hL hAdj) hξ).2
  · intro A₀ A₁ ⟨x₀, hx₀⟩ ⟨x₁, hx₁⟩ t ht N' hN' ζ hζ
    have hm₀ : M_comb.reference A₀ ≠ 0 :=
      ((hpos_comb x₀).trans_le (measure_mono (Set.singleton_subset_iff.mpr hx₀))).ne'
    have hm₁ : M_comb.reference A₁ ≠ 0 :=
      ((hpos_comb x₁).trans_le (measure_mono (Set.singleton_subset_iff.mpr hx₁))).ne'
    exact hBS.2.2.2 hΛGS_ge1 hhGsS_nn hN_ge1 hcomb_s
      A₀.toFinite.isCompact A₁.toFinite.isCompact hm₀ hm₁ ht hN' hζ

/-- **Corollary 20 (`cor_spherical_and_graph_consequences_2026`,
`cor:spherical-and-graph-consequences`)**:
- **Parts (1a)–(1e)** on `(V', d_S, m_V^S)`: all five consequences of
  `cor_spherical_proj_consequences` with Part `(1e)` sharpened directly from weak `h_{0,S} = 4 R_S`
  via `thm_weak_lambda_bonnet_myers_finite_arcsin` (giving the `arcsin(m_{V, min}^S)^{1/(d-2)}`
  improvement `< π ρ + 4 R_S < π ρ + h_{s,S}` without needing `h_{s,S}`);
- **Parts (2a)–(2e)** on `(V, d_G, m_V^S)`: all five intrinsic
  `(Λ_G^S, h_{G,0}^S, h_{G,s}^S, K_G^S)`
  inequalities via `thm_BS_B_positive_consequences_lambda` and
  `thm_weak_lambda_bonnet_myers_finite_arcsin`. -/
theorem cor_spherical_and_graph_consequences_2026 {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    {p₀ : Euc d} (hp₀ : p₀ ∈ interior P.carrier) {r_in R_out ρ : ℝ}
    (hr : 0 < r_in) (hrR : r_in ≤ R_out)
    (h_in : Metric.closedBall p₀ r_in ⊆ P.carrier)
    (h_out : P.carrier ⊆ Metric.closedBall p₀ R_out)
    (hρ : 0 < ρ) :
    let D_disc := sphericalVoronoiDiscretization P hd hp₀ hρ
    let M_S := sphericalVertexMMS P hd hp₀ hρ
    let R_S := sphericalVoronoiRadius P hd hp₀ hρ
    let K_S := ((d : ℝ) - 2) / ρ ^ 2
    let h_S0 := 4 * R_S
    let h_Ss := Real.sqrt (8 * Real.pi * ρ * R_S)
    let m_minS := Finset.univ.inf' Finset.univ_nonempty
      (fun v : D_disc.NetCarrier ↦ (M_S.reference {v}).toReal)
    let π_S := Real.pi - 2 * Real.arcsin (m_minS ^ (1 / ((d : ℝ) - 2)))
    let M_comb := sphericalCombSkeletonVertexMMS P hd hp₀ hρ
    let Λ_GS := posGraphLambdaScale P r_in R_out
    let K_GS := posGraphCurvature P d r_in
    let h_G0S := posGraphWeakScale P hd hp₀ r_in R_out hρ
    let h_GsS := posGraphStrongScale P hd hp₀ r_in R_out hρ
    -- Parts (1a)–(1e) on `(V', d_S, m_V^S)`:
    ((∀ (ν : Measure D_disc.NetCarrier) [IsProbabilityMeasure ν],
        perturbedWassersteinPlus h_S0 ν M_S.reference ≤
          Real.sqrt (2 * (TauCeti.boltzmannEntropy M_S.reference ν).toReal / K_S)) ∧
      ((∀ {A : Set D_disc.NetCarrier}, 1 / 2 ≤ (M_S.reference A).toReal → ∀ r : ℝ,
          1 - (M_S.reference (Metric.thickening r A)).toReal ≤
            Real.exp (-(K_S / 2) *
              (max 0 (r - 8 * R_S - Real.sqrt (2 * Real.log 2 / K_S))) ^ 2)) ∧
        (∀ {r : ℝ}, 2 * Real.sqrt (2 * Real.log 2 / K_S) + 16 * R_S ≤ r →
          roughConcentrationFn M_S r ≤ Real.exp (-K_S * r ^ 2 / 8))) ∧
      (∀ {φ : D_disc.NetCarrier → ℝ} {L : ℝ}, 0 ≤ L →
        (∀ x y : D_disc.NetCarrier, |φ x - φ y| ≤ L * dist x y) →
        ∀ {ξ : ℝ}, 0 < ξ →
          ∫ x, Real.exp (ξ * φ x) ∂M_S.reference ≤
            Real.exp
              (ξ * ∫ x, φ x ∂M_S.reference + ξ ^ 2 / (2 * K_S) * L ^ 2 + h_S0 * ξ * L)) ∧
      (∀ {A₀ A₁ : Set D_disc.NetCarrier}, A₀.Nonempty → A₁.Nonempty →
        ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ∀ {N' : ℝ}, (d : ℝ) - 1 ≤ N' →
        ∀ {ζ : ℝ}, h_Ss < ζ →
          (TauCeti.distortionTau K_S N' (1 - t) (roughThetaSet K_S h_Ss A₀ A₁)).toReal *
              (M_S.reference A₀).toReal ^ (1 / N') +
            (TauCeti.distortionTau K_S N' t (roughThetaSet K_S h_Ss A₀ A₁)).toReal *
              (M_S.reference A₁).toReal ^ (1 / N') ≤
            (M_S.reference (roughIntermediateSet t ζ A₀ A₁)).toReal ^ (1 / N') +
              (h_Ss / ζ) ^ (2 * (1 - 1 / N'))) ∧
      (0 < m_minS ∧ π_S < Real.pi ∧
        Metric.diam M_S.support ≤ π_S * ρ + 4 * R_S ∧
        Metric.diam M_S.support < Real.pi * ρ + 4 * R_S ∧
        Metric.diam M_S.support < Real.pi * ρ + h_Ss)) ∧
    -- Parts (2a)–(2e) on `(V, d_G, m_V^S)`:
    (Λ_GS / Real.sqrt K_GS =
        boundaryStretchFactor P * R_out ^ 2 /
          (Real.sqrt ((d : ℝ) - 2) * r_in * minEdgeLength P)) ∧
    ((∀ (ν : Measure (CombGraphVertex P)) [IsProbabilityMeasure ν],
        Λ_GS * perturbedWassersteinLambdaPlus Λ_GS h_G0S ν M_comb.reference ≤
          Λ_GS * Real.sqrt (2 * (TauCeti.boltzmannEntropy M_comb.reference ν).toReal / K_GS)) ∧
      ((∀ {A : Set (CombGraphVertex P)}, 1 / 2 ≤ (M_comb.reference A).toReal → ∀ r : ℝ,
          1 - (M_comb.reference (Metric.thickening r A)).toReal ≤
            Real.exp (-(K_GS / (2 * Λ_GS ^ 2)) *
              (max 0 (r - 2 * (Λ_GS * h_G0S) -
                Λ_GS * Real.sqrt (2 * Real.log 2 / K_GS))) ^ 2)) ∧
        (∀ {r : ℝ}, 2 * Λ_GS * Real.sqrt (2 * Real.log 2 / K_GS) + 4 * Λ_GS * h_G0S ≤ r →
          roughConcentrationFn M_comb r ≤ Real.exp (-K_GS * r ^ 2 / (8 * Λ_GS ^ 2)))) ∧
      (∀ {φ : CombGraphVertex P → ℝ} {L : ℝ}, 0 ≤ L →
        (∀ u v : P.Vertex, P.oneSkeleton.Adj u v →
          |φ (CombGraphVertex.ofVertex u) - φ (CombGraphVertex.ofVertex v)| ≤ L) →
        ∀ {ξ : ℝ}, 0 < ξ →
          ∫ x, Real.exp (ξ * φ x) ∂M_comb.reference ≤
            Real.exp (ξ * ∫ x, φ x ∂M_comb.reference +
              Λ_GS ^ 2 * ξ ^ 2 * L ^ 2 / (2 * K_GS) + Λ_GS * h_G0S * ξ * L)) ∧
      (∀ {A₀ A₁ : Set (CombGraphVertex P)}, A₀.Nonempty → A₁.Nonempty →
        ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → ∀ {N' : ℝ}, (d : ℝ) - 1 ≤ N' →
        ∀ {ζ : ℝ}, sigmaLambda Λ_GS h_GsS t A₀ A₁ < ζ →
          (TauCeti.distortionTau K_GS N' (1 - t)
              (roughThetaLambdaSet K_GS Λ_GS h_GsS A₀ A₁)).toReal *
              (M_comb.reference A₀).toReal ^ (1 / N') +
            (TauCeti.distortionTau K_GS N' t
              (roughThetaLambdaSet K_GS Λ_GS h_GsS A₀ A₁)).toReal *
              (M_comb.reference A₁).toReal ^ (1 / N') ≤
            (M_comb.reference (roughIntermediateSet t ζ A₀ A₁)).toReal ^ (1 / N') +
              (sigmaLambda Λ_GS h_GsS t A₀ A₁ / ζ) ^ (2 * (1 - 1 / N'))) ∧
      ((∀ u v : CombGraphVertex P, u ≠ v →
          dist u v ≤ π_S * boundaryStretchFactor P * R_out ^ 2 / (r_in * minEdgeLength P) +
            Λ_GS * h_G0S) ∧
        (P.combDiam : ℝ) ≤
          π_S * boundaryStretchFactor P * R_out ^ 2 / (r_in * minEdgeLength P) + Λ_GS * h_G0S ∧
        (P.combDiam : ℝ) <
          Real.pi * boundaryStretchFactor P * R_out ^ 2 / (r_in * minEdgeLength P) +
            Λ_GS * h_G0S)) :=
  have p1 := cor_spherical_consequences_part1_2026 P hd hp₀ hr hrR h_in h_out hρ
  have p2 := cor_spherical_and_graph_consequences_part2_2026 P hd hp₀ hr hrR h_in h_out hρ
  ⟨p1, p2.1, p2.2⟩

end SphericalAndGraphConsequences2026

end RoughRicciPolytopes

end

