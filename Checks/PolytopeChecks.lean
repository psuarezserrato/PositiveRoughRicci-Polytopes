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

public import RoughRicciPolytopes.Main

/-!
# Concrete Polytope Evaluation & Separation Checks (`Checks/PolytopeChecks.lean`, Gate G5.2 & G5.3)

This module provides concrete non-vacuity and dimensional boundary evaluations for `M7`
(Gate G5.2 and Gate G5.3):

1. **Gate G5.2 (`Cube3 : ConvexPolytope 3` — Remark 11 & Midsphere Witness)**:
   Verifies `(interior Cube3.carrier).Nonempty`, `Fintype.card Cube3.Vertex = 8`,
   `Cube3.combDiam = 3`, the strict spherical-vs.-path diameter separation
   `diam(V', d_S) = π / arccos(1/3) < 3 = diam(V', d_{G'}^{path})`, concrete instantiations of
   `thm_LinearHirsch_BS`, `thm_LinearHirsch_BS_curvatureForm`, and `thm_Steinitz_geometric` on
   `Cube3`, plus an explicit non-vacuity witness `cube3CanonicalMidsphere : CanonicalMidsphere3`
   (`c = 0`, `r_mid = √2`, edge midpoints) instantiating Theorem 1 (`thm_pos_roughBS_3polyhedra`)
   and sharp Corollary 2 (`cor_BM_roughBS_diam_bd_sharp`) via `check_cube3_thm1_and_cor2`.
2. **Gate G5.3 (`N = 1` Polygon `Square2` vs. `N = 3` $4$-Polytope `Hypercube4`)**:
   - Instantiates `Square2 : ConvexPolytope 2` (`[-1, 1]^2`, `N = 1`), verifying `4` vertices,
     `combDiam = 2`, and `thm_LinearHirsch_BS` at `N = 1`.
   - Instantiates `Hypercube4 : ConvexPolytope 4` (`[-1, 1]^4`, `N = 3` in `(N + 1)`-polytope
     indexing and dimension `4 ≥ 3` in §2.4), verifying `16` vertices, `combDiam = 4`,
     `thm_LinearHirsch_BS_curvatureForm` with `K = 2 / ρ₀ ^ 2 > 0`, and
     `prop_polytope_facet_positive_roughRicci` with strictly positive rough Boltzmann curvature
     `(4 : ℝ) - 2 = 2 > 0`.
-/

@[expose] public section

noncomputable section

open Set Metric AffineSubspace RoughRicciPolytopes
open scoped BigOperators RealInnerProductSpace

namespace Checks

/-! ### 1. Gate G5.2: Concrete $3$-Cube (`[-1, 1]^3`) Verification & Metric Separation -/

/-- **Gate G5.2 (`check_cube3_separation_and_theorems`)**: concrete verification of all hypotheses
and conclusions of Remark 11, `thm_LinearHirsch_BS`, `thm_LinearHirsch_BS_curvatureForm`, and
`thm_Steinitz_geometric` on `Cube3 = [-1, 1]^3`. -/
theorem check_cube3_separation_and_theorems :
    (interior Cube3.carrier).Nonempty ∧
    Fintype.card Cube3.Vertex = 8 ∧
    Cube3.combDiam = 3 ∧
    Metric.diam (Set.univ : Set cube3ProjectedCarrier) = Real.pi / Real.arccos (1 / 3) ∧
    Real.pi / Real.arccos (1 / 3) < (Cube3.combDiam : ℝ) ∧
    Metric.diam (Set.univ : Set (SphericalGraphVertex Cube3 (by decide)
      (hypercube_zero_mem_interior 3 (by decide)) cubeZeroRadius_pos)) = 3 ∧
    ((Cube3.combDiam : ℝ) ≤
      optimalRadius (N := 2) Cube3 (by decide) * Real.pi +
        optimalRoughScale (N := 2) Cube3 (by decide)) ∧
    (let K := ((2 : ℝ) - 1) / (optimalRadius (N := 2) Cube3 (by decide)) ^ 2
     let δ₀ := optimalDiscretizationScale (N := 2) Cube3 (by decide)
     0 < K ∧
       RoughCDs (optimalPathMMS (N := 2) Cube3 (by decide))
         (optimalRoughScale (N := 2) Cube3 (by decide)) K 2 ∧
       (Cube3.combDiam : ℝ) ≤
         Real.sqrt (((2 : ℝ) - 1) / K) * Real.pi +
           Real.sqrt (2 * Real.pi * δ₀) * (((2 : ℝ) - 1) / K) ^ (1 / 4 : ℝ)) ∧
    (Topology.IsClosedEmbedding (schlegelEmbedding Cube3 (le_refl 3) :
        Cube3.skeletonSet → Euc 2) ∧
      Cube3.oneSkeleton.IsThreeConnected) := by
  obtain ⟨_, hdiam_S, hlt_comb, hcomb3, hdiam_path⟩ := rem_cube_sphericalDiam_lt_combDiam
  obtain ⟨_, _, _, _, hbd_lin⟩ := thm_LinearHirsch_BS (N := 2) Cube3 (by decide)
  obtain ⟨hK_pos, _, hCDs_curv, hbd_curv⟩ :=
    thm_LinearHirsch_BS_curvatureForm (N := 2) Cube3 (by decide)
  obtain ⟨⟨hclosed, _⟩, h3conn⟩ := thm_Steinitz_geometric Cube3
  exact ⟨Cube3.interior_nonempty,
    by simpa using hypercube_card_vertex 3 (by decide),
    hcomb3, hdiam_S, hlt_comb, hdiam_path, hbd_lin,
    ⟨hK_pos, hCDs_curv, hbd_curv⟩,
    ⟨hclosed, h3conn⟩⟩

/-! ### 1b. Concrete `CanonicalMidsphere3 Cube3` Witness (Theorem 1 & Corollary 2) -/

theorem cube3_vertex_norm_sq (u : Cube3.Vertex) : ‖u.1‖ ^ 2 = 3 := by
  let σ := (cubeVertexEquiv 3 (by decide)).symm u
  have hu : u = cubeVertexEquiv 3 (by decide) σ :=
    ((cubeVertexEquiv 3 (by decide)).apply_symm_apply u).symm
  rw [hu, coe_cubeVertexEquiv, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hterm (i : Fin 3) : ‖cubeCorner σ i‖ ^ 2 = 1 := by
    simp only [cubeCorner_apply, Real.norm_eq_abs, sq_abs]
    split_ifs <;> norm_num
  rw [hterm 0, hterm 1, hterm 2]
  norm_num

theorem cube3_adj_inner_eq_one {u v : Cube3.Vertex} (hadj : Cube3.oneSkeleton.Adj u v) :
    ⟪u.1, v.1⟫ = 1 := by
  have hang := rem_cube_sphericalDiam_lt_combDiam.1 hadj
  have hcos := congrArg Real.cos hang
  rw [edgeCentralAngle, sub_zero, sub_zero, InnerProductGeometry.cos_angle,
    Real.cos_arccos (by norm_num) (by norm_num)] at hcos
  have hnu : ‖u.1‖ = Real.sqrt 3 := by
    rw [← Real.sqrt_sq (norm_nonneg u.1), cube3_vertex_norm_sq u]
  have hnv : ‖v.1‖ = Real.sqrt 3 := by
    rw [← Real.sqrt_sq (norm_nonneg v.1), cube3_vertex_norm_sq v]
  rw [hnu, hnv, Real.mul_self_sqrt (by norm_num)] at hcos
  linarith

/-- Euclidean midpoint `1/2 • (u + v)` lifted cleanly to `Sym2 Cube3.Vertex`. -/
def cube3Midpoint : Sym2 Cube3.Vertex → Euc 3 :=
  Sym2.lift ⟨fun u v ↦ (1 / 2 : ℝ) • (u.1 + v.1), fun _ _ ↦ by dsimp only; rw [add_comm]⟩

/-- Coordinatewise Boolean negation on `Fin 3 → Bool`. -/
def boolNegEquiv : (Fin 3 → Bool) ≃ (Fin 3 → Bool) where
  toFun σ i := !σ i
  invFun σ i := !σ i
  left_inv σ := by ext i; simp
  right_inv σ := by ext i; simp

/-- Central inversion `v ↦ -v` on `Cube3.Vertex`. -/
def cube3AntipodalEquiv : Cube3.Vertex ≃ Cube3.Vertex :=
  (cubeVertexEquiv 3 (by decide)).symm.trans
    (boolNegEquiv.trans (cubeVertexEquiv 3 (by decide)))

theorem cube3AntipodalEquiv_involutive (u : Cube3.Vertex) :
    cube3AntipodalEquiv (cube3AntipodalEquiv u) = u := by
  simp [cube3AntipodalEquiv, boolNegEquiv]

theorem cube3AntipodalEquiv_val (u : Cube3.Vertex) :
    (cube3AntipodalEquiv u).1 = -u.1 := by
  let σ := (cubeVertexEquiv 3 (by decide)).symm u
  have hu : u = cubeVertexEquiv 3 (by decide) σ :=
    ((cubeVertexEquiv 3 (by decide)).apply_symm_apply u).symm
  have hdef : cube3AntipodalEquiv u = cubeVertexEquiv 3 (by decide) (boolNegEquiv σ) := rfl
  rw [hdef]
  conv_rhs => rw [hu]
  ext i
  change cubeCorner (fun j ↦ !σ j) i = -cubeCorner σ i
  simp only [cubeCorner_apply]
  cases σ i <;> simp

/-- Graph automorphism of `Cube3.oneSkeleton` induced by central inversion. -/
def cube3AntipodalGraphIso : Cube3.oneSkeleton ≃g Cube3.oneSkeleton where
  toEquiv := cube3AntipodalEquiv
  map_rel_iff' := by
    intro u v
    let σ₁ := (cubeVertexEquiv 3 (by decide)).symm u
    let σ₂ := (cubeVertexEquiv 3 (by decide)).symm v
    have hu : u = cubeVertexEquiv 3 (by decide) σ₁ :=
      ((cubeVertexEquiv 3 (by decide)).apply_symm_apply u).symm
    have hv : v = cubeVertexEquiv 3 (by decide) σ₂ :=
      ((cubeVertexEquiv 3 (by decide)).apply_symm_apply v).symm
    have hdu : cube3AntipodalEquiv u = cubeVertexEquiv 3 (by decide) (boolNegEquiv σ₁) := rfl
    have hdv : cube3AntipodalEquiv v = cubeVertexEquiv 3 (by decide) (boolNegEquiv σ₂) := rfl
    rw [hdu, hdv]
    conv_rhs => rw [hu, hv]
    rw [hypercube_adj_iff_card_diff_eq_one 3 (by decide),
      hypercube_adj_iff_card_diff_eq_one 3 (by decide)]
    have heq : boolDiffFinset (boolNegEquiv σ₁) (boolNegEquiv σ₂) = boolDiffFinset σ₁ σ₂ := by
      ext i
      simp [boolDiffFinset, boolNegEquiv]
    rw [heq]

/-- Explicit machine-checked `CanonicalMidsphere3 Cube3` witness (`c = 0`, `r_mid = √2`,
`tangencyPoint = edge midpoint`), verifying non-vacuity of Theorem 1 and Corollary 2. -/
def cube3CanonicalMidsphere : CanonicalMidsphere3 Cube3 where
  P_can := Cube3
  iso := SimpleGraph.Iso.refl
  c := 0
  c_mem_interior := hypercube_zero_mem_interior 3 (by decide)
  r_mid := Real.sqrt 2
  r_mid_pos := Real.sqrt_pos.mpr two_pos
  tangencyPoint := cube3Midpoint
  tangency_mem_sphere := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : Cube3.oneSkeleton.Adj u v := Cube3.oneSkeleton.mem_edgeSet.mp he
      rw [Metric.mem_sphere, dist_zero_right]
      change ‖(1 / 2 : ℝ) • (u.1 + v.1)‖ = Real.sqrt 2
      have hsq : ‖(1 / 2 : ℝ) • (u.1 + v.1)‖ ^ 2 = 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          mul_pow, norm_add_sq_real, cube3_vertex_norm_sq u, cube3_vertex_norm_sq v,
          cube3_adj_inner_eq_one hadj]
        norm_num
      rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  tangency_on_edge_line_orth := by
    intro u v _hadj
    refine ⟨?_, ?_⟩
    · change (1 / 2 : ℝ) • (u.1 + v.1) ∈ affineSpan ℝ ({u.1, v.1} : Set (Euc 3))
      have hl : AffineMap.lineMap u.1 v.1 (1 / 2 : ℝ) ∈
          affineSpan ℝ ({u.1, v.1} : Set (Euc 3)) :=
        AffineMap.lineMap_mem (1 / 2 : ℝ)
          (subset_affineSpan ℝ _ (by simp))
          (subset_affineSpan ℝ _ (by simp))
      have heq : AffineMap.lineMap u.1 v.1 (1 / 2 : ℝ) = (1 / 2 : ℝ) • (u.1 + v.1) := by
        rw [AffineMap.lineMap_apply_module]
        module
      rwa [heq] at hl
    · change ⟪(1 / 2 : ℝ) • (u.1 + v.1) - 0, v.1 - u.1⟫ = 0
      rw [sub_zero, real_inner_smul_left, inner_add_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm u.1 v.1,
        cube3_vertex_norm_sq u, cube3_vertex_norm_sq v]
      ring
  centroid_balanced := by
    simp only [sub_zero]
    have hmap_mem (e : Sym2 Cube3.Vertex) :
        Sym2.map cube3AntipodalEquiv e ∈ Cube3.oneSkeleton.edgeFinset ↔
          e ∈ Cube3.oneSkeleton.edgeFinset := by
      induction e using Sym2.ind with
      | _ u v =>
        change s(cube3AntipodalEquiv u, cube3AntipodalEquiv v) ∈
            Cube3.oneSkeleton.edgeFinset ↔
          s(u, v) ∈ Cube3.oneSkeleton.edgeFinset
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
        exact cube3AntipodalGraphIso.map_adj_iff
    have hmap_inv (e : Sym2 Cube3.Vertex) :
        Sym2.map cube3AntipodalEquiv (Sym2.map cube3AntipodalEquiv e) = e := by
      induction e using Sym2.ind with
      | _ u v =>
        change s(cube3AntipodalEquiv (cube3AntipodalEquiv u),
          cube3AntipodalEquiv (cube3AntipodalEquiv v)) = s(u, v)
        rw [cube3AntipodalEquiv_involutive, cube3AntipodalEquiv_involutive]
    have hneg_pt (e : Sym2 Cube3.Vertex) :
        cube3Midpoint (Sym2.map cube3AntipodalEquiv e) = -cube3Midpoint e := by
      induction e using Sym2.ind with
      | _ u v =>
        have hpair : Sym2.map cube3AntipodalEquiv s(u, v) =
            s(cube3AntipodalEquiv u, cube3AntipodalEquiv v) := rfl
        rw [hpair]
        simp only [cube3Midpoint, Sym2.lift_mk, cube3AntipodalEquiv_val]
        module
    set S := ∑ e ∈ Cube3.oneSkeleton.edgeFinset, cube3Midpoint e
    have hS_eq : ∑ e ∈ Cube3.oneSkeleton.edgeFinset,
        cube3Midpoint (Sym2.map cube3AntipodalEquiv e) = S := by
      refine Finset.sum_bij (fun e _ ↦ Sym2.map cube3AntipodalEquiv e)
        (fun e he ↦ (hmap_mem e).mpr he)
        (fun e₁ _ e₂ _ h ↦ by
          have := congrArg (Sym2.map cube3AntipodalEquiv) h
          rwa [hmap_inv, hmap_inv] at this)
        (fun e he ↦ ⟨Sym2.map cube3AntipodalEquiv e, (hmap_mem _).mpr he, hmap_inv e⟩)
        (fun _ _ ↦ rfl)
    have hS_neg : S = -S := by
      calc S = ∑ e ∈ Cube3.oneSkeleton.edgeFinset,
              cube3Midpoint (Sym2.map cube3AntipodalEquiv e) := hS_eq.symm
        _ = ∑ e ∈ Cube3.oneSkeleton.edgeFinset, (-cube3Midpoint e) :=
              Finset.sum_congr rfl fun e _ ↦ hneg_pt e
        _ = -S := Finset.sum_neg_distrib _
    have h2 : (2 : ℝ) • S = 0 := by
      rw [two_smul]
      calc S + S = S + (-S) := by conv_lhs => rhs; rw [hS_neg]
        _ = 0 := add_neg_cancel S
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Concrete instantiation of Theorem 1 (`thm_pos_roughBS_3polyhedra`) and sharp Corollary 2
(`cor_BM_roughBS_diam_bd_sharp`) on `Cube3` with `cube3CanonicalMidsphere`. -/
theorem check_cube3_thm1_and_cor2 :
    (RoughCD (canonicalSkeletonSphereSpace cube3CanonicalMidsphere)
      (4 * maxVoronoiRadius cube3CanonicalMidsphere + 1) (1 / 2) 2 ∧
     RoughCDs (canonicalSkeletonSphereSpace cube3CanonicalMidsphere)
      (Real.sqrt (2 * Real.pi * Real.sqrt 2 *
        (4 * maxVoronoiRadius cube3CanonicalMidsphere + 1))) (1 / 2) 2) ∧
    Metric.diam
        (Set.univ : Set (canonicalVoronoiDiscretization cube3CanonicalMidsphere).NetCarrier) ≤
      Real.sqrt 2 * Real.pi +
        Real.sqrt (8 * Real.pi * Real.sqrt 2 * maxVoronoiRadius cube3CanonicalMidsphere) := by
  have h1 := thm_pos_roughBS_3polyhedra Cube3 cube3CanonicalMidsphere one_pos
  have h2 := cor_BM_roughBS_diam_bd_sharp Cube3 cube3CanonicalMidsphere
  have hsq : 1 / cube3CanonicalMidsphere.r_mid ^ 2 = 1 / 2 := by
    change 1 / Real.sqrt 2 ^ 2 = 1 / 2
    rw [Real.sq_sqrt zero_le_two]
  dsimp only at h1
  rw [hsq] at h1
  exact ⟨h1, h2⟩

/-! ### 2. Gate G5.3: $N = 1$ Polygon (`Square2`) vs. $4$-Polytope (`Hypercube4`) -/

/-- Explicit $2$-dimensional convex polygon `[-1, 1]^2 ⊂ ℝ^2` (`N = 1` in `ConvexPolytope (N + 1)`).
-/
abbrev Square2 : ConvexPolytope 2 :=
  Hypercube 2 (by decide)

/-- Explicit $4$-dimensional tesseract `[-1, 1]^4 ⊂ ℝ^4` (`N = 3` in `ConvexPolytope (N + 1)` and
ambient dimension `4 ≥ 3` in `prop_polytope_facet_positive_roughRicci`). -/
abbrev Hypercube4 : ConvexPolytope 4 :=
  Hypercube 4 (by decide)

/-- **Gate G5.3a (`check_square2_polygon_N_eq_one`)**: concrete instantiation of
`thm_LinearHirsch_BS` at `N = 1` on `Square2 : ConvexPolytope 2`. -/
theorem check_square2_polygon_N_eq_one :
    (0 : Euc 2) ∈ interior Square2.carrier ∧
    Fintype.card Square2.Vertex = 4 ∧
    Square2.combDiam = 2 ∧
    0 < optimalRadius (N := 1) Square2 (by decide) ∧
    0 < optimalRoughScale (N := 1) Square2 (by decide) ∧
    RoughCDs (optimalPathMMS (N := 1) Square2 (by decide))
      (optimalRoughScale (N := 1) Square2 (by decide)) 0 1 ∧
    (Square2.combDiam : ℝ) ≤
      optimalRadius (N := 1) Square2 (by decide) * Real.pi +
        optimalRoughScale (N := 1) Square2 (by decide) := by
  obtain ⟨hρ₀, hδ, _, hCDs, hbd⟩ := thm_LinearHirsch_BS (N := 1) Square2 (by decide)
  have hCDs0 : RoughCDs (optimalPathMMS (N := 1) Square2 (by decide))
      (optimalRoughScale (N := 1) Square2 (by decide)) 0 1 := by
    simpa using hCDs
  exact ⟨hypercube_zero_mem_interior 2 (by decide),
    by simpa using hypercube_card_vertex 2 (by decide),
    hypercube_combDiam 2 (by decide),
    hρ₀, hδ, hCDs0, hbd⟩

/-- **Gate G5.3b (`check_hypercube4_positive_curvature`)**: concrete instantiation on
`Hypercube4 : ConvexPolytope 4` verifying:
1. `thm_LinearHirsch_BS_curvatureForm` (`N = 3 ≥ 2`) with strictly positive sphere curvature
   `K = 2 / ρ₀ ^ 2 > 0`, and
2. `prop_polytope_facet_positive_roughRicci` (`4 ≥ 3`, `0 ∈ interior Hypercube4.carrier`) with
   strictly positive rough Boltzmann curvature `(4 : ℝ) - 2 = 2 > 0`. -/
theorem check_hypercube4_positive_curvature :
    (0 : Euc 4) ∈ interior Hypercube4.carrier ∧
    Fintype.card Hypercube4.Vertex = 16 ∧
    Hypercube4.combDiam = 4 ∧
    (let ρ₀ := optimalRadius (N := 3) Hypercube4 (by decide)
     let δ₀ := optimalDiscretizationScale (N := 3) Hypercube4 (by decide)
     let K := 2 / ρ₀ ^ 2
     0 < K ∧
       RoughCDs (optimalPathMMS (N := 3) Hypercube4 (by decide))
         (optimalRoughScale (N := 3) Hypercube4 (by decide)) K 3 ∧
       (Hypercube4.combDiam : ℝ) ≤
         Real.sqrt (2 / K) * Real.pi +
           Real.sqrt (2 * Real.pi * δ₀) * (2 / K) ^ (1 / 4 : ℝ)) ∧
    (let h0 := hypercube_zero_mem_interior 4 (by decide)
     let R₀ := facetCentroidVoronoiRadius Hypercube4 (by decide) h0
     0 < (2 : ℝ) ∧
       (facetCentroidSpace Hypercube4 (by decide) h0).support = Set.univ ∧
       RoughCurv (facetCentroidSpace Hypercube4 (by decide) h0) (4 * R₀) 2) := by
  obtain ⟨hK_pos, _, hCDs, hbd⟩ :=
    thm_LinearHirsch_BS_curvatureForm (N := 3) Hypercube4 (by decide)
  have htwo : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
  have hthree : ((3 : ℕ) : ℝ) = 3 := by norm_num
  rw [htwo] at hK_pos hCDs hbd
  rw [hthree] at hCDs
  let h0 := hypercube_zero_mem_interior 4 (by decide)
  let R₀ := facetCentroidVoronoiRadius Hypercube4 (by decide) h0
  obtain ⟨hpos_f, hsupp_f, hcurv_f⟩ :=
    prop_polytope_facet_positive_roughRicci (by decide : 3 ≤ 4) Hypercube4 h0
      (le_rfl : 4 * R₀ ≤ 4 * R₀)
  have hfour_sub : ((4 : ℕ) : ℝ) - 2 = 2 := by norm_num
  rw [hfour_sub] at hpos_f hcurv_f
  exact ⟨h0,
    by simpa using hypercube_card_vertex 4 (by decide),
    hypercube_combDiam 4 (by decide),
    ⟨hK_pos, hCDs, hbd⟩,
    ⟨hpos_f, hsupp_f, hcurv_f⟩⟩

end Checks

end
