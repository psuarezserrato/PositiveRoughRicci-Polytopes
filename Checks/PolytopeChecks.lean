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

1. **Gate G5.2 (`Cube3 : ConvexPolytope 3` — Remark 11 & Unconditional Theorems)**:
   Verifies `(interior Cube3.carrier).Nonempty`, `Fintype.card Cube3.Vertex = 8`,
   `Cube3.combDiam = 3`, the strict spherical-vs.-path diameter separation
   `diam(V', d_S) = π / arccos(1/3) < 3 = diam(V', d_{G'}^{path})`, and concrete instantiations of
   `thm_LinearHirsch_BS`, `thm_LinearHirsch_BS_curvatureForm`, and `thm_Steinitz_geometric` on
   `Cube3` (without constructing a Platonic `CanonicalMidsphere3` instance).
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

open Set Metric RoughRicciPolytopes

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
