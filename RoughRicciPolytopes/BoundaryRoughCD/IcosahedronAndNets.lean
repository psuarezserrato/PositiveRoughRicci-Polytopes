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

public import RoughRicciPolytopes.BoundaryRoughCD.TheoremD
public import RoughRicciPolytopes.Spectral.IntrinsicDeltaComplex
public import RoughRicciPolytopes.Spectral.PullingTriangulation
public import RoughRicciPolytopes.SphereCD.SphericalMetricMeasure
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Measure.Sub

/-!
# Geodesic Icosahedra, Certified Half-Chord Bounds, and Spherical $\varepsilon_n$-Nets

This module formalizes Section 6.1 (`lem:geodesic-icosahedron-acuteness`,
`tab:icosahedron-half-chords`, and `prop:asymptotic-vanishing`,
`AlexandrovSpectralPolytopes-2026.tex` L1946–2045):

1. **Inscribed Polytopes on $S^{d-1}$, Radial Bi-Lipschitz Distortion, and Measure Sandwich**:
   * extreme-point preservation $V(\operatorname{conv}(X)) = X$ for finite subsets
     $X \subseteq S^{d-1}$;
   * radial inball/Voronoi bounds $\overline{B}(0, \cos\varepsilon) \subseteq P \subseteq
     \overline{B}(0, 1)$ and $R_{\partial P}(P) \le \sin\varepsilon \le \varepsilon$ for
     spherical $\varepsilon$-nets ($\varepsilon \in (0, \pi / 2)$);
   * sharp global bi-Lipschitz bounds $c_P\,d_{S^{d-1}}(\Pi(x), \Pi(y)) \le d_{\partial P}(x, y)
     \le c_P^{-1}\,d_{S^{d-1}}(\Pi(x), \Pi(y))$ and Hausdorff / normalized boundary measure
     sandwich bounds under radial projection $\Pi(x) = x / \|x\|_2$.
2. **Inductive Dyadic Geodesic Icosahedra `geodesicIcosahedron (k : ℕ) : ConvexPolytope 3`**:
   * `lem_geodesic_icosahedron_acuteness`: $|V(I_k)| = 10 \cdot 4^k + 2$,
     $|\mathcal{F}(I_k)| = 20 \cdot 4^k$, $V(I_k) = V_k$, $\mathcal{F}(I_k) = \mathcal{T}_k$,
     `IsSimplicialPolytope (geodesicIcosahedron k)`,
     $\ell_{\max}(I_k) / \ell_{\min}(I_k) < 4 / 3$, and $\cos\theta > 1 / 12 > 0$;
   * `geodesicIcosahedron_delaunay3 (k : ℕ) : IntrinsicDelaunay3 (geodesicIcosahedron k)`.
3. **Certified Half-Chord Table (`thm_icosahedron_half_chord_table`, `j = 0..4`)**:
   * certified rational brackets matching `tab:icosahedron-half-chords` (`0` `native_decide`),
   * calibrated non-vacuity on `I_2..I_4`: $\kappa_0(I_2) < 1 / 4$,
     $\kappa_0(I_3), \kappa_0(I_4) < (\sqrt{2} - 1) / 2$, and
     $\kappa_s(I_3), \kappa_s(I_4) < 1 / 2$.
4. **Asymptotic Vanishing (`prop_asymptotic_vanishing`)**:
   * on spherical $\varepsilon_n$-nets $X_n \subset S^{d-1}$ ($\varepsilon_n \to 0$) and on
     `geodesicIcosahedron k` ($k \to \infty$), $R_{\partial P_n} = O(\varepsilon_n) \to 0$,
     $D_{\partial P_n} \to \pi$, $D_{V_n} \to \pi$, $\kappa_0(P_n) \to 0$,
     $\kappa_s(P_n) \to 0$, and
     $\mathbb{D}((V_n, d_{\partial P_n}, m_{V_n}), (S^{d-1}, d_{S^{d-1}},
     \mathrm{vol}_{S^{d-1}})) \to 0$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter AffineSubspace
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Topology Pointwise

namespace RoughRicciPolytopes

/-! ### 1. Pre-Verified `T0` Lemmas -/

-- tier: T0
theorem v3_ico_cos_bound_const :
    (2 - ((4 : ℝ) / 3) ^ 2) / (2 * ((4 : ℝ) / 3)) = 1 / 12 :=
  by
  norm_num

-- tier: T0
theorem v3_icosahedron_v_count_0 : 10 * 4 ^ 0 + 2 = 12 :=
  by
  norm_num

-- tier: T0
theorem v3_icosahedron_v_count_1 : 10 * 4 ^ 1 + 2 = 42 :=
  by
  norm_num

-- tier: T0
theorem v3_icosahedron_v_count_2 : 10 * 4 ^ 2 + 2 = 162 :=
  by
  norm_num

-- tier: T0
theorem v3_icosahedron_v_count_3 : 10 * 4 ^ 3 + 2 = 642 :=
  by
  norm_num

-- tier: T0
theorem v3_icosahedron_v_count_4 : 10 * 4 ^ 4 + 2 = 2562 :=
  by
  norm_num

-- tier: T0
theorem v3_icosahedron_f_count_1 : 20 * 4 ^ 1 = 80 :=
  by
  norm_num

-- tier: T0
theorem v3_icosahedron_f_count_2 : 20 * 4 ^ 2 = 320 :=
  by
  norm_num

-- tier: T0
theorem v3_icosahedron_f_count_3 : 20 * 4 ^ 3 = 1280 :=
  by
  norm_num

-- tier: T0
theorem v3_icosahedron_f_count_4 : 20 * 4 ^ 4 = 5120 :=
  by
  norm_num

-- tier: T0
theorem v3_icosahedron_e_count_1 : 30 * 4 ^ 1 = 120 :=
  by
  norm_num

-- tier: T0
theorem v3_ico_ratio_factor_alg {S : ℝ} (hS0 : 0 ≤ S) (hS1 : S < 1) :
    (1 - S ^ 2) * (1 - (4 * S ^ 2) / (9 * (1 - S ^ 2))) = 1 - 13 * S ^ 2 / 9 := by
  have hne : 1 - S ^ 2 ≠ 0 := by nlinarith
  field_simp [hne]
  ring

-- tier: T0
theorem v3_icosahedron_euler (k : ℕ) :
    (10 * (4 : ℤ) ^ k + 2) - 30 * (4 : ℤ) ^ k + 20 * (4 : ℤ) ^ k = 2 := by
  ring

/-! ### 2. Inscribed Polytopes, Origin Radial Projection, Bi-Lipschitz & Measure Sandwich -/

/-- Every point `v` of a finite subset `X : Finset (Euc d)` on the unit sphere $S^{d-1}$ is an
extreme point of `convexHull ℝ (X : Set (Euc d))`, so `extremePoints ℝ (convexHull ℝ X) = X`
(`L1954`, `L2030`). -/
theorem unitSphere_finset_extremePoints_convexHull_eq {d : ℕ} (X : Finset (Euc d))
    (hX : ∀ v ∈ X, ‖v‖ = 1) :
    (convexHull ℝ (X : Set (Euc d))).extremePoints ℝ = (X : Set (Euc d)) := by
  have hsub_ball : convexHull ℝ (X : Set (Euc d)) ⊆ Metric.closedBall (0 : Euc d) 1 := by
    refine convexHull_min ?_ (convex_closedBall (0 : Euc d) 1)
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right, hX w hw]
  apply Subset.antisymm
  · exact extremePoints_convexHull_subset
  · intro v hvX
    have hv_norm : ‖v‖ = 1 := hX v hvX
    rw [mem_extremePoints_iff_left]
    refine ⟨subset_convexHull ℝ _ hvX, ?_⟩
    intro x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, heq⟩
    have hx₁_norm : ‖x₁‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hsub_ball hx₁
    have hx₂_norm : ‖x₂‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hsub_ball hx₂
    have hin₁ : ⟪v, x₁⟫ ≤ 1 :=
      (real_inner_le_norm v x₁).trans (by rw [hv_norm, one_mul]; exact hx₁_norm)
    have hin₂ : ⟪v, x₂⟫ ≤ 1 :=
      (real_inner_le_norm v x₂).trans (by rw [hv_norm, one_mul]; exact hx₂_norm)
    have hsum1 : a * ⟪v, x₁⟫ + b * ⟪v, x₂⟫ = 1 := by
      calc a * ⟪v, x₁⟫ + b * ⟪v, x₂⟫
          = ⟪v, a • x₁ + b • x₂⟫ := by rw [inner_add_right, inner_smul_right, inner_smul_right]
        _ = ⟪v, v⟫ := by rw [heq]
        _ = 1 := by rw [real_inner_self_eq_norm_sq, hv_norm, one_pow]
    have hin₁_eq : ⟪v, x₁⟫ = 1 := by nlinarith
    have hsq0 : ‖x₁ - v‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real, hv_norm, real_inner_comm v x₁, hin₁_eq]
      nlinarith [norm_nonneg x₁]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hsq0 (sq_nonneg _))))

/-- For any `P : ConvexPolytope d` whose defining finite point set `P.pts` lies on the unit sphere
$S^{d-1}$, the vertex set `P.vertices` coincides identically with `(P.pts : Set (Euc d))`. -/
theorem vertices_eq_pts_of_unitSphere {d : ℕ} (P : ConvexPolytope d)
    (hSphere : ∀ x ∈ P.pts, ‖x‖ = 1) :
    P.vertices = (P.pts : Set (Euc d)) := by
  change P.carrier.extremePoints ℝ = (P.pts : Set (Euc d))
  rw [P.carrier_eq_convexHull, unitSphere_finset_extremePoints_convexHull_eq P.pts hSphere]

/-- Outward unit normal $w_F \in S^{d-1}$ of a facet `F : P.Facet` relative to the origin
`(0 : Euc d) ∈ interior P.carrier`. -/
def inscribedFacetNormal {d : ℕ} (P : ConvexPolytope d) (h0 : (0 : Euc d) ∈ interior P.carrier)
    (F : P.Facet) : Euc d :=
  (F.exists_unit_normal h0).choose

/-- Support height $s_F > 0$ of a facet `F : P.Facet` relative to the origin
`(0 : Euc d) ∈ interior P.carrier` ($\langle w_F, x \rangle = s_F$ on `F.carrier`). -/
def inscribedFacetSupport {d : ℕ} (P : ConvexPolytope d) (h0 : (0 : Euc d) ∈ interior P.carrier)
    (F : P.Facet) : ℝ :=
  (F.exists_unit_normal h0).choose_spec.choose

theorem inscribedFacetNormal_props {d : ℕ} (P : ConvexPolytope d)
    (h0 : (0 : Euc d) ∈ interior P.carrier) (F : P.Facet) :
    ‖inscribedFacetNormal P h0 F‖ = 1 ∧
      0 < inscribedFacetSupport P h0 F ∧
      (∀ x ∈ F.carrier, ⟪inscribedFacetNormal P h0 F, x⟫ = inscribedFacetSupport P h0 F) ∧
      (∀ x ∈ P.carrier, ⟪inscribedFacetNormal P h0 F, x⟫ ≤ inscribedFacetSupport P h0 F) := by
  obtain ⟨hn, hs, hFeq, hPle⟩ := (F.exists_unit_normal h0).choose_spec.choose_spec
  refine ⟨hn, hs, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simpa [inscribedFacetNormal, inscribedFacetSupport] using hFeq x hx
  · simpa [inscribedFacetNormal, inscribedFacetSupport] using hPle x hx

/-- Weyl–Minkowski half-space intersection relative to `(0 : Euc d) ∈ interior P.carrier`
(`1 ≤ d`): $P = \bigcap_{F \in \mathcal{F}(P)} \{x : \langle w_F, x \rangle \le s_F\}$. -/
theorem carrier_eq_inter_inscribedHalfspaces {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    (h0 : (0 : Euc d) ∈ interior P.carrier) :
    P.carrier =
      ⋂ F ∈ P.facets, {x : Euc d | ⟪inscribedFacetNormal P h0 F, x⟫ ≤
        inscribedFacetSupport P h0 F} := by
  have _ := hd
  apply Subset.antisymm
  · intro x hx
    exact Set.mem_iInter₂.mpr fun F _ ↦ (inscribedFacetNormal_props P h0 F).2.2.2 x hx
  · intro x hx
    by_contra hxP
    -- Ray `[0, x]` exits `P.carrier` at some `t • x ∈ frontier P.carrier` with `0 < t < 1`:
    have hx_ne : x ≠ 0 := by
      rintro rfl
      exact hxP (interior_subset h0)
    set g := gauge (polytopeGaugeSet P 0) x
    have hg_pos : 0 < g := gauge_polytopeGaugeSet_pos P h0 (by simpa using hx_ne)
    have hg_gt1 : 1 < g := by
      by_contra hle1
      push Not at hle1
      have hmemP : x ∈ P.carrier := by
        -- Since `P.carrier` is closed convex and `0 ∈ interior P.carrier`, `gauge ≤ 1 → x ∈ P`:
        have hcl : closure (polytopeGaugeSet P 0) = P.carrier := by
          apply Subset.antisymm
          · simpa [polytopeGaugeSet] using P.isClosed.closure_subset_iff.mpr Subset.rfl
          · simpa [polytopeGaugeSet] using subset_closure
        have habs : Absorbent ℝ (polytopeGaugeSet P 0) := by
          have h0_int : (0 : Euc d) ∈ interior (polytopeGaugeSet P 0) := by
            simpa [polytopeGaugeSet] using h0
          exact absorbent_nhds_zero
            (Filter.mem_of_superset (IsOpen.mem_nhds isOpen_interior h0_int) interior_subset)
        have hconv_g : Convex ℝ (polytopeGaugeSet P 0) := by
          simpa [polytopeGaugeSet] using P.convex
        have hmem_cl : x ∈ closure (polytopeGaugeSet P 0) := by
          -- Approximate by `(1 - δ) • x` (`0 < δ < 1`) where gauge `< 1`:
          rw [Metric.mem_closure_iff]
          intro ε hε
          set δ := min (1 / 2) (ε / (2 * ‖x‖))
          have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (mul_pos two_pos
            (norm_pos_iff.mpr hx_ne)))
          have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
          have hg_sc : gauge (polytopeGaugeSet P 0) ((1 - δ) • x) < 1 := by
            rw [gauge_smul_of_nonneg (by linarith)]
            change (1 - δ) * g < 1
            nlinarith
          have hmem_int := setOfPred_gauge_lt_one_subset_self hconv_g
            (by simpa [polytopeGaugeSet] using interior_subset h0) habs hg_sc
          refine ⟨(1 - δ) • x, hmem_int, ?_⟩
          rw [dist_eq_norm, show x - (1 - δ) • x = δ • x by module, norm_smul,
            Real.norm_eq_abs, abs_of_pos hδ_pos]
          have hδ_le : δ ≤ ε / (2 * ‖x‖) := min_le_right _ _
          have hmul : δ * ‖x‖ ≤ ε / 2 := by
            calc δ * ‖x‖ ≤ (ε / (2 * ‖x‖)) * ‖x‖ :=
                  mul_le_mul_of_nonneg_right hδ_le (norm_nonneg x)
              _ = ε / 2 := by field_simp [norm_ne_zero_iff.mpr hx_ne]
          linarith
        exact hcl ▸ hmem_cl
      exact hxP hmemP
    let z : Euc d := g⁻¹ • x
    have hz_fr : z ∈ frontier P.carrier := by
      have hx0 : 0 + x ≠ 0 := by simpa using hx_ne
      simpa [radialBoundaryInv, z, g] using radialBoundaryInv_mem_frontier P h0 hx0
    obtain ⟨F, hF, hzF⟩ := Set.mem_iUnion₂.mp (P.frontier_eq_biUnion_facets ▸ hz_fr)
    obtain ⟨_, hs_pos, hFeq, _⟩ := inscribedFacetNormal_props P h0 F
    have hz_eq : ⟪inscribedFacetNormal P h0 F, z⟫ = inscribedFacetSupport P h0 F := hFeq z hzF
    dsimp only [z] at hz_eq
    rw [inner_smul_right] at hz_eq
    have hx_le : ⟪inscribedFacetNormal P h0 F, x⟫ ≤ inscribedFacetSupport P h0 F :=
      Set.mem_iInter₂.mp hx F hF
    have hgx : inscribedFacetSupport P h0 F = g⁻¹ * ⟪inscribedFacetNormal P h0 F, x⟫ :=
      hz_eq.symm
    have hcontra : g * inscribedFacetSupport P h0 F ≤ inscribedFacetSupport P h0 F := by
      have h1 : g * inscribedFacetSupport P h0 F = ⟪inscribedFacetNormal P h0 F, x⟫ := by
        rw [hgx, ← mul_assoc, mul_inv_cancel₀ hg_pos.ne', one_mul]
      linarith
    have hgt : inscribedFacetSupport P h0 F < g * inscribedFacetSupport P h0 F :=
      lt_mul_of_one_lt_left hs_pos hg_gt1
    linarith

/-- Minimum origin facet support height $c_P := \min_{F \in \mathcal{F}(P)} s_F > 0$ (`1 ≤ d`). -/
def minInscribedSupport {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    (h0 : (0 : Euc d) ∈ interior P.carrier) : ℝ :=
  P.facets.inf' (P.facets_nonempty hd) (inscribedFacetSupport P h0)

theorem minInscribedSupport_pos {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    (h0 : (0 : Euc d) ∈ interior P.carrier) :
    0 < minInscribedSupport P hd h0 :=
  (Finset.lt_inf'_iff _).mpr fun F _ ↦ (inscribedFacetNormal_props P h0 F).2.1

theorem minInscribedSupport_le_facet {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    (h0 : (0 : Euc d) ∈ interior P.carrier) (F : P.Facet) :
    minInscribedSupport P hd h0 ≤ inscribedFacetSupport P h0 F :=
  Finset.inf'_le _ (Finset.mem_univ F)

/-- Closed ball $\overline{B}(0, c_P)$ is contained in `P.carrier`, and every `x : BoundaryPoint P`
satisfies `minInscribedSupport P hd h0 ≤ ‖x.val‖`. -/
theorem closedBall_minInscribedSupport_subset {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    (h0 : (0 : Euc d) ∈ interior P.carrier) :
    Metric.closedBall (0 : Euc d) (minInscribedSupport P hd h0) ⊆ P.carrier ∧
      ∀ x : BoundaryPoint P, minInscribedSupport P hd h0 ≤ ‖x.val‖ := by
  refine ⟨fun z hz ↦ ?_, fun x ↦ ?_⟩
  · rw [carrier_eq_inter_inscribedHalfspaces P hd h0]
    refine Set.mem_iInter₂.mpr fun F _ ↦ ?_
    have hz_norm : ‖z‖ ≤ minInscribedSupport P hd h0 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz
    calc ⟪inscribedFacetNormal P h0 F, z⟫
        ≤ ‖inscribedFacetNormal P h0 F‖ * ‖z‖ := real_inner_le_norm _ _
      _ = ‖z‖ := by rw [(inscribedFacetNormal_props P h0 F).1, one_mul]
      _ ≤ minInscribedSupport P hd h0 := hz_norm
      _ ≤ inscribedFacetSupport P h0 F := minInscribedSupport_le_facet P hd h0 F
  · obtain ⟨F, _, hxF⟩ := Set.mem_iUnion₂.mp (P.frontier_eq_biUnion_facets ▸ x.2)
    calc minInscribedSupport P hd h0
        ≤ inscribedFacetSupport P h0 F := minInscribedSupport_le_facet P hd h0 F
      _ = ⟪inscribedFacetNormal P h0 F, x.val⟫ :=
          ((inscribedFacetNormal_props P h0 F).2.2.1 x.val hxF).symm
      _ ≤ ‖inscribedFacetNormal P h0 F‖ * ‖x.val‖ := real_inner_le_norm _ _
      _ = ‖x.val‖ := by rw [(inscribedFacetNormal_props P h0 F).1, one_mul]

/-- Constructing a full-dimensional `ConvexPolytope d` (`1 ≤ d`) from any finite subset
`X : Finset (Euc d)` of the unit sphere $S^{d-1}$ that forms an $\varepsilon$-net on
`RoundSphere (d - 1) 0 1` with `0 < ε < π / 2` (`L2014`, `L2031–2035`). -/
def convexPolytopeOfSphericalEpsNet {d : ℕ} (hd : 1 ≤ d) (X : Finset (Euc d))
    (hSphere : ∀ v ∈ X, ‖v‖ = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε_pi : ε < Real.pi / 2)
    (hNet : ∀ u : RoundSphere (d - 1) 0 1,
      ∃ (v : Euc d) (hv : v ∈ X),
        dist u (RoundSphere.ofSphere ⟨(eucSuccEquiv d hd).symm v, by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hSphere v hv]⟩) ≤ ε) :
    ConvexPolytope d := by
  have hcos_pos : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, hε_pi⟩
  -- Show `closedBall (0 : Euc d) (Real.cos ε) ⊆ convexHull ℝ X`:
  have hball_sub : Metric.closedBall (0 : Euc d) (Real.cos ε) ⊆
      convexHull ℝ (X : Set (Euc d)) := by
    have hX_ne : X.Nonempty := by
      let u₀ : RoundSphere (d - 1) 0 1 :=
        RoundSphere.ofSphere ⟨EuclideanSpace.single 0 1, by simp⟩
      obtain ⟨v, hvX, _⟩ := hNet u₀
      exact ⟨v, hvX⟩
    have hK_comp : IsCompact (convexHull ℝ (X : Set (Euc d))) :=
      X.finite_toSet.isCompact_convexHull ℝ
    have hK_conv : Convex ℝ (convexHull ℝ (X : Set (Euc d))) :=
      convex_convexHull ℝ (X : Set (Euc d))
    intro z hz
    by_contra hz_not
    -- Hahn–Banach strict separation between `{z}` and closed convex `convexHull ℝ X`:
    obtain ⟨f, u_sep, hfz_lt, hu_lt_K⟩ :=
      geometric_hahn_banach_point_closed hK_conv hK_comp.isClosed hz_not
    let w_raw : Euc d := -(InnerProductSpace.toDual ℝ (Euc d)).symm f
    have hw_apply : ∀ y : Euc d, -f y = ⟪w_raw, y⟫ := fun y ↦ by
      dsimp only [w_raw]
      rw [inner_neg_left, InnerProductSpace.toDual_symm_apply]
    have hw_ne : w_raw ≠ 0 := by
      intro hw0
      obtain ⟨v₀, hv₀⟩ := hX_ne
      have h1 := hu_lt_K v₀ (subset_convexHull ℝ _ hv₀)
      have h2 := hw_apply v₀
      have h3 := hw_apply z
      rw [hw0, inner_zero_left] at h2 h3
      linarith
    have hw_pos : 0 < ‖w_raw‖ := norm_pos_iff.mpr hw_ne
    let w_unit : Euc d := ‖w_raw‖⁻¹ • w_raw
    have hw_unit_norm : ‖w_unit‖ = 1 := by
      dsimp only [w_unit]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hw_pos.ne']
    let u_sph : RoundSphere (d - 1) 0 1 :=
      RoundSphere.ofSphere ⟨(eucSuccEquiv d hd).symm w_unit, by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hw_unit_norm]⟩
    obtain ⟨v, hvX, hdist_le⟩ := hNet u_sph
    have hv_norm : ‖v‖ = 1 := hSphere v hvX
    rw [RoundSphere.dist_eq_mul_angle one_pos, one_mul] at hdist_le
    have hv_sph : (eucSuccEquiv d hd).symm v ∈ Metric.sphere 0 1 := by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hv_norm]
    have hang_eq :
        InnerProductGeometry.angle (u_sph.val - 0)
          ((RoundSphere.ofSphere ⟨(eucSuccEquiv d hd).symm v, hv_sph⟩ :
            RoundSphere (d - 1) 0 1).val - 0) =
        InnerProductGeometry.angle w_unit v := by
      simp only [sub_zero, RoundSphere.val]
      change InnerProductGeometry.angle ((eucSuccEquiv d hd).symm w_unit)
        ((eucSuccEquiv d hd).symm v) = InnerProductGeometry.angle w_unit v
      simp [InnerProductGeometry.angle]
    rw [hang_eq] at hdist_le
    have hcos_le : Real.cos ε ≤ ⟪w_unit, v⟫ := by
      rw [InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hw_unit_norm hv_norm]
      exact Real.cos_le_cos_of_nonneg_of_le_pi
        (InnerProductGeometry.angle_nonneg w_unit v) (by linarith [Real.pi_pos]) hdist_le
    have hfv_ge : ‖w_raw‖ * Real.cos ε ≤ -f v := by
      rw [hw_apply v]
      have hid : ⟪w_raw, v⟫ = ‖w_raw‖ * ⟪w_unit, v⟫ := by
        dsimp only [w_unit]
        rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul]
      rw [hid]
      exact mul_le_mul_of_nonneg_left hcos_le hw_pos.le
    have hfz_le : -f z ≤ ‖w_raw‖ * Real.cos ε := by
      rw [hw_apply z]
      have hz_norm : ‖z‖ ≤ Real.cos ε := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz
      calc ⟪w_raw, z⟫ ≤ ‖w_raw‖ * ‖z‖ := real_inner_le_norm w_raw z
        _ ≤ ‖w_raw‖ * Real.cos ε := mul_le_mul_of_nonneg_left hz_norm hw_pos.le
    have h1 := hu_lt_K v (subset_convexHull ℝ _ hvX)
    linarith
  exact
    { carrier := convexHull ℝ (X : Set (Euc d))
      pts := X
      carrier_eq_convexHull := rfl
      interior_nonempty := ⟨0, mem_interior.mpr ⟨Metric.ball 0 (Real.cos ε),
        Metric.ball_subset_closedBall.trans hball_sub, Metric.isOpen_ball,
        Metric.mem_ball_self hcos_pos⟩⟩ }

/-- Quantitative inball, facet height, and Voronoi covering radius bounds for any spherical
$\varepsilon$-net polytope (`0 < ε < π / 2`, `2 ≤ d`, `L2032–2035`):
$\overline{B}(0, \cos\varepsilon) \subseteq P \subseteq \overline{B}(0, 1)$,
$\min_F s_F \ge \cos\varepsilon$, and $R_{\partial P}(P) \le \sin\varepsilon \le \varepsilon$. -/
theorem sphericalEpsNet_inball_and_voronoiRadius {d : ℕ} (hd : 2 ≤ d)
    (P : ConvexPolytope d) (hSphere : ∀ v : P.Vertex, ‖v.1‖ = 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε_pi : ε < Real.pi / 2)
    (hNet : ∀ u : RoundSphere (d - 1) 0 1,
      ∃ v : P.Vertex,
        dist u (RoundSphere.ofSphere ⟨(eucSuccEquiv d (by omega)).symm v.1, by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hSphere v]⟩) ≤ ε) :
    ∃ h0 : (0 : Euc d) ∈ interior P.carrier,
      P.carrier ⊆ Metric.closedBall (0 : Euc d) 1 ∧
      Real.cos ε ≤ minInscribedSupport P (by omega) h0 ∧
      boundaryVoronoiRadius P (by omega) ≤ Real.sin ε ∧
      Real.sin ε ≤ ε := by
  have hd1 : 1 ≤ d := by omega
  have hcos_pos : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, hε_pi⟩
  have hsin_nn : 0 ≤ Real.sin ε :=
    Real.sin_nonneg_of_nonneg_of_le_pi hε0.le (hε_pi.le.trans (by linarith [Real.pi_pos]))
  -- 1. `P.carrier ⊆ closedBall 0 1`:
  have hsub_one : P.carrier ⊆ Metric.closedBall (0 : Euc d) 1 := by
    rw [P.carrier_eq_convexHull_range_vertex]
    refine convexHull_min ?_ (convex_closedBall (0 : Euc d) 1)
    rintro _ ⟨v, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, hSphere v]
  -- 2. `closedBall 0 (cos ε) ⊆ P.carrier` via Hahn–Banach:
  have hball_cos : Metric.closedBall (0 : Euc d) (Real.cos ε) ⊆ P.carrier := by
    intro z hz
    by_contra hz_not
    obtain ⟨f, u_sep, hfz_lt, hu_lt_K⟩ :=
      geometric_hahn_banach_point_closed P.convex P.isClosed hz_not
    let w_raw : Euc d := -(InnerProductSpace.toDual ℝ (Euc d)).symm f
    have hw_apply : ∀ y : Euc d, -f y = ⟪w_raw, y⟫ := fun y ↦ by
      dsimp only [w_raw]
      rw [inner_neg_left, InnerProductSpace.toDual_symm_apply]
    have hw_ne : w_raw ≠ 0 := by
      intro hw0
      obtain ⟨v₀⟩ := (inferInstance : Nonempty P.Vertex)
      have h1 := hu_lt_K v₀.1 v₀.2.1
      have h2 := hw_apply v₀.1
      have h3 := hw_apply z
      rw [hw0, inner_zero_left] at h2 h3
      linarith
    have hw_pos : 0 < ‖w_raw‖ := norm_pos_iff.mpr hw_ne
    let w_unit : Euc d := ‖w_raw‖⁻¹ • w_raw
    have hw_unit_norm : ‖w_unit‖ = 1 := by
      dsimp only [w_unit]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hw_pos.ne']
    let u_sph : RoundSphere (d - 1) 0 1 :=
      RoundSphere.ofSphere ⟨(eucSuccEquiv d hd1).symm w_unit, by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hw_unit_norm]⟩
    obtain ⟨v, hdist_le⟩ := hNet u_sph
    rw [RoundSphere.dist_eq_mul_angle one_pos, one_mul] at hdist_le
    have hv_sph : (eucSuccEquiv d (by omega)).symm v.1 ∈ Metric.sphere 0 1 := by
      rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hSphere v]
    have hang_eq :
        InnerProductGeometry.angle (u_sph.val - 0)
          ((RoundSphere.ofSphere ⟨(eucSuccEquiv d (by omega)).symm v.1, hv_sph⟩ :
            RoundSphere (d - 1) 0 1).val - 0) =
        InnerProductGeometry.angle w_unit v.1 := by
      simp only [sub_zero, RoundSphere.val]
      change InnerProductGeometry.angle ((eucSuccEquiv d hd1).symm w_unit)
        ((eucSuccEquiv d (by omega)).symm v.1) = InnerProductGeometry.angle w_unit v.1
      simp [InnerProductGeometry.angle]
    rw [hang_eq] at hdist_le
    have hcos_le : Real.cos ε ≤ ⟪w_unit, v.1⟫ := by
      rw [InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one hw_unit_norm (hSphere v)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi
        (InnerProductGeometry.angle_nonneg w_unit v.1) (by linarith [Real.pi_pos]) hdist_le
    have hfv_ge : ‖w_raw‖ * Real.cos ε ≤ -f v.1 := by
      rw [hw_apply v.1]
      have hid : ⟪w_raw, v.1⟫ = ‖w_raw‖ * ⟪w_unit, v.1⟫ := by
        dsimp only [w_unit]
        rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul]
      rw [hid]
      exact mul_le_mul_of_nonneg_left hcos_le hw_pos.le
    have hfz_le : -f z ≤ ‖w_raw‖ * Real.cos ε := by
      rw [hw_apply z]
      have hz_norm : ‖z‖ ≤ Real.cos ε := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hz
      calc ⟪w_raw, z⟫ ≤ ‖w_raw‖ * ‖z‖ := real_inner_le_norm w_raw z
        _ ≤ ‖w_raw‖ * Real.cos ε := mul_le_mul_of_nonneg_left hz_norm hw_pos.le
    have h1 := hu_lt_K v.1 v.2.1
    linarith
  have h0 : (0 : Euc d) ∈ interior P.carrier :=
    mem_interior.mpr ⟨Metric.ball 0 (Real.cos ε),
      Metric.ball_subset_closedBall.trans hball_cos, Metric.isOpen_ball,
      Metric.mem_ball_self hcos_pos⟩
  -- 3. `cos ε ≤ inscribedFacetSupport P h0 F` for every facet `F`:
  have hcos_le_supp : Real.cos ε ≤ minInscribedSupport P hd1 h0 := by
    rw [minInscribedSupport, Finset.le_inf'_iff]
    intro F _
    obtain ⟨hwF, _, _, hPle⟩ := inscribedFacetNormal_props P h0 F
    have hz_mem : Real.cos ε • inscribedFacetNormal P h0 F ∈ P.carrier := by
      apply hball_cos
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hcos_pos, hwF, mul_one]
    have hle := hPle _ hz_mem
    rwa [inner_smul_right, real_inner_self_eq_norm_sq, hwF, one_pow, mul_one] at hle
  -- 4. `facetEnclosingRadius P F ≤ sin ε` for every facet `F` (`z_F := s_F • w_F ∈ aff(F)`):
  have hR_le_sin : boundaryVoronoiRadius P hd1 ≤ Real.sin ε := by
    refine (lem_jung_voronoi_radius P hd).trans ?_
    rw [Finset.sup'_le_iff]
    intro F _
    obtain ⟨hwF_raw, hsF_pos_raw, hFeq_raw, _⟩ := inscribedFacetNormal_props P h0 F
    set wF := inscribedFacetNormal P h0 F
    set sF := inscribedFacetSupport P h0 F
    have hwF : ‖wF‖ = 1 := hwF_raw
    have hsF_pos : 0 < sF := hsF_pos_raw
    have hFeq : ∀ x ∈ F.carrier, ⟪wF, x⟫ = sF := hFeq_raw
    have hsF_ge : Real.cos ε ≤ sF :=
      hcos_le_supp.trans (minInscribedSupport_le_facet P hd1 h0 F)
    -- Show `sF • wF ∈ affineSpan ℝ F.carrier`:
    obtain ⟨p₀, hp₀⟩ := F.nonempty
    have hdir_le :
        (affineSpan ℝ F.carrier).direction ≤ (Submodule.span ℝ ({wF} : Set (Euc d)))ᗮ := by
      rw [direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ hp₀, Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      dsimp only
      rw [vsub_eq_sub, SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left,
        inner_sub_left, real_inner_comm wF y, real_inner_comm wF p₀,
        hFeq y hy, hFeq p₀ hp₀, sub_self]
    have hwF_ne : wF ≠ 0 := by intro h; rw [h, norm_zero] at hwF; exact zero_ne_one hwF
    have hfin_orth : Module.finrank ℝ (Submodule.span ℝ ({wF} : Set (Euc d)))ᗮ = d - 1 := by
      have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({wF} : Set (Euc d)))
      rw [finrank_euclideanSpace_fin, finrank_span_singleton hwF_ne] at hsum
      omega
    have hfin_dir : Module.finrank ℝ (affineSpan ℝ F.carrier).direction = d - 1 := by
      rw [direction_affineSpan]
      have := F.finrank_add_one
      omega
    have hdir_eq : (affineSpan ℝ F.carrier).direction =
        (Submodule.span ℝ ({wF} : Set (Euc d)))ᗮ :=
      Submodule.eq_of_le_of_finrank_eq hdir_le (hfin_dir.trans hfin_orth.symm)
    have hdiff_dir : sF • wF -ᵥ p₀ ∈ (affineSpan ℝ F.carrier).direction := by
      rw [vsub_eq_sub, hdir_eq, Submodule.mem_orthogonal_singleton_iff_inner_left,
        inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hwF,
        real_inner_comm wF p₀, hFeq p₀ hp₀]
      ring
    have hzF_aff : sF • wF ∈ affineSpan ℝ F.carrier := by
      have hp₀_aff : p₀ ∈ affineSpan ℝ F.carrier := subset_affineSpan ℝ F.carrier hp₀
      simpa [vadd_vsub] using AffineSubspace.vadd_mem_of_mem_direction hdiff_dir hp₀_aff
    refine facetEnclosingRadius_le_of_ball P F hzF_aff hsin_nn fun v hv ↦ ?_
    have hvF : v.1 ∈ F.carrier := (F.mem_vertices_iff v).mp hv
    have hv_in : ⟪wF, v.1⟫ = sF := hFeq v.1 hvF
    have hsq : ‖v.1 - sF • wF‖ ^ 2 ≤ Real.sin ε ^ 2 := by
      rw [norm_sub_sq_real, hSphere v, norm_smul, Real.norm_eq_abs, abs_of_pos hsF_pos, hwF,
        mul_one, inner_smul_right, real_inner_comm wF v.1, hv_in]
      have hcos_sq : Real.cos ε ^ 2 ≤ sF ^ 2 := pow_le_pow_left₀ hcos_pos.le hsF_ge 2
      linarith [Real.sin_sq_add_cos_sq ε]
    exact (sq_le_sq₀ (norm_nonneg _) hsin_nn).mp hsq
  exact ⟨h0, hsub_one, hcos_le_supp, hR_le_sin, Real.sin_le hε0.le⟩

/-- Origin-centered radial homeomorphism $\Pi_P \colon \mathrm{BoundaryPoint}\,P \simeq_t
\mathrm{RoundSphere}\,(d - 1)\,0\,1$ for `2 ≤ d` and `(0 : Euc d) ∈ interior P.carrier`. -/
def originRadialHomeomorph {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d)
    (h0 : (0 : Euc d) ∈ interior P.carrier) :
    BoundaryPoint P ≃ₜ RoundSphere (d - 1) 0 1 :=
  let hd1 : 1 ≤ d := by omega
  let e_sph : Metric.sphere (0 : Euc d) 1 ≃ₜ Metric.sphere (0 : Euc ((d - 1) + 1)) 1 :=
    { toFun := fun z ↦ ⟨(eucSuccEquiv d hd1).symm z.1, by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
        exact mem_sphere_zero_iff_norm.mp z.2⟩
      invFun := fun w ↦ ⟨eucSuccEquiv d hd1 w.1, by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
        exact mem_sphere_zero_iff_norm.mp w.2⟩
      left_inv := fun z ↦ Subtype.ext (by simp)
      right_inv := fun w ↦ Subtype.ext (by simp)
      continuous_toFun := Continuous.subtype_mk
        ((eucSuccEquiv d hd1).symm.continuous.comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk
        ((eucSuccEquiv d hd1).continuous.comp continuous_subtype_val) _ }
  (BoundaryPoint.homeomorphFrontier P).trans
    ((radialBoundaryHomeomorph P h0 one_pos).trans
      (e_sph.trans (RoundSphere.homeomorphSphere (d - 1) 0 1).symm))

theorem originRadialHomeomorph_val {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d)
    (h0 : (0 : Euc d) ∈ interior P.carrier) (x : BoundaryPoint P) :
    eucSuccEquiv d (by omega) (originRadialHomeomorph P hd h0 x).val =
      ‖x.val‖⁻¹ • x.val := by
  change eucSuccEquiv d (by omega) ((eucSuccEquiv d (by omega)).symm (radialProj 0 1 x.val)) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  simp [radialProj, one_div]

theorem originRadialHomeomorph_symm_norm_mul {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d)
    (h0 : (0 : Euc d) ∈ interior P.carrier) (u : RoundSphere (d - 1) 0 1) :
    let z := ((originRadialHomeomorph P hd h0).symm u).val
    0 < ‖z‖ ∧ ‖z‖⁻¹ • z = eucSuccEquiv d (by omega) u.val := by
  set x := (originRadialHomeomorph P hd h0).symm u
  have hx_ne : x.val ≠ 0 := by
    simpa using frontier_ne_center h0 x.2
  have hpos : 0 < ‖x.val‖ := norm_pos_iff.mpr hx_ne
  have h1 := originRadialHomeomorph_val P hd h0 x
  rw [Homeomorph.apply_symm_apply] at h1
  exact ⟨hpos, h1.symm⟩

private theorem inscribed_radial_real_alg {c_P s r₁ r₂ h₂ a₁ a₂ D_sq U_sq : ℝ}
    (hc : 0 < c_P) (hs_ge_c : c_P ≤ s) (hr₁_ge_s : s ≤ r₁) (hab : r₁ ≤ r₂) (hr₂_le_1 : r₂ ≤ 1)
    (hb_le : h₂ ≤ s) (ha₁_nn : 0 ≤ a₁) (_ha₂_nn : 0 ≤ a₂)
    (hr₁_sq : r₁ ^ 2 = s ^ 2 + a₁ ^ 2) (hr₂_sq : r₂ ^ 2 = h₂ ^ 2 + a₂ ^ 2)
    (hD_ge : (s - h₂) ^ 2 + (a₂ - a₁) ^ 2 ≤ D_sq)
    (hD_nn : 0 ≤ D_sq) (hU_nn : 0 ≤ U_sq)
    (hID : D_sq = (r₁ - r₂) ^ 2 + r₁ * r₂ * U_sq) :
    c_P ^ 2 * D_sq ≤ U_sq := by
  have hs_pos : 0 < s := hc.trans_le hs_ge_c
  have hr₂_ge_s : s ≤ r₂ := hr₁_ge_s.trans hab
  have hs_le_1 : s ≤ 1 := hr₂_ge_s.trans hr₂_le_1
  set b₂ := Real.sqrt (r₂ ^ 2 - s ^ 2)
  have hb₂_nn : 0 ≤ b₂ := Real.sqrt_nonneg _
  have hb₂_sq : b₂ ^ 2 = r₂ ^ 2 - s ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ hs_pos.le hr₂_ge_s 2))
  have ha₁_le_b₂ : a₁ ≤ b₂ := by
    have hsq : a₁ ^ 2 ≤ b₂ ^ 2 := by
      have hr12 := pow_le_pow_left₀ (hs_pos.le.trans hr₁_ge_s) hab 2
      linarith [hr₁_sq, hb₂_sq, hr12]
    exact (sq_le_sq₀ ha₁_nn hb₂_nn).mp hsq
  have hdot_le : s * h₂ + a₁ * a₂ ≤ s ^ 2 + a₁ * b₂ := by
    rcases le_or_gt a₂ b₂ with ha₂_le | ha₂_gt
    · have h1 : a₁ * a₂ ≤ a₁ * b₂ := mul_le_mul_of_nonneg_left ha₂_le ha₁_nn
      have h2 : s * h₂ ≤ s ^ 2 := by
        have := mul_le_mul_of_nonneg_left hb_le hs_pos.le
        rwa [← sq] at this
      linarith
    · have hden_pos : 0 < a₂ + b₂ := by linarith
      have hdiff_sq : a₂ ^ 2 - b₂ ^ 2 = (s - h₂) * (s + h₂) := by
        calc a₂ ^ 2 - b₂ ^ 2 = (r₂ ^ 2 - h₂ ^ 2) - (r₂ ^ 2 - s ^ 2) := by linarith [hr₂_sq, hb₂_sq]
          _ = (s - h₂) * (s + h₂) := by ring
      have hsh_nn : 0 ≤ s + h₂ := by
        have hpos_prod : 0 < (s - h₂) * (s + h₂) := by
          rw [← hdiff_sq]
          exact sub_pos.mpr (pow_lt_pow_left₀ ha₂_gt hb₂_nn (by decide : 2 ≠ 0))
        have hsub_pos : 0 < s - h₂ := by
          by_contra hle0
          have h0 : s - h₂ = 0 := le_antisymm (le_of_not_gt hle0) (sub_nonneg.mpr hb_le)
          rw [h0, zero_mul] at hpos_prod
          exact lt_irrefl 0 hpos_prod
        exact le_of_lt ((mul_pos_iff_of_pos_left hsub_pos).mp hpos_prod)
      have hmul_ab : (a₂ + b₂) * (a₁ * (a₂ - b₂)) ≤ (a₂ + b₂) * (s * (s - h₂)) := by
        have h1 : a₁ * (s + h₂) ≤ b₂ * (2 * s) :=
          mul_le_mul ha₁_le_b₂ (by linarith [hb_le]) hsh_nn hb₂_nn
        have h2 : b₂ * (2 * s) ≤ (a₂ + b₂) * s := by
          have : 2 * b₂ ≤ a₂ + b₂ := by linarith
          calc b₂ * (2 * s) = (2 * b₂) * s := by ring
            _ ≤ (a₂ + b₂) * s := mul_le_mul_of_nonneg_right this hs_pos.le
        have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (sub_nonneg.mpr hb_le)
        calc (a₂ + b₂) * (a₁ * (a₂ - b₂))
            = a₁ * (a₂ ^ 2 - b₂ ^ 2) := by ring
          _ = a₁ * ((s - h₂) * (s + h₂)) := by rw [hdiff_sq]
          _ = (s - h₂) * (a₁ * (s + h₂)) := by ring
          _ ≤ (s - h₂) * ((a₂ + b₂) * s) := h3
          _ = (a₂ + b₂) * (s * (s - h₂)) := by ring
      have hfrac : a₁ * (a₂ - b₂) ≤ s * (s - h₂) := le_of_mul_le_mul_left hmul_ab hden_pos
      linarith
  have hd_ge_b₂_sub : (b₂ - a₁) ^ 2 ≤ D_sq := by
    have h1 : (s - h₂) ^ 2 + (a₂ - a₁) ^ 2 = r₁ ^ 2 + r₂ ^ 2 - 2 * (s * h₂ + a₁ * a₂) := by
      calc (s - h₂) ^ 2 + (a₂ - a₁) ^ 2
          = (s ^ 2 + a₁ ^ 2) + (h₂ ^ 2 + a₂ ^ 2) - 2 * (s * h₂ + a₁ * a₂) := by ring
        _ = r₁ ^ 2 + r₂ ^ 2 - 2 * (s * h₂ + a₁ * a₂) := by rw [← hr₁_sq, ← hr₂_sq]
    have h2 : (b₂ - a₁) ^ 2 = r₁ ^ 2 + r₂ ^ 2 - 2 * (s ^ 2 + a₁ * b₂) := by
      calc (b₂ - a₁) ^ 2
          = (s ^ 2 + a₁ ^ 2) + (s ^ 2 + b₂ ^ 2) - 2 * (s ^ 2 + a₁ * b₂) := by ring
        _ = r₁ ^ 2 + r₂ ^ 2 - 2 * (s ^ 2 + a₁ * b₂) := by linarith [hr₁_sq, hb₂_sq]
    linarith [hD_ge, hdot_le, h1, h2]
  have h1ms_nn : 0 ≤ 1 - s ^ 2 := sub_nonneg.mpr (by
    calc s ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hs_pos.le hs_le_1 2
      _ = 1 := one_pow 2)
  have ha₁_bound : a₁ ≤ Real.sqrt (1 - s ^ 2) * r₁ := by
    have hr₁_le_1 : r₁ ≤ 1 := hab.trans hr₂_le_1
    have hr₁_sq_le : r₁ ^ 2 ≤ 1 := by
      calc r₁ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (hs_pos.le.trans hr₁_ge_s) hr₁_le_1 2
        _ = 1 := one_pow 2
    have hsq : a₁ ^ 2 ≤ (Real.sqrt (1 - s ^ 2) * r₁) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1ms_nn]
      have : r₁ ^ 2 - s ^ 2 ≤ (1 - s ^ 2) * r₁ ^ 2 := by
        have hsub : (1 - s ^ 2) * r₁ ^ 2 - (r₁ ^ 2 - s ^ 2) = s ^ 2 * (1 - r₁ ^ 2) := by ring
        have hnn : 0 ≤ s ^ 2 * (1 - r₁ ^ 2) := mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hr₁_sq_le)
        linarith
      linarith [hr₁_sq]
    exact (sq_le_sq₀ ha₁_nn (mul_nonneg (Real.sqrt_nonneg _) (hs_pos.le.trans hr₁_ge_s))).mp hsq
  have hb₂_bound : b₂ ≤ Real.sqrt (1 - s ^ 2) * r₂ := by
    have hr₂_sq_le : r₂ ^ 2 ≤ 1 := by
      calc r₂ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (hs_pos.le.trans hr₂_ge_s) hr₂_le_1 2
        _ = 1 := one_pow 2
    have hsq : b₂ ^ 2 ≤ (Real.sqrt (1 - s ^ 2) * r₂) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1ms_nn, hb₂_sq]
      have hsub : (1 - s ^ 2) * r₂ ^ 2 - (r₂ ^ 2 - s ^ 2) = s ^ 2 * (1 - r₂ ^ 2) := by ring
      have hnn : 0 ≤ s ^ 2 * (1 - r₂ ^ 2) := mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hr₂_sq_le)
      linarith
    exact (sq_le_sq₀ hb₂_nn (mul_nonneg (Real.sqrt_nonneg _) (hs_pos.le.trans hr₂_ge_s))).mp hsq
  have hr_diff_le : (r₁ - r₂) ^ 2 ≤ (1 - s ^ 2) * D_sq := by
    have hid_r : (r₂ - r₁) * (r₁ + r₂) = (b₂ - a₁) * (a₁ + b₂) := by
      calc (r₂ - r₁) * (r₁ + r₂) = r₂ ^ 2 - r₁ ^ 2 := by ring
        _ = (s ^ 2 + b₂ ^ 2) - (s ^ 2 + a₁ ^ 2) := by linarith [hr₁_sq, hb₂_sq]
        _ = (b₂ - a₁) * (a₁ + b₂) := by ring
    have hr_le : r₂ - r₁ ≤ Real.sqrt (1 - s ^ 2) * (b₂ - a₁) := by
      refine le_of_mul_le_mul_right ?_ (show 0 < r₁ + r₂ by linarith [hs_pos, hr₁_ge_s, hr₂_ge_s])
      rw [hid_r]
      calc (b₂ - a₁) * (a₁ + b₂)
          ≤ (b₂ - a₁) * (Real.sqrt (1 - s ^ 2) * (r₁ + r₂)) :=
            mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr ha₁_le_b₂)
        _ = Real.sqrt (1 - s ^ 2) * (b₂ - a₁) * (r₁ + r₂) := by ring
    have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hab) hr_le 2
    rw [mul_pow, Real.sq_sqrt h1ms_nn] at hsq
    calc (r₁ - r₂) ^ 2 = (r₂ - r₁) ^ 2 := by ring
      _ ≤ (1 - s ^ 2) * (b₂ - a₁) ^ 2 := hsq
      _ ≤ (1 - s ^ 2) * D_sq := mul_le_mul_of_nonneg_left hd_ge_b₂_sub h1ms_nn
  have hr12_le_1 : r₁ * r₂ ≤ 1 := by
    have hr₁_le_1 : r₁ ≤ 1 := hab.trans hr₂_le_1
    calc r₁ * r₂ ≤ 1 * 1 := mul_le_mul hr₁_le_1 hr₂_le_1 (hs_pos.le.trans hr₂_ge_s) zero_le_one
      _ = 1 := one_mul 1
  have hs2_ge : c_P ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hc.le hs_ge_c 2
  have hs_D_le : s ^ 2 * D_sq ≤ r₁ * r₂ * U_sq := by
    have hsum : s ^ 2 * D_sq + (1 - s ^ 2) * D_sq = D_sq := by ring
    linarith [hID, hr_diff_le, hsum]
  calc c_P ^ 2 * D_sq
      ≤ s ^ 2 * D_sq := mul_le_mul_of_nonneg_right hs2_ge hD_nn
    _ ≤ r₁ * r₂ * U_sq := hs_D_le
    _ ≤ 1 * U_sq := mul_le_mul_of_nonneg_right hr12_le_1 hU_nn
    _ = U_sq := one_mul _

/-- Pointwise chordal contraction of radial projection outside $\overline{B}(0, c_P)$:
for any $x_1, x_2 \in \mathbb{R}^d$ with $\|x_1\| \ge c_P > 0$ and $\|x_2\| \ge c_P > 0$,
$\bigl\|\|x_1\|⁻¹ x_1 - \|x_2\|⁻¹ x_2\bigr\| \le c_P⁻¹ \|x_1 - x_2\|$. -/
theorem norm_unitProj_sub_le_inv_mul {d : ℕ} {c_P : ℝ} (hc : 0 < c_P) {x₁ x₂ : Euc d}
    (hx₁ : c_P ≤ ‖x₁‖) (hx₂ : c_P ≤ ‖x₂‖) :
    ‖‖x₁‖⁻¹ • x₁ - ‖x₂‖⁻¹ • x₂‖ ≤ c_P⁻¹ * ‖x₁ - x₂‖ := by
  set r₁ := ‖x₁‖
  set r₂ := ‖x₂‖
  have hr₁_pos : 0 < r₁ := hc.trans_le hx₁
  have hr₂_pos : 0 < r₂ := hc.trans_le hx₂
  set u₁ := r₁⁻¹ • x₁
  set u₂ := r₂⁻¹ • x₂
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₁_pos, inv_mul_cancel₀ hr₁_pos.ne']
  have hu₂ : ‖u₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₂_pos, inv_mul_cancel₀ hr₂_pos.ne']
  have hx₁_eq : x₁ = r₁ • u₁ := by dsimp [u₁]; rw [smul_inv_smul₀ hr₁_pos.ne']
  have hx₂_eq : x₂ = r₂ • u₂ := by dsimp [u₂]; rw [smul_inv_smul₀ hr₂_pos.ne']
  have hid : ‖x₁ - x₂‖ ^ 2 = (r₁ - r₂) ^ 2 + r₁ * r₂ * ‖u₁ - u₂‖ ^ 2 := by
    have h1 : ‖r₁ • u₁‖ = |r₁| := by rw [norm_smul, Real.norm_eq_abs, hu₁, mul_one]
    have h2 : ‖r₂ • u₂‖ = |r₂| := by rw [norm_smul, Real.norm_eq_abs, hu₂, mul_one]
    conv_lhs => rw [hx₁_eq, hx₂_eq]
    rw [norm_sub_sq_real, norm_sub_sq_real, h1, h2, sq_abs, sq_abs, hu₁, hu₂,
      real_inner_smul_left, inner_smul_right]
    ring
  have hprod_ge : c_P ^ 2 ≤ r₁ * r₂ := by
    calc c_P ^ 2 = c_P * c_P := sq c_P
      _ ≤ r₁ * r₂ := mul_le_mul hx₁ hx₂ hc.le hr₁_pos.le
  have hsq : c_P ^ 2 * ‖u₁ - u₂‖ ^ 2 ≤ ‖x₁ - x₂‖ ^ 2 := by
    calc c_P ^ 2 * ‖u₁ - u₂‖ ^ 2
        ≤ r₁ * r₂ * ‖u₁ - u₂‖ ^ 2 := mul_le_mul_of_nonneg_right hprod_ge (sq_nonneg _)
      _ ≤ (r₁ - r₂) ^ 2 + r₁ * r₂ * ‖u₁ - u₂‖ ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
      _ = ‖x₁ - x₂‖ ^ 2 := hid.symm
  have hdiv : ‖u₁ - u₂‖ ^ 2 ≤ (c_P⁻¹ * ‖x₁ - x₂‖) ^ 2 := by
    rw [mul_pow, inv_pow]
    exact (le_inv_mul_iff₀ (sq_pos_of_pos hc)).mpr hsq
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hdiv

/-- Global $c_P⁻¹$-chordal Lipschitz bound for the inverse radial map
$\Psi_P \colon S^{d-1} \to \partial P$ on any inscribed polytope
$\overline{B}(0, c_P) \subseteq P \subseteq \overline{B}(0, 1)$ (`0 < c_P ≤ 1`):
for all $x_1, x_2 \in \partial P$, $\|x_1 - x_2\| \le c_P⁻¹ \bigl\|\|x_1\|⁻¹ x_1 -
\|x_2\|⁻¹ x_2\bigr\|$. -/
theorem norm_sub_le_inv_mul_unitProj {d : ℕ} (P : ConvexPolytope d) (hd : 1 ≤ d)
    (h0 : (0 : Euc d) ∈ interior P.carrier)
    (hInscribed : P.carrier ⊆ Metric.closedBall (0 : Euc d) 1)
    (x₁ x₂ : BoundaryPoint P) :
    ‖x₁.val - x₂.val‖ ≤
      (minInscribedSupport P hd h0)⁻¹ *
        ‖‖x₁.val‖⁻¹ • x₁.val - ‖x₂.val‖⁻¹ • x₂.val‖ := by
  suffices hord : ∀ a b : BoundaryPoint P, ‖a.val‖ ≤ ‖b.val‖ →
      ‖a.val - b.val‖ ≤
        (minInscribedSupport P hd h0)⁻¹ * ‖‖a.val‖⁻¹ • a.val - ‖b.val‖⁻¹ • b.val‖ by
    rcases le_total ‖x₁.val‖ ‖x₂.val‖ with hle | hle
    · exact hord x₁ x₂ hle
    · rw [norm_sub_rev x₁.val x₂.val, norm_sub_rev (‖x₁.val‖⁻¹ • x₁.val)]
      exact hord x₂ x₁ hle
  intro a b hab_norm
  set c_P := minInscribedSupport P hd h0
  have hc_pos : 0 < c_P := minInscribedSupport_pos P hd h0
  obtain ⟨F, _, haF⟩ := Set.mem_iUnion₂.mp (P.frontier_eq_biUnion_facets ▸ a.2)
  obtain ⟨hwF_raw, hs_pos_raw, hFeq_raw, hPle_raw⟩ := inscribedFacetNormal_props P h0 F
  set wF := inscribedFacetNormal P h0 F
  set s := inscribedFacetSupport P h0 F
  have hwF : ‖wF‖ = 1 := hwF_raw
  have hs_pos : 0 < s := hs_pos_raw
  have hs_ge_c : c_P ≤ s := minInscribedSupport_le_facet P hd h0 F
  set r₁ := ‖a.val‖
  set r₂ := ‖b.val‖
  have ha_in : ⟪wF, a.val⟫ = s := hFeq_raw a.val haF
  have hb_in_le : ⟪wF, b.val⟫ ≤ s := hPle_raw b.val (P.isClosed.frontier_subset b.2)
  have hr₁_ge_s : s ≤ r₁ := by
    calc s = ⟪wF, a.val⟫ := ha_in.symm
      _ ≤ ‖wF‖ * ‖a.val‖ := real_inner_le_norm wF a.val
      _ = r₁ := by rw [hwF, one_mul]
  have hr₂_le_1 : r₂ ≤ 1 := by
    have hbP := hInscribed (P.isClosed.frontier_subset b.2)
    simpa [r₂, Metric.mem_closedBall, dist_zero_right] using hbP
  have hr₁_pos : 0 < r₁ := hs_pos.trans_le hr₁_ge_s
  have hr₂_pos : 0 < r₂ := hr₁_pos.trans_le hab_norm
  set h₂ := ⟪wF, b.val⟫
  let y₁ : Euc d := a.val - s • wF
  let y₂ : Euc d := b.val - h₂ • wF
  have hy₁_orth : ⟪wF, y₁⟫ = 0 := by
    dsimp [y₁]
    rw [inner_sub_right, ha_in, inner_smul_right, real_inner_self_eq_norm_sq, hwF]
    ring
  have hy₂_orth : ⟪wF, y₂⟫ = 0 := by
    dsimp [y₂]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hwF]
    ring
  set a₁ := ‖y₁‖
  set a₂ := ‖y₂‖
  have hr₁_sq : r₁ ^ 2 = s ^ 2 + a₁ ^ 2 := by
    have ha_decomp : a.val = s • wF + y₁ := by dsimp [y₁]; abel
    calc r₁ ^ 2 = ‖s • wF + y₁‖ ^ 2 := by rw [← ha_decomp]
      _ = s ^ 2 + a₁ ^ 2 := by
          rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hwF, mul_one,
            real_inner_smul_left, hy₁_orth]
          ring
  have hr₂_sq : r₂ ^ 2 = h₂ ^ 2 + a₂ ^ 2 := by
    have hb_decomp : b.val = h₂ • wF + y₂ := by dsimp [y₂]; abel
    calc r₂ ^ 2 = ‖h₂ • wF + y₂‖ ^ 2 := by rw [← hb_decomp]
      _ = h₂ ^ 2 + a₂ ^ 2 := by
          rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hwF, mul_one, sq_abs,
            real_inner_smul_left, hy₂_orth]
          ring
  have hnorm_ab_sq : ‖a.val - b.val‖ ^ 2 = (s - h₂) ^ 2 + ‖y₁ - y₂‖ ^ 2 := by
    have hsub : a.val - b.val = (s - h₂) • wF + (y₁ - y₂) := by dsimp [y₁, y₂]; module
    rw [hsub, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hwF, mul_one, sq_abs,
      real_inner_smul_left, inner_sub_right, hy₁_orth, hy₂_orth]
    ring
  have hD_ge : (s - h₂) ^ 2 + (a₂ - a₁) ^ 2 ≤ ‖a.val - b.val‖ ^ 2 := by
    have htri : |a₁ - a₂| ≤ ‖y₁ - y₂‖ := abs_norm_sub_norm_le y₁ y₂
    have hsq := pow_le_pow_left₀ (abs_nonneg _) htri 2
    rw [sq_abs] at hsq
    have hrev : (a₂ - a₁) ^ 2 = (a₁ - a₂) ^ 2 := by ring
    linarith [hnorm_ab_sq, hsq, hrev]
  set u₁ := r₁⁻¹ • a.val
  set u₂ := r₂⁻¹ • b.val
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₁_pos, inv_mul_cancel₀ hr₁_pos.ne']
  have hu₂ : ‖u₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr₂_pos, inv_mul_cancel₀ hr₂_pos.ne']
  have ha_eq : a.val = r₁ • u₁ := by dsimp [u₁]; rw [smul_inv_smul₀ hr₁_pos.ne']
  have hb_eq : b.val = r₂ • u₂ := by dsimp [u₂]; rw [smul_inv_smul₀ hr₂_pos.ne']
  have hid : ‖a.val - b.val‖ ^ 2 = (r₁ - r₂) ^ 2 + r₁ * r₂ * ‖u₁ - u₂‖ ^ 2 := by
    have h1 : ‖r₁ • u₁‖ = |r₁| := by rw [norm_smul, Real.norm_eq_abs, hu₁, mul_one]
    have h2 : ‖r₂ • u₂‖ = |r₂| := by rw [norm_smul, Real.norm_eq_abs, hu₂, mul_one]
    conv_lhs => rw [ha_eq, hb_eq]
    rw [norm_sub_sq_real, norm_sub_sq_real, h1, h2, sq_abs, sq_abs, hu₁, hu₂,
      real_inner_smul_left, inner_smul_right]
    ring
  have hs_mul_le : c_P ^ 2 * ‖a.val - b.val‖ ^ 2 ≤ ‖u₁ - u₂‖ ^ 2 :=
    inscribed_radial_real_alg hc_pos hs_ge_c hr₁_ge_s hab_norm hr₂_le_1 hb_in_le
      (norm_nonneg y₁) (norm_nonneg y₂) hr₁_sq hr₂_sq hD_ge (sq_nonneg _) (sq_nonneg _) hid
  have hdiv : ‖a.val - b.val‖ ^ 2 ≤ (c_P⁻¹ * ‖u₁ - u₂‖) ^ 2 := by
    rw [mul_pow, inv_pow]
    exact (le_inv_mul_iff₀ (sq_pos_of_pos hc_pos)).mpr hs_mul_le
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hdiv

/-- Elementary trig inequality $\theta \cos(\theta / 2) \le 2 \sin(\theta / 2)$ for all
$\theta \in [0, \pi]$ (since $\frac{d}{dx}(\sin x - x \cos x) = x \sin x \ge 0$ on
$[0, \pi / 2]$). -/
private theorem angle_mul_cos_half_le_two_sin_half {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    θ * Real.cos (θ / 2) ≤ 2 * Real.sin (θ / 2) := by
  set x := θ / 2
  have hx0 : 0 ≤ x := by dsimp [x]; linarith
  have hx_pi2 : x ≤ Real.pi / 2 := by dsimp [x]; linarith
  -- Apply MVT / `convex` or `monotoneOn_of_deriv_nonneg` to `g t := Real.sin t - t * Real.cos t`:
  let g : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (t * Real.sin t) t := fun t ↦ by
    have hsub := (Real.hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t))
    convert hsub using 1
    ring
  have hg_mono : MonotoneOn g (Icc 0 (Real.pi / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hg_deriv t).deriv]
    exact mul_nonneg ht.1.le
      (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (ht.2.le.trans (by linarith [Real.pi_pos])))
  have hg_x : g 0 ≤ g x := hg_mono ⟨le_rfl, by positivity⟩ ⟨hx0, hx_pi2⟩ hx0
  dsimp [g] at hg_x
  simp only [Real.sin_zero, zero_mul, sub_zero] at hg_x
  have hθ_eq : θ = 2 * x := by dsimp [x]; ring
  rw [hθ_eq]
  linarith

/-- Along any continuous path `σ : Path u₁ u₂` on `Metric.sphere (0 : Euc d) 1`, the spherical angle
`InnerProductGeometry.angle u₁.1 u₂.1` is bounded above by the Euclidean path variation
`eVariationOn σ Set.univ`. -/
private theorem angle_le_eVariationOn_unitSphere {d : ℕ}
    {u₁ u₂ : Metric.sphere (0 : Euc d) 1} (σ : Path u₁ u₂) :
    ENNReal.ofReal (InnerProductGeometry.angle u₁.1 u₂.1) ≤ eVariationOn σ Set.univ := by
  by_cases htop : eVariationOn σ Set.univ = ∞
  · rw [htop]; exact le_top
  · -- Show `(cos η) * angle u₁ u₂ ≤ (eVariationOn σ univ).toReal` for all `η ∈ (0, π / 2)`:
    rw [← ENNReal.ofReal_toReal htop]
    refine ENNReal.ofReal_le_ofReal ?_
    suffices hcos_all : ∀ η ∈ Ioo (0 : ℝ) (Real.pi / 2),
        Real.cos η * InnerProductGeometry.angle u₁.1 u₂.1 ≤ (eVariationOn σ Set.univ).toReal by
      by_contra hlt
      push Not at hlt
      set A := InnerProductGeometry.angle u₁.1 u₂.1
      set V := (eVariationOn σ Set.univ).toReal
      have hA_pos : 0 < A := by
        have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
        linarith
      -- Continuity of `cos` at `0` (`cos 0 = 1`):
      have htend : Tendsto (fun η : ℝ ↦ Real.cos η * A) (𝓝[>] 0) (𝓝 (Real.cos 0 * A)) :=
        ((Real.continuous_cos.continuousAt (x := 0)).tendsto.mono_left
          nhdsWithin_le_nhds).mul_const A
      rw [Real.cos_zero, one_mul] at htend
      have hev1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), V < Real.cos η * A :=
        htend.eventually (lt_mem_nhds hlt)
      have hev2 : ∀ᶠ η in 𝓝[>] (0 : ℝ), η ∈ Ioo (0 : ℝ) (Real.pi / 2) :=
        Ioo_mem_nhdsGT (by positivity)
      obtain ⟨η, hη_V, hη_Ioo⟩ := (hev1.and hev2).exists
      linarith [hcos_all η hη_Ioo]
    intro η hη
    have hcos_pos : 0 < Real.cos η :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hη.1, Real.pi_pos], hη.2⟩
    have hsin_pos : 0 < 2 * Real.sin η :=
      mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi hη.1 (hη.2.trans (by linarith [Real.pi_pos])))
    -- Uniform continuity of `t : ℝ ↦ σ (projIcc 0 1 zero_le_one t)` on compact `Icc 0 1`:
    let γ : ℝ → Metric.sphere (0 : Euc d) 1 := fun t ↦ σ (Set.projIcc 0 1 zero_le_one t)
    have hγ_cont : Continuous γ := σ.continuous.comp continuous_projIcc
    obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hγ_cont.continuousOn) (2 * Real.sin η)
      hsin_pos
    obtain ⟨m, hm_gt⟩ := exists_nat_gt (1 / δ)
    have hm_pos : 0 < m := by
      by_contra hm0
      have hm_z : m = 0 := Nat.eq_zero_of_not_pos hm0
      subst hm_z
      simp only [Nat.cast_zero] at hm_gt
      linarith [div_pos zero_lt_one hδ_pos]
    have hm_real_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hstep_lt : (1 : ℝ) / (m : ℝ) < δ := by
      rw [div_lt_iff₀ hm_real_pos]
      have h := (div_lt_iff₀ hδ_pos).mp hm_gt
      linarith
    let pts : ℕ → unitInterval := fun k ↦
      Set.projIcc 0 1 zero_le_one ((k : ℝ) / (m : ℝ))
    have hpts_mono : Monotone pts := fun i j hij ↦
      Set.monotone_projIcc zero_le_one
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hm_real_pos.le)
    have hpts_0 : pts 0 = 0 := by
      ext; simp [pts]
    have hpts_m : pts m = 1 := by
      ext; simp [pts, div_self hm_real_pos.ne']
    -- Triangle inequality for `InnerProductGeometry.angle` via `RoundSphere (d - 1) 0 1`:
    have hd1 : 1 ≤ d := by
      by_contra hd0
      have hd_z : d = 0 := by omega
      subst hd_z
      have hu1_norm : ‖u₁.1‖ = 1 := mem_sphere_zero_iff_norm.mp u₁.2
      have hu1_zero : u₁.1 = 0 := Subsingleton.elim _ _
      rw [hu1_zero, norm_zero] at hu1_norm
      exact zero_ne_one hu1_norm
    let toRS : Metric.sphere (0 : Euc d) 1 → RoundSphere (d - 1) 0 1 := fun z ↦
      RoundSphere.ofSphere ⟨(eucSuccEquiv d hd1).symm z.1, by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
        exact mem_sphere_zero_iff_norm.mp z.2⟩
    have hdist_toRS : ∀ a b : Metric.sphere (0 : Euc d) 1,
        dist (toRS a) (toRS b) = InnerProductGeometry.angle a.1 b.1 := fun a b ↦ by
      rw [RoundSphere.dist_eq_mul_angle one_pos, one_mul]
      simp only [toRS, sub_zero, RoundSphere.val, InnerProductGeometry.angle,
        LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.norm_map]
    -- Telescoping triangle inequality along `k = 0..m`:
    have hang_sum : InnerProductGeometry.angle u₁.1 u₂.1 ≤
        ∑ k ∈ Finset.range m,
          InnerProductGeometry.angle (σ (pts k)).1 (σ (pts (k + 1))).1 := by
      have htel : ∀ k ≤ m, dist (toRS (σ (pts 0))) (toRS (σ (pts k))) ≤
          ∑ j ∈ Finset.range k, dist (toRS (σ (pts j))) (toRS (σ (pts (j + 1)))) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [Finset.sum_range_succ]
          exact (dist_triangle _ (toRS (σ (pts k))) _).trans
            (add_le_add_left (ih (Nat.le_of_succ_le hk)) _)
      have hm_le := htel m le_rfl
      rw [hpts_0, hpts_m, σ.source, σ.target, hdist_toRS] at hm_le
      exact hm_le.trans_eq (Finset.sum_congr rfl fun k _ ↦ hdist_toRS _ _)
    -- On each subinterval `k < m`, `‖σ(pts k) - σ(pts (k+1))‖ < 2 sin η`, so `θ_k / 2 < η`:
    have hterm_le : ∀ k ∈ Finset.range m,
        Real.cos η * InnerProductGeometry.angle (σ (pts k)).1 (σ (pts (k + 1))).1 ≤
          dist (σ (pts k)) (σ (pts (k + 1))) := by
      intro k hk
      have hk_lt : k < m := Finset.mem_range.mp hk
      set a := σ (pts k)
      set b := σ (pts (k + 1))
      set θ_k := InnerProductGeometry.angle a.1 b.1
      have hθ0 : 0 ≤ θ_k := InnerProductGeometry.angle_nonneg a.1 b.1
      have hθpi : θ_k ≤ Real.pi := InnerProductGeometry.angle_le_pi a.1 b.1
      have ha_norm : ‖a.1‖ = 1 := mem_sphere_zero_iff_norm.mp a.2
      have hb_norm : ‖b.1‖ = 1 := mem_sphere_zero_iff_norm.mp b.2
      -- Chordal identity `‖a - b‖ = 2 * sin (θ_k / 2)`:
      have hchord_sq : ‖a.1 - b.1‖ ^ 2 = (2 * Real.sin (θ_k / 2)) ^ 2 := by
        rw [norm_sub_sq_real, ha_norm, hb_norm,
          InnerProductGeometry.inner_eq_cos_angle_of_norm_eq_one ha_norm hb_norm]
        have hcos2 := Real.cos_two_mul (θ_k / 2)
        have h2 : 2 * (θ_k / 2) = θ_k := by ring
        rw [h2] at hcos2
        linarith [Real.sin_sq_add_cos_sq (θ_k / 2)]
      have hsin_nn : 0 ≤ Real.sin (θ_k / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hchord : dist a b = 2 * Real.sin (θ_k / 2) := by
        rw [Subtype.dist_eq, dist_eq_norm]
        exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hchord_sq
      -- Uniform continuity gives `dist a b < 2 * Real.sin η`:
      have ht1_mem : ((k : ℝ) / (m : ℝ)) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hm_real_pos).mpr (by exact_mod_cast hk_lt.le)⟩
      have ht2_mem : (((k + 1 : ℕ) : ℝ) / (m : ℝ)) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hm_real_pos).mpr (by exact_mod_cast hk_lt)⟩
      have hdt : dist ((k : ℝ) / (m : ℝ)) (((k + 1 : ℕ) : ℝ) / (m : ℝ)) < δ := by
        rw [Real.dist_eq, Nat.cast_add, Nat.cast_one]
        have hsub : (k : ℝ) / (m : ℝ) - ((k : ℝ) + 1) / (m : ℝ) = -(1 / (m : ℝ)) := by ring
        rw [hsub, abs_neg, abs_of_pos (div_pos zero_lt_one hm_real_pos)]
        exact hstep_lt
      have huc : dist a b < 2 * Real.sin η := by
        simpa [γ, pts, a, b] using hδ_uc _ ht1_mem _ ht2_mem hdt
      have hsin_lt : Real.sin (θ_k / 2) < Real.sin η := by linarith [hchord, huc]
      have hhalf_lt : θ_k / 2 < η := by
        by_contra hge
        push Not at hge
        have hle_sin : Real.sin η ≤ Real.sin (θ_k / 2) :=
          Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hη.1]) (by linarith) hge
        linarith
      have hcos_le : Real.cos η ≤ Real.cos (θ_k / 2) :=
        Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos, hη.2])
          hhalf_lt.le
      calc Real.cos η * θ_k
          ≤ Real.cos (θ_k / 2) * θ_k := mul_le_mul_of_nonneg_right hcos_le hθ0
        _ = θ_k * Real.cos (θ_k / 2) := mul_comm _ _
        _ ≤ 2 * Real.sin (θ_k / 2) := angle_mul_cos_half_le_two_sin_half hθ0 hθpi
        _ = dist a b := hchord.symm
    -- Bound finite sum of `edist` by `eVariationOn σ Set.univ`:
    have hsum_var :
        (∑ k ∈ Finset.range m, edist (σ (pts k)) (σ (pts (k + 1)))) ≤
          eVariationOn σ Set.univ := by
      have hcomm : (∑ k ∈ Finset.range m, edist (σ (pts k)) (σ (pts (k + 1)))) =
          ∑ k ∈ Finset.range m, edist (σ (pts (k + 1))) (σ (pts k)) :=
        Finset.sum_congr rfl fun _ _ ↦ edist_comm _ _
      rw [hcomm]
      exact eVariationOn.sum_le (f := ⇑σ) hpts_mono (fun i ↦ mem_univ (pts i))
    have hsum_real :
        (∑ k ∈ Finset.range m, dist (σ (pts k)) (σ (pts (k + 1)))) ≤
          (eVariationOn σ Set.univ).toReal := by
      have heq_ofReal :
          ENNReal.ofReal (∑ k ∈ Finset.range m, dist (σ (pts k)) (σ (pts (k + 1)))) =
            ∑ k ∈ Finset.range m, edist (σ (pts k)) (σ (pts (k + 1))) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ dist_nonneg)]
        exact Finset.sum_congr rfl fun k _ ↦ (edist_dist (σ (pts k)) (σ (pts (k + 1)))).symm
      have hnn : 0 ≤ ∑ k ∈ Finset.range m, dist (σ (pts k)) (σ (pts (k + 1))) :=
        Finset.sum_nonneg fun _ _ ↦ dist_nonneg
      rw [← ENNReal.toReal_ofReal hnn, heq_ofReal]
      exact ENNReal.toReal_mono htop hsum_var
    calc Real.cos η * InnerProductGeometry.angle u₁.1 u₂.1
        ≤ Real.cos η *
            ∑ k ∈ Finset.range m,
              InnerProductGeometry.angle (σ (pts k)).1 (σ (pts (k + 1))).1 :=
          mul_le_mul_of_nonneg_left hang_sum hcos_pos.le
      _ = ∑ k ∈ Finset.range m,
            Real.cos η * InnerProductGeometry.angle (σ (pts k)).1 (σ (pts (k + 1))).1 :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ k ∈ Finset.range m, dist (σ (pts k)) (σ (pts (k + 1))) :=
          Finset.sum_le_sum hterm_le
      _ ≤ (eVariationOn σ Set.univ).toReal := hsum_real

/-- **Sharp Bi-Lipschitz Distortion of Origin Radial Projection (`L2038`)**:
for any convex $d$-polytope `P` (`2 ≤ d`) with `(0 : Euc d) ∈ interior P.carrier` and
`P.carrier ⊆ closedBall 0 1`, setting $c_P := \text{`minInscribedSupport P`}$, every pair
`x, y : BoundaryPoint P` satisfies
$$c_P\,d_{S^{d-1}}(\Pi_P(x), \Pi_P(y)) \le d_{\partial P}(x, y) \le
c_P⁻¹\,d_{S^{d-1}}(\Pi_P(x), \Pi_P(y)).$$ -/
theorem inscribed_originRadialProj_biLipschitz {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d)
    (h0 : (0 : Euc d) ∈ interior P.carrier)
    (hInscribed : P.carrier ⊆ Metric.closedBall (0 : Euc d) 1)
    (x y : BoundaryPoint P) :
    let hd1 : 1 ≤ d := by omega
    let c_P := minInscribedSupport P hd1 h0
    let projS := originRadialHomeomorph P hd h0
    c_P * dist (projS x) (projS y) ≤ dist x y ∧
      dist x y ≤ c_P⁻¹ * dist (projS x) (projS y) := by
  have hd1 : 1 ≤ d := by omega
  set c_P := minInscribedSupport P hd1 h0
  have hc_pos : 0 < c_P := minInscribedSupport_pos P hd1 h0
  set projS := originRadialHomeomorph P hd h0
  have hnorm_ge : ∀ z : BoundaryPoint P, c_P ≤ ‖z.val‖ :=
    (closedBall_minInscribedSupport_subset P hd1 h0).2
  -- Helper identifying `dist (projS x) (projS y)` with `angle (‖x‖⁻¹ • x) (‖y‖⁻¹ • y)`:
  have hdist_projS : ∀ a b : BoundaryPoint P,
      dist (projS a) (projS b) =
        InnerProductGeometry.angle (‖a.val‖⁻¹ • a.val) (‖b.val‖⁻¹ • b.val) := fun a b ↦ by
    rw [RoundSphere.dist_eq_mul_angle one_pos, one_mul]
    have ha_val := originRadialHomeomorph_val P hd h0 a
    have hb_val := originRadialHomeomorph_val P hd h0 b
    let hiso := eucSuccEquiv d (by omega)
    calc InnerProductGeometry.angle ((projS a).val - 0) ((projS b).val - 0)
        = InnerProductGeometry.angle (hiso ((projS a).val)) (hiso ((projS b).val)) := by
          simp [InnerProductGeometry.angle, hiso.inner_map_map, hiso.norm_map]
      _ = InnerProductGeometry.angle (‖a.val‖⁻¹ • a.val) (‖b.val‖⁻¹ • b.val) := by
          dsimp only [hiso, projS]
          rw [ha_val, hb_val]
  constructor
  · -- Lower bound `c_P * dist (projS x) (projS y) ≤ dist x y`:
    -- Map `frontier P.carrier → Metric.sphere (0 : Euc d) 1` is `c_P⁻¹`-Lipschitz!
    let projF : ↥(frontier P.carrier) → Metric.sphere (0 : Euc d) 1 := fun z ↦
      ⟨‖z.1‖⁻¹ • z.1, by
        have hpos : 0 < ‖z.1‖ := hc_pos.trans_le (hnorm_ge ⟨z.1, z.2⟩)
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']⟩
    have hproj_lip : LipschitzWith (c_P⁻¹).toNNReal projF := by
      refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
      rw [Real.coe_toNNReal _ (inv_nonneg.mpr hc_pos.le), Subtype.dist_eq, Subtype.dist_eq,
        dist_eq_norm, dist_eq_norm]
      exact norm_unitProj_sub_le_inv_mul hc_pos (hnorm_ge ⟨z₁.1, z₁.2⟩) (hnorm_ge ⟨z₂.1, z₂.2⟩)
    -- For every path `γ : Path x.toFrontier y.toFrontier`, push forward by `projF`:
    have hed_ge : ENNReal.ofReal (c_P * dist (projS x) (projS y)) ≤
        TauCeti.intrinsicEDist x.toFrontier y.toFrontier := by
      rw [TauCeti.le_intrinsicEDist_iff]
      intro γ
      let σ : Path (projF x.toFrontier) (projF y.toFrontier) := γ.map hproj_lip.continuous
      have h1 : ENNReal.ofReal (dist (projS x) (projS y)) ≤ eVariationOn σ Set.univ := by
        rw [hdist_projS x y]
        exact angle_le_eVariationOn_unitSphere σ
      have h2 : eVariationOn σ Set.univ ≤
          ((c_P⁻¹).toNNReal : ℝ≥0∞) * eVariationOn γ Set.univ :=
        hproj_lip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ _ _)
      have hmul : ENNReal.ofReal c_P * ENNReal.ofReal (dist (projS x) (projS y)) ≤
          ENNReal.ofReal c_P * (((c_P⁻¹).toNNReal : ℝ≥0∞) * eVariationOn γ Set.univ) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) zero_le
      have hc_cancel : ENNReal.ofReal c_P * ((c_P⁻¹).toNNReal : ℝ≥0∞) = 1 := by
        have hcoe : ((c_P⁻¹).toNNReal : ℝ≥0∞) = ENNReal.ofReal (c_P⁻¹) := rfl
        rw [hcoe, ← ENNReal.ofReal_mul hc_pos.le, mul_inv_cancel₀ hc_pos.ne', ENNReal.ofReal_one]
      rw [← ENNReal.ofReal_mul hc_pos.le, ← mul_assoc, hc_cancel, one_mul] at hmul
      exact hmul
    rw [BoundaryPoint.boundaryDist_eq_intrinsicEDist_toReal hd x y]
    exact (ENNReal.toReal_ofReal (mul_nonneg hc_pos.le dist_nonneg)).symm.trans_le
      (ENNReal.toReal_mono (intrinsicEDist_frontier_ne_top P hd x.toFrontier y.toFrontier) hed_ge)
  · -- Upper bound `dist x y ≤ c_P⁻¹ * dist (projS x) (projS y)`:
    -- Construct unit-speed great-circle arc in `Euc d` and pull back via `projS.symm`:
    set u := ‖x.val‖⁻¹ • x.val
    set v := ‖y.val‖⁻¹ • y.val
    have hx_pos : 0 < ‖x.val‖ := hc_pos.trans_le (hnorm_ge x)
    have hy_pos : 0 < ‖y.val‖ := hc_pos.trans_le (hnorm_ge y)
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']
    set θ := InnerProductGeometry.angle u v
    have hθ0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg u v
    have hd_sub : 1 ≤ d - 1 := by omega
    obtain ⟨w_sub, hw_sub, huw_sub, hv_eq_sub⟩ :=
      RoundSphere.exists_ortho_unit_decomp hd_sub
        (u := (eucSuccEquiv d hd1).symm u) (v := (eucSuccEquiv d hd1).symm v)
        (by rw [LinearIsometryEquiv.norm_map, hu])
        (by rw [LinearIsometryEquiv.norm_map, hv])
    let w : Euc d := eucSuccEquiv d hd1 w_sub
    have hw : ‖w‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hw_sub]
    have huw : ⟪u, w⟫ = 0 := by
      have := (eucSuccEquiv d hd1).symm.inner_map_map u w
      simpa [w] using this.symm.trans huw_sub
    have hang_sub :
        InnerProductGeometry.angle ((eucSuccEquiv d hd1).symm u) ((eucSuccEquiv d hd1).symm v) =
          θ := by
      simp [θ, InnerProductGeometry.angle]
    have hv_eq : v = Real.cos θ • u + Real.sin θ • w := by
      have h := congrArg (eucSuccEquiv d hd1) hv_eq_sub
      simpa [w, hang_sub, map_add, map_smul] using h
    let σ_euc : ℝ → Euc d := fun t ↦ Real.cos (t * θ) • u + Real.sin (t * θ) • w
    have hσ_norm : ∀ t : ℝ, ‖σ_euc t‖ = 1 := fun t ↦ by
      have hsq : ‖σ_euc t‖ ^ 2 = 1 ^ 2 := by
        have hcu : ‖Real.cos (t * θ) • u‖ = |Real.cos (t * θ)| := by
          rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
        have hsw : ‖Real.sin (t * θ) • w‖ = |Real.sin (t * θ)| := by
          rw [norm_smul, Real.norm_eq_abs, hw, mul_one]
        dsimp only [σ_euc]
        rw [norm_add_sq_real, hcu, hsw, sq_abs, sq_abs, real_inner_smul_left,
          inner_smul_right, huw]
        linarith [Real.sin_sq_add_cos_sq (t * θ)]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have hσ_lip : ∀ s t : ℝ, ‖σ_euc s - σ_euc t‖ ≤ |s - t| * θ := fun s t ↦ by
      have hdiff : σ_euc s - σ_euc t =
          (Real.cos (s * θ) - Real.cos (t * θ)) • u +
            (Real.sin (s * θ) - Real.sin (t * θ)) • w := by
        dsimp [σ_euc]; module
      have hsq : ‖σ_euc s - σ_euc t‖ ^ 2 = (2 * |Real.sin ((s - t) * θ / 2)|) ^ 2 := by
        have hcu : ‖(Real.cos (s * θ) - Real.cos (t * θ)) • u‖ =
            |Real.cos (s * θ) - Real.cos (t * θ)| := by
          rw [norm_smul, Real.norm_eq_abs, hu, mul_one]
        have hsw : ‖(Real.sin (s * θ) - Real.sin (t * θ)) • w‖ =
            |Real.sin (s * θ) - Real.sin (t * θ)| := by
          rw [norm_smul, Real.norm_eq_abs, hw, mul_one]
        rw [hdiff, norm_add_sq_real, hcu, hsw, sq_abs, sq_abs, real_inner_smul_left,
          inner_smul_right, huw, mul_pow, sq_abs]
        have hsc_s := Real.sin_sq_add_cos_sq (s * θ)
        have hsc_t := Real.sin_sq_add_cos_sq (t * θ)
        have hcos_sub := Real.cos_sub (s * θ) (t * θ)
        have hcos_half := Real.cos_two_mul ((s - t) * θ / 2)
        have htwo : 2 * ((s - t) * θ / 2) = s * θ - t * θ := by ring
        rw [htwo] at hcos_half
        linarith [Real.sin_sq_add_cos_sq ((s - t) * θ / 2)]
      have hnorm_eq : ‖σ_euc s - σ_euc t‖ = 2 * |Real.sin ((s - t) * θ / 2)| :=
        (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      rw [hnorm_eq]
      calc 2 * |Real.sin ((s - t) * θ / 2)|
          ≤ 2 * |(s - t) * θ / 2| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two
        _ = |s - t| * θ := by rw [abs_div, abs_mul, abs_two, abs_of_nonneg hθ0]; ring
    let σ_rs : ℝ → RoundSphere (d - 1) 0 1 := fun t ↦
      RoundSphere.ofSphere ⟨(eucSuccEquiv d hd1).symm (σ_euc t), by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hσ_norm t]⟩
    let γ : ℝ → ↥(frontier P.carrier) := fun t ↦ (projS.symm (σ_rs t)).toFrontier
    have hγ_lip : LipschitzWith (c_P⁻¹ * θ).toNNReal γ := by
      refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
      rw [Real.coe_toNNReal _ (mul_nonneg (inv_nonneg.mpr hc_pos.le) hθ0), Subtype.dist_eq,
        dist_eq_norm]
      have hs_proj := (originRadialHomeomorph_symm_norm_mul P hd h0 (σ_rs s)).2
      have ht_proj := (originRadialHomeomorph_symm_norm_mul P hd h0 (σ_rs t)).2
      have hs_eq : eucSuccEquiv d hd1 (σ_rs s).val = σ_euc s := by simp [σ_rs, RoundSphere.val]
      have ht_eq : eucSuccEquiv d hd1 (σ_rs t).val = σ_euc t := by simp [σ_rs, RoundSphere.val]
      calc ‖(projS.symm (σ_rs s)).val - (projS.symm (σ_rs t)).val‖
          ≤ c_P⁻¹ * ‖‖(projS.symm (σ_rs s)).val‖⁻¹ • (projS.symm (σ_rs s)).val -
              ‖(projS.symm (σ_rs t)).val‖⁻¹ • (projS.symm (σ_rs t)).val‖ :=
            norm_sub_le_inv_mul_unitProj P hd1 h0 hInscribed
              (projS.symm (σ_rs s)) (projS.symm (σ_rs t))
        _ = c_P⁻¹ * ‖σ_euc s - σ_euc t‖ := by rw [hs_proj, ht_proj, hs_eq, ht_eq]
        _ ≤ c_P⁻¹ * (|s - t| * θ) :=
            mul_le_mul_of_nonneg_left (hσ_lip s t) (inv_nonneg.mpr hc_pos.le)
        _ = c_P⁻¹ * θ * dist s t := by rw [Real.dist_eq]; ring
    have hγ0 : γ 0 = x.toFrontier := by
      have h0_rs : σ_rs 0 = projS x := by
        apply RoundSphere.ext; apply Subtype.ext
        apply (eucSuccEquiv d (by omega)).injective
        change eucSuccEquiv d (by omega) ((eucSuccEquiv d hd1).symm (σ_euc 0)) =
          eucSuccEquiv d (by omega) (originRadialHomeomorph P hd h0 x).val
        rw [originRadialHomeomorph_val P hd h0 x, LinearIsometryEquiv.apply_symm_apply]
        simp [σ_euc, u]
      simp [γ, h0_rs]
    have hγ1 : γ 1 = y.toFrontier := by
      have h1_rs : σ_rs 1 = projS y := by
        apply RoundSphere.ext; apply Subtype.ext
        apply (eucSuccEquiv d (by omega)).injective
        change eucSuccEquiv d (by omega) ((eucSuccEquiv d hd1).symm (σ_euc 1)) =
          eucSuccEquiv d (by omega) (originRadialHomeomorph P hd h0 y).val
        rw [originRadialHomeomorph_val P hd h0 y, LinearIsometryEquiv.apply_symm_apply]
        simpa [σ_euc] using hv_eq.symm
      simp [γ, h1_rs]
    have hed_le : TauCeti.intrinsicEDist x.toFrontier y.toFrontier ≤
        ENNReal.ofReal (c_P⁻¹ * θ) := by
      calc TauCeti.intrinsicEDist x.toFrontier y.toFrontier
          = TauCeti.intrinsicEDist (γ 0) (γ 1) := by rw [hγ0, hγ1]
        _ ≤ eVariationOn γ (Icc 0 1) :=
            TauCeti.intrinsicEDist_le_eVariationOn_Icc zero_le_one hγ_lip.continuous.continuousOn
        _ ≤ ((c_P⁻¹ * θ).toNNReal : ℝ≥0∞) * eVariationOn id (Icc (0 : ℝ) 1) :=
            hγ_lip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_id _)
        _ = ENNReal.ofReal (c_P⁻¹ * θ) := by
            rw [eVariationOn_id_Icc, sub_zero, ENNReal.ofReal_one, mul_one]; rfl
    rw [BoundaryPoint.boundaryDist_eq_intrinsicEDist_toReal hd x y, hdist_projS x y]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed_le).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hc_pos.le) hθ0))

/-- Normalized uniform probability measure $\mathrm{vol}_{S^{d-1}}$ on
`RoundSphere (d - 1) 0 1` (`2 ≤ d`). -/
def unitSphereProbMeasure (d : ℕ) : Measure (RoundSphere (d - 1) 0 1) :=
  (roundSphereMeasure (d - 1) 0 1 Set.univ)⁻¹ • roundSphereMeasure (d - 1) 0 1

theorem isProbabilityMeasure_unitSphereProbMeasure {d : ℕ} (hd : 2 ≤ d) :
    IsProbabilityMeasure (unitSphereProbMeasure d) := by
  have hpos_vol : 0 < TauCeti.roundSphereVolume (d - 1) :=
    TauCeti.roundSphereVolume_pos (d - 1)
  have huniv_eq : roundSphereMeasure (d - 1) 0 1 Set.univ =
      ENNReal.ofReal (TauCeti.roundSphereVolume (d - 1)) := by
    simpa using roundSphereMeasure_univ (d - 1) 0 one_pos
  have hne0 : roundSphereMeasure (d - 1) 0 1 Set.univ ≠ 0 := by
    rw [huniv_eq]
    exact (ENNReal.ofReal_pos.mpr hpos_vol).ne'
  have hne_top : roundSphereMeasure (d - 1) 0 1 Set.univ ≠ ∞ := by
    rw [huniv_eq]
    exact ENNReal.ofReal_ne_top
  have _ := hd
  refine ⟨?_⟩
  rw [unitSphereProbMeasure, smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hne0 hne_top]

/-- Bundled normalized unit-sphere metric-measure space
$(S^{d-1}, d_{S^{d-1}}, \mathrm{vol}_{S^{d-1}})$ (`L2023–2025`). -/
def UnitSphereProbMMS (d : ℕ) : TauCeti.MetricMeasureSpace (RoundSphere (d - 1) 0 1) where
  reference := unitSphereProbMeasure d
  finite_bounded s _ := by
    rw [unitSphereProbMeasure, smul_apply, smul_eq_mul]
    by_cases h0 : roundSphereMeasure (d - 1) 0 1 Set.univ = 0
    · have hs0 : roundSphereMeasure (d - 1) 0 1 s = 0 :=
        nonpos_iff_eq_zero.mp ((measure_mono (subset_univ s)).trans_eq h0)
      rw [hs0, mul_zero]
      exact ENNReal.zero_lt_top
    · exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr h0))
        (by have := isFiniteMeasure_roundSphereMeasure (d - 1) 0 one_pos
            exact measure_lt_top _ s)

/-- **Global Hausdorff and Normalized Measure Sandwich for Inscribed Polytopes**
(`L2041`, `L2118`, `L2137`):
for any convex $d$-polytope `P` (`2 ≤ d`) with `(0 : Euc d) ∈ interior P.carrier` and
`P.carrier ⊆ closedBall 0 1`, setting $c_P := \text{`minInscribedSupport P`}$ and
$\Pi_P := \text{`originRadialHomeomorph P hd h0`}$, every measurable subset
$A \subseteq \mathrm{BoundaryPoint}\,P$ satisfies:
1. $c_P^{d - 1}\,\mathcal{H}^{d-1}(\Pi_P(A)) \le \mathcal{H}^{d-1}(A) \le
   c_P^{-(d - 1)}\,\mathcal{H}^{d-1}(\Pi_P(A))$;
2. $c_P\,\mathcal{H}^{d-1}(\partial P) \le \mathcal{H}^{d-1}(S^{d-1})$ (via Euclidean cone
   inclusion $(0, 1) \cdot \partial P \subseteq B(0, 1)$);
3. $c_P^d\,\mathrm{vol}_{S^{d-1}}(\Pi_P(A)) \le \mu_P(A) \le
   c_P^{-2(d - 1)}\,\mathrm{vol}_{S^{d-1}}(\Pi_P(A))$ (so for $d = 3$,
   $c_P^3\,\mathrm{vol}_{S^2}(\Pi_P(A)) \le \mu_P(A) \le c_P^{-4}\,\mathrm{vol}_{S^2}(\Pi_P(A))$!).
-/
theorem inscribed_boundaryMeasure_sandwich {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d)
    (h0 : (0 : Euc d) ∈ interior P.carrier)
    (hInscribed : P.carrier ⊆ Metric.closedBall (0 : Euc d) 1)
    {A : Set (BoundaryPoint P)} (hA : MeasurableSet A) :
    let hd1 : 1 ≤ d := by omega
    let c_P := minInscribedSupport P hd1 h0
    let projS := originRadialHomeomorph P hd h0
    (ENNReal.ofReal (c_P ^ (d - 1)) * roundSphereMeasure (d - 1) 0 1 (projS '' A) ≤
        boundaryHausdorffMeasure P A ∧
      boundaryHausdorffMeasure P A ≤
        ENNReal.ofReal (c_P⁻¹ ^ (d - 1)) * roundSphereMeasure (d - 1) 0 1 (projS '' A)) ∧
    ENNReal.ofReal (c_P ^ d) * unitSphereProbMeasure d (projS '' A) ≤ boundaryMeasure P A ∧
    boundaryMeasure P A ≤
      ENNReal.ofReal ((c_P ^ (2 * (d - 1)))⁻¹) * unitSphereProbMeasure d (projS '' A) := by
  have hd1 : 1 ≤ d := by omega
  set c_P := minInscribedSupport P hd1 h0
  have hc_pos : 0 < c_P := minInscribedSupport_pos P hd1 h0
  set projS := originRadialHomeomorph P hd h0
  have hnorm_ge : ∀ z : BoundaryPoint P, c_P ≤ ‖z.val‖ :=
    (closedBall_minInscribedSupport_subset P hd1 h0).2
  -- Express `roundSphereMeasure (d - 1) 0 1 S` as `(μHE[d - 1] : Measure (Euc d))` of the unit
  -- projection in `Euc d`:
  let unitProjEuc : BoundaryPoint P → Euc d := fun x ↦ ‖x.val‖⁻¹ • x.val
  have hRS_eq_euc : ∀ S : Set (BoundaryPoint P),
      roundSphereMeasure (d - 1) 0 1 (projS '' S) =
        (μHE[d - 1] : Measure (Euc d)) (unitProjEuc '' S) := fun S ↦ by
    rw [roundSphereMeasure_apply]
    have himg :
        (eucSuccEquiv d hd1) '' (RoundSphere.coeEuc '' (projS '' S)) = unitProjEuc '' S := by
      ext z
      simp only [Set.mem_image, RoundSphere.coeEuc, unitProjEuc]
      constructor
      · rintro ⟨_, ⟨u, ⟨x, hxS, rfl⟩, rfl⟩, rfl⟩
        exact ⟨x, hxS, (originRadialHomeomorph_val P hd h0 x).symm⟩
      · rintro ⟨x, hxS, rfl⟩
        exact ⟨(projS x).toSphere.1, ⟨projS x, ⟨x, hxS, rfl⟩, rfl⟩,
          originRadialHomeomorph_val P hd h0 x⟩
    rw [← (eucSuccEquiv d hd1).isometry.euclideanHausdorffMeasure_image, himg]
  -- 1. Hausdorff measure bounds on `S` via `LipschitzOnWith.hausdorffMeasure_image_le`:
  have hHaus_bounds : ∀ S : Set (BoundaryPoint P),
      ENNReal.ofReal (c_P ^ (d - 1)) * roundSphereMeasure (d - 1) 0 1 (projS '' S) ≤
        boundaryHausdorffMeasure P S ∧
      boundaryHausdorffMeasure P S ≤
        ENNReal.ofReal (c_P⁻¹ ^ (d - 1)) * roundSphereMeasure (d - 1) 0 1 (projS '' S) := by
    intro S
    rw [boundaryHausdorffMeasure_apply_eq_euc P hd S, hRS_eq_euc S]
    set E_P : Set (Euc d) := BoundaryPoint.val '' S
    set E_S : Set (Euc d) := unitProjEuc '' S
    -- Forward map `fwd : z ↦ ‖z‖⁻¹ • z` maps `E_P` onto `E_S` with Lipschitz constant `c_P⁻¹`:
    let fwd : Euc d → Euc d := fun z ↦ ‖z‖⁻¹ • z
    have hfwd_img : fwd '' E_P = E_S := by
      ext u
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.val, ⟨x, hx, rfl⟩, rfl⟩
    have hfwd_lip : LipschitzOnWith (c_P⁻¹).toNNReal fwd E_P := by
      refine LipschitzOnWith.of_dist_le_mul ?_
      rintro _ ⟨x₁, _, rfl⟩ _ ⟨x₂, _, rfl⟩
      rw [Real.coe_toNNReal _ (inv_nonneg.mpr hc_pos.le), dist_eq_norm, dist_eq_norm]
      exact norm_unitProj_sub_le_inv_mul hc_pos (hnorm_ge x₁) (hnorm_ge x₂)
    -- Inverse map `bwd` maps `E_S` onto `E_P` with Lipschitz constant `c_P⁻¹`:
    obtain ⟨x_def⟩ := BoundaryPoint.nonempty P hd1
    let bwd : Euc d → Euc d := fun u ↦
      if hu : ‖u‖ = 1 then
        (projS.symm (RoundSphere.ofSphere ⟨(eucSuccEquiv d hd1).symm u, by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hu]⟩)).val
      else x_def.val
    have hbwd_on : ∀ x : BoundaryPoint P, bwd (unitProjEuc x) = x.val := fun x ↦ by
      have hx_pos : 0 < ‖x.val‖ := hc_pos.trans_le (hnorm_ge x)
      have hu_norm : ‖unitProjEuc x‖ = 1 := by
        dsimp [unitProjEuc]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']
      have hRS_eq :
          (RoundSphere.ofSphere ⟨(eucSuccEquiv d hd1).symm (unitProjEuc x), by
            rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hu_norm]⟩ :
            RoundSphere (d - 1) 0 1) = projS x := by
        apply RoundSphere.ext; apply Subtype.ext
        apply (eucSuccEquiv d (by omega)).injective
        change eucSuccEquiv d (by omega) ((eucSuccEquiv d hd1).symm (unitProjEuc x)) =
          eucSuccEquiv d (by omega) (originRadialHomeomorph P hd h0 x).val
        rw [originRadialHomeomorph_val P hd h0 x, LinearIsometryEquiv.apply_symm_apply]
      simp only [bwd, hu_norm, ↓reduceDIte]
      calc (projS.symm _).val = (projS.symm (projS x)).val :=
            congrArg (fun u ↦ (projS.symm u).val) hRS_eq
        _ = x.val := by rw [Homeomorph.symm_apply_apply]
    have hbwd_img : bwd '' E_S = E_P := by
      ext z
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, (hbwd_on x).symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨unitProjEuc x, ⟨x, hx, rfl⟩, hbwd_on x⟩
    have hbwd_lip : LipschitzOnWith (c_P⁻¹).toNNReal bwd E_S := by
      refine LipschitzOnWith.of_dist_le_mul ?_
      rintro _ ⟨x₁, _, rfl⟩ _ ⟨x₂, _, rfl⟩
      rw [hbwd_on x₁, hbwd_on x₂, Real.coe_toNNReal _ (inv_nonneg.mpr hc_pos.le),
        dist_eq_norm, dist_eq_norm]
      exact norm_sub_le_inv_mul_unitProj P hd1 h0 hInscribed x₁ x₂
    -- Apply `LipschitzOnWith.hausdorffMeasure_image_le` to both `fwd` and `bwd`:
    have hrpow : (((c_P⁻¹).toNNReal : ℝ≥0) : ℝ≥0∞) ^ ((d - 1 : ℕ) : ℝ) =
        ENNReal.ofReal (c_P⁻¹ ^ (d - 1)) := by
      have hcoe : (((c_P⁻¹).toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal c_P⁻¹ := rfl
      rw [hcoe, ENNReal.rpow_natCast, ENNReal.ofReal_pow (inv_nonneg.mpr hc_pos.le)]
    have hle_fwd :
        (μHE[d - 1] : Measure (Euc d)) E_S ≤
          ENNReal.ofReal (c_P⁻¹ ^ (d - 1)) * (μHE[d - 1] : Measure (Euc d)) E_P := by
      rw [← hfwd_img]
      simp only [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure, smul_apply,
        smul_eq_mul]
      set C_H := (volume : Measure (Euc (d - 1))) (Metric.ball 0 1) / 2 ^ (d - 1)
      have h1 := hfwd_lip.hausdorffMeasure_image_le (d := ((d - 1 : ℕ) : ℝ)) (Nat.cast_nonneg _)
      rw [hrpow] at h1
      calc C_H * μH[(d - 1 : ℕ)] (fwd '' E_P)
          ≤ C_H * (ENNReal.ofReal (c_P⁻¹ ^ (d - 1)) * μH[(d - 1 : ℕ)] E_P) :=
            mul_le_mul_of_nonneg_left h1 zero_le
        _ = ENNReal.ofReal (c_P⁻¹ ^ (d - 1)) * (C_H * μH[(d - 1 : ℕ)] E_P) := by ring
    have hle_bwd :
        (μHE[d - 1] : Measure (Euc d)) E_P ≤
          ENNReal.ofReal (c_P⁻¹ ^ (d - 1)) * (μHE[d - 1] : Measure (Euc d)) E_S := by
      rw [← hbwd_img]
      simp only [TauCeti.euclideanHausdorffMeasure_eq_smul_hausdorffMeasure, smul_apply,
        smul_eq_mul]
      set C_H := (volume : Measure (Euc (d - 1))) (Metric.ball 0 1) / 2 ^ (d - 1)
      have h1 := hbwd_lip.hausdorffMeasure_image_le (d := ((d - 1 : ℕ) : ℝ)) (Nat.cast_nonneg _)
      rw [hrpow] at h1
      calc C_H * μH[(d - 1 : ℕ)] (bwd '' E_S)
          ≤ C_H * (ENNReal.ofReal (c_P⁻¹ ^ (d - 1)) * μH[(d - 1 : ℕ)] E_S) :=
            mul_le_mul_of_nonneg_left h1 zero_le
        _ = ENNReal.ofReal (c_P⁻¹ ^ (d - 1)) * (C_H * μH[(d - 1 : ℕ)] E_S) := by ring
    have hcancel : ENNReal.ofReal (c_P ^ (d - 1)) * ENNReal.ofReal (c_P⁻¹ ^ (d - 1)) = 1 := by
      rw [← ENNReal.ofReal_mul (pow_nonneg hc_pos.le _), ← mul_pow, mul_inv_cancel₀ hc_pos.ne',
        one_pow, ENNReal.ofReal_one]
    refine ⟨?_, hle_bwd⟩
    calc ENNReal.ofReal (c_P ^ (d - 1)) * (μHE[d - 1] : Measure (Euc d)) E_S
        ≤ ENNReal.ofReal (c_P ^ (d - 1)) *
            (ENNReal.ofReal (c_P⁻¹ ^ (d - 1)) * (μHE[d - 1] : Measure (Euc d)) E_P) :=
          mul_le_mul_of_nonneg_left hle_fwd zero_le
      _ = (ENNReal.ofReal (c_P ^ (d - 1)) * ENNReal.ofReal (c_P⁻¹ ^ (d - 1))) *
            (μHE[d - 1] : Measure (Euc d)) E_P := (mul_assoc _ _ _).symm
      _ = (μHE[d - 1] : Measure (Euc d)) E_P := by rw [hcancel, one_mul]
  -- 2. Sharp total area bound `c_P * H^{d-1}(∂P) ≤ H^{d-1}(S^{d-1})` via Euclidean cone volume
  -- `∑_F (s_F / d) H^{d-1}(F) ≤ vol(B(0, 1)) = H^{d-1}(S^{d-1}) / d`!
  have hArea_ub :
      boundaryArea P ≤
        ENNReal.ofReal (c_P⁻¹) * roundSphereMeasure (d - 1) 0 1 Set.univ := by
    -- Express `roundSphereMeasure (d - 1) 0 1 Set.univ = d * volume (ball (0 : Euc d) 1)`:
    have hS_vol : roundSphereMeasure (d - 1) 0 1 Set.univ =
        (d : ℝ≥0∞) * (volume : Measure (Euc d)) (Metric.ball 0 1) := by
      have heq1 : roundSphereMeasure (d - 1) 0 1 Set.univ =
          (volume : Measure (Euc ((d - 1) + 1))).toSphere Set.univ := by
        rw [roundSphereMeasure_zero_one_eq_map_toSphere,
          (RoundSphere.measurableEquivSphere (d - 1) 0 1).symm.map_apply, Set.preimage_univ]
      rw [heq1, Measure.toSphere_apply_univ, finrank_euclideanSpace_fin,
        Nat.sub_add_cancel hd1]
    -- On each facet `F`, the open cone over `F_int F` has volume `(s_F / d) * H^{d-1}(F)`
    -- and distinct facets have disjoint open cones inside `ball 0 1`:
    let F_int : P.Facet → Set (Euc d) := fun F ↦
      F.carrier \ ⋃ G ∈ P.facets.erase F, G.carrier
    have hF_int_meas : ∀ F : P.Facet, MeasurableSet (F_int F) := fun F ↦
      F.isClosed.measurableSet.diff
        (Finset.measurableSet_biUnion _ fun G _ ↦ G.isClosed.measurableSet)
    have hF_int_ae : ∀ F : P.Facet,
        (μHE[d - 1] : Measure (Euc d)) (F_int F) =
          (μHE[d - 1] : Measure (Euc d)) F.carrier := fun F ↦ by
      have hnull : (μHE[d - 1] : Measure (Euc d))
          (F.carrier ∩ ⋃ G ∈ P.facets.erase F, G.carrier) = 0 := by
        rw [Set.inter_iUnion₂]
        refine nonpos_iff_eq_zero.mp ((measure_biUnion_finset_le (P.facets.erase F) _).trans ?_)
        refine (Finset.sum_eq_zero fun G hG ↦ ?_).le
        exact facet_inter_euclideanHausdorffMeasure_eq_zero P hd (Finset.mem_erase.mp hG).1.symm
      have huni : F_int F ∪ (F.carrier ∩ ⋃ G ∈ P.facets.erase F, G.carrier) = F.carrier :=
        Set.sdiff_union_inter _ _
      have hdisj : Disjoint (F_int F) (F.carrier ∩ ⋃ G ∈ P.facets.erase F, G.carrier) :=
        disjoint_sdiff_self_left.mono_right Set.inter_subset_right
      have hm_inter : MeasurableSet (F.carrier ∩ ⋃ G ∈ P.facets.erase F, G.carrier) :=
        F.isClosed.measurableSet.inter
          (Finset.measurableSet_biUnion _ fun G _ ↦ G.isClosed.measurableSet)
      rw [← huni, measure_union hdisj hm_inter, hnull, add_zero]
    -- Open radial cone over `F_int F` inside `closedBall 0 1` (`Ioo 0 1 • F_int F ⊆ ball 0 1`):
    let coneF : P.Facet → Set (Euc d) := fun F ↦ Ioo (0 : ℝ) 1 • F_int F
    have hcone_sub : ∀ F ∈ P.facets, coneF F ⊆ Metric.ball (0 : Euc d) 1 := by
      rintro F _ _ ⟨t, ht, y, hy, rfl⟩
      have hy_le1 : ‖y‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hInscribed (F.subset_carrier hy.1)
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      nlinarith [ht.1, ht.2, hy_le1, norm_nonneg y]
    -- Disjointness of `coneF F₁` and `coneF F₂` for `F₁ ≠ F₂`:
    have hcone_disj : Set.PairwiseDisjoint (P.facets : Set P.Facet) coneF := by
      intro F₁ _ F₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨t₁, ht₁, y₁, hy₁, rfl⟩ ⟨t₂, ht₂, y₂, hy₂, heq⟩
      have hg₁ : gauge (polytopeGaugeSet P 0) y₁ = 1 := by
        simpa [sub_zero] using (mem_frontier_iff_gauge_eq_one P h0 y₁).mp (F₁.subset_frontier hy₁.1)
      have hg₂ : gauge (polytopeGaugeSet P 0) y₂ = 1 := by
        simpa [sub_zero] using (mem_frontier_iff_gauge_eq_one P h0 y₂).mp (F₂.subset_frontier hy₂.1)
      have ht_eq : t₁ = t₂ := by
        have h1 := congrArg (gauge (polytopeGaugeSet P 0)) heq.symm
        rwa [gauge_smul_of_nonneg ht₁.1.le, gauge_smul_of_nonneg ht₂.1.le, hg₁, hg₂,
          smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1
      subst ht_eq
      have hy_eq : y₁ = y₂ := smul_right_injective _ ht₁.1.ne' heq.symm
      subst hy_eq
      exact hy₁.2 (Set.mem_iUnion₂.mpr ⟨F₂, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩,
        hy₂.1⟩)
    -- Compute `volume (coneF F) = ENNReal.ofReal (s_F / d) * μHE[d - 1] (F_int F)` by orthogonal
    -- Fubini–Tonelli (`Euc (d - 1) × ℝ ≃ₗᵢ[ℝ] Euc d`):
    have hcone_vol : ∀ F : P.Facet,
        MeasurableSet (coneF F) ∧
        (d : ℝ≥0∞) * (volume : Measure (Euc d)) (coneF F) =
          ENNReal.ofReal (inscribedFacetSupport P h0 F) *
            (μHE[d - 1] : Measure (Euc d)) (F_int F) := by
      intro F
      obtain ⟨hwF_raw, hsF_pos_raw, hFeq_raw, _⟩ := inscribedFacetNormal_props P h0 F
      set wF := inscribedFacetNormal P h0 F
      set sF := inscribedFacetSupport P h0 F
      have hwF : ‖wF‖ = 1 := hwF_raw
      have hsF_pos : 0 < sF := hsF_pos_raw
      have hFeq : ∀ x ∈ F.carrier, ⟪wF, x⟫ = sF := hFeq_raw
      -- Orthogonal hyperplane `H_F := (span ℝ {wF})ᗮ` has finrank `d - 1`:
      let H_F : Submodule ℝ (Euc d) := (Submodule.span ℝ ({wF} : Set (Euc d)))ᗮ
      have hwF_ne : wF ≠ 0 := by intro h; rw [h, norm_zero] at hwF; exact zero_ne_one hwF
      have hfin_H : Module.finrank ℝ H_F = d - 1 := by
        have hsum :=
          Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({wF} : Set (Euc d)))
        rw [finrank_euclideanSpace_fin, finrank_span_singleton hwF_ne] at hsum
        dsimp only [H_F]
        omega
      let isoH : H_F ≃ₗᵢ[ℝ] Euc (d - 1) :=
        (stdOrthonormalBasis ℝ H_F).repr.trans
          (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hfin_H))
      -- Map `Φ_prod : ℝ × Euc (d - 1) → Euc d`, `(h, y) ↦ h • wF + (isoH.symm y : Euc d)`:
      let Φ_prod : ℝ × Euc (d - 1) → Euc d := fun p ↦ p.1 • wF + (isoH.symm p.2 : Euc d)
      let Ψ_prod : Euc d → ℝ × Euc (d - 1) := fun z ↦
        (⟪wF, z⟫, isoH ⟨z - ⟪wF, z⟫ • wF, by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
            real_inner_smul_left, real_inner_self_eq_norm_sq, hwF, real_inner_comm]
          ring⟩)
      have hleft_prod : Function.LeftInverse Ψ_prod Φ_prod := fun ⟨h, y⟩ ↦ by
        have hin : ⟪wF, h • wF + (isoH.symm y : Euc d)⟫ = h := by
          rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hwF,
            Submodule.mem_orthogonal_singleton_iff_inner_right.mp (isoH.symm y).2]
          ring
        apply Prod.ext
        · exact hin
        · apply isoH.symm.injective
          apply Subtype.ext
          dsimp only [Ψ_prod, Φ_prod]
          rw [isoH.symm_apply_apply]
          change (h • wF + (isoH.symm y : Euc d)) -
            ⟪wF, h • wF + (isoH.symm y : Euc d)⟫ • wF = (isoH.symm y : Euc d)
          rw [hin, add_sub_cancel_left]
      have hright_prod : Function.RightInverse Ψ_prod Φ_prod := fun z ↦ by
        dsimp only [Φ_prod, Ψ_prod]
        rw [isoH.symm_apply_apply]
        change ⟪wF, z⟫ • wF + (z - ⟪wF, z⟫ • wF) = z
        abel
      -- `Φ_prod` is measure-preserving from `volume.prod volume` to `volume` via `WithLp 2`:
      have hmp_Φ : MeasurePreserving Φ_prod (volume.prod volume) volume := by
        let L_iso : WithLp 2 (ℝ × Euc (d - 1)) ≃ₗᵢ[ℝ] Euc d :=
          LinearIsometryEquiv.ofBounds
            { toFun := fun p ↦ Φ_prod (WithLp.ofLp p)
              map_add' := fun p q ↦ by
                dsimp [Φ_prod]
                rw [add_smul, map_add, Submodule.coe_add]
                abel
              map_smul' := fun r p ↦ by
                dsimp [Φ_prod]
                rw [mul_smul, map_smul, Submodule.coe_smul_of_tower, smul_add]
              invFun := fun z ↦ WithLp.toLp 2 (Ψ_prod z)
              left_inv := fun p ↦ congrArg (WithLp.toLp 2) (hleft_prod (WithLp.ofLp p))
              right_inv := hright_prod }
            (fun p ↦ by
              have hsq : ‖Φ_prod (WithLp.ofLp p)‖ ^ 2 = ‖p‖ ^ 2 := by
                dsimp [Φ_prod]
                rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hwF, mul_one, sq_abs,
                  Submodule.norm_coe, isoH.symm.norm_map, real_inner_smul_left,
                  Submodule.mem_orthogonal_singleton_iff_inner_right.mp (isoH.symm _).2,
                  mul_zero, mul_zero, add_zero, WithLp.prod_norm_sq_eq_of_L2]
                simp [Real.norm_eq_abs, sq_abs]
              exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).le)
            (fun z ↦ by
              have hsq : ‖WithLp.toLp 2 (Ψ_prod z)‖ ^ 2 = ‖z‖ ^ 2 := by
                have hz := hright_prod z
                conv_rhs => rw [← hz]
                dsimp [Φ_prod]
                rw [WithLp.prod_norm_sq_eq_of_L2, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
                  hwF, mul_one, sq_abs, Submodule.norm_coe, isoH.symm.norm_map,
                  real_inner_smul_left,
                  Submodule.mem_orthogonal_singleton_iff_inner_right.mp (isoH.symm _).2,
                  mul_zero, mul_zero, add_zero]
                simp [Real.norm_eq_abs, sq_abs]
              exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).le)
        have hmp_withLp :
            MeasurePreserving (WithLp.toLp 2 : ℝ × Euc (d - 1) → WithLp 2 (ℝ × Euc (d - 1)))
              (volume.prod volume) volume :=
          WithLp.volume_preserving_toLp ℝ (Euc (d - 1))
        exact L_iso.measurePreserving.comp hmp_withLp
      -- Base set `B_F := (fun y ↦ Φ_prod (sF, y)) ⁻¹' F_int F`:
      let sliceMap : Euc (d - 1) → Euc d := fun y ↦ Φ_prod (sF, y)
      let B_F : Set (Euc (d - 1)) := sliceMap ⁻¹' F_int F
      have hslice_cont : Continuous sliceMap := by
        dsimp [sliceMap, Φ_prod]
        fun_prop
      have hB_meas : MeasurableSet B_F := (hF_int_meas F).preimage hslice_cont.measurable
      -- `sliceMap` is an isometry onto `affineSpan ℝ F.carrier`, so `vol B_F = μHE[d-1] (F_int F)`:
      have hiso_slice : Isometry sliceMap := Isometry.of_dist_eq fun y₁ y₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm]
        dsimp [sliceMap, Φ_prod]
        rw [add_sub_add_left_eq_sub, ← Submodule.coe_sub, Submodule.norm_coe,
          ← map_sub, isoH.symm.norm_map]
      have himg_BF : sliceMap '' B_F = F_int F := by
        ext z
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact hy
        · intro hz
          have hz_s : (Ψ_prod z).1 = sF := hFeq z hz.1
          have h1 : sliceMap (Ψ_prod z).2 = z := by
            dsimp only [sliceMap]
            rw [← hz_s, Prod.eta]
            exact hright_prod z
          refine ⟨(Ψ_prod z).2, ?_, h1⟩
          change sliceMap (Ψ_prod z).2 ∈ F_int F
          rwa [h1]
      have hvol_BF : (volume : Measure (Euc (d - 1))) B_F =
          (μHE[d - 1] : Measure (Euc d)) (F_int F) := by
        have hvol_euc : (μHE[d - 1] : Measure (Euc (d - 1))) = volume := by
          have h := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := Euc (d - 1))
          rwa [finrank_euclideanSpace_fin] at h
        rw [← himg_BF, hiso_slice.euclideanHausdorffMeasure_image, hvol_euc]
      -- Identify `Ψ_prod '' coneF F` as `{p | p.1 ∈ Ioo 0 sF ∧ (sF / p.1) • p.2 ∈ B_F}`:
      let E_prod : Set (ℝ × Euc (d - 1)) :=
        {p | p.1 ∈ Ioo 0 sF ∧ (sF / p.1) • p.2 ∈ B_F}
      have hE_meas : MeasurableSet E_prod := by
        have h1 : MeasurableSet {p : ℝ × Euc (d - 1) | p.1 ∈ Ioo 0 sF} :=
          isOpen_Ioo.measurableSet.preimage continuous_fst.measurable
        let scaleFn : ℝ × Euc (d - 1) → Euc (d - 1) := fun p ↦ (sF / p.1) • p.2
        have hscale_meas : Measurable scaleFn :=
          (measurable_const.div measurable_fst).smul measurable_snd
        exact h1.inter (hB_meas.preimage hscale_meas)
      have hΦ_E : Φ_prod '' E_prod = coneF F := by
        ext z
        constructor
        · rintro ⟨⟨h, y⟩, ⟨hh, hyB⟩, rfl⟩
          set t := h / sF
          have ht_mem : t ∈ Ioo (0 : ℝ) 1 :=
            ⟨div_pos hh.1 hsF_pos, (div_lt_one hsF_pos).mpr hh.2⟩
          refine ⟨t, ht_mem, sliceMap ((sF / h) • y), hyB, ?_⟩
          dsimp [sliceMap, Φ_prod, t]
          rw [smul_add, smul_smul, div_mul_cancel₀ _ hsF_pos.ne', map_smul,
            Submodule.coe_smul_of_tower, smul_smul]
          have hmul1 : h / sF * (sF / h) = 1 := by field_simp [hsF_pos.ne', hh.1.ne']
          rw [hmul1, one_smul]
        · rintro ⟨t, ht, x, hxF, rfl⟩
          have hx_s : (Ψ_prod x).1 = sF := hFeq x hxF.1
          let y₀ := (Ψ_prod x).2
          have hx_eq : sliceMap y₀ = x := by
            dsimp only [sliceMap, y₀]
            rw [← hx_s, Prod.eta]
            exact hright_prod x
          refine ⟨(t * sF, t • y₀), ⟨⟨mul_pos ht.1 hsF_pos, ?_⟩, ?_⟩, ?_⟩
          · nlinarith [ht.2, hsF_pos]
          · have hcancel : (sF / (t * sF)) • (t • y₀) = y₀ := by
              rw [smul_smul]
              have h1 : sF / (t * sF) * t = 1 := by field_simp [hsF_pos.ne', ht.1.ne']
              rw [h1, one_smul]
            change sliceMap ((sF / (t * sF)) • (t • y₀)) ∈ F_int F
            rwa [hcancel, hx_eq]
          · dsimp [Φ_prod]
            have hlin : (t * sF) • wF + (isoH.symm (t • y₀) : Euc d) = t • sliceMap y₀ := by
              dsimp [sliceMap, Φ_prod]
              rw [map_smul, Submodule.coe_smul_of_tower, smul_add, smul_smul]
            rw [hlin, hx_eq]
      let hcone_hemb : Homeomorph (ℝ × Euc (d - 1)) (Euc d) :=
        { toFun := Φ_prod
          invFun := Ψ_prod
          left_inv := hleft_prod
          right_inv := hright_prod
          continuous_toFun := (continuous_fst.smul continuous_const).add
            ((Submodule.subtypeL H_F).continuous.comp (isoH.symm.continuous.comp continuous_snd))
          continuous_invFun := Continuous.prodMk
            ((innerSL ℝ wF).continuous)
            (isoH.continuous.comp (Continuous.subtype_mk
              (continuous_id.sub ((innerSL ℝ wF).continuous.smul continuous_const)) _)) }
      have hcone_meas : MeasurableSet (coneF F) := by
        have hcoe : (⇑hcone_hemb : ℝ × Euc (d - 1) → Euc d) = Φ_prod := rfl
        rw [← hΦ_E, ← hcoe]
        exact hcone_hemb.measurableEmbedding.measurableSet_image.mpr hE_meas
      have hpre_E : Φ_prod ⁻¹' coneF F = E_prod := by
        rw [← hΦ_E]
        exact Set.preimage_image_eq E_prod hleft_prod.injective
      -- Compute `(volume.prod volume) E_prod` via `Measure.prod_apply`:
      have hprod_val : (volume : Measure (Euc d)) (coneF F) =
          ENNReal.ofReal (sF / (d : ℝ)) * (volume : Measure (Euc (d - 1))) B_F := by
        rw [← hmp_Φ.measure_preimage hcone_meas.nullMeasurableSet, hpre_E,
          Measure.prod_apply hE_meas]
        have hslice : ∀ h : ℝ,
            (volume : Measure (Euc (d - 1))) (Prod.mk h ⁻¹' E_prod) =
              (Ioo 0 sF).indicator
                (fun h ↦ ENNReal.ofReal ((h / sF) ^ (d - 1)) *
                  (volume : Measure (Euc (d - 1))) B_F) h := fun h ↦ by
          by_cases hh : h ∈ Ioo 0 sF
          · rw [Set.indicator_of_mem hh]
            have hset : Prod.mk h ⁻¹' E_prod = (h / sF) • B_F := by
              ext y
              constructor
              · intro hy
                refine ⟨(sF / h) • y, hy.2, ?_⟩
                change (h / sF) • ((sF / h) • y) = y
                rw [smul_smul]
                have h1 : h / sF * (sF / h) = 1 := by field_simp [hsF_pos.ne', hh.1.ne']
                rw [h1, one_smul]
              · rintro ⟨w, hw, rfl⟩
                refine ⟨hh, ?_⟩
                change (sF / h) • ((h / sF) • w) ∈ B_F
                rw [smul_smul]
                have h1 : sF / h * (h / sF) = 1 := by field_simp [hsF_pos.ne', hh.1.ne']
                rwa [h1, one_smul]
            rw [hset, Measure.addHaar_smul_of_nonneg volume (div_pos hh.1 hsF_pos).le,
              finrank_euclideanSpace_fin]
          · rw [Set.indicator_of_notMem hh]
            have hset : Prod.mk h ⁻¹' E_prod = ∅ := by
              ext y
              simp only [E_prod, Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
              exact fun hy ↦ hh hy.1
            rw [hset, measure_empty]
        simp_rw [hslice]
        rw [lintegral_indicator isOpen_Ioo.measurableSet, lintegral_mul_const _ (by fun_prop)]
        congr 1
        -- Compute `∫⁻ h in Ioo 0 sF, ENNReal.ofReal ((h / sF) ^ (d - 1))` = `ofReal (sF / d)`:
        have hint_eq :
            ∫⁻ h in Ioo 0 sF, ENNReal.ofReal ((h / sF) ^ (d - 1)) ∂volume =
              ENNReal.ofReal (∫ h in (0 : ℝ)..sF, (h / sF) ^ (d - 1)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal,
            intervalIntegral.integral_of_le hsF_pos.le,
            Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
          · have hc : Continuous fun h : ℝ ↦ (h / sF) ^ (d - 1) := by fun_prop
            exact hc.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
          · filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with h hh
            exact pow_nonneg (div_pos hh.1 hsF_pos).le _
        rw [hint_eq]
        congr 1
        have hrew_pow : ∀ h : ℝ, (h / sF) ^ (d - 1) = (sF ^ (d - 1))⁻¹ * h ^ (d - 1) := fun h ↦ by
          rw [div_pow, div_eq_inv_mul]
        simp_rw [hrew_pow]
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega : d - 1 + 1 ≠ 0),
          sub_zero, show d - 1 + 1 = d by omega, Nat.cast_sub hd1, Nat.cast_one, sub_add_cancel]
        have hsF_d : sF ^ d = sF * sF ^ (d - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ']
        rw [hsF_d]
        field_simp [hsF_pos.ne', (show (d : ℝ) ≠ 0 by positivity)]
      refine ⟨hcone_meas, ?_⟩
      rw [hprod_val, hvol_BF, ← mul_assoc]
      congr 1
      have hd_ofReal : (d : ℝ≥0∞) = ENNReal.ofReal (d : ℝ) :=
        (ENNReal.ofReal_natCast d).symm
      rw [hd_ofReal, ← ENNReal.ofReal_mul (Nat.cast_nonneg d),
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
    -- Sum `d * volume (coneF F)` over `P.facets`:
    have hsum_cones :
        ∑ F ∈ P.facets, (d : ℝ≥0∞) * (volume : Measure (Euc d)) (coneF F) ≤
          roundSphereMeasure (d - 1) 0 1 Set.univ := by
      rw [← Finset.mul_sum,
        ← measure_biUnion_finset hcone_disj (fun F _ ↦ (hcone_vol F).1), hS_vol]
      exact mul_le_mul_of_nonneg_left (measure_mono (Set.iUnion₂_subset hcone_sub)) zero_le
    have hlhs_ge :
        ENNReal.ofReal c_P * boundaryArea P ≤
          ∑ F ∈ P.facets, (d : ℝ≥0∞) * (volume : Measure (Euc d)) (coneF F) := by
      rw [boundaryArea_eq_sum_facets P hd, Finset.mul_sum]
      refine Finset.sum_le_sum fun F _ ↦ ?_
      rw [(hcone_vol F).2, hF_int_ae F]
      exact mul_le_mul_of_nonneg_right
        (ENNReal.ofReal_le_ofReal (minInscribedSupport_le_facet P hd1 h0 F)) zero_le
    have hcancel_c : ENNReal.ofReal c_P⁻¹ * ENNReal.ofReal c_P = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le), inv_mul_cancel₀ hc_pos.ne',
        ENNReal.ofReal_one]
    calc boundaryArea P
        = (ENNReal.ofReal c_P⁻¹ * ENNReal.ofReal c_P) * boundaryArea P := by
          rw [hcancel_c, one_mul]
      _ = ENNReal.ofReal c_P⁻¹ * (ENNReal.ofReal c_P * boundaryArea P) := mul_assoc _ _ _
      _ ≤ ENNReal.ofReal c_P⁻¹ * roundSphereMeasure (d - 1) 0 1 Set.univ :=
          mul_le_mul_of_nonneg_left (hlhs_ge.trans hsum_cones) zero_le
  -- 3. Combine Hausdorff bounds on `A` and `univ` to obtain normalized probability bounds:
  have _ := hA
  have hHaus_A := hHaus_bounds A
  have hHaus_univ := hHaus_bounds Set.univ
  have hprojS_univ : projS '' Set.univ = Set.univ := by
    rw [Set.image_univ]; exact projS.surjective.range_eq
  rw [hprojS_univ] at hHaus_univ
  have hArea_lb :
      ENNReal.ofReal (c_P ^ (d - 1)) * roundSphereMeasure (d - 1) 0 1 Set.univ ≤
        boundaryArea P := hHaus_univ.1
  refine ⟨hHaus_A, ?_, ?_⟩
  · -- Lower bound: `c_P ^ d * vol_S(projS '' A) ≤ boundaryMeasure P A`:
    rw [boundaryMeasure, smul_apply, smul_eq_mul, unitSphereProbMeasure, smul_apply, smul_eq_mul]
    have hinv_ge :
        ENNReal.ofReal c_P * (roundSphereMeasure (d - 1) 0 1 Set.univ)⁻¹ ≤
          (boundaryArea P)⁻¹ := by
      have h1 : (ENNReal.ofReal c_P⁻¹ * roundSphereMeasure (d - 1) 0 1 Set.univ)⁻¹ ≤
          (boundaryArea P)⁻¹ :=
        ENNReal.inv_le_inv.mpr hArea_ub
      rwa [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (inv_pos.mpr hc_pos)).ne')
        (Or.inl ENNReal.ofReal_ne_top),
        ← ENNReal.ofReal_inv_of_pos (inv_pos.mpr hc_pos), inv_inv] at h1
    have hpow_d : c_P ^ d = c_P * c_P ^ (d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ']
    calc ENNReal.ofReal (c_P ^ d) *
            ((roundSphereMeasure (d - 1) 0 1 Set.univ)⁻¹ *
              roundSphereMeasure (d - 1) 0 1 (projS '' A))
        = (ENNReal.ofReal c_P * (roundSphereMeasure (d - 1) 0 1 Set.univ)⁻¹) *
            (ENNReal.ofReal (c_P ^ (d - 1)) * roundSphereMeasure (d - 1) 0 1 (projS '' A)) := by
          rw [hpow_d, ENNReal.ofReal_mul hc_pos.le]
          ring
      _ ≤ (boundaryArea P)⁻¹ * boundaryHausdorffMeasure P A :=
          mul_le_mul' hinv_ge hHaus_A.1
  · -- Upper bound: `boundaryMeasure P A ≤ c_P^{-2(d-1)} * vol_S(projS '' A)`:
    rw [boundaryMeasure, smul_apply, smul_eq_mul, unitSphereProbMeasure, smul_apply, smul_eq_mul]
    have hinv_le :
        (boundaryArea P)⁻¹ ≤
          ENNReal.ofReal ((c_P ^ (d - 1))⁻¹) *
            (roundSphereMeasure (d - 1) 0 1 Set.univ)⁻¹ := by
      have h1 : (boundaryArea P)⁻¹ ≤
          (ENNReal.ofReal (c_P ^ (d - 1)) * roundSphereMeasure (d - 1) 0 1 Set.univ)⁻¹ :=
        ENNReal.inv_le_inv.mpr hArea_lb
      rwa [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (pow_pos hc_pos _)).ne')
        (Or.inl ENNReal.ofReal_ne_top),
        ← ENNReal.ofReal_inv_of_pos (pow_pos hc_pos _)] at h1
    have hpow_2d : (c_P ^ (2 * (d - 1)))⁻¹ = (c_P ^ (d - 1))⁻¹ * c_P⁻¹ ^ (d - 1) := by
      rw [two_mul, pow_add, mul_inv, inv_pow]
    calc (boundaryArea P)⁻¹ * boundaryHausdorffMeasure P A
        ≤ (ENNReal.ofReal ((c_P ^ (d - 1))⁻¹) *
            (roundSphereMeasure (d - 1) 0 1 Set.univ)⁻¹) *
            (ENNReal.ofReal (c_P⁻¹ ^ (d - 1)) * roundSphereMeasure (d - 1) 0 1 (projS '' A)) :=
          mul_le_mul' hinv_le hHaus_A.2
      _ = ENNReal.ofReal ((c_P ^ (2 * (d - 1)))⁻¹) *
            ((roundSphereMeasure (d - 1) 0 1 Set.univ)⁻¹ *
              roundSphereMeasure (d - 1) 0 1 (projS '' A)) := by
          rw [hpow_2d, ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hc_pos.le _))]
          ring

/-! ### 3. Inductive Dyadic Geodesic Icosahedra `geodesicIcosahedron (k : ℕ)` -/

/-- Standard right-handed 3D cross product on `Euc 3`. -/
def cross3 (u v : Euc 3) : Euc 3 :=
  WithLp.toLp 2
    ![u.ofLp 1 * v.ofLp 2 - u.ofLp 2 * v.ofLp 1,
      u.ofLp 2 * v.ofLp 0 - u.ofLp 0 * v.ofLp 2,
      u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0]

/-- Outward affine face functional vector $w_{pqr} = (p \times q + q \times r + r \times p) /
\langle p \times q, r \rangle$ satisfying $\langle w_{pqr}, p \rangle = \langle w_{pqr}, q \rangle
= \langle w_{pqr}, r \rangle = 1$ when $\langle p \times q, r \rangle \neq 0$. -/
def faceNormalVec3 (p q r : Euc 3) : Euc 3 :=
  ⟪cross3 p q, r⟫⁻¹ • (cross3 p q + cross3 q r + cross3 r p)

/-- Cyclic successor `(i + 1) % 3` on `Fin 3`. -/
def nextFin3 : Fin 3 → Fin 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 0

/-- Cyclic predecessor `(i + 2) % 3` on `Fin 3`. -/
def prevFin3 : Fin 3 → Fin 3
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

/-- Fundamental 3D cross-product, Cramer expansion, and wall-jump identities on `Euc 3`
(`L1979–1984`). -/
theorem cross3_cramer_and_wallJump (p q r x : Euc 3) :
    ⟪cross3 p q, p⟫ = 0 ∧
    ⟪cross3 p q, q⟫ = 0 ∧
    cross3 q p = -cross3 p q ∧
    ⟪cross3 q r, p⟫ = ⟪cross3 p q, r⟫ ∧
    ⟪cross3 r p, q⟫ = ⟪cross3 p q, r⟫ ∧
    (⟪cross3 p q, r⟫ ≠ 0 →
      x = (⟪cross3 q r, x⟫ / ⟪cross3 p q, r⟫) • p +
          (⟪cross3 r p, x⟫ / ⟪cross3 p q, r⟫) • q +
          (⟪cross3 p q, x⟫ / ⟪cross3 p q, r⟫) • r ∧
      ⟪faceNormalVec3 p q r, p⟫ = 1 ∧
      ⟪faceNormalVec3 p q r, q⟫ = 1 ∧
      ⟪faceNormalVec3 p q r, r⟫ = 1 ∧
      (∀ α β γ : ℝ,
        ⟪faceNormalVec3 p q r, α • p + β • q + γ • r⟫ = α + β + γ) ∧
      (‖p‖ = 1 → ‖q‖ = 1 → ‖r‖ = 1 → ‖x‖ = 1 →
        0 < ⟪cross3 p q, r⟫ → ⟪cross3 p q, x⟫ < 0 →
        0 < ⟪p - r, q - r⟫ → 0 < ⟪p - x, q - x⟫ →
        ⟪faceNormalVec3 p q r, x⟫ < 1)) := by
  have hexp : ∀ a b : Euc 3,
      ⟪a, b⟫ = a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1 + a.ofLp 2 * b.ofLp 2 := fun a b ↦ by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
    ring
  have h1 : ⟪cross3 p q, p⟫ = 0 := by
    rw [hexp]; simp [cross3]; ring
  have h2 : ⟪cross3 p q, q⟫ = 0 := by
    rw [hexp]; simp [cross3]; ring
  have h3 : cross3 q p = -cross3 p q := by
    ext i; fin_cases i <;> simp [cross3] <;> ring
  have h4 : ⟪cross3 q r, p⟫ = ⟪cross3 p q, r⟫ := by
    rw [hexp, hexp]; simp [cross3]; ring
  have h5 : ⟪cross3 r p, q⟫ = ⟪cross3 p q, r⟫ := by
    rw [hexp, hexp]; simp [cross3]; ring
  refine ⟨h1, h2, h3, h4, h5, fun hdet ↦ ?_⟩
  have hcramer_mul : ⟪cross3 p q, r⟫ • x =
      ⟪cross3 q r, x⟫ • p + ⟪cross3 r p, x⟫ • q + ⟪cross3 p q, x⟫ • r := by
    ext i
    rw [hexp (cross3 p q) r, hexp (cross3 q r) x, hexp (cross3 r p) x, hexp (cross3 p q) x]
    fin_cases i <;> simp [cross3] <;> ring
  have hcramer : x =
      (⟪cross3 q r, x⟫ / ⟪cross3 p q, r⟫) • p +
      (⟪cross3 r p, x⟫ / ⟪cross3 p q, r⟫) • q +
      (⟪cross3 p q, x⟫ / ⟪cross3 p q, r⟫) • r := by
    have h := congrArg (fun v : Euc 3 ↦ ⟪cross3 p q, r⟫⁻¹ • v) hcramer_mul
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hdet, one_smul] at h
    simpa [div_eq_inv_mul, mul_comm] using h
  have hwp : ⟪faceNormalVec3 p q r, p⟫ = 1 := by
    dsimp [faceNormalVec3]
    rw [real_inner_smul_left, inner_add_left, inner_add_left, h1, h4,
      show ⟪cross3 r p, p⟫ = 0 by rw [hexp]; simp [cross3]; ring]
    field_simp [hdet]; ring
  have hwq : ⟪faceNormalVec3 p q r, q⟫ = 1 := by
    dsimp [faceNormalVec3]
    rw [real_inner_smul_left, inner_add_left, inner_add_left, h2,
      show ⟪cross3 q r, q⟫ = 0 by rw [hexp]; simp [cross3]; ring, h5]
    field_simp [hdet]; ring
  have hwr : ⟪faceNormalVec3 p q r, r⟫ = 1 := by
    dsimp [faceNormalVec3]
    rw [real_inner_smul_left, inner_add_left, inner_add_left,
      show ⟪cross3 q r, r⟫ = 0 by rw [hexp]; simp [cross3]; ring,
      show ⟪cross3 r p, r⟫ = 0 by rw [hexp]; simp [cross3]; ring]
    field_simp [hdet]; ring
  have hw_lin : ∀ α β γ : ℝ,
      ⟪faceNormalVec3 p q r, α • p + β • q + γ • r⟫ = α + β + γ := fun α β γ ↦ by
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
      hwp, hwq, hwr]
    ring
  refine ⟨hcramer, hwp, hwq, hwr, hw_lin,
    fun hp hq hr hx hdet_pos hL2x_neg hac_r hac_x ↦ ?_⟩
  -- Wall-jump (`L1979–1984`): write `x = α p + β q + γ r` via Cramer's rule!
  set α := ⟪cross3 q r, x⟫ / ⟪cross3 p q, r⟫
  set β := ⟪cross3 r p, x⟫ / ⟪cross3 p q, r⟫
  set γ := ⟪cross3 p q, x⟫ / ⟪cross3 p q, r⟫
  have hw_x : ⟪faceNormalVec3 p q r, x⟫ = α + β + γ := by
    conv_lhs => rw [hcramer]
    exact hw_lin α β γ
  -- Identify `L_1(z) := ⟪p + q, z⟫ - (1 + ⟪p, q⟫) = -⟪p - z, q - z⟫` for unit `z`:
  have hL1_unit : ∀ z : Euc 3, ‖z‖ = 1 →
      ⟪p + q, z⟫ - (1 + ⟪p, q⟫) = -⟪p - z, q - z⟫ := fun z hz ↦ by
    have hpz : ⟪z, z⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hz, one_pow]
    rw [inner_add_left, inner_sub_left, inner_sub_right, inner_sub_right, hpz,
      real_inner_comm z p, real_inner_comm z q]
    ring
  set L1_r := ⟪p + q, r⟫ - (1 + ⟪p, q⟫)
  set L1_x := ⟪p + q, x⟫ - (1 + ⟪p, q⟫)
  have hL1_r_neg : L1_r < 0 := by
    have h := hL1_unit r hr; linarith
  have hL1_x_neg : L1_x < 0 := by
    have h := hL1_unit x hx; linarith
  -- Expand `L1_x = (α + β + γ - 1) * (1 + ⟪p, q⟫) + γ * L1_r`:
  have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hqq : ⟪q, q⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hq, one_pow]
  have hL1_expand : L1_x = (α + β + γ - 1) * (1 + ⟪p, q⟫) + γ * L1_r := by
    have hx_pq : ⟪p + q, x⟫ = α * (1 + ⟪p, q⟫) + β * (1 + ⟪p, q⟫) + γ * ⟪p + q, r⟫ := by
      conv_lhs => rw [hcramer]
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
        inner_add_left, inner_add_left, hpp, hqq, real_inner_comm q p]
      ring
    dsimp only [L1_x, L1_r]
    rw [hx_pq]
    ring
  -- Also `1 + ⟪p, q⟫ > 0` because `p + q ≠ 0` (`cross3 p q ≠ 0` since `⟪cross3 p q, r⟫ > 0`!):
  have h1pq_pos : 0 < 1 + ⟪p, q⟫ := by
    have hnorm_pq : ‖p + q‖ ^ 2 = 2 * (1 + ⟪p, q⟫) := by
      rw [norm_add_sq_real, hp, hq]
      ring
    have hpq_ne : p + q ≠ 0 := by
      intro hpq0
      have hpeq : q = -p := eq_neg_of_add_eq_zero_right hpq0
      have hcr0 : cross3 p q = 0 := by
        rw [hpeq]; ext i; fin_cases i <;> simp [cross3] <;> ring
      rw [hcr0, inner_zero_left] at hdet_pos
      exact lt_irrefl 0 hdet_pos
    have hpos_sq : 0 < ‖p + q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hpq_ne)
    linarith
  have hγ_neg : γ < 0 := div_neg_of_neg_of_pos hL2x_neg hdet_pos
  have hdiff_pos : 0 < (1 - (α + β + γ)) * (1 + ⟪p, q⟫) := by
    have hid : (1 - (α + β + γ)) * (1 + ⟪p, q⟫) = -L1_x + γ * L1_r := by linarith [hL1_expand]
    rw [hid]
    have hmul_pos : 0 < γ * L1_r := mul_pos_of_neg_of_neg hγ_neg hL1_r_neg
    linarith
  have hlt1 : α + β + γ < 1 := by nlinarith
  rwa [hw_x]

/-- Oriented closed spherical triangle mesh `(V, T)` on the unit sphere $S^2 \subset \mathbb{R}^3$
carrying the inductive invariants needed across all dyadic midpoint subdivisions `k : ℕ`:
positive orientation, fixed-point-free reverse-oriented `twin` pairing, radial cone covering of
$\mathbb{R}^3$, face-consistent conical support (`fan_support`), and vertex degree $\ge 5$. -/
structure SphericalTriMesh where
  Vert : Type
  Tri : Type
  instFintypeVert : Fintype Vert
  instDecidableEqVert : DecidableEq Vert
  instFintypeTri : Fintype Tri
  instDecidableEqTri : DecidableEq Tri
  instNonemptyTri : Nonempty Tri
  pos : Vert → Euc 3
  pos_injective : Function.Injective pos
  pos_norm : ∀ v : Vert, ‖pos v‖ = 1
  triVert : Tri → Fin 3 → Vert
  vert_surjective : ∀ v : Vert, ∃ (t : Tri) (i : Fin 3), triVert t i = v
  /-- Every vertex is incident to at least `5` triangles (`5` at $I_0$, `6` at midpoints). -/
  vert_deg_ge_five :
    ∀ v : Vert, 5 ≤ (Finset.univ.filter (fun p : Tri × Fin 3 ↦ triVert p.1 p.2 = v)).card
  /-- Every triangle is positively oriented (`⟪p × q, r⟫ > 0`), which also forces `triVert t` to be
  injective and every edge to have non-antipodal distinct endpoints (`0 < ‖p + q‖`). -/
  det_pos :
    ∀ t : Tri, 0 < ⟪cross3 (pos (triVert t 0)) (pos (triVert t 1)), pos (triVert t 2)⟫
  /-- Half-edge involution pairing directed side `(t, s)` (`triVert t (nextFin3 s) →
  triVert t (prevFin3 s)`) with its oppositely oriented twin `(t', s')`. -/
  twin : Tri × Fin 3 → Tri × Fin 3
  twin_involutive : Function.Involutive twin
  twin_src :
    ∀ s : Tri × Fin 3,
      triVert (twin s).1 (nextFin3 (twin s).2) = triVert s.1 (prevFin3 s.2)
  twin_dst :
    ∀ s : Tri × Fin 3,
      triVert (twin s).1 (prevFin3 (twin s).2) = triVert s.1 (nextFin3 s.2)
  /-- Uniqueness of directed half-edges: at most one `(t, s)` goes from `u` to `w`. -/
  edge_unique :
    ∀ s₁ s₂ : Tri × Fin 3,
      triVert s₁.1 (nextFin3 s₁.2) = triVert s₂.1 (nextFin3 s₂.2) →
      triVert s₁.1 (prevFin3 s₁.2) = triVert s₂.1 (prevFin3 s₂.2) →
      s₁ = s₂
  /-- Radial cones $K(t) = \{\sum_{i=0}^2 \alpha_i\,\mathrm{pos}(t_i) : \alpha_i \ge 0\}$ cover
  all of `Euc 3`. -/
  cone_cover :
    ∀ x : Euc 3, ∃ (t : Tri) (α : Fin 3 → ℝ),
      (∀ i, 0 ≤ α i) ∧ x = ∑ i : Fin 3, α i • pos (triVert t i)
  /-- Conical face-consistency (`FanSupport`): whenever a non-negative combination in $K(t)$ equals
  a non-negative combination in $K(t')$, every strictly positive weight in $K(t)$ belongs to a
  shared vertex of $t'$. -/
  fan_support :
    ∀ {t t' : Tri} {α β : Fin 3 → ℝ},
      (∀ i, 0 ≤ α i) → (∀ j, 0 ≤ β j) →
      (∑ i : Fin 3, α i • pos (triVert t i)) = (∑ j : Fin 3, β j • pos (triVert t' j)) →
      ∀ i : Fin 3, 0 < α i → ∃ j : Fin 3, triVert t' j = triVert t i

attribute [instance] SphericalTriMesh.instFintypeVert SphericalTriMesh.instDecidableEqVert
attribute [instance] SphericalTriMesh.instFintypeTri SphericalTriMesh.instDecidableEqTri
attribute [instance] SphericalTriMesh.instNonemptyTri

namespace SphericalTriMesh

/-- Basic consequences of `det_pos` and `twin` on any `SphericalTriMesh`: `triVert t` is injective,
cyclic determinant is positive at every `s : Fin 3`, `twin s` lies on a distinct triangle
(`(twin s).1 ≠ s.1`, hence `twin s ≠ s`), and the opposite vertex across `twin s` has negative
determinant against `(p, q)`. -/
theorem basic_props (M : SphericalTriMesh) :
    (∀ t : M.Tri, Function.Injective (M.triVert t)) ∧
    (∀ (t : M.Tri) (s : Fin 3),
      0 < ⟪cross3 (M.pos (M.triVert t (nextFin3 s))) (M.pos (M.triVert t (prevFin3 s))),
        M.pos (M.triVert t s)⟫) ∧
    (∀ s : M.Tri × Fin 3,
      ⟪cross3 (M.pos (M.triVert s.1 (nextFin3 s.2))) (M.pos (M.triVert s.1 (prevFin3 s.2))),
        M.pos (M.triVert (M.twin s).1 (M.twin s).2)⟫ < 0) ∧
    (∀ s : M.Tri × Fin 3, (M.twin s).1 ≠ s.1) ∧
    (∀ s : M.Tri × Fin 3, M.twin s ≠ s) := by
  have hcyc : ∀ (t : M.Tri) (s : Fin 3),
      0 < ⟪cross3 (M.pos (M.triVert t (nextFin3 s))) (M.pos (M.triVert t (prevFin3 s))),
        M.pos (M.triVert t s)⟫ := fun t s ↦ by
    have h0 := M.det_pos t
    have hid := cross3_cramer_and_wallJump
      (M.pos (M.triVert t 0)) (M.pos (M.triVert t 1)) (M.pos (M.triVert t 2)) 0
    fin_cases s
    · simpa [nextFin3, prevFin3] using hid.2.2.2.1.symm ▸ h0
    · simpa [nextFin3, prevFin3] using hid.2.2.2.2.1.symm ▸ h0
    · simpa [nextFin3, prevFin3] using h0
  have hinj : ∀ t : M.Tri, Function.Injective (M.triVert t) := fun t i j hij ↦ by
    by_contra hne
    have h0 := M.det_pos t
    have hc := cross3_cramer_and_wallJump
      (M.pos (M.triVert t 0)) (M.pos (M.triVert t 1)) (M.pos (M.triVert t 2)) 0
    have hself : ∀ v : Euc 3, cross3 v v = 0 := fun v ↦ by
      ext c; fin_cases c <;> simp [cross3] <;> ring
    have hvi : M.pos (M.triVert t i) = M.pos (M.triVert t j) := congrArg M.pos hij
    fin_cases i <;> fin_cases j <;> dsimp at hne hvi <;> try exact (hne rfl).elim
    · rw [hvi, hself, inner_zero_left] at h0; exact lt_irrefl 0 h0
    · rw [← hvi, hc.1] at h0; exact lt_irrefl 0 h0
    · rw [hvi, hself, inner_zero_left] at h0; exact lt_irrefl 0 h0
    · rw [← hvi, hc.2.1] at h0; exact lt_irrefl 0 h0
    · rw [hvi, hc.1] at h0; exact lt_irrefl 0 h0
    · rw [hvi, hc.2.1] at h0; exact lt_irrefl 0 h0
  have htwin_neg : ∀ s : M.Tri × Fin 3,
      ⟪cross3 (M.pos (M.triVert s.1 (nextFin3 s.2))) (M.pos (M.triVert s.1 (prevFin3 s.2))),
        M.pos (M.triVert (M.twin s).1 (M.twin s).2)⟫ < 0 := fun s ↦ by
    have hpos_tw := hcyc (M.twin s).1 (M.twin s).2
    rw [M.twin_src s, M.twin_dst s] at hpos_tw
    have hanti := (cross3_cramer_and_wallJump
      (M.pos (M.triVert s.1 (nextFin3 s.2)))
      (M.pos (M.triVert s.1 (prevFin3 s.2))) 0 0).2.2.1
    rw [hanti, inner_neg_left] at hpos_tw
    linarith
  have htwin_tri_ne : ∀ s : M.Tri × Fin 3, (M.twin s).1 ≠ s.1 := fun s htri ↦ by
    -- If `(twin s).1 = s.1`, then `triVert s.1` maps `{next, prev}` to `{prev, next}`, forcing
    -- `(twin s).2 = s.2` by injectivity, contradicting opposite signs of `⟪p × q, r⟫`!
    have hinj_s := hinj s.1
    have hsrc := M.twin_src s
    have hdst := M.twin_dst s
    rw [htri] at hsrc hdst
    have hidx1 := hinj_s hsrc
    have hidx2 := hinj_s hdst
    have hsame : (M.twin s).2 = s.2 := by
      revert hidx1 hidx2
      generalize (M.twin s).2 = a
      generalize s.2 = b
      fin_cases a <;> fin_cases b <;> decide
    have h1 := hcyc s.1 s.2
    have h2 := htwin_neg s
    rw [htri, hsame] at h2
    linarith
  exact ⟨hinj, hcyc, htwin_neg, htwin_tri_ne, fun s h ↦ htwin_tri_ne s (congrArg Prod.fst h)⟩

end SphericalTriMesh

/-! #### 3.1 Base Regular Icosahedron `icosahedronMesh0` via $\mathbb{Z}[\varphi]$ Arithmetic -/

abbrev ZPhi := ℤ × ℤ

def zphiAdd (x y : ZPhi) : ZPhi := (x.1 + y.1, x.2 + y.2)
def zphiSub (x y : ZPhi) : ZPhi := (x.1 - y.1, x.2 - y.2)
def zphiMul (x y : ZPhi) : ZPhi :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

def zphiDot3 (u v : Fin 3 → ZPhi) : ZPhi :=
  zphiAdd (zphiAdd (zphiMul (u 0) (v 0)) (zphiMul (u 1) (v 1))) (zphiMul (u 2) (v 2))

def zphiCross3 (u v : Fin 3 → ZPhi) : Fin 3 → ZPhi
  | ⟨0, _⟩ => zphiSub (zphiMul (u 1) (v 2)) (zphiMul (u 2) (v 1))
  | ⟨1, _⟩ => zphiSub (zphiMul (u 2) (v 0)) (zphiMul (u 0) (v 2))
  | ⟨2, _⟩ => zphiSub (zphiMul (u 0) (v 1)) (zphiMul (u 1) (v 0))

noncomputable def zphiEval (x : ZPhi) : ℝ :=
  (x.1 : ℝ) + (x.2 : ℝ) * ((1 + Real.sqrt 5) / 2)

def rawIcoVert0 (v : Fin 12) : Fin 3 → ZPhi :=
  match v.1 with
  | 0 => ![(0, 0), (1, 0), (0, 1)]
  | 1 => ![(0, 0), (-1, 0), (0, 1)]
  | 2 => ![(0, 0), (1, 0), (0, -1)]
  | 3 => ![(0, 0), (-1, 0), (0, -1)]
  | 4 => ![(1, 0), (0, 1), (0, 0)]
  | 5 => ![(-1, 0), (0, 1), (0, 0)]
  | 6 => ![(1, 0), (0, -1), (0, 0)]
  | 7 => ![(-1, 0), (0, -1), (0, 0)]
  | 8 => ![(0, 1), (0, 0), (1, 0)]
  | 9 => ![(0, -1), (0, 0), (1, 0)]
  | 10 => ![(0, 1), (0, 0), (-1, 0)]
  | _ => ![(0, -1), (0, 0), (-1, 0)]

def rawIcoTri0 (t : Fin 20) : Fin 3 → Fin 12 :=
  match t.1 with
  | 0 => ![0, 1, 8]
  | 1 => ![0, 9, 1]
  | 2 => ![0, 4, 5]
  | 3 => ![0, 8, 4]
  | 4 => ![0, 5, 9]
  | 5 => ![1, 7, 6]
  | 6 => ![1, 6, 8]
  | 7 => ![1, 9, 7]
  | 8 => ![2, 10, 3]
  | 9 => ![2, 3, 11]
  | 10 => ![2, 5, 4]
  | 11 => ![2, 4, 10]
  | 12 => ![2, 11, 5]
  | 13 => ![3, 6, 7]
  | 14 => ![3, 10, 6]
  | 15 => ![3, 7, 11]
  | 16 => ![4, 8, 10]
  | 17 => ![5, 11, 9]
  | 18 => ![6, 10, 8]
  | _ => ![7, 9, 11]

def rawIcoTwin0 (s : Fin 20 × Fin 3) : Fin 20 × Fin 3 :=
  match s.1.1, s.2.1 with
  | 0, 0 => (6, 1) | 0, 1 => (3, 2) | 0, _ => (1, 1)
  | 1, 0 => (7, 2) | 1, 1 => (0, 2) | 1, _ => (4, 1)
  | 2, 0 => (10, 0) | 2, 1 => (4, 2) | 2, _ => (3, 1)
  | 3, 0 => (16, 2) | 3, 1 => (2, 2) | 3, _ => (0, 1)
  | 4, 0 => (17, 1) | 4, 1 => (1, 2) | 4, _ => (2, 1)
  | 5, 0 => (13, 0) | 5, 1 => (6, 2) | 5, _ => (7, 1)
  | 6, 0 => (18, 1) | 6, 1 => (0, 0) | 6, _ => (5, 1)
  | 7, 0 => (19, 2) | 7, 1 => (5, 2) | 7, _ => (1, 0)
  | 8, 0 => (14, 2) | 8, 1 => (9, 2) | 8, _ => (11, 1)
  | 9, 0 => (15, 1) | 9, 1 => (12, 2) | 9, _ => (8, 1)
  | 10, 0 => (2, 0) | 10, 1 => (11, 2) | 10, _ => (12, 1)
  | 11, 0 => (16, 1) | 11, 1 => (8, 2) | 11, _ => (10, 1)
  | 12, 0 => (17, 2) | 12, 1 => (10, 2) | 12, _ => (9, 1)
  | 13, 0 => (5, 0) | 13, 1 => (15, 2) | 13, _ => (14, 1)
  | 14, 0 => (18, 2) | 14, 1 => (13, 2) | 14, _ => (8, 0)
  | 15, 0 => (19, 1) | 15, 1 => (9, 0) | 15, _ => (13, 1)
  | 16, 0 => (18, 0) | 16, 1 => (11, 0) | 16, _ => (3, 0)
  | 17, 0 => (19, 0) | 17, 1 => (4, 0) | 17, _ => (12, 0)
  | 18, 0 => (16, 0) | 18, 1 => (6, 0) | 18, _ => (14, 0)
  | _, 0 => (17, 0) | _, 1 => (15, 0) | _, _ => (7, 0)

/-- Unit-sphere vertex embedding of the base regular icosahedron $I_0$ (`12` vertices). -/
noncomputable def icoPos0 (v : Fin 12) : Euc 3 :=
  (Real.sqrt (zphiEval (2, 1)))⁻¹ •
    WithLp.toLp 2 ![zphiEval (rawIcoVert0 v 0),
      zphiEval (rawIcoVert0 v 1), zphiEval (rawIcoVert0 v 2)]

/-- Certified $\mathbb{Z}[\varphi]$ verification of all metric, orientation, twin, cone-cover, and
fan-support properties of the base regular icosahedron $I_0$ (`L1963`). -/
theorem icoPos0_verified_props :
    (∀ v : Fin 12, ‖icoPos0 v‖ = 1) ∧
    Function.Injective icoPos0 ∧
    icoPos0 3 = -icoPos0 0 ∧
    (∀ (t : Fin 20) (i j : Fin 3), i ≠ j →
      ⟪icoPos0 (rawIcoTri0 t i), icoPos0 (rawIcoTri0 t j)⟫ = (Real.sqrt 5)⁻¹) ∧
    (∀ t : Fin 20,
      0 < ⟪cross3 (icoPos0 (rawIcoTri0 t 0)) (icoPos0 (rawIcoTri0 t 1)),
        icoPos0 (rawIcoTri0 t 2)⟫) ∧
    (∀ x : Euc 3, ∃ (t : Fin 20) (α : Fin 3 → ℝ),
      (∀ i, 0 ≤ α i) ∧ x = ∑ i : Fin 3, α i • icoPos0 (rawIcoTri0 t i)) ∧
    (∀ {t t' : Fin 20} {α β : Fin 3 → ℝ},
      (∀ i, 0 ≤ α i) → (∀ j, 0 ≤ β j) →
      (∑ i : Fin 3, α i • icoPos0 (rawIcoTri0 t i)) =
        (∑ j : Fin 3, β j • icoPos0 (rawIcoTri0 t' j)) →
      ∀ i : Fin 3, 0 < α i → ∃ j : Fin 3, rawIcoTri0 t' j = rawIcoTri0 t i) := by
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq5_gt2 : 2 < Real.sqrt 5 := by
    have h : (2 : ℝ) ^ 2 < Real.sqrt 5 ^ 2 := by rw [hsq5_sq]; norm_num
    nlinarith [hsq5_pos]
  have hadd : ∀ x y : ZPhi, zphiEval (zphiAdd x y) = zphiEval x + zphiEval y := fun x y ↦ by
    dsimp [zphiEval, zphiAdd]; push_cast; ring
  have hsub : ∀ x y : ZPhi, zphiEval (zphiSub x y) = zphiEval x - zphiEval y := fun x y ↦ by
    dsimp [zphiEval, zphiSub]; push_cast; ring
  have hmul : ∀ x y : ZPhi, zphiEval (zphiMul x y) = zphiEval x * zphiEval y := fun x y ↦ by
    dsimp [zphiEval, zphiMul]; push_cast
    ring_nf; rw [hsq5_sq]; ring
  let rawEuc : (Fin 3 → ZPhi) → Euc 3 := fun u ↦
    WithLp.toLp 2 ![zphiEval (u 0), zphiEval (u 1), zphiEval (u 2)]
  have hdot : ∀ u v : Fin 3 → ZPhi, ⟪rawEuc u, rawEuc v⟫ = zphiEval (zphiDot3 u v) := fun u v ↦ by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, rawEuc,
      zphiDot3, hadd, hmul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hcross : ∀ u v : Fin 3 → ZPhi, cross3 (rawEuc u) (rawEuc v) = rawEuc (zphiCross3 u v) :=
    fun u v ↦ by
      ext i
      fin_cases i <;> simp [cross3, rawEuc, zphiCross3, hsub, hmul]
  have hnorm_sq_val : 0 < zphiEval (2, 1) := by dsimp [zphiEval]; linarith
  set c0 := (Real.sqrt (zphiEval (2, 1)))⁻¹
  have hc0_pos : 0 < c0 := inv_pos.mpr (Real.sqrt_pos.mpr hnorm_sq_val)
  have hc0_sq : c0 ^ 2 = (zphiEval (2, 1))⁻¹ := by
    dsimp [c0]; rw [inv_pow, Real.sq_sqrt hnorm_sq_val.le]
  -- 1. Unit norm on all 12 vertices:
  have hdec_norm : ∀ v : Fin 12, zphiDot3 (rawIcoVert0 v) (rawIcoVert0 v) = (2, 1) := by decide
  have hunit : ∀ v : Fin 12, ‖icoPos0 v‖ = 1 := fun v ↦ by
    have hsq : ‖icoPos0 v‖ ^ 2 = 1 ^ 2 := by
      dsimp [icoPos0]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← real_inner_self_eq_norm_sq,
        hdot, hdec_norm v, hc0_sq, inv_mul_cancel₀ hnorm_sq_val.ne', one_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  -- 2. Injectivity via off-diagonal inner product `< 2 + φ`:
  have hdec_off : ∀ u v : Fin 12, u ≠ v →
      zphiDot3 (rawIcoVert0 u) (rawIcoVert0 v) = (0, 1) ∨
      zphiDot3 (rawIcoVert0 u) (rawIcoVert0 v) = (0, -1) ∨
      zphiDot3 (rawIcoVert0 u) (rawIcoVert0 v) = (-2, -1) := by decide
  have hinj : Function.Injective icoPos0 := fun u v huv ↦ by
    by_contra hne
    have hin1 : ⟪icoPos0 u, icoPos0 v⟫ = 1 := by
      rw [huv, real_inner_self_eq_norm_sq, hunit v, one_pow]
    have hin2 :
        ⟪icoPos0 u, icoPos0 v⟫ =
          c0 ^ 2 * zphiEval (zphiDot3 (rawIcoVert0 u) (rawIcoVert0 v)) := by
      dsimp [icoPos0]
      rw [real_inner_smul_left, inner_smul_right, hdot]
      ring
    rw [hin1, hc0_sq] at hin2
    have heq_eval : zphiEval (2, 1) = zphiEval (zphiDot3 (rawIcoVert0 u) (rawIcoVert0 v)) := by
      field_simp [hnorm_sq_val.ne'] at hin2; linarith
    rcases hdec_off u v hne with h | h | h <;> rw [h] at heq_eval <;>
      · dsimp [zphiEval] at heq_eval; linarith
  -- 3. Antipodal pair `icoPos0 3 = -icoPos0 0`:
  have hantip : icoPos0 3 = -icoPos0 0 := by
    ext i; fin_cases i <;> simp [icoPos0, rawIcoVert0, zphiEval]
  -- 4. Edge inner products `= 1 / √5`:
  have hdec_edge : ∀ (t : Fin 20) (i j : Fin 3), i ≠ j →
      zphiDot3 (rawIcoVert0 (rawIcoTri0 t i)) (rawIcoVert0 (rawIcoTri0 t j)) = (0, 1) := by
    decide
  have hedge_in : ∀ (t : Fin 20) (i j : Fin 3), i ≠ j →
      ⟪icoPos0 (rawIcoTri0 t i), icoPos0 (rawIcoTri0 t j)⟫ = (Real.sqrt 5)⁻¹ := fun t i j hij ↦ by
    dsimp [icoPos0]
    rw [real_inner_smul_left, inner_smul_right, hdot, hdec_edge t i j hij]
    have h21 : c0 * (c0 * zphiEval (0, 1)) = zphiEval (0, 1) / zphiEval (2, 1) := by
      calc c0 * (c0 * zphiEval (0, 1)) = c0 ^ 2 * zphiEval (0, 1) := by ring
        _ = zphiEval (0, 1) / zphiEval (2, 1) := by rw [hc0_sq, div_eq_inv_mul]
    rw [h21]
    have hn_ne : zphiEval (2, 1) ≠ 0 := hnorm_sq_val.ne'
    dsimp [zphiEval] at hn_ne ⊢
    push_cast at hn_ne ⊢
    field_simp [hn_ne, hsq5_pos.ne']
    ring_nf; rw [hsq5_sq]; ring
  -- 5. Positive determinant on all 20 triangles:
  have hdec_det : ∀ t : Fin 20,
      zphiDot3 (zphiCross3 (rawIcoVert0 (rawIcoTri0 t 0)) (rawIcoVert0 (rawIcoTri0 t 1)))
        (rawIcoVert0 (rawIcoTri0 t 2)) = (2, 2) := by decide
  have hcr_smul : ∀ (a : ℝ) (u v : Euc 3), cross3 (a • u) (a • v) = (a ^ 2) • cross3 u v :=
    fun a u v ↦ by ext i; fin_cases i <;> simp [cross3] <;> ring
  have hdet_pos : ∀ t : Fin 20,
      0 < ⟪cross3 (icoPos0 (rawIcoTri0 t 0)) (icoPos0 (rawIcoTri0 t 1)),
        icoPos0 (rawIcoTri0 t 2)⟫ := fun t ↦ by
    dsimp [icoPos0]
    rw [hcr_smul, real_inner_smul_left, inner_smul_right, hcross, hdot, hdec_det t]
    have h22_pos : 0 < zphiEval (2, 2) := by dsimp [zphiEval]; linarith
    positivity
  -- 6. Radial cone cover `∀ x, ∃ t α, ...` via `raw(r) - raw(r') = cross3(raw(p), raw(q))`!
  have hdec_twin_diff : ∀ (t : Fin 20) (s : Fin 3),
      (fun c : Fin 3 ↦
        zphiSub (rawIcoVert0 (rawIcoTri0 t s) c)
          (rawIcoVert0 (rawIcoTri0 (rawIcoTwin0 (t, s)).1 (rawIcoTwin0 (t, s)).2) c)) =
      zphiCross3 (rawIcoVert0 (rawIcoTri0 t (nextFin3 s)))
        (rawIcoVert0 (rawIcoTri0 t (prevFin3 s))) := by decide
  have hdec_twin_src : ∀ s : Fin 20 × Fin 3,
      rawIcoTri0 (rawIcoTwin0 s).1 (nextFin3 (rawIcoTwin0 s).2) =
        rawIcoTri0 s.1 (prevFin3 s.2) := by decide
  have hdec_twin_dst : ∀ s : Fin 20 × Fin 3,
      rawIcoTri0 (rawIcoTwin0 s).1 (prevFin3 (rawIcoTwin0 s).2) =
        rawIcoTri0 s.1 (nextFin3 s.2) := by decide
  have hcover : ∀ x : Euc 3, ∃ (t : Fin 20) (α : Fin 3 → ℝ),
      (∀ i, 0 ≤ α i) ∧ x = ∑ i : Fin 3, α i • icoPos0 (rawIcoTri0 t i) := fun x ↦ by
    let score : Fin 20 → ℝ := fun t ↦ ∑ i : Fin 3, ⟪rawEuc (rawIcoVert0 (rawIcoTri0 t i)), x⟫
    obtain ⟨t, _, ht_max⟩ := Finset.exists_max_image Finset.univ score Finset.univ_nonempty
    -- For every `s : Fin 3`, `score t - score (twin (t, s)).1 = ⟪cross3(raw p, raw q), x⟫ ≥ 0`:
    have hside_nn : ∀ s : Fin 3,
        0 ≤ ⟪cross3 (icoPos0 (rawIcoTri0 t (nextFin3 s)))
          (icoPos0 (rawIcoTri0 t (prevFin3 s))), x⟫ := fun s ↦ by
      set ts' := rawIcoTwin0 (t, s)
      have hle := ht_max ts'.1 (Finset.mem_univ _)
      have hsum3 : ∀ (τ : Fin 20) (σ : Fin 3),
          score τ = ⟪rawEuc (rawIcoVert0 (rawIcoTri0 τ σ)), x⟫ +
            ⟪rawEuc (rawIcoVert0 (rawIcoTri0 τ (nextFin3 σ))), x⟫ +
            ⟪rawEuc (rawIcoVert0 (rawIcoTri0 τ (prevFin3 σ))), x⟫ := fun τ σ ↦ by
        dsimp [score]
        rw [Fin.sum_univ_three]
        fin_cases σ <;> simp [nextFin3, prevFin3] <;> ring
      have hdiff_score :
          score t - score ts'.1 =
            ⟪rawEuc (rawIcoVert0 (rawIcoTri0 t s)) -
              rawEuc (rawIcoVert0 (rawIcoTri0 ts'.1 ts'.2)), x⟫ := by
        rw [hsum3 t s, hsum3 ts'.1 ts'.2, hdec_twin_src (t, s), hdec_twin_dst (t, s),
          inner_sub_left]
        ring
      have hsub_euc :
          rawEuc (rawIcoVert0 (rawIcoTri0 t s)) -
            rawEuc (rawIcoVert0 (rawIcoTri0 ts'.1 ts'.2)) =
          cross3 (rawEuc (rawIcoVert0 (rawIcoTri0 t (nextFin3 s))))
            (rawEuc (rawIcoVert0 (rawIcoTri0 t (prevFin3 s)))) := by
        rw [hcross, ← hdec_twin_diff t s]
        ext c; fin_cases c <;> simp [rawEuc, hsub, ts']
      have hnn_raw :
          0 ≤ ⟪cross3 (rawEuc (rawIcoVert0 (rawIcoTri0 t (nextFin3 s))))
            (rawEuc (rawIcoVert0 (rawIcoTri0 t (prevFin3 s)))), x⟫ := by
        rw [hsub_euc] at hdiff_score
        linarith
      dsimp [icoPos0]
      rw [hcr_smul, real_inner_smul_left]
      exact mul_nonneg (sq_nonneg c0) hnn_raw
    -- Apply Cramer's rule on `t`:
    set p := icoPos0 (rawIcoTri0 t 0)
    set q := icoPos0 (rawIcoTri0 t 1)
    set r := icoPos0 (rawIcoTri0 t 2)
    have hd_pos : 0 < ⟪cross3 p q, r⟫ := hdet_pos t
    have hcram := (cross3_cramer_and_wallJump p q r x).2.2.2.2.2 hd_pos.ne'
    let α : Fin 3 → ℝ :=
      ![⟪cross3 q r, x⟫ / ⟪cross3 p q, r⟫,
        ⟪cross3 r p, x⟫ / ⟪cross3 p q, r⟫,
        ⟪cross3 p q, x⟫ / ⟪cross3 p q, r⟫]
    refine ⟨t, α, fun i ↦ ?_, ?_⟩
    · fin_cases i
      · exact div_nonneg (by simpa [nextFin3, prevFin3, q, r] using hside_nn 0) hd_pos.le
      · exact div_nonneg (by simpa [nextFin3, prevFin3, r, p] using hside_nn 1) hd_pos.le
      · exact div_nonneg (by simpa [nextFin3, prevFin3, p, q] using hside_nn 2) hd_pos.le
    · rw [Fin.sum_univ_three]
      simpa [α, p, q, r, add_assoc] using hcram.1
  -- 7. `FanSupport` on `I_0` via supporting normals `w_t`:
  have hfan : ∀ {t t' : Fin 20} {α β : Fin 3 → ℝ},
      (∀ i, 0 ≤ α i) → (∀ j, 0 ≤ β j) →
      (∑ i : Fin 3, α i • icoPos0 (rawIcoTri0 t i)) =
        (∑ j : Fin 3, β j • icoPos0 (rawIcoTri0 t' j)) →
      ∀ i : Fin 3, 0 < α i → ∃ j : Fin 3, rawIcoTri0 t' j = rawIcoTri0 t i := by
    intro t t' α β hα hβ heq
    -- Define `w_τ := (1 + 2 / √5)⁻¹ • ∑_{k} icoPos0 (rawIcoTri0 τ k)`:
    have hden_pos : 0 < 1 + 2 * (Real.sqrt 5)⁻¹ := by positivity
    let w0 : Fin 20 → Euc 3 := fun τ ↦
      (1 + 2 * (Real.sqrt 5)⁻¹)⁻¹ • ∑ k : Fin 3, icoPos0 (rawIcoTri0 τ k)
    have hw0_on : ∀ (τ : Fin 20) (k : Fin 3), ⟪w0 τ, icoPos0 (rawIcoTri0 τ k)⟫ = 1 :=
      fun τ k ↦ by
        dsimp [w0]
        rw [real_inner_smul_left, sum_inner, Fin.sum_univ_three]
        fin_cases k <;> dsimp
        · rw [real_inner_self_eq_norm_sq, hunit _, one_pow,
            hedge_in τ 1 0 (by decide), hedge_in τ 2 0 (by decide)]
          field_simp [hden_pos.ne']; ring
        · rw [hedge_in τ 0 1 (by decide), real_inner_self_eq_norm_sq, hunit _, one_pow,
            hedge_in τ 2 1 (by decide)]
          field_simp [hden_pos.ne']; ring
        · rw [hedge_in τ 0 2 (by decide), hedge_in τ 1 2 (by decide),
            real_inner_self_eq_norm_sq, hunit _, one_pow]
          field_simp [hden_pos.ne']; ring
    -- For `v ∉ range (rawIcoTri0 τ)`, each of the 3 inner products is `≤ 1 / √5 < 1`, so `< 1`:
    have hw0_lt : ∀ (τ : Fin 20) (v : Fin 12),
        (∀ j : Fin 3, rawIcoTri0 τ j ≠ v) → ⟪w0 τ, icoPos0 v⟫ < 1 := fun τ v hnot ↦ by
      have hterm_le : ∀ j : Fin 3, ⟪icoPos0 (rawIcoTri0 τ j), icoPos0 v⟫ ≤ (Real.sqrt 5)⁻¹ :=
        fun j ↦ by
          have hin_j : ⟪icoPos0 (rawIcoTri0 τ j), icoPos0 v⟫ =
              zphiEval (zphiDot3 (rawIcoVert0 (rawIcoTri0 τ j)) (rawIcoVert0 v)) /
                zphiEval (2, 1) := by
            dsimp [icoPos0]
            rw [real_inner_smul_left, inner_smul_right, hdot]
            calc c0 * (c0 * zphiEval _) = c0 ^ 2 * zphiEval _ := by ring
              _ = _ := by rw [hc0_sq, div_eq_inv_mul]
          have hphi_eq : zphiEval (0, 1) / zphiEval (2, 1) = (Real.sqrt 5)⁻¹ := by
            have hn_ne : zphiEval (2, 1) ≠ 0 := hnorm_sq_val.ne'
            dsimp [zphiEval] at hn_ne ⊢
            push_cast at hn_ne ⊢
            field_simp [hn_ne, hsq5_pos.ne']
            ring_nf; rw [hsq5_sq]; ring
          rw [hin_j, ← hphi_eq]
          refine div_le_div_of_nonneg_right ?_ hnorm_sq_val.le
          rcases hdec_off (rawIcoTri0 τ j) v (hnot j) with h | h | h <;> rw [h] <;>
            · dsimp [zphiEval]; linarith
      dsimp [w0]
      rw [real_inner_smul_left, sum_inner, Fin.sum_univ_three]
      have hsum_le : ⟪icoPos0 (rawIcoTri0 τ 0), icoPos0 v⟫ +
          ⟪icoPos0 (rawIcoTri0 τ 1), icoPos0 v⟫ +
          ⟪icoPos0 (rawIcoTri0 τ 2), icoPos0 v⟫ ≤ 3 * (Real.sqrt 5)⁻¹ := by
        linarith [hterm_le 0, hterm_le 1, hterm_le 2]
      have h3_lt : 3 * (Real.sqrt 5)⁻¹ < 1 + 2 * (Real.sqrt 5)⁻¹ := by
        have hlt1 : (Real.sqrt 5)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        linarith
      calc (1 + 2 * (Real.sqrt 5)⁻¹)⁻¹ *
              (⟪icoPos0 (rawIcoTri0 τ 0), icoPos0 v⟫ +
                ⟪icoPos0 (rawIcoTri0 τ 1), icoPos0 v⟫ +
                ⟪icoPos0 (rawIcoTri0 τ 2), icoPos0 v⟫)
          ≤ (1 + 2 * (Real.sqrt 5)⁻¹)⁻¹ * (3 * (Real.sqrt 5)⁻¹) :=
            mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hden_pos.le)
        _ < (1 + 2 * (Real.sqrt 5)⁻¹)⁻¹ * (1 + 2 * (Real.sqrt 5)⁻¹) :=
            mul_lt_mul_of_pos_left h3_lt (inv_pos.mpr hden_pos)
        _ = 1 := inv_mul_cancel₀ hden_pos.ne'
    have hw0_le : ∀ (τ : Fin 20) (v : Fin 12), ⟪w0 τ, icoPos0 v⟫ ≤ 1 := fun τ v ↦ by
      by_cases hex : ∃ j : Fin 3, rawIcoTri0 τ j = v
      · obtain ⟨j, rfl⟩ := hex; exact (hw0_on τ j).le
      · push Not at hex; exact (hw0_lt τ v hex).le
    -- Compare `∑ α_i` and `∑ β_j` by dotting `heq` with `w0 t` and `w0 t'`:
    have hsum_α_le : ∑ i : Fin 3, α i ≤ ∑ j : Fin 3, β j := by
      have hd1 := congrArg (fun z ↦ ⟪w0 t, z⟫) heq
      simp only [inner_sum, inner_smul_right, hw0_on t, mul_one] at hd1
      rw [hd1]
      exact Finset.sum_le_sum fun j _ ↦
        mul_le_of_le_one_right (hβ j) (hw0_le t (rawIcoTri0 t' j))
    have hd2 := congrArg (fun z ↦ ⟪w0 t', z⟫) heq
    simp only [inner_sum, inner_smul_right, hw0_on t', mul_one] at hd2
    intro i hi_pos
    by_contra hnot_mem
    push Not at hnot_mem
    have hstrict_i : α i * ⟪w0 t', icoPos0 (rawIcoTri0 t i)⟫ < α i :=
      mul_lt_of_lt_one_right hi_pos (hw0_lt t' (rawIcoTri0 t i) hnot_mem)
    have hlt_sum :
        ∑ k : Fin 3, α k * ⟪w0 t', icoPos0 (rawIcoTri0 t k)⟫ < ∑ k : Fin 3, α k :=
      Finset.sum_lt_sum
        (fun k _ ↦ mul_le_of_le_one_right (hα k) (hw0_le t' (rawIcoTri0 t k)))
        ⟨i, Finset.mem_univ i, hstrict_i⟩
    linarith
  exact ⟨hunit, hinj, hantip, hedge_in, hdet_pos, hcover, hfan⟩

/-- Inverse lookup from directed vertex pair `(u, w)` to half-edge `(t, s)` of $I_0$. -/
def rawIcoEdgeOf (u w : Fin 12) : Fin 20 × Fin 3 :=
  match u.1, w.1 with
  | 0, 1 => (0, 2) | 0, 4 => (2, 2) | 0, 5 => (4, 2)
  | 0, 8 => (3, 2) | 0, 9 => (1, 2) | 1, 0 => (1, 1)
  | 1, 6 => (6, 2) | 1, 7 => (5, 2) | 1, 8 => (0, 0)
  | 1, 9 => (7, 2) | 2, 3 => (9, 2) | 2, 4 => (11, 2)
  | 2, 5 => (10, 2) | 2, 10 => (8, 2) | 2, 11 => (12, 2)
  | 3, 2 => (8, 1) | 3, 6 => (13, 2) | 3, 7 => (15, 2)
  | 3, 10 => (14, 2) | 3, 11 => (9, 0) | 4, 0 => (3, 1)
  | 4, 2 => (10, 1) | 4, 5 => (2, 0) | 4, 8 => (16, 2)
  | 4, 10 => (11, 0) | 5, 0 => (2, 1) | 5, 2 => (12, 1)
  | 5, 4 => (10, 0) | 5, 9 => (4, 0) | 5, 11 => (17, 2)
  | 6, 1 => (5, 1) | 6, 3 => (14, 1) | 6, 7 => (13, 0)
  | 6, 8 => (6, 0) | 6, 10 => (18, 2) | 7, 1 => (7, 1)
  | 7, 3 => (13, 1) | 7, 6 => (5, 0) | 7, 9 => (19, 2)
  | 7, 11 => (15, 0) | 8, 0 => (0, 1) | 8, 1 => (6, 1)
  | 8, 4 => (3, 0) | 8, 6 => (18, 1) | 8, 10 => (16, 0)
  | 9, 0 => (4, 1) | 9, 1 => (1, 0) | 9, 5 => (17, 1)
  | 9, 7 => (7, 0) | 9, 11 => (19, 0) | 10, 2 => (11, 1)
  | 10, 3 => (8, 0) | 10, 4 => (16, 1) | 10, 6 => (14, 0)
  | 10, 8 => (18, 0) | 11, 2 => (9, 1) | 11, 3 => (15, 1)
  | 11, 5 => (12, 0) | 11, 7 => (19, 1) | 11, 9 => (17, 0)
  | _, _ => (0, 0)

/-- Base regular spherical icosahedron mesh $I_0$ (`12` vertices, `20` triangles). -/
noncomputable def icosahedronMesh0 : SphericalTriMesh where
  Vert := Fin 12
  Tri := Fin 20
  instFintypeVert := inferInstance
  instDecidableEqVert := inferInstance
  instFintypeTri := inferInstance
  instDecidableEqTri := inferInstance
  instNonemptyTri := ⟨0⟩
  pos := icoPos0
  pos_injective := icoPos0_verified_props.2.1
  pos_norm := icoPos0_verified_props.1
  triVert := rawIcoTri0
  vert_surjective := by
    have hdec : ∀ v : Fin 12, ∃ t : Fin 20, ∃ i : Fin 3, rawIcoTri0 t i = v := by decide
    exact hdec
  vert_deg_ge_five := by
    have hdec : ∀ v : Fin 12,
        5 ≤ (Finset.univ.filter (fun p : Fin 20 × Fin 3 ↦ rawIcoTri0 p.1 p.2 = v)).card := by
      decide
    exact hdec
  det_pos := icoPos0_verified_props.2.2.2.2.1
  twin := rawIcoTwin0
  twin_involutive := by
    have hdec : ∀ (t : Fin 20) (i : Fin 3), rawIcoTwin0 (rawIcoTwin0 (t, i)) = (t, i) := by
      decide
    exact fun s ↦ hdec s.1 s.2
  twin_src := by
    have hdec : ∀ (t : Fin 20) (i : Fin 3),
        rawIcoTri0 (rawIcoTwin0 (t, i)).1 (nextFin3 (rawIcoTwin0 (t, i)).2) =
          rawIcoTri0 t (prevFin3 i) := by decide
    exact fun s ↦ hdec s.1 s.2
  twin_dst := by
    have hdec : ∀ (t : Fin 20) (i : Fin 3),
        rawIcoTri0 (rawIcoTwin0 (t, i)).1 (prevFin3 (rawIcoTwin0 (t, i)).2) =
          rawIcoTri0 t (nextFin3 i) := by decide
    exact fun s ↦ hdec s.1 s.2
  edge_unique := by
    have hinv : ∀ (t : Fin 20) (i : Fin 3),
        rawIcoEdgeOf (rawIcoTri0 t (nextFin3 i)) (rawIcoTri0 t (prevFin3 i)) = (t, i) := by
      decide
    rintro ⟨t₁, i₁⟩ ⟨t₂, i₂⟩ h1 h2
    rw [← hinv t₁ i₁, ← hinv t₂ i₂, h1, h2]
  cone_cover := icoPos0_verified_props.2.2.2.2.2.1
  fan_support := icoPos0_verified_props.2.2.2.2.2.2

/-! #### 3.2 Dyadic Spherical Midpoint Subdivision `SphericalTriMesh.subdivide` -/

namespace SphericalTriMesh

/-- Lexicographic strict comparison on `M.Tri × Fin 3` via `Fintype.equivFin M.Tri`. -/
def halfEdgeLt (M : SphericalTriMesh) (s₁ s₂ : M.Tri × Fin 3) : Bool :=
  let e := Fintype.equivFin M.Tri
  decide ((e s₁.1).1 < (e s₂.1).1 ∨ (s₁.1 = s₂.1 ∧ s₁.2.1 < s₂.2.1))

/-- Canonical representative subtype `{s : M.Tri × Fin 3 // M.halfEdgeLt s (M.twin s)}` of
undirected edges of `M`. -/
abbrev EdgeCanon (M : SphericalTriMesh) : Type :=
  {s : M.Tri × Fin 3 // M.halfEdgeLt s (M.twin s) = true}

/-- Canonical undirected edge associated to any half-edge `s : M.Tri × Fin 3`. -/
def toEdgeCanon (M : SphericalTriMesh) (s : M.Tri × Fin 3) : M.EdgeCanon :=
  if h : M.halfEdgeLt s (M.twin s) = true then ⟨s, h⟩
  else
    ⟨M.twin s, by
      have hinv := M.twin_involutive s
      rw [hinv]
      dsimp [halfEdgeLt] at h ⊢
      rw [decide_eq_true_iff] at *
      push Not at h
      set e := Fintype.equivFin M.Tri
      rcases lt_trichotomy (e (M.twin s).1).1 (e s.1).1 with hlt | heq | hgt
      · exact Or.inl hlt
      · have htri : (M.twin s).1 = s.1 := e.injective (Fin.ext heq)
        exact (M.basic_props.2.2.2.1 s htri).elim
      · omega⟩

/-- Normalized spherical midpoint $(u + v) / \|u + v\|_2 \in S^2$. -/
def unitMidpoint (u v : Euc 3) : Euc 3 :=
  ‖u + v‖⁻¹ • (u + v)

/-- Child vertex lookup for dyadic subdivision `Tri × (Fin 3 ⊕ Unit)` (`inl c` = corner `c`,
`inr ()` = center midline triangle). -/
def subTriVert (M : SphericalTriMesh) :
    M.Tri × (Fin 3 ⊕ Unit) → Fin 3 → M.Vert ⊕ M.EdgeCanon
  | (t, Sum.inr ()), i => Sum.inr (M.toEdgeCanon (t, i))
  | (t, Sum.inl c), i =>
      if i = c then Sum.inl (M.triVert t c)
      else if i = nextFin3 c then Sum.inr (M.toEdgeCanon (t, prevFin3 c))
      else Sum.inr (M.toEdgeCanon (t, nextFin3 c))

/-- Child half-edge `twin` involution on `(M.Tri × (Fin 3 ⊕ Unit)) × Fin 3`. -/
def subTwin (M : SphericalTriMesh) :
    (M.Tri × (Fin 3 ⊕ Unit)) × Fin 3 → (M.Tri × (Fin 3 ⊕ Unit)) × Fin 3
  | ((t, Sum.inr ()), s) => ((t, Sum.inl s), s)
  | ((t, Sum.inl c), s) =>
      if s = c then ((t, Sum.inr ()), c)
      else if s = prevFin3 c then
        let ts' := M.twin (t, prevFin3 c)
        ((ts'.1, Sum.inl (prevFin3 ts'.2)), ts'.2)
      else
        let ts' := M.twin (t, nextFin3 c)
        ((ts'.1, Sum.inl (nextFin3 ts'.2)), ts'.2)

/-- Vertex position map `M.Vert ⊕ M.EdgeCanon → Euc 3` after one dyadic spherical midpoint
subdivision. -/
def subPos (M : SphericalTriMesh) : M.Vert ⊕ M.EdgeCanon → Euc 3
  | Sum.inl v => M.pos v
  | Sum.inr e =>
      unitMidpoint (M.pos (M.triVert e.1.1 (nextFin3 e.1.2)))
        (M.pos (M.triVert e.1.1 (prevFin3 e.1.2)))

/-- Step A of dyadic subdivision verification: canonical edge equivalence, midpoint non-vanishing,
unit norm and injectivity of `M.subPos`, and vertex-set triangle extensionality. -/
theorem subdivide_canon_and_pos (M : SphericalTriMesh) :
    (∀ s : M.Tri × Fin 3, M.toEdgeCanon (M.twin s) = M.toEdgeCanon s) ∧
    (∀ s₁ s₂ : M.Tri × Fin 3,
      M.toEdgeCanon s₁ = M.toEdgeCanon s₂ ↔ s₁ = s₂ ∨ s₁ = M.twin s₂) ∧
    (∀ s : M.Tri × Fin 3,
      0 < ‖M.pos (M.triVert s.1 (nextFin3 s.2)) + M.pos (M.triVert s.1 (prevFin3 s.2))‖) ∧
    (∀ s : M.Tri × Fin 3,
      M.subPos (Sum.inr (M.toEdgeCanon s)) =
        unitMidpoint (M.pos (M.triVert s.1 (nextFin3 s.2)))
          (M.pos (M.triVert s.1 (prevFin3 s.2)))) ∧
    Function.Injective M.subPos ∧
    (∀ w : M.Vert ⊕ M.EdgeCanon, ‖M.subPos w‖ = 1) ∧
    (∀ t₁ t₂ : M.Tri,
      (∀ i : Fin 3, ∃ j : Fin 3, M.triVert t₂ j = M.triVert t₁ i) → t₁ = t₂) := by
  have ⟨hinj_tri, hcyc, _, htwin_tri_ne, _⟩ := M.basic_props
  have hcanon_twin : ∀ s : M.Tri × Fin 3, M.toEdgeCanon (M.twin s) = M.toEdgeCanon s := fun s ↦ by
    apply Subtype.ext
    cases h1 : M.halfEdgeLt (M.twin s) (M.twin (M.twin s)) <;>
      cases h2 : M.halfEdgeLt s (M.twin s) <;>
      simp only [toEdgeCanon, h1, h2, Bool.false_eq_true, ↓reduceDIte]
    · exfalso
      rw [M.twin_involutive s] at h1
      set e := Fintype.equivFin M.Tri
      dsimp [halfEdgeLt] at h1 h2
      rw [decide_eq_false_iff_not] at h1 h2
      rcases lt_trichotomy (e s.1).1 (e (M.twin s).1).1 with hlt | heq | hgt
      · exact h2 (Or.inl hlt)
      · exact htwin_tri_ne s (e.injective (Fin.ext heq.symm))
      · exact h1 (Or.inl hgt)
    · exact M.twin_involutive s
    · exfalso
      rw [M.twin_involutive s] at h1
      dsimp [halfEdgeLt] at h1 h2
      rw [decide_eq_true_iff] at h1 h2
      rcases h1 with hlt1 | ⟨ht1, _⟩
      · rcases h2 with hlt2 | ⟨ht2, _⟩
        · omega
        · exact htwin_tri_ne s ht2.symm
      · exact htwin_tri_ne s ht1
  have hcanon_eq_iff : ∀ s₁ s₂ : M.Tri × Fin 3,
      M.toEdgeCanon s₁ = M.toEdgeCanon s₂ ↔ s₁ = s₂ ∨ s₁ = M.twin s₂ := fun s₁ s₂ ↦ by
    constructor
    · intro h
      have hval := congrArg Subtype.val h
      cases h1 : M.halfEdgeLt s₁ (M.twin s₁) <;>
        cases h2 : M.halfEdgeLt s₂ (M.twin s₂) <;>
        simp only [toEdgeCanon, h1, h2, Bool.false_eq_true, ↓reduceDIte] at hval
      · exact Or.inl (M.twin_involutive.injective hval)
      · exact Or.inr (by rw [← hval, M.twin_involutive])
      · exact Or.inr hval
      · exact Or.inl hval
    · rintro (rfl | rfl)
      · rfl
      · exact hcanon_twin s₂
  have hedge_sum_pos : ∀ s : M.Tri × Fin 3,
      0 < ‖M.pos (M.triVert s.1 (nextFin3 s.2)) + M.pos (M.triVert s.1 (prevFin3 s.2))‖ :=
    fun s ↦ by
      refine norm_pos_iff.mpr fun h0 ↦ ?_
      have hv : M.pos (M.triVert s.1 (prevFin3 s.2)) =
          -M.pos (M.triVert s.1 (nextFin3 s.2)) := eq_neg_of_add_eq_zero_right h0
      have hpos := hcyc s.1 s.2
      have hcr0 : cross3 (M.pos (M.triVert s.1 (nextFin3 s.2)))
          (-M.pos (M.triVert s.1 (nextFin3 s.2))) = 0 := by
        ext i; fin_cases i <;> simp [cross3] <;> ring
      rw [hv, hcr0, inner_zero_left] at hpos
      exact lt_irrefl 0 hpos
  have hsubPos_edge : ∀ s : M.Tri × Fin 3,
      M.subPos (Sum.inr (M.toEdgeCanon s)) =
        unitMidpoint (M.pos (M.triVert s.1 (nextFin3 s.2)))
          (M.pos (M.triVert s.1 (prevFin3 s.2))) := fun s ↦ by
    cases h : M.halfEdgeLt s (M.twin s)
    · simp only [toEdgeCanon, h, Bool.false_eq_true, ↓reduceDIte, subPos]
      rw [M.twin_src s, M.twin_dst s]
      simp only [unitMidpoint, add_comm]
    · simp only [toEdgeCanon, h, ↓reduceDIte, subPos]
  have hpos_norm' : ∀ w : M.Vert ⊕ M.EdgeCanon, ‖M.subPos w‖ = 1 := by
    rintro (v | e)
    · exact M.pos_norm v
    · dsimp [subPos, unitMidpoint]
      have hp := hedge_sum_pos e.1
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp, inv_mul_cancel₀ hp.ne']
  have hno_old_mid : ∀ (v₁ : M.Vert) (e₂ : M.EdgeCanon),
      M.subPos (Sum.inl v₁) ≠ M.subPos (Sum.inr e₂) := fun v₁ e₂ heq ↦ by
    obtain ⟨t₁, i₁, hti₁⟩ := M.vert_surjective v₁
    set s₂ := e₂.1
    set a := (‖M.pos (M.triVert s₂.1 (nextFin3 s₂.2)) +
      M.pos (M.triVert s₂.1 (prevFin3 s₂.2))‖)⁻¹
    have ha_pos : 0 < a := inv_pos.mpr (hedge_sum_pos s₂)
    let β : Fin 3 → ℝ := fun k ↦ if k = s₂.2 then 0 else a
    have hsum_e₂ : (∑ k : Fin 3, β k • M.pos (M.triVert s₂.1 k)) = M.subPos (Sum.inr e₂) := by
      rw [Fin.sum_univ_three]
      dsimp [subPos, unitMidpoint, β, a, s₂]
      generalize e₂.1.2 = z
      fin_cases z <;> simp [nextFin3, prevFin3, smul_add, add_comm]
    let α : Fin 3 → ℝ := fun k ↦ if k = i₁ then 1 else 0
    have hsum_v₁ : (∑ k : Fin 3, α k • M.pos (M.triVert t₁ k)) = M.subPos (Sum.inl v₁) := by
      rw [Fin.sum_univ_three]
      fin_cases i₁ <;> simp [α, subPos, ← hti₁]
    have hcomb_eq : (∑ k, β k • M.pos (M.triVert s₂.1 k)) =
        (∑ k, α k • M.pos (M.triVert t₁ k)) := by
      rw [hsum_e₂, hsum_v₁, heq.symm]
    obtain ⟨j_n, hjn⟩ := M.fan_support
      (fun k ↦ by dsimp [β]; split_ifs <;> positivity)
      (fun k ↦ by dsimp [α]; split_ifs <;> norm_num)
      hcomb_eq (nextFin3 s₂.2)
      (by dsimp [β, s₂]; generalize e₂.1.2 = z; fin_cases z <;> simpa [nextFin3] using ha_pos)
    obtain ⟨j_p, hjp⟩ := M.fan_support
      (fun k ↦ by dsimp [β]; split_ifs <;> positivity)
      (fun k ↦ by dsimp [α]; split_ifs <;> norm_num)
      hcomb_eq (prevFin3 s₂.2)
      (by dsimp [β, s₂]; generalize e₂.1.2 = z; fin_cases z <;> simpa [prevFin3] using ha_pos)
    have hne_np : nextFin3 s₂.2 ≠ prevFin3 s₂.2 := by
      generalize s₂.2 = z; fin_cases z <;> decide
    have hj_ne : j_n ≠ j_p := fun h ↦
      hne_np (hinj_tri s₂.1 (hjn.symm.trans (h ▸ hjp)))
    have hlin_rel :
        a • M.pos (M.triVert t₁ j_n) + a • M.pos (M.triVert t₁ j_p) =
          M.pos (M.triVert t₁ i₁) := by
      rw [hjn, hjp, hti₁]
      simpa [subPos, unitMidpoint, a, smul_add] using heq.symm
    have hex_j : ∃ j : Fin 3, (j = j_n ∨ j = j_p) ∧ j ≠ i₁ := by
      by_cases h1 : j_n = i₁
      · exact ⟨j_p, Or.inr rfl, fun h2 ↦ hj_ne (h1.trans h2.symm)⟩
      · exact ⟨j_n, Or.inl rfl, h1⟩
    obtain ⟨j, hj_or, hj_ne_i⟩ := hex_j
    set n_j := cross3 (M.pos (M.triVert t₁ (nextFin3 j))) (M.pos (M.triVert t₁ (prevFin3 j)))
    have hnj_pos : 0 < ⟪n_j, M.pos (M.triVert t₁ j)⟫ := hcyc t₁ j
    have hnj_zero : ∀ k : Fin 3, k ≠ j → ⟪n_j, M.pos (M.triVert t₁ k)⟫ = 0 := fun k hkj ↦ by
      have hid := cross3_cramer_and_wallJump
        (M.pos (M.triVert t₁ (nextFin3 j))) (M.pos (M.triVert t₁ (prevFin3 j))) 0 0
      fin_cases j <;> fin_cases k <;> dsimp [nextFin3, prevFin3, n_j] at hkj hid ⊢ <;>
        try exact (hkj rfl).elim
      all_goals first | exact hid.1 | exact hid.2.1
    have hrhs0 : ⟪n_j, M.pos (M.triVert t₁ i₁)⟫ = 0 := hnj_zero i₁ hj_ne_i.symm
    have hlhs_pos : 0 < ⟪n_j, a • M.pos (M.triVert t₁ j_n) + a • M.pos (M.triVert t₁ j_p)⟫ := by
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      rcases hj_or with rfl | rfl
      · have hnn : 0 ≤ ⟪n_j, M.pos (M.triVert t₁ j_p)⟫ := by
          by_cases hp : j_p = j
          · subst hp; exact hnj_pos.le
          · rw [hnj_zero j_p hp]
        nlinarith
      · have hnn : 0 ≤ ⟪n_j, M.pos (M.triVert t₁ j_n)⟫ := by
          by_cases hn : j_n = j
          · subst hn; exact hnj_pos.le
          · rw [hnj_zero j_n hn]
        nlinarith
    rw [hlin_rel] at hlhs_pos
    linarith
  have hpos_inj' : Function.Injective M.subPos := by
    intro w₁ w₂ heq
    rcases w₁ with v₁ | e₁ <;> rcases w₂ with v₂ | e₂
    · exact congrArg Sum.inl (M.pos_injective heq)
    · exact (hno_old_mid v₁ e₂ heq).elim
    · exact (hno_old_mid v₂ e₁ heq.symm).elim
    · set s₁ := e₁.1
      set s₂ := e₂.1
      set a₁ := (‖M.pos (M.triVert s₁.1 (nextFin3 s₁.2)) +
        M.pos (M.triVert s₁.1 (prevFin3 s₁.2))‖)⁻¹
      set a₂ := (‖M.pos (M.triVert s₂.1 (nextFin3 s₂.2)) +
        M.pos (M.triVert s₂.1 (prevFin3 s₂.2))‖)⁻¹
      have ha₁_pos : 0 < a₁ := inv_pos.mpr (hedge_sum_pos s₁)
      have ha₂_pos : 0 < a₂ := inv_pos.mpr (hedge_sum_pos s₂)
      let β₁ : Fin 3 → ℝ := fun k ↦ if k = s₁.2 then 0 else a₁
      let β₂ : Fin 3 → ℝ := fun k ↦ if k = s₂.2 then 0 else a₂
      have hcomb_eq :
          (∑ k : Fin 3, β₁ k • M.pos (M.triVert s₁.1 k)) =
            (∑ k : Fin 3, β₂ k • M.pos (M.triVert s₂.1 k)) := by
        have h1 : (∑ k : Fin 3, β₁ k • M.pos (M.triVert s₁.1 k)) = M.subPos (Sum.inr e₁) := by
          rw [Fin.sum_univ_three]; dsimp [subPos, unitMidpoint, β₁, a₁, s₁]
          generalize e₁.1.2 = z
          fin_cases z <;> simp [nextFin3, prevFin3, smul_add, add_comm]
        have h2 : (∑ k : Fin 3, β₂ k • M.pos (M.triVert s₂.1 k)) = M.subPos (Sum.inr e₂) := by
          rw [Fin.sum_univ_three]; dsimp [subPos, unitMidpoint, β₂, a₂, s₂]
          generalize e₂.1.2 = z
          fin_cases z <;> simp [nextFin3, prevFin3, smul_add, add_comm]
        rw [h1, h2, heq]
      have hb₁_next : 0 < β₁ (nextFin3 s₁.2) := by
        dsimp [β₁, s₁]; generalize e₁.1.2 = z; fin_cases z <;> simpa [nextFin3] using ha₁_pos
      have hb₁_prev : 0 < β₁ (prevFin3 s₁.2) := by
        dsimp [β₁, s₁]; generalize e₁.1.2 = z; fin_cases z <;> simpa [prevFin3] using ha₁_pos
      obtain ⟨j_n, hjn⟩ := M.fan_support
        (fun k ↦ by dsimp [β₁]; split_ifs <;> positivity)
        (fun k ↦ by dsimp [β₂]; split_ifs <;> positivity)
        hcomb_eq (nextFin3 s₁.2) hb₁_next
      obtain ⟨j_p, hjp⟩ := M.fan_support
        (fun k ↦ by dsimp [β₁]; split_ifs <;> positivity)
        (fun k ↦ by dsimp [β₂]; split_ifs <;> positivity)
        hcomb_eq (prevFin3 s₁.2) hb₁_prev
      have hj_ne_s2 : ∀ (j : Fin 3) (i : Fin 3),
          M.triVert s₂.1 j = M.triVert s₁.1 i → 0 < β₁ i → j ≠ s₂.2 := by
        intro j i hji hbi hjs2
        subst hjs2
        set n := cross3 (M.pos (M.triVert s₂.1 (nextFin3 s₂.2)))
          (M.pos (M.triVert s₂.1 (prevFin3 s₂.2)))
        have hn_pos : 0 < ⟪n, M.pos (M.triVert s₂.1 s₂.2)⟫ := hcyc s₂.1 s₂.2
        have hn_zero : ∀ k : Fin 3, k ≠ s₂.2 → ⟪n, M.pos (M.triVert s₂.1 k)⟫ = 0 := fun k hk ↦ by
          have hid := cross3_cramer_and_wallJump
            (M.pos (M.triVert s₂.1 (nextFin3 s₂.2)))
            (M.pos (M.triVert s₂.1 (prevFin3 s₂.2))) 0 0
          dsimp [n]
          generalize hs : s₂.2 = z at hk hid ⊢
          fin_cases z <;> fin_cases k <;> dsimp [nextFin3, prevFin3] at hk hid ⊢ <;>
            try exact (hk rfl).elim
          all_goals first | exact hid.1 | exact hid.2.1
        have hrhs0 : ⟪n, ∑ k : Fin 3, β₂ k • M.pos (M.triVert s₂.1 k)⟫ = 0 := by
          rw [inner_sum]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [inner_smul_right]
          by_cases hk : k = s₂.2
          · subst hk; simp [β₂]
          · rw [hn_zero k hk, mul_zero]
        have hβ₁_nn : ∀ m : Fin 3, 0 ≤ β₁ m := fun m ↦ by dsimp [β₁]; split_ifs <;> positivity
        have hβ₂_nn : ∀ m : Fin 3, 0 ≤ β₂ m := fun m ↦ by dsimp [β₂]; split_ifs <;> positivity
        have hlhs_pos : 0 < ⟪n, ∑ k : Fin 3, β₁ k • M.pos (M.triVert s₁.1 k)⟫ := by
          rw [inner_sum]
          refine Finset.sum_pos' (fun k _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
          · rw [inner_smul_right]
            by_cases hk1 : k = s₁.2
            · subst hk1; simp [β₁]
            · obtain ⟨j_k, hjk⟩ := M.fan_support hβ₁_nn hβ₂_nn hcomb_eq k
                (by simp [β₁, hk1, ha₁_pos])
              rw [← hjk]
              by_cases hjk2 : j_k = s₂.2
              · subst hjk2; exact mul_nonneg (hβ₁_nn k) hn_pos.le
              · rw [hn_zero j_k hjk2, mul_zero]
          · rw [inner_smul_right, ← hji]
            exact mul_pos hbi hn_pos
        rw [hcomb_eq] at hlhs_pos
        linarith
      have hjn_ne : j_n ≠ s₂.2 := hj_ne_s2 j_n (nextFin3 s₁.2) hjn hb₁_next
      have hjp_ne : j_p ≠ s₂.2 := hj_ne_s2 j_p (prevFin3 s₁.2) hjp hb₁_prev
      have hne_np1 : nextFin3 s₁.2 ≠ prevFin3 s₁.2 := by
        generalize s₁.2 = z; fin_cases z <;> decide
      have hjn_ne_jp : j_n ≠ j_p := fun h ↦
        hne_np1 (hinj_tri s₁.1 (hjn.symm.trans (h ▸ hjp)))
      have hor_pair :
          (j_n = nextFin3 s₂.2 ∧ j_p = prevFin3 s₂.2) ∨
          (j_n = prevFin3 s₂.2 ∧ j_p = nextFin3 s₂.2) := by
        revert hjn_ne hjp_ne hjn_ne_jp
        generalize s₂.2 = z
        fin_cases z <;> fin_cases j_n <;> fin_cases j_p <;> decide
      have hs₂_or : s₂ = s₁ ∨ s₂ = M.twin s₁ := by
        rcases hor_pair with ⟨hn_eq, hp_eq⟩ | ⟨hn_eq, hp_eq⟩
        · exact Or.inl (M.edge_unique s₂ s₁ (hn_eq ▸ hjn) (hp_eq ▸ hjp))
        · refine Or.inr (M.edge_unique s₂ (M.twin s₁) ?_ ?_)
          · rw [M.twin_src s₁]; exact hp_eq ▸ hjp
          · rw [M.twin_dst s₁]; exact hn_eq ▸ hjn
      have hcanon_self : ∀ e : M.EdgeCanon, M.toEdgeCanon e.1 = e := fun e ↦ by
        apply Subtype.ext; simp [toEdgeCanon, e.2]
      rcases hs₂_or with hs_eq | hs_tw
      · exact congrArg Sum.inr (Subtype.ext hs_eq.symm)
      · have he₂ : e₂ = e₁ := by
          dsimp only [s₁, s₂] at hs_tw
          rw [← hcanon_self e₂, ← hcanon_self e₁, hs_tw, hcanon_twin e₁.1]
        exact congrArg Sum.inr he₂.symm
  have htri_ext : ∀ t₁ t₂ : M.Tri,
      (∀ i : Fin 3, ∃ j : Fin 3, M.triVert t₂ j = M.triVert t₁ i) → t₁ = t₂ := by
    intro t₁ t₂ hsub
    choose f hf using hsub
    have hf_inj : Function.Injective f := fun a b hab ↦
      hinj_tri t₁ ((hf a).symm.trans (hab ▸ hf b))
    have hexp : ∀ a b : Euc 3,
        ⟪a, b⟫ = a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1 + a.ofLp 2 * b.ofLp 2 := fun a b ↦ by
      simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
    have hf01 : f 0 ≠ f 1 := hf_inj.ne (by decide)
    have hf02 : f 0 ≠ f 2 := hf_inj.ne (by decide)
    have hf12 : f 1 ≠ f 2 := hf_inj.ne (by decide)
    have h0 := hf 0; have h1 := hf 1; have h2 := hf 2
    generalize hd0 : f 0 = a0 at hf01 hf02 h0
    generalize hd1 : f 1 = a1 at hf01 hf12 h1
    generalize hd2 : f 2 = a2 at hf02 hf12 h2
    fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;>
      try (exfalso; first | exact hf01 rfl | exact hf02 rfl | exact hf12 rfl)
    · exact (congrArg Prod.fst (M.edge_unique (t₂, 2) (t₁, 2) h0 h1)).symm
    · exfalso
      have hp1 := M.det_pos t₁; have hp2 := M.det_pos t₂
      rw [← h0, ← h1, ← h2] at hp1
      rw [hexp] at hp1 hp2; simp [cross3] at hp1 hp2; linarith
    · exfalso
      have hp1 := M.det_pos t₁; have hp2 := M.det_pos t₂
      rw [← h0, ← h1, ← h2] at hp1
      rw [hexp] at hp1 hp2; simp [cross3] at hp1 hp2; linarith
    · exact (congrArg Prod.fst (M.edge_unique (t₂, 0) (t₁, 2) h0 h1)).symm
    · exact (congrArg Prod.fst (M.edge_unique (t₂, 1) (t₁, 2) h0 h1)).symm
    · exfalso
      have hp1 := M.det_pos t₁; have hp2 := M.det_pos t₂
      rw [← h0, ← h1, ← h2] at hp1
      rw [hexp] at hp1 hp2; simp [cross3] at hp1 hp2; linarith
  exact ⟨hcanon_twin, hcanon_eq_iff, hedge_sum_pos, hsubPos_edge, hpos_inj', hpos_norm', htri_ext⟩

/-- Step B of dyadic subdivision verification: vertex surjectivity, vertex degree `≥ 5`, positive
orientation on all `4` child triangles, and `subTwin` involution/endpoint axioms. -/
theorem subdivide_vert_det_twin (M : SphericalTriMesh) :
    (∀ w : M.Vert ⊕ M.EdgeCanon,
      ∃ (t : M.Tri × (Fin 3 ⊕ Unit)) (i : Fin 3), M.subTriVert t i = w) ∧
    (∀ w : M.Vert ⊕ M.EdgeCanon,
      5 ≤ (Finset.univ.filter
        (fun p : (M.Tri × (Fin 3 ⊕ Unit)) × Fin 3 ↦ M.subTriVert p.1 p.2 = w)).card) ∧
    (∀ t : M.Tri × (Fin 3 ⊕ Unit),
      0 < ⟪cross3 (M.subPos (M.subTriVert t 0)) (M.subPos (M.subTriVert t 1)),
        M.subPos (M.subTriVert t 2)⟫) ∧
    Function.Involutive M.subTwin ∧
    (∀ s : (M.Tri × (Fin 3 ⊕ Unit)) × Fin 3,
      M.subTriVert (M.subTwin s).1 (nextFin3 (M.subTwin s).2) =
        M.subTriVert s.1 (prevFin3 s.2)) ∧
    (∀ s : (M.Tri × (Fin 3 ⊕ Unit)) × Fin 3,
      M.subTriVert (M.subTwin s).1 (prevFin3 (M.subTwin s).2) =
        M.subTriVert s.1 (nextFin3 s.2)) := by
  have ⟨_, _, _, htwin_tri_ne, _⟩ := M.basic_props
  obtain ⟨hcanon_twin, _, hedge_sum_pos, hsubPos_edge, _, _, _⟩ := M.subdivide_canon_and_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `vert_surjective`
    rintro (v | e)
    · obtain ⟨t, c, htc⟩ := M.vert_surjective v
      exact ⟨(t, Sum.inl c), c, by simp [subTriVert, htc]⟩
    · refine ⟨(e.1.1, Sum.inr ()), e.1.2, ?_⟩
      simp [subTriVert, toEdgeCanon, e.2]
  · -- `vert_deg_ge_five`
    rintro (v | e)
    · let emb : M.Tri × Fin 3 ↪ (M.Tri × (Fin 3 ⊕ Unit)) × Fin 3 :=
        ⟨fun p ↦ ((p.1, Sum.inl p.2), p.2), fun p₁ p₂ h ↦ by
          cases p₁; cases p₂; cases h; rfl⟩
      have hsub_deg :
          (Finset.univ.filter (fun p : M.Tri × Fin 3 ↦ M.triVert p.1 p.2 = v)).map emb ⊆
            Finset.univ.filter
              (fun q : (M.Tri × (Fin 3 ⊕ Unit)) × Fin 3 ↦ M.subTriVert q.1 q.2 = Sum.inl v) := by
        intro q hq
        obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
        have hpv := (Finset.mem_filter.mp hp).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        change M.subTriVert (p.1, Sum.inl p.2) p.2 = Sum.inl v
        rw [← hpv]
        simp [subTriVert]
      calc 5 ≤ (Finset.univ.filter (fun p : M.Tri × Fin 3 ↦ M.triVert p.1 p.2 = v)).card :=
            M.vert_deg_ge_five v
        _ = ((Finset.univ.filter (fun p : M.Tri × Fin 3 ↦ M.triVert p.1 p.2 = v)).map emb).card :=
            (Finset.card_map _).symm
        _ ≤ _ := Finset.card_le_card hsub_deg
    · set s := e.1
      set s' := M.twin s
      have htri_ne : s'.1 ≠ s.1 := htwin_tri_ne s
      have he_s : M.toEdgeCanon s = e := Subtype.ext (by simp [toEdgeCanon, s, e.2])
      have he_s' : M.toEdgeCanon s' = e := (hcanon_twin s).trans he_s
      let mk3 : M.Tri × Fin 3 → Fin 3 → (M.Tri × (Fin 3 ⊕ Unit)) × Fin 3
        | (t, a), ⟨0, _⟩ => ((t, Sum.inr ()), a)
        | (t, a), ⟨1, _⟩ => ((t, Sum.inl (nextFin3 a)), nextFin3 (nextFin3 a))
        | (t, a), ⟨2, _⟩ => ((t, Sum.inl (prevFin3 a)), prevFin3 (prevFin3 a))
      let emb6 : Bool × Fin 3 ↪ (M.Tri × (Fin 3 ⊕ Unit)) × Fin 3 :=
        ⟨fun b ↦ if b.1 then mk3 s b.2 else mk3 s' b.2, by
          rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ h
          have hfst_mk3 : ∀ (u : M.Tri × Fin 3) (i : Fin 3), (mk3 u i).1.1 = u.1 := by
            rintro ⟨_, _⟩ ⟨_ | _ | _ | n, hn⟩ <;> try rfl
            omega
          have hb_eq : b₁ = b₂ := by
            cases b₁ <;> cases b₂ <;> try rfl
            · exfalso
              have h1 := congrArg (fun q ↦ q.1.1) h
              simp only [Bool.false_eq_true, ↓reduceIte, hfst_mk3] at h1
              exact htri_ne h1
            · exfalso
              have h1 := congrArg (fun q ↦ q.1.1) h
              simp only [Bool.false_eq_true, ↓reduceIte, hfst_mk3] at h1
              exact htri_ne h1.symm
          subst hb_eq
          have hi_inj : ∀ u : M.Tri × Fin 3, Function.Injective (mk3 u) := by
            rintro ⟨t, a⟩ i j hij
            rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) i with rfl | rfl | rfl <;>
              rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) j with rfl | rfl | rfl
            · rfl
            · exact absurd (congrArg (fun q ↦ q.1.2) hij) (by dsimp [mk3]; intro hc; nomatch hc)
            · exact absurd (congrArg (fun q ↦ q.1.2) hij) (by dsimp [mk3]; intro hc; nomatch hc)
            · exact absurd (congrArg (fun q ↦ q.1.2) hij) (by dsimp [mk3]; intro hc; nomatch hc)
            · rfl
            · have htag := Sum.inl.inj (congrArg (fun q ↦ q.1.2) hij)
              exact (((by decide : ∀ x : Fin 3, nextFin3 x ≠ prevFin3 x) a) htag).elim
            · exact absurd (congrArg (fun q ↦ q.1.2) hij) (by dsimp [mk3]; intro hc; nomatch hc)
            · have htag := Sum.inl.inj (congrArg (fun q ↦ q.1.2) hij)
              exact (((by decide : ∀ x : Fin 3, prevFin3 x ≠ nextFin3 x) a) htag).elim
            · rfl
          cases b₁
          · exact Prod.ext rfl (hi_inj s' h)
          · exact Prod.ext rfl (hi_inj s h)⟩
      have hhit : ∀ (u : M.Tri × Fin 3) (hu : M.toEdgeCanon u = e) (i : Fin 3),
          M.subTriVert (mk3 u i).1 (mk3 u i).2 = Sum.inr e := by
        rintro ⟨t, a⟩ hu i
        fin_cases a <;> fin_cases i <;> dsimp at hu ⊢ <;>
          simp [mk3, subTriVert, nextFin3, prevFin3, hu]
      have hsub6 : (Finset.univ : Finset (Bool × Fin 3)).map emb6 ⊆
          Finset.univ.filter
            (fun q : (M.Tri × (Fin 3 ⊕ Unit)) × Fin 3 ↦ M.subTriVert q.1 q.2 = Sum.inr e) := by
        intro q hq
        obtain ⟨⟨b, i⟩, _, rfl⟩ := Finset.mem_map.mp hq
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        cases b
        · exact hhit s' he_s' i
        · exact hhit s he_s i
      have hcard6 : ((Finset.univ : Finset (Bool × Fin 3)).map emb6).card = 6 := by
        rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
          Fintype.card_fin]
      linarith [Finset.card_le_card hsub6]
  · -- `det_pos` on all 4 child triangles `(t, ch)`:
    rintro ⟨t, c | ⟨⟩⟩
    · set p0 := M.pos (M.triVert t 0)
      set p1 := M.pos (M.triVert t 1)
      set p2 := M.pos (M.triVert t 2)
      set a0 := (‖p1 + p2‖)⁻¹
      set a1 := (‖p2 + p0‖)⁻¹
      set a2 := (‖p0 + p1‖)⁻¹
      have ha0 : 0 < a0 :=
        inv_pos.mpr (by simpa [nextFin3, prevFin3, p1, p2] using hedge_sum_pos (t, 0))
      have ha1 : 0 < a1 :=
        inv_pos.mpr (by simpa [nextFin3, prevFin3, p2, p0] using hedge_sum_pos (t, 1))
      have ha2 : 0 < a2 :=
        inv_pos.mpr (by simpa [nextFin3, prevFin3, p0, p1] using hedge_sum_pos (t, 2))
      have hd_t : 0 < ⟪cross3 p0 p1, p2⟫ := M.det_pos t
      have hm0 : M.subPos (Sum.inr (M.toEdgeCanon (t, 0))) = a0 • (p1 + p2) := by
        rw [hsubPos_edge (t, 0)]; simp [unitMidpoint, nextFin3, prevFin3, p1, p2, a0]
      have hm1 : M.subPos (Sum.inr (M.toEdgeCanon (t, 1))) = a1 • (p2 + p0) := by
        rw [hsubPos_edge (t, 1)]; simp [unitMidpoint, nextFin3, prevFin3, p2, p0, a1]
      have hm2 : M.subPos (Sum.inr (M.toEdgeCanon (t, 2))) = a2 • (p0 + p1) := by
        rw [hsubPos_edge (t, 2)]; simp [unitMidpoint, nextFin3, prevFin3, p0, p1, a2]
      have hexp : ∀ u v : Euc 3,
          ⟪u, v⟫ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 + u.ofLp 2 * v.ofLp 2 :=
        fun u v ↦ by
          simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
      fin_cases c
      · dsimp [subTriVert, nextFin3, prevFin3]
        rw [hm2, hm1]; dsimp [subPos]
        have hid : ⟪cross3 p0 (a2 • (p0 + p1)), a1 • (p2 + p0)⟫ =
            a2 * a1 * ⟪cross3 p0 p1, p2⟫ := by
          rw [hexp, hexp]; simp [cross3]; ring
        rw [hid]; positivity
      · dsimp [subTriVert, nextFin3, prevFin3]
        rw [hm2, hm0]; dsimp [subPos]
        have hid : ⟪cross3 (a2 • (p0 + p1)) p1, a0 • (p1 + p2)⟫ =
            a2 * a0 * ⟪cross3 p0 p1, p2⟫ := by
          rw [hexp, hexp]; simp [cross3]; ring
        rw [hid]; positivity
      · dsimp [subTriVert, nextFin3, prevFin3]
        rw [hm1, hm0]; dsimp [subPos]
        have hid : ⟪cross3 (a1 • (p2 + p0)) (a0 • (p1 + p2)), p2⟫ =
            a1 * a0 * ⟪cross3 p0 p1, p2⟫ := by
          rw [hexp, hexp]; simp [cross3]; ring
        rw [hid]; positivity
    · set p0 := M.pos (M.triVert t 0)
      set p1 := M.pos (M.triVert t 1)
      set p2 := M.pos (M.triVert t 2)
      set a0 := (‖p1 + p2‖)⁻¹
      set a1 := (‖p2 + p0‖)⁻¹
      set a2 := (‖p0 + p1‖)⁻¹
      have ha0 : 0 < a0 :=
        inv_pos.mpr (by simpa [nextFin3, prevFin3, p1, p2] using hedge_sum_pos (t, 0))
      have ha1 : 0 < a1 :=
        inv_pos.mpr (by simpa [nextFin3, prevFin3, p2, p0] using hedge_sum_pos (t, 1))
      have ha2 : 0 < a2 :=
        inv_pos.mpr (by simpa [nextFin3, prevFin3, p0, p1] using hedge_sum_pos (t, 2))
      have hd_t : 0 < ⟪cross3 p0 p1, p2⟫ := M.det_pos t
      have hm0 : M.subPos (Sum.inr (M.toEdgeCanon (t, 0))) = a0 • (p1 + p2) := by
        rw [hsubPos_edge (t, 0)]; simp [unitMidpoint, nextFin3, prevFin3, p1, p2, a0]
      have hm1 : M.subPos (Sum.inr (M.toEdgeCanon (t, 1))) = a1 • (p2 + p0) := by
        rw [hsubPos_edge (t, 1)]; simp [unitMidpoint, nextFin3, prevFin3, p2, p0, a1]
      have hm2 : M.subPos (Sum.inr (M.toEdgeCanon (t, 2))) = a2 • (p0 + p1) := by
        rw [hsubPos_edge (t, 2)]; simp [unitMidpoint, nextFin3, prevFin3, p0, p1, a2]
      have hexp : ∀ u v : Euc 3,
          ⟪u, v⟫ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 + u.ofLp 2 * v.ofLp 2 :=
        fun u v ↦ by
          simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
      dsimp [subTriVert]
      rw [hm0, hm1, hm2]
      have hid : ⟪cross3 (a0 • (p1 + p2)) (a1 • (p2 + p0)), a2 • (p0 + p1)⟫ =
          2 * a0 * a1 * a2 * ⟪cross3 p0 p1, p2⟫ := by
        rw [hexp, hexp]; simp [cross3]; ring
      rw [hid]; positivity
  · -- `twin_involutive`
    have hinv_prev : ∀ (t : M.Tri) (k : Fin 3),
        M.subTwin (((M.twin (t, k)).1, Sum.inl (prevFin3 (M.twin (t, k)).2)),
          (M.twin (t, k)).2) = ((t, Sum.inl (nextFin3 k)), k) := fun t k ↦ by
      have hinv := M.twin_involutive (t, k)
      generalize h2 : (M.twin (t, k)).2 = s'
      have h1 : M.twin ((M.twin (t, k)).1, s') = (t, k) := by rw [← h2, Prod.eta, hinv]
      fin_cases k <;> fin_cases s' <;> dsimp at h2 h1 ⊢ <;>
        simp [subTwin, nextFin3, prevFin3, h1]
    have hinv_next : ∀ (t : M.Tri) (k : Fin 3),
        M.subTwin (((M.twin (t, k)).1, Sum.inl (nextFin3 (M.twin (t, k)).2)),
          (M.twin (t, k)).2) = ((t, Sum.inl (prevFin3 k)), k) := fun t k ↦ by
      have hinv := M.twin_involutive (t, k)
      generalize h2 : (M.twin (t, k)).2 = s'
      have h1 : M.twin ((M.twin (t, k)).1, s') = (t, k) := by rw [← h2, Prod.eta, hinv]
      fin_cases k <;> fin_cases s' <;> dsimp at h2 h1 ⊢ <;>
        simp [subTwin, nextFin3, prevFin3, h1]
    rintro ⟨⟨t, c | ⟨⟩⟩, s⟩
    · fin_cases c <;> fin_cases s <;> dsimp [subTwin, nextFin3, prevFin3] <;>
        first | exact hinv_prev t _ | exact hinv_next t _
    · fin_cases s <;> rfl
  · -- `twin_src`
    have hsrc_prev : ∀ (t : M.Tri) (k : Fin 3),
        M.subTriVert ((M.twin (t, k)).1, Sum.inl (prevFin3 (M.twin (t, k)).2))
          (nextFin3 (M.twin (t, k)).2) = Sum.inr (M.toEdgeCanon (t, k)) := fun t k ↦ by
      have htw := hcanon_twin (t, k)
      generalize hs' : (M.twin (t, k)).2 = s'
      have htw' : M.toEdgeCanon ((M.twin (t, k)).1, s') = M.toEdgeCanon (t, k) := by
        rw [← hs', Prod.eta, htw]
      fin_cases s' <;> dsimp at hs' htw' ⊢ <;>
        simp [subTriVert, nextFin3, prevFin3, htw']
    have hsrc_next : ∀ (t : M.Tri) (k : Fin 3),
        M.subTriVert ((M.twin (t, k)).1, Sum.inl (nextFin3 (M.twin (t, k)).2))
          (nextFin3 (M.twin (t, k)).2) = Sum.inl (M.triVert t (prevFin3 k)) := fun t k ↦ by
      have hsrc := M.twin_src (t, k)
      simp only [subTriVert, ↓reduceIte]
      exact congrArg Sum.inl hsrc
    rintro ⟨⟨t, c | ⟨⟩⟩, s⟩
    · fin_cases c <;> fin_cases s <;> dsimp [subTwin, subTriVert, nextFin3, prevFin3] <;>
        first | exact hsrc_prev t _ | exact hsrc_next t _
    · fin_cases s <;> rfl
  · -- `twin_dst`
    have hdst_prev : ∀ (t : M.Tri) (k : Fin 3),
        M.subTriVert ((M.twin (t, k)).1, Sum.inl (prevFin3 (M.twin (t, k)).2))
          (prevFin3 (M.twin (t, k)).2) = Sum.inl (M.triVert t (nextFin3 k)) := fun t k ↦ by
      have hdst := M.twin_dst (t, k)
      simp only [subTriVert, ↓reduceIte]
      exact congrArg Sum.inl hdst
    have hdst_next : ∀ (t : M.Tri) (k : Fin 3),
        M.subTriVert ((M.twin (t, k)).1, Sum.inl (nextFin3 (M.twin (t, k)).2))
          (prevFin3 (M.twin (t, k)).2) = Sum.inr (M.toEdgeCanon (t, k)) := fun t k ↦ by
      have htw := hcanon_twin (t, k)
      generalize hs' : (M.twin (t, k)).2 = s'
      have htw' : M.toEdgeCanon ((M.twin (t, k)).1, s') = M.toEdgeCanon (t, k) := by
        rw [← hs', Prod.eta, htw]
      fin_cases s' <;> dsimp at hs' htw' ⊢ <;>
        simp [subTriVert, nextFin3, prevFin3, htw']
    rintro ⟨⟨t, c | ⟨⟩⟩, s⟩
    · fin_cases c <;> fin_cases s <;> dsimp [subTwin, subTriVert, nextFin3, prevFin3] <;>
        first | exact hdst_prev t _ | exact hdst_next t _
    · fin_cases s <;> rfl

/-- Step C of dyadic subdivision verification: directed half-edge uniqueness (`edge_unique`) on
`subdivide M`, proved structurally via endpoint `Sum.inl` / `Sum.inr` classification. -/
theorem subdivide_edge_unique (M : SphericalTriMesh) :
    ∀ s₁ s₂ : (M.Tri × (Fin 3 ⊕ Unit)) × Fin 3,
      M.subTriVert s₁.1 (nextFin3 s₁.2) = M.subTriVert s₂.1 (nextFin3 s₂.2) →
      M.subTriVert s₁.1 (prevFin3 s₁.2) = M.subTriVert s₂.1 (prevFin3 s₂.2) →
      s₁ = s₂ := by
  have ⟨hinj_tri, _, _, htwin_tri_ne, _⟩ := M.basic_props
  obtain ⟨_, hcanon_eq_iff, _, _, _, _, htri_ext⟩ := M.subdivide_canon_and_pos
  rintro ⟨⟨t₁, ch₁⟩, s₁⟩ ⟨⟨t₂, ch₂⟩, s₂⟩ hsrc hdst
  have hinl_iff : ∀ (t : M.Tri) (ch : Fin 3 ⊕ Unit) (j : Fin 3) (v : M.Vert),
      M.subTriVert (t, ch) j = Sum.inl v ↔ ch = Sum.inl j ∧ M.triVert t j = v := by
    rintro t (c | ⟨⟩) j v
    · by_cases hjc : j = c
      · subst hjc
        simp only [subTriVert, ↓reduceIte, Sum.inl.injEq, true_and]
      · have hcj : c ≠ j := Ne.symm hjc
        simp only [subTriVert, hjc, ↓reduceIte, Sum.inl.injEq, hcj, false_and, iff_false]
        split_ifs <;> intro h <;> nomatch h
    · dsimp [subTriVert]; constructor <;> rintro h
      · nomatch h
      · nomatch h.1
  have hcanon_inj_tri : ∀ (t : M.Tri) {a b : Fin 3},
      M.toEdgeCanon (t, a) = M.toEdgeCanon (t, b) → a = b := by
    intro t a b hab
    rcases (hcanon_eq_iff (t, a) (t, b)).mp hab with heq | htw
    · exact (Prod.mk.inj heq).2
    · exact (htwin_tri_ne (t, b) (congrArg Prod.fst htw).symm).elim
  have htwo_edges_tri : ∀ {a₁ b₁ a₂ b₂ : Fin 3}, a₁ ≠ b₁ →
      M.toEdgeCanon (t₁, a₁) = M.toEdgeCanon (t₂, a₂) →
      M.toEdgeCanon (t₁, b₁) = M.toEdgeCanon (t₂, b₂) → t₁ = t₂ := by
    intro a₁ b₁ a₂ b₂ hab he1 he2
    refine htri_ext t₁ t₂ fun i ↦ ?_
    have hend : ∀ {x y : Fin 3}, M.toEdgeCanon (t₁, x) = M.toEdgeCanon (t₂, y) →
        (∃ j, M.triVert t₂ j = M.triVert t₁ (nextFin3 x)) ∧
        (∃ j, M.triVert t₂ j = M.triVert t₁ (prevFin3 x)) := by
      intro x y hxy
      rcases (hcanon_eq_iff (t₁, x) (t₂, y)).mp hxy with heq | htw
      · cases heq; exact ⟨⟨nextFin3 x, rfl⟩, ⟨prevFin3 x, rfl⟩⟩
      · have hs := M.twin_src (t₂, y)
        have hd := M.twin_dst (t₂, y)
        rw [← htw] at hs hd
        exact ⟨⟨prevFin3 y, hs.symm⟩, ⟨nextFin3 y, hd.symm⟩⟩
    obtain ⟨h1n, h1p⟩ := hend he1
    obtain ⟨h2n, h2p⟩ := hend he2
    revert hab h1n h1p h2n h2p
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases i <;>
      intro hab h1n h1p h2n h2p <;> try exact (hab rfl).elim
    all_goals
      dsimp [nextFin3, prevFin3] at h1n h1p h2n h2p
      first | exact h1n | exact h1p | exact h2n | exact h2p
  cases hu : M.subTriVert (t₁, ch₁) (nextFin3 s₁) with
  | inl v =>
    obtain ⟨hch₁, hv₁⟩ := (hinl_iff t₁ ch₁ (nextFin3 s₁) v).mp hu
    obtain ⟨hch₂, hv₂⟩ := (hinl_iff t₂ ch₂ (nextFin3 s₂) v).mp (hsrc.symm.trans hu)
    subst hch₁; subst hch₂
    have he_dst₁ : ∀ (t : M.Tri) (s : Fin 3),
        M.subTriVert (t, Sum.inl (nextFin3 s)) (prevFin3 s) = Sum.inr (M.toEdgeCanon (t, s)) :=
      fun t s ↦ by fin_cases s <;> rfl
    rw [he_dst₁, he_dst₁] at hdst
    injection hdst with he
    rcases (hcanon_eq_iff (t₁, s₁) (t₂, s₂)).mp he with hp | htw
    · cases hp; rfl
    · exfalso
      have hs := M.twin_src (t₂, s₂)
      rw [← htw] at hs; dsimp at hs
      have hidx : nextFin3 s₂ = prevFin3 s₂ := hinj_tri t₂ (hv₂.trans (hv₁.symm.trans hs))
      revert hidx; fin_cases s₂ <;> decide
  | inr e_a =>
    cases hw : M.subTriVert (t₁, ch₁) (prevFin3 s₁) with
    | inl w =>
      obtain ⟨hch₁, hw₁⟩ := (hinl_iff t₁ ch₁ (prevFin3 s₁) w).mp hw
      obtain ⟨hch₂, hw₂⟩ := (hinl_iff t₂ ch₂ (prevFin3 s₂) w).mp (hdst.symm.trans hw)
      subst hch₁; subst hch₂
      have he_src₁ : ∀ (t : M.Tri) (s : Fin 3),
          M.subTriVert (t, Sum.inl (prevFin3 s)) (nextFin3 s) = Sum.inr (M.toEdgeCanon (t, s)) :=
        fun t s ↦ by fin_cases s <;> rfl
      have hsrc' := hsrc
      rw [he_src₁, he_src₁] at hsrc'
      injection hsrc' with he
      rcases (hcanon_eq_iff (t₁, s₁) (t₂, s₂)).mp he with hp | htw
      · cases hp; rfl
      · exfalso
        have hd := M.twin_dst (t₂, s₂)
        rw [← htw] at hd; dsimp at hd
        have hidx : prevFin3 s₂ = nextFin3 s₂ := hinj_tri t₂ (hw₂.trans (hw₁.symm.trans hd))
        revert hidx; fin_cases s₂ <;> decide
    | inr e_b =>
      -- Neither endpoint is `Sum.inl`, so `ch₁ ∈ {Sum.inl s₁, Sum.inr ()}` and
      -- `ch₂ ∈ {Sum.inl s₂, Sum.inr ()}`!
      have hch₁_cases : ch₁ = Sum.inl s₁ ∨ ch₁ = Sum.inr () := by
        rcases ch₁ with c₁ | ⟨⟩
        · refine Or.inl ?_
          have h1 : c₁ ≠ nextFin3 s₁ := fun hc ↦ by
            rw [hc] at hu; simp [subTriVert] at hu
          have h2 : c₁ ≠ prevFin3 s₁ := fun hc ↦ by
            rw [hc] at hw; simp [subTriVert] at hw
          revert h1 h2; fin_cases c₁ <;> fin_cases s₁ <;> decide
        · exact Or.inr rfl
      have hch₂_cases : ch₂ = Sum.inl s₂ ∨ ch₂ = Sum.inr () := by
        have hu₂ : M.subTriVert (t₂, ch₂) (nextFin3 s₂) = Sum.inr e_a := hsrc.symm.trans hu
        have hw₂ : M.subTriVert (t₂, ch₂) (prevFin3 s₂) = Sum.inr e_b := hdst.symm.trans hw
        rcases ch₂ with c₂ | ⟨⟩
        · refine Or.inl ?_
          have h1 : c₂ ≠ nextFin3 s₂ := fun hc ↦ by
            rw [hc] at hu₂; simp [subTriVert] at hu₂
          have h2 : c₂ ≠ prevFin3 s₂ := fun hc ↦ by
            rw [hc] at hw₂; simp [subTriVert] at hw₂
          revert h1 h2; fin_cases c₂ <;> fin_cases s₂ <;> decide
        · exact Or.inr rfl
      have hpair_inl : ∀ (t : M.Tri) (s : Fin 3),
          M.subTriVert (t, Sum.inl s) (nextFin3 s) = Sum.inr (M.toEdgeCanon (t, prevFin3 s)) ∧
          M.subTriVert (t, Sum.inl s) (prevFin3 s) = Sum.inr (M.toEdgeCanon (t, nextFin3 s)) :=
        fun t s ↦ by fin_cases s <;> exact ⟨rfl, rfl⟩
      rcases hch₁_cases with rfl | rfl <;> rcases hch₂_cases with rfl | rfl
      · rw [(hpair_inl t₁ s₁).1, (hpair_inl t₂ s₂).1] at hsrc
        rw [(hpair_inl t₁ s₁).2, (hpair_inl t₂ s₂).2] at hdst
        injection hsrc with he1; injection hdst with he2
        have ht : t₁ = t₂ := htwo_edges_tri (by fin_cases s₁ <;> decide) he1 he2
        subst ht
        have hp : prevFin3 s₁ = prevFin3 s₂ := hcanon_inj_tri t₁ he1
        have hs_eq : s₁ = s₂ := by revert hp; fin_cases s₁ <;> fin_cases s₂ <;> decide
        subst hs_eq; rfl
      · exfalso
        rw [(hpair_inl t₁ s₁).1] at hsrc; rw [(hpair_inl t₁ s₁).2] at hdst
        dsimp [subTriVert] at hsrc hdst
        injection hsrc with he1; injection hdst with he2
        have ht : t₁ = t₂ := htwo_edges_tri (by fin_cases s₁ <;> decide) he1 he2
        subst ht
        have h1 := hcanon_inj_tri t₁ he1
        have h2 := hcanon_inj_tri t₁ he2
        revert h1 h2; fin_cases s₁ <;> fin_cases s₂ <;> decide
      · exfalso
        rw [(hpair_inl t₂ s₂).1] at hsrc; rw [(hpair_inl t₂ s₂).2] at hdst
        dsimp [subTriVert] at hsrc hdst
        injection hsrc with he1; injection hdst with he2
        have ht : t₁ = t₂ := htwo_edges_tri (by fin_cases s₁ <;> decide) he1 he2
        subst ht
        have h1 := hcanon_inj_tri t₁ he1
        have h2 := hcanon_inj_tri t₁ he2
        revert h1 h2; fin_cases s₁ <;> fin_cases s₂ <;> decide
      · dsimp [subTriVert] at hsrc hdst
        injection hsrc with he1; injection hdst with he2
        have ht : t₁ = t₂ := htwo_edges_tri (by fin_cases s₁ <;> decide) he1 he2
        subst ht
        have hn : nextFin3 s₁ = nextFin3 s₂ := hcanon_inj_tri t₁ he1
        have hs_eq : s₁ = s₂ := by revert hn; fin_cases s₁ <;> fin_cases s₂ <;> decide
        subst hs_eq; rfl

/-- Step D1 of dyadic subdivision verification: radial `cone_cover` on `subdivide M`. -/
theorem subdivide_cone_cover (M : SphericalTriMesh) :
    ∀ x : Euc 3, ∃ (t : M.Tri × (Fin 3 ⊕ Unit)) (α : Fin 3 → ℝ),
      (∀ i, 0 ≤ α i) ∧ x = ∑ i : Fin 3, α i • M.subPos (M.subTriVert t i) := by
    obtain ⟨_, _, hedge_sum_pos, hsubPos_edge, _, _, _⟩ := M.subdivide_canon_and_pos
    intro x
    obtain ⟨t, α, hα, rfl⟩ := M.cone_cover x
    set p0 := M.pos (M.triVert t 0)
    set p1 := M.pos (M.triVert t 1)
    set p2 := M.pos (M.triVert t 2)
    set c0 := ‖p1 + p2‖
    set c1 := ‖p2 + p0‖
    set c2 := ‖p0 + p1‖
    have hc0 : 0 < c0 := by simpa [nextFin3, prevFin3, p1, p2, c0] using hedge_sum_pos (t, 0)
    have hc1 : 0 < c1 := by simpa [nextFin3, prevFin3, p2, p0, c1] using hedge_sum_pos (t, 1)
    have hc2 : 0 < c2 := by simpa [nextFin3, prevFin3, p0, p1, c2] using hedge_sum_pos (t, 2)
    have hm0 : c0 • M.subPos (Sum.inr (M.toEdgeCanon (t, 0))) = p1 + p2 := by
      rw [hsubPos_edge (t, 0)]
      dsimp [unitMidpoint, nextFin3, prevFin3]
      change c0 • (c0⁻¹ • (p1 + p2)) = p1 + p2
      rw [smul_smul, mul_inv_cancel₀ hc0.ne', one_smul]
    have hm1 : c1 • M.subPos (Sum.inr (M.toEdgeCanon (t, 1))) = p2 + p0 := by
      rw [hsubPos_edge (t, 1)]
      dsimp [unitMidpoint, nextFin3, prevFin3]
      change c1 • (c1⁻¹ • (p2 + p0)) = p2 + p0
      rw [smul_smul, mul_inv_cancel₀ hc1.ne', one_smul]
    have hm2 : c2 • M.subPos (Sum.inr (M.toEdgeCanon (t, 2))) = p0 + p1 := by
      rw [hsubPos_edge (t, 2)]
      dsimp [unitMidpoint, nextFin3, prevFin3]
      change c2 • (c2⁻¹ • (p0 + p1)) = p0 + p1
      rw [smul_smul, mul_inv_cancel₀ hc2.ne', one_smul]
    by_cases h0 : α 1 + α 2 ≤ α 0
    · refine ⟨(t, Sum.inl 0),
        (fun | ⟨0, _⟩ => α 0 - α 1 - α 2 | ⟨1, _⟩ => α 1 * c2 | ⟨2, _⟩ => α 2 * c1),
        fun i ↦ ?_, ?_⟩
      · fin_cases i <;> dsimp
        · linarith [h0]
        · exact mul_nonneg (hα 1) hc2.le
        · exact mul_nonneg (hα 2) hc1.le
      · rw [Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [subTriVert, nextFin3, prevFin3, Fin.isValue, Fin.reduceEq, ↓reduceIte]
        rw [show M.subPos (Sum.inl (M.triVert t 0)) = p0 from rfl, mul_smul, mul_smul, hm2, hm1]
        dsimp [p0, p1, p2]; module
    · by_cases h1 : α 2 + α 0 ≤ α 1
      · refine ⟨(t, Sum.inl 1),
          (fun | ⟨0, _⟩ => α 0 * c2 | ⟨1, _⟩ => α 1 - α 2 - α 0 | ⟨2, _⟩ => α 2 * c0),
          fun i ↦ ?_, ?_⟩
        · fin_cases i <;> dsimp
          · exact mul_nonneg (hα 0) hc2.le
          · linarith [h1]
          · exact mul_nonneg (hα 2) hc0.le
        · rw [Fin.sum_univ_three, Fin.sum_univ_three]
          simp only [subTriVert, nextFin3, prevFin3, Fin.isValue, Fin.reduceEq, ↓reduceIte]
          rw [show M.subPos (Sum.inl (M.triVert t 1)) = p1 from rfl, mul_smul, mul_smul, hm2, hm0]
          dsimp [p0, p1, p2]; module
      · by_cases h2 : α 0 + α 1 ≤ α 2
        · refine ⟨(t, Sum.inl 2),
            (fun | ⟨0, _⟩ => α 0 * c1 | ⟨1, _⟩ => α 1 * c0 | ⟨2, _⟩ => α 2 - α 0 - α 1),
            fun i ↦ ?_, ?_⟩
          · fin_cases i <;> dsimp
            · exact mul_nonneg (hα 0) hc1.le
            · exact mul_nonneg (hα 1) hc0.le
            · linarith [h2]
          · rw [Fin.sum_univ_three, Fin.sum_univ_three]
            simp only [subTriVert, nextFin3, prevFin3, Fin.isValue, Fin.reduceEq, ↓reduceIte]
            rw [show M.subPos (Sum.inl (M.triVert t 2)) = p2 from rfl,
              mul_smul, mul_smul, hm1, hm0]
            dsimp [p0, p1, p2]; module
        · refine ⟨(t, Sum.inr ()),
            (fun
              | ⟨0, _⟩ => ((α 1 + α 2 - α 0) / 2) * c0
              | ⟨1, _⟩ => ((α 2 + α 0 - α 1) / 2) * c1
              | ⟨2, _⟩ => ((α 0 + α 1 - α 2) / 2) * c2), fun i ↦ ?_, ?_⟩
          · fin_cases i <;> dsimp
            · exact mul_nonneg (by linarith) hc0.le
            · exact mul_nonneg (by linarith) hc1.le
            · exact mul_nonneg (by linarith) hc2.le
          · rw [Fin.sum_univ_three, Fin.sum_univ_three]
            dsimp only [subTriVert]
            rw [mul_smul, mul_smul, mul_smul, hm0, hm1, hm2]
            dsimp [p0, p1, p2]; module

/-- Step D2 of dyadic subdivision verification: `fan_support` on `subdivide M`. -/
theorem subdivide_fan_support (M : SphericalTriMesh) :
    ∀ {t t' : M.Tri × (Fin 3 ⊕ Unit)} {α β : Fin 3 → ℝ},
      (∀ i, 0 ≤ α i) → (∀ j, 0 ≤ β j) →
      (∑ i : Fin 3, α i • M.subPos (M.subTriVert t i)) =
        (∑ j : Fin 3, β j • M.subPos (M.subTriVert t' j)) →
      ∀ i : Fin 3, 0 < α i → ∃ j : Fin 3, M.subTriVert t' j = M.subTriVert t i := by
    have ⟨hinj_tri, hcyc, _, _, _⟩ := M.basic_props
    obtain ⟨_, hcanon_eq_iff, hedge_sum_pos, hsubPos_edge, _, _, _⟩ := M.subdivide_canon_and_pos
    rintro ⟨t₁, ch₁⟩ ⟨t₂, ch₂⟩ α β hα hβ heq i hi_pos
    have hpos_inl : ∀ v : M.Vert, M.subPos (Sum.inl v) = M.pos v := fun _ ↦ rfl
    let mkGammaPure : (Fin 3 → ℝ) → (Fin 3 ⊕ Unit) → (Fin 3 → ℝ) → Fin 3 → ℝ
      | b, Sum.inl ⟨0, _⟩, ξ, ⟨0, _⟩ => ξ 0 + ξ 1 * b 2 + ξ 2 * b 1
      | b, Sum.inl ⟨0, _⟩, ξ, ⟨1, _⟩ => ξ 1 * b 2
      | b, Sum.inl ⟨0, _⟩, ξ, ⟨2, _⟩ => ξ 2 * b 1
      | b, Sum.inl ⟨1, _⟩, ξ, ⟨0, _⟩ => ξ 0 * b 2
      | b, Sum.inl ⟨1, _⟩, ξ, ⟨1, _⟩ => ξ 1 + ξ 2 * b 0 + ξ 0 * b 2
      | b, Sum.inl ⟨1, _⟩, ξ, ⟨2, _⟩ => ξ 2 * b 0
      | b, Sum.inl ⟨2, _⟩, ξ, ⟨0, _⟩ => ξ 0 * b 1
      | b, Sum.inl ⟨2, _⟩, ξ, ⟨1, _⟩ => ξ 1 * b 0
      | b, Sum.inl ⟨2, _⟩, ξ, ⟨2, _⟩ => ξ 2 + ξ 0 * b 1 + ξ 1 * b 0
      | b, Sum.inr (), ξ, ⟨0, _⟩ => ξ 1 * b 1 + ξ 2 * b 2
      | b, Sum.inr (), ξ, ⟨1, _⟩ => ξ 2 * b 2 + ξ 0 * b 0
      | b, Sum.inr (), ξ, ⟨2, _⟩ => ξ 0 * b 0 + ξ 1 * b 1
    have hmk_pure_ineq : ∀ (b : Fin 3 → ℝ) (ch : Fin 3 ⊕ Unit) (ξ : Fin 3 → ℝ),
        (∀ k, 0 < b k) → (∀ k, 0 ≤ ξ k) →
        (∀ k, 0 ≤ mkGammaPure b ch ξ k) ∧
        (∀ c : Fin 3, ch ≠ Sum.inl c → 2 * mkGammaPure b ch ξ c ≤ ∑ k, mkGammaPure b ch ξ k) ∧
        (∀ s : Fin 3, ch = Sum.inl s → ∑ k, mkGammaPure b ch ξ k ≤ 2 * mkGammaPure b ch ξ s) := by
      intro b ch ξ hb hξ
      have hb0 := (hb 0).le; have hb1 := (hb 1).le; have hb2 := (hb 2).le
      have hξ0 := hξ 0; have hξ1 := hξ 1; have hξ2 := hξ 2
      refine ⟨?_, ?_, ?_⟩
      · rcases ch with c | ⟨⟩
        · fin_cases c <;> intro k <;> fin_cases k <;> dsimp [mkGammaPure] <;> positivity
        · intro k; fin_cases k <;> dsimp [mkGammaPure] <;> positivity
      · intro c hne
        rw [Fin.sum_univ_three]
        rcases ch with c' | ⟨⟩
        · fin_cases c' <;> fin_cases c <;> try exact (hne rfl).elim
          all_goals dsimp [mkGammaPure]; nlinarith
        · fin_cases c <;> (dsimp [mkGammaPure]; nlinarith)
      · rintro s rfl
        rw [Fin.sum_univ_three]
        fin_cases s <;> (dsimp [mkGammaPure]; nlinarith)
    let edgeInv : M.Tri → Fin 3 → ℝ := fun t k ↦
      (‖M.pos (M.triVert t (nextFin3 k)) + M.pos (M.triVert t (prevFin3 k))‖)⁻¹
    have hedgeInv_pos : ∀ (t : M.Tri) (k : Fin 3), 0 < edgeInv t k :=
      fun t k ↦ inv_pos.mpr (hedge_sum_pos (t, k))
    have hmk_sum : ∀ (t : M.Tri) (ch : Fin 3 ⊕ Unit) (ξ : Fin 3 → ℝ),
        (∑ k, ξ k • M.subPos (M.subTriVert (t, ch) k)) =
          (∑ k, mkGammaPure (edgeInv t) ch ξ k • M.pos (M.triVert t k)) := by
      intro t ch ξ
      generalize heb : edgeInv t = b
      have hm : ∀ k : Fin 3,
          M.subPos (Sum.inr (M.toEdgeCanon (t, k))) =
            b k • M.pos (M.triVert t (nextFin3 k)) +
              b k • M.pos (M.triVert t (prevFin3 k)) := fun k ↦ by
        rw [← heb, hsubPos_edge (t, k)]; simp [unitMidpoint, edgeInv, smul_add]
      have hm0 := hm 0; have hm1 := hm 1; have hm2 := hm 2
      dsimp only [nextFin3, prevFin3] at hm0 hm1 hm2
      rcases ch with c | ⟨⟩
      · rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) c with rfl | rfl | rfl <;>
          · rw [Fin.sum_univ_three, Fin.sum_univ_three]
            simp only [subTriVert, nextFin3, prevFin3, Fin.isValue, Fin.reduceEq, ↓reduceIte,
              mkGammaPure, hpos_inl, hm0, hm1, hm2]
            module
      · rw [Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [subTriVert, mkGammaPure, hm0, hm1, hm2]
        module
    -- Generalize `b1 := edgeInv t₁`, `γ₁`, `γ₂` to plain `Fin 3 → ℝ` functions (zero `WithLp`
    -- norm unfolding inside `hγ_match` or `hmid_case`!):
    generalize hb1_def : edgeInv t₁ = b1
    generalize hb2_def : edgeInv t₂ = b2
    have hb1_pos : ∀ k, 0 < b1 k := hb1_def ▸ hedgeInv_pos t₁
    have hb2_pos : ∀ k, 0 < b2 k := hb2_def ▸ hedgeInv_pos t₂
    have hγ₁_eq : (∑ k, α k • M.subPos (M.subTriVert (t₁, ch₁) k)) =
        (∑ k, mkGammaPure b1 ch₁ α k • M.pos (M.triVert t₁ k)) := by
      rw [← hb1_def]; exact hmk_sum t₁ ch₁ α
    have hγ₂_eq : (∑ k, β k • M.subPos (M.subTriVert (t₂, ch₂) k)) =
        (∑ k, mkGammaPure b2 ch₂ β k • M.pos (M.triVert t₂ k)) := by
      rw [← hb2_def]; exact hmk_sum t₂ ch₂ β
    obtain ⟨hγ₁_nn_raw, _, _⟩ := hmk_pure_ineq b1 ch₁ α hb1_pos hα
    obtain ⟨hγ₂_nn_raw, hle_half_2, hge_half_2⟩ := hmk_pure_ineq b2 ch₂ β hb2_pos hβ
    generalize hγ₁_def : mkGammaPure b1 ch₁ α = γ₁ at hγ₁_eq hγ₁_nn_raw
    generalize hγ₂_def : mkGammaPure b2 ch₂ β = γ₂ at hγ₂_eq hγ₂_nn_raw hle_half_2 hge_half_2
    have hγ_comb :
        (∑ k, γ₁ k • M.pos (M.triVert t₁ k)) = (∑ k, γ₂ k • M.pos (M.triVert t₂ k)) :=
      hγ₁_eq.symm.trans (heq.trans hγ₂_eq)
    have hγ_match :
        (∀ k₁ k₂ : Fin 3, M.triVert t₁ k₁ = M.triVert t₂ k₂ → γ₁ k₁ = γ₂ k₂) ∧
        (∑ k, γ₁ k) = (∑ k, γ₂ k) := by
      have hmap₁ : ∀ k₁ : Fin 3, 0 < γ₁ k₁ → ∃ k₂ : Fin 3, M.triVert t₂ k₂ = M.triVert t₁ k₁ :=
        M.fan_support hγ₁_nn_raw hγ₂_nn_raw hγ_comb
      have hγ₁_term : ∀ k₁ : Fin 3,
          γ₁ k₁ • M.pos (M.triVert t₁ k₁) =
            ∑ k₂ : Fin 3,
              (if M.triVert t₁ k₁ = M.triVert t₂ k₂ then γ₁ k₁ else 0) •
                M.pos (M.triVert t₂ k₂) := fun k₁ ↦ by
        rcases (hγ₁_nn_raw k₁).eq_or_lt with h0 | hpos
        · have h0' : γ₁ k₁ = 0 := h0.symm; simp [h0']
        · obtain ⟨k₂, hk₂⟩ := hmap₁ k₁ hpos
          rw [Finset.sum_eq_single k₂]
          · simp [hk₂]
          · intro k₂' _ hne
            have hne_v : M.triVert t₁ k₁ ≠ M.triVert t₂ k₂' := fun h ↦
              hne (hinj_tri t₂ (h.symm.trans hk₂.symm))
            simp [hne_v]
          · intro h; exact (h (Finset.mem_univ k₂)).elim
      have hlhs_t₂ :
          (∑ k₁, γ₁ k₁ • M.pos (M.triVert t₁ k₁)) =
            ∑ k₂, (∑ k₁, if M.triVert t₁ k₁ = M.triVert t₂ k₂ then γ₁ k₁ else 0) •
              M.pos (M.triVert t₂ k₂) := by
        simp_rw [hγ₁_term]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
        rw [Finset.sum_smul]
      have hcoeff_eq : ∀ k₂ : Fin 3,
          (∑ k₁, if M.triVert t₁ k₁ = M.triVert t₂ k₂ then γ₁ k₁ else 0) = γ₂ k₂ := fun k₂ ↦ by
        set n := cross3 (M.pos (M.triVert t₂ (nextFin3 k₂)))
          (M.pos (M.triVert t₂ (prevFin3 k₂)))
        have hn_pos : 0 < ⟪n, M.pos (M.triVert t₂ k₂)⟫ := hcyc t₂ k₂
        have hn_zero : ∀ m : Fin 3, m ≠ k₂ → ⟪n, M.pos (M.triVert t₂ m)⟫ = 0 := fun m hm ↦ by
          have hid := cross3_cramer_and_wallJump
            (M.pos (M.triVert t₂ (nextFin3 k₂))) (M.pos (M.triVert t₂ (prevFin3 k₂))) 0 0
          fin_cases k₂ <;> fin_cases m <;> dsimp [nextFin3, prevFin3, n] at hm hid ⊢ <;>
            try exact (hm rfl).elim
          all_goals first | exact hid.1 | exact hid.2.1
        have hlhs_n :
            ⟪n, ∑ m, (∑ k₁, if M.triVert t₁ k₁ = M.triVert t₂ m then γ₁ k₁ else 0) •
              M.pos (M.triVert t₂ m)⟫ =
              (∑ k₁, if M.triVert t₁ k₁ = M.triVert t₂ k₂ then γ₁ k₁ else 0) *
                ⟪n, M.pos (M.triVert t₂ k₂)⟫ := by
          rw [inner_sum]
          simp_rw [inner_smul_right]
          exact Finset.sum_eq_single k₂
            (fun m _ hm ↦ by rw [hn_zero m hm, mul_zero])
            (fun h ↦ (h (Finset.mem_univ k₂)).elim)
        have hrhs_n :
            ⟪n, ∑ m, γ₂ m • M.pos (M.triVert t₂ m)⟫ =
              γ₂ k₂ * ⟪n, M.pos (M.triVert t₂ k₂)⟫ := by
          rw [inner_sum]
          simp_rw [inner_smul_right]
          exact Finset.sum_eq_single k₂
            (fun m _ hm ↦ by rw [hn_zero m hm, mul_zero])
            (fun h ↦ (h (Finset.mem_univ k₂)).elim)
        have hd := hlhs_n.symm.trans
          ((congrArg (fun z ↦ ⟪n, z⟫) (hlhs_t₂.symm.trans hγ_comb)).trans hrhs_n)
        exact mul_right_cancel₀ hn_pos.ne' hd
      refine ⟨fun k₁ k₂ hk ↦ ?_, ?_⟩
      · rw [← hcoeff_eq k₂, Finset.sum_eq_single k₁]
        · simp [hk]
        · intro k₁' _ hne
          have hne_v : M.triVert t₁ k₁' ≠ M.triVert t₂ k₂ := fun h ↦
            hne (hinj_tri t₁ (h.trans hk.symm))
          simp [hne_v]
        · intro h; exact (h (Finset.mem_univ k₁)).elim
      · calc ∑ k₁, γ₁ k₁
            = ∑ k₁, ∑ k₂, if M.triVert t₁ k₁ = M.triVert t₂ k₂ then γ₁ k₁ else 0 := by
              refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
              rcases (hγ₁_nn_raw k₁).eq_or_lt with h0 | hpos
              · have h0' : γ₁ k₁ = 0 := h0.symm; simp [h0']
              · obtain ⟨k₂, hk₂⟩ := hmap₁ k₁ hpos
                rw [Finset.sum_eq_single k₂]
                · simp [hk₂]
                · intro k₂' _ hne
                  have hne_v : M.triVert t₁ k₁ ≠ M.triVert t₂ k₂' := fun h ↦
                    hne (hinj_tri t₂ (h.symm.trans hk₂.symm))
                  simp [hne_v]
                · intro h; exact (h (Finset.mem_univ k₂)).elim
          _ = ∑ k₂, ∑ k₁, if M.triVert t₁ k₁ = M.triVert t₂ k₂ then γ₁ k₁ else 0 :=
              Finset.sum_comm
          _ = ∑ k₂, γ₂ k₂ := Finset.sum_congr rfl fun k₂ _ ↦ hcoeff_eq k₂
    have hmid_case : ∀ (s₁ : Fin 3),
        M.subTriVert (t₁, ch₁) i = Sum.inr (M.toEdgeCanon (t₁, s₁)) →
        0 < γ₁ (nextFin3 s₁) → 0 < γ₁ (prevFin3 s₁) →
        2 * γ₁ s₁ < ∑ k, γ₁ k →
        ∃ j : Fin 3, M.subTriVert (t₂, ch₂) j = Sum.inr (M.toEdgeCanon (t₁, s₁)) := by
      intro s₁ _hw_eq hgn_pos hgp_pos hstrict_s₁
      obtain ⟨j_n, hjn⟩ := M.fan_support hγ₁_nn_raw hγ₂_nn_raw hγ_comb (nextFin3 s₁) hgn_pos
      obtain ⟨j_p, hjp⟩ := M.fan_support hγ₁_nn_raw hγ₂_nn_raw hγ_comb (prevFin3 s₁) hgp_pos
      have hne_np1 : nextFin3 s₁ ≠ prevFin3 s₁ :=
        (by decide : ∀ x : Fin 3, nextFin3 x ≠ prevFin3 x) s₁
      have hj_ne : j_n ≠ j_p := fun h ↦
        hne_np1 (hinj_tri t₁ (hjn.symm.trans (h ▸ hjp)))
      obtain ⟨s₂, hor_s₂⟩ : ∃ s₂ : Fin 3,
          (j_n = nextFin3 s₂ ∧ j_p = prevFin3 s₂) ∨
          (j_n = prevFin3 s₂ ∧ j_p = nextFin3 s₂) :=
        (by decide : ∀ x y : Fin 3, x ≠ y → ∃ s₂ : Fin 3,
          (x = nextFin3 s₂ ∧ y = prevFin3 s₂) ∨ (x = prevFin3 s₂ ∧ y = nextFin3 s₂)) j_n j_p hj_ne
      have he_eq : M.toEdgeCanon (t₂, s₂) = M.toEdgeCanon (t₁, s₁) := by
        rw [hcanon_eq_iff]
        rcases hor_s₂ with ⟨hn, hp⟩ | ⟨hn, hp⟩
        · exact Or.inl (M.edge_unique (t₂, s₂) (t₁, s₁) (hn ▸ hjn) (hp ▸ hjp))
        · refine Or.inr (M.edge_unique (t₂, s₂) (M.twin (t₁, s₁)) ?_ ?_)
          · rw [M.twin_src]; exact hp ▸ hjp
          · rw [M.twin_dst]; exact hn ▸ hjn
      have hch₂_ne : ch₂ ≠ Sum.inl s₂ := by
        intro hch₂
        have hge2 := hge_half_2 s₂ hch₂
        have hjn_pos2 : 0 < γ₂ j_n := (hγ_match.1 (nextFin3 s₁) j_n hjn.symm) ▸ hgn_pos
        have hsum2_pos : 0 < ∑ k, γ₂ k :=
          Finset.sum_pos' (fun k _ ↦ hγ₂_nn_raw k) ⟨j_n, Finset.mem_univ j_n, hjn_pos2⟩
        have hgs₂_pos : 0 < γ₂ s₂ := by linarith
        obtain ⟨k₁, hk₁⟩ := M.fan_support hγ₂_nn_raw hγ₁_nn_raw hγ_comb.symm s₂ hgs₂_pos
        have hs₂_ne_jn : s₂ ≠ j_n := by
          rcases hor_s₂ with ⟨hn, _⟩ | ⟨hn, _⟩
          · subst hn; exact (by decide : ∀ x : Fin 3, x ≠ nextFin3 x) s₂
          · subst hn; exact (by decide : ∀ x : Fin 3, x ≠ prevFin3 x) s₂
        have hs₂_ne_jp : s₂ ≠ j_p := by
          rcases hor_s₂ with ⟨_, hp⟩ | ⟨_, hp⟩
          · subst hp; exact (by decide : ∀ x : Fin 3, x ≠ prevFin3 x) s₂
          · subst hp; exact (by decide : ∀ x : Fin 3, x ≠ nextFin3 x) s₂
        have hk₁_ne_n : k₁ ≠ nextFin3 s₁ := fun h ↦
          hs₂_ne_jn (hinj_tri t₂ (hk₁.symm.trans (h ▸ hjn.symm)))
        have hk₁_ne_p : k₁ ≠ prevFin3 s₁ := fun h ↦
          hs₂_ne_jp (hinj_tri t₂ (hk₁.symm.trans (h ▸ hjp.symm)))
        have hk₁_eq : k₁ = s₁ :=
          (by decide : ∀ a k : Fin 3, k ≠ nextFin3 a → k ≠ prevFin3 a → k = a)
            s₁ k₁ hk₁_ne_n hk₁_ne_p
        rw [hk₁_eq] at hk₁
        have hgs_eq : γ₁ s₁ = γ₂ s₂ := hγ_match.1 s₁ s₂ hk₁
        linarith [hγ_match.2]
      rcases ch₂ with c₂ | ⟨⟩
      · have hc₂_ne : c₂ ≠ s₂ := fun h ↦ hch₂_ne (congrArg Sum.inl h)
        obtain ⟨j, hj_ne_c, hj_idx⟩ :=
          (by decide : ∀ c₂ s₂ : Fin 3, c₂ ≠ s₂ →
            ∃ j : Fin 3, j ≠ c₂ ∧ (if j = nextFin3 c₂ then prevFin3 c₂ else nextFin3 c₂) = s₂)
            c₂ s₂ hc₂_ne
        refine ⟨j, ?_⟩
        simp only [subTriVert, hj_ne_c, ↓reduceIte]
        by_cases hjn' : j = nextFin3 c₂
        · simp only [hjn', ↓reduceIte] at hj_idx ⊢; rw [hj_idx, he_eq]
        · simp only [hjn', ↓reduceIte] at hj_idx ⊢; rw [hj_idx, he_eq]
      · exact ⟨s₂, by dsimp only [subTriVert]; rw [he_eq]⟩
    have hcorner_case : ∀ c₁ : Fin 3,
        ch₁ = Sum.inl c₁ → 0 < γ₁ c₁ → ∑ k, γ₁ k < 2 * γ₁ c₁ →
        ∃ j : Fin 3, M.subTriVert (t₂, ch₂) j = Sum.inl (M.triVert t₁ c₁) := by
      intro c₁ _ hg_pos hstrict
      obtain ⟨c₂, hc₂⟩ := M.fan_support hγ₁_nn_raw hγ₂_nn_raw hγ_comb c₁ hg_pos
      have hch₂_eq : ch₂ = Sum.inl c₂ := by
        by_contra hne
        have hle := hle_half_2 c₂ hne
        have hgc : γ₁ c₁ = γ₂ c₂ := hγ_match.1 c₁ c₂ hc₂.symm
        linarith [hγ_match.2]
      subst hch₂_eq
      exact ⟨c₂, by simp only [subTriVert, ↓reduceIte, hc₂]⟩
    have hb10 := hb1_pos 0; have hb11 := hb1_pos 1; have hb12 := hb1_pos 2
    have hnn00 := mul_nonneg (hα 0) hb10.le
    have hnn01 := mul_nonneg (hα 0) hb11.le
    have hnn02 := mul_nonneg (hα 0) hb12.le
    have hnn10 := mul_nonneg (hα 1) hb10.le
    have hnn11 := mul_nonneg (hα 1) hb11.le
    have hnn12 := mul_nonneg (hα 1) hb12.le
    have hnn20 := mul_nonneg (hα 2) hb10.le
    have hnn21 := mul_nonneg (hα 2) hb11.le
    have hnn22 := mul_nonneg (hα 2) hb12.le
    subst hγ₁_def
    rcases ch₁ with c₁ | ⟨⟩
    · rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) c₁ with rfl | rfl | rfl <;>
        rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) i with rfl | rfl | rfl
      · refine hcorner_case 0 rfl
          (by dsimp [mkGammaPure]; linarith [hi_pos, hnn12, hnn21])
          (by rw [Fin.sum_univ_three]; dsimp [mkGammaPure]; linarith [hi_pos])
      · refine hmid_case 2
          (by simp only [subTriVert, nextFin3, prevFin3, Fin.isValue, Fin.reduceEq, ↓reduceIte])
          (by dsimp [nextFin3, mkGammaPure]; linarith [hα 0, mul_pos hi_pos hb12, hnn21])
          (by dsimp [prevFin3, mkGammaPure]; exact mul_pos hi_pos hb12)
          (by rw [Fin.sum_univ_three]; dsimp [mkGammaPure]; linarith [hα 0, mul_pos hi_pos hb12])
      · refine hmid_case 1
          (by simp only [subTriVert, nextFin3, Fin.isValue, Fin.reduceEq, ↓reduceIte])
          (by dsimp [nextFin3, mkGammaPure]; exact mul_pos hi_pos hb11)
          (by dsimp [prevFin3, mkGammaPure]; linarith [hα 0, hnn12, mul_pos hi_pos hb11])
          (by rw [Fin.sum_univ_three]; dsimp [mkGammaPure]; linarith [hα 0, mul_pos hi_pos hb11])
      · refine hmid_case 2
          (by simp only [subTriVert, nextFin3, Fin.isValue, Fin.reduceEq, ↓reduceIte])
          (by dsimp [nextFin3, mkGammaPure]; exact mul_pos hi_pos hb12)
          (by dsimp [prevFin3, mkGammaPure]; linarith [hα 1, hnn20, mul_pos hi_pos hb12])
          (by rw [Fin.sum_univ_three]; dsimp [mkGammaPure]; linarith [hα 1, mul_pos hi_pos hb12])
      · refine hcorner_case 1 rfl
          (by dsimp [mkGammaPure]; linarith [hi_pos, hnn20, hnn02])
          (by rw [Fin.sum_univ_three]; dsimp [mkGammaPure]; linarith [hi_pos])
      · refine hmid_case 0
          (by simp only [subTriVert, nextFin3, prevFin3, Fin.isValue, Fin.reduceEq, ↓reduceIte])
          (by dsimp [nextFin3, mkGammaPure]; linarith [hα 1, mul_pos hi_pos hb10, hnn02])
          (by dsimp [prevFin3, mkGammaPure]; exact mul_pos hi_pos hb10)
          (by rw [Fin.sum_univ_three]; dsimp [mkGammaPure]; linarith [hα 1, mul_pos hi_pos hb10])
      · refine hmid_case 1
          (by simp only [subTriVert, nextFin3, prevFin3, Fin.isValue, Fin.reduceEq, ↓reduceIte])
          (by dsimp [nextFin3, mkGammaPure]; linarith [hα 2, mul_pos hi_pos hb11, hnn10])
          (by dsimp [prevFin3, mkGammaPure]; exact mul_pos hi_pos hb11)
          (by rw [Fin.sum_univ_three]; dsimp [mkGammaPure]; linarith [hα 2, mul_pos hi_pos hb11])
      · refine hmid_case 0
          (by simp only [subTriVert, nextFin3, Fin.isValue, Fin.reduceEq, ↓reduceIte])
          (by dsimp [nextFin3, mkGammaPure]; exact mul_pos hi_pos hb10)
          (by dsimp [prevFin3, mkGammaPure]; linarith [hα 2, mul_pos hi_pos hb10, hnn01])
          (by rw [Fin.sum_univ_three]; dsimp [mkGammaPure]; linarith [hα 2, mul_pos hi_pos hb10])
      · refine hcorner_case 2 rfl
          (by dsimp [mkGammaPure]; linarith [hi_pos, hnn01, hnn10])
          (by rw [Fin.sum_univ_three]; dsimp [mkGammaPure]; linarith [hi_pos])
    · rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) i with rfl | rfl | rfl
      · refine hmid_case 0 rfl
          (by dsimp [nextFin3, mkGammaPure]; linarith [mul_pos hi_pos hb10, hnn22])
          (by dsimp [prevFin3, mkGammaPure]; linarith [mul_pos hi_pos hb10, hnn11])
          (by rw [Fin.sum_univ_three]; dsimp [mkGammaPure]; linarith [mul_pos hi_pos hb10])
      · refine hmid_case 1 rfl
          (by dsimp [nextFin3, mkGammaPure]; linarith [mul_pos hi_pos hb11, hnn00])
          (by dsimp [prevFin3, mkGammaPure]; linarith [mul_pos hi_pos hb11, hnn22])
          (by rw [Fin.sum_univ_three]; dsimp [mkGammaPure]; linarith [mul_pos hi_pos hb11])
      · refine hmid_case 2 rfl
          (by dsimp [nextFin3, mkGammaPure]; linarith [mul_pos hi_pos hb12, hnn11])
          (by dsimp [prevFin3, mkGammaPure]; linarith [mul_pos hi_pos hb12, hnn00])
          (by rw [Fin.sum_univ_three]; dsimp [mkGammaPure]; linarith [mul_pos hi_pos hb12])

/-- Dyadic spherical midpoint subdivision of `M`, with completely transparent data fields
`Vert := M.Vert ⊕ M.EdgeCanon`, `Tri := M.Tri × (Fin 3 ⊕ Unit)`, `pos := M.subPos`,
`triVert := M.subTriVert`, and `twin := M.subTwin`. -/
noncomputable def subdivide (M : SphericalTriMesh) : SphericalTriMesh where
  Vert := M.Vert ⊕ M.EdgeCanon
  Tri := M.Tri × (Fin 3 ⊕ Unit)
  instFintypeVert := inferInstance
  instDecidableEqVert := inferInstance
  instFintypeTri := inferInstance
  instDecidableEqTri := inferInstance
  instNonemptyTri := ⟨(Classical.arbitrary M.Tri, Sum.inr ())⟩
  pos := M.subPos
  pos_injective := M.subdivide_canon_and_pos.2.2.2.2.1
  pos_norm := M.subdivide_canon_and_pos.2.2.2.2.2.1
  triVert := M.subTriVert
  vert_surjective := M.subdivide_vert_det_twin.1
  vert_deg_ge_five := M.subdivide_vert_det_twin.2.1
  det_pos := M.subdivide_vert_det_twin.2.2.1
  twin := M.subTwin
  twin_involutive := M.subdivide_vert_det_twin.2.2.2.1
  twin_src := M.subdivide_vert_det_twin.2.2.2.2.1
  twin_dst := M.subdivide_vert_det_twin.2.2.2.2.2
  edge_unique := M.subdivide_edge_unique
  cone_cover := M.subdivide_cone_cover
  fan_support := M.subdivide_fan_support

/-- Cardinality of `M.EdgeCanon` satisfies $2 |E| = 3 |T|$, so `subdivide M` has
$|V'| = |V| + \frac{3}{2}|T|$ and $|T'| = 4 |T|$. -/
theorem card_subdivide (M : SphericalTriMesh) :
    2 * Fintype.card M.EdgeCanon = 3 * Fintype.card M.Tri ∧
    Fintype.card M.subdivide.Vert = Fintype.card M.Vert + Fintype.card M.EdgeCanon ∧
    Fintype.card M.subdivide.Tri = 4 * Fintype.card M.Tri := by
  have ⟨_, _, _, htwin_tri_ne, _⟩ := M.basic_props
  let S_lt : Finset (M.Tri × Fin 3) :=
    Finset.univ.filter fun s ↦ M.halfEdgeLt s (M.twin s) = true
  let S_ge : Finset (M.Tri × Fin 3) :=
    Finset.univ.filter fun s ↦ ¬ (M.halfEdgeLt s (M.twin s) = true)
  have hcard_lt : Fintype.card M.EdgeCanon = S_lt.card := Fintype.card_subtype _
  have hdisj : Disjoint S_lt S_ge :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : S_lt ∪ S_ge = Finset.univ := by
    ext s; simp [S_lt, S_ge]
  have hsum_part : S_lt.card + S_ge.card = 3 * Fintype.card M.Tri := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, mul_comm]
  have hbij : S_lt.card = S_ge.card := by
    refine Finset.card_bij (fun s _ ↦ M.twin s) (fun s hs ↦ ?_)
      (fun _ _ _ _ h ↦ M.twin_involutive.injective h) (fun s hs ↦ ?_)
    · have hslt := (Finset.mem_filter.mp hs).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h2 ↦ ?_⟩
      rw [M.twin_involutive s] at h2
      dsimp [halfEdgeLt] at hslt h2
      rw [decide_eq_true_iff] at hslt h2
      rcases hslt with h1 | ⟨ht1, _⟩
      · rcases h2 with h2' | ⟨ht2, _⟩
        · omega
        · exact htwin_tri_ne s ht2
      · exact htwin_tri_ne s ht1.symm
    · have hsge := (Finset.mem_filter.mp hs).2
      refine ⟨M.twin s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, M.twin_involutive s⟩
      rw [M.twin_involutive s]
      dsimp [halfEdgeLt] at hsge ⊢
      rw [decide_eq_true_iff] at hsge ⊢
      push Not at hsge
      set e := Fintype.equivFin M.Tri
      rcases lt_trichotomy (e (M.twin s).1).1 (e s.1).1 with hlt | heq | hgt
      · exact Or.inl hlt
      · exact (htwin_tri_ne s (e.injective (Fin.ext heq))).elim
      · omega
  have h2E : 2 * Fintype.card M.EdgeCanon = 3 * Fintype.card M.Tri := by
    rw [hcard_lt]; omega
  have hV : Fintype.card M.subdivide.Vert = Fintype.card M.Vert + Fintype.card M.EdgeCanon :=
    Fintype.card_sum
  have hT : Fintype.card M.subdivide.Tri = 4 * Fintype.card M.Tri := by
    change Fintype.card (M.Tri × (Fin 3 ⊕ Unit)) = 4 * Fintype.card M.Tri
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  exact ⟨h2E, hV, hT⟩

end SphericalTriMesh

/-- Inductive spherical triangle mesh `icosahedronMesh k` obtained from `icosahedronMesh0` by `k`
steps of dyadic spherical midpoint subdivision (`L1949`). -/
noncomputable def icosahedronMesh : ℕ → SphericalTriMesh
  | 0 => icosahedronMesh0
  | k + 1 => (icosahedronMesh k).subdivide

/-- Vertex and triangle counts of `icosahedronMesh k` (`N_V = 10·4^k + 2`, `n_F = 20·4^k`), plus
preservation of the antipodal pair `±icoPos0 0` across all `k : ℕ`. -/
theorem icosahedronMesh_counts_and_antipodal (k : ℕ) :
    Fintype.card (icosahedronMesh k).Vert = 10 * 4 ^ k + 2 ∧
    Fintype.card (icosahedronMesh k).Tri = 20 * 4 ^ k ∧
    (∃ uPlus uMinus : (icosahedronMesh k).Vert,
      (icosahedronMesh k).pos uPlus = icoPos0 0 ∧
      (icosahedronMesh k).pos uMinus = -icoPos0 0) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ⟨(0 : Fin 12), (3 : Fin 12), rfl, icoPos0_verified_props.2.2.1⟩⟩
    · change Fintype.card (Fin 12) = 10 * 4 ^ 0 + 2
      rw [Fintype.card_fin]; norm_num
    · change Fintype.card (Fin 20) = 20 * 4 ^ 0
      rw [Fintype.card_fin]; norm_num
  | succ k ih =>
    obtain ⟨hV, hT, ⟨uP, uM, huP, huM⟩⟩ := ih
    obtain ⟨h2E, hV_sub, hT_sub⟩ := (icosahedronMesh k).card_subdivide
    refine ⟨?_, ?_, ⟨Sum.inl uP, Sum.inl uM, huP, huM⟩⟩
    · change Fintype.card (icosahedronMesh k).subdivide.Vert = 10 * 4 ^ (k + 1) + 2
      rw [hV_sub, hV]
      rw [hT] at h2E
      omega
    · change Fintype.card (icosahedronMesh k).subdivide.Tri = 20 * 4 ^ (k + 1)
      rw [hT_sub, hT]
      ring

/-! #### 3.3 Certified Recursive Half-Chord Bounds & Lyapunov Ratio `< 4 / 3` -/

/-- Certified recursive half-chord upper bound $S_k^{\mathrm{rec}}$ (`L1964–1969`). -/
def icoSMax : ℕ → ℝ
  | 0 => Real.sqrt ((5 - Real.sqrt 5) / 10)
  | 1 => (Real.sqrt 5 - 1) / 4
  | j + 2 => icoSMax (j + 1) / (2 * Real.sqrt (1 - icoSMax (j + 1) ^ 2))

/-- Certified recursive half-chord lower bound $s_k^{\mathrm{rec}}$ (`L1964–1969`). -/
def icoSMin : ℕ → ℝ
  | 0 => Real.sqrt ((5 - Real.sqrt 5) / 10)
  | 1 => Real.sqrt ((1 - Real.sqrt ((5 + Real.sqrt 5) / 10)) / 2)
  | j + 2 =>
      let Sj := icoSMax (j + 1)
      let sj := icoSMin (j + 1)
      let ρj := Sj / sj
      (sj / 2) * Real.sqrt (1 - ρj ^ 2 * Sj ^ 2 / (4 * (1 - Sj ^ 2)))

/-- Certified recursive half-chord ratio $\rho_k^{\mathrm{rec}} := S_k^{\mathrm{rec}} /
s_k^{\mathrm{rec}}$ (`L1965`). -/
def icoRho (k : ℕ) : ℝ :=
  icoSMax k / icoSMin k

/-- Pure scalar Lyapunov invariant proof for `(icoSMin k, icoSMax k, icoRho k)` (`L1964–1977`):
$0 < s_k^{\mathrm{rec}} \le S_k^{\mathrm{rec}}$, $S_k^{\mathrm{rec}} < 3 / 5$,
$S_{k+1}^{\mathrm{rec}} \le \frac{27}{50} S_k^{\mathrm{rec}}$ (`k ≥ 1`), and
$\rho_k^{\mathrm{rec}} < \frac{32}{25} < \frac{4}{3}$. -/
theorem icoRec_lyapunov_bounds (k : ℕ) :
    0 < icoSMin k ∧
    icoSMin k ≤ icoSMax k ∧
    icoSMax k < 3 / 5 ∧
    (1 ≤ k → icoSMax k < 31 / 100 ∧ icoSMax (k + 1) ≤ (27 / 50) * icoSMax k) ∧
    icoRho k < 32 / 25 ∧
    icoRho k < 4 / 3 := by
  have hsq5_lo : (2236067977 : ℝ) / 1000000000 < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2236067977 / 1000000000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq5_hi : Real.sqrt 5 < (2236067978 : ℝ) / 1000000000 := by
    have hpos : (0 : ℝ) ≤ 2236067978 / 1000000000 := by norm_num
    rw [← Real.sqrt_sq hpos]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hSMax_ge1 : ∀ m : ℕ,
      0 < icoSMax (m + 1) ∧ icoSMax (m + 1) < 31 / 100 ∧
      icoSMax (m + 2) ≤ (27 / 50) * icoSMax (m + 1) := by
    intro m
    induction m with
    | zero =>
      have hpos1 : 0 < icoSMax 1 := by dsimp [icoSMax]; linarith
      have hlt1 : icoSMax 1 < 31 / 100 := by dsimp [icoSMax]; linarith
      have hden_ge : (25 / 27 : ℝ) ≤ Real.sqrt (1 - icoSMax 1 ^ 2) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 25 / 27)]
        refine Real.sqrt_le_sqrt ?_
        have hsq1 : icoSMax 1 ^ 2 < (31 / 100) ^ 2 :=
          (sq_lt_sq₀ hpos1.le (by norm_num)).mpr hlt1
        linarith [show ((25 : ℝ) / 27) ^ 2 ≤ 1 - (31 / 100) ^ 2 by norm_num]
      have hstep : icoSMax 2 ≤ (27 / 50) * icoSMax 1 := by
        dsimp [icoSMax]
        change icoSMax 1 / (2 * Real.sqrt (1 - icoSMax 1 ^ 2)) ≤ (27 / 50) * icoSMax 1
        have h2den : (50 / 27 : ℝ) ≤ 2 * Real.sqrt (1 - icoSMax 1 ^ 2) := by linarith
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      exact ⟨hpos1, hlt1, hstep⟩
    | succ m ihm =>
      obtain ⟨hpos_m, hlt_m, _⟩ := ihm
      have h1_sub : 0 < 1 - icoSMax (m + 1) ^ 2 := by
        have hsq : icoSMax (m + 1) ^ 2 < (31 / 100) ^ 2 :=
          (sq_lt_sq₀ hpos_m.le (by norm_num)).mpr hlt_m
        linarith
      have hpos_next : 0 < icoSMax (m + 2) :=
        div_pos hpos_m (mul_pos two_pos (Real.sqrt_pos.mpr h1_sub))
      have hlt_next : icoSMax (m + 2) < 31 / 100 := by linarith
      have hden_ge : (25 / 27 : ℝ) ≤ Real.sqrt (1 - icoSMax (m + 2) ^ 2) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 25 / 27)]
        refine Real.sqrt_le_sqrt ?_
        have hsq : icoSMax (m + 2) ^ 2 < (31 / 100) ^ 2 :=
          (sq_lt_sq₀ hpos_next.le (by norm_num)).mpr hlt_next
        linarith [show ((25 : ℝ) / 27) ^ 2 ≤ 1 - (31 / 100) ^ 2 by norm_num]
      have hstep_next : icoSMax (m + 3) ≤ (27 / 50) * icoSMax (m + 2) := by
        change icoSMax (m + 2) / (2 * Real.sqrt (1 - icoSMax (m + 2) ^ 2)) ≤
          (27 / 50) * icoSMax (m + 2)
        have h2den : (50 / 27 : ℝ) ≤ 2 * Real.sqrt (1 - icoSMax (m + 2) ^ 2) := by linarith
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      exact ⟨hpos_next, hlt_next, hstep_next⟩
  have hLyap : ∀ m : ℕ,
      0 < icoSMin (m + 1) ∧
      icoSMin (m + 1) ≤ icoSMax (m + 1) ∧
      icoRho (m + 1) ^ 2 / (1 - (15 / 7 : ℝ) * icoSMax (m + 1) ^ 2) < (32 / 25 : ℝ) ^ 2 := by
    intro m
    induction m with
    | zero =>
      have hc0_hi : Real.sqrt ((5 + Real.sqrt 5) / 10) < 8507 / 10000 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8507 / 10000)]
        refine Real.sqrt_lt_sqrt (by linarith) ?_
        linarith [hsq5_hi, show (5 + (2236067978 : ℝ) / 1000000000) / 10 < (8507 / 10000) ^ 2 by
          norm_num]
      have hc0_lo : 8506 / 10000 < Real.sqrt ((5 + Real.sqrt 5) / 10) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8506 / 10000)]
        refine Real.sqrt_lt_sqrt (by norm_num) ?_
        linarith [hsq5_lo, show ((8506 : ℝ) / 10000) ^ 2 < (5 + 2236067977 / 1000000000) / 10 by
          norm_num]
      have hs1_sq_gt : (1493 : ℝ) / 20000 < (1 - Real.sqrt ((5 + Real.sqrt 5) / 10)) / 2 := by
        linarith
      have hs1_pos : 0 < icoSMin 1 := Real.sqrt_pos.mpr (by linarith)
      have hs1_sq : icoSMin 1 ^ 2 = (1 - Real.sqrt ((5 + Real.sqrt 5) / 10)) / 2 :=
        Real.sq_sqrt (by linarith)
      have hS1_lo : 3090 / 10000 < icoSMax 1 := by dsimp [icoSMax]; linarith
      have hS1_hi : icoSMax 1 < 3091 / 10000 := by dsimp [icoSMax]; linarith
      have hs1_le_S1 : icoSMin 1 ≤ icoSMax 1 := by
        have hsq_le : icoSMin 1 ^ 2 ≤ icoSMax 1 ^ 2 := by
          rw [hs1_sq]
          have hS1_sq_lo : (3090 / 10000 : ℝ) ^ 2 < icoSMax 1 ^ 2 :=
            (sq_lt_sq₀ (by norm_num) (by linarith)).mpr hS1_lo
          linarith [show (1 - (8506 : ℝ) / 10000) / 2 < (3090 / 10000) ^ 2 by norm_num]
        exact (sq_le_sq₀ hs1_pos.le (by linarith)).mp hsq_le
      have hrho1_sq : icoRho 1 ^ 2 = icoSMax 1 ^ 2 / icoSMin 1 ^ 2 := by
        dsimp [icoRho]; rw [div_pow]
      have hS1_sq_hi : icoSMax 1 ^ 2 < (3091 / 10000 : ℝ) ^ 2 :=
        (sq_lt_sq₀ (by linarith) (by norm_num)).mpr hS1_hi
      have hrho1_ub : icoRho 1 ^ 2 < 1280 / 1000 := by
        rw [hrho1_sq, div_lt_iff₀ (sq_pos_of_pos hs1_pos), hs1_sq]
        linarith [show ((3091 : ℝ) / 10000) ^ 2 < (1280 / 1000) * (1493 / 20000) by norm_num]
      have hden_pos : 0 < 1 - (15 / 7 : ℝ) * icoSMax 1 ^ 2 := by linarith
      refine ⟨hs1_pos, hs1_le_S1, ?_⟩
      rw [div_lt_iff₀ hden_pos]
      linarith [show (1280 : ℝ) / 1000 <
        (32 / 25) ^ 2 * (1 - (15 / 7) * (3091 / 10000) ^ 2) by norm_num]
    | succ m ihm =>
      obtain ⟨hsm_pos, hsm_le, hBm⟩ := ihm
      obtain ⟨hSm_pos, hSm_lt, _⟩ := hSMax_ge1 m
      have hSm_sq_lt : icoSMax (m + 1) ^ 2 < (31 / 100) ^ 2 :=
        (sq_lt_sq₀ hSm_pos.le (by norm_num)).mpr hSm_lt
      have hden_lyap : 0 < 1 - (15 / 7 : ℝ) * icoSMax (m + 1) ^ 2 := by linarith
      have hrho_m_sq : icoRho (m + 1) ^ 2 < (32 / 25 : ℝ) ^ 2 := by
        have h1 := (div_lt_iff₀ hden_lyap).mp hBm
        have hle1 : 1 - (15 / 7 : ℝ) * icoSMax (m + 1) ^ 2 ≤ 1 := by
          nlinarith [sq_nonneg (icoSMax (m + 1))]
        nlinarith
      have hrho_43 : icoRho (m + 1) ^ 2 ≤ (4 / 3 : ℝ) ^ 2 := by linarith
      have h1_sub : 0 < 1 - icoSMax (m + 1) ^ 2 := by linarith
      have hrad_ge : 1 - (13 / 9 : ℝ) * icoSMax (m + 1) ^ 2 ≤
          (1 - icoSMax (m + 1) ^ 2) *
            (1 - icoRho (m + 1) ^ 2 * icoSMax (m + 1) ^ 2 /
              (4 * (1 - icoSMax (m + 1) ^ 2))) := by
        have hmul_le :
            icoRho (m + 1) ^ 2 * icoSMax (m + 1) ^ 2 ≤
              (16 / 9 : ℝ) * icoSMax (m + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        field_simp [h1_sub.ne']
        linarith
      have hrad_inner_pos :
          0 < 1 - icoRho (m + 1) ^ 2 * icoSMax (m + 1) ^ 2 /
            (4 * (1 - icoSMax (m + 1) ^ 2)) := by
        have hprod_pos : 0 < 1 - (13 / 9 : ℝ) * icoSMax (m + 1) ^ 2 := by linarith
        nlinarith
      have hsm_next_pos : 0 < icoSMin (m + 2) := by
        dsimp [icoSMin]
        exact mul_pos (half_pos hsm_pos) (Real.sqrt_pos.mpr hrad_inner_pos)
      have hsm_next_le : icoSMin (m + 2) ≤ icoSMax (m + 2) := by
        dsimp [icoSMin, icoSMax]
        have hrad_le1 : Real.sqrt (1 - (icoSMax (m + 1) / icoSMin (m + 1)) ^ 2 *
            icoSMax (m + 1) ^ 2 / (4 * (1 - icoSMax (m + 1) ^ 2))) ≤ 1 := by
          refine Real.sqrt_le_one.mpr ?_
          have hnn : 0 ≤ (icoSMax (m + 1) / icoSMin (m + 1)) ^ 2 *
              icoSMax (m + 1) ^ 2 / (4 * (1 - icoSMax (m + 1) ^ 2)) := by positivity
          linarith
        have hden_le1 : Real.sqrt (1 - icoSMax (m + 1) ^ 2) ≤ 1 :=
          Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg (icoSMax (m + 1))])
        have h1 : icoSMin (m + 1) / 2 *
            Real.sqrt (1 - (icoSMax (m + 1) / icoSMin (m + 1)) ^ 2 *
              icoSMax (m + 1) ^ 2 / (4 * (1 - icoSMax (m + 1) ^ 2))) ≤
            icoSMax (m + 1) / 2 := by nlinarith
        have h2 : icoSMax (m + 1) / 2 ≤
            icoSMax (m + 1) / (2 * Real.sqrt (1 - icoSMax (m + 1) ^ 2)) := by
          rw [le_div_iff₀ (mul_pos two_pos (Real.sqrt_pos.mpr h1_sub))]
          nlinarith
        exact h1.trans h2
      have hrho_next_le :
          icoRho (m + 2) ^ 2 ≤
            icoRho (m + 1) ^ 2 / (1 - (13 / 9 : ℝ) * icoSMax (m + 1) ^ 2) := by
        have hrho_eq :
            icoRho (m + 2) ^ 2 =
              icoRho (m + 1) ^ 2 /
                ((1 - icoSMax (m + 1) ^ 2) *
                  (1 - icoRho (m + 1) ^ 2 * icoSMax (m + 1) ^ 2 /
                    (4 * (1 - icoSMax (m + 1) ^ 2)))) := by
          have hrad_le := hrad_inner_pos.le
          dsimp [icoRho] at hrad_le
          dsimp [icoRho, icoSMax, icoSMin]
          rw [div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt h1_sub.le, Real.sq_sqrt hrad_le]
          field_simp [hsm_pos.ne', h1_sub.ne', (show 0 < 1 - (icoSMax (m + 1) / icoSMin (m + 1)) ^ 2
            * icoSMax (m + 1) ^ 2 / (4 * (1 - icoSMax (m + 1) ^ 2)) from hrad_inner_pos).ne']
        rw [hrho_eq]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) hrad_ge
      have hS_sq_step : icoSMax (m + 2) ^ 2 ≤ (3 / 10 : ℝ) * icoSMax (m + 1) ^ 2 := by
        dsimp [icoSMax]
        rw [div_pow, mul_pow, Real.sq_sqrt h1_sub.le, div_le_iff₀ (by positivity)]
        nlinarith [hSm_sq_lt, sq_nonneg (icoSMax (m + 1))]
      have hden_next_pos : 0 < 1 - (15 / 7 : ℝ) * icoSMax (m + 2) ^ 2 := by linarith
      have hden_prod_ge :
          1 - (15 / 7 : ℝ) * icoSMax (m + 1) ^ 2 ≤
            (1 - (13 / 9 : ℝ) * icoSMax (m + 1) ^ 2) *
              (1 - (15 / 7 : ℝ) * icoSMax (m + 2) ^ 2) := by
        set u := icoSMax (m + 1) ^ 2
        have hu_nn : 0 ≤ u := sq_nonneg _
        have h13_pos : 0 < 1 - (13 / 9 : ℝ) * u := by linarith
        calc 1 - (15 / 7 : ℝ) * u
            ≤ (1 - (13 / 9 : ℝ) * u) * (1 - (15 / 7 : ℝ) * ((3 / 10 : ℝ) * u)) := by
              have hdiff :
                  (1 - (13 / 9 : ℝ) * u) * (1 - (15 / 7 : ℝ) * ((3 / 10 : ℝ) * u)) -
                    (1 - (15 / 7 : ℝ) * u) =
                  u / 18 + (13 / 14 : ℝ) * u ^ 2 := by ring
              nlinarith
          _ ≤ (1 - (13 / 9 : ℝ) * u) * (1 - (15 / 7 : ℝ) * icoSMax (m + 2) ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith [hS_sq_step]) h13_pos.le
      have hB_mono :
          icoRho (m + 2) ^ 2 / (1 - (15 / 7 : ℝ) * icoSMax (m + 2) ^ 2) ≤
            icoRho (m + 1) ^ 2 / (1 - (15 / 7 : ℝ) * icoSMax (m + 1) ^ 2) := by
        rw [div_le_div_iff₀ hden_next_pos hden_lyap]
        have h13_pos : 0 < 1 - (13 / 9 : ℝ) * icoSMax (m + 1) ^ 2 := by linarith
        have h1 := (le_div_iff₀ h13_pos).mp hrho_next_le
        calc icoRho (m + 2) ^ 2 * (1 - (15 / 7 : ℝ) * icoSMax (m + 1) ^ 2)
            ≤ icoRho (m + 2) ^ 2 *
                ((1 - (13 / 9 : ℝ) * icoSMax (m + 1) ^ 2) *
                  (1 - (15 / 7 : ℝ) * icoSMax (m + 2) ^ 2)) :=
              mul_le_mul_of_nonneg_left hden_prod_ge (sq_nonneg _)
          _ = (icoRho (m + 2) ^ 2 * (1 - (13 / 9 : ℝ) * icoSMax (m + 1) ^ 2)) *
                (1 - (15 / 7 : ℝ) * icoSMax (m + 2) ^ 2) := by ring
          _ ≤ icoRho (m + 1) ^ 2 * (1 - (15 / 7 : ℝ) * icoSMax (m + 2) ^ 2) :=
              mul_le_mul_of_nonneg_right h1 hden_next_pos.le
      exact ⟨hsm_next_pos, hsm_next_le, hB_mono.trans_lt hBm⟩
  rcases k with _ | m
  · have hs0_pos : 0 < icoSMin 0 := Real.sqrt_pos.mpr (by linarith)
    have hS0_lt : icoSMax 0 < 3 / 5 := by
      dsimp [icoSMax]
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 5)]
      exact Real.sqrt_lt_sqrt (by linarith) (by linarith [hsq5_lo])
    have hrho0 : icoRho 0 = 1 := div_self hs0_pos.ne'
    refine ⟨hs0_pos, le_rfl, hS0_lt, fun h ↦ by omega, ?_, ?_⟩
    · rw [hrho0]; norm_num
    · rw [hrho0]; norm_num
  · obtain ⟨hsm_pos, hsm_le, hBm⟩ := hLyap m
    obtain ⟨hSm_pos, hSm_lt, hSm_step⟩ := hSMax_ge1 m
    have hSm_sq_lt : icoSMax (m + 1) ^ 2 < (31 / 100) ^ 2 :=
      (sq_lt_sq₀ hSm_pos.le (by norm_num)).mpr hSm_lt
    have hden_pos : 0 < 1 - (15 / 7 : ℝ) * icoSMax (m + 1) ^ 2 := by linarith
    have hrho_sq_lt : icoRho (m + 1) ^ 2 < (32 / 25 : ℝ) ^ 2 := by
      have h1 := (div_lt_iff₀ hden_pos).mp hBm
      have hle1 : 1 - (15 / 7 : ℝ) * icoSMax (m + 1) ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg (icoSMax (m + 1))]
      nlinarith
    have hrho_lt : icoRho (m + 1) < 32 / 25 := by
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (by norm_num) hge 2
      linarith
    exact ⟨hsm_pos, hsm_le, by linarith, fun _ ↦ ⟨hSm_lt, hSm_step⟩, hrho_lt, by linarith⟩

/-- Exact spherical midpoint squared half-chord identities on `Euc 3` (`L1958–1959`):
halved edges satisfy $s_{\mathrm{half}}^2 = s_a^2 / (2(1 + c_a))$ and midlines satisfy
$s_{\mathrm{mid}}^2 = (s_c^2 - (c_a - c_b)^2) / (4 c_a c_b)$. -/
theorem unitMidpoint_halfChord_sq_formulas (u v w : Euc 3)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (hvw : 0 < ‖v + w‖) (hwu : 0 < ‖w + u‖) :
    let s_a := ‖v - w‖ / 2
    let c_a := ‖v + w‖ / 2
    let c_b := ‖w + u‖ / 2
    let s_c := ‖u - v‖ / 2
    (‖v - SphericalTriMesh.unitMidpoint v w‖ / 2) ^ 2 = s_a ^ 2 / (2 * (1 + c_a)) ∧
    (‖w - SphericalTriMesh.unitMidpoint v w‖ / 2) ^ 2 = s_a ^ 2 / (2 * (1 + c_a)) ∧
    1 - s_a ^ 2 = c_a ^ 2 ∧
    (‖SphericalTriMesh.unitMidpoint v w - SphericalTriMesh.unitMidpoint w u‖ / 2) ^ 2 =
      (s_c ^ 2 - (c_a - c_b) ^ 2) / (4 * c_a * c_b) := by
  have hhalf_alg : ∀ s c : ℝ, 0 < c → 1 - s ^ 2 = c ^ 2 →
      (2 * (1 - c)) / 2 ^ 2 = s ^ 2 / (2 * (1 + c)) := fun s c hc hsc ↦ by
    rw [div_eq_div_iff (by norm_num) (by linarith)]
    nlinarith [hsc]
  have hmid_alg : ∀ sc ca cb : ℝ, 0 < ca → 0 < cb →
      (2 - 2 * ((2 * ca ^ 2 + 2 * cb ^ 2 - 2 * sc ^ 2) / (4 * ca * cb))) / 2 ^ 2 =
        (sc ^ 2 - (ca - cb) ^ 2) / (4 * ca * cb) := fun sc ca cb hca hcb ↦ by
    field_simp [hca.ne', hcb.ne']
    ring
  have hvw_in : ⟪v, w⟫ = 2 * (‖v + w‖ / 2) ^ 2 - 1 := by
    have h : (2 * (‖v + w‖ / 2)) ^ 2 = ‖v + w‖ ^ 2 := by ring
    rw [norm_add_sq_real, hv, hw] at h; linarith
  have hvw_sub : 4 * (‖v - w‖ / 2) ^ 2 = 2 - 2 * ⟪v, w⟫ := by
    have h : (2 * (‖v - w‖ / 2)) ^ 2 = ‖v - w‖ ^ 2 := by ring
    rw [norm_sub_sq_real, hv, hw] at h; linarith
  have hsa_ca : 1 - (‖v - w‖ / 2) ^ 2 = (‖v + w‖ / 2) ^ 2 := by linarith
  have hwu_in : ⟪w, u⟫ = 2 * (‖w + u‖ / 2) ^ 2 - 1 := by
    have h : (2 * (‖w + u‖ / 2)) ^ 2 = ‖w + u‖ ^ 2 := by ring
    rw [norm_add_sq_real, hw, hu] at h; linarith
  have huv_in : ⟪u, v⟫ = 1 - 2 * (‖u - v‖ / 2) ^ 2 := by
    have h : (2 * (‖u - v‖ / 2)) ^ 2 = ‖u - v‖ ^ 2 := by ring
    rw [norm_sub_sq_real, hu, hv] at h; linarith
  have hm_vw_norm : ‖SphericalTriMesh.unitMidpoint v w‖ = 1 := by
    dsimp [SphericalTriMesh.unitMidpoint]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hvw, inv_mul_cancel₀ hvw.ne']
  have hm_wu_norm : ‖SphericalTriMesh.unitMidpoint w u‖ = 1 := by
    dsimp [SphericalTriMesh.unitMidpoint]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hwu, inv_mul_cancel₀ hwu.ne']
  have hca_pos : 0 < ‖v + w‖ / 2 := half_pos hvw
  have hcb_pos : 0 < ‖w + u‖ / 2 := half_pos hwu
  have h1 : (‖v - SphericalTriMesh.unitMidpoint v w‖ / 2) ^ 2 =
      (‖v - w‖ / 2) ^ 2 / (2 * (1 + ‖v + w‖ / 2)) := by
    have hin_vm : ⟪v, SphericalTriMesh.unitMidpoint v w⟫ = ‖v + w‖ / 2 := by
      dsimp [SphericalTriMesh.unitMidpoint]
      rw [inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, hv, hvw_in]
      generalize hvw_val : ‖v + w‖ = L at hvw
      field_simp [hvw.ne']; ring
    have hnsq : ‖v - SphericalTriMesh.unitMidpoint v w‖ ^ 2 = 2 * (1 - ‖v + w‖ / 2) := by
      rw [norm_sub_sq_real, hv, hm_vw_norm, hin_vm]; ring
    rw [div_pow, hnsq]
    exact hhalf_alg _ _ hca_pos hsa_ca
  have h2 : (‖w - SphericalTriMesh.unitMidpoint v w‖ / 2) ^ 2 =
      (‖v - w‖ / 2) ^ 2 / (2 * (1 + ‖v + w‖ / 2)) := by
    have hin_wm : ⟪w, SphericalTriMesh.unitMidpoint v w⟫ = ‖v + w‖ / 2 := by
      dsimp [SphericalTriMesh.unitMidpoint]
      rw [inner_smul_right, inner_add_right, real_inner_self_eq_norm_sq, hw,
        real_inner_comm v w, hvw_in]
      generalize hvw_val : ‖v + w‖ = L at hvw
      field_simp [hvw.ne']; ring
    have hnsq : ‖w - SphericalTriMesh.unitMidpoint v w‖ ^ 2 = 2 * (1 - ‖v + w‖ / 2) := by
      rw [norm_sub_sq_real, hw, hm_vw_norm, hin_wm]; ring
    rw [div_pow, hnsq]
    exact hhalf_alg _ _ hca_pos hsa_ca
  have h3 : (‖SphericalTriMesh.unitMidpoint v w - SphericalTriMesh.unitMidpoint w u‖ / 2) ^ 2 =
      ((‖u - v‖ / 2) ^ 2 - (‖v + w‖ / 2 - ‖w + u‖ / 2) ^ 2) /
        (4 * (‖v + w‖ / 2) * (‖w + u‖ / 2)) := by
    have hin_mm :
        ⟪SphericalTriMesh.unitMidpoint v w, SphericalTriMesh.unitMidpoint w u⟫ =
          (2 * (‖v + w‖ / 2) ^ 2 + 2 * (‖w + u‖ / 2) ^ 2 - 2 * (‖u - v‖ / 2) ^ 2) /
            (4 * (‖v + w‖ / 2) * (‖w + u‖ / 2)) := by
      dsimp [SphericalTriMesh.unitMidpoint]
      rw [real_inner_smul_left, inner_smul_right]
      have hin_sum : ⟪v + w, w + u⟫ =
          2 * (‖v + w‖ / 2) ^ 2 + 2 * (‖w + u‖ / 2) ^ 2 - 2 * (‖u - v‖ / 2) ^ 2 := by
        rw [inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq, hw,
          hvw_in, hwu_in, real_inner_comm u v, huv_in]
        ring
      rw [hin_sum]
      generalize hvw_val : ‖v + w‖ = La at hvw
      generalize hwu_val : ‖w + u‖ = Lb at hwu
      field_simp [hvw.ne', hwu.ne']; ring
    have hnsq :
        ‖SphericalTriMesh.unitMidpoint v w - SphericalTriMesh.unitMidpoint w u‖ ^ 2 =
          2 - 2 * ((2 * (‖v + w‖ / 2) ^ 2 + 2 * (‖w + u‖ / 2) ^ 2 - 2 * (‖u - v‖ / 2) ^ 2) /
            (4 * (‖v + w‖ / 2) * (‖w + u‖ / 2))) := by
      rw [norm_sub_sq_real, hm_vw_norm, hm_wu_norm, hin_mm]; ring
    rw [div_pow, hnsq]
    exact hmid_alg _ _ _ hca_pos hcb_pos
  exact ⟨h1, h2, hsa_ca, h3⟩

/-- Pure scalar inductive step bound for `(icoSMin (j + 1), icoSMax (j + 1))` on generalized
half-chords `(s_a, c_a, s_b, c_b, s_c)` (`L1958–1970`). -/
theorem icoRec_step_scalar (j : ℕ) (s_a c_a s_b c_b s_c : ℝ)
    (hca_pos : 0 < c_a) (hcb_pos : 0 < c_b)
    (hsa_ca : 1 - s_a ^ 2 = c_a ^ 2) (hsb_ca : 1 - s_b ^ 2 = c_b ^ 2)
    (hnum_nn : 0 ≤ s_c ^ 2 - (c_a - c_b) ^ 2)
    (hsa_lo : icoSMin j ≤ s_a) (hsa_hi : s_a ≤ icoSMax j)
    (hsb_lo : icoSMin j ≤ s_b) (hsb_hi : s_b ≤ icoSMax j)
    (hsc_lo : icoSMin j ≤ s_c) (hsc_hi : s_c ≤ icoSMax j) :
    (icoSMin (j + 1) ^ 2 ≤ s_a ^ 2 / (2 * (1 + c_a)) ∧
      s_a ^ 2 / (2 * (1 + c_a)) ≤ icoSMax (j + 1) ^ 2) ∧
    (icoSMin (j + 1) ^ 2 ≤ (s_c ^ 2 - (c_a - c_b) ^ 2) / (4 * c_a * c_b) ∧
      (s_c ^ 2 - (c_a - c_b) ^ 2) / (4 * c_a * c_b) ≤ icoSMax (j + 1) ^ 2) := by
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5_lt3 : Real.sqrt 5 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hca_eq : c_a = Real.sqrt (1 - s_a ^ 2) :=
    (Real.sqrt_sq hca_pos.le).symm.trans (congrArg Real.sqrt hsa_ca.symm)
  have hcb_eq : c_b = Real.sqrt (1 - s_b ^ 2) :=
    (Real.sqrt_sq hcb_pos.le).symm.trans (congrArg Real.sqrt hsb_ca.symm)
  obtain ⟨hs1_pos, hs1_le_S1, _, _, _, _⟩ := icoRec_lyapunov_bounds (j + 1)
  have hsq_le : icoSMin (j + 1) ^ 2 ≤ icoSMax (j + 1) ^ 2 :=
    pow_le_pow_left₀ hs1_pos.le hs1_le_S1 2
  rcases j with _ | m
  · have heq_0 : icoSMin 0 = icoSMax 0 := rfl
    have hsa0 : s_a = icoSMax 0 := le_antisymm hsa_hi (heq_0 ▸ hsa_lo)
    have hsb0 : s_b = icoSMax 0 := le_antisymm hsb_hi (heq_0 ▸ hsb_lo)
    have hsc0 : s_c = icoSMax 0 := le_antisymm hsc_hi (heq_0 ▸ hsc_lo)
    have hS0_sq : icoSMax 0 ^ 2 = (5 - Real.sqrt 5) / 10 := Real.sq_sqrt (by linarith)
    have hc0_val : c_a = Real.sqrt ((5 + Real.sqrt 5) / 10) := by
      rw [hca_eq, hsa0, hS0_sq]; congr 1; ring
    have hca_le1 : c_a ≤ 1 := by
      rw [hca_eq]; exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg s_a])
    have hcb_val : c_b = c_a := by rw [hcb_eq, hsb0, ← hsa0, ← hca_eq]
    have hhalf_sq : s_a ^ 2 / (2 * (1 + c_a)) = icoSMin 1 ^ 2 := by
      have hs1_sq : icoSMin 1 ^ 2 = (1 - c_a) / 2 := by
        dsimp [icoSMin]; rw [← hc0_val, Real.sq_sqrt (by linarith [hca_le1])]
      rw [hs1_sq, div_eq_div_iff (by linarith) (by norm_num)]
      nlinarith [hsa_ca]
    have hmid_sq : (s_c ^ 2 - (c_a - c_b) ^ 2) / (4 * c_a * c_b) = icoSMax 1 ^ 2 := by
      rw [hcb_val, sub_self, zero_pow two_ne_zero, sub_zero, hsc0, hS0_sq]
      have hc_sq : c_a ^ 2 = (5 + Real.sqrt 5) / 10 := by
        rw [hc0_val, Real.sq_sqrt (by linarith)]
      have h4c : 4 * c_a * c_a = 4 * c_a ^ 2 := by ring
      rw [h4c, hc_sq]
      dsimp [icoSMax]
      field_simp [(show (0 : ℝ) < 4 * ((5 + Real.sqrt 5) / 10) by linarith).ne']
      nlinarith [hsq5_sq]
    exact ⟨⟨hhalf_sq.symm.le, hhalf_sq.le.trans hsq_le⟩,
      ⟨hsq_le.trans hmid_sq.symm.le, hmid_sq.le⟩⟩
  · obtain ⟨hsm_pos, hsm_le, _, hSm_ge1, _, _⟩ := icoRec_lyapunov_bounds (m + 1)
    obtain ⟨hSm_lt, _⟩ := hSm_ge1 (Nat.le_add_left 1 m)
    have hSm_pos : 0 < icoSMax (m + 1) := hsm_pos.trans_le hsm_le
    have h1_Sj_raw : 0 < 1 - icoSMax (m + 1) ^ 2 := by
      have := (sq_lt_sq₀ hSm_pos.le (by norm_num)).mpr hSm_lt; linarith
    have hSn_sq_raw : icoSMax (m + 2) ^ 2 =
        icoSMax (m + 1) ^ 2 / (4 * (1 - icoSMax (m + 1) ^ 2)) := by
      dsimp [icoSMax]; rw [div_pow, mul_pow, Real.sq_sqrt h1_Sj_raw.le]; ring
    have hrad_nn_raw : 0 ≤ 1 - (icoSMax (m + 1) / icoSMin (m + 1)) ^ 2 *
        icoSMax (m + 1) ^ 2 / (4 * (1 - icoSMax (m + 1) ^ 2)) := by
      have hpos := hs1_pos
      dsimp [icoSMin] at hpos
      exact (Real.sqrt_pos.mp (pos_of_mul_pos_right hpos (half_pos hsm_pos).le)).le
    have hs_next_sq_raw : icoSMin (m + 2) ^ 2 =
        (icoSMin (m + 1) ^ 2 - icoSMax (m + 1) ^ 4 / (4 * (1 - icoSMax (m + 1) ^ 2))) / 4 := by
      dsimp [icoSMin]; rw [mul_pow, Real.sq_sqrt hrad_nn_raw]
      field_simp [hsm_pos.ne', h1_Sj_raw.ne']; ring
    -- Generalize recursive expressions and clear `h*_def` so `nlinarith` never sees `icoSMax`:
    generalize hSj_def : icoSMax (m + 1) = Sj at *
    generalize hsj_def : icoSMin (m + 1) = sj at *
    generalize hSn_def : icoSMax (m + 2) = Sn at *
    generalize hsn_def : icoSMin (m + 2) = sn at *
    clear hSj_def hsj_def hSn_def hsn_def hrad_nn_raw hSm_ge1
    have h1_Sj : 0 < 1 - Sj ^ 2 := h1_Sj_raw
    have hc_min : Real.sqrt (1 - Sj ^ 2) ≤ c_a := by
      rw [hca_eq]
      exact Real.sqrt_le_sqrt
        (sub_le_sub_left (pow_le_pow_left₀ (hsm_pos.le.trans hsa_lo) hsa_hi 2) 1)
    have hc_min_b : Real.sqrt (1 - Sj ^ 2) ≤ c_b := by
      rw [hcb_eq]
      exact Real.sqrt_le_sqrt
        (sub_le_sub_left (pow_le_pow_left₀ (hsm_pos.le.trans hsb_lo) hsb_hi 2) 1)
    have hc_le1 : c_a ≤ 1 := by
      rw [hca_eq]; exact Real.sqrt_le_one.mpr (sub_le_self 1 (sq_nonneg s_a))
    have hc_le1_b : c_b ≤ 1 := by
      rw [hcb_eq]; exact Real.sqrt_le_one.mpr (sub_le_self 1 (sq_nonneg s_b))
    have hSn_sq : Sn ^ 2 = Sj ^ 2 / (4 * (1 - Sj ^ 2)) := hSn_sq_raw
    have hhalf_lb : sn ^ 2 ≤ s_a ^ 2 / (2 * (1 + c_a)) := by
      have hsj_div4 : sn ^ 2 ≤ sj ^ 2 / 4 := by
        rw [hs_next_sq_raw]
        have hnn2 : 0 ≤ Sj ^ 4 / (4 * (1 - Sj ^ 2)) := by positivity
        linarith only [hnn2]
      have hge4 : sj ^ 2 / 4 ≤ s_a ^ 2 / (2 * (1 + c_a)) := by
        rw [div_le_div_iff₀ (by positivity) (by linarith only [hca_pos])]
        have hsa_sq : sj ^ 2 ≤ s_a ^ 2 := pow_le_pow_left₀ hsm_pos.le hsa_lo 2
        calc sj ^ 2 * (2 * (1 + c_a))
            ≤ sj ^ 2 * 4 :=
              mul_le_mul_of_nonneg_left (by linarith only [hc_le1]) (sq_nonneg sj)
          _ ≤ s_a ^ 2 * 4 := mul_le_mul_of_nonneg_right hsa_sq (by norm_num)
      exact hsj_div4.trans hge4
    have hhalf_ub : s_a ^ 2 / (2 * (1 + c_a)) ≤ Sn ^ 2 := by
      rw [hSn_sq, div_le_div_iff₀ (by linarith only [hca_pos]) (by positivity)]
      set u := Real.sqrt (1 - Sj ^ 2)
      have hu_sq : u ^ 2 = 1 - Sj ^ 2 := Real.sq_sqrt h1_Sj.le
      have hu_le1 : u ≤ 1 := hc_min.trans hc_le1
      have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
      have hden_ineq : 4 * (1 - Sj ^ 2) ≤ 2 * (1 + c_a) := by
        have h1 : 4 * u ^ 2 ≤ 2 * (1 + u) := by
          have hfac : 2 * (1 + u) - 4 * u ^ 2 = 2 * (1 - u) * (1 + 2 * u) := by ring
          nlinarith only [hfac, hu_le1, hu_nn]
        linarith only [h1, hc_min, hu_sq]
      have hsa_sq : s_a ^ 2 ≤ Sj ^ 2 := pow_le_pow_left₀ (hsm_pos.le.trans hsa_lo) hsa_hi 2
      calc s_a ^ 2 * (4 * (1 - Sj ^ 2))
          ≤ s_a ^ 2 * (2 * (1 + c_a)) :=
            mul_le_mul_of_nonneg_left hden_ineq (sq_nonneg s_a)
        _ ≤ Sj ^ 2 * (2 * (1 + c_a)) :=
            mul_le_mul_of_nonneg_right hsa_sq (by linarith only [hca_pos])
    have hmid_ub : (s_c ^ 2 - (c_a - c_b) ^ 2) / (4 * c_a * c_b) ≤ Sn ^ 2 := by
      rw [hSn_sq, div_le_div_iff₀ (by positivity) (by positivity)]
      have hprod_c : 1 - Sj ^ 2 ≤ c_a * c_b := by
        have h1 : Real.sqrt (1 - Sj ^ 2) * Real.sqrt (1 - Sj ^ 2) ≤ c_a * c_b :=
          mul_le_mul hc_min hc_min_b (Real.sqrt_nonneg _) hca_pos.le
        rwa [Real.mul_self_sqrt h1_Sj.le] at h1
      have hnum_le : s_c ^ 2 - (c_a - c_b) ^ 2 ≤ Sj ^ 2 := by
        have hsc_sq : s_c ^ 2 ≤ Sj ^ 2 := pow_le_pow_left₀ (hsm_pos.le.trans hsc_lo) hsc_hi 2
        linarith only [hsc_sq, sq_nonneg (c_a - c_b)]
      have h4_pos : 0 ≤ 4 * c_a * c_b := by positivity
      calc (s_c ^ 2 - (c_a - c_b) ^ 2) * (4 * (1 - Sj ^ 2))
          ≤ (s_c ^ 2 - (c_a - c_b) ^ 2) * (4 * c_a * c_b) :=
            mul_le_mul_of_nonneg_left (by linarith only [hprod_c]) hnum_nn
        _ ≤ Sj ^ 2 * (4 * c_a * c_b) := mul_le_mul_of_nonneg_right hnum_le h4_pos
    have hmid_lb : sn ^ 2 ≤ (s_c ^ 2 - (c_a - c_b) ^ 2) / (4 * c_a * c_b) := by
      have hdiff_c : (c_a - c_b) ^ 2 ≤ Sj ^ 4 / (4 * (1 - Sj ^ 2)) := by
        have hid_ca_cb : (c_a - c_b) * (c_a + c_b) = s_b ^ 2 - s_a ^ 2 := by
          linarith only [hsa_ca, hsb_ca, show (c_a - c_b) * (c_a + c_b) = c_a ^ 2 - c_b ^ 2 by ring]
        have hsum_c_ge : 2 * Real.sqrt (1 - Sj ^ 2) ≤ c_a + c_b := by
          linarith only [hc_min, hc_min_b]
        have habs_sb_sa : |s_b ^ 2 - s_a ^ 2| ≤ Sj ^ 2 := by
          have hsa_sq : s_a ^ 2 ≤ Sj ^ 2 := pow_le_pow_left₀ (hsm_pos.le.trans hsa_lo) hsa_hi 2
          have hsb_sq : s_b ^ 2 ≤ Sj ^ 2 := pow_le_pow_left₀ (hsm_pos.le.trans hsb_lo) hsb_hi 2
          rw [abs_le]
          exact ⟨by linarith only [hsa_sq, sq_nonneg s_b],
            by linarith only [hsb_sq, sq_nonneg s_a]⟩
        have hsq_id : (c_a - c_b) ^ 2 * (c_a + c_b) ^ 2 = (s_b ^ 2 - s_a ^ 2) ^ 2 := by
          calc (c_a - c_b) ^ 2 * (c_a + c_b) ^ 2 = ((c_a - c_b) * (c_a + c_b)) ^ 2 := by ring
            _ = (s_b ^ 2 - s_a ^ 2) ^ 2 := by rw [hid_ca_cb]
        have hsum_sq_ge : 4 * (1 - Sj ^ 2) ≤ (c_a + c_b) ^ 2 := by
          have h1 : (2 * Real.sqrt (1 - Sj ^ 2)) ^ 2 ≤ (c_a + c_b) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hsum_c_ge 2
          rwa [mul_pow, Real.sq_sqrt h1_Sj.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
        have hrhs_sq : |s_b ^ 2 - s_a ^ 2| ^ 2 ≤ (Sj ^ 2) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs_sb_sa 2
        rw [sq_abs] at hrhs_sq
        rw [le_div_iff₀ (by positivity)]
        calc (c_a - c_b) ^ 2 * (4 * (1 - Sj ^ 2))
            ≤ (c_a - c_b) ^ 2 * (c_a + c_b) ^ 2 :=
              mul_le_mul_of_nonneg_left hsum_sq_ge (sq_nonneg _)
          _ = (s_b ^ 2 - s_a ^ 2) ^ 2 := hsq_id
          _ ≤ Sj ^ 4 := by linarith only [hrhs_sq, show (Sj ^ 2) ^ 2 = Sj ^ 4 by ring]
      have hs_next_sq : sn ^ 2 = (sj ^ 2 - Sj ^ 4 / (4 * (1 - Sj ^ 2))) / 4 := hs_next_sq_raw
      have hnum_ge : sj ^ 2 - Sj ^ 4 / (4 * (1 - Sj ^ 2)) ≤ s_c ^ 2 - (c_a - c_b) ^ 2 := by
        have hsc_sq : sj ^ 2 ≤ s_c ^ 2 := pow_le_pow_left₀ hsm_pos.le hsc_lo 2
        linarith only [hsc_sq, hdiff_c]
      have hnum_pos : 0 ≤ sj ^ 2 - Sj ^ 4 / (4 * (1 - Sj ^ 2)) := by
        have hsn_nn := sq_nonneg sn
        linarith only [hsn_nn, hs_next_sq]
      have h4c_le4 : 4 * c_a * c_b ≤ 4 := by
        have hprod1 : c_a * c_b ≤ 1 * 1 := mul_le_mul hc_le1 hc_le1_b hcb_pos.le zero_le_one
        linarith only [hprod1]
      rw [hs_next_sq, div_le_div_iff₀ (by norm_num) (by positivity)]
      calc (sj ^ 2 - Sj ^ 4 / (4 * (1 - Sj ^ 2))) * (4 * c_a * c_b)
          ≤ (sj ^ 2 - Sj ^ 4 / (4 * (1 - Sj ^ 2))) * 4 :=
            mul_le_mul_of_nonneg_left h4c_le4 hnum_pos
        _ ≤ (s_c ^ 2 - (c_a - c_b) ^ 2) * 4 := mul_le_mul_of_nonneg_right hnum_ge (by norm_num)
    exact ⟨⟨hhalf_lb, hhalf_ub⟩, ⟨hmid_lb, hmid_ub⟩⟩

/-- Unconditional Lyapunov proof (`B_j := ρ_j^2 / (1 - (15/7) S_j^2)` non-increasing for `j ≥ 1`)
that $0 < s_k^{\mathrm{rec}} \le S_k^{\mathrm{rec}}$, $S_{k+1}^{\mathrm{rec}} \le \frac{27}{50}
S_k^{\mathrm{rec}}$ (`k ≥ 1`), $\rho_k^{\mathrm{rec}} < \frac{32}{25} = 1.28 < \frac{4}{3}$, and
every half-chord $\frac{1}{2}\|p - q\|_2$ of `icosahedronMesh k` lies in
$[s_k^{\mathrm{rec}}, S_k^{\mathrm{rec}}]$ (`L1955–1977`). -/
theorem icoRec_bounds_and_mesh_halfChords (k : ℕ) :
    0 < icoSMin k ∧
    icoSMin k ≤ icoSMax k ∧
    icoSMax k < 3 / 5 ∧
    (1 ≤ k → icoSMax k < 31 / 100 ∧ icoSMax (k + 1) ≤ (27 / 50) * icoSMax k) ∧
    icoRho k < 32 / 25 ∧
    icoRho k < 4 / 3 ∧
    (∀ (t : (icosahedronMesh k).Tri) (i j : Fin 3), i ≠ j →
      icoSMin k ≤
        ‖(icosahedronMesh k).pos ((icosahedronMesh k).triVert t i) -
          (icosahedronMesh k).pos ((icosahedronMesh k).triVert t j)‖ / 2 ∧
      ‖(icosahedronMesh k).pos ((icosahedronMesh k).triVert t i) -
          (icosahedronMesh k).pos ((icosahedronMesh k).triVert t j)‖ / 2 ≤
        icoSMax k) := by
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsymm_tri : ∀ (F : Fin 3 → Euc 3) (lo hi : ℝ),
      (lo ≤ ‖F 0 - F 1‖ / 2 ∧ ‖F 0 - F 1‖ / 2 ≤ hi) →
      (lo ≤ ‖F 1 - F 2‖ / 2 ∧ ‖F 1 - F 2‖ / 2 ≤ hi) →
      (lo ≤ ‖F 2 - F 0‖ / 2 ∧ ‖F 2 - F 0‖ / 2 ≤ hi) →
      ∀ a b : Fin 3, a ≠ b → lo ≤ ‖F a - F b‖ / 2 ∧ ‖F a - F b‖ / 2 ≤ hi := by
    rintro F lo hi h01 h12 h20 ⟨a, ha⟩ ⟨b, hb⟩ hab
    rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b <;> try omega
    · exact h01
    · rw [norm_sub_rev]; exact h20
    · rw [norm_sub_rev]; exact h01
    · exact h12
    · exact h20
    · rw [norm_sub_rev]; exact h12
  have hmesh_ind : ∀ j : ℕ,
      ∀ (t : (icosahedronMesh j).Tri) (a b : Fin 3), a ≠ b →
        icoSMin j ≤
          ‖(icosahedronMesh j).pos ((icosahedronMesh j).triVert t a) -
            (icosahedronMesh j).pos ((icosahedronMesh j).triVert t b)‖ / 2 ∧
        ‖(icosahedronMesh j).pos ((icosahedronMesh j).triVert t a) -
            (icosahedronMesh j).pos ((icosahedronMesh j).triVert t b)‖ / 2 ≤
          icoSMax j := by
    intro j
    induction j with
    | zero =>
      intro t a b hab
      have hu := icoPos0_verified_props.1
      have hin := icoPos0_verified_props.2.2.2.1 t a b hab
      have hsq :
          (‖icoPos0 (rawIcoTri0 t a) - icoPos0 (rawIcoTri0 t b)‖ / 2) ^ 2 =
            (5 - Real.sqrt 5) / 10 := by
        rw [div_pow, norm_sub_sq_real, hu _, hu _, hin]
        field_simp [hsq5_pos.ne']
        nlinarith [hsq5_sq]
      have hval :
          ‖icoPos0 (rawIcoTri0 t a) - icoPos0 (rawIcoTri0 t b)‖ / 2 =
            Real.sqrt ((5 - Real.sqrt 5) / 10) := by
        rw [← hsq, Real.sqrt_sq (by positivity)]
      exact ⟨hval.symm.le, hval.le⟩
    | succ j ih =>
      set M := icosahedronMesh j
      change ∀ (tc : M.Tri × (Fin 3 ⊕ Unit)) (a b : Fin 3), a ≠ b →
        icoSMin (j + 1) ≤ ‖M.subPos (M.subTriVert tc a) - M.subPos (M.subTriVert tc b)‖ / 2 ∧
          ‖M.subPos (M.subTriVert tc a) - M.subPos (M.subTriVert tc b)‖ / 2 ≤ icoSMax (j + 1)
      rintro ⟨t, ch⟩
      have hSj_lt1 : icoSMax j < 1 := by linarith [(icoRec_lyapunov_bounds j).2.2.1]
      have hsum_pos_of_edge : ∀ x y : Fin 3, x ≠ y →
          0 < ‖M.pos (M.triVert t x) + M.pos (M.triVert t y)‖ := fun x y hxy ↦ by
        have hle := (ih t x y hxy).2
        have hlt2 : ‖M.pos (M.triVert t x) - M.pos (M.triVert t y)‖ < 2 := by linarith
        have hpar : ‖M.pos (M.triVert t x) + M.pos (M.triVert t y)‖ ^ 2 +
            ‖M.pos (M.triVert t x) - M.pos (M.triVert t y)‖ ^ 2 = 4 := by
          rw [norm_add_sq_real, norm_sub_sq_real, M.pos_norm _, M.pos_norm _]; ring
        have hpos_sq : 0 < ‖M.pos (M.triVert t x) + M.pos (M.triVert t y)‖ ^ 2 := by
          nlinarith [norm_nonneg (M.pos (M.triVert t x) - M.pos (M.triVert t y))]
        exact norm_pos_iff.mpr fun h0 ↦ by rw [h0] at hpos_sq; norm_num at hpos_sq
      have hsub_mid : ∀ s : Fin 3,
          M.subPos (Sum.inr (M.toEdgeCanon (t, s))) =
            SphericalTriMesh.unitMidpoint
              (M.pos (M.triVert t (nextFin3 s)))
              (M.pos (M.triVert t (prevFin3 s))) :=
        fun s ↦ M.subdivide_canon_and_pos.2.2.2.1 (t, s)
      have hm0 := hsub_mid 0; have hm1 := hsub_mid 1; have hm2 := hsub_mid 2
      dsimp only [nextFin3, prevFin3] at hm0 hm1 hm2
      have hhalved_and_midline : ∀ (x y z : Fin 3), x ≠ y → y ≠ z → z ≠ x →
          (icoSMin (j + 1) ≤
              ‖M.pos (M.triVert t x) -
                SphericalTriMesh.unitMidpoint (M.pos (M.triVert t x)) (M.pos (M.triVert t y))‖ / 2 ∧
            ‖M.pos (M.triVert t x) -
                SphericalTriMesh.unitMidpoint (M.pos (M.triVert t x)) (M.pos (M.triVert t y))‖ / 2 ≤
              icoSMax (j + 1)) ∧
          (icoSMin (j + 1) ≤
              ‖M.pos (M.triVert t y) -
                SphericalTriMesh.unitMidpoint (M.pos (M.triVert t x)) (M.pos (M.triVert t y))‖ / 2 ∧
            ‖M.pos (M.triVert t y) -
                SphericalTriMesh.unitMidpoint (M.pos (M.triVert t x)) (M.pos (M.triVert t y))‖ / 2 ≤
              icoSMax (j + 1)) ∧
          (icoSMin (j + 1) ≤
              ‖SphericalTriMesh.unitMidpoint (M.pos (M.triVert t x)) (M.pos (M.triVert t y)) -
                SphericalTriMesh.unitMidpoint (M.pos (M.triVert t y)) (M.pos (M.triVert t z))‖ / 2 ∧
            ‖SphericalTriMesh.unitMidpoint (M.pos (M.triVert t x)) (M.pos (M.triVert t y)) -
                SphericalTriMesh.unitMidpoint (M.pos (M.triVert t y)) (M.pos (M.triVert t z))‖ / 2 ≤
              icoSMax (j + 1)) := by
        intro x y z hxy hyz hzx
        set u := M.pos (M.triVert t z)
        set v := M.pos (M.triVert t x)
        set w := M.pos (M.triVert t y)
        have hvw_pos : 0 < ‖v + w‖ := hsum_pos_of_edge x y hxy
        have hwu_pos : 0 < ‖w + u‖ := hsum_pos_of_edge y z hyz
        obtain ⟨h_half1, h_half2, hsa_ca, h_mid⟩ :=
          unitMidpoint_halfChord_sq_formulas u v w
            (M.pos_norm _) (M.pos_norm _) (M.pos_norm _) hvw_pos hwu_pos
        obtain ⟨_, _, hsb_ca, _⟩ :=
          unitMidpoint_halfChord_sq_formulas v w u
            (M.pos_norm _) (M.pos_norm _) (M.pos_norm _) hwu_pos (hsum_pos_of_edge z x hzx)
        have hsa_bd := ih t x y hxy
        have hsb_bd := ih t y z hyz
        have hsc_bd := ih t z x hzx
        have hnum_nn :
            0 ≤ (‖u - v‖ / 2) ^ 2 - (‖v + w‖ / 2 - ‖w + u‖ / 2) ^ 2 := by
          have hsq := sq_nonneg (‖SphericalTriMesh.unitMidpoint v w -
            SphericalTriMesh.unitMidpoint w u‖ / 2)
          rw [h_mid] at hsq
          have hd_pos : 0 < 4 * (‖v + w‖ / 2) * (‖w + u‖ / 2) :=
            mul_pos (mul_pos (by norm_num) (half_pos hvw_pos)) (half_pos hwu_pos)
          exact ((div_nonneg_iff.mp hsq).resolve_right fun h ↦ not_le_of_gt hd_pos h.2).1
        obtain ⟨⟨hhalf_lb, hhalf_ub⟩, ⟨hmid_lb, hmid_ub⟩⟩ :=
          icoRec_step_scalar j (‖v - w‖ / 2) (‖v + w‖ / 2) (‖w - u‖ / 2)
            (‖w + u‖ / 2) (‖u - v‖ / 2)
            (half_pos hvw_pos) (half_pos hwu_pos) hsa_ca hsb_ca hnum_nn
            hsa_bd.1 hsa_bd.2 hsb_bd.1 hsb_bd.2 hsc_bd.1 hsc_bd.2
        obtain ⟨hsn_pos, hsn_le, _, _, _, _⟩ := icoRec_lyapunov_bounds (j + 1)
        exact ⟨⟨(sq_le_sq₀ hsn_pos.le (by positivity)).mp (hhalf_lb.trans_eq h_half1.symm),
            (sq_le_sq₀ (by positivity) (hsn_pos.le.trans hsn_le)).mp (h_half1.trans_le hhalf_ub)⟩,
          ⟨(sq_le_sq₀ hsn_pos.le (by positivity)).mp (hhalf_lb.trans_eq h_half2.symm),
            (sq_le_sq₀ (by positivity) (hsn_pos.le.trans hsn_le)).mp (h_half2.trans_le hhalf_ub)⟩,
          ⟨(sq_le_sq₀ hsn_pos.le (by positivity)).mp (hmid_lb.trans_eq h_mid.symm),
            (sq_le_sq₀ (by positivity) (hsn_pos.le.trans hsn_le)).mp (h_mid.trans_le hmid_ub)⟩⟩
      have hmid_comm : ∀ x y : Fin 3,
          SphericalTriMesh.unitMidpoint (M.pos (M.triVert t x)) (M.pos (M.triVert t y)) =
            SphericalTriMesh.unitMidpoint (M.pos (M.triVert t y)) (M.pos (M.triVert t x)) :=
        fun x y ↦ by simp [SphericalTriMesh.unitMidpoint, add_comm]
      have hp012 := hhalved_and_midline 0 1 2 (by decide) (by decide) (by decide)
      have hp120 := hhalved_and_midline 1 2 0 (by decide) (by decide) (by decide)
      have hp201 := hhalved_and_midline 2 0 1 (by decide) (by decide) (by decide)
      have hp102 := hhalved_and_midline 1 0 2 (by decide) (by decide) (by decide)
      rcases ch with c | ⟨⟩
      · rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) c with rfl | rfl | rfl
        · refine hsymm_tri _ _ _ ?_ ?_ ?_
          · simp only [SphericalTriMesh.subTriVert, nextFin3, prevFin3, Fin.isValue, Fin.reduceEq,
              ↓reduceIte]
            rw [show M.subPos (Sum.inl (M.triVert t 0)) = M.pos (M.triVert t 0) from rfl, hm2]
            exact hp012.1
          · simp only [SphericalTriMesh.subTriVert, nextFin3, prevFin3, Fin.isValue, Fin.reduceEq,
              ↓reduceIte]
            rw [hm2, hm1, hmid_comm 0 1, hmid_comm 2 0]
            exact hp102.2.2
          · simp only [SphericalTriMesh.subTriVert, nextFin3, Fin.isValue, Fin.reduceEq,
              ↓reduceIte]
            rw [hm1, show M.subPos (Sum.inl (M.triVert t 0)) = M.pos (M.triVert t 0) from rfl,
              norm_sub_rev]
            exact hp201.2.1
        · refine hsymm_tri _ _ _ ?_ ?_ ?_
          · simp only [SphericalTriMesh.subTriVert, nextFin3, Fin.isValue, Fin.reduceEq,
              ↓reduceIte]
            rw [hm2, show M.subPos (Sum.inl (M.triVert t 1)) = M.pos (M.triVert t 1) from rfl,
              norm_sub_rev]
            exact hp012.2.1
          · simp only [SphericalTriMesh.subTriVert, nextFin3, prevFin3, Fin.isValue, Fin.reduceEq,
              ↓reduceIte]
            rw [show M.subPos (Sum.inl (M.triVert t 1)) = M.pos (M.triVert t 1) from rfl, hm0]
            exact hp120.1
          · simp only [SphericalTriMesh.subTriVert, nextFin3, prevFin3, Fin.isValue, Fin.reduceEq,
              ↓reduceIte]
            rw [hm0, hm2, norm_sub_rev]
            exact hp012.2.2
        · refine hsymm_tri _ _ _ ?_ ?_ ?_
          · simp only [SphericalTriMesh.subTriVert, nextFin3, prevFin3, Fin.isValue, Fin.reduceEq,
              ↓reduceIte]
            rw [hm1, hm0, norm_sub_rev]
            exact hp120.2.2
          · simp only [SphericalTriMesh.subTriVert, nextFin3, Fin.isValue, Fin.reduceEq,
              ↓reduceIte]
            rw [hm0, show M.subPos (Sum.inl (M.triVert t 2)) = M.pos (M.triVert t 2) from rfl,
              norm_sub_rev]
            exact hp120.2.1
          · simp only [SphericalTriMesh.subTriVert, nextFin3, prevFin3, Fin.isValue, Fin.reduceEq,
              ↓reduceIte]
            rw [show M.subPos (Sum.inl (M.triVert t 2)) = M.pos (M.triVert t 2) from rfl, hm1]
            exact hp201.1
      · refine hsymm_tri _ _ _ ?_ ?_ ?_
        · dsimp only [SphericalTriMesh.subTriVert]
          rw [hm0, hm1]
          exact hp120.2.2
        · dsimp only [SphericalTriMesh.subTriVert]
          rw [hm1, hm2]
          exact hp201.2.2
        · dsimp only [SphericalTriMesh.subTriVert]
          rw [hm2, hm0]
          exact hp012.2.2
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := icoRec_lyapunov_bounds k
  exact ⟨h1, h2, h3, h4, h5, h6, hmesh_ind k⟩

/-! ### 3.4. Convexity of the Mesh Cone Gauge, `geodesicIcosahedron`, and `IntrinsicDelaunay3` -/

/-- One-dimensional local-to-global midpoint convexity: any continuous function `φ : ℝ → ℝ` on
`Icc 0 1` that is locally midpoint-convex at every interior point `t ∈ Ioo 0 1` satisfies
`φ (1 / 2) ≤ (φ 0 + φ 1) / 2`. -/
private theorem midpoint_le_of_local_midpoint_convex {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Icc 0 1))
    (hloc : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ δ : ℝ, 0 < δ ∧
      ∀ h : ℝ, 0 < h → h < δ → φ t ≤ (φ (t - h) + φ (t + h)) / 2) :
    φ (1 / 2) ≤ (φ 0 + φ 1) / 2 := by
  by_contra hlt
  push Not at hlt
  let ψ : ℝ → ℝ := fun t ↦ φ t - ((1 - t) * φ 0 + t * φ 1)
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hψ1 : ψ 1 = 0 := by simp [ψ]
  have hψ_half : 0 < ψ (1 / 2) := by dsimp [ψ]; linarith
  set η := ψ (1 / 2)
  let f : ℝ → ℝ := fun t ↦ ψ t + η * t * (t - 1)
  have hf_cont : ContinuousOn f (Icc 0 1) := by
    refine hcont.sub ?_ |>.add ?_
    · exact ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).add
        (continuousOn_id.mul continuousOn_const)
    · exact (continuousOn_const.mul continuousOn_id).mul (continuousOn_id.sub continuousOn_const)
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨1 / 2, by norm_num, by norm_num⟩ hf_cont
  have hf0 : f 0 = 0 := by simp [f, hψ0]
  have hf1 : f 1 = 0 := by simp [f, hψ1]
  have hf_half : (3 / 4 : ℝ) * η = f (1 / 2) := by
    dsimp [f, η]; ring
  have ht₀_val_pos : 0 < f t₀ := by
    have hle : f (1 / 2) ≤ f t₀ := ht₀_max ⟨by norm_num, by norm_num⟩
    linarith [hψ_half, hf_half]
  have ht₀_ne0 : t₀ ≠ 0 := fun h ↦ by rw [h, hf0] at ht₀_val_pos; exact lt_irrefl 0 ht₀_val_pos
  have ht₀_ne1 : t₀ ≠ 1 := fun h ↦ by rw [h, hf1] at ht₀_val_pos; exact lt_irrefl 0 ht₀_val_pos
  have ht₀_Ioo : t₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne ht₀_mem.1 ht₀_ne0.symm, lt_of_le_of_ne ht₀_mem.2 ht₀_ne1⟩
  obtain ⟨δ, hδ_pos, hloc_t₀⟩ := hloc t₀ ht₀_Ioo
  set h := min (δ / 2) (min (t₀ / 2) ((1 - t₀) / 2))
  have hh_pos : 0 < h :=
    lt_min (half_pos hδ_pos) (lt_min (half_pos ht₀_Ioo.1) (half_pos (sub_pos.mpr ht₀_Ioo.2)))
  have hh_lt_δ : h < δ := (min_le_left _ _).trans_lt (by linarith)
  have hh_le_t : h ≤ t₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hh_le_1t : h ≤ (1 - t₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsub_mem : t₀ - h ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht₀_Ioo.1], by linarith [ht₀_Ioo.2]⟩
  have hadd_mem : t₀ + h ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht₀_Ioo.1], by linarith [ht₀_Ioo.2]⟩
  have hmax_l : f (t₀ - h) ≤ f t₀ := ht₀_max hsub_mem
  have hmax_r : f (t₀ + h) ≤ f t₀ := ht₀_max hadd_mem
  have hφ_mid := hloc_t₀ h hh_pos hh_lt_δ
  have hψ_mid : ψ t₀ ≤ (ψ (t₀ - h) + ψ (t₀ + h)) / 2 := by
    dsimp only [ψ]; linarith
  have hf_strict : f t₀ < (f (t₀ - h) + f (t₀ + h)) / 2 := by
    have hquad :
        η * ((t₀ - h) * (t₀ - h - 1) + (t₀ + h) * (t₀ + h - 1)) / 2 - η * t₀ * (t₀ - 1) =
          η * h ^ 2 := by ring
    have hηh_pos : 0 < η * h ^ 2 := mul_pos hψ_half (sq_pos_of_pos hh_pos)
    dsimp only [f]
    linarith [hψ_mid, hquad, hηh_pos]
  linarith

/-- In `Euc 3`, for any two vectors `d, p : Euc 3`, there exists a nonzero vector orthogonal to
both `d` and `p`, and for any finite family of nonzero vectors `u : α → Euc 3`, there exists a
direction `z : Euc 3` having nonzero inner product with every `u i`. -/
private theorem exists_ortho_and_generic_dir {α : Type*} [Fintype α] (d : Euc 3) (p : α → Euc 3) :
    ∃ (u : α → Euc 3) (z : Euc 3),
      (∀ i, u i ≠ 0 ∧ ⟪u i, d⟫ = 0 ∧ ⟪u i, p i⟫ = 0) ∧
      (∀ i, ⟪u i, z⟫ ≠ 0) := by
  have hex_ortho : ∀ q : Euc 3, ∃ w : Euc 3, w ≠ 0 ∧ ⟪w, d⟫ = 0 ∧ ⟪w, q⟫ = 0 := fun q ↦ by
    let S : Submodule ℝ (Euc 3) := Submodule.span ℝ ({d, q} : Set (Euc 3))
    have hfin_S : Module.finrank ℝ S ≤ 2 :=
      (finrank_span_le_card ({d, q} : Set (Euc 3))).trans (by
        simpa using Finset.card_insert_le d {q})
    have hsum := Submodule.finrank_add_finrank_orthogonal S
    rw [finrank_euclideanSpace_fin] at hsum
    have hpos_orth : 0 < Module.finrank ℝ Sᗮ := by omega
    have : Nontrivial Sᗮ := Module.nontrivial_of_finrank_pos hpos_orth
    obtain ⟨⟨w, hw_mem⟩, hw_ne_sub⟩ := exists_ne (0 : Sᗮ)
    have hw_ne : w ≠ 0 := fun h ↦ hw_ne_sub (Subtype.ext h)
    have hmem_iff := (S.mem_orthogonal' w).mp hw_mem
    exact ⟨w, hw_ne,
      hmem_iff d (Submodule.subset_span (by simp)),
      hmem_iff q (Submodule.subset_span (by simp))⟩
  choose u hu using fun i ↦ hex_ortho (p i)
  have hex_z : ∀ s : Finset α, ∃ z : Euc 3, ∀ i ∈ s, ⟪u i, z⟫ ≠ 0 := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨z₀, hz₀⟩ := ih
      by_cases ha0 : ⟪u a, z₀⟫ = 0
      · -- Perturb `z₀` to `z₀ + t • u a` with `t > 0` avoiding the finitely many roots in `s`:
        have hua_pos : 0 < ⟪u a, u a⟫ :=
          real_inner_self_pos.mpr (hu a).1
        let M_b : ℝ := ∑ i ∈ s, |⟪u i, u a⟫| / |⟪u i, z₀⟫|
        have hM_nn : 0 ≤ M_b := Finset.sum_nonneg fun _ _ ↦ by positivity
        set t : ℝ := (M_b + 1)⁻¹
        have ht_pos : 0 < t := inv_pos.mpr (by linarith)
        refine ⟨z₀ + t • u a, fun i hi ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · rw [inner_add_right, ha0, zero_add, inner_smul_right]
          exact mul_ne_zero ht_pos.ne' hua_pos.ne'
        · have hzi_ne : ⟪u i, z₀⟫ ≠ 0 := hz₀ i his
          have hzi_pos : 0 < |⟪u i, z₀⟫| := abs_pos.mpr hzi_ne
          have hrat_le : |⟪u i, u a⟫| / |⟪u i, z₀⟫| ≤ M_b :=
            Finset.single_le_sum (f := fun j ↦ |⟪u j, u a⟫| / |⟪u j, z₀⟫|)
              (fun _ _ ↦ by positivity) his
          have hmul_lt : t * |⟪u i, u a⟫| < |⟪u i, z₀⟫| := by
            have h1 : |⟪u i, u a⟫| ≤ M_b * |⟪u i, z₀⟫| := (div_le_iff₀ hzi_pos).mp hrat_le
            have h2 : M_b * |⟪u i, z₀⟫| < (M_b + 1) * |⟪u i, z₀⟫| := by nlinarith
            exact (inv_mul_lt_iff₀ (by linarith)).mpr (h1.trans_lt h2)
          intro hzero
          rw [inner_add_right, inner_smul_right] at hzero
          have habs_eq : |⟪u i, z₀⟫| = t * |⟪u i, u a⟫| := by
            have hneg : ⟪u i, z₀⟫ = -(t * ⟪u i, u a⟫) := by linarith
            rw [hneg, abs_neg, abs_mul, abs_of_pos ht_pos]
          linarith
      · exact ⟨z₀, fun i hi ↦ by
          rcases Finset.mem_insert.mp hi with rfl | his
          · exact ha0
          · exact hz₀ i his⟩
  obtain ⟨z, hz⟩ := hex_z Finset.univ
  exact ⟨u, z, hu, fun i ↦ hz i (Finset.mem_univ i)⟩

namespace SphericalTriMesh

/-- Outward affine face functional vector `w_t = faceNormalVec3 (pos (t 0)) (pos (t 1)) (pos (t 2))`
of a mesh triangle `t : M.Tri`. -/
noncomputable def triNormal (M : SphericalTriMesh) (t : M.Tri) : Euc 3 :=
  faceNormalVec3 (M.pos (M.triVert t 0)) (M.pos (M.triVert t 1)) (M.pos (M.triVert t 2))

/-- Closed simplicial radial cone $K(t) := \{x \in \mathbb{R}^3 \mid \forall s, 0 \le
\langle p_{\mathrm{next}(s)} \times p_{\mathrm{prev}(s)}, x \rangle\}$. -/
def triCone (M : SphericalTriMesh) (t : M.Tri) : Set (Euc 3) :=
  {x : Euc 3 | ∀ s : Fin 3,
    0 ≤ ⟪cross3 (M.pos (M.triVert t (nextFin3 s))) (M.pos (M.triVert t (prevFin3 s))), x⟫}

/-- Piecewise-linear cone gauge $g_M(x)$ associated to a `SphericalTriMesh`. -/
noncomputable def meshGauge (M : SphericalTriMesh) (x : Euc 3) : ℝ :=
  ⟪M.triNormal (Classical.choose (M.cone_cover x)), x⟫

/-- Cramer formulas, cone equivalence, continuity, positive homogeneity, and twin wall-jump on a
strictly acute `SphericalTriMesh`. -/
theorem meshGauge_cramer_and_basic (M : SphericalTriMesh)
    (hacute : ∀ (t : M.Tri) (i j r : Fin 3), i ≠ r → j ≠ r → i ≠ j →
      0 < ⟪M.pos (M.triVert t i) - M.pos (M.triVert t r),
        M.pos (M.triVert t j) - M.pos (M.triVert t r)⟫) :
    (∀ (t : M.Tri) (x : Euc 3),
      let det := ⟪cross3 (M.pos (M.triVert t 0)) (M.pos (M.triVert t 1)), M.pos (M.triVert t 2)⟫
      let coord : Fin 3 → ℝ := fun s ↦
        ⟪cross3 (M.pos (M.triVert t (nextFin3 s))) (M.pos (M.triVert t (prevFin3 s))), x⟫ / det
      x = (∑ s : Fin 3, coord s • M.pos (M.triVert t s)) ∧
      ⟪M.triNormal t, x⟫ = ∑ s : Fin 3, coord s ∧
      (∀ β : Fin 3 → ℝ, x = (∑ s : Fin 3, β s • M.pos (M.triVert t s)) →
        (∀ s, β s = coord s) ∧ ⟪M.triNormal t, x⟫ = ∑ s : Fin 3, β s)) ∧
    (∀ (t : M.Tri) (x : Euc 3),
      (x ∈ M.triCone t ↔ ∃ α : Fin 3 → ℝ,
        (∀ i, 0 ≤ α i) ∧ x = ∑ i : Fin 3, α i • M.pos (M.triVert t i)) ∧
      (x ∈ M.triCone t → M.meshGauge x = ⟪M.triNormal t, x⟫)) ∧
    (∀ t : M.Tri, IsClosed (M.triCone t)) ∧
    (⋃ t : M.Tri, M.triCone t) = Set.univ ∧
    Continuous M.meshGauge ∧
    (∀ v : M.Vert, M.meshGauge (M.pos v) = 1) ∧
    (∀ {c : ℝ}, 0 ≤ c → ∀ x : Euc 3, M.meshGauge (c • x) = c * M.meshGauge x) ∧
    (∀ s : M.Tri × Fin 3,
      ⟪M.triNormal s.1, M.pos (M.triVert (M.twin s).1 (M.twin s).2)⟫ < 1) := by
  have ⟨hinj_tri, hcyc_pos, htwin_neg, _, _⟩ := M.basic_props
  -- 1. Cramer formulas on every triangle `t : M.Tri`:
  have hdet2_pos : ∀ t : M.Tri,
      0 < ⟪cross3 (M.pos (M.triVert t 0)) (M.pos (M.triVert t 1)), M.pos (M.triVert t 2)⟫ :=
    fun t ↦ hcyc_pos t 2
  have hcramer_tri : ∀ (t : M.Tri) (x : Euc 3),
      let det := ⟪cross3 (M.pos (M.triVert t 0)) (M.pos (M.triVert t 1)), M.pos (M.triVert t 2)⟫
      let coord : Fin 3 → ℝ := fun s ↦
        ⟪cross3 (M.pos (M.triVert t (nextFin3 s))) (M.pos (M.triVert t (prevFin3 s))), x⟫ / det
      x = (∑ s : Fin 3, coord s • M.pos (M.triVert t s)) ∧
      ⟪M.triNormal t, x⟫ = ∑ s : Fin 3, coord s ∧
      (∀ β : Fin 3 → ℝ, x = (∑ s : Fin 3, β s • M.pos (M.triVert t s)) →
        (∀ s, β s = coord s) ∧ ⟪M.triNormal t, x⟫ = ∑ s : Fin 3, β s) := by
    intro t x
    set p0 := M.pos (M.triVert t 0)
    set p1 := M.pos (M.triVert t 1)
    set p2 := M.pos (M.triVert t 2)
    have hd_pos := hdet2_pos t
    obtain ⟨_, _, _, _, _, hc_det⟩ := cross3_cramer_and_wallJump p0 p1 p2 x
    obtain ⟨hx_exp, hw0, hw1, hw2, hw_lin, _⟩ := hc_det hd_pos.ne'
    have hx_sum : x =
        ∑ s : Fin 3,
          (⟪cross3 (M.pos (M.triVert t (nextFin3 s))) (M.pos (M.triVert t (prevFin3 s))), x⟫ /
            ⟪cross3 p0 p1, p2⟫) • M.pos (M.triVert t s) := by
      rw [Fin.sum_univ_three]
      simpa only [nextFin3, prevFin3, p0, p1, p2, add_assoc] using hx_exp
    have hw_sum : ⟪M.triNormal t, x⟫ =
        ∑ s : Fin 3,
          ⟪cross3 (M.pos (M.triVert t (nextFin3 s))) (M.pos (M.triVert t (prevFin3 s))), x⟫ /
            ⟪cross3 p0 p1, p2⟫ := by
      conv_lhs => rw [hx_exp]
      dsimp only [triNormal]
      rw [hw_lin, Fin.sum_univ_three]
      dsimp only [nextFin3, prevFin3]
    refine ⟨hx_sum, hw_sum, fun β hβ ↦ ?_⟩
    have hcoord_eq : ∀ s : Fin 3, β s =
        ⟪cross3 (M.pos (M.triVert t (nextFin3 s))) (M.pos (M.triVert t (prevFin3 s))), x⟫ /
          ⟪cross3 p0 p1, p2⟫ := fun s ↦ by
      set n_s := cross3 (M.pos (M.triVert t (nextFin3 s))) (M.pos (M.triVert t (prevFin3 s)))
      have hn_next : ⟪n_s, M.pos (M.triVert t (nextFin3 s))⟫ = 0 :=
        (cross3_cramer_and_wallJump _ _ (M.pos (M.triVert t s)) x).1
      have hn_prev : ⟪n_s, M.pos (M.triVert t (prevFin3 s))⟫ = 0 :=
        (cross3_cramer_and_wallJump _ _ (M.pos (M.triVert t s)) x).2.1
      have hn_self : ⟪n_s, M.pos (M.triVert t s)⟫ = ⟪cross3 p0 p1, p2⟫ := by
        obtain ⟨_, _, _, h4, h5, _⟩ := cross3_cramer_and_wallJump p0 p1 p2 x
        rcases (by decide : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2) s with rfl | rfl | rfl
        · exact h4
        · exact h5
        · rfl
      have hin_x : ⟪n_s, x⟫ = β s * ⟪cross3 p0 p1, p2⟫ := by
        rw [hβ, Fin.sum_univ_three, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_right, inner_smul_right]
        rcases (by decide : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2) s with rfl | rfl | rfl
        · dsimp [nextFin3, prevFin3] at hn_next hn_prev
          rw [hn_self, hn_next, hn_prev]; ring
        · dsimp [nextFin3, prevFin3] at hn_next hn_prev
          rw [hn_prev, hn_self, hn_next]; ring
        · dsimp [nextFin3, prevFin3] at hn_next hn_prev
          rw [hn_next, hn_prev, hn_self]; ring
      rw [hin_x, mul_div_cancel_right₀ _ hd_pos.ne']
    exact ⟨hcoord_eq, hw_sum.trans (Finset.sum_congr rfl fun s _ ↦ (hcoord_eq s).symm)⟩
  -- 2. Cone membership iff nonnegative combination, and well-definedness of `meshGauge`:
  have hcone_iff : ∀ (t : M.Tri) (x : Euc 3),
      x ∈ M.triCone t ↔ ∃ α : Fin 3 → ℝ,
        (∀ i, 0 ≤ α i) ∧ x = ∑ i : Fin 3, α i • M.pos (M.triVert t i) := by
    intro t x
    have hd_pos := hdet2_pos t
    obtain ⟨hx_sum, _, huniq⟩ := hcramer_tri t x
    constructor
    · intro hx
      exact ⟨_, fun s ↦ div_nonneg (hx s) hd_pos.le, hx_sum⟩
    · rintro ⟨α, hα, hx_eq⟩ s
      have hcoord := (huniq α hx_eq).1 s
      have hnn : 0 ≤ α s := hα s
      rw [hcoord, div_nonneg_iff] at hnn
      exact (hnn.resolve_right fun h ↦ not_le_of_gt hd_pos h.2).1
  have hcomb_normal_eq : ∀ {t₁ t₂ : M.Tri} {α β : Fin 3 → ℝ},
      (∀ i, 0 ≤ α i) → (∀ j, 0 ≤ β j) →
      (∑ i, α i • M.pos (M.triVert t₁ i)) = (∑ j, β j • M.pos (M.triVert t₂ j)) →
      (∑ i, α i) = (∑ j, β j) := by
    intro t₁ t₂ α β hα hβ heq
    have hmap := M.fan_support hα hβ heq
    have hterm : ∀ i : Fin 3,
        α i • M.pos (M.triVert t₁ i) =
          ∑ j : Fin 3,
            (if M.triVert t₁ i = M.triVert t₂ j then α i else 0) • M.pos (M.triVert t₂ j) :=
      fun i ↦ by
        rcases (hα i).eq_or_lt with h0 | hpos
        · simp [h0.symm]
        · obtain ⟨j, hj⟩ := hmap i hpos
          rw [Finset.sum_eq_single j]
          · simp [hj]
          · intro j' _ hne
            have hne_v : M.triVert t₁ i ≠ M.triVert t₂ j' := fun h ↦
              hne (hinj_tri t₂ (h.symm.trans hj.symm))
            simp [hne_v]
          · intro h; exact (h (Finset.mem_univ j)).elim
    have hlhs : (∑ j, β j • M.pos (M.triVert t₂ j)) =
        ∑ j, (∑ i, if M.triVert t₁ i = M.triVert t₂ j then α i else 0) •
          M.pos (M.triVert t₂ j) := by
      rw [← heq]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_smul).symm
    obtain ⟨_, _, huniq₂⟩ := hcramer_tri t₂ (∑ j, β j • M.pos (M.triVert t₂ j))
    have hb_c := (huniq₂ β rfl).1
    have ha_c := (huniq₂ _ hlhs).1
    have hcoeff : ∀ j : Fin 3,
        (∑ i, if M.triVert t₁ i = M.triVert t₂ j then α i else 0) = β j :=
      fun j ↦ (ha_c j).trans (hb_c j).symm
    calc ∑ i, α i
        = ∑ i, ∑ j, if M.triVert t₁ i = M.triVert t₂ j then α i else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rcases (hα i).eq_or_lt with h0 | hpos
          · simp [h0.symm]
          · obtain ⟨j, hj⟩ := hmap i hpos
            rw [Finset.sum_eq_single j]
            · simp [hj]
            · intro j' _ hne
              have hne_v : M.triVert t₁ i ≠ M.triVert t₂ j' := fun h ↦
                hne (hinj_tri t₂ (h.symm.trans hj.symm))
              simp [hne_v]
            · intro h; exact (h (Finset.mem_univ j)).elim
      _ = ∑ j, ∑ i, if M.triVert t₁ i = M.triVert t₂ j then α i else 0 := Finset.sum_comm
      _ = ∑ j, β j := Finset.sum_congr rfl fun j _ ↦ hcoeff j
  have hgauge_on_cone : ∀ (t : M.Tri) (x : Euc 3),
      x ∈ M.triCone t → M.meshGauge x = ⟪M.triNormal t, x⟫ := by
    intro t x hx
    obtain ⟨β, hβ, hx_β⟩ := (hcone_iff t x).mp hx
    set t₀ := Classical.choose (M.cone_cover x)
    obtain ⟨α, hα, hx_α⟩ := Classical.choose_spec (M.cone_cover x)
    have h1 := ((hcramer_tri t₀ x).2.2 α hx_α).2
    have h2 := ((hcramer_tri t x).2.2 β hx_β).2
    have hsum_eq := hcomb_normal_eq hα hβ (hx_α.symm.trans hx_β)
    change ⟪M.triNormal t₀, x⟫ = ⟪M.triNormal t, x⟫
    exact h1.trans (hsum_eq.trans h2.symm)
  -- 3. Closedness of `triCone`, continuity, vertex values, and positive homogeneity:
  have hisClosed_cone : ∀ t : M.Tri, IsClosed (M.triCone t) := fun t ↦ by
    unfold triCone
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun s ↦
      isClosed_le continuous_const (continuous_const.inner continuous_id)
  have hcone_univ : (⋃ t : M.Tri, M.triCone t) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨t, α, hα, hx⟩ := M.cone_cover x
    exact ⟨t, (hcone_iff t x).mpr ⟨α, hα, hx⟩⟩
  have hcont_gauge : Continuous M.meshGauge := by
    rw [continuous_iff_isClosed]
    intro C hC
    have hpre_eq : M.meshGauge ⁻¹' C =
        ⋃ t : M.Tri, M.triCone t ∩ ((fun x : Euc 3 ↦ ⟪M.triNormal t, x⟫) ⁻¹' C) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro hxC
        obtain ⟨t, hxt⟩ := Set.mem_iUnion.mp (hcone_univ ▸ Set.mem_univ x)
        exact ⟨t, hxt, (hgauge_on_cone t x hxt) ▸ hxC⟩
      · rintro ⟨t, hxt, hxtC⟩
        rwa [hgauge_on_cone t x hxt]
    rw [hpre_eq]
    exact isClosed_iUnion_of_finite fun t ↦
      (hisClosed_cone t).inter (hC.preimage (continuous_const.inner continuous_id))
  have hgauge_vert : ∀ v : M.Vert, M.meshGauge (M.pos v) = 1 := fun v ↦ by
    obtain ⟨t, i, rfl⟩ := M.vert_surjective v
    let α : Fin 3 → ℝ := fun j ↦ if j = i then 1 else 0
    have hsum : (∑ j : Fin 3, α j • M.pos (M.triVert t j)) = M.pos (M.triVert t i) := by
      rw [Finset.sum_eq_single i]
      · simp [α]
      · intro j _ hji; simp [α, hji]
      · intro h; exact (h (Finset.mem_univ i)).elim
    have hmem : M.pos (M.triVert t i) ∈ M.triCone t :=
      (hcone_iff t _).mpr ⟨α, fun j ↦ by dsimp [α]; split_ifs <;> norm_num, hsum.symm⟩
    rw [hgauge_on_cone t _ hmem, ((hcramer_tri t _).2.2 α hsum.symm).2]
    simp [α]
  have hgauge_smul : ∀ {c : ℝ} (hc : 0 ≤ c) (x : Euc 3),
      M.meshGauge (c • x) = c * M.meshGauge x := by
    intro c hc x
    obtain ⟨t, hxt⟩ := Set.mem_iUnion.mp (hcone_univ ▸ Set.mem_univ x)
    have hcx : c • x ∈ M.triCone t := fun s ↦ by
      rw [inner_smul_right]
      exact mul_nonneg hc (hxt s)
    rw [hgauge_on_cone t (c • x) hcx, hgauge_on_cone t x hxt, inner_smul_right]
  -- 4. Strict wall-jump across every twin half-edge `s : M.Tri × Fin 3`:
  have hwall_lt : ∀ s : M.Tri × Fin 3,
      ⟪M.triNormal s.1, M.pos (M.triVert (M.twin s).1 (M.twin s).2)⟫ < 1 := by
    rintro ⟨t, s⟩
    set v_opp := M.pos (M.triVert (M.twin (t, s)).1 (M.twin (t, s)).2)
    set p_n := M.pos (M.triVert t (nextFin3 s))
    set p_p := M.pos (M.triVert t (prevFin3 s))
    set p_s := M.pos (M.triVert t s)
    have hdet_s : 0 < ⟪cross3 p_n p_p, p_s⟫ := hcyc_pos t s
    have hopp_neg : ⟪cross3 p_n p_p, v_opp⟫ < 0 := htwin_neg (t, s)
    have hac_t : 0 < ⟪p_n - p_s, p_p - p_s⟫ :=
      hacute t (nextFin3 s) (prevFin3 s) s
        ((by decide : ∀ x : Fin 3, nextFin3 x ≠ x) s)
        ((by decide : ∀ x : Fin 3, prevFin3 x ≠ x) s)
        ((by decide : ∀ x : Fin 3, nextFin3 x ≠ prevFin3 x) s)
    have hac_opp : 0 < ⟪p_n - v_opp, p_p - v_opp⟫ := by
      have hp_n_eq : p_n = M.pos (M.triVert (M.twin (t, s)).1 (prevFin3 (M.twin (t, s)).2)) :=
        congrArg M.pos (M.twin_dst (t, s)).symm
      have hp_p_eq : p_p = M.pos (M.triVert (M.twin (t, s)).1 (nextFin3 (M.twin (t, s)).2)) :=
        congrArg M.pos (M.twin_src (t, s)).symm
      rw [hp_n_eq, hp_p_eq]
      exact hacute (M.twin (t, s)).1
        (prevFin3 (M.twin (t, s)).2) (nextFin3 (M.twin (t, s)).2) (M.twin (t, s)).2
        ((by decide : ∀ x : Fin 3, prevFin3 x ≠ x) _)
        ((by decide : ∀ x : Fin 3, nextFin3 x ≠ x) _)
        ((by decide : ∀ x : Fin 3, prevFin3 x ≠ nextFin3 x) _)
    obtain ⟨_, _, _, _, _, hc_s⟩ := cross3_cramer_and_wallJump p_n p_p p_s v_opp
    have hlt_cyc := (hc_s hdet_s.ne').2.2.2.2.2
      (M.pos_norm _) (M.pos_norm _) (M.pos_norm _) (M.pos_norm _)
      hdet_s hopp_neg hac_t hac_opp
    have hw_eq : faceNormalVec3 p_n p_p p_s = M.triNormal t := by
      apply ext_inner_right ℝ
      intro z
      obtain ⟨hz_exp, _, _, _, hw_lin_t, _⟩ :=
        (cross3_cramer_and_wallJump (M.pos (M.triVert t 0)) (M.pos (M.triVert t 1))
          (M.pos (M.triVert t 2)) z).2.2.2.2.2 (hdet2_pos t).ne'
      obtain ⟨_, hw_n, hw_p, hw_s, _, _⟩ :=
        (cross3_cramer_and_wallJump p_n p_p p_s z).2.2.2.2.2 hdet_s.ne'
      conv_lhs => rw [hz_exp]
      conv_rhs => rw [hz_exp]
      dsimp only [triNormal]
      rw [hw_lin_t, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right]
      rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) s with rfl | rfl | rfl
      · dsimp [p_n, p_p, p_s, nextFin3, prevFin3] at hw_n hw_p hw_s ⊢
        rw [hw_s, hw_n, hw_p]; ring
      · dsimp [p_n, p_p, p_s, nextFin3, prevFin3] at hw_n hw_p hw_s ⊢
        rw [hw_p, hw_s, hw_n]; ring
      · dsimp [p_n, p_p, p_s, nextFin3, prevFin3] at hw_n hw_p hw_s ⊢
        rw [hw_n, hw_p, hw_s]; ring
    rwa [← hw_eq]
  exact ⟨hcramer_tri, fun t x ↦ ⟨hcone_iff t x, hgauge_on_cone t x⟩, hisClosed_cone, hcone_univ,
    hcont_gauge, hgauge_vert, fun {c} hc x ↦ hgauge_smul hc x, hwall_lt⟩

/-- Global sublinearity of `meshGauge M` and face-normal lower bound `⟪triNormal t, x⟫ ≤
meshGauge x` (`L1978–1986`). -/
theorem meshGauge_sublinear (M : SphericalTriMesh)
    (hacute : ∀ (t : M.Tri) (i j r : Fin 3), i ≠ r → j ≠ r → i ≠ j →
      0 < ⟪M.pos (M.triVert t i) - M.pos (M.triVert t r),
        M.pos (M.triVert t j) - M.pos (M.triVert t r)⟫) :
    (∀ (x y : Euc 3) {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      M.meshGauge (a • x + b • y) ≤ a * M.meshGauge x + b * M.meshGauge y) ∧
    (∀ (t : M.Tri) (x : Euc 3), ⟪M.triNormal t, x⟫ ≤ M.meshGauge x) := by
  have ⟨hinj_tri, hcyc_pos, _, _, _⟩ := M.basic_props
  have hdet2_pos : ∀ t : M.Tri,
      0 < ⟪cross3 (M.pos (M.triVert t 0)) (M.pos (M.triVert t 1)), M.pos (M.triVert t 2)⟫ :=
    fun t ↦ hcyc_pos t 2
  obtain ⟨hcramer_tri, hcone_both, hisClosed_cone, hcone_univ,
    hcont_gauge, hgauge_vert, hgauge_smul, hwall_lt⟩ := M.meshGauge_cramer_and_basic hacute
  have hcone_iff : ∀ (t : M.Tri) (x : Euc 3),
      x ∈ M.triCone t ↔ ∃ α : Fin 3 → ℝ,
        (∀ i, 0 ≤ α i) ∧ x = ∑ i : Fin 3, α i • M.pos (M.triVert t i) :=
    fun t x ↦ (hcone_both t x).1
  have hgauge_on_cone : ∀ (t : M.Tri) (x : Euc 3),
      x ∈ M.triCone t → M.meshGauge x = ⟪M.triNormal t, x⟫ :=
    fun t x ↦ (hcone_both t x).2
  -- Local midpoint convexity of `meshGauge` away from vertex lines `⋃_v ℝ • pos v`:
  have htwo_verts_tri : ∀ (t : M.Tri) (s : Fin 3) (t'' : M.Tri),
      (∃ j₁, M.triVert t'' j₁ = M.triVert t (nextFin3 s)) →
      (∃ j₂, M.triVert t'' j₂ = M.triVert t (prevFin3 s)) →
      t'' = t ∨ t'' = (M.twin (t, s)).1 := by
    rintro t s t'' ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩
    have hnp : nextFin3 s ≠ prevFin3 s := (by decide : ∀ x : Fin 3, nextFin3 x ≠ prevFin3 x) s
    have hj_ne : j₁ ≠ j₂ := fun h ↦ hnp (hinj_tri t (hj₁.symm.trans (h ▸ hj₂)))
    obtain ⟨s'', hor⟩ : ∃ s'' : Fin 3,
        (j₁ = nextFin3 s'' ∧ j₂ = prevFin3 s'') ∨
        (j₁ = prevFin3 s'' ∧ j₂ = nextFin3 s'') :=
      (by decide : ∀ x y : Fin 3, x ≠ y → ∃ s'' : Fin 3,
        (x = nextFin3 s'' ∧ y = prevFin3 s'') ∨ (x = prevFin3 s'' ∧ y = nextFin3 s''))
        j₁ j₂ hj_ne
    rcases hor with ⟨hn, hp⟩ | ⟨hn, hp⟩
    · exact Or.inl (congrArg Prod.fst (M.edge_unique (t'', s'') (t, s) (hn ▸ hj₁) (hp ▸ hj₂)))
    · refine Or.inr (congrArg Prod.fst (M.edge_unique (t'', s'') (M.twin (t, s)) ?_ ?_))
      · rw [M.twin_src]; exact hp ▸ hj₂
      · rw [M.twin_dst]; exact hn ▸ hj₁
  have hmax_adj : ∀ (s : M.Tri × Fin 3) (z : Euc 3),
      z ∈ M.triCone s.1 ∪ M.triCone (M.twin s).1 →
      M.meshGauge z = max ⟪M.triNormal s.1, z⟫ ⟪M.triNormal (M.twin s).1, z⟫ := by
    intro s z hz
    have hdom : ∀ (u : M.Tri × Fin 3) (w : Euc 3),
        w ∈ M.triCone u.1 → ⟪M.triNormal (M.twin u).1, w⟫ ≤ ⟪M.triNormal u.1, w⟫ := by
      rintro ⟨t, a⟩ w hw
      obtain ⟨α, hα, rfl⟩ := (hcone_iff t w).mp hw
      have h1 : ⟪M.triNormal t, ∑ i, α i • M.pos (M.triVert t i)⟫ = ∑ i, α i :=
        ((hcramer_tri t _).2.2 α rfl).2
      rw [h1, inner_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [inner_smul_right]
      have hle1 : ⟪M.triNormal (M.twin (t, a)).1, M.pos (M.triVert t i)⟫ ≤ 1 := by
        by_cases hia : i = a
        · subst hia
          have hinv := M.twin_involutive (t, i)
          have hlt := hwall_lt (M.twin (t, i))
          rw [hinv] at hlt
          exact hlt.le
        · have hor : i = nextFin3 a ∨ i = prevFin3 a :=
            (by decide : ∀ x y : Fin 3, x ≠ y → x = nextFin3 y ∨ x = prevFin3 y) i a hia
          rcases hor with rfl | rfl
          · have heq_v : M.triVert t (nextFin3 a) =
                M.triVert (M.twin (t, a)).1 (prevFin3 (M.twin (t, a)).2) :=
              (M.twin_dst (t, a)).symm
            rw [heq_v, ← hgauge_on_cone (M.twin (t, a)).1 _ ?_, hgauge_vert]
            exact (hcone_iff _ _).mpr
              ⟨fun j ↦ if j = prevFin3 (M.twin (t, a)).2 then 1 else 0,
               fun j ↦ by dsimp; split_ifs <;> norm_num,
               by simp [Finset.sum_ite_eq']⟩
          · have heq_v : M.triVert t (prevFin3 a) =
                M.triVert (M.twin (t, a)).1 (nextFin3 (M.twin (t, a)).2) :=
              (M.twin_src (t, a)).symm
            rw [heq_v, ← hgauge_on_cone (M.twin (t, a)).1 _ ?_, hgauge_vert]
            exact (hcone_iff _ _).mpr
              ⟨fun j ↦ if j = nextFin3 (M.twin (t, a)).2 then 1 else 0,
               fun j ↦ by dsimp; split_ifs <;> norm_num,
               by simp [Finset.sum_ite_eq']⟩
      exact mul_le_of_le_one_right (hα i) hle1
    rcases hz with hz1 | hz2
    · rw [hgauge_on_cone s.1 z hz1, max_eq_left (hdom s z hz1)]
    · have hle2 : ⟪M.triNormal s.1, z⟫ ≤ ⟪M.triNormal (M.twin s).1, z⟫ := by
        have h := hdom (M.twin s) z hz2
        rwa [M.twin_involutive s] at h
      rw [hgauge_on_cone (M.twin s).1 z hz2, max_eq_right hle2]
  have hloc_convex : ∀ y : Euc 3,
      (∀ (v : M.Vert) (c : ℝ), y ≠ c • M.pos v) →
      ∃ r : ℝ, 0 < r ∧ ∀ z₁ ∈ Metric.ball y r, ∀ z₂ ∈ Metric.ball y r,
        M.meshGauge ((1 / 2 : ℝ) • (z₁ + z₂)) ≤ (M.meshGauge z₁ + M.meshGauge z₂) / 2 := by
    intro y hy_noline
    obtain ⟨t, α, hα, hy_eq⟩ := M.cone_cover y
    by_cases hall_pos : ∀ i : Fin 3, 0 < α i
    · let U : Set (Euc 3) := {z : Euc 3 | ∀ s : Fin 3,
        0 < ⟪cross3 (M.pos (M.triVert t (nextFin3 s))) (M.pos (M.triVert t (prevFin3 s))), z⟫}
      have hU_open : IsOpen U := by
        dsimp only [U]
        rw [Set.ofPred_forall]
        exact isOpen_iInter_of_finite fun s ↦
          isOpen_lt continuous_const (continuous_const.inner continuous_id)
      have hy_U : y ∈ U := fun s ↦ by
        have hc_s := ((hcramer_tri t y).2.2 α hy_eq).1 s
        have hpos := hall_pos s
        rw [hc_s] at hpos
        exact (div_pos_iff.mp hpos).resolve_right (fun h ↦ not_le_of_gt (hdet2_pos t) h.2.le) |>.1
      obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU_open y hy_U
      refine ⟨r, hr_pos, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
      have hz₁_c : z₁ ∈ M.triCone t := fun s ↦ (hball hz₁ s).le
      have hz₂_c : z₂ ∈ M.triCone t := fun s ↦ (hball hz₂ s).le
      have hmid_b : (1 / 2 : ℝ) • (z₁ + z₂) ∈ Metric.ball y r := by
        rw [smul_add]
        exact (convex_ball y r) hz₁ hz₂ (by norm_num) (by norm_num) (by norm_num)
      have hmid_c : (1 / 2 : ℝ) • (z₁ + z₂) ∈ M.triCone t := fun s ↦ (hball hmid_b s).le
      rw [hgauge_on_cone t _ hmid_c, hgauge_on_cone t z₁ hz₁_c, hgauge_on_cone t z₂ hz₂_c,
        inner_smul_right, inner_add_right]
      ring_nf; exact le_rfl
    · push Not at hall_pos
      obtain ⟨s, hs_le⟩ := hall_pos
      have hs0 : α s = 0 := le_antisymm hs_le (hα s)
      have hnp_pos : 0 < α (nextFin3 s) ∧ 0 < α (prevFin3 s) := by
        constructor
        · by_contra hle
          have hn0 : α (nextFin3 s) = 0 := le_antisymm (not_lt.mp hle) (hα _)
          have hy_single : y = α (prevFin3 s) • M.pos (M.triVert t (prevFin3 s)) := by
            rw [hy_eq, Fin.sum_univ_three]
            rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) s with rfl | rfl | rfl
            · dsimp [nextFin3, prevFin3] at hn0 ⊢; simp [hs0, hn0]
            · dsimp [nextFin3, prevFin3] at hn0 ⊢; simp [hs0, hn0]
            · dsimp [nextFin3, prevFin3] at hn0 ⊢; simp [hs0, hn0]
          exact hy_noline _ _ hy_single
        · by_contra hle
          have hp0 : α (prevFin3 s) = 0 := le_antisymm (not_lt.mp hle) (hα _)
          have hy_single : y = α (nextFin3 s) • M.pos (M.triVert t (nextFin3 s)) := by
            rw [hy_eq, Fin.sum_univ_three]
            rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) s with rfl | rfl | rfl
            · dsimp [nextFin3, prevFin3] at hp0 ⊢; simp [hs0, hp0]
            · dsimp [nextFin3, prevFin3] at hp0 ⊢; simp [hs0, hp0]
            · dsimp [nextFin3, prevFin3] at hp0 ⊢; simp [hs0, hp0]
          exact hy_noline _ _ hy_single
      set t' := (M.twin (t, s)).1
      let K_bad : Set (Euc 3) := ⋃ t'' ∈ (Finset.univ.filter fun u : M.Tri ↦ u ≠ t ∧ u ≠ t'),
        M.triCone t''
      have hK_closed : IsClosed K_bad := isClosed_biUnion_finset fun u _ ↦ hisClosed_cone u
      have hy_not_bad : y ∉ K_bad := by
        intro hy_mem
        obtain ⟨t'', ht''_f, hy_c⟩ := Set.mem_iUnion₂.mp hy_mem
        obtain ⟨β, hβ, hy_β⟩ := (hcone_iff t'' y).mp hy_c
        have hmap := M.fan_support hα hβ (hy_eq.symm.trans hy_β)
        have hor := htwo_verts_tri t s t'' (hmap _ hnp_pos.1) (hmap _ hnp_pos.2)
        have hne_pair := (Finset.mem_filter.mp ht''_f).2
        rcases hor with rfl | rfl
        · exact hne_pair.1 rfl
        · exact hne_pair.2 rfl
      obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl y hy_not_bad
      have hsub_union : ∀ z ∈ Metric.ball y r, z ∈ M.triCone t ∪ M.triCone t' := fun z hz ↦ by
        obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp (hcone_univ ▸ Set.mem_univ z)
        by_cases hut : u = t
        · exact Or.inl (hut ▸ hzu)
        · by_cases hut' : u = t'
          · exact Or.inr (hut' ▸ hzu)
          · exfalso
            exact hball hz (Set.mem_iUnion₂.mpr
              ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hut, hut'⟩, hzu⟩)
      refine ⟨r, hr_pos, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
      have hmid_b : (1 / 2 : ℝ) • (z₁ + z₂) ∈ Metric.ball y r := by
        rw [smul_add]
        exact (convex_ball y r) hz₁ hz₂ (by norm_num) (by norm_num) (by norm_num)
      rw [hmax_adj (t, s) _ (hsub_union _ hmid_b),
        hmax_adj (t, s) z₁ (hsub_union z₁ hz₁),
        hmax_adj (t, s) z₂ (hsub_union z₂ hz₂)]
      refine max_le ?_ ?_
      · rw [inner_smul_right, inner_add_right]
        linarith [le_max_left ⟪M.triNormal t, z₁⟫ ⟪M.triNormal t', z₁⟫,
          le_max_left ⟪M.triNormal t, z₂⟫ ⟪M.triNormal t', z₂⟫]
      · rw [inner_smul_right, inner_add_right]
        linarith [le_max_right ⟪M.triNormal t, z₁⟫ ⟪M.triNormal t', z₁⟫,
          le_max_right ⟪M.triNormal t, z₂⟫ ⟪M.triNormal t', z₂⟫]
  -- Global midpoint convexity -> sublinearity of `meshGauge`:
  have hmid_global : ∀ x y : Euc 3,
      M.meshGauge ((1 / 2 : ℝ) • (x + y)) ≤ (M.meshGauge x + M.meshGauge y) / 2 := by
    intro x y
    set d := y - x
    obtain ⟨u, z, hu_ortho, huz_ne⟩ := exists_ortho_and_generic_dir d M.pos
    set K_b : ℝ := ∑ v ∈ Finset.univ.filter (fun v : M.Vert ↦ ⟪u v, x⟫ ≠ 0),
      |⟪u v, z⟫| / |⟪u v, x⟫|
    have hK_nn : 0 ≤ K_b := Finset.sum_nonneg fun _ _ ↦ by positivity
    let εseq : ℕ → ℝ := fun n ↦ (K_b + 1 + (n : ℝ))⁻¹
    have hε_pos : ∀ n : ℕ, 0 < εseq n := fun n ↦ inv_pos.mpr (by positivity)
    have hε_tend : Tendsto εseq atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (K_b + 1) + (n : ℝ)) atTop atTop :=
        Filter.tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
      exact tendsto_inv_atTop_zero.comp h1
    have hseg_avoid : ∀ (n : ℕ) (t_param : ℝ) (v : M.Vert) (c : ℝ),
        (x + εseq n • z) + t_param • d ≠ c • M.pos v := by
      intro n t_param v c heq
      have hin := congrArg (fun w : Euc 3 ↦ ⟪u v, w⟫) heq
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
        (hu_ortho v).2.1, (hu_ortho v).2.2, mul_zero, add_zero, mul_zero] at hin
      by_cases hux0 : ⟪u v, x⟫ = 0
      · rw [hux0, zero_add] at hin
        exact mul_ne_zero (hε_pos n).ne' (huz_ne v) hin
      · have hle_K : |⟪u v, z⟫| / |⟪u v, x⟫| ≤ K_b :=
          Finset.single_le_sum (f := fun w ↦ |⟪u w, z⟫| / |⟪u w, x⟫|)
            (fun _ _ ↦ by positivity) (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hux0⟩)
        have hux_pos : 0 < |⟪u v, x⟫| := abs_pos.mpr hux0
        have hmul_le : |⟪u v, z⟫| ≤ K_b * |⟪u v, x⟫| := (div_le_iff₀ hux_pos).mp hle_K
        have hlt_abs : εseq n * |⟪u v, z⟫| < |⟪u v, x⟫| := by
          dsimp only [εseq]
          rw [inv_mul_lt_iff₀ (by positivity)]
          have hgt : K_b * |⟪u v, x⟫| < (K_b + 1 + (n : ℝ)) * |⟪u v, x⟫| := by
            have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            nlinarith only [hux_pos, hn0]
          exact hmul_le.trans_lt hgt
        have habs_eq : |⟪u v, x⟫| = εseq n * |⟪u v, z⟫| := by
          have hneg : ⟪u v, x⟫ = -(εseq n * ⟪u v, z⟫) := by linarith
          rw [hneg, abs_neg, abs_mul, abs_of_pos (hε_pos n)]
        linarith
    have hε_ineq : ∀ n : ℕ,
        M.meshGauge ((1 / 2 : ℝ) • ((x + εseq n • z) + (y + εseq n • z))) ≤
          (M.meshGauge (x + εseq n • z) + M.meshGauge (y + εseq n • z)) / 2 := by
      intro n
      set x_n := x + εseq n • z
      set y_n := y + εseq n • z
      let φ : ℝ → ℝ := fun t_p ↦ M.meshGauge (x_n + t_p • d)
      have hφ_cont : Continuous φ :=
        hcont_gauge.comp (continuous_const.add (continuous_id.smul continuous_const))
      have hφ_loc : ∀ t_p ∈ Ioo (0 : ℝ) 1, ∃ δ : ℝ, 0 < δ ∧
          ∀ h : ℝ, 0 < h → h < δ → φ t_p ≤ (φ (t_p - h) + φ (t_p + h)) / 2 := by
        intro t_p _
        obtain ⟨r, hr_pos, hball_conv⟩ := hloc_convex (x_n + t_p • d) (hseg_avoid n t_p)
        set δ := r / (‖d‖ + 1)
        have hδ_pos : 0 < δ := div_pos hr_pos (by positivity)
        refine ⟨δ, hδ_pos, fun h hh_pos hh_lt ↦ ?_⟩
        have hhd_lt : h * ‖d‖ < r := by
          have h1 : h * (‖d‖ + 1) < r := (lt_div_iff₀ (by positivity : 0 < ‖d‖ + 1)).mp hh_lt
          have hd_nn := norm_nonneg d
          nlinarith only [h1, hh_pos, hd_nn]
        have hm_ball : x_n + (t_p - h) • d ∈ Metric.ball (x_n + t_p • d) r := by
          rw [Metric.mem_ball, dist_eq_norm,
            show (x_n + (t_p - h) • d) - (x_n + t_p • d) = (-h) • d by module,
            norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hh_pos]
          exact hhd_lt
        have hp_ball : x_n + (t_p + h) • d ∈ Metric.ball (x_n + t_p • d) r := by
          rw [Metric.mem_ball, dist_eq_norm,
            show (x_n + (t_p + h) • d) - (x_n + t_p • d) = h • d by module,
            norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos]
          exact hhd_lt
        have hmid_pt : (1 / 2 : ℝ) • ((x_n + (t_p - h) • d) + (x_n + (t_p + h) • d)) =
            x_n + t_p • d := by module
        have hineq := hball_conv _ hm_ball _ hp_ball
        rwa [hmid_pt] at hineq
      have hres := midpoint_le_of_local_midpoint_convex hφ_cont.continuousOn hφ_loc
      have h0_eq : x_n + (0 : ℝ) • d = x_n := by simp
      have h1_eq : x_n + (1 : ℝ) • d = y_n := by dsimp [x_n, y_n, d]; module
      have hhalf_eq : x_n + (1 / 2 : ℝ) • d = (1 / 2 : ℝ) • (x_n + y_n) := by
        dsimp [x_n, y_n, d]; module
      dsimp only [φ] at hres
      rwa [h0_eq, h1_eq, hhalf_eq] at hres
    have htend_x : Tendsto (fun n ↦ x + εseq n • z) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.add (hε_tend.smul_const z)
    have htend_y : Tendsto (fun n ↦ y + εseq n • z) atTop (𝓝 y) := by
      simpa using tendsto_const_nhds.add (hε_tend.smul_const z)
    have htend_lhs :
        Tendsto (fun n ↦ M.meshGauge ((1 / 2 : ℝ) • ((x + εseq n • z) + (y + εseq n • z))))
          atTop (𝓝 (M.meshGauge ((1 / 2 : ℝ) • (x + y)))) :=
      hcont_gauge.continuousAt.tendsto.comp ((htend_x.add htend_y).const_smul (1 / 2 : ℝ))
    have htend_rhs :
        Tendsto (fun n ↦ (M.meshGauge (x + εseq n • z) + M.meshGauge (y + εseq n • z)) / 2)
          atTop (𝓝 ((M.meshGauge x + M.meshGauge y) / 2)) :=
      ((hcont_gauge.continuousAt.tendsto.comp htend_x).add
        (hcont_gauge.continuousAt.tendsto.comp htend_y)).div_const 2
    exact le_of_tendsto_of_tendsto htend_lhs htend_rhs (Filter.Eventually.of_forall hε_ineq)
  have hsublin : ∀ (x y : Euc 3) {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      M.meshGauge (a • x + b • y) ≤ a * M.meshGauge x + b * M.meshGauge y := by
    intro x y a b ha hb
    have h2 : a • x + b • y = (2 : ℝ) • ((1 / 2 : ℝ) • (a • x + b • y)) := by module
    calc M.meshGauge (a • x + b • y)
        = M.meshGauge ((2 : ℝ) • ((1 / 2 : ℝ) • (a • x + b • y))) := congrArg _ h2
      _ = 2 * M.meshGauge ((1 / 2 : ℝ) • (a • x + b • y)) := hgauge_smul zero_le_two _
      _ ≤ 2 * ((M.meshGauge (a • x) + M.meshGauge (b • y)) / 2) :=
          mul_le_mul_of_nonneg_left (hmid_global (a • x) (b • y)) zero_le_two
      _ = M.meshGauge (a • x) + M.meshGauge (b • y) := by ring
      _ = a * M.meshGauge x + b * M.meshGauge y := by
          rw [hgauge_smul ha x, hgauge_smul hb y]
  have hnormal_le_gauge : ∀ (t : M.Tri) (x : Euc 3), ⟪M.triNormal t, x⟫ ≤ M.meshGauge x := by
    intro t x
    let x₀ : Euc 3 := ∑ i : Fin 3, (1 : ℝ) • M.pos (M.triVert t i)
    let U : Set (Euc 3) := {z : Euc 3 | ∀ s : Fin 3,
      0 < ⟪cross3 (M.pos (M.triVert t (nextFin3 s))) (M.pos (M.triVert t (prevFin3 s))), z⟫}
    have hU_open : IsOpen U := by
      dsimp only [U]
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun s ↦
        isOpen_lt continuous_const (continuous_const.inner continuous_id)
    have hx₀_U : x₀ ∈ U := fun s ↦ by
      have hc_s := ((hcramer_tri t x₀).2.2 (fun _ ↦ 1) rfl).1 s
      have h1_pos : (0 : ℝ) < 1 := one_pos
      rw [hc_s] at h1_pos
      exact (div_pos_iff.mp h1_pos).resolve_right (fun h ↦ not_le_of_gt (hdet2_pos t) h.2.le) |>.1
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀_U
    set δ := min (1 / 2) (r / (2 * (‖x - x₀‖ + 1)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hr_pos (by positivity))
    have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hz_ball : (1 - δ) • x₀ + δ • x ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_eq_norm,
        show ((1 - δ) • x₀ + δ • x) - x₀ = δ • (x - x₀) by module,
        norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
      have hδ_le : δ ≤ r / (2 * (‖x - x₀‖ + 1)) := min_le_right _ _
      have h1 : δ * ‖x - x₀‖ ≤ (r / (2 * (‖x - x₀‖ + 1))) * (‖x - x₀‖ + 1) :=
        mul_le_mul hδ_le (by linarith) (norm_nonneg _) (by positivity)
      have h2 : (r / (2 * (‖x - x₀‖ + 1))) * (‖x - x₀‖ + 1) = r / 2 := by
        field_simp [(show 0 < ‖x - x₀‖ + 1 by positivity).ne']
      linarith
    have hz_cone : (1 - δ) • x₀ + δ • x ∈ M.triCone t := fun s ↦ (hball hz_ball s).le
    have hconv_ineq := hsublin x₀ x (sub_nonneg.mpr hδ_lt1.le) hδ_pos.le
    rw [hgauge_on_cone t _ hz_cone, inner_add_right, inner_smul_right, inner_smul_right,
      hgauge_on_cone t x₀ (fun s ↦ (hx₀_U s).le)] at hconv_ineq
    have hsub_pos : δ * ⟪M.triNormal t, x⟫ ≤ δ * M.meshGauge x := by linarith
    exact le_of_mul_le_mul_left hsub_pos hδ_pos
  exact ⟨fun x y {a b} ha hb ↦ hsublin x y ha hb, hnormal_le_gauge⟩

/-- Strict wall inequality `⟪triNormal t, pos v⟫ < 1` for every vertex `v` outside triangle `t`
(`L1982–1986`). -/
theorem meshGauge_sublinear_and_strict_wall (M : SphericalTriMesh)
    (hacute : ∀ (t : M.Tri) (i j r : Fin 3), i ≠ r → j ≠ r → i ≠ j →
      0 < ⟪M.pos (M.triVert t i) - M.pos (M.triVert t r),
        M.pos (M.triVert t j) - M.pos (M.triVert t r)⟫) :
    (∀ (x y : Euc 3) {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      M.meshGauge (a • x + b • y) ≤ a * M.meshGauge x + b * M.meshGauge y) ∧
    (∀ (t : M.Tri) (x : Euc 3), ⟪M.triNormal t, x⟫ ≤ M.meshGauge x) ∧
    (∀ (t : M.Tri) (v : M.Vert), (∀ i : Fin 3, M.triVert t i ≠ v) →
      ⟪M.triNormal t, M.pos v⟫ < 1) := by
  have ⟨hinj_tri, _, _, _, _⟩ := M.basic_props
  obtain ⟨hcramer_tri, hcone_both, hisClosed_cone, hcone_univ,
    _, hgauge_vert, _, hwall_lt⟩ := M.meshGauge_cramer_and_basic hacute
  obtain ⟨hsublin, hnormal_le_gauge⟩ := M.meshGauge_sublinear hacute
  have hcone_iff : ∀ (t : M.Tri) (x : Euc 3),
      x ∈ M.triCone t ↔ ∃ α : Fin 3 → ℝ,
        (∀ i, 0 ≤ α i) ∧ x = ∑ i : Fin 3, α i • M.pos (M.triVert t i) :=
    fun t x ↦ (hcone_both t x).1
  have hgauge_on_cone : ∀ (t : M.Tri) (x : Euc 3),
      x ∈ M.triCone t → M.meshGauge x = ⟪M.triNormal t, x⟫ :=
    fun t x ↦ (hcone_both t x).2
  -- Strict inequality `⟪triNormal t, pos v⟫ < 1` for `v ∉ range (triVert t)`:
  have hstrict_not_mem : ∀ (t : M.Tri) (v : M.Vert),
      (∀ i : Fin 3, M.triVert t i ≠ v) → ⟪M.triNormal t, M.pos v⟫ < 1 := by
    intro t v hv_not
    have hle1 : ⟪M.triNormal t, M.pos v⟫ ≤ 1 :=
      (hnormal_le_gauge t (M.pos v)).trans_eq (hgauge_vert v)
    refine lt_of_le_of_ne hle1 fun heq1 ↦ ?_
    obtain ⟨hxv_sum, _, huniq_v⟩ := hcramer_tri t (M.pos v)
    set c : Fin 3 → ℝ := fun s ↦
      ⟪cross3 (M.pos (M.triVert t (nextFin3 s))) (M.pos (M.triVert t (prevFin3 s))), M.pos v⟫ /
        ⟪cross3 (M.pos (M.triVert t 0)) (M.pos (M.triVert t 1)), M.pos (M.triVert t 2)⟫
    -- Not all `c s ≥ 0`, else `fan_support` gives `v ∈ range (triVert t)`:
    have hex_neg : ∃ s₀ : Fin 3, c s₀ < 0 := by
      by_contra hall_nn
      push Not at hall_nn
      obtain ⟨t_v, i_v, hv_eq⟩ := M.vert_surjective v
      let β_v : Fin 3 → ℝ := fun j ↦ if j = i_v then 1 else 0
      have hβ_sum : (∑ j, β_v j • M.pos (M.triVert t_v j)) = M.pos v := by
        rw [Finset.sum_eq_single i_v]
        · simp [β_v, hv_eq]
        · intro j _ hne; simp [β_v, hne]
        · intro h; exact (h (Finset.mem_univ i_v)).elim
      obtain ⟨j_t, hj_t⟩ := M.fan_support
        (fun j ↦ by dsimp [β_v]; split_ifs <;> norm_num) hall_nn
        (hβ_sum.trans hxv_sum) i_v (by simp [β_v])
      exact hv_not j_t (hj_t.trans hv_eq)
    obtain ⟨s₀, hcs₀_neg⟩ := hex_neg
    let a : Fin 3 → ℝ := fun i ↦ if i = s₀ then 1 else 1 + 2 * |c i| / (-c s₀)
    have ha_pos : ∀ i : Fin 3, 0 < a i := fun i ↦ by
      dsimp only [a]
      split_ifs
      · exact one_pos
      · have hneg_pos : 0 < -c s₀ := neg_pos.mpr hcs₀_neg
        positivity
    let x₀' : Euc 3 := ∑ i : Fin 3, a i • M.pos (M.triVert t i)
    have hx₀'_cone : x₀' ∈ M.triCone t := (hcone_iff t x₀').mpr ⟨a, fun i ↦ (ha_pos i).le, rfl⟩
    have hx₀'_gauge : M.meshGauge x₀' = ⟪M.triNormal t, x₀'⟫ := hgauge_on_cone t x₀' hx₀'_cone
    set lam₀ : ℝ := 1 / (1 - c s₀)
    have h1mc_pos : 1 < 1 - c s₀ := by linarith
    have hlam₀_pos : 0 < lam₀ := div_pos one_pos (by linarith)
    have hlam₀_lt1 : lam₀ < 1 := (div_lt_one (by linarith)).mpr h1mc_pos
    let b : Fin 3 → ℝ := fun i ↦ (1 - lam₀) * a i + lam₀ * c i
    have hbs₀ : b s₀ = 0 := by
      dsimp only [b, a, lam₀]
      simp only [↓reduceIte]
      field_simp [(show 1 - c s₀ ≠ 0 by linarith)]; ring
    have hb_ne_pos : ∀ i : Fin 3, i ≠ s₀ → 0 < b i := fun i hi ↦ by
      dsimp only [b, a, lam₀]
      simp only [hi, ↓reduceIte]
      have hneg_pos : 0 < -c s₀ := neg_pos.mpr hcs₀_neg
      have h1ml : 1 - 1 / (1 - c s₀) = (-c s₀) / (1 - c s₀) := by
        field_simp [(show 1 - c s₀ ≠ 0 by linarith)]; ring
      rw [h1ml]
      have hsimp : ((-c s₀) / (1 - c s₀)) * (1 + 2 * |c i| / (-c s₀)) +
          (1 / (1 - c s₀)) * c i = (-c s₀ + 2 * |c i| + c i) / (1 - c s₀) := by
        have hmul : (-c s₀) * (1 + 2 * |c i| / (-c s₀)) = -c s₀ + 2 * |c i| := by
          rw [mul_add, mul_one, mul_div_cancel₀ _ hneg_pos.ne']
        calc ((-c s₀) / (1 - c s₀)) * (1 + 2 * |c i| / (-c s₀)) + (1 / (1 - c s₀)) * c i
            = ((-c s₀) * (1 + 2 * |c i| / (-c s₀))) / (1 - c s₀) + c i / (1 - c s₀) := by ring
          _ = (-c s₀ + 2 * |c i| + c i) / (1 - c s₀) := by rw [hmul]; ring
      rw [hsimp]
      refine div_pos ?_ (by linarith)
      have habs : -|c i| ≤ c i := neg_abs_le (c i)
      have habs_nn : 0 ≤ |c i| := abs_nonneg (c i)
      linarith
    have hb_nn : ∀ i : Fin 3, 0 ≤ b i := fun i ↦ by
      by_cases hi : i = s₀
      · rw [hi, hbs₀]
      · exact (hb_ne_pos i hi).le
    set z₀ : Euc 3 := (1 - lam₀) • x₀' + lam₀ • M.pos v
    have hz₀_sum : z₀ = ∑ i : Fin 3, b i • M.pos (M.triVert t i) := by
      dsimp only [z₀, x₀', b]
      conv_lhs => rw [hxv_sum]
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, smul_smul, ← add_smul]
    -- `z₀` lies on the open wall `(t, s₀)`, hence away from all `triCone t''` for `t'' ∉ {t, t'}`:
    set t' := (M.twin (t, s₀)).1
    have htwo_verts_tri : ∀ (t'' : M.Tri),
        (∃ j₁, M.triVert t'' j₁ = M.triVert t (nextFin3 s₀)) →
        (∃ j₂, M.triVert t'' j₂ = M.triVert t (prevFin3 s₀)) →
        t'' = t ∨ t'' = t' := by
      rintro t'' ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩
      have hnp : nextFin3 s₀ ≠ prevFin3 s₀ := (by decide : ∀ x : Fin 3, nextFin3 x ≠ prevFin3 x) s₀
      have hj_ne : j₁ ≠ j₂ := fun h ↦ hnp (hinj_tri t (hj₁.symm.trans (h ▸ hj₂)))
      obtain ⟨s'', hor⟩ : ∃ s'' : Fin 3,
          (j₁ = nextFin3 s'' ∧ j₂ = prevFin3 s'') ∨
          (j₁ = prevFin3 s'' ∧ j₂ = nextFin3 s'') :=
        (by decide : ∀ x y : Fin 3, x ≠ y → ∃ s'' : Fin 3,
          (x = nextFin3 s'' ∧ y = prevFin3 s'') ∨ (x = prevFin3 s'' ∧ y = nextFin3 s''))
          j₁ j₂ hj_ne
      rcases hor with ⟨hn, hp⟩ | ⟨hn, hp⟩
      · exact Or.inl (congrArg Prod.fst (M.edge_unique (t'', s'') (t, s₀) (hn ▸ hj₁) (hp ▸ hj₂)))
      · refine Or.inr (congrArg Prod.fst (M.edge_unique (t'', s'') (M.twin (t, s₀)) ?_ ?_))
        · rw [M.twin_src]; exact hp ▸ hj₂
        · rw [M.twin_dst]; exact hn ▸ hj₁
    let K_bad : Set (Euc 3) := ⋃ u ∈ (Finset.univ.filter fun u : M.Tri ↦ u ≠ t ∧ u ≠ t'),
      M.triCone u
    have hK_closed : IsClosed K_bad := isClosed_biUnion_finset fun u _ ↦ hisClosed_cone u
    have hz₀_not_bad : z₀ ∉ K_bad := by
      intro hmem
      obtain ⟨t'', ht''_f, hz_c⟩ := Set.mem_iUnion₂.mp hmem
      obtain ⟨β, hβ, hz_β⟩ := (hcone_iff t'' z₀).mp hz_c
      have hmap := M.fan_support hb_nn hβ (hz₀_sum.symm.trans hz_β)
      have hn_pos := hb_ne_pos (nextFin3 s₀) ((by decide : ∀ x : Fin 3, nextFin3 x ≠ x) s₀)
      have hp_pos := hb_ne_pos (prevFin3 s₀) ((by decide : ∀ x : Fin 3, prevFin3 x ≠ x) s₀)
      have hor := htwo_verts_tri t'' (hmap _ hn_pos) (hmap _ hp_pos)
      have hne_pair := (Finset.mem_filter.mp ht''_f).2
      rcases hor with rfl | rfl
      · exact hne_pair.1 rfl
      · exact hne_pair.2 rfl
    obtain ⟨r_b, hrb_pos, hball_b⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl z₀ hz₀_not_bad
    set δ := min ((1 - lam₀) / 2) (r_b / (2 * (‖M.pos v - x₀'‖ + 1)))
    have hδ_pos : 0 < δ :=
      lt_min (half_pos (sub_pos.mpr hlam₀_lt1)) (div_pos hrb_pos (by positivity))
    set lam₁ := lam₀ + δ
    have hlam₁_pos : 0 < lam₁ := add_pos hlam₀_pos hδ_pos
    have hlam₁_lt1 : lam₁ < 1 := by
      have hle : δ ≤ (1 - lam₀) / 2 := min_le_left _ _
      dsimp [lam₁]; linarith
    set z₁ : Euc 3 := (1 - lam₁) • x₀' + lam₁ • M.pos v
    have hz₁_ball : z₁ ∈ Metric.ball z₀ r_b := by
      rw [Metric.mem_ball, dist_eq_norm,
        show z₁ - z₀ = δ • (M.pos v - x₀') by dsimp [z₁, z₀, lam₁]; module,
        norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
      have hle : δ ≤ r_b / (2 * (‖M.pos v - x₀'‖ + 1)) := min_le_right _ _
      have h1 : δ * ‖M.pos v - x₀'‖ ≤
          (r_b / (2 * (‖M.pos v - x₀'‖ + 1))) * (‖M.pos v - x₀'‖ + 1) :=
        mul_le_mul hle (by linarith) (norm_nonneg _) (by positivity)
      have h2 : (r_b / (2 * (‖M.pos v - x₀'‖ + 1))) * (‖M.pos v - x₀'‖ + 1) = r_b / 2 := by
        field_simp [(show 0 < ‖M.pos v - x₀'‖ + 1 by positivity).ne']
      linarith
    -- `z₁ ∉ triCone t` because its `s₀`-coordinate in `t` is `-δ (1 - c s₀) < 0`:
    have hz₁_not_t : z₁ ∉ M.triCone t := by
      intro hz₁_t
      obtain ⟨β₁, hβ₁, hz₁_β⟩ := (hcone_iff t z₁).mp hz₁_t
      let b₁ : Fin 3 → ℝ := fun i ↦ (1 - lam₁) * a i + lam₁ * c i
      have hz₁_b₁ : z₁ = ∑ i : Fin 3, b₁ i • M.pos (M.triVert t i) := by
        dsimp only [z₁, x₀', b₁]
        conv_lhs => rw [hxv_sum]
        rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, smul_smul, ← add_smul]
      have hc_eq : β₁ s₀ = b₁ s₀ :=
        (((hcramer_tri t z₁).2.2 β₁ hz₁_β).1 s₀).trans
          (((hcramer_tri t z₁).2.2 b₁ hz₁_b₁).1 s₀).symm
      have hb₁_neg : b₁ s₀ < 0 := by
        dsimp only [b₁, a, lam₁]
        simp only [↓reduceIte]
        have hcalc : (1 - (lam₀ + δ)) * 1 + (lam₀ + δ) * c s₀ =
            ((1 - lam₀) * 1 + lam₀ * c s₀) - δ * (1 - c s₀) := by ring
        have h0 : (1 - lam₀) * 1 + lam₀ * c s₀ = b s₀ := by
          dsimp [b, a]; simp
        rw [hcalc, h0, hbs₀, zero_sub, neg_lt_zero]
        exact mul_pos hδ_pos (by linarith)
      linarith [hβ₁ s₀, hc_eq, hb₁_neg]
    -- Hence `z₁ ∈ triCone t'`:
    have hz₁_t' : z₁ ∈ M.triCone t' := by
      obtain ⟨u, hzu⟩ := Set.mem_iUnion.mp (hcone_univ ▸ Set.mem_univ z₁)
      by_cases hut : u = t
      · exact (hz₁_not_t (hut ▸ hzu)).elim
      · by_cases hut' : u = t'
        · exact hut' ▸ hzu
        · exfalso
          exact hball_b hz₁_ball (Set.mem_iUnion₂.mpr
            ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hut, hut'⟩, hzu⟩)
    -- Express `z₁ = ∑ j, γ j • pos (triVert t' j)` (`γ ≥ 0`): `γ ((twin (t, s₀)).2) > 0`!
    obtain ⟨γ, hγ_nn, hz₁_γ⟩ := (hcone_iff t' z₁).mp hz₁_t'
    set s' := (M.twin (t, s₀)).2
    have hγ_opp_pos : 0 < γ s' := by
      refine lt_of_le_of_ne (hγ_nn s') fun h0 ↦ hz₁_not_t ?_
      have h0' : γ s' = 0 := h0.symm
      have hsrc : M.triVert t' (nextFin3 s') = M.triVert t (prevFin3 s₀) := M.twin_src (t, s₀)
      have hdst : M.triVert t' (prevFin3 s') = M.triVert t (nextFin3 s₀) := M.twin_dst (t, s₀)
      let α_back : Fin 3 → ℝ := fun i ↦
        if i = nextFin3 s₀ then γ (prevFin3 s')
        else if i = prevFin3 s₀ then γ (nextFin3 s') else 0
      have hα_nn : ∀ i : Fin 3, 0 ≤ α_back i := fun i ↦ by
        dsimp only [α_back]
        split_ifs
        · exact hγ_nn _
        · exact hγ_nn _
        · exact le_rfl
      refine (hcone_iff t z₁).mpr ⟨α_back, hα_nn, ?_⟩
      have hcyc_sum : ∀ (a : Fin 3) (f : Fin 3 → Euc 3),
          (∑ j : Fin 3, f j) = f a + f (nextFin3 a) + f (prevFin3 a) := fun a f ↦ by
        rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) a with rfl | rfl | rfl
        · rw [Fin.sum_univ_three]; rfl
        · rw [Fin.sum_univ_three]; dsimp only [nextFin3, prevFin3]; abel
        · rw [Fin.sum_univ_three]; dsimp only [nextFin3, prevFin3]; abel
      have hα_s0 : α_back s₀ = 0 := by
        dsimp only [α_back]
        rw [ite_eq_right ((by decide : ∀ x : Fin 3, x ≠ nextFin3 x) s₀),
          ite_eq_right ((by decide : ∀ x : Fin 3, x ≠ prevFin3 x) s₀)]
      have hα_n : α_back (nextFin3 s₀) = γ (prevFin3 s') := by simp [α_back]
      have hα_p : α_back (prevFin3 s₀) = γ (nextFin3 s') := by
        dsimp only [α_back]
        rw [ite_eq_right ((by decide : ∀ x : Fin 3, prevFin3 x ≠ nextFin3 x) s₀), ite_eq_left rfl]
      rw [hz₁_γ, hcyc_sum s', hcyc_sum s₀, h0', hsrc, hdst, hα_s0, hα_n, hα_p]
      module
    -- Strict inequality on `z₁`: `⟪triNormal t, z₁⟫ < ∑ j, γ j = meshGauge z₁ ≤ ⟪triNormal t, z₁⟫`!
    have hgauge_z₁ : M.meshGauge z₁ = ∑ j : Fin 3, γ j :=
      (hgauge_on_cone t' z₁ hz₁_t').trans (((hcramer_tri t' z₁).2.2 γ hz₁_γ).2)
    have hin_z₁_lt : ⟪M.triNormal t, z₁⟫ < ∑ j : Fin 3, γ j := by
      conv_lhs => rw [hz₁_γ]
      rw [inner_sum]
      refine Finset.sum_lt_sum (fun j _ ↦ ?_) ⟨s', Finset.mem_univ s', ?_⟩
      · rw [inner_smul_right]
        have hle1 : ⟪M.triNormal t, M.pos (M.triVert t' j)⟫ ≤ 1 :=
          (hnormal_le_gauge t _).trans_eq (hgauge_vert _)
        exact mul_le_mul_of_nonneg_left hle1 (hγ_nn j) |>.trans_eq (mul_one _)
      · rw [inner_smul_right]
        have hlt1 : ⟪M.triNormal t, M.pos (M.triVert t' s')⟫ < 1 := hwall_lt (t, s₀)
        exact (mul_lt_mul_of_pos_left hlt1 hγ_opp_pos).trans_eq (mul_one _)
    have hconv_z₁ : M.meshGauge z₁ ≤ ⟪M.triNormal t, z₁⟫ := by
      calc M.meshGauge z₁
          ≤ (1 - lam₁) * M.meshGauge x₀' + lam₁ * M.meshGauge (M.pos v) :=
            hsublin x₀' (M.pos v) (sub_nonneg.mpr hlam₁_lt1.le) hlam₁_pos.le
        _ = (1 - lam₁) * ⟪M.triNormal t, x₀'⟫ + lam₁ * ⟪M.triNormal t, M.pos v⟫ := by
            rw [hx₀'_gauge, hgauge_vert v, heq1]
        _ = ⟪M.triNormal t, z₁⟫ := by
            dsimp only [z₁]
            rw [inner_add_right, inner_smul_right, inner_smul_right]
    linarith [hgauge_z₁, hin_z₁_lt, hconv_z₁]
  exact ⟨fun x y {a b} ha hb ↦ hsublin x y ha hb, hnormal_le_gauge, hstrict_not_mem⟩

end SphericalTriMesh

/-- Strict acuteness ($\cos \theta > 1 / 12 > 0$, $\theta < \pi / 2$) and exact spherical
circumradius support lower bound $\|w_t\|_2^{-1} \ge \sqrt{1 - \frac{4}{3}(S_k^{\mathrm{rec}})^2}$
on every triangle of `icosahedronMesh k` (`L1974–1977`, `L2135`). -/
theorem icosahedronMesh_acute_and_support (k : ℕ) :
    (∀ (t : (icosahedronMesh k).Tri) (i j r : Fin 3), i ≠ r → j ≠ r → i ≠ j →
      1 / 12 < Real.cos (InnerProductGeometry.angle
        ((icosahedronMesh k).pos ((icosahedronMesh k).triVert t i) -
          (icosahedronMesh k).pos ((icosahedronMesh k).triVert t r))
        ((icosahedronMesh k).pos ((icosahedronMesh k).triVert t j) -
          (icosahedronMesh k).pos ((icosahedronMesh k).triVert t r))) ∧
      0 < ⟪(icosahedronMesh k).pos ((icosahedronMesh k).triVert t i) -
            (icosahedronMesh k).pos ((icosahedronMesh k).triVert t r),
          (icosahedronMesh k).pos ((icosahedronMesh k).triVert t j) -
            (icosahedronMesh k).pos ((icosahedronMesh k).triVert t r)⟫ ∧
      InnerProductGeometry.angle
        ((icosahedronMesh k).pos ((icosahedronMesh k).triVert t i) -
          (icosahedronMesh k).pos ((icosahedronMesh k).triVert t r))
        ((icosahedronMesh k).pos ((icosahedronMesh k).triVert t j) -
          (icosahedronMesh k).pos ((icosahedronMesh k).triVert t r)) < Real.pi / 2) ∧
    (∀ t : (icosahedronMesh k).Tri,
      let w_t := (icosahedronMesh k).triNormal t
      0 < ‖w_t‖ ∧
      Real.sqrt (1 - (4 / 3 : ℝ) * icoSMax k ^ 2) ≤ ‖w_t‖⁻¹ ∧
      ‖w_t‖⁻¹ ≤ 1) := by
  obtain ⟨hs_pos, hs_le_S, hS_lt_35, _, _, hrho_lt, hchords⟩ :=
    icoRec_bounds_and_mesh_halfChords k
  set M := icosahedronMesh k
  have hrho_ge1 : 1 ≤ icoRho k := by
    dsimp [icoRho]; exact (one_le_div hs_pos).mpr hs_le_S
  have hS_eq_rho : icoSMax k = icoRho k * icoSMin k := by
    dsimp [icoRho]; rw [div_mul_cancel₀ _ hs_pos.ne']
  -- Helper 1: for any Euclidean vectors `u, v` with `2 s_k ≤ ‖u‖, ‖v‖` and `‖u - v‖ ≤ 2 S_k`,
  -- `1 / 12 < cos (angle u v)`!
  have hacute_uv : ∀ (u v : Euc 3),
      2 * icoSMin k ≤ ‖u‖ → 2 * icoSMin k ≤ ‖v‖ → ‖u - v‖ ≤ 2 * icoSMax k →
      1 / 12 < Real.cos (InnerProductGeometry.angle u v) ∧
      0 < ⟪u, v⟫ ∧
      InnerProductGeometry.angle u v < Real.pi / 2 := by
    intro u v hu_lb hv_lb huv_ub
    set l := 2 * icoSMin k
    set ρ := icoRho k
    have hl_pos : 0 < l := by dsimp [l]; positivity
    have hu_pos : 0 < ‖u‖ := hl_pos.trans_le hu_lb
    have hv_pos : 0 < ‖v‖ := hl_pos.trans_le hv_lb
    set d_u := ‖u‖ - l
    set d_v := ‖v‖ - l
    have hdu_nn : 0 ≤ d_u := sub_nonneg.mpr hu_lb
    have hdv_nn : 0 ≤ d_v := sub_nonneg.mpr hv_lb
    have hu_eq : ‖u‖ = l + d_u := by dsimp [d_u]; ring
    have hv_eq : ‖v‖ = l + d_v := by dsimp [d_v]; ring
    have huv_sq : ‖u - v‖ ^ 2 ≤ (ρ * l) ^ 2 := by
      have hL : 2 * icoSMax k = ρ * l := by dsimp [l, ρ]; rw [hS_eq_rho]; ring
      exact pow_le_pow_left₀ (norm_nonneg _) (huv_ub.trans_eq hL) 2
    have h2_rho_pos : 0 < 2 - ρ ^ 2 := by
      have hsq : ρ ^ 2 < (4 / 3 : ℝ) ^ 2 := pow_lt_pow_left₀ hrho_lt (by linarith) (by decide)
      linarith
    have hinner_id : 2 * ⟪u, v⟫ = ‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2 := by
      have := norm_sub_sq_real u v; linarith
    -- Exact polynomial SOS showing `(2 - ρ^2) ‖u‖ ‖v‖ ≤ ρ (‖u‖^2 + ‖v‖^2 - (ρ l)^2)`:
    have hsos : (2 - ρ ^ 2) * (‖u‖ * ‖v‖) ≤ ρ * (‖u‖ ^ 2 + ‖v‖ ^ 2 - (ρ * l) ^ 2) := by
      rw [hu_eq, hv_eq]
      have hid :
          ρ * ((l + d_u) ^ 2 + (l + d_v) ^ 2 - (ρ * l) ^ 2) -
            (2 - ρ ^ 2) * ((l + d_u) * (l + d_v)) =
          (ρ - 1) * (2 - ρ ^ 2) * l ^ 2 +
            (ρ ^ 2 + 2 * ρ - 2) * l * (d_u + d_v) +
            (ρ - 1) * (d_u ^ 2 + d_v ^ 2) +
            (d_u - d_v) ^ 2 + ρ ^ 2 * d_u * d_v := by ring
      have ht1 : 0 ≤ (ρ - 1) * (2 - ρ ^ 2) * l ^ 2 :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hrho_ge1) h2_rho_pos.le) (sq_nonneg l)
      have ht2 : 0 ≤ (ρ ^ 2 + 2 * ρ - 2) * l * (d_u + d_v) := by
        have hcoef : 0 ≤ ρ ^ 2 + 2 * ρ - 2 := by nlinarith only [hrho_ge1]
        exact mul_nonneg (mul_nonneg hcoef hl_pos.le) (add_nonneg hdu_nn hdv_nn)
      have ht3 : 0 ≤ (ρ - 1) * (d_u ^ 2 + d_v ^ 2) :=
        mul_nonneg (sub_nonneg.mpr hrho_ge1) (add_nonneg (sq_nonneg _) (sq_nonneg _))
      have ht4 : 0 ≤ ρ ^ 2 * d_u * d_v :=
        mul_nonneg (mul_nonneg (sq_nonneg ρ) hdu_nn) hdv_nn
      linarith [sq_nonneg (d_u - d_v)]
    have hcos_prod := InnerProductGeometry.cos_angle_mul_norm_mul_norm u v
    have hcos_ge : (2 - ρ ^ 2) / (2 * ρ) ≤ Real.cos (InnerProductGeometry.angle u v) := by
      rw [div_le_iff₀ (by linarith only [hrho_ge1])]
      have h1 : (2 - ρ ^ 2) * (‖u‖ * ‖v‖) ≤ ρ * (2 * ⟪u, v⟫) := by
        have hmul_uv := mul_le_mul_of_nonneg_left huv_sq (by linarith only [hrho_ge1] : 0 ≤ ρ)
        have hmul_in : ρ * (2 * ⟪u, v⟫) = ρ * (‖u‖ ^ 2 + ‖v‖ ^ 2) - ρ * ‖u - v‖ ^ 2 := by
          rw [hinner_id]; ring
        have hmul_rhs : ρ * (‖u‖ ^ 2 + ‖v‖ ^ 2 - (ρ * l) ^ 2) =
            ρ * (‖u‖ ^ 2 + ‖v‖ ^ 2) - ρ * (ρ * l) ^ 2 := by ring
        linarith [hsos, hmul_uv, hmul_in, hmul_rhs]
      have h2 : Real.cos (InnerProductGeometry.angle u v) * (2 * ρ) * (‖u‖ * ‖v‖) =
          ρ * (2 * ⟪u, v⟫) := by
        calc Real.cos (InnerProductGeometry.angle u v) * (2 * ρ) * (‖u‖ * ‖v‖)
            = 2 * ρ * (Real.cos (InnerProductGeometry.angle u v) * (‖u‖ * ‖v‖)) := by ring
          _ = ρ * (2 * ⟪u, v⟫) := by rw [hcos_prod]; ring
      exact le_of_mul_le_mul_right (h1.trans_eq h2.symm) (mul_pos hu_pos hv_pos)
    have hrat_gt : 1 / 12 < (2 - ρ ^ 2) / (2 * ρ) := by
      rw [← v3_ico_cos_bound_const,
        div_lt_div_iff₀ (by norm_num) (by linarith only [hrho_ge1])]
      have hdiff :
          (2 - ρ ^ 2) * (2 * (4 / 3 : ℝ)) - (2 - (4 / 3 : ℝ) ^ 2) * (2 * ρ) =
            (8 / 3 : ℝ) * (4 / 3 - ρ) * (ρ + 3 / 2) := by ring
      have hpos : 0 < (8 / 3 : ℝ) * (4 / 3 - ρ) * (ρ + 3 / 2) :=
        mul_pos (mul_pos (by norm_num) (sub_pos.mpr hrho_lt)) (by linarith only [hrho_ge1])
      linarith
    have hcos_gt : 1 / 12 < Real.cos (InnerProductGeometry.angle u v) := hrat_gt.trans_le hcos_ge
    have hin_pos : 0 < ⟪u, v⟫ := by
      rw [← hcos_prod]
      exact mul_pos (by linarith) (mul_pos hu_pos hv_pos)
    have hang_lt : InnerProductGeometry.angle u v < Real.pi / 2 := by
      by_contra hge
      push Not at hge
      have hcos_np : Real.cos (InnerProductGeometry.angle u v) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hge
          ((InnerProductGeometry.angle_le_pi u v).trans (by linarith [Real.pi_pos]))
      linarith
    exact ⟨hcos_gt, hin_pos, hang_lt⟩
  have hpart1 : ∀ (t : M.Tri) (i j r : Fin 3), i ≠ r → j ≠ r → i ≠ j →
      1 / 12 < Real.cos (InnerProductGeometry.angle
        (M.pos (M.triVert t i) - M.pos (M.triVert t r))
        (M.pos (M.triVert t j) - M.pos (M.triVert t r))) ∧
      0 < ⟪M.pos (M.triVert t i) - M.pos (M.triVert t r),
          M.pos (M.triVert t j) - M.pos (M.triVert t r)⟫ ∧
      InnerProductGeometry.angle
        (M.pos (M.triVert t i) - M.pos (M.triVert t r))
        (M.pos (M.triVert t j) - M.pos (M.triVert t r)) < Real.pi / 2 := by
    intro t i j r hir hjr hij
    have hi_lb := (hchords t i r hir).1
    have hj_lb := (hchords t j r hjr).1
    have hij_ub := (hchords t i j hij).2
    have hsub : (M.pos (M.triVert t i) - M.pos (M.triVert t r)) -
        (M.pos (M.triVert t j) - M.pos (M.triVert t r)) =
        M.pos (M.triVert t i) - M.pos (M.triVert t j) := by abel
    refine hacute_uv _ _ (by linarith) (by linarith) ?_
    rw [hsub]; linarith
  -- Part 2: Exact spherical circumradius identity gives `√(1 - (4/3) S_k^2) ≤ ‖w_t‖⁻¹ ≤ 1`:
  refine ⟨hpart1, fun t ↦ ?_⟩
  set p := M.pos (M.triVert t 0)
  set q := M.pos (M.triVert t 1)
  set r := M.pos (M.triVert t 2)
  set w_t := M.triNormal t
  have hp_n : ‖p‖ = 1 := M.pos_norm _
  have hq_n : ‖q‖ = 1 := M.pos_norm _
  have hr_n : ‖r‖ = 1 := M.pos_norm _
  have hdet_pos : 0 < ⟪cross3 p q, r⟫ := M.basic_props.2.1 t 2
  have hwp : ⟪w_t, p⟫ = 1 :=
    ((cross3_cramer_and_wallJump p q r p).2.2.2.2.2 hdet_pos.ne').2.1
  have hwt_pos : 0 < ‖w_t‖ := by
    by_contra hnp
    have hz0 : w_t = 0 := norm_le_zero_iff.mp (not_lt.mp hnp)
    rw [hz0, inner_zero_left] at hwp
    exact zero_ne_one hwp
  have hinv_le1 : ‖w_t‖⁻¹ ≤ 1 := by
    have hge1 : 1 ≤ ‖w_t‖ := by
      calc (1 : ℝ) = ⟪w_t, p⟫ := hwp.symm
        _ ≤ ‖w_t‖ * ‖p‖ := real_inner_le_norm w_t p
        _ = ‖w_t‖ := by rw [hp_n, mul_one]
    exact inv_le_one_of_one_le₀ hge1
  -- Exact polynomial identities on `Euc 3` unit vectors:
  set N := cross3 p q + cross3 q r + cross3 r p
  have hwt_norm : ‖w_t‖ = (⟪cross3 p q, r⟫)⁻¹ * ‖N‖ := by
    dsimp [w_t, SphericalTriMesh.triNormal, faceNormalVec3]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdet_pos)]
  have hexp_norm_sq : ∀ v : Euc 3, ‖v‖ ^ 2 = v.ofLp 0 ^ 2 + v.ofLp 1 ^ 2 + v.ofLp 2 ^ 2 :=
    fun v ↦ by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
  have hexp_in : ∀ a b : Euc 3,
      ⟪a, b⟫ = a.ofLp 0 * b.ofLp 0 + a.ofLp 1 * b.ofLp 1 + a.ofLp 2 * b.ofLp 2 := fun a b ↦ by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring
  have hp1 := (sq_eq_one_iff.mpr (Or.inl hp_n)).symm
  have hq1 := (sq_eq_one_iff.mpr (Or.inl hq_n)).symm
  have hr1 := (sq_eq_one_iff.mpr (Or.inl hr_n)).symm
  rw [hexp_norm_sq] at hp1 hq1 hr1
  have hN_pos : 0 < ‖N‖ := by
    by_contra hnp
    have h0 : ‖N‖ = 0 := le_antisymm (not_lt.mp hnp) (norm_nonneg N)
    rw [h0, mul_zero] at hwt_norm
    linarith
  set x := ‖q - r‖ ^ 2
  set y := ‖r - p‖ ^ 2
  set z := ‖p - q‖ ^ 2
  have hcirc_id : ‖N‖ ^ 2 - ⟪cross3 p q, r⟫ ^ 2 = (1 / 4 : ℝ) * (x * y * z) := by
    have hgram : ⟪cross3 p q, r⟫ ^ 2 =
        ⟪p, p⟫ * ⟪q, q⟫ * ⟪r, r⟫ + 2 * ⟪q, r⟫ * ⟪r, p⟫ * ⟪p, q⟫ -
          ⟪p, p⟫ * ⟪q, r⟫ ^ 2 - ⟪q, q⟫ * ⟪r, p⟫ ^ 2 - ⟪r, r⟫ * ⟪p, q⟫ ^ 2 := by
      simp only [hexp_in, cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hcross_diff : N = cross3 (p - r) (q - r) := by
      ext m; fin_cases m <;> simp [N, cross3] <;> ring
    have hlagrange : ‖cross3 (p - r) (q - r)‖ ^ 2 =
        ‖p - r‖ ^ 2 * ‖q - r‖ ^ 2 - ⟪p - r, q - r⟫ ^ 2 := by
      rw [hexp_norm_sq, hexp_norm_sq, hexp_norm_sq, hexp_in]
      simp [cross3]; ring
    have hpp : ⟪p, p⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hp_n, one_pow]
    have hqq : ⟪q, q⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hq_n, one_pow]
    have hrr : ⟪r, r⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hr_n, one_pow]
    set A := ⟪q, r⟫
    set B := ⟪r, p⟫
    set C := ⟪p, q⟫
    have hx_A : ‖q - r‖ ^ 2 = 2 * (1 - A) := by
      dsimp only [A]; rw [norm_sub_sq_real, hq_n, hr_n]; ring
    have hy_B : ‖r - p‖ ^ 2 = 2 * (1 - B) := by
      dsimp only [B]; rw [norm_sub_sq_real, hr_n, hp_n]; ring
    have hz_C : ‖p - q‖ ^ 2 = 2 * (1 - C) := by
      dsimp only [C]; rw [norm_sub_sq_real, hp_n, hq_n]; ring
    have hpr_sq : ‖p - r‖ ^ 2 = 2 * (1 - B) := by
      rw [norm_sub_rev]; exact hy_B
    have hpr_qr : ⟪p - r, q - r⟫ = 1 + C - A - B := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hrr,
        real_inner_comm r p, real_inner_comm q r]
      dsimp only [A, B, C]; ring
    dsimp only [x, y, z]
    rw [hcross_diff, hlagrange, hgram, hpp, hqq, hrr, hpr_sq, hx_A, hy_B, hz_C, hpr_qr]
    ring
  -- Check `4 * ‖N‖ ^ 2 = 2 * (x * y + y * z + z * x) - (x ^ 2 + y ^ 2 + z ^ 2)`:
  have hheron : 4 * ‖N‖ ^ 2 = 2 * (x * y + y * z + z * x) - (x ^ 2 + y ^ 2 + z ^ 2) := by
    have hcross_diff : N = cross3 (p - r) (q - r) := by
      ext m; fin_cases m <;> simp [N, cross3] <;> ring
    have hlagrange : ‖cross3 (p - r) (q - r)‖ ^ 2 =
        ‖p - r‖ ^ 2 * ‖q - r‖ ^ 2 - ⟪p - r, q - r⟫ ^ 2 := by
      rw [hexp_norm_sq, hexp_norm_sq, hexp_norm_sq, hexp_in]
      simp [cross3]; ring
    have hcos_law : 2 * ⟪p - r, q - r⟫ = y + x - z := by
      have hsub_pq : (p - r) - (q - r) = p - q := by abel
      have h := norm_sub_sq_real (p - r) (q - r)
      rw [hsub_pq, norm_sub_rev p r] at h
      dsimp only [x, y, z]; linarith
    rw [hcross_diff, hlagrange]
    have hpr : ‖p - r‖ ^ 2 = y := by dsimp [y]; rw [norm_sub_rev]
    rw [hpr]
    have hsq_cos : 4 * ⟪p - r, q - r⟫ ^ 2 = (y + x - z) ^ 2 := by
      calc 4 * ⟪p - r, q - r⟫ ^ 2 = (2 * ⟪p - r, q - r⟫) ^ 2 := by ring
        _ = (y + x - z) ^ 2 := by rw [hcos_law]
    have halg : 4 * (y * x) - (y + x - z) ^ 2 =
        2 * (x * y + y * z + z * x) - (x ^ 2 + y ^ 2 + z ^ 2) := by ring
    change 4 * (y * x - ⟪p - r, q - r⟫ ^ 2) = _
    linarith [hsq_cos, halg]
  -- Acute triangle inequality: `x + y > z`, `y + z > x`, `z + x > y`, and `x, y, z ≤ 4 S_k^2`:
  have hxy_gt : z < x + y := by
    have hin := (hpart1 t 0 1 2 (by decide) (by decide) (by decide)).2.1
    have hsub_pq : (p - r) - (q - r) = p - q := by abel
    have h := norm_sub_sq_real (p - r) (q - r)
    rw [hsub_pq, norm_sub_rev p r] at h
    dsimp only [x, y, z]; linarith
  have hyz_gt : x < y + z := by
    have hin := (hpart1 t 1 2 0 (by decide) (by decide) (by decide)).2.1
    have hsub_qr : (q - p) - (r - p) = q - r := by abel
    have h := norm_sub_sq_real (q - p) (r - p)
    rw [hsub_qr, norm_sub_rev q p] at h
    dsimp only [x, y, z]; linarith
  have hzx_gt : y < z + x := by
    have hin := (hpart1 t 2 0 1 (by decide) (by decide) (by decide)).2.1
    have hsub_rp : (r - q) - (p - q) = r - p := by abel
    have h := norm_sub_sq_real (r - q) (p - q)
    rw [hsub_rp, norm_sub_rev r q] at h
    dsimp only [x, y, z]; linarith
  have hx_le : x ≤ 4 * icoSMax k ^ 2 := by
    have h := (hchords t 1 2 (by decide)).2
    have h2 : ‖q - r‖ ≤ 2 * icoSMax k := by dsimp [q, r]; linarith
    calc x ≤ (2 * icoSMax k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = 4 * icoSMax k ^ 2 := by ring
  have hy_le : y ≤ 4 * icoSMax k ^ 2 := by
    have h := (hchords t 2 0 (by decide)).2
    have h2 : ‖r - p‖ ≤ 2 * icoSMax k := by dsimp [r, p]; linarith
    calc y ≤ (2 * icoSMax k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = 4 * icoSMax k ^ 2 := by ring
  have hz_le : z ≤ 4 * icoSMax k ^ 2 := by
    have h := (hchords t 0 1 (by decide)).2
    have h2 : ‖p - q‖ ≤ 2 * icoSMax k := by dsimp [p, q]; linarith
    calc z ≤ (2 * icoSMax k) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = 4 * icoSMax k ^ 2 := by ring
  -- Symmetric polynomial lemma: `3 * x * y * z ≤ max(x,y,z) * (4 * ‖N‖^2) ≤ 4 S_k^2 * (4 * ‖N‖^2)`:
  have h3xyz_le : 3 * (x * y * z) ≤ (4 * icoSMax k ^ 2) * (4 * ‖N‖ ^ 2) := by
    have hcore : ∀ a b m : ℝ, a ≤ m → b ≤ m → m ≤ a + b → 0 ≤ m →
        3 * (a * b * m) ≤ m * (2 * (a * b + b * m + m * a) - (a ^ 2 + b ^ 2 + m ^ 2)) := by
      intro a b m ham hbm hmab hm0
      have hid :
          m * (2 * (a * b + b * m + m * a) - (a ^ 2 + b ^ 2 + m ^ 2)) - 3 * (a * b * m) =
            ((m - a) + (m - b)) * (a + b - m) * m + (m - a) * (m - b) * m := by ring
      have ht1 : 0 ≤ ((m - a) + (m - b)) * (a + b - m) * m :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) hm0
      have ht2 : 0 ≤ (m - a) * (m - b) * m :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) hm0
      linarith
    rcases le_total x y with hxy | hyx
    · rcases le_total y z with hyz | hzy
      · have h1 := hcore x y z (hxy.trans hyz) hyz hxy_gt.le (sq_nonneg _)
        rw [← hheron] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hz_le (by positivity))
      · have h1 := hcore x z y hxy hzy (by linarith [hzx_gt]) (sq_nonneg _)
        have hsym : 2 * (x * z + z * y + y * x) - (x ^ 2 + z ^ 2 + y ^ 2) = 4 * ‖N‖ ^ 2 := by
          linarith [hheron]
        rw [hsym, show x * z * y = x * y * z by ring] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hy_le (by positivity))
    · rcases le_total x z with hxz | hzx
      · have h1 := hcore y x z (hyx.trans hxz) hxz (by linarith [hxy_gt]) (sq_nonneg _)
        have hsym : 2 * (y * x + x * z + z * y) - (y ^ 2 + x ^ 2 + z ^ 2) = 4 * ‖N‖ ^ 2 := by
          linarith [hheron]
        rw [hsym, show y * x * z = x * y * z by ring] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hz_le (by positivity))
      · have h1 := hcore y z x hyx hzx hyz_gt.le (sq_nonneg _)
        have hsym : 2 * (y * z + z * x + x * y) - (y ^ 2 + z ^ 2 + x ^ 2) = 4 * ‖N‖ ^ 2 := by
          linarith [hheron]
        rw [hsym, show y * z * x = x * y * z by ring] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right hx_le (by positivity))
  have hinv_sq : ‖w_t‖⁻¹ ^ 2 = ⟪cross3 p q, r⟫ ^ 2 / ‖N‖ ^ 2 := by
    rw [hwt_norm, mul_inv, inv_inv, mul_pow, inv_pow, div_eq_mul_inv]
  have hsupp_sq : 1 - (4 / 3 : ℝ) * icoSMax k ^ 2 ≤ ‖w_t‖⁻¹ ^ 2 := by
    rw [hinv_sq, le_div_iff₀ (sq_pos_of_pos hN_pos)]
    linarith [hcirc_id, h3xyz_le]
  exact ⟨hwt_pos, (Real.sqrt_le_iff.mpr ⟨inv_nonneg.mpr hwt_pos.le, hsupp_sq⟩), hinv_le1⟩

/-- Certified origin inball support bound $c_k := \sqrt{1 - \frac{4}{3}(S_k^{\mathrm{rec}})^2} > 0$
for the $k$-th dyadic geodesic icosahedron (`L2135`). -/
noncomputable def icoInballRadius (k : ℕ) : ℝ :=
  Real.sqrt (1 - (4 / 3 : ℝ) * icoSMax k ^ 2)

/-- Inductive dyadic geodesic icosahedron $I_k \subset \mathbb{R}^3$ (`geodesicIcosahedron k`,
`L1948–1955`), defined as the convex hull of the projected spherical vertex set $V_k$ of
`icosahedronMesh k`, with $\overline{B}(0, c_k) \subseteq I_k \subseteq \overline{B}(0, 1)$. -/
noncomputable def geodesicIcosahedron (k : ℕ) : ConvexPolytope 3 := by
  let M := icosahedronMesh k
  let pts : Finset (Euc 3) := Finset.univ.image M.pos
  have hpts_range : (pts : Set (Euc 3)) = Set.range M.pos := by simp [pts]
  obtain ⟨hs_pos, hs_le_S, hS_lt, _, _, _, _⟩ := icoRec_bounds_and_mesh_halfChords k
  obtain ⟨_, hsupp⟩ := icosahedronMesh_acute_and_support k
  have hck_pos : 0 < icoInballRadius k := by
    dsimp [icoInballRadius]
    refine Real.sqrt_pos.mpr ?_
    have hsq : icoSMax k ^ 2 < (3 / 5 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hS_lt (hs_pos.le.trans hs_le_S) (by decide)
    linarith
  have h0_mem : (0 : Euc 3) ∈ convexHull ℝ (Set.range M.pos) := by
    obtain ⟨_, _, v_pos, v_neg, hv_pos, hv_neg⟩ := icosahedronMesh_counts_and_antipodal k
    have hmid : (1 / 2 : ℝ) • M.pos v_pos + (1 / 2 : ℝ) • M.pos v_neg = 0 := by
      rw [hv_pos, hv_neg]; module
    rw [← hmid]
    exact convex_convexHull ℝ (Set.range M.pos)
      (subset_convexHull ℝ _ ⟨v_pos, rfl⟩)
      (subset_convexHull ℝ _ ⟨v_neg, rfl⟩)
      (by norm_num) (by norm_num) (by norm_num)
  have hball_sub : Metric.closedBall (0 : Euc 3) (icoInballRadius k) ⊆
      convexHull ℝ (pts : Set (Euc 3)) := by
    rw [hpts_range]
    intro x hx
    have hx_norm : ‖x‖ ≤ icoInballRadius k := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    obtain ⟨t, α, hα, rfl⟩ := M.cone_cover x
    obtain ⟨hwt_pos, hck_le, _⟩ := hsupp t
    have hacute_in : ∀ (t' : M.Tri) (i j r : Fin 3), i ≠ r → j ≠ r → i ≠ j →
        0 < ⟪M.pos (M.triVert t' i) - M.pos (M.triVert t' r),
            M.pos (M.triVert t' j) - M.pos (M.triVert t' r)⟫ :=
      fun t' i j r hir hjr hij ↦ ((icosahedronMesh_acute_and_support k).1 t' i j r hir hjr hij).2.1
    obtain ⟨hcramer, _, _, _, _, _, _, _⟩ := M.meshGauge_cramer_and_basic hacute_in
    have hsum_eq : ∑ i : Fin 3, α i = ⟪M.triNormal t, ∑ i : Fin 3, α i • M.pos (M.triVert t i)⟫ :=
      ((hcramer t _).2.2 α rfl).2.symm
    have hsum_nn : 0 ≤ ∑ i : Fin 3, α i := Finset.sum_nonneg fun i _ ↦ hα i
    have hsum_le1 : (∑ i : Fin 3, α i) ≤ 1 := by
      have hck_le' : icoInballRadius k ≤ ‖M.triNormal t‖⁻¹ := hck_le
      have hwt_le : ‖M.triNormal t‖ ≤ (icoInballRadius k)⁻¹ :=
        (le_inv_comm₀ hck_pos hwt_pos).mp hck_le'
      calc ∑ i : Fin 3, α i
          = ⟪M.triNormal t, ∑ i : Fin 3, α i • M.pos (M.triVert t i)⟫ := hsum_eq
        _ ≤ ‖M.triNormal t‖ * ‖∑ i : Fin 3, α i • M.pos (M.triVert t i)‖ :=
            real_inner_le_norm _ _
        _ ≤ (icoInballRadius k)⁻¹ * icoInballRadius k :=
            mul_le_mul hwt_le hx_norm (norm_nonneg _) (inv_nonneg.mpr hck_pos.le)
        _ = 1 := inv_mul_cancel₀ hck_pos.ne'
    rcases hsum_nn.eq_or_lt with hs0 | hs_pos
    · have hα0 : ∀ i : Fin 3, α i = 0 := fun i ↦
        le_antisymm ((Finset.single_le_sum (fun j _ ↦ hα j) (Finset.mem_univ i)).trans_eq hs0.symm)
          (hα i)
      simpa [hα0] using h0_mem
    · set s := ∑ i : Fin 3, α i
      have hp_conv : ∑ i : Fin 3, (α i / s) • M.pos (M.triVert t i) ∈
          convexHull ℝ (Set.range M.pos) := by
        refine (convex_convexHull ℝ _).sum_mem (fun i _ ↦ div_nonneg (hα i) hs_pos.le) ?_
          (fun i _ ↦ subset_convexHull ℝ _ ⟨M.triVert t i, rfl⟩)
        rw [← Finset.sum_div, div_self hs_pos.ne']
      have hrew : (∑ i : Fin 3, α i • M.pos (M.triVert t i)) =
          (1 - s) • (0 : Euc 3) + s • (∑ i : Fin 3, (α i / s) • M.pos (M.triVert t i)) := by
        rw [smul_zero, zero_add, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hs_pos.ne']
      rw [hrew]
      exact convex_convexHull ℝ (Set.range M.pos) h0_mem hp_conv
        (sub_nonneg.mpr hsum_le1) hs_pos.le (by ring)
  exact
    { carrier := convexHull ℝ (pts : Set (Euc 3))
      pts := pts
      carrier_eq_convexHull := rfl
      interior_nonempty := ⟨0, mem_interior.mpr ⟨Metric.ball 0 (icoInballRadius k),
        Metric.ball_subset_closedBall.trans hball_sub, Metric.isOpen_ball,
        Metric.mem_ball_self hck_pos⟩⟩ }

/-- Structural characterization of `geodesicIcosahedron k`: gauge level-set representation,
vertex equivalence `Vert ≃ Vertex`, facet equivalence `Tri ≃ Facet`, $1$-skeleton adjacency,
`IsSimplicialPolytope`, inball support bound, Jung Voronoi radius bound, and antipodal vertex
diameter bound (`L1948–2009`). -/
theorem geodesicIcosahedron_structure (k : ℕ) :
    let P := geodesicIcosahedron k
    let M := icosahedronMesh k
    P.carrier = {x : Euc 3 | M.meshGauge x ≤ 1} ∧
    (0 : Euc 3) ∈ interior P.carrier ∧
    P.carrier ⊆ Metric.closedBall (0 : Euc 3) 1 ∧
    P.vertices = Set.range M.pos ∧
    (∀ v : P.Vertex, ‖v.1‖ = 1) ∧
    Fintype.card P.Vertex = 10 * 4 ^ k + 2 ∧
    (∃ eF : M.Tri ≃ P.Facet,
      ∀ t : M.Tri,
        (eF t).carrier = convexHull ℝ (Set.range fun i : Fin 3 ↦ M.pos (M.triVert t i)) ∧
        (Subtype.val : P.Vertex → Euc 3) '' ((eF t).vertices : Set P.Vertex) =
          Set.range (fun i : Fin 3 ↦ M.pos (M.triVert t i))) ∧
    Fintype.card P.Facet = 20 * 4 ^ k ∧
    (∀ u v : P.Vertex, P.oneSkeleton.Adj u v ↔
      ∃ (t : M.Tri) (i j : Fin 3), i ≠ j ∧
        M.pos (M.triVert t i) = u.1 ∧ M.pos (M.triVert t j) = v.1) ∧
    IsSimplicialPolytope P ∧
    2 * icoSMin k ≤ minEdgeLength P ∧
    maxEdgeLength P ≤ 2 * icoSMax k ∧
    boundaryVoronoiRadius P (by decide) ≤ 2 * icoSMax k / Real.sqrt 3 ∧
    (∀ h0 : (0 : Euc 3) ∈ interior P.carrier,
      icoInballRadius k ≤ minInscribedSupport P (by decide) h0 ∧
      icoInballRadius k * Real.pi ≤ vertexBoundaryDiam P (by decide)) := by
  set P := geodesicIcosahedron k
  set M := icosahedronMesh k
  obtain ⟨hs_pos, hs_le_S, hS_lt, _, _, hrho_lt, hchords⟩ := icoRec_bounds_and_mesh_halfChords k
  obtain ⟨hac_all, hsupp_all⟩ := icosahedronMesh_acute_and_support k
  have hac_in : ∀ (t : M.Tri) (i j r : Fin 3), i ≠ r → j ≠ r → i ≠ j →
      0 < ⟪M.pos (M.triVert t i) - M.pos (M.triVert t r),
          M.pos (M.triVert t j) - M.pos (M.triVert t r)⟫ :=
    fun t i j r hir hjr hij ↦ (hac_all t i j r hir hjr hij).2.1
  obtain ⟨hcramer, hcone_both, _, hcone_univ, hcont_g, hg_vert, hg_smul, _⟩ :=
    M.meshGauge_cramer_and_basic hac_in
  obtain ⟨hg_sublin, hg_ge_norm, hstrict_wall⟩ := M.meshGauge_sublinear_and_strict_wall hac_in
  have hpts_eq : (P.pts : Set (Euc 3)) = Set.range M.pos := by
    change ((Finset.univ.image M.pos : Finset (Euc 3)) : Set (Euc 3)) = Set.range M.pos
    simp
  have hP_conv : P.carrier = convexHull ℝ (Set.range M.pos) := by
    rw [P.carrier_eq_convexHull, hpts_eq]
  have hck_pos : 0 < icoInballRadius k := by
    dsimp [icoInballRadius]
    refine Real.sqrt_pos.mpr ?_
    have hsq : icoSMax k ^ 2 < (3 / 5 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hS_lt (hs_pos.le.trans hs_le_S) (by decide)
    linarith
  -- 1. `P.carrier = {x | M.meshGauge x ≤ 1}`:
  have h0_range_conv : (0 : Euc 3) ∈ convexHull ℝ (Set.range M.pos) := by
    obtain ⟨_, _, v_pos, v_neg, hv_pos, hv_neg⟩ := icosahedronMesh_counts_and_antipodal k
    have hmid : (1 / 2 : ℝ) • M.pos v_pos + (1 / 2 : ℝ) • M.pos v_neg = 0 := by
      rw [hv_pos, hv_neg]; module
    rw [← hmid]
    exact convex_convexHull ℝ (Set.range M.pos)
      (subset_convexHull ℝ _ ⟨v_pos, rfl⟩)
      (subset_convexHull ℝ _ ⟨v_neg, rfl⟩)
      (by norm_num) (by norm_num) (by norm_num)
  have h0_conv : (0 : Euc 3) ∈ P.carrier := hP_conv.symm ▸ h0_range_conv
  have hconv_gauge : Convex ℝ {x : Euc 3 | M.meshGauge x ≤ 1} := by
    intro x hx y hy a b ha hb hab
    calc M.meshGauge (a • x + b • y)
        ≤ a * M.meshGauge x + b * M.meshGauge y := hg_sublin x y ha hb
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
            (mul_le_mul_of_nonneg_left hy hb)
      _ = 1 := by linarith
  have hcarrier_eq : P.carrier = {x : Euc 3 | M.meshGauge x ≤ 1} := by
    apply Subset.antisymm
    · rw [hP_conv]
      refine convexHull_min ?_ hconv_gauge
      rintro _ ⟨v, rfl⟩
      exact (hg_vert v).le
    · intro x hx
      obtain ⟨t, α, hα, rfl⟩ := M.cone_cover x
      have hxt : (∑ i : Fin 3, α i • M.pos (M.triVert t i)) ∈ M.triCone t :=
        (hcone_both t _).1.mpr ⟨α, hα, rfl⟩
      have hsum_le1 : (∑ i : Fin 3, α i) ≤ 1 := by
        have h1 := (hcone_both t _).2 hxt
        have h2 := ((hcramer t _).2.2 α rfl).2
        linarith [show M.meshGauge (∑ i : Fin 3, α i • M.pos (M.triVert t i)) ≤ 1 from hx]
      have hsum_nn : 0 ≤ ∑ i : Fin 3, α i := Finset.sum_nonneg fun i _ ↦ hα i
      rcases hsum_nn.eq_or_lt with hs0 | hs_pos
      · have hα0 : ∀ i : Fin 3, α i = 0 := fun i ↦
          le_antisymm
            ((Finset.single_le_sum (fun j _ ↦ hα j) (Finset.mem_univ i)).trans_eq hs0.symm)
            (hα i)
        simpa [hα0] using h0_conv
      · rw [hP_conv]
        set s := ∑ i : Fin 3, α i
        have hp_c : ∑ i : Fin 3, (α i / s) • M.pos (M.triVert t i) ∈
            convexHull ℝ (Set.range M.pos) := by
          refine (convex_convexHull ℝ _).sum_mem (fun i _ ↦ div_nonneg (hα i) hs_pos.le) ?_
            (fun i _ ↦ subset_convexHull ℝ _ ⟨M.triVert t i, rfl⟩)
          rw [← Finset.sum_div, div_self hs_pos.ne']
        have hrew : (∑ i : Fin 3, α i • M.pos (M.triVert t i)) =
            (1 - s) • (0 : Euc 3) + s • (∑ i : Fin 3, (α i / s) • M.pos (M.triVert t i)) := by
          rw [smul_zero, zero_add, Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hs_pos.ne']
        rw [hrew]
        exact convex_convexHull ℝ (Set.range M.pos) h0_range_conv hp_c
          (sub_nonneg.mpr hsum_le1) hs_pos.le (by ring)
  -- 2. Interior, unit-ball inclusion, vertices, and vertex count:
  have hg0 : M.meshGauge 0 = 0 := by
    simpa using hg_smul (le_rfl : (0 : ℝ) ≤ 0) 0
  have h0_int : (0 : Euc 3) ∈ interior P.carrier := by
    rw [mem_interior]
    refine ⟨{x : Euc 3 | M.meshGauge x < 1}, ?_, isOpen_lt hcont_g continuous_const, ?_⟩
    · intro x hx; rw [hcarrier_eq]; exact le_of_lt (show M.meshGauge x < 1 from hx)
    · show M.meshGauge 0 < 1; rw [hg0]; exact zero_lt_one
  have hsub_ball1 : P.carrier ⊆ Metric.closedBall (0 : Euc 3) 1 := by
    rw [hP_conv]
    refine convexHull_min ?_ (convex_closedBall (0 : Euc 3) 1)
    rintro _ ⟨v, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, M.pos_norm v]
  have hverts_eq : P.vertices = Set.range M.pos := by
    rw [vertices_eq_pts_of_unitSphere P (fun x hx ↦ by
      have hx' : x ∈ (P.pts : Set (Euc 3)) := hx
      rw [hpts_eq] at hx'
      obtain ⟨v, rfl⟩ := hx'
      exact M.pos_norm v), hpts_eq]
  have hv_mem_range : ∀ u : P.Vertex, ∃ v : M.Vert, M.pos v = u.1 := fun u ↦ by
    let x : Euc 3 := u.1
    have hu : x ∈ P.vertices := u.2
    rw [hverts_eq] at hu
    exact hu
  have hpos_mem_verts : ∀ v : M.Vert, M.pos v ∈ P.vertices := fun v ↦ by
    rw [hverts_eq]; exact ⟨v, rfl⟩
  have hv_norm : ∀ v : P.Vertex, ‖v.1‖ = 1 := fun v ↦ by
    obtain ⟨w, hw⟩ := hv_mem_range v
    rw [← hw]; exact M.pos_norm w
  let eVert : M.Vert ≃ P.Vertex :=
    { toFun := fun v ↦ ⟨M.pos v, hpos_mem_verts v⟩
      invFun := fun u ↦ Classical.choose (hv_mem_range u)
      left_inv := fun v ↦ M.pos_injective
        (Classical.choose_spec (hv_mem_range ⟨M.pos v, hpos_mem_verts v⟩))
      right_inv := fun u ↦ Subtype.ext (Classical.choose_spec (hv_mem_range u)) }
  have hcard_V : Fintype.card P.Vertex = 10 * 4 ^ k + 2 := by
    rw [← Fintype.card_congr eVert, (icosahedronMesh_counts_and_antipodal k).1]
  -- 3. Frontier has `meshGauge = 1`:
  have hfrontier_gauge : ∀ x ∈ frontier P.carrier, M.meshGauge x = 1 := fun x hx ↦ by
    have hle : M.meshGauge x ≤ 1 := by
      have hxP := P.isClosed.frontier_subset hx
      rwa [hcarrier_eq] at hxP
    refine le_antisymm hle ?_
    by_contra hlt
    push Not at hlt
    have hx_int : x ∈ interior P.carrier := by
      rw [mem_interior]
      exact ⟨{z : Euc 3 | M.meshGauge z < 1},
        fun z hz ↦ by rw [hcarrier_eq]; exact le_of_lt (show M.meshGauge z < 1 from hz),
        isOpen_lt hcont_g continuous_const, hlt⟩
    exact hx.2 hx_int
  -- 4. Construct facet `facetOfTri t : P.Facet` and prove `M.Tri ≃ P.Facet`:
  have hin_tri_eq1 : ∀ (t : M.Tri) (i : Fin 3), ⟪M.triNormal t, M.pos (M.triVert t i)⟫ = 1 :=
    fun t i ↦ by
      let α : Fin 3 → ℝ := fun j ↦ if j = i then 1 else 0
      have hsum : (∑ j : Fin 3, α j • M.pos (M.triVert t j)) = M.pos (M.triVert t i) := by
        rw [Finset.sum_eq_single i]
        · simp [α]
        · intro j _ hne; simp [α, hne]
        · intro h; exact (h (Finset.mem_univ i)).elim
      rw [← hsum, ((hcramer t _).2.2 α rfl).2]
      simp [α]
  have hexposed_tri : ∀ t : M.Tri,
      IsExposed ℝ P.carrier (convexHull ℝ (Set.range fun i : Fin 3 ↦ M.pos (M.triVert t i))) ∧
      Module.finrank ℝ
        (vectorSpan ℝ (convexHull ℝ (Set.range fun i : Fin 3 ↦ M.pos (M.triVert t i)))) + 1 = 3 :=
    fun t ↦ by
      set S_t := Set.range fun i : Fin 3 ↦ M.pos (M.triVert t i)
      let ℓ : Euc 3 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Euc 3) (M.triNormal t)
      have hℓ_apply : ∀ z : Euc 3, ℓ z = ⟪M.triNormal t, z⟫ := fun _ ↦ rfl
      have hℓ_le1 : ∀ z ∈ P.carrier, ℓ z ≤ 1 := fun z hz ↦ by
        rw [hℓ_apply]; rw [hcarrier_eq] at hz; exact (hg_ge_norm t z).trans hz
      have hconv_eq : convexHull ℝ S_t = {x ∈ P.carrier | ∀ z ∈ P.carrier, ℓ z ≤ ℓ x} := by
        apply Subset.antisymm
        · refine convexHull_min ?_ ?_
          · rintro _ ⟨i, rfl⟩
            refine ⟨?_, fun z hz ↦ ?_⟩
            · rw [hP_conv]; exact subset_convexHull ℝ _ ⟨M.triVert t i, rfl⟩
            · rw [hℓ_apply (M.pos (M.triVert t i)), hin_tri_eq1 t i]; exact hℓ_le1 z hz
          · intro x₁ hx₁ x₂ hx₂ a b ha hb hab
            refine ⟨P.convex hx₁.1 hx₂.1 ha hb hab, fun z hz ↦ ?_⟩
            have h1 := hx₁.2 z hz
            have h2 := hx₂.2 z hz
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            calc ℓ z = (a + b) * ℓ z := by rw [hab, one_mul]
              _ = a * ℓ z + b * ℓ z := add_mul a b (ℓ z)
              _ ≤ a * ℓ x₁ + b * ℓ x₂ :=
                  add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
        · rintro x ⟨hxP, hx_max⟩
          have hp0_mem : M.pos (M.triVert t 0) ∈ P.carrier := by
            rw [hP_conv]; exact subset_convexHull ℝ _ ⟨M.triVert t 0, rfl⟩
          have hge1 : 1 ≤ ⟪M.triNormal t, x⟫ := by
            have := hx_max _ hp0_mem
            rwa [hℓ_apply, hℓ_apply, hin_tri_eq1 t 0] at this
          have hx_eq1 : ⟪M.triNormal t, x⟫ = 1 := le_antisymm (hℓ_le1 x hxP) hge1
          rw [hP_conv, convexHull_eq] at hxP
          obtain ⟨ι, s_f, w, q_f, hw₀, hw₁, hq_mem, hx_cm⟩ := hxP
          rw [Finset.centerMass_eq_of_sum_1 _ _ hw₁] at hx_cm
          subst hx_cm
          -- Every `j ∈ s_f` with `w j > 0` must lie in `S_t`, else `⟪triNormal t, sum⟫ < 1`:
          have hmem_St : ∀ j ∈ s_f, 0 < w j → q_f j ∈ S_t := by
            intro j hj hwj_pos
            obtain ⟨v, hv_qf⟩ := hq_mem j hj
            by_contra hv_not
            have hv_ne : ∀ i : Fin 3, M.triVert t i ≠ v := fun i h ↦
              hv_not ⟨i, (congrArg M.pos h).trans hv_qf⟩
            have hlt_v : ⟪M.triNormal t, q_f j⟫ < 1 := hv_qf ▸ hstrict_wall t v hv_ne
            have hlt_sum : (∑ m ∈ s_f, w m * ⟪M.triNormal t, q_f m⟫) < ∑ m ∈ s_f, w m * 1 := by
              refine Finset.sum_lt_sum (fun m hm ↦ ?_) ⟨j, hj, ?_⟩
              · obtain ⟨vm, hvm⟩ := hq_mem m hm
                exact mul_le_mul_of_nonneg_left
                  (hvm ▸ (hg_ge_norm t _).trans_eq (hg_vert vm)) (hw₀ m hm)
              · exact mul_lt_mul_of_pos_left hlt_v hwj_pos
            rw [inner_sum] at hx_eq1
            simp only [inner_smul_right] at hx_eq1
            rw [← Finset.sum_mul, hw₁, mul_one] at hlt_sum
            linarith
          -- Rewrite sum replacing any zero-weight indices by `M.pos (M.triVert t 0) ∈ S_t`:
          let q' : ι → Euc 3 := fun j ↦ if 0 < w j then q_f j else M.pos (M.triVert t 0)
          have hsum_q' : (∑ j ∈ s_f, w j • q_f j) = ∑ j ∈ s_f, w j • q' j := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            dsimp only [q']
            split_ifs with hp
            · rfl
            · have hw0 : w j = 0 := le_antisymm (not_lt.mp hp) (hw₀ j hj)
              simp [hw0]
          rw [hsum_q']
          exact (convex_convexHull ℝ S_t).sum_mem hw₀ hw₁ fun j hj ↦ by
            dsimp only [q']
            split_ifs with hp
            · exact subset_convexHull ℝ S_t (hmem_St j hj hp)
            · exact subset_convexHull ℝ S_t ⟨0, rfl⟩
      refine ⟨fun _ ↦ ⟨ℓ, hconv_eq⟩, ?_⟩
      -- `finrank (vectorSpan ℝ (convexHull ℝ S_t)) = 2`:
      rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
      set p0 := M.pos (M.triVert t 0)
      set u1 := M.pos (M.triVert t 1) - p0
      set u2 := M.pos (M.triVert t 2) - p0
      have hvspan_eq : vectorSpan ℝ S_t = Submodule.span ℝ ({u1, u2} : Set (Euc 3)) := by
        rw [vectorSpan_eq_span_vsub_set_right ℝ (⟨0, rfl⟩ : p0 ∈ S_t)]
        apply le_antisymm
        · rw [Submodule.span_le]
          rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
          rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) i with rfl | rfl | rfl
          · simp [p0]
          · exact Submodule.subset_span (by simp [u1])
          · exact Submodule.subset_span (by simp [u2])
        · rw [Submodule.span_le]
          rintro _ (rfl | rfl)
          · exact Submodule.subset_span ⟨M.pos (M.triVert t 1), ⟨1, rfl⟩, rfl⟩
          · exact Submodule.subset_span ⟨M.pos (M.triVert t 2), ⟨2, rfl⟩, rfl⟩
      rw [hvspan_eq]
      -- `u1, u2` are linearly independent since `cross3 u1 u2 ≠ 0`:
      have hli : LinearIndependent ℝ ![u1, u2] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        rw [Fin.sum_univ_two] at hg
        dsimp at hg
        have hc12 : cross3 u1 u2 ≠ 0 := by
          intro hc0
          have hN_eq : cross3 (M.pos (M.triVert t 0)) (M.pos (M.triVert t 1)) +
              cross3 (M.pos (M.triVert t 1)) (M.pos (M.triVert t 2)) +
              cross3 (M.pos (M.triVert t 2)) (M.pos (M.triVert t 0)) =
              cross3 u1 u2 := by
            ext m; fin_cases m <;> simp [u1, u2, p0, cross3] <;> ring
          have hd_pos := M.basic_props.2.1 t 2
          have hwt_0 : M.triNormal t = 0 := by
            dsimp [SphericalTriMesh.triNormal, faceNormalVec3]
            rw [hN_eq, hc0, smul_zero]
          have := hin_tri_eq1 t 0
          rw [hwt_0, inner_zero_left] at this
          exact zero_ne_one this
        by_contra hgi
        fin_cases i
        · have hcross := congrArg (fun w ↦ cross3 w u2) hg
          have hc_add : cross3 (g 0 • u1 + g 1 • u2) u2 = g 0 • cross3 u1 u2 := by
            ext m; fin_cases m <;> simp [cross3] <;> ring
          rw [hc_add, show cross3 (0 : Euc 3) u2 = 0 by ext m; fin_cases m <;> simp [cross3]]
            at hcross
          exact hc12 ((smul_eq_zero.mp hcross).resolve_left hgi)
        · have hcross := congrArg (fun w ↦ cross3 u1 w) hg
          have hc_add : cross3 u1 (g 0 • u1 + g 1 • u2) = g 1 • cross3 u1 u2 := by
            ext m; fin_cases m <;> simp [cross3] <;> ring
          rw [hc_add, show cross3 u1 (0 : Euc 3) = 0 by ext m; fin_cases m <;> simp [cross3]]
            at hcross
          exact hc12 ((smul_eq_zero.mp hcross).resolve_left hgi)
      have hrange2 : Set.range ![u1, u2] = ({u1, u2} : Set (Euc 3)) := by
        ext w
        simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      rw [← hrange2, finrank_span_eq_card hli, Fintype.card_fin]
  let facetOfTri : M.Tri → P.Facet := fun t ↦
    { carrier := convexHull ℝ (Set.range fun i : Fin 3 ↦ M.pos (M.triVert t i))
      nonempty := ⟨M.pos (M.triVert t 0), subset_convexHull ℝ _ ⟨0, rfl⟩⟩
      isExposed := (hexposed_tri t).1
      finrank_add_one := (hexposed_tri t).2 }
  have hfacet_verts : ∀ t : M.Tri,
      (facetOfTri t).vertices = Finset.univ.image (fun i : Fin 3 ↦ eVert (M.triVert t i)) := by
    intro t
    ext u
    simp only [ConvexPolytope.Facet.mem_vertices_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hu_car
      -- `u.1 = M.pos v`: if `v ∉ t`, `⟪triNormal t, u.1⟫ < 1`, impossible on `facetOfTri t`!
      obtain ⟨v, hv_eq⟩ := hv_mem_range u
      have hin1 : ⟪M.triNormal t, u.1⟫ = 1 := by
        have hconv_1 : convexHull ℝ (Set.range fun i : Fin 3 ↦ M.pos (M.triVert t i)) ⊆
            {z : Euc 3 | ⟪M.triNormal t, z⟫ = 1} := by
          refine convexHull_min ?_ ?_
          · rintro _ ⟨i, rfl⟩; exact hin_tri_eq1 t i
          · intro x₁ hx₁ x₂ hx₂ a b _ _ hab
            show ⟪M.triNormal t, a • x₁ + b • x₂⟫ = 1
            rw [inner_add_right, inner_smul_right, inner_smul_right]
            change a * ⟪M.triNormal t, x₁⟫ + b * ⟪M.triNormal t, x₂⟫ = 1
            rw [hx₁, hx₂]; linarith
        exact hconv_1 hu_car
      by_contra hnot
      push Not at hnot
      have hv_ne : ∀ i : Fin 3, M.triVert t i ≠ v := fun i h ↦
        hnot i (Subtype.ext (by simp [eVert, h, hv_eq]))
      have hlt := hstrict_wall t v hv_ne
      rw [hv_eq] at hlt
      linarith
    · rintro ⟨i, rfl⟩
      exact subset_convexHull ℝ _ ⟨i, rfl⟩
  have hfacet_inj : Function.Injective facetOfTri := fun t₁ t₂ h ↦ by
    have hv_eq := congrArg ConvexPolytope.Facet.vertices h
    rw [hfacet_verts t₁, hfacet_verts t₂] at hv_eq
    refine M.subdivide_canon_and_pos.2.2.2.2.2.2 t₁ t₂ fun i ↦ ?_
    have hmem : eVert (M.triVert t₁ i) ∈
        Finset.univ.image (fun j : Fin 3 ↦ eVert (M.triVert t₂ j)) := by
      rw [← hv_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    exact ⟨j, eVert.injective hj⟩
  have hfacet_surj : Function.Surjective facetOfTri := fun F ↦ by
    -- Every `F : P.Facet` has `3 ≤ F.vertices.card` (since `finrank = 2`):
    have hcard_ge3 : 3 ≤ F.vertices.card := by
      by_contra hlt3
      obtain ⟨u₀, hu₀⟩ := F.vertices_nonempty
      have hfin2 : Module.finrank ℝ (vectorSpan ℝ F.carrier) = 2 := by
        have := F.finrank_add_one; omega
      rw [F.carrier_eq_convexHull_vertices, ← direction_affineSpan, affineSpan_convexHull,
        direction_affineSpan] at hfin2
      let S_erase : Finset (Euc 3) := (F.vertices.erase u₀).image (fun u : P.Vertex ↦ u.1 - u₀.1)
      have hvspan_le :
          vectorSpan ℝ ((Subtype.val : P.Vertex → Euc 3) '' (F.vertices : Set P.Vertex)) ≤
            Submodule.span ℝ (S_erase : Set (Euc 3)) := by
        have hu₀_img : u₀.1 ∈ (Subtype.val : P.Vertex → Euc 3) '' (F.vertices : Set P.Vertex) :=
          ⟨u₀, hu₀, rfl⟩
        rw [vectorSpan_eq_span_vsub_set_right ℝ hu₀_img, Submodule.span_le]
        rintro _ ⟨_, ⟨u, huF, rfl⟩, rfl⟩
        by_cases hu : u = u₀
        · subst hu; simp
        · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨u, Finset.mem_erase.mpr ⟨hu, huF⟩, rfl⟩))
      have hle_card : Module.finrank ℝ (Submodule.span ℝ (S_erase : Set (Euc 3))) ≤ 1 := by
        have hc1 : S_erase.card ≤ (F.vertices.erase u₀).card := Finset.card_image_le
        have hc2 : (F.vertices.erase u₀).card + 1 = F.vertices.card :=
          Finset.card_erase_add_one hu₀
        exact (finrank_span_le_card (S_erase : Set (Euc 3))).trans (by simp; omega)
      have := Submodule.finrank_mono hvspan_le
      omega
    -- Barycenter `y₀` of `F.vertices` lies in `F.carrier ⊆ frontier P.carrier` (`meshGauge = 1`):
    set m := F.vertices.card
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    let y₀ : Euc 3 := ∑ u ∈ F.vertices, (m : ℝ)⁻¹ • u.1
    have hy₀_F : y₀ ∈ F.carrier := by
      rw [F.carrier_eq_convexHull_vertices]
      refine (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ inv_nonneg.mpr hm_pos.le) ?_
        (fun u hu ↦ subset_convexHull ℝ _ ⟨u, hu, rfl⟩)
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne']
    have hy₀_g1 : M.meshGauge y₀ = 1 := hfrontier_gauge y₀ (F.subset_frontier hy₀_F)
    obtain ⟨t, hyt⟩ := Set.mem_iUnion.mp (hcone_univ ▸ Set.mem_univ y₀)
    have hin_y₀ : ⟪M.triNormal t, y₀⟫ = 1 := ((hcone_both t y₀).2 hyt).symm.trans hy₀_g1
    -- Every `u ∈ F.vertices` must lie in `image (eVert ∘ triVert t)`:
    have hsub_F : F.vertices ⊆ Finset.univ.image (fun i : Fin 3 ↦ eVert (M.triVert t i)) := by
      intro u huF
      by_contra hnot
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hnot
      obtain ⟨v, hv_eq⟩ := hv_mem_range u
      have hv_ne : ∀ i : Fin 3, M.triVert t i ≠ v := fun i h ↦
        hnot i (Subtype.ext (by simp [eVert, h, hv_eq]))
      have hlt_u : ⟪M.triNormal t, u.1⟫ < 1 := hv_eq ▸ hstrict_wall t v hv_ne
      have hsum_lt : ⟪M.triNormal t, y₀⟫ < 1 := by
        dsimp only [y₀]
        rw [inner_sum]
        have hlt_s : (∑ w ∈ F.vertices, (m : ℝ)⁻¹ * ⟪M.triNormal t, w.1⟫) <
            ∑ _ ∈ F.vertices, (m : ℝ)⁻¹ * 1 := by
          refine Finset.sum_lt_sum (fun w _ ↦ ?_) ⟨u, huF, ?_⟩
          · obtain ⟨vw, hvw⟩ := hv_mem_range w
            exact mul_le_mul_of_nonneg_left
              (hvw ▸ (hg_ge_norm t _).trans_eq (hg_vert vw)) (inv_nonneg.mpr hm_pos.le)
          · exact mul_lt_mul_of_pos_left hlt_u (inv_pos.mpr hm_pos)
        simp only [inner_smul_right]
        refine hlt_s.trans_eq ?_
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, mul_inv_cancel₀ hm_pos.ne']
      linarith
    have hcard_img : (Finset.univ.image (fun i : Fin 3 ↦ eVert (M.triVert t i))).card = 3 := by
      rw [Finset.card_image_of_injective Finset.univ
        (fun i j h ↦ M.basic_props.1 t (eVert.injective h)), Finset.card_univ, Fintype.card_fin]
    have hverts_eq_F : F.vertices = (facetOfTri t).vertices := by
      rw [hfacet_verts t]
      exact Finset.eq_of_subset_of_card_le hsub_F (by omega)
    refine ⟨t, ConvexPolytope.Facet.ext ?_⟩
    rw [(facetOfTri t).carrier_eq_convexHull_vertices, F.carrier_eq_convexHull_vertices,
      hverts_eq_F]
  let eFacet : M.Tri ≃ P.Facet := Equiv.ofBijective facetOfTri ⟨hfacet_inj, hfacet_surj⟩
  have heFacet_props : ∀ t : M.Tri,
      (eFacet t).carrier = convexHull ℝ (Set.range fun i : Fin 3 ↦ M.pos (M.triVert t i)) ∧
      (Subtype.val : P.Vertex → Euc 3) '' ((eFacet t).vertices : Set P.Vertex) =
        Set.range (fun i : Fin 3 ↦ M.pos (M.triVert t i)) := fun t ↦ by
    refine ⟨rfl, ?_⟩
    change (Subtype.val : P.Vertex → Euc 3) '' ((facetOfTri t).vertices : Set P.Vertex) = _
    rw [hfacet_verts t]
    ext z
    simp [eVert]
  have hcard_F : Fintype.card P.Facet = 20 * 4 ^ k := by
    rw [← Fintype.card_congr eFacet, (icosahedronMesh_counts_and_antipodal k).2.1]
  -- 5. $1$-skeleton adjacency characterization:
  have hadj_iff : ∀ u v : P.Vertex, P.oneSkeleton.Adj u v ↔
      ∃ (t : M.Tri) (i j : Fin 3), i ≠ j ∧
        M.pos (M.triVert t i) = u.1 ∧ M.pos (M.triVert t j) = v.1 := by
    intro u v
    constructor
    · intro hadj
      let mid : Euc 3 := (1 / 2 : ℝ) • u.1 + (1 / 2 : ℝ) • v.1
      have hmid_seg : mid ∈ segment ℝ u.1 v.1 :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
      have hmid_fr : mid ∈ frontier P.carrier := P.edge_subset_frontier (by decide) hadj hmid_seg
      have hmid_g1 : M.meshGauge mid = 1 := hfrontier_gauge mid hmid_fr
      obtain ⟨t, hmt⟩ := Set.mem_iUnion.mp (hcone_univ ▸ Set.mem_univ mid)
      have hin_mid : ⟪M.triNormal t, mid⟫ = 1 := ((hcone_both t mid).2 hmt).symm.trans hmid_g1
      obtain ⟨vu, hvu⟩ := hv_mem_range u
      obtain ⟨vv, hvv⟩ := hv_mem_range v
      have hle_u : ⟪M.triNormal t, u.1⟫ ≤ 1 := hvu ▸ (hg_ge_norm t _).trans_eq (hg_vert vu)
      have hle_v : ⟪M.triNormal t, v.1⟫ ≤ 1 := hvv ▸ (hg_ge_norm t _).trans_eq (hg_vert vv)
      dsimp only [mid] at hin_mid
      rw [inner_add_right, inner_smul_right, inner_smul_right] at hin_mid
      have hu_eq1 : ⟪M.triNormal t, u.1⟫ = 1 := by linarith
      have hv_eq1 : ⟪M.triNormal t, v.1⟫ = 1 := by linarith
      have hmem_u : ∃ i : Fin 3, M.triVert t i = vu := by
        by_contra hno; push Not at hno
        have := hstrict_wall t vu hno; rw [hvu] at this; linarith
      have hmem_v : ∃ j : Fin 3, M.triVert t j = vv := by
        by_contra hno; push Not at hno
        have := hstrict_wall t vv hno; rw [hvv] at this; linarith
      obtain ⟨i, hi⟩ := hmem_u
      obtain ⟨j, hj⟩ := hmem_v
      have hij : i ≠ j := fun h ↦ hadj.1 (Subtype.ext (by rw [← hvu, ← hi, h, hj, hvv]))
      exact ⟨t, i, j, hij, (congrArg M.pos hi).trans hvu, (congrArg M.pos hj).trans hvv⟩
    · rintro ⟨t, i, j, hij, hi_u, hj_v⟩
      have huv_ne : u ≠ v := fun h ↦
        hij (M.basic_props.1 t (M.pos_injective
          (hi_u.trans ((congrArg Subtype.val h).trans hj_v.symm))))
      refine ⟨huv_ne, fun _ ↦ ?_⟩
      -- Expose `segment ℝ u.1 v.1` by `(1/2) • (triNormal t + triNormal (twin (t, s)).1)`!
      obtain ⟨s, hor_s⟩ : ∃ s : Fin 3,
          (i = nextFin3 s ∧ j = prevFin3 s) ∨ (i = prevFin3 s ∧ j = nextFin3 s) :=
        (by decide : ∀ x y : Fin 3, x ≠ y → ∃ s : Fin 3,
          (x = nextFin3 s ∧ y = prevFin3 s) ∨ (x = prevFin3 s ∧ y = nextFin3 s)) i j hij
      set t' := (M.twin (t, s)).1
      let w_e : Euc 3 := (1 / 2 : ℝ) • (M.triNormal t + M.triNormal t')
      let ℓ_e : Euc 3 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Euc 3) w_e
      have hℓ_e : ∀ z : Euc 3, ℓ_e z = (1 / 2 : ℝ) * (⟪M.triNormal t, z⟫ + ⟪M.triNormal t', z⟫) :=
        fun z ↦ by
          change ⟪w_e, z⟫ = _
          dsimp only [w_e]
          rw [real_inner_smul_left, inner_add_left]
      have hu_t' : ⟪M.triNormal t', u.1⟫ = 1 := by
        rw [← hi_u]
        rcases hor_s with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rw [← M.twin_dst (t, s)]; exact hin_tri_eq1 t' _
        · rw [← M.twin_src (t, s)]; exact hin_tri_eq1 t' _
      have hv_t' : ⟪M.triNormal t', v.1⟫ = 1 := by
        rw [← hj_v]
        rcases hor_s with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · rw [← M.twin_src (t, s)]; exact hin_tri_eq1 t' _
        · rw [← M.twin_dst (t, s)]; exact hin_tri_eq1 t' _
      have hℓ_le1 : ∀ z ∈ P.carrier, ℓ_e z ≤ 1 := fun z hz ↦ by
        rw [hℓ_e]; rw [hcarrier_eq] at hz
        have h1 := (hg_ge_norm t z).trans hz
        have h2 := (hg_ge_norm t' z).trans hz
        linarith
      refine ⟨ℓ_e, Subset.antisymm ?_ ?_⟩
      · rw [← convexHull_pair]
        refine convexHull_min ?_ ?_
        · rintro _ (rfl | rfl)
          · exact ⟨u.2.1, fun z hz ↦ by
              rw [hℓ_e u.1, ← hi_u, hin_tri_eq1 t i, hi_u, hu_t']; linarith [hℓ_le1 z hz]⟩
          · exact ⟨v.2.1, fun z hz ↦ by
              rw [hℓ_e v.1, ← hj_v, hin_tri_eq1 t j, hj_v, hv_t']; linarith [hℓ_le1 z hz]⟩
        · intro x₁ hx₁ x₂ hx₂ a b ha hb hab
          refine ⟨P.convex hx₁.1 hx₂.1 ha hb hab, fun z hz ↦ ?_⟩
          have h1 := hx₁.2 z hz; have h2 := hx₂.2 z hz
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          calc ℓ_e z = (a + b) * ℓ_e z := by rw [hab, one_mul]
            _ = a * ℓ_e z + b * ℓ_e z := add_mul a b (ℓ_e z)
            _ ≤ a * ℓ_e x₁ + b * ℓ_e x₂ :=
                add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
      · rintro x ⟨hxP, hx_max⟩
        have hge1 : 1 ≤ ℓ_e x := by
          have := hx_max u.1 u.2.1
          rw [hℓ_e u.1, ← hi_u, hin_tri_eq1 t i, hi_u, hu_t'] at this
          linarith
        have heq_e : ℓ_e x = 1 := le_antisymm (hℓ_le1 x hxP) hge1
        rw [hP_conv, convexHull_eq] at hxP
        obtain ⟨ι, s_f, w, q_f, hw₀, hw₁, hq_mem, hx_cm⟩ := hxP
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw₁] at hx_cm
        subst hx_cm
        -- Every `m ∈ s_f` with `0 < w m` must lie in `{u.1, v.1}`!
        have hmem_uv : ∀ m ∈ s_f, 0 < w m → q_f m ∈ ({u.1, v.1} : Set (Euc 3)) := by
          intro m hm hwm
          obtain ⟨vm, hvm_qf⟩ := hq_mem m hm
          by_contra hnot_uv
          rw [← hvm_qf] at hnot_uv
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot_uv
          -- Cannot belong to BOTH `t` and `t'`, because `t ∩ t' = {triVert t i, triVert t j}`!
          have hnot_both : ¬ ((∃ a, M.triVert t a = vm) ∧ (∃ b, M.triVert t' b = vm)) := by
            rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
            have ha_ne_s : a ≠ s := by
              rintro rfl
              have hinv := M.twin_involutive (t, a)
              have hlt := (M.meshGauge_cramer_and_basic hac_in).2.2.2.2.2.2.2 (M.twin (t, a))
              rw [hinv] at hlt
              have heq1 := hin_tri_eq1 t' b
              rw [hb, ← ha] at heq1
              linarith
            have hor_a : a = i ∨ a = j := by
              rcases hor_s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact (by decide : ∀ x y : Fin 3, x ≠ y → x = nextFin3 y ∨ x = prevFin3 y)
                  a s ha_ne_s
              · exact ((by decide : ∀ x y : Fin 3, x ≠ y → x = nextFin3 y ∨ x = prevFin3 y)
                  a s ha_ne_s).symm
            rcases hor_a with rfl | rfl
            · exact hnot_uv.1 (ha ▸ hi_u)
            · exact hnot_uv.2 (ha ▸ hj_v)
          have hlt_vm : ℓ_e (q_f m) < 1 := by
            rw [← hvm_qf, hℓ_e]
            have hle_t := (hg_ge_norm t _).trans_eq (hg_vert vm)
            have hle_t' := (hg_ge_norm t' _).trans_eq (hg_vert vm)
            by_cases hmt_in : ∃ a, M.triVert t a = vm
            · have hno_t' : ∀ b, M.triVert t' b ≠ vm :=
                fun b hb ↦ hnot_both ⟨hmt_in, ⟨b, hb⟩⟩
              have := hstrict_wall t' vm hno_t'
              linarith
            · push Not at hmt_in
              have := hstrict_wall t vm hmt_in
              linarith
          have hlt_sum : (∑ r ∈ s_f, w r * ℓ_e (q_f r)) < ∑ r ∈ s_f, w r * 1 := by
            refine Finset.sum_lt_sum (fun r hr ↦ ?_) ⟨m, hm, mul_lt_mul_of_pos_left hlt_vm hwm⟩
            obtain ⟨vr, hvr⟩ := hq_mem r hr
            exact mul_le_mul_of_nonneg_left
              (hℓ_le1 _ (by rw [← hvr, hP_conv]; exact subset_convexHull ℝ _ ⟨vr, rfl⟩))
              (hw₀ r hr)
          rw [map_sum] at heq_e
          simp only [map_smul, smul_eq_mul] at heq_e
          rw [← Finset.sum_mul, hw₁, mul_one] at hlt_sum
          linarith
        rw [← convexHull_pair]
        let q' : ι → Euc 3 := fun m ↦ if 0 < w m then q_f m else u.1
        have hsum_q' : (∑ m ∈ s_f, w m • q_f m) = ∑ m ∈ s_f, w m • q' m := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          dsimp only [q']
          split_ifs with hp
          · rfl
          · have hw0 : w m = 0 := le_antisymm (not_lt.mp hp) (hw₀ m hm)
            simp [hw0]
        rw [hsum_q']
        exact (convex_convexHull ℝ {u.1, v.1}).sum_mem hw₀ hw₁ fun m hm ↦ by
          dsimp only [q']
          split_ifs with hp
          · exact subset_convexHull ℝ _ (hmem_uv m hm hp)
          · exact subset_convexHull ℝ _ (by simp)
  -- 6. Simpliciality, edge bounds, Jung Voronoi radius, support height, and vertex diameter:
  have hSimp : IsSimplicialPolytope P := fun F ↦ by
    obtain ⟨t, rfl⟩ := eFacet.surjective F
    change (facetOfTri t).vertices.card = 3 ∧
      ∀ u ∈ (facetOfTri t).vertices, ∀ v ∈ (facetOfTri t).vertices, u ≠ v →
        P.oneSkeleton.Adj u v
    refine ⟨?_, fun u hu v hv hne ↦ ?_⟩
    · rw [hfacet_verts t,
        Finset.card_image_of_injective Finset.univ
          (fun i j h ↦ M.basic_props.1 t (eVert.injective h)),
        Finset.card_univ, Fintype.card_fin]
    · rw [hfacet_verts t] at hu hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      have hij : i ≠ j := fun h ↦ hne (congrArg _ (congrArg _ h))
      exact (hadj_iff _ _).mpr ⟨t, i, j, hij, rfl, rfl⟩
  have hmin_edge : 2 * icoSMin k ≤ minEdgeLength P := by
    have hne := polytopeDirectedEdges_nonempty P (by decide)
    rw [minEdgeLength, dite_eq_left hne, Finset.le_inf'_iff]
    rintro ⟨u, v⟩ hp
    obtain ⟨t, i, j, hij, hi_u, hj_v⟩ :=
      (hadj_iff u v).mp ((mem_polytopeDirectedEdges_iff P _).mp hp)
    have hlb := (hchords t i j hij).1
    rw [← hi_u, ← hj_v]; linarith
  have hmax_edge : maxEdgeLength P ≤ 2 * icoSMax k := by
    have hne := polytopeDirectedEdges_nonempty P (by decide)
    rw [maxEdgeLength, dite_eq_left hne, Finset.sup'_le_iff]
    rintro ⟨u, v⟩ hp
    obtain ⟨t, i, j, hij, hi_u, hj_v⟩ :=
      (hadj_iff u v).mp ((mem_polytopeDirectedEdges_iff P _).mp hp)
    have hub := (hchords t i j hij).2
    rw [← hi_u, ← hj_v]; linarith
  have hR_ub : boundaryVoronoiRadius P (by decide) ≤ 2 * icoSMax k / Real.sqrt 3 :=
    (lem_jung_voronoi_radius_dim3 P hSimp).trans
      (div_le_div_of_nonneg_right hmax_edge (Real.sqrt_nonneg 3))
  refine ⟨hcarrier_eq, h0_int, hsub_ball1, hverts_eq, hv_norm, hcard_V, ⟨eFacet, heFacet_props⟩,
    hcard_F, hadj_iff, hSimp, hmin_edge, hmax_edge, hR_ub, fun h0 ↦ ?_⟩
  -- Support height `c_k ≤ minInscribedSupport P _ h0`:
  have hsupp_P : icoInballRadius k ≤ minInscribedSupport P (by decide) h0 := by
    rw [minInscribedSupport, Finset.le_inf'_iff]
    intro F _
    obtain ⟨t, rfl⟩ := eFacet.surjective F
    obtain ⟨hwF, hsF_pos, hFeq, _⟩ := inscribedFacetNormal_props P h0 (eFacet t)
    set wF := inscribedFacetNormal P h0 (eFacet t)
    set sF := inscribedFacetSupport P h0 (eFacet t)
    -- `sF⁻¹ • wF` agrees with `M.triNormal t` on `{p_0, p_1, p_2}`, hence `sF = ‖triNormal t‖⁻¹`:
    have hwt_eq : sF⁻¹ • wF = M.triNormal t := by
      have h_on_i : ∀ i : Fin 3, ⟪sF⁻¹ • wF, M.pos (M.triVert t i)⟫ =
          ⟪M.triNormal t, M.pos (M.triVert t i)⟫ := fun i ↦ by
        have hp_mem : M.pos (M.triVert t i) ∈ (eFacet t).carrier := by
          rw [(heFacet_props t).1]; exact subset_convexHull ℝ _ ⟨i, rfl⟩
        rw [real_inner_smul_left, hFeq _ hp_mem, inv_mul_cancel₀ hsF_pos.ne', hin_tri_eq1 t i]
      apply ext_inner_right ℝ
      intro z
      obtain ⟨hz_sum, _, _⟩ := hcramer t z
      conv_lhs => rw [hz_sum]
      conv_rhs => rw [hz_sum]
      rw [inner_sum, inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right, inner_smul_right, h_on_i i]
    have hnorm_eq : ‖M.triNormal t‖ = sF⁻¹ := by
      rw [← hwt_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsF_pos), hwF, mul_one]
    have hsF_eq : sF = ‖M.triNormal t‖⁻¹ := by rw [hnorm_eq, inv_inv]
    rw [hsF_eq]
    exact (hsupp_all t).2.1
  -- Antipodal vertex diameter `c_k * π ≤ vertexBoundaryDiam P _`:
  obtain ⟨_, _, v_pos, v_neg, hv_pos, hv_neg⟩ := icosahedronMesh_counts_and_antipodal k
  let u_p : P.Vertex := eVert v_pos
  let u_m : P.Vertex := eVert v_neg
  have hbi := (inscribed_originRadialProj_biLipschitz P (by decide) h0 hsub_ball1
    (vertexBoundaryPoint P (by decide) u_p) (vertexBoundaryPoint P (by decide) u_m)).1
  set projS := originRadialHomeomorph P (by decide) h0
  have hdist_pi : dist (projS (vertexBoundaryPoint P (by decide) u_p))
      (projS (vertexBoundaryPoint P (by decide) u_m)) = Real.pi := by
    rw [RoundSphere.dist_eq_mul_angle one_pos, one_mul]
    have hp_val := originRadialHomeomorph_val P (by decide) h0
      (vertexBoundaryPoint P (by decide) u_p)
    have hm_val := originRadialHomeomorph_val P (by decide) h0
      (vertexBoundaryPoint P (by decide) u_m)
    let hiso := eucSuccEquiv 3 (by decide)
    have hang : InnerProductGeometry.angle
        ((projS (vertexBoundaryPoint P (by decide) u_p)).val - 0)
        ((projS (vertexBoundaryPoint P (by decide) u_m)).val - 0) =
        InnerProductGeometry.angle
          (‖u_p.1‖⁻¹ • u_p.1) (‖u_m.1‖⁻¹ • u_m.1) := by
      calc InnerProductGeometry.angle
            ((projS (vertexBoundaryPoint P (by decide) u_p)).val - 0)
            ((projS (vertexBoundaryPoint P (by decide) u_m)).val - 0)
          = InnerProductGeometry.angle
              (hiso (projS (vertexBoundaryPoint P (by decide) u_p)).val)
              (hiso (projS (vertexBoundaryPoint P (by decide) u_m)).val) := by
            simp [InnerProductGeometry.angle, hiso.inner_map_map, hiso.norm_map]
        _ = _ := by rw [hp_val, hm_val]; rfl
    rw [hang, hv_norm u_p, hv_norm u_m, inv_one, one_smul, one_smul]
    have hup_val : u_p.1 = icoPos0 0 := hv_pos
    have hum_val : u_m.1 = -icoPos0 0 := hv_neg
    have hp0_ne : icoPos0 0 ≠ 0 := by
      intro hz0
      have h1 := (icoPos0_verified_props.1 0)
      rw [hz0, norm_zero] at h1
      exact zero_ne_one h1
    rw [hup_val, hum_val, InnerProductGeometry.angle_self_neg_of_ne_zero hp0_ne]
  have hbdd : Bornology.IsBounded (vertexBoundarySet P (by decide)) :=
    BoundedSpace.bounded_univ.subset (subset_univ _)
  have hd_le_diam : dist (vertexBoundaryPoint P (by decide) u_p)
      (vertexBoundaryPoint P (by decide) u_m) ≤ vertexBoundaryDiam P (by decide) :=
    Metric.dist_le_diam_of_mem hbdd ⟨u_p, rfl⟩ ⟨u_m, rfl⟩
  have hdiam_ge : icoInballRadius k * Real.pi ≤ vertexBoundaryDiam P (by decide) := by
    calc icoInballRadius k * Real.pi
        ≤ minInscribedSupport P (by decide) h0 * Real.pi :=
          mul_le_mul_of_nonneg_right hsupp_P Real.pi_pos.le
      _ = minInscribedSupport P (by decide) h0 *
            dist (projS (vertexBoundaryPoint P (by decide) u_p))
              (projS (vertexBoundaryPoint P (by decide) u_m)) := by rw [hdist_pi]
      _ ≤ dist (vertexBoundaryPoint P (by decide) u_p)
            (vertexBoundaryPoint P (by decide) u_m) := hbi
      _ ≤ vertexBoundaryDiam P (by decide) := hd_le_diam
  exact ⟨hsupp_P, hdiam_ge⟩

/-- **Lemma `lem_geodesic_icosahedron_acuteness` (`lem:geodesic-icosahedron-acuteness`,
`AlexandrovSpectralPolytopes-2026.tex` L1948–2009)**:
for every $k \in \mathbb{N}$, the $k$-th dyadic geodesic icosahedron
`P := geodesicIcosahedron k : ConvexPolytope 3` satisfies:
1. $|V(I_k)| = 10 \cdot 4^k + 2$ and $|\mathcal{F}(I_k)| = 20 \cdot 4^k$;
2. $V(I_k) = V_k$ (`Set.range (icosahedronMesh k).pos`), $\mathcal{F}(I_k) \simeq \mathcal{T}_k$,
   and `IsSimplicialPolytope (geodesicIcosahedron k)`;
3. $2 s_k^{\mathrm{rec}} \le \ell_{\min}(I_k) \le \ell_{\max}(I_k) \le 2 S_k^{\mathrm{rec}}$ and
   $\ell_{\max}(I_k) / \ell_{\min}(I_k) \le \rho_k^{\mathrm{rec}} < 4 / 3$;
4. every interior angle $\theta$ of every triangular facet $F \in \mathcal{F}(I_k)$ satisfies
   $\cos \theta > 1 / 12 > 0$ ($\theta < \pi / 2$). -/
theorem lem_geodesic_icosahedron_acuteness (k : ℕ) :
    let P := geodesicIcosahedron k
    let M := icosahedronMesh k
    Fintype.card P.Vertex = 10 * 4 ^ k + 2 ∧
    Fintype.card P.Facet = 20 * 4 ^ k ∧
    P.vertices = Set.range M.pos ∧
    (∃ eF : M.Tri ≃ P.Facet,
      ∀ t : M.Tri,
        (eF t).carrier = convexHull ℝ (Set.range fun i : Fin 3 ↦ M.pos (M.triVert t i))) ∧
    IsSimplicialPolytope P ∧
    2 * icoSMin k ≤ minEdgeLength P ∧
    maxEdgeLength P ≤ 2 * icoSMax k ∧
    maxEdgeLength P / minEdgeLength P ≤ icoRho k ∧
    maxEdgeLength P / minEdgeLength P < 4 / 3 ∧
    (∀ (F : P.Facet) {u v w : P.Vertex},
      u ∈ F.vertices → v ∈ F.vertices → w ∈ F.vertices →
      u ≠ w → v ≠ w → u ≠ v →
      1 / 12 < Real.cos (InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1)) ∧
      InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1) < Real.pi / 2) := by
  obtain ⟨_, _, _, hverts, _, hcard_V, ⟨eF, heF⟩, hcard_F, _, hSimp, hmin_e, hmax_e, _, _⟩ :=
    geodesicIcosahedron_structure k
  obtain ⟨hs_pos, _, _, _, _, hrho_lt, _⟩ := icoRec_bounds_and_mesh_halfChords k
  have hmin_pos : 0 < minEdgeLength (geodesicIcosahedron k) :=
    minEdgeLength_pos (geodesicIcosahedron k) (by decide)
  have hrat_le : maxEdgeLength (geodesicIcosahedron k) / minEdgeLength (geodesicIcosahedron k) ≤
      icoRho k := by
    have h1 : maxEdgeLength (geodesicIcosahedron k) / minEdgeLength (geodesicIcosahedron k) ≤
        (2 * icoSMax k) / (2 * icoSMin k) := by
      calc maxEdgeLength (geodesicIcosahedron k) / minEdgeLength (geodesicIcosahedron k)
          ≤ (2 * icoSMax k) / minEdgeLength (geodesicIcosahedron k) :=
            div_le_div_of_nonneg_right hmax_e hmin_pos.le
        _ ≤ (2 * icoSMax k) / (2 * icoSMin k) :=
            div_le_div_of_nonneg_left
              (hmin_pos.le.trans ((minEdgeLength_le_maxEdgeLength _ (by decide)).trans hmax_e))
              (by positivity) hmin_e
    refine h1.trans_eq ?_
    dsimp [icoRho]; field_simp [hs_pos.ne']
  refine ⟨hcard_V, hcard_F, hverts, ⟨eF, fun t ↦ (heF t).1⟩, hSimp, hmin_e, hmax_e,
    hrat_le, hrat_le.trans_lt hrho_lt, fun F {u v w} hu hv hw huw hvw huv ↦ ?_⟩
  obtain ⟨t, rfl⟩ := eF.surjective F
  have himg := (heF t).2
  have hu_r : u.1 ∈ Set.range (fun i : Fin 3 ↦ (icosahedronMesh k).pos
      ((icosahedronMesh k).triVert t i)) := himg ▸ ⟨u, hu, rfl⟩
  have hv_r : v.1 ∈ Set.range (fun i : Fin 3 ↦ (icosahedronMesh k).pos
      ((icosahedronMesh k).triVert t i)) := himg ▸ ⟨v, hv, rfl⟩
  have hw_r : w.1 ∈ Set.range (fun i : Fin 3 ↦ (icosahedronMesh k).pos
      ((icosahedronMesh k).triVert t i)) := himg ▸ ⟨w, hw, rfl⟩
  obtain ⟨i, hi⟩ := hu_r
  obtain ⟨j, hj⟩ := hv_r
  obtain ⟨r, hr⟩ := hw_r
  have hir : i ≠ r := fun h ↦
    huw (Subtype.ext (hi.symm.trans ((congrArg _ (congrArg _ h)).trans hr)))
  have hjr : j ≠ r := fun h ↦
    hvw (Subtype.ext (hj.symm.trans ((congrArg _ (congrArg _ h)).trans hr)))
  have hij : i ≠ j := fun h ↦
    huv (Subtype.ext (hi.symm.trans ((congrArg _ (congrArg _ h)).trans hj)))
  obtain ⟨hcos, _, hang⟩ := (icosahedronMesh_acute_and_support k).1 t i j r hir hjr hij
  rw [← hi, ← hj, ← hr]
  exact ⟨hcos, hang⟩

/-- Concrete Bobenko–Springborn `IntrinsicDelaunay3 (geodesicIcosahedron k)` structure on the
boundary of every dyadic geodesic icosahedron `geodesicIcosahedron k` (`L1955`), built from
`canonicalPullingTriangulation` and strict facet acuteness ($\alpha_e + \beta_e < \pi$). -/
noncomputable def geodesicIcosahedron_delaunay3 (k : ℕ) :
    IntrinsicDelaunay3 (geodesicIcosahedron k) := by
  let P := geodesicIcosahedron k
  let M := icosahedronMesh k
  let PT := canonicalPullingTriangulation P (by decide : 3 ≤ 3)
  let T := PT.toIntrinsicDeltaComplex
  let hstr := geodesicIcosahedron_structure k
  let eFacet : M.Tri ≃ P.Facet := Classical.choose hstr.2.2.2.2.2.2.1
  have heFacet := Classical.choose_spec hstr.2.2.2.2.2.2.1
  have hSimp : IsSimplicialPolytope P := hstr.2.2.2.2.2.2.2.2.2.1
  have hac_facet := (lem_geodesic_icosahedron_acuteness k).2.2.2.2.2.2.2.2.2
  -- 1. `PT.cellFacet : T.Cell → P.Facet` is bijective (`simplicial_card_cell_per_facet`):
  have hcellFacet_bij : Function.Bijective PT.cellFacet := by
    refine ⟨fun c₁ c₂ h ↦ ?_, fun F ↦ ?_⟩
    · have hcard := PT.simplicial_card_cell_per_facet hSimp (PT.cellFacet c₂)
      have hc₁ : c₁ ∈ Finset.univ.filter (fun c : T.Cell ↦ PT.cellFacet c = PT.cellFacet c₂) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ c₁, h⟩
      have hc₂ : c₂ ∈ Finset.univ.filter (fun c : T.Cell ↦ PT.cellFacet c = PT.cellFacet c₂) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ c₂, rfl⟩
      exact Finset.card_le_one_iff.mp hcard.le hc₁ hc₂
    · have hcard := PT.simplicial_card_cell_per_facet hSimp F
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (hcard.symm ▸ one_pos)
      exact ⟨c, (Finset.mem_filter.mp hc).2⟩
  let eCell : T.Cell ≃ M.Tri := (Equiv.ofBijective PT.cellFacet hcellFacet_bij).trans eFacet.symm
  have heCell_facet : ∀ c : T.Cell, eFacet (eCell c) = PT.cellFacet c :=
    fun c ↦ eFacet.apply_symm_apply (PT.cellFacet c)
  -- 2. For each `c : T.Cell`, `T.cellVertex c : Fin 3 → P.Vertex` matches `M.triVert (eCell c)` via
  -- a bijection `eIdx c : Fin 3 ≃ Fin 3`:
  have hex_idx : ∀ (c : T.Cell) (i : Fin 3),
      ∃ r : Fin 3, M.pos (M.triVert (eCell c) r) = (T.cellVertex c i).1 := fun c i ↦ by
    have hmem : T.cellVertex c i ∈ (eFacet (eCell c)).vertices := by
      rw [heCell_facet c]; exact PT.cellVertex_mem_facet c i
    have himg : (T.cellVertex c i).1 ∈
        Set.range (fun r : Fin 3 ↦ M.pos (M.triVert (eCell c) r)) :=
      (heFacet (eCell c)).2 ▸ ⟨T.cellVertex c i, hmem, rfl⟩
    exact himg
  let toMeshIdx : T.Cell → Fin 3 → Fin 3 := fun c i ↦ Classical.choose (hex_idx c i)
  have htoMeshIdx_spec : ∀ (c : T.Cell) (i : Fin 3),
      M.pos (M.triVert (eCell c) (toMeshIdx c i)) = (T.cellVertex c i).1 :=
    fun c i ↦ Classical.choose_spec (hex_idx c i)
  have htoMeshIdx_inj : ∀ c : T.Cell, Function.Injective (toMeshIdx c) := fun c i j hij ↦ by
    have hval : (T.cellVertex c i).1 = (T.cellVertex c j).1 := by
      rw [← htoMeshIdx_spec c i, hij, htoMeshIdx_spec c j]
    exact PT.cellVertex_injective c (Subtype.ext hval)
  let eIdx : T.Cell → (Fin 3 ≃ Fin 3) := fun c ↦
    Equiv.ofBijective (toMeshIdx c) ((Finite.injective_iff_bijective).mp (htoMeshIdx_inj c))
  let eSide : T.Cell × Fin 3 ≃ M.Tri × Fin 3 :=
    { toFun := fun s ↦ (eCell s.1, eIdx s.1 s.2)
      invFun := fun u ↦ (eCell.symm u.1, (eIdx (eCell.symm u.1)).symm u.2)
      left_inv := fun s ↦ by simp
      right_inv := fun u ↦ by simp }
  let twinT : T.Cell × Fin 3 → T.Cell × Fin 3 := fun s ↦ eSide.symm (M.twin (eSide s))
  have htwin_inv : Function.Involutive twinT := fun s ↦ by
    dsimp only [twinT]
    rw [Equiv.apply_symm_apply, M.twin_involutive, Equiv.symm_apply_apply]
  have htwin_ne : ∀ s : T.Cell × Fin 3, twinT s ≠ s := fun s h ↦ by
    have h1 := congrArg eSide h
    dsimp only [twinT] at h1
    rw [Equiv.apply_symm_apply] at h1
    exact M.basic_props.2.2.2.2 (eSide s) h1
  -- 3. `twin_endpoints`: unordered endpoint pairs across `s` and `twinT s` coincide:
  have htwin_end : ∀ s : T.Cell × Fin 3,
      let u₁ := T.cellVertex s.1 (triangleSideIdx1 s.2)
      let v₁ := T.cellVertex s.1 (triangleSideIdx2 s.2)
      let u₂ := T.cellVertex (twinT s).1 (triangleSideIdx1 (twinT s).2)
      let v₂ := T.cellVertex (twinT s).1 (triangleSideIdx2 (twinT s).2)
      (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
    intro s
    -- Map endpoint indices through `eIdx`: for any bijection `e : Fin 3 ≃ Fin 3` and `k : Fin 3`,
    -- `{e (sideIdx1 k), e (sideIdx2 k)} = {nextFin3 (e k), prevFin3 (e k)}`!
    have hpair_eq : ∀ (e : Fin 3 ≃ Fin 3) (a : Fin 3),
        (e (triangleSideIdx1 a) = nextFin3 (e a) ∧ e (triangleSideIdx2 a) = prevFin3 (e a)) ∨
        (e (triangleSideIdx1 a) = prevFin3 (e a) ∧ e (triangleSideIdx2 a) = nextFin3 (e a)) := by
      intro e a
      have h1_ne : e (triangleSideIdx1 a) ≠ e a :=
        e.injective.ne ((by decide : ∀ x : Fin 3, triangleSideIdx1 x ≠ x) a)
      have h2_ne : e (triangleSideIdx2 a) ≠ e a :=
        e.injective.ne ((by decide : ∀ x : Fin 3, triangleSideIdx2 x ≠ x) a)
      have h12_ne : e (triangleSideIdx1 a) ≠ e (triangleSideIdx2 a) :=
        e.injective.ne ((by decide : ∀ x : Fin 3, triangleSideIdx1 x ≠ triangleSideIdx2 x) a)
      exact (by decide : ∀ x y z : Fin 3, x ≠ z → y ≠ z → x ≠ y →
        (x = nextFin3 z ∧ y = prevFin3 z) ∨ (x = prevFin3 z ∧ y = nextFin3 z))
        _ _ _ h1_ne h2_ne h12_ne
    have hval_vert : ∀ (c : T.Cell) (i : Fin 3),
        (T.cellVertex c i).1 = M.pos (M.triVert (eCell c) (eIdx c i)) :=
      fun c i ↦ (htoMeshIdx_spec c i).symm
    set ms := eSide s
    have htw_eCell : eCell (twinT s).1 = (M.twin ms).1 := by
      change eCell (eSide.symm (M.twin ms)).1 = (M.twin ms).1
      exact eCell.apply_symm_apply (M.twin ms).1
    have htw_eIdx : eIdx (twinT s).1 (twinT s).2 = (M.twin ms).2 := by
      change eIdx (eCell.symm (M.twin ms).1)
        ((eIdx (eCell.symm (M.twin ms).1)).symm (M.twin ms).2) = (M.twin ms).2
      exact (eIdx _).apply_symm_apply (M.twin ms).2
    have hsrc_m : M.pos (M.triVert (M.twin ms).1 (nextFin3 (M.twin ms).2)) =
        M.pos (M.triVert ms.1 (prevFin3 ms.2)) := congrArg M.pos (M.twin_src ms)
    have hdst_m : M.pos (M.triVert (M.twin ms).1 (prevFin3 (M.twin ms).2)) =
        M.pos (M.triVert ms.1 (nextFin3 ms.2)) := congrArg M.pos (M.twin_dst ms)
    rcases hpair_eq (eIdx s.1) s.2 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
      rcases hpair_eq (eIdx (twinT s).1) (twinT s).2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · refine Or.inr ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · rw [hval_vert, hval_vert, h1a, h2b, htw_eCell, htw_eIdx, hdst_m]; rfl
      · rw [hval_vert, hval_vert, h1b, h2a, htw_eCell, htw_eIdx, hsrc_m]; rfl
    · refine Or.inl ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · rw [hval_vert, hval_vert, h1a, h2a, htw_eCell, htw_eIdx, hdst_m]; rfl
      · rw [hval_vert, hval_vert, h1b, h2b, htw_eCell, htw_eIdx, hsrc_m]; rfl
    · refine Or.inl ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · rw [hval_vert, hval_vert, h1a, h2a, htw_eCell, htw_eIdx, hsrc_m]; rfl
      · rw [hval_vert, hval_vert, h1b, h2b, htw_eCell, htw_eIdx, hdst_m]; rfl
    · refine Or.inr ⟨Subtype.ext ?_, Subtype.ext ?_⟩
      · rw [hval_vert, hval_vert, h1a, h2b, htw_eCell, htw_eIdx, hsrc_m]; rfl
      · rw [hval_vert, hval_vert, h1b, h2a, htw_eCell, htw_eIdx, hdst_m]; rfl
  -- 4. `sideOppositeAngle T s < π / 2` for every side `s : T.Cell × Fin 3` by side-length equality:
  have hside_acute : ∀ s : T.Cell × Fin 3, sideOppositeAngle T s < Real.pi / 2 := fun s ↦ by
    set c := s.1
    set k_i := s.2
    set i₁ := triangleSideIdx1 k_i
    set i₂ := triangleSideIdx2 k_i
    -- Side lengths of `T.simplex c` equal Euclidean vertex distances on `PT.cellFacet c`:
    have hnorm_eq : ∀ a b : Fin 3,
        ‖(T.simplex c).vertex a - (T.simplex c).vertex b‖ =
          ‖(T.cellVertex c a).1 - (T.cellVertex c b).1‖ := fun a b ↦ by
      let bp_a : BoundaryPoint P :=
        vertexBoundaryPoint P (Nat.le_trans (by decide : 1 ≤ 3) T.three_le_dim) (T.cellVertex c a)
      let bp_b : BoundaryPoint P :=
        vertexBoundaryPoint P (Nat.le_trans (by decide : 1 ≤ 3) T.three_le_dim) (T.cellVertex c b)
      have hma : bp_a.val ∈ (PT.cellFacet c).carrier :=
        ((PT.cellFacet c).mem_vertices_iff _).mp (PT.cellVertex_mem_facet c a)
      have hmb : bp_b.val ∈ (PT.cellFacet c).carrier :=
        ((PT.cellFacet c).mem_vertices_iff _).mp (PT.cellVertex_mem_facet c b)
      have hd1 := dist_pullingCellChart_eq_norm_of_model_mem_facet P (by decide : 3 ≤ 3) c
        (modelToFacet_mem_facet_of_mem_carrier P (by decide : 3 ≤ 3) c
          ((T.simplex c).vertex_mem_carrier a))
        (modelToFacet_mem_facet_of_mem_carrier P (by decide : 3 ≤ 3) c
          ((T.simplex c).vertex_mem_carrier b))
      have hd2 : dist bp_a bp_b = ‖bp_a.val - bp_b.val‖ :=
        facet_segment_boundaryDist_eq_norm P (by decide : 2 ≤ 3) (PT.cellFacet c) hma hmb
      change dist (T.chart c ((T.simplex c).vertex a))
        (T.chart c ((T.simplex c).vertex b)) = _ at hd1
      rw [T.chart_vertex c a, T.chart_vertex c b] at hd1
      exact hd1.symm.trans hd2
    have hne : i₁ ≠ i₂ ∧ i₁ ≠ k_i ∧ i₂ ≠ k_i :=
      (by decide : ∀ x : Fin 3, triangleSideIdx1 x ≠ triangleSideIdx2 x ∧
        triangleSideIdx1 x ≠ x ∧ triangleSideIdx2 x ≠ x) k_i
    have hu_ne : T.cellVertex c i₁ ≠ T.cellVertex c k_i :=
      (PT.cellVertex_injective c).ne hne.2.1
    have hv_ne : T.cellVertex c i₂ ≠ T.cellVertex c k_i :=
      (PT.cellVertex_injective c).ne hne.2.2
    have huv_ne : T.cellVertex c i₁ ≠ T.cellVertex c i₂ :=
      (PT.cellVertex_injective c).ne hne.1
    obtain ⟨hcos_gt, _⟩ := hac_facet (PT.cellFacet c)
      (PT.cellVertex_mem_facet c i₁) (PT.cellVertex_mem_facet c i₂)
      (PT.cellVertex_mem_facet c k_i) hu_ne hv_ne huv_ne
    -- Same side lengths => same inner product => `0 < ⟪u_sim, v_sim⟫` => `angle < π / 2`!
    set u_s := (T.simplex c).vertex i₁ - (T.simplex c).vertex k_i
    set v_s := (T.simplex c).vertex i₂ - (T.simplex c).vertex k_i
    set u_e := (T.cellVertex c i₁).1 - (T.cellVertex c k_i).1
    set v_e := (T.cellVertex c i₂).1 - (T.cellVertex c k_i).1
    have hnu : ‖u_s‖ = ‖u_e‖ := hnorm_eq i₁ k_i
    have hnv : ‖v_s‖ = ‖v_e‖ := hnorm_eq i₂ k_i
    have hnuv : ‖u_s - v_s‖ = ‖u_e - v_e‖ := by
      have hs1 : u_s - v_s = (T.simplex c).vertex i₁ - (T.simplex c).vertex i₂ := by
        dsimp [u_s, v_s]; abel
      have hs2 : u_e - v_e = (T.cellVertex c i₁).1 - (T.cellVertex c i₂).1 := by
        dsimp [u_e, v_e]; abel
      rw [hs1, hs2]; exact hnorm_eq i₁ i₂
    have hin_eq : ⟪u_s, v_s⟫ = ⟪u_e, v_e⟫ := by
      have h1 := norm_sub_sq_real u_s v_s
      have h2 := norm_sub_sq_real u_e v_e
      rw [hnu, hnv, hnuv] at h1
      linarith
    have hue_pos : 0 < ‖u_e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hu_ne))
    have hve_pos : 0 < ‖v_e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hv_ne))
    have hin_pos : 0 < ⟪u_s, v_s⟫ := by
      rw [hin_eq, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm u_e v_e]
      exact mul_pos (by linarith) (mul_pos hue_pos hve_pos)
    have hcos_s_pos : 0 < Real.cos (InnerProductGeometry.angle u_s v_s) := by
      have hprod := InnerProductGeometry.cos_angle_mul_norm_mul_norm u_s v_s
      rw [hnu, hnv] at hprod
      exact pos_of_mul_pos_left (hin_pos.trans_eq hprod.symm) (mul_pos hue_pos hve_pos).le
    change InnerProductGeometry.angle u_s v_s < Real.pi / 2
    by_contra hge
    push Not at hge
    have hnp : Real.cos (InnerProductGeometry.angle u_s v_s) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge
        ((InnerProductGeometry.angle_le_pi u_s v_s).trans (by linarith [Real.pi_pos]))
    linarith
  exact
    { toIntrinsicDeltaComplex := T
      twin := twinT
      twin_involutive := htwin_inv
      twin_ne_self := htwin_ne
      twin_endpoints := htwin_end
      delaunay_angle_sum_le_pi := fun s ↦ by
        linarith [hside_acute s, hside_acute (twinT s)] }

/-! ### 4. Certified Half-Chord Table (`tab:icosahedron-half-chords`) & Dyadic $O(2^{-k})$ Decay -/

/-- Exact dyadic $O(2^{-k})$ upper bound `icoSMax k ≤ (31 / 25) * 2⁻¹ ^ k` for every
$k \in \mathbb{N}$ (`L2026`, also used at $k = 32$ in `DimensionOptimality.lean`). -/
theorem icoSMax_le_dyadic (k : ℕ) :
    icoSMax k ≤ (31 / 25 : ℝ) * (2 : ℝ)⁻¹ ^ k := by
  have _ : ConvexPolytope 3 := geodesicIcosahedron k
  have hsq_geom : ∀ n : ℕ, icoSMax (n + 1) ^ 2 ≤ (1 / 10 : ℝ) * (3 / 10 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      obtain ⟨hs1, hle1, _, h1, _, _⟩ := icoRec_lyapunov_bounds 1
      obtain ⟨hS1_lt, _⟩ := h1 le_rfl
      have hpos : 0 ≤ icoSMax 1 := hs1.le.trans hle1
      have hsq : icoSMax 1 ^ 2 < (31 / 100 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hS1_lt hpos (by decide)
      linarith [show (31 / 100 : ℝ) ^ 2 < (1 / 10 : ℝ) * (3 / 10 : ℝ) ^ 0 by norm_num]
    | succ n ih =>
      obtain ⟨hsn, hlen, _, hn, _, _⟩ := icoRec_lyapunov_bounds (n + 1)
      obtain ⟨_, hstep⟩ := hn (Nat.le_add_left 1 n)
      obtain ⟨hsn2, hlen2, _, _, _, _⟩ := icoRec_lyapunov_bounds (n + 2)
      have hsq_step : icoSMax (n + 2) ^ 2 ≤ ((27 / 50 : ℝ) * icoSMax (n + 1)) ^ 2 :=
        pow_le_pow_left₀ (hsn2.le.trans hlen2) hstep 2
      calc icoSMax (n + 2) ^ 2
          ≤ (27 / 50 : ℝ) ^ 2 * icoSMax (n + 1) ^ 2 := by linarith [hsq_step]
        _ ≤ (3 / 10 : ℝ) * ((1 / 10 : ℝ) * (3 / 10 : ℝ) ^ n) :=
            mul_le_mul (by norm_num) ih (sq_nonneg _) (by norm_num)
        _ = (1 / 10 : ℝ) * (3 / 10 : ℝ) ^ (n + 1) := by ring
  have hprod_inv : ∀ n : ℕ,
      (2 : ℝ) ^ (n + 1) * icoSMax (n + 1) ≤ (31 / 50 : ℝ) * (2 - (3 / 10 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨_, _, _, h1, _, _⟩ := icoRec_lyapunov_bounds 1
      obtain ⟨hS1_lt, _⟩ := h1 le_rfl
      linarith
    | succ n ih =>
      obtain ⟨hsn, hlen, _, _, _, _⟩ := icoRec_lyapunov_bounds (n + 1)
      have hS_pos : 0 < icoSMax (n + 1) := hsn.trans_le hlen
      set t := icoSMax (n + 1) ^ 2
      have ht_nn : 0 ≤ t := sq_nonneg _
      have hr_nn : 0 ≤ (3 / 10 : ℝ) ^ n := by positivity
      have hr_le1 : (3 / 10 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have ht_le : t ≤ (1 / 10 : ℝ) * (3 / 10 : ℝ) ^ n := hsq_geom n
      have ht_le_tenth : t ≤ 1 / 10 := by linarith
      have h1mt_pos : 0 < 1 - t := by linarith
      have hinv_sqrt : 1 ≤ Real.sqrt (1 - t) * (1 + t) := by
        have hsq : (1 : ℝ) ^ 2 ≤ (Real.sqrt (1 - t) * (1 + t)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt h1mt_pos.le]
          have hid : (1 - t) * (1 + t) ^ 2 - 1 = t * (1 - t - t ^ 2) := by ring
          have hfac_nn : 0 ≤ 1 - t - t ^ 2 := by nlinarith only [ht_nn, ht_le_tenth]
          have hprod_nn : 0 ≤ t * (1 - t - t ^ 2) := mul_nonneg ht_nn hfac_nn
          linarith
        exact (sq_le_sq₀ zero_le_one (by positivity)).mp hsq
      have hrec_le : icoSMax (n + 2) ≤ (icoSMax (n + 1) / 2) * (1 + t) := by
        dsimp only [icoSMax]
        rw [div_le_iff₀ (mul_pos two_pos (Real.sqrt_pos.mpr h1mt_pos))]
        have hmul := mul_le_mul_of_nonneg_left hinv_sqrt hS_pos.le
        change icoSMax (n + 1) * 1 ≤ icoSMax (n + 1) * (Real.sqrt (1 - t) * (1 + t)) at hmul
        linarith
      calc (2 : ℝ) ^ (n + 2) * icoSMax (n + 2)
          ≤ (2 : ℝ) ^ (n + 2) * ((icoSMax (n + 1) / 2) * (1 + t)) :=
            mul_le_mul_of_nonneg_left hrec_le (by positivity)
        _ = ((2 : ℝ) ^ (n + 1) * icoSMax (n + 1)) * (1 + t) := by ring
        _ ≤ ((31 / 50 : ℝ) * (2 - (3 / 10 : ℝ) ^ n)) *
              (1 + (1 / 10 : ℝ) * (3 / 10 : ℝ) ^ n) :=
            mul_le_mul ih (by linarith [ht_le]) (by positivity)
              (mul_nonneg (by norm_num) (by linarith [hr_le1]))
        _ ≤ (31 / 50 : ℝ) * (2 - (3 / 10 : ℝ) ^ (n + 1)) := by
            set x := (3 / 10 : ℝ) ^ n
            have hx_nn : 0 ≤ x := hr_nn
            have hpoly :
                (31 / 50 : ℝ) * (2 - (3 / 10 : ℝ) * x) -
                  ((31 / 50 : ℝ) * (2 - x)) * (1 + (1 / 10 : ℝ) * x) =
                (31 / 50 : ℝ) * ((1 / 2 : ℝ) * x + (1 / 10 : ℝ) * x ^ 2) := by ring
            have hrhs_nn : 0 ≤ (31 / 50 : ℝ) * ((1 / 2 : ℝ) * x + (1 / 10 : ℝ) * x ^ 2) :=
              mul_nonneg (by norm_num) (add_nonneg (by positivity) (by positivity))
            have hpow_succ : (3 / 10 : ℝ) ^ (n + 1) = (3 / 10 : ℝ) * x := pow_succ' _ _
            rw [hpow_succ]
            linarith
  rcases k with _ | n
  · obtain ⟨_, _, h0_lt, _, _, _⟩ := icoRec_lyapunov_bounds 0
    linarith [show (3 / 5 : ℝ) ≤ (31 / 25 : ℝ) * (2 : ℝ)⁻¹ ^ 0 by norm_num]
  · have hbound := hprod_inv n
    have hr_nn : 0 ≤ (3 / 10 : ℝ) ^ n := by positivity
    have hle_const : (2 : ℝ) ^ (n + 1) * icoSMax (n + 1) ≤ 31 / 25 := by linarith
    calc icoSMax (n + 1)
        = (2 : ℝ)⁻¹ ^ (n + 1) * ((2 : ℝ) ^ (n + 1) * icoSMax (n + 1)) := by
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
      _ ≤ (2 : ℝ)⁻¹ ^ (n + 1) * (31 / 25 : ℝ) :=
          mul_le_mul_of_nonneg_left hle_const (by positivity)
      _ = (31 / 25 : ℝ) * (2 : ℝ)⁻¹ ^ (n + 1) := mul_comm _ _

/-- **Theorem `thm_icosahedron_half_chord_table` (`tab:icosahedron-half-chords`,
`AlexandrovSpectralPolytopes-2026.tex` L1998–2009)**:
certified $10^{-6}$-accurate rational enclosures (proved with zero `native_decide`) for the
combinatorial counts and recursive half-chord bounds $(s_j^{\mathrm{rec}}, S_j^{\mathrm{rec}},
\rho_j^{\mathrm{rec}})$ of `geodesicIcosahedron j` at $j = 0, 1, 2, 3, 4$, together with strict
calibrated non-vacuity on $I_2, I_3, I_4$:
* $\kappa_0(I_2) < 1 / 4$ (strictly below the weak calibrated threshold of
  `thm_sharp_vacuity_calibration`);
* $\kappa_0(I_3) < (\sqrt{2} - 1) / 2$ and $\kappa_0(I_4) < (\sqrt{2} - 1) / 2$ (strictly below
  `uniformTwoPointThreshold`);
* $\kappa_s(I_3) < 1 / 2$ and $\kappa_s(I_4) < 1 / 2$ (strictly below the strong calibrated
  threshold). -/
theorem thm_icosahedron_half_chord_table :
    -- Row `j = 0`: `|V(I_0)| = 12`, `|F(I_0)| = 20`, `s_0 = S_0 ∈ (0.525731, 0.525732)`, `ρ_0 = 1`
    (Fintype.card (geodesicIcosahedron 0).Vertex = 12 ∧
      Fintype.card (geodesicIcosahedron 0).Facet = 20 ∧
      (525731 : ℝ) / 1000000 < icoSMin 0 ∧ icoSMax 0 < (525732 : ℝ) / 1000000 ∧
      icoRho 0 = 1) ∧
    -- Row `j = 1`: `|V(I_1)| = 42`, `|F(I_1)| = 80`, `s_1 ∈ (0.273266, 0.273267)`,
    -- `S_1 ∈ (0.309016, 0.309017)`, `ρ_1 ∈ (1.130826, 1.130827)`
    (Fintype.card (geodesicIcosahedron 1).Vertex = 42 ∧
      Fintype.card (geodesicIcosahedron 1).Facet = 80 ∧
      (273266 : ℝ) / 1000000 < icoSMin 1 ∧ icoSMin 1 < (273267 : ℝ) / 1000000 ∧
      (309016 : ℝ) / 1000000 < icoSMax 1 ∧ icoSMax 1 < (309017 : ℝ) / 1000000 ∧
      (1130826 : ℝ) / 1000000 < icoRho 1 ∧ icoRho 1 < (1130827 : ℝ) / 1000000) ∧
    -- Row `j = 2`: `|V(I_2)| = 162`, `|F(I_2)| = 320`, `s_2 ∈ (0.134307, 0.134308)`,
    -- `S_2 ∈ (0.162459, 0.162460)`, `ρ_2 ∈ (1.209609, 1.209610)`, `κ_0(I_2) < 1 / 4`
    (Fintype.card (geodesicIcosahedron 2).Vertex = 162 ∧
      Fintype.card (geodesicIcosahedron 2).Facet = 320 ∧
      (134307 : ℝ) / 1000000 < icoSMin 2 ∧ icoSMin 2 < (134308 : ℝ) / 1000000 ∧
      (162459 : ℝ) / 1000000 < icoSMax 2 ∧ icoSMax 2 < (162460 : ℝ) / 1000000 ∧
      (1209609 : ℝ) / 1000000 < icoRho 2 ∧ icoRho 2 < (1209610 : ℝ) / 1000000 ∧
      roughScaleRatioWeak (geodesicIcosahedron 2) (by decide) < 1 / 4 ∧
      16 * boundaryVoronoiRadius (geodesicIcosahedron 2) (by decide) <
        vertexBoundaryDiam (geodesicIcosahedron 2) (by decide)) ∧
    -- Row `j = 3`: `|V(I_3)| = 642`, `|F(I_3)| = 1280`, `s_3 ∈ (0.066820, 0.066821)`,
    -- `S_3 ∈ (0.082323, 0.082324)`, `ρ_3 ∈ (1.232018, 1.232019)`,
    -- `κ_0(I_3) < (√2 - 1)/2`, `κ_s(I_3) < 1 / 2`
    (Fintype.card (geodesicIcosahedron 3).Vertex = 642 ∧
      Fintype.card (geodesicIcosahedron 3).Facet = 1280 ∧
      (66820 : ℝ) / 1000000 < icoSMin 3 ∧ icoSMin 3 < (66821 : ℝ) / 1000000 ∧
      (82323 : ℝ) / 1000000 < icoSMax 3 ∧ icoSMax 3 < (82324 : ℝ) / 1000000 ∧
      (1232018 : ℝ) / 1000000 < icoRho 3 ∧ icoRho 3 < (1232019 : ℝ) / 1000000 ∧
      roughScaleRatioWeak (geodesicIcosahedron 3) (by decide) < uniformTwoPointThreshold ∧
      roughScaleRatioStrong (geodesicIcosahedron 3) (by decide) < 1 / 2) ∧
    -- Row `j = 4`: `|V(I_4)| = 2562`, `|F(I_4)| = 5120`, `s_4 ∈ (0.033366, 0.033367)`,
    -- `S_4 ∈ (0.041301, 0.041302)`, `ρ_4 ∈ (1.237818, 1.237819)`,
    -- `κ_0(I_4) < (√2 - 1)/2`, `κ_s(I_4) < 1 / 2`
    (Fintype.card (geodesicIcosahedron 4).Vertex = 2562 ∧
      Fintype.card (geodesicIcosahedron 4).Facet = 5120 ∧
      (33366 : ℝ) / 1000000 < icoSMin 4 ∧ icoSMin 4 < (33367 : ℝ) / 1000000 ∧
      (41301 : ℝ) / 1000000 < icoSMax 4 ∧ icoSMax 4 < (41302 : ℝ) / 1000000 ∧
      (1237818 : ℝ) / 1000000 < icoRho 4 ∧ icoRho 4 < (1237819 : ℝ) / 1000000 ∧
      roughScaleRatioWeak (geodesicIcosahedron 4) (by decide) < uniformTwoPointThreshold ∧
      roughScaleRatioStrong (geodesicIcosahedron 4) (by decide) < 1 / 2) := by
  -- Certified `√5` and `c_0 = √((5 + √5)/10)` enclosures:
  have hsq5_lo : (2236067977 : ℝ) / 1000000000 < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2236067977 / 1000000000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq5_hi : Real.sqrt 5 < (2236067978 : ℝ) / 1000000000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2236067978 / 1000000000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set c0 := Real.sqrt ((5 + Real.sqrt 5) / 10)
  have hc0_lo : (850650808 : ℝ) / 1000000000 < c0 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 850650808 / 1000000000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [hsq5_lo])
  have hc0_hi : c0 < (850650809 : ℝ) / 1000000000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 850650809 / 1000000000)]
    exact Real.sqrt_lt_sqrt (by linarith [hsq5_lo]) (by linarith [hsq5_hi])
  -- Reusable rational square-step propagator for `m + 1 → m + 2`:
  have hsq_step : ∀ (m : ℕ) {sj_l sj_h Sj_l Sj_h sn_l sn_h Sn_l Sn_h : ℝ},
      0 < sj_l → 0 ≤ Sj_l → Sj_h < 1 → 0 ≤ Sn_l →
      sj_l ≤ icoSMin (m + 1) ^ 2 → icoSMin (m + 1) ^ 2 ≤ sj_h →
      Sj_l ≤ icoSMax (m + 1) ^ 2 → icoSMax (m + 1) ^ 2 ≤ Sj_h →
      Sn_l ≤ Sj_l / (4 * (1 - Sj_l)) → Sj_h / (4 * (1 - Sj_h)) ≤ Sn_h →
      sn_l ≤ (sj_l - Sj_h * Sn_h) / 4 → (sj_h - Sj_l * Sn_l) / 4 ≤ sn_h →
      sn_l ≤ icoSMin (m + 2) ^ 2 ∧ icoSMin (m + 2) ^ 2 ≤ sn_h ∧
      Sn_l ≤ icoSMax (m + 2) ^ 2 ∧ icoSMax (m + 2) ^ 2 ≤ Sn_h := by
    intro m sj_l sj_h Sj_l Sj_h sn_l sn_h Sn_l Sn_h hsj_l hSj_l hSj_h hSn_l
      hs_lo hs_hi hS_lo hS_hi hSn_lo_c hSn_hi_c hsn_lo_c hsn_hi_c
    obtain ⟨hsm_pos, hsm_le, _, h1, _, _⟩ := icoRec_lyapunov_bounds (m + 1)
    obtain ⟨hSm_lt, _⟩ := h1 (Nat.le_add_left 1 m)
    have hSm_pos : 0 < icoSMax (m + 1) := hsm_pos.trans_le hsm_le
    have h1_Sm : 0 < 1 - icoSMax (m + 1) ^ 2 := by linarith [hS_hi, hSj_h]
    have hSn_eq : icoSMax (m + 2) ^ 2 =
        icoSMax (m + 1) ^ 2 / (4 * (1 - icoSMax (m + 1) ^ 2)) := by
      dsimp only [icoSMax]
      rw [div_pow, mul_pow, Real.sq_sqrt h1_Sm.le]
      ring
    have hSn_lo : Sn_l ≤ icoSMax (m + 2) ^ 2 := by
      refine hSn_lo_c.trans ?_
      rw [hSn_eq, div_le_div_iff₀ (by linarith [hS_lo, h1_Sm]) (by positivity)]
      linarith [hS_lo]
    have hSn_hi : icoSMax (m + 2) ^ 2 ≤ Sn_h := by
      refine (?_ : icoSMax (m + 2) ^ 2 ≤ Sj_h / (4 * (1 - Sj_h))).trans hSn_hi_c
      rw [hSn_eq, div_le_div_iff₀ (by positivity) (by linarith [hSj_h])]
      linarith [hS_hi]
    have hsn_eq : icoSMin (m + 2) ^ 2 =
        (icoSMin (m + 1) ^ 2 - icoSMax (m + 1) ^ 2 * icoSMax (m + 2) ^ 2) / 4 := by
      have hrad_eq : 1 - (icoSMax (m + 1) / icoSMin (m + 1)) ^ 2 *
          icoSMax (m + 1) ^ 2 / (4 * (1 - icoSMax (m + 1) ^ 2)) =
          1 - (icoSMax (m + 1) ^ 2 / icoSMin (m + 1) ^ 2) * icoSMax (m + 2) ^ 2 := by
        rw [hSn_eq, div_pow]; ring
      have hrad_nn : 0 ≤ 1 - (icoSMax (m + 1) / icoSMin (m + 1)) ^ 2 *
          icoSMax (m + 1) ^ 2 / (4 * (1 - icoSMax (m + 1) ^ 2)) := by
        obtain ⟨_, _, _, _, _, hrho⟩ := icoRec_lyapunov_bounds (m + 1)
        have hr_sq : (icoSMax (m + 1) / icoSMin (m + 1)) ^ 2 ≤ (4 / 3 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg hSm_pos.le hsm_pos.le) hrho.le 2
        have hSn_lt : icoSMax (m + 2) ^ 2 < 1 / 4 := by
          obtain ⟨hs2, hl2, _, h2, _, _⟩ := icoRec_lyapunov_bounds (m + 2)
          obtain ⟨hlt2, _⟩ := h2 (by omega)
          exact (pow_lt_pow_left₀ hlt2 (hs2.le.trans hl2) (by decide)).trans (by norm_num)
        rw [hrad_eq]
        have hprod : (icoSMax (m + 1) ^ 2 / icoSMin (m + 1) ^ 2) * icoSMax (m + 2) ^ 2 ≤
            (4 / 3 : ℝ) ^ 2 * (1 / 4 : ℝ) := by
          rw [← div_pow]
          exact mul_le_mul hr_sq hSn_lt.le (sq_nonneg _) (by norm_num)
        linarith
      dsimp only [icoSMin]
      rw [mul_pow, Real.sq_sqrt hrad_nn, hrad_eq]
      field_simp [hsm_pos.ne']
      ring
    have hprod_hi : icoSMax (m + 1) ^ 2 * icoSMax (m + 2) ^ 2 ≤ Sj_h * Sn_h :=
      mul_le_mul hS_hi hSn_hi (sq_nonneg _) (hSj_l.trans (hS_lo.trans hS_hi))
    have hprod_lo : Sj_l * Sn_l ≤ icoSMax (m + 1) ^ 2 * icoSMax (m + 2) ^ 2 :=
      mul_le_mul hS_lo hSn_lo hSn_l (sq_nonneg _)
    exact ⟨hsn_lo_c.trans (by rw [hsn_eq]; linarith [hs_lo, hprod_hi]),
      le_trans (by rw [hsn_eq]; linarith [hs_hi, hprod_lo]) hsn_hi_c,
      hSn_lo, hSn_hi⟩
  -- Reusable square-to-linear bracket extractor:
  have hbracket : ∀ (k : ℕ) (bs_l bs_h bS_l bS_h br_l br_h : ℝ) {sl sh Sl Sh : ℝ},
      0 < sl → 0 ≤ bs_l → 0 ≤ bs_h → 0 ≤ bS_l → 0 ≤ bS_h → 0 ≤ br_l → 0 ≤ br_h →
      sl ≤ icoSMin k ^ 2 → icoSMin k ^ 2 ≤ sh →
      Sl ≤ icoSMax k ^ 2 → icoSMax k ^ 2 ≤ Sh →
      bs_l ^ 2 < sl → sh < bs_h ^ 2 →
      bS_l ^ 2 < Sl → Sh < bS_h ^ 2 →
      br_l ^ 2 * sh < Sl → Sh < br_h ^ 2 * sl →
      bs_l < icoSMin k ∧ icoSMin k < bs_h ∧
      bS_l < icoSMax k ∧ icoSMax k < bS_h ∧
      br_l < icoRho k ∧ icoRho k < br_h := by
    intro k bs_l bs_h bS_l bS_h br_l br_h sl sh Sl Sh hsl hbs_l hbs_h hbS_l hbS_h hbr_l hbr_h
      hs_lo hs_hi hS_lo hS_hi c1 c2 c3 c4 c5 c6
    obtain ⟨hs_pos, hs_le, _, _, _, _⟩ := icoRec_lyapunov_bounds k
    have hS_pos : 0 < icoSMax k := hs_pos.trans_le hs_le
    have hrho_nn : 0 ≤ icoRho k := div_nonneg hS_pos.le hs_pos.le
    have hrho_sq : icoRho k ^ 2 = icoSMax k ^ 2 / icoSMin k ^ 2 := by
      dsimp only [icoRho]; exact div_pow _ _ 2
    have hr_lo_sq : br_l ^ 2 < icoRho k ^ 2 := by
      rw [hrho_sq, lt_div_iff₀ (sq_pos_of_pos hs_pos)]
      have h1 : br_l ^ 2 * icoSMin k ^ 2 ≤ br_l ^ 2 * sh :=
        mul_le_mul_of_nonneg_left hs_hi (sq_nonneg _)
      linarith
    have hr_hi_sq : icoRho k ^ 2 < br_h ^ 2 := by
      rw [hrho_sq, div_lt_iff₀ (sq_pos_of_pos hs_pos)]
      have h1 : br_h ^ 2 * sl ≤ br_h ^ 2 * icoSMin k ^ 2 :=
        mul_le_mul_of_nonneg_left hs_lo (sq_nonneg _)
      linarith
    exact ⟨(sq_lt_sq₀ hbs_l hs_pos.le).mp (c1.trans_le hs_lo),
      (sq_lt_sq₀ hs_pos.le hbs_h).mp (hs_hi.trans_lt c2),
      (sq_lt_sq₀ hbS_l hS_pos.le).mp (c3.trans_le hS_lo),
      (sq_lt_sq₀ hS_pos.le hbS_h).mp (hS_hi.trans_lt c4),
      (sq_lt_sq₀ hbr_l hrho_nn).mp hr_lo_sq,
      (sq_lt_sq₀ hrho_nn hbr_h).mp hr_hi_sq⟩
  -- Row `j = 0`:
  have hrow0 : Fintype.card (geodesicIcosahedron 0).Vertex = 12 ∧
      Fintype.card (geodesicIcosahedron 0).Facet = 20 ∧
      (525731 : ℝ) / 1000000 < icoSMin 0 ∧ icoSMax 0 < (525732 : ℝ) / 1000000 ∧
      icoRho 0 = 1 := by
    have hV0 := (lem_geodesic_icosahedron_acuteness 0).1.trans v3_icosahedron_v_count_0
    have hF0 : Fintype.card (geodesicIcosahedron 0).Facet = 20 :=
      (lem_geodesic_icosahedron_acuteness 0).2.1.trans (by norm_num)
    obtain ⟨hs0_pos, _, _, _, _, _⟩ := icoRec_lyapunov_bounds 0
    have hs0_eq : icoSMin 0 = icoSMax 0 := rfl
    have hS0_pos : 0 < icoSMax 0 := hs0_eq ▸ hs0_pos
    have hS0_sq : icoSMax 0 ^ 2 = (5 - Real.sqrt 5) / 10 :=
      Real.sq_sqrt (by linarith [hsq5_hi])
    have hs0_lo : (525731 : ℝ) / 1000000 < icoSMin 0 := by
      rw [hs0_eq]
      refine (sq_lt_sq₀ (by norm_num) hS0_pos.le).mp ?_
      rw [hS0_sq]; linarith [hsq5_hi]
    have hS0_hi : icoSMax 0 < (525732 : ℝ) / 1000000 := by
      refine (sq_lt_sq₀ hS0_pos.le (by norm_num)).mp ?_
      rw [hS0_sq]; linarith [hsq5_lo]
    have hrho0 : icoRho 0 = 1 := by
      dsimp only [icoRho]; rw [hs0_eq]; exact div_self hS0_pos.ne'
    exact ⟨hV0, hF0, hs0_lo, hS0_hi, hrho0⟩
  -- Square bounds at `j = 1`:
  have hs1_sq_eq : icoSMin 1 ^ 2 = (1 - c0) / 2 :=
    Real.sq_sqrt (by linarith [hc0_hi])
  have hS1_eq : icoSMax 1 = (Real.sqrt 5 - 1) / 4 := rfl
  have hsq1 :
      (7467459550 : ℝ) / 100000000000 ≤ icoSMin 1 ^ 2 ∧
      icoSMin 1 ^ 2 ≤ (7467459600 : ℝ) / 100000000000 ∧
      (9549150273 : ℝ) / 100000000000 ≤ icoSMax 1 ^ 2 ∧
      icoSMax 1 ^ 2 ≤ (9549150289 : ℝ) / 100000000000 := by
    refine ⟨by rw [hs1_sq_eq]; linarith [hc0_hi],
      by rw [hs1_sq_eq]; linarith [hc0_lo], ?_, ?_⟩
    · have hlo : (2236067977 - 1000000000 : ℝ) / 4000000000 < icoSMax 1 := by
        rw [hS1_eq]; linarith [hsq5_lo]
      have hsq := pow_le_pow_left₀ (by norm_num) hlo.le 2
      exact (by norm_num : (9549150273 : ℝ) / 100000000000 ≤
        ((2236067977 - 1000000000 : ℝ) / 4000000000) ^ 2).trans hsq
    · obtain ⟨hs1, hle1, _, _, _, _⟩ := icoRec_lyapunov_bounds 1
      have hhi : icoSMax 1 < (2236067978 - 1000000000 : ℝ) / 4000000000 := by
        rw [hS1_eq]; linarith [hsq5_hi]
      have hsq := pow_le_pow_left₀ (hs1.le.trans hle1) hhi.le 2
      exact hsq.trans (by norm_num)
  -- Square bounds at `j = 2, 3, 4`:
  have hsq2 := hsq_step 0
    (sn_l := (1803856723 : ℝ) / 100000000000) (sn_h := (1803856737 : ℝ) / 100000000000)
    (Sn_l := (2639320222 : ℝ) / 100000000000) (Sn_h := (2639320228 : ℝ) / 100000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hsq1.1 hsq1.2.1 hsq1.2.2.1 hsq1.2.2.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsq3 := hsq_step 1
    (sn_l := (446492399 : ℝ) / 100000000000) (sn_h := (446492403 : ℝ) / 100000000000)
    (Sn_l := (677717182 : ℝ) / 100000000000) (Sn_h := (677717184 : ℝ) / 100000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hsq2.1 hsq2.2.1 hsq2.2.2.1 hsq2.2.2.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hsq4 := hsq_step 2
    (sn_l := (111334078 : ℝ) / 100000000000) (sn_h := (111334080 : ℝ) / 100000000000)
    (Sn_l := (170585381 : ℝ) / 100000000000) (Sn_h := (170585383 : ℝ) / 100000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hsq3.1 hsq3.2.1 hsq3.2.2.1 hsq3.2.2.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- Linear brackets at `j = 1, 2, 3, 4`:
  have hbr1 := hbracket 1
    ((273266 : ℝ) / 1000000) ((273267 : ℝ) / 1000000)
    ((309016 : ℝ) / 1000000) ((309017 : ℝ) / 1000000)
    ((1130826 : ℝ) / 1000000) ((1130827 : ℝ) / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hsq1.1 hsq1.2.1 hsq1.2.2.1 hsq1.2.2.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbr2 := hbracket 2
    ((134307 : ℝ) / 1000000) ((134308 : ℝ) / 1000000)
    ((162459 : ℝ) / 1000000) ((162460 : ℝ) / 1000000)
    ((1209609 : ℝ) / 1000000) ((1209610 : ℝ) / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hsq2.1 hsq2.2.1 hsq2.2.2.1 hsq2.2.2.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbr3 := hbracket 3
    ((66820 : ℝ) / 1000000) ((66821 : ℝ) / 1000000)
    ((82323 : ℝ) / 1000000) ((82324 : ℝ) / 1000000)
    ((1232018 : ℝ) / 1000000) ((1232019 : ℝ) / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hsq3.1 hsq3.2.1 hsq3.2.2.1 hsq3.2.2.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hbr4 := hbracket 4
    ((33366 : ℝ) / 1000000) ((33367 : ℝ) / 1000000)
    ((41301 : ℝ) / 1000000) ((41302 : ℝ) / 1000000)
    ((1237818 : ℝ) / 1000000) ((1237819 : ℝ) / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hsq4.1 hsq4.2.1 hsq4.2.2.1 hsq4.2.2.2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- Calibrated non-vacuity helper bounding `roughScaleRatioWeak (geodesicIcosahedron k)`:
  have hpi_gt : (314 : ℝ) / 100 < Real.pi :=
    (by norm_num : (314 : ℝ) / 100 < 3.141592).trans Real.pi_gt_d6
  have hkappa_ub : ∀ (k : ℕ) {S_ub d_lb : ℝ},
      icoSMax k ≤ S_ub → 0 < d_lb → d_lb ^ 2 ≤ 3 - 4 * S_ub ^ 2 →
      roughScaleRatioWeak (geodesicIcosahedron k) (by decide) ≤
        8 * S_ub / (d_lb * ((314 : ℝ) / 100)) := by
    intro k S_ub d_lb hS_ub hd_pos hd_sq
    set P := geodesicIcosahedron k
    obtain ⟨_, h0_int, _, _, _, _, _, _, _, _, _, _, hR_ub, hsupp_d⟩ :=
      geodesicIcosahedron_structure k
    obtain ⟨hs_pos, hs_le, _, _, _, _⟩ := icoRec_lyapunov_bounds k
    have hSk_nn : 0 ≤ icoSMax k := hs_pos.le.trans hs_le
    have hdiam_lb := (hsupp_d h0_int).2
    have hprod_sqrt : Real.sqrt 3 * icoInballRadius k =
        Real.sqrt (3 - 4 * icoSMax k ^ 2) := by
      dsimp only [icoInballRadius]
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
      congr 1; ring
    have hd_le_sqrt : d_lb ≤ Real.sqrt 3 * icoInballRadius k := by
      rw [hprod_sqrt, ← Real.sqrt_sq hd_pos.le]
      refine Real.sqrt_le_sqrt (hd_sq.trans ?_)
      have hsq : icoSMax k ^ 2 ≤ S_ub ^ 2 := pow_le_pow_left₀ hSk_nn hS_ub 2
      linarith
    have hDV_pos : 0 < vertexBoundaryDiam P (by decide) :=
      vertexBoundaryDiam_pos P (by decide)
    have hR_nn : 0 ≤ boundaryVoronoiRadius P (by decide) :=
      boundaryVoronoiRadius_nonneg P (by decide)
    have hck_pos : 0 < icoInballRadius k := by
      have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      exact pos_of_mul_pos_right (hd_pos.trans_le hd_le_sqrt) h3.le
    calc roughScaleRatioWeak P (by decide)
        = 4 * boundaryVoronoiRadius P (by decide) / vertexBoundaryDiam P (by decide) := rfl
      _ ≤ 4 * (2 * icoSMax k / Real.sqrt 3) / (icoInballRadius k * Real.pi) := by
          have h1 : 4 * boundaryVoronoiRadius P (by decide) / vertexBoundaryDiam P (by decide) ≤
              4 * (2 * icoSMax k / Real.sqrt 3) / vertexBoundaryDiam P (by decide) :=
            div_le_div_of_nonneg_right (by linarith [hR_ub]) hDV_pos.le
          exact h1.trans (div_le_div_of_nonneg_left (by positivity)
            (mul_pos hck_pos Real.pi_pos) hdiam_lb)
      _ = 8 * icoSMax k / ((Real.sqrt 3 * icoInballRadius k) * Real.pi) := by ring
      _ ≤ 8 * S_ub / (d_lb * ((314 : ℝ) / 100)) := by
          have h1 : 8 * icoSMax k / ((Real.sqrt 3 * icoInballRadius k) * Real.pi) ≤
              8 * S_ub / ((Real.sqrt 3 * icoInballRadius k) * Real.pi) :=
            div_le_div_of_nonneg_right (by linarith [hS_ub]) (by positivity)
          refine h1.trans (div_le_div_of_nonneg_left (by linarith [hSk_nn, hS_ub])
            (by positivity) ?_)
          exact mul_le_mul hd_le_sqrt hpi_gt.le (by norm_num)
            (hd_pos.le.trans hd_le_sqrt)
  -- `k = 2`: `κ_0(I_2) < 1 / 4` and `16 R < D_V`:
  have hk2_weak : roughScaleRatioWeak (geodesicIcosahedron 2) (by decide) < 1 / 4 := by
    have hub := hkappa_ub 2 (S_ub := (13 : ℝ) / 80) (d_lb := (17 : ℝ) / 10)
      (hbr2.2.2.2.1.le.trans (by norm_num)) (by norm_num) (by norm_num)
    exact hub.trans_lt (by norm_num)
  have hk2_16R : 16 * boundaryVoronoiRadius (geodesicIcosahedron 2) (by decide) <
      vertexBoundaryDiam (geodesicIcosahedron 2) (by decide) :=
    ((thm_calibrated_rough_curvature (geodesicIcosahedron 2) (by decide)).2.2.2.2.2.1.2).mp
      hk2_weak
  -- `207 / 1000 < uniformTwoPointThreshold = (√2 - 1) / 2`:
  have hunif_gt : (207 : ℝ) / 1000 < uniformTwoPointThreshold := by
    have hsq2_gt : (1414 : ℝ) / 1000 < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414 / 1000)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp only [uniformTwoPointThreshold]
    linarith
  -- `k = 3`: `κ_0(I_3) < 1 / 8 < (√2 - 1) / 2` and `κ_s(I_3) < 1 / 2`:
  have hk3_lt_eighth : roughScaleRatioWeak (geodesicIcosahedron 3) (by decide) < 1 / 8 := by
    have hub := hkappa_ub 3 (S_ub := (103 : ℝ) / 1250) (d_lb := (43 : ℝ) / 25)
      (hbr3.2.2.2.1.le.trans (by norm_num)) (by norm_num) (by norm_num)
    exact hub.trans_lt (by norm_num)
  have hk3_strong : roughScaleRatioStrong (geodesicIcosahedron 3) (by decide) < 1 / 2 := by
    rw [(roughScaleRatioStrong_eq_sqrt_two_mul_weak (geodesicIcosahedron 3) (by decide)).2,
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine Real.sqrt_lt_sqrt ?_ (by linarith [hk3_lt_eighth])
    exact mul_nonneg zero_le_two
      (div_nonneg (mul_nonneg (by norm_num) (boundaryVoronoiRadius_nonneg _ (by decide)))
        (vertexBoundaryDiam_pos _ (by decide)).le)
  -- `k = 4`: `κ_0(I_4) < 1 / 8 < (√2 - 1) / 2` and `κ_s(I_4) < 1 / 2`:
  have hk4_lt_eighth : roughScaleRatioWeak (geodesicIcosahedron 4) (by decide) < 1 / 8 := by
    have hub := hkappa_ub 4 (S_ub := (103 : ℝ) / 1250) (d_lb := (43 : ℝ) / 25)
      (hbr4.2.2.2.1.le.trans (by norm_num)) (by norm_num) (by norm_num)
    exact hub.trans_lt (by norm_num)
  have hk4_strong : roughScaleRatioStrong (geodesicIcosahedron 4) (by decide) < 1 / 2 := by
    rw [(roughScaleRatioStrong_eq_sqrt_two_mul_weak (geodesicIcosahedron 4) (by decide)).2,
      ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine Real.sqrt_lt_sqrt ?_ (by linarith [hk4_lt_eighth])
    exact mul_nonneg zero_le_two
      (div_nonneg (mul_nonneg (by norm_num) (boundaryVoronoiRadius_nonneg _ (by decide)))
        (vertexBoundaryDiam_pos _ (by decide)).le)
  exact ⟨hrow0,
    ⟨(lem_geodesic_icosahedron_acuteness 1).1.trans v3_icosahedron_v_count_1,
      (lem_geodesic_icosahedron_acuteness 1).2.1.trans v3_icosahedron_f_count_1,
      hbr1.1, hbr1.2.1, hbr1.2.2.1, hbr1.2.2.2.1, hbr1.2.2.2.2.1, hbr1.2.2.2.2.2⟩,
    ⟨(lem_geodesic_icosahedron_acuteness 2).1.trans v3_icosahedron_v_count_2,
      (lem_geodesic_icosahedron_acuteness 2).2.1.trans v3_icosahedron_f_count_2,
      hbr2.1, hbr2.2.1, hbr2.2.2.1, hbr2.2.2.2.1, hbr2.2.2.2.2.1, hbr2.2.2.2.2.2,
      hk2_weak, hk2_16R⟩,
    ⟨(lem_geodesic_icosahedron_acuteness 3).1.trans v3_icosahedron_v_count_3,
      (lem_geodesic_icosahedron_acuteness 3).2.1.trans v3_icosahedron_f_count_3,
      hbr3.1, hbr3.2.1, hbr3.2.2.1, hbr3.2.2.2.1, hbr3.2.2.2.2.1, hbr3.2.2.2.2.2,
      hk3_lt_eighth.trans (by linarith [hunif_gt]), hk3_strong⟩,
    ⟨(lem_geodesic_icosahedron_acuteness 4).1.trans v3_icosahedron_v_count_4,
      (lem_geodesic_icosahedron_acuteness 4).2.1.trans v3_icosahedron_f_count_4,
      hbr4.1, hbr4.2.1, hbr4.2.2.1, hbr4.2.2.2.1, hbr4.2.2.2.2.1, hbr4.2.2.2.2.2,
      hk4_lt_eighth.trans (by linarith [hunif_gt]), hk4_strong⟩⟩

/-! ### 5. Quantitative Sturm $\mathbb{D}$-Bounds and Asymptotic Vanishing (`L2011–2044`) -/

/-- Quantitative boundary diameter, vertex diameter, and Sturm $\mathbb{D}$-distance bounds between
`boundaryVertexMMS P` and `UnitSphereProbMMS d` for any origin-inscribed convex $d$-polytope
(`2 ≤ d`, `0 ∈ interior P.carrier`, `P.carrier ⊆ closedBall 0 1`, `L2036–2044`). -/
theorem inscribed_diam_and_sturm_bounds {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d)
    (h0 : (0 : Euc d) ∈ interior P.carrier)
    (hInscribed : P.carrier ⊆ Metric.closedBall (0 : Euc d) 1) :
    let hd1 : 1 ≤ d := by omega
    let c_P := minInscribedSupport P hd1 h0
    let R := boundaryVoronoiRadius P hd1
    let D_bd := Metric.diam (Set.univ : Set (BoundaryPoint P))
    let D_V := vertexBoundaryDiam P hd1
    c_P ≤ 1 ∧
    c_P * Real.pi ≤ D_bd ∧
    D_bd ≤ c_P⁻¹ * Real.pi ∧
    D_bd - 2 * R ≤ D_V ∧
    D_V ≤ D_bd ∧
    TauCeti.sturmEDist 2 (boundaryVertexMMS P hd1).reference (UnitSphereProbMMS d).reference ≤
      ENNReal.ofReal R + ENNReal.ofReal (Real.pi * (c_P⁻¹ - c_P) / 2) +
        ENNReal.ofReal (Real.pi * Real.sqrt (1 - c_P ^ d)) := by
  have hd1 : 1 ≤ d := by omega
  set c_P := minInscribedSupport P hd1 h0
  have hc_pos : 0 < c_P := minInscribedSupport_pos P hd1 h0
  set R := boundaryVoronoiRadius P hd1
  have hR_nn : 0 ≤ R := boundaryVoronoiRadius_nonneg P hd1
  set D_bd := Metric.diam (Set.univ : Set (BoundaryPoint P))
  set D_V := vertexBoundaryDiam P hd1
  set projS := originRadialHomeomorph P hd h0
  -- 1. `c_P ≤ 1` via any `x₀ : BoundaryPoint P`:
  obtain ⟨x₀_bd⟩ := BoundaryPoint.nonempty P hd1
  have hc_le1 : c_P ≤ 1 := by
    have h1 := (closedBall_minInscribedSupport_subset P hd1 h0).2 x₀_bd
    have h2 : ‖x₀_bd.val‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using
        hInscribed (P.isClosed.frontier_subset x₀_bd.2)
    exact h1.trans h2
  -- 2. Spherical distance ≤ `π` everywhere on `RoundSphere (d - 1) 0 1`, with antipodal `= π`:
  have hRS_le_pi : ∀ u v : RoundSphere (d - 1) 0 1, dist u v ≤ Real.pi := fun u v ↦ by
    rw [RoundSphere.dist_eq_mul_angle one_pos, one_mul]
    exact InnerProductGeometry.angle_le_pi _ _
  let e₀ : Euc ((d - 1) + 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := by
    intro hz; rw [hz, norm_zero] at he₀_norm; exact zero_ne_one he₀_norm
  let u_p : RoundSphere (d - 1) 0 1 :=
    RoundSphere.ofSphere ⟨e₀, by rw [mem_sphere_zero_iff_norm, he₀_norm]⟩
  let u_m : RoundSphere (d - 1) 0 1 :=
    RoundSphere.ofSphere ⟨-e₀, by rw [mem_sphere_zero_iff_norm, norm_neg, he₀_norm]⟩
  have hdist_antipodal : dist u_p u_m = Real.pi := by
    rw [RoundSphere.dist_eq_mul_angle one_pos, one_mul]
    change InnerProductGeometry.angle (e₀ - 0) (-e₀ - 0) = Real.pi
    rw [sub_zero, sub_zero, InnerProductGeometry.angle_self_neg_of_ne_zero he₀_ne]
  -- 3. Boundary diameter sandwich `c_P * π ≤ D_bd ≤ c_P⁻¹ * π`:
  have hD_bd_lo : c_P * Real.pi ≤ D_bd := by
    have hbi := (inscribed_originRadialProj_biLipschitz P hd h0 hInscribed
      (projS.symm u_p) (projS.symm u_m)).1
    have hd_le : dist (projS.symm u_p) (projS.symm u_m) ≤ D_bd :=
      Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ (mem_univ _) (mem_univ _)
    calc c_P * Real.pi
        = c_P * dist (projS (projS.symm u_p)) (projS (projS.symm u_m)) := by
          rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply, hdist_antipodal]
      _ ≤ dist (projS.symm u_p) (projS.symm u_m) := hbi
      _ ≤ D_bd := hd_le
  have hD_bd_hi : D_bd ≤ c_P⁻¹ * Real.pi := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun x _ y _ ↦ ?_
    exact ((inscribed_originRadialProj_biLipschitz P hd h0 hInscribed x y).2).trans
      (mul_le_mul_of_nonneg_left (hRS_le_pi _ _) (inv_nonneg.mpr hc_pos.le))
  -- 4. Vertex diameter sandwich `D_bd - 2 * R ≤ D_V ≤ D_bd`:
  have hDV_le : D_V ≤ D_bd :=
    Metric.diam_mono (subset_univ (vertexBoundarySet P hd1)) BoundedSpace.bounded_univ
  have hD_bd_le_DV : D_bd - 2 * R ≤ D_V := by
    suffices hle : D_bd ≤ D_V + 2 * R by linarith
    have hDV_pos : 0 < D_V := vertexBoundaryDiam_pos P hd
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun x _ y _ ↦ ?_
    let D_vor := boundaryVoronoiDiscretization P hd1
    obtain ⟨ix, hix⟩ := Set.mem_iUnion.mp (D_vor.iUnion_cell ▸ Set.mem_univ x)
    obtain ⟨iy, hiy⟩ := Set.mem_iUnion.mp (D_vor.iUnion_cell ▸ Set.mem_univ y)
    have hdx : dist (D_vor.pts ix) x ≤ R := D_vor.dist_le_radius ix x hix
    have hdy : dist (D_vor.pts iy) y ≤ R := D_vor.dist_le_radius iy y hiy
    have hx_mem : D_vor.pts ix ∈ vertexBoundarySet P hd1 :=
      range_vertexBoundaryEmbedding_eq P hd1 ▸ ⟨ix, rfl⟩
    have hy_mem : D_vor.pts iy ∈ vertexBoundarySet P hd1 :=
      range_vertexBoundaryEmbedding_eq P hd1 ▸ ⟨iy, rfl⟩
    have hd_ij : dist (D_vor.pts ix) (D_vor.pts iy) ≤ D_V :=
      Metric.dist_le_diam_of_mem (BoundedSpace.bounded_univ.subset (subset_univ _)) hx_mem hy_mem
    have htri := dist_triangle4 x (D_vor.pts ix) (D_vor.pts iy) y
    rw [dist_comm x (D_vor.pts ix)] at htri
    linarith
  -- 5. Sturm `𝔻`-distance bound via 3-step triangle inequality:
  have : IsProbabilityMeasure (BoundaryPolytopeMMS P).reference :=
    isProbabilityMeasure_boundaryPolytopeMMS P hd
  have : IsProbabilityMeasure (UnitSphereProbMMS d).reference :=
    isProbabilityMeasure_unitSphereProbMeasure hd
  set μ_V := (boundaryVertexMMS P hd1).reference
  set μ_P := (BoundaryPolytopeMMS P).reference
  set μ_S := μ_P.map projS
  set ν_S := (UnitSphereProbMMS d).reference
  have : IsProbabilityMeasure μ_S :=
    ⟨by rw [Measure.map_apply projS.continuous.measurable MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
  -- Step 5a: `sturmEDist 2 μ_V μ_P ≤ ofReal R`
  have hsturm_1 : TauCeti.sturmEDist 2 μ_V μ_P ≤ ENNReal.ofReal R := by
    dsimp only [μ_V, μ_P, R]
    rw [TauCeti.sturmEDist_comm, boundaryVertexMMS, VoronoiDiscretization.discreteMMS,
      TauCeti.MetricMeasureSpace.reference_ofFinite]
    exact sturmEDist_voronoiDiscretization_le (boundaryVoronoiDiscretization P hd1)
  -- Step 5b: `sturmEDist 2 μ_P μ_S ≤ ofReal (π * (c_P⁻¹ - c_P) / 2)` (`L2042`)
  set δ_P := Real.pi * (c_P⁻¹ - c_P)
  have hc_inv_ge1 : 1 ≤ c_P⁻¹ := one_le_inv₀ hc_pos |>.mpr hc_le1
  have hδ_nn : 0 ≤ δ_P := mul_nonneg Real.pi_pos.le (sub_nonneg.mpr (hc_le1.trans hc_inv_ge1))
  have hδ2_nn : 0 ≤ δ_P / 2 := div_nonneg hδ_nn zero_le_two
  let f_mc : BoundaryPoint P → RoundSphere (d - 1) 0 1 → ℝ≥0∞ := fun x u ↦
    ⨅ z : BoundaryPoint P, edist x z + ENNReal.ofReal (δ_P / 2) + edist (projS z) u
  have hf_mc : TauCeti.IsMetricCoupling f_mc :=
    { le_edist_add_left := fun x x' u ↦ by
        dsimp only [f_mc]
        rw [ENNReal.add_iInf]
        refine iInf_mono fun z ↦ ?_
        have htri := edist_triangle x x' z
        calc edist x z + ENNReal.ofReal (δ_P / 2) + edist (projS z) u
            ≤ (edist x x' + edist x' z) + ENNReal.ofReal (δ_P / 2) + edist (projS z) u :=
              add_le_add (add_le_add htri le_rfl) le_rfl
          _ = edist x x' + (edist x' z + ENNReal.ofReal (δ_P / 2) + edist (projS z) u) := by
              ac_rfl
      le_add_edist_right := fun x u u' ↦ by
        dsimp only [f_mc]
        rw [ENNReal.iInf_add]
        refine iInf_mono fun z ↦ ?_
        have htri : edist (projS z) u ≤ edist (projS z) u' + edist u' u :=
          edist_triangle (projS z) u' u
        calc edist x z + ENNReal.ofReal (δ_P / 2) + edist (projS z) u
            ≤ edist x z + ENNReal.ofReal (δ_P / 2) + (edist (projS z) u' + edist u' u) :=
              add_le_add le_rfl htri
          _ = (edist x z + ENNReal.ofReal (δ_P / 2) + edist (projS z) u') + edist u' u := by
              ac_rfl
      edist_left_le := fun x x' u ↦ by
        dsimp only [f_mc]
        rw [ENNReal.iInf_add]
        refine le_iInf fun z₁ ↦ ?_
        rw [ENNReal.add_iInf]
        refine le_iInf fun z₂ ↦ ?_
        rw [edist_dist, edist_dist, edist_dist, edist_dist, edist_dist,
          ← ENNReal.ofReal_add dist_nonneg hδ2_nn,
          ← ENNReal.ofReal_add (add_nonneg dist_nonneg hδ2_nn) dist_nonneg,
          ← ENNReal.ofReal_add dist_nonneg hδ2_nn,
          ← ENNReal.ofReal_add (add_nonneg dist_nonneg hδ2_nn) dist_nonneg,
          ← ENNReal.ofReal_add
            (add_nonneg (add_nonneg dist_nonneg hδ2_nn) dist_nonneg)
            (add_nonneg (add_nonneg dist_nonneg hδ2_nn) dist_nonneg)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hbi := (inscribed_originRadialProj_biLipschitz P hd h0 hInscribed z₁ z₂).2
        have hpi_le := hRS_le_pi (projS z₁) (projS z₂)
        have hgap : dist z₁ z₂ - dist (projS z₁) (projS z₂) ≤ δ_P := by
          calc dist z₁ z₂ - dist (projS z₁) (projS z₂)
              ≤ (c_P⁻¹ - 1) * dist (projS z₁) (projS z₂) := by linarith [hbi]
            _ ≤ (c_P⁻¹ - c_P) * dist (projS z₁) (projS z₂) :=
                mul_le_mul_of_nonneg_right (by linarith [hc_le1]) dist_nonneg
            _ ≤ (c_P⁻¹ - c_P) * Real.pi :=
                mul_le_mul_of_nonneg_left hpi_le (by linarith [hc_le1, hc_inv_ge1])
            _ = δ_P := mul_comm _ _
        have htri_x := dist_triangle4 x z₁ z₂ x'
        rw [dist_comm z₂ x'] at htri_x
        have htri_u := dist_triangle (projS z₁) u (projS z₂)
        rw [dist_comm u (projS z₂)] at htri_u
        linarith
      edist_right_le := fun x u u' ↦ by
        dsimp only [f_mc]
        rw [ENNReal.iInf_add]
        refine le_iInf fun z₁ ↦ ?_
        rw [ENNReal.add_iInf]
        refine le_iInf fun z₂ ↦ ?_
        rw [edist_dist, edist_dist, edist_dist, edist_dist, edist_dist,
          ← ENNReal.ofReal_add dist_nonneg hδ2_nn,
          ← ENNReal.ofReal_add (add_nonneg dist_nonneg hδ2_nn) dist_nonneg,
          ← ENNReal.ofReal_add dist_nonneg hδ2_nn,
          ← ENNReal.ofReal_add (add_nonneg dist_nonneg hδ2_nn) dist_nonneg,
          ← ENNReal.ofReal_add
            (add_nonneg (add_nonneg dist_nonneg hδ2_nn) dist_nonneg)
            (add_nonneg (add_nonneg dist_nonneg hδ2_nn) dist_nonneg)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hbi := (inscribed_originRadialProj_biLipschitz P hd h0 hInscribed z₁ z₂).1
        have hpi_le := hRS_le_pi (projS z₁) (projS z₂)
        have hgap : dist (projS z₁) (projS z₂) - dist z₁ z₂ ≤ δ_P := by
          calc dist (projS z₁) (projS z₂) - dist z₁ z₂
              ≤ (1 - c_P) * dist (projS z₁) (projS z₂) := by linarith [hbi]
            _ ≤ (c_P⁻¹ - c_P) * dist (projS z₁) (projS z₂) :=
                mul_le_mul_of_nonneg_right (by linarith [hc_inv_ge1]) dist_nonneg
            _ ≤ (c_P⁻¹ - c_P) * Real.pi :=
                mul_le_mul_of_nonneg_left hpi_le (by linarith [hc_le1, hc_inv_ge1])
            _ = δ_P := mul_comm _ _
        have htri_u := dist_triangle4 u (projS z₁) (projS z₂) u'
        rw [dist_comm u (projS z₁)] at htri_u
        have htri_x := dist_triangle z₁ x z₂
        rw [dist_comm z₁ x] at htri_x
        linarith }
  have hsturm_2 : TauCeti.sturmEDist 2 μ_P μ_S ≤ ENNReal.ofReal (δ_P / 2) := by
    have hπ_map : TauCeti.IsCoupling (μ_P.map fun x ↦ (x, projS x)) μ_P μ_S :=
      TauCeti.isCoupling_map_prodMk_of_aemeasurable aemeasurable_id
        projS.continuous.aemeasurable Measure.map_id rfl
    calc TauCeti.sturmEDist 2 μ_P μ_S
        ≤ eLpNorm (fun w : BoundaryPoint P × RoundSphere (d - 1) 0 1 ↦ f_mc w.1 w.2) 2
            (μ_P.map fun x ↦ (x, projS x)) :=
          TauCeti.sturmEDist_le hf_mc hπ_map 2
      _ = eLpNorm (fun x : BoundaryPoint P ↦ f_mc x (projS x)) 2 μ_P := by
          rw [eLpNorm_map_measure hf_mc.continuous.aestronglyMeasurable
            (measurable_id'.prodMk projS.continuous.measurable).aemeasurable]
          rfl
      _ ≤ ENNReal.ofReal (δ_P / 2) • μ_P Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ := by
          refine eLpNorm_le_of_ae_eNorm_bound
            (hf_mc.continuous.measurable.comp
              (measurable_id'.prodMk projS.continuous.measurable)).aestronglyMeasurable
            (.of_forall fun x ↦ ?_)
          rw [eNorm_eq_self]
          exact (iInf_le _ x).trans_eq (by simp)
      _ = ENNReal.ofReal (δ_P / 2) := by simp
  -- Step 5c: `sturmEDist 2 μ_S ν_S ≤ wassersteinEDist 2 μ_S ν_S ≤ ofReal (π * √(1 - c_P^d))`
  have hsturm_3 : TauCeti.sturmEDist 2 μ_S ν_S ≤
      ENNReal.ofReal (Real.pi * Real.sqrt (1 - c_P ^ d)) := by
    set α_r := c_P ^ d
    have hα_pos : 0 < α_r := pow_pos hc_pos d
    have hα_le1 : α_r ≤ 1 := pow_le_one₀ hc_pos.le hc_le1
    set α := ENNReal.ofReal α_r
    have hα_ne_top : α ≠ ∞ := ENNReal.ofReal_ne_top
    have hα_le_μS : α • ν_S ≤ μ_S := by
      refine Measure.le_iff.mpr fun B hB ↦ ?_
      have hpre_meas : MeasurableSet (projS ⁻¹' B) := projS.continuous.measurable hB
      have himg_pre : projS '' (projS ⁻¹' B) = B := projS.toEquiv.image_preimage B
      have hsand := (inscribed_boundaryMeasure_sandwich P hd h0 hInscribed hpre_meas).2.1
      rw [himg_pre] at hsand
      rw [smul_apply, smul_eq_mul]
      dsimp only [ν_S, UnitSphereProbMMS, μ_S, μ_P]
      rw [reference_boundaryPolytopeMMS P, Measure.map_apply projS.continuous.measurable hB]
      exact hsand
    have : IsFiniteMeasure (α • ν_S) := by
      refine ⟨?_⟩
      rw [smul_apply, measure_univ, smul_eq_mul, mul_one]
      exact ENNReal.ofReal_lt_top
    set μ_rem := μ_S - α • ν_S
    have hdecomp : α • ν_S + μ_rem = μ_S :=
      (add_comm _ _).trans (Measure.sub_add_cancel_of_le hα_le_μS)
    have hrem_univ : μ_rem Set.univ = ENNReal.ofReal (1 - α_r) := by
      have hu := congrArg (fun m : Measure _ ↦ m Set.univ) hdecomp
      simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one] at hu
      have hrhs : α + ENNReal.ofReal (1 - α_r) = 1 := by
        rw [← ENNReal.ofReal_add hα_pos.le (sub_nonneg.mpr hα_le1), add_sub_cancel,
          ENNReal.ofReal_one]
      exact ENNReal.add_right_inj hα_ne_top |>.mp (hu.trans hrhs.symm)
    have : IsFiniteMeasure μ_rem := ⟨by rw [hrem_univ]; exact ENNReal.ofReal_lt_top⟩
    have hcoup_rem : TauCeti.IsCoupling (μ_rem.prod ν_S) μ_rem ((μ_rem Set.univ) • ν_S) :=
      { fst_eq := by
          ext B hB
          rw [Measure.fst_apply hB, ← Set.prod_univ, Measure.prod_prod, measure_univ, mul_one]
        snd_eq := by
          ext B hB
          rw [Measure.snd_apply hB, ← Set.univ_prod, Measure.prod_prod, smul_apply, smul_eq_mul] }
    let π_S := (α • ν_S).diagonalCoupling + μ_rem.prod ν_S
    have hcoup_πS : TauCeti.IsCoupling π_S μ_S ν_S := by
      have hadd := (Measure.isCoupling_diagonalCoupling (α • ν_S)).add hcoup_rem
      have hsnd : α • ν_S + (μ_rem Set.univ) • ν_S = ν_S := by
        rw [← add_smul, hrem_univ, ← ENNReal.ofReal_add hα_pos.le (sub_nonneg.mpr hα_le1),
          add_sub_cancel, ENNReal.ofReal_one, one_smul]
      rwa [hdecomp, hsnd] at hadd
    have hW_sq : eLpNorm (fun w : RoundSphere (d - 1) 0 1 × RoundSphere (d - 1) 0 1 ↦
        edist w.1 w.2) 2 π_S ^ (2 : ℝ) ≤
        ENNReal.ofReal (Real.pi * Real.sqrt (1 - α_r)) ^ (2 : ℝ) := by
      have hkey := TauCeti.eLpNorm_rpow_eq_lintegral (μ := π_S) (p := 2) two_ne_zero
        ENNReal.ofNat_ne_top measurable_edist.aemeasurable
      simp only [ENNReal.toReal_ofNat] at hkey
      rw [hkey, lintegral_add_measure]
      have hdiag0 : ∫⁻ w, edist w.1 w.2 ^ (2 : ℝ) ∂(α • ν_S).diagonalCoupling = 0 := by
        rw [← (Measure.measurePreserving_diagonal (α • ν_S)).map_eq, lintegral_map
          (measurable_edist.pow_const (2 : ℝ)) (measurable_id'.prodMk measurable_id')]
        exact lintegral_eq_zero_iff (by fun_prop) |>.mpr (.of_forall fun u ↦ by simp)
      have hprod_le : ∫⁻ w, edist w.1 w.2 ^ (2 : ℝ) ∂(μ_rem.prod ν_S) ≤
          ENNReal.ofReal (Real.pi ^ 2 * (1 - α_r)) := by
        calc ∫⁻ w, edist w.1 w.2 ^ (2 : ℝ) ∂(μ_rem.prod ν_S)
            ≤ ∫⁻ _, ENNReal.ofReal (Real.pi ^ 2) ∂(μ_rem.prod ν_S) := by
              refine lintegral_mono fun w ↦ ?_
              rw [edist_dist, ENNReal.rpow_two, ← ENNReal.ofReal_pow dist_nonneg]
              exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg (hRS_le_pi w.1 w.2) 2)
          _ = ENNReal.ofReal (Real.pi ^ 2) * (μ_rem.prod ν_S) Set.univ :=
              lintegral_const _
          _ = ENNReal.ofReal (Real.pi ^ 2 * (1 - α_r)) := by
              rw [← Set.univ_prod_univ, Measure.prod_prod, hrem_univ, measure_univ, mul_one,
                ← ENNReal.ofReal_mul (sq_nonneg _)]
      rw [hdiag0, zero_add, ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity),
        mul_pow, Real.sq_sqrt (sub_nonneg.mpr hα_le1)]
      exact hprod_le
    calc TauCeti.sturmEDist 2 μ_S ν_S
        ≤ TauCeti.wassersteinEDist 2 μ_S ν_S := TauCeti.sturmEDist_le_wassersteinEDist 2 μ_S ν_S
      _ ≤ eLpNorm (fun w ↦ edist w.1 w.2) 2 π_S := TauCeti.wassersteinEDist_le hcoup_πS 2
      _ ≤ ENNReal.ofReal (Real.pi * Real.sqrt (1 - α_r)) :=
          (ENNReal.rpow_le_rpow_iff zero_lt_two).mp hW_sq
  -- Combine Steps 5a + 5b + 5c via `sturmEDist_triangle`:
  have hsturm_all :
      TauCeti.sturmEDist 2 μ_V ν_S ≤
        ENNReal.ofReal R + ENNReal.ofReal (δ_P / 2) +
          ENNReal.ofReal (Real.pi * Real.sqrt (1 - c_P ^ d)) := by
    calc TauCeti.sturmEDist 2 μ_V ν_S
        ≤ TauCeti.sturmEDist 2 μ_V μ_P + TauCeti.sturmEDist 2 μ_P ν_S :=
          TauCeti.sturmEDist_triangle one_le_two μ_V μ_P ν_S
      _ ≤ TauCeti.sturmEDist 2 μ_V μ_P +
            (TauCeti.sturmEDist 2 μ_P μ_S + TauCeti.sturmEDist 2 μ_S ν_S) :=
          add_le_add le_rfl (TauCeti.sturmEDist_triangle one_le_two μ_P μ_S ν_S)
      _ = TauCeti.sturmEDist 2 μ_V μ_P + TauCeti.sturmEDist 2 μ_P μ_S +
            TauCeti.sturmEDist 2 μ_S ν_S := (add_assoc _ _ _).symm
      _ ≤ ENNReal.ofReal R + ENNReal.ofReal (δ_P / 2) +
            ENNReal.ofReal (Real.pi * Real.sqrt (1 - c_P ^ d)) :=
          add_le_add (add_le_add hsturm_1 hsturm_2) hsturm_3
  exact ⟨hc_le1, hD_bd_lo, hD_bd_hi, hD_bd_le_DV, hDV_le, hsturm_all⟩

/-- **Proposition `prop_asymptotic_vanishing` (`prop:asymptotic-vanishing`,
`AlexandrovSpectralPolytopes-2026.tex` L2011–2044)**:
1. **Extreme-point preservation (`L2012–2013`)**: for every full-dimensional polytope `P` whose
   generating finite set `P.pts` lies on the unit sphere $S^{d-1}$, $V(P) = \text{`P.pts`}$;
2. **Spherical $\varepsilon_n$-net vanishing (`L2014–2025`)**: for any sequence of polytopes
   `P : ℕ → ConvexPolytope d` (`3 ≤ d`) whose vertices lie on $S^{d-1}$ and form
   $\varepsilon_n$-nets on `RoundSphere (d - 1) 0 1` with `0 < ε n` and `ε n → 0`:
   * eventually $R_{\partial P_n}(P_n) \le \sin \varepsilon_n \le \varepsilon_n$, and
     $R_{\partial P_n}(P_n) \to 0$;
   * $D_{\partial P_n} \to \pi$ and $D_{V_n} \to \pi$;
   * $\kappa_0(P_n) \to 0$ (with $\kappa_0(P_n) \le 2 \varepsilon_n$ eventually) and
     $\kappa_s(P_n) \to 0$;
   * $\mathbb{D}((V_n, d_{\partial P_n}, m_{V_n}), (S^{d-1}, d_{S^{d-1}}, \mathrm{vol}_{S^{d-1}}))
     \to 0$;
3. **Dyadic geodesic icosahedra $I_k$ (`L2026`)**: for $d = 3$, `geodesicIcosahedron k` forms a
   spherical $\varepsilon_k$-net with $\varepsilon_k = O(2^{-k}) \to 0$, and satisfies all five
   asymptotic limits as $k \to \infty$. -/
theorem prop_asymptotic_vanishing :
    -- (1) Extreme-point preservation `V(conv(X)) = X` on `S^{d-1}`
    (∀ {d : ℕ} (P : ConvexPolytope d),
      (∀ x ∈ P.pts, ‖x‖ = 1) → P.vertices = (P.pts : Set (Euc d))) ∧
    -- (2) General spherical `ε_n`-net vanishing (`d ≥ 3`, `ε_n → 0`)
    (∀ {d : ℕ} (hd : 3 ≤ d) (P : ℕ → ConvexPolytope d) (ε : ℕ → ℝ)
      (hSphere : ∀ n (v : (P n).Vertex), ‖v.1‖ = 1),
      (∀ n, 0 < ε n) →
      Tendsto ε atTop (𝓝 0) →
      (∀ n (u : RoundSphere (d - 1) 0 1), ∃ v : (P n).Vertex,
        dist u (RoundSphere.ofSphere ⟨(eucSuccEquiv d (by omega)).symm v.1, by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hSphere n v]⟩) ≤ ε n) →
      let hd1 : 1 ≤ d := by omega
      (∀ᶠ n in atTop, boundaryVoronoiRadius (P n) hd1 ≤ Real.sin (ε n) ∧ Real.sin (ε n) ≤ ε n) ∧
      Tendsto (fun n ↦ boundaryVoronoiRadius (P n) hd1) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ Metric.diam (Set.univ : Set (BoundaryPoint (P n)))) atTop (𝓝 Real.pi) ∧
      Tendsto (fun n ↦ vertexBoundaryDiam (P n) hd1) atTop (𝓝 Real.pi) ∧
      (∀ᶠ n in atTop, roughScaleRatioWeak (P n) hd1 ≤ 2 * ε n) ∧
      Tendsto (fun n ↦ roughScaleRatioWeak (P n) hd1) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ roughScaleRatioStrong (P n) hd1) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ TauCeti.sturmEDist 2
        (boundaryVertexMMS (P n) hd1).reference (UnitSphereProbMMS d).reference) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (TauCeti.sturmEDist 2
        (boundaryVertexMMS (P n) hd1).reference (UnitSphereProbMMS d).reference).toReal)
        atTop (𝓝 0)) ∧
    -- (3) Unconditional instantiation on `geodesicIcosahedron k` (`d = 3`, `ε_k = O(2^{-k})`)
    (∃ C_ico : ℝ, 0 < C_ico ∧
      (∀ (k : ℕ) (u : RoundSphere 2 0 1), ∃ v : (geodesicIcosahedron k).Vertex,
        dist u (RoundSphere.ofSphere ⟨(eucSuccEquiv 3 (by decide)).symm v.1, by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
            (geodesicIcosahedron_structure k).2.2.2.2.1 v]⟩) ≤ C_ico * (2 : ℝ)⁻¹ ^ k) ∧
      (∀ k : ℕ, boundaryVoronoiRadius (geodesicIcosahedron k) (by decide) ≤
        C_ico * (2 : ℝ)⁻¹ ^ k) ∧
      Tendsto (fun k ↦ boundaryVoronoiRadius (geodesicIcosahedron k) (by decide))
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ Metric.diam (Set.univ : Set (BoundaryPoint (geodesicIcosahedron k))))
        atTop (𝓝 Real.pi) ∧
      Tendsto (fun k ↦ vertexBoundaryDiam (geodesicIcosahedron k) (by decide))
        atTop (𝓝 Real.pi) ∧
      Tendsto (fun k ↦ roughScaleRatioWeak (geodesicIcosahedron k) (by decide))
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ roughScaleRatioStrong (geodesicIcosahedron k) (by decide))
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ TauCeti.sturmEDist 2
        (boundaryVertexMMS (geodesicIcosahedron k) (by decide)).reference
        (UnitSphereProbMMS 3).reference) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ (TauCeti.sturmEDist 2
        (boundaryVertexMMS (geodesicIcosahedron k) (by decide)).reference
        (UnitSphereProbMMS 3).reference).toReal) atTop (𝓝 0)) := by
  -- Helper deriving all 8 asymptotic limits for any inscribed sequence with `ε_n → 0`:
  have hasymp_seq : ∀ {d : ℕ} (hd : 3 ≤ d) (P : ℕ → ConvexPolytope d) (ε : ℕ → ℝ)
      (hSphere : ∀ n (v : (P n).Vertex), ‖v.1‖ = 1),
      (∀ n, 0 < ε n) →
      Tendsto ε atTop (𝓝 0) →
      (∀ n (u : RoundSphere (d - 1) 0 1), ∃ v : (P n).Vertex,
        dist u (RoundSphere.ofSphere ⟨(eucSuccEquiv d (by omega)).symm v.1, by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hSphere n v]⟩) ≤ ε n) →
      let hd1 : 1 ≤ d := by omega
      (∀ᶠ n in atTop, boundaryVoronoiRadius (P n) hd1 ≤ Real.sin (ε n) ∧ Real.sin (ε n) ≤ ε n) ∧
      Tendsto (fun n ↦ boundaryVoronoiRadius (P n) hd1) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ Metric.diam (Set.univ : Set (BoundaryPoint (P n)))) atTop (𝓝 Real.pi) ∧
      Tendsto (fun n ↦ vertexBoundaryDiam (P n) hd1) atTop (𝓝 Real.pi) ∧
      (∀ᶠ n in atTop, roughScaleRatioWeak (P n) hd1 ≤ 2 * ε n) ∧
      Tendsto (fun n ↦ roughScaleRatioWeak (P n) hd1) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ roughScaleRatioStrong (P n) hd1) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ TauCeti.sturmEDist 2
        (boundaryVertexMMS (P n) hd1).reference (UnitSphereProbMMS d).reference) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (TauCeti.sturmEDist 2
        (boundaryVertexMMS (P n) hd1).reference (UnitSphereProbMMS d).reference).toReal)
        atTop (𝓝 0) := by
    intro d hd P ε hSphere hε_pos hε_tend hNet
    have hd1 : 1 ≤ d := by omega
    have hd2 : 2 ≤ d := by omega
    have hev_pi2 : ∀ᶠ n in atTop, ε n < Real.pi / 2 :=
      hε_tend.eventually (gt_mem_nhds (by positivity))
    -- Extract eventuality bounds from `sphericalEpsNet_inball_and_voronoiRadius` +
    -- `inscribed_diam_and_sturm_bounds`:
    have hev_all : ∀ᶠ n in atTop,
        boundaryVoronoiRadius (P n) hd1 ≤ Real.sin (ε n) ∧
        Real.sin (ε n) ≤ ε n ∧
        Real.cos (ε n) * Real.pi ≤ Metric.diam (Set.univ : Set (BoundaryPoint (P n))) ∧
        Metric.diam (Set.univ : Set (BoundaryPoint (P n))) ≤ (Real.cos (ε n))⁻¹ * Real.pi ∧
        Real.cos (ε n) * Real.pi - 2 * ε n ≤ vertexBoundaryDiam (P n) hd1 ∧
        vertexBoundaryDiam (P n) hd1 ≤ (Real.cos (ε n))⁻¹ * Real.pi ∧
        TauCeti.sturmEDist 2 (boundaryVertexMMS (P n) hd1).reference
          (UnitSphereProbMMS d).reference ≤
          ENNReal.ofReal (ε n + Real.pi * ((Real.cos (ε n))⁻¹ - Real.cos (ε n)) / 2 +
            Real.pi * Real.sqrt (1 - Real.cos (ε n) ^ d)) := by
      filter_upwards [hev_pi2] with n hε_lt
      have hnet_n : ∀ u : RoundSphere (d - 1) 0 1, ∃ v : (P n).Vertex,
          dist u (RoundSphere.ofSphere ⟨(eucSuccEquiv d (by omega)).symm v.1, by
            rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hSphere n v]⟩) ≤ ε n :=
        hNet n
      obtain ⟨h0, hsub1, hcos_le_c, hR_sin, hsin_ε⟩ :=
        sphericalEpsNet_inball_and_voronoiRadius hd2 (P n) (hSphere n) (hε_pos n) hε_lt hnet_n
      obtain ⟨hc_le1, hD_lo, hD_hi, hDV_lo, hDV_hi, hsturm⟩ :=
        inscribed_diam_and_sturm_bounds (P n) hd2 h0 hsub1
      have hcos_pos : 0 < Real.cos (ε n) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hε_pos n], hε_lt⟩
      set c_n := minInscribedSupport (P n) hd1 h0
      have hc_pos : 0 < c_n := minInscribedSupport_pos (P n) hd1 h0
      have hc_inv_le : c_n⁻¹ ≤ (Real.cos (ε n))⁻¹ := inv_anti₀ hcos_pos hcos_le_c
      have hR_le_ε : boundaryVoronoiRadius (P n) hd1 ≤ ε n := hR_sin.trans hsin_ε
      have h1 : Real.cos (ε n) * Real.pi ≤ Metric.diam (Set.univ : Set (BoundaryPoint (P n))) :=
        (mul_le_mul_of_nonneg_right hcos_le_c Real.pi_pos.le).trans hD_lo
      have h2 : Metric.diam (Set.univ : Set (BoundaryPoint (P n))) ≤
          (Real.cos (ε n))⁻¹ * Real.pi :=
        hD_hi.trans (mul_le_mul_of_nonneg_right hc_inv_le Real.pi_pos.le)
      have h3 : Real.cos (ε n) * Real.pi - 2 * ε n ≤ vertexBoundaryDiam (P n) hd1 := by
        linarith [h1, hDV_lo, hR_le_ε]
      have h4 : vertexBoundaryDiam (P n) hd1 ≤ (Real.cos (ε n))⁻¹ * Real.pi :=
        hDV_hi.trans h2
      have hpow_le : Real.cos (ε n) ^ d ≤ c_n ^ d := pow_le_pow_left₀ hcos_pos.le hcos_le_c d
      have hsqrt_le : Real.sqrt (1 - c_n ^ d) ≤ Real.sqrt (1 - Real.cos (ε n) ^ d) :=
        Real.sqrt_le_sqrt (by linarith)
      have hδ_le : Real.pi * (c_n⁻¹ - c_n) / 2 ≤
          Real.pi * ((Real.cos (ε n))⁻¹ - Real.cos (ε n)) / 2 := by
        have : c_n⁻¹ - c_n ≤ (Real.cos (ε n))⁻¹ - Real.cos (ε n) := by linarith
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left this Real.pi_pos.le) zero_le_two
      have hc_inv_ge1 : 1 ≤ (Real.cos (ε n))⁻¹ :=
        one_le_inv₀ hcos_pos |>.mpr (hcos_le_c.trans hc_le1)
      have hterm2_nn : 0 ≤ Real.pi * (c_n⁻¹ - c_n) / 2 := by
        have hc1 : 1 ≤ c_n⁻¹ := one_le_inv₀ hc_pos |>.mpr hc_le1
        have : 0 ≤ c_n⁻¹ - c_n := by linarith [hc_le1, hc1]
        positivity
      have hsturm_sum : TauCeti.sturmEDist 2 (boundaryVertexMMS (P n) hd1).reference
          (UnitSphereProbMMS d).reference ≤
          ENNReal.ofReal (ε n + Real.pi * ((Real.cos (ε n))⁻¹ - Real.cos (ε n)) / 2 +
            Real.pi * Real.sqrt (1 - Real.cos (ε n) ^ d)) := by
        have hR_nn := boundaryVoronoiRadius_nonneg (P n) hd1
        rw [← ENNReal.ofReal_add hR_nn hterm2_nn,
          ← ENNReal.ofReal_add (add_nonneg hR_nn hterm2_nn) (by positivity)] at hsturm
        exact hsturm.trans (ENNReal.ofReal_le_ofReal (by
          have := mul_le_mul_of_nonneg_left hsqrt_le Real.pi_pos.le
          linarith [hR_le_ε, hδ_le]))
      exact ⟨hR_sin, hsin_ε, h1, h2, h3, h4, hsturm_sum⟩
    -- Deduce limits by squeeze theorem:
    have htend_cos : Tendsto (fun n ↦ Real.cos (ε n)) atTop (𝓝 1) := by
      simpa [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp hε_tend
    have htend_cos_inv : Tendsto (fun n ↦ (Real.cos (ε n))⁻¹) atTop (𝓝 1) := by
      simpa using htend_cos.inv₀ one_ne_zero
    have htend_R : Tendsto (fun n ↦ boundaryVoronoiRadius (P n) hd1) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε_tend
        (Eventually.of_forall fun n ↦ boundaryVoronoiRadius_nonneg (P n) hd1)
        (hev_all.mono fun n hn ↦ hn.1.trans hn.2.1)
    have htend_Dbd :
        Tendsto (fun n ↦ Metric.diam (Set.univ : Set (BoundaryPoint (P n))))
          atTop (𝓝 Real.pi) := by
      have hlo : Tendsto (fun n ↦ Real.cos (ε n) * Real.pi) atTop (𝓝 Real.pi) := by
        simpa using htend_cos.mul_const Real.pi
      have hhi : Tendsto (fun n ↦ (Real.cos (ε n))⁻¹ * Real.pi) atTop (𝓝 Real.pi) := by
        simpa using htend_cos_inv.mul_const Real.pi
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
        (hev_all.mono fun n hn ↦ hn.2.2.1) (hev_all.mono fun n hn ↦ hn.2.2.2.1)
    have htend_DV : Tendsto (fun n ↦ vertexBoundaryDiam (P n) hd1) atTop (𝓝 Real.pi) := by
      have hlo : Tendsto (fun n ↦ Real.cos (ε n) * Real.pi - 2 * ε n) atTop (𝓝 Real.pi) := by
        simpa using (htend_cos.mul_const Real.pi).sub (hε_tend.const_mul 2)
      have hhi : Tendsto (fun n ↦ (Real.cos (ε n))⁻¹ * Real.pi) atTop (𝓝 Real.pi) := by
        simpa using htend_cos_inv.mul_const Real.pi
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
        (hev_all.mono fun n hn ↦ hn.2.2.2.2.1) (hev_all.mono fun n hn ↦ hn.2.2.2.2.2.1)
    have hev_DV_gt2 : ∀ᶠ n in atTop, (2 : ℝ) ≤ vertexBoundaryDiam (P n) hd1 := by
      have h2_lt_pi : (2 : ℝ) < Real.pi := (by norm_num : (2 : ℝ) < 3.141592).trans Real.pi_gt_d6
      exact (htend_DV.eventually (lt_mem_nhds h2_lt_pi)).mono fun _ h ↦ h.le
    have hev_weak_2ε : ∀ᶠ n in atTop, roughScaleRatioWeak (P n) hd1 ≤ 2 * ε n := by
      filter_upwards [hev_all, hev_DV_gt2] with n hn hDV2
      have hR_le_ε : boundaryVoronoiRadius (P n) hd1 ≤ ε n := hn.1.trans hn.2.1
      calc roughScaleRatioWeak (P n) hd1
          = 4 * boundaryVoronoiRadius (P n) hd1 / vertexBoundaryDiam (P n) hd1 := rfl
        _ ≤ 4 * ε n / 2 := by
            have h1 : 4 * boundaryVoronoiRadius (P n) hd1 / vertexBoundaryDiam (P n) hd1 ≤
                4 * ε n / vertexBoundaryDiam (P n) hd1 :=
              div_le_div_of_nonneg_right (by linarith) (by linarith)
            exact h1.trans (div_le_div_of_nonneg_left (by positivity [hε_pos n]) two_pos hDV2)
        _ = 2 * ε n := by ring
    have htend_weak : Tendsto (fun n ↦ roughScaleRatioWeak (P n) hd1) atTop (𝓝 0) := by
      have hnn : ∀ n, 0 ≤ roughScaleRatioWeak (P n) hd1 := fun n ↦
        div_nonneg (mul_nonneg (by norm_num) (boundaryVoronoiRadius_nonneg (P n) hd1))
          (vertexBoundaryDiam_pos (P n) hd2).le
      have h2ε : Tendsto (fun n ↦ 2 * ε n) atTop (𝓝 0) := by
        simpa using hε_tend.const_mul 2
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2ε
        (Eventually.of_forall hnn) hev_weak_2ε
    have htend_strong : Tendsto (fun n ↦ roughScaleRatioStrong (P n) hd1) atTop (𝓝 0) := by
      have heq : (fun n ↦ roughScaleRatioStrong (P n) hd1) =
          fun n ↦ Real.sqrt (2 * roughScaleRatioWeak (P n) hd1) :=
        funext fun n ↦ (roughScaleRatioStrong_eq_sqrt_two_mul_weak (P n) hd2).2
      rw [heq]
      have h2w : Tendsto (fun n ↦ 2 * roughScaleRatioWeak (P n) hd1) atTop (𝓝 0) := by
        simpa using htend_weak.const_mul 2
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h2w
    have htend_rhs_real : Tendsto (fun n ↦
        ε n + Real.pi * ((Real.cos (ε n))⁻¹ - Real.cos (ε n)) / 2 +
          Real.pi * Real.sqrt (1 - Real.cos (ε n) ^ d)) atTop (𝓝 0) := by
      have ht1 : Tendsto (fun n ↦ Real.pi * ((Real.cos (ε n))⁻¹ - Real.cos (ε n)) / 2)
          atTop (𝓝 0) := by
        have hsub : Tendsto (fun n ↦ (Real.cos (ε n))⁻¹ - Real.cos (ε n)) atTop (𝓝 0) := by
          simpa using htend_cos_inv.sub htend_cos
        simpa using (hsub.const_mul Real.pi).div_const 2
      have ht2 : Tendsto (fun n ↦ Real.pi * Real.sqrt (1 - Real.cos (ε n) ^ d))
          atTop (𝓝 0) := by
        have hpow : Tendsto (fun n ↦ Real.cos (ε n) ^ d) atTop (𝓝 1) := by
          simpa using htend_cos.pow d
        have hsub : Tendsto (fun n ↦ 1 - Real.cos (ε n) ^ d) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hpow
        have hsq : Tendsto (fun n ↦ Real.sqrt (1 - Real.cos (ε n) ^ d)) atTop (𝓝 0) := by
          simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsub
        simpa using hsq.const_mul Real.pi
      simpa using (hε_tend.add ht1).add ht2
    have htend_sturm : Tendsto (fun n ↦ TauCeti.sturmEDist 2
        (boundaryVertexMMS (P n) hd1).reference (UnitSphereProbMMS d).reference) atTop (𝓝 0) := by
      have hrhs_enn : Tendsto (fun n ↦ ENNReal.ofReal
          (ε n + Real.pi * ((Real.cos (ε n))⁻¹ - Real.cos (ε n)) / 2 +
            Real.pi * Real.sqrt (1 - Real.cos (ε n) ^ d))) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp htend_rhs_real
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_enn
        (Eventually.of_forall fun _ ↦ zero_le) (hev_all.mono fun n hn ↦ hn.2.2.2.2.2.2)
    have htend_sturm_real : Tendsto (fun n ↦ (TauCeti.sturmEDist 2
        (boundaryVertexMMS (P n) hd1).reference
        (UnitSphereProbMMS d).reference).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuousAt_toReal (x := 0) ENNReal.zero_ne_top).tendsto.comp htend_sturm
    exact ⟨hev_all.mono fun n hn ↦ ⟨hn.1, hn.2.1⟩, htend_R, htend_Dbd, htend_DV,
      hev_weak_2ε, htend_weak, htend_strong, htend_sturm, htend_sturm_real⟩
  refine ⟨fun P h ↦ vertices_eq_pts_of_unitSphere P h,
    fun hd P ε hS hpos htend hN ↦ hasymp_seq hd P ε hS hpos htend hN, ?_⟩
  -- Part (3): Show `geodesicIcosahedron k` is a spherical `ε_k`-net with `ε_k := 4 * 2⁻¹ ^ k`:
  refine ⟨4, by norm_num, ?_⟩
  let ε_ico : ℕ → ℝ := fun k ↦ 4 * (2 : ℝ)⁻¹ ^ k
  have hε_ico_pos : ∀ k, 0 < ε_ico k := fun k ↦ by dsimp [ε_ico]; positivity
  have hε_ico_tend : Tendsto ε_ico atTop (𝓝 0) := by
    have hpow : Tendsto (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa [ε_ico] using hpow.const_mul 4
  have hico_R_le : ∀ k : ℕ, boundaryVoronoiRadius (geodesicIcosahedron k) (by decide) ≤
      4 * (2 : ℝ)⁻¹ ^ k := fun k ↦ by
    have hR := (geodesicIcosahedron_structure k).2.2.2.2.2.2.2.2.2.2.2.2.1
    have hS := icoSMax_le_dyadic k
    have hsq3_ge1 : (1 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    calc boundaryVoronoiRadius (geodesicIcosahedron k) (by decide)
        ≤ 2 * icoSMax k / Real.sqrt 3 := hR
      _ ≤ 2 * icoSMax k / 1 := div_le_div_of_nonneg_left
          (mul_nonneg zero_le_two ((icoRec_lyapunov_bounds k).1.le.trans
            (icoRec_lyapunov_bounds k).2.1)) one_pos hsq3_ge1
      _ = 2 * icoSMax k := div_one _
      _ ≤ 2 * ((31 / 25 : ℝ) * (2 : ℝ)⁻¹ ^ k) := mul_le_mul_of_nonneg_left hS zero_le_two
      _ = (62 / 25 : ℝ) * (2 : ℝ)⁻¹ ^ k := by ring
      _ ≤ 4 * (2 : ℝ)⁻¹ ^ k := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hico_net : ∀ (k : ℕ) (u : RoundSphere 2 0 1), ∃ v : (geodesicIcosahedron k).Vertex,
      dist u (RoundSphere.ofSphere ⟨(eucSuccEquiv 3 (by decide)).symm v.1, by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
          (geodesicIcosahedron_structure k).2.2.2.2.1 v]⟩) ≤ 4 * (2 : ℝ)⁻¹ ^ k := by
    intro k u
    set P := geodesicIcosahedron k
    obtain ⟨_, h0_int, hsub1, _, hv_norm, _, _, _, _, _, _, _, hR_ub, hsupp_d⟩ :=
      geodesicIcosahedron_structure k
    obtain ⟨hs_pos, hs_le, hS_lt, _, _, _⟩ := icoRec_lyapunov_bounds k
    set projS := originRadialHomeomorph P (by decide) h0_int
    let x : BoundaryPoint P := projS.symm u
    let D_vor := boundaryVoronoiDiscretization P (by decide)
    obtain ⟨i_v, hi_v⟩ := Set.mem_iUnion.mp (D_vor.iUnion_cell ▸ Set.mem_univ x)
    have hmem_v : D_vor.pts i_v ∈ vertexBoundarySet P (by decide) :=
      range_vertexBoundaryEmbedding_eq P (by decide) ▸ ⟨i_v, rfl⟩
    obtain ⟨v, hv_eq⟩ := hmem_v
    have hdist_vx : dist (vertexBoundaryPoint P (by decide) v) x ≤
        boundaryVoronoiRadius P (by decide) := by
      rw [hv_eq]; exact D_vor.dist_le_radius i_v x hi_v
    have hbi := (inscribed_originRadialProj_biLipschitz P (by decide) h0_int hsub1
      (vertexBoundaryPoint P (by decide) v) x).1
    have hproj_x : projS x = u := Homeomorph.apply_symm_apply projS u
    have hproj_v : projS (vertexBoundaryPoint P (by decide) v) =
        RoundSphere.ofSphere ⟨(eucSuccEquiv 3 (by decide)).symm v.1, by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, hv_norm v]⟩ := by
      apply RoundSphere.ext; apply Subtype.ext
      apply (eucSuccEquiv 3 (by decide)).injective
      change eucSuccEquiv 3 (by decide)
          (originRadialHomeomorph P (by decide) h0_int (vertexBoundaryPoint P (by decide) v)).val =
        eucSuccEquiv 3 (by decide) ((eucSuccEquiv 3 (by decide)).symm v.1)
      rw [originRadialHomeomorph_val P (by decide) h0_int (vertexBoundaryPoint P (by decide) v),
        LinearIsometryEquiv.apply_symm_apply]
      change ‖v.1‖⁻¹ • v.1 = v.1
      rw [hv_norm v, inv_one, one_smul]
    -- Bound `2 * icoSMax k / (√3 * c_P) ≤ 4 * 2⁻¹ ^ k`:
    have hc_ge_ck : icoInballRadius k ≤ minInscribedSupport P (by decide) h0_int :=
      (hsupp_d h0_int).1
    have hprod_ge : (1 : ℝ) ≤ Real.sqrt 3 * minInscribedSupport P (by decide) h0_int := by
      have h1 : Real.sqrt 3 * icoInballRadius k = Real.sqrt (3 - 4 * icoSMax k ^ 2) := by
        dsimp only [icoInballRadius]
        rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
        congr 1; ring
      have hsq : icoSMax k ^ 2 < (3 / 5 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hS_lt (hs_pos.le.trans hs_le) (by decide)
      have hge1 : (1 : ℝ) ≤ Real.sqrt (3 - 4 * icoSMax k ^ 2) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      exact (hge1.trans_eq h1.symm).trans
        (mul_le_mul_of_nonneg_left hc_ge_ck (Real.sqrt_nonneg 3))
    have hc_pos : 0 < minInscribedSupport P (by decide) h0_int :=
      minInscribedSupport_pos P (by decide) h0_int
    refine ⟨v, ?_⟩
    rw [← hproj_x, ← hproj_v, dist_comm]
    have hmul_le : minInscribedSupport P (by decide) h0_int *
        dist (projS (vertexBoundaryPoint P (by decide) v)) (projS x) ≤
        2 * icoSMax k / Real.sqrt 3 :=
      hbi.trans (hdist_vx.trans hR_ub)
    have hdiv_le : dist (projS (vertexBoundaryPoint P (by decide) v)) (projS x) ≤
        2 * icoSMax k / (Real.sqrt 3 * minInscribedSupport P (by decide) h0_int) := by
      rw [div_mul_eq_div_div, le_div_iff₀ hc_pos, mul_comm]
      exact hmul_le
    calc dist (projS (vertexBoundaryPoint P (by decide) v)) (projS x)
        ≤ 2 * icoSMax k / (Real.sqrt 3 * minInscribedSupport P (by decide) h0_int) := hdiv_le
      _ ≤ 2 * icoSMax k / 1 := div_le_div_of_nonneg_left
          (mul_nonneg zero_le_two (hs_pos.le.trans hs_le)) one_pos hprod_ge
      _ = 2 * icoSMax k := div_one _
      _ ≤ 2 * ((31 / 25 : ℝ) * (2 : ℝ)⁻¹ ^ k) :=
          mul_le_mul_of_nonneg_left (icoSMax_le_dyadic k) zero_le_two
      _ ≤ 4 * (2 : ℝ)⁻¹ ^ k := by
          have := mul_le_mul_of_nonneg_right
            (by norm_num : (2 : ℝ) * (31 / 25) ≤ 4) (by positivity : 0 ≤ (2 : ℝ)⁻¹ ^ k)
          linarith
  have hico_asymp := hasymp_seq (by decide : 3 ≤ 3) geodesicIcosahedron ε_ico
    (fun k v ↦ (geodesicIcosahedron_structure k).2.2.2.2.1 v)
    hε_ico_pos hε_ico_tend hico_net
  exact ⟨hico_net, hico_R_le, hico_asymp.2.1, hico_asymp.2.2.1, hico_asymp.2.2.2.1,
    hico_asymp.2.2.2.2.2.1, hico_asymp.2.2.2.2.2.2.1,
    hico_asymp.2.2.2.2.2.2.2.1, hico_asymp.2.2.2.2.2.2.2.2⟩

end RoughRicciPolytopes

end
