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

public import RoughRicciPolytopes.Midsphere3.SphericalRingLemma
public import RoughRicciPolytopes.Spectral.CheegerMixingAndChung
public import RoughRicciPolytopes.BoundaryRoughCD.DimensionOptimality
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

/-!
# Dual Facet Caps, Möbius-Centered Random-Walk Bound, and Canonical $3$D Spectral Sandwich

This file formalizes Lemma `lem_dual_facet_caps_disjoint` and MainTheorem B
(`thm:3d-canonical-spectral-sandwich`, `AlexandrovSpectralPolytopes-2026.tex` L1077–1178):

1. **Dual Facet Caps and Bounded-Overlap Covering (`lem_dual_facet_caps_disjoint`)**:
   for every canonical midsphere realization `C : CanonicalMidsphere3 P` satisfying
   `HasEdgeSegmentTangency`, each facet `F` has outward unit normal `facetOutwardNormal C F` and
   strictly sub-midsphere support height `0 < facetSupportDist C F < C.r_mid`, its open plane disk
   `affineSpan ℝ F.carrier ∩ Metric.ball C.c C.r_mid` lies inside `intrinsicInterior ℝ F.carrier`,
   the open dual facet caps `{dualFacetOpenCap C F}_F` are pairwise disjoint on
   `RoundSphere 2 C.c C.r_mid`, the vertex-star caps `vertexStarCap C v` cover the midsphere with
   pointwise overlap multiplicity `≤ 4` (`≤ 8`) on every triangulation, and
   `12 / (3 + 2 * δ₀) ≤ ∑ v, C.canTangentLen v ^ 2 ≤ 2 * R₀ * (R₀ + 1)`.
2. **Möbius-Centered Spielman–Teng Random-Walk Upper Bound
(`spectralGapRW_le_eight_mul_maxDegree`)**:
   via hyperbolic signed-distance potential minimization on `Metric.ball (0 : Euc 3) 1`, every
   canonical $3$-polytope satisfies `spectralGapRW P ≤ 8 * δ_max / (3 * N_V)`.
3. **Canonical $3$-Dimensional Spectral Sandwich (`thm_3d_canonical_spectral_sandwich`)**:
   assembles Parts (1)–(3) of MainTheorem B (`L1077–1178`), including the universal Cauchy
   planar-slice bound, canonical Delaunay / $1$-skeleton / Markov lower bounds from
   `thm_poincare_spectral_gap`, Ring-Lemma conductance comparability from
   `thm_spherical_ring_lemma`, dual-cap tangent-square bounds, and two-sided
   `Θ_{δ₀, R₀, τ₀}(N_V⁻¹)` scaling for both `spectralGapStd` and `spectralGapRW`.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Topology AffineSubspace
open scoped Classical ENNReal NNReal BigOperators RealInnerProductSpace Sym2

namespace RoughRicciPolytopes

/-! ### 1. Collinearity Exclusion & $1$-Dimensional Exposed Face Structure -/

private theorem affineSubspace_eq_of_direction_eq {N : ℕ} {s₁ s₂ : AffineSubspace ℝ (Euc N)}
    (hdir : s₁.direction = s₂.direction)
    (hne : ((s₁ : Set (Euc N)) ∩ (s₂ : Set (Euc N))).Nonempty) :
    s₁ = s₂ := by
  obtain ⟨p₀, hp₁, hp₂⟩ := hne
  ext x
  constructor
  · intro hx
    have hv : x -ᵥ p₀ ∈ s₁.direction := AffineSubspace.vsub_mem_direction hx hp₁
    rw [hdir] at hv
    simpa [vadd_vsub] using AffineSubspace.vadd_mem_of_mem_direction hv hp₂
  · intro hx
    have hv : x -ᵥ p₀ ∈ s₂.direction := AffineSubspace.vsub_mem_direction hx hp₂
    rw [← hdir] at hv
    simpa [vadd_vsub] using AffineSubspace.vadd_mem_of_mem_direction hv hp₁

private theorem finrank_span_singleton_le_one_euc {N : ℕ} (v : Euc N) :
    Module.finrank ℝ (ℝ ∙ v) ≤ 1 := by
  by_cases hv : v = 0
  · rw [hv, Submodule.span_zero_singleton, finrank_bot]
    exact zero_le_one
  · exact (finrank_span_singleton hv).le

/-- No three distinct vertices of a convex polytope `P` can have `v₃ - v₁ ∈ ℝ ∙ (v₂ - v₁)`. -/
private theorem vertex_sub_not_mem_span_of_ne {N : ℕ} (P : ConvexPolytope N)
    {v₁ v₂ v₃ : P.Vertex} (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃) :
    v₃.1 - v₁.1 ∉ (ℝ ∙ (v₂.1 - v₁.1)) := by
  intro hmem
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
  have ht0 : t ≠ 0 := by
    rintro rfl
    simp only [zero_smul, eq_comm, sub_eq_zero] at ht
    exact h13 (Subtype.ext ht)
  have ht1 : t ≠ 1 := by
    rintro rfl
    have heq : v₂.1 = v₃.1 := by
      have h1 : v₂.1 - v₁.1 = v₃.1 - v₁.1 := by simpa using ht
      exact sub_left_injective h1
    exact h23 (Subtype.ext heq)
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hden : 0 < 1 - t := by linarith
    have hop : v₁.1 ∈ openSegment ℝ v₃.1 v₂.1 := by
      refine ⟨(1 - t)⁻¹, (-t) * (1 - t)⁻¹, inv_pos.mpr hden,
        mul_pos (by linarith) (inv_pos.mpr hden), ?_, ?_⟩
      · field_simp [hden.ne']; ring
      · have hv3 : v₃.1 = v₁.1 + t • (v₂.1 - v₁.1) := eq_add_of_sub_eq' ht.symm
        rw [hv3]
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
        field_simp [hden.ne']; ring
    exact h13 (Subtype.ext (v₁.2.2 v₃.2.1 v₂.2.1 hop).symm)
  · exact ht0 rfl
  · rcases lt_trichotomy t 1 with ht_lt1 | rfl | ht_gt1
    · have hop : v₃.1 ∈ openSegment ℝ v₁.1 v₂.1 := by
        refine ⟨1 - t, t, by linarith, ht_pos, by ring, ?_⟩
        have hv3 : v₃.1 = v₁.1 + t • (v₂.1 - v₁.1) := eq_add_of_sub_eq' ht.symm
        rw [hv3]; module
      exact h13 (Subtype.ext (v₃.2.2 v₁.2.1 v₂.2.1 hop))
    · exact ht1 rfl
    · have hop : v₂.1 ∈ openSegment ℝ v₁.1 v₃.1 := by
        refine ⟨1 - t⁻¹, t⁻¹, ?_, inv_pos.mpr ht_pos, by ring, ?_⟩
        · exact sub_pos.mpr (inv_lt_one_of_one_lt₀ ht_gt1)
        · have hv3 : v₃.1 = v₁.1 + t • (v₂.1 - v₁.1) := eq_add_of_sub_eq' ht.symm
          rw [hv3]
          ext i
          simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
          field_simp [ht_pos.ne']; ring
      exact h12 (Subtype.ext (v₂.2.2 v₁.2.1 v₃.2.1 hop))

/-- Every exposed face `E` of `P.carrier` satisfies `E = P.carrier ∩ affineSpan ℝ E`. -/
private theorem isExposed_eq_carrier_inter_affineSpan {N : ℕ} (P : ConvexPolytope N)
    {E : Set (Euc N)} (hE : IsExposed ℝ P.carrier E) (hne : E.Nonempty) :
    E = P.carrier ∩ (affineSpan ℝ E : Set (Euc N)) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨ℓ, hℓ⟩ := hE ⟨x₀, hx₀⟩
  have hx₀_max : ∀ z ∈ P.carrier, ℓ z ≤ ℓ x₀ := (hℓ ▸ hx₀).2
  apply Set.Subset.antisymm
  · exact fun x hx ↦ ⟨hE.subset hx, subset_affineSpan ℝ E hx⟩
  · rintro x ⟨hxP, hx_aff⟩
    have hE_in_H : E ⊆ {y : Euc N | ℓ y = ℓ x₀} := fun y hy ↦
      le_antisymm (hx₀_max y (hE.subset hy)) ((hℓ ▸ hy).2 x₀ (hE.subset hx₀))
    let H_aff : AffineSubspace ℝ (Euc N) :=
      { carrier := {y : Euc N | ℓ y = ℓ x₀}
        smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ hp₁ hp₂ hp₃ ↦ by
          change ℓ (c • (p₁ - p₂) + p₃) = ℓ x₀
          rw [map_add, map_smul, map_sub, smul_eq_mul, hp₁, hp₂, hp₃, sub_self, mul_zero,
            zero_add] }
    have hspan_le : affineSpan ℝ E ≤ H_aff := affineSpan_le.mpr hE_in_H
    have hℓ_x : ℓ x = ℓ x₀ := hspan_le hx_aff
    rw [hℓ]
    exact ⟨hxP, fun z hz ↦ (hx₀_max z hz).trans_eq hℓ_x.symm⟩

/-- Any exposed face `E` of `P.carrier` with `finrank (vectorSpan ℝ E) ≤ 1` is either empty, a
singleton vertex `{u.1}`, or an edge `segment ℝ u.1 v.1` with `P.oneSkeleton.Adj u v`. -/
private theorem exposed_dim_le_one_cases {N : ℕ} (P : ConvexPolytope N)
    {E : Set (Euc N)} (hE : IsExposed ℝ P.carrier E)
    (hdim : Module.finrank ℝ (vectorSpan ℝ E) ≤ 1) :
    E = ∅ ∨ (∃ u : P.Vertex, E = {u.1}) ∨
      (∃ u v : P.Vertex, P.oneSkeleton.Adj u v ∧ E = segment ℝ u.1 v.1) := by
  let V_E : Finset P.Vertex := Finset.univ.filter fun v ↦ v.1 ∈ E
  have himg_eq : ((Subtype.val : P.Vertex → Euc N) '' (V_E : Set P.Vertex)) = P.vertices ∩ E := by
    ext x
    simp only [Set.mem_image, Finset.mem_coe, V_E, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_inter_iff]
    constructor
    · rintro ⟨v, hvE, rfl⟩
      exact ⟨v.2, hvE⟩
    · rintro ⟨hxV, hxE⟩
      exact ⟨⟨x, hxV⟩, hxE, rfl⟩
  have hE_hull : E = convexHull ℝ ((Subtype.val : P.Vertex → Euc N) '' (V_E : Set P.Vertex)) := by
    rw [himg_eq]
    exact P.exposed_eq_convexHull_vertices hE
  have hcard_le2 : V_E.card ≤ 2 := by
    by_contra hgt
    push Not at hgt
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hgt
    rw [Finset.card_eq_three] at hS_card
    obtain ⟨v₁, v₂, v₃, h12, h13, h23, rfl⟩ := hS_card
    have hv₁E : v₁.1 ∈ E := (Finset.mem_filter.mp (hS_sub (by simp))).2
    have hv₂E : v₂.1 ∈ E := (Finset.mem_filter.mp (hS_sub (by simp))).2
    have hv₃E : v₃.1 ∈ E := (Finset.mem_filter.mp (hS_sub (by simp))).2
    have hd12 : v₂.1 - v₁.1 ≠ 0 := sub_ne_zero.mpr (Subtype.val_injective.ne h12.symm)
    have hsub_span : (ℝ ∙ (v₂.1 - v₁.1)) ≤ vectorSpan ℝ E := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact vsub_mem_vectorSpan ℝ hv₂E hv₁E
    have hfin1 : Module.finrank ℝ (ℝ ∙ (v₂.1 - v₁.1)) = 1 := finrank_span_singleton hd12
    have hfinE : Module.finrank ℝ (vectorSpan ℝ E) = 1 :=
      le_antisymm hdim (hfin1 ▸ Submodule.finrank_mono hsub_span)
    have hspan_eq : (ℝ ∙ (v₂.1 - v₁.1)) = vectorSpan ℝ E :=
      Submodule.eq_of_le_of_finrank_eq hsub_span (hfin1.trans hfinE.symm)
    have hv₃_in : v₃.1 - v₁.1 ∈ (ℝ ∙ (v₂.1 - v₁.1)) := by
      rw [hspan_eq]
      exact vsub_mem_vectorSpan ℝ hv₃E hv₁E
    exact vertex_sub_not_mem_span_of_ne P h12 h13 h23 hv₃_in
  interval_cases hcard : V_E.card
  · left
    rw [Finset.card_eq_zero] at hcard
    rw [hE_hull, hcard]; simp
  · right; left
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hcard
    refine ⟨u, ?_⟩
    rw [hE_hull, hu]; simp
  · right; right
    obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp hcard
    have hseg : E = segment ℝ u.1 v.1 := by
      rw [hE_hull, huv_eq]
      simp [convexHull_pair]
    refine ⟨u, v, ⟨huv, hseg ▸ hE⟩, hseg⟩

/-! ### 2. Dual Facet Caps & Bounded-Overlap Covering on `CanonicalMidsphere3` -/

namespace CanonicalMidsphere3

variable {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P)

/-- Outward unit normal $n_F \in S^2(0, 1)$ of a canonical facet `F : C.P_can.Facet` relative to
the midsphere center `C.c ∈ interior C.P_can.carrier` (`L1158`). -/
def facetOutwardNormal (F : C.P_can.Facet) : Euc 3 :=
  (F.exists_unit_normal C.c_mem_interior).choose

/-- Euclidean support distance $d_F := \mathrm{dist}(C.c, \mathrm{aff}(F)) > 0$ of `F` from
`C.c`. -/
def facetSupportDist (F : C.P_can.Facet) : ℝ :=
  (F.exists_unit_normal C.c_mem_interior).choose_spec.choose

/-- Normalized facet support height $s_F := d_F / r_{\mathrm{mid}} \in (0, 1)$ (`L1158–1159`). -/
def facetSupportRatio (F : C.P_can.Facet) : ℝ :=
  C.facetSupportDist F / C.r_mid

-- tier: T1
theorem norm_facetOutwardNormal (F : C.P_can.Facet) :
    ‖C.facetOutwardNormal F‖ = 1 :=
  (F.exists_unit_normal C.c_mem_interior).choose_spec.choose_spec.1

-- tier: T1
theorem facetSupportDist_pos (F : C.P_can.Facet) :
    0 < C.facetSupportDist F :=
  (F.exists_unit_normal C.c_mem_interior).choose_spec.choose_spec.2.1

theorem inner_facetOutwardNormal_eq_on_facet (F : C.P_can.Facet) {y : Euc 3}
    (hy : y ∈ F.carrier) :
    ⟪C.facetOutwardNormal F, y - C.c⟫ = C.facetSupportDist F :=
  (F.exists_unit_normal C.c_mem_interior).choose_spec.choose_spec.2.2.1 y hy

theorem inner_facetOutwardNormal_le_on_carrier (F : C.P_can.Facet) {y : Euc 3}
    (hy : y ∈ C.P_can.carrier) :
    ⟪C.facetOutwardNormal F, y - C.c⟫ ≤ C.facetSupportDist F :=
  (F.exists_unit_normal C.c_mem_interior).choose_spec.choose_spec.2.2.2 y hy

/-- Open dual facet cap $D_F^\circ := \{z \in S^2(c, r_{\mathrm{mid}}) :
\langle n_F, z - c \rangle > d_F\}$ on `RoundSphere 2 C.c C.r_mid` (`L1113, L1161`). -/
def dualFacetOpenCap (F : C.P_can.Facet) : Set (RoundSphere 2 C.c C.r_mid) :=
  {z : RoundSphere 2 C.c C.r_mid |
    C.facetSupportDist F < ⟪C.facetOutwardNormal F, z.coeEuc - C.c⟫}

/-- Closed dual facet cap $D_F := \{z \in S^2(c, r_{\mathrm{mid}}) :
\langle n_F, z - c \rangle \ge d_F\}$ on `RoundSphere 2 C.c C.r_mid` (`L1114`). -/
def dualFacetClosedCap (F : C.P_can.Facet) : Set (RoundSphere 2 C.c C.r_mid) :=
  {z : RoundSphere 2 C.c C.r_mid |
    C.facetSupportDist F ≤ ⟪C.facetOutwardNormal F, z.coeEuc - C.c⟫}

/-- Vertex-star cap $D_v := \mathcal{C}_v \cup \bigcup_{F \ni v} D_F$ on
`RoundSphere 2 C.c C.r_mid` (`L1114, L1167`). -/
def vertexStarCap (v : C.P_can.Vertex) : Set (RoundSphere 2 C.c C.r_mid) :=
  C.primalVertexClosedCap v ∪
    ⋃ F ∈ C.P_can.facets.filter (fun F : C.P_can.Facet ↦ v ∈ F.vertices),
      C.dualFacetClosedCap F

/-- Halfspace intersection characterization of `C.P_can.carrier` around `C.c`. -/
theorem carrier_eq_inter_facetHalfspaces :
    C.P_can.carrier = {y : Euc 3 | ∀ F ∈ C.P_can.facets,
      ⟪C.facetOutwardNormal F, y - C.c⟫ ≤ C.facetSupportDist F} := by
  ext y
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun hy F _ ↦ C.inner_facetOutwardNormal_le_on_carrier F hy, fun hall ↦ ?_⟩
  by_contra hyP
  have hyc : y ≠ C.c := by
    rintro rfl
    exact hyP (interior_subset C.c_mem_interior)
  have hg_pos : 0 < gauge (polytopeGaugeSet C.P_can C.c) (y - C.c) :=
    gauge_polytopeGaugeSet_pos C.P_can C.c_mem_interior (sub_ne_zero.mpr hyc)
  let z : Euc 3 := radialBoundaryInv C.P_can C.c y
  have hz_fr : z ∈ frontier C.P_can.carrier :=
    radialBoundaryInv_mem_frontier C.P_can C.c_mem_interior hyc
  have hz_P : z ∈ C.P_can.carrier := C.P_can.isClosed.frontier_subset hz_fr
  have hg_gt_one : 1 < gauge (polytopeGaugeSet C.P_can C.c) (y - C.c) := by
    by_contra hle
    push Not at hle
    set g := gauge (polytopeGaugeSet C.P_can C.c) (y - C.c)
    have hy_conv : y = (1 - g) • C.c + g • z := by
      have hz_def : z = C.c + g⁻¹ • (y - C.c) := rfl
      rw [hz_def, smul_add, smul_inv_smul₀ hg_pos.ne']
      module
    exact hyP (hy_conv ▸ C.P_can.convex (interior_subset C.c_mem_interior) hz_P
      (by linarith) hg_pos.le (by ring))
  rw [C.P_can.frontier_eq_biUnion_facets] at hz_fr
  obtain ⟨F, hF_mem, hzF⟩ := Set.mem_iUnion₂.mp hz_fr
  have hz_eq : C.facetSupportDist F = ⟪C.facetOutwardNormal F, z - C.c⟫ :=
    (C.inner_facetOutwardNormal_eq_on_facet F hzF).symm
  have hsub_z : z - C.c = (gauge (polytopeGaugeSet C.P_can C.c) (y - C.c))⁻¹ • (y - C.c) :=
    add_sub_cancel_left C.c _
  rw [hsub_z, inner_smul_right] at hz_eq
  have hy_le := hall F hF_mem
  have hpos_d := C.facetSupportDist_pos F
  have h1 : gauge (polytopeGaugeSet C.P_can C.c) (y - C.c) * C.facetSupportDist F =
      ⟪C.facetOutwardNormal F, y - C.c⟫ := by
    rw [hz_eq, ← mul_assoc, mul_inv_cancel₀ hg_pos.ne', one_mul]
  nlinarith

/-- Exact hyperplane & face equations `affineSpan ℝ F.carrier = {y | ⟪n_F, y - c⟫ = d_F}` and
`F.carrier = C.P_can.carrier ∩ {y | ⟪n_F, y - c⟫ = d_F}`. -/
theorem affineSpan_and_carrier_facet_eq (F : C.P_can.Facet) :
    (affineSpan ℝ F.carrier : Set (Euc 3)) =
      {y : Euc 3 | ⟪C.facetOutwardNormal F, y - C.c⟫ = C.facetSupportDist F} ∧
    F.carrier = C.P_can.carrier ∩
      {y : Euc 3 | ⟪C.facetOutwardNormal F, y - C.c⟫ = C.facetSupportDist F} := by
  obtain ⟨p₀, hp₀⟩ := F.nonempty
  set n_F := C.facetOutwardNormal F
  set d_F := C.facetSupportDist F
  have hn_norm : ‖n_F‖ = 1 := C.norm_facetOutwardNormal F
  have hn_ne : n_F ≠ 0 := fun h ↦ by rw [h, norm_zero] at hn_norm; exact zero_ne_one hn_norm
  have hp₀_eq : ⟪n_F, p₀ - C.c⟫ = d_F := C.inner_facetOutwardNormal_eq_on_facet F hp₀
  let H_aff : AffineSubspace ℝ (Euc 3) :=
    { carrier := {y : Euc 3 | ⟪n_F, y - C.c⟫ = d_F}
      smul_vsub_vadd_mem' := fun a x₁ x₂ x₃ hx₁ hx₂ hx₃ ↦ by
        change ⟪n_F, (a • (x₁ - x₂) + x₃) - C.c⟫ = d_F
        have hsplit : (a • (x₁ - x₂) + x₃) - C.c =
            a • ((x₁ - C.c) - (x₂ - C.c)) + (x₃ - C.c) := by module
        rw [hsplit, inner_add_right, inner_smul_right, inner_sub_right, hx₁, hx₂, hx₃]
        ring }
  have hp₀_H : p₀ ∈ H_aff := hp₀_eq
  have hle_aff : affineSpan ℝ F.carrier ≤ H_aff :=
    affineSpan_le.mpr fun y hy ↦ C.inner_facetOutwardNormal_eq_on_facet F hy
  have hdir_H : H_aff.direction ≤ (ℝ ∙ n_F)ᗮ := by
    intro v hv
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ :=
      ((AffineSubspace.mem_direction_iff_eq_vsub ⟨p₀, hp₀_H⟩) v).mp hv
    rw [vsub_eq_sub, Submodule.mem_orthogonal_singleton_iff_inner_left]
    have hx₁_eq : ⟪n_F, x₁ - C.c⟫ = d_F := hx₁
    have hx₂_eq : ⟪n_F, x₂ - C.c⟫ = d_F := hx₂
    have hsub : x₁ - x₂ = (x₁ - C.c) - (x₂ - C.c) := by abel
    rw [hsub, real_inner_comm, inner_sub_right, hx₁_eq, hx₂_eq, sub_self]
  have hfin_orth : Module.finrank ℝ (ℝ ∙ n_F)ᗮ = 2 := by
    have hsum := (ℝ ∙ n_F).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hn_ne, finrank_euclideanSpace_fin] at hsum
    omega
  have hfin_A : Module.finrank ℝ (affineSpan ℝ F.carrier).direction = 2 := by
    rw [direction_affineSpan]
    have := F.finrank_add_one
    omega
  have hfin_H : Module.finrank ℝ H_aff.direction ≤ 2 :=
    (Submodule.finrank_mono hdir_H).trans_eq hfin_orth
  have hdir_eq : (affineSpan ℝ F.carrier).direction = H_aff.direction :=
    Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle_aff)
      (le_antisymm (hfin_A ▸ Submodule.finrank_mono (AffineSubspace.direction_le hle_aff))
        (hfin_H.trans_eq hfin_A.symm))
  have haff_eq : affineSpan ℝ F.carrier = H_aff :=
    affineSubspace_eq_of_direction_eq hdir_eq
      ⟨p₀, subset_affineSpan ℝ F.carrier hp₀, hp₀_H⟩
  have hset_aff : (affineSpan ℝ F.carrier : Set (Euc 3)) =
      {y : Euc 3 | ⟪n_F, y - C.c⟫ = d_F} := congrArg SetLike.coe haff_eq
  refine ⟨hset_aff, ?_⟩
  rw [← hset_aff]
  exact isExposed_eq_carrier_inter_affineSpan C.P_can F.isExposed F.nonempty

theorem mem_affineSpan_facet_iff (F : C.P_can.Facet) {y : Euc 3} :
    y ∈ affineSpan ℝ F.carrier ↔
      ⟪C.facetOutwardNormal F, y - C.c⟫ = C.facetSupportDist F := by
  rw [← SetLike.mem_coe, (C.affineSpan_and_carrier_facet_eq F).1, Set.mem_ofPred_eq]

/-- Every facet `F` of `C.P_can` contains two adjacent edges `u₁ ~ w₁` and `u₁ ~ w₂` with
`w₂.1 - u₁.1 ∉ ℝ ∙ (w₁.1 - u₁.1)`, hence under `HasEdgeSegmentTangency` has `d_F < C.r_mid`
and `0 < facetSupportRatio C F < 1` (`L1159`). -/
theorem facetSupportDist_lt_r_mid (hseg : C.HasEdgeSegmentTangency) (F : C.P_can.Facet) :
    C.facetSupportDist F < C.r_mid ∧
    0 < C.facetSupportRatio F ∧ C.facetSupportRatio F < 1 := by
  obtain ⟨u₁, hu₁⟩ := F.vertices_nonempty
  have hu₁F : u₁.1 ∈ F.carrier := (F.mem_vertices_iff u₁).mp hu₁
  have hfinF : Module.finrank ℝ (vectorSpan ℝ F.carrier) = 2 := by
    have := F.finrank_add_one; omega
  -- First find some vertex `v₂ ∈ F.vertices` distinct from `u₁`:
  have hex_v₂ : ∃ v₂ ∈ F.vertices, v₂ ≠ u₁ := by
    by_contra hall
    push Not at hall
    have hsing : F.vertices = {u₁} := by
      ext w; simp only [Finset.mem_singleton]
      exact ⟨fun hw ↦ hall w hw, fun h ↦ h ▸ hu₁⟩
    have hcar : F.carrier = {u₁.1} := by
      rw [F.carrier_eq_convexHull_vertices, hsing]; simp
    rw [hcar] at hfinF
    have hbot : vectorSpan ℝ ({u₁.1} : Set (Euc 3)) ≤ ⊥ := by
      rw [vectorSpan_eq_span_vsub_set_left_ne ℝ (Set.mem_singleton u₁.1)]; simp
    have h0 := Submodule.finrank_mono hbot
    rw [finrank_bot, hfinF] at h0
    omega
  obtain ⟨v₂, hv₂, hv₂_ne⟩ := hex_v₂
  let ℓ₁ : Euc 3 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Euc 3) (v₂.1 - u₁.1)
  have hℓ₁_lt : ℓ₁ u₁.1 < ℓ₁ v₂.1 := by
    have hdiff : ℓ₁ v₂.1 - ℓ₁ u₁.1 = ‖v₂.1 - u₁.1‖ ^ 2 := by
      change ⟪v₂.1 - u₁.1, v₂.1⟫ - ⟪v₂.1 - u₁.1, u₁.1⟫ = _
      rw [← inner_sub_right, real_inner_self_eq_norm_sq]
    have hpos : 0 < ‖v₂.1 - u₁.1‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Subtype.val_injective.ne hv₂_ne)))
    linarith
  obtain ⟨w₁, hw₁F, hadj₁, _⟩ := C.P_can.exists_adj_gt_of_lt F.isExposed hu₁F ℓ₁
    ⟨v₂, (F.mem_vertices_iff v₂).mp hv₂, hℓ₁_lt⟩
  -- Next find some vertex `v₃ ∈ F.vertices` with `v₃.1 - u₁.1 ∉ ℝ ∙ (w₁.1 - u₁.1)`:
  have hex_v₃ : ∃ v₃ ∈ F.vertices, v₃.1 - u₁.1 ∉ (ℝ ∙ (w₁.1 - u₁.1)) := by
    by_contra hall
    push Not at hall
    have hvspan_le : vectorSpan ℝ F.carrier ≤ (ℝ ∙ (w₁.1 - u₁.1)) := by
      have hu₁_img : u₁.1 ∈ Subtype.val '' (F.vertices : Set C.P_can.Vertex) := ⟨u₁, hu₁, rfl⟩
      rw [F.carrier_eq_convexHull_vertices, ← direction_affineSpan, affineSpan_convexHull,
        direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ hu₁_img, Submodule.span_le]
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact hall w hw
    have hle1 : Module.finrank ℝ (vectorSpan ℝ F.carrier) ≤ 1 :=
      (Submodule.finrank_mono hvspan_le).trans (finrank_span_singleton_le_one_euc _)
    omega
  obtain ⟨v₃, hv₃, hv₃_not⟩ := hex_v₃
  set d₁ := w₁.1 - u₁.1
  have hd₁_ne : d₁ ≠ 0 := sub_ne_zero.mpr (Subtype.val_injective.ne hadj₁.ne.symm)
  have hd₁_sq_pos : 0 < ‖d₁‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hd₁_ne)
  let n₂ : Euc 3 := (v₃.1 - u₁.1) - (⟪v₃.1 - u₁.1, d₁⟫ / ‖d₁‖ ^ 2) • d₁
  have hn₂_orth : ⟪n₂, d₁⟫ = 0 := by
    dsimp [n₂]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hd₁_sq_pos.ne']; ring
  have hn₂_ne : n₂ ≠ 0 := by
    intro h0
    have heq : v₃.1 - u₁.1 = (⟪v₃.1 - u₁.1, d₁⟫ / ‖d₁‖ ^ 2) • d₁ := sub_eq_zero.mp h0
    exact hv₃_not (heq ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self d₁))
  let ℓ₂ : Euc 3 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Euc 3) n₂
  have hℓ₂_lt : ℓ₂ u₁.1 < ℓ₂ v₃.1 := by
    have hdiff : ℓ₂ v₃.1 - ℓ₂ u₁.1 = ‖n₂‖ ^ 2 := by
      change ⟪n₂, v₃.1⟫ - ⟪n₂, u₁.1⟫ = ‖n₂‖ ^ 2
      rw [← inner_sub_right]
      have hv3_eq : v₃.1 - u₁.1 = n₂ + (⟪v₃.1 - u₁.1, d₁⟫ / ‖d₁‖ ^ 2) • d₁ := by dsimp [n₂]; abel
      rw [hv3_eq, inner_add_right, real_inner_self_eq_norm_sq, inner_smul_right, hn₂_orth,
        mul_zero, add_zero]
    have hpos : 0 < ‖n₂‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn₂_ne)
    linarith
  obtain ⟨w₂, hw₂F, hadj₂, hℓ₂_w₂⟩ := C.P_can.exists_adj_gt_of_lt F.isExposed hu₁F ℓ₂
    ⟨v₃, (F.mem_vertices_iff v₃).mp hv₃, hℓ₂_lt⟩
  obtain ⟨a₁, b₁, ha₁_pos, hb₁_pos, hab₁, hp₁_eq⟩ := C.tangencyPoint_mem_openSegment hseg hadj₁
  obtain ⟨a₂, b₂, ha₂_pos, hb₂_pos, hab₂, hp₂_eq⟩ := C.tangencyPoint_mem_openSegment hseg hadj₂
  set p₁ := C.tangencyPoint s(u₁, w₁)
  set p₂ := C.tangencyPoint s(u₁, w₂)
  have hp₁F : p₁ ∈ F.carrier := by
    rw [← hp₁_eq]; exact F.convex hu₁F hw₁F ha₁_pos.le hb₁_pos.le hab₁
  have hp₂F : p₂ ∈ F.carrier := by
    rw [← hp₂_eq]; exact F.convex hu₁F hw₂F ha₂_pos.le hb₂_pos.le hab₂
  have hp₁_ne_p₂ : p₁ ≠ p₂ := by
    intro heq
    have hp₁_sub : p₁ - u₁.1 = b₁ • d₁ := by
      calc p₁ - u₁.1
          = (a₁ • u₁.1 + b₁ • w₁.1) - (a₁ + b₁) • u₁.1 := by rw [← hp₁_eq, hab₁, one_smul]
        _ = b₁ • d₁ := by dsimp [d₁]; module
    have hp₂_sub : p₂ - u₁.1 = b₂ • (w₂.1 - u₁.1) := by
      calc p₂ - u₁.1
          = (a₂ • u₁.1 + b₂ • w₂.1) - (a₂ + b₂) • u₁.1 := by rw [← hp₂_eq, hab₂, one_smul]
        _ = b₂ • (w₂.1 - u₁.1) := by module
    have hin1 : ⟪n₂, p₁ - u₁.1⟫ = 0 := by rw [hp₁_sub, inner_smul_right, hn₂_orth, mul_zero]
    have hin2 : 0 < ⟪n₂, p₂ - u₁.1⟫ := by
      rw [hp₂_sub, inner_smul_right]
      have hw₂_pos : 0 < ⟪n₂, w₂.1 - u₁.1⟫ := by
        rw [inner_sub_right]
        exact sub_pos.mpr hℓ₂_w₂
      exact mul_pos hb₂_pos hw₂_pos
    rw [heq] at hin1
    linarith
  let m : Euc 3 := (1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂
  have hmF : m ∈ F.carrier := F.convex hp₁F hp₂F (by norm_num) (by norm_num) (by norm_num)
  have hm_sub : m - C.c = (1 / 2 : ℝ) • (p₁ - C.c) + (1 / 2 : ℝ) • (p₂ - C.c) := by
    dsimp [m]; module
  have hp₁_n : ‖p₁ - C.c‖ = C.r_mid :=
    C.norm_tangencyPoint_sub_center (C.P_can.oneSkeleton.mem_edgeSet.mpr hadj₁)
  have hp₂_n : ‖p₂ - C.c‖ = C.r_mid :=
    C.norm_tangencyPoint_sub_center (C.P_can.oneSkeleton.mem_edgeSet.mpr hadj₂)
  have hm_sq_lt : ‖m - C.c‖ ^ 2 < C.r_mid ^ 2 := by
    have hpar : 4 * ‖m - C.c‖ ^ 2 + ‖p₁ - p₂‖ ^ 2 = 2 * ‖p₁ - C.c‖ ^ 2 + 2 * ‖p₂ - C.c‖ ^ 2 := by
      have hd_sub : p₁ - p₂ = (p₁ - C.c) - (p₂ - C.c) := by abel
      have hn1 : ‖(1 / 2 : ℝ) • (p₁ - C.c)‖ = (1 / 2) * ‖p₁ - C.c‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      have hn2 : ‖(1 / 2 : ℝ) • (p₂ - C.c)‖ = (1 / 2) * ‖p₂ - C.c‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      rw [hm_sub, hd_sub, norm_add_sq_real, norm_sub_sq_real, hn1, hn2,
        mul_pow, mul_pow, real_inner_smul_left, inner_smul_right]
      ring
    have hdiff_pos : 0 < ‖p₁ - p₂‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp₁_ne_p₂))
    rw [hp₁_n, hp₂_n] at hpar
    linarith
  have hm_lt : ‖m - C.c‖ < C.r_mid :=
    (sq_lt_sq₀ (norm_nonneg _) C.r_mid_pos.le).mp hm_sq_lt
  have hd_le_m : C.facetSupportDist F ≤ ‖m - C.c‖ := by
    rw [← C.inner_facetOutwardNormal_eq_on_facet F hmF]
    exact (real_inner_le_norm _ _).trans_eq (by rw [C.norm_facetOutwardNormal F, one_mul])
  have hd_lt : C.facetSupportDist F < C.r_mid := hd_le_m.trans_lt hm_lt
  exact ⟨hd_lt, div_pos (C.facetSupportDist_pos F) C.r_mid_pos, (div_lt_one C.r_mid_pos).mpr hd_lt⟩

/-- Every point of `intrinsicInterior ℝ F.carrier` satisfies strict inequality
`⟪facetOutwardNormal G, p - C.c⟫ < facetSupportDist G` on every other facet `G ≠ F`. -/
private theorem strict_other_facet_of_mem_intrinsicInterior {F G : C.P_can.Facet} (hFG : F ≠ G)
    {p : Euc 3} (hp : p ∈ intrinsicInterior ℝ F.carrier) :
    ⟪C.facetOutwardNormal G, p - C.c⟫ < C.facetSupportDist G := by
  have hpF : p ∈ F.carrier := intrinsicInterior_subset hp
  refine lt_of_le_of_ne (C.inner_facetOutwardNormal_le_on_carrier G (F.subset_carrier hpF))
    fun heq ↦ hFG ?_
  obtain ⟨pA, hpA_int, rfl⟩ := mem_intrinsicInterior.mp hp
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hpA_int)
  -- Show every `z ∈ F.carrier` also satisfies `⟪n_G, z - c⟫ = d_G`, forcing `F.carrier ⊆
  -- G.carrier`!
  have hsub_FG : F.carrier ⊆ G.carrier := by
    intro z hzF
    rw [(C.affineSpan_and_carrier_facet_eq G).2]
    refine ⟨F.subset_carrier hzF, ?_⟩
    have hz_le : ⟪C.facetOutwardNormal G, z - C.c⟫ ≤ C.facetSupportDist G :=
      C.inner_facetOutwardNormal_le_on_carrier G (F.subset_carrier hzF)
    refine le_antisymm hz_le ?_
    by_contra hlt
    push Not at hlt
    set δ : ℝ := r₀ / (2 * (‖z - (pA : Euc 3)‖ + 1))
    have hδ_pos : 0 < δ := by positivity
    let q : Euc 3 := (pA : Euc 3) - δ • (z - (pA : Euc 3))
    have hq_aff : q ∈ affineSpan ℝ F.carrier := by
      have hlm : AffineMap.lineMap (pA : Euc 3) z (-δ) = q := by
        rw [AffineMap.lineMap_apply_module]; dsimp [q]; module
      rw [← hlm]
      exact AffineMap.lineMap_mem (-δ) pA.2 (subset_affineSpan ℝ F.carrier hzF)
    have hq_dist : dist (⟨q, hq_aff⟩ : affineSpan ℝ F.carrier) pA < r₀ := by
      change dist q (pA : Euc 3) < r₀
      rw [dist_eq_norm, show q - (pA : Euc 3) = -(δ • (z - (pA : Euc 3))) by dsimp [q]; abel,
        norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
      have h1 : δ * ‖z - (pA : Euc 3)‖ ≤ δ * (‖z - (pA : Euc 3)‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
      have h2 : δ * (‖z - (pA : Euc 3)‖ + 1) = r₀ / 2 := by dsimp [δ]; field_simp
      linarith
    have hqF : q ∈ F.carrier := hball hq_dist
    have hq_le : ⟪C.facetOutwardNormal G, q - C.c⟫ ≤ C.facetSupportDist G :=
      C.inner_facetOutwardNormal_le_on_carrier G (F.subset_carrier hqF)
    have hq_in : ⟪C.facetOutwardNormal G, q - C.c⟫ =
        (1 + δ) * ⟪C.facetOutwardNormal G, (pA : Euc 3) - C.c⟫ -
          δ * ⟪C.facetOutwardNormal G, z - C.c⟫ := by
      have hsplit : q - C.c = (1 + δ) • ((pA : Euc 3) - C.c) - δ • (z - C.c) := by
        dsimp [q]; module
      rw [hsplit, inner_sub_right, inner_smul_right, inner_smul_right]
    rw [heq] at hq_in
    nlinarith
  have haff_le : affineSpan ℝ F.carrier ≤ affineSpan ℝ G.carrier :=
    affineSpan_mono ℝ hsub_FG
  have hfinF : Module.finrank ℝ (affineSpan ℝ F.carrier).direction = 2 := by
    rw [direction_affineSpan]; have := F.finrank_add_one; omega
  have hfinG : Module.finrank ℝ (affineSpan ℝ G.carrier).direction = 2 := by
    rw [direction_affineSpan]; have := G.finrank_add_one; omega
  have hdir_eq : (affineSpan ℝ F.carrier).direction = (affineSpan ℝ G.carrier).direction :=
    Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le haff_le) (hfinF.trans hfinG.symm)
  obtain ⟨x₀, hx₀⟩ := F.nonempty
  have haff_eq : affineSpan ℝ F.carrier = affineSpan ℝ G.carrier :=
    affineSubspace_eq_of_direction_eq hdir_eq
      ⟨x₀, subset_affineSpan ℝ F.carrier hx₀, subset_affineSpan ℝ G.carrier (hsub_FG hx₀)⟩
  ext y
  rw [isExposed_eq_carrier_inter_affineSpan C.P_can F.isExposed F.nonempty,
    isExposed_eq_carrier_inter_affineSpan C.P_can G.isExposed G.nonempty, haff_eq]

/-- **Facet Incircle Disk Inclusion (`L1160`)**: under `HasEdgeSegmentTangency`, for every facet
`F : C.P_can.Facet`:
1. `affineSpan ℝ F.carrier ∩ Metric.ball C.c C.r_mid ⊆ intrinsicInterior ℝ F.carrier`;
2. every `y ∈ affineSpan ℝ F.carrier ∩ Metric.ball C.c C.r_mid` avoids all other facets `G ≠ F`;
3. `affineSpan ℝ F.carrier ∩ Metric.closedBall C.c C.r_mid ⊆ F.carrier`. -/
theorem facetPlane_inter_ball_subset_intrinsicInterior (hseg : C.HasEdgeSegmentTangency)
    (F : C.P_can.Facet) :
    ((affineSpan ℝ F.carrier : Set (Euc 3)) ∩ Metric.ball C.c C.r_mid ⊆
      intrinsicInterior ℝ F.carrier) ∧
    (∀ y ∈ (affineSpan ℝ F.carrier : Set (Euc 3)) ∩ Metric.ball C.c C.r_mid,
      ∀ G : C.P_can.Facet, G ≠ F → y ∉ G.carrier) ∧
    ((affineSpan ℝ F.carrier : Set (Euc 3)) ∩ Metric.closedBall C.c C.r_mid ⊆ F.carrier) := by
  -- Step 1: First show `affineSpan ℝ F.carrier ∩ Metric.ball C.c C.r_mid ⊆ F.carrier`:
  have hball_sub_F :
      (affineSpan ℝ F.carrier : Set (Euc 3)) ∩ Metric.ball C.c C.r_mid ⊆ F.carrier := by
    rintro y ⟨hy_aff, hy_ball⟩
    have hy_lt : ‖y - C.c‖ < C.r_mid := by simpa [Metric.mem_ball, dist_eq_norm] using hy_ball
    by_contra hy_notF
    obtain ⟨p₀, hp₀_int⟩ := (intrinsicInterior_nonempty F.convex).mpr F.nonempty
    obtain ⟨pA, hpA_int, hpA_val⟩ := mem_intrinsicInterior.mp hp₀_int
    obtain ⟨r₀, hr₀, hball_pA⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hpA_int)
    -- Perturb `p₀` inside `B(p₀, r₀) ∩ affineSpan F` so no vertex of `F` lies on `openSegment p'
    -- y`:
    let V_F := (affineSpan ℝ F.carrier).direction
    have hfin_V : Module.finrank ℝ V_F = 2 := by
      rw [show V_F = (affineSpan ℝ F.carrier).direction from rfl, direction_affineSpan]
      have := F.finrank_add_one; omega
    let b_V : OrthonormalBasis (Fin 2) ℝ V_F :=
      (stdOrthonormalBasis ℝ V_F).reindex (finCongr hfin_V)
    let q₁ : Euc 3 := (b_V 0).1
    let q₂ : Euc 3 := (b_V 1).1
    have hq₁_dir : q₁ ∈ V_F := (b_V 0).2
    have hq₂_dir : q₂ ∈ V_F := (b_V 1).2
    have hq₁_n : ‖q₁‖ = 1 := b_V.orthonormal.1 0
    have hq₂_n : ‖q₂‖ = 1 := b_V.orthonormal.1 1
    have hq₁₂ : ⟪q₁, q₂⟫ = 0 := b_V.orthonormal.2 (by decide)
    have hq₂₁ : ⟪q₂, q₁⟫ = 0 := by rw [real_inner_comm, hq₁₂]
    let ε₀ : ℝ := if ⟪q₂, y - p₀⟫ = r₀ / 4 then r₀ / 8 else r₀ / 4
    have hε₀_pos : 0 < ε₀ := by dsimp [ε₀]; split_ifs <;> linarith
    have hε₀_lt : ε₀ < r₀ / 2 := by dsimp [ε₀]; split_ifs <;> linarith
    have hε₀_ne : ⟪q₂, y - p₀⟫ - ε₀ ≠ 0 := by
      dsimp [ε₀]
      split_ifs with heq
      · linarith
      · exact sub_ne_zero.mpr heq
    let ξ_of (u : C.P_can.Vertex) : ℝ :=
      let t_u := (⟪q₂, u.1 - p₀⟫ - ε₀) / (⟪q₂, y - p₀⟫ - ε₀)
      (1 - t_u)⁻¹ * (⟪q₁, u.1 - p₀⟫ - t_u * ⟪q₁, y - p₀⟫)
    let bad_ξ : Finset ℝ := F.vertices.image ξ_of
    have hinf_Ioo : (Set.Ioo (-r₀ / 2) (r₀ / 2)).Infinite := Set.Ioo_infinite (by linarith)
    obtain ⟨ξ₀, hξ₀_mem, hξ₀_not⟩ := (hinf_Ioo.sdiff bad_ξ.finite_toSet).nonempty
    let p' : Euc 3 := p₀ + (ξ₀ • q₁ + ε₀ • q₂)
    have hp'_aff : p' ∈ affineSpan ℝ F.carrier := by
      have hv_dir : ξ₀ • q₁ + ε₀ • q₂ ∈ V_F :=
        V_F.add_mem (V_F.smul_mem ξ₀ hq₁_dir) (V_F.smul_mem ε₀ hq₂_dir)
      have hp₀_aff : p₀ ∈ affineSpan ℝ F.carrier :=
        subset_affineSpan ℝ F.carrier (intrinsicInterior_subset hp₀_int)
      have hmem := AffineSubspace.vadd_mem_of_mem_direction hv_dir hp₀_aff
      rwa [vadd_eq_add, add_comm] at hmem
    have hp'_int : p' ∈ intrinsicInterior ℝ F.carrier := by
      rw [mem_intrinsicInterior]
      refine ⟨⟨p', hp'_aff⟩, ?_, rfl⟩
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      have hdist_p' : dist (⟨p', hp'_aff⟩ : affineSpan ℝ F.carrier) pA < r₀ := by
        change dist p' (pA : Euc 3) < r₀
        rw [hpA_val, dist_eq_norm, show p' - p₀ = ξ₀ • q₁ + ε₀ • q₂ by dsimp [p']; abel]
        have hnsq : ‖ξ₀ • q₁ + ε₀ • q₂‖ ^ 2 < r₀ ^ 2 := by
          have hn1 : ‖ξ₀ • q₁‖ ^ 2 = ξ₀ ^ 2 := by
            rw [norm_smul, Real.norm_eq_abs, hq₁_n, mul_one, sq_abs]
          have hn2 : ‖ε₀ • q₂‖ ^ 2 = ε₀ ^ 2 := by
            rw [norm_smul, Real.norm_eq_abs, hq₂_n, mul_one, sq_abs]
          rw [norm_add_sq_real, hn1, hn2, real_inner_smul_left,
            inner_smul_right, hq₁₂, mul_zero, mul_zero, mul_zero, add_zero]
          have hξ_abs : |ξ₀| < r₀ / 2 := abs_lt.mpr ⟨by linarith [hξ₀_mem.1], hξ₀_mem.2⟩
          have hξ_sq : ξ₀ ^ 2 < (r₀ / 2) ^ 2 :=
            sq_lt_sq.mpr (hξ_abs.trans_eq (abs_of_pos (by linarith)).symm)
          have hε_sq : ε₀ ^ 2 < (r₀ / 2) ^ 2 :=
            pow_lt_pow_left₀ hε₀_lt hε₀_pos.le two_ne_zero
          have hhalf_sq : (r₀ / 2) ^ 2 + (r₀ / 2) ^ 2 < r₀ ^ 2 := by
            nlinarith [sq_pos_of_pos hr₀]
          linarith
        exact (sq_lt_sq₀ (norm_nonneg _) hr₀.le).mp hnsq
      refine ⟨r₀ - dist (⟨p', hp'_aff⟩ : affineSpan ℝ F.carrier) pA, sub_pos.mpr hdist_p', ?_⟩
      intro z hz
      have hdz : dist z ⟨p', hp'_aff⟩ < r₀ - dist ⟨p', hp'_aff⟩ pA := Metric.mem_ball.mp hz
      have htri := dist_triangle z ⟨p', hp'_aff⟩ pA
      exact hball_pA (Metric.mem_ball.mpr (by linarith))
    have hp'_no_vert : ∀ u ∈ F.vertices, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (1 - t) • p' + t • y ≠ u.1 := by
      intro u huF t ⟨ht0, ht1⟩ heq
      apply hξ₀_not
      rw [Finset.mem_coe]
      refine Finset.mem_image.mpr ⟨u, huF, ?_⟩
      have hsub_p0 : (1 - t) • (p' - p₀) + t • (y - p₀) = u.1 - p₀ := by
        calc (1 - t) • (p' - p₀) + t • (y - p₀)
            = ((1 - t) • p' + t • y) - ((1 - t) + t) • p₀ := by module
          _ = u.1 - p₀ := by rw [heq, sub_add_cancel, one_smul]
      have hin_q₂ : ⟪q₂, (1 - t) • (p' - p₀) + t • (y - p₀)⟫ = ⟪q₂, u.1 - p₀⟫ :=
        congrArg (⟪q₂, ·⟫) hsub_p0
      have hp'_p0 : p' - p₀ = ξ₀ • q₁ + ε₀ • q₂ := by dsimp [p']; abel
      rw [hp'_p0, inner_add_right, inner_smul_right, inner_smul_right, inner_add_right,
        inner_smul_right, inner_smul_right, hq₂₁, real_inner_self_eq_norm_sq, hq₂_n] at hin_q₂
      have ht_eq : t = (⟪q₂, u.1 - p₀⟫ - ε₀) / (⟪q₂, y - p₀⟫ - ε₀) := by
        rw [eq_div_iff hε₀_ne]; linarith
      have hin_q₁ : ⟪q₁, (1 - t) • (p' - p₀) + t • (y - p₀)⟫ = ⟪q₁, u.1 - p₀⟫ :=
        congrArg (⟪q₁, ·⟫) hsub_p0
      rw [hp'_p0, inner_add_right, inner_smul_right, inner_smul_right, inner_add_right,
        inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hq₁_n, hq₁₂] at hin_q₁
      have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
      have hξ_val : ξ₀ = (1 - t)⁻¹ * (⟪q₁, u.1 - p₀⟫ - t * ⟪q₁, y - p₀⟫) := by
        apply mul_left_cancel₀ h1t_pos.ne'
        rw [← mul_assoc, mul_inv_cancel₀ h1t_pos.ne', one_mul]
        linarith
      dsimp [ξ_of]
      rw [← ht_eq, ← hξ_val]
    -- Since `y ∈ affineSpan F` and `y ∉ F.carrier`, some facet `G ≠ F` violates `⟪n_G, y - c⟫ ≤
    -- d_G`:
    have hy_notP : y ∉ C.P_can.carrier := fun hyP ↦
      hy_notF ((C.affineSpan_and_carrier_facet_eq F).2.symm ▸
        ⟨hyP, (C.mem_affineSpan_facet_iff F).mp hy_aff⟩)
    let S_viol : Finset C.P_can.Facet :=
      (C.P_can.facets.erase F).filter fun G ↦
        C.facetSupportDist G < ⟪C.facetOutwardNormal G, y - C.c⟫
    have hS_ne : S_viol.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hy_notP
      rw [C.carrier_eq_inter_facetHalfspaces]
      intro G hG
      by_cases hGF : G = F
      · subst hGF
        exact ((C.mem_affineSpan_facet_iff G).mp hy_aff).le
      · by_contra hgt
        push Not at hgt
        have hm : G ∈ S_viol :=
          Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hGF, hG⟩, hgt⟩
        rw [hemp] at hm
        exact Finset.notMem_empty G hm
    let ratio_G (G : C.P_can.Facet) : ℝ :=
      (C.facetSupportDist G - ⟪C.facetOutwardNormal G, p' - C.c⟫) /
        ⟪C.facetOutwardNormal G, y - p'⟫
    obtain ⟨G_min, hG_min_mem, hG_min_min⟩ := S_viol.exists_min_image ratio_G hS_ne
    have hG_min_ne : F ≠ G_min := (Finset.mem_erase.mp (Finset.mem_filter.mp hG_min_mem).1).1.symm
    have hp'_lt_G : ∀ G ∈ C.P_can.facets.erase F,
        ⟪C.facetOutwardNormal G, p' - C.c⟫ < C.facetSupportDist G := fun G hG ↦
      C.strict_other_facet_of_mem_intrinsicInterior (Finset.mem_erase.mp hG).1.symm hp'_int
    set t_min0 := ratio_G G_min
    have hden_pos : ∀ G ∈ S_viol, 0 < ⟪C.facetOutwardNormal G, y - p'⟫ := fun G hG ↦ by
      have h1 := hp'_lt_G G (Finset.mem_filter.mp hG).1
      have h2 := (Finset.mem_filter.mp hG).2
      have hsplit : y - p' = (y - C.c) - (p' - C.c) := by abel
      rw [hsplit, inner_sub_right (C.facetOutwardNormal G) (y - C.c) (p' - C.c)]
      linarith
    have ht_min0_Ioo : t_min0 ∈ Set.Ioo (0 : ℝ) 1 := by
      have hnum_pos : 0 < C.facetSupportDist G_min - ⟪C.facetOutwardNormal G_min, p' - C.c⟫ :=
        sub_pos.mpr (hp'_lt_G G_min (Finset.mem_filter.mp hG_min_mem).1)
      have hd_pos := hden_pos G_min hG_min_mem
      refine ⟨div_pos hnum_pos hd_pos, (div_lt_one hd_pos).mpr ?_⟩
      have h2 := (Finset.mem_filter.mp hG_min_mem).2
      have hsplit : y - p' = (y - C.c) - (p' - C.c) := by abel
      rw [hsplit, inner_sub_right (C.facetOutwardNormal G_min) (y - C.c) (p' - C.c)]
      linarith
    let b : Euc 3 := (1 - t_min0) • p' + t_min0 • y
    have hb_sub_c : b - C.c = (1 - t_min0) • (p' - C.c) + t_min0 • (y - C.c) := by
      dsimp [b]; module
    have hb_sub_p' : b - p' = t_min0 • (y - p') := by dsimp [b]; module
    have hb_P : b ∈ C.P_can.carrier := by
      rw [C.carrier_eq_inter_facetHalfspaces]
      intro G hG
      by_cases hGF : G = F
      · subst hGF
        have hp'F : ⟪C.facetOutwardNormal G, p' - C.c⟫ = C.facetSupportDist G :=
          C.inner_facetOutwardNormal_eq_on_facet G (intrinsicInterior_subset hp'_int)
        have hyF_eq : ⟪C.facetOutwardNormal G, y - C.c⟫ = C.facetSupportDist G :=
          (C.mem_affineSpan_facet_iff G).mp hy_aff
        rw [hb_sub_c, inner_add_right, inner_smul_right, inner_smul_right, hp'F, hyF_eq]
        linarith
      · by_cases hG_viol : G ∈ S_viol
        · have hle_t : t_min0 ≤ ratio_G G := hG_min_min G hG_viol
          have hd_pos := hden_pos G hG_viol
          have hmul := (le_div_iff₀ hd_pos).mp hle_t
          have hsplit : b - C.c = (p' - C.c) + (b - p') := by abel
          rw [hsplit, hb_sub_p', inner_add_right, inner_smul_right]
          linarith
        · have hy_le : ⟪C.facetOutwardNormal G, y - C.c⟫ ≤ C.facetSupportDist G := by
            by_contra hgt; push Not at hgt
            exact hG_viol (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hGF, hG⟩, hgt⟩)
          have hp'_le : ⟪C.facetOutwardNormal G, p' - C.c⟫ ≤ C.facetSupportDist G :=
            (hp'_lt_G G (Finset.mem_erase.mpr ⟨hGF, hG⟩)).le
          rw [hb_sub_c, inner_add_right, inner_smul_right, inner_smul_right]
          nlinarith [ht_min0_Ioo.1, ht_min0_Ioo.2]
    have hb_F : b ∈ F.carrier := by
      rw [(C.affineSpan_and_carrier_facet_eq F).2]
      refine ⟨hb_P, ?_⟩
      have hp'F : ⟪C.facetOutwardNormal F, p' - C.c⟫ = C.facetSupportDist F :=
        C.inner_facetOutwardNormal_eq_on_facet F (intrinsicInterior_subset hp'_int)
      have hyF_eq : ⟪C.facetOutwardNormal F, y - C.c⟫ = C.facetSupportDist F :=
        (C.mem_affineSpan_facet_iff F).mp hy_aff
      change ⟪C.facetOutwardNormal F, b - C.c⟫ = C.facetSupportDist F
      rw [hb_sub_c, inner_add_right, inner_smul_right, inner_smul_right, hp'F, hyF_eq]
      ring
    have hb_G_min : b ∈ G_min.carrier := by
      rw [(C.affineSpan_and_carrier_facet_eq G_min).2]
      refine ⟨hb_P, ?_⟩
      change ⟪C.facetOutwardNormal G_min, b - C.c⟫ = C.facetSupportDist G_min
      have hsplit : b - C.c = (p' - C.c) + (b - p') := by abel
      rw [hsplit, hb_sub_p', inner_add_right, inner_smul_right]
      have hd_pos := hden_pos G_min hG_min_mem
      dsimp [t_min0, ratio_G]
      field_simp [hd_pos.ne']; ring
    -- `F.carrier ∩ G_min.carrier` is an exposed face of dimension `≤ 1` containing `b`!
    set E := F.carrier ∩ G_min.carrier
    have hE_exp : IsExposed ℝ C.P_can.carrier E := F.isExposed.inter G_min.isExposed
    have hE_dim : Module.finrank ℝ (vectorSpan ℝ E) ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have hsub_F : vectorSpan ℝ E ≤ vectorSpan ℝ F.carrier :=
          vectorSpan_mono ℝ Set.inter_subset_left
      have hfinF : Module.finrank ℝ (vectorSpan ℝ F.carrier) = 2 := by
        have := F.finrank_add_one; omega
      have hfinG : Module.finrank ℝ (vectorSpan ℝ G_min.carrier) = 2 := by
        have := G_min.finrank_add_one; omega
      have hfinE : Module.finrank ℝ (vectorSpan ℝ E) = 2 :=
        le_antisymm (hfinF ▸ Submodule.finrank_mono hsub_F) hgt
      have hdirF : (affineSpan ℝ E).direction = (affineSpan ℝ F.carrier).direction := by
        rw [direction_affineSpan, direction_affineSpan]
        exact Submodule.eq_of_le_of_finrank_eq hsub_F (hfinE.trans hfinF.symm)
      have hdirG : (affineSpan ℝ E).direction = (affineSpan ℝ G_min.carrier).direction := by
        rw [direction_affineSpan, direction_affineSpan]
        exact Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ Set.inter_subset_right)
          (hfinE.trans hfinG.symm)
      have haffF : affineSpan ℝ E = affineSpan ℝ F.carrier :=
        affineSubspace_eq_of_direction_eq hdirF
          ⟨b, subset_affineSpan ℝ E ⟨hb_F, hb_G_min⟩, subset_affineSpan ℝ F.carrier hb_F⟩
      have haffG : affineSpan ℝ E = affineSpan ℝ G_min.carrier :=
        affineSubspace_eq_of_direction_eq hdirG
          ⟨b, subset_affineSpan ℝ E ⟨hb_F, hb_G_min⟩, subset_affineSpan ℝ G_min.carrier hb_G_min⟩
      apply hG_min_ne
      ext z
      rw [isExposed_eq_carrier_inter_affineSpan C.P_can F.isExposed F.nonempty,
        isExposed_eq_carrier_inter_affineSpan C.P_can G_min.isExposed G_min.nonempty, ← haffF,
            haffG]
    rcases exposed_dim_le_one_cases C.P_can hE_exp hE_dim with hemp | ⟨u, hu_eq⟩ | ⟨u, v, hadj,
        huv_eq⟩
    · have hb_E : b ∈ E := ⟨hb_F, hb_G_min⟩
      rw [hemp] at hb_E; exact hb_E
    · have hb_E : b ∈ E := ⟨hb_F, hb_G_min⟩
      have huF : u ∈ F.vertices :=
          (F.mem_vertices_iff u).mpr ((hu_eq ▸ Set.mem_singleton u.1 : u.1 ∈ E).1)
      rw [hu_eq, Set.mem_singleton_iff] at hb_E
      exact hp'_no_vert u huF t_min0 ht_min0_Ioo hb_E
    · -- `E = segment ℝ u.1 v.1` is an edge of `F`!
      set p_e := C.tangencyPoint s(u, v)
      have hp_e_seg : p_e ∈ segment ℝ u.1 v.1 := hseg hadj
      have hp_e_E : p_e ∈ E := huv_eq ▸ hp_e_seg
      -- Component of `n_{G_min}` inside `V_F` is perpendicular to `v.1 - u.1`:
      let ν : Euc 3 := C.facetOutwardNormal G_min -
        ⟪C.facetOutwardNormal F, C.facetOutwardNormal G_min⟫ • C.facetOutwardNormal F
      have hν_in_VF : ∀ x y_pt : Euc 3, x ∈ affineSpan ℝ F.carrier → y_pt ∈ affineSpan ℝ F.carrier →
          ⟪ν, x - y_pt⟫ = ⟪C.facetOutwardNormal G_min, x - y_pt⟫ := by
        intro x y_pt hx hy_pt
        have hx_eq : ⟪C.facetOutwardNormal F, x - C.c⟫ = C.facetSupportDist F :=
          (C.mem_affineSpan_facet_iff F).mp hx
        have hy_eq : ⟪C.facetOutwardNormal F, y_pt - C.c⟫ = C.facetSupportDist F :=
          (C.mem_affineSpan_facet_iff F).mp hy_pt
        have hsub : x - y_pt = (x - C.c) - (y_pt - C.c) := by abel
        dsimp [ν]
        rw [hsub, inner_sub_left, real_inner_smul_left,
          inner_sub_right (C.facetOutwardNormal F) (x - C.c) (y_pt - C.c),
          hx_eq, hy_eq, sub_self, mul_zero, sub_zero]
      have huE : u.1 ∈ E := huv_eq ▸ left_mem_segment ℝ u.1 v.1
      have hvE : v.1 ∈ E := huv_eq ▸ right_mem_segment ℝ u.1 v.1
      have hν_orth_edge : ⟪ν, v.1 - u.1⟫ = 0 := by
        rw [hν_in_VF v.1 u.1 (subset_affineSpan ℝ F.carrier hvE.1)
          (subset_affineSpan ℝ F.carrier huE.1)]
        have hsub : v.1 - u.1 = (v.1 - C.c) - (u.1 - C.c) := by abel
        rw [hsub, inner_sub_right, C.inner_facetOutwardNormal_eq_on_facet G_min hvE.2,
          C.inner_facetOutwardNormal_eq_on_facet G_min huE.2, sub_self]
      have hν_orth_nF : ⟪C.facetOutwardNormal F, ν⟫ = 0 := by
        dsimp [ν]
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
          C.norm_facetOutwardNormal F, one_pow, mul_one, sub_self]
      -- Find a vertex `w_out ∈ F.vertices` with `w_out.1 ∉ E`, then an edge in `F` with tangency
      -- point `p'₀ ∉ E`!
      have hex_w : ∃ w_out ∈ F.vertices, w_out.1 ∉ E := by
        by_contra hall_E
        push Not at hall_E
        have hsub_FE : F.carrier ⊆ E := by
          rw [F.carrier_eq_convexHull_vertices]
          refine convexHull_min ?_ (hE_exp.convex C.P_can.convex)
          rintro _ ⟨w, hw, rfl⟩
          exact hall_E w hw
        have hfinF : Module.finrank ℝ (vectorSpan ℝ F.carrier) = 2 := by
          have := F.finrank_add_one; omega
        have := (Submodule.finrank_mono (vectorSpan_mono ℝ hsub_FE)).trans hE_dim
        omega
      obtain ⟨w_out, hw_out, hw_notE⟩ := hex_w
      have hw_lt : ⟪C.facetOutwardNormal G_min, w_out.1 - C.c⟫ < C.facetSupportDist G_min := by
        refine lt_of_le_of_ne
          (C.inner_facetOutwardNormal_le_on_carrier G_min (F.subset_carrier ((F.mem_vertices_iff
              w_out).mp hw_out)))
          fun heq ↦ hw_notE ⟨(F.mem_vertices_iff w_out).mp hw_out, ?_⟩
        rw [(C.affineSpan_and_carrier_facet_eq G_min).2]
        exact ⟨F.subset_carrier ((F.mem_vertices_iff w_out).mp hw_out), heq⟩
      let ℓ_in : Euc 3 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Euc 3) (-C.facetOutwardNormal G_min)
      have hℓ_in_gt : ℓ_in w_out.1 > ℓ_in u.1 := by
        have hdiff : ℓ_in w_out.1 - ℓ_in u.1 =
            ⟪C.facetOutwardNormal G_min, u.1 - C.c⟫ -
              ⟪C.facetOutwardNormal G_min, w_out.1 - C.c⟫ := by
          change ⟪-C.facetOutwardNormal G_min, w_out.1⟫ -
            ⟪-C.facetOutwardNormal G_min, u.1⟫ = _
          rw [inner_neg_left, inner_neg_left]
          have h1 : ⟪C.facetOutwardNormal G_min, u.1⟫ - ⟪C.facetOutwardNormal G_min, w_out.1⟫ =
              ⟪C.facetOutwardNormal G_min, (u.1 - C.c) - (w_out.1 - C.c)⟫ := by
            rw [← inner_sub_right]; congr 1; abel
          rw [inner_sub_right (C.facetOutwardNormal G_min) (u.1 - C.c) (w_out.1 - C.c)] at h1
          linarith
        rw [C.inner_facetOutwardNormal_eq_on_facet G_min huE.2] at hdiff
        linarith
      -- Pivot UP from `u` to an adjacent `w_adj ∈ F` with `ℓ_in u.1 < ℓ_in w_adj.1`:
      obtain ⟨w_adj, hw_adj_F, hadj_uw, hℓ_uw⟩ := C.P_can.exists_adj_gt_of_lt F.isExposed huE.1 ℓ_in
        ⟨w_out, (F.mem_vertices_iff w_out).mp hw_out, hℓ_in_gt⟩
      obtain ⟨α₁, β₁, hα₁, hβ₁, hαβ₁, hp_alt_eq⟩ := C.tangencyPoint_mem_openSegment hseg hadj_uw
      set p_alt := C.tangencyPoint s(u, w_adj)
      have hp_alt_F : p_alt ∈ F.carrier := by
        rw [show p_alt = α₁ • u.1 + β₁ • w_adj.1 from hp_alt_eq.symm]
        exact F.convex huE.1 hw_adj_F hα₁.le hβ₁.le hαβ₁
      have hp_alt_lt : ⟪C.facetOutwardNormal G_min, p_alt - C.c⟫ < C.facetSupportDist G_min := by
        have hw_adj_lt : ⟪C.facetOutwardNormal G_min, w_adj.1 - C.c⟫ <
            C.facetSupportDist G_min := by
          have hdiff : ℓ_in w_adj.1 - ℓ_in u.1 =
              ⟪C.facetOutwardNormal G_min, u.1 - C.c⟫ -
                ⟪C.facetOutwardNormal G_min, w_adj.1 - C.c⟫ := by
            change ⟪-C.facetOutwardNormal G_min, w_adj.1⟫ -
              ⟪-C.facetOutwardNormal G_min, u.1⟫ = _
            rw [inner_neg_left, inner_neg_left]
            have h1 : ⟪C.facetOutwardNormal G_min, u.1⟫ - ⟪C.facetOutwardNormal G_min, w_adj.1⟫ =
                ⟪C.facetOutwardNormal G_min, (u.1 - C.c) - (w_adj.1 - C.c)⟫ := by
              rw [← inner_sub_right]; congr 1; abel
            rw [inner_sub_right (C.facetOutwardNormal G_min) (u.1 - C.c) (w_adj.1 - C.c)] at h1
            linarith
          rw [C.inner_facetOutwardNormal_eq_on_facet G_min huE.2] at hdiff
          linarith
        have hp_sub : p_alt - C.c = α₁ • (u.1 - C.c) + β₁ • (w_adj.1 - C.c) := by
          calc p_alt - C.c = (α₁ • u.1 + β₁ • w_adj.1) - (α₁ + β₁) • C.c := by
                rw [show p_alt = α₁ • u.1 + β₁ • w_adj.1 from hp_alt_eq.symm, hαβ₁, one_smul]
            _ = α₁ • (u.1 - C.c) + β₁ • (w_adj.1 - C.c) := by module
        rw [hp_sub, inner_add_right, inner_smul_right, inner_smul_right,
          C.inner_facetOutwardNormal_eq_on_facet G_min huE.2]
        have hm := mul_lt_mul_of_pos_left hw_adj_lt hβ₁
        have h1 : α₁ * C.facetSupportDist G_min + β₁ * C.facetSupportDist G_min =
            C.facetSupportDist G_min := by
          rw [← add_mul, hαβ₁, one_mul]
        linarith
      -- Orthogonal projection `c_F := C.c + d_F • n_F` of `C.c` onto `affineSpan F`:
      let c_F : Euc 3 := C.c + C.facetSupportDist F • C.facetOutwardNormal F
      have hc_F_aff : c_F ∈ affineSpan ℝ F.carrier := by
        rw [C.mem_affineSpan_facet_iff F]
        dsimp [c_F]
        rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq,
          C.norm_facetOutwardNormal F, one_pow, mul_one]
      have hpyth_F : ∀ z ∈ affineSpan ℝ F.carrier,
          ‖z - C.c‖ ^ 2 = C.facetSupportDist F ^ 2 + ‖z - c_F‖ ^ 2 := by
        intro z hz
        have hz_eq : ⟪C.facetOutwardNormal F, z - C.c⟫ = C.facetSupportDist F :=
          (C.mem_affineSpan_facet_iff F).mp hz
        have horth_z : ⟪C.facetOutwardNormal F, z - c_F⟫ = 0 := by
          have hsub : z - c_F = (z - C.c) - C.facetSupportDist F • C.facetOutwardNormal F := by
            dsimp [c_F]; abel
          rw [hsub, inner_sub_right, hz_eq, inner_smul_right, real_inner_self_eq_norm_sq,
            C.norm_facetOutwardNormal F, one_pow, mul_one, sub_self]
        have hsplit : z - C.c = C.facetSupportDist F • C.facetOutwardNormal F + (z - c_F) := by
          dsimp [c_F]; abel
        rw [hsplit, norm_add_sq_real, norm_smul, Real.norm_eq_abs,
          abs_of_pos (C.facetSupportDist_pos F), C.norm_facetOutwardNormal F, mul_one,
          real_inner_smul_left, horth_z, mul_zero, mul_zero, add_zero]
      -- Both `p_e - c_F` and `ν` lie in `(ℝ ∙ n_F)ᗮ ∩ (ℝ ∙ (v.1 - u.1))ᗮ`, which is 1-dimensional!
      have hpe_cf_orth_edge : ⟪p_e - c_F, v.1 - u.1⟫ = 0 := by
        have hsub : p_e - c_F = (p_e - C.c) - C.facetSupportDist F • C.facetOutwardNormal F := by
          dsimp [c_F]; abel
        have hnF_edge : ⟪C.facetOutwardNormal F, v.1 - u.1⟫ = 0 := by
          rw [show v.1 - u.1 = (v.1 - C.c) - (u.1 - C.c) by abel, inner_sub_right,
            C.inner_facetOutwardNormal_eq_on_facet F hvE.1,
            C.inner_facetOutwardNormal_eq_on_facet F huE.1, sub_self]
        rw [hsub, inner_sub_left, (C.tangency_on_edge_line_orth hadj).2,
          real_inner_smul_left, hnF_edge, mul_zero, sub_zero]
      have hν_ne : ν ≠ 0 := by
        intro h0
        have hin := hν_in_VF p_alt p_e (subset_affineSpan ℝ F.carrier hp_alt_F)
          (subset_affineSpan ℝ F.carrier hp_e_E.1)
        rw [h0, inner_zero_left, show p_alt - p_e = (p_alt - C.c) - (p_e - C.c) by abel,
          inner_sub_right, C.inner_facetOutwardNormal_eq_on_facet G_min hp_e_E.2] at hin
        linarith
      -- `p_e - c_F = s_ν • ν` by 2D orthogonal decomposition in `span {n_F, v.1 - u.1}`:
      have hpe_span_ν : ∃ s_ν : ℝ, p_e - c_F = s_ν • ν := by
        let W₂ := Submodule.span ℝ (Set.range ![C.facetOutwardNormal F, v.1 - u.1])
        have hli : LinearIndependent ℝ ![C.facetOutwardNormal F, v.1 - u.1] := by
          rw [Fintype.linearIndependent_iff]
          intro g hg i
          rw [Fin.sum_univ_two] at hg
          dsimp at hg
          have hnF_edge : ⟪C.facetOutwardNormal F, v.1 - u.1⟫ = 0 := by
            rw [show v.1 - u.1 = (v.1 - C.c) - (u.1 - C.c) by abel, inner_sub_right,
              C.inner_facetOutwardNormal_eq_on_facet F hvE.1,
              C.inner_facetOutwardNormal_eq_on_facet F huE.1, sub_self]
          have hg0 : g 0 = 0 := by
            have hin := congrArg (⟪C.facetOutwardNormal F, ·⟫) hg
            rw [inner_add_right, inner_smul_right, inner_smul_right, inner_zero_right,
              real_inner_self_eq_norm_sq, C.norm_facetOutwardNormal F, one_pow, mul_one,
              hnF_edge, mul_zero, add_zero] at hin
            exact hin
          fin_cases i
          · exact hg0
          · rw [hg0, zero_smul, zero_add] at hg
            have hed_ne : v.1 - u.1 ≠ 0 := sub_ne_zero.mpr (Subtype.val_injective.ne hadj.ne.symm)
            exact (smul_eq_zero.mp hg).resolve_right hed_ne
        have hfin_W₂ : Module.finrank ℝ W₂ = 2 :=
          (finrank_span_eq_card hli).trans (Fintype.card_fin 2)
        have hfin_orth : Module.finrank ℝ W₂ᗮ = 1 := by
          have hsum := W₂.finrank_add_finrank_orthogonal
          rw [hfin_W₂, finrank_euclideanSpace_fin] at hsum; omega
        have hν_mem : ν ∈ W₂ᗮ := by
          rw [Submodule.mem_orthogonal]
          intro z hz
          refine Submodule.span_induction (fun q hq ↦ ?_) (inner_zero_left _)
            (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
            (fun c a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hz
          obtain ⟨i, rfl⟩ := hq
          fin_cases i
          · exact hν_orth_nF
          · rw [real_inner_comm]; exact hν_orth_edge
        have hpe_mem : p_e - c_F ∈ W₂ᗮ := by
          have hpe_nF : ⟪C.facetOutwardNormal F, p_e - c_F⟫ = 0 := by
            have hsub2 : p_e - c_F =
                (p_e - C.c) - C.facetSupportDist F • C.facetOutwardNormal F := by
              dsimp [c_F]; abel
            rw [hsub2, inner_sub_right, C.inner_facetOutwardNormal_eq_on_facet F hp_e_E.1,
              inner_smul_right, real_inner_self_eq_norm_sq, C.norm_facetOutwardNormal F,
              one_pow, mul_one, sub_self]
          rw [Submodule.mem_orthogonal]
          intro z hz
          refine Submodule.span_induction (fun q hq ↦ ?_) (inner_zero_left _)
            (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
            (fun c a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hz
          obtain ⟨i, rfl⟩ := hq
          fin_cases i
          · exact hpe_nF
          · rw [real_inner_comm]; exact hpe_cf_orth_edge
        have hle_ν : (ℝ ∙ ν) ≤ W₂ᗮ := by
          rw [Submodule.span_singleton_le_iff_mem]
          exact hν_mem
        have hspan_ν : (ℝ ∙ ν) = W₂ᗮ :=
          Submodule.eq_of_le_of_finrank_eq hle_ν
            ((finrank_span_singleton hν_ne).trans hfin_orth.symm)
        rw [← hspan_ν] at hpe_mem
        obtain ⟨s_ν, hs_ν⟩ := Submodule.mem_span_singleton.mp hpe_mem
        exact ⟨s_ν, hs_ν.symm⟩
      obtain ⟨s_ν, hs_ν⟩ := hpe_span_ν
      -- Determine `0 ≤ s_ν` using `p_alt ∈ F` (`‖p_alt - C.c‖ = r_mid`, `⟪ν, p_alt - p_e⟫ < 0`):
      have hp_e_n : ‖p_e - C.c‖ = C.r_mid :=
        C.norm_tangencyPoint_sub_center (C.P_can.oneSkeleton.mem_edgeSet.mpr hadj)
      have hp_alt_n : ‖p_alt - C.c‖ = C.r_mid :=
        C.norm_tangencyPoint_sub_center (C.P_can.oneSkeleton.mem_edgeSet.mpr hadj_uw)
      have hν_alt_neg : ⟪ν, p_alt - p_e⟫ < 0 := by
        rw [hν_in_VF p_alt p_e (subset_affineSpan ℝ F.carrier hp_alt_F)
          (subset_affineSpan ℝ F.carrier hp_e_E.1),
          show p_alt - p_e = (p_alt - C.c) - (p_e - C.c) by abel,
          inner_sub_right, C.inner_facetOutwardNormal_eq_on_facet G_min hp_e_E.2]
        linarith
      have hs_ν_nonneg : 0 ≤ s_ν := by
        have h1 := hpyth_F p_e (subset_affineSpan ℝ F.carrier hp_e_E.1)
        have h2 := hpyth_F p_alt (subset_affineSpan ℝ F.carrier hp_alt_F)
        rw [hp_e_n] at h1
        rw [hp_alt_n] at h2
        have hsplit_alt : p_alt - c_F = (p_alt - p_e) + s_ν • ν := by rw [← hs_ν]; abel
        have hexp : ‖p_alt - c_F‖ ^ 2 =
            ‖p_alt - p_e‖ ^ 2 + 2 * s_ν * ⟪ν, p_alt - p_e⟫ + ‖p_e - c_F‖ ^ 2 := by
          rw [hsplit_alt, hs_ν, norm_add_sq_real, inner_smul_right, real_inner_comm (p_alt - p_e)]
          ring
        have hp_alt_ne_pe : 0 < ‖p_alt - p_e‖ ^ 2 := by
          refine sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq ↦ ?_))
          rw [heq, sub_self, inner_zero_right] at hν_alt_neg
          exact lt_irrefl 0 hν_alt_neg
        by_contra hneg
        push Not at hneg
        nlinarith
      -- Finally evaluate `‖y - C.c‖ ^ 2 ≥ ‖p_e - C.c‖ ^ 2 = C.r_mid ^ 2`, contradicting `hy_lt`!
      have hν_y_pos : 0 < ⟪ν, y - p_e⟫ := by
        rw [hν_in_VF y p_e hy_aff (subset_affineSpan ℝ F.carrier hp_e_E.1),
          show y - p_e = (y - C.c) - (p_e - C.c) by abel,
          inner_sub_right, C.inner_facetOutwardNormal_eq_on_facet G_min hp_e_E.2]
        have hy_gt := (Finset.mem_filter.mp hG_min_mem).2
        linarith
      have hsplit_y : y - c_F = (y - p_e) + s_ν • ν := by rw [← hs_ν]; abel
      have hy_cf_ge : ‖p_e - c_F‖ ^ 2 ≤ ‖y - c_F‖ ^ 2 := by
        rw [hsplit_y, hs_ν, norm_add_sq_real, inner_smul_right, real_inner_comm ν (y - p_e)]
        nlinarith [sq_nonneg ‖y - p_e‖]
      have hpy_y := hpyth_F y hy_aff
      have hpy_pe := hpyth_F p_e (subset_affineSpan ℝ F.carrier hp_e_E.1)
      rw [hp_e_n] at hpy_pe
      have hy_sq_lt : ‖y - C.c‖ ^ 2 < C.r_mid ^ 2 :=
        pow_lt_pow_left₀ hy_lt (norm_nonneg _) two_ne_zero
      linarith
  -- Step 2: Deduce `y ∉ G.carrier` for every `G ≠ F`, and `y ∈ intrinsicInterior ℝ F.carrier`!
  have havoid_G : ∀ y ∈ (affineSpan ℝ F.carrier : Set (Euc 3)) ∩ Metric.ball C.c C.r_mid,
      ∀ G : C.P_can.Facet, G ≠ F → y ∉ G.carrier := by
    rintro y ⟨hy_aff, hy_ball⟩ G hGF hyG
    have hyF : y ∈ F.carrier := hball_sub_F ⟨hy_aff, hy_ball⟩
    have hy_lt : dist y C.c < C.r_mid := Metric.mem_ball.mp hy_ball
    set E := F.carrier ∩ G.carrier
    have hE_exp : IsExposed ℝ C.P_can.carrier E := F.isExposed.inter G.isExposed
    have hE_dim : Module.finrank ℝ (vectorSpan ℝ E) ≤ 1 := by
      by_contra hgt; push Not at hgt
      have hfinF : Module.finrank ℝ (vectorSpan ℝ F.carrier) = 2 := by
        have := F.finrank_add_one; omega
      have hfinG : Module.finrank ℝ (vectorSpan ℝ G.carrier) = 2 := by
        have := G.finrank_add_one; omega
      have hfinE : Module.finrank ℝ (vectorSpan ℝ E) = 2 :=
        le_antisymm (hfinF ▸ Submodule.finrank_mono (vectorSpan_mono ℝ Set.inter_subset_left)) hgt
      have hdirF : (affineSpan ℝ E).direction = (affineSpan ℝ F.carrier).direction := by
        rw [direction_affineSpan, direction_affineSpan]
        exact Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ Set.inter_subset_left)
          (hfinE.trans hfinF.symm)
      have hdirG : (affineSpan ℝ E).direction = (affineSpan ℝ G.carrier).direction := by
        rw [direction_affineSpan, direction_affineSpan]
        exact Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ Set.inter_subset_right)
          (hfinE.trans hfinG.symm)
      have haffF : affineSpan ℝ E = affineSpan ℝ F.carrier :=
        affineSubspace_eq_of_direction_eq hdirF
          ⟨y, subset_affineSpan ℝ E ⟨hyF, hyG⟩, hy_aff⟩
      have haffG : affineSpan ℝ E = affineSpan ℝ G.carrier :=
        affineSubspace_eq_of_direction_eq hdirG
          ⟨y, subset_affineSpan ℝ E ⟨hyF, hyG⟩, subset_affineSpan ℝ G.carrier hyG⟩
      apply hGF
      ext z
      rw [isExposed_eq_carrier_inter_affineSpan C.P_can G.isExposed G.nonempty,
        isExposed_eq_carrier_inter_affineSpan C.P_can F.isExposed F.nonempty, ← haffG, haffF]
    have hyE : y ∈ E := ⟨hyF, hyG⟩
    rcases exposed_dim_le_one_cases C.P_can hE_exp hE_dim with hemp | ⟨u, hu_eq⟩ | ⟨u, v, hadj,
        huv_eq⟩
    · rw [hemp] at hyE; exact hyE
    · rw [hu_eq, Set.mem_singleton_iff] at hyE
      subst hyE
      exact lt_irrefl _ (hy_lt.trans (C.r_mid_lt_dist_vertex_center u))
    · rw [huv_eq] at hyE
      have hy_line : y ∈ affineSpan ℝ ({u.1, v.1} : Set (Euc 3)) := by
        rw [← convexHull_pair] at hyE
        exact convexHull_subset_affineSpan ({u.1, v.1} : Set (Euc 3)) hyE
      exact not_le_of_gt hy_lt (C.r_mid_le_dist_center_of_mem_edge_line hadj hy_line)
  have hball_sub_int :
      (affineSpan ℝ F.carrier : Set (Euc 3)) ∩ Metric.ball C.c C.r_mid ⊆
        intrinsicInterior ℝ F.carrier := by
    rintro y ⟨hy_aff, hy_ball⟩
    rw [mem_intrinsicInterior]
    refine ⟨⟨y, hy_aff⟩, ?_, rfl⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨C.r_mid - dist y C.c, sub_pos.mpr (Metric.mem_ball.mp hy_ball), ?_⟩
    intro z hz
    have hz_ball : (z : Euc 3) ∈ Metric.ball C.c C.r_mid := by
      rw [Metric.mem_ball]
      have hdz : dist (z : Euc 3) y < C.r_mid - dist y C.c := hz
      linarith [dist_triangle (z : Euc 3) y C.c]
    exact hball_sub_F ⟨z.2, hz_ball⟩
  -- Step 3: Closure of the positive-radius disk `affineSpan F ∩ ball c r_mid` covers `closedBall`!
  have hclosed_sub :
      (affineSpan ℝ F.carrier : Set (Euc 3)) ∩ Metric.closedBall C.c C.r_mid ⊆ F.carrier := by
    rintro y ⟨hy_aff, hy_cb⟩
    have hd_lt := (C.facetSupportDist_lt_r_mid hseg F).1
    let c_F : Euc 3 := C.c + C.facetSupportDist F • C.facetOutwardNormal F
    have hc_F_aff : c_F ∈ affineSpan ℝ F.carrier := by
      rw [C.mem_affineSpan_facet_iff F]
      dsimp [c_F]
      rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq,
        C.norm_facetOutwardNormal F, one_pow, mul_one]
    have hc_F_ball : c_F ∈ Metric.ball C.c C.r_mid := by
      rw [Metric.mem_ball, dist_eq_norm, show c_F - C.c =
        C.facetSupportDist F • C.facetOutwardNormal F by dsimp [c_F]; abel,
        norm_smul, Real.norm_eq_abs, abs_of_pos (C.facetSupportDist_pos F),
        C.norm_facetOutwardNormal F, mul_one]
      exact hd_lt
    -- Approximate `y` by `y_k := (1 - (k + 2 : ℝ)⁻¹) • y + (k + 2 : ℝ)⁻¹ • c_F` in `F.carrier`:
    let y_seq (k : ℕ) : Euc 3 := (1 - ((k : ℝ) + 2)⁻¹) • y + ((k : ℝ) + 2)⁻¹ • c_F
    have hy_seq_F : ∀ k : ℕ, y_seq k ∈ F.carrier := fun k ↦ by
      set t : ℝ := ((k : ℝ) + 2)⁻¹
      have ht_pos : 0 < t := by positivity
      have ht_lt1 : t < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      have haff_k : y_seq k ∈ affineSpan ℝ F.carrier := by
        have hlm : AffineMap.lineMap y c_F t = y_seq k := by
          rw [AffineMap.lineMap_apply_module]
        rw [← hlm]
        exact AffineMap.lineMap_mem t hy_aff hc_F_aff
      have hball_k : y_seq k ∈ Metric.ball C.c C.r_mid := by
        rw [Metric.mem_ball, dist_eq_norm]
        have hsplit : y_seq k - C.c = (1 - t) • (y - C.c) + t • (c_F - C.c) := by
          dsimp [y_seq, t]; module
        calc ‖y_seq k - C.c‖
            ≤ ‖(1 - t) • (y - C.c)‖ + ‖t • (c_F - C.c)‖ := hsplit ▸ norm_add_le _ _
          _ = (1 - t) * ‖y - C.c‖ + t * ‖c_F - C.c‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_pos (sub_pos.mpr ht_lt1), abs_of_pos ht_pos]
          _ < (1 - t) * C.r_mid + t * C.r_mid := by
              have hy_le : ‖y - C.c‖ ≤ C.r_mid := by
                simpa [Metric.mem_closedBall, dist_eq_norm] using hy_cb
              have hcf_lt : ‖c_F - C.c‖ < C.r_mid := by
                simpa [Metric.mem_ball, dist_eq_norm] using hc_F_ball
              nlinarith
          _ = C.r_mid := by ring
      exact hball_sub_F ⟨haff_k, hball_k⟩
    have htend : Tendsto y_seq atTop (𝓝 y) := by
      have ht0 : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 2)⁻¹ : ℝ)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun k : ℕ ↦ ((1 : ℝ) - ((k : ℝ) + 2)⁻¹) • y + ((k : ℝ) + 2)⁻¹ • c_F)
          atTop (𝓝 (((1 : ℝ) - 0) • y + (0 : ℝ) • c_F)) :=
        ((tendsto_const_nhds.sub ht0).smul_const y).add (ht0.smul_const c_F)
      simpa [y_seq] using h1
    exact F.isClosed.mem_of_tendsto htend (Eventually.of_forall hy_seq_F)
  exact ⟨hball_sub_int, havoid_G, hclosed_sub⟩

/-- **Pairwise Disjointness of Open Dual Facet Caps (`L1113, L1161–1162`)**: for every `x` in
`dualFacetOpenCap C F`, the radial segment `(C.c, x)` exits `C.P_can` inside
`intrinsicInterior ℝ F.carrier`, so `{dualFacetOpenCap C F}_F` are pairwise disjoint. -/
theorem dualFacetOpenCap_pairwiseDisjoint (hseg : C.HasEdgeSegmentTangency) :
    (∀ (F : C.P_can.Facet) (x : RoundSphere 2 C.c C.r_mid), x ∈ C.dualFacetOpenCap F →
      let t := C.facetSupportDist F / ⟪C.facetOutwardNormal F, x.coeEuc - C.c⟫
      let y := C.c + t • (x.coeEuc - C.c)
      t ∈ Set.Ioo (0 : ℝ) 1 ∧ y ∈ intrinsicInterior ℝ F.carrier ∧
        ∀ G : C.P_can.Facet, G ≠ F → y ∉ G.carrier) ∧
    Pairwise fun F₁ F₂ : C.P_can.Facet ↦
      Disjoint (C.dualFacetOpenCap F₁) (C.dualFacetOpenCap F₂) := by
  have hray : ∀ (F : C.P_can.Facet) (x : RoundSphere 2 C.c C.r_mid), x ∈ C.dualFacetOpenCap F →
      let t := C.facetSupportDist F / ⟪C.facetOutwardNormal F, x.coeEuc - C.c⟫
      let y := C.c + t • (x.coeEuc - C.c)
      t ∈ Set.Ioo (0 : ℝ) 1 ∧ y ∈ intrinsicInterior ℝ F.carrier ∧
        ∀ G : C.P_can.Facet, G ≠ F → y ∉ G.carrier := by
    intro F x hx
    have hd_pos := C.facetSupportDist_pos F
    have hin_gt : C.facetSupportDist F < ⟪C.facetOutwardNormal F, x.coeEuc - C.c⟫ := hx
    have hin_pos : 0 < ⟪C.facetOutwardNormal F, x.coeEuc - C.c⟫ := hd_pos.trans hin_gt
    set t := C.facetSupportDist F / ⟪C.facetOutwardNormal F, x.coeEuc - C.c⟫
    have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos hd_pos hin_pos, (div_lt_one hin_pos).mpr hin_gt⟩
    set y := C.c + t • (x.coeEuc - C.c)
    have hy_aff : y ∈ affineSpan ℝ F.carrier := by
      rw [← SetLike.mem_coe, (C.affineSpan_and_carrier_facet_eq F).1]
      change ⟪C.facetOutwardNormal F, y - C.c⟫ = C.facetSupportDist F
      simp only [y, add_sub_cancel_left, inner_smul_right]
      exact div_mul_cancel₀ _ hin_pos.ne'
    have hx_norm : ‖x.coeEuc - C.c‖ = C.r_mid := x.norm_val_sub_center
    have hy_ball : y ∈ Metric.ball C.c C.r_mid := by
      rw [Metric.mem_ball, dist_eq_norm, show y - C.c = t • (x.coeEuc - C.c) by simp [y],
        norm_smul, Real.norm_eq_abs, abs_of_pos ht_Ioo.1, hx_norm]
      exact mul_lt_of_lt_one_left C.r_mid_pos ht_Ioo.2
    obtain ⟨hint, havoid, _⟩ := C.facetPlane_inter_ball_subset_intrinsicInterior hseg F
    exact ⟨ht_Ioo, hint ⟨hy_aff, hy_ball⟩, havoid y ⟨hy_aff, hy_ball⟩⟩
  refine ⟨hray, fun F₁ F₂ hne ↦ Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩
  obtain ⟨ht₁, hy₁_int, havoid₁⟩ := hray F₁ x hx₁
  obtain ⟨ht₂, hy₂_int, _⟩ := hray F₂ x hx₂
  set t₁ := C.facetSupportDist F₁ / ⟪C.facetOutwardNormal F₁, x.coeEuc - C.c⟫
  set t₂ := C.facetSupportDist F₂ / ⟪C.facetOutwardNormal F₂, x.coeEuc - C.c⟫
  set y₁ := C.c + t₁ • (x.coeEuc - C.c)
  set y₂ := C.c + t₂ • (x.coeEuc - C.c)
  have hy₁_fr : y₁ ∈ frontier C.P_can.carrier :=
      F₁.subset_frontier (intrinsicInterior_subset hy₁_int)
  have hy₂_fr : y₂ ∈ frontier C.P_can.carrier :=
      F₂.subset_frontier (intrinsicInterior_subset hy₂_int)
  have hx_norm : ‖x.coeEuc - C.c‖ = C.r_mid := x.norm_val_sub_center
  have hproj_eq : radialProj C.c C.r_mid y₁ = radialProj C.c C.r_mid y₂ := by
    simp only [radialProj, y₁, y₂, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht₁.1, abs_of_pos ht₂.1, hx_norm, smul_smul]
    have h1 : C.r_mid / (t₁ * C.r_mid) * t₁ = 1 := by field_simp [C.r_mid_pos.ne', ht₁.1.ne']
    have h2 : C.r_mid / (t₂ * C.r_mid) * t₂ = 1 := by field_simp [C.r_mid_pos.ne', ht₂.1.ne']
    rw [h1, h2]
  have hy_eq : y₁ = y₂ :=
    radialProj_injOn_frontier C.P_can C.c_mem_interior C.r_mid_pos hy₁_fr hy₂_fr hproj_eq
  exact havoid₁ F₂ hne.symm (hy_eq ▸ intrinsicInterior_subset hy₂_int)

/-- **Vertex-Star Cap Covering (`L1114, L1164–1167`)**: the vertex-star caps
`vertexStarCap C v` cover `RoundSphere 2 C.c C.r_mid` (`⋃ v, C.vertexStarCap v = Set.univ`). -/
theorem vertexStarCap_iUnion_eq_univ :
    (⋃ v : C.P_can.Vertex, C.vertexStarCap v) = Set.univ := by
  ext z
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  let y_sub := (radialBoundaryHomeomorph C.P_can C.c_mem_interior C.r_mid_pos).symm z.toSphere
  set y : Euc 3 := y_sub.1
  have hy_fr : y ∈ frontier C.P_can.carrier := y_sub.2
  have hz_norm : ‖z.coeEuc - C.c‖ = C.r_mid := z.norm_val_sub_center
  have hzc : z.coeEuc - C.c ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hz_norm; exact C.r_mid_pos.ne' hz_norm.symm
  set g := gauge (polytopeGaugeSet C.P_can C.c) (z.coeEuc - C.c)
  have hg_pos : 0 < g := gauge_polytopeGaugeSet_pos C.P_can C.c_mem_interior hzc
  have hy_sub_c : y - C.c = g⁻¹ • (z.coeEuc - C.c) :=
    add_sub_cancel_left C.c _
  rw [C.P_can.frontier_eq_biUnion_facets] at hy_fr
  obtain ⟨F, hF_mem, hyF⟩ := Set.mem_iUnion₂.mp hy_fr
  by_cases hg_ge1 : 1 ≤ g
  · -- `‖y - C.c‖ = g⁻¹ * r_mid ≤ r_mid`, so `z ∈ dualFacetClosedCap C F`!
    obtain ⟨v, hvF⟩ := F.vertices_nonempty
    refine ⟨v, Or.inr (Set.mem_iUnion₂.mpr ⟨F, Finset.mem_filter.mpr ⟨hF_mem, hvF⟩, ?_⟩)⟩
    have hy_eq : C.facetSupportDist F = ⟪C.facetOutwardNormal F, y - C.c⟫ :=
      (C.inner_facetOutwardNormal_eq_on_facet F hyF).symm
    rw [hy_sub_c, inner_smul_right] at hy_eq
    have hin_eq : ⟪C.facetOutwardNormal F, z.coeEuc - C.c⟫ = g * C.facetSupportDist F := by
      rw [hy_eq, ← mul_assoc, mul_inv_cancel₀ hg_pos.ne', one_mul]
    show C.facetSupportDist F ≤ ⟪C.facetOutwardNormal F, z.coeEuc - C.c⟫
    rw [hin_eq]
    nlinarith [C.facetSupportDist_pos F]
  · -- `g < 1`, so `g⁻¹ > 1` and convex decomposition of `y ∈ F.carrier` places `z ∈ C_u`!
    push Not at hg_ge1
    have hginv_gt1 : 1 < g⁻¹ := one_lt_inv₀ hg_pos |>.mpr hg_ge1
    have hy_hull : y ∈ convexHull ℝ ((Subtype.val : C.P_can.Vertex → Euc 3) ''
        (F.vertices : Set C.P_can.Vertex)) := F.carrier_eq_convexHull_vertices ▸ hyF
    rw [convexHull_eq] at hy_hull
    obtain ⟨ι, t, w₀, p₀, hw₀_nn, hw₀_sum, hp₀_mem, hy_cm⟩ := hy_hull
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw₀_sum] at hy_cm
    have hin_sum : ∑ i ∈ t, w₀ i * ⟪z.coeEuc - C.c, p₀ i - C.c⟫ = g⁻¹ * C.r_mid ^ 2 := by
      have hy_c : y - C.c = ∑ i ∈ t, w₀ i • (p₀ i - C.c) := by
        calc y - C.c = (∑ i ∈ t, w₀ i • p₀ i) - (∑ i ∈ t, w₀ i) • C.c := by
              rw [hy_cm, hw₀_sum, one_smul]
          _ = ∑ i ∈ t, w₀ i • (p₀ i - C.c) := by
              rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
      calc ∑ i ∈ t, w₀ i * ⟪z.coeEuc - C.c, p₀ i - C.c⟫
          = ⟪z.coeEuc - C.c, ∑ i ∈ t, w₀ i • (p₀ i - C.c)⟫ := by
              rw [inner_sum]
              exact Finset.sum_congr rfl fun i _ ↦ (inner_smul_right _ _ _).symm
        _ = ⟪z.coeEuc - C.c, g⁻¹ • (z.coeEuc - C.c)⟫ := by rw [← hy_c, hy_sub_c]
        _ = g⁻¹ * C.r_mid ^ 2 := by rw [inner_smul_right, real_inner_self_eq_norm_sq, hz_norm]
    have hex_i : ∃ i ∈ t, C.r_mid ^ 2 ≤ ⟪z.coeEuc - C.c, p₀ i - C.c⟫ := by
      by_contra hlt_all
      push Not at hlt_all
      have hsum_le : ∑ i ∈ t, w₀ i * ⟪z.coeEuc - C.c, p₀ i - C.c⟫ ≤
          ∑ i ∈ t, w₀ i * C.r_mid ^ 2 :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hlt_all i hi).le (hw₀_nn i hi)
      rw [← Finset.sum_mul, hw₀_sum, one_mul, hin_sum] at hsum_le
      have hr2_pos : 0 < C.r_mid ^ 2 := sq_pos_of_pos C.r_mid_pos
      nlinarith
    obtain ⟨i, hi_t, hi_ge⟩ := hex_i
    obtain ⟨u, _, hu_eq⟩ := hp₀_mem i hi_t
    refine ⟨u, Or.inl ?_⟩
    show C.r_mid ^ 2 ≤ ⟪z.coeEuc - C.c, u.1 - C.c⟫
    rwa [hu_eq]

/-- **At Most Two Closed Primal Caps Meet Any Sphere Point**: under `HasEdgeSegmentTangency`, no
point `z : RoundSphere 2 C.c C.r_mid` belongs to `3` distinct closed primal vertex caps, and if
`z` belongs to `2` distinct closed primal caps `u₁ ≠ u₂`, then `z.coeEuc = C.tangencyPoint s(u₁, w)`
for some edge `u₁ ~ w` (in fact `w = u₂`). -/
theorem closedPrimalCap_card_le_two (hseg : C.HasEdgeSegmentTangency)
    (z : RoundSphere 2 C.c C.r_mid) :
    ((Finset.univ : Finset C.P_can.Vertex).filter (fun v ↦ z ∈ C.primalVertexClosedCap v)).card ≤
        2 ∧
    (∀ {u₁ u₂ : C.P_can.Vertex}, u₁ ≠ u₂ →
      z ∈ C.primalVertexClosedCap u₁ → z ∈ C.primalVertexClosedCap u₂ →
      C.P_can.oneSkeleton.Adj u₁ u₂ ∧ z.coeEuc = C.tangencyPoint s(u₁, u₂)) := by
  have hz_norm : ‖z.coeEuc - C.c‖ = C.r_mid := z.norm_val_sub_center
  -- Helper: if `z ∈ primalVertexOpenCap u₀`, then `z ∉ primalVertexClosedCap v` for every `v ≠ u₀`:
  have hopen_excl : ∀ {u₀ v : C.P_can.Vertex}, u₀ ≠ v →
      z ∈ C.primalVertexOpenCap u₀ → z ∉ C.primalVertexClosedCap v := by
    intro u₀ v huv hzu₀ hzv
    have hin_u₀ : C.r_mid ^ 2 < ⟪z.coeEuc - C.c, u₀.1 - C.c⟫ := hzu₀
    have hin_v : C.r_mid ^ 2 ≤ ⟪z.coeEuc - C.c, v.1 - C.c⟫ := hzv
    have hv_gt : C.r_mid < ‖v.1 - C.c‖ := by
        simpa [dist_eq_norm] using C.r_mid_lt_dist_vertex_center v
    have hv_pos : 0 < ‖v.1 - C.c‖ := C.r_mid_pos.trans hv_gt
    let x_z : Euc 3 := C.r_mid⁻¹ • (z.coeEuc - C.c)
    let x_v : Euc 3 := ‖v.1 - C.c‖⁻¹ • (v.1 - C.c)
    have hxz_n : ‖x_z‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos C.r_mid_pos, hz_norm,
        inv_mul_cancel₀ C.r_mid_pos.ne']
    have hxv_n : ‖x_v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
    have hxzv_pos : 0 < ⟪x_z, x_v⟫ := by
      dsimp [x_z, x_v]
      rw [real_inner_smul_left, inner_smul_right]
      exact mul_pos (inv_pos.mpr C.r_mid_pos)
        (mul_pos (inv_pos.mpr hv_pos) ((sq_pos_of_pos C.r_mid_pos).trans_le hin_v))
    -- Perturb `x_z` slightly toward `x_v` on the unit sphere:
    let q_fn (t : ℝ) : Euc 3 := (1 - t) • x_z + t • x_v
    have hq_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < ‖q_fn t‖ ∧ ‖q_fn t‖ ≤ 1 := by
      intro t ⟨ht0, ht1⟩
      have h1t : 0 < 1 - t := sub_pos.mpr ht1
      have hsq_pos : 0 < ‖q_fn t‖ ^ 2 := by
        dsimp only [q_fn]
        have hn1 : ‖(1 - t) • x_z‖ = 1 - t := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1t, hxz_n, mul_one]
        have hn2 : ‖t • x_v‖ = t := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hxv_n, mul_one]
        rw [norm_add_sq_real, hn1, hn2, real_inner_smul_left, inner_smul_right]
        nlinarith [mul_pos (mul_pos h1t ht0) hxzv_pos]
      have hle1 : ‖q_fn t‖ ≤ 1 := by
        have hn1 : ‖(1 - t) • x_z‖ = 1 - t := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1t, hxz_n, mul_one]
        have hn2 : ‖t • x_v‖ = t := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hxv_n, mul_one]
        calc ‖(1 - t) • x_z + t • x_v‖ ≤ ‖(1 - t) • x_z‖ + ‖t • x_v‖ := norm_add_le _ _
          _ = (1 - t) + t := by rw [hn1, hn2]
          _ = 1 := sub_add_cancel 1 t
      exact ⟨(sq_pos_iff.mp hsq_pos |> norm_pos_iff.mpr ∘ norm_ne_zero_iff.mp), hle1⟩
    let z_fn (t : ℝ) : Euc 3 := C.c + (C.r_mid / ‖q_fn t‖) • q_fn t
    have hcont_u₀ : ContinuousAt (fun t : ℝ ↦ ⟪z_fn t - C.c, u₀.1 - C.c⟫) 0 := by
      have hq0 : ‖q_fn 0‖ ≠ 0 := by simp [q_fn, hxz_n]
      have hq_cont : Continuous q_fn :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hz_cont : ContinuousAt (fun t : ℝ ↦ z_fn t - C.c) 0 := by
        have hsub_eq : (fun t : ℝ ↦ z_fn t - C.c) = fun t ↦ (C.r_mid / ‖q_fn t‖) • q_fn t :=
          funext fun _ ↦ add_sub_cancel_left C.c _
        rw [hsub_eq]
        exact ((continuousAt_const.div hq_cont.norm.continuousAt hq0).smul hq_cont.continuousAt)
      exact hz_cont.inner continuousAt_const
    have hz0_val : ⟪z_fn 0 - C.c, u₀.1 - C.c⟫ = ⟪z.coeEuc - C.c, u₀.1 - C.c⟫ := by
      have h0 : z_fn 0 - C.c = z.coeEuc - C.c := by
        simp [z_fn, q_fn, x_z, hxz_n, smul_inv_smul₀ C.r_mid_pos.ne']
      rw [h0]
    have hin0 : C.r_mid ^ 2 < ⟪z_fn 0 - C.c, u₀.1 - C.c⟫ := by rwa [hz0_val]
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), C.r_mid ^ 2 < ⟪z_fn t - C.c, u₀.1 - C.c⟫ :=
      hcont_u₀.eventually (Ioi_mem_nhds hin0)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hev
    set t₀ : ℝ := min (1 / 2) (δ / 2)
    have ht₀_Ioo : t₀ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩
    have hd_t₀ : dist t₀ 0 < δ := by
      rw [Real.dist_0_eq_abs, abs_of_pos ht₀_Ioo.1]
      linarith [min_le_right (1 / 2) (δ / 2)]
    have ht₀_u₀ : C.r_mid ^ 2 < ⟪z_fn t₀ - C.c, u₀.1 - C.c⟫ := hδ_ball hd_t₀
    obtain ⟨hq_p, hq_le1⟩ := hq_pos t₀ ht₀_Ioo
    let z_t : RoundSphere 2 C.c C.r_mid := RoundSphere.ofSphere ⟨z_fn t₀, by
      rw [Metric.mem_sphere, dist_eq_norm, show z_fn t₀ - C.c = (C.r_mid / ‖q_fn t₀‖) • q_fn t₀ from
        add_sub_cancel_left C.c _, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos C.r_mid_pos hq_p), div_mul_cancel₀ _ hq_p.ne']⟩
    have hzt_u₀ : z_t ∈ C.primalVertexOpenCap u₀ := ht₀_u₀
    have hzt_v : z_t ∈ C.primalVertexOpenCap v := by
      show C.r_mid ^ 2 < ⟪z_fn t₀ - C.c, v.1 - C.c⟫
      have hsub : z_fn t₀ - C.c = (C.r_mid / ‖q_fn t₀‖) • ((1 - t₀) • x_z + t₀ • x_v) :=
        add_sub_cancel_left C.c _
      have hxz_v : ⟪(1 - t₀) • x_z, v.1 - C.c⟫ =
          (1 - t₀) * (C.r_mid⁻¹ * ⟪z.coeEuc - C.c, v.1 - C.c⟫) := by
        rw [real_inner_smul_left]; dsimp [x_z]; rw [real_inner_smul_left]
      have hxv_v : ⟪t₀ • x_v, v.1 - C.c⟫ = t₀ * ‖v.1 - C.c‖ := by
        rw [real_inner_smul_left]; dsimp [x_v]
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp [hv_pos.ne']
      rw [hsub, real_inner_smul_left, inner_add_left, hxz_v, hxv_v]
      have h1 : C.r_mid ≤ C.r_mid⁻¹ * ⟪z.coeEuc - C.c, v.1 - C.c⟫ := by
        have := mul_le_mul_of_nonneg_left hin_v (inv_pos.mpr C.r_mid_pos).le
        rwa [sq, inv_mul_cancel_left₀ C.r_mid_pos.ne'] at this
      have hnum_gt : C.r_mid <
          (1 - t₀) * (C.r_mid⁻¹ * ⟪z.coeEuc - C.c, v.1 - C.c⟫) + t₀ * ‖v.1 - C.c‖ := by
        nlinarith [ht₀_Ioo.1, ht₀_Ioo.2, hv_gt]
      have hge_r : C.r_mid ≤ C.r_mid / ‖q_fn t₀‖ := by
        have h := div_le_div_of_nonneg_left C.r_mid_pos.le hq_p hq_le1
        rwa [div_one] at h
      calc C.r_mid ^ 2 = C.r_mid * C.r_mid := sq _
        _ < C.r_mid * ((1 - t₀) * (C.r_mid⁻¹ * ⟪z.coeEuc - C.c, v.1 - C.c⟫) +
              t₀ * ‖v.1 - C.c‖) := mul_lt_mul_of_pos_left hnum_gt C.r_mid_pos
        _ ≤ (C.r_mid / ‖q_fn t₀‖) *
              ((1 - t₀) * (C.r_mid⁻¹ * ⟪z.coeEuc - C.c, v.1 - C.c⟫) + t₀ * ‖v.1 - C.c‖) :=
            mul_le_mul_of_nonneg_right hge_r (C.r_mid_pos.trans hnum_gt).le
    exact Set.disjoint_left.mp (C.primalVertexOpenCap_pairwiseDisjoint hseg huv) hzt_u₀ hzt_v
  -- Now prove the pair characterization when `u₁ ≠ u₂` both contain `z`:
  have hpair : ∀ {u₁ u₂ : C.P_can.Vertex}, u₁ ≠ u₂ →
      z ∈ C.primalVertexClosedCap u₁ → z ∈ C.primalVertexClosedCap u₂ →
      C.P_can.oneSkeleton.Adj u₁ u₂ ∧ z.coeEuc = C.tangencyPoint s(u₁, u₂) := by
    intro u₁ u₂ hu12 hz1 hz2
    -- Every vertex `w` must satisfy `⟪z.coeEuc - C.c, w.1 - C.c⟫ ≤ C.r_mid ^ 2`!
    have hall_le : ∀ w : C.P_can.Vertex, ⟪z.coeEuc - C.c, w.1 - C.c⟫ ≤ C.r_mid ^ 2 := by
      intro w
      by_contra hgt
      push Not at hgt
      by_cases hwu1 : w = u₁
      · subst hwu1; exact hopen_excl hu12 hgt hz2
      · exact hopen_excl hwu1 hgt hz1
    have heq1 : ⟪z.coeEuc - C.c, u₁.1 - C.c⟫ = C.r_mid ^ 2 := le_antisymm (hall_le u₁) hz1
    have heq2 : ⟪z.coeEuc - C.c, u₂.1 - C.c⟫ = C.r_mid ^ 2 := le_antisymm (hall_le u₂) hz2
    let ℓ : Euc 3 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Euc 3) (z.coeEuc - C.c)
    have hℓ_sub : ∀ y : Euc 3, ℓ y - ℓ C.c = ⟪z.coeEuc - C.c, y - C.c⟫ := fun y ↦ by
      change ⟪z.coeEuc - C.c, y⟫ - ⟪z.coeEuc - C.c, C.c⟫ = _
      rw [← inner_sub_right]
    have hℓ_le_P : ∀ y ∈ C.P_can.carrier, ℓ y ≤ ℓ u₁.1 := by
      rw [C.P_can.carrier_eq_convexHull_vertices]
      change convexHull ℝ C.P_can.vertices ⊆ {y | ℓ y ≤ ℓ u₁.1}
      refine convexHull_min (fun x hx ↦ ?_) ?_
      · show ℓ x ≤ ℓ u₁.1
        have hw := hall_le ⟨x, hx⟩
        linarith [hℓ_sub x, hℓ_sub u₁.1]
      · intro x₁ hx₁ x₂ hx₂ a b ha hb hab
        show ℓ (a • x₁ + b • x₂) ≤ ℓ u₁.1
        have h1 : ℓ x₁ ≤ ℓ u₁.1 := hx₁
        have h2 : ℓ x₂ ≤ ℓ u₁.1 := hx₂
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        calc a * ℓ x₁ + b * ℓ x₂
            ≤ a * ℓ u₁.1 + b * ℓ u₁.1 :=
              add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
          _ = (a + b) * ℓ u₁.1 := by ring
          _ = ℓ u₁.1 := by rw [hab, one_mul]
    let G_max : Set (Euc 3) := {y ∈ C.P_can.carrier | ∀ x ∈ C.P_can.carrier, ℓ x ≤ ℓ y}
    have hG_exp : IsExposed ℝ C.P_can.carrier G_max := fun _ ↦ ⟨ℓ, rfl⟩
    have hu₁_G : u₁.1 ∈ G_max := ⟨u₁.2.1, hℓ_le_P⟩
    have hu₂_G : u₂.1 ∈ G_max :=
      ⟨u₂.2.1, fun x hx ↦ (hℓ_le_P x hx).trans (by linarith [hℓ_sub u₁.1, hℓ_sub u₂.1])⟩
    -- Every edge `u₁ ~ w` in `G_max` has `C.tangencyPoint s(u₁, w) = z.coeEuc`!
    have hedge_eq_z : ∀ w : C.P_can.Vertex, w.1 ∈ G_max → C.P_can.oneSkeleton.Adj u₁ w →
        C.tangencyPoint s(u₁, w) = z.coeEuc := by
      intro w hw_G hadj
      obtain ⟨a, b, ha, hb, hab, hp_eq⟩ := C.tangencyPoint_mem_openSegment hseg hadj
      have hw_eq : ⟪z.coeEuc - C.c, w.1 - C.c⟫ = C.r_mid ^ 2 := by
        have hge : ℓ u₁.1 ≤ ℓ w.1 := hw_G.2 u₁.1 u₁.2.1
        have hle := hℓ_le_P w.1 hw_G.1
        linarith [hℓ_sub u₁.1, hℓ_sub w.1]
      have hp_in : ⟪z.coeEuc - C.c, C.tangencyPoint s(u₁, w) - C.c⟫ = C.r_mid ^ 2 := by
        have hsub : C.tangencyPoint s(u₁, w) - C.c = a • (u₁.1 - C.c) + b • (w.1 - C.c) := by
          calc C.tangencyPoint s(u₁, w) - C.c
              = (a • u₁.1 + b • w.1) - (a + b) • C.c := by rw [← hp_eq, hab, one_smul]
            _ = a • (u₁.1 - C.c) + b • (w.1 - C.c) := by module
        rw [hsub, inner_add_right, inner_smul_right, inner_smul_right, heq1, hw_eq]
        calc a * C.r_mid ^ 2 + b * C.r_mid ^ 2 = (a + b) * C.r_mid ^ 2 := by ring
          _ = C.r_mid ^ 2 := by rw [hab, one_mul]
      have hp_norm : ‖C.tangencyPoint s(u₁, w) - C.c‖ = C.r_mid :=
        C.norm_tangencyPoint_sub_center (C.P_can.oneSkeleton.mem_edgeSet.mpr hadj)
      have hdiff_sq : ‖C.tangencyPoint s(u₁, w) - z.coeEuc‖ ^ 2 = 0 := by
        rw [show C.tangencyPoint s(u₁, w) - z.coeEuc =
          (C.tangencyPoint s(u₁, w) - C.c) - (z.coeEuc - C.c) by abel,
          norm_sub_sq_real, hp_norm, hz_norm, real_inner_comm, hp_in]
        ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
    -- Show `finrank (vectorSpan G_max) ≤ 1`: if a vertex `v_* ∈ G_max` were off `ℝ ∙ (w₁ - u₁)`,
    -- pivoting again would give two independent edges from `u₁` sharing `z.coeEuc`, contradiction!
    have hdim_G : Module.finrank ℝ (vectorSpan ℝ G_max) ≤ 1 := by
      let ℓ₁ : Euc 3 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Euc 3) (u₂.1 - u₁.1)
      have hℓ₁_lt : ℓ₁ u₁.1 < ℓ₁ u₂.1 := by
        have hdiff : ℓ₁ u₂.1 - ℓ₁ u₁.1 = ‖u₂.1 - u₁.1‖ ^ 2 := by
          change ⟪u₂.1 - u₁.1, u₂.1⟫ - ⟪u₂.1 - u₁.1, u₁.1⟫ = _
          rw [← inner_sub_right, real_inner_self_eq_norm_sq]
        have hpos : 0 < ‖u₂.1 - u₁.1‖ ^ 2 :=
          sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Subtype.val_injective.ne
              hu12.symm)))
        linarith
      obtain ⟨w₁, hw₁_G, hadj₁, _⟩ :=
        C.P_can.exists_adj_gt_of_lt hG_exp hu₁_G ℓ₁ ⟨u₂, hu₂_G, hℓ₁_lt⟩
      by_contra hgt1
      push Not at hgt1
      have hex_v₃ : ∃ v₃ : C.P_can.Vertex, v₃.1 ∈ G_max ∧ v₃.1 - u₁.1 ∉ (ℝ ∙ (w₁.1 - u₁.1)) := by
        by_contra hall_span
        push Not at hall_span
        have hvspan_le : vectorSpan ℝ G_max ≤ (ℝ ∙ (w₁.1 - u₁.1)) := by
          have hu₁_in : u₁.1 ∈ C.P_can.vertices ∩ G_max := ⟨u₁.2, hu₁_G⟩
          rw [C.P_can.exposed_eq_convexHull_vertices hG_exp, ← direction_affineSpan,
            affineSpan_convexHull, direction_affineSpan,
            vectorSpan_eq_span_vsub_set_right ℝ hu₁_in, Submodule.span_le]
          rintro _ ⟨x, ⟨hxV, hxG⟩, rfl⟩
          exact hall_span ⟨x, hxV⟩ hxG
        have hle1 : Module.finrank ℝ (vectorSpan ℝ G_max) ≤ 1 :=
          (Submodule.finrank_mono hvspan_le).trans (finrank_span_singleton_le_one_euc _)
        omega
      obtain ⟨v₃, hv₃_G, hv₃_not⟩ := hex_v₃
      set d₁ := w₁.1 - u₁.1
      have hd₁_sq_pos : 0 < ‖d₁‖ ^ 2 :=
        sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Subtype.val_injective.ne
            hadj₁.ne.symm)))
      let n₂ : Euc 3 := (v₃.1 - u₁.1) - (⟪v₃.1 - u₁.1, d₁⟫ / ‖d₁‖ ^ 2) • d₁
      have hn₂_orth : ⟪n₂, d₁⟫ = 0 := by
        dsimp [n₂]
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          div_mul_cancel₀ _ hd₁_sq_pos.ne', sub_self]
      have hn₂_ne : n₂ ≠ 0 := fun h0 ↦
        hv₃_not ((sub_eq_zero.mp h0) ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self
            d₁))
      let ℓ₂ : Euc 3 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Euc 3) n₂
      have hℓ₂_lt : ℓ₂ u₁.1 < ℓ₂ v₃.1 := by
        have hdiff : ℓ₂ v₃.1 - ℓ₂ u₁.1 = ‖n₂‖ ^ 2 := by
          change ⟪n₂, v₃.1⟫ - ⟪n₂, u₁.1⟫ = ‖n₂‖ ^ 2
          rw [← inner_sub_right,
            show v₃.1 - u₁.1 = n₂ + (⟪v₃.1 - u₁.1, d₁⟫ / ‖d₁‖ ^ 2) • d₁ by dsimp [n₂]; abel,
            inner_add_right, real_inner_self_eq_norm_sq, inner_smul_right, hn₂_orth, mul_zero,
            add_zero]
        have hpos : 0 < ‖n₂‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn₂_ne)
        linarith
      obtain ⟨w₂, hw₂_G, hadj₂, hℓ₂_w₂⟩ :=
        C.P_can.exists_adj_gt_of_lt hG_exp hu₁_G ℓ₂ ⟨v₃, hv₃_G, hℓ₂_lt⟩
      have hp1 := hedge_eq_z w₁ hw₁_G hadj₁
      have hp2 := hedge_eq_z w₂ hw₂_G hadj₂
      obtain ⟨a₁, b₁, _, hb₁, hab₁, hseg₁⟩ := C.tangencyPoint_mem_openSegment hseg hadj₁
      obtain ⟨a₂, b₂, _, hb₂, hab₂, hseg₂⟩ := C.tangencyPoint_mem_openSegment hseg hadj₂
      have hin1 : ⟪n₂, C.tangencyPoint s(u₁, w₁) - u₁.1⟫ = 0 := by
        have hsub : C.tangencyPoint s(u₁, w₁) - u₁.1 = b₁ • d₁ := by
          calc C.tangencyPoint s(u₁, w₁) - u₁.1
              = (a₁ • u₁.1 + b₁ • w₁.1) - (a₁ + b₁) • u₁.1 := by rw [← hseg₁, hab₁, one_smul]
            _ = b₁ • d₁ := by dsimp [d₁]; module
        rw [hsub, inner_smul_right, hn₂_orth, mul_zero]
      have hin2 : 0 < ⟪n₂, C.tangencyPoint s(u₁, w₂) - u₁.1⟫ := by
        have hsub : C.tangencyPoint s(u₁, w₂) - u₁.1 = b₂ • (w₂.1 - u₁.1) := by
          calc C.tangencyPoint s(u₁, w₂) - u₁.1
              = (a₂ • u₁.1 + b₂ • w₂.1) - (a₂ + b₂) • u₁.1 := by rw [← hseg₂, hab₂, one_smul]
            _ = b₂ • (w₂.1 - u₁.1) := by module
        rw [hsub, inner_smul_right]
        have hw₂_pos : 0 < ⟪n₂, w₂.1 - u₁.1⟫ := by
          rw [inner_sub_right]; exact sub_pos.mpr hℓ₂_w₂
        exact mul_pos hb₂ hw₂_pos
      rw [hp1, ← hp2] at hin1
      linarith
    rcases exposed_dim_le_one_cases C.P_can hG_exp hdim_G with hemp | ⟨v₀, hv₀⟩ | ⟨v₁, v₂,
        hadj_v, hv12⟩
    · rw [hemp] at hu₁_G; exact hu₁_G.elim
    · have h1 : u₁.1 = v₀.1 := Set.mem_singleton_iff.mp (hv₀ ▸ hu₁_G)
      have h2 : u₂.1 = v₀.1 := Set.mem_singleton_iff.mp (hv₀ ▸ hu₂_G)
      exact (hu12 (Subtype.ext (h1.trans h2.symm))).elim
    · have hu1_mem : u₁.1 ∈ ({v₁.1, v₂.1} : Set (Euc 3)) :=
        (C.P_can.vertices_inter_edge hadj_v) ▸ ⟨u₁.2, hv12 ▸ hu₁_G⟩
      have hu2_mem : u₂.1 ∈ ({v₁.1, v₂.1} : Set (Euc 3)) :=
        (C.P_can.vertices_inter_edge hadj_v) ▸ ⟨u₂.2, hv12 ▸ hu₂_G⟩
      have hadj_12 : C.P_can.oneSkeleton.Adj u₁ u₂ := by
        rcases hu1_mem with h1 | h1 <;> rcases hu2_mem with h2 | h2
        · exact (hu12 (Subtype.ext (h1.trans h2.symm))).elim
        · rw [Subtype.ext h1, Subtype.ext h2]; exact hadj_v
        · rw [Subtype.ext h1, Subtype.ext h2]; exact hadj_v.symm
        · exact (hu12 (Subtype.ext (h1.trans h2.symm))).elim
      exact ⟨hadj_12, (hedge_eq_z u₂ hu₂_G hadj_12).symm⟩
  refine ⟨?_, hpair⟩
  by_contra hgt2
  push Not at hgt2
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hgt2
  rw [Finset.card_eq_three] at hS_card
  obtain ⟨v₁, v₂, v₃, h12, h13, h23, rfl⟩ := hS_card
  have hv₁ : z ∈ C.primalVertexClosedCap v₁ := (Finset.mem_filter.mp (hS_sub (by simp))).2
  have hv₂ : z ∈ C.primalVertexClosedCap v₂ := (Finset.mem_filter.mp (hS_sub (by simp))).2
  have hv₃ : z ∈ C.primalVertexClosedCap v₃ := (Finset.mem_filter.mp (hS_sub (by simp))).2
  obtain ⟨hadj12, hz12⟩ := hpair h12 hv₁ hv₂
  obtain ⟨hadj13, hz13⟩ := hpair h13 hv₁ hv₃
  obtain ⟨a₁, b₁, _, hb₁, hab₁, hs12⟩ := C.tangencyPoint_mem_openSegment hseg hadj12
  obtain ⟨a₂, b₂, _, hb₂, hab₂, hs13⟩ := C.tangencyPoint_mem_openSegment hseg hadj13
  have heq_p : C.tangencyPoint s(v₁, v₂) = C.tangencyPoint s(v₁, v₃) := hz12.symm.trans hz13
  have hsub12 : C.tangencyPoint s(v₁, v₂) - v₁.1 = b₁ • (v₂.1 - v₁.1) := by
    calc C.tangencyPoint s(v₁, v₂) - v₁.1
        = (a₁ • v₁.1 + b₁ • v₂.1) - (a₁ + b₁) • v₁.1 := by rw [← hs12, hab₁, one_smul]
      _ = b₁ • (v₂.1 - v₁.1) := by module
  have hsub13 : C.tangencyPoint s(v₁, v₃) - v₁.1 = b₂ • (v₃.1 - v₁.1) := by
    calc C.tangencyPoint s(v₁, v₃) - v₁.1
        = (a₂ • v₁.1 + b₂ • v₃.1) - (a₂ + b₂) • v₁.1 := by rw [← hs13, hab₂, one_smul]
      _ = b₂ • (v₃.1 - v₁.1) := by module
  have hspan : v₃.1 - v₁.1 ∈ (ℝ ∙ (v₂.1 - v₁.1)) := by
    rw [Submodule.mem_span_singleton]
    refine ⟨b₂⁻¹ * b₁, ?_⟩
    rw [mul_smul, ← hsub12, heq_p, hsub13, inv_smul_smul₀ hb₂.ne']
  exact vertex_sub_not_mem_span_of_ne C.P_can h12 h13 h23 hspan

/-- **Bounded Overlap Multiplicity (`≤ 4` and `≤ 8`, `L1114, L1168`)**: when `C.P_can` is
simplicial (`IsSimplicialPolytope C.P_can`), every point `z : RoundSphere 2 C.c C.r_mid` belongs to
at most `4` (`≤ 8`) vertex-star caps `vertexStarCap C v`. -/
theorem vertexStarCap_overlap_le_four (hseg : C.HasEdgeSegmentTangency)
    (hSimp : IsSimplicialPolytope C.P_can) (z : RoundSphere 2 C.c C.r_mid) :
    ((Finset.univ : Finset C.P_can.Vertex).filter (fun v ↦ z ∈ C.vertexStarCap v)).card ≤ 4 ∧
    ((Finset.univ : Finset C.P_can.Vertex).filter (fun v ↦ z ∈ C.vertexStarCap v)).card ≤ 8 := by
  have hz_norm : ‖z.coeEuc - C.c‖ = C.r_mid := z.norm_val_sub_center
  -- Helper: if `z ∈ dualFacetOpenCap F₀`, then `z ∉ dualFacetClosedCap G` for every `G ≠ F₀`:
  have hdual_open_excl : ∀ {F₀ G : C.P_can.Facet}, F₀ ≠ G →
      z ∈ C.dualFacetOpenCap F₀ → z ∉ C.dualFacetClosedCap G := by
    intro F₀ G hne hzF₀ hzG
    have hin_F₀ : C.facetSupportDist F₀ < ⟪C.facetOutwardNormal F₀, z.coeEuc - C.c⟫ := hzF₀
    have hin_G : C.facetSupportDist G ≤ ⟪C.facetOutwardNormal G, z.coeEuc - C.c⟫ := hzG
    have hdG_lt : C.facetSupportDist G < C.r_mid := (C.facetSupportDist_lt_r_mid hseg G).1
    let x_z : Euc 3 := C.r_mid⁻¹ • (z.coeEuc - C.c)
    let n_G : Euc 3 := C.facetOutwardNormal G
    have hxz_n : ‖x_z‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos C.r_mid_pos, hz_norm,
        inv_mul_cancel₀ C.r_mid_pos.ne']
    have hnG_n : ‖n_G‖ = 1 := C.norm_facetOutwardNormal G
    have hxzG_pos : 0 < ⟪x_z, n_G⟫ := by
      dsimp only [x_z, n_G]
      rw [real_inner_smul_left, real_inner_comm]
      exact mul_pos (inv_pos.mpr C.r_mid_pos) ((C.facetSupportDist_pos G).trans_le hin_G)
    let q_fn (t : ℝ) : Euc 3 := (1 - t) • x_z + t • n_G
    have hq_pos : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < ‖q_fn t‖ ∧ ‖q_fn t‖ ≤ 1 := by
      intro t ⟨ht0, ht1⟩
      have h1t : 0 < 1 - t := sub_pos.mpr ht1
      have hsq_pos : 0 < ‖q_fn t‖ ^ 2 := by
        dsimp only [q_fn]
        have hn1 : ‖(1 - t) • x_z‖ = 1 - t := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1t, hxz_n, mul_one]
        have hn2 : ‖t • n_G‖ = t := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hnG_n, mul_one]
        rw [norm_add_sq_real, hn1, hn2, real_inner_smul_left, inner_smul_right]
        nlinarith [mul_pos (mul_pos h1t ht0) hxzG_pos]
      have hle1 : ‖q_fn t‖ ≤ 1 := by
        have hn1 : ‖(1 - t) • x_z‖ = 1 - t := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1t, hxz_n, mul_one]
        have hn2 : ‖t • n_G‖ = t := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hnG_n, mul_one]
        calc ‖(1 - t) • x_z + t • n_G‖ ≤ ‖(1 - t) • x_z‖ + ‖t • n_G‖ := norm_add_le _ _
          _ = (1 - t) + t := by rw [hn1, hn2]
          _ = 1 := sub_add_cancel 1 t
      exact ⟨norm_pos_iff.mpr (norm_ne_zero_iff.mp (sq_pos_iff.mp hsq_pos)), hle1⟩
    let z_fn (t : ℝ) : Euc 3 := C.c + (C.r_mid / ‖q_fn t‖) • q_fn t
    have hcont_F₀ : ContinuousAt (fun t : ℝ ↦ ⟪C.facetOutwardNormal F₀, z_fn t - C.c⟫) 0 := by
      have hq0 : ‖q_fn 0‖ ≠ 0 := by simp [q_fn, hxz_n]
      have hq_cont : Continuous q_fn :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hz_cont : ContinuousAt (fun t : ℝ ↦ z_fn t - C.c) 0 := by
        have hsub_eq : (fun t : ℝ ↦ z_fn t - C.c) = fun t ↦ (C.r_mid / ‖q_fn t‖) • q_fn t :=
          funext fun _ ↦ add_sub_cancel_left C.c _
        rw [hsub_eq]
        exact (continuousAt_const.div hq_cont.norm.continuousAt hq0).smul hq_cont.continuousAt
      exact continuousAt_const.inner hz_cont
    have hz0_val : ⟪C.facetOutwardNormal F₀, z_fn 0 - C.c⟫ =
        ⟪C.facetOutwardNormal F₀, z.coeEuc - C.c⟫ := by
      have h0 : z_fn 0 - C.c = z.coeEuc - C.c := by
        simp [z_fn, q_fn, x_z, hxz_n, smul_inv_smul₀ C.r_mid_pos.ne']
      rw [h0]
    have hin0 : C.facetSupportDist F₀ < ⟪C.facetOutwardNormal F₀, z_fn 0 - C.c⟫ := by
      rwa [hz0_val]
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp
      (hcont_F₀.eventually (Ioi_mem_nhds hin0))
    set t₀ : ℝ := min (1 / 2) (δ / 2)
    have ht₀_Ioo : t₀ ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_min (by norm_num) (by positivity), (min_le_left _ _).trans_lt (by norm_num)⟩
    have hd_t₀ : dist t₀ 0 < δ := by
      rw [Real.dist_0_eq_abs, abs_of_pos ht₀_Ioo.1]
      linarith [min_le_right (1 / 2) (δ / 2)]
    have ht₀_F₀ : C.facetSupportDist F₀ < ⟪C.facetOutwardNormal F₀, z_fn t₀ - C.c⟫ :=
      hδ_ball hd_t₀
    obtain ⟨hq_p, hq_le1⟩ := hq_pos t₀ ht₀_Ioo
    let z_t : RoundSphere 2 C.c C.r_mid := RoundSphere.ofSphere ⟨z_fn t₀, by
      rw [Metric.mem_sphere, dist_eq_norm, show z_fn t₀ - C.c = (C.r_mid / ‖q_fn t₀‖) • q_fn t₀ from
        add_sub_cancel_left C.c _, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos C.r_mid_pos hq_p), div_mul_cancel₀ _ hq_p.ne']⟩
    have hzt_F₀ : z_t ∈ C.dualFacetOpenCap F₀ := ht₀_F₀
    have hzt_G : z_t ∈ C.dualFacetOpenCap G := by
      show C.facetSupportDist G < ⟪n_G, z_fn t₀ - C.c⟫
      have hsub : z_fn t₀ - C.c = (C.r_mid / ‖q_fn t₀‖) • ((1 - t₀) • x_z + t₀ • n_G) :=
        add_sub_cancel_left C.c _
      have hxz_G : ⟪n_G, (1 - t₀) • x_z⟫ =
          (1 - t₀) * (C.r_mid⁻¹ * ⟪n_G, z.coeEuc - C.c⟫) := by
        rw [inner_smul_right]; dsimp [x_z]; rw [inner_smul_right]
      have hnG_G : ⟪n_G, t₀ • n_G⟫ = t₀ := by
        rw [inner_smul_right, real_inner_self_eq_norm_sq, hnG_n, one_pow, mul_one]
      rw [hsub, inner_smul_right, inner_add_right, hxz_G, hnG_G]
      have hnum_gt : C.facetSupportDist G <
          C.r_mid * ((1 - t₀) * (C.r_mid⁻¹ * ⟪n_G, z.coeEuc - C.c⟫) + t₀) := by
        have h1 : C.r_mid * (C.r_mid⁻¹ * ⟪n_G, z.coeEuc - C.c⟫) = ⟪n_G, z.coeEuc - C.c⟫ :=
          mul_inv_cancel_left₀ C.r_mid_pos.ne' _
        nlinarith [ht₀_Ioo.1, ht₀_Ioo.2, hdG_lt, hin_G]
      have hdiv_ge : C.r_mid ≤ C.r_mid / ‖q_fn t₀‖ := by
        simpa using div_le_div_of_nonneg_left C.r_mid_pos.le hq_p hq_le1
      have hpos_r : 0 < (1 - t₀) * (C.r_mid⁻¹ * ⟪n_G, z.coeEuc - C.c⟫) + t₀ := by
        have : 0 ≤ C.r_mid⁻¹ * ⟪n_G, z.coeEuc - C.c⟫ :=
          mul_nonneg (inv_nonneg.mpr C.r_mid_pos.le) ((C.facetSupportDist_pos G).le.trans hin_G)
        nlinarith [ht₀_Ioo.1, ht₀_Ioo.2]
      calc C.facetSupportDist G
          < C.r_mid * ((1 - t₀) * (C.r_mid⁻¹ * ⟪n_G, z.coeEuc - C.c⟫) + t₀) := hnum_gt
        _ ≤ (C.r_mid / ‖q_fn t₀‖) * ((1 - t₀) * (C.r_mid⁻¹ * ⟪n_G, z.coeEuc - C.c⟫) + t₀) :=
            mul_le_mul_of_nonneg_right hdiv_ge hpos_r.le
        _ = C.r_mid / ‖q_fn t₀‖ * ((1 - t₀) * (C.r_mid⁻¹ * ⟪n_G, z.coeEuc - C.c⟫) + t₀) := rfl
    exact Set.disjoint_left.mp ((C.dualFacetOpenCap_pairwiseDisjoint hseg).2 hne) hzt_F₀ hzt_G
  -- Now split on whether `z.coeEuc = C.tangencyPoint s(u, v)` for some edge `u ~ v`:
  have hcard_le4 :
      ((Finset.univ : Finset C.P_can.Vertex).filter (fun v ↦ z ∈ C.vertexStarCap v)).card ≤ 4 := by
    by_cases hex_edge : ∃ u v : C.P_can.Vertex, C.P_can.oneSkeleton.Adj u v ∧
        z.coeEuc = C.tangencyPoint s(u, v)
    · obtain ⟨u, v, hadj_uv, hz_pe⟩ := hex_edge
      -- Every `w` with `z ∈ primalVertexClosedCap w` must belong to `{u, v}`:
      have hzu : z ∈ C.primalVertexClosedCap u := by
        show C.r_mid ^ 2 ≤ ⟪z.coeEuc - C.c, u.1 - C.c⟫
        rw [hz_pe, C.inner_tangencyPoint_eq_sq_of_mem_edge_line hadj_uv
          (subset_affineSpan ℝ ({u.1, v.1} : Set (Euc 3)) (Set.mem_insert u.1 {v.1}))]
      have hzv : z ∈ C.primalVertexClosedCap v := by
        show C.r_mid ^ 2 ≤ ⟪z.coeEuc - C.c, v.1 - C.c⟫
        rw [hz_pe, C.inner_tangencyPoint_eq_sq_of_mem_edge_line hadj_uv
          (subset_affineSpan ℝ ({u.1, v.1} : Set (Euc 3))
            (Set.mem_insert_of_mem u.1 (Set.mem_singleton v.1)))]
      have hprim_sub : ∀ w : C.P_can.Vertex, z ∈ C.primalVertexClosedCap w → w = u ∨ w = v := by
        intro w hzw
        by_contra hnot
        push Not at hnot
        have hS3 : ({u, v, w} : Finset C.P_can.Vertex) ⊆
            Finset.univ.filter (fun q ↦ z ∈ C.primalVertexClosedCap q) := by
          intro q hq
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ q, ?_⟩
          rcases Finset.mem_insert.mp hq with rfl | hq2
          · exact hzu
          · rcases Finset.mem_insert.mp hq2 with rfl | hq3
            · exact hzv
            · rw [Finset.mem_singleton.mp hq3]; exact hzw
        have hc3 : ({u, v, w} : Finset C.P_can.Vertex).card = 3 :=
          Finset.card_eq_three.mpr ⟨u, v, w, hadj_uv.ne, hnot.1.symm, hnot.2.symm, rfl⟩
        have hle2 := (C.closedPrimalCap_card_le_two hseg z).1
        have := (hc3 ▸ Finset.card_le_card hS3).trans hle2
        omega
      -- Every `F` with `z ∈ dualFacetClosedCap F` has `u ∈ F.vertices ∧ v ∈ F.vertices`!
      set S_uv := C.P_can.facets.filter (fun F : C.P_can.Facet ↦ u ∈ F.vertices ∧ v ∈ F.vertices)
      have hS_uv_card : S_uv.card = 2 := dim3_edge_incident_facets_card C.P_can hadj_uv
      obtain ⟨F₁, F₂, hF12, hS_uv_eq⟩ := Finset.card_eq_two.mp hS_uv_card
      have hF₁_mem : F₁ ∈ S_uv := hS_uv_eq ▸ Finset.mem_insert_self F₁ {F₂}
      have hF₂_mem : F₂ ∈ S_uv := hS_uv_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self F₂)
      have hdual_sub : ∀ F : C.P_can.Facet, z ∈ C.dualFacetClosedCap F → F = F₁ ∨ F = F₂ := by
        intro F hzF
        -- First note `z ∈ dualFacetClosedCap F₁` since `p_e ∈ segment u v ⊆ F₁.carrier`:
        have hzF₁ : z ∈ C.dualFacetClosedCap F₁ := by
          obtain ⟨huF₁, hvF₁⟩ := (Finset.mem_filter.mp hF₁_mem).2
          obtain ⟨a, b, ha, hb, hab, hp_eq⟩ := hseg hadj_uv
          have hpF₁ : z.coeEuc ∈ F₁.carrier :=
            hz_pe ▸ hp_eq ▸ F₁.convex ((F₁.mem_vertices_iff u).mp huF₁)
              ((F₁.mem_vertices_iff v).mp hvF₁) ha hb hab
          exact (C.inner_facetOutwardNormal_eq_on_facet F₁ hpF₁).ge
        have hzF₂ : z ∈ C.dualFacetClosedCap F₂ := by
          obtain ⟨huF₂, hvF₂⟩ := (Finset.mem_filter.mp hF₂_mem).2
          obtain ⟨a, b, ha, hb, hab, hp_eq⟩ := hseg hadj_uv
          have hpF₂ : z.coeEuc ∈ F₂.carrier :=
            hz_pe ▸ hp_eq ▸ F₂.convex ((F₂.mem_vertices_iff u).mp huF₂)
              ((F₂.mem_vertices_iff v).mp hvF₂) ha hb hab
          exact (C.inner_facetOutwardNormal_eq_on_facet F₂ hpF₂).ge
        have hnot_open : z ∉ C.dualFacetOpenCap F := by
          intro hopen
          by_cases hFF₁ : F = F₁
          · subst hFF₁; exact hdual_open_excl hF12 hopen hzF₂
          · exact hdual_open_excl hFF₁ hopen hzF₁
        have heq_F : ⟪C.facetOutwardNormal F, z.coeEuc - C.c⟫ = C.facetSupportDist F :=
          le_antisymm (not_lt.mp hnot_open) hzF
        have hz_aff_F : z.coeEuc ∈ affineSpan ℝ F.carrier :=
          (C.mem_affineSpan_facet_iff F).mpr heq_F
        have hz_cb : z.coeEuc ∈ Metric.closedBall C.c C.r_mid := by
          rw [Metric.mem_closedBall, dist_eq_norm, hz_norm]
        have hz_in_F : z.coeEuc ∈ F.carrier :=
          (C.facetPlane_inter_ball_subset_intrinsicInterior hseg F).2.2 ⟨hz_aff_F, hz_cb⟩
        have hopen_seg : z.coeEuc ∈ openSegment ℝ u.1 v.1 :=
          hz_pe ▸ C.tangencyPoint_mem_openSegment hseg hadj_uv
        have hu_in_F : u.1 ∈ F.carrier :=
          F.isExposed.isExtreme.left_mem_of_mem_openSegment u.2.1 v.2.1 hz_in_F hopen_seg
        have hv_in_F : v.1 ∈ F.carrier :=
          F.isExposed.isExtreme.right_mem_of_mem_openSegment u.2.1 v.2.1 hz_in_F hopen_seg
        have hF_Suv : F ∈ S_uv := Finset.mem_filter.mpr
          ⟨Finset.mem_univ F, (F.mem_vertices_iff u).mpr hu_in_F,
              (F.mem_vertices_iff v).mpr hv_in_F⟩
        rw [hS_uv_eq, Finset.mem_insert, Finset.mem_singleton] at hF_Suv
        exact hF_Suv
      -- Hence `{w | z ∈ vertexStarCap w} ⊆ F₁.vertices ∪ F₂.vertices`, which has card `≤ 4`!
      have hsub_union : Finset.univ.filter (fun w ↦ z ∈ C.vertexStarCap w) ⊆
          F₁.vertices ∪ F₂.vertices := by
        intro w hw
        have hz_star : z ∈ C.vertexStarCap w := (Finset.mem_filter.mp hw).2
        obtain ⟨huF₁, hvF₁⟩ := (Finset.mem_filter.mp hF₁_mem).2
        rcases hz_star with hzw_p | hzw_d
        · rcases hprim_sub w hzw_p with rfl | rfl
          · exact Finset.mem_union_left _ huF₁
          · exact Finset.mem_union_left _ hvF₁
        · obtain ⟨F, hF_mem, hzF⟩ := Set.mem_iUnion₂.mp hzw_d
          have hwF : w ∈ F.vertices := (Finset.mem_filter.mp hF_mem).2
          rcases hdual_sub F hzF with rfl | rfl
          · exact Finset.mem_union_left _ hwF
          · exact Finset.mem_union_right _ hwF
      have hcard_inter : 2 ≤ (F₁.vertices ∩ F₂.vertices).card := by
        have hpair_sub : ({u, v} : Finset C.P_can.Vertex) ⊆ F₁.vertices ∩ F₂.vertices := by
          intro q hq
          rw [Finset.mem_inter]
          rcases Finset.mem_insert.mp hq with rfl | hq2
          · exact ⟨(Finset.mem_filter.mp hF₁_mem).2.1, (Finset.mem_filter.mp hF₂_mem).2.1⟩
          · rw [Finset.mem_singleton.mp hq2]
            exact ⟨(Finset.mem_filter.mp hF₁_mem).2.2, (Finset.mem_filter.mp hF₂_mem).2.2⟩
        have hc2 : ({u, v} : Finset C.P_can.Vertex).card = 2 := Finset.card_pair hadj_uv.ne
        exact hc2 ▸ Finset.card_le_card hpair_sub
      have hcard_union : (F₁.vertices ∪ F₂.vertices).card ≤ 4 := by
        have hadd := Finset.card_union_add_card_inter F₁.vertices F₂.vertices
        rw [hSimp.facet_card_eq F₁, hSimp.facet_card_eq F₂] at hadd
        omega
      exact (Finset.card_le_card hsub_union).trans hcard_union
    · -- `z.coeEuc` is NOT an edge tangency point: at most `1` primal cap and at most `1` dual cap!
      push Not at hex_edge
      let P_set := Finset.univ.filter (fun w : C.P_can.Vertex ↦ z ∈ C.primalVertexClosedCap w)
      have hP_le1 : P_set.card ≤ 1 := by
        by_contra hgt1
        obtain ⟨u₁, hu₁, u₂, hu₂, h12⟩ := Finset.one_lt_card.mp (not_le.mp hgt1)
        obtain ⟨hadj, hzeq⟩ := (C.closedPrimalCap_card_le_two hseg z).2 h12
          (Finset.mem_filter.mp hu₁).2 (Finset.mem_filter.mp hu₂).2
        exact hex_edge u₁ u₂ hadj hzeq
      let D_set := C.P_can.facets.filter (fun F : C.P_can.Facet ↦ z ∈ C.dualFacetClosedCap F)
      have hD_le1 : D_set.card ≤ 1 := by
        by_contra hgt1
        obtain ⟨F₁, hF₁, F₂, hF₂, hF12⟩ := Finset.one_lt_card.mp (not_le.mp hgt1)
        have hzF₁ : z ∈ C.dualFacetClosedCap F₁ := (Finset.mem_filter.mp hF₁).2
        have hzF₂ : z ∈ C.dualFacetClosedCap F₂ := (Finset.mem_filter.mp hF₂).2
        have hnot1 : z ∉ C.dualFacetOpenCap F₁ := fun hopen ↦ hdual_open_excl hF12 hopen hzF₂
        have hnot2 : z ∉ C.dualFacetOpenCap F₂ := fun hopen ↦ hdual_open_excl hF12.symm hopen hzF₁
        have heq1 : ⟪C.facetOutwardNormal F₁, z.coeEuc - C.c⟫ = C.facetSupportDist F₁ :=
          le_antisymm (not_lt.mp hnot1) hzF₁
        have heq2 : ⟪C.facetOutwardNormal F₂, z.coeEuc - C.c⟫ = C.facetSupportDist F₂ :=
          le_antisymm (not_lt.mp hnot2) hzF₂
        have hz_cb : z.coeEuc ∈ Metric.closedBall C.c C.r_mid := by
          rw [Metric.mem_closedBall, dist_eq_norm, hz_norm]
        have hz1 : z.coeEuc ∈ F₁.carrier :=
          (C.facetPlane_inter_ball_subset_intrinsicInterior hseg F₁).2.2
            ⟨(C.mem_affineSpan_facet_iff F₁).mpr heq1, hz_cb⟩
        have hz2 : z.coeEuc ∈ F₂.carrier :=
          (C.facetPlane_inter_ball_subset_intrinsicInterior hseg F₂).2.2
            ⟨(C.mem_affineSpan_facet_iff F₂).mpr heq2, hz_cb⟩
        set E := F₁.carrier ∩ F₂.carrier
        have hE_exp : IsExposed ℝ C.P_can.carrier E := F₁.isExposed.inter F₂.isExposed
        have hE_dim : Module.finrank ℝ (vectorSpan ℝ E) ≤ 1 := by
          by_contra hgt; push Not at hgt
          have hfin1 : Module.finrank ℝ (vectorSpan ℝ F₁.carrier) = 2 := by
            have := F₁.finrank_add_one; omega
          have hfin2 : Module.finrank ℝ (vectorSpan ℝ F₂.carrier) = 2 := by
            have := F₂.finrank_add_one; omega
          have hfinE : Module.finrank ℝ (vectorSpan ℝ E) = 2 :=
            le_antisymm (hfin1 ▸ Submodule.finrank_mono (vectorSpan_mono ℝ Set.inter_subset_left))
                hgt
          have haff1 : affineSpan ℝ E = affineSpan ℝ F₁.carrier :=
            affineSubspace_eq_of_direction_eq
              (by rw [direction_affineSpan, direction_affineSpan]
                  exact Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ Set.inter_subset_left)
                    (hfinE.trans hfin1.symm))
              ⟨z.coeEuc, subset_affineSpan ℝ E ⟨hz1, hz2⟩, subset_affineSpan ℝ F₁.carrier hz1⟩
          have haff2 : affineSpan ℝ E = affineSpan ℝ F₂.carrier :=
            affineSubspace_eq_of_direction_eq
              (by rw [direction_affineSpan, direction_affineSpan]
                  exact Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ Set.inter_subset_right)
                    (hfinE.trans hfin2.symm))
              ⟨z.coeEuc, subset_affineSpan ℝ E ⟨hz1, hz2⟩, subset_affineSpan ℝ F₂.carrier hz2⟩
          apply hF12
          ext w
          rw [isExposed_eq_carrier_inter_affineSpan C.P_can F₁.isExposed F₁.nonempty,
            isExposed_eq_carrier_inter_affineSpan C.P_can F₂.isExposed F₂.nonempty, ← haff1, haff2]
        have hzE : z.coeEuc ∈ E := ⟨hz1, hz2⟩
        rcases exposed_dim_le_one_cases C.P_can hE_exp hE_dim with hemp | ⟨u, hu_eq⟩ | ⟨u, v,
            hadj, huv_eq⟩
        · rw [hemp] at hzE; exact hzE
        · rw [hu_eq, Set.mem_singleton_iff] at hzE
          have hlt := C.r_mid_lt_dist_vertex_center u
          rw [← hzE, dist_eq_norm, hz_norm] at hlt
          exact lt_irrefl _ hlt
        · rw [huv_eq] at hzE
          have hz_line : z.coeEuc ∈ affineSpan ℝ ({u.1, v.1} : Set (Euc 3)) := by
            rw [← convexHull_pair] at hzE
            exact convexHull_subset_affineSpan ({u.1, v.1} : Set (Euc 3)) hzE
          have hzeq := (C.dist_center_eq_r_mid_iff_eq_tangencyPoint hadj hz_line).mp
            (by rw [dist_eq_norm, hz_norm])
          exact hex_edge u v hadj hzeq
      have hsub_star : Finset.univ.filter (fun w ↦ z ∈ C.vertexStarCap w) ⊆
          P_set ∪ D_set.biUnion (fun F ↦ F.vertices) := by
        intro w hw
        rcases (Finset.mem_filter.mp hw).2 with hzw_p | hzw_d
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hzw_p⟩)
        · obtain ⟨F, hF_mem, hzF⟩ := Set.mem_iUnion₂.mp hzw_d
          obtain ⟨hF_fac, hwF⟩ := Finset.mem_filter.mp hF_mem
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨F, Finset.mem_filter.mpr ⟨hF_fac, hzF⟩, hwF⟩)
      have hcard_bi : (D_set.biUnion (fun F ↦ F.vertices)).card ≤ 3 := by
        calc (D_set.biUnion (fun F ↦ F.vertices)).card
            ≤ ∑ F ∈ D_set, F.vertices.card := Finset.card_biUnion_le
          _ = ∑ _F ∈ D_set, 3 := Finset.sum_congr rfl fun F _ ↦ hSimp.facet_card_eq F
          _ = D_set.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ 1 * 3 := Nat.mul_le_mul_right 3 hD_le1
          _ = 3 := one_mul 3
      calc (Finset.univ.filter (fun w ↦ z ∈ C.vertexStarCap w)).card
          ≤ (P_set ∪ D_set.biUnion (fun F ↦ F.vertices)).card := Finset.card_le_card hsub_star
        _ ≤ P_set.card + (D_set.biUnion (fun F ↦ F.vertices)).card := Finset.card_union_le _ _
        _ ≤ 1 + 3 := Nat.add_le_add hP_le1 hcard_bi
        _ = 4 := rfl
  exact ⟨hcard_le4, by omega⟩

/-- Exact `unitSphereProbMeasure 3` evaluation on open and closed halfspace caps on
`RoundSphere 2 C.c C.r_mid` pushed back to `RoundSphere 2 0 1`. -/
private theorem unitSphereProbMeasure_halfspace_caps {n : Euc 3} (hn : ‖n‖ = 1)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    let U_open : Set (RoundSphere 2 0 1) := {u | s < ⟪n, u.coeEuc⟫}
    let U_closed : Set (RoundSphere 2 0 1) := {u | s ≤ ⟪n, u.coeEuc⟫}
    unitSphereProbMeasure 3 U_open = ENNReal.ofReal ((1 - s) / 2) ∧
    unitSphereProbMeasure 3 U_closed = ENNReal.ofReal ((1 - s) / 2) := by
  let u₀ : RoundSphere 2 0 1 := RoundSphere.ofSphere ⟨n, mem_sphere_zero_iff_norm.mpr hn⟩
  set α := Real.arccos s
  have hα_pos : 0 < α := Real.arccos_pos.mpr hs1
  have hα_lt_pi2 : α < Real.pi / 2 := (Real.arccos_lt_pi_div_two).mpr hs0
  have hα_le_pi : α ≤ Real.pi := hα_lt_pi2.le.trans (by linarith [Real.pi_pos])
  have hcos_α : Real.cos α = s := Real.cos_arccos (by linarith) hs1.le
  have hsin_sq_α : Real.sin (α / 2) ^ 2 = (1 - s) / 2 := by
    have h1 := Real.cos_two_mul (α / 2)
    have h2 := Real.sin_sq_add_cos_sq (α / 2)
    rw [show 2 * (α / 2) = α by ring, hcos_α] at h1
    linarith
  have hopen_eq : {u : RoundSphere 2 0 1 | s < ⟪n, u.coeEuc⟫} = Metric.ball u₀ α := by
    ext u
    simp only [Set.mem_ofPred_eq, Metric.mem_ball]
    rw [RoundSphere.dist_eq_mul_angle one_pos, one_mul]
    have hu_n : ‖u.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp u.toSphere.2
    have hang_eq : InnerProductGeometry.angle (u.val - 0) (u₀.val - 0) =
        InnerProductGeometry.angle n u.coeEuc := by
      rw [sub_zero, sub_zero, InnerProductGeometry.angle_comm]
      rfl
    rw [hang_eq]
    have hθ_Icc : InnerProductGeometry.angle n u.coeEuc ∈ Set.Icc 0 Real.pi :=
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    have hα_Icc : α ∈ Set.Icc 0 Real.pi := ⟨hα_pos.le, hα_le_pi⟩
    rw [← Real.strictAntiOn_cos.lt_iff_gt hα_Icc hθ_Icc, hcos_α,
      InnerProductGeometry.cos_angle, hn, hu_n, one_mul, div_one]
  have hm_open : unitSphereProbMeasure 3 {u : RoundSphere 2 0 1 | s < ⟪n, u.coeEuc⟫} =
      ENNReal.ofReal ((1 - s) / 2) := by
    rw [hopen_eq, (unitSphereProbMeasure_dim3_ball_eq_sin_half_sq u₀).2 hα_pos hα_le_pi, hsin_sq_α]
  refine ⟨hm_open, le_antisymm ?_ (hm_open ▸ measure_mono fun u (hu : s < _) ↦ hu.le)⟩
  -- Bound `unitSphereProbMeasure 3 U_closed` by `Metric.ball u₀ (α + ε)` as `ε ↓ 0`:
  have hclosed_le : ∀ ε : ℝ, 0 < ε → α + ε ≤ Real.pi →
      unitSphereProbMeasure 3 {u : RoundSphere 2 0 1 | s ≤ ⟪n, u.coeEuc⟫} ≤
        ENNReal.ofReal (Real.sin ((α + ε) / 2) ^ 2) := by
    intro ε hε hαε_pi
    rw [← (unitSphereProbMeasure_dim3_ball_eq_sin_half_sq u₀).2 (add_pos hα_pos hε) hαε_pi]
    refine measure_mono fun u (hu : s ≤ ⟪n, u.coeEuc⟫) ↦ ?_
    rw [Metric.mem_ball, RoundSphere.dist_eq_mul_angle one_pos, one_mul]
    have hu_n : ‖u.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp u.toSphere.2
    have hang_eq : InnerProductGeometry.angle (u.val - 0) (u₀.val - 0) =
        InnerProductGeometry.angle n u.coeEuc := by
      rw [sub_zero, sub_zero, InnerProductGeometry.angle_comm]; rfl
    rw [hang_eq]
    have hcos_ge : Real.cos α ≤ Real.cos (InnerProductGeometry.angle n u.coeEuc) := by
      rwa [hcos_α, InnerProductGeometry.cos_angle, hn, hu_n, one_mul, div_one]
    have hle_α : InnerProductGeometry.angle n u.coeEuc ≤ α := by
      by_contra hgt; push Not at hgt
      have hlt := Real.strictAntiOn_cos ⟨hα_pos.le, hα_le_pi⟩
        ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ hgt
      linarith
    linarith
  have htend : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal (Real.sin ((α + min (Real.pi / 4) (((k : ℝ) + 1)⁻¹)) / 2) ^ 2))
      atTop (𝓝 (ENNReal.ofReal ((1 - s) / 2))) := by
    rw [← hsin_sq_α]
    have ht0 : Tendsto (fun k : ℕ ↦ min (Real.pi / 4) (((k : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hmin0 : min (Real.pi / 4) (0 : ℝ) = 0 := min_eq_right (by positivity)
      exact hmin0 ▸ (tendsto_const_nhds.min hinv)
    have hcont : Continuous (fun ε : ℝ ↦ ENNReal.ofReal (Real.sin ((α + ε) / 2) ^ 2)) :=
      ENNReal.continuous_ofReal.comp
        ((Real.continuous_sin.comp ((continuous_const.add continuous_id).div_const 2)).pow 2)
    have hcomp := (hcont.tendsto 0).comp ht0
    rwa [add_zero] at hcomp
  refine ge_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
  set ε := min (Real.pi / 4) (((k : ℝ) + 1)⁻¹)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_pi : α + ε ≤ Real.pi := by
    have : ε ≤ Real.pi / 4 := min_le_left _ _
    linarith [hα_lt_pi2]
  exact hclosed_le ε hε_pos hε_pi

/-- Exact simplicial facet inradius identity
`1 - C.facetSupportRatio F ^ 2 = t_u * t_v * t_w / (t_u + t_v + t_w) ≤ (t_u^2 + t_v^2 + t_w^2) / 3`
(`L1170`). -/
theorem simplicial_facet_inradius_sq_eq (hseg : C.HasEdgeSegmentTangency)
    (hSimp : IsSimplicialPolytope C.P_can) (F : C.P_can.Facet)
    {u v w : C.P_can.Vertex} (hu : u ∈ F.vertices) (hv : v ∈ F.vertices) (hw : w ∈ F.vertices)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    let t_u := C.canTangentLen u
    let t_v := C.canTangentLen v
    let t_w := C.canTangentLen w
    1 - C.facetSupportRatio F ^ 2 = (t_u * t_v * t_w) / (t_u + t_v + t_w) ∧
    1 - C.facetSupportRatio F ^ 2 ≤ (t_u ^ 2 + t_v ^ 2 + t_w ^ 2) / 3 := by
  set t₀ := C.canTangentLen u
  set t₁ := C.canTangentLen v
  set t₂ := C.canTangentLen w
  have ht₀ : 0 < t₀ := C.canTangentLen_pos u
  have ht₁ : 0 < t₁ := C.canTangentLen_pos v
  have ht₂ : 0 < t₂ := C.canTangentLen_pos w
  set sum_t := t₀ + t₁ + t₂
  have hsum_t_pos : 0 < sum_t := by positivity
  have hadj01 : C.P_can.oneSkeleton.Adj u v := hSimp.adj_of_mem_facet hu hv huv
  have hadj02 : C.P_can.oneSkeleton.Adj u w := hSimp.adj_of_mem_facet hu hw huw
  have hadj12 : C.P_can.oneSkeleton.Adj v w := hSimp.adj_of_mem_facet hv hw hvw
  have hel01 := C.edge_len_eq_r_mid_mul_add_canTangentLen hseg hadj01
  have hel02 := C.edge_len_eq_r_mid_mul_add_canTangentLen hseg hadj02
  have hel12 := C.edge_len_eq_r_mid_mul_add_canTangentLen hseg hadj12
  set e₁ := v.1 - u.1
  set e₂ := w.1 - u.1
  have he₁_sq : ‖e₁‖ ^ 2 = C.r_mid ^ 2 * (t₀ + t₁) ^ 2 := by
    rw [show ‖e₁‖ = ‖u.1 - v.1‖ from norm_sub_rev v.1 u.1, hel01, mul_pow]
  have he₂_sq : ‖e₂‖ ^ 2 = C.r_mid ^ 2 * (t₀ + t₂) ^ 2 := by
    rw [show ‖e₂‖ = ‖u.1 - w.1‖ from norm_sub_rev w.1 u.1, hel02, mul_pow]
  have he12_sq : ‖e₂ - e₁‖ ^ 2 = C.r_mid ^ 2 * (t₁ + t₂) ^ 2 := by
    have hsub : e₂ - e₁ = w.1 - v.1 := by dsimp [e₁, e₂]; abel
    rw [hsub, norm_sub_rev w.1 v.1, hel12, mul_pow]
  have hin_e12 : ⟪e₁, e₂⟫ = C.r_mid ^ 2 * (t₀ ^ 2 + t₀ * t₁ + t₀ * t₂ - t₁ * t₂) := by
    have hpol := norm_sub_sq_real e₂ e₁
    rw [he₁_sq, he₂_sq, he12_sq, real_inner_comm e₁ e₂] at hpol
    linarith
  -- Define incenter candidate `x_inc` and orthogonal foot `c_F := C.c + d_F • n_F`:
  set μ₀ := (t₁ + t₂) / (2 * sum_t)
  set μ₁ := (t₂ + t₀) / (2 * sum_t)
  set μ₂ := (t₀ + t₁) / (2 * sum_t)
  have hμ_sum : μ₀ + μ₁ + μ₂ = 1 := by
    dsimp [μ₀, μ₁, μ₂, sum_t]; field_simp; ring
  let x_inc : Euc 3 := μ₀ • u.1 + μ₁ • v.1 + μ₂ • w.1
  let c_F : Euc 3 := C.c + C.facetSupportDist F • C.facetOutwardNormal F
  have hx_inc_aff : x_inc ∈ affineSpan ℝ F.carrier := by
    have hx_F : x_inc ∈ F.carrier := by
      have hconv3 : x_inc = (μ₀ + μ₁) • (((μ₀ / (μ₀ + μ₁)) • u.1 + (μ₁ / (μ₀ + μ₁)) • v.1)) +
          μ₂ • w.1 := by
        have h01 : 0 < μ₀ + μ₁ := by dsimp [μ₀, μ₁]; positivity
        ext i; simp only [x_inc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [h01.ne']
      have h01_pos : 0 < μ₀ + μ₁ := by dsimp [μ₀, μ₁]; positivity
      have hmid_F : (μ₀ / (μ₀ + μ₁)) • u.1 + (μ₁ / (μ₀ + μ₁)) • v.1 ∈ F.carrier :=
        F.convex ((F.mem_vertices_iff u).mp hu) ((F.mem_vertices_iff v).mp hv)
          (by dsimp [μ₀]; positivity) (by dsimp [μ₁]; positivity)
          (by field_simp [h01_pos.ne'])
      rw [hconv3]
      exact F.convex hmid_F ((F.mem_vertices_iff w).mp hw) h01_pos.le
        (by dsimp [μ₂]; positivity) (by linarith)
    exact subset_affineSpan ℝ F.carrier hx_F
  have hc_F_aff : c_F ∈ affineSpan ℝ F.carrier := by
    rw [C.mem_affineSpan_facet_iff F]
    dsimp [c_F]
    rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq,
      C.norm_facetOutwardNormal F, one_pow, mul_one]
  -- Show `⟪x_inc - c_F, e₁⟫ = 0` and `⟪x_inc - c_F, e₂⟫ = 0`:
  have hnorm_vert : ∀ q : C.P_can.Vertex,
      ‖q.1 - C.c‖ ^ 2 = C.r_mid ^ 2 * (1 + C.canTangentLen q ^ 2) := by
    intro q
    rw [C.one_add_sq_canTangentLen q]
    dsimp [canVertexNormRatio]
    rw [dist_eq_norm]; field_simp [C.r_mid_pos.ne']
  have hcf_e1 : ⟪c_F - u.1, e₁⟫ = C.r_mid ^ 2 * (t₀ * (t₀ + t₁)) := by
    have hc_orth : ⟪c_F - C.c, e₁⟫ = 0 := by
      have hsub : c_F - C.c = C.facetSupportDist F • C.facetOutwardNormal F :=
          add_sub_cancel_left _ _
      rw [hsub, real_inner_smul_left, show e₁ = (v.1 - C.c) - (u.1 - C.c) by dsimp [e₁]; abel,
        inner_sub_right, C.inner_facetOutwardNormal_eq_on_facet F ((F.mem_vertices_iff v).mp hv),
        C.inner_facetOutwardNormal_eq_on_facet F ((F.mem_vertices_iff u).mp hu), sub_self, mul_zero]
    have hpol : 2 * ⟪C.c - u.1, e₁⟫ = ‖C.c - u.1‖ ^ 2 + ‖e₁‖ ^ 2 - ‖(C.c - u.1) - e₁‖ ^ 2 := by
      have h := norm_sub_sq_real (C.c - u.1) e₁; linarith
    have hcu : ‖C.c - u.1‖ ^ 2 = C.r_mid ^ 2 * (1 + t₀ ^ 2) := by
      rw [norm_sub_rev, hnorm_vert u]
    have hcv : ‖(C.c - u.1) - e₁‖ ^ 2 = C.r_mid ^ 2 * (1 + t₁ ^ 2) := by
      rw [show (C.c - u.1) - e₁ = C.c - v.1 by dsimp [e₁]; abel, norm_sub_rev, hnorm_vert v]
    have hsplit : c_F - u.1 = (c_F - C.c) + (C.c - u.1) := by abel
    rw [hsplit, inner_add_left, hc_orth, zero_add]
    linarith [he₁_sq]
  have hcf_e2 : ⟪c_F - u.1, e₂⟫ = C.r_mid ^ 2 * (t₀ * (t₀ + t₂)) := by
    have hc_orth : ⟪c_F - C.c, e₂⟫ = 0 := by
      have hsub : c_F - C.c = C.facetSupportDist F • C.facetOutwardNormal F :=
          add_sub_cancel_left _ _
      rw [hsub, real_inner_smul_left, show e₂ = (w.1 - C.c) - (u.1 - C.c) by dsimp [e₂]; abel,
        inner_sub_right, C.inner_facetOutwardNormal_eq_on_facet F ((F.mem_vertices_iff w).mp hw),
        C.inner_facetOutwardNormal_eq_on_facet F ((F.mem_vertices_iff u).mp hu), sub_self, mul_zero]
    have hpol : 2 * ⟪C.c - u.1, e₂⟫ = ‖C.c - u.1‖ ^ 2 + ‖e₂‖ ^ 2 - ‖(C.c - u.1) - e₂‖ ^ 2 := by
      have h := norm_sub_sq_real (C.c - u.1) e₂; linarith
    have hcu : ‖C.c - u.1‖ ^ 2 = C.r_mid ^ 2 * (1 + t₀ ^ 2) := by
      rw [norm_sub_rev, hnorm_vert u]
    have hcw : ‖(C.c - u.1) - e₂‖ ^ 2 = C.r_mid ^ 2 * (1 + t₂ ^ 2) := by
      rw [show (C.c - u.1) - e₂ = C.c - w.1 by dsimp [e₂]; abel, norm_sub_rev, hnorm_vert w]
    have hsplit : c_F - u.1 = (c_F - C.c) + (C.c - u.1) := by abel
    rw [hsplit, inner_add_left, hc_orth, zero_add]
    linarith [he₂_sq]
  have hx_sub_u : x_inc - u.1 = μ₁ • e₁ + μ₂ • e₂ := by
    calc x_inc - u.1 = (μ₀ • u.1 + μ₁ • v.1 + μ₂ • w.1) - (μ₀ + μ₁ + μ₂) • u.1 := by
          rw [hμ_sum, one_smul]
      _ = μ₁ • e₁ + μ₂ • e₂ := by dsimp [e₁, e₂]; module
  have horth_1 : ⟪x_inc - c_F, e₁⟫ = 0 := by
    rw [show x_inc - c_F = (x_inc - u.1) - (c_F - u.1) by abel, inner_sub_left, hcf_e1,
      hx_sub_u, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, he₁_sq, real_inner_comm e₁ e₂, hin_e12]
    dsimp [μ₁, μ₂, sum_t]
    field_simp; ring
  have horth_2 : ⟪x_inc - c_F, e₂⟫ = 0 := by
    rw [show x_inc - c_F = (x_inc - u.1) - (c_F - u.1) by abel, inner_sub_left, hcf_e2,
      hx_sub_u, inner_add_left, real_inner_smul_left, real_inner_smul_left, hin_e12,
      real_inner_self_eq_norm_sq, he₂_sq]
    dsimp [μ₁, μ₂, sum_t]
    field_simp; ring
  have horth_nF : ⟪x_inc - c_F, C.facetOutwardNormal F⟫ = 0 := by
    have hx_n : ⟪C.facetOutwardNormal F, x_inc - C.c⟫ = C.facetSupportDist F :=
      (C.mem_affineSpan_facet_iff F).mp hx_inc_aff
    have hc_n : ⟪C.facetOutwardNormal F, c_F - C.c⟫ = C.facetSupportDist F :=
      (C.mem_affineSpan_facet_iff F).mp hc_F_aff
    rw [real_inner_comm, show x_inc - c_F = (x_inc - C.c) - (c_F - C.c) by abel,
      inner_sub_right, hx_n, hc_n, sub_self]
  -- Since `{e₁, e₂, n_F}` spans `Euc 3`, `x_inc = c_F`!
  have hx_eq_cF : x_inc = c_F := by
    have hli3 : LinearIndependent ℝ ![e₁, e₂, C.facetOutwardNormal F] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      rw [Fin.sum_univ_three] at hg
      dsimp at hg
      have he1_nF : ⟪C.facetOutwardNormal F, e₁⟫ = 0 := by
        rw [show e₁ = (v.1 - C.c) - (u.1 - C.c) by dsimp [e₁]; abel, inner_sub_right,
          C.inner_facetOutwardNormal_eq_on_facet F ((F.mem_vertices_iff v).mp hv),
          C.inner_facetOutwardNormal_eq_on_facet F ((F.mem_vertices_iff u).mp hu), sub_self]
      have he2_nF : ⟪C.facetOutwardNormal F, e₂⟫ = 0 := by
        rw [show e₂ = (w.1 - C.c) - (u.1 - C.c) by dsimp [e₂]; abel, inner_sub_right,
          C.inner_facetOutwardNormal_eq_on_facet F ((F.mem_vertices_iff w).mp hw),
          C.inner_facetOutwardNormal_eq_on_facet F ((F.mem_vertices_iff u).mp hu), sub_self]
      have hg2 : g 2 = 0 := by
        have hin := congrArg (⟪C.facetOutwardNormal F, ·⟫) hg
        rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
          inner_zero_right, he1_nF, he2_nF, real_inner_self_eq_norm_sq, C.norm_facetOutwardNormal F,
          one_pow, mul_one, mul_zero, mul_zero, zero_add, zero_add] at hin
        exact hin
      rw [hg2, zero_smul, add_zero] at hg
      have hg1 : g 1 = 0 := by
        by_contra hg1_ne
        have hspan : e₂ ∈ (ℝ ∙ e₁) := by
          rw [Submodule.mem_span_singleton]
          refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
          have h1 : g 0 • e₁ = -(g 1 • e₂) := eq_neg_of_add_eq_zero_left hg
          rw [mul_smul, h1, smul_neg, neg_smul, neg_neg, inv_smul_smul₀ hg1_ne]
        exact vertex_sub_not_mem_span_of_ne C.P_can huv huw hvw hspan
      rw [hg1, zero_smul, add_zero] at hg
      have he1_ne : e₁ ≠ 0 := sub_ne_zero.mpr (Subtype.val_injective.ne huv.symm)
      have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right he1_ne
      fin_cases i <;> assumption
    have hspan_top : Submodule.span ℝ (Set.range ![e₁, e₂, C.facetOutwardNormal F]) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        ((finrank_span_eq_card hli3).trans (by rw [Fintype.card_fin, finrank_euclideanSpace_fin]))
    have hall_orth : ∀ z ∈ (⊤ : Submodule ℝ (Euc 3)), ⟪x_inc - c_F, z⟫ = 0 := by
      rw [← hspan_top]
      intro z hz
      refine Submodule.span_induction (fun q hq ↦ ?_) (inner_zero_right _)
        (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hz
      obtain ⟨i, rfl⟩ := hq
      fin_cases i
      · exact horth_1
      · exact horth_2
      · exact horth_nF
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hall_orth (x_inc - c_F) trivial))
  -- Compute `d_F ^ 2 = ‖c_F - C.c‖ ^ 2 = ‖x_inc - C.c‖ ^ 2`:
  have hcf_sq : C.facetSupportDist F ^ 2 = ‖x_inc - C.c‖ ^ 2 := by
    rw [hx_eq_cF, show c_F - C.c = C.facetSupportDist F • C.facetOutwardNormal F from
      add_sub_cancel_left _ _, norm_smul, Real.norm_eq_abs, abs_of_pos (C.facetSupportDist_pos F),
      C.norm_facetOutwardNormal F, mul_one]
  have hx_c_sq : ‖x_inc - C.c‖ ^ 2 = C.r_mid ^ 2 * (1 - (t₀ * t₁ * t₂) / sum_t) := by
    have hsplit : x_inc - C.c = (u.1 - C.c) + (μ₁ • e₁ + μ₂ • e₂) := by
      rw [← hx_sub_u]; abel
    have hue1 : ⟪u.1 - C.c, e₁⟫ = -(C.r_mid ^ 2 * (t₀ * (t₀ + t₁))) := by
      have hc_orth : ⟪c_F - C.c, e₁⟫ = 0 := by
        rw [show c_F - C.c = C.facetSupportDist F • C.facetOutwardNormal F from
          add_sub_cancel_left _ _, real_inner_smul_left,
          show e₁ = (v.1 - C.c) - (u.1 - C.c) by dsimp [e₁]; abel, inner_sub_right,
          C.inner_facetOutwardNormal_eq_on_facet F ((F.mem_vertices_iff v).mp hv),
          C.inner_facetOutwardNormal_eq_on_facet F ((F.mem_vertices_iff u).mp hu), sub_self,
          mul_zero]
      have h1 : c_F - u.1 = (c_F - C.c) - (u.1 - C.c) := by abel
      rw [h1, inner_sub_left, hc_orth, zero_sub] at hcf_e1
      linarith
    have hue2 : ⟪u.1 - C.c, e₂⟫ = -(C.r_mid ^ 2 * (t₀ * (t₀ + t₂))) := by
      have hc_orth : ⟪c_F - C.c, e₂⟫ = 0 := by
        rw [show c_F - C.c = C.facetSupportDist F • C.facetOutwardNormal F from
          add_sub_cancel_left _ _, real_inner_smul_left,
          show e₂ = (w.1 - C.c) - (u.1 - C.c) by dsimp [e₂]; abel, inner_sub_right,
          C.inner_facetOutwardNormal_eq_on_facet F ((F.mem_vertices_iff w).mp hw),
          C.inner_facetOutwardNormal_eq_on_facet F ((F.mem_vertices_iff u).mp hu), sub_self,
          mul_zero]
      have h1 : c_F - u.1 = (c_F - C.c) - (u.1 - C.c) := by abel
      rw [h1, inner_sub_left, hc_orth, zero_sub] at hcf_e2
      linarith
    have hn1 : ‖μ₁ • e₁‖ ^ 2 = μ₁ ^ 2 * (C.r_mid ^ 2 * (t₀ + t₁) ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he₁_sq]
    have hn2 : ‖μ₂ • e₂‖ ^ 2 = μ₂ ^ 2 * (C.r_mid ^ 2 * (t₀ + t₂) ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he₂_sq]
    have hnu : ‖u.1 - C.c‖ ^ 2 = C.r_mid ^ 2 * (1 + t₀ ^ 2) := hnorm_vert u
    rw [hsplit, norm_add_sq_real, norm_add_sq_real, hnu, inner_add_right,
      inner_smul_right, inner_smul_right, hue1, hue2, hn1, hn2,
      real_inner_smul_left, inner_smul_right, hin_e12]
    dsimp [μ₁, μ₂, sum_t]
    field_simp; ring
  have hid : 1 - C.facetSupportRatio F ^ 2 = (t₀ * t₁ * t₂) / sum_t := by
    dsimp [facetSupportRatio]
    rw [div_pow, hcf_sq, hx_c_sq]
    field_simp [C.r_mid_pos.ne']; ring
  refine ⟨hid, ?_⟩
  rw [hid, div_le_div_iff₀ hsum_t_pos (by norm_num : (0 : ℝ) < 3)]
  have hsos_id : (t₀ ^ 2 + t₁ ^ 2 + t₂ ^ 2) * sum_t - t₀ * t₁ * t₂ * 3 =
      sum_t * ((t₀ - t₁) ^ 2 + (t₁ - t₂) ^ 2 + (t₂ - t₀) ^ 2) / 2 +
        (t₀ ^ 2 * t₁ + t₀ * t₁ ^ 2 + t₁ ^ 2 * t₂ + t₁ * t₂ ^ 2 +
          t₂ ^ 2 * t₀ + t₂ * t₀ ^ 2) := by
    dsimp [sum_t]; ring
  have hsos_nn : 0 ≤ (t₀ ^ 2 + t₁ ^ 2 + t₂ ^ 2) * sum_t - t₀ * t₁ * t₂ * 3 := by
    rw [hsos_id]; positivity
  linarith

/-- On a simplicial $3$-polytope `Q`, every vertex `v` belongs to exactly `Q.oneSkeleton.degree v`
facets (`(Q.facets.filter (v ∈ ·.vertices)).card = Q.oneSkeleton.degree v`). -/
theorem simplicial_incident_facets_card_eq_degree (Q : ConvexPolytope 3)
    (hSimp : IsSimplicialPolytope Q) (v : Q.Vertex) :
    (Q.facets.filter (fun F : Q.Facet ↦ v ∈ F.vertices)).card = Q.oneSkeleton.degree v := by
  -- Double-count pairs `(F, w)` with `F ∈ Q.facets`, `v ∈ F.vertices`, `w ∈ F.vertices.erase v`!
  set F_v := Q.facets.filter (fun F : Q.Facet ↦ v ∈ F.vertices)
  set N_v := Q.oneSkeleton.neighborFinset v
  have hsum_F : ∑ F ∈ F_v, (F.vertices.erase v).card = 2 * F_v.card := by
    have hcard2 : ∀ F ∈ F_v, (F.vertices.erase v).card = 2 := fun F hF ↦ by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hF).2, hSimp.facet_card_eq F]
    rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_w : ∑ w ∈ N_v,
      (F_v.filter (fun F ↦ w ∈ F.vertices.erase v)).card = 2 * N_v.card := by
    have hcard_w : ∀ w ∈ N_v, (F_v.filter (fun F ↦ w ∈ F.vertices.erase v)).card = 2 := by
      intro w hw
      have hadj : Q.oneSkeleton.Adj v w := (Q.oneSkeleton.mem_neighborFinset v w).mp hw
      have heq_f : F_v.filter (fun F ↦ w ∈ F.vertices.erase v) =
          Q.facets.filter (fun F : Q.Facet ↦ v ∈ F.vertices ∧ w ∈ F.vertices) := by
        ext F
        simp only [F_v, Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨hF, hvF⟩, _, hwF⟩ ↦ ⟨hF, hvF, hwF⟩,
          fun ⟨hF, hvF, hwF⟩ ↦ ⟨⟨hF, hvF⟩, hadj.ne.symm, hwF⟩⟩
      rw [heq_f]
      exact dim3_edge_incident_facets_card Q hadj
    rw [Finset.sum_congr rfl hcard_w, Finset.sum_const, smul_eq_mul, mul_comm]
  have hdouble : ∑ F ∈ F_v, (F.vertices.erase v).card =
      ∑ w ∈ N_v, (F_v.filter (fun F ↦ w ∈ F.vertices.erase v)).card := by
    have hsub_Nv : ∀ F ∈ F_v, F.vertices.erase v ⊆ N_v := by
      intro F hF w hw
      obtain ⟨hw_ne, hwF⟩ := Finset.mem_erase.mp hw
      exact (Q.oneSkeleton.mem_neighborFinset v w).mpr
        (hSimp.adj_of_mem_facet (Finset.mem_filter.mp hF).2 hwF hw_ne.symm)
    calc ∑ F ∈ F_v, (F.vertices.erase v).card
        = ∑ F ∈ F_v, ∑ w ∈ N_v, (if w ∈ F.vertices.erase v then 1 else 0) := by
          refine Finset.sum_congr rfl fun F hF ↦ ?_
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr (hsub_Nv F hF)]
      _ = ∑ w ∈ N_v, ∑ F ∈ F_v, (if w ∈ F.vertices.erase v then 1 else 0) := Finset.sum_comm
      _ = ∑ w ∈ N_v, (F_v.filter (fun F ↦ w ∈ F.vertices.erase v)).card := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [Finset.card_filter]
  have h2eq : 2 * F_v.card = 2 * N_v.card := hsum_F.symm.trans (hdouble.trans hsum_w)
  have hdeg : N_v.card = Q.oneSkeleton.degree v := Q.oneSkeleton.card_neighborFinset_eq_degree v
  omega

/-- **Dual-Cap Tangent-Square Sandwich (`L1114, L1169–1171`)**:
1. For any `C : CanonicalMidsphere3 P` with `HasEdgeSegmentTangency` and `C.canCircumradius ≤ R₀`
   (`1 < R₀`), `∑ v, C.canTangentLen v ^ 2 ≤ 2 * R₀ * (R₀ + 1)`;
2. When `IsSimplicialPolytope C.P_can` and `C.P_can.oneSkeleton.maxDegree ≤ δ₀` (`3 ≤ δ₀`),
   `12 / (3 + 2 * δ₀) ≤ ∑ v, C.canTangentLen v ^ 2`. -/
theorem sum_canTangentLen_sq_bounds (hseg : C.HasEdgeSegmentTangency) :
    (∀ {R₀ : ℝ}, 1 < R₀ → C.canCircumradius ≤ R₀ →
      ∑ v : C.P_can.Vertex, C.canTangentLen v ^ 2 ≤ 2 * R₀ * (R₀ + 1)) ∧
    (IsSimplicialPolytope C.P_can → ∀ {δ₀ : ℕ}, 3 ≤ δ₀ →
      C.P_can.oneSkeleton.maxDegree ≤ δ₀ →
      12 / (3 + 2 * (δ₀ : ℝ)) ≤ ∑ v : C.P_can.Vertex, C.canTangentLen v ^ 2) := by
  let H_scale := RoundSphere.scaleHomeomorph 2 C.c C.r_mid_pos
  -- Pull back primal/dual caps to `RoundSphere 2 0 1` along `H_scale`:
  let U_pOpen (v : C.P_can.Vertex) : Set (RoundSphere 2 0 1) :=
    H_scale ⁻¹' C.primalVertexOpenCap v
  let U_pClosed (v : C.P_can.Vertex) : Set (RoundSphere 2 0 1) :=
    H_scale ⁻¹' C.primalVertexClosedCap v
  let U_dClosed (F : C.P_can.Facet) : Set (RoundSphere 2 0 1) :=
    H_scale ⁻¹' C.dualFacetClosedCap F
  have hUp_meas : ∀ v : C.P_can.Vertex,
      unitSphereProbMeasure 3 (U_pOpen v) =
        ENNReal.ofReal ((1 - (C.canVertexNormRatio v)⁻¹) / 2) ∧
      unitSphereProbMeasure 3 (U_pClosed v) =
        ENNReal.ofReal ((1 - (C.canVertexNormRatio v)⁻¹) / 2) := by
    intro v
    have hv_gt : C.r_mid < ‖v.1 - C.c‖ := by
        simpa [dist_eq_norm] using C.r_mid_lt_dist_vertex_center v
    have hv_pos : 0 < ‖v.1 - C.c‖ := C.r_mid_pos.trans hv_gt
    let x_v : Euc 3 := ‖v.1 - C.c‖⁻¹ • (v.1 - C.c)
    have hxv_n : ‖x_v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
    have hs0 : 0 < (C.canVertexNormRatio v)⁻¹ := inv_pos.mpr (C.canVertexNormRatio_pos v)
    have hs1 : (C.canVertexNormRatio v)⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ (C.one_lt_canVertexNormRatio v)
    have hiff_open : U_pOpen v =
        {u : RoundSphere 2 0 1 | (C.canVertexNormRatio v)⁻¹ < ⟪x_v, u.coeEuc⟫} := by
      ext u
      simp only [U_pOpen, Set.mem_preimage, primalVertexOpenCap, Set.mem_ofPred_eq,
        H_scale, RoundSphere.scaleHomeomorph]
      change C.r_mid ^ 2 < ⟪(RoundSphere.scaleEquiv 2 C.c C.r_mid_pos u).coeEuc - C.c,
          v.1 - C.c⟫ ↔ _
      rw [RoundSphere.coeEuc_scaleEquiv, add_sub_cancel_left, real_inner_smul_left]
      have hlhs : C.r_mid ^ 2 = (C.r_mid * ‖v.1 - C.c‖) * (C.canVertexNormRatio v)⁻¹ := by
        dsimp [canVertexNormRatio]; rw [dist_eq_norm]
        field_simp [C.r_mid_pos.ne', hv_pos.ne']
      have hrhs : C.r_mid * ⟪u.coeEuc, v.1 - C.c⟫ =
          (C.r_mid * ‖v.1 - C.c‖) * ⟪x_v, u.coeEuc⟫ := by
        dsimp [x_v]
        rw [real_inner_smul_left, real_inner_comm (v.1 - C.c) u.coeEuc]
        field_simp [hv_pos.ne']
      rw [hlhs, hrhs]
      exact ⟨fun h ↦ lt_of_mul_lt_mul_left h (mul_pos C.r_mid_pos hv_pos).le,
        fun h ↦ mul_lt_mul_of_pos_left h (mul_pos C.r_mid_pos hv_pos)⟩
    have hiff_closed : U_pClosed v =
        {u : RoundSphere 2 0 1 | (C.canVertexNormRatio v)⁻¹ ≤ ⟪x_v, u.coeEuc⟫} := by
      ext u
      simp only [U_pClosed, Set.mem_preimage, primalVertexClosedCap, Set.mem_ofPred_eq,
        H_scale, RoundSphere.scaleHomeomorph]
      change C.r_mid ^ 2 ≤ ⟪(RoundSphere.scaleEquiv 2 C.c C.r_mid_pos u).coeEuc - C.c,
          v.1 - C.c⟫ ↔ _
      rw [RoundSphere.coeEuc_scaleEquiv, add_sub_cancel_left, real_inner_smul_left]
      have hlhs : C.r_mid ^ 2 = (C.r_mid * ‖v.1 - C.c‖) * (C.canVertexNormRatio v)⁻¹ := by
        dsimp [canVertexNormRatio]; rw [dist_eq_norm]
        field_simp [C.r_mid_pos.ne', hv_pos.ne']
      have hrhs : C.r_mid * ⟪u.coeEuc, v.1 - C.c⟫ =
          (C.r_mid * ‖v.1 - C.c‖) * ⟪x_v, u.coeEuc⟫ := by
        dsimp [x_v]
        rw [real_inner_smul_left, real_inner_comm (v.1 - C.c) u.coeEuc]
        field_simp [hv_pos.ne']
      rw [hlhs, hrhs]
      exact ⟨fun h ↦ le_of_mul_le_mul_left h (mul_pos C.r_mid_pos hv_pos),
        fun h ↦ mul_le_mul_of_nonneg_left h (mul_pos C.r_mid_pos hv_pos).le⟩
    rw [hiff_open, hiff_closed]
    exact unitSphereProbMeasure_halfspace_caps hxv_n hs0 hs1
  have huniv_prob : unitSphereProbMeasure 3 Set.univ = 1 := by
    have : IsProbabilityMeasure (unitSphereProbMeasure 3) :=
      isProbabilityMeasure_unitSphereProbMeasure (by decide)
    exact measure_univ
  refine ⟨?_, ?_⟩
  · -- Part 1: Upper bound `∑ v, t_v ^ 2 ≤ 2 * R₀ * (R₀ + 1)` from pairwise disjoint open caps!
    intro R₀ hR₀ hR_can
    have hdisj_U : Pairwise fun u v : C.P_can.Vertex ↦ Disjoint (U_pOpen u) (U_pOpen v) :=
      fun u v huv ↦ (C.primalVertexOpenCap_pairwiseDisjoint hseg huv).preimage H_scale
    have hopen_U : ∀ v : C.P_can.Vertex, MeasurableSet (U_pOpen v) := fun v ↦ by
      have ho : IsOpen (U_pOpen v) := by
        show IsOpen {u : RoundSphere 2 0 1 | C.r_mid ^ 2 < ⟪(H_scale u).coeEuc - C.c, v.1 - C.c⟫}
        refine isOpen_lt continuous_const ?_
        have hcont_c : Continuous (fun u : RoundSphere 2 0 1 ↦ (H_scale u).coeEuc - C.c) :=
          ((continuous_subtype_val.comp RoundSphere.continuous_toSphere).comp
            H_scale.continuous).sub continuous_const
        exact hcont_c.inner continuous_const
      exact ho.measurableSet
    have hsum_le1 : ∑ v : C.P_can.Vertex, (1 - (C.canVertexNormRatio v)⁻¹) / 2 ≤ 1 := by
      have hbi : (∑ v ∈ (Finset.univ : Finset C.P_can.Vertex),
          unitSphereProbMeasure 3 (U_pOpen v)) =
          unitSphereProbMeasure 3 (⋃ v ∈ (Finset.univ : Finset C.P_can.Vertex), U_pOpen v) :=
        (measure_biUnion_finset (fun u _ v _ huv ↦ hdisj_U huv) (fun v _ ↦ hopen_U v)).symm
      have hle_u : unitSphereProbMeasure 3
          (⋃ v ∈ (Finset.univ : Finset C.P_can.Vertex), U_pOpen v) ≤ 1 :=
        huniv_prob ▸ measure_mono (Set.subset_univ _)
      rw [← hbi] at hle_u
      have hnn : ∀ v : C.P_can.Vertex, 0 ≤ (1 - (C.canVertexNormRatio v)⁻¹) / 2 := fun v ↦ by
        have := inv_lt_one_of_one_lt₀ (C.one_lt_canVertexNormRatio v)
        linarith
      have hsum_enn : (∑ v : C.P_can.Vertex, unitSphereProbMeasure 3 (U_pOpen v)) =
          ENNReal.ofReal (∑ v : C.P_can.Vertex, (1 - (C.canVertexNormRatio v)⁻¹) / 2) := by
        simp_rw [(hUp_meas _).1]
        exact (ENNReal.ofReal_sum_of_nonneg fun v _ ↦ hnn v).symm
      rw [hsum_enn, ← ENNReal.ofReal_one] at hle_u
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle_u
    have hterm_lb : ∀ v : C.P_can.Vertex,
        C.canTangentLen v ^ 2 / (2 * R₀ * (R₀ + 1)) ≤ (1 - (C.canVertexNormRatio v)⁻¹) / 2 := by
      intro v
      set R_v := C.canVertexNormRatio v
      have hRv_gt1 : 1 < R_v := C.one_lt_canVertexNormRatio v
      have hRv_pos : 0 < R_v := one_pos.trans hRv_gt1
      have hRv_le : R_v ≤ R₀ := (C.canVertexNormRatio_le_canCircumradius v).trans hR_can
      have hrew : (1 - R_v⁻¹) / 2 = C.canTangentLen v ^ 2 / (2 * R_v * (R_v + 1)) := by
        rw [C.sq_canTangentLen v]
        field_simp [hRv_pos.ne', (by linarith : R_v + 1 ≠ 0)]
        ring
      rw [hrew]
      refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
      nlinarith
    have hsum_div : (∑ v : C.P_can.Vertex, C.canTangentLen v ^ 2) / (2 * R₀ * (R₀ + 1)) ≤ 1 := by
      rw [Finset.sum_div]
      exact (Finset.sum_le_sum fun v _ ↦ hterm_lb v).trans hsum_le1
    exact (div_le_one (by positivity)).mp hsum_div
  · -- Part 2: Lower bound `12 / (3 + 2 * δ₀) ≤ ∑ v, t_v ^ 2` from covering + inradius!
    intro hSimp δ₀ hδ₀ hdeg
    have hUd_meas : ∀ F : C.P_can.Facet,
        unitSphereProbMeasure 3 (U_dClosed F) =
          ENNReal.ofReal ((1 - C.facetSupportRatio F) / 2) := by
      intro F
      obtain ⟨_, hs0, hs1⟩ := C.facetSupportDist_lt_r_mid hseg F
      have hiff : U_dClosed F =
          {u : RoundSphere 2 0 1 | C.facetSupportRatio F ≤ ⟪C.facetOutwardNormal F, u.coeEuc⟫} := by
        ext u
        simp only [U_dClosed, Set.mem_preimage, dualFacetClosedCap, Set.mem_ofPred_eq,
          H_scale, RoundSphere.scaleHomeomorph, facetSupportRatio]
        change C.facetSupportDist F ≤
          ⟪C.facetOutwardNormal F, (RoundSphere.scaleEquiv 2 C.c C.r_mid_pos u).coeEuc - C.c⟫ ↔ _
        rw [RoundSphere.coeEuc_scaleEquiv, add_sub_cancel_left, inner_smul_right,
          div_le_iff₀ C.r_mid_pos, mul_comm]
      rw [hiff]
      exact (unitSphereProbMeasure_halfspace_caps (C.norm_facetOutwardNormal F) hs0 hs1).2
    -- Covering `Set.univ ⊆ (⋃ v, U_pClosed v) ∪ (⋃ F ∈ facets, U_dClosed F)`:
    have hcov_U : (Set.univ : Set (RoundSphere 2 0 1)) ⊆
        (⋃ v ∈ (Finset.univ : Finset C.P_can.Vertex), U_pClosed v) ∪
          (⋃ F ∈ C.P_can.facets, U_dClosed F) := by
      intro u _
      have hm : H_scale u ∈ ⋃ v : C.P_can.Vertex, C.vertexStarCap v := by
        rw [C.vertexStarCap_iUnion_eq_univ]; trivial
      obtain ⟨v, hv_star⟩ := Set.mem_iUnion.mp hm
      rcases hv_star with hvp | hvd
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨v, Finset.mem_univ v, hvp⟩)
      · obtain ⟨F, hF_mem, hzF⟩ := Set.mem_iUnion₂.mp hvd
        exact Or.inr (Set.mem_iUnion₂.mpr ⟨F, (Finset.mem_filter.mp hF_mem).1, hzF⟩)
    have h1_le_sum : 1 ≤
        (∑ v : C.P_can.Vertex, (1 - (C.canVertexNormRatio v)⁻¹) / 2) +
          ∑ F ∈ C.P_can.facets, (1 - C.facetSupportRatio F) / 2 := by
      have hm1 : (1 : ℝ≥0∞) ≤
          (∑ v ∈ (Finset.univ : Finset C.P_can.Vertex), unitSphereProbMeasure 3 (U_pClosed v)) +
            ∑ F ∈ C.P_can.facets, unitSphereProbMeasure 3 (U_dClosed F) := by
        calc (1 : ℝ≥0∞) = unitSphereProbMeasure 3 Set.univ := huniv_prob.symm
          _ ≤ unitSphereProbMeasure 3
                ((⋃ v ∈ (Finset.univ : Finset C.P_can.Vertex), U_pClosed v) ∪
                  (⋃ F ∈ C.P_can.facets, U_dClosed F)) := measure_mono hcov_U
          _ ≤ unitSphereProbMeasure 3 (⋃ v ∈ (Finset.univ : Finset C.P_can.Vertex), U_pClosed v) +
                unitSphereProbMeasure 3 (⋃ F ∈ C.P_can.facets, U_dClosed F) :=
              measure_union_le _ _
          _ ≤ (∑ v ∈ (Finset.univ : Finset C.P_can.Vertex), unitSphereProbMeasure 3 (U_pClosed v)) +
                ∑ F ∈ C.P_can.facets, unitSphereProbMeasure 3 (U_dClosed F) :=
              add_le_add (measure_biUnion_finset_le _ _) (measure_biUnion_finset_le _ _)
      have hnn_p : ∀ v : C.P_can.Vertex, 0 ≤ (1 - (C.canVertexNormRatio v)⁻¹) / 2 := fun v ↦ by
        have := inv_lt_one_of_one_lt₀ (C.one_lt_canVertexNormRatio v); linarith
      have hnn_d : ∀ F : C.P_can.Facet, 0 ≤ (1 - C.facetSupportRatio F) / 2 := fun F ↦ by
        have := (C.facetSupportDist_lt_r_mid hseg F).2.2; linarith
      simp_rw [(hUp_meas _).2, hUd_meas] at hm1
      rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ hnn_p v),
        ← ENNReal.ofReal_sum_of_nonneg (fun F _ ↦ hnn_d F),
        ← ENNReal.ofReal_add (Finset.sum_nonneg fun v _ ↦ hnn_p v)
          (Finset.sum_nonneg fun F _ ↦ hnn_d F),
        ← ENNReal.ofReal_one] at hm1
      exact (ENNReal.ofReal_le_ofReal_iff
        (add_nonneg (Finset.sum_nonneg fun v _ ↦ hnn_p v)
          (Finset.sum_nonneg fun F _ ↦ hnn_d F))).mp hm1
    have hp_ub : ∀ v : C.P_can.Vertex,
        (1 - (C.canVertexNormRatio v)⁻¹) / 2 ≤ C.canTangentLen v ^ 2 / 4 := by
      intro v
      set R_v := C.canVertexNormRatio v
      have hRv_gt1 : 1 < R_v := C.one_lt_canVertexNormRatio v
      have hRv_pos : 0 < R_v := one_pos.trans hRv_gt1
      have hrew : (1 - R_v⁻¹) / 2 = C.canTangentLen v ^ 2 / (2 * R_v * (R_v + 1)) := by
        rw [C.sq_canTangentLen v]
        field_simp [hRv_pos.ne', (by linarith : R_v + 1 ≠ 0)]; ring
      rw [hrew]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by nlinarith)
    have hd_ub : ∀ F : C.P_can.Facet,
        (1 - C.facetSupportRatio F) / 2 ≤
          (1 / 6 : ℝ) * ∑ v ∈ F.vertices, C.canTangentLen v ^ 2 := by
      intro F
      obtain ⟨_, hs0, hs1⟩ := C.facetSupportDist_lt_r_mid hseg F
      have hc3 := hSimp.facet_card_eq F
      rw [Finset.card_eq_three] at hc3
      obtain ⟨u, v, w, huv, huw, hvw, hF_eq⟩ := hc3
      have hu : u ∈ F.vertices := hF_eq ▸ Finset.mem_insert_self u _
      have hv : v ∈ F.vertices := hF_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self v _)
      have hw : w ∈ F.vertices :=
        hF_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
      have hinr := (C.simplicial_facet_inradius_sq_eq hseg hSimp F hu hv hw huv huw hvw).2
      have h1s : 1 - C.facetSupportRatio F ≤ 1 - C.facetSupportRatio F ^ 2 := by nlinarith
      have hsum3 : ∑ q ∈ F.vertices, C.canTangentLen q ^ 2 =
          C.canTangentLen u ^ 2 + C.canTangentLen v ^ 2 + C.canTangentLen w ^ 2 := by
        rw [hF_eq, Finset.sum_insert (by simp [huv, huw]),
          Finset.sum_insert (by simp [hvw]), Finset.sum_singleton]
        ring
      rw [hsum3]
      linarith
    have hdouble_t : ∑ F ∈ C.P_can.facets, ∑ v ∈ F.vertices, C.canTangentLen v ^ 2 ≤
        (δ₀ : ℝ) * ∑ v : C.P_can.Vertex, C.canTangentLen v ^ 2 := by
      have hswap : ∑ F ∈ C.P_can.facets, ∑ v ∈ F.vertices, C.canTangentLen v ^ 2 =
          ∑ v : C.P_can.Vertex,
            ((C.P_can.facets.filter (fun F ↦ v ∈ F.vertices)).card : ℝ) * C.canTangentLen v ^ 2 :=
                by
        calc ∑ F ∈ C.P_can.facets, ∑ v ∈ F.vertices, C.canTangentLen v ^ 2
            = ∑ F ∈ C.P_can.facets, ∑ v : C.P_can.Vertex,
                (if v ∈ F.vertices then C.canTangentLen v ^ 2 else 0) := by
              refine Finset.sum_congr rfl fun F _ ↦ ?_
              rw [← Finset.sum_filter, Finset.filter_univ_mem]
          _ = ∑ v : C.P_can.Vertex, ∑ F ∈ C.P_can.facets,
                (if v ∈ F.vertices then C.canTangentLen v ^ 2 else 0) := Finset.sum_comm
          _ = ∑ v : C.P_can.Vertex,
                ((C.P_can.facets.filter (fun F ↦ v ∈ F.vertices)).card : ℝ) *
                  C.canTangentLen v ^ 2 := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [simplicial_incident_facets_card_eq_degree C.P_can hSimp v]
      exact_mod_cast (C.P_can.oneSkeleton.degree_le_maxDegree v).trans hdeg
    have hcomb : 1 ≤ ((3 + 2 * (δ₀ : ℝ)) / 12) * ∑ v : C.P_can.Vertex, C.canTangentLen v ^ 2 := by
      have h1 : ∑ v : C.P_can.Vertex, (1 - (C.canVertexNormRatio v)⁻¹) / 2 ≤
          (1 / 4 : ℝ) * ∑ v : C.P_can.Vertex, C.canTangentLen v ^ 2 := by
        calc ∑ v : C.P_can.Vertex, (1 - (C.canVertexNormRatio v)⁻¹) / 2
            ≤ ∑ v : C.P_can.Vertex, C.canTangentLen v ^ 2 / 4 := Finset.sum_le_sum fun v _ ↦ hp_ub v
          _ = (1 / 4 : ℝ) * ∑ v : C.P_can.Vertex, C.canTangentLen v ^ 2 := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have h2 : ∑ F ∈ C.P_can.facets, (1 - C.facetSupportRatio F) / 2 ≤
          ((δ₀ : ℝ) / 6) * ∑ v : C.P_can.Vertex, C.canTangentLen v ^ 2 := by
        calc ∑ F ∈ C.P_can.facets, (1 - C.facetSupportRatio F) / 2
            ≤ ∑ F ∈ C.P_can.facets, (1 / 6 : ℝ) * ∑ v ∈ F.vertices, C.canTangentLen v ^ 2 :=
              Finset.sum_le_sum fun F _ ↦ hd_ub F
          _ = (1 / 6 : ℝ) * ∑ F ∈ C.P_can.facets, ∑ v ∈ F.vertices, C.canTangentLen v ^ 2 :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (1 / 6 : ℝ) * ((δ₀ : ℝ) * ∑ v : C.P_can.Vertex, C.canTangentLen v ^ 2) :=
              mul_le_mul_of_nonneg_left hdouble_t (by norm_num)
          _ = ((δ₀ : ℝ) / 6) * ∑ v : C.P_can.Vertex, C.canTangentLen v ^ 2 := by ring
      linarith
    have hden_pos : 0 < 3 + 2 * (δ₀ : ℝ) := by positivity
    rw [div_le_iff₀ hden_pos]
    linarith

end CanonicalMidsphere3

/-- **Dual Facet Cap Disjointness, Bounded Overlap, and Tangent-Square Sandwich
(`lem_dual_facet_caps_disjoint`, `AlexandrovSpectralPolytopes-2026.tex` L1112–1114, L1158–1172)**:
for every canonical midsphere realization `C : CanonicalMidsphere3 P` with
`HasEdgeSegmentTangency`:
1. Every facet `F` has `0 < C.facetSupportRatio F < 1` (`0 < d_F < C.r_mid`), open plane disk
   `affineSpan ℝ F.carrier ∩ Metric.ball C.c C.r_mid ⊆ intrinsicInterior ℝ F.carrier`, pairwise
   disjoint open primal caps `{C.primalVertexOpenCap v}_v`, and pairwise disjoint open dual facet
   caps `{C.dualFacetOpenCap F}_F`;
2. The vertex-star caps `C.vertexStarCap v` cover `RoundSphere 2 C.c C.r_mid`, and when `C.P_can`
   is simplicial, overlap multiplicity is `≤ 4` (`≤ 8`) at every point;
3. Whenever `C.canCircumradius ≤ R₀` (`1 < R₀`), `∑ v, C.canTangentLen v ^ 2 ≤ 2 * R₀ * (R₀ + 1)`,
   and when `C.P_can` is simplicial with `C.P_can.oneSkeleton.maxDegree ≤ δ₀` (`3 ≤ δ₀`),
   `12 / (3 + 2 * δ₀) ≤ ∑ v, C.canTangentLen v ^ 2`. -/
theorem lem_dual_facet_caps_disjoint {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P)
    (hseg : C.HasEdgeSegmentTangency) :
    (∀ F : C.P_can.Facet,
      0 < C.facetSupportRatio F ∧ C.facetSupportRatio F < 1 ∧
      (affineSpan ℝ F.carrier : Set (Euc 3)) ∩ Metric.ball C.c C.r_mid ⊆
        intrinsicInterior ℝ F.carrier) ∧
    Pairwise (fun u v : C.P_can.Vertex ↦
      Disjoint (C.primalVertexOpenCap u) (C.primalVertexOpenCap v)) ∧
    Pairwise (fun F₁ F₂ : C.P_can.Facet ↦
      Disjoint (C.dualFacetOpenCap F₁) (C.dualFacetOpenCap F₂)) ∧
    (⋃ v : C.P_can.Vertex, C.vertexStarCap v) = Set.univ ∧
    (IsSimplicialPolytope C.P_can → ∀ z : RoundSphere 2 C.c C.r_mid,
      ((Finset.univ : Finset C.P_can.Vertex).filter (fun v ↦ z ∈ C.vertexStarCap v)).card ≤ 4 ∧
      ((Finset.univ : Finset C.P_can.Vertex).filter (fun v ↦ z ∈ C.vertexStarCap v)).card ≤ 8) ∧
    (∀ {R₀ : ℝ}, 1 < R₀ → C.canCircumradius ≤ R₀ →
      ∑ v : C.P_can.Vertex, C.canTangentLen v ^ 2 ≤ 2 * R₀ * (R₀ + 1)) ∧
    (IsSimplicialPolytope C.P_can → ∀ {δ₀ : ℕ}, 3 ≤ δ₀ →
      C.P_can.oneSkeleton.maxDegree ≤ δ₀ →
      12 / (3 + 2 * (δ₀ : ℝ)) ≤ ∑ v : C.P_can.Vertex, C.canTangentLen v ^ 2) := by
  obtain ⟨hub_t, hlb_t⟩ := C.sum_canTangentLen_sq_bounds hseg
  exact ⟨fun F ↦ ⟨(C.facetSupportDist_lt_r_mid hseg F).2.1,
      (C.facetSupportDist_lt_r_mid hseg F).2.2,
      (C.facetPlane_inter_ball_subset_intrinsicInterior hseg F).1⟩,
    C.primalVertexOpenCap_pairwiseDisjoint hseg,
    (C.dualFacetOpenCap_pairwiseDisjoint hseg).2,
    C.vertexStarCap_iUnion_eq_univ,
    fun hSimp z ↦ C.vertexStarCap_overlap_le_four hseg hSimp z,
    hub_t,
    hlb_t⟩

/-! ### 3. Minimum Degree, Isomorphism Invariance, & Möbius-Centered Random-Walk Bound -/

/-- Every vertex of a $3$-connected finite simple graph has degree at least `3`. -/
theorem SimpleGraph.IsThreeConnected.three_le_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsThreeConnected) (u : V) :
    3 ≤ G.degree u := by
  by_contra hlt
  push Not at hlt
  set S := G.neighborFinset u
  have hS_le2 : S.card ≤ 2 := by rw [G.card_neighborFinset_eq_degree u]; omega
  have hcard_ins : (insert u S).card ≤ 3 :=
    (Finset.card_insert_le u S).trans (by omega)
  have hcompl_pos : 0 < (Finset.univ \ insert u S).card := by
    have hunion : (Finset.univ \ insert u S) ∪ insert u S = Finset.univ :=
      Finset.sdiff_union_of_subset (Finset.subset_univ _)
    have hle : Fintype.card V ≤ (Finset.univ \ insert u S).card + (insert u S).card := by
      calc Fintype.card V = ((Finset.univ \ insert u S) ∪ insert u S).card := by
            rw [hunion, Finset.card_univ]
        _ ≤ _ := Finset.card_union_le _ _
    have h4 := hG.1
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hcompl_pos
  have hw_not_ins : w ∉ insert u S := (Finset.mem_sdiff.mp hw).2
  have hwu : w ≠ u := fun h ↦ hw_not_ins (h ▸ Finset.mem_insert_self u S)
  have hw_not_S : w ∉ S := fun h ↦ hw_not_ins (Finset.mem_insert_of_mem h)
  have hu_not_S : u ∉ S := fun h ↦ G.loopless.irrefl u ((G.mem_neighborFinset u u).mp h)
  have hconn := hG.2 S hS_le2
  obtain ⟨p⟩ := hconn ⟨u, hu_not_S⟩ ⟨w, hw_not_S⟩
  cases p with
  | nil => exact hwu rfl
  | @cons _ z _ hadj _ =>
    exact z.2 ((G.mem_neighborFinset u z.1).mpr hadj)

/-- Universal reversible random-walk spectral gap upper bound `spectralGapRW Q ≤ 2` (`1 ≤ d`), and
isomorphism invariance `spectralGapRW P₁ = spectralGapRW P₂` under `P₁.oneSkeleton ≃g
P₂.oneSkeleton`.
-/
theorem spectralGapRW_le_two_and_iso {d₁ d₂ : ℕ} (P₁ : ConvexPolytope d₁) (hd₁ : 1 ≤ d₁) :
    spectralGapRW P₁ ≤ 2 ∧
    (∀ (P₂ : ConvexPolytope d₂), 1 ≤ d₂ → (P₁.oneSkeleton ≃g P₂.oneSkeleton) →
      P₁.oneSkeleton.edgeFinset.card = P₂.oneSkeleton.edgeFinset.card ∧
      P₁.oneSkeleton.maxDegree = P₂.oneSkeleton.maxDegree ∧
      Fintype.card P₁.Vertex = Fintype.card P₂.Vertex ∧
      spectralGapRW P₁ = spectralGapRW P₂) := by
  obtain ⟨hstat_pos, hstat_sum, _, _, _, _, _⟩ := simpleRandomWalk_reversible_spec P₁ hd₁
  -- Part 1: `spectralGapRW P₁ ≤ 2`:
  have hcard2 : 2 ≤ Fintype.card P₁.Vertex := P₁.card_vertex_ge_two hd₁
  have : Nontrivial P₁.Vertex := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u₀, v₀, huv₀⟩ := exists_pair_ne P₁.Vertex
  let f₀ : P₁.Vertex → ℝ := fun v ↦ if v = u₀ then 1 else 0
  have hvar₀_pos : 0 < discreteVar P₁ (stationaryRW P₁) f₀ := by
    by_contra hnp
    push Not at hnp
    have hnn : ∀ v : P₁.Vertex, 0 ≤ (f₀ v - discreteMean P₁ (stationaryRW P₁) f₀) ^ 2 *
        stationaryRW P₁ v := fun v ↦ mul_nonneg (sq_nonneg _) (hstat_pos v).le
    have hall0 : ∀ v : P₁.Vertex,
        (f₀ v - discreteMean P₁ (stationaryRW P₁) f₀) ^ 2 * stationaryRW P₁ v = 0 := fun v ↦
      le_antisymm ((Finset.single_le_sum (fun w _ ↦ hnn w) (Finset.mem_univ v)).trans hnp) (hnn v)
    have heq_u : f₀ u₀ = discreteMean P₁ (stationaryRW P₁) f₀ :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (hall0 u₀)).resolve_right (hstat_pos
          u₀).ne'))
    have heq_v : f₀ v₀ = discreteMean P₁ (stationaryRW P₁) f₀ :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (hall0 v₀)).resolve_right (hstat_pos
          v₀).ne'))
    have h1 : f₀ u₀ = 1 := by simp [f₀]
    have h0 : f₀ v₀ = 0 := by simp [f₀, huv₀.symm]
    linarith
  have hdir_le_2var : ∀ f : P₁.Vertex → ℝ,
      graphDirichletForm P₁ (conductanceRW P₁) f ≤ 2 * discreteVar P₁ (stationaryRW P₁) f := by
    intro f
    set μ := discreteMean P₁ (stationaryRW P₁) f
    let g : P₁.Vertex → ℝ := fun v ↦ f v - μ
    have hdiff : ∀ u v : P₁.Vertex, (f u - f v) ^ 2 ≤ 2 * g u ^ 2 + 2 * g v ^ 2 := fun u v ↦ by
      have h1 : f u - f v = g u - g v := by dsimp [g]; ring
      rw [h1]
      nlinarith [sq_nonneg (g u + g v)]
    have hc_nn : ∀ u v : P₁.Vertex, 0 ≤ conductanceRW P₁ u v := fun u v ↦ by
      unfold conductanceRW; split_ifs <;> positivity
    have hsym_sum : ∑ u : P₁.Vertex, ∑ v ∈ P₁.oneSkeleton.neighborFinset u,
        conductanceRW P₁ u v * g v ^ 2 =
        ∑ v : P₁.Vertex, ∑ u ∈ P₁.oneSkeleton.neighborFinset v,
          conductanceRW P₁ v u * g v ^ 2 := by
      calc ∑ u : P₁.Vertex, ∑ v ∈ P₁.oneSkeleton.neighborFinset u, conductanceRW P₁ u v * g v ^ 2
          = ∑ u : P₁.Vertex, ∑ v : P₁.Vertex,
              (if P₁.oneSkeleton.Adj u v then conductanceRW P₁ u v * g v ^ 2 else 0) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext v; simp [SimpleGraph.mem_neighborFinset]
        _ = ∑ v : P₁.Vertex, ∑ u : P₁.Vertex,
              (if P₁.oneSkeleton.Adj u v then conductanceRW P₁ u v * g v ^ 2 else 0) :=
            Finset.sum_comm
        _ = ∑ v : P₁.Vertex, ∑ u ∈ P₁.oneSkeleton.neighborFinset v,
              conductanceRW P₁ v u * g v ^ 2 := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            have hcongr : ∀ u : P₁.Vertex,
                (if P₁.oneSkeleton.Adj u v then conductanceRW P₁ u v * g v ^ 2 else 0) =
                (if P₁.oneSkeleton.Adj v u then conductanceRW P₁ v u * g v ^ 2 else 0) := fun u ↦ by
              by_cases hadj : P₁.oneSkeleton.Adj u v
              · have hs : P₁.oneSkeleton.Adj v u := hadj.symm
                simp [conductanceRW, hadj, hs]
              · have hs : ¬ P₁.oneSkeleton.Adj v u := fun h ↦ hadj h.symm
                simp [hadj, hs]
            rw [Finset.sum_congr rfl fun u _ ↦ hcongr u, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext u; simp [SimpleGraph.mem_neighborFinset]
    have hdeg_stat : ∀ u : P₁.Vertex,
        ∑ v ∈ P₁.oneSkeleton.neighborFinset u, conductanceRW P₁ u v = stationaryRW P₁ u := by
      intro u
      have hconst : ∀ v ∈ P₁.oneSkeleton.neighborFinset u,
          conductanceRW P₁ u v = 1 / (2 * (P₁.oneSkeleton.edgeFinset.card : ℝ)) := fun v hv ↦ by
        simp [conductanceRW, (P₁.oneSkeleton.mem_neighborFinset u v).mp hv]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const,
        P₁.oneSkeleton.card_neighborFinset_eq_degree, nsmul_eq_mul]
      unfold stationaryRW; ring
    unfold graphDirichletForm
    calc (1 / 2 : ℝ) * ∑ u : P₁.Vertex, ∑ v ∈ P₁.oneSkeleton.neighborFinset u,
            conductanceRW P₁ u v * (f u - f v) ^ 2
        ≤ (1 / 2 : ℝ) * ∑ u : P₁.Vertex, ∑ v ∈ P₁.oneSkeleton.neighborFinset u,
            conductanceRW P₁ u v * (2 * g u ^ 2 + 2 * g v ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
              mul_le_mul_of_nonneg_left (hdiff u v) (hc_nn u v)) (by norm_num)
      _ = (∑ u : P₁.Vertex, (∑ v ∈ P₁.oneSkeleton.neighborFinset u,
          conductanceRW P₁ u v) * g u ^ 2) +
            (∑ u : P₁.Vertex, ∑ v ∈ P₁.oneSkeleton.neighborFinset u,
              conductanceRW P₁ u v * g v ^ 2) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
          rw [mul_add]
          congr 1
          · rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun u _ ↦ by ring
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun v _ ↦ by ring
      _ = 2 * discreteVar P₁ (stationaryRW P₁) f := by
          rw [hsym_sum]
          simp_rw [← Finset.sum_mul, hdeg_stat]
          unfold discreteVar
          rw [← two_mul]
          congr 1
          exact Finset.sum_congr rfl fun v _ ↦ by dsimp [g, μ]; ring
  have hle2 : spectralGapRW P₁ ≤ 2 := by
    have hq_le := (graphSpectralGap_mul_var_le P₁
      (fun u v hadj ↦ by simp only [conductanceRW, hadj, ↓reduceIte]; positivity)
      hstat_pos f₀).trans (hdir_le_2var f₀)
    exact le_of_mul_le_mul_right hq_le hvar₀_pos
  refine ⟨hle2, fun P₂ hd₂ e ↦ ?_⟩
  -- Part 2: Isomorphism invariance along `e : P₁.oneSkeleton ≃g P₂.oneSkeleton`:
  have hdeg_eq : ∀ u : P₁.Vertex, P₁.oneSkeleton.degree u = P₂.oneSkeleton.degree (e u) := by
    intro u
    rw [← P₁.oneSkeleton.card_neighborFinset_eq_degree,
      ← P₂.oneSkeleton.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun v _ ↦ e v) (fun v hv ↦ ?_) (fun v₁ _ v₂ _ h ↦ e.injective h)
      (fun w hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩)
    · exact (P₂.oneSkeleton.mem_neighborFinset (e u) (e v)).mpr
        (e.map_rel_iff.mpr ((P₁.oneSkeleton.mem_neighborFinset u v).mp hv))
    · exact (P₁.oneSkeleton.mem_neighborFinset u (e.symm w)).mpr
        (e.map_rel_iff.mp (by simpa using (P₂.oneSkeleton.mem_neighborFinset (e u) w).mp hw))
  have hedge_card : P₁.oneSkeleton.edgeFinset.card = P₂.oneSkeleton.edgeFinset.card := by
    have h1 := P₁.oneSkeleton.sum_degrees_eq_twice_card_edges
    have h2 := P₂.oneSkeleton.sum_degrees_eq_twice_card_edges
    have hsum_d : ∑ u : P₁.Vertex, P₁.oneSkeleton.degree u =
        ∑ w : P₂.Vertex, P₂.oneSkeleton.degree w := by
      simp_rw [hdeg_eq]
      exact Equiv.sum_comp e.toEquiv (fun w ↦ P₂.oneSkeleton.degree w)
    omega
  have hmax_deg : P₁.oneSkeleton.maxDegree = P₂.oneSkeleton.maxDegree := by
    apply le_antisymm
    · obtain ⟨u, hu⟩ := P₁.oneSkeleton.exists_maximal_degree_vertex
      rw [hu, hdeg_eq u]
      exact P₂.oneSkeleton.degree_le_maxDegree (e u)
    · obtain ⟨w, hw⟩ := P₂.oneSkeleton.exists_maximal_degree_vertex
      rw [hw, ← e.apply_symm_apply w, ← hdeg_eq (e.symm w)]
      exact P₁.oneSkeleton.degree_le_maxDegree (e.symm w)
  have hcard_V : Fintype.card P₁.Vertex = Fintype.card P₂.Vertex := Fintype.card_congr e.toEquiv
  have hstat_e : ∀ u : P₁.Vertex, stationaryRW P₁ u = stationaryRW P₂ (e u) := fun u ↦ by
    simp only [stationaryRW, hdeg_eq u, hedge_card]
  have hmean_e : ∀ f : P₂.Vertex → ℝ,
      discreteMean P₁ (stationaryRW P₁) (f ∘ e) = discreteMean P₂ (stationaryRW P₂) f := fun f ↦ by
    unfold discreteMean
    simp_rw [Function.comp_apply, hstat_e]
    exact Equiv.sum_comp e.toEquiv (fun w ↦ f w * stationaryRW P₂ w)
  have hvar_e : ∀ f : P₂.Vertex → ℝ,
      discreteVar P₁ (stationaryRW P₁) (f ∘ e) = discreteVar P₂ (stationaryRW P₂) f := fun f ↦ by
    unfold discreteVar
    simp_rw [Function.comp_apply, hmean_e f, hstat_e]
    exact Equiv.sum_comp e.toEquiv
      (fun w ↦ (f w - discreteMean P₂ (stationaryRW P₂) f) ^ 2 * stationaryRW P₂ w)
  have hdir_e : ∀ f : P₂.Vertex → ℝ,
      graphDirichletForm P₁ (conductanceRW P₁) (f ∘ e) =
        graphDirichletForm P₂ (conductanceRW P₂) f := fun f ↦ by
    unfold graphDirichletForm
    congr 1
    have hinner_u : ∀ u : P₁.Vertex,
        ∑ v ∈ P₁.oneSkeleton.neighborFinset u,
          conductanceRW P₁ u v * (f (e u) - f (e v)) ^ 2 =
        ∑ w ∈ P₂.oneSkeleton.neighborFinset (e u),
          conductanceRW P₂ (e u) w * (f (e u) - f w) ^ 2 := fun u ↦ by
      refine Finset.sum_bij (fun v _ ↦ e v) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
        (fun w hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩) (fun v hv ↦ ?_)
      · exact (P₂.oneSkeleton.mem_neighborFinset _ _).mpr
          (e.map_rel_iff.mpr ((P₁.oneSkeleton.mem_neighborFinset u v).mp hv))
      · exact (P₁.oneSkeleton.mem_neighborFinset u _).mpr
          (e.map_rel_iff.mp (by simpa using (P₂.oneSkeleton.mem_neighborFinset (e u) w).mp hw))
      · have hadj1 := (P₁.oneSkeleton.mem_neighborFinset u v).mp hv
        have hadj2 : P₂.oneSkeleton.Adj (e u) (e v) := e.map_rel_iff.mpr hadj1
        simp [conductanceRW, hadj1, hadj2, hedge_card]
    simp_rw [Function.comp_apply, hinner_u]
    exact Equiv.sum_comp e.toEquiv (fun u₂ ↦ ∑ w ∈ P₂.oneSkeleton.neighborFinset u₂,
      conductanceRW P₂ u₂ w * (f u₂ - f w) ^ 2)
  have hset_eq : graphRayleighSet P₁ (conductanceRW P₁) (stationaryRW P₁) =
      graphRayleighSet P₂ (conductanceRW P₂) (stationaryRW P₂) := by
    ext q
    simp only [graphRayleighSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨f₁, hv₁, rfl⟩
      let f₂ : P₂.Vertex → ℝ := f₁ ∘ e.symm
      have hf12 : f₂ ∘ e = f₁ := funext fun u ↦ by simp [f₂]
      exact ⟨f₂, by rwa [← hvar_e f₂, hf12], by rw [← hdir_e f₂, ← hvar_e f₂, hf12]⟩
    · rintro ⟨f₂, hv₂, rfl⟩
      exact ⟨f₂ ∘ e, by rwa [hvar_e f₂], by rw [hdir_e f₂, hvar_e f₂]⟩
  exact ⟨hedge_card, hmax_deg, hcard_V, congrArg sInf hset_eq⟩

section MobiusSpielmanTeng

/-- Möbius scalar height $H_v(w) := c_v (1 + \|w\|^2) - 2 \langle x_v, w \rangle$ (`c_v ∈ (0,
1)`). -/
private def mobiusCapH (x_v : Euc 3) (c_v : ℝ) (w : Euc 3) : ℝ :=
  c_v * (1 + ‖w‖ ^ 2) - 2 * ⟪x_v, w⟫

/-- Unnormalized Möbius cap axis $U_v(w) := (1 - \|w\|^2) x_v + 2(\langle x_v, w \rangle -
c_v) w$. -/
private def mobiusCapU (x_v : Euc 3) (c_v : ℝ) (w : Euc 3) : Euc 3 :=
  (1 - ‖w‖ ^ 2) • x_v + (2 * (⟪x_v, w⟫ - c_v)) • w

/-- Exact polynomial identity `‖U_v(w)‖ ^ 2 = H_v(w) ^ 2 + (1 - ‖w‖ ^ 2) ^ 2 * (1 - c_v ^ 2)`. -/
-- tier: T1
private theorem mobiusCapU_norm_sq {x_v : Euc 3} (hx : ‖x_v‖ = 1) (c_v : ℝ) (w : Euc 3) :
    ‖mobiusCapU x_v c_v w‖ ^ 2 =
      mobiusCapH x_v c_v w ^ 2 + (1 - ‖w‖ ^ 2) ^ 2 * (1 - c_v ^ 2) := by
  dsimp [mobiusCapU, mobiusCapH]
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, hx, one_pow, mul_one, real_inner_smul_left,
    inner_smul_right]
  ring

/-- Exact Fréchet derivative of the single-cap hyperbolic signed-distance term
`w ↦ Real.log (‖U_v(w)‖ + H_v(w)) - Real.log (1 - ‖w‖ ^ 2)` on `Metric.ball (0 : Euc 3) 1`:
its derivative equals `-(2 / (1 - ‖w‖ ^ 2)) • toDual ℝ (Euc 3) (‖U_v(w)‖⁻¹ • U_v(w))`! -/
private theorem hasFDerivAt_mobiusCapTerm {x_v : Euc 3} (hx : ‖x_v‖ = 1)
    {c_v : ℝ} (hc0 : 0 < c_v) (hc1 : c_v < 1) {w : Euc 3} (hw : ‖w‖ < 1) :
    let U := mobiusCapU x_v c_v w
    0 < ‖U‖ ∧ 0 < ‖U‖ + mobiusCapH x_v c_v w ∧
    HasFDerivAt (fun z : Euc 3 ↦
        Real.log (‖mobiusCapU x_v c_v z‖ + mobiusCapH x_v c_v z) - Real.log (1 - ‖z‖ ^ 2))
      ((-(2 / (1 - ‖w‖ ^ 2))) • InnerProductSpace.toDual ℝ (Euc 3) (‖U‖⁻¹ • U)) w := by
  set U := mobiusCapU x_v c_v w
  set H := mobiusCapH x_v c_v w
  have h1r2_pos : 0 < 1 - ‖w‖ ^ 2 := by
    have : ‖w‖ ^ 2 < 1 := (pow_lt_pow_left₀ hw (norm_nonneg w) two_ne_zero).trans_eq (one_pow 2)
    linarith
  have hs2_pos : 0 < 1 - c_v ^ 2 := by nlinarith
  have hU_sq_eq : ‖U‖ ^ 2 = H ^ 2 + (1 - ‖w‖ ^ 2) ^ 2 * (1 - c_v ^ 2) :=
    mobiusCapU_norm_sq hx c_v w
  have hpos_rem : 0 < (1 - ‖w‖ ^ 2) ^ 2 * (1 - c_v ^ 2) :=
    mul_pos (sq_pos_of_pos h1r2_pos) hs2_pos
  have hU_sq_pos : 0 < ‖U‖ ^ 2 := by rw [hU_sq_eq]; linarith [sq_nonneg H]
  have hU_pos : 0 < ‖U‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp (sq_pos_iff.mp hU_sq_pos))
  have hUH_pos : 0 < ‖U‖ + H := by
    have hgt : H ^ 2 < ‖U‖ ^ 2 := by rw [hU_sq_eq]; linarith
    have habs : |H| < ‖U‖ := (sq_lt_sq.mp hgt).trans_eq (abs_of_pos hU_pos)
    linarith [neg_le_abs H]
  refine ⟨hU_pos, hUH_pos, ?_⟩
  -- Derivative of `z ↦ ‖z‖ ^ 2` at `w` is `2 • toDual ℝ (Euc 3) w`:
  let p₀ : Euc 3 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  let p₁ : Euc 3 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 3)
  let p₂ : Euc 3 →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  have hnsq_eq : (fun z : Euc 3 ↦ ‖z‖ ^ 2) = fun z ↦ p₀ z ^ 2 + p₁ z ^ 2 + p₂ z ^ 2 := by
    ext z
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [p₀, p₁, p₂, Real.norm_eq_abs, sq_abs]
  let L_w : Euc 3 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Euc 3) w
  let L_x : Euc 3 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Euc 3) x_v
  have hd_nsq : HasFDerivAt (fun z : Euc 3 ↦ ‖z‖ ^ 2) ((2 : ℝ) • L_w) w := by
    rw [hnsq_eq]
    refine (((p₀.hasFDerivAt.pow 2).add (p₁.hasFDerivAt.pow 2)).add
      (p₂.hasFDerivAt.pow 2)).congr_fderiv ?_
    ext u
    have hlu : L_w u = ⟪w, u⟫ := rfl
    simp [p₀, p₁, p₂, hlu, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  have hd_1mr2 : HasFDerivAt (fun z : Euc 3 ↦ 1 - ‖z‖ ^ 2) ((-(2 : ℝ)) • L_w) w :=
    ((hasFDerivAt_const (1 : ℝ) w).sub hd_nsq).congr_fderiv (by ext u; simp)
  have hd_H : HasFDerivAt (mobiusCapH x_v c_v) ((2 * c_v) • L_w - (2 : ℝ) • L_x) w := by
    unfold mobiusCapH
    have h1 := ((hasFDerivAt_const (1 : ℝ) w).add hd_nsq).const_mul c_v
    have h2 := L_x.hasFDerivAt (x := w) |>.const_mul (2 : ℝ)
    exact (h1.sub h2).congr_fderiv (by ext u; simp; ring)
  -- Express `z ↦ ‖mobiusCapU x_v c_v z‖` via `Real.sqrt (H(z)^2 + (1 - ‖z‖^2)^2 * (1 - c_v^2))`:
  have hnormU_fn : (fun z : Euc 3 ↦ ‖mobiusCapU x_v c_v z‖) =
      fun z ↦ Real.sqrt (mobiusCapH x_v c_v z ^ 2 + (1 - ‖z‖ ^ 2) ^ 2 * (1 - c_v ^ 2)) := by
    ext z
    rw [← mobiusCapU_norm_sq hx c_v z, Real.sqrt_sq (norm_nonneg _)]
  have hd_rad : HasFDerivAt
      (fun z : Euc 3 ↦ mobiusCapH x_v c_v z ^ 2 + (1 - ‖z‖ ^ 2) ^ 2 * (1 - c_v ^ 2))
      ((2 * H) • ((2 * c_v) • L_w - (2 : ℝ) • L_x) +
        (2 * (1 - ‖w‖ ^ 2) * (1 - c_v ^ 2)) • ((-(2 : ℝ)) • L_w)) w := by
    have h1 := hd_H.pow 2
    have h2 := (hd_1mr2.pow 2).mul_const (1 - c_v ^ 2)
    exact (h1.add h2).congr_fderiv (by ext u; simp; ring)
  have hrad_val : H ^ 2 + (1 - ‖w‖ ^ 2) ^ 2 * (1 - c_v ^ 2) = ‖U‖ ^ 2 := hU_sq_eq.symm
  have hd_normU : HasFDerivAt (fun z : Euc 3 ↦ ‖mobiusCapU x_v c_v z‖)
      (‖U‖⁻¹ • (H • ((2 * c_v) • L_w - (2 : ℝ) • L_x) -
        (2 * (1 - ‖w‖ ^ 2) * (1 - c_v ^ 2)) • L_w)) w := by
    rw [hnormU_fn]
    have hsq := hd_rad.sqrt (hrad_val.symm ▸ hU_sq_pos.ne')
    refine hsq.congr_fderiv ?_
    rw [hrad_val, Real.sqrt_sq hU_pos.le]
    ext u
    simp only [smul_apply, add_apply, sub_apply, smul_eq_mul]
    field_simp [hU_pos.ne']; ring
  have hd_log1 : HasFDerivAt (fun z : Euc 3 ↦ Real.log (‖mobiusCapU x_v c_v z‖ + mobiusCapH x_v
      c_v z))
      ((‖U‖ + H)⁻¹ •
        (‖U‖⁻¹ • (H • ((2 * c_v) • L_w - (2 : ℝ) • L_x) -
          (2 * (1 - ‖w‖ ^ 2) * (1 - c_v ^ 2)) • L_w) +
          ((2 * c_v) • L_w - (2 : ℝ) • L_x))) w :=
    (hd_normU.add hd_H).log hUH_pos.ne'
  have hd_log2 : HasFDerivAt (fun z : Euc 3 ↦ Real.log (1 - ‖z‖ ^ 2))
      ((1 - ‖w‖ ^ 2)⁻¹ • ((-(2 : ℝ)) • L_w)) w :=
    hd_1mr2.log h1r2_pos.ne'
  refine (hd_log1.sub hd_log2).congr_fderiv ?_
  -- Verify the exact vector cancellation at any test vector `u : Euc 3`!
  ext u
  have hL_U : (InnerProductSpace.toDual ℝ (Euc 3) (‖U‖⁻¹ • U)) u =
      ‖U‖⁻¹ * ((1 - ‖w‖ ^ 2) * L_x u + 2 * (⟪x_v, w⟫ - c_v) * L_w u) := by
    change ⟪‖U‖⁻¹ • U, u⟫ = _
    dsimp only [U, mobiusCapU, L_x, L_w]
    rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rfl
  simp only [sub_apply, smul_apply, add_apply, smul_eq_mul, hL_U]
  -- Multiply both sides by `(‖U‖ + H) * ‖U‖ * (1 - ‖w‖ ^ 2) ≠ 0` and use `‖U‖^2 - H^2 = ...`!
  have hden_ne : (‖U‖ + H) * ‖U‖ * (1 - ‖w‖ ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hUH_pos.ne' hU_pos.ne') h1r2_pos.ne'
  apply mul_right_cancel₀ hden_ne
  have hH_def : H = c_v * (1 + ‖w‖ ^ 2) - 2 * ⟪x_v, w⟫ := rfl
  field_simp [hUH_pos.ne', hU_pos.ne', h1r2_pos.ne']
  ring_nf
  rw [hU_sq_eq, hH_def]
  ring

private theorem finset_pow_card_le_prod {α : Type*} (S : Finset α) {c : ℝ} {f : α → ℝ}
    (hc : 0 ≤ c) (hle : ∀ x ∈ S, c ≤ f x) : c ^ S.card ≤ ∏ x ∈ S, f x := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.card_cons, pow_succ', Finset.prod_cons]
    exact mul_le_mul (hle a (Finset.mem_cons_self a s))
      (ih fun x hx ↦ hle x (Finset.mem_cons_of_mem hx)) (pow_nonneg hc _)
      (hc.trans (hle a (Finset.mem_cons_self a s)))

private lemma exists_boundary_margin_of_cap_card_le_two {P : ConvexPolytope 3}
    (C : CanonicalMidsphere3 P) (hseg : C.HasEdgeSegmentTangency)
    (hcard5 : 5 ≤ Fintype.card C.P_can.Vertex) :
    let x_v (v : C.P_can.Vertex) : Euc 3 := ‖v.1 - C.c‖⁻¹ • (v.1 - C.c)
    let c_v (v : C.P_can.Vertex) : ℝ := (CanonicalMidsphere3.canVertexNormRatio C v)⁻¹
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ z ∈ Metric.sphere (0 : Euc 3) 1,
      ((Finset.univ : Finset C.P_can.Vertex).filter (fun v ↦ c_v v - ⟪x_v v, z⟫ < η)).card ≤ 2 := by
  intro x_v c_v
  let F3 : Finset (Finset C.P_can.Vertex) :=
    (Finset.univ : Finset C.P_can.Vertex).powersetCard 3
  have hF3_ne : F3.Nonempty := by
    obtain ⟨S, _, hSc⟩ := Finset.exists_subset_card_eq
      (show 3 ≤ (Finset.univ : Finset C.P_can.Vertex).card by rw [Finset.card_univ]; omega)
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hSc⟩⟩
  have hS_ne : ∀ S ∈ F3, S.Nonempty := fun S hS ↦
    Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hS).2]; decide)
  let g_F3 (z : Euc 3) : ℝ :=
    F3.attach.inf' (Finset.attach_nonempty_iff.mpr hF3_ne) fun S ↦
      S.1.sup' (hS_ne S.1 S.2) (fun v ↦ c_v v - ⟪x_v v, z⟫)
  have hg_cont : Continuous g_F3 := by
    refine Continuous.finset_inf'_apply _ fun S _ ↦ ?_
    exact Continuous.finset_sup'_apply _ fun v _ ↦
      continuous_const.sub (continuous_const.inner continuous_id')
  have hg_pos_on_sph : ∀ z ∈ Metric.sphere (0 : Euc 3) 1, 0 < g_F3 z := by
    intro z hz
    dsimp [g_F3]
    rw [Finset.lt_inf'_iff]
    rintro ⟨S, hS_mem⟩ _
    rw [Finset.lt_sup'_iff]
    by_contra hall_le
    push Not at hall_le
    have hz_n : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    let z_rs : RoundSphere 2 C.c C.r_mid := RoundSphere.ofSphere ⟨C.c + C.r_mid • z, by
      rw [Metric.mem_sphere, dist_self_add_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos C.r_mid_pos, hz_n, mul_one]⟩
    have hS_sub : S ⊆ Finset.univ.filter (fun v ↦ z_rs ∈ C.primalVertexClosedCap v) := by
      intro v hvS
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ v, ?_⟩
      have hle := hall_le v hvS
      have hv_pos : 0 < ‖v.1 - C.c‖ :=
        C.r_mid_pos.trans (by simpa [dist_eq_norm] using C.r_mid_lt_dist_vertex_center v)
      change C.r_mid ^ 2 ≤ ⟪(C.c + C.r_mid • z) - C.c, v.1 - C.c⟫
      rw [add_sub_cancel_left]
      have hcv_le : (CanonicalMidsphere3.canVertexNormRatio C v)⁻¹ ≤ ⟪x_v v, z⟫ := by linarith
      have hm := mul_le_mul_of_nonneg_left hcv_le (mul_pos C.r_mid_pos hv_pos).le
      have hlhs : C.r_mid * ‖v.1 - C.c‖ * (CanonicalMidsphere3.canVertexNormRatio C v)⁻¹ =
          C.r_mid ^ 2 := by
        dsimp [CanonicalMidsphere3.canVertexNormRatio]; rw [dist_eq_norm]
        field_simp [C.r_mid_pos.ne', hv_pos.ne']
      have hrhs : C.r_mid * ‖v.1 - C.c‖ * ⟪x_v v, z⟫ = ⟪C.r_mid • z, v.1 - C.c⟫ := by
        dsimp [x_v]
        rw [real_inner_smul_left, real_inner_smul_left, real_inner_comm z (v.1 - C.c)]
        field_simp [hv_pos.ne']
      linarith
    have hc3 : S.card = 3 := (Finset.mem_powersetCard.mp hS_mem).2
    have hle2 := (C.closedPrimalCap_card_le_two hseg z_rs).1
    have := (hc3 ▸ Finset.card_le_card hS_sub).trans hle2
    omega
  have hsph_ne : (Metric.sphere (0 : Euc 3) 1).Nonempty :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨z_min, hz_min_sph, hz_min_is⟩ :=
    (isCompact_sphere (0 : Euc 3) 1).exists_isMinOn hsph_ne hg_cont.continuousOn
  refine ⟨min 1 (g_F3 z_min), lt_min zero_lt_one (hg_pos_on_sph z_min hz_min_sph),
    min_le_left _ _, ?_⟩
  intro z hz
  by_contra hgt2
  obtain ⟨S, hS_sub, hSc⟩ := Finset.exists_subset_card_eq (not_le.mp hgt2)
  have hS_F3 : S ∈ F3 := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hSc⟩
  have hg_lt : g_F3 z < min 1 (g_F3 z_min) := by
    have hle_S : g_F3 z ≤ S.sup' (hS_ne S hS_F3) (fun v ↦ c_v v - ⟪x_v v, z⟫) :=
      Finset.inf'_le _ (Finset.mem_attach _ ⟨S, hS_F3⟩)
    have hlt_S : S.sup' (hS_ne S hS_F3) (fun v ↦ c_v v - ⟪x_v v, z⟫) <
        min 1 (g_F3 z_min) := by
      rw [Finset.sup'_lt_iff]
      exact fun v hv ↦ (Finset.mem_filter.mp (hS_sub hv)).2
    exact hle_S.trans_lt hlt_S
  have hmin_le : g_F3 z_min ≤ g_F3 z := hz_min_is hz
  have : min 1 (g_F3 z_min) ≤ g_F3 z_min := min_le_right 1 _
  linarith

private lemma exists_mobius_centering_point {ι : Type*} [Fintype ι] [Nonempty ι]
    (hcard5 : 5 ≤ Fintype.card ι)
    (x_v : ι → Euc 3) (hxv_n : ∀ v : ι, ‖x_v v‖ = 1)
    (c_v : ι → ℝ) (hcv_Ioo : ∀ v : ι, c_v v ∈ Set.Ioo (0 : ℝ) 1)
    {η : ℝ} (hη_pos : 0 < η)
    (hcard_bad_le2 : ∀ z ∈ Metric.sphere (0 : Euc 3) 1,
      ((Finset.univ : Finset ι).filter (fun v ↦ c_v v - ⟪x_v v, z⟫ < η)).card ≤ 2) :
    ∃ w_min : Euc 3, ‖w_min‖ < 1 ∧
      ∑ v : ι, ‖mobiusCapU (x_v v) (c_v v) w_min‖⁻¹ • mobiusCapU (x_v v) (c_v v) w_min = 0 := by
  classical
  let Φ (w : Euc 3) : ℝ :=
    ∑ v : ι,
      (Real.log (‖mobiusCapU (x_v v) (c_v v) w‖ + mobiusCapH (x_v v) (c_v v) w) -
        Real.log (1 - ‖w‖ ^ 2))
  obtain ⟨s2_min, hs2_min_pos, hs2_min_le⟩ :
      ∃ s2_min : ℝ, 0 < s2_min ∧ ∀ v : ι, s2_min ≤ 1 - c_v v ^ 2 := by
    refine ⟨(Finset.univ : Finset ι).inf' Finset.univ_nonempty (fun v ↦ 1 - c_v v ^ 2),
      ?_, fun v ↦ Finset.inf'_le _ (Finset.mem_univ v)⟩
    rw [Finset.lt_inf'_iff]
    intro v _
    obtain ⟨h0, h1⟩ := hcv_Ioo v
    nlinarith
  have hs2_min_le1 : s2_min ≤ 1 := by
    obtain ⟨u₀_s⟩ := ‹Nonempty ι›
    exact (hs2_min_le u₀_s).trans (sub_le_self 1 (sq_nonneg _))
  let fac_v (v : ι) (w : Euc 3) : ℝ :=
    (‖mobiusCapU (x_v v) (c_v v) w‖ + mobiusCapH (x_v v) (c_v v) w) / (1 - ‖w‖ ^ 2)
  have hfac_bad_lb : ∀ (v : ι) {w : Euc 3}, ‖w‖ < 1 →
      (s2_min / 9) * (1 - ‖w‖ ^ 2) ≤ fac_v v w := by
    intro v w hw
    obtain ⟨hc0, hc1⟩ := hcv_Ioo v
    have h1r2_pos : 0 < 1 - ‖w‖ ^ 2 := by
      have : ‖w‖ ^ 2 < 1 :=
        (pow_lt_pow_left₀ hw (norm_nonneg w) two_ne_zero).trans_eq (one_pow 2)
      linarith
    have hcs : |⟪x_v v, w⟫| ≤ 1 := by
      calc |⟪x_v v, w⟫| ≤ ‖x_v v‖ * ‖w‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * 1 := by rw [hxv_n v]; linarith
        _ = 1 := one_mul 1
    have hH_abs : |mobiusCapH (x_v v) (c_v v) w| ≤ 4 := by
      dsimp only [mobiusCapH]
      obtain ⟨h1, h2⟩ := abs_le.mp hcs
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg ‖w‖]
    have hU_le5 : ‖mobiusCapU (x_v v) (c_v v) w‖ ≤ 5 := by
      dsimp only [mobiusCapU]
      have hn1 : ‖(1 - ‖w‖ ^ 2) • x_v v‖ = 1 - ‖w‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1r2_pos, hxv_n v, mul_one]
      have hn2 : ‖(2 * (⟪x_v v, w⟫ - c_v v)) • w‖ = |2 * (⟪x_v v, w⟫ - c_v v)| * ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs]
      calc ‖(1 - ‖w‖ ^ 2) • x_v v + (2 * (⟪x_v v, w⟫ - c_v v)) • w‖
          ≤ ‖(1 - ‖w‖ ^ 2) • x_v v‖ + ‖(2 * (⟪x_v v, w⟫ - c_v v)) • w‖ := norm_add_le _ _
        _ = (1 - ‖w‖ ^ 2) + |2 * (⟪x_v v, w⟫ - c_v v)| * ‖w‖ := by rw [hn1, hn2]
        _ ≤ 1 + 4 * 1 := by
            obtain ⟨h1, h2⟩ := abs_le.mp hcs
            have habs4 : |2 * (⟪x_v v, w⟫ - c_v v)| ≤ 4 := by
              rw [abs_le]; constructor <;> linarith
            have : |2 * (⟪x_v v, w⟫ - c_v v)| * ‖w‖ ≤ 4 * 1 :=
              mul_le_mul habs4 hw.le (norm_nonneg w) (by norm_num)
            nlinarith [sq_nonneg ‖w‖]
        _ = 5 := by norm_num
    have hdiff_le9 : ‖mobiusCapU (x_v v) (c_v v) w‖ - mobiusCapH (x_v v) (c_v v) w ≤ 9 := by
      linarith [(abs_le.mp hH_abs).1]
    have hdiff_pos : 0 < ‖mobiusCapU (x_v v) (c_v v) w‖ - mobiusCapH (x_v v) (c_v v) w := by
      obtain ⟨hU_pos, _, _⟩ := hasFDerivAt_mobiusCapTerm (hxv_n v) hc0 hc1 hw
      have hsq := mobiusCapU_norm_sq (hxv_n v) (c_v v) w
      have hs2_v : 0 < 1 - c_v v ^ 2 := by nlinarith
      have hlt_sq : mobiusCapH (x_v v) (c_v v) w ^ 2 < ‖mobiusCapU (x_v v) (c_v v) w‖ ^ 2 := by
        rw [hsq]; nlinarith [mul_pos (sq_pos_of_pos h1r2_pos) hs2_v]
      have hlt : mobiusCapH (x_v v) (c_v v) w < ‖mobiusCapU (x_v v) (c_v v) w‖ :=
        (le_abs_self _).trans_lt ((sq_lt_sq.mp hlt_sq).trans_eq (abs_of_pos hU_pos))
      linarith
    have hrew : fac_v v w =
        (1 - ‖w‖ ^ 2) * (1 - c_v v ^ 2) /
          (‖mobiusCapU (x_v v) (c_v v) w‖ - mobiusCapH (x_v v) (c_v v) w) := by
      dsimp only [fac_v]
      apply mul_right_cancel₀ (mul_ne_zero h1r2_pos.ne' hdiff_pos.ne')
      have hsq := mobiusCapU_norm_sq (hxv_n v) (c_v v) w
      field_simp [h1r2_pos.ne', hdiff_pos.ne']
      linarith
    rw [hrew]
    have hs_ge : s2_min ≤ 1 - c_v v ^ 2 := hs2_min_le v
    calc (s2_min / 9) * (1 - ‖w‖ ^ 2)
        = (1 - ‖w‖ ^ 2) * s2_min / 9 := by ring
      _ ≤ (1 - ‖w‖ ^ 2) * (1 - c_v v ^ 2) / 9 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hs_ge h1r2_pos.le) (by norm_num)
      _ ≤ (1 - ‖w‖ ^ 2) * (1 - c_v v ^ 2) /
            (‖mobiusCapU (x_v v) (c_v v) w‖ - mobiusCapH (x_v v) (c_v v) w) :=
          div_le_div_of_nonneg_left
            (mul_nonneg h1r2_pos.le (hs2_min_pos.le.trans hs_ge)) hdiff_pos hdiff_le9
  obtain ⟨K_const, hK_pos, hK_le⟩ :
      ∃ K_const : ℝ, 0 < K_const ∧ K_const ≤ (s2_min / 9) ^ 2 * (2 * η) ^ 3 :=
    ⟨min 1 ((s2_min / 9) ^ 2 * (2 * η) ^ 3), lt_min zero_lt_one
      (mul_pos (pow_pos (div_pos hs2_min_pos (by norm_num)) 2)
        (pow_pos (mul_pos two_pos hη_pos) 3)),
      min_le_right 1 _⟩
  obtain ⟨Φ₀, hΦ₀_eq⟩ : ∃ Φ₀ : ℝ, Φ 0 = Φ₀ := ⟨Φ 0, rfl⟩
  obtain ⟨δ_rad, hδ_rad_pos, _, hδ_le_η, hδ_le_exp⟩ :
      ∃ δ_rad : ℝ, 0 < δ_rad ∧ δ_rad ≤ 1 / 4 ∧ δ_rad ≤ η / 4 ∧
        δ_rad ≤ K_const / (2 * (Real.exp Φ₀ + 1)) :=
    ⟨min (1 / 4) (min (η / 4) (K_const / (2 * (Real.exp Φ₀ + 1)))),
      lt_min (by norm_num) (lt_min (div_pos hη_pos (by norm_num))
        (div_pos hK_pos (mul_pos two_pos (add_pos (Real.exp_pos Φ₀) zero_lt_one)))),
      min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  set r_in : ℝ := 1 - δ_rad
  set r_out : ℝ := 1 - δ_rad / 2
  have hr_out_lt1 : r_out < 1 := by dsimp [r_out]; linarith
  have hr_in_lt_out : r_in < r_out := by dsimp [r_in, r_out]; linarith
  have hcoercive : ∀ w : Euc 3, r_in < ‖w‖ → ‖w‖ < 1 → Φ 0 < Φ w := by
    intro w hw_gt hw_lt1
    have hw_pos : 0 < ‖w‖ := (by dsimp [r_in]; linarith : 0 < r_in).trans hw_gt
    have h1r_lt : 1 - ‖w‖ < δ_rad := by dsimp [r_in] at hw_gt; linarith
    have h1r2_pos : 0 < 1 - ‖w‖ ^ 2 := by
      have : ‖w‖ ^ 2 < 1 :=
        (pow_lt_pow_left₀ hw_lt1 (norm_nonneg w) two_ne_zero).trans_eq (one_pow 2)
      linarith
    have h1r2_lt : 1 - ‖w‖ ^ 2 < 2 * δ_rad := by
      have : 1 + ‖w‖ < 2 := by linarith
      nlinarith [sub_pos.mpr hw_lt1]
    have h1r2_le1 : 1 - ‖w‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖w‖]
    let z : Euc 3 := ‖w‖⁻¹ • w
    have hz_sph : z ∈ Metric.sphere (0 : Euc 3) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw_pos,
        inv_mul_cancel₀ hw_pos.ne']
    have hwz_norm : ‖w - z‖ = 1 - ‖w‖ := by
      have hsub : w - z = -(1 - ‖w‖) • z := by
        dsimp [z]; ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hw_pos.ne']; ring
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (sub_pos.mpr hw_lt1),
        mem_sphere_zero_iff_norm.mp hz_sph, mul_one]
    let B_z := (Finset.univ : Finset ι).filter (fun v ↦ c_v v - ⟪x_v v, z⟫ < η)
    let G_z := (Finset.univ : Finset ι) \ B_z
    have hBz_le2 : B_z.card ≤ 2 := hcard_bad_le2 z hz_sph
    have hGz_ge3 : 3 ≤ G_z.card := by
      have hu : G_z ∪ B_z = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ _)
      have hc_u : Fintype.card ι ≤ G_z.card + B_z.card := by
        calc Fintype.card ι = (G_z ∪ B_z).card := by rw [hu, Finset.card_univ]
          _ ≤ G_z.card + B_z.card := Finset.card_union_le _ _
      omega
    have hfac_good_lb : ∀ v ∈ G_z, (2 * η) / (1 - ‖w‖ ^ 2) ≤ fac_v v w := by
      intro v hvG
      have hv_ge : η ≤ c_v v - ⟪x_v v, z⟫ := by
        have hnot : v ∉ B_z := (Finset.mem_sdiff.mp hvG).2
        by_contra hlt; push Not at hlt
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt⟩)
      have hdiff_in : |⟪x_v v, w - z⟫| ≤ η / 4 := by
        calc |⟪x_v v, w - z⟫| ≤ ‖x_v v‖ * ‖w - z‖ := abs_real_inner_le_norm _ _
          _ = 1 - ‖w‖ := by rw [hxv_n v, one_mul, hwz_norm]
          _ ≤ η / 4 := h1r_lt.le.trans hδ_le_η
      have h1r2_le_η2 : 1 - ‖w‖ ^ 2 ≤ η / 2 := by linarith
      have hH_ge_η : η ≤ mobiusCapH (x_v v) (c_v v) w := by
        dsimp only [mobiusCapH]
        have hsplit : ⟪x_v v, w⟫ = ⟪x_v v, z⟫ + ⟪x_v v, w - z⟫ := by
          rw [← inner_add_right, add_sub_cancel]
        obtain ⟨hc0, hc1⟩ := hcv_Ioo v
        have hid : c_v v * (1 + ‖w‖ ^ 2) - 2 * (⟪x_v v, z⟫ + ⟪x_v v, w - z⟫) =
            2 * (c_v v - ⟪x_v v, z⟫) - c_v v * (1 - ‖w‖ ^ 2) - 2 * ⟪x_v v, w - z⟫ := by ring
        rw [hsplit, hid]
        obtain ⟨_, hd2⟩ := abs_le.mp hdiff_in
        nlinarith
      have hU_ge_η : η ≤ ‖mobiusCapU (x_v v) (c_v v) w‖ := by
        have hsq := mobiusCapU_norm_sq (hxv_n v) (c_v v) w
        obtain ⟨hc0, hc1⟩ := hcv_Ioo v
        have hs2 : 0 ≤ (1 - ‖w‖ ^ 2) ^ 2 * (1 - c_v v ^ 2) :=
          mul_nonneg (sq_nonneg _) (by nlinarith)
        have h1 : η ^ 2 ≤ ‖mobiusCapU (x_v v) (c_v v) w‖ ^ 2 := by rw [hsq]; nlinarith
        exact le_of_sq_le_sq h1 (norm_nonneg _)
      exact div_le_div_of_nonneg_right (by linarith) h1r2_pos.le
    have hfac_pos : ∀ v : ι, 0 < fac_v v w := fun v ↦
      (mul_pos (div_pos hs2_min_pos (by norm_num)) h1r2_pos).trans_le (hfac_bad_lb v hw_lt1)
    have hexp_Φ : Real.exp (Φ w) = ∏ v : ι, fac_v v w := by
      dsimp only [Φ, fac_v]
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      obtain ⟨hc0, hc1⟩ := hcv_Ioo v
      obtain ⟨_, hUH_pos, _⟩ := hasFDerivAt_mobiusCapTerm (hxv_n v) hc0 hc1 hw_lt1
      rw [Real.exp_sub, Real.exp_log hUH_pos, Real.exp_log h1r2_pos]
    have hprod_split : ∏ v : ι, fac_v v w =
        (∏ v ∈ B_z, fac_v v w) * (∏ v ∈ G_z, fac_v v w) := by
      have hdisj : Disjoint B_z G_z := disjoint_sdiff_self_right
      have hun : B_z ∪ G_z = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
      rw [← Finset.prod_union hdisj, hun]
    have hB_lb : ((s2_min / 9) * (1 - ‖w‖ ^ 2)) ^ 2 ≤ ∏ v ∈ B_z, fac_v v w := by
      have hbase_pos : 0 < (s2_min / 9) * (1 - ‖w‖ ^ 2) :=
        mul_pos (div_pos hs2_min_pos (by norm_num)) h1r2_pos
      have hbase_le1 : (s2_min / 9) * (1 - ‖w‖ ^ 2) ≤ 1 := by
        calc (s2_min / 9) * (1 - ‖w‖ ^ 2)
            ≤ (1 / 9) * 1 := mul_le_mul (div_le_div_of_nonneg_right hs2_min_le1 (by norm_num))
              h1r2_le1 h1r2_pos.le (by norm_num)
          _ ≤ 1 := by norm_num
      exact (pow_le_pow_of_le_one hbase_pos.le hbase_le1 hBz_le2).trans
        (finset_pow_card_le_prod B_z hbase_pos.le fun v _ ↦ hfac_bad_lb v hw_lt1)
    have hG_lb : ((2 * η) / (1 - ‖w‖ ^ 2)) ^ 3 ≤ ∏ v ∈ G_z, fac_v v w := by
      have hbase_ge1 : 1 ≤ (2 * η) / (1 - ‖w‖ ^ 2) := by
        rw [one_le_div h1r2_pos]; linarith
      exact (pow_le_pow_right₀ hbase_ge1 hGz_ge3).trans
        (finset_pow_card_le_prod G_z (div_nonneg (mul_nonneg zero_le_two hη_pos.le) h1r2_pos.le)
          hfac_good_lb)
    have hexp_gt : Real.exp Φ₀ < Real.exp (Φ w) := by
      rw [hexp_Φ, hprod_split]
      have hmul_lb : K_const / (1 - ‖w‖ ^ 2) ≤
          ((s2_min / 9) * (1 - ‖w‖ ^ 2)) ^ 2 * ((2 * η) / (1 - ‖w‖ ^ 2)) ^ 3 := by
        have hrew : ((s2_min / 9) * (1 - ‖w‖ ^ 2)) ^ 2 * ((2 * η) / (1 - ‖w‖ ^ 2)) ^ 3 =
            ((s2_min / 9) ^ 2 * (2 * η) ^ 3) / (1 - ‖w‖ ^ 2) := by
          field_simp [h1r2_pos.ne']
        rw [hrew]
        exact div_le_div_of_nonneg_right hK_le h1r2_pos.le
      have hgt_exp0 : Real.exp Φ₀ < K_const / (1 - ‖w‖ ^ 2) := by
        have hpos_e : 0 < Real.exp Φ₀ + 1 := add_pos (Real.exp_pos Φ₀) zero_lt_one
        have h1 : 1 - ‖w‖ ^ 2 < K_const / (Real.exp Φ₀ + 1) := by
          have hm := mul_le_mul_of_nonneg_left hδ_le_exp zero_le_two
          have heq : 2 * (K_const / (2 * (Real.exp Φ₀ + 1))) =
              K_const / (Real.exp Φ₀ + 1) := by field_simp [hpos_e.ne']
          linarith
        have h2 : (1 - ‖w‖ ^ 2) * (Real.exp Φ₀ + 1) < K_const := (lt_div_iff₀ hpos_e).mp h1
        have h3 : Real.exp Φ₀ + 1 < K_const / (1 - ‖w‖ ^ 2) :=
          (lt_div_iff₀ h1r2_pos).mpr (mul_comm (Real.exp Φ₀ + 1) (1 - ‖w‖ ^ 2) ▸ h2)
        linarith
      exact hgt_exp0.trans_le (hmul_lb.trans (mul_le_mul hB_lb hG_lb
        (pow_nonneg (div_nonneg (mul_nonneg zero_le_two hη_pos.le) h1r2_pos.le) 3)
        (Finset.prod_nonneg fun v _ ↦ (hfac_pos v).le)))
    rw [hΦ₀_eq]
    exact Real.exp_lt_exp.mp hexp_gt
  have hΦ_contOn : ContinuousOn Φ (Metric.closedBall (0 : Euc 3) r_out) := by
    intro w hw
    have hball_w : ‖w‖ < 1 := by
      have hd : dist w 0 ≤ r_out := Metric.mem_closedBall.mp hw
      rw [dist_zero_right] at hd
      exact hd.trans_lt hr_out_lt1
    have hsum_contAt : ∀ s : Finset ι, ContinuousAt
        (fun z : Euc 3 ↦ ∑ v ∈ s,
          (Real.log (‖mobiusCapU (x_v v) (c_v v) z‖ + mobiusCapH (x_v v) (c_v v) z) -
            Real.log (1 - ‖z‖ ^ 2))) w := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simpa using continuousAt_const
      | cons a t ha ih =>
        have h_eq : (fun z : Euc 3 ↦ ∑ v ∈ Finset.cons a t ha,
            (Real.log (‖mobiusCapU (x_v v) (c_v v) z‖ + mobiusCapH (x_v v) (c_v v) z) -
              Real.log (1 - ‖z‖ ^ 2))) =
            fun z : Euc 3 ↦
              (Real.log (‖mobiusCapU (x_v a) (c_v a) z‖ + mobiusCapH (x_v a) (c_v a) z) -
                Real.log (1 - ‖z‖ ^ 2)) +
              ∑ v ∈ t,
                (Real.log (‖mobiusCapU (x_v v) (c_v v) z‖ + mobiusCapH (x_v v) (c_v v) z) -
                  Real.log (1 - ‖z‖ ^ 2)) :=
          funext fun _ ↦ Finset.sum_cons ha
        rw [h_eq]
        exact (hasFDerivAt_mobiusCapTerm (hxv_n a) (hcv_Ioo a).1 (hcv_Ioo a).2
          hball_w).2.2.continuousAt.add ih
    exact (hsum_contAt Finset.univ).continuousWithinAt
  have h0_cb : (0 : Euc 3) ∈ Metric.closedBall (0 : Euc 3) r_out := by
    rw [Metric.mem_closedBall, dist_self]; dsimp [r_out]; linarith
  obtain ⟨w_min, hw_min_cb, hw_min_min⟩ :=
    (isCompact_closedBall (0 : Euc 3) r_out).exists_isMinOn ⟨0, h0_cb⟩ hΦ_contOn
  have hw_min_le_rin : ‖w_min‖ ≤ r_in := by
    by_contra hgt
    push Not at hgt
    have hw_min_lt1 : ‖w_min‖ < 1 := by
      have hd : dist w_min 0 ≤ r_out := Metric.mem_closedBall.mp hw_min_cb
      rw [dist_zero_right] at hd
      exact hd.trans_lt hr_out_lt1
    have hlt0 := hcoercive w_min hgt hw_min_lt1
    have hle0 : Φ w_min ≤ Φ 0 := hw_min_min h0_cb
    linarith
  have hw_min_ball_out : w_min ∈ Metric.ball (0 : Euc 3) r_out := by
    rw [Metric.mem_ball, dist_zero_right]
    exact hw_min_le_rin.trans_lt hr_in_lt_out
  have hw_n : ‖w_min‖ < 1 := (hw_min_le_rin.trans_lt hr_in_lt_out).trans hr_out_lt1
  have hloc_min : IsLocalMin Φ w_min :=
    hw_min_min.isLocalMin (isOpen_ball.mem_nhds hw_min_ball_out |> Filter.mem_of_superset <|
      Metric.ball_subset_closedBall)
  refine ⟨w_min, hw_n, ?_⟩
  let Y (v : ι) : Euc 3 :=
    ‖mobiusCapU (x_v v) (c_v v) w_min‖⁻¹ • mobiusCapU (x_v v) (c_v v) w_min
  have h1r2_pos : 0 < 1 - ‖w_min‖ ^ 2 := by
    have : ‖w_min‖ ^ 2 < 1 :=
      (pow_lt_pow_left₀ hw_n (norm_nonneg _) two_ne_zero).trans_eq (one_pow 2)
    linarith
  have hcoef_ne : -(2 / (1 - ‖w_min‖ ^ 2)) ≠ 0 := neg_ne_zero.mpr (div_pos two_pos h1r2_pos).ne'
  set S_Y := ∑ v : ι, Y v
  let γ_ray : ℝ → Euc 3 := fun t ↦ w_min + t • S_Y
  have hγ0 : γ_ray 0 = w_min := by simp [γ_ray]
  have hγ_deriv : HasDerivAt γ_ray S_Y 0 :=
    one_smul ℝ S_Y ▸ (((hasDerivAt_id (0 : ℝ)).smul_const S_Y).const_add w_min)
  have hγ_cont : Continuous γ_ray :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hloc_ray : IsLocalMin (fun t : ℝ ↦ Φ (γ_ray t)) 0 := by
    change ∀ᶠ t : ℝ in 𝓝 0, Φ (γ_ray 0) ≤ Φ (γ_ray t)
    rw [hγ0]
    have htend : Tendsto γ_ray (𝓝 0) (𝓝 w_min) := hγ0 ▸ hγ_cont.continuousAt
    exact htend.eventually (show ∀ᶠ z : Euc 3 in 𝓝 w_min, Φ w_min ≤ Φ z from hloc_min)
  have hterm_d : ∀ v ∈ (Finset.univ : Finset ι),
      HasDerivAt
        (fun t : ℝ ↦
          Real.log (‖mobiusCapU (x_v v) (c_v v) (γ_ray t)‖ +
            mobiusCapH (x_v v) (c_v v) (γ_ray t)) - Real.log (1 - ‖γ_ray t‖ ^ 2))
        (-(2 / (1 - ‖w_min‖ ^ 2)) * ⟪Y v, S_Y⟫) 0 := fun v _ ↦
    (hasFDerivAt_mobiusCapTerm (hxv_n v) (hcv_Ioo v).1 (hcv_Ioo v).2
      hw_n).2.2.comp_hasDerivAt_of_eq 0 hγ_deriv hγ0.symm
  have hsum_ray : HasDerivAt (fun t : ℝ ↦ Φ (γ_ray t))
      (∑ v : ι, (-(2 / (1 - ‖w_min‖ ^ 2)) * ⟪Y v, S_Y⟫)) 0 :=
    HasDerivAt.fun_sum hterm_d
  have hderiv0 := hloc_ray.hasDerivAt_eq_zero hsum_ray
  rw [← Finset.mul_sum, ← sum_inner, real_inner_self_eq_norm_sq] at hderiv0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hderiv0).resolve_left hcoef_ne))

private lemma mobius_centered_edge_sq_le_sixteen_maxDegree {P : ConvexPolytope 3}
    (C : CanonicalMidsphere3 P) (hseg : C.HasEdgeSegmentTangency)
    (w_min : Euc 3) (hw_n : ‖w_min‖ < 1) :
    let x_v (v : C.P_can.Vertex) : Euc 3 := ‖v.1 - C.c‖⁻¹ • (v.1 - C.c)
    let c_v (v : C.P_can.Vertex) : ℝ := (CanonicalMidsphere3.canVertexNormRatio C v)⁻¹
    let Y (v : C.P_can.Vertex) : Euc 3 :=
      ‖mobiusCapU (x_v v) (c_v v) w_min‖⁻¹ • mobiusCapU (x_v v) (c_v v) w_min
    (∀ v : C.P_can.Vertex, ‖Y v‖ = 1) ∧
      ∑ u : C.P_can.Vertex, ∑ v ∈ C.P_can.oneSkeleton.neighborFinset u, ‖Y u - Y v‖ ^ 2 ≤
        16 * (C.P_can.oneSkeleton.maxDegree : ℝ) := by
  intro x_v c_v Y
  have hxv_n : ∀ v : C.P_can.Vertex, ‖x_v v‖ = 1 := fun v ↦ by
    have hv_pos : 0 < ‖v.1 - C.c‖ :=
      C.r_mid_pos.trans (by simpa [dist_eq_norm] using C.r_mid_lt_dist_vertex_center v)
    dsimp [x_v]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
  have hcv_Ioo : ∀ v : C.P_can.Vertex, c_v v ∈ Set.Ioo (0 : ℝ) 1 := fun v ↦
    ⟨inv_pos.mpr (C.canVertexNormRatio_pos v),
      inv_lt_one_of_one_lt₀ (C.one_lt_canVertexNormRatio v)⟩
  have hY_norm : ∀ v : C.P_can.Vertex, ‖Y v‖ = 1 := fun v ↦ by
    obtain ⟨hU_pos, _, _⟩ :=
      hasFDerivAt_mobiusCapTerm (hxv_n v) (hcv_Ioo v).1 (hcv_Ioo v).2 hw_n
    dsimp [Y]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hU_pos, inv_mul_cancel₀ hU_pos.ne']
  refine ⟨hY_norm, ?_⟩
  have h1r2_pos : 0 < 1 - ‖w_min‖ ^ 2 := by
    have : ‖w_min‖ ^ 2 < 1 :=
      (pow_lt_pow_left₀ hw_n (norm_nonneg _) two_ne_zero).trans_eq (one_pow 2)
    linarith
  let h_ratio (v : C.P_can.Vertex) : ℝ :=
    mobiusCapH (x_v v) (c_v v) w_min / ‖mobiusCapU (x_v v) (c_v v) w_min‖
  have h_ratio_Ioo : ∀ v : C.P_can.Vertex, h_ratio v ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro v
    obtain ⟨hU_pos, _, _⟩ :=
      hasFDerivAt_mobiusCapTerm (hxv_n v) (hcv_Ioo v).1 (hcv_Ioo v).2 hw_n
    have hsq := mobiusCapU_norm_sq (hxv_n v) (c_v v) w_min
    have hs2 : 0 < 1 - c_v v ^ 2 := by obtain ⟨h0, h1⟩ := hcv_Ioo v; nlinarith
    have hH_lt_U : mobiusCapH (x_v v) (c_v v) w_min < ‖mobiusCapU (x_v v) (c_v v) w_min‖ := by
      have hlt_sq : mobiusCapH (x_v v) (c_v v) w_min ^ 2 <
          ‖mobiusCapU (x_v v) (c_v v) w_min‖ ^ 2 := by
        rw [hsq]; nlinarith [mul_pos (sq_pos_of_pos h1r2_pos) hs2]
      exact (le_abs_self _).trans_lt ((sq_lt_sq.mp hlt_sq).trans_eq (abs_of_pos hU_pos))
    dsimp [h_ratio]
    exact ⟨(lt_div_iff₀ hU_pos).mpr (by linarith), (div_lt_one hU_pos).mpr hH_lt_U⟩
  let T_inv (z : Euc 3) : Euc 3 :=
    ((1 - ‖w_min‖ ^ 2) / ‖z + w_min‖ ^ 2) • (z + w_min) + w_min
  have hzw_pos : ∀ {z : Euc 3}, ‖z‖ = 1 → 0 < ‖z + w_min‖ := fun {z} hz ↦ by
    have htri : ‖z‖ - ‖w_min‖ ≤ ‖z + w_min‖ := by
      have h := norm_add_le (z + w_min) (-w_min)
      rw [add_neg_cancel_right, norm_neg] at h
      linarith
    linarith
  have hT_inv_norm : ∀ {z : Euc 3}, ‖z‖ = 1 → ‖T_inv z‖ = 1 := fun {z} hz ↦ by
    have hd_pos := hzw_pos hz
    have hsq : ‖T_inv z‖ ^ 2 = 1 := by
      dsimp only [T_inv]
      have hpol : 2 * ⟪z + w_min, w_min⟫ = ‖z + w_min‖ ^ 2 + ‖w_min‖ ^ 2 - 1 := by
        have h := norm_sub_sq_real (z + w_min) w_min
        rw [add_sub_cancel_right, hz, one_pow] at h
        linarith
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
        show 2 * ((1 - ‖w_min‖ ^ 2) / ‖z + w_min‖ ^ 2 * ⟪z + w_min, w_min⟫) =
          ((1 - ‖w_min‖ ^ 2) / ‖z + w_min‖ ^ 2) * (2 * ⟪z + w_min, w_min⟫) by ring, hpol]
      field_simp [hd_pos.ne']
      ring
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (T_inv z)])
  have hT_inv_cap_iff : ∀ {z : Euc 3}, ‖z‖ = 1 → ∀ v : C.P_can.Vertex,
      ⟪x_v v, T_inv z⟫ - c_v v =
        (⟪mobiusCapU (x_v v) (c_v v) w_min, z⟫ -
          mobiusCapH (x_v v) (c_v v) w_min) / ‖z + w_min‖ ^ 2 := by
    intro z hz v
    have hd_pos := hzw_pos hz
    have hd_exp : ‖z + w_min‖ ^ 2 = 1 + 2 * ⟪z, w_min⟫ + ‖w_min‖ ^ 2 := by
      rw [norm_add_sq_real, hz]
      ring
    dsimp only [T_inv, mobiusCapU, mobiusCapH]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_comm z w_min]
    field_simp [hd_pos.ne']
    rw [hd_exp]; ring
  let u_Y (v : C.P_can.Vertex) : RoundSphere 2 0 1 :=
    RoundSphere.ofSphere ⟨Y v, mem_sphere_zero_iff_norm.mpr (hY_norm v)⟩
  let β_v (v : C.P_can.Vertex) : ℝ := Real.arccos (h_ratio v)
  have hβ_Ioo : ∀ v : C.P_can.Vertex, β_v v ∈ Set.Ioo 0 Real.pi := fun v ↦
    ⟨Real.arccos_pos.mpr (h_ratio_Ioo v).2, Real.arccos_lt_pi.mpr (h_ratio_Ioo v).1⟩
  let B_mob (v : C.P_can.Vertex) : Set (RoundSphere 2 0 1) := Metric.ball (u_Y v) (β_v v)
  have hB_mob_disj : Pairwise fun u v : C.P_can.Vertex ↦ Disjoint (B_mob u) (B_mob v) := by
    intro u v huv
    rw [Set.disjoint_left]
    intro q hqu hqv
    have hq_n : ‖q.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp q.toSphere.2
    have hd_pos := hzw_pos hq_n
    let z_orig : RoundSphere 2 C.c C.r_mid := RoundSphere.ofSphere
      ⟨C.c + C.r_mid • T_inv q.coeEuc, by
        rw [Metric.mem_sphere, dist_self_add_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos C.r_mid_pos, hT_inv_norm hq_n, mul_one]⟩
    have hmem_orig : ∀ w_v : C.P_can.Vertex, q ∈ B_mob w_v →
        z_orig ∈ C.primalVertexOpenCap w_v := by
      intro w_v hqw
      obtain ⟨hU_pos, _, _⟩ :=
        hasFDerivAt_mobiusCapTerm (hxv_n w_v) (hcv_Ioo w_v).1 (hcv_Ioo w_v).2 hw_n
      have hlt_β : InnerProductGeometry.angle (q.coeEuc) (Y w_v) < β_v w_v := by
        have hd : dist q (u_Y w_v) < β_v w_v := hqw
        rwa [RoundSphere.dist_eq_mul_angle one_pos, one_mul, sub_zero, sub_zero] at hd
      have hcos_gt : h_ratio w_v < ⟪Y w_v, q.coeEuc⟫ := by
        have hc := Real.strictAntiOn_cos
          ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
          ⟨(hβ_Ioo w_v).1.le, (hβ_Ioo w_v).2.le⟩ hlt_β
        rw [Real.cos_arccos (h_ratio_Ioo w_v).1.le (h_ratio_Ioo w_v).2.le,
          InnerProductGeometry.cos_angle, hq_n, hY_norm w_v, one_mul, div_one,
          real_inner_comm] at hc
        exact hc
      have hnum_pos : 0 < ⟪mobiusCapU (x_v w_v) (c_v w_v) w_min, q.coeEuc⟫ -
          mobiusCapH (x_v w_v) (c_v w_v) w_min := by
        dsimp only [Y, h_ratio] at hcos_gt
        rw [real_inner_smul_left, inv_mul_eq_div] at hcos_gt
        have hm := (div_lt_div_iff_of_pos_right hU_pos).mp hcos_gt
        linarith
      have hT_gt : c_v w_v < ⟪x_v w_v, T_inv q.coeEuc⟫ := by
        have hid := hT_inv_cap_iff hq_n w_v
        have hdiv_pos : 0 < (⟪mobiusCapU (x_v w_v) (c_v w_v) w_min, q.coeEuc⟫ -
            mobiusCapH (x_v w_v) (c_v w_v) w_min) / ‖q.coeEuc + w_min‖ ^ 2 :=
          div_pos hnum_pos (sq_pos_of_pos hd_pos)
        linarith
      have hv_pos : 0 < ‖w_v.1 - C.c‖ :=
        C.r_mid_pos.trans (by simpa [dist_eq_norm] using C.r_mid_lt_dist_vertex_center w_v)
      change C.r_mid ^ 2 < ⟪(C.c + C.r_mid • T_inv q.coeEuc) - C.c, w_v.1 - C.c⟫
      rw [add_sub_cancel_left]
      have hm := mul_lt_mul_of_pos_left hT_gt (mul_pos C.r_mid_pos hv_pos)
      have hlhs : C.r_mid * ‖w_v.1 - C.c‖ * c_v w_v = C.r_mid ^ 2 := by
        dsimp [c_v, CanonicalMidsphere3.canVertexNormRatio]; rw [dist_eq_norm]
        field_simp [C.r_mid_pos.ne', hv_pos.ne']
      have hrhs : C.r_mid * ‖w_v.1 - C.c‖ * ⟪x_v w_v, T_inv q.coeEuc⟫ =
          ⟪C.r_mid • T_inv q.coeEuc, w_v.1 - C.c⟫ := by
        dsimp [x_v]
        rw [real_inner_smul_left, real_inner_smul_left, real_inner_comm _ (w_v.1 - C.c)]
        field_simp [hv_pos.ne']
      linarith
    exact Set.disjoint_left.mp (C.primalVertexOpenCap_pairwiseDisjoint hseg huv)
      (hmem_orig u hqu) (hmem_orig v hqv)
  have hsum_chord_le4 : ∑ v : C.P_can.Vertex, 2 * (1 - h_ratio v) ≤ 4 := by
    have hvol_v : ∀ v : C.P_can.Vertex,
        unitSphereProbMeasure 3 (B_mob v) = ENNReal.ofReal ((1 - h_ratio v) / 2) := by
      intro v
      rw [(unitSphereProbMeasure_dim3_ball_eq_sin_half_sq (u_Y v)).2
        (hβ_Ioo v).1 (hβ_Ioo v).2.le]
      have h1 := Real.cos_two_mul (β_v v / 2)
      have h2 := Real.sin_sq_add_cos_sq (β_v v / 2)
      rw [show 2 * (β_v v / 2) = β_v v by ring,
        Real.cos_arccos (h_ratio_Ioo v).1.le (h_ratio_Ioo v).2.le] at h1
      congr 1; linarith
    have hbi : (∑ v ∈ (Finset.univ : Finset C.P_can.Vertex), unitSphereProbMeasure 3 (B_mob v)) =
        unitSphereProbMeasure 3 (⋃ v ∈ (Finset.univ : Finset C.P_can.Vertex), B_mob v) :=
      (measure_biUnion_finset (fun u _ v _ huv ↦ hB_mob_disj huv)
        (fun _ _ ↦ measurableSet_ball)).symm
    have huniv_prob : unitSphereProbMeasure 3 Set.univ = 1 := by
      have : IsProbabilityMeasure (unitSphereProbMeasure 3) :=
        isProbabilityMeasure_unitSphereProbMeasure (by decide)
      exact measure_univ
    have hle1 : (∑ v ∈ (Finset.univ : Finset C.P_can.Vertex),
        unitSphereProbMeasure 3 (B_mob v)) ≤ 1 :=
      hbi.trans_le (huniv_prob ▸ measure_mono (Set.subset_univ _))
    have hnn : ∀ v : C.P_can.Vertex, 0 ≤ (1 - h_ratio v) / 2 := fun v ↦ by
      linarith [(h_ratio_Ioo v).2]
    simp_rw [hvol_v] at hle1
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ hnn v), ← ENNReal.ofReal_one] at hle1
    have hsum_half := (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle1
    have h4_eq : ∑ v : C.P_can.Vertex, 2 * (1 - h_ratio v) =
        4 * ∑ v : C.P_can.Vertex, (1 - h_ratio v) / 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hedge_Y_sq : ∀ {u v : C.P_can.Vertex}, C.P_can.oneSkeleton.Adj u v →
      ‖Y u - Y v‖ ^ 2 ≤ 2 * (2 * (1 - h_ratio u) + 2 * (1 - h_ratio v)) := by
    intro u v hadj
    let p_hat : Euc 3 := C.r_mid⁻¹ • (C.tangencyPoint s(u, v) - C.c)
    have hp_n : ‖p_hat‖ = 1 := by
      dsimp [p_hat]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos C.r_mid_pos,
        C.norm_tangencyPoint_sub_center (C.P_can.oneSkeleton.mem_edgeSet.mpr hadj),
        inv_mul_cancel₀ C.r_mid_pos.ne']
    let z_p : Euc 3 := ((1 - ‖w_min‖ ^ 2) / ‖p_hat - w_min‖ ^ 2) • (p_hat - w_min) - w_min
    have hpw_pos : 0 < ‖p_hat - w_min‖ := by
      have htri : ‖p_hat‖ - ‖w_min‖ ≤ ‖p_hat - w_min‖ := norm_sub_norm_le p_hat w_min
      linarith
    have hzp_n : ‖z_p‖ = 1 := by
      have hsq : ‖z_p‖ ^ 2 = 1 := by
        dsimp only [z_p]
        have hpol : 2 * ⟪p_hat - w_min, w_min⟫ = 1 - ‖w_min‖ ^ 2 - ‖p_hat - w_min‖ ^ 2 := by
          have h := norm_add_sq_real (p_hat - w_min) w_min
          rw [sub_add_cancel, hp_n, one_pow] at h
          linarith
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left,
          show 2 * ((1 - ‖w_min‖ ^ 2) / ‖p_hat - w_min‖ ^ 2 * ⟪p_hat - w_min, w_min⟫) =
            ((1 - ‖w_min‖ ^ 2) / ‖p_hat - w_min‖ ^ 2) * (2 * ⟪p_hat - w_min, w_min⟫) by ring,
          hpol]
        field_simp [hpw_pos.ne']
        ring
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg z_p])
    have hT_zp : T_inv z_p = p_hat := by
      have hsum : z_p + w_min = ((1 - ‖w_min‖ ^ 2) / ‖p_hat - w_min‖ ^ 2) • (p_hat - w_min) :=
        sub_add_cancel _ _
      have hnsq : ‖z_p + w_min‖ ^ 2 = (1 - ‖w_min‖ ^ 2) ^ 2 / ‖p_hat - w_min‖ ^ 2 := by
        rw [hsum, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        field_simp [hpw_pos.ne']
      dsimp [T_inv]
      rw [hnsq, hsum, smul_smul]
      have h1 : (1 - ‖w_min‖ ^ 2) / ((1 - ‖w_min‖ ^ 2) ^ 2 / ‖p_hat - w_min‖ ^ 2) *
          ((1 - ‖w_min‖ ^ 2) / ‖p_hat - w_min‖ ^ 2) = 1 := by
        field_simp [h1r2_pos.ne', hpw_pos.ne']
      rw [h1, one_smul, sub_add_cancel]
    have hchord_end : ∀ q_v : C.P_can.Vertex,
        q_v.1 ∈ ({u.1, v.1} : Set (Euc 3)) →
        ‖Y q_v - z_p‖ ^ 2 ≤ 2 * (1 - h_ratio q_v) := by
      intro q_v hq_mem
      obtain ⟨hU_pos, _, _⟩ :=
        hasFDerivAt_mobiusCapTerm (hxv_n q_v) (hcv_Ioo q_v).1 (hcv_Ioo q_v).2 hw_n
      have hqv_pos : 0 < ‖q_v.1 - C.c‖ :=
        C.r_mid_pos.trans (by simpa [dist_eq_norm] using C.r_mid_lt_dist_vertex_center q_v)
      have hin_p : ⟪x_v q_v, p_hat⟫ = c_v q_v := by
        dsimp [x_v, p_hat, c_v, CanonicalMidsphere3.canVertexNormRatio]
        rw [real_inner_smul_left, inner_smul_right, real_inner_comm,
          C.inner_tangencyPoint_eq_sq_of_mem_edge_line hadj
            (subset_affineSpan ℝ ({u.1, v.1} : Set (Euc 3)) hq_mem), dist_eq_norm]
        field_simp [C.r_mid_pos.ne', hqv_pos.ne']
      have hid := hT_inv_cap_iff hzp_n q_v
      rw [hT_zp, hin_p, sub_self] at hid
      have hzw_ne : ‖z_p + w_min‖ ^ 2 ≠ 0 := (sq_pos_of_pos (hzw_pos hzp_n)).ne'
      have hnum0 : ⟪mobiusCapU (x_v q_v) (c_v q_v) w_min, z_p⟫ =
          mobiusCapH (x_v q_v) (c_v q_v) w_min :=
        sub_eq_zero.mp ((div_eq_zero_iff.mp hid.symm).resolve_right hzw_ne)
      have hin_Yz : ⟪Y q_v, z_p⟫ = h_ratio q_v := by
        dsimp [Y, h_ratio]
        rw [real_inner_smul_left, hnum0, inv_mul_eq_div]
      rw [norm_sub_sq_real, hY_norm q_v, hzp_n, hin_Yz]
      linarith
    have h1 := hchord_end u (Set.mem_insert u.1 {v.1})
    have h2 := hchord_end v (Set.mem_insert_of_mem u.1 (Set.mem_singleton v.1))
    have htri_sq : ‖Y u - Y v‖ ^ 2 ≤ 2 * (‖Y u - z_p‖ ^ 2 + ‖Y v - z_p‖ ^ 2) := by
      have htri : ‖Y u - Y v‖ ≤ ‖Y u - z_p‖ + ‖z_p - Y v‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (Y u - z_p) (z_p - Y v)
      rw [norm_sub_rev z_p (Y v)] at htri
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hcs : (‖Y u - z_p‖ + ‖Y v - z_p‖) ^ 2 ≤
          2 * (‖Y u - z_p‖ ^ 2 + ‖Y v - z_p‖ ^ 2) := by
        have : 0 ≤ (‖Y u - z_p‖ - ‖Y v - z_p‖) ^ 2 := sq_nonneg _
        linarith
      exact hsq1.trans hcs
    linarith
  let r2_v (v : C.P_can.Vertex) : ℝ := 2 * (1 - h_ratio v)
  have hr2_nn : ∀ v : C.P_can.Vertex, 0 ≤ r2_v v := fun v ↦ by
    dsimp [r2_v]; linarith [(h_ratio_Ioo v).2]
  have hsym_r2 : ∑ u : C.P_can.Vertex, ∑ v ∈ C.P_can.oneSkeleton.neighborFinset u, r2_v v =
      ∑ v : C.P_can.Vertex, (C.P_can.oneSkeleton.degree v : ℝ) * r2_v v := by
    calc ∑ u : C.P_can.Vertex, ∑ v ∈ C.P_can.oneSkeleton.neighborFinset u, r2_v v
        = ∑ u : C.P_can.Vertex, ∑ v : C.P_can.Vertex,
            (if C.P_can.oneSkeleton.Adj u v then r2_v v else 0) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext v; simp [SimpleGraph.mem_neighborFinset]
      _ = ∑ v : C.P_can.Vertex, ∑ u : C.P_can.Vertex,
            (if C.P_can.oneSkeleton.Adj v u then r2_v v else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ by
            simp [C.P_can.oneSkeleton.adj_comm]
      _ = ∑ v : C.P_can.Vertex, (C.P_can.oneSkeleton.degree v : ℝ) * r2_v v := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          congr 2
          rw [← C.P_can.oneSkeleton.card_neighborFinset_eq_degree v]
          congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
  calc ∑ u : C.P_can.Vertex, ∑ v ∈ C.P_can.oneSkeleton.neighborFinset u, ‖Y u - Y v‖ ^ 2
      ≤ ∑ u : C.P_can.Vertex, ∑ v ∈ C.P_can.oneSkeleton.neighborFinset u, 2 * (r2_v u + r2_v v) :=
        Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v hv ↦
          hedge_Y_sq ((C.P_can.oneSkeleton.mem_neighborFinset u v).mp hv)
    _ = 4 * ∑ u : C.P_can.Vertex, (C.P_can.oneSkeleton.degree u : ℝ) * r2_v u := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
        have h1 : ∑ u : C.P_can.Vertex, ∑ _v ∈ C.P_can.oneSkeleton.neighborFinset u, r2_v u =
            ∑ u : C.P_can.Vertex, (C.P_can.oneSkeleton.degree u : ℝ) * r2_v u :=
          Finset.sum_congr rfl fun u _ ↦ by
            rw [Finset.sum_const, C.P_can.oneSkeleton.card_neighborFinset_eq_degree, nsmul_eq_mul]
        rw [h1, hsym_r2]; ring
    _ ≤ 4 * ((C.P_can.oneSkeleton.maxDegree : ℝ) * ∑ u : C.P_can.Vertex, r2_v u) := by
        have hdeg_le : ∑ u : C.P_can.Vertex, (C.P_can.oneSkeleton.degree u : ℝ) * r2_v u ≤
            (C.P_can.oneSkeleton.maxDegree : ℝ) * ∑ u : C.P_can.Vertex, r2_v u := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_right ?_ (hr2_nn u)
          exact Nat.cast_le.mpr (C.P_can.oneSkeleton.degree_le_maxDegree u)
        exact mul_le_mul_of_nonneg_left hdeg_le (by norm_num)
    _ ≤ 4 * ((C.P_can.oneSkeleton.maxDegree : ℝ) * 4) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum_chord_le4 (Nat.cast_nonneg _)) (by norm_num)
    _ = 16 * (C.P_can.oneSkeleton.maxDegree : ℝ) := by ring

private lemma spectralGapRW_le_of_centered_unit_map (Q : ConvexPolytope 3)
    (h3 : SimpleGraph.IsThreeConnected Q.oneSkeleton)
    (hedges : Q.oneSkeleton.edgeFinset.Nonempty)
    (Y : Q.Vertex → Euc 3) (hY_norm : ∀ v : Q.Vertex, ‖Y v‖ = 1)
    (hY_sum_zero : ∑ v : Q.Vertex, Y v = 0)
    (hsum_16 : ∑ u : Q.Vertex, ∑ v ∈ Q.oneSkeleton.neighborFinset u, ‖Y u - Y v‖ ^ 2 ≤
      16 * (Q.oneSkeleton.maxDegree : ℝ)) :
    spectralGapRW Q ≤
      8 * (Q.oneSkeleton.maxDegree : ℝ) / (3 * (Fintype.card Q.Vertex : ℝ)) := by
  obtain ⟨hstat_pos, hstat_sum, _, _, _, _, _⟩ :=
    simpleRandomWalk_reversible_spec Q (by decide)
  have h2E_pos : 0 < 2 * (Q.oneSkeleton.edgeFinset.card : ℝ) :=
    mul_pos two_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr hedges))
  let f_coord (i : Fin 3) (v : Q.Vertex) : ℝ := (Y v).ofLp i
  have hvar_sum_ge :
      (3 * (Fintype.card Q.Vertex : ℝ)) / (2 * (Q.oneSkeleton.edgeFinset.card : ℝ)) ≤
        ∑ i : Fin 3, discreteVar Q (stationaryRW Q) (f_coord i) := by
    have hcoord_var : ∀ i : Fin 3,
        (3 / (2 * (Q.oneSkeleton.edgeFinset.card : ℝ))) *
          (∑ v : Q.Vertex, (f_coord i v) ^ 2) ≤
        discreteVar Q (stationaryRW Q) (f_coord i) := by
      intro i
      set μ_i := discreteMean Q (stationaryRW Q) (f_coord i)
      have hsum_fi_zero : ∑ v : Q.Vertex, f_coord i v = 0 := by
        have h0 := congrArg (fun q : Euc 3 ↦ q.ofLp i) hY_sum_zero
        simpa [f_coord] using h0
      have hstat_ge : ∀ v : Q.Vertex,
          3 / (2 * (Q.oneSkeleton.edgeFinset.card : ℝ)) ≤ stationaryRW Q v := by
        intro v
        unfold stationaryRW
        refine div_le_div_of_nonneg_right ?_ h2E_pos.le
        exact_mod_cast SimpleGraph.IsThreeConnected.three_le_degree h3 v
      have hquad_ge : ∑ v : Q.Vertex, (f_coord i v) ^ 2 ≤
          ∑ v : Q.Vertex, (f_coord i v - μ_i) ^ 2 := by
        have hexp : ∑ v : Q.Vertex, (f_coord i v - μ_i) ^ 2 =
            (∑ v : Q.Vertex, (f_coord i v) ^ 2) -
              2 * μ_i * (∑ v : Q.Vertex, f_coord i v) +
              (Fintype.card Q.Vertex : ℝ) * μ_i ^ 2 := by
          have h1 : ∀ v : Q.Vertex,
              (f_coord i v - μ_i) ^ 2 = (f_coord i v) ^ 2 - 2 * μ_i * f_coord i v + μ_i ^ 2 :=
            fun _ ↦ by ring
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [hexp, hsum_fi_zero, mul_zero, sub_zero]
        have : 0 ≤ (Fintype.card Q.Vertex : ℝ) * μ_i ^ 2 :=
          mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
        linarith
      calc (3 / (2 * (Q.oneSkeleton.edgeFinset.card : ℝ))) * ∑ v : Q.Vertex, (f_coord i v) ^ 2
          ≤ (3 / (2 * (Q.oneSkeleton.edgeFinset.card : ℝ))) *
              ∑ v : Q.Vertex, (f_coord i v - μ_i) ^ 2 :=
            mul_le_mul_of_nonneg_left hquad_ge (div_nonneg (by norm_num) h2E_pos.le)
        _ = ∑ v : Q.Vertex,
              (f_coord i v - μ_i) ^ 2 * (3 / (2 * (Q.oneSkeleton.edgeFinset.card : ℝ))) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        _ ≤ discreteVar Q (stationaryRW Q) (f_coord i) :=
            Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hstat_ge v) (sq_nonneg _)
    calc (3 * (Fintype.card Q.Vertex : ℝ)) / (2 * (Q.oneSkeleton.edgeFinset.card : ℝ))
        = (3 / (2 * (Q.oneSkeleton.edgeFinset.card : ℝ))) * ∑ v : Q.Vertex, ‖Y v‖ ^ 2 := by
            simp_rw [hY_norm, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
            ring
      _ = ∑ i : Fin 3,
            (3 / (2 * (Q.oneSkeleton.edgeFinset.card : ℝ))) *
              ∑ v : Q.Vertex, (f_coord i v) ^ 2 := by
            rw [← Finset.mul_sum, ← Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [EuclideanSpace.norm_sq_eq]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [f_coord, Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ i : Fin 3, discreteVar Q (stationaryRW Q) (f_coord i) :=
          Finset.sum_le_sum fun i _ ↦ hcoord_var i
  have hdir_sum_le :
      ∑ i : Fin 3, graphDirichletForm Q (conductanceRW Q) (f_coord i) ≤
        (8 * (Q.oneSkeleton.maxDegree : ℝ)) / (2 * (Q.oneSkeleton.edgeFinset.card : ℝ)) := by
    have hdir_eq :
        ∑ i : Fin 3, graphDirichletForm Q (conductanceRW Q) (f_coord i) =
          (1 / (4 * (Q.oneSkeleton.edgeFinset.card : ℝ))) *
            ∑ u : Q.Vertex, ∑ v ∈ Q.oneSkeleton.neighborFinset u, ‖Y u - Y v‖ ^ 2 := by
      unfold graphDirichletForm
      rw [← Finset.mul_sum, Finset.sum_comm]
      have hu_eq : ∀ u : Q.Vertex,
          (∑ i : Fin 3, ∑ v ∈ Q.oneSkeleton.neighborFinset u,
            conductanceRW Q u v * (f_coord i u - f_coord i v) ^ 2) =
          (1 / (2 * (Q.oneSkeleton.edgeFinset.card : ℝ))) *
            ∑ v ∈ Q.oneSkeleton.neighborFinset u, ‖Y u - Y v‖ ^ 2 := by
        intro u
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hadj := (Q.oneSkeleton.mem_neighborFinset u v).mp hv
        have hc_eq : conductanceRW Q u v = 1 / (2 * (Q.oneSkeleton.edgeFinset.card : ℝ)) := by
          simp [conductanceRW, hadj]
        simp_rw [hc_eq]
        rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by simp [f_coord, Real.norm_eq_abs, sq_abs]
      simp_rw [hu_eq, ← Finset.mul_sum]
      ring
    rw [hdir_eq]
    calc (1 / (4 * (Q.oneSkeleton.edgeFinset.card : ℝ))) *
          ∑ u : Q.Vertex, ∑ v ∈ Q.oneSkeleton.neighborFinset u, ‖Y u - Y v‖ ^ 2
        ≤ (1 / (4 * (Q.oneSkeleton.edgeFinset.card : ℝ))) *
            (16 * (Q.oneSkeleton.maxDegree : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_16
            (div_nonneg zero_le_one (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
      _ = (8 * (Q.oneSkeleton.maxDegree : ℝ)) / (2 * (Q.oneSkeleton.edgeFinset.card : ℝ)) := by
          field_simp [h2E_pos.ne']; ring
  have hgap_nn : 0 ≤ spectralGapRW Q := by
    refine le_csInf (graphRayleighSet_nonempty Q (by decide) (conductanceRW Q)
      hstat_pos hstat_sum) ?_
    rintro q ⟨f, hv_p, rfl⟩
    exact div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ ↦
      Finset.sum_nonneg fun v _ ↦ mul_nonneg
        (by unfold conductanceRW; split_ifs <;> positivity) (sq_nonneg _))) hv_p.le
  have hray_sum : spectralGapRW Q *
        ((3 * (Fintype.card Q.Vertex : ℝ)) / (2 * (Q.oneSkeleton.edgeFinset.card : ℝ))) ≤
      (8 * (Q.oneSkeleton.maxDegree : ℝ)) / (2 * (Q.oneSkeleton.edgeFinset.card : ℝ)) := by
    calc spectralGapRW Q *
          ((3 * (Fintype.card Q.Vertex : ℝ)) / (2 * (Q.oneSkeleton.edgeFinset.card : ℝ)))
        ≤ spectralGapRW Q * ∑ i : Fin 3, discreteVar Q (stationaryRW Q) (f_coord i) :=
          mul_le_mul_of_nonneg_left hvar_sum_ge hgap_nn
      _ = ∑ i : Fin 3, spectralGapRW Q * discreteVar Q (stationaryRW Q) (f_coord i) :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin 3, graphDirichletForm Q (conductanceRW Q) (f_coord i) :=
          Finset.sum_le_sum fun i _ ↦ graphSpectralGap_mul_var_le Q
            (fun u v _ ↦ by unfold conductanceRW; split_ifs; positivity) hstat_pos (f_coord i)
      _ ≤ (8 * (Q.oneSkeleton.maxDegree : ℝ)) / (2 * (Q.oneSkeleton.edgeFinset.card : ℝ)) :=
          hdir_sum_le
  have h4 : 4 ≤ Fintype.card Q.Vertex := h3.1
  have hV_pos : 0 < 3 * (Fintype.card Q.Vertex : ℝ) :=
    mul_pos (by norm_num) (Nat.cast_pos.mpr (by omega))
  rw [le_div_iff₀ hV_pos]
  have hmul_2E := mul_le_mul_of_nonneg_right hray_sum h2E_pos.le
  field_simp [h2E_pos.ne'] at hmul_2E
  linarith

/-- **Möbius-Centered Spielman–Teng Random-Walk Upper Bound (`L1088, L1126–1132`)**:
for every `P : ConvexPolytope 3` admitting `C : CanonicalMidsphere3 P` with
`HasEdgeSegmentTangency`,
$$\gamma\bigl(K_{\mathrm{RW}}(P)\bigr) \le
  \frac{8\, P.\mathrm{oneSkeleton.maxDegree}}{3\, |V(P)|}.$$ -/
theorem spectralGapRW_le_eight_mul_maxDegree {P : ConvexPolytope 3}
    (C : CanonicalMidsphere3 P) (hseg : C.HasEdgeSegmentTangency) :
    spectralGapRW P ≤
      8 * (P.oneSkeleton.maxDegree : ℝ) / (3 * (Fintype.card P.Vertex : ℝ)) ∧
    spectralGapRW C.P_can ≤
      8 * (C.P_can.oneSkeleton.maxDegree : ℝ) / (3 * (Fintype.card C.P_can.Vertex : ℝ)) := by
  obtain ⟨hle2_can, hiso_can⟩ := spectralGapRW_le_two_and_iso C.P_can (by decide)
  obtain ⟨_, hmax_eq, hcard_eq, hgap_eq⟩ := hiso_can P (by decide) C.iso
  suffices hcan : spectralGapRW C.P_can ≤
      8 * (C.P_can.oneSkeleton.maxDegree : ℝ) / (3 * (Fintype.card C.P_can.Vertex : ℝ)) by
    refine ⟨?_, hcan⟩
    rw [← hgap_eq, ← hmax_eq, ← hcard_eq]
    exact hcan
  have h4 : 4 ≤ Fintype.card C.P_can.Vertex := C.oneSkeleton_isThreeConnected.1
  by_cases hcard4 : Fintype.card C.P_can.Vertex = 4
  · obtain ⟨u₀⟩ := C.P_can.vertex_nonempty (by decide)
    have hdeg3 : 3 ≤ C.P_can.oneSkeleton.maxDegree :=
      (SimpleGraph.IsThreeConnected.three_le_degree C.oneSkeleton_isThreeConnected u₀).trans
        (C.P_can.oneSkeleton.degree_le_maxDegree u₀)
    have hdeg3_r : (3 : ℝ) ≤ (C.P_can.oneSkeleton.maxDegree : ℝ) := by exact_mod_cast hdeg3
    rw [hcard4]
    push_cast
    linarith
  · have hcard5 : 5 ≤ Fintype.card C.P_can.Vertex := by omega
    have : Nonempty C.P_can.Vertex := C.P_can.vertex_nonempty (by decide)
    let x_v (v : C.P_can.Vertex) : Euc 3 := ‖v.1 - C.c‖⁻¹ • (v.1 - C.c)
    let c_v (v : C.P_can.Vertex) : ℝ := (CanonicalMidsphere3.canVertexNormRatio C v)⁻¹
    have hxv_n : ∀ v : C.P_can.Vertex, ‖x_v v‖ = 1 := fun v ↦ by
      have hv_pos : 0 < ‖v.1 - C.c‖ :=
        C.r_mid_pos.trans (by simpa [dist_eq_norm] using C.r_mid_lt_dist_vertex_center v)
      dsimp [x_v]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
    have hcv_Ioo : ∀ v : C.P_can.Vertex, c_v v ∈ Set.Ioo (0 : ℝ) 1 := fun v ↦
      ⟨inv_pos.mpr (C.canVertexNormRatio_pos v),
        inv_lt_one_of_one_lt₀ (C.one_lt_canVertexNormRatio v)⟩
    obtain ⟨η, hη_pos, _, hcard_bad_le2⟩ :=
      exists_boundary_margin_of_cap_card_le_two C hseg hcard5
    obtain ⟨w_min, hw_n, hY_sum_zero⟩ :=
      exists_mobius_centering_point hcard5 x_v hxv_n c_v hcv_Ioo hη_pos hcard_bad_le2
    obtain ⟨hY_norm, hsum_16⟩ :=
      mobius_centered_edge_sq_le_sixteen_maxDegree C hseg w_min hw_n
    exact spectralGapRW_le_of_centered_unit_map C.P_can C.oneSkeleton_isThreeConnected
      C.edgeFinset_nonempty _ hY_norm hY_sum_zero hsum_16

end MobiusSpielmanTeng


/-! ### 4. Two-Sided $\Theta(N_V^{-1})$ Scaling & MainTheorem B
   (`thm_3d_canonical_spectral_sandwich`) -/

/-- General Rayleigh-quotient comparison lemma between two reversible weight pairs `(c₁, m₁)` and
`(c₂, m₂)` on `Q.oneSkeleton`: if `α_c * c₁ u v ≤ c₂ u v` on edges and `m₂ v ≤ β_m * m₁ v` on
vertices (`0 < α_c`, `0 < β_m`), then
`(α_c / β_m) * graphSpectralGap Q c₁ m₁ ≤ graphSpectralGap Q c₂ m₂`. -/
private theorem graphSpectralGap_cmp {d : ℕ} (Q : ConvexPolytope d) (hd : 1 ≤ d)
    {c₁ c₂ m₁ m₂ : _}
    (hc₁_nn : ∀ u v, Q.oneSkeleton.Adj u v → 0 ≤ c₁ u v)
    (hm₁_pos : ∀ v, 0 < m₁ v)
    (hm₂_pos : ∀ v, 0 < m₂ v) (hm₂_sum : ∑ v, m₂ v = 1)
    {α_c β_m : ℝ} (hα : 0 < α_c) (hβ : 0 < β_m)
    (hcond : ∀ u v, Q.oneSkeleton.Adj u v → α_c * c₁ u v ≤ c₂ u v)
    (hmass : ∀ v, m₂ v ≤ β_m * m₁ v) :
    (α_c / β_m) * graphSpectralGap Q c₁ m₁ ≤ graphSpectralGap Q c₂ m₂ := by
  refine le_csInf (graphRayleighSet_nonempty Q hd c₂ hm₂_pos hm₂_sum) ?_
  rintro q ⟨f, hvar₂_pos, rfl⟩
  rw [le_div_iff₀ hvar₂_pos]
  have hvar_cmp : discreteVar Q m₂ f ≤ β_m * discreteVar Q m₁ f := by
    calc discreteVar Q m₂ f
        ≤ ∑ v : Q.Vertex, (f v - discreteMean Q m₁ f) ^ 2 * m₂ v :=
          discreteVar_le_sum_sub_sq Q hm₂_sum f (discreteMean Q m₁ f)
      _ ≤ ∑ v : Q.Vertex, (f v - discreteMean Q m₁ f) ^ 2 * (β_m * m₁ v) :=
          Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hmass v) (sq_nonneg _)
      _ = β_m * discreteVar Q m₁ f := by
          unfold discreteVar; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdir_cmp : α_c * graphDirichletForm Q c₁ f ≤ graphDirichletForm Q c₂ f := by
    unfold graphDirichletForm
    rw [← mul_assoc, mul_comm α_c (1 / 2 : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    have hadj := (Q.oneSkeleton.mem_neighborFinset u v).mp hv
    calc α_c * (c₁ u v * (f u - f v) ^ 2)
        = (α_c * c₁ u v) * (f u - f v) ^ 2 := by ring
      _ ≤ c₂ u v * (f u - f v) ^ 2 := mul_le_mul_of_nonneg_right (hcond u v hadj) (sq_nonneg _)
  have hgap₁_nn : 0 ≤ graphSpectralGap Q c₁ m₁ := by
    by_cases hne : (graphRayleighSet Q c₁ m₁).Nonempty
    · refine le_csInf hne ?_
      rintro r ⟨g, hvg, rfl⟩
      exact div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ ↦
        Finset.sum_nonneg fun v hv ↦
          mul_nonneg (hc₁_nn u v ((Q.oneSkeleton.mem_neighborFinset u v).mp hv)) (sq_nonneg _)))
        hvg.le
    · rw [graphSpectralGap, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
  have hray₁ := graphSpectralGap_mul_var_le Q hc₁_nn hm₁_pos f
  calc (α_c / β_m) * graphSpectralGap Q c₁ m₁ * discreteVar Q m₂ f
      ≤ (α_c / β_m) * graphSpectralGap Q c₁ m₁ * (β_m * discreteVar Q m₁ f) :=
        mul_le_mul_of_nonneg_left hvar_cmp (mul_nonneg (div_pos hα hβ).le hgap₁_nn)
    _ = α_c * (graphSpectralGap Q c₁ m₁ * discreteVar Q m₁ f) := by
        field_simp [hβ.ne']
    _ ≤ α_c * graphDirichletForm Q c₁ f := mul_le_mul_of_nonneg_left hray₁ hα.le
    _ ≤ graphDirichletForm Q c₂ f := hdir_cmp

/-- Explicit lower constant $c_{\mathrm{std}}(\delta_0, R_0, \tau_0) > 0$ for
$\gamma(K_{\mathrm{std}}^{\mathrm{can}})$ in `thm_3d_canonical_spectral_sandwich` Part (3)
(`L1115, L1173–1176`). -/
def canonicalStdGapLower (δ₀ : ℕ) (R₀ τ₀ : ℝ) : ℝ :=
  let A_lo := 12 * Real.sqrt 3 / (τ₀ ^ 2 * (3 + 2 * (δ₀ : ℝ)))
  let A_hi := (2 * Real.sqrt 3 / 3) * (δ₀ : ℝ) * τ₀ ^ 2 * R₀ * (R₀ + 1)
  let m_lo := 12 * Real.sqrt 3 / (τ₀ ^ 2 * (3 + 2 * (δ₀ : ℝ)) * A_hi)
  let m_hi := (2 * Real.sqrt 3 / 3) * (δ₀ : ℝ) * τ₀ ^ 2 * R₀ * (R₀ + 1) / A_lo
  let c_lo := (2 / Real.sqrt 3) / A_hi
  let c_hi := (2 / Real.sqrt 3) * sphericalRingConst δ₀ R₀ ^ 2 / A_lo
  let M_hi := (δ₀ : ℝ) * c_hi / m_lo
  min (1 / (4 * M_hi * R₀ ^ 2)) ((c_lo / c_hi) * (m_lo / m_hi) * (1 / (4 * M_hi * R₀ ^ 2)))

/-- Explicit upper constant $C_{\mathrm{std}}(\delta_0, R_0, \tau_0) > 0$ for
$\gamma(K_{\mathrm{std}}^{\mathrm{can}})$ in `thm_3d_canonical_spectral_sandwich` Part (3)
(`L1115, L1177`). -/
def canonicalStdGapUpper (δ₀ : ℕ) (R₀ τ₀ : ℝ) : ℝ :=
  let A_lo := 12 * Real.sqrt 3 / (τ₀ ^ 2 * (3 + 2 * (δ₀ : ℝ)))
  let A_hi := (2 * Real.sqrt 3 / 3) * (δ₀ : ℝ) * τ₀ ^ 2 * R₀ * (R₀ + 1)
  let m_lo := 12 * Real.sqrt 3 / (τ₀ ^ 2 * (3 + 2 * (δ₀ : ℝ)) * A_hi)
  let m_hi := (2 * Real.sqrt 3 / 3) * (δ₀ : ℝ) * τ₀ ^ 2 * R₀ * (R₀ + 1) / A_lo
  let c_lo := (2 / Real.sqrt 3) / A_hi
  let c_hi := (2 / Real.sqrt 3) * sphericalRingConst δ₀ R₀ ^ 2 / A_lo
  let M_lo := 3 * c_lo / m_hi
  ((δ₀ : ℝ) * c_hi * ((δ₀ : ℝ) / (3 * m_lo)) * (8 * (δ₀ : ℝ) / 3)) / M_lo

/-- Explicit lower constant $c_{\mathrm{RW}}(\delta_0, R_0, \tau_0) > 0$ for
$\gamma(K_{\mathrm{RW}})$
in `thm_3d_canonical_spectral_sandwich` Part (3) (`L1115, L1177`). -/
def canonicalRWGapLower (δ₀ : ℕ) (R₀ τ₀ : ℝ) : ℝ :=
  let A_lo := 12 * Real.sqrt 3 / (τ₀ ^ 2 * (3 + 2 * (δ₀ : ℝ)))
  let A_hi := (2 * Real.sqrt 3 / 3) * (δ₀ : ℝ) * τ₀ ^ 2 * R₀ * (R₀ + 1)
  let m_lo := 12 * Real.sqrt 3 / (τ₀ ^ 2 * (3 + 2 * (δ₀ : ℝ)) * A_hi)
  let c_hi := (2 / Real.sqrt 3) * sphericalRingConst δ₀ R₀ ^ 2 / A_lo
  (1 / ((δ₀ : ℝ) * c_hi)) * (3 * m_lo / (δ₀ : ℝ)) * (1 / (4 * R₀ ^ 2))

/-- **Two-Sided $\Theta(N_V^{-1})$ Spectral Scaling on Quasi-Uniform Canonical Triangulations
(`L1115, L1173–1178`)**: under `IsSimplicialPolytope C.P_can`, `C.P_can.oneSkeleton.maxDegree ≤ δ₀`
(`3 ≤ δ₀`), `C.canCircumradius ≤ R₀` (`1 < R₀`), and global tangent quasi-uniformity
`∀ u v, C.canTangentLen u ≤ τ₀ * C.canTangentLen v` (`1 ≤ τ₀`), every pulling triangulation
`T : PullingTriangulation C.P_can` satisfies explicit two-sided $\Theta_{\delta_0, R_0,
\tau_0}(N_V^{-1})$
bounds on `spectralGapStd C.P_can T`, `spectralGapStdOf` for `(orbitAvgConductance,
orbitAvgBaryWeight)`,
and `spectralGapRW P`. -/
theorem canonical_quasiUniform_theta_scaling {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P)
    (hseg : C.HasEdgeSegmentTangency) (hSimp : IsSimplicialPolytope C.P_can)
    {δ₀ : ℕ} (hδ₀ : 3 ≤ δ₀) (hdeg : C.P_can.oneSkeleton.maxDegree ≤ δ₀)
    {R₀ : ℝ} (hR₀ : 1 < R₀) (hR_can : C.canCircumradius ≤ R₀)
    {τ₀ : ℝ} (hτ₀ : 1 ≤ τ₀)
    (hquasi : ∀ u v : C.P_can.Vertex, C.canTangentLen u ≤ τ₀ * C.canTangentLen v) :
    let N_V := (Fintype.card P.Vertex : ℝ)
    0 < canonicalStdGapLower δ₀ R₀ τ₀ ∧
    0 < canonicalStdGapUpper δ₀ R₀ τ₀ ∧
    0 < canonicalRWGapLower δ₀ R₀ τ₀ ∧
    canonicalRWGapLower δ₀ R₀ τ₀ / N_V ≤ spectralGapRW P ∧
    spectralGapRW P ≤ (8 * (δ₀ : ℝ) / 3) / N_V ∧
    ∀ T : PullingTriangulation C.P_can,
      canonicalStdGapLower δ₀ R₀ τ₀ / N_V ≤ spectralGapStd C.P_can T ∧
      spectralGapStd C.P_can T ≤ canonicalStdGapUpper δ₀ R₀ τ₀ / N_V ∧
      canonicalStdGapLower δ₀ R₀ τ₀ / N_V ≤
        spectralGapStdOf C.P_can (orbitAvgConductance C.P_can T) (orbitAvgBaryWeight C.P_can T) ∧
      spectralGapStdOf C.P_can (orbitAvgConductance C.P_can T) (orbitAvgBaryWeight C.P_can T) ≤
        canonicalStdGapUpper δ₀ R₀ τ₀ / N_V := by
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hring_gt1 := one_lt_sphericalRingConst hδ₀ hR₀
  have hring_pos : 0 < sphericalRingConst δ₀ R₀ := one_pos.trans hring_gt1
  have hτ₀_pos : 0 < τ₀ := one_pos.trans_le hτ₀
  have hR₀_pos : 0 < R₀ := one_pos.trans hR₀
  have hδ₀_pos : 0 < (δ₀ : ℝ) := by positivity
  set A_lo := 12 * Real.sqrt 3 / (τ₀ ^ 2 * (3 + 2 * (δ₀ : ℝ)))
  set A_hi := (2 * Real.sqrt 3 / 3) * (δ₀ : ℝ) * τ₀ ^ 2 * R₀ * (R₀ + 1)
  set m_lo := 12 * Real.sqrt 3 / (τ₀ ^ 2 * (3 + 2 * (δ₀ : ℝ)) * A_hi)
  set m_hi := (2 * Real.sqrt 3 / 3) * (δ₀ : ℝ) * τ₀ ^ 2 * R₀ * (R₀ + 1) / A_lo
  set c_lo := (2 / Real.sqrt 3) / A_hi
  set c_hi := (2 / Real.sqrt 3) * sphericalRingConst δ₀ R₀ ^ 2 / A_lo
  set M_lo := 3 * c_lo / m_hi
  set M_hi := (δ₀ : ℝ) * c_hi / m_lo
  have hAlo_pos : 0 < A_lo := by dsimp [A_lo]; positivity
  have hAhi_pos : 0 < A_hi := by dsimp [A_hi]; positivity
  have hmlo_pos : 0 < m_lo := by dsimp [m_lo]; positivity
  have hmhi_pos : 0 < m_hi := by dsimp [m_hi]; positivity
  have hclo_pos : 0 < c_lo := by dsimp [c_lo]; positivity
  have hchi_pos : 0 < c_hi := by dsimp [c_hi]; positivity
  have hMlo_pos : 0 < M_lo := by dsimp [M_lo]; positivity
  have hMhi_pos : 0 < M_hi := by dsimp [M_hi]; positivity
  have hc_std_lo_pos : 0 < canonicalStdGapLower δ₀ R₀ τ₀ := by
    change 0 < min (1 / (4 * M_hi * R₀ ^ 2))
      ((c_lo / c_hi) * (m_lo / m_hi) * (1 / (4 * M_hi * R₀ ^ 2)))
    exact lt_min (by positivity) (by positivity)
  have hc_std_hi_pos : 0 < canonicalStdGapUpper δ₀ R₀ τ₀ := by
    change 0 < ((δ₀ : ℝ) * c_hi * ((δ₀ : ℝ) / (3 * m_lo)) * (8 * (δ₀ : ℝ) / 3)) / M_lo
    positivity
  have hc_rw_lo_pos : 0 < canonicalRWGapLower δ₀ R₀ τ₀ := by
    change 0 < (1 / ((δ₀ : ℝ) * c_hi)) * (3 * m_lo / (δ₀ : ℝ)) * (1 / (4 * R₀ ^ 2))
    positivity
  obtain ⟨_, hiso_can⟩ := spectralGapRW_le_two_and_iso C.P_can (by decide)
  obtain ⟨_, hmax_iso, hcard_iso, hgap_iso⟩ := hiso_can P (by decide) C.iso
  set N_V := (Fintype.card C.P_can.Vertex : ℝ)
  have hNV_eq : (Fintype.card P.Vertex : ℝ) = N_V := by
    dsimp only [N_V]; exact_mod_cast hcard_iso.symm
  have hNV_pos : 0 < N_V := Nat.cast_pos.mpr (card_can_vertex_pos C)
  -- Step 1: Uniform bounds on `C.canTangentLen v ^ 2` across all `v : C.P_can.Vertex`:
  obtain ⟨hub_tsum, hlb_tsum⟩ := C.sum_canTangentLen_sq_bounds hseg
  have hsum_hi := hub_tsum hR₀ hR_can
  have hsum_lo := hlb_tsum hSimp hδ₀ hdeg
  let t_min := (Finset.univ : Finset C.P_can.Vertex).inf' Finset.univ_nonempty C.canTangentLen
  let t_max := (Finset.univ : Finset C.P_can.Vertex).sup' Finset.univ_nonempty C.canTangentLen
  obtain ⟨v_min, _, hv_min_eq⟩ :=
    (Finset.univ : Finset C.P_can.Vertex).exists_mem_eq_inf' Finset.univ_nonempty C.canTangentLen
  obtain ⟨v_max, _, hv_max_eq⟩ :=
    (Finset.univ : Finset C.P_can.Vertex).exists_mem_eq_sup' Finset.univ_nonempty C.canTangentLen
  have ht_min_pos : 0 < t_min := by
    change 0 < Finset.univ.inf' _ _; rw [hv_min_eq]; exact C.canTangentLen_pos v_min
  have ht_max_le_τ : t_max ≤ τ₀ * t_min := by
    change Finset.univ.sup' _ _ ≤ τ₀ * Finset.univ.inf' _ _
    rw [hv_max_eq, hv_min_eq]
    exact hquasi v_max v_min
  have ht_min_sq_ub : t_min ^ 2 ≤ 2 * R₀ * (R₀ + 1) / N_V := by
    rw [le_div_iff₀ hNV_pos, mul_comm]
    calc N_V * t_min ^ 2 = ∑ _v : C.P_can.Vertex, t_min ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ ∑ v : C.P_can.Vertex, C.canTangentLen v ^ 2 :=
          Finset.sum_le_sum fun v _ ↦
            pow_le_pow_left₀ ht_min_pos.le (Finset.inf'_le _ (Finset.mem_univ v)) 2
      _ ≤ 2 * R₀ * (R₀ + 1) := hsum_hi
  have ht_max_sq_ub : t_max ^ 2 ≤ 2 * τ₀ ^ 2 * R₀ * (R₀ + 1) / N_V := by
    calc t_max ^ 2 ≤ (τ₀ * t_min) ^ 2 := pow_le_pow_left₀ (ht_min_pos.le.trans (by
          change t_min ≤ t_max
          exact (Finset.inf'_le _ (Finset.mem_univ v_min)).trans
            (Finset.le_sup' _ (Finset.mem_univ v_min)))) ht_max_le_τ 2
      _ = τ₀ ^ 2 * t_min ^ 2 := mul_pow _ _ 2
      _ ≤ τ₀ ^ 2 * (2 * R₀ * (R₀ + 1) / N_V) :=
          mul_le_mul_of_nonneg_left ht_min_sq_ub (sq_nonneg _)
      _ = 2 * τ₀ ^ 2 * R₀ * (R₀ + 1) / N_V := by ring
  have ht_min_sq_lb : 12 / (τ₀ ^ 2 * (3 + 2 * (δ₀ : ℝ)) * N_V) ≤ t_min ^ 2 := by
    have h1 : 12 / (3 + 2 * (δ₀ : ℝ)) ≤ N_V * (τ₀ ^ 2 * t_min ^ 2) := by
      calc 12 / (3 + 2 * (δ₀ : ℝ)) ≤ ∑ v : C.P_can.Vertex, C.canTangentLen v ^ 2 := hsum_lo
        _ ≤ ∑ _v : C.P_can.Vertex, t_max ^ 2 :=
            Finset.sum_le_sum fun v _ ↦
              pow_le_pow_left₀ (C.canTangentLen_pos v).le (Finset.le_sup' _ (Finset.mem_univ v)) 2
        _ = N_V * t_max ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ N_V * (τ₀ * t_min) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (ht_min_pos.le.trans (Finset.le_sup' _ (Finset.mem_univ v_min) |>
                (Finset.inf'_le _ (Finset.mem_univ v_min)).trans)) ht_max_le_τ 2) hNV_pos.le
        _ = N_V * (τ₀ ^ 2 * t_min ^ 2) := by ring
    rw [div_le_iff₀ (by positivity)]
    have hd_pos : 0 < 3 + 2 * (δ₀ : ℝ) := by positivity
    have h2 := (div_le_iff₀ hd_pos).mp h1
    linarith
  -- Step 2: RW upper bound `(8 * δ₀ / 3) / N_V` and edge count bounds `3 * N_V ≤ 2 * |E| ≤ δ₀ *
  -- N_V`:
  have hrw_ub_P : spectralGapRW P ≤ (8 * (δ₀ : ℝ) / 3) / (Fintype.card P.Vertex : ℝ) := by
    obtain ⟨hub_P, _⟩ := spectralGapRW_le_eight_mul_maxDegree C hseg
    rw [← hmax_iso] at hub_P
    rw [hNV_eq] at hub_P ⊢
    refine hub_P.trans ?_
    rw [div_div]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast Nat.mul_le_mul_left 8 hdeg) (by positivity)
  have h2E_bounds : 3 * N_V ≤ 2 * (C.P_can.oneSkeleton.edgeFinset.card : ℝ) ∧
      2 * (C.P_can.oneSkeleton.edgeFinset.card : ℝ) ≤ (δ₀ : ℝ) * N_V := by
    have hhs : 2 * (C.P_can.oneSkeleton.edgeFinset.card : ℝ) =
        ∑ v : C.P_can.Vertex, (C.P_can.oneSkeleton.degree v : ℝ) := by
      exact_mod_cast C.P_can.oneSkeleton.sum_degrees_eq_twice_card_edges.symm
    rw [hhs]
    refine ⟨?_, ?_⟩
    · calc 3 * N_V = ∑ _v : C.P_can.Vertex, (3 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ v : C.P_can.Vertex, (C.P_can.oneSkeleton.degree v : ℝ) :=
            Finset.sum_le_sum fun v _ ↦ by
              exact_mod_cast SimpleGraph.IsThreeConnected.three_le_degree
                  C.oneSkeleton_isThreeConnected v
    · calc ∑ v : C.P_can.Vertex, (C.P_can.oneSkeleton.degree v : ℝ)
          ≤ ∑ _v : C.P_can.Vertex, (δ₀ : ℝ) :=
            Finset.sum_le_sum fun v _ ↦ by
              exact_mod_cast (C.P_can.oneSkeleton.degree_le_maxDegree v).trans hdeg
        _ = (δ₀ : ℝ) * N_V := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hstat_bounds : ∀ v : C.P_can.Vertex,
      3 / ((δ₀ : ℝ) * N_V) ≤ stationaryRW C.P_can v ∧
      stationaryRW C.P_can v ≤ (δ₀ : ℝ) / (3 * N_V) := fun v ↦ by
    unfold stationaryRW
    have hdv_lo : (3 : ℝ) ≤ (C.P_can.oneSkeleton.degree v : ℝ) := by
      exact_mod_cast SimpleGraph.IsThreeConnected.three_le_degree C.oneSkeleton_isThreeConnected v
    have hdv_hi : (C.P_can.oneSkeleton.degree v : ℝ) ≤ (δ₀ : ℝ) := by
      exact_mod_cast (C.P_can.oneSkeleton.degree_le_maxDegree v).trans hdeg
    have h2E_pos : 0 < 2 * (C.P_can.oneSkeleton.edgeFinset.card : ℝ) := by linarith
    refine ⟨?_, ?_⟩
    · calc 3 / ((δ₀ : ℝ) * N_V) ≤ 3 / (2 * (C.P_can.oneSkeleton.edgeFinset.card : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) h2E_pos h2E_bounds.2
        _ ≤ _ := div_le_div_of_nonneg_right hdv_lo h2E_pos.le
    · calc (C.P_can.oneSkeleton.degree v : ℝ) / (2 * (C.P_can.oneSkeleton.edgeFinset.card : ℝ))
          ≤ (δ₀ : ℝ) / (2 * (C.P_can.oneSkeleton.edgeFinset.card : ℝ)) :=
            div_le_div_of_nonneg_right hdv_hi h2E_pos.le
        _ ≤ (δ₀ : ℝ) / (3 * N_V) :=
            div_le_div_of_nonneg_left hδ₀_pos.le (by positivity) h2E_bounds.1
  -- Step 3: For any `T : PullingTriangulation C.P_can`, bound cell areas, surface area,
  -- `baryWeight`, conductances, `maxConductanceDeg`, `spectralGapStd`, and `spectralGapRW`!
  obtain ⟨_, _, _, hring_cond⟩ :=
    thm_spherical_ring_lemma C hseg hSimp hδ₀ hdeg hR₀ hR_can
  have hper_T : ∀ T : PullingTriangulation C.P_can,
      canonicalRWGapLower δ₀ R₀ τ₀ / N_V ≤ spectralGapRW C.P_can ∧
      canonicalStdGapLower δ₀ R₀ τ₀ / N_V ≤ spectralGapStd C.P_can T ∧
      spectralGapStd C.P_can T ≤ canonicalStdGapUpper δ₀ R₀ τ₀ / N_V ∧
      canonicalStdGapLower δ₀ R₀ τ₀ / N_V ≤
        spectralGapStdOf C.P_can (orbitAvgConductance C.P_can T) (orbitAvgBaryWeight C.P_can T) ∧
      spectralGapStdOf C.P_can (orbitAvgConductance C.P_can T) (orbitAvgBaryWeight C.P_can T) ≤
        canonicalStdGapUpper δ₀ R₀ τ₀ / N_V := by
    intro T
    -- Cell area formula `simplexVolume (T.simplex c) = C.r_mid ^ 2 * √((t₀+t₁+t₂) t₀ t₁ t₂)`:
    have hcell_vol : ∀ c : T.Cell,
        Real.sqrt 3 * C.r_mid ^ 2 * t_min ^ 2 ≤ simplexVolume (T.simplex c) ∧
        simplexVolume (T.simplex c) ≤ Real.sqrt 3 * C.r_mid ^ 2 * t_max ^ 2 := by
      intro c
      set u₀ := T.cellVertex c 0
      set u₁ := T.cellVertex c 1
      set u₂ := T.cellVertex c 2
      set a := C.canTangentLen u₀
      set b := C.canTangentLen u₁
      set g := C.canTangentLen u₂
      have ha_pos : 0 < a := C.canTangentLen_pos u₀
      have hb_pos : 0 < b := C.canTangentLen_pos u₁
      have hg_pos : 0 < g := C.canTangentLen_pos u₂
      have ha_lo : t_min ≤ a := Finset.inf'_le C.canTangentLen (Finset.mem_univ u₀)
      have hb_lo : t_min ≤ b := Finset.inf'_le C.canTangentLen (Finset.mem_univ u₁)
      have hg_lo : t_min ≤ g := Finset.inf'_le C.canTangentLen (Finset.mem_univ u₂)
      have ha_hi : a ≤ t_max := Finset.le_sup' C.canTangentLen (Finset.mem_univ u₀)
      have hb_hi : b ≤ t_max := Finset.le_sup' C.canTangentLen (Finset.mem_univ u₁)
      have hg_hi : g ≤ t_max := Finset.le_sup' C.canTangentLen (Finset.mem_univ u₂)
      have hd01 : ‖(T.simplex c).vertex 0 - (T.simplex c).vertex 1‖ = C.r_mid * (a + b) := by
        rw [pullingCell_vertex_dist_eq C.P_can T c 0 1,
          C.edge_len_eq_r_mid_mul_add_canTangentLen hseg
            (hSimp.adj_of_mem_facet (T.cellVertex_mem_facet c 0) (T.cellVertex_mem_facet c 1)
              ((T.cellVertex_injective c).ne (by decide)))]
      have hd12 : ‖(T.simplex c).vertex 1 - (T.simplex c).vertex 2‖ = C.r_mid * (b + g) := by
        rw [pullingCell_vertex_dist_eq C.P_can T c 1 2,
          C.edge_len_eq_r_mid_mul_add_canTangentLen hseg
            (hSimp.adj_of_mem_facet (T.cellVertex_mem_facet c 1) (T.cellVertex_mem_facet c 2)
              ((T.cellVertex_injective c).ne (by decide)))]
      have hd20 : ‖(T.simplex c).vertex 2 - (T.simplex c).vertex 0‖ = C.r_mid * (g + a) := by
        rw [pullingCell_vertex_dist_eq C.P_can T c 2 0,
          C.edge_len_eq_r_mid_mul_add_canTangentLen hseg
            (hSimp.adj_of_mem_facet (T.cellVertex_mem_facet c 2) (T.cellVertex_mem_facet c 0)
              ((T.cellVertex_injective c).ne (by decide)))]
      -- Compute `simplexVolume (T.simplex c) ^ 2` via Gram determinant of `v₁ - v₀, v₂ - v₀`:
      have hvol_sq : simplexVolume (T.simplex c) ^ 2 =
          C.r_mid ^ 4 * ((a + b + g) * a * b * g) := by
        set σ := T.simplex c
        have hvol_sin := triangle_simplexVolume_eq_half_sin σ
          (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
        set vec_a := σ.vertex 0 - σ.vertex 2
        set vec_b := σ.vertex 1 - σ.vertex 2
        have hna : ‖vec_a‖ = C.r_mid * (g + a) := by
          dsimp [vec_a]; rw [norm_sub_rev, hd20]
        have hnb : ‖vec_b‖ = C.r_mid * (b + g) := hd12
        have hnab : ‖vec_a - vec_b‖ = C.r_mid * (a + b) := by
          rw [show vec_a - vec_b = σ.vertex 0 - σ.vertex 1 by dsimp [vec_a, vec_b]; abel, hd01]
        have h2in : 2 * ⟪vec_a, vec_b⟫ = ‖vec_a‖ ^ 2 + ‖vec_b‖ ^ 2 - ‖vec_a - vec_b‖ ^ 2 := by
          have := norm_sub_sq_real vec_a vec_b; linarith
        have hsin_prod := InnerProductGeometry.sin_angle_mul_norm_mul_norm vec_a vec_b
        have h2vol_sq :
            (2 * simplexVolume σ) ^ 2 = ‖vec_a‖ ^ 2 * ‖vec_b‖ ^ 2 - ⟪vec_a, vec_b⟫ ^ 2 := by
          have hrew : 2 * simplexVolume σ =
              Real.sin (InnerProductGeometry.angle vec_a vec_b) * (‖vec_a‖ * ‖vec_b‖) := by
            rw [hvol_sin]; dsimp [triangleOppositeAngle, vec_a, vec_b]; ring
          rw [hrew, hsin_prod, Real.sq_sqrt]
          · simp only [real_inner_self_eq_norm_sq, sq]
          · have hcs := abs_real_inner_le_norm vec_a vec_b
            have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
            rw [sq_abs, mul_pow] at hsq
            simp only [real_inner_self_eq_norm_sq, sq] at hsq ⊢
            linarith
        have h16_vol : 16 * simplexVolume σ ^ 2 =
            16 * (C.r_mid ^ 4 * ((a + b + g) * a * b * g)) := by
          have h4 : 16 * simplexVolume σ ^ 2 = 4 * (2 * simplexVolume σ) ^ 2 := by ring
          rw [h4, h2vol_sq]
          have halg : 4 * (‖vec_a‖ ^ 2 * ‖vec_b‖ ^ 2 - ⟪vec_a, vec_b⟫ ^ 2) =
              4 * ‖vec_a‖ ^ 2 * ‖vec_b‖ ^ 2 - (2 * ⟪vec_a, vec_b⟫) ^ 2 := by ring
          rw [halg, h2in, hna, hnb, hnab]
          ring
        linarith
      have hlo_sq : (Real.sqrt 3 * C.r_mid ^ 2 * t_min ^ 2) ^ 2 ≤
          simplexVolume (T.simplex c) ^ 2 := by
        rw [hvol_sq, mul_pow, mul_pow, hsq3_sq]
        have hp1 : 3 * t_min ≤ a + b + g := by linarith
        have hp2 : t_min ^ 3 ≤ a * b * g := by
          calc t_min ^ 3 = t_min * t_min * t_min := by ring
            _ ≤ a * b * g :=
                mul_le_mul (mul_le_mul ha_lo hb_lo ht_min_pos.le (ht_min_pos.le.trans ha_lo))
                hg_lo ht_min_pos.le (by positivity)
        calc 3 * (C.r_mid ^ 2) ^ 2 * (t_min ^ 2) ^ 2
            = C.r_mid ^ 4 * ((3 * t_min) * t_min ^ 3) := by ring
          _ ≤ C.r_mid ^ 4 * ((a + b + g) * (a * b * g)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hp1 hp2 (by positivity) (by positivity)) (by positivity)
          _ = C.r_mid ^ 4 * ((a + b + g) * a * b * g) := by ring
      have hhi_sq : simplexVolume (T.simplex c) ^ 2 ≤
          (Real.sqrt 3 * C.r_mid ^ 2 * t_max ^ 2) ^ 2 := by
        rw [hvol_sq, mul_pow, mul_pow, hsq3_sq]
        have hp1 : a + b + g ≤ 3 * t_max := by linarith
        have ht_max_pos : 0 < t_max := ht_min_pos.trans_le ha_lo |>.trans_le ha_hi
        have hp2 : a * b * g ≤ t_max ^ 3 := by
          calc a * b * g ≤ t_max * t_max * t_max :=
                mul_le_mul (mul_le_mul ha_hi hb_hi (ht_min_pos.le.trans hb_lo) ht_max_pos.le)
                  hg_hi (ht_min_pos.le.trans hg_lo) (by positivity)
            _ = t_max ^ 3 := by ring
        calc C.r_mid ^ 4 * ((a + b + g) * a * b * g)
            = C.r_mid ^ 4 * ((a + b + g) * (a * b * g)) := by ring
          _ ≤ C.r_mid ^ 4 * ((3 * t_max) * t_max ^ 3) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hp1 hp2 (by positivity) (by positivity)) (by positivity)
          _ = 3 * (C.r_mid ^ 2) ^ 2 * (t_max ^ 2) ^ 2 := by ring
      exact ⟨le_of_sq_le_sq hlo_sq (simplexVolume_pos (T.simplex c)).le,
        le_of_sq_le_sq hhi_sq (by positivity)⟩
    -- Number of cells incident to `v` equals `degree v ∈ [3, δ₀]`, and `N_V ≤ |Cell| ≤ (δ₀ / 3) *
    -- N_V`:
    have hcell_inc_card : ∀ v : C.P_can.Vertex,
        (Finset.univ.filter (fun c : T.Cell ↦ ∃ i : Fin 3, T.cellVertex c i = v)).card =
          C.P_can.oneSkeleton.degree v := by
      intro v
      rw [← CanonicalMidsphere3.simplicial_incident_facets_card_eq_degree C.P_can hSimp v]
      apply Finset.card_bij (fun c _ ↦ T.cellFacet c)
      · intro c hc
        obtain ⟨i, rfl⟩ := (Finset.mem_filter.mp hc).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.cellVertex_mem_facet c i⟩
      · intro c₁ _ c₂ _ hF
        have h1 := T.simplicial_card_cell_per_facet hSimp (T.cellFacet c₂)
        exact Finset.card_le_one.mp h1.le c₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ c₁, hF⟩)
          c₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ c₂, rfl⟩)
      · intro F hF
        obtain ⟨_, hvF⟩ := Finset.mem_filter.mp hF
        have h1 := T.simplicial_card_cell_per_facet hSimp F
        obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega :
          0 < (Finset.univ.filter (fun c : T.Cell ↦ T.cellFacet c = F)).card)
        have hcF : T.cellFacet c = F := (Finset.mem_filter.mp hc).2
        have himg : Finset.univ.image (T.cellVertex c) = (T.cellFacet c).vertices := by
          apply Finset.eq_of_subset_of_card_le
          · intro q hq; obtain ⟨i, _, rfl⟩ :=
              Finset.mem_image.mp hq; exact T.cellVertex_mem_facet c i
          · rw [hSimp.facet_card_eq (T.cellFacet c),
              Finset.card_image_of_injective Finset.univ (T.cellVertex_injective c),
              Finset.card_univ, Fintype.card_fin]
        have hv_img : v ∈ Finset.univ.image (T.cellVertex c) := by rw [himg, hcF]; exact hvF
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv_img
        exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨i, hi⟩⟩, hcF⟩
    have hcard_cells : N_V ≤ (Fintype.card T.Cell : ℝ) ∧
        (Fintype.card T.Cell : ℝ) ≤ ((δ₀ : ℝ) / 3) * N_V := by
      have h3C : 3 * Fintype.card T.Cell = ∑ v : C.P_can.Vertex, C.P_can.oneSkeleton.degree v := by
        simp_rw [← hcell_inc_card]
        have hsum_ind : (∑ v : C.P_can.Vertex,
              (Finset.univ.filter (fun c : T.Cell ↦ ∃ i : Fin 3, T.cellVertex c i = v)).card) =
            ∑ c : T.Cell, 3 := by
          calc (∑ v : C.P_can.Vertex,
                  (Finset.univ.filter (fun c : T.Cell ↦ ∃ i : Fin 3, T.cellVertex c i = v)).card)
              = ∑ v : C.P_can.Vertex, ∑ c : T.Cell,
                  (if ∃ i : Fin 3, T.cellVertex c i = v then 1 else 0) := by
                refine Finset.sum_congr rfl fun v _ ↦ ?_
                rw [Finset.card_filter]
            _ = ∑ c : T.Cell, ∑ v : C.P_can.Vertex,
                  (if ∃ i : Fin 3, T.cellVertex c i = v then 1 else 0) := Finset.sum_comm
            _ = ∑ c : T.Cell, 3 := by
                refine Finset.sum_congr rfl fun c _ ↦ ?_
                rw [← Finset.card_filter]
                have heq_im : Finset.univ.filter (fun v ↦ ∃ i : Fin 3, T.cellVertex c i = v) =
                    Finset.univ.image (T.cellVertex c) := by
                  ext v; simp
                rw [heq_im, Finset.card_image_of_injective Finset.univ (T.cellVertex_injective c),
                  Finset.card_univ, Fintype.card_fin]
        rw [hsum_ind, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      have h3C_r : 3 * (Fintype.card T.Cell : ℝ) =
          ∑ v : C.P_can.Vertex, (C.P_can.oneSkeleton.degree v : ℝ) := by exact_mod_cast h3C
      have hhs : 2 * (C.P_can.oneSkeleton.edgeFinset.card : ℝ) =
          ∑ v : C.P_can.Vertex, (C.P_can.oneSkeleton.degree v : ℝ) := by
        exact_mod_cast C.P_can.oneSkeleton.sum_degrees_eq_twice_card_edges.symm
      refine ⟨by linarith [h2E_bounds.1], by linarith [h2E_bounds.2]⟩
    -- Surface area `A := (boundaryArea C.P_can).toReal = ∑ c : T.Cell, simplexVolume (T.simplex
    -- c)`:
    have hArea_bounds : A_lo * C.r_mid ^ 2 ≤ (boundaryArea C.P_can).toReal ∧
        (boundaryArea C.P_can).toReal ≤ A_hi * C.r_mid ^ 2 := by
      have hA_eq : (boundaryArea C.P_can).toReal = ∑ c : T.Cell, simplexVolume (T.simplex c) :=
        T.boundaryArea_toReal_eq_sum_simplexVolume
      rw [hA_eq]
      refine ⟨?_, ?_⟩
      · calc A_lo * C.r_mid ^ 2
            = N_V * (Real.sqrt 3 * C.r_mid ^ 2 * (12 / (τ₀ ^ 2 * (3 + 2 * (δ₀ : ℝ)) * N_V))) := by
              dsimp [A_lo]; field_simp [hNV_pos.ne', hτ₀_pos.ne']
          _ ≤ (Fintype.card T.Cell : ℝ) * (Real.sqrt 3 * C.r_mid ^ 2 * t_min ^ 2) :=
              mul_le_mul hcard_cells.1
                (mul_le_mul_of_nonneg_left ht_min_sq_lb (by positivity))
                (by positivity) (by positivity)
          _ = ∑ _c : T.Cell, Real.sqrt 3 * C.r_mid ^ 2 * t_min ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ ∑ c : T.Cell, simplexVolume (T.simplex c) :=
              Finset.sum_le_sum fun c _ ↦ (hcell_vol c).1
      · calc ∑ c : T.Cell, simplexVolume (T.simplex c)
            ≤ ∑ _c : T.Cell, Real.sqrt 3 * C.r_mid ^ 2 * t_max ^ 2 :=
              Finset.sum_le_sum fun c _ ↦ (hcell_vol c).2
          _ = (Fintype.card T.Cell : ℝ) * (Real.sqrt 3 * C.r_mid ^ 2 * t_max ^ 2) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ (((δ₀ : ℝ) / 3) * N_V) *
                (Real.sqrt 3 * C.r_mid ^ 2 * (2 * τ₀ ^ 2 * R₀ * (R₀ + 1) / N_V)) :=
              mul_le_mul hcard_cells.2
                (mul_le_mul_of_nonneg_left ht_max_sq_ub (by positivity))
                (by positivity) (by positivity)
          _ = A_hi * C.r_mid ^ 2 := by
              dsimp [A_hi]; field_simp [hNV_pos.ne']
    -- Vertex mass bounds for BOTH `T.baryWeight` and `orbitAvgBaryWeight C.P_can T`:
    have hbary_bounds : ∀ v : C.P_can.Vertex,
        m_lo / N_V ≤ T.baryWeight v ∧ T.baryWeight v ≤ m_hi / N_V := by
      intro v
      have hA_pos : 0 < (boundaryArea C.P_can).toReal := T.boundaryArea_toReal_pos
      set S_v := Finset.univ.filter (fun c : T.Cell ↦ ∃ i : Fin 3, T.cellVertex c i = v)
      have hbw_eq : T.baryWeight v =
          (1 / (3 * (boundaryArea C.P_can).toReal)) *
            ∑ c ∈ S_v, simplexVolume (T.simplex c) := by
        rw [T.baryWeight_eq_sum_cells v]
        have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
        rw [h3]
        congr 1
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        by_cases hex : ∃ i : Fin 3, T.cellVertex c i = v
        · simp only [hex, ↓reduceIte]
          obtain ⟨i₀, hi₀⟩ := hex
          have hsing : Finset.univ.filter (fun i : Fin 3 ↦ T.cellVertex c i = v) = {i₀} := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun hj ↦ T.cellVertex_injective c (hj.trans hi₀.symm), fun hj ↦ hj ▸ hi₀⟩
          rw [hsing, Finset.sum_singleton]
        · simp only [hex, ↓reduceIte]
          have hemp : Finset.univ.filter (fun i : Fin 3 ↦ T.cellVertex c i = v) = ∅ := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            exact fun hj ↦ hex ⟨j, hj⟩
          rw [hemp, Finset.sum_empty]
      rw [hbw_eq]
      have hSv_lo : (3 : ℝ) ≤ (S_v.card : ℝ) := by
        rw [hcell_inc_card v]
        exact_mod_cast SimpleGraph.IsThreeConnected.three_le_degree C.oneSkeleton_isThreeConnected v
      have hSv_hi : (S_v.card : ℝ) ≤ (δ₀ : ℝ) := by
        rw [hcell_inc_card v]
        exact_mod_cast (C.P_can.oneSkeleton.degree_le_maxDegree v).trans hdeg
      refine ⟨?_, ?_⟩
      · calc m_lo / N_V
            = (1 / (3 * (A_hi * C.r_mid ^ 2))) *
                (3 * (Real.sqrt 3 * C.r_mid ^ 2 *
                  (12 / (τ₀ ^ 2 * (3 + 2 * (δ₀ : ℝ)) * N_V)))) := by
              dsimp [m_lo]
              field_simp [hNV_pos.ne', hAhi_pos.ne', C.r_mid_pos.ne', hτ₀_pos.ne']
          _ ≤ (1 / (3 * (boundaryArea C.P_can).toReal)) *
                ((S_v.card : ℝ) * (Real.sqrt 3 * C.r_mid ^ 2 * t_min ^ 2)) :=
              mul_le_mul
                (one_div_le_one_div_of_le (by positivity)
                  (mul_le_mul_of_nonneg_left hArea_bounds.2 (by norm_num)))
                (mul_le_mul hSv_lo
                  (mul_le_mul_of_nonneg_left ht_min_sq_lb (by positivity))
                  (by positivity) (by positivity))
                (by positivity) (by positivity)
          _ = (1 / (3 * (boundaryArea C.P_can).toReal)) *
                ∑ _c ∈ S_v, Real.sqrt 3 * C.r_mid ^ 2 * t_min ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun c _ ↦ (hcell_vol c).1) (by positivity)
      · calc (1 / (3 * (boundaryArea C.P_can).toReal)) *
                ∑ c ∈ S_v, simplexVolume (T.simplex c)
            ≤ (1 / (3 * (boundaryArea C.P_can).toReal)) *
                ∑ _c ∈ S_v, Real.sqrt 3 * C.r_mid ^ 2 * t_max ^ 2 :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun c _ ↦ (hcell_vol c).2) (by positivity)
          _ = (1 / (3 * (boundaryArea C.P_can).toReal)) *
                ((S_v.card : ℝ) * (Real.sqrt 3 * C.r_mid ^ 2 * t_max ^ 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (1 / (3 * (A_lo * C.r_mid ^ 2))) *
                ((δ₀ : ℝ) * (Real.sqrt 3 * C.r_mid ^ 2 *
                  (2 * τ₀ ^ 2 * R₀ * (R₀ + 1) / N_V))) :=
              mul_le_mul
                (one_div_le_one_div_of_le
                  (mul_pos (by norm_num) (mul_pos hAlo_pos (sq_pos_of_pos C.r_mid_pos)))
                  (mul_le_mul_of_nonneg_left hArea_bounds.1 (by norm_num)))
                (mul_le_mul hSv_hi
                  (mul_le_mul_of_nonneg_left ht_max_sq_ub (by positivity))
                  (by positivity) (by positivity))
                (by positivity)
                (div_nonneg zero_le_one (mul_pos (by norm_num)
                  (mul_pos hAlo_pos (sq_pos_of_pos C.r_mid_pos))).le)
          _ = m_hi / N_V := by
              dsimp [m_hi]
              field_simp [hNV_pos.ne', hAlo_pos.ne', C.r_mid_pos.ne']
    have horbit_bary_bounds : ∀ v : C.P_can.Vertex,
        m_lo / N_V ≤ orbitAvgBaryWeight C.P_can T v ∧
        orbitAvgBaryWeight C.P_can T v ≤ m_hi / N_V := by
      intro v
      have hcard_G_pos : 0 < (Fintype.card (PolytopeSymmetry C.P_can) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      unfold orbitAvgBaryWeight pushedBaryWeight
      refine ⟨?_, ?_⟩
      · calc m_lo / N_V
            = (Fintype.card (PolytopeSymmetry C.P_can) : ℝ)⁻¹ *
                ∑ _g : PolytopeSymmetry C.P_can, (m_lo / N_V) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                inv_mul_cancel_left₀ hcard_G_pos.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun g _ ↦ (hbary_bounds (g.toPerm.symm v)).1)
              (inv_nonneg.mpr hcard_G_pos.le)
      · calc _ ≤ (Fintype.card (PolytopeSymmetry C.P_can) : ℝ)⁻¹ *
                ∑ _g : PolytopeSymmetry C.P_can, (m_hi / N_V) :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun g _ ↦ (hbary_bounds (g.toPerm.symm v)).2)
                (inv_nonneg.mpr hcard_G_pos.le)
          _ = m_hi / N_V := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                inv_mul_cancel_left₀ hcard_G_pos.ne']
    -- Conductance bounds on edges `Adj u v` for BOTH `routedConductance` and `orbitAvgConductance`:
    have hcond_bounds : ∀ {u v : C.P_can.Vertex}, C.P_can.oneSkeleton.Adj u v →
        (c_lo / C.r_mid ^ 2 ≤ routedConductance C.P_can T u v ∧
          routedConductance C.P_can T u v ≤ c_hi / C.r_mid ^ 2) ∧
        (c_lo / C.r_mid ^ 2 ≤ orbitAvgConductance C.P_can T u v ∧
          orbitAvgConductance C.P_can T u v ≤ c_hi / C.r_mid ^ 2) := by
      intro u v hadj
      obtain ⟨hr_lo, hr_hi, ho_lo, ho_hi⟩ := hring_cond T hadj
      have hA_pos : 0 < (boundaryArea C.P_can).toReal := T.boundaryArea_toReal_pos
      have hlo_of : ∀ x : ℝ, 2 / Real.sqrt 3 ≤ (boundaryArea C.P_can).toReal * x →
          c_lo / C.r_mid ^ 2 ≤ x := fun x hx ↦ by
        calc c_lo / C.r_mid ^ 2 = (2 / Real.sqrt 3) / (A_hi * C.r_mid ^ 2) := by
              dsimp [c_lo]; rw [div_div]
          _ ≤ (2 / Real.sqrt 3) / (boundaryArea C.P_can).toReal :=
              div_le_div_of_nonneg_left (by positivity) hA_pos hArea_bounds.2
          _ ≤ x := (div_le_iff₀ hA_pos).mpr (mul_comm (boundaryArea C.P_can).toReal x ▸ hx)
      have hhi_of : ∀ x : ℝ,
          (boundaryArea C.P_can).toReal * x ≤ (2 / Real.sqrt 3) * sphericalRingConst δ₀ R₀ ^ 2 →
          x ≤ c_hi / C.r_mid ^ 2 := fun x hx ↦ by
        calc x ≤ ((2 / Real.sqrt 3) * sphericalRingConst δ₀ R₀ ^ 2) /
              (boundaryArea C.P_can).toReal :=
              (le_div_iff₀ hA_pos).mpr (mul_comm x (boundaryArea C.P_can).toReal ▸ hx)
          _ ≤ ((2 / Real.sqrt 3) * sphericalRingConst δ₀ R₀ ^ 2) / (A_lo * C.r_mid ^ 2) :=
              div_le_div_of_nonneg_left (by positivity)
                (mul_pos hAlo_pos (sq_pos_of_pos C.r_mid_pos)) hArea_bounds.1
          _ = c_hi / C.r_mid ^ 2 := by dsimp [c_hi]; rw [div_div]
      exact ⟨⟨hlo_of _ hr_lo, hhi_of _ hr_hi⟩, ⟨hlo_of _ ho_lo, hhi_of _ ho_hi⟩⟩
    -- Bounds on `maxConductanceDegOf` for any `(c_w, m_w)` satisfying those bounds:
    have hMdeg_bounds : ∀ (c_w : C.P_can.Vertex → C.P_can.Vertex → ℝ)
        (m_w : C.P_can.Vertex → ℝ),
        (∀ u v, C.P_can.oneSkeleton.Adj u v →
            c_lo / C.r_mid ^ 2 ≤ c_w u v ∧ c_w u v ≤ c_hi / C.r_mid ^ 2) →
        (∀ v, m_lo / N_V ≤ m_w v ∧ m_w v ≤ m_hi / N_V) →
        M_lo * N_V / C.r_mid ^ 2 ≤ maxConductanceDegOf C.P_can c_w m_w ∧
        maxConductanceDegOf C.P_can c_w m_w ≤ M_hi * N_V / C.r_mid ^ 2 := by
      intro c_w m_w hc_b hm_b
      refine ⟨?_, ?_⟩
      · obtain ⟨u₀⟩ := C.P_can.vertex_nonempty (by decide)
        have hm_pos : 0 < m_w u₀ := (div_pos hmlo_pos hNV_pos).trans_le (hm_b u₀).1
        have hsum_lo : 3 * (c_lo / C.r_mid ^ 2) ≤ ∑ v ∈ C.P_can.oneSkeleton.neighborFinset u₀,
            c_w u₀ v := by
          calc 3 * (c_lo / C.r_mid ^ 2)
              ≤ (C.P_can.oneSkeleton.neighborFinset u₀).card * (c_lo / C.r_mid ^ 2) := by
                refine mul_le_mul_of_nonneg_right ?_
                  (div_pos hclo_pos (sq_pos_of_pos C.r_mid_pos)).le
                rw [C.P_can.oneSkeleton.card_neighborFinset_eq_degree]
                exact_mod_cast SimpleGraph.IsThreeConnected.three_le_degree
                    C.oneSkeleton_isThreeConnected u₀
            _ = ∑ _v ∈ C.P_can.oneSkeleton.neighborFinset u₀, (c_lo / C.r_mid ^ 2) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ _ := Finset.sum_le_sum fun v hv ↦
                (hc_b u₀ v ((C.P_can.oneSkeleton.mem_neighborFinset u₀ v).mp hv)).1
        have hdiv_lo : M_lo * N_V / C.r_mid ^ 2 ≤
            (∑ v ∈ C.P_can.oneSkeleton.neighborFinset u₀, c_w u₀ v) / m_w u₀ := by
          calc M_lo * N_V / C.r_mid ^ 2
              = (3 * (c_lo / C.r_mid ^ 2)) / (m_hi / N_V) := by
                dsimp [M_lo]; field_simp [hmhi_pos.ne', hNV_pos.ne', C.r_mid_pos.ne']
            _ ≤ (3 * (c_lo / C.r_mid ^ 2)) / m_w u₀ :=
                div_le_div_of_nonneg_left
                  (mul_pos (by norm_num) (div_pos hclo_pos (sq_pos_of_pos C.r_mid_pos))).le
                  hm_pos (hm_b u₀).2
            _ ≤ _ := div_le_div_of_nonneg_right hsum_lo hm_pos.le
        exact hdiv_lo.trans (Finset.le_sup'
          (f := fun u ↦ (∑ v ∈ C.P_can.oneSkeleton.neighborFinset u, c_w u v) / m_w u)
          (Finset.mem_univ u₀))
      · unfold maxConductanceDegOf
        rw [Finset.sup'_le_iff]
        intro u _
        have hm_pos : 0 < m_w u := (div_pos hmlo_pos hNV_pos).trans_le (hm_b u).1
        have hsum_hi : ∑ v ∈ C.P_can.oneSkeleton.neighborFinset u, c_w u v ≤
            (δ₀ : ℝ) * (c_hi / C.r_mid ^ 2) := by
          calc ∑ v ∈ C.P_can.oneSkeleton.neighborFinset u, c_w u v
              ≤ ∑ _v ∈ C.P_can.oneSkeleton.neighborFinset u, (c_hi / C.r_mid ^ 2) :=
                Finset.sum_le_sum fun v hv ↦
                  (hc_b u v ((C.P_can.oneSkeleton.mem_neighborFinset u v).mp hv)).2
            _ = (C.P_can.oneSkeleton.neighborFinset u).card * (c_hi / C.r_mid ^ 2) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (δ₀ : ℝ) * (c_hi / C.r_mid ^ 2) := by
                refine mul_le_mul_of_nonneg_right ?_
                  (div_pos hchi_pos (sq_pos_of_pos C.r_mid_pos)).le
                rw [C.P_can.oneSkeleton.card_neighborFinset_eq_degree]
                exact_mod_cast (C.P_can.oneSkeleton.degree_le_maxDegree u).trans hdeg
        calc (∑ v ∈ C.P_can.oneSkeleton.neighborFinset u, c_w u v) / m_w u
            ≤ ((δ₀ : ℝ) * (c_hi / C.r_mid ^ 2)) / m_w u :=
              div_le_div_of_nonneg_right hsum_hi hm_pos.le
          _ ≤ ((δ₀ : ℝ) * (c_hi / C.r_mid ^ 2)) / (m_lo / N_V) :=
              div_le_div_of_nonneg_left
                (mul_pos hδ₀_pos (div_pos hchi_pos (sq_pos_of_pos C.r_mid_pos))).le
                (div_pos hmlo_pos hNV_pos) (hm_b u).1
          _ = M_hi * N_V / C.r_mid ^ 2 := by
              dsimp [M_hi]; field_simp [hmlo_pos.ne', hNV_pos.ne', C.r_mid_pos.ne']
    -- Diameter upper bound `boundaryDiam C.P_can ≤ π * C.r_mid * R₀`:
    have hD_pos : 0 < boundaryDiam C.P_can := boundaryDiam_pos C.P_can (by decide)
    have hD_ub : boundaryDiam C.P_can ≤ Real.pi * (C.r_mid * R₀) := by
      have h1 := lem_cauchy_planar_slice_diam (by decide) C.P_can C.c
        (mul_pos C.r_mid_pos C.canCircumradius_pos) C.carrier_subset_closedBall_canCircumradius
      exact h1.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hR_can C.r_mid_pos.le) Real.pi_pos.le)
    have hpi_gap_routed : 1 / (4 * C.r_mid ^ 2 * R₀ ^ 2) ≤
        graphSpectralGap C.P_can (routedConductance C.P_can T) T.baryWeight := by
      have hthmA := ((thm_poincare_spectral_gap C.P_can (le_refl 3)).2.2.1.2 T).2.2.1
      have h4_eq : (((3 : ℕ) : ℝ) + 1) = 4 := by norm_num
      rw [h4_eq] at hthmA
      have h1 : Real.pi ^ 2 / (4 * (Real.pi * (C.r_mid * R₀)) ^ 2) ≤
          Real.pi ^ 2 / (4 * (boundaryDiam C.P_can) ^ 2) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD_pos.le hD_ub 2) (by norm_num))
      have hrew : Real.pi ^ 2 / (4 * (Real.pi * (C.r_mid * R₀)) ^ 2) =
          1 / (4 * C.r_mid ^ 2 * R₀ ^ 2) := by
        field_simp [Real.pi_pos.ne', C.r_mid_pos.ne', hR₀_pos.ne']
      rw [← hrew]
      exact h1.trans hthmA
    -- Lower bound on `spectralGapStd C.P_can T`:
    obtain ⟨hM_lo_T, hM_hi_T⟩ := hMdeg_bounds (routedConductance C.P_can T) T.baryWeight
      (fun u v h ↦ (hcond_bounds h).1) hbary_bounds
    have hstd_lo : canonicalStdGapLower δ₀ R₀ τ₀ / N_V ≤ spectralGapStd C.P_can T := by
      unfold spectralGapStd spectralGapStdOf
      have hM_pos := maxConductanceDeg_pos C.P_can T
      have hmin_l : canonicalStdGapLower δ₀ R₀ τ₀ ≤ 1 / (4 * M_hi * R₀ ^ 2) :=
        min_le_left _ _
      calc canonicalStdGapLower δ₀ R₀ τ₀ / N_V
          ≤ (1 / (4 * M_hi * R₀ ^ 2)) / N_V :=
            div_le_div_of_nonneg_right hmin_l hNV_pos.le
        _ = (1 / (4 * C.r_mid ^ 2 * R₀ ^ 2)) / (M_hi * N_V / C.r_mid ^ 2) := by
            field_simp [hMhi_pos.ne', hR₀_pos.ne', hNV_pos.ne', C.r_mid_pos.ne']
        _ ≤ (1 / (4 * C.r_mid ^ 2 * R₀ ^ 2)) / maxConductanceDeg C.P_can T :=
            div_le_div_of_nonneg_left (by positivity) hM_pos hM_hi_T
        _ ≤ _ := div_le_div_of_nonneg_right hpi_gap_routed hM_pos.le
    -- Lower bound on `spectralGapStdOf` for `(orbitAvgConductance, orbitAvgBaryWeight)`:
    obtain ⟨hM_lo_orb, hM_hi_orb⟩ := hMdeg_bounds
      (orbitAvgConductance C.P_can T) (orbitAvgBaryWeight C.P_can T)
      (fun u v h ↦ (hcond_bounds h).2) horbit_bary_bounds
    have hM_orb_pos :
        0 < maxConductanceDegOf C.P_can
          (orbitAvgConductance C.P_can T) (orbitAvgBaryWeight C.P_can T) :=
      (div_pos (mul_pos hMlo_pos hNV_pos) (sq_pos_of_pos C.r_mid_pos)).trans_le hM_lo_orb
    have hpi_gap_orbit :
        ((c_lo / c_hi) * (m_lo / m_hi)) * (1 / (4 * C.r_mid ^ 2 * R₀ ^ 2)) ≤
          graphSpectralGap C.P_can
            (orbitAvgConductance C.P_can T) (orbitAvgBaryWeight C.P_can T) := by
      have hcmp := graphSpectralGap_cmp C.P_can (by decide)
        (c₁ := routedConductance C.P_can T) (m₁ := T.baryWeight)
        (c₂ := orbitAvgConductance C.P_can T) (m₂ := orbitAvgBaryWeight C.P_can T)
        (fun u v h ↦ (div_pos hclo_pos (sq_pos_of_pos C.r_mid_pos)).le.trans (hcond_bounds h).1.1)
        T.baryWeight_pos
        (orbitAvgBaryWeight_pos C.P_can T)
        (sum_orbitAvgBaryWeight_eq_one C.P_can T)
        (div_pos hclo_pos hchi_pos) (div_pos hmhi_pos hmlo_pos)
        (fun u v hadj ↦ by
          calc (c_lo / c_hi) * routedConductance C.P_can T u v
              ≤ (c_lo / c_hi) * (c_hi / C.r_mid ^ 2) :=
                mul_le_mul_of_nonneg_left (hcond_bounds hadj).1.2 (by positivity)
            _ = c_lo / C.r_mid ^ 2 := by
                field_simp [hchi_pos.ne', C.r_mid_pos.ne']
            _ ≤ orbitAvgConductance C.P_can T u v := (hcond_bounds hadj).2.1)
        (fun v ↦ by
          calc orbitAvgBaryWeight C.P_can T v
              ≤ m_hi / N_V := (horbit_bary_bounds v).2
            _ = (m_hi / m_lo) * (m_lo / N_V) := by
                field_simp [hmlo_pos.ne', hNV_pos.ne']
            _ ≤ (m_hi / m_lo) * T.baryWeight v :=
                mul_le_mul_of_nonneg_left (hbary_bounds v).1 (by positivity))
      have hratio_eq : (c_lo / c_hi) / (m_hi / m_lo) = (c_lo / c_hi) * (m_lo / m_hi) := by
        field_simp [hchi_pos.ne', hmlo_pos.ne', hmhi_pos.ne']
      rw [hratio_eq] at hcmp
      exact (mul_le_mul_of_nonneg_left hpi_gap_routed (by positivity)).trans hcmp
    have horb_lo : canonicalStdGapLower δ₀ R₀ τ₀ / N_V ≤
        spectralGapStdOf C.P_can
          (orbitAvgConductance C.P_can T) (orbitAvgBaryWeight C.P_can T) := by
      unfold spectralGapStdOf
      have hmin_r : canonicalStdGapLower δ₀ R₀ τ₀ ≤
          (c_lo / c_hi) * (m_lo / m_hi) * (1 / (4 * M_hi * R₀ ^ 2)) :=
        min_le_right _ _
      calc canonicalStdGapLower δ₀ R₀ τ₀ / N_V
          ≤ ((c_lo / c_hi) * (m_lo / m_hi) * (1 / (4 * M_hi * R₀ ^ 2))) / N_V :=
            div_le_div_of_nonneg_right hmin_r hNV_pos.le
        _ = (((c_lo / c_hi) * (m_lo / m_hi)) * (1 / (4 * C.r_mid ^ 2 * R₀ ^ 2))) /
              (M_hi * N_V / C.r_mid ^ 2) := by
            field_simp [hchi_pos.ne', hmhi_pos.ne', hMhi_pos.ne', hR₀_pos.ne',
              hNV_pos.ne', C.r_mid_pos.ne']
        _ ≤ (((c_lo / c_hi) * (m_lo / m_hi)) * (1 / (4 * C.r_mid ^ 2 * R₀ ^ 2))) /
              maxConductanceDegOf C.P_can
                (orbitAvgConductance C.P_can T) (orbitAvgBaryWeight C.P_can T) :=
            div_le_div_of_nonneg_left (by positivity) hM_orb_pos hM_hi_orb
        _ ≤ _ := div_le_div_of_nonneg_right hpi_gap_orbit hM_orb_pos.le
    -- Rayleigh comparison `(c_w, m_w) -> (conductanceRW, stationaryRW)`:
    have hstat_sum : ∑ v : C.P_can.Vertex, stationaryRW C.P_can v = 1 := by
      unfold stationaryRW
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      have hhs : ∑ v : C.P_can.Vertex, (C.P_can.oneSkeleton.degree v : ℝ) =
          2 * (C.P_can.oneSkeleton.edgeFinset.card : ℝ) := by
        exact_mod_cast C.P_can.oneSkeleton.sum_degrees_eq_twice_card_edges
      have h2E_pos : 0 < 2 * (C.P_can.oneSkeleton.edgeFinset.card : ℝ) := by
        linarith [h2E_bounds.1]
      rw [hhs, mul_inv_cancel₀ h2E_pos.ne']
    have hstat_pos : ∀ v : C.P_can.Vertex, 0 < stationaryRW C.P_can v := fun v ↦
      (div_pos (by norm_num) (mul_pos hδ₀_pos hNV_pos)).trans_le (hstat_bounds v).1
    have hα_rw_pos : 0 < C.r_mid ^ 2 / ((δ₀ : ℝ) * c_hi * N_V) :=
      div_pos (sq_pos_of_pos C.r_mid_pos) (mul_pos (mul_pos hδ₀_pos hchi_pos) hNV_pos)
    have hβ_rw_pos : 0 < (δ₀ : ℝ) / (3 * m_lo) :=
      div_pos hδ₀_pos (mul_pos (by norm_num) hmlo_pos)
    have hcmp_to_rw : ∀ (c_w : C.P_can.Vertex → C.P_can.Vertex → ℝ)
        (m_w : C.P_can.Vertex → ℝ),
        (∀ u v, C.P_can.oneSkeleton.Adj u v →
          c_lo / C.r_mid ^ 2 ≤ c_w u v ∧ c_w u v ≤ c_hi / C.r_mid ^ 2) →
        (∀ v, m_lo / N_V ≤ m_w v) →
        ((C.r_mid ^ 2 / ((δ₀ : ℝ) * c_hi * N_V)) / ((δ₀ : ℝ) / (3 * m_lo))) *
          graphSpectralGap C.P_can c_w m_w ≤ spectralGapRW C.P_can := by
      intro c_w m_w hc_b hm_lo
      unfold spectralGapRW
      refine graphSpectralGap_cmp C.P_can (by decide)
        (fun u v h ↦ (div_pos hclo_pos (sq_pos_of_pos C.r_mid_pos)).le.trans (hc_b u v h).1)
        (fun v ↦ (div_pos hmlo_pos hNV_pos).trans_le (hm_lo v))
        hstat_pos hstat_sum
        hα_rw_pos hβ_rw_pos
        (fun u v hadj ↦ ?_) (fun v ↦ ?_)
      · unfold conductanceRW
        simp only [hadj, ↓reduceIte]
        have h2E_pos : 0 < 2 * (C.P_can.oneSkeleton.edgeFinset.card : ℝ) := by
          linarith [h2E_bounds.1]
        calc (C.r_mid ^ 2 / ((δ₀ : ℝ) * c_hi * N_V)) * c_w u v
            ≤ (C.r_mid ^ 2 / ((δ₀ : ℝ) * c_hi * N_V)) * (c_hi / C.r_mid ^ 2) :=
              mul_le_mul_of_nonneg_left (hc_b u v hadj).2 hα_rw_pos.le
          _ = 1 / ((δ₀ : ℝ) * N_V) := by
              field_simp [hδ₀_pos.ne', hchi_pos.ne', hNV_pos.ne', C.r_mid_pos.ne']
          _ ≤ 1 / (2 * (C.P_can.oneSkeleton.edgeFinset.card : ℝ)) :=
              div_le_div_of_nonneg_left (by norm_num) h2E_pos h2E_bounds.2
      · calc stationaryRW C.P_can v
            ≤ (δ₀ : ℝ) / (3 * N_V) := (hstat_bounds v).2
          _ = ((δ₀ : ℝ) / (3 * m_lo)) * (m_lo / N_V) := by
              field_simp [hmlo_pos.ne', hNV_pos.ne']
          _ ≤ ((δ₀ : ℝ) / (3 * m_lo)) * m_w v :=
              mul_le_mul_of_nonneg_left (hm_lo v) hβ_rw_pos.le
    -- Lower bound on `spectralGapRW C.P_can`:
    have hrw_lo_can : canonicalRWGapLower δ₀ R₀ τ₀ / N_V ≤ spectralGapRW C.P_can := by
      have hcmp := hcmp_to_rw (routedConductance C.P_can T) T.baryWeight
        (fun u v h ↦ (hcond_bounds h).1) (fun v ↦ (hbary_bounds v).1)
      calc canonicalRWGapLower δ₀ R₀ τ₀ / N_V
          = ((C.r_mid ^ 2 / ((δ₀ : ℝ) * c_hi * N_V)) / ((δ₀ : ℝ) / (3 * m_lo))) *
              (1 / (4 * C.r_mid ^ 2 * R₀ ^ 2)) := by
            change ((1 / ((δ₀ : ℝ) * c_hi)) * (3 * m_lo / (δ₀ : ℝ)) *
              (1 / (4 * R₀ ^ 2))) / N_V = _
            field_simp [hδ₀_pos.ne', hchi_pos.ne', hmlo_pos.ne', hR₀_pos.ne',
              hNV_pos.ne', C.r_mid_pos.ne']
        _ ≤ ((C.r_mid ^ 2 / ((δ₀ : ℝ) * c_hi * N_V)) / ((δ₀ : ℝ) / (3 * m_lo))) *
              graphSpectralGap C.P_can (routedConductance C.P_can T) T.baryWeight :=
            mul_le_mul_of_nonneg_left hpi_gap_routed (div_pos hα_rw_pos hβ_rw_pos).le
        _ ≤ spectralGapRW C.P_can := hcmp
    -- Upper bound on `spectralGapStdOf` from `spectralGapRW C.P_can ≤ (8 * δ₀ / 3) / N_V`:
    have hrw_ub_can : spectralGapRW C.P_can ≤ (8 * (δ₀ : ℝ) / 3) / N_V := by
      rw [hgap_iso, ← hNV_eq]; exact hrw_ub_P
    have hstd_ub_gen : ∀ (c_w : C.P_can.Vertex → C.P_can.Vertex → ℝ)
        (m_w : C.P_can.Vertex → ℝ),
        (∀ u v, C.P_can.oneSkeleton.Adj u v →
          c_lo / C.r_mid ^ 2 ≤ c_w u v ∧ c_w u v ≤ c_hi / C.r_mid ^ 2) →
        (∀ v, m_lo / N_V ≤ m_w v ∧ m_w v ≤ m_hi / N_V) →
        spectralGapStdOf C.P_can c_w m_w ≤ canonicalStdGapUpper δ₀ R₀ τ₀ / N_V := by
      intro c_w m_w hc_b hm_b
      unfold spectralGapStdOf
      have hcmp := (hcmp_to_rw c_w m_w hc_b (fun v ↦ (hm_b v).1)).trans hrw_ub_can
      set κ_rw := (C.r_mid ^ 2 / ((δ₀ : ℝ) * c_hi * N_V)) / ((δ₀ : ℝ) / (3 * m_lo))
      have hκ_pos : 0 < κ_rw := div_pos hα_rw_pos hβ_rw_pos
      have hgap_ub : graphSpectralGap C.P_can c_w m_w ≤
          ((δ₀ : ℝ) * c_hi * ((δ₀ : ℝ) / (3 * m_lo)) * (8 * (δ₀ : ℝ) / 3)) / C.r_mid ^ 2 := by
        have h1 : graphSpectralGap C.P_can c_w m_w ≤ ((8 * (δ₀ : ℝ) / 3) / N_V) / κ_rw :=
          (le_div_iff₀' hκ_pos).mpr hcmp
        refine h1.trans (le_of_eq ?_)
        dsimp [κ_rw]
        field_simp [hδ₀_pos.ne', hchi_pos.ne', hmlo_pos.ne', hNV_pos.ne', C.r_mid_pos.ne']
      obtain ⟨hM_lo_w, _⟩ := hMdeg_bounds c_w m_w hc_b hm_b
      have hM_w_pos : 0 < maxConductanceDegOf C.P_can c_w m_w :=
        (div_pos (mul_pos hMlo_pos hNV_pos) (sq_pos_of_pos C.r_mid_pos)).trans_le hM_lo_w
      have hgap_nn : 0 ≤ graphSpectralGap C.P_can c_w m_w := by
        by_cases hne : (graphRayleighSet C.P_can c_w m_w).Nonempty
        · refine le_csInf hne ?_
          rintro r ⟨g, hvg, rfl⟩
          exact div_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ ↦
            Finset.sum_nonneg fun v hv ↦
              mul_nonneg ((div_pos hclo_pos (sq_pos_of_pos C.r_mid_pos)).le.trans
                (hc_b u v ((C.P_can.oneSkeleton.mem_neighborFinset u v).mp hv)).1)
                (sq_nonneg _))) hvg.le
        · rw [graphSpectralGap, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
      calc graphSpectralGap C.P_can c_w m_w / maxConductanceDegOf C.P_can c_w m_w
          ≤ graphSpectralGap C.P_can c_w m_w / (M_lo * N_V / C.r_mid ^ 2) :=
            div_le_div_of_nonneg_left hgap_nn
              (div_pos (mul_pos hMlo_pos hNV_pos) (sq_pos_of_pos C.r_mid_pos)) hM_lo_w
        _ ≤ (((δ₀ : ℝ) * c_hi * ((δ₀ : ℝ) / (3 * m_lo)) * (8 * (δ₀ : ℝ) / 3)) / C.r_mid ^ 2) /
              (M_lo * N_V / C.r_mid ^ 2) :=
            div_le_div_of_nonneg_right hgap_ub (by positivity)
        _ = canonicalStdGapUpper δ₀ R₀ τ₀ / N_V := by
            change _ = (((δ₀ : ℝ) * c_hi * ((δ₀ : ℝ) / (3 * m_lo)) *
              (8 * (δ₀ : ℝ) / 3)) / M_lo) / N_V
            field_simp [hMlo_pos.ne', hNV_pos.ne', C.r_mid_pos.ne']
    exact ⟨hrw_lo_can, hstd_lo,
      hstd_ub_gen (routedConductance C.P_can T) T.baryWeight (fun u v h ↦ (hcond_bounds h).1)
          hbary_bounds,
      horb_lo,
      hstd_ub_gen (orbitAvgConductance C.P_can T) (orbitAvgBaryWeight C.P_can T)
        (fun u v h ↦ (hcond_bounds h).2) horbit_bary_bounds⟩
  obtain ⟨T₀⟩ := exists_pullingTriangulation C.P_can (by decide)
  have hrw_lo_P : canonicalRWGapLower δ₀ R₀ τ₀ / (Fintype.card P.Vertex : ℝ) ≤
      spectralGapRW P := by
    rw [hNV_eq, ← hgap_iso]
    exact (hper_T T₀).1
  refine ⟨hc_std_lo_pos, hc_std_hi_pos, hc_rw_lo_pos, hrw_lo_P, hrw_ub_P, fun T ↦ ?_⟩
  rw [hNV_eq]
  exact (hper_T T).2

/-- **MainTheorem B: Canonical $3$-Dimensional Spectral Sandwich**
(`thm:3d-canonical-spectral-sandwich`, `AlexandrovSpectralPolytopes-2026.tex` L1077–1178).

Bundles all three parts unconditionally for any `P : ConvexPolytope 3` equipped with a canonical
midsphere realization `C : CanonicalMidsphere3 P` (`hseg : C.HasEdgeSegmentTangency`), with zero
hidden `[class]` geometric typeclasses:
1. **Part (1) (`eq:cauchy-planar-slice`, L1080–1085)**: universal Cauchy planar-slice boundary
   diameter bound `boundaryDiam Q ≤ π * R_out` (`d ≥ 3`) via `lem_cauchy_planar_slice_diam`, and
   `boundaryDiam C.P_can ≤ π * (C.r_mid * C.canCircumradius)`.
2. **Part (2) (`eq:canonical-delaunay-lb`, `eq:canonical-std-lb`, `eq:ring-conductance-identity`,
   L1087–1110)**: Möbius-centered Spielman–Teng upper bound
   `spectralGapRW P ≤ 8 * P.oneSkeleton.maxDegree / (3 * |V(P)|)`, canonical $P_1$ / cotan /
   routed / uniform-orbit-averaged `spectralGapStd` lower bounds via `thm_poincare_spectral_gap`,
   and Spherical Ring-Lemma tangent ratio, homogeneous degree-$0$ simplex stiffness identity, and
   conductance comparability via `thm_spherical_ring_lemma`.
3. **Part (3) (L1112–1116)**: primal & dual facet cap disjointness, covering, bounded overlap
   (`≤ 4` a.e. / away from tangencies, `≤ 8` everywhere), and $\sum_v t_v^2 = \Theta_{\delta_0,
   R_0}(1)$
   via `lem_dual_facet_caps_disjoint`, together with two-sided $\Theta_{\delta_0, R_0,
   \tau_0}(N_V^{-1})$
   bounds on `spectralGapStd`, orbit-averaged `spectralGapStdOf`, and `spectralGapRW P` under
   global tangent quasi-uniformity via `canonical_quasiUniform_theta_scaling`. -/
theorem thm_3d_canonical_spectral_sandwich {P : ConvexPolytope 3}
    (C : CanonicalMidsphere3 P) (hseg : C.HasEdgeSegmentTangency) :
    -- Part (1): Universal Cauchy planar-slice diameter bound & canonical `D_can ≤ π * R_can`
    ((∀ {d : ℕ}, 3 ≤ d → ∀ (Q : ConvexPolytope d) (x₀ : Euc d) {R_out : ℝ},
        0 < R_out → Q.carrier ⊆ Metric.closedBall x₀ R_out →
          boundaryDiam Q ≤ Real.pi * R_out) ∧
      boundaryDiam C.P_can ≤ Real.pi * (C.r_mid * C.canCircumradius)) ∧
    -- Part (2): Centered Spielman–Teng RW upper bound, Theorem A canonical lower bounds, & Ring
    -- Lemma
    (spectralGapRW P ≤
        8 * (P.oneSkeleton.maxDegree : ℝ) / (3 * (Fintype.card P.Vertex : ℝ)) ∧
      (∀ Δ : IntrinsicDeltaComplex C.P_can,
        Real.pi ^ 2 / (boundaryDiam C.P_can) ^ 2 ≤ p1SpectralGap Δ ∧
        1 / (C.r_mid * C.canCircumradius) ^ 2 ≤ p1SpectralGap Δ ∧
        Real.pi ^ 2 / (4 * (boundaryDiam C.P_can) ^ 2) ≤ cotanSpectralGap Δ ∧
        1 / (4 * (C.r_mid * C.canCircumradius) ^ 2) ≤ cotanSpectralGap Δ) ∧
      (∀ T : PullingTriangulation C.P_can,
        Real.pi ^ 2 / (4 * maxConductanceDeg C.P_can T * (boundaryDiam C.P_can) ^ 2) ≤
          spectralGapStd C.P_can T ∧
        1 / (4 * maxConductanceDeg C.P_can T * (C.r_mid * C.canCircumradius) ^ 2) ≤
          spectralGapStd C.P_can T ∧
        ((∀ u v : C.P_can.Vertex, T.baryWeight u = T.baryWeight v) →
          Real.pi ^ 2 /
              (4 * maxConductanceDegOf C.P_can
                  (orbitAvgConductance C.P_can T) (orbitAvgBaryWeight C.P_can T) *
                (boundaryDiam C.P_can) ^ 2) ≤
            spectralGapStdOf C.P_can
              (orbitAvgConductance C.P_can T) (orbitAvgBaryWeight C.P_can T) ∧
          1 /
              (4 * maxConductanceDegOf C.P_can
                  (orbitAvgConductance C.P_can T) (orbitAvgBaryWeight C.P_can T) *
                (C.r_mid * C.canCircumradius) ^ 2) ≤
            spectralGapStdOf C.P_can
              (orbitAvgConductance C.P_can T) (orbitAvgBaryWeight C.P_can T))) ∧
      (∀ {δ₀ : ℕ} {R₀ : ℝ},
        IsSimplicialPolytope C.P_can → 3 ≤ δ₀ → C.P_can.oneSkeleton.maxDegree ≤ δ₀ →
        1 < R₀ → C.canCircumradius ≤ R₀ →
          (∀ v : C.P_can.Vertex,
            C.canCapAngle v ≤ Real.arctan (Real.sqrt (R₀ ^ 2 - 1)) ∧
            Real.arctan (Real.sqrt (R₀ ^ 2 - 1)) < Real.pi / 2) ∧
          (∀ ⦃u v : C.P_can.Vertex⦄, C.P_can.oneSkeleton.Adj u v →
            C.canTangentLen u / C.canTangentLen v ≤ sphericalRingConst δ₀ R₀) ∧
          (∀ (T : PullingTriangulation C.P_can) (c : T.Cell),
            let t₀ := C.canTangentLen (T.cellVertex c 0)
            let t₁ := C.canTangentLen (T.cellVertex c 1)
            let t₂ := C.canTangentLen (T.cellVertex c 2)
            simplexVolume (T.simplex c) *
                (∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2) =
              ((t₀ + t₁) ^ 2 + (t₁ + t₂) ^ 2 + (t₂ + t₀) ^ 2) /
                (4 * Real.sqrt ((t₀ + t₁ + t₂) * t₀ * t₁ * t₂)) ∧
            Real.sqrt 3 ≤
              simplexVolume (T.simplex c) *
                (∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2) ∧
            simplexVolume (T.simplex c) *
                (∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2) ≤
              Real.sqrt 3 * sphericalRingConst δ₀ R₀ ^ 2) ∧
          (∀ (T : PullingTriangulation C.P_can) ⦃u v : C.P_can.Vertex⦄,
            C.P_can.oneSkeleton.Adj u v →
              2 / Real.sqrt 3 ≤ (boundaryArea C.P_can).toReal * routedConductance C.P_can T u v ∧
              (boundaryArea C.P_can).toReal * routedConductance C.P_can T u v ≤
                (2 / Real.sqrt 3) * sphericalRingConst δ₀ R₀ ^ 2 ∧
              2 / Real.sqrt 3 ≤
                (boundaryArea C.P_can).toReal * orbitAvgConductance C.P_can T u v ∧
              (boundaryArea C.P_can).toReal * orbitAvgConductance C.P_can T u v ≤
                (2 / Real.sqrt 3) * sphericalRingConst δ₀ R₀ ^ 2))) ∧
    -- Part (3): Dual facet cap disjointness, bounded overlap, `∑ t_v^2 = Θ(1)`, & `Θ(N_V⁻¹)`
    -- scaling
    ((Pairwise (fun u v : C.P_can.Vertex ↦
        Disjoint (C.primalVertexOpenCap u) (C.primalVertexOpenCap v)) ∧
      Pairwise (fun F₁ F₂ : C.P_can.Facet ↦
        Disjoint (C.dualFacetOpenCap F₁) (C.dualFacetOpenCap F₂)) ∧
      (⋃ v : C.P_can.Vertex, C.vertexStarCap v) = Set.univ ∧
      (IsSimplicialPolytope C.P_can → ∀ z : RoundSphere 2 C.c C.r_mid,
        ((Finset.univ : Finset C.P_can.Vertex).filter (fun v ↦ z ∈ C.vertexStarCap v)).card ≤ 4 ∧
        ((Finset.univ : Finset C.P_can.Vertex).filter (fun v ↦ z ∈ C.vertexStarCap v)).card ≤ 8) ∧
      (∀ {R₀ : ℝ}, 1 < R₀ → C.canCircumradius ≤ R₀ →
        ∑ v : C.P_can.Vertex, C.canTangentLen v ^ 2 ≤ 2 * R₀ * (R₀ + 1)) ∧
      (IsSimplicialPolytope C.P_can → ∀ {δ₀ : ℕ}, 3 ≤ δ₀ →
        C.P_can.oneSkeleton.maxDegree ≤ δ₀ →
          12 / (3 + 2 * (δ₀ : ℝ)) ≤ ∑ v : C.P_can.Vertex, C.canTangentLen v ^ 2)) ∧
      (∀ {δ₀ : ℕ} {R₀ τ₀ : ℝ},
        IsSimplicialPolytope C.P_can → 3 ≤ δ₀ → C.P_can.oneSkeleton.maxDegree ≤ δ₀ →
        1 < R₀ → C.canCircumradius ≤ R₀ → 1 ≤ τ₀ →
        (∀ u v : C.P_can.Vertex, C.canTangentLen u ≤ τ₀ * C.canTangentLen v) →
          let N_V := (Fintype.card P.Vertex : ℝ)
          0 < canonicalStdGapLower δ₀ R₀ τ₀ ∧
          0 < canonicalStdGapUpper δ₀ R₀ τ₀ ∧
          0 < canonicalRWGapLower δ₀ R₀ τ₀ ∧
          canonicalRWGapLower δ₀ R₀ τ₀ / N_V ≤ spectralGapRW P ∧
          spectralGapRW P ≤ (8 * (δ₀ : ℝ) / 3) / N_V ∧
          ∀ T : PullingTriangulation C.P_can,
            canonicalStdGapLower δ₀ R₀ τ₀ / N_V ≤ spectralGapStd C.P_can T ∧
            spectralGapStd C.P_can T ≤ canonicalStdGapUpper δ₀ R₀ τ₀ / N_V ∧
            canonicalStdGapLower δ₀ R₀ τ₀ / N_V ≤
              spectralGapStdOf C.P_can
                (orbitAvgConductance C.P_can T) (orbitAvgBaryWeight C.P_can T) ∧
            spectralGapStdOf C.P_can
                (orbitAvgConductance C.P_can T) (orbitAvgBaryWeight C.P_can T) ≤
              canonicalStdGapUpper δ₀ R₀ τ₀ / N_V)) := by
  have hR_pos : 0 < C.r_mid * C.canCircumradius :=
    mul_pos C.r_mid_pos C.canCircumradius_pos
  have hD_pos : 0 < boundaryDiam C.P_can := boundaryDiam_pos C.P_can (by decide)
  have hD_le_piR : boundaryDiam C.P_can ≤ Real.pi * (C.r_mid * C.canCircumradius) :=
    lem_cauchy_planar_slice_diam (by decide) C.P_can C.c hR_pos
      C.carrier_subset_closedBall_canCircumradius
  have hpi_sq_ge : 1 / (C.r_mid * C.canCircumradius) ^ 2 ≤
      Real.pi ^ 2 / (boundaryDiam C.P_can) ^ 2 := by
    have h1 : Real.pi ^ 2 / (Real.pi * (C.r_mid * C.canCircumradius)) ^ 2 ≤
        Real.pi ^ 2 / (boundaryDiam C.P_can) ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hD_pos)
        (pow_le_pow_left₀ hD_pos.le hD_le_piR 2)
    have hrew : Real.pi ^ 2 / (Real.pi * (C.r_mid * C.canCircumradius)) ^ 2 =
        1 / (C.r_mid * C.canCircumradius) ^ 2 := by
      field_simp [Real.pi_pos.ne', hR_pos.ne']
    rwa [hrew] at h1
  have hpi_sq4_ge : 1 / (4 * (C.r_mid * C.canCircumradius) ^ 2) ≤
      Real.pi ^ 2 / (4 * (boundaryDiam C.P_can) ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hpi_sq_ge (by norm_num : (0 : ℝ) ≤ 1 / 4)
    convert h1 using 1 <;> ring
  have hthmA := thm_poincare_spectral_gap C.P_can (le_refl 3)
  have h4_eq : (((3 : ℕ) : ℝ) + 1) = 4 := by norm_num
  obtain ⟨_, hd1, hd2, hd3, hd4, hd5, hd6⟩ := lem_dual_facet_caps_disjoint C hseg
  refine ⟨⟨fun {_} hd Q x₀ {_} hR hsub ↦ lem_cauchy_planar_slice_diam hd Q x₀ hR hsub, hD_le_piR⟩,
    ⟨(spectralGapRW_le_eight_mul_maxDegree C hseg).1,
      fun Δ ↦ ?_,
      fun T ↦ ?_,
      fun hSimp hδ₀ hdeg hR₀ hR_can ↦
        thm_spherical_ring_lemma C hseg hSimp hδ₀ hdeg hR₀ hR_can⟩,
    ⟨⟨hd1, hd2, hd3, hd4, hd5, hd6⟩,
      fun hSimp hδ₀ hdeg hR₀ hR_can hτ₀ hquasi ↦
        canonical_quasiUniform_theta_scaling C hseg hSimp hδ₀ hdeg hR₀ hR_can hτ₀ hquasi⟩⟩
  · have hp1 := (hthmA.1.2 Δ).2
    have hcot_raw := (hthmA.2.1.2.1 Δ).2.2.1
    have hcot : Real.pi ^ 2 / (4 * (boundaryDiam C.P_can) ^ 2) ≤ cotanSpectralGap Δ := by
      have h1 := (le_max_left _ _).trans hcot_raw
      rwa [h4_eq] at h1
    exact ⟨hp1, hpi_sq_ge.trans hp1, hcot, hpi_sq4_ge.trans hcot⟩
  · have hT := hthmA.2.2.1.2 T
    have hstd_pi :
        Real.pi ^ 2 / (4 * maxConductanceDeg C.P_can T * (boundaryDiam C.P_can) ^ 2) ≤
          spectralGapStd C.P_can T := by
      have h1 := hT.2.2.2.2.2.1
      rwa [h4_eq] at h1
    have hM_pos := maxConductanceDeg_pos C.P_can T
    have hstd_R :
        1 / (4 * maxConductanceDeg C.P_can T * (C.r_mid * C.canCircumradius) ^ 2) ≤
          spectralGapStd C.P_can T := by
      refine (le_trans ?_ hstd_pi)
      have h1 := mul_le_mul_of_nonneg_left hpi_sq_ge (by positivity :
        (0 : ℝ) ≤ 1 / (4 * maxConductanceDeg C.P_can T))
      convert h1 using 1 <;> ring
    refine ⟨hstd_pi, hstd_R, fun hunif ↦ ?_⟩
    have horb := rem_orbit_averaging_pulling C.P_can T
    have hρ1 : orbitSymmetryRatio C.P_can T = 1 := horb.2.2.2.2.2 hunif
    have horb_gap : Real.pi ^ 2 / (4 * (boundaryDiam C.P_can) ^ 2) ≤
        graphSpectralGap C.P_can
          (orbitAvgConductance C.P_can T) (orbitAvgBaryWeight C.P_can T) := by
      have hraw := horb.2.2.2.1
      rw [hρ1, one_mul, h4_eq] at hraw
      exact hraw
    have hc_orb_pos : ∀ a b : C.P_can.Vertex, C.P_can.oneSkeleton.Adj a b →
        0 < orbitAvgConductance C.P_can T a b := fun a b hadj ↦ by
      unfold orbitAvgConductance pushedConductance
      refine mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) ?_
      refine Finset.sum_pos (fun g _ ↦ hT.1 _ _ ?_) Finset.univ_nonempty
      exact (g⁻¹.toPerm_adj_iff a b).mpr hadj
    have hM_orb_pos : 0 < maxConductanceDegOf C.P_can
        (orbitAvgConductance C.P_can T) (orbitAvgBaryWeight C.P_can T) :=
      maxConductanceDegOf_pos C.P_can (by decide) hc_orb_pos (orbitAvgBaryWeight_pos C.P_can T)
    have horb_pi : Real.pi ^ 2 /
        (4 * maxConductanceDegOf C.P_can
            (orbitAvgConductance C.P_can T) (orbitAvgBaryWeight C.P_can T) *
          (boundaryDiam C.P_can) ^ 2) ≤
        spectralGapStdOf C.P_can
          (orbitAvgConductance C.P_can T) (orbitAvgBaryWeight C.P_can T) := by
      unfold spectralGapStdOf
      have hdiv := div_le_div_of_nonneg_right horb_gap hM_orb_pos.le
      refine le_trans (le_of_eq ?_) hdiv
      ring
    have horb_R : 1 /
        (4 * maxConductanceDegOf C.P_can
            (orbitAvgConductance C.P_can T) (orbitAvgBaryWeight C.P_can T) *
          (C.r_mid * C.canCircumradius) ^ 2) ≤
        spectralGapStdOf C.P_can
          (orbitAvgConductance C.P_can T) (orbitAvgBaryWeight C.P_can T) := by
      refine le_trans ?_ horb_pi
      have h1 := mul_le_mul_of_nonneg_left hpi_sq_ge (by positivity :
        (0 : ℝ) ≤ 1 / (4 * maxConductanceDegOf C.P_can
          (orbitAvgConductance C.P_can T) (orbitAvgBaryWeight C.P_can T)))
      convert h1 using 1 <;> ring
    exact ⟨horb_pi, horb_R⟩

end RoughRicciPolytopes

end

