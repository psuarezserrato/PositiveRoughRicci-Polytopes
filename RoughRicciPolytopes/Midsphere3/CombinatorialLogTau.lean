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

public import RoughRicciPolytopes.Midsphere3.SphericalIsoperimetry
public import RoughRicciPolytopes.Midsphere3.ExplicitRingAndCircumradius
public import RoughRicciPolytopes.Midsphere3.AntiprismTentacleBounds
public import RoughRicciPolytopes.Spectral.BobenkoSpringbornExistence
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Algebra.Order.Chebyshev

@[expose] public section

/-!
# Cycle-Cap Isoperimetry, Combinatorial `log τ(G)` Theory & Unconditional Spectral Geometry

This module formalizes Section 4 and Section 5 (`lem:cycle-cap-isoperimetric`,
`thm:combinatorial-log-tau`, `thm:canonical-spectral-bounds`, `rem:diaconis-stroock-comparison`,
and `ex:canonical-bipyramid-and-antiprism`) of *Alexandrov & Spectral Polytopes (2026)*:

1. **Lemma 10 (`lem_cycle_cap_isoperimetric`)**:
   for every centered canonical realization `C : CanonicalMidsphere3 P` with
   `HasEdgeSegmentTangency` and every simple cycle `c` of length `ℓ ≥ 3` in `C.P_can.oneSkeleton`,
   its unit-sphere geodesic polygon `Γ(c) ⊂ ⋃_{u ∈ V(c)} V_u` is simple closed of perimeter
   `2 * ∑_{u ∈ V(c)} α_u`, separates `S^2 \ Γ(c)` into two open Jordan components containing
   the primal open caps `V_w°` of off-cycle vertices, and satisfies
   `∑_{w ∈ U(Ω)} capArea(w) ≤ sphereArea(Ω) ≤ (ℓ / 4) * ∑_{u ∈ V(c)} capArea(u)` whenever
   `sphereArea(Ω) ≤ 2π` (proved unconditionally via `spherical_isoperimetric_polygon`).
2. **Main Theorem B (`thm_combinatorial_log_tau`)**:
   two-sided combinatorial theory of `log τ(G)` on planar 3-connected triangulations:
   - Part (1) (no degree hypothesis):
     `log τ(G) ≥ (1 / 4) * M_nest(G) - (1 / 2) * log ((7 N_V - 8) / 3)`
     and uniform-length `τ(G)^2 ≥ (3 / (7 N_V - 8)) * (1 + 4 / ℓ) ^ ⌊(ν_ℓ(G) - 1) / 2⌋`;
   - Part (2) (unconditional under `δ_max ≤ δ₀`, NO `R₀` hypothesis, plus tighter-`R₀` variant):
     `log τ(G) ≤ d_G(v_min, v_max) * log κ_ring(δ₀) ≤ Δ(G) * log κ_ring(δ₀)`.
3. **Main Theorem C (`thm_canonical_spectral_bounds`)**:
   canonical spectral bounds combining `exists_intrinsicDelaunay3`, surface spectral transfer,
   `lem_cauchy_planar_slice_diam`, `τ^{-3}` walk lower bounds, and unconditional bounded-degree
   linear-in-`κ` facet stiffness / edge conductance and exact conformal Poincaré constant
   `cConfExplicit δ₀ R₀ = 9 / (2 (3 + 2 δ₀) R₀² κ^{5/2})`.
4. **Remark 13 (`rem_diaconis_stroock_comparison_sharp`)** &
   **Example 14 (`ex_canonical_sharpness_trichotomy`)**:
   direct `(3 N_V Δ)⁻¹` comparison (`Δ^{1/3} < (N_V Δ)^{1/5}`), `R_max(δ₀) ≥ csc(π / δ₀)` via
   bipyramids `B_q`, uniform `cConfExplicit 6 2` on stacked antiprisms `A_L`, and sharpened
   `(3 / (7 N_V - 8)) * (7 / 3) ^ ⌊s / 2⌋` + matching `log τ(H_{n,n}) = Θ(√N_V)` on `H_{n,s}`.
-/

namespace RoughRicciPolytopes

open MeasureTheory Set
open scoped RealInnerProductSpace Classical

noncomputable section

/-! ### 0. Tier-`T0` Algebraic Helpers (Gemma-Escalated) -/

-- tier: T0
theorem ring_weitzenboeck_tangent_sq {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    48 * (a + b + c) * a * b * c ≤
      ((a + b) ^ 2 + (b + c) ^ 2 + (c + a) ^ 2) ^ 2 := by
  have h1 : a * b + b * c + c * a ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have h2 : 3 * (a + b + c) * a * b * c ≤ (a * b + b * c + c * a) ^ 2 := by
    nlinarith [sq_nonneg (a * b - b * c), sq_nonneg (b * c - c * a), sq_nonneg (c * a - a * b)]
  have hY : 0 ≤ a * b + b * c + c * a := by positivity
  have hsum : (a + b) ^ 2 + (b + c) ^ 2 + (c + a) ^ 2 =
      2 * ((a ^ 2 + b ^ 2 + c ^ 2) + (a * b + b * c + c * a)) := by ring
  rw [hsum]
  nlinarith [sq_nonneg ((a ^ 2 + b ^ 2 + c ^ 2) - (a * b + b * c + c * a))]

-- tier: T0
theorem cycle_step_contraction {S_in S_next l : ℝ} (hl : 0 < l) (hnn : 0 ≤ S_next)
    (hle : S_next ≤ (l / 4) * (S_in - S_next)) :
    (1 + 4 / l) * S_next ≤ S_in := by
  have _ := hnn
  have hmul : 4 * S_next ≤ l * (S_in - S_next) := by
    have := mul_le_mul_of_nonneg_left hle (by norm_num : (0 : ℝ) ≤ 4)
    linarith
  have hle2 : (l + 4) * S_next ≤ S_in * l := by linarith
  have heq : (1 + 4 / l) * S_next = ((l + 4) * S_next) / l := by
    field_simp [hl.ne']
  rw [heq, div_le_iff₀ hl]
  linarith

-- tier: T0
theorem tmin_cap_area_denom {t R : ℝ} (ht : 0 < t) (hR_pos : 0 < R)
    (hR_sq : R ^ 2 = 1 + t ^ 2) (ht_le : t ^ 2 ≤ 3) :
    R * (R + 1) ≤ 6 := by
  have _ := ht
  have hR_le : R ≤ 2 := by nlinarith
  nlinarith

-- tier: T0
theorem ds_crossover_iff {N Δ τ : ℝ} (hN : 4 ≤ N) (hΔ : 0 < Δ) (hτ : 0 < τ) :
    (1 / (3 * N * Δ) < 3 / ((7 * N - 8) * τ ^ 3 * (1 + 12 * τ ^ 2 / N)) ↔
      τ ^ 3 * (1 + 12 * τ ^ 2 / N) < 9 * N / (7 * N - 8) * Δ) := by
  have hN_pos : 0 < N := by linarith
  have h7N : 0 < 7 * N - 8 := by linarith
  have h1 : 0 < 1 + 12 * τ ^ 2 / N := by positivity
  have hd1 : 0 < 3 * N * Δ := by positivity
  have hd2 : 0 < (7 * N - 8) * τ ^ 3 * (1 + 12 * τ ^ 2 / N) := by positivity
  rw [div_lt_div_iff₀ hd1 hd2]
  have hrhs : 9 * N / (7 * N - 8) * Δ = (9 * N * Δ) / (7 * N - 8) := by ring
  rw [hrhs, lt_div_iff₀ h7N]
  constructor <;> intro h <;> linarith

-- tier: T0
theorem ds_crossover_sufficient {N Δ τ : ℝ} (hN : 4 ≤ N) (hΔ : 0 < Δ) (hτ : 0 < τ)
    (h3 : τ ^ 3 ≤ (1 / 2 : ℝ) * Δ) (h5 : τ ^ 5 ≤ (1 / 24 : ℝ) * (N * Δ)) :
    τ ^ 3 * (1 + 12 * τ ^ 2 / N) < 9 * N / (7 * N - 8) * Δ := by
  have _ := hτ
  have hN_pos : 0 < N := by linarith
  have h7N : 0 < 7 * N - 8 := by linarith
  have hterm : τ ^ 3 * (12 * τ ^ 2 / N) = 12 * τ ^ 5 / N := by ring
  have hterm_le : 12 * τ ^ 5 / N ≤ (1 / 2 : ℝ) * Δ := by
    rw [div_le_iff₀ hN_pos]
    nlinarith
  have h1_lt : 1 < 9 * N / (7 * N - 8) := by
    rw [one_lt_div h7N]; linarith
  have hsum : τ ^ 3 * (1 + 12 * τ ^ 2 / N) = τ ^ 3 + 12 * τ ^ 5 / N := by ring
  rw [hsum]
  nlinarith

-- tier: T0
theorem ds_branch_pow15 {N Δ : ℝ} (hΔ1 : 1 ≤ Δ) (hΔN : Δ < N) :
    Δ ^ 5 < (N * Δ) ^ 3 := by
  have hΔ_pos : 0 < Δ := by linarith
  have hN_pos : 0 < N := by linarith
  have hΔ2 : Δ ^ 2 ≤ Δ ^ 3 := by nlinarith [sq_nonneg Δ]
  have hlt : Δ ^ 3 < N ^ 3 := by nlinarith [sq_nonneg (N - Δ)]
  have hΔ3_pos : 0 < Δ ^ 3 := by positivity
  calc Δ ^ 5 = Δ ^ 2 * Δ ^ 3 := by ring
    _ ≤ Δ ^ 3 * Δ ^ 3 := mul_le_mul_of_nonneg_right hΔ2 hΔ3_pos.le
    _ < N ^ 3 * Δ ^ 3 := mul_lt_mul_of_pos_right hlt hΔ3_pos
    _ = (N * Δ) ^ 3 := by ring

/-! ### 1. Unit-Sphere Primal Caps & Lemma 10 (`lem_cycle_cap_isoperimetric`) -/

-- tier: T1
/-- Distance additivity along a non-antipodal spherical geodesic segment `sphereGeodSeg a b`. -/
theorem sphereGeodSeg_dist_add {a b x : RoundSphere 2 (0 : Euc 3) 1}
    (hlt : dist a b < Real.pi) (hx : x ∈ sphereGeodSeg a b) :
    dist a x + dist x b = dist a b := by
  rcases eq_or_ne a b with rfl | hab
  · obtain ⟨t, _, c, hc, hx_eq⟩ := hx
    have hx_a : x = a := by
      have hlin : x.coeEuc = c • a.coeEuc := by
        rw [hx_eq, ← add_smul, sub_add_cancel, one_smul]
      have hc1 : c = 1 := by
        have hn := congrArg norm hlin
        rw [norm_coeEuc_unitSphere x, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
          norm_coeEuc_unitSphere a, mul_one] at hn
        exact hn.symm
      apply RoundSphere.ext; apply Subtype.ext
      change x.coeEuc = a.coeEuc
      rw [hlin, hc1, one_smul]
    rw [hx_a, dist_self, add_zero]
  · have hpos : 0 < dist a b := dist_pos.mpr hab
    obtain ⟨s, ⟨hs0, hsd⟩, hx_eq⟩ := (mem_sphereGeodSeg_iff_exists_arclength hpos hlt).mp hx
    have hprops := sphereGeodCurve_props hpos hlt
    have ha_eq : a = mkUnitSphere (sphereGeodCurve a b 0) (norm_sphereGeodCurve hpos hlt 0) :=
      RoundSphere.ext (Subtype.ext hprops.2.2.2.2.1.symm)
    have hb_eq : b = mkUnitSphere (sphereGeodCurve a b (dist a b))
        (norm_sphereGeodCurve hpos hlt (dist a b)) :=
      RoundSphere.ext (Subtype.ext hprops.2.2.2.2.2.1.symm)
    have hx_mk : x = mkUnitSphere (sphereGeodCurve a b s) (norm_sphereGeodCurve hpos hlt s) :=
      RoundSphere.ext (Subtype.ext hx_eq)
    have h1 : dist a x = s := by
      have h := hprops.2.2.2.2.2.2 0 s (by rw [zero_sub, abs_neg, abs_of_nonneg hs0]; linarith)
      rw [← ha_eq, ← hx_mk, zero_sub, abs_neg, abs_of_nonneg hs0] at h
      exact h
    have h2 : dist x b = dist a b - s := by
      have h := hprops.2.2.2.2.2.2 s (dist a b)
        (by rw [abs_of_nonpos (sub_nonpos.mpr hsd)]; linarith)
      rw [← hx_mk, ← hb_eq, abs_of_nonpos (sub_nonpos.mpr hsd), neg_sub] at h
      exact h
    linarith

/-- A simple cycle `c` of length `ℓ ≥ 3` in a simple graph `G`. -/
structure SimpleGraphCycle {V : Type*} (G : SimpleGraph V) where
  ℓ : ℕ
  hℓ : 3 ≤ ℓ
  v : Fin ℓ → V
  hinj : Function.Injective v
  hadj : ∀ i : Fin ℓ, G.Adj (v i) (v (cycNextFin (by omega) i))

/-- The vertex `Finset` of a simple cycle `c`. -/
def SimpleGraphCycle.vertexFinset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (c : SimpleGraphCycle G) : Finset V :=
  Finset.univ.image c.v

-- tier: T1
theorem SimpleGraphCycle.card_vertexFinset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (c : SimpleGraphCycle G) : c.vertexFinset.card = c.ℓ := by
  rw [SimpleGraphCycle.vertexFinset, Finset.card_image_of_injective _ c.hinj,
    Finset.card_univ, Fintype.card_fin]

namespace CanonicalMidsphere3

variable {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P)

-- tier: T1
theorem vertex_sub_center_norm_pos (u : C.P_can.Vertex) : 0 < ‖u.1 - C.c‖ := by
  have hgt : C.r_mid < ‖u.1 - C.c‖ := by
    simpa [dist_eq_norm] using C.r_mid_lt_dist_vertex_center u
  exact C.r_mid_pos.trans hgt

-- tier: T1
theorem vertex_sub_center_norm_eq (u : C.P_can.Vertex) :
    ‖u.1 - C.c‖ = C.r_mid * C.canVertexNormRatio u := by
  dsimp [canVertexNormRatio]
  rw [dist_eq_norm]
  field_simp [C.r_mid_pos.ne']

/-- Radial unit-sphere projection $\hat{u} := (u - c) / \|u - c\|_2 \in S^2(0, 1)$. -/
def unitProj (u : C.P_can.Vertex) : RoundSphere 2 (0 : Euc 3) 1 :=
  mkUnitSphere (‖u.1 - C.c‖⁻¹ • (u.1 - C.c)) (by
    have hpos := C.vertex_sub_center_norm_pos u
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne'])

@[simp]
theorem coeEuc_unitProj (u : C.P_can.Vertex) :
    (C.unitProj u).coeEuc = ‖u.1 - C.c‖⁻¹ • (u.1 - C.c) := rfl

/-- Open primal vertex cap $\mathcal{V}_u^\circ = B_{S^2}(\hat{u}, \alpha_u) \subset S^2(0, 1)$. -/
def unitPrimalOpenCap (u : C.P_can.Vertex) : Set (RoundSphere 2 (0 : Euc 3) 1) :=
  Metric.ball (C.unitProj u) (C.canCapAngle u)

/-- Closed primal vertex cap $\mathcal{V}_u = \overline{B}_{S^2}(\hat{u}, \alpha_u)
\subset S^2(0, 1)$. -/
def unitPrimalClosedCap (u : C.P_can.Vertex) : Set (RoundSphere 2 (0 : Euc 3) 1) :=
  Metric.closedBall (C.unitProj u) (C.canCapAngle u)

/-- Exact spherical area $\mathcal{H}^2(\mathcal{V}_u)$ on the unit sphere $S^2(0, 1)$. -/
def unitPrimalCapArea (u : C.P_can.Vertex) : ℝ :=
  (roundSphereMeasure 2 (0 : Euc 3) 1 (C.unitPrimalOpenCap u)).toReal

-- tier: T1
theorem dist_unitProj_eq_angle (u v : C.P_can.Vertex) :
    dist (C.unitProj u) (C.unitProj v) = InnerProductGeometry.angle (u.1 - C.c) (v.1 - C.c) := by
  rw [dist_unitSphere_eq_arccos, InnerProductGeometry.angle]
  congr 1
  simp only [coeEuc_unitProj, real_inner_smul_left, inner_smul_right]
  have hu := (C.vertex_sub_center_norm_pos u).ne'
  have hv := (C.vertex_sub_center_norm_pos v).ne'
  field_simp [hu, hv]

-- tier: T1
theorem scaleHomeomorph_mem_primalOpenCap_iff (u : C.P_can.Vertex)
    (x : RoundSphere 2 (0 : Euc 3) 1) :
    RoundSphere.scaleHomeomorph 2 C.c C.r_mid_pos x ∈ C.primalVertexOpenCap u ↔
      x ∈ C.unitPrimalOpenCap u := by
  have hr := C.r_mid_pos
  have hR := C.canVertexNormRatio_pos u
  have hα := C.canCapAngle_mem_Ioo u
  have hcos := (C.cos_and_sin_canCapAngle u).1
  have hnu := C.vertex_sub_center_norm_eq u
  have hsc : (RoundSphere.scaleHomeomorph 2 C.c hr x).coeEuc - C.c = C.r_mid • x.coeEuc := by
    change (C.c + C.r_mid • x.coeEuc) - C.c = _
    exact add_sub_cancel_left C.c _
  have hdot : ⟪x.coeEuc, (C.unitProj u).coeEuc⟫ =
      ⟪x.coeEuc, u.1 - C.c⟫ / (C.r_mid * C.canVertexNormRatio u) := by
    rw [coeEuc_unitProj, inner_smul_right, hnu, div_eq_inv_mul]
  have hbound : -1 ≤ ⟪x.coeEuc, (C.unitProj u).coeEuc⟫ ∧
      ⟪x.coeEuc, (C.unitProj u).coeEuc⟫ ≤ 1 := by
    have hcs := abs_real_inner_le_norm x.coeEuc (C.unitProj u).coeEuc
    rw [norm_coeEuc_unitSphere x, norm_coeEuc_unitSphere (C.unitProj u), mul_one] at hcs
    exact abs_le.mp hcs
  change C.r_mid ^ 2 < ⟪(RoundSphere.scaleHomeomorph 2 C.c hr x).coeEuc - C.c, u.1 - C.c⟫ ↔
    dist x (C.unitProj u) < C.canCapAngle u
  rw [hsc, real_inner_smul_left, dist_unitSphere_eq_arccos]
  constructor
  · intro hlt
    have hgt_cos : Real.cos (C.canCapAngle u) < ⟪x.coeEuc, (C.unitProj u).coeEuc⟫ := by
      rw [hcos, hdot, inv_eq_one_div, div_lt_div_iff₀ hR (mul_pos hr hR)]
      nlinarith
    have h1 := Real.arccos_lt_arccos (Real.neg_one_le_cos _) hgt_cos hbound.2
    rwa [Real.arccos_cos hα.1.le (hα.2.le.trans (by linarith [Real.pi_pos]))] at h1
  · intro hlt
    have hgt_cos : Real.cos (C.canCapAngle u) < ⟪x.coeEuc, (C.unitProj u).coeEuc⟫ := by
      have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
        (hα.2.le.trans (by linarith [Real.pi_pos])) hlt
      rwa [Real.cos_arccos hbound.1 hbound.2] at h1
    rw [hcos, hdot, inv_eq_one_div, div_lt_div_iff₀ hR (mul_pos hr hR)] at hgt_cos
    nlinarith

-- tier: T1
theorem scaleHomeomorph_mem_primalClosedCap_iff (u : C.P_can.Vertex)
    (x : RoundSphere 2 (0 : Euc 3) 1) :
    RoundSphere.scaleHomeomorph 2 C.c C.r_mid_pos x ∈ C.primalVertexClosedCap u ↔
      x ∈ C.unitPrimalClosedCap u := by
  have hr := C.r_mid_pos
  have hR := C.canVertexNormRatio_pos u
  have hα := C.canCapAngle_mem_Ioo u
  have hcos := (C.cos_and_sin_canCapAngle u).1
  have hnu := C.vertex_sub_center_norm_eq u
  have hsc : (RoundSphere.scaleHomeomorph 2 C.c hr x).coeEuc - C.c = C.r_mid • x.coeEuc := by
    change (C.c + C.r_mid • x.coeEuc) - C.c = _
    exact add_sub_cancel_left C.c _
  have hdot : ⟪x.coeEuc, (C.unitProj u).coeEuc⟫ =
      ⟪x.coeEuc, u.1 - C.c⟫ / (C.r_mid * C.canVertexNormRatio u) := by
    rw [coeEuc_unitProj, inner_smul_right, hnu, div_eq_inv_mul]
  have hbound : -1 ≤ ⟪x.coeEuc, (C.unitProj u).coeEuc⟫ ∧
      ⟪x.coeEuc, (C.unitProj u).coeEuc⟫ ≤ 1 := by
    have hcs := abs_real_inner_le_norm x.coeEuc (C.unitProj u).coeEuc
    rw [norm_coeEuc_unitSphere x, norm_coeEuc_unitSphere (C.unitProj u), mul_one] at hcs
    exact abs_le.mp hcs
  change C.r_mid ^ 2 ≤ ⟪(RoundSphere.scaleHomeomorph 2 C.c hr x).coeEuc - C.c, u.1 - C.c⟫ ↔
    dist x (C.unitProj u) ≤ C.canCapAngle u
  rw [hsc, real_inner_smul_left, dist_unitSphere_eq_arccos]
  constructor
  · intro hle
    have hge_cos : Real.cos (C.canCapAngle u) ≤ ⟪x.coeEuc, (C.unitProj u).coeEuc⟫ := by
      rw [hcos, hdot, inv_eq_one_div, div_le_div_iff₀ hR (mul_pos hr hR)]
      nlinarith
    have h1 := Real.arccos_le_arccos hge_cos
    rwa [Real.arccos_cos hα.1.le (hα.2.le.trans (by linarith [Real.pi_pos]))] at h1
  · intro hle
    have hge_cos : Real.cos (C.canCapAngle u) ≤ ⟪x.coeEuc, (C.unitProj u).coeEuc⟫ := by
      have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
        (hα.2.le.trans (by linarith [Real.pi_pos])) hle
      rwa [Real.cos_arccos hbound.1 hbound.2] at h1
    rw [hcos, hdot, inv_eq_one_div, div_le_div_iff₀ hR (mul_pos hr hR)] at hge_cos
    nlinarith

-- tier: T1
theorem unitPrimalCapArea_eq_sin_half_sq (u : C.P_can.Vertex) :
    C.unitPrimalCapArea u = 4 * Real.pi * Real.sin (C.canCapAngle u / 2) ^ 2 := by
  have hα := C.canCapAngle_mem_Ioo u
  unfold unitPrimalCapArea unitPrimalOpenCap
  rw [roundSphereMeasure_ball_eq_sin_half_sq (C.unitProj u) hα.1
    (hα.2.le.trans (by linarith [Real.pi_pos])), ENNReal.toReal_ofReal (by positivity)]

-- tier: T1
theorem unitPrimalCapArea_eq_tangent (u : C.P_can.Vertex) :
    C.unitPrimalCapArea u =
      2 * Real.pi * C.canTangentLen u ^ 2 /
        (C.canVertexNormRatio u * (C.canVertexNormRatio u + 1)) := by
  rw [C.unitPrimalCapArea_eq_sin_half_sq u]
  have hcos := (C.cos_and_sin_canCapAngle u).1
  have hR_pos := C.canVertexNormRatio_pos u
  have hR1 : 0 < C.canVertexNormRatio u + 1 := by linarith
  have hsq := C.sq_canTangentLen u
  have h2sin : 2 * Real.sin (C.canCapAngle u / 2) ^ 2 = 1 - Real.cos (C.canCapAngle u) := by
    have h := Real.cos_two_mul (C.canCapAngle u / 2)
    have h2 : 2 * (C.canCapAngle u / 2) = C.canCapAngle u := by ring
    rw [h2] at h
    have hcs := Real.sin_sq_add_cos_sq (C.canCapAngle u / 2)
    linarith
  have h1 : 4 * Real.pi * Real.sin (C.canCapAngle u / 2) ^ 2 =
      2 * Real.pi * (1 - Real.cos (C.canCapAngle u)) := by
    calc 4 * Real.pi * Real.sin (C.canCapAngle u / 2) ^ 2
        = 2 * Real.pi * (2 * Real.sin (C.canCapAngle u / 2) ^ 2) := by ring
      _ = 2 * Real.pi * (1 - Real.cos (C.canCapAngle u)) := by rw [h2sin]
  rw [h1, hcos]
  field_simp [hR_pos.ne', hR1.ne']
  nlinarith

-- tier: T1
theorem unitPrimalCapArea_pos (u : C.P_can.Vertex) : 0 < C.unitPrimalCapArea u := by
  rw [C.unitPrimalCapArea_eq_tangent u]
  have ht := C.canTangentLen_pos u
  have hR := C.canVertexNormRatio_pos u
  positivity

-- tier: T1
theorem unitPrimalCapArea_mono_tangent {u v : C.P_can.Vertex}
    (hle : C.canTangentLen u ≤ C.canTangentLen v) :
    C.unitPrimalCapArea u ≤ C.unitPrimalCapArea v := by
  rw [C.unitPrimalCapArea_eq_sin_half_sq u, C.unitPrimalCapArea_eq_sin_half_sq v]
  have hαu := C.canCapAngle_mem_Ioo u
  have hαv := C.canCapAngle_mem_Ioo v
  have hang : C.canCapAngle u ≤ C.canCapAngle v := Real.arctan_mono hle
  have hsin_nn : 0 ≤ Real.sin (C.canCapAngle u / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hαu.1]) (by linarith [hαu.2, Real.pi_pos])
  have hsin_le : Real.sin (C.canCapAngle u / 2) ≤ Real.sin (C.canCapAngle v / 2) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hαu.1, Real.pi_pos])
      (by linarith [hαv.2, Real.pi_pos]) (by linarith)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsin_nn hsin_le 2) (by positivity)

-- tier: T1
theorem unitPrimalOpenCap_pairwiseDisjoint (hseg : C.HasEdgeSegmentTangency) :
    Pairwise (fun u v : C.P_can.Vertex ↦
      Disjoint (C.unitPrimalOpenCap u) (C.unitPrimalOpenCap v)) := by
  intro u v huv
  rw [Set.disjoint_left]
  intro x hxu hxv
  have h1 := (C.scaleHomeomorph_mem_primalOpenCap_iff u x).mpr hxu
  have h2 := (C.scaleHomeomorph_mem_primalOpenCap_iff v x).mpr hxv
  exact Set.disjoint_left.mp (C.primalVertexOpenCap_pairwiseDisjoint hseg huv) h1 h2

-- tier: T1
theorem unitPrimalOpenCap_disjoint_closedCap (hseg : C.HasEdgeSegmentTangency)
    {u v : C.P_can.Vertex} (huv : u ≠ v) :
    Disjoint (C.unitPrimalOpenCap u) (C.unitPrimalClosedCap v) := by
  rw [Set.disjoint_left]
  intro x hxu hxv
  have hdist_uv : C.canCapAngle u + C.canCapAngle v ≤ dist (C.unitProj u) (C.unitProj v) := by
    rw [C.dist_unitProj_eq_angle]
    exact (C.canCapAngle_angle_relations hseg).2 huv
  have h1 : dist x (C.unitProj u) < C.canCapAngle u := Metric.mem_ball.mp hxu
  have h2 : dist x (C.unitProj v) ≤ C.canCapAngle v := Metric.mem_closedBall.mp hxv
  have htri : dist (C.unitProj u) (C.unitProj v) ≤
      dist (C.unitProj u) x + dist x (C.unitProj v) := dist_triangle _ _ _
  rw [dist_comm (C.unitProj u) x] at htri
  linarith

-- tier: T1
theorem unitPrimalClosedCap_card_le_two (hseg : C.HasEdgeSegmentTangency)
    (x : RoundSphere 2 (0 : Euc 3) 1) :
    ((Finset.univ : Finset C.P_can.Vertex).filter
      (fun v ↦ x ∈ C.unitPrimalClosedCap v)).card ≤ 2 ∧
    (∀ {u₁ u₂ : C.P_can.Vertex}, u₁ ≠ u₂ →
      x ∈ C.unitPrimalClosedCap u₁ → x ∈ C.unitPrimalClosedCap u₂ →
      C.P_can.oneSkeleton.Adj u₁ u₂) := by
  have hcard := C.closedPrimalCap_card_le_two hseg (RoundSphere.scaleHomeomorph 2 C.c C.r_mid_pos x)
  have hfilt : (Finset.univ : Finset C.P_can.Vertex).filter
      (fun v ↦ x ∈ C.unitPrimalClosedCap v) =
      (Finset.univ : Finset C.P_can.Vertex).filter
        (fun v ↦ RoundSphere.scaleHomeomorph 2 C.c C.r_mid_pos x ∈ C.primalVertexClosedCap v) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (C.scaleHomeomorph_mem_primalClosedCap_iff v x).symm
  refine ⟨hfilt ▸ hcard.1, fun huv hu1 hu2 ↦ ?_⟩
  exact (hcard.2 huv ((C.scaleHomeomorph_mem_primalClosedCap_iff _ x).mpr hu1)
    ((C.scaleHomeomorph_mem_primalClosedCap_iff _ x).mpr hu2)).1

-- tier: T1
/-- Every open primal vertex cap `C.unitPrimalOpenCap u` is preconnected (radial geodesic
contraction to its center `C.unitProj u`). -/
theorem unitPrimalOpenCap_isPreconnected (u : C.P_can.Vertex) :
    IsPreconnected (C.unitPrimalOpenCap u) := by
  have hα := C.canCapAngle_mem_Ioo u
  set u₀ := C.unitProj u
  have hball_seg : ∀ x ∈ C.unitPrimalOpenCap u,
      ∃ f : ℝ → RoundSphere 2 (0 : Euc 3) 1,
        ContinuousOn f (Set.Icc 0 1) ∧ f 0 = u₀ ∧ f 1 = x ∧
        Set.MapsTo f (Set.Icc 0 1) (C.unitPrimalOpenCap u) := by
    intro x hx
    have hdx : dist x u₀ < C.canCapAngle u := Metric.mem_ball.mp hx
    have hdx_pi : dist u₀ x < Real.pi := by
      rw [dist_comm]; linarith [hα.2, Real.pi_pos]
    let g (t : ℝ) : Euc 3 := (1 - t) • u₀.coeEuc + t • x.coeEuc
    have hdot_pos : 0 < ⟪u₀.coeEuc, x.coeEuc⟫ := by
      have h1 : Real.cos (Real.pi / 2) < Real.cos (dist u₀ x) :=
        Real.cos_lt_cos_of_nonneg_of_le_pi dist_nonneg (by linarith [Real.pi_pos])
          (by rw [dist_comm]; linarith [hα.2])
      rw [Real.cos_pi_div_two, dist_unitSphere_eq_arccos,
        Real.cos_arccos (by
          have hcs := abs_real_inner_le_norm u₀.coeEuc x.coeEuc
          rw [norm_coeEuc_unitSphere u₀, norm_coeEuc_unitSphere x, mul_one] at hcs
          exact (abs_le.mp hcs).1) (by
          have hcs := abs_real_inner_le_norm u₀.coeEuc x.coeEuc
          rw [norm_coeEuc_unitSphere u₀, norm_coeEuc_unitSphere x, mul_one] at hcs
          exact (abs_le.mp hcs).2)] at h1
      exact h1
    have hg_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < ‖g t‖ := by
      intro t ht
      have hsq : 0 < ‖g t‖ ^ 2 := by
        dsimp [g]
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          norm_coeEuc_unitSphere u₀, norm_coeEuc_unitSphere x, mul_one, mul_one,
          sq_abs, sq_abs, real_inner_smul_left, inner_smul_right]
        have h1 : 0 < (1 - t) ^ 2 + t ^ 2 := by nlinarith [sq_nonneg (2 * t - 1)]
        have h2 : 0 ≤ 2 * ((1 - t) * (t * ⟪u₀.coeEuc, x.coeEuc⟫)) := by
          have ht0 := ht.1; have ht1 := sub_nonneg.mpr ht.2; positivity
        linarith
      exact lt_of_not_ge fun hle ↦ by nlinarith [norm_nonneg (g t)]
    let f (t : ℝ) : RoundSphere 2 (0 : Euc 3) 1 :=
      let s := Set.projIcc (0 : ℝ) 1 zero_le_one t
      mkUnitSphere (‖g s‖⁻¹ • g s) (by
        have hp := hg_pos s s.2
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp, inv_mul_cancel₀ hp.ne'])
    have hf_cont : Continuous f := by
      rw [continuous_iff_continuousAt]
      intro t
      have h1 : Continuous (fun r : ℝ ↦
          let s := Set.projIcc (0 : ℝ) 1 zero_le_one r
          (‖g s‖⁻¹ • g s : Euc 3)) := by
        have hs : Continuous (fun r : ℝ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one r : ℝ)) :=
          continuous_subtype_val.comp continuous_projIcc
        have hgc : Continuous (fun r : ℝ ↦ g (Set.projIcc (0 : ℝ) 1 zero_le_one r)) := by
          dsimp [g]; fun_prop
        exact (hgc.norm.inv₀ fun r ↦ (hg_pos _ (Set.projIcc _ _ _ r).2).ne').smul hgc
      have h2 : Continuous (fun r : ℝ ↦
          (⟨‖g (Set.projIcc (0 : ℝ) 1 zero_le_one r)‖⁻¹ •
              g (Set.projIcc (0 : ℝ) 1 zero_le_one r),
            mem_sphere_zero_iff_norm.mpr (by
              have hp := hg_pos _ (Set.projIcc (0 : ℝ) 1 zero_le_one r).2
              rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp,
                inv_mul_cancel₀ hp.ne'])⟩ : Metric.sphere (0 : Euc 3) 1)) :=
        h1.subtype_mk _
      exact ((RoundSphere.homeomorphSphere 2 (0 : Euc 3) 1).symm.continuous.comp h2).continuousAt
    refine ⟨f, hf_cont.continuousOn, ?_, ?_, ?_⟩
    · apply RoundSphere.ext; apply Subtype.ext
      change ‖g (Set.projIcc (0 : ℝ) 1 zero_le_one 0)‖⁻¹ •
          g (Set.projIcc (0 : ℝ) 1 zero_le_one 0) = u₀.coeEuc
      have h0 : (Set.projIcc (0 : ℝ) 1 zero_le_one 0 : ℝ) = 0 :=
        congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩)
      rw [h0]; simp [g, norm_coeEuc_unitSphere u₀]
    · apply RoundSphere.ext; apply Subtype.ext
      change ‖g (Set.projIcc (0 : ℝ) 1 zero_le_one 1)‖⁻¹ •
          g (Set.projIcc (0 : ℝ) 1 zero_le_one 1) = x.coeEuc
      have h1 : (Set.projIcc (0 : ℝ) 1 zero_le_one 1 : ℝ) = 1 :=
        congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩)
      rw [h1]; simp [g, norm_coeEuc_unitSphere x]
    · intro t ht
      have hts : (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) = t :=
        congrArg Subtype.val (Set.projIcc_of_mem _ ht)
      have hmem_seg : f t ∈ sphereGeodSeg u₀ x :=
        ⟨t, ht, ‖g t‖⁻¹, inv_pos.mpr (hg_pos t ht), by
          change ‖g (Set.projIcc (0 : ℝ) 1 zero_le_one t)‖⁻¹ •
              g (Set.projIcc (0 : ℝ) 1 zero_le_one t) = _
          rw [hts]⟩
      have hadd := sphereGeodSeg_dist_add hdx_pi hmem_seg
      have hd_le : dist (f t) u₀ ≤ dist x u₀ := by
        rw [dist_comm (f t) u₀, dist_comm x u₀]; linarith [dist_nonneg (x := f t) (y := x)]
      exact Metric.mem_ball.mpr (hd_le.trans_lt hdx)
  intro U V hU hV hsub hU_ne hV_ne
  obtain ⟨x, hxC, hxU⟩ := hU_ne
  obtain ⟨y, hyC, hyV⟩ := hV_ne
  obtain ⟨fx, hfx_c, hfx0, hfx1, hfx_m⟩ := hball_seg x hxC
  obtain ⟨fy, hfy_c, hfy0, hfy1, hfy_m⟩ := hball_seg y hyC
  have hIcc : IsPreconnected (Set.Icc (0 : ℝ) 1) := isPreconnected_Icc
  by_cases hu0U : u₀ ∈ U
  · have himg := hIcc.image fy hfy_c
    have hcov : fy '' Set.Icc 0 1 ⊆ U ∪ V := by
      rintro _ ⟨t, ht, rfl⟩; exact hsub (hfy_m ht)
    have hne1 : (fy '' Set.Icc 0 1 ∩ U).Nonempty :=
      ⟨u₀, ⟨0, ⟨le_rfl, zero_le_one⟩, hfy0⟩, hu0U⟩
    have hne2 : (fy '' Set.Icc 0 1 ∩ V).Nonempty :=
      ⟨y, ⟨1, ⟨zero_le_one, le_rfl⟩, hfy1⟩, hyV⟩
    obtain ⟨z, ⟨t, ht, rfl⟩, hzU, hzV⟩ := himg U V hU hV hcov hne1 hne2
    exact ⟨fy t, hfy_m ht, hzU, hzV⟩
  · have hu0C : u₀ ∈ C.unitPrimalOpenCap u := by
      rw [unitPrimalOpenCap, Metric.mem_ball, dist_self]; exact hα.1
    have hu0V : u₀ ∈ V := (hsub hu0C).resolve_left hu0U
    have himg := hIcc.image fx hfx_c
    have hcov : fx '' Set.Icc 0 1 ⊆ U ∪ V := by
      rintro _ ⟨t, ht, rfl⟩; exact hsub (hfx_m ht)
    have hne1 : (fx '' Set.Icc 0 1 ∩ U).Nonempty :=
      ⟨x, ⟨1, ⟨zero_le_one, le_rfl⟩, hfx1⟩, hxU⟩
    have hne2 : (fx '' Set.Icc 0 1 ∩ V).Nonempty :=
      ⟨u₀, ⟨0, ⟨le_rfl, zero_le_one⟩, hfx0⟩, hu0V⟩
    obtain ⟨z, ⟨t, ht, rfl⟩, hzU, hzV⟩ := himg U V hU hV hcov hne1 hne2
    exact ⟨fx t, hfx_m ht, hzU, hzV⟩

-- tier: T1
/-- Every geodesic edge segment `sphereGeodSeg (C.unitProj a) (C.unitProj b)` (`a ~ b`) lies
in `V_a ∪ V_b`, and avoids EVERY closed cap `V_w` for `w ∉ {a, b}`. -/
theorem sphereGeodSeg_adj_caps (hseg : C.HasEdgeSegmentTangency)
    {a b : C.P_can.Vertex} (hadj : C.P_can.oneSkeleton.Adj a b) :
    dist (C.unitProj a) (C.unitProj b) = C.canCapAngle a + C.canCapAngle b ∧
    dist (C.unitProj a) (C.unitProj b) < Real.pi ∧
    sphereGeodSeg (C.unitProj a) (C.unitProj b) ⊆
      C.unitPrimalClosedCap a ∪ C.unitPrimalClosedCap b ∧
    (∀ w : C.P_can.Vertex, w ≠ a → w ≠ b →
      Disjoint (sphereGeodSeg (C.unitProj a) (C.unitProj b)) (C.unitPrimalClosedCap w)) := by
  have hd_eq : dist (C.unitProj a) (C.unitProj b) = C.canCapAngle a + C.canCapAngle b := by
    rw [C.dist_unitProj_eq_angle]
    exact (C.canCapAngle_angle_relations hseg).1 hadj
  have hd_lt : dist (C.unitProj a) (C.unitProj b) < Real.pi := by
    rw [hd_eq]; linarith [(C.canCapAngle_mem_Ioo a).2, (C.canCapAngle_mem_Ioo b).2]
  have hsub : sphereGeodSeg (C.unitProj a) (C.unitProj b) ⊆
      C.unitPrimalClosedCap a ∪ C.unitPrimalClosedCap b := by
    intro x hx
    have hadd := sphereGeodSeg_dist_add hd_lt hx
    rw [hd_eq] at hadd
    by_cases hxa : dist x (C.unitProj a) ≤ C.canCapAngle a
    · exact Or.inl (Metric.mem_closedBall.mpr hxa)
    · refine Or.inr (Metric.mem_closedBall.mpr ?_)
      rw [dist_comm (C.unitProj a) x] at hadd; linarith
  refine ⟨hd_eq, hd_lt, hsub, fun w hwa hwb ↦ Set.disjoint_left.mpr fun x hx hxw ↦ ?_⟩
  have hadd := sphereGeodSeg_dist_add hd_lt hx
  rw [hd_eq, dist_comm (C.unitProj a) x] at hadd
  by_cases hxa : dist x (C.unitProj a) < C.canCapAngle a
  · exact Set.disjoint_left.mp (C.unitPrimalOpenCap_disjoint_closedCap hseg hwa.symm)
      (Metric.mem_ball.mpr hxa) hxw
  · by_cases hxb : dist x (C.unitProj b) < C.canCapAngle b
    · exact Set.disjoint_left.mp (C.unitPrimalOpenCap_disjoint_closedCap hseg hwb.symm)
        (Metric.mem_ball.mpr hxb) hxw
    · have hxa_eq : x ∈ C.unitPrimalClosedCap a := Metric.mem_closedBall.mpr (by linarith)
      have hxb_eq : x ∈ C.unitPrimalClosedCap b := Metric.mem_closedBall.mpr (by linarith)
      have h3 : ({a, b, w} : Finset C.P_can.Vertex) ⊆
          (Finset.univ : Finset C.P_can.Vertex).filter (fun v ↦ x ∈ C.unitPrimalClosedCap v) := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hv with rfl | rfl | rfl <;> assumption
      have hcard3 : ({a, b, w} : Finset C.P_can.Vertex).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hwb.symm]
        · simp [hadj.ne, hwa.symm]
      have hle2 := (C.unitPrimalClosedCap_card_le_two hseg x).1
      have h3le := Finset.card_le_card h3
      omega

-- tier: T1
/-- Any simple cycle `c` in `C.P_can.oneSkeleton` projects radially to a simple closed spherical
geodesic polygon `IsSimpleSpherePolygon (fun i ↦ C.unitProj (c.v i))`. -/
theorem cycle_isSimpleSpherePolygon (hseg : C.HasEdgeSegmentTangency)
    (c : SimpleGraphCycle C.P_can.oneSkeleton) :
    IsSimpleSpherePolygon (fun i : Fin c.ℓ ↦ C.unitProj (c.v i)) := by
  have hℓ := c.hℓ
  have hℓ0 : 0 < c.ℓ := by omega
  refine ⟨hℓ, fun i ↦ ?_, fun i ↦ ?_, fun i j hij x hxi hxj ↦ ?_⟩
  · rw [(C.sphereGeodSeg_adj_caps hseg (c.hadj i)).1]
    exact add_pos (C.canCapAngle_mem_Ioo _).1 (C.canCapAngle_mem_Ioo _).1
  · exact (C.sphereGeodSeg_adj_caps hseg (c.hadj i)).2.1
  · set i' := cycNextFin hℓ0 i
    set j' := cycNextFin hℓ0 j
    have hxi_sub := (C.sphereGeodSeg_adj_caps hseg (c.hadj i)).2.2.1 hxi
    have hxj_sub := (C.sphereGeodSeg_adj_caps hseg (c.hadj j)).2.2.1 hxj
    have h_not_in : ∀ w : C.P_can.Vertex, w ≠ c.v i → w ≠ c.v i' →
        x ∉ C.unitPrimalClosedCap w :=
      fun w h1 h2 ↦ Set.disjoint_left.mp
        ((C.sphereGeodSeg_adj_caps hseg (c.hadj i)).2.2.2 w h1 h2) hxi
    have h_not_in_j : ∀ w : C.P_can.Vertex, w ≠ c.v j → w ≠ c.v j' →
        x ∉ C.unitPrimalClosedCap w :=
      fun w h1 h2 ↦ Set.disjoint_left.mp
        ((C.sphereGeodSeg_adj_caps hseg (c.hadj j)).2.2.2 w h1 h2) hxj
    have hne_i : i ≠ i' := fun h ↦ (c.hadj i).ne (congrArg c.v h)
    have hne_j : j ≠ j' := fun h ↦ (c.hadj j).ne (congrArg c.v h)
    have hnext_inj : i' ≠ j' := fun h ↦ hij (by
      have h1 := cycNextFin_cycPrevFin hℓ0 i
      have h2 := cycNextFin_cycPrevFin hℓ0 j
      dsimp [i', j'] at h
      rw [← h1.2, ← h2.2, h])
    -- First show either `j = i'` or `i = j'`:
    have hadj_idx : j = i' ∨ i = j' := by
      by_contra hneither
      push Not at hneither
      have h1 : c.v j ≠ c.v i := c.hinj.ne hij.symm
      have h2 : c.v j ≠ c.v i' := c.hinj.ne hneither.1
      have h3 : c.v j' ≠ c.v i := c.hinj.ne hneither.2.symm
      have h4 : c.v j' ≠ c.v i' := c.hinj.ne hnext_inj.symm
      rcases hxj_sub with hx1 | hx2
      · exact h_not_in (c.v j) h1 h2 hx1
      · exact h_not_in (c.v j') h3 h4 hx2
    -- Helper: if `x ∈ seg(u, v) ∩ seg(v, w)` with `u ≠ w`, then `x = v`:
    have hcorner : ∀ {u v w : C.P_can.Vertex},
        C.P_can.oneSkeleton.Adj u v → C.P_can.oneSkeleton.Adj v w → u ≠ w →
        x ∈ sphereGeodSeg (C.unitProj u) (C.unitProj v) →
        x ∈ sphereGeodSeg (C.unitProj v) (C.unitProj w) → x = C.unitProj v := by
      intro u v w huv hvw huw hx1 hx2
      have hv_not_u : x ∉ C.unitPrimalClosedCap u :=
        Set.disjoint_left.mp ((C.sphereGeodSeg_adj_caps hseg hvw).2.2.2 u huv.ne huw) hx2
      have hv_not_w : x ∉ C.unitPrimalClosedCap w :=
        Set.disjoint_left.mp ((C.sphereGeodSeg_adj_caps hseg huv).2.2.2 w huw.symm hvw.ne.symm) hx1
      have hxv : x ∈ C.unitPrimalClosedCap v :=
        ((C.sphereGeodSeg_adj_caps hseg huv).2.2.1 hx1).resolve_left hv_not_u
      -- `x` lies in `V_v` and cannot lie on `∂V_v` on either segment, so `x = C.unitProj v`:
      have hd_uv := (C.sphereGeodSeg_adj_caps hseg huv).1
      have hd_uv_lt := (C.sphereGeodSeg_adj_caps hseg huv).2.1
      have hd_vw := (C.sphereGeodSeg_adj_caps hseg hvw).1
      have hd_vw_lt := (C.sphereGeodSeg_adj_caps hseg hvw).2.1
      have hadd1 := sphereGeodSeg_dist_add hd_uv_lt hx1
      by_contra hxne
      have hdv_pos : 0 < dist x (C.unitProj v) := dist_pos.mpr hxne
      have hdv_lt : dist x (C.unitProj v) < C.canCapAngle v := by
        have hle : dist x (C.unitProj v) ≤ C.canCapAngle v := Metric.mem_closedBall.mp hxv
        refine lt_of_le_of_ne hle fun heq ↦ hv_not_u ?_
        rw [dist_comm (C.unitProj u) x] at hadd1
        exact Metric.mem_closedBall.mpr (by linarith)
      obtain ⟨t₁, ht₁, c₁, hc₁, hlin1⟩ := hx1
      obtain ⟨t₂, ht₂, c₂, hc₂, hlin2⟩ := hx2
      have h1mt1_pos : 0 < 1 - t₁ := by
        by_contra hle; push Not at hle
        have ht1_eq : t₁ = 1 := le_antisymm ht₁.2 (by linarith)
        rw [ht1_eq, sub_self, zero_smul, zero_add, one_smul] at hlin1
        have hc1_eq : c₁ = 1 := by
          have hn := congrArg norm hlin1
          rw [norm_coeEuc_unitSphere x, norm_smul, Real.norm_eq_abs, abs_of_pos hc₁,
            norm_coeEuc_unitSphere (C.unitProj v), mul_one] at hn
          exact hn.symm
        rw [hc1_eq, one_smul] at hlin1
        exact hxne (RoundSphere.ext (Subtype.ext hlin1))
      have ht2_pos : 0 < t₂ := by
        by_contra hle; push Not at hle
        have ht2_eq : t₂ = 0 := le_antisymm (by linarith) ht₂.1
        rw [ht2_eq, sub_zero, one_smul, zero_smul, add_zero] at hlin2
        have hc2_eq : c₂ = 1 := by
          have hn := congrArg norm hlin2
          rw [norm_coeEuc_unitSphere x, norm_smul, Real.norm_eq_abs, abs_of_pos hc₂,
            norm_coeEuc_unitSphere (C.unitProj v), mul_one] at hn
          exact hn.symm
        rw [hc2_eq, one_smul] at hlin2
        exact hxne (RoundSphere.ext (Subtype.ext hlin2))
      set uHat : Euc 3 := (C.unitProj u).coeEuc
      set vHat : Euc 3 := (C.unitProj v).coeEuc
      set wHat : Euc 3 := (C.unitProj w).coeEuc
      have hv_n : ‖vHat‖ = 1 := norm_coeEuc_unitSphere (C.unitProj v)
      have hu_n : ‖uHat‖ = 1 := norm_coeEuc_unitSphere (C.unitProj u)
      have hw_n : ‖wHat‖ = 1 := norm_coeEuc_unitSphere (C.unitProj w)
      have hv_vv : ⟪vHat, vHat⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv_n, one_pow]
      set x_perp : Euc 3 := x.coeEuc - ⟪x.coeEuc, vHat⟫ • vHat
      set u_perp : Euc 3 := uHat - ⟪uHat, vHat⟫ • vHat
      set w_perp : Euc 3 := wHat - ⟪wHat, vHat⟫ • vHat
      have hperp_eq1 : x_perp = (c₁ * (1 - t₁)) • u_perp := by
        dsimp [x_perp, u_perp]
        have hdot1 : ⟪x.coeEuc, vHat⟫ = c₁ * ((1 - t₁) * ⟪uHat, vHat⟫ + t₁) := by
          rw [hlin1, real_inner_smul_left, inner_add_left, real_inner_smul_left,
            real_inner_smul_left, hv_vv, mul_one]
        rw [hdot1, hlin1]; module
      have hperp_eq2 : x_perp = (c₂ * t₂) • w_perp := by
        dsimp [x_perp, w_perp]
        have hdot2 : ⟪x.coeEuc, vHat⟫ = c₂ * ((1 - t₂) + t₂ * ⟪wHat, vHat⟫) := by
          rw [hlin2, real_inner_smul_left, inner_add_left, real_inner_smul_left,
            real_inner_smul_left, hv_vv, mul_one]
        rw [hdot2, hlin2]; module
      have hu_orth : ⟪u_perp, vHat⟫ = 0 := by
        dsimp [u_perp]; rw [inner_sub_left, real_inner_smul_left, hv_vv, mul_one, sub_self]
      have hw_orth : ⟪w_perp, vHat⟫ = 0 := by
        dsimp [w_perp]; rw [inner_sub_left, real_inner_smul_left, hv_vv, mul_one, sub_self]
      have hratio : w_perp = ((c₁ * (1 - t₁)) / (c₂ * t₂)) • u_perp := by
        have hpos2 : 0 < c₂ * t₂ := mul_pos hc₂ ht2_pos
        have h12 : (c₂ * t₂) • w_perp = (c₁ * (1 - t₁)) • u_perp :=
          hperp_eq2.symm.trans hperp_eq1
        calc w_perp = (c₂ * t₂)⁻¹ • ((c₂ * t₂) • w_perp) := by
                rw [smul_smul, inv_mul_cancel₀ hpos2.ne', one_smul]
          _ = (c₂ * t₂)⁻¹ • ((c₁ * (1 - t₁)) • u_perp) := by rw [h12]
          _ = ((c₁ * (1 - t₁)) / (c₂ * t₂)) • u_perp := by
                rw [smul_smul, div_eq_inv_mul, mul_comm]
      have hcs_pos : 0 < (c₁ * (1 - t₁)) / (c₂ * t₂) :=
        div_pos (mul_pos hc₁ h1mt1_pos) (mul_pos hc₂ ht2_pos)
      have hinner_perp : ⟪u_perp, w_perp⟫ = ‖u_perp‖ * ‖w_perp‖ := by
        rw [hratio, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
          abs_of_pos hcs_pos]
        ring
      have hcos_uv : Real.cos (dist (C.unitProj u) (C.unitProj v)) = ⟪uHat, vHat⟫ := by
        rw [dist_unitSphere_eq_arccos, Real.cos_arccos (by
          have hcs := abs_real_inner_le_norm uHat vHat
          rw [hu_n, hv_n, mul_one] at hcs; exact (abs_le.mp hcs).1) (by
          have hcs := abs_real_inner_le_norm uHat vHat
          rw [hu_n, hv_n, mul_one] at hcs; exact (abs_le.mp hcs).2)]
      have hcos_vw : Real.cos (dist (C.unitProj v) (C.unitProj w)) = ⟪wHat, vHat⟫ := by
        rw [dist_comm, dist_unitSphere_eq_arccos, Real.cos_arccos (by
          have hcs := abs_real_inner_le_norm wHat vHat
          rw [hw_n, hv_n, mul_one] at hcs; exact (abs_le.mp hcs).1) (by
          have hcs := abs_real_inner_le_norm wHat vHat
          rw [hw_n, hv_n, mul_one] at hcs; exact (abs_le.mp hcs).2)]
      have hnorm_u_perp : ‖u_perp‖ = Real.sin (dist (C.unitProj u) (C.unitProj v)) := by
        have hsq : ‖u_perp‖ ^ 2 = Real.sin (dist (C.unitProj u) (C.unitProj v)) ^ 2 := by
          dsimp [u_perp]
          rw [norm_sub_sq_real, hu_n, norm_smul, Real.norm_eq_abs, hv_n, mul_one,
            inner_smul_right, sq_abs, one_pow, ← hcos_uv]
          have hsc := Real.sin_sq_add_cos_sq (dist (C.unitProj u) (C.unitProj v))
          linarith only [hsc]
        have hs_nn : 0 ≤ Real.sin (dist (C.unitProj u) (C.unitProj v)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi dist_nonneg hd_uv_lt.le
        have hn_nn : 0 ≤ ‖u_perp‖ := norm_nonneg u_perp
        nlinarith only [hsq, hs_nn, hn_nn]
      have hnorm_w_perp : ‖w_perp‖ = Real.sin (dist (C.unitProj v) (C.unitProj w)) := by
        have hsq : ‖w_perp‖ ^ 2 = Real.sin (dist (C.unitProj v) (C.unitProj w)) ^ 2 := by
          dsimp [w_perp]
          rw [norm_sub_sq_real, hw_n, norm_smul, Real.norm_eq_abs, hv_n, mul_one,
            inner_smul_right, sq_abs, one_pow, ← hcos_vw]
          have hsc := Real.sin_sq_add_cos_sq (dist (C.unitProj v) (C.unitProj w))
          linarith only [hsc]
        have hs_nn : 0 ≤ Real.sin (dist (C.unitProj v) (C.unitProj w)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi dist_nonneg hd_vw_lt.le
        have hn_nn : 0 ≤ ‖w_perp‖ := norm_nonneg w_perp
        nlinarith only [hsq, hs_nn, hn_nn]
      have hdot_uw : ⟪uHat, wHat⟫ =
          Real.cos (dist (C.unitProj u) (C.unitProj v) - dist (C.unitProj v) (C.unitProj w)) := by
        have hdecomp : ⟪uHat, wHat⟫ = ⟪u_perp, w_perp⟫ + ⟪uHat, vHat⟫ * ⟪wHat, vHat⟫ := by
          have hu_eq : uHat = u_perp + ⟪uHat, vHat⟫ • vHat := by dsimp [u_perp]; abel
          have hw_eq : wHat = w_perp + ⟪wHat, vHat⟫ • vHat := by dsimp [w_perp]; abel
          have hv_w0 : ⟪vHat, w_perp⟫ = 0 := by rw [real_inner_comm]; exact hw_orth
          conv_lhs => rw [hu_eq, hw_eq]
          rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_right,
            real_inner_smul_left, real_inner_smul_left, inner_smul_right,
            hu_orth, hv_w0, hv_vv]
          ring
        rw [hdecomp, hinner_perp, hnorm_u_perp, hnorm_w_perp, ← hcos_uv, ← hcos_vw, Real.cos_sub]
        ring
      -- Therefore `dist u w = |dist u v - dist v w| = |α_u - α_w| < α_u + α_w`,
      -- contradicting `α_u + α_w ≤ dist u w`!
      have hd_uw_eq : dist (C.unitProj u) (C.unitProj w) =
          |C.canCapAngle u - C.canCapAngle w| := by
        rw [dist_unitSphere_eq_arccos, show ⟪(C.unitProj u).coeEuc, (C.unitProj w).coeEuc⟫ =
            ⟪uHat, wHat⟫ from rfl, hdot_uw, hd_uv, hd_vw,
          show C.canCapAngle u + C.canCapAngle v - (C.canCapAngle v + C.canCapAngle w) =
            C.canCapAngle u - C.canCapAngle w by ring,
          ← Real.cos_abs, Real.arccos_cos (abs_nonneg _) (by
            have h1 := C.canCapAngle_mem_Ioo u
            have h2 := C.canCapAngle_mem_Ioo w
            rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, Real.pi_pos])]
      have hd_uw_ge : C.canCapAngle u + C.canCapAngle w ≤ dist (C.unitProj u) (C.unitProj w) := by
        rw [C.dist_unitProj_eq_angle]
        exact (C.canCapAngle_angle_relations hseg).2 huw
      rw [hd_uw_eq] at hd_uw_ge
      have h1 := (C.canCapAngle_mem_Ioo u).1
      have h2 := (C.canCapAngle_mem_Ioo w).1
      rcases le_total (C.canCapAngle u) (C.canCapAngle w) with hle | hle
      · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hd_uw_ge; linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hd_uw_ge; linarith
    rcases hadj_idx with hji' | hij'
    · refine Or.inl ⟨hji', ?_⟩
      have hne_iw : c.v i ≠ c.v j' := c.hinj.ne (by
        intro h
        have hstep : (j.1 + 1) % c.ℓ = i.1 := by
          have := congrArg Fin.val h; dsimp [j', cycNextFin] at this; exact this.symm
        have hstep2 : (i.1 + 1) % c.ℓ = j.1 := by
          have := congrArg Fin.val hji'; dsimp [i', cycNextFin] at this; exact this.symm
        have hi_lt := i.2; have hj_lt := j.2
        have hadd2 : (i.1 + 2) % c.ℓ = i.1 := by
          rw [show i.1 + 2 = (i.1 + 1) + 1 by omega, ← Nat.mod_add_mod, hstep2, hstep]
        by_cases hlt : i.1 + 2 < c.ℓ
        · rw [Nat.mod_eq_of_lt hlt] at hadd2; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd2; omega)
      have hx1' : x ∈ sphereGeodSeg (C.unitProj (c.v i)) (C.unitProj (c.v j)) := hji' ▸ hxi
      have huv : C.P_can.oneSkeleton.Adj (c.v i) (c.v j) := hji' ▸ c.hadj i
      exact hcorner huv (c.hadj j) hne_iw hx1' hxj
    · refine Or.inr ⟨hij', ?_⟩
      have hne_ji : c.v j ≠ c.v i' := c.hinj.ne (by
        intro h
        have hstep : (i.1 + 1) % c.ℓ = j.1 := by
          have := congrArg Fin.val h; dsimp [i', cycNextFin] at this; exact this.symm
        have hstep2 : (j.1 + 1) % c.ℓ = i.1 := by
          have := congrArg Fin.val hij'; dsimp [j', cycNextFin] at this; exact this.symm
        have hi_lt := i.2; have hj_lt := j.2
        have hadd2 : (j.1 + 2) % c.ℓ = j.1 := by
          rw [show j.1 + 2 = (j.1 + 1) + 1 by omega, ← Nat.mod_add_mod, hstep2, hstep]
        by_cases hlt : j.1 + 2 < c.ℓ
        · rw [Nat.mod_eq_of_lt hlt] at hadd2; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hadd2; omega)
      have hx2' : x ∈ sphereGeodSeg (C.unitProj (c.v j)) (C.unitProj (c.v i)) := hij' ▸ hxj
      have huv : C.P_can.oneSkeleton.Adj (c.v j) (c.v i) := hij' ▸ c.hadj j
      exact hcorner huv (c.hadj i) hne_ji hx2' hxi

-- tier: T1
/-- Concavity bound $\sin(\alpha / 2) \ge (\sqrt{2} / \pi) \alpha$ for $\alpha \in [0, \pi / 2]$. -/
theorem sin_half_ge_sqrt_two_div_pi {α : ℝ} (h0 : 0 ≤ α) (hpi : α ≤ Real.pi / 2) :
    (Real.sqrt 2 / Real.pi) * α ≤ Real.sin (α / 2) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  set t : ℝ := α / (Real.pi / 2)
  have ht0 : 0 ≤ t := div_nonneg h0 (by positivity)
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr hpi
  have hconc := strictConcaveOn_sin_Icc.concaveOn
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨le_rfl, hpi_pos.le⟩
  have hp4_mem : Real.pi / 4 ∈ Set.Icc (0 : ℝ) Real.pi := ⟨by positivity, by linarith⟩
  have hineq := hconc.2 h0_mem hp4_mem (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.sin_zero, Real.sin_pi_div_four] at hineq
  have harg : t * (Real.pi / 4) = α / 2 := by
    dsimp [t]; field_simp [hpi_pos.ne']; ring
  have hrhs : t * (Real.sqrt 2 / 2) = (Real.sqrt 2 / Real.pi) * α := by
    dsimp [t]; field_simp [hpi_pos.ne']
  rw [harg, hrhs] at hineq
  exact hineq

-- tier: T1
/-- Any open set `Ω ⊆ (Γ(c))ᶜ` with `frontier Ω ⊆ Γ(c)` absorbs the entire open primal cap
`C.unitPrimalOpenCap w` of every off-cycle vertex `w ∉ c.vertexFinset` whose projection
`C.unitProj w` lies in `Ω`. -/
theorem unitPrimalOpenCap_subset_of_mem_component (hseg : C.HasEdgeSegmentTangency)
    (c : SimpleGraphCycle C.P_can.oneSkeleton)
    {Ω : Set (RoundSphere 2 (0 : Euc 3) 1)} (hΩ_open : IsOpen Ω)
    (hΩ_sub : Ω ⊆ (spherePolygonTrace (by have := c.hℓ; omega)
      (fun i ↦ C.unitProj (c.v i)))ᶜ)
    (hΩ_fr : frontier Ω ⊆ spherePolygonTrace (by have := c.hℓ; omega)
      (fun i ↦ C.unitProj (c.v i)))
    {w : C.P_can.Vertex} (hw_not : w ∉ c.vertexFinset) (hw_mem : C.unitProj w ∈ Ω) :
    C.unitPrimalOpenCap w ⊆ Ω := by
  have _ := hΩ_sub
  have hℓ0 : 0 < c.ℓ := by have := c.hℓ; omega
  set Γ := spherePolygonTrace hℓ0 (fun i ↦ C.unitProj (c.v i))
  have hcap_disj : Disjoint (C.unitPrimalOpenCap w) Γ := by
    rw [Set.disjoint_left]
    intro x hxw hxΓ
    dsimp only [Γ, spherePolygonTrace] at hxΓ
    rw [Set.mem_iUnion] at hxΓ
    obtain ⟨i, hxi⟩ := hxΓ
    have h1 : w ≠ c.v i := fun h ↦ hw_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩)
    have h2 : w ≠ c.v (cycNextFin hℓ0 i) :=
      fun h ↦ hw_not (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h.symm⟩)
    rcases (C.sphereGeodSeg_adj_caps hseg (c.hadj i)).2.2.1 hxi with hxa | hxb
    · exact Set.disjoint_left.mp (C.unitPrimalOpenCap_disjoint_closedCap hseg h1) hxw hxa
    · exact Set.disjoint_left.mp (C.unitPrimalOpenCap_disjoint_closedCap hseg h2) hxw hxb
  have hcap_sub : C.unitPrimalOpenCap w ⊆ Ω ∪ (closure Ω)ᶜ := by
    intro x hx
    by_cases hxcl : x ∈ closure Ω
    · by_cases hxΩ : x ∈ Ω
      · exact Or.inl hxΩ
      · exfalso
        have hfr : x ∈ frontier Ω := ⟨hxcl, by rwa [hΩ_open.interior_eq]⟩
        exact Set.disjoint_left.mp hcap_disj hx (hΩ_fr hfr)
    · exact Or.inr hxcl
  intro x hx
  by_contra hx_not
  have hx_compl : x ∈ (closure Ω)ᶜ := (hcap_sub hx).resolve_left hx_not
  have hw_cap : C.unitProj w ∈ C.unitPrimalOpenCap w := by
    rw [unitPrimalOpenCap, Metric.mem_ball, dist_self]; exact (C.canCapAngle_mem_Ioo w).1
  obtain ⟨z, _, hzΩ, hz_compl⟩ :=
    C.unitPrimalOpenCap_isPreconnected w Ω (closure Ω)ᶜ hΩ_open isClosed_closure.isOpen_compl
      hcap_sub ⟨C.unitProj w, hw_cap, hw_mem⟩ ⟨x, hx, hx_compl⟩
  exact hz_compl (subset_closure hzΩ)

end CanonicalMidsphere3

-- tier: T2
/-- **Lemma 10 (`lem:cycle-cap-isoperimetric`, *Alexandrov & Spectral Polytopes (2026)*)**:
for every centered canonical midsphere realization `C : CanonicalMidsphere3 P` with
`HasEdgeSegmentTangency` and every simple cycle `c = (u₀, …, u_{ℓ-1})` (`ℓ ≥ 3`) in
`C.P_can.oneSkeleton`:
1. The radial geodesic polygon `Γ(c)` is a simple closed spherical geodesic polygon contained in
   `⋃_{u ∈ V(c)} V_u` of spherical length `2 * ∑_{u ∈ V(c)} α_u`.
2. `S^2 \ Γ(c)` splits into two disjoint open connected Jordan domains `Ω₁, Ω₂` with
   `sphereArea Ω₁ + sphereArea Ω₂ = 4π`, and for every `w ∉ V(c)` and `Ω ∈ {Ω₁, Ω₂}`,
   `C.unitProj w ∈ Ω → C.unitPrimalOpenCap w ⊆ Ω`.
3. Whenever an open domain `Ω ⊆ Γ(c)ᶜ` with `frontier Ω ⊆ Γ(c)` satisfies
   `sphereArea Ω ≤ 2π`, the off-cycle vertices `U(Ω) := {w : C.unitProj w ∈ Ω}` satisfy
   `∑_{w ∈ U(Ω)} capArea w ≤ sphereArea Ω ≤ (ℓ / 4) * ∑_{u ∈ V(c)} capArea u`
   (`eq:cycle-isoperimetric-cap-bound`), proved unconditionally via
   `spherical_isoperimetric_polygon`. -/
theorem lem_cycle_cap_isoperimetric {P : ConvexPolytope 3}
    (C : CanonicalMidsphere3 P) (hseg : C.HasEdgeSegmentTangency)
    (c : SimpleGraphCycle C.P_can.oneSkeleton) :
    let hℓ0 : 0 < c.ℓ := by have := c.hℓ; omega
    let cHat : Fin c.ℓ → RoundSphere 2 (0 : Euc 3) 1 := fun i ↦ C.unitProj (c.v i)
    let Γ := spherePolygonTrace hℓ0 cHat
    -- Part (1): Simple closed geodesic polygon in `⋃_{u ∈ V(c)} V_u` of length `2 ∑ α_u`
    (IsSimpleSpherePolygon cHat ∧
      Γ ⊆ ⋃ i : Fin c.ℓ, C.unitPrimalClosedCap (c.v i) ∧
      spherePolygonPerim hℓ0 cHat = 2 * ∑ i : Fin c.ℓ, C.canCapAngle (c.v i)) ∧
    -- Part (2): Jordan separation & open-cap inclusion for off-cycle vertices
    (roundSphereMeasure 2 (0 : Euc 3) 1 Γ = 0 ∧
      ∃ Ω₁ Ω₂ : Set (RoundSphere 2 (0 : Euc 3) 1),
        IsOpen Ω₁ ∧ IsOpen Ω₂ ∧ Ω₁.Nonempty ∧ Ω₂.Nonempty ∧
        IsConnected Ω₁ ∧ IsConnected Ω₂ ∧ Disjoint Ω₁ Ω₂ ∧ Γᶜ = Ω₁ ∪ Ω₂ ∧
        frontier Ω₁ ⊆ Γ ∧ frontier Ω₂ ⊆ Γ ∧
        (roundSphereMeasure 2 (0 : Euc 3) 1 Ω₁).toReal +
          (roundSphereMeasure 2 (0 : Euc 3) 1 Ω₂).toReal = 4 * Real.pi ∧
        (∀ Ω ∈ ({Ω₁, Ω₂} : Set (Set (RoundSphere 2 (0 : Euc 3) 1))),
          ∀ w : C.P_can.Vertex, w ∉ c.vertexFinset → C.unitProj w ∈ Ω →
            C.unitPrimalOpenCap w ⊆ Ω)) ∧
    -- Part (3): Cycle-cap isoperimetric inequality (`eq:cycle-isoperimetric-cap-bound`)
    (∀ Ω : Set (RoundSphere 2 (0 : Euc 3) 1),
      IsOpen Ω → Ω ⊆ Γᶜ → frontier Ω ⊆ Γ →
      (roundSphereMeasure 2 (0 : Euc 3) 1 Ω).toReal ≤ 2 * Real.pi →
      let U_Ω := Finset.univ.filter (fun w : C.P_can.Vertex ↦ C.unitProj w ∈ Ω)
      ∑ w ∈ U_Ω, C.unitPrimalCapArea w ≤ (roundSphereMeasure 2 (0 : Euc 3) 1 Ω).toReal ∧
      (roundSphereMeasure 2 (0 : Euc 3) 1 Ω).toReal ≤
        ((c.ℓ : ℝ) / 4) * ∑ i : Fin c.ℓ, C.unitPrimalCapArea (c.v i)) := by
  dsimp only
  have hℓ0 : 0 < c.ℓ := by have := c.hℓ; omega
  let cHat : Fin c.ℓ → RoundSphere 2 (0 : Euc 3) 1 := fun i ↦ C.unitProj (c.v i)
  set Γ := spherePolygonTrace hℓ0 cHat
  have hpoly : IsSimpleSpherePolygon cHat := C.cycle_isSimpleSpherePolygon hseg c
  -- Part (1): containment & perimeter
  have hΓ_sub : Γ ⊆ ⋃ i : Fin c.ℓ, C.unitPrimalClosedCap (c.v i) := by
    intro x hx
    dsimp only [Γ, spherePolygonTrace] at hx
    rw [Set.mem_iUnion] at hx
    obtain ⟨i, hxi⟩ := hx
    rcases (C.sphereGeodSeg_adj_caps hseg (c.hadj i)).2.2.1 hxi with h1 | h2
    · exact Set.mem_iUnion.mpr ⟨i, h1⟩
    · exact Set.mem_iUnion.mpr ⟨cycNextFin hℓ0 i, h2⟩
  have hperim : spherePolygonPerim hℓ0 cHat = 2 * ∑ i : Fin c.ℓ, C.canCapAngle (c.v i) := by
    unfold spherePolygonPerim
    have hstep : ∀ i : Fin c.ℓ,
        dist (cHat i) (cHat (cycNextFin hℓ0 i)) =
          C.canCapAngle (c.v i) + C.canCapAngle (c.v (cycNextFin hℓ0 i)) :=
      fun i ↦ (C.sphereGeodSeg_adj_caps hseg (c.hadj i)).1
    simp_rw [hstep, Finset.sum_add_distrib]
    have hshift : ∑ i : Fin c.ℓ, C.canCapAngle (c.v (cycNextFin hℓ0 i)) =
        ∑ i : Fin c.ℓ, C.canCapAngle (c.v i) := by
      let e : Fin c.ℓ ≃ Fin c.ℓ :=
        { toFun := cycNextFin hℓ0
          invFun := cycPrevFin hℓ0
          left_inv := fun i ↦ (cycNextFin_cycPrevFin hℓ0 i).2
          right_inv := fun i ↦ (cycNextFin_cycPrevFin hℓ0 i).1 }
      exact Equiv.sum_comp e (fun i ↦ C.canCapAngle (c.v i))
    rw [hshift]; ring
  -- Part (2): Jordan separation from `SphericalIsoperimetry.lean`
  obtain ⟨hΓ_zero, Ω₁, Ω₂, hO1, hO2, hne1, hne2, hcn1, hcn2, hd12, hu12, hfr1, hfr2, hsum4pi⟩ :=
    simpleSpherePolygon_jordan_separation hpoly
  have hcap_in : ∀ Ω ∈ ({Ω₁, Ω₂} : Set (Set (RoundSphere 2 (0 : Euc 3) 1))),
      ∀ w : C.P_can.Vertex, w ∉ c.vertexFinset → C.unitProj w ∈ Ω →
        C.unitPrimalOpenCap w ⊆ Ω := by
    intro Ω hΩ w hw_not hw_mem
    rcases Set.mem_insert_iff.mp hΩ with rfl | hΩ2
    · exact C.unitPrimalOpenCap_subset_of_mem_component hseg c hO1
        (fun x hx ↦ hu12.symm ▸ Or.inl hx) hfr1 hw_not hw_mem
    · rw [Set.mem_singleton_iff] at hΩ2; subst hΩ2
      exact C.unitPrimalOpenCap_subset_of_mem_component hseg c hO2
        (fun x hx ↦ hu12.symm ▸ Or.inr hx) hfr2 hw_not hw_mem
  -- Part (3): Cap-area sum ≤ A ≤ (ℓ / 4) * ∑ capArea
  have hpart3 : ∀ Ω : Set (RoundSphere 2 (0 : Euc 3) 1),
      IsOpen Ω → Ω ⊆ Γᶜ → frontier Ω ⊆ Γ →
      (roundSphereMeasure 2 (0 : Euc 3) 1 Ω).toReal ≤ 2 * Real.pi →
      let U_Ω := Finset.univ.filter (fun w : C.P_can.Vertex ↦ C.unitProj w ∈ Ω)
      ∑ w ∈ U_Ω, C.unitPrimalCapArea w ≤ (roundSphereMeasure 2 (0 : Euc 3) 1 Ω).toReal ∧
      (roundSphereMeasure 2 (0 : Euc 3) 1 Ω).toReal ≤
        ((c.ℓ : ℝ) / 4) * ∑ i : Fin c.ℓ, C.unitPrimalCapArea (c.v i) := by
    intro Ω hΩ_open hΩ_sub hΩ_fr hA_le
    dsimp only
    set U_Ω := Finset.univ.filter (fun w : C.P_can.Vertex ↦ C.unitProj w ∈ Ω)
    set μ := roundSphereMeasure 2 (0 : Euc 3) 1
    have : IsFiniteMeasure μ := isFiniteMeasure_roundSphereMeasure 2 0 one_pos
    have hnot_on_c : ∀ w ∈ U_Ω, w ∉ c.vertexFinset := by
      intro w hw hc_mem
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc_mem
      have hmem_Ω : cHat i ∈ Ω := (Finset.mem_filter.mp hw).2
      have hmem_Γ : cHat i ∈ Γ :=
        Set.mem_iUnion.mpr ⟨i, left_mem_sphereGeodSeg (cHat i) (cHat (cycNextFin hℓ0 i))⟩
      exact hΩ_sub hmem_Ω hmem_Γ
    have hsum_le_A : ∑ w ∈ U_Ω, C.unitPrimalCapArea w ≤ (μ Ω).toReal := by
      have hbi_sub : (⋃ w ∈ U_Ω, C.unitPrimalOpenCap w) ⊆ Ω := by
        rintro x hx
        rw [Set.mem_iUnion₂] at hx
        obtain ⟨w, hw, hxw⟩ := hx
        exact C.unitPrimalOpenCap_subset_of_mem_component hseg c hΩ_open hΩ_sub hΩ_fr
          (hnot_on_c w hw) (Finset.mem_filter.mp hw).2 hxw
      have hbi_meas : μ (⋃ w ∈ U_Ω, C.unitPrimalOpenCap w) =
          ∑ w ∈ U_Ω, μ (C.unitPrimalOpenCap w) :=
        measure_biUnion_finset (fun u _ v _ huv ↦ C.unitPrimalOpenCap_pairwiseDisjoint hseg huv)
          (fun w _ ↦ Metric.isOpen_ball.measurableSet)
      have hle_enn : ∑ w ∈ U_Ω, μ (C.unitPrimalOpenCap w) ≤ μ Ω :=
        hbi_meas ▸ measure_mono hbi_sub
      have htoReal : (∑ w ∈ U_Ω, μ (C.unitPrimalOpenCap w)).toReal =
          ∑ w ∈ U_Ω, C.unitPrimalCapArea w :=
        ENNReal.toReal_sum fun w _ ↦ measure_ne_top μ _
      rw [← htoReal]
      exact ENNReal.toReal_mono (measure_ne_top μ _) hle_enn
    -- Upper bound via `spherical_isoperimetric_polygon`:
    set A := (μ Ω).toReal
    set L := spherePolygonPerim hℓ0 cHat
    have hA_nn : 0 ≤ A := ENNReal.toReal_nonneg
    have hiso : A * (4 * Real.pi - A) ≤ L ^ 2 :=
      spherical_isoperimetric_polygon hpoly hΩ_open hΩ_sub hΩ_fr hA_le
    have h2piA_le : 2 * Real.pi * A ≤ L ^ 2 := by
      have h1 : 2 * Real.pi * A ≤ A * (4 * Real.pi - A) := by nlinarith
      exact h1.trans hiso
    have hcs : (∑ i : Fin c.ℓ, C.canCapAngle (c.v i)) ^ 2 ≤
        (c.ℓ : ℝ) * ∑ i : Fin c.ℓ, C.canCapAngle (c.v i) ^ 2 := by
      have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin c.ℓ)))
        (f := fun i : Fin c.ℓ ↦ C.canCapAngle (c.v i))
      simpa [Finset.card_univ, Fintype.card_fin] using h
    have hsin_term : ∀ i : Fin c.ℓ,
        C.canCapAngle (c.v i) ^ 2 ≤
          (Real.pi / 8) * C.unitPrimalCapArea (c.v i) := by
      intro i
      rw [C.unitPrimalCapArea_eq_sin_half_sq (c.v i)]
      have hα := C.canCapAngle_mem_Ioo (c.v i)
      have hlb := CanonicalMidsphere3.sin_half_ge_sqrt_two_div_pi hα.1.le hα.2.le
      have hsq := pow_le_pow_left₀ (by have := hα.1; positivity) hlb 2
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hrew : ((Real.sqrt 2 / Real.pi) * C.canCapAngle (c.v i)) ^ 2 =
          2 / Real.pi ^ 2 * C.canCapAngle (c.v i) ^ 2 := by
        rw [mul_pow, div_pow, hsq2]
      rw [hrew] at hsq
      have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ Real.pi ^ 2 / 2)
      have hL : Real.pi ^ 2 / 2 * (2 / Real.pi ^ 2 * C.canCapAngle (c.v i) ^ 2) =
          C.canCapAngle (c.v i) ^ 2 := by
        field_simp [hpi_pos.ne']
      have hR : Real.pi ^ 2 / 2 * Real.sin (C.canCapAngle (c.v i) / 2) ^ 2 =
          Real.pi / 8 * (4 * Real.pi * Real.sin (C.canCapAngle (c.v i) / 2) ^ 2) := by
        ring
      linarith
    have hL2_le : L ^ 2 ≤
        (Real.pi / 2) * (c.ℓ : ℝ) * ∑ i : Fin c.ℓ, C.unitPrimalCapArea (c.v i) := by
      have hL_sq : L ^ 2 = 4 * (∑ i : Fin c.ℓ, C.canCapAngle (c.v i)) ^ 2 := by
        have h1 : L = 2 * ∑ i : Fin c.ℓ, C.canCapAngle (c.v i) := hperim
        rw [h1]; ring
      have hsum_sq : ∑ i : Fin c.ℓ, C.canCapAngle (c.v i) ^ 2 ≤
          (Real.pi / 8) * ∑ i : Fin c.ℓ, C.unitPrimalCapArea (c.v i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ hsin_term i
      calc L ^ 2 = 4 * (∑ i : Fin c.ℓ, C.canCapAngle (c.v i)) ^ 2 := hL_sq
        _ ≤ 4 * ((c.ℓ : ℝ) * ∑ i : Fin c.ℓ, C.canCapAngle (c.v i) ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by norm_num)
        _ ≤ 4 * ((c.ℓ : ℝ) * ((Real.pi / 8) * ∑ i : Fin c.ℓ, C.unitPrimalCapArea (c.v i))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hsum_sq (Nat.cast_nonneg _)) (by norm_num)
        _ = (Real.pi / 2) * (c.ℓ : ℝ) * ∑ i : Fin c.ℓ, C.unitPrimalCapArea (c.v i) := by ring
    have hA_ub : A ≤ ((c.ℓ : ℝ) / 4) * ∑ i : Fin c.ℓ, C.unitPrimalCapArea (c.v i) := by
      have h1 : 2 * Real.pi * A ≤
          (Real.pi / 2) * (c.ℓ : ℝ) * ∑ i : Fin c.ℓ, C.unitPrimalCapArea (c.v i) :=
        h2piA_le.trans hL2_le
      nlinarith [Real.pi_pos]
    exact ⟨hsum_le_A, hA_ub⟩
  exact ⟨⟨hpoly, hΓ_sub, hperim⟩,
    ⟨hΓ_zero, Ω₁, Ω₂, hO1, hO2, hne1, hne2, hcn1, hcn2, hd12, hu12, hfr1, hfr2, hsum4pi,
      hcap_in⟩,
    hpart3⟩

/-! ### 2. Nested Cycle Families & Main Theorem B (`thm_combinatorial_log_tau`) -/

/-- A nested family of `m ≥ 3` pairwise vertex-disjoint simple cycles `c 0, …, c (m - 1)` in
`C.P_can.oneSkeleton` bounding strictly nested open spherical Jordan domains
`Ω_in 0 ⊇ Ω_in 1 ⊇ ⋯ ⊇ Ω_in (m - 1)` with `V(c (r + 1)) ⊂ Ω_in r` (Section 4.1). -/
structure IsNestedCycleFamily {P : ConvexPolytope 3}
    (C : CanonicalMidsphere3 P) (m : ℕ) where
  hm : 3 ≤ m
  c : Fin m → SimpleGraphCycle C.P_can.oneSkeleton
  hdisj : Pairwise (fun r₁ r₂ : Fin m ↦ Disjoint (c r₁).vertexFinset (c r₂).vertexFinset)
  Ω_in : Fin m → Set (RoundSphere 2 (0 : Euc 3) 1)
  Ω_out : Fin m → Set (RoundSphere 2 (0 : Euc 3) 1)
  hopen_in : ∀ r : Fin m, IsOpen (Ω_in r)
  hopen_out : ∀ r : Fin m, IsOpen (Ω_out r)
  hne_in : ∀ r : Fin m, (Ω_in r).Nonempty
  hne_out : ∀ r : Fin m, (Ω_out r).Nonempty
  hdisj_Ω : ∀ r : Fin m, Disjoint (Ω_in r) (Ω_out r)
  hunion_Ω : ∀ r : Fin m,
    (spherePolygonTrace (by have := (c r).hℓ; omega)
      (fun i ↦ C.unitProj ((c r).v i)))ᶜ = Ω_in r ∪ Ω_out r
  hfr_in : ∀ r : Fin m,
    frontier (Ω_in r) ⊆ spherePolygonTrace (by have := (c r).hℓ; omega)
      (fun i ↦ C.unitProj ((c r).v i))
  hfr_out : ∀ r : Fin m,
    frontier (Ω_out r) ⊆ spherePolygonTrace (by have := (c r).hℓ; omega)
      (fun i ↦ C.unitProj ((c r).v i))
  hnest : ∀ (r : Fin m) (hr : r.1 + 1 < m),
    Ω_in ⟨r.1 + 1, hr⟩ ⊆ Ω_in r ∧
    ∀ i : Fin (c ⟨r.1 + 1, hr⟩).ℓ, C.unitProj ((c ⟨r.1 + 1, hr⟩).v i) ∈ Ω_in r

/-- The interior conformal modulus $\sum_{r = 2}^{m - 1} \log(1 + 4 / |C_r|)$ (0-indexed:
`0 < r.1 ∧ r.1 + 1 < m`) of a nested cycle family `F`. -/
def IsNestedCycleFamily.modulus {P : ConvexPolytope 3} {C : CanonicalMidsphere3 P} {m : ℕ}
    (F : IsNestedCycleFamily C m) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ 0 < r.1 ∧ r.1 + 1 < m),
    Real.log (1 + 4 / ((F.c r).ℓ : ℝ))

/-- The nested-cycle conformal modulus $\mathcal{M}_{\mathrm{nest}}(G)$: supremum of
`F.modulus` over all nested cycle families (`0` if none exists). -/
def nestedCycleConformalModulus {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P) : ℝ :=
  sSup {W : ℝ | ∃ (m : ℕ) (F : IsNestedCycleFamily C m), W = F.modulus}

/-- The uniform-length cycle nesting depth $\nu_\ell(G)$: maximum `m` of a nested
family of cycles each of length `≤ ℓ` (`0` if none exists). -/
def cycleNestingDepth {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P) (ℓ : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ F : IsNestedCycleFamily C m, ∀ r : Fin m, (F.c r).ℓ ≤ ℓ}

-- tier: T1
theorem IsNestedCycleFamily.card_bound {P : ConvexPolytope 3} {C : CanonicalMidsphere3 P} {m : ℕ}
    (F : IsNestedCycleFamily C m) :
    3 * m ≤ Fintype.card C.P_can.Vertex := by
  have h1 : 3 * m ≤ ∑ r : Fin m, (F.c r).vertexFinset.card := by
    calc 3 * m = ∑ _r : Fin m, 3 := by simp [mul_comm]
      _ ≤ ∑ r : Fin m, (F.c r).vertexFinset.card :=
          Finset.sum_le_sum fun r _ ↦ by rw [(F.c r).card_vertexFinset]; exact (F.c r).hℓ
  have h2 : ∑ r : Fin m, (F.c r).vertexFinset.card =
      ((Finset.univ : Finset (Fin m)).biUnion (fun r ↦ (F.c r).vertexFinset)).card :=
    (Finset.card_biUnion fun r₁ _ r₂ _ hne ↦ F.hdisj hne).symm
  have h3 : ((Finset.univ : Finset (Fin m)).biUnion (fun r ↦ (F.c r).vertexFinset)).card ≤
      Fintype.card C.P_can.Vertex := by
    simpa [Finset.card_univ] using Finset.card_le_univ
      ((Finset.univ : Finset (Fin m)).biUnion (fun r ↦ (F.c r).vertexFinset))
  omega

-- tier: T1
theorem nestedCycleModulusSet_bddAbove {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P) :
    BddAbove {W : ℝ | ∃ (m : ℕ) (F : IsNestedCycleFamily C m), W = F.modulus} := by
  refine ⟨(Fintype.card C.P_can.Vertex : ℝ) * Real.log (7 / 3 : ℝ), ?_⟩
  rintro W ⟨m, F, rfl⟩
  unfold IsNestedCycleFamily.modulus
  have hlog_nn : 0 ≤ Real.log (7 / 3 : ℝ) := Real.log_nonneg (by norm_num)
  have hterm : ∀ r : Fin m, Real.log (1 + 4 / ((F.c r).ℓ : ℝ)) ≤ Real.log (7 / 3 : ℝ) := by
    intro r
    have hℓ : (3 : ℝ) ≤ ((F.c r).ℓ : ℝ) := Nat.cast_le.mpr (F.c r).hℓ
    refine Real.log_le_log (by positivity) ?_
    have hdiv : 4 / ((F.c r).ℓ : ℝ) ≤ 4 / 3 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hℓ
    linarith
  have hcard_le : (Finset.univ.filter (fun r : Fin m ↦ 0 < r.1 ∧ r.1 + 1 < m)).card ≤
      Fintype.card C.P_can.Vertex := by
    have h1 := Finset.card_filter_le (Finset.univ : Finset (Fin m))
      (fun r : Fin m ↦ 0 < r.1 ∧ r.1 + 1 < m)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h2 := F.card_bound
    omega
  calc ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ 0 < r.1 ∧ r.1 + 1 < m),
          Real.log (1 + 4 / ((F.c r).ℓ : ℝ))
      ≤ ∑ _r ∈ Finset.univ.filter (fun r : Fin m ↦ 0 < r.1 ∧ r.1 + 1 < m),
          Real.log (7 / 3 : ℝ) := Finset.sum_le_sum fun r _ ↦ hterm r
    _ = ((Finset.univ.filter (fun r : Fin m ↦ 0 < r.1 ∧ r.1 + 1 < m)).card : ℝ) *
          Real.log (7 / 3 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card C.P_can.Vertex : ℝ) * Real.log (7 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_le) hlog_nn

-- tier: T1
theorem cycleNestingDepthSet_bddAbove {P : ConvexPolytope 3}
    (C : CanonicalMidsphere3 P) (ℓ : ℕ) :
    BddAbove {m : ℕ | ∃ F : IsNestedCycleFamily C m, ∀ r : Fin m, (F.c r).ℓ ≤ ℓ} := by
  refine ⟨Fintype.card C.P_can.Vertex, ?_⟩
  rintro m ⟨F, _⟩
  have h := F.card_bound
  omega

-- tier: T1
/-- For any nested cycle family `F`, the outer open sets nest in the reverse order:
`Ω_out r ⊆ Ω_out (r + 1)` and `V(c r) ⊂ Ω_out (r + 1)`. -/
theorem IsNestedCycleFamily.outer_nest {P : ConvexPolytope 3} {C : CanonicalMidsphere3 P}
    (hseg : C.HasEdgeSegmentTangency) {m : ℕ} (F : IsNestedCycleFamily C m)
    (r : Fin m) (hr : r.1 + 1 < m) :
    F.Ω_out r ⊆ F.Ω_out ⟨r.1 + 1, hr⟩ ∧
    ∀ i : Fin (F.c r).ℓ, C.unitProj ((F.c r).v i) ∈ F.Ω_out ⟨r.1 + 1, hr⟩ := by
  set r' : Fin m := ⟨r.1 + 1, hr⟩
  have hr_ne : r ≠ r' := fun h ↦ by
    have := congrArg Fin.val h; dsimp [r'] at this; omega
  have hℓr : 0 < (F.c r).ℓ := by have := (F.c r).hℓ; omega
  have hℓr' : 0 < (F.c r').ℓ := by have := (F.c r').hℓ; omega
  set Γr := spherePolygonTrace hℓr (fun i ↦ C.unitProj ((F.c r).v i))
  set Γr' := spherePolygonTrace hℓr' (fun i ↦ C.unitProj ((F.c r').v i))
  -- First show `Γr' ⊆ F.Ω_in r` because every edge of `c r'` is connected, avoids `Γr`,
  -- and has its start vertex in `F.Ω_in r`:
  have hΓr'_sub : Γr' ⊆ F.Ω_in r := by
    intro x hx
    dsimp only [Γr', spherePolygonTrace] at hx
    rw [Set.mem_iUnion] at hx
    obtain ⟨j, hxj⟩ := hx
    set a := (F.c r').v j
    set b := (F.c r').v (cycNextFin hℓr' j)
    have ha_not : a ∉ (F.c r).vertexFinset :=
      Finset.disjoint_right.mp (F.hdisj hr_ne) (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have hb_not : b ∉ (F.c r).vertexFinset :=
      Finset.disjoint_right.mp (F.hdisj hr_ne) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hseg_disj : Disjoint (sphereGeodSeg (C.unitProj a) (C.unitProj b)) Γr := by
      rw [Set.disjoint_left]
      intro y hy hyΓ
      dsimp only [Γr, spherePolygonTrace] at hyΓ
      rw [Set.mem_iUnion] at hyΓ
      obtain ⟨k, hyk⟩ := hyΓ
      have hka : (F.c r).v k ≠ a := fun h ↦
        ha_not (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))
      have hkb : (F.c r).v k ≠ b := fun h ↦
        hb_not (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))
      have hka' : (F.c r).v (cycNextFin hℓr k) ≠ a := fun h ↦
        ha_not (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hkb' : (F.c r).v (cycNextFin hℓr k) ≠ b := fun h ↦
        hb_not (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      rcases (C.sphereGeodSeg_adj_caps hseg ((F.c r).hadj k)).2.2.1 hyk with h1 | h2
      · exact Set.disjoint_left.mp
          ((C.sphereGeodSeg_adj_caps hseg ((F.c r').hadj j)).2.2.2 _ hka hkb) hy h1
      · exact Set.disjoint_left.mp
          ((C.sphereGeodSeg_adj_caps hseg ((F.c r').hadj j)).2.2.2 _ hka' hkb') hy h2
    have hseg_cov : sphereGeodSeg (C.unitProj a) (C.unitProj b) ⊆ F.Ω_in r ∪ F.Ω_out r := by
      intro y hy
      rw [← F.hunion_Ω r]
      exact Set.disjoint_left.mp hseg_disj hy
    -- `sphereGeodSeg (C.unitProj a) (C.unitProj b)` is preconnected (continuous image of `[0, 1]`):
    have hd_lt := (C.sphereGeodSeg_adj_caps hseg ((F.c r').hadj j)).2.1
    have hseg_conn : IsPreconnected (sphereGeodSeg (C.unitProj a) (C.unitProj b)) := by
      let u₀ := C.unitProj a
      let v₀ := C.unitProj b
      let g (t : ℝ) : Euc 3 := (1 - t) • u₀.coeEuc + t • v₀.coeEuc
      have hdot_gt : -1 < ⟪u₀.coeEuc, v₀.coeEuc⟫ := by
        have h1 : Real.cos Real.pi < Real.cos (dist u₀ v₀) :=
          Real.cos_lt_cos_of_nonneg_of_le_pi dist_nonneg le_rfl hd_lt
        rw [Real.cos_pi, dist_unitSphere_eq_arccos, Real.cos_arccos (by
          have hcs := abs_real_inner_le_norm u₀.coeEuc v₀.coeEuc
          rw [norm_coeEuc_unitSphere u₀, norm_coeEuc_unitSphere v₀, mul_one] at hcs
          exact (abs_le.mp hcs).1) (by
          have hcs := abs_real_inner_le_norm u₀.coeEuc v₀.coeEuc
          rw [norm_coeEuc_unitSphere u₀, norm_coeEuc_unitSphere v₀, mul_one] at hcs
          exact (abs_le.mp hcs).2)] at h1
        exact h1
      have hg_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < ‖g t‖ := by
        intro t ht
        have hsq : 0 < ‖g t‖ ^ 2 := by
          dsimp [g]
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            norm_coeEuc_unitSphere u₀, norm_coeEuc_unitSphere v₀, mul_one, mul_one,
            sq_abs, sq_abs, real_inner_smul_left, inner_smul_right]
          have h1 : 0 < (1 - t) ^ 2 + t ^ 2 + 2 * (1 - t) * t * (-1) ∨
              0 < 2 * (1 - t) * t * (⟪u₀.coeEuc, v₀.coeEuc⟫ + 1) := by
            by_cases h0 : t = 0
            · left; subst h0; norm_num
            · by_cases h1' : t = 1
              · left; subst h1'; norm_num
              · right
                have ht0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm h0)
                have ht1 : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht.2 h1')
                have hdg : 0 < ⟪u₀.coeEuc, v₀.coeEuc⟫ + 1 := by linarith
                positivity
          rcases h1 with ha' | hb'
          · have h2 : 0 ≤ (1 - t) * t := mul_nonneg (sub_nonneg.mpr ht.2) ht.1
            nlinarith
          · have h2 : 0 ≤ (1 - t - t) ^ 2 := sq_nonneg _
            nlinarith
        exact lt_of_not_ge fun hle ↦ by nlinarith [norm_nonneg (g t)]
      let f (t : ℝ) : RoundSphere 2 (0 : Euc 3) 1 :=
        let s := Set.projIcc (0 : ℝ) 1 zero_le_one t
        mkUnitSphere (‖g s‖⁻¹ • g s) (by
          have hp := hg_pos s s.2
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp, inv_mul_cancel₀ hp.ne'])
      have hf_cont : Continuous f := by
        have hs : Continuous (fun t : ℝ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ)) :=
          continuous_subtype_val.comp continuous_projIcc
        have hgc : Continuous (fun t : ℝ ↦ g (Set.projIcc (0 : ℝ) 1 zero_le_one t)) := by
          dsimp [g]; fun_prop
        have h1 : Continuous (fun t : ℝ ↦
            (‖g (Set.projIcc (0 : ℝ) 1 zero_le_one t)‖⁻¹ •
              g (Set.projIcc (0 : ℝ) 1 zero_le_one t) : Euc 3)) :=
          (hgc.norm.inv₀ fun t ↦ (hg_pos _ (Set.projIcc _ _ _ t).2).ne').smul hgc
        have h2 : Continuous (fun t : ℝ ↦
            (⟨‖g (Set.projIcc (0 : ℝ) 1 zero_le_one t)‖⁻¹ •
                g (Set.projIcc (0 : ℝ) 1 zero_le_one t),
              mem_sphere_zero_iff_norm.mpr (by
                have hp := hg_pos _ (Set.projIcc (0 : ℝ) 1 zero_le_one t).2
                rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp,
                  inv_mul_cancel₀ hp.ne'])⟩ : Metric.sphere (0 : Euc 3) 1)) :=
          h1.subtype_mk _
        exact (RoundSphere.homeomorphSphere 2 (0 : Euc 3) 1).symm.continuous.comp h2
      have himg : f '' Set.Icc (0 : ℝ) 1 = sphereGeodSeg u₀ v₀ := by
        ext y
        constructor
        · rintro ⟨t, ht, rfl⟩
          have hts : (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) = t :=
            congrArg Subtype.val (Set.projIcc_of_mem _ ht)
          exact ⟨t, ht, ‖g t‖⁻¹, inv_pos.mpr (hg_pos t ht), by
            change ‖g (Set.projIcc (0 : ℝ) 1 zero_le_one t)‖⁻¹ •
                g (Set.projIcc (0 : ℝ) 1 zero_le_one t) = _
            rw [hts]⟩
        · rintro ⟨t, ht, c0, hc0, hy⟩
          refine ⟨t, ht, RoundSphere.ext (Subtype.ext ?_)⟩
          have hts : (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) = t :=
            congrArg Subtype.val (Set.projIcc_of_mem _ ht)
          have hnorm : 1 = c0 * ‖g t‖ := by
            have hn := congrArg norm hy
            rw [norm_coeEuc_unitSphere y, norm_smul, Real.norm_eq_abs, abs_of_pos hc0] at hn
            exact hn
          have hc0_eq : c0 = ‖g t‖⁻¹ := by
            have hp := hg_pos t ht
            field_simp [hp.ne'] at hnorm ⊢; linarith
          change ‖g (Set.projIcc (0 : ℝ) 1 zero_le_one t)‖⁻¹ •
              g (Set.projIcc (0 : ℝ) 1 zero_le_one t) = y.coeEuc
          rw [hts, ← hc0_eq]; exact hy.symm
      rw [← himg]
      exact isPreconnected_Icc.image f hf_cont.continuousOn
    by_contra hx_not
    have hx_out : x ∈ F.Ω_out r := (hseg_cov hxj).resolve_left hx_not
    have ha_in : C.unitProj a ∈ F.Ω_in r := (F.hnest r hr).2 j
    obtain ⟨z, _, hz1, hz2⟩ := hseg_conn (F.Ω_in r) (F.Ω_out r) (F.hopen_in r) (F.hopen_out r)
      hseg_cov ⟨C.unitProj a, left_mem_sphereGeodSeg _ _, ha_in⟩ ⟨x, hxj, hx_out⟩
    exact Set.disjoint_left.mp (F.hdisj_Ω r) hz1 hz2
  -- Now deduce both conclusions immediately:
  refine ⟨fun x hx ↦ ?_, fun i ↦ ?_⟩
  · have hx_not_Γr' : x ∉ Γr' := fun h ↦ Set.disjoint_left.mp (F.hdisj_Ω r) (hΓr'_sub h) hx
    have hx_not_in' : x ∉ F.Ω_in r' := fun h ↦
      Set.disjoint_left.mp (F.hdisj_Ω r) ((F.hnest r hr).1 h) hx
    have hmem_u : x ∈ F.Ω_in r' ∪ F.Ω_out r' := by rw [← F.hunion_Ω r']; exact hx_not_Γr'
    exact hmem_u.resolve_left hx_not_in'
  · set x := C.unitProj ((F.c r).v i)
    have hx_Γr : x ∈ Γr := Set.mem_iUnion.mpr ⟨i, left_mem_sphereGeodSeg _ _⟩
    have hx_not_in_r : x ∉ F.Ω_in r := fun h ↦ by
      have h1 : x ∈ Γrᶜ := by rw [F.hunion_Ω r]; exact Or.inl h
      exact h1 hx_Γr
    have hx_not_Γr' : x ∉ Γr' := fun h ↦ hx_not_in_r (hΓr'_sub h)
    have hx_not_in' : x ∉ F.Ω_in r' := fun h ↦ hx_not_in_r ((F.hnest r hr).1 h)
    have hmem_u : x ∈ F.Ω_in r' ∪ F.Ω_out r' := by rw [← F.hunion_Ω r']; exact hx_not_Γr'
    exact hmem_u.resolve_left hx_not_in'

-- tier: T2
/-- Core contraction bound for a single nested cycle family `F` of depth `m ≥ 3`:
proves BOTH the weighted modulus bound `τ^2 ≥ (3 / (7 N_V - 8)) * exp(F.modulus / 2)` AND the
sharper integer-floor uniform-length bound
`τ^2 ≥ (3 / (7 N_V - 8)) * (1 + 4 / ℓ) ^ ((m - 1) / 2)` when every cycle has length `≤ ℓ`. -/
theorem IsNestedCycleFamily.tau_sq_bounds {P : ConvexPolytope 3}
    (C : CanonicalMidsphere3 P) (hseg : C.HasEdgeSegmentTangency)
    (hSimp : IsSimplicialPolytope C.P_can) {m : ℕ} (F : IsNestedCycleFamily C m) :
    let N_V := (Fintype.card P.Vertex : ℝ)
    (3 / (7 * N_V - 8)) * Real.exp (F.modulus / 2) ≤ C.canPackingDistortion ^ 2 ∧
    (1 / 4 : ℝ) * F.modulus - (1 / 2 : ℝ) * Real.log ((7 * N_V - 8) / 3) ≤
      Real.log C.canPackingDistortion ∧
    (∀ ℓ : ℕ, 3 ≤ ℓ → (∀ r : Fin m, (F.c r).ℓ ≤ ℓ) →
      (3 / (7 * N_V - 8)) * (1 + 4 / (ℓ : ℝ)) ^ ((m - 1) / 2) ≤
        C.canPackingDistortion ^ 2) := by
  dsimp only
  set N_V := (Fintype.card P.Vertex : ℝ)
  set μ := roundSphereMeasure 2 (0 : Euc 3) 1
  have : IsFiniteMeasure μ := isFiniteMeasure_roundSphereMeasure 2 0 one_pos
  have hhm := F.hm
  have hmainA := (thm_canonical_midsphere_ring_circumradius C hseg).1
  have hN4 : 4 ≤ N_V := hmainA.2.2.2.2.1
  have h7N_pos : 0 < 7 * N_V - 8 := by linarith
  have htmax_lb : 12 / (7 * N_V - 8) ≤ C.canTangentMax ^ 2 := (hmainA.2.2.2.2.2.2.2.2.2.1 hSimp).2
  have htmin_le3 : C.canTangentMin ^ 2 ≤ 3 := by
    have h1 := hmainA.2.2.2.2.2.1
    have h2 := hmainA.2.2.2.2.2.2.1
    have h3 : 12 / N_V ≤ 3 := by rw [div_le_iff₀ (by linarith : (0 : ℝ) < N_V)]; linarith
    exact (h1.trans h2).trans h3
  -- Define areas `A_in, A_out`, vertex sets `U_in, U_out`, and cap sums `S_in, S_out`:
  let A_in (r : Fin m) : ℝ := (μ (F.Ω_in r)).toReal
  let A_out (r : Fin m) : ℝ := (μ (F.Ω_out r)).toReal
  let U_in (r : Fin m) : Finset C.P_can.Vertex :=
    Finset.univ.filter (fun v : C.P_can.Vertex ↦ C.unitProj v ∈ F.Ω_in r)
  let U_out (r : Fin m) : Finset C.P_can.Vertex :=
    Finset.univ.filter (fun v : C.P_can.Vertex ↦ C.unitProj v ∈ F.Ω_out r)
  let S_in (r : Fin m) : ℝ := ∑ v ∈ U_in r ∪ (F.c r).vertexFinset, C.unitPrimalCapArea v
  let S_out (r : Fin m) : ℝ := ∑ v ∈ U_out r ∪ (F.c r).vertexFinset, C.unitPrimalCapArea v
  let w (r : Fin m) : ℝ := Real.log (1 + 4 / ((F.c r).ℓ : ℝ))
  have hw_pos : ∀ r : Fin m, 0 < w r := fun r ↦ by
    have hℓ_pos : (0 : ℝ) < ((F.c r).ℓ : ℝ) := Nat.cast_pos.mpr (by have := (F.c r).hℓ; omega)
    have h4 : 0 < 4 / ((F.c r).ℓ : ℝ) := by positivity
    exact Real.log_pos (by linarith)
  have hS_total_le : ∀ T : Finset C.P_can.Vertex,
      ∑ v ∈ T, C.unitPrimalCapArea v ≤ 4 * Real.pi := by
    intro T
    have hbi : μ (⋃ v ∈ T, C.unitPrimalOpenCap v) = ∑ v ∈ T, μ (C.unitPrimalOpenCap v) :=
      measure_biUnion_finset (fun u _ v _ huv ↦ C.unitPrimalOpenCap_pairwiseDisjoint hseg huv)
        (fun _ _ ↦ Metric.isOpen_ball.measurableSet)
    have hle_univ : μ (⋃ v ∈ T, C.unitPrimalOpenCap v) ≤ μ Set.univ :=
      measure_mono (Set.subset_univ _)
    have h4pi : (μ Set.univ).toReal = 4 * Real.pi := by
      have h := (unitSphereProbMeasure_dim3_ball_eq_sin_half_sq
        (mkUnitSphere (WithLp.toLp 2 ![1, 0, 0]) (by
          rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]))).1
      rw [h, ENNReal.toReal_ofReal (by positivity)]
    have hsum_eq : (∑ v ∈ T, μ (C.unitPrimalOpenCap v)).toReal =
        ∑ v ∈ T, C.unitPrimalCapArea v :=
      ENNReal.toReal_sum fun v _ ↦ measure_ne_top μ _
    rw [← h4pi, ← hsum_eq, ← hbi]
    exact ENNReal.toReal_mono (measure_ne_top μ _) hle_univ
  -- `A_in r + A_out r = 4π` for every `r : Fin m`:
  have hA_sum : ∀ r : Fin m, A_in r + A_out r = 4 * Real.pi := by
    intro r
    have hℓr : 0 < (F.c r).ℓ := by have := (F.c r).hℓ; omega
    set Γr := spherePolygonTrace hℓr (fun i ↦ C.unitProj ((F.c r).v i))
    have hΓ0 : μ Γr = 0 := (lem_cycle_cap_isoperimetric C hseg (F.c r)).2.1.1
    have hu_eq : μ (F.Ω_in r ∪ F.Ω_out r) = μ (F.Ω_in r) + μ (F.Ω_out r) :=
      measure_union (F.hdisj_Ω r) (F.hopen_out r).measurableSet
    have hΓc_meas : MeasurableSet Γrᶜ := by
      have hopen : IsOpen (F.Ω_in r ∪ F.Ω_out r) := (F.hopen_in r).union (F.hopen_out r)
      rw [← F.hunion_Ω r] at hopen
      exact hopen.measurableSet
    have hcompl : μ Γrᶜ = μ Set.univ := by
      have h1 := measure_union (μ := μ) disjoint_compl_right hΓc_meas
      rw [Set.union_compl_self, hΓ0, zero_add] at h1
      exact h1.symm
    have h4pi : (μ Set.univ).toReal = 4 * Real.pi := by
      have h := (unitSphereProbMeasure_dim3_ball_eq_sin_half_sq
        (mkUnitSphere (WithLp.toLp 2 ![1, 0, 0]) (by
          rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]))).1
      rw [h, ENNReal.toReal_ofReal (by positivity)]
    dsimp [A_in, A_out]
    rw [← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), ← hu_eq, ← F.hunion_Ω r,
      hcompl, h4pi]
  -- Monotonicity of `A_in`:
  have hA_in_anti : ∀ r₁ r₂ : Fin m, r₁.1 ≤ r₂.1 → A_in r₂ ≤ A_in r₁ := by
    intro r₁ r₂ hle
    have hsub : ∀ d : ℕ, ∀ (r : Fin m) (hd : r.1 + d < m),
        F.Ω_in ⟨r.1 + d, hd⟩ ⊆ F.Ω_in r := by
      intro d
      induction d with
      | zero => intro r _; exact Set.Subset.rfl
      | succ d ih =>
        intro r hd
        have hd' : r.1 + d < m := by omega
        exact ((F.hnest ⟨r.1 + d, hd'⟩ hd).1).trans (ih r hd')
    have heq : r₂ = ⟨r₁.1 + (r₂.1 - r₁.1), by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq]
    exact ENNReal.toReal_mono (measure_ne_top μ _)
      (measure_mono (hsub (r₂.1 - r₁.1) r₁ (by omega)))
  -- Disjointness of `U_in r`/`U_out r` and `(F.c r).vertexFinset`:
  have hdisj_Uin : ∀ r : Fin m, Disjoint (U_in r) (F.c r).vertexFinset := by
    intro r
    rw [Finset.disjoint_left]
    intro v hv hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    have hmem_Ω : C.unitProj ((F.c r).v i) ∈ F.Ω_in r := (Finset.mem_filter.mp hv).2
    have hmem_Γ : C.unitProj ((F.c r).v i) ∈ spherePolygonTrace (by have := (F.c r).hℓ; omega)
        (fun j ↦ C.unitProj ((F.c r).v j)) :=
      Set.mem_iUnion.mpr ⟨i, left_mem_sphereGeodSeg _ _⟩
    have hcompl : C.unitProj ((F.c r).v i) ∈
        (spherePolygonTrace (by have := (F.c r).hℓ; omega)
          (fun j ↦ C.unitProj ((F.c r).v j)))ᶜ := by
      rw [F.hunion_Ω r]; exact Or.inl hmem_Ω
    exact hcompl hmem_Γ
  have hdisj_Uout : ∀ r : Fin m, Disjoint (U_out r) (F.c r).vertexFinset := by
    intro r
    rw [Finset.disjoint_left]
    intro v hv hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    have hmem_Ω : C.unitProj ((F.c r).v i) ∈ F.Ω_out r := (Finset.mem_filter.mp hv).2
    have hmem_Γ : C.unitProj ((F.c r).v i) ∈ spherePolygonTrace (by have := (F.c r).hℓ; omega)
        (fun j ↦ C.unitProj ((F.c r).v j)) :=
      Set.mem_iUnion.mpr ⟨i, left_mem_sphereGeodSeg _ _⟩
    have hcompl : C.unitProj ((F.c r).v i) ∈
        (spherePolygonTrace (by have := (F.c r).hℓ; omega)
          (fun j ↦ C.unitProj ((F.c r).v j)))ᶜ := by
      rw [F.hunion_Ω r]; exact Or.inr hmem_Ω
    exact hcompl hmem_Γ
  -- Step contraction on `S_in` when `A_in r ≤ 2π`:
  have hstep_in : ∀ (r : Fin m) (hr : r.1 + 1 < m), A_in r ≤ 2 * Real.pi →
      S_in ⟨r.1 + 1, hr⟩ ≤ Real.exp (-w r) * S_in r := by
    intro r hr hA_le
    set r' : Fin m := ⟨r.1 + 1, hr⟩
    have hlem := (lem_cycle_cap_isoperimetric C hseg (F.c r)).2.2 (F.Ω_in r) (F.hopen_in r)
      (fun x hx ↦ F.hunion_Ω r ▸ Or.inl hx) (F.hfr_in r) hA_le
    have hsub_fin : U_in r' ∪ (F.c r').vertexFinset ⊆ U_in r := by
      intro v hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · exact (F.hnest r hr).1 (Finset.mem_filter.mp hv1).2
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv2
        exact (F.hnest r hr).2 i
    have hSnext_le : S_in r' ≤ ∑ v ∈ U_in r, C.unitPrimalCapArea v :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_fin
        fun v _ _ ↦ (C.unitPrimalCapArea_pos v).le
    have hSin_split : S_in r =
        (∑ v ∈ U_in r, C.unitPrimalCapArea v) +
          ∑ i : Fin (F.c r).ℓ, C.unitPrimalCapArea ((F.c r).v i) := by
      dsimp [S_in]
      rw [Finset.sum_union (hdisj_Uin r), SimpleGraphCycle.vertexFinset,
        Finset.sum_image (fun a _ b _ h ↦ (F.c r).hinj h)]
    have hℓ_pos : (0 : ℝ) < ((F.c r).ℓ : ℝ) := Nat.cast_pos.mpr (by have := (F.c r).hℓ; omega)
    have hSnext_nn : 0 ≤ S_in r' :=
      Finset.sum_nonneg fun v _ ↦ (C.unitPrimalCapArea_pos v).le
    have hle_diff : S_in r' ≤ (((F.c r).ℓ : ℝ) / 4) * (S_in r - S_in r') := by
      have h1 : S_in r' ≤ (((F.c r).ℓ : ℝ) / 4) *
          ∑ i : Fin (F.c r).ℓ, C.unitPrimalCapArea ((F.c r).v i) :=
        hSnext_le.trans (hlem.1.trans hlem.2)
      have h2 : ∑ i : Fin (F.c r).ℓ, C.unitPrimalCapArea ((F.c r).v i) ≤ S_in r - S_in r' := by
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hcon := cycle_step_contraction hℓ_pos hSnext_nn hle_diff
    have hexp_eq : Real.exp (w r) = 1 + 4 / ((F.c r).ℓ : ℝ) :=
      Real.exp_log (by positivity)
    rw [← hexp_eq] at hcon
    have hpos_e := Real.exp_pos (w r)
    rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ hpos_e, mul_comm]
    exact hcon
  -- Step contraction on `S_out` when `2π < A_in r` (so `A_out r ≤ 2π`):
  have hstep_out : ∀ (r : Fin m) (hr : 0 < r.1), 2 * Real.pi < A_in r →
      S_out ⟨r.1 - 1, by omega⟩ ≤ Real.exp (-w r) * S_out r := by
    intro r hr hA_gt
    set r0 : Fin m := ⟨r.1 - 1, by omega⟩
    have hr0_succ : r0.1 + 1 < m := by dsimp [r0]; omega
    have hr_eq : (⟨r0.1 + 1, hr0_succ⟩ : Fin m) = r := Fin.ext (by dsimp [r0]; omega)
    have hAout_le : A_out r ≤ 2 * Real.pi := by linarith [hA_sum r]
    have hlem := (lem_cycle_cap_isoperimetric C hseg (F.c r)).2.2 (F.Ω_out r) (F.hopen_out r)
      (fun x hx ↦ F.hunion_Ω r ▸ Or.inr hx) (F.hfr_out r) hAout_le
    have hnest_o := F.outer_nest hseg r0 hr0_succ
    rw [hr_eq] at hnest_o
    have hsub_fin : U_out r0 ∪ (F.c r0).vertexFinset ⊆ U_out r := by
      intro v hv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · exact hnest_o.1 (Finset.mem_filter.mp hv1).2
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv2
        exact hnest_o.2 i
    have hSprev_le : S_out r0 ≤ ∑ v ∈ U_out r, C.unitPrimalCapArea v :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_fin
        fun v _ _ ↦ (C.unitPrimalCapArea_pos v).le
    have hSout_split : S_out r =
        (∑ v ∈ U_out r, C.unitPrimalCapArea v) +
          ∑ i : Fin (F.c r).ℓ, C.unitPrimalCapArea ((F.c r).v i) := by
      dsimp [S_out]
      rw [Finset.sum_union (hdisj_Uout r), SimpleGraphCycle.vertexFinset,
        Finset.sum_image (fun a _ b _ h ↦ (F.c r).hinj h)]
    have hℓ_pos : (0 : ℝ) < ((F.c r).ℓ : ℝ) := Nat.cast_pos.mpr (by have := (F.c r).hℓ; omega)
    have hSprev_nn : 0 ≤ S_out r0 :=
      Finset.sum_nonneg fun v _ ↦ (C.unitPrimalCapArea_pos v).le
    have hle_diff : S_out r0 ≤ (((F.c r).ℓ : ℝ) / 4) * (S_out r - S_out r0) := by
      have h1 : S_out r0 ≤ (((F.c r).ℓ : ℝ) / 4) *
          ∑ i : Fin (F.c r).ℓ, C.unitPrimalCapArea ((F.c r).v i) :=
        hSprev_le.trans (hlem.1.trans hlem.2)
      have h2 : ∑ i : Fin (F.c r).ℓ, C.unitPrimalCapArea ((F.c r).v i) ≤ S_out r - S_out r0 := by
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hcon := cycle_step_contraction hℓ_pos hSprev_nn hle_diff
    have hexp_eq : Real.exp (w r) = 1 + 4 / ((F.c r).ℓ : ℝ) :=
      Real.exp_log (by positivity)
    rw [← hexp_eq] at hcon
    have hpos_e := Real.exp_pos (w r)
    rw [Real.exp_neg, inv_mul_eq_div, le_div_iff₀ hpos_e, mul_comm]
    exact hcon
  -- Partition `I_mid = {1, …, m - 2}` into `I_in` (`A_in ≤ 2π`) and `I_out` (`> 2π`):
  set I_mid : Finset (Fin m) := Finset.univ.filter (fun r : Fin m ↦ 0 < r.1 ∧ r.1 + 1 < m)
  set I_in : Finset (Fin m) := I_mid.filter (fun r : Fin m ↦ A_in r ≤ 2 * Real.pi)
  set I_out : Finset (Fin m) := I_mid.filter (fun r : Fin m ↦ ¬ A_in r ≤ 2 * Real.pi)
  have hI_part : I_mid = I_in ∪ I_out ∧ Disjoint I_in I_out := by
    refine ⟨?_, Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1⟩
    ext r; simp only [I_in, I_out, Finset.mem_union, Finset.mem_filter]; tauto
  have hW_split : F.modulus = (∑ r ∈ I_in, w r) + ∑ r ∈ I_out, w r := by
    change ∑ r ∈ I_mid, w r = _
    rw [hI_part.1, Finset.sum_union hI_part.2]
  have hcard_Imid : I_mid.card = m - 2 := by
    have hbij : I_mid.card = (Finset.Ico 1 (m - 1)).card := by
      refine Finset.card_bij (fun r _ ↦ r.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
      · intro r hr
        have h1 := (Finset.mem_filter.mp hr).2
        exact Finset.mem_Ico.mpr ⟨h1.1, by omega⟩
      · intro k hk
        obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
        exact ⟨⟨k, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, rfl⟩
    rw [hbij, Nat.card_Ico]; omega
  -- Telescope on `I_in` and `I_out`:
  set W_in : ℝ := ∑ r ∈ I_in, w r
  set W_out : ℝ := ∑ r ∈ I_out, w r
  have hS_in_tel : S_in ⟨m - 1, by omega⟩ ≤ 4 * Real.pi * Real.exp (-W_in) := by
    by_cases hne : I_in.Nonempty
    · set r0 := I_in.min' hne
      have hr0_mem : r0 ∈ I_in := Finset.min'_mem I_in hne
      have hr0_mid : 0 < r0.1 ∧ r0.1 + 1 < m :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hr0_mem).1).2
      have hr0_A : A_in r0 ≤ 2 * Real.pi := (Finset.mem_filter.mp hr0_mem).2
      -- Every `r ∈ I_mid` with `r0.1 ≤ r.1` belongs to `I_in` (by monotonicity of `A_in`):
      have hIin_eq : I_in = Finset.univ.filter (fun r : Fin m ↦ r0.1 ≤ r.1 ∧ r.1 + 1 < m) := by
        ext r
        simp only [I_in, I_mid, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨_, hr2⟩, hAr⟩
          exact ⟨Finset.min'_le I_in r (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hr2⟩, hAr⟩), hr2⟩
        · rintro ⟨hr1, hr2⟩
          exact ⟨⟨by omega, hr2⟩, (hA_in_anti r0 r hr1).trans hr0_A⟩
      -- Prove by induction on `k` (`r0.1 + k ≤ m - 1`) that
      -- `S_in (r0 + k) ≤ exp(- ∑_{r0 ≤ r < r0 + k} w r) * S_in r0`:
      have hind : ∀ k : ℕ, (hk : r0.1 + k ≤ m - 1) →
          S_in ⟨r0.1 + k, by omega⟩ ≤
            Real.exp (-∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r0.1 ≤ r.1 ∧ r.1 < r0.1 + k),
              w r) * S_in r0 := by
        intro k
        induction k with
        | zero =>
          intro _
          have hemp : Finset.univ.filter (fun r : Fin m ↦ r0.1 ≤ r.1 ∧ r.1 < r0.1 + 0) = ∅ := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]; omega
          rw [hemp, Finset.sum_empty, neg_zero, Real.exp_zero, one_mul]
          have heq : (⟨r0.1 + 0, by omega⟩ : Fin m) = r0 := Fin.ext (by simp)
          rw [heq]
        | succ k ih =>
          intro hk
          set rk : Fin m := ⟨r0.1 + k, by omega⟩
          have hrk_lt : rk.1 + 1 < m := by dsimp [rk]; omega
          have hArk : A_in rk ≤ 2 * Real.pi :=
            (hA_in_anti r0 rk (by dsimp [rk]; omega)).trans hr0_A
          have hstep := hstep_in rk hrk_lt hArk
          have hfilt : Finset.univ.filter (fun r : Fin m ↦ r0.1 ≤ r.1 ∧ r.1 < r0.1 + (k + 1)) =
              insert rk (Finset.univ.filter (fun r : Fin m ↦ r0.1 ≤ r.1 ∧ r.1 < r0.1 + k)) := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
              rk]
            omega
          have hnot : rk ∉ Finset.univ.filter (fun r : Fin m ↦ r0.1 ≤ r.1 ∧ r.1 < r0.1 + k) := by
            simp [rk]
          have hsum_ins : ∑ r ∈ Finset.univ.filter
              (fun r : Fin m ↦ r0.1 ≤ r.1 ∧ r.1 < r0.1 + (k + 1)), w r =
              w rk + ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r0.1 ≤ r.1 ∧ r.1 < r0.1 + k),
                w r := by rw [hfilt, Finset.sum_insert hnot]
          have hnext_eq : (⟨r0.1 + (k + 1), by omega⟩ : Fin m) = ⟨rk.1 + 1, hrk_lt⟩ :=
            Fin.ext (by dsimp [rk]; omega)
          rw [hnext_eq, hsum_ins, neg_add, Real.exp_add, mul_assoc]
          exact hstep.trans (mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos _).le)
      have hfin := hind (m - 1 - r0.1) (by omega)
      have hidx_eq : (⟨r0.1 + (m - 1 - r0.1), by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hset_eq : Finset.univ.filter (fun r : Fin m ↦ r0.1 ≤ r.1 ∧ r.1 < r0.1 + (m - 1 - r0.1)) =
          I_in := by
        rw [hIin_eq]; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hidx_eq, hset_eq] at hfin
      have hle4pi : S_in r0 ≤ 4 * Real.pi := hS_total_le _
      exact hfin.trans (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hle4pi (Real.exp_pos _).le)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hW0 : W_in = 0 := by dsimp [W_in]; rw [hne, Finset.sum_empty]
      rw [hW0, neg_zero, Real.exp_zero, mul_one]
      exact hS_total_le _
  have hS_out_tel : S_out ⟨0, by omega⟩ ≤ 4 * Real.pi * Real.exp (-W_out) := by
    by_cases hne : I_out.Nonempty
    · set r1 := I_out.max' hne
      have hr1_mem : r1 ∈ I_out := Finset.max'_mem I_out hne
      have hr1_mid : 0 < r1.1 ∧ r1.1 + 1 < m :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hr1_mem).1).2
      have hr1_A : 2 * Real.pi < A_in r1 := lt_of_not_ge (Finset.mem_filter.mp hr1_mem).2
      have hIout_eq : I_out = Finset.univ.filter (fun r : Fin m ↦ 0 < r.1 ∧ r.1 ≤ r1.1) := by
        ext r
        simp only [I_out, I_mid, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hr1', hr2'⟩, hAr⟩
          exact ⟨hr1', Finset.le_max' I_out r (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr1', hr2'⟩, hAr⟩)⟩
        · rintro ⟨hr1', hr2'⟩
          exact ⟨⟨hr1', by omega⟩, not_le.mpr (hr1_A.trans_le (hA_in_anti r r1 hr2'))⟩
      have hind : ∀ k : ℕ, (hk : k ≤ r1.1) →
          S_out ⟨r1.1 - k, by omega⟩ ≤
            Real.exp (-∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r1.1 - k < r.1 ∧ r.1 ≤ r1.1),
              w r) * S_out r1 := by
        intro k
        induction k with
        | zero =>
          intro _
          have hemp : Finset.univ.filter (fun r : Fin m ↦ r1.1 - 0 < r.1 ∧ r.1 ≤ r1.1) = ∅ := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]; omega
          rw [hemp, Finset.sum_empty, neg_zero, Real.exp_zero, one_mul]
          have heq : (⟨r1.1 - 0, by omega⟩ : Fin m) = r1 := Fin.ext (by simp)
          rw [heq]
        | succ k ih =>
          intro hk
          set rk : Fin m := ⟨r1.1 - k, by omega⟩
          have hrk_pos : 0 < rk.1 := by dsimp [rk]; omega
          have hArk : 2 * Real.pi < A_in rk :=
            hr1_A.trans_le (hA_in_anti rk r1 (by dsimp [rk]; omega))
          have hstep := hstep_out rk hrk_pos hArk
          have hfilt : Finset.univ.filter (fun r : Fin m ↦ r1.1 - (k + 1) < r.1 ∧ r.1 ≤ r1.1) =
              insert rk (Finset.univ.filter (fun r : Fin m ↦ r1.1 - k < r.1 ∧ r.1 ≤ r1.1)) := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff,
              rk]
            omega
          have hnot : rk ∉ Finset.univ.filter (fun r : Fin m ↦ r1.1 - k < r.1 ∧ r.1 ≤ r1.1) := by
            simp [rk]
          have hsum_ins : ∑ r ∈ Finset.univ.filter
              (fun r : Fin m ↦ r1.1 - (k + 1) < r.1 ∧ r.1 ≤ r1.1), w r =
              w rk + ∑ r ∈ Finset.univ.filter (fun r : Fin m ↦ r1.1 - k < r.1 ∧ r.1 ≤ r1.1),
                w r := by rw [hfilt, Finset.sum_insert hnot]
          have hprev_eq : (⟨r1.1 - (k + 1), by omega⟩ : Fin m) = ⟨rk.1 - 1, by omega⟩ :=
            Fin.ext (by dsimp [rk]; omega)
          rw [hprev_eq, hsum_ins, neg_add, Real.exp_add, mul_assoc]
          exact hstep.trans (mul_le_mul_of_nonneg_left (ih (by omega)) (Real.exp_pos _).le)
      have hfin := hind r1.1 le_rfl
      have hidx_eq : (⟨r1.1 - r1.1, by omega⟩ : Fin m) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hset_eq : Finset.univ.filter (fun r : Fin m ↦ r1.1 - r1.1 < r.1 ∧ r.1 ≤ r1.1) =
          I_out := by
        rw [hIout_eq]; ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hidx_eq, hset_eq] at hfin
      have hle4pi : S_out r1 ≤ 4 * Real.pi := hS_total_le _
      exact hfin.trans (by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hle4pi (Real.exp_pos _).le)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hW0 : W_out = 0 := by dsimp [W_out]; rw [hne, Finset.sum_empty]
      rw [hW0, neg_zero, Real.exp_zero, mul_one]
      exact hS_total_le _
  -- Deduce `capArea(v_min) ≤ (4π / 3) * exp(-max W_in W_out)` and `t_min^2 ≤ 4 * exp(-max)`:
  obtain ⟨v_min, hv_min⟩ := C.exists_eq_canTangentMin
  have hcap_min_le : ∀ (T : Finset C.P_can.Vertex), 3 ≤ T.card →
      3 * C.unitPrimalCapArea v_min ≤ ∑ v ∈ T, C.unitPrimalCapArea v := by
    intro T hT3
    have hT_r : (3 : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.mpr hT3
    calc 3 * C.unitPrimalCapArea v_min
        ≤ (T.card : ℝ) * C.unitPrimalCapArea v_min :=
          mul_le_mul_of_nonneg_right hT_r (C.unitPrimalCapArea_pos v_min).le
      _ = ∑ _v ∈ T, C.unitPrimalCapArea v_min := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ T, C.unitPrimalCapArea v := Finset.sum_le_sum fun v _ ↦
          C.unitPrimalCapArea_mono_tangent (hv_min ▸ C.canTangentMin_le v)
  have hcap_min_ub : C.unitPrimalCapArea v_min ≤
      (4 * Real.pi / 3) * Real.exp (-max W_in W_out) := by
    rcases le_total W_out W_in with hle | hle
    · rw [max_eq_left hle]
      have hcard3 : 3 ≤ (U_in ⟨m - 1, by omega⟩ ∪ (F.c ⟨m - 1, by omega⟩).vertexFinset).card := by
        calc 3 ≤ (F.c ⟨m - 1, by omega⟩).ℓ := (F.c _).hℓ
          _ = (F.c ⟨m - 1, by omega⟩).vertexFinset.card := (F.c _).card_vertexFinset.symm
          _ ≤ (U_in ⟨m - 1, by omega⟩ ∪ (F.c ⟨m - 1, by omega⟩).vertexFinset).card :=
              Finset.card_le_card Finset.subset_union_right
      have h1 := (hcap_min_le _ hcard3).trans hS_in_tel
      linarith
    · rw [max_eq_right hle]
      have hcard3 : 3 ≤ (U_out ⟨0, by omega⟩ ∪ (F.c ⟨0, by omega⟩).vertexFinset).card := by
        calc 3 ≤ (F.c ⟨0, by omega⟩).ℓ := (F.c _).hℓ
          _ = (F.c ⟨0, by omega⟩).vertexFinset.card := (F.c _).card_vertexFinset.symm
          _ ≤ (U_out ⟨0, by omega⟩ ∪ (F.c ⟨0, by omega⟩).vertexFinset).card :=
              Finset.card_le_card Finset.subset_union_right
      have h1 := (hcap_min_le _ hcard3).trans hS_out_tel
      linarith
  have htmin_exp_ub : C.canTangentMin ^ 2 ≤ 4 * Real.exp (-max W_in W_out) := by
    have hcap_eq := C.unitPrimalCapArea_eq_tangent v_min
    have hR_pos := C.canVertexNormRatio_pos v_min
    have hR_sq : C.canVertexNormRatio v_min ^ 2 = 1 + C.canTangentLen v_min ^ 2 := by
      have := C.sq_canTangentLen v_min; linarith
    have hden_le : C.canVertexNormRatio v_min * (C.canVertexNormRatio v_min + 1) ≤ 6 :=
      tmin_cap_area_denom (C.canTangentLen_pos v_min) hR_pos hR_sq (hv_min ▸ htmin_le3)
    have hden_pos : 0 < C.canVertexNormRatio v_min * (C.canVertexNormRatio v_min + 1) := by
      positivity
    have hlb : 2 * Real.pi * C.canTangentLen v_min ^ 2 / 6 ≤ C.unitPrimalCapArea v_min := by
      rw [hcap_eq]
      exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    rw [hv_min] at hlb
    have h1 := hlb.trans hcap_min_ub
    nlinarith [Real.pi_pos]
  -- Master exponential bound using `max W_in W_out`:
  have htau_max : (3 / (7 * N_V - 8)) * Real.exp (max W_in W_out) ≤
      C.canPackingDistortion ^ 2 := by
    have htmin_pos : 0 < C.canTangentMin ^ 2 := sq_pos_of_pos C.canTangentMin_pos
    have htau_sq : C.canPackingDistortion ^ 2 = C.canTangentMax ^ 2 / C.canTangentMin ^ 2 := by
      dsimp [CanonicalMidsphere3.canPackingDistortion]; rw [div_pow]
    rw [htau_sq]
    have h1 : (12 / (7 * N_V - 8)) / (4 * Real.exp (-max W_in W_out)) ≤
        C.canTangentMax ^ 2 / C.canTangentMin ^ 2 := by
      calc (12 / (7 * N_V - 8)) / (4 * Real.exp (-max W_in W_out))
          ≤ (12 / (7 * N_V - 8)) / C.canTangentMin ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) htmin_pos htmin_exp_ub
        _ ≤ C.canTangentMax ^ 2 / C.canTangentMin ^ 2 :=
            div_le_div_of_nonneg_right htmax_lb htmin_pos.le
    have hrew : (12 / (7 * N_V - 8)) / (4 * Real.exp (-max W_in W_out)) =
        (3 / (7 * N_V - 8)) * Real.exp (max W_in W_out) := by
      rw [Real.exp_neg]
      field_simp [h7N_pos.ne', (Real.exp_pos (max W_in W_out)).ne']
      ring
    linarith
  have hhalf_le : F.modulus / 2 ≤ max W_in W_out := by
    rw [hW_split]; exact le_max_iff.mpr (by
      rcases le_total W_out W_in with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith))
  have hpart1 : (3 / (7 * N_V - 8)) * Real.exp (F.modulus / 2) ≤ C.canPackingDistortion ^ 2 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hhalf_le) (by positivity)).trans htau_max
  have hpart2 : (1 / 4 : ℝ) * F.modulus - (1 / 2 : ℝ) * Real.log ((7 * N_V - 8) / 3) ≤
      Real.log C.canPackingDistortion := by
    have hlog := Real.log_le_log (by positivity) hpart1
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, Real.log_pow,
      Nat.cast_ofNat] at hlog
    have hinv : Real.log (3 / (7 * N_V - 8)) = -Real.log ((7 * N_V - 8) / 3) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv] at hlog
    linarith
  have hpart3 : ∀ ℓ : ℕ, 3 ≤ ℓ → (∀ r : Fin m, (F.c r).ℓ ≤ ℓ) →
      (3 / (7 * N_V - 8)) * (1 + 4 / (ℓ : ℝ)) ^ ((m - 1) / 2) ≤
        C.canPackingDistortion ^ 2 := by
    intro ℓ hℓ3 hlen
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbase_pos : 0 < 1 + 4 / (ℓ : ℝ) := by positivity
    have hw_lb : ∀ r : Fin m, Real.log (1 + 4 / (ℓ : ℝ)) ≤ w r := fun r ↦ by
      refine Real.log_le_log hbase_pos ?_
      have hr_le : ((F.c r).ℓ : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr (hlen r)
      have hr_pos : (0 : ℝ) < ((F.c r).ℓ : ℝ) := Nat.cast_pos.mpr (by have := (F.c r).hℓ; omega)
      have hdiv := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4) hr_pos hr_le
      linarith
    have hcard_sum : I_in.card + I_out.card = m - 2 := by
      rw [← Finset.card_union_of_disjoint hI_part.2, ← hI_part.1, hcard_Imid]
    have hmax_card : (m - 1) / 2 ≤ max I_in.card I_out.card := by omega
    have hW_lb : (((m - 1) / 2 : ℕ) : ℝ) * Real.log (1 + 4 / (ℓ : ℝ)) ≤ max W_in W_out := by
      have hWin_lb : (I_in.card : ℝ) * Real.log (1 + 4 / (ℓ : ℝ)) ≤ W_in := by
        calc (I_in.card : ℝ) * Real.log (1 + 4 / (ℓ : ℝ))
            = ∑ _r ∈ I_in, Real.log (1 + 4 / (ℓ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ r ∈ I_in, w r := Finset.sum_le_sum fun r _ ↦ hw_lb r
      have hWout_lb : (I_out.card : ℝ) * Real.log (1 + 4 / (ℓ : ℝ)) ≤ W_out := by
        calc (I_out.card : ℝ) * Real.log (1 + 4 / (ℓ : ℝ))
            = ∑ _r ∈ I_out, Real.log (1 + 4 / (ℓ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ r ∈ I_out, w r := Finset.sum_le_sum fun r _ ↦ hw_lb r
      have hlog_nn : 0 ≤ Real.log (1 + 4 / (ℓ : ℝ)) := by
        have h4 : 0 < 4 / (ℓ : ℝ) := by positivity
        exact Real.log_nonneg (by linarith)
      rcases le_total I_out.card I_in.card with hle | hle
      · rw [max_eq_left hle] at hmax_card
        exact ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmax_card) hlog_nn).trans
          hWin_lb).trans (le_max_left _ _)
      · rw [max_eq_right hle] at hmax_card
        exact ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmax_card) hlog_nn).trans
          hWout_lb).trans (le_max_right _ _)
    have hexp_pow : (1 + 4 / (ℓ : ℝ)) ^ ((m - 1) / 2) =
        Real.exp ((((m - 1) / 2 : ℕ) : ℝ) * Real.log (1 + 4 / (ℓ : ℝ))) := by
      rw [← Real.log_pow, Real.exp_log (pow_pos hbase_pos _)]
    rw [hexp_pow]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hW_lb) (by positivity)).trans htau_max
  exact ⟨hpart1, hpart2, hpart3⟩

-- tier: T1
/-- A 3-connected polytope 1-skeleton is connected (`SimpleGraph.Connected`). -/
theorem oneSkeleton_connected (P : ConvexPolytope 3) : P.oneSkeleton.Connected := by
  have h3 := P.oneSkeleton_isThreeConnected
  have hind := h3.2 ∅ (by simp)
  refine ⟨fun u v ↦ ?_⟩
  have hreach := hind.preconnected ⟨u, by simp⟩ ⟨v, by simp⟩
  obtain ⟨p⟩ := hreach
  exact ⟨p.map (SimpleGraph.Embedding.induce _).toHom⟩

-- tier: T1
/-- Graph isomorphism preserves `combDiam`. -/
theorem combDiam_eq_of_iso {P Q : ConvexPolytope 3} (e : P.oneSkeleton ≃g Q.oneSkeleton) :
    P.combDiam = Q.combDiam := by
  have hconnP := oneSkeleton_connected P
  have hconnQ := oneSkeleton_connected Q
  have hed_P : P.oneSkeleton.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hconnP
  have hed_Q : Q.oneSkeleton.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hconnQ
  have hdist_eq : ∀ u v : P.Vertex, P.oneSkeleton.dist u v = Q.oneSkeleton.dist (e u) (e v) := by
    intro u v
    apply le_antisymm
    · obtain ⟨p, hp⟩ := hconnQ.exists_walk_length_eq_dist (e u) (e v)
      have hlen : (p.map e.symm.toHom).length = Q.oneSkeleton.dist (e u) (e v) := by
        rw [SimpleGraph.Walk.length_map, hp]
      have hwalk := (SimpleGraph.dist_le (p.map e.symm.toHom)).trans_eq hlen
      change P.oneSkeleton.dist (e.symm (e u)) (e.symm (e v)) ≤ _ at hwalk
      rwa [e.symm_apply_apply, e.symm_apply_apply] at hwalk
    · obtain ⟨p, hp⟩ := hconnP.exists_walk_length_eq_dist u v
      exact (SimpleGraph.dist_le (p.map e.toHom)).trans_eq
        (by rw [SimpleGraph.Walk.length_map, hp])
  apply le_antisymm
  · rw [ConvexPolytope.combDiam, SimpleGraph.diam]
    refine ENat.toNat_le_of_le_natCast ?_
    rw [SimpleGraph.ediam_le_iff]
    intro u v
    have hd : P.oneSkeleton.dist u v ≤ Q.combDiam := by
      rw [hdist_eq u v]
      exact SimpleGraph.dist_le_diam hed_Q
    have hreach : P.oneSkeleton.Reachable u v := hconnP u v
    rw [← hreach.coe_dist_eq_edist]
    exact_mod_cast hd
  · rw [ConvexPolytope.combDiam, SimpleGraph.diam]
    refine ENat.toNat_le_of_le_natCast ?_
    rw [SimpleGraph.ediam_le_iff]
    intro u v
    have hd : Q.oneSkeleton.dist u v ≤ P.combDiam := by
      have h1 := hdist_eq (e.symm u) (e.symm v)
      simp only [e.apply_symm_apply] at h1
      rw [← h1]
      exact SimpleGraph.dist_le_diam hed_P
    have hreach : Q.oneSkeleton.Reachable u v := hconnQ u v
    rw [← hreach.coe_dist_eq_edist]
    exact_mod_cast hd

-- tier: T2
/-- **Main Theorem B (`thm:combinatorial-log-tau`, *Alexandrov & Spectral Polytopes (2026)*)**:
two-sided combinatorial theory of $\log\tau(G)$ on planar $3$-connected triangulations:
1. **Unconditional lower bounds (NO degree hypothesis)**:
   `log τ(G) ≥ (1 / 4) * M_nest(G) - (1 / 2) * log ((7 N_V - 8) / 3)` (`eq:log-tau-modulus-lb`),
   and whenever `3 ≤ ν_ℓ(G)` (`3 ≤ ℓ`),
   `τ(G)^2 ≥ (3 / (7 N_V - 8)) * (1 + 4 / ℓ) ^ ⌊(ν_ℓ(G) - 1) / 2⌋` (`eq:log-tau-depth-lb`).
2. **Unconditional bounded-degree upper bound (NO `R₀` hypothesis)** plus tighter-`R₀` variant:
   whenever `3 ≤ δ₀` and `δ_max ≤ δ₀`,
   `log τ(G) ≤ d_G(v_min, v_max) * log κ_ring(δ₀) ≤ Δ(G) * log κ_ring(δ₀)`
   (`eq:log-tau-diameter-ub`). -/
theorem thm_combinatorial_log_tau {P : ConvexPolytope 3}
    (C : CanonicalMidsphere3 P) (hseg : C.HasEdgeSegmentTangency)
    (hSimp : IsSimplicialPolytope C.P_can) :
    let N_V := (Fintype.card P.Vertex : ℝ)
    let τ := C.canPackingDistortion
    -- Part (1): Unconditional combinatorial lower bounds (NO degree hypothesis)
    (0 ≤ nestedCycleConformalModulus C ∧
      (1 / 4 : ℝ) * nestedCycleConformalModulus C - (1 / 2 : ℝ) * Real.log ((7 * N_V - 8) / 3) ≤
        Real.log τ ∧
      (∀ ℓ : ℕ, 3 ≤ ℓ → 3 ≤ cycleNestingDepth C ℓ →
        (3 / (7 * N_V - 8)) * (1 + 4 / (ℓ : ℝ)) ^ ((cycleNestingDepth C ℓ - 1) / 2) ≤ τ ^ 2)) ∧
    -- Part (2): Unconditional bounded-degree diameter upper bound (`eq:log-tau-diameter-ub`)
    -- plus tighter-`R₀` variant
    ((∀ {δ₀ : ℕ}, 3 ≤ δ₀ → C.P_can.oneSkeleton.maxDegree ≤ δ₀ →
        ∃ v_min v_max : C.P_can.Vertex,
          C.canTangentLen v_min = C.canTangentMin ∧
          C.canTangentLen v_max = C.canTangentMax ∧
          Real.log τ ≤
            (C.P_can.oneSkeleton.dist v_min v_max : ℝ) * Real.log (kappaRingUncond δ₀) ∧
          (C.P_can.oneSkeleton.dist v_min v_max : ℝ) * Real.log (kappaRingUncond δ₀) ≤
            (C.P_can.combDiam : ℝ) * Real.log (kappaRingUncond δ₀) ∧
          (C.P_can.combDiam : ℝ) = (P.combDiam : ℝ)) ∧
      (∀ {δ₀ : ℕ} {R₀ : ℝ}, 3 ≤ δ₀ → C.P_can.oneSkeleton.maxDegree ≤ δ₀ →
        C.canCircumradius ≤ R₀ →
        Real.log τ ≤ (C.P_can.combDiam : ℝ) * Real.log (kappaRingExplicit δ₀ R₀))) := by
  dsimp only
  set N_V := (Fintype.card P.Vertex : ℝ)
  set τ := C.canPackingDistortion
  have hmainA := thm_canonical_midsphere_ring_circumradius C hseg
  have hN4 : 4 ≤ N_V := hmainA.1.2.2.2.2.1
  have h7N_gt3 : 3 < 7 * N_V - 8 := by linarith
  -- Part (1):
  set S_mod := {W : ℝ | ∃ (m : ℕ) (F : IsNestedCycleFamily C m), W = F.modulus}
  have hM_nn : 0 ≤ nestedCycleConformalModulus C := by
    change 0 ≤ sSup S_mod
    by_cases hne : S_mod.Nonempty
    · obtain ⟨W, ⟨m, F, rfl⟩⟩ := hne
      have hF_nn : 0 ≤ F.modulus := Finset.sum_nonneg fun r _ ↦ by
        have hℓ_pos : (0 : ℝ) < ((F.c r).ℓ : ℝ) :=
          Nat.cast_pos.mpr (by have := (F.c r).hℓ; omega)
        have h4 : 0 < 4 / ((F.c r).ℓ : ℝ) := by positivity
        exact Real.log_nonneg (by linarith)
      exact hF_nn.trans (le_csSup (nestedCycleModulusSet_bddAbove C) ⟨m, F, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
  have hmod_lb : (1 / 4 : ℝ) * nestedCycleConformalModulus C -
      (1 / 2 : ℝ) * Real.log ((7 * N_V - 8) / 3) ≤ Real.log τ := by
    by_cases hne : S_mod.Nonempty
    · have hsup : nestedCycleConformalModulus C ≤
          4 * Real.log τ + 2 * Real.log ((7 * N_V - 8) / 3) := by
        refine csSup_le hne ?_
        rintro W ⟨m, F, rfl⟩
        have hF := (F.tau_sq_bounds C hseg hSimp).2.1
        linarith
      linarith
    · have hM0 : nestedCycleConformalModulus C = 0 := by
        change sSup S_mod = 0
        rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
      rw [hM0, mul_zero, zero_sub]
      have hlog_pos : 0 < Real.log ((7 * N_V - 8) / 3) :=
        Real.log_pos (by rw [one_lt_div (by norm_num : (0 : ℝ) < 3)]; linarith)
      have hlog_tau_nn : 0 ≤ Real.log τ := Real.log_nonneg C.one_le_canPackingDistortion
      linarith
  have hdepth_lb : ∀ ℓ : ℕ, 3 ≤ ℓ → 3 ≤ cycleNestingDepth C ℓ →
      (3 / (7 * N_V - 8)) * (1 + 4 / (ℓ : ℝ)) ^ ((cycleNestingDepth C ℓ - 1) / 2) ≤ τ ^ 2 := by
    intro ℓ hℓ3 hν3
    set S_d := {m : ℕ | ∃ F : IsNestedCycleFamily C m, ∀ r : Fin m, (F.c r).ℓ ≤ ℓ}
    have hne : S_d.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have h0 : cycleNestingDepth C ℓ = 0 := by
        change sSup S_d = 0; rw [hemp, csSup_empty]; rfl
      omega
    have hmem : cycleNestingDepth C ℓ ∈ S_d :=
      Nat.sSup_mem hne (cycleNestingDepthSet_bddAbove C ℓ)
    obtain ⟨F, hFlen⟩ := hmem
    exact (F.tau_sq_bounds C hseg hSimp).2.2 ℓ hℓ3 hFlen
  -- Part (2): Shortest-walk telescoping helper for ANY edgewise ratio bound `κ ≥ 1`:
  have hwalk_tel : ∀ (κ : ℝ), 1 ≤ κ →
      (∀ ⦃u v : C.P_can.Vertex⦄, C.P_can.oneSkeleton.Adj u v →
        C.canTangentLen u / C.canTangentLen v ≤ κ) →
      ∀ (u v : C.P_can.Vertex) (p : C.P_can.oneSkeleton.Walk u v),
        C.canTangentLen v ≤ κ ^ p.length * C.canTangentLen u := by
    intro κ hκ1 hratio u v p
    induction p with
    | nil => simp
    | @cons a b c hadj p_rest ih =>
      have hstep : C.canTangentLen b ≤ κ * C.canTangentLen a :=
        (div_le_iff₀ (C.canTangentLen_pos a)).mp (hratio hadj.symm)
      rw [SimpleGraph.Walk.length_cons, pow_succ]
      calc C.canTangentLen c
          ≤ κ ^ p_rest.length * C.canTangentLen b := ih
        _ ≤ κ ^ p_rest.length * (κ * C.canTangentLen a) :=
            mul_le_mul_of_nonneg_left hstep (pow_nonneg (by linarith) _)
        _ = κ ^ p_rest.length * κ * C.canTangentLen a := by ring
  have hlog_ub_of_ring : ∀ (κ : ℝ), 1 ≤ κ →
      (∀ ⦃u v : C.P_can.Vertex⦄, C.P_can.oneSkeleton.Adj u v →
        C.canTangentLen u / C.canTangentLen v ≤ κ) →
      ∃ v_min v_max : C.P_can.Vertex,
        C.canTangentLen v_min = C.canTangentMin ∧
        C.canTangentLen v_max = C.canTangentMax ∧
        Real.log τ ≤ (C.P_can.oneSkeleton.dist v_min v_max : ℝ) * Real.log κ ∧
        (C.P_can.oneSkeleton.dist v_min v_max : ℝ) * Real.log κ ≤
          (C.P_can.combDiam : ℝ) * Real.log κ := by
    intro κ hκ1 hratio
    obtain ⟨v_min, hv_min⟩ := C.exists_eq_canTangentMin
    obtain ⟨v_max, hv_max⟩ := C.exists_eq_canTangentMax
    have hconn := oneSkeleton_connected C.P_can
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v_min v_max
    have htel := hwalk_tel κ hκ1 hratio v_min v_max p
    rw [hv_min, hv_max, hp] at htel
    have htau_le : τ ≤ κ ^ C.P_can.oneSkeleton.dist v_min v_max := by
      dsimp [τ, CanonicalMidsphere3.canPackingDistortion]
      exact (div_le_iff₀ C.canTangentMin_pos).mpr htel
    have hlog1 : Real.log τ ≤ (C.P_can.oneSkeleton.dist v_min v_max : ℝ) * Real.log κ := by
      have h := Real.log_le_log C.canPackingDistortion_pos htau_le
      rwa [Real.log_pow] at h
    have hed : C.P_can.oneSkeleton.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hconn
    have hdist_le : C.P_can.oneSkeleton.dist v_min v_max ≤ C.P_can.combDiam :=
      SimpleGraph.dist_le_diam hed
    have hlog2 : (C.P_can.oneSkeleton.dist v_min v_max : ℝ) * Real.log κ ≤
        (C.P_can.combDiam : ℝ) * Real.log κ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdist_le) (Real.log_nonneg hκ1)
    exact ⟨v_min, v_max, hv_min, hv_max, hlog1, hlog2⟩
  have hdiam_eq : (C.P_can.combDiam : ℝ) = (P.combDiam : ℝ) := by
    exact_mod_cast (combDiam_eq_of_iso C.iso.symm).symm
  refine ⟨⟨hM_nn, hmod_lb, hdepth_lb⟩, ?_, ?_⟩
  · intro δ₀ hδ₀ hdeg
    have hconst := ring_circumradius_constants_pos hδ₀
    have hRmax_pos : 0 < rMaxBoundedDegree δ₀ := by linarith [hconst.2.2.2.2.2.1]
    have hxlt1 : xMinExplicit δ₀ (rMaxBoundedDegree δ₀) < 1 :=
      xMinExplicit_lt_one hδ₀ hRmax_pos
    have hxpos : 0 < xMinExplicit δ₀ (rMaxBoundedDegree δ₀) :=
      xMinExplicit_pos hδ₀ hRmax_pos
    have hκ1 : 1 ≤ kappaRingUncond δ₀ := by
      dsimp [kappaRingUncond, kappaRingExplicit]
      rw [one_le_div hxpos]; linarith [hconst.2.2.2.2.2.1]
    have hring := (hmainA.2.2 hSimp hδ₀ hdeg).2
    obtain ⟨v_min, v_max, h1, h2, h3, h4⟩ := hlog_ub_of_ring (kappaRingUncond δ₀) hκ1 hring
    exact ⟨v_min, v_max, h1, h2, h3, h4, hdiam_eq⟩
  · intro δ₀ R₀ hδ₀ hdeg hR_le
    have hR_gt1 : 1 < R₀ := by
      have h1 : 1 < C.canCircumradius ^ 2 := by
        rw [C.canCircumradius_sq_eq]; nlinarith [C.canTangentMax_pos]
      have h2 : 1 < C.canCircumradius := by nlinarith [C.canCircumradius_pos]
      exact h2.trans_le hR_le
    have hR_pos : 0 < R₀ := zero_lt_one.trans hR_gt1
    have hxlt1 : xMinExplicit δ₀ R₀ < 1 := xMinExplicit_lt_one hδ₀ hR_pos
    have hxpos : 0 < xMinExplicit δ₀ R₀ := xMinExplicit_pos hδ₀ hR_pos
    have hκ1 : 1 ≤ kappaRingExplicit δ₀ R₀ := by
      dsimp [kappaRingExplicit]
      rw [one_le_div hxpos]; linarith
    have hring := hmainA.2.1 hSimp hδ₀ hdeg hR_le
    obtain ⟨_, _, _, _, h3, h4⟩ := hlog_ub_of_ring (kappaRingExplicit δ₀ R₀) hκ1 hring
    exact h3.trans h4

/-! ### 3. Linear-in-`κ` Stiffness, Conformal Poincaré & Main Theorem C -/

/-- The canonical conformal probability measure $\mu_{\mathrm{conf}}(\{v\}) := t_v^2 / \sum_w t_w^2$
(Section 4.2). -/
abbrev conformalProbMeasure {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P) :
    C.P_can.Vertex → ℝ :=
  C.canConformalWeight

/-- Explicit conformal Poincaré constant
$c_{\mathrm{conf}}(\delta_0, R_0) := 9 / (2 (3 + 2 \delta_0) R_0^2 \kappa(\delta_0, R_0)^{5/2})$
(`eq:canonical-conformal-poincare`). -/
def cConfExplicit (δ₀ : ℕ) (R₀ : ℝ) : ℝ :=
  9 / (2 * (3 + 2 * (δ₀ : ℝ)) * R₀ ^ 2 * (kappaRingExplicit δ₀ R₀) ^ (5 / 2 : ℝ))

/-- Alias matching the master table identifier `conformalPoincareConst`. -/
abbrev conformalPoincareConst (δ₀ : ℕ) (R₀ : ℝ) : ℝ :=
  cConfExplicit δ₀ R₀

/-- Unconditional bounded-degree conformal Poincaré constant
$c_{\mathrm{conf}}(\delta_0) := c_{\mathrm{conf}}(\delta_0, R_{\max}(\delta_0))$. -/
def cConfUncond (δ₀ : ℕ) : ℝ :=
  cConfExplicit δ₀ (rMaxBoundedDegree δ₀)

-- tier: T1
theorem cConfExplicit_pos {δ₀ : ℕ} (hδ₀ : 3 ≤ δ₀) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    0 < cConfExplicit δ₀ R₀ := by
  unfold cConfExplicit
  have hκ : 0 < kappaRingExplicit δ₀ R₀ := kappaRingExplicit_pos hδ₀ hR₀
  have hrp : 0 < (kappaRingExplicit δ₀ R₀) ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hκ _
  positivity

-- tier: T1
theorem cConfUncond_pos {δ₀ : ℕ} (hδ₀ : 3 ≤ δ₀) :
    0 < cConfUncond δ₀ := by
  have hconst := ring_circumradius_constants_pos hδ₀
  exact cConfExplicit_pos hδ₀ (by linarith [hconst.2.2.2.2.2.1])

-- tier: T1
/-- Sharp **linear-in-`κ`** facet stiffness bracket (`eq:ring-conductance-identity`):
for any edgewise tangent-ratio bound `κ ≥ 1` on a simplicial canonical realization,
every triangular facet `σ` satisfies `√3 ≤ S_σ ≤ (√3 / 2) (κ + κ⁻¹) ≤ √3 * κ`. -/
theorem ring_cell_stiffness_linear {P : ConvexPolytope 3}
    (C : CanonicalMidsphere3 P) (hseg : C.HasEdgeSegmentTangency)
    (hSimp : IsSimplicialPolytope C.P_can) {κ : ℝ} (hκ1 : 1 ≤ κ)
    (hring : ∀ ⦃u v : C.P_can.Vertex⦄, C.P_can.oneSkeleton.Adj u v →
      C.canTangentLen u / C.canTangentLen v ≤ κ)
    (T : PullingTriangulation C.P_can) (c : T.Cell) :
    let t₀ := C.canTangentLen (T.cellVertex c 0)
    let t₁ := C.canTangentLen (T.cellVertex c 1)
    let t₂ := C.canTangentLen (T.cellVertex c 2)
    let S_c := simplexVolume (T.simplex c) *
      ∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2
    S_c = ((t₀ + t₁) ^ 2 + (t₁ + t₂) ^ 2 + (t₂ + t₀) ^ 2) /
        (4 * Real.sqrt ((t₀ + t₁ + t₂) * t₀ * t₁ * t₂)) ∧
    Real.sqrt 3 ≤ S_c ∧
    S_c ≤ (Real.sqrt 3 / 2) * (κ + κ⁻¹) ∧
    (Real.sqrt 3 / 2) * (κ + κ⁻¹) ≤ Real.sqrt 3 * κ := by
  dsimp only
  set t₀ := C.canTangentLen (T.cellVertex c 0)
  set t₁ := C.canTangentLen (T.cellVertex c 1)
  set t₂ := C.canTangentLen (T.cellVertex c 2)
  set S_c := simplexVolume (T.simplex c) * ∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2
  have ht₀ : 0 < t₀ := C.canTangentLen_pos _
  have ht₁ : 0 < t₁ := C.canTangentLen_pos _
  have ht₂ : 0 < t₂ := C.canTangentLen_pos _
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ1
  -- Exact facet stiffness identity via `thm_spherical_ring_lemma`:
  have hδ3 : 3 ≤ max 3 C.P_can.oneSkeleton.maxDegree := le_max_left _ _
  have hdeg_le : C.P_can.oneSkeleton.maxDegree ≤ max 3 C.P_can.oneSkeleton.maxDegree :=
    le_max_right _ _
  have hR_gt1 : 1 < C.canCircumradius + 1 := by linarith [C.canCircumradius_pos]
  have hid : S_c = ((t₀ + t₁) ^ 2 + (t₁ + t₂) ^ 2 + (t₂ + t₀) ^ 2) /
      (4 * Real.sqrt ((t₀ + t₁ + t₂) * t₀ * t₁ * t₂)) :=
    ((thm_spherical_ring_lemma C hseg hSimp hδ3 hdeg_le hR_gt1 (by linarith)).2.2.1 T c).1
  -- Lower bound `√3 ≤ S_c` via our Tier-`T0` Weitzenböck lemma `ring_weitzenboeck_tangent_sq`:
  have hlb : Real.sqrt 3 ≤ S_c := by
    rw [hid]
    have hrad : 0 < Real.sqrt ((t₀ + t₁ + t₂) * t₀ * t₁ * t₂) := Real.sqrt_pos.mpr (by positivity)
    rw [le_div_iff₀ (by positivity)]
    have hsq_le : (Real.sqrt 3 * (4 * Real.sqrt ((t₀ + t₁ + t₂) * t₀ * t₁ * t₂))) ^ 2 ≤
        ((t₀ + t₁) ^ 2 + (t₁ + t₂) ^ 2 + (t₂ + t₀) ^ 2) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        Real.sq_sqrt (by positivity)]
      have hw := ring_weitzenboeck_tangent_sq ht₀ ht₁ ht₂
      linarith
    exact le_of_sq_le_sq hsq_le (by positivity)
  -- Sharp linear upper bound `S_c ≤ (√3 / 2) * (κ + κ⁻¹)` via `v7_stiffness_poly_pos`:
  have hadj_c : ∀ i j : Fin 3, i ≠ j →
      C.P_can.oneSkeleton.Adj (T.cellVertex c i) (T.cellVertex c j) := fun i j hij ↦
    hSimp.adj_of_mem_facet (T.cellVertex_mem_facet c i) (T.cellVertex_mem_facet c j)
      ((T.cellVertex_injective c).ne hij)
  have hpair_le : ∀ i j : Fin 3, C.canTangentLen (T.cellVertex c i) ≤
      κ * C.canTangentLen (T.cellVertex c j) := by
    intro i j
    rcases eq_or_ne i j with rfl | hij
    · nlinarith [C.canTangentLen_pos (T.cellVertex c i)]
    · exact (div_le_iff₀ (C.canTangentLen_pos _)).mp (hring (hadj_c i j hij))
  have hsorted : ∀ {x y z : ℝ}, 0 < x → x ≤ y → y ≤ z → z ≤ κ * x →
      ((x + y) ^ 2 + (y + z) ^ 2 + (z + x) ^ 2) / (4 * Real.sqrt ((x + y + z) * x * y * z)) ≤
        (Real.sqrt 3 / 2) * (κ + κ⁻¹) := by
    intro x y z hx hxy hyz hzx
    have hy : 0 < y := hx.trans_le hxy
    have hz : 0 < z := hy.trans_le hyz
    set r := z / x
    have hr1 : 1 ≤ r := (one_le_div hx).mpr (hxy.trans hyz)
    have hr_le : r ≤ κ := (div_le_iff₀ hx).mpr hzx
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    set a := y / x - 1
    set b := z / x - y / x
    have ha : 0 ≤ a := sub_nonneg.mpr ((one_le_div hx).mpr hxy)
    have hb : 0 ≤ b := sub_nonneg.mpr (div_le_div_of_nonneg_right hyz hx.le)
    have hpoly := v7_stiffness_poly_pos ha hb
    have h1a : 1 + a = y / x := by dsimp [a]; ring
    have h1ab : 1 + a + b = r := by dsimp [a, b, r]; ring
    rw [h1ab, h1a] at hpoly
    have hstep1 : ((x + y) ^ 2 + (y + z) ^ 2 + (z + x) ^ 2) /
        (4 * Real.sqrt ((x + y + z) * x * y * z)) ≤ (Real.sqrt 3 / 2) * (r + r⁻¹) := by
      have hrad : 0 < Real.sqrt ((x + y + z) * x * y * z) := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have hsq : (((x + y) ^ 2 + (y + z) ^ 2 + (z + x) ^ 2)) ^ 2 ≤
          ((Real.sqrt 3 / 2) * (r + r⁻¹) * (4 * Real.sqrt ((x + y + z) * x * y * z))) ^ 2 := by
        rw [mul_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
          Real.sq_sqrt (by positivity)]
        have hx4_pos : 0 < x ^ 4 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hpoly hx4_pos.le
        have hL_eq : x ^ 4 * (((1 + y / x) ^ 2 + (y / x + r) ^ 2 + (r + 1) ^ 2) ^ 2 * r ^ 2) =
            r ^ 2 * ((x + y) ^ 2 + (y + z) ^ 2 + (z + x) ^ 2) ^ 2 := by
          dsimp [r]; field_simp [hx.ne']
        have hR_eq : x ^ 4 * (12 * (1 + y / x + r) * (y / x) * r * (r ^ 2 + 1) ^ 2) =
            r ^ 2 * (3 / 2 ^ 2 * (r + r⁻¹) ^ 2 * (4 ^ 2 * ((x + y + z) * x * y * z))) := by
          dsimp [r]; field_simp [hx.ne', hz.ne']; ring
        rw [hL_eq, hR_eq] at hmul
        exact le_of_mul_le_mul_left hmul (sq_pos_of_pos hr_pos)
      exact le_of_sq_le_sq hsq (by positivity)
    have hmon : r + r⁻¹ ≤ κ + κ⁻¹ := by
      have hdiff : (κ + κ⁻¹) - (r + r⁻¹) = (κ - r) * (κ * r - 1) / (κ * r) := by
        field_simp [hκ_pos.ne', hr_pos.ne']; ring
      have hkr : 1 ≤ κ * r := by nlinarith
      have hnn : 0 ≤ (κ - r) * (κ * r - 1) / (κ * r) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hr_le) (sub_nonneg.mpr hkr))
          (mul_pos hκ_pos hr_pos).le
      linarith
    exact hstep1.trans (mul_le_mul_of_nonneg_left hmon (by positivity))
  have hub1 : S_c ≤ (Real.sqrt 3 / 2) * (κ + κ⁻¹) := by
    rw [hid]
    have h01 := hpair_le 0 1; have h10 := hpair_le 1 0
    have h02 := hpair_le 0 2; have h20 := hpair_le 2 0
    have h12 := hpair_le 1 2; have h21 := hpair_le 2 1
    have hperm_eq : ∀ {a b c a' b' c' : ℝ},
        (a + b) ^ 2 + (b + c) ^ 2 + (c + a) ^ 2 =
          (a' + b') ^ 2 + (b' + c') ^ 2 + (c' + a') ^ 2 →
        (a + b + c) * a * b * c = (a' + b' + c') * a' * b' * c' →
        ((a + b) ^ 2 + (b + c) ^ 2 + (c + a) ^ 2) / (4 * Real.sqrt ((a + b + c) * a * b * c)) =
        ((a' + b') ^ 2 + (b' + c') ^ 2 + (c' + a') ^ 2) /
          (4 * Real.sqrt ((a' + b' + c') * a' * b' * c')) := by
      intro a b c a' b' c' h1 h2; rw [h1, h2]
    rcases le_total t₀ t₁ with hle01 | hle10
    · rcases le_total t₁ t₂ with hle12 | hle21
      · exact hsorted ht₀ hle01 hle12 h20
      · rcases le_total t₀ t₂ with hle02 | hle20
        · exact (hperm_eq (a := t₀) (b := t₁) (c := t₂) (a' := t₀) (b' := t₂) (c' := t₁)
            (by ring) (by ring)).trans_le (hsorted ht₀ hle02 hle21 h10)
        · exact (hperm_eq (a := t₀) (b := t₁) (c := t₂) (a' := t₂) (b' := t₀) (c' := t₁)
            (by ring) (by ring)).trans_le (hsorted ht₂ hle20 hle01 h12)
    · rcases le_total t₀ t₂ with hle02 | hle20
      · exact (hperm_eq (a := t₀) (b := t₁) (c := t₂) (a' := t₁) (b' := t₀) (c' := t₂)
          (by ring) (by ring)).trans_le (hsorted ht₁ hle10 hle02 h21)
      · rcases le_total t₁ t₂ with hle12 | hle21
        · exact (hperm_eq (a := t₀) (b := t₁) (c := t₂) (a' := t₁) (b' := t₂) (c' := t₀)
            (by ring) (by ring)).trans_le (hsorted ht₁ hle12 hle20 h01)
        · exact (hperm_eq (a := t₀) (b := t₁) (c := t₂) (a' := t₂) (b' := t₁) (c' := t₀)
            (by ring) (by ring)).trans_le (hsorted ht₂ hle21 hle10 h02)
  have hub2 : (Real.sqrt 3 / 2) * (κ + κ⁻¹) ≤ Real.sqrt 3 * κ := by
    have hinv_le : κ⁻¹ ≤ κ := by
      rw [inv_le_comm₀ hκ_pos hκ_pos]; exact (inv_le_one_of_one_le₀ hκ1).trans hκ1
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  exact ⟨hid, hlb, hub1, hub2⟩

-- tier: T2
/-- Sharp **linear-in-`κ`** edge conductance bracket (`eq:ring-conductance-identity`):
`2 / √3 ≤ A_can * c_{uv}^{can} ≤ (2 / √3) * κ` for both `routedConductance` and
`orbitAvgConductance`. -/
theorem ring_conductance_linear {P : ConvexPolytope 3}
    (C : CanonicalMidsphere3 P) (hseg : C.HasEdgeSegmentTangency)
    (hSimp : IsSimplicialPolytope C.P_can) {κ : ℝ} (hκ1 : 1 ≤ κ)
    (hring : ∀ ⦃u v : C.P_can.Vertex⦄, C.P_can.oneSkeleton.Adj u v →
      C.canTangentLen u / C.canTangentLen v ≤ κ)
    (T : PullingTriangulation C.P_can) ⦃u v : C.P_can.Vertex⦄
    (hadj : C.P_can.oneSkeleton.Adj u v) :
    2 / Real.sqrt 3 ≤ (boundaryArea C.P_can).toReal * routedConductance C.P_can T u v ∧
    (boundaryArea C.P_can).toReal * routedConductance C.P_can T u v ≤ (2 / Real.sqrt 3) * κ ∧
    2 / Real.sqrt 3 ≤ (boundaryArea C.P_can).toReal * orbitAvgConductance C.P_can T u v ∧
    (boundaryArea C.P_can).toReal * orbitAvgConductance C.P_can T u v ≤ (2 / Real.sqrt 3) * κ := by
  have hA_pos : 0 < (boundaryArea C.P_can).toReal := T.boundaryArea_toReal_pos
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hrouted : ∀ ⦃a b : C.P_can.Vertex⦄, C.P_can.oneSkeleton.Adj a b →
      2 / Real.sqrt 3 ≤ (boundaryArea C.P_can).toReal * routedConductance C.P_can T a b ∧
      (boundaryArea C.P_can).toReal * routedConductance C.P_can T a b ≤ (2 / Real.sqrt 3) * κ := by
    intro a b hadj_ab
    let S_cell : Finset T.Cell :=
      Finset.univ.filter fun c : T.Cell ↦
        a ∈ (T.cellFacet c).vertices ∧ b ∈ (T.cellFacet c).vertices
    have hScell_card : S_cell.card = 2 := by
      set S_fac := C.P_can.facets.filter (fun F : C.P_can.Facet ↦ a ∈ F.vertices ∧ b ∈ F.vertices)
      have hcard_fac : S_fac.card = 2 := dim3_edge_incident_facets_card C.P_can hadj_ab
      have hbij : S_cell.card = S_fac.card := by
        apply Finset.card_bij (fun c _ ↦ T.cellFacet c)
        · intro c hc
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hc).2⟩
        · intro c₁ _ c₂ _ hF
          have h1 := T.simplicial_card_cell_per_facet hSimp (T.cellFacet c₂)
          exact Finset.card_le_one.mp h1.le c₁
            (Finset.mem_filter.mpr ⟨Finset.mem_univ c₁, hF⟩)
            c₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ c₂, rfl⟩)
        · intro F hF
          have h1 := T.simplicial_card_cell_per_facet hSimp F
          obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega :
            0 < (Finset.univ.filter (fun c : T.Cell ↦ T.cellFacet c = F)).card)
          have hcF : T.cellFacet c = F := (Finset.mem_filter.mp hc).2
          exact ⟨c, Finset.mem_filter.mpr
            ⟨Finset.mem_univ c, hcF ▸ (Finset.mem_filter.mp hF).2⟩, hcF⟩
      exact hbij.trans hcard_fac
    have hcell_verts_eq : ∀ c : T.Cell,
        Finset.univ.image (T.cellVertex c) = (T.cellFacet c).vertices := fun c ↦ by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
        exact T.cellVertex_mem_facet c i
      · rw [hSimp.facet_card_eq (T.cellFacet c),
          Finset.card_image_of_injective Finset.univ (T.cellVertex_injective c),
          Finset.card_univ, Fintype.card_fin]
    have hrouted_eq : (boundaryArea C.P_can).toReal * routedConductance C.P_can T a b =
        ∑ c ∈ S_cell, (1 / 3 : ℝ) *
          (simplexVolume (T.simplex c) * ∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2) := by
      simp only [routedConductance, hadj_ab, ↓reduceIte]
      rw [Finset.mul_sum]
      have hterm : ∀ c : T.Cell,
          (boundaryArea C.P_can).toReal *
            ((simplexVolume (T.simplex c) / ((3 : ℕ) * (boundaryArea C.P_can).toReal)) *
              (∑ w : Fin 3, (simplexAltitude (T.simplex c) w)⁻¹ ^ 2) *
              ∑ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p ↦ p.1 < p.2),
                if s(a, b) ∈ (cellPairShortestWalk C.P_can T c p.1 p.2).edges
                then ((cellPairShortestWalk C.P_can T c p.1 p.2).length : ℝ)
                else 0) =
          if c ∈ S_cell then
            (1 / 3 : ℝ) * (simplexVolume (T.simplex c) *
              ∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2)
          else 0 := by
        intro c
        have hp_eval : ∀ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p ↦ p.1 < p.2),
            (if s(a, b) ∈ (cellPairShortestWalk C.P_can T c p.1 p.2).edges
              then ((cellPairShortestWalk C.P_can T c p.1 p.2).length : ℝ) else 0) =
            if s(T.cellVertex c p.1, T.cellVertex c p.2) = s(a, b) then 1 else 0 := by
          intro p hp
          have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          have hadj_p : C.P_can.oneSkeleton.Adj (T.cellVertex c p.1) (T.cellVertex c p.2) :=
            hSimp.adj_of_mem_facet (T.cellVertex_mem_facet c p.1) (T.cellVertex_mem_facet c p.2)
              ((T.cellVertex_injective c).ne hlt.ne)
          obtain ⟨hlen1, hed1⟩ := liftedFacetWalk_edges_of_adj C.P_can (T.cellFacet c)
            (x := ⟨T.cellVertex c p.1, T.cellVertex_mem_facet c p.1⟩)
            (y := ⟨T.cellVertex c p.2, T.cellVertex_mem_facet c p.2⟩) hadj_p
          have hmem_s : s(a, b) ∈ (cellPairShortestWalk C.P_can T c p.1 p.2).edges ↔
              s(T.cellVertex c p.1, T.cellVertex c p.2) = s(a, b) := by
            change s(a, b) ∈ (liftedFacetWalk C.P_can (T.cellFacet c) _ _).edges ↔ _
            rw [hed1, List.mem_singleton, eq_comm]
          have hlen_val : ((cellPairShortestWalk C.P_can T c p.1 p.2).length : ℝ) = 1 := by
            change ((liftedFacetWalk C.P_can (T.cellFacet c) _ _).length : ℝ) = 1
            rw [hlen1, Nat.cast_one]
          by_cases hs_eq : s(T.cellVertex c p.1, T.cellVertex c p.2) = s(a, b)
          · have hm_in := hmem_s.mpr hs_eq
            simp only [hm_in, hs_eq, ↓reduceIte, hlen_val]
          · have hm_not : s(a, b) ∉ (cellPairShortestWalk C.P_can T c p.1 p.2).edges :=
              fun hm ↦ hs_eq (hmem_s.mp hm)
            simp only [hm_not, hs_eq, ↓reduceIte]
        rw [Finset.sum_congr rfl hp_eval]
        by_cases hc_in : c ∈ S_cell
        · simp only [hc_in, ↓reduceIte]
          obtain ⟨ha_F, hb_F⟩ := (Finset.mem_filter.mp hc_in).2
          rw [← hcell_verts_eq c] at ha_F hb_F
          obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp ha_F
          obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp hb_F
          have hij_ne : i₀ ≠ j₀ := fun h ↦ hadj_ab.ne (hi₀ ▸ hj₀ ▸ congrArg _ h)
          let p₀ : Fin 3 × Fin 3 := if i₀ < j₀ then (i₀, j₀) else (j₀, i₀)
          have hp₀_mem :
              p₀ ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p ↦ p.1 < p.2) := by
            rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
            dsimp [p₀]; split_ifs with hlt
            · exact hlt
            · exact lt_of_le_of_ne (le_of_not_gt hlt) hij_ne.symm
          have hp₀_eq : s(T.cellVertex c p₀.1, T.cellVertex c p₀.2) = s(a, b) := by
            dsimp [p₀]; split_ifs
            · rw [hi₀, hj₀]
            · rw [hj₀, hi₀, Sym2.eq_swap]
          have hsum1 : (∑ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p ↦ p.1 < p.2),
              if s(T.cellVertex c p.1, T.cellVertex c p.2) = s(a, b) then (1 : ℝ) else 0) = 1 := by
            rw [← Finset.add_sum_erase _ _ hp₀_mem]
            simp only [hp₀_eq, ↓reduceIte]
            have hrest0 : ∑ p ∈ ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
                (fun p ↦ p.1 < p.2)).erase p₀,
                (if s(T.cellVertex c p.1, T.cellVertex c p.2) = s(a, b)
                  then (1 : ℝ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun p hp ↦ ?_
              have hp_ne : p ≠ p₀ := (Finset.mem_erase.mp hp).1
              have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2
              have hp₀_lt : p₀.1 < p₀.2 := (Finset.mem_filter.mp hp₀_mem).2
              have hne_s : s(T.cellVertex c p.1, T.cellVertex c p.2) ≠ s(a, b) := by
                intro heq
                rw [← hp₀_eq, Sym2.eq_iff] at heq
                rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact hp_ne (Prod.ext (T.cellVertex_injective c h1) (T.cellVertex_injective c h2))
                · have e1 := T.cellVertex_injective c h1
                  have e2 := T.cellVertex_injective c h2
                  exact not_lt_of_gt hp_lt (e1.symm ▸ e2.symm ▸ hp₀_lt)
              simp [hne_s]
            rw [hrest0, add_zero]
          rw [hsum1, mul_one]
          have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
          rw [h3]; field_simp [hA_pos.ne']
        · simp only [hc_in, ↓reduceIte]
          have hsum0 : (∑ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p ↦ p.1 < p.2),
              if s(T.cellVertex c p.1, T.cellVertex c p.2) = s(a, b) then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun p _ ↦ ?_
            have hne_s : s(T.cellVertex c p.1, T.cellVertex c p.2) ≠ s(a, b) := by
              intro heq
              apply hc_in
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ c, ?_⟩
              rw [Sym2.eq_iff] at heq
              rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨h1 ▸ T.cellVertex_mem_facet c p.1, h2 ▸ T.cellVertex_mem_facet c p.2⟩
              · exact ⟨h2 ▸ T.cellVertex_mem_facet c p.2, h1 ▸ T.cellVertex_mem_facet c p.1⟩
            simp [hne_s]
          rw [hsum0, mul_zero, mul_zero]
      simp_rw [hterm]
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext c; simp) fun _ _ ↦ rfl
    rw [hrouted_eq]
    have hlb : 2 / Real.sqrt 3 ≤ ∑ c ∈ S_cell, (1 / 3 : ℝ) *
        (simplexVolume (T.simplex c) * ∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2) := by
      calc 2 / Real.sqrt 3 = (S_cell.card : ℝ) * ((1 / 3 : ℝ) * Real.sqrt 3) := by
              rw [hScell_card]; field_simp [hsq3_pos.ne']
              rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
        _ = ∑ _c ∈ S_cell, (1 / 3 : ℝ) * Real.sqrt 3 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := Finset.sum_le_sum fun c _ ↦
            mul_le_mul_of_nonneg_left
              (ring_cell_stiffness_linear C hseg hSimp hκ1 hring T c).2.1 (by norm_num)
    have hub : ∑ c ∈ S_cell, (1 / 3 : ℝ) *
        (simplexVolume (T.simplex c) * ∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2) ≤
        (2 / Real.sqrt 3) * κ := by
      calc ∑ c ∈ S_cell, (1 / 3 : ℝ) *
            (simplexVolume (T.simplex c) * ∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2)
          ≤ ∑ _c ∈ S_cell, (1 / 3 : ℝ) * (Real.sqrt 3 * κ) := Finset.sum_le_sum fun c _ ↦ by
            have hst := ring_cell_stiffness_linear C hseg hSimp hκ1 hring T c
            exact mul_le_mul_of_nonneg_left (hst.2.2.1.trans hst.2.2.2) (by norm_num)
        _ = (S_cell.card : ℝ) * ((1 / 3 : ℝ) * (Real.sqrt 3 * κ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (2 / Real.sqrt 3) * κ := by
            rw [hScell_card]; field_simp [hsq3_pos.ne']
            rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
    exact ⟨hlb, hub⟩
  have horb_lo : 2 / Real.sqrt 3 ≤
      (boundaryArea C.P_can).toReal * orbitAvgConductance C.P_can T u v := by
    have hcard_pos : 0 < (Fintype.card (PolytopeSymmetry C.P_can) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    unfold orbitAvgConductance pushedConductance
    rw [← mul_assoc, mul_comm (boundaryArea C.P_can).toReal _, mul_assoc, Finset.mul_sum]
    calc 2 / Real.sqrt 3
        = (Fintype.card (PolytopeSymmetry C.P_can) : ℝ)⁻¹ *
            ∑ _g : PolytopeSymmetry C.P_can, (2 / Real.sqrt 3) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hcard_pos.ne', one_mul]
      _ ≤ (Fintype.card (PolytopeSymmetry C.P_can) : ℝ)⁻¹ *
            ∑ g : PolytopeSymmetry C.P_can,
              (boundaryArea C.P_can).toReal *
                routedConductance C.P_can T (g.toPerm.symm u) (g.toPerm.symm v) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ ?_) (by positivity)
          exact (hrouted (((g⁻¹).toPerm_adj_iff u v).mpr hadj)).1
  have horb_hi : (boundaryArea C.P_can).toReal * orbitAvgConductance C.P_can T u v ≤
      (2 / Real.sqrt 3) * κ := by
    have hcard_pos : 0 < (Fintype.card (PolytopeSymmetry C.P_can) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    unfold orbitAvgConductance pushedConductance
    rw [← mul_assoc, mul_comm (boundaryArea C.P_can).toReal _, mul_assoc, Finset.mul_sum]
    calc (Fintype.card (PolytopeSymmetry C.P_can) : ℝ)⁻¹ *
            ∑ g : PolytopeSymmetry C.P_can,
              (boundaryArea C.P_can).toReal *
                routedConductance C.P_can T (g.toPerm.symm u) (g.toPerm.symm v)
        ≤ (Fintype.card (PolytopeSymmetry C.P_can) : ℝ)⁻¹ *
            ∑ _g : PolytopeSymmetry C.P_can, ((2 / Real.sqrt 3) * κ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ ?_) (by positivity)
          exact (hrouted (((g⁻¹).toPerm_adj_iff u v).mpr hadj)).2
      _ = (2 / Real.sqrt 3) * κ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hcard_pos.ne', one_mul]
  exact ⟨(hrouted hadj).1, (hrouted hadj).2, horb_lo, horb_hi⟩

-- tier: T2
/-- Two-sided conformal-measure comparability (Section 4.2):
`(√3 r_mid² S_2 / (κ^{3/2} A_can)) μ_conf ≤ m_bar^{can}` and
`m_bar^{can} ≤ (δ₀ κ^{3/2} r_mid² S_2 / (√3 A_can)) μ_conf`. -/
theorem ring_baryWeight_bounds {P : ConvexPolytope 3}
    (C : CanonicalMidsphere3 P) (hseg : C.HasEdgeSegmentTangency)
    (hSimp : IsSimplicialPolytope C.P_can) {δ₀ : ℕ} (hdeg : C.P_can.oneSkeleton.maxDegree ≤ δ₀)
    {κ : ℝ} (hκ1 : 1 ≤ κ)
    (hring : ∀ ⦃u v : C.P_can.Vertex⦄, C.P_can.oneSkeleton.Adj u v →
      C.canTangentLen u / C.canTangentLen v ≤ κ)
    (T : PullingTriangulation C.P_can) (v : C.P_can.Vertex) :
    let A_can := (boundaryArea C.P_can).toReal
    let S_2 := ∑ w : C.P_can.Vertex, C.canTangentLen w ^ 2
    (Real.sqrt 3 * C.r_mid ^ 2 * S_2 / (κ ^ (3 / 2 : ℝ) * A_can)) * conformalProbMeasure C v ≤
      T.baryWeight v ∧
    T.baryWeight v ≤
      ((δ₀ : ℝ) * κ ^ (3 / 2 : ℝ) * C.r_mid ^ 2 * S_2 / (Real.sqrt 3 * A_can)) *
        conformalProbMeasure C v := by
  dsimp only
  set A_can := (boundaryArea C.P_can).toReal
  set S_2 := ∑ w : C.P_can.Vertex, C.canTangentLen w ^ 2
  have hA_pos : 0 < A_can := T.boundaryArea_toReal_pos
  have hS2_pos : 0 < S_2 := C.sum_canTangentLen_sq_pos
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ1
  have hrpow_pos : 0 < κ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hκ_pos _
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  set S_v := Finset.univ.filter (fun c : T.Cell ↦ ∃ i : Fin 3, T.cellVertex c i = v)
  have hcell_inc_card : S_v.card = C.P_can.oneSkeleton.degree v := by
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
      obtain ⟨c, hc⟩ := Finset.card_pos.mp
        (by omega : 0 < (Finset.univ.filter (fun c : T.Cell ↦ T.cellFacet c = F)).card)
      have hcF : T.cellFacet c = F := (Finset.mem_filter.mp hc).2
      have himg : Finset.univ.image (T.cellVertex c) = (T.cellFacet c).vertices := by
        apply Finset.eq_of_subset_of_card_le
        · intro q hq
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
          exact T.cellVertex_mem_facet c i
        · rw [hSimp.facet_card_eq (T.cellFacet c),
            Finset.card_image_of_injective Finset.univ (T.cellVertex_injective c),
            Finset.card_univ, Fintype.card_fin]
      have hv_img : v ∈ Finset.univ.image (T.cellVertex c) := by rw [himg, hcF]; exact hvF
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv_img
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨i, hi⟩⟩, hcF⟩
  have hbw_eq : T.baryWeight v = (1 / (3 * A_can)) * ∑ c ∈ S_v, simplexVolume (T.simplex c) := by
    rw [T.baryWeight_eq_sum_cells v]
    have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3]; congr 1; rw [Finset.sum_filter]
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
  have hκ3_eq : (κ ^ (3 / 2 : ℝ)) ^ 2 = κ ^ 3 := by
    rw [← Real.rpow_natCast (κ ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hκ_pos.le]; norm_num
  have hcell_bounds : ∀ c ∈ S_v,
      Real.sqrt 3 * C.r_mid ^ 2 * C.canTangentLen v ^ 2 / κ ^ (3 / 2 : ℝ) ≤
        simplexVolume (T.simplex c) ∧
      simplexVolume (T.simplex c) ≤
        Real.sqrt 3 * C.r_mid ^ 2 * C.canTangentLen v ^ 2 * κ ^ (3 / 2 : ℝ) := by
    intro c hc
    obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.mp hc).2
    rw [canonical_cell_simplexVolume_eq C hseg hSimp T c]
    set t₀ := C.canTangentLen (T.cellVertex c 0)
    set t₁ := C.canTangentLen (T.cellVertex c 1)
    set t₂ := C.canTangentLen (T.cellVertex c 2)
    set t_v := C.canTangentLen v
    have htv_pos : 0 < t_v := C.canTangentLen_pos v
    have htr_ge : ∀ r : Fin 3, t_v / κ ≤ C.canTangentLen (T.cellVertex c r) := fun r ↦ by
      rcases eq_or_ne r i₀ with rfl | hr
      · rw [hi₀, div_le_iff₀ hκ_pos]; nlinarith
      · have hadj : C.P_can.oneSkeleton.Adj v (T.cellVertex c r) := by
          rw [← hi₀]
          exact hSimp.adj_of_mem_facet (T.cellVertex_mem_facet c i₀)
            (T.cellVertex_mem_facet c r) ((T.cellVertex_injective c).ne hr.symm)
        rw [div_le_iff₀ hκ_pos]
        have hm := (div_le_iff₀ (C.canTangentLen_pos (T.cellVertex c r))).mp (hring hadj)
        linarith
    have htr_le : ∀ r : Fin 3, C.canTangentLen (T.cellVertex c r) ≤ κ * t_v := fun r ↦ by
      rcases eq_or_ne r i₀ with rfl | hr
      · rw [hi₀]; nlinarith
      · have hadj : C.P_can.oneSkeleton.Adj (T.cellVertex c r) v := by
          rw [← hi₀]
          exact hSimp.adj_of_mem_facet (T.cellVertex_mem_facet c r)
            (T.cellVertex_mem_facet c i₀) ((T.cellVertex_injective c).ne hr)
        exact (div_le_iff₀ htv_pos).mp (hring hadj)
    have h0_lo := htr_ge 0; have h1_lo := htr_ge 1; have h2_lo := htr_ge 2
    have h0_hi := htr_le 0; have h1_hi := htr_le 1; have h2_hi := htr_le 2
    have htv_div_nn : 0 ≤ t_v / κ := div_nonneg htv_pos.le hκ_pos.le
    have hprod_lo : 3 * (t_v ^ 4 / κ ^ 3) ≤ (t₀ + t₁ + t₂) * t₀ * t₁ * t₂ := by
      have hsum_ge : 3 * (t_v / κ) ≤ t₀ + t₁ + t₂ := by linarith
      have h3p : (t_v / κ) * (t_v / κ) * t_v ≤ t₀ * t₁ * t₂ := by
        fin_cases i₀
        · have hv0 : t₀ = t_v := congrArg C.canTangentLen hi₀; rw [hv0]
          have hm := mul_le_mul h1_lo h2_lo htv_div_nn (C.canTangentLen_pos _).le
          nlinarith [mul_le_mul_of_nonneg_right hm htv_pos.le]
        · have hv1 : t₁ = t_v := congrArg C.canTangentLen hi₀; rw [hv1]
          have hm := mul_le_mul h0_lo h2_lo htv_div_nn (C.canTangentLen_pos _).le
          nlinarith [mul_le_mul_of_nonneg_right hm htv_pos.le]
        · have hv2 : t₂ = t_v := congrArg C.canTangentLen hi₀; rw [hv2]
          have hm := mul_le_mul h0_lo h1_lo htv_div_nn (C.canTangentLen_pos _).le
          exact mul_le_mul_of_nonneg_right hm htv_pos.le
      calc 3 * (t_v ^ 4 / κ ^ 3)
          = (3 * (t_v / κ)) * ((t_v / κ) * (t_v / κ) * t_v) := by field_simp [hκ_pos.ne']
        _ ≤ (t₀ + t₁ + t₂) * (t₀ * t₁ * t₂) :=
            mul_le_mul hsum_ge h3p (by positivity)
              (add_nonneg (add_nonneg (C.canTangentLen_pos _).le (C.canTangentLen_pos _).le)
                (C.canTangentLen_pos _).le)
        _ = (t₀ + t₁ + t₂) * t₀ * t₁ * t₂ := by ring
    have hprod_hi : (t₀ + t₁ + t₂) * t₀ * t₁ * t₂ ≤ 3 * (t_v ^ 4 * κ ^ 3) := by
      have hsum_le : t₀ + t₁ + t₂ ≤ 3 * (κ * t_v) := by linarith
      have h3p : t₀ * t₁ * t₂ ≤ (κ * t_v) * (κ * t_v) * t_v := by
        fin_cases i₀
        · have hv0 : t₀ = t_v := congrArg C.canTangentLen hi₀; rw [hv0]
          have hm := mul_le_mul h1_hi h2_hi (C.canTangentLen_pos _).le (by positivity)
          nlinarith [mul_le_mul_of_nonneg_right hm htv_pos.le]
        · have hv1 : t₁ = t_v := congrArg C.canTangentLen hi₀; rw [hv1]
          have hm := mul_le_mul h0_hi h2_hi (C.canTangentLen_pos _).le (by positivity)
          nlinarith [mul_le_mul_of_nonneg_right hm htv_pos.le]
        · have hv2 : t₂ = t_v := congrArg C.canTangentLen hi₀; rw [hv2]
          have hm := mul_le_mul h0_hi h1_hi (C.canTangentLen_pos _).le (by positivity)
          exact mul_le_mul_of_nonneg_right hm htv_pos.le
      calc (t₀ + t₁ + t₂) * t₀ * t₁ * t₂ = (t₀ + t₁ + t₂) * (t₀ * t₁ * t₂) := by ring
        _ ≤ (3 * (κ * t_v)) * ((κ * t_v) * (κ * t_v) * t_v) :=
            mul_le_mul hsum_le h3p
              (mul_nonneg (mul_nonneg (C.canTangentLen_pos _).le (C.canTangentLen_pos _).le)
                (C.canTangentLen_pos _).le) (by positivity)
        _ = 3 * (t_v ^ 4 * κ ^ 3) := by ring
    constructor
    · have hsqrt_lo : Real.sqrt 3 * t_v ^ 2 / κ ^ (3 / 2 : ℝ) ≤
          Real.sqrt ((t₀ + t₁ + t₂) * t₀ * t₁ * t₂) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 3 * t_v ^ 2 / κ ^ (3 / 2 : ℝ))]
        refine Real.sqrt_le_sqrt ?_
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hκ3_eq]
        convert hprod_lo using 1; ring
      calc Real.sqrt 3 * C.r_mid ^ 2 * t_v ^ 2 / κ ^ (3 / 2 : ℝ)
          = C.r_mid ^ 2 * (Real.sqrt 3 * t_v ^ 2 / κ ^ (3 / 2 : ℝ)) := by ring
        _ ≤ C.r_mid ^ 2 * Real.sqrt ((t₀ + t₁ + t₂) * t₀ * t₁ * t₂) :=
            mul_le_mul_of_nonneg_left hsqrt_lo (sq_nonneg _)
    · have hsqrt_hi : Real.sqrt ((t₀ + t₁ + t₂) * t₀ * t₁ * t₂) ≤
          Real.sqrt 3 * t_v ^ 2 * κ ^ (3 / 2 : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 3 * t_v ^ 2 * κ ^ (3 / 2 : ℝ))]
        refine Real.sqrt_le_sqrt ?_
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hκ3_eq]
        convert hprod_hi using 1; ring
      calc C.r_mid ^ 2 * Real.sqrt ((t₀ + t₁ + t₂) * t₀ * t₁ * t₂)
          ≤ C.r_mid ^ 2 * (Real.sqrt 3 * t_v ^ 2 * κ ^ (3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt_hi (sq_nonneg _)
        _ = Real.sqrt 3 * C.r_mid ^ 2 * t_v ^ 2 * κ ^ (3 / 2 : ℝ) := by ring
  have hSv_lo : (3 : ℝ) ≤ (S_v.card : ℝ) := by
    rw [hcell_inc_card]
    exact_mod_cast SimpleGraph.IsThreeConnected.three_le_degree C.oneSkeleton_isThreeConnected v
  have hSv_hi : (S_v.card : ℝ) ≤ (δ₀ : ℝ) := by
    rw [hcell_inc_card]
    exact_mod_cast (C.P_can.oneSkeleton.degree_le_maxDegree v).trans hdeg
  rw [hbw_eq]
  constructor
  · calc (Real.sqrt 3 * C.r_mid ^ 2 * S_2 / (κ ^ (3 / 2 : ℝ) * A_can)) * conformalProbMeasure C v
        = (1 / (3 * A_can)) *
            (3 * (Real.sqrt 3 * C.r_mid ^ 2 * C.canTangentLen v ^ 2 / κ ^ (3 / 2 : ℝ))) := by
          change (Real.sqrt 3 * C.r_mid ^ 2 * S_2 / (κ ^ (3 / 2 : ℝ) * A_can)) *
              (C.canTangentLen v ^ 2 / S_2) = _
          field_simp [hS2_pos.ne', hA_pos.ne', hrpow_pos.ne']
      _ ≤ (1 / (3 * A_can)) *
            ((S_v.card : ℝ) *
              (Real.sqrt 3 * C.r_mid ^ 2 * C.canTangentLen v ^ 2 / κ ^ (3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hSv_lo (by positivity)) (by positivity)
      _ = (1 / (3 * A_can)) *
            ∑ _c ∈ S_v, (Real.sqrt 3 * C.r_mid ^ 2 * C.canTangentLen v ^ 2 / κ ^ (3 / 2 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 / (3 * A_can)) * ∑ c ∈ S_v, simplexVolume (T.simplex c) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun c hc ↦ (hcell_bounds c hc).1) (by positivity)
  · calc (1 / (3 * A_can)) * ∑ c ∈ S_v, simplexVolume (T.simplex c)
        ≤ (1 / (3 * A_can)) *
            ∑ _c ∈ S_v, (Real.sqrt 3 * C.r_mid ^ 2 * C.canTangentLen v ^ 2 * κ ^ (3 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun c hc ↦ (hcell_bounds c hc).2) (by positivity)
      _ = (1 / (3 * A_can)) *
            ((S_v.card : ℝ) *
              (Real.sqrt 3 * C.r_mid ^ 2 * C.canTangentLen v ^ 2 * κ ^ (3 / 2 : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 / (3 * A_can)) *
            ((δ₀ : ℝ) *
              (Real.sqrt 3 * C.r_mid ^ 2 * C.canTangentLen v ^ 2 * κ ^ (3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hSv_hi (by positivity)) (by positivity)
      _ = ((δ₀ : ℝ) * κ ^ (3 / 2 : ℝ) * C.r_mid ^ 2 * S_2 / (Real.sqrt 3 * A_can)) *
            conformalProbMeasure C v := by
          change _ = ((δ₀ : ℝ) * κ ^ (3 / 2 : ℝ) * C.r_mid ^ 2 * S_2 / (Real.sqrt 3 * A_can)) *
            (C.canTangentLen v ^ 2 / S_2)
          field_simp [hS2_pos.ne', hA_pos.ne', hsq3_pos.ne']
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring

-- tier: T2
/-- **Exact Conformal Poincaré Inequality with `cConfExplicit δ₀ R₀` (`κ^{5/2}`)**
(`eq:canonical-conformal-poincare`). -/
theorem ring_conformal_poincare {P : ConvexPolytope 3}
    (C : CanonicalMidsphere3 P) (hseg : C.HasEdgeSegmentTangency)
    (hSimp : IsSimplicialPolytope C.P_can) {δ₀ : ℕ} (hδ₀ : 3 ≤ δ₀)
    (hdeg : C.P_can.oneSkeleton.maxDegree ≤ δ₀)
    {R₀ : ℝ} (hR_le : C.canCircumradius ≤ R₀) (f : C.P_can.Vertex → ℝ) :
    cConfExplicit δ₀ R₀ * discreteVar C.P_can (conformalProbMeasure C) f ≤
      (1 / 2 : ℝ) *
        ∑ u : C.P_can.Vertex, ∑ v ∈ C.P_can.oneSkeleton.neighborFinset u, (f u - f v) ^ 2 := by
  have hmainA := thm_canonical_midsphere_ring_circumradius C hseg
  have hR_gt1 : 1 < R₀ := by
    have h1 : 1 < C.canCircumradius ^ 2 := by
      rw [C.canCircumradius_sq_eq]; nlinarith [C.canTangentMax_pos]
    have h2 : 1 < C.canCircumradius := by nlinarith [C.canCircumradius_pos]
    exact h2.trans_le hR_le
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR_gt1
  set κ := kappaRingExplicit δ₀ R₀
  have hxpos : 0 < xMinExplicit δ₀ R₀ := xMinExplicit_pos hδ₀ hR₀_pos
  have hxlt1 : xMinExplicit δ₀ R₀ < 1 := xMinExplicit_lt_one hδ₀ hR₀_pos
  have hκ1 : 1 ≤ κ := by dsimp [κ, kappaRingExplicit]; rw [one_le_div hxpos]; linarith
  have hκ_pos : 0 < κ := zero_lt_one.trans_le hκ1
  have hring : ∀ ⦃u v : C.P_can.Vertex⦄, C.P_can.oneSkeleton.Adj u v →
      C.canTangentLen u / C.canTangentLen v ≤ κ := hmainA.2.1 hSimp hδ₀ hdeg hR_le
  have hS2_lb : 12 / (3 + 2 * (δ₀ : ℝ)) ≤ ∑ w : C.P_can.Vertex, C.canTangentLen w ^ 2 := by
    have h1 := (hmainA.1.2.2.2.2.2.2.2.2.2.1 hSimp).1
    have h2 : 12 / (3 + 2 * (δ₀ : ℝ)) ≤ 12 / (3 + 2 * (C.P_can.oneSkeleton.maxDegree : ℝ)) := by
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      have hd_r : (C.P_can.oneSkeleton.maxDegree : ℝ) ≤ (δ₀ : ℝ) := Nat.cast_le.mpr hdeg
      linarith
    exact h2.trans h1
  let T : PullingTriangulation C.P_can := canonicalPullingTriangulation C.P_can (by decide)
  set A_can := (boundaryArea C.P_can).toReal
  set S_2 := ∑ w : C.P_can.Vertex, C.canTangentLen w ^ 2
  have hA_pos : 0 < A_can := T.boundaryArea_toReal_pos
  have hS2_pos : 0 < S_2 := C.sum_canTangentLen_sq_pos
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  set α_m := Real.sqrt 3 * C.r_mid ^ 2 * S_2 / (κ ^ (3 / 2 : ℝ) * A_can)
  have hrm_pos := C.r_mid_pos
  have hαm_pos : 0 < α_m := by
    dsimp [α_m]; exact div_pos (by positivity) (mul_pos (Real.rpow_pos_of_pos hκ_pos _) hA_pos)
  have hvar_cmp : α_m * discreteVar C.P_can (conformalProbMeasure C) f ≤
      discreteVar C.P_can T.baryWeight f := by
    set μ_b := discreteMean C.P_can T.baryWeight f
    set μ_c := discreteMean C.P_can (conformalProbMeasure C) f
    have hvar_min : discreteVar C.P_can (conformalProbMeasure C) f ≤
        ∑ v : C.P_can.Vertex, conformalProbMeasure C v * (f v - μ_b) ^ 2 := by
      have hid : (∑ v : C.P_can.Vertex, conformalProbMeasure C v * (f v - μ_b) ^ 2) -
          discreteVar C.P_can (conformalProbMeasure C) f = (μ_c - μ_b) ^ 2 := by
        change (∑ v : C.P_can.Vertex, C.canConformalWeight v * (f v - μ_b) ^ 2) -
            (∑ v : C.P_can.Vertex, (f v - μ_c) ^ 2 * C.canConformalWeight v) = (μ_c - μ_b) ^ 2
        have h1 : ∀ v : C.P_can.Vertex,
            C.canConformalWeight v * (f v - μ_b) ^ 2 -
              (f v - μ_c) ^ 2 * C.canConformalWeight v =
            2 * (μ_c - μ_b) * (f v * C.canConformalWeight v) +
              (μ_b ^ 2 - μ_c ^ 2) * C.canConformalWeight v := fun _ ↦ by ring
        rw [← Finset.sum_sub_distrib]; simp_rw [h1]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          C.sum_canConformalWeight_eq_one]
        change 2 * (μ_c - μ_b) * μ_c + (μ_b ^ 2 - μ_c ^ 2) * 1 = (μ_c - μ_b) ^ 2
        ring
      nlinarith [sq_nonneg (μ_c - μ_b)]
    calc α_m * discreteVar C.P_can (conformalProbMeasure C) f
        ≤ α_m * ∑ v : C.P_can.Vertex, conformalProbMeasure C v * (f v - μ_b) ^ 2 :=
          mul_le_mul_of_nonneg_left hvar_min hαm_pos.le
      _ = ∑ v : C.P_can.Vertex, (α_m * conformalProbMeasure C v) * (f v - μ_b) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ v : C.P_can.Vertex, T.baryWeight v * (f v - μ_b) ^ 2 :=
          Finset.sum_le_sum fun v _ ↦
            mul_le_mul_of_nonneg_right
              (ring_baryWeight_bounds C hseg hSimp hdeg hκ1 hring T v).1 (sq_nonneg _)
      _ = discreteVar C.P_can T.baryWeight f := by
          unfold discreteVar; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  -- Surface transfer via surface spectral transfer + `lem_cauchy_planar_slice_diam`:
  have hD_pos : 0 < boundaryDiam C.P_can := boundaryDiam_pos C.P_can (by decide)
  have hD_ub : boundaryDiam C.P_can ≤ Real.pi * (C.r_mid * R₀) :=
    (lem_cauchy_planar_slice_diam (by decide) C.P_can C.c
      (mul_pos C.r_mid_pos C.canCircumradius_pos) C.carrier_subset_closedBall_canCircumradius).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR_le C.r_mid_pos.le) Real.pi_pos.le)
  have hgap_routed : 1 / (4 * C.r_mid ^ 2 * R₀ ^ 2) ≤
      graphSpectralGap C.P_can (routedConductance C.P_can T) T.baryWeight := by
    have htr := ((prop_surface_spectral_transfer C.P_can).2.2.2 T).2.2.1
    have h1 : Real.pi ^ 2 / (4 * (Real.pi * (C.r_mid * R₀)) ^ 2) ≤
        Real.pi ^ 2 / (4 * (boundaryDiam C.P_can) ^ 2) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD_pos.le hD_ub 2) (by norm_num))
    have hrew : Real.pi ^ 2 / (4 * (Real.pi * (C.r_mid * R₀)) ^ 2) =
        1 / (4 * C.r_mid ^ 2 * R₀ ^ 2) := by
      field_simp [Real.pi_pos.ne', C.r_mid_pos.ne', hR₀_pos.ne']
    rw [← hrew]; exact h1.trans htr
  have hpoinc_routed : (1 / (4 * C.r_mid ^ 2 * R₀ ^ 2)) * discreteVar C.P_can T.baryWeight f ≤
      graphDirichletForm C.P_can (routedConductance C.P_can T) f := by
    have hvar_nn : 0 ≤ discreteVar C.P_can T.baryWeight f :=
      Finset.sum_nonneg fun v _ ↦ mul_nonneg (sq_nonneg _) (T.baryWeight_pos v).le
    rcases hvar_nn.eq_or_lt with hv0 | hv_pos
    · rw [← hv0, mul_zero]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦
        mul_nonneg (routedConductance_nonneg C.P_can T u v) (sq_nonneg _))
    · have hmem : graphDirichletForm C.P_can (routedConductance C.P_can T) f /
          discreteVar C.P_can T.baryWeight f ∈
          graphRayleighSet C.P_can (routedConductance C.P_can T) T.baryWeight :=
        ⟨f, hv_pos, rfl⟩
      have hle := hgap_routed.trans (csInf_le (graphRayleighSet_bddBelow C.P_can
        (fun u v _ ↦ routedConductance_nonneg C.P_can T u v) T.baryWeight) hmem)
      exact (le_div_iff₀ hv_pos).mp hle
  -- Linear-in-`κ` Dirichlet upper bound:
  set E_unw := (1 / 2 : ℝ) *
    ∑ u : C.P_can.Vertex, ∑ v ∈ C.P_can.oneSkeleton.neighborFinset u, (f u - f v) ^ 2
  have hdir_ub : graphDirichletForm C.P_can (routedConductance C.P_can T) f ≤
      (2 * κ / (Real.sqrt 3 * A_can)) * E_unw := by
    unfold graphDirichletForm
    dsimp only [E_unw]
    rw [← mul_assoc, mul_comm (2 * κ / (Real.sqrt 3 * A_can)) (1 / 2 : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hadj : C.P_can.oneSkeleton.Adj u v :=
      (C.P_can.oneSkeleton.mem_neighborFinset u v).mp hv
    have hub := (ring_conductance_linear C hseg hSimp hκ1 hring T hadj).2.1
    rw [le_div_iff₀ (mul_pos hsq3_pos hA_pos)]
    have hmul := mul_le_mul_of_nonneg_left hub hsq3_pos.le
    have hrhs : Real.sqrt 3 * (2 / Real.sqrt 3 * κ) = 2 * κ := by field_simp [hsq3_pos.ne']
    linarith
  -- Cancel `A_can` and `r_mid²`, combining `κ^{3/2} * κ = κ^{5/2}`:
  have hκ52 : κ ^ (3 / 2 : ℝ) * κ = κ ^ (5 / 2 : ℝ) := by
    conv_lhs => arg 2; rw [← Real.rpow_one κ]
    rw [← Real.rpow_add hκ_pos]; norm_num
  have hchain : (1 / (4 * C.r_mid ^ 2 * R₀ ^ 2)) *
      (α_m * discreteVar C.P_can (conformalProbMeasure C) f) ≤
      (2 * κ / (Real.sqrt 3 * A_can)) * E_unw :=
    (mul_le_mul_of_nonneg_left hvar_cmp (by positivity)).trans (hpoinc_routed.trans hdir_ub)
  have hc_pos : 0 < 2 * κ / (Real.sqrt 3 * A_can) := by positivity
  have hdiv_le : ((1 / (4 * C.r_mid ^ 2 * R₀ ^ 2)) * α_m) / (2 * κ / (Real.sqrt 3 * A_can)) *
      discreteVar C.P_can (conformalProbMeasure C) f ≤ E_unw := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc_pos]; linarith
  have hcoef_ge : cConfExplicit δ₀ R₀ ≤
      ((1 / (4 * C.r_mid ^ 2 * R₀ ^ 2)) * α_m) / (2 * κ / (Real.sqrt 3 * A_can)) := by
    have hsimp : ((1 / (4 * C.r_mid ^ 2 * R₀ ^ 2)) * α_m) / (2 * κ / (Real.sqrt 3 * A_can)) =
        (3 * S_2) / (8 * R₀ ^ 2 * κ ^ (5 / 2 : ℝ)) := by
      dsimp [α_m]
      have hrp1 : 0 < κ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hκ_pos _
      have hrp2 : 0 < κ ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hκ_pos _
      rw [div_eq_div_iff (by positivity) (by positivity)]
      calc 1 / (4 * C.r_mid ^ 2 * R₀ ^ 2) *
              (Real.sqrt 3 * C.r_mid ^ 2 * S_2 / (κ ^ (3 / 2 : ℝ) * A_can)) *
              (8 * R₀ ^ 2 * κ ^ (5 / 2 : ℝ))
          = 1 / (4 * C.r_mid ^ 2 * R₀ ^ 2) *
              (Real.sqrt 3 * C.r_mid ^ 2 * S_2 / (κ ^ (3 / 2 : ℝ) * A_can)) *
              (8 * R₀ ^ 2 * (κ ^ (3 / 2 : ℝ) * κ)) := by rw [hκ52]
        _ = 2 * Real.sqrt 3 * S_2 * κ / A_can := by
            field_simp [C.r_mid_pos.ne', hR₀_pos.ne', hrp1.ne', hA_pos.ne']; ring
        _ = 3 * S_2 * (2 * κ / (Real.sqrt 3 * A_can)) := by
            field_simp [hsq3_pos.ne', hA_pos.ne']; nlinarith [hsq3_sq]
    rw [hsimp]; unfold cConfExplicit
    have hrp2 : 0 < κ ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hκ_pos _
    have hd_pos : 0 < 3 + 2 * (δ₀ : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul_S2 := (div_le_iff₀ hd_pos).mp hS2_lb
    have hpos_f : 0 < R₀ ^ 2 * κ ^ (5 / 2 : ℝ) := by positivity
    nlinarith
  have hvar_c_nn : 0 ≤ discreteVar C.P_can (conformalProbMeasure C) f :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (sq_nonneg _) (C.canConformalWeight_pos v).le
  exact (mul_le_mul_of_nonneg_right hcoef_ge hvar_c_nn).trans hdiv_le

-- tier: T2
/-- **Main Theorem C (`thm:canonical-spectral-bounds`, *Alexandrov & Spectral Polytopes (2026)*)**:
1. **Two-sided canonical upper/lower spectral bounds**: `γ(K_RW) ≤ 8 δ_max / (3 N_V)`,
   planar-slice diameter `D_can ≤ π r_mid R_can`, unconditional `IntrinsicDelaunay3 C.P_can`
   with nonnegative cotangent weights & `eq:canonical-delaunay-lb`, and `1`-skeleton
   `eq:canonical-std-lb` via surface spectral transfer.
2. **Distortion-controlled random walk & `Θ_{τ₀}(N_V^{-1})` scaling** (`eq:canonical-tau-rw-lb`,
   `M_deg^{can} ≤ 2 τ / (r_mid² t_min²)`, `γ(K_std^{can}) ≥ π² r_mid² t_min² / (8 D_can² τ)`).
3. **Unconditional bounded-degree spectral geometry (NO `R₀` hypothesis)** AND tighter-`R₀`
   variant: linear-in-`κ` facet stiffness `S_σ ∈ [√3, √3 κ]`, edge conductance
   `2 / √3 ≤ A_can c_{uv}^{can} ≤ (2 / √3) κ`, two-sided `μ_conf` comparability, and exact
   conformal Poincaré inequality with `cConfExplicit δ₀ R₀` (`κ^{5/2}`). -/
theorem thm_canonical_spectral_bounds {P : ConvexPolytope 3}
    (C : CanonicalMidsphere3 P) (hseg : C.HasEdgeSegmentTangency) :
    let N_V := (Fintype.card P.Vertex : ℝ)
    let τ := C.canPackingDistortion
    let t_min := C.canTangentMin
    let D_can := boundaryDiam C.P_can
    -- Gate L4 strict positivity & probability normalization:
    (0 < t_min ∧ 0 < C.canTangentMax ∧ 1 ≤ τ ∧ 0 < D_can ∧
      (∀ v : C.P_can.Vertex, 0 < conformalProbMeasure C v) ∧
      ∑ v : C.P_can.Vertex, conformalProbMeasure C v = 1) ∧
    -- Part (1): Upper bound, planar-slice diameter, canonical intrinsic Delaunay & 1-skeleton
    (spectralGapRW P ≤ 8 * (P.oneSkeleton.maxDegree : ℝ) / (3 * N_V) ∧
      D_can ≤ Real.pi * (C.r_mid * C.canCircumradius) ∧
      (∃ D : IntrinsicDelaunay3 C.P_can,
        (∀ s : D.Cell × Fin 3, 0 ≤ D.delaunayEdgeWeight s) ∧
        (∀ u v : C.P_can.Vertex, 0 ≤ D.cotanWeight u v) ∧
        max (Real.pi ^ 2 / (4 * D_can ^ 2))
          (Real.pi ^ 2 / (D_can ^ 2 + (1 / 4 : ℝ) * Real.pi ^ 2 *
            D.toIntrinsicDeltaComplex.maxEdgeLen ^ 2)) ≤
          cotanSpectralGap D.toIntrinsicDeltaComplex) ∧
      (∀ T : PullingTriangulation C.P_can,
        (∀ a b : C.P_can.Vertex, C.P_can.oneSkeleton.Adj a b →
          0 < routedConductance C.P_can T a b) ∧
        (Real.pi ^ 2 / (24 * routingLoad C.P_can T)) *
            (minSimplexAltitude T.toIntrinsicDeltaComplex / D_can) ^ 2 ≤
          spectralGapStd C.P_can T)) ∧
    -- Part (2): `τ^{-3}` walk lower bound (`eq:canonical-tau-rw-lb`) & `Θ_{τ₀}(N_V^{-1})` scaling
    (IsSimplicialPolytope C.P_can →
      (∀ T : PullingTriangulation C.P_can,
        maxConductanceDeg C.P_can T ≤ 2 * τ / (C.r_mid ^ 2 * t_min ^ 2) ∧
        Real.pi ^ 2 * C.r_mid ^ 2 * t_min ^ 2 / (8 * D_can ^ 2 * τ) ≤
          spectralGapStd C.P_can T) ∧
      Real.pi ^ 2 * C.r_mid ^ 2 * t_min ^ 2 / (4 * D_can ^ 2 * τ) ≤ spectralGapRW P ∧
      3 / ((7 * N_V - 8) * τ ^ 3 * (1 + 12 * τ ^ 2 / N_V)) ≤
        Real.pi ^ 2 * C.r_mid ^ 2 * t_min ^ 2 / (4 * D_can ^ 2 * τ) ∧
      3 / ((7 * N_V - 8) * τ ^ 3 * (1 + 12 * τ ^ 2 / N_V)) ≤ spectralGapRW P ∧
      ∀ {τ₀ : ℝ}, 1 ≤ τ₀ → τ ≤ τ₀ →
        let c_rw := 3 / (7 * τ₀ ^ 3 * (1 + 3 * τ₀ ^ 2))
        let c_std := 3 / (14 * τ₀ ^ 3 * (1 + 3 * τ₀ ^ 2))
        let C_rw_hi := 8 * Real.pi * (1 + τ₀) / 3
        0 < c_rw ∧ 0 < c_std ∧ 0 < C_rw_hi ∧
        c_rw / N_V ≤ spectralGapRW P ∧
        spectralGapRW P ≤ C_rw_hi / N_V ∧
        ∀ T : PullingTriangulation C.P_can, c_std / N_V ≤ spectralGapStd C.P_can T) ∧
    -- Part (3): Bounded-degree linear-in-`κ` stiffness/conductance, `μ_conf` comparability,
    -- and exact `cConfExplicit` conformal Poincaré (unconditional + parameterized over `R₀`):
    (IsSimplicialPolytope C.P_can →
      (∀ {δ₀ : ℕ} {R₀ : ℝ}, 3 ≤ δ₀ → C.P_can.oneSkeleton.maxDegree ≤ δ₀ →
        C.canCircumradius ≤ R₀ →
        let κ := kappaRingExplicit δ₀ R₀
        let A_can := (boundaryArea C.P_can).toReal
        let S_2 := ∑ w : C.P_can.Vertex, C.canTangentLen w ^ 2
        0 < cConfExplicit δ₀ R₀ ∧
        (∀ (T : PullingTriangulation C.P_can) (c : T.Cell),
          let t₀ := C.canTangentLen (T.cellVertex c 0)
          let t₁ := C.canTangentLen (T.cellVertex c 1)
          let t₂ := C.canTangentLen (T.cellVertex c 2)
          let S_c := simplexVolume (T.simplex c) *
            ∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2
          S_c = ((t₀ + t₁) ^ 2 + (t₁ + t₂) ^ 2 + (t₂ + t₀) ^ 2) /
              (4 * Real.sqrt ((t₀ + t₁ + t₂) * t₀ * t₁ * t₂)) ∧
          Real.sqrt 3 ≤ S_c ∧ S_c ≤ Real.sqrt 3 * κ) ∧
        (∀ (T : PullingTriangulation C.P_can) ⦃u v : C.P_can.Vertex⦄,
          C.P_can.oneSkeleton.Adj u v →
          2 / Real.sqrt 3 ≤ A_can * routedConductance C.P_can T u v ∧
          A_can * routedConductance C.P_can T u v ≤ (2 / Real.sqrt 3) * κ ∧
          2 / Real.sqrt 3 ≤ A_can * orbitAvgConductance C.P_can T u v ∧
          A_can * orbitAvgConductance C.P_can T u v ≤ (2 / Real.sqrt 3) * κ) ∧
        (∀ (T : PullingTriangulation C.P_can) (v : C.P_can.Vertex),
          (Real.sqrt 3 * C.r_mid ^ 2 * S_2 / (κ ^ (3 / 2 : ℝ) * A_can)) *
              conformalProbMeasure C v ≤ T.baryWeight v ∧
          T.baryWeight v ≤
            ((δ₀ : ℝ) * κ ^ (3 / 2 : ℝ) * C.r_mid ^ 2 * S_2 / (Real.sqrt 3 * A_can)) *
              conformalProbMeasure C v) ∧
        (∀ f : C.P_can.Vertex → ℝ,
          cConfExplicit δ₀ R₀ * discreteVar C.P_can (conformalProbMeasure C) f ≤
            (1 / 2 : ℝ) * ∑ u : C.P_can.Vertex,
              ∑ v ∈ C.P_can.oneSkeleton.neighborFinset u, (f u - f v) ^ 2)) ∧
      (∀ {δ₀ : ℕ}, 3 ≤ δ₀ → C.P_can.oneSkeleton.maxDegree ≤ δ₀ →
        let κ := kappaRingUncond δ₀
        let A_can := (boundaryArea C.P_can).toReal
        let S_2 := ∑ w : C.P_can.Vertex, C.canTangentLen w ^ 2
        C.canCircumradius ≤ rMaxBoundedDegree δ₀ ∧
        0 < cConfUncond δ₀ ∧
        (∀ (T : PullingTriangulation C.P_can) (c : T.Cell),
          let S_c := simplexVolume (T.simplex c) *
            ∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2
          Real.sqrt 3 ≤ S_c ∧ S_c ≤ Real.sqrt 3 * κ) ∧
        (∀ (T : PullingTriangulation C.P_can) ⦃u v : C.P_can.Vertex⦄,
          C.P_can.oneSkeleton.Adj u v →
          2 / Real.sqrt 3 ≤ A_can * routedConductance C.P_can T u v ∧
          A_can * routedConductance C.P_can T u v ≤ (2 / Real.sqrt 3) * κ ∧
          2 / Real.sqrt 3 ≤ A_can * orbitAvgConductance C.P_can T u v ∧
          A_can * orbitAvgConductance C.P_can T u v ≤ (2 / Real.sqrt 3) * κ) ∧
        (∀ (T : PullingTriangulation C.P_can) (v : C.P_can.Vertex),
          (Real.sqrt 3 * C.r_mid ^ 2 * S_2 / (κ ^ (3 / 2 : ℝ) * A_can)) *
              conformalProbMeasure C v ≤ T.baryWeight v ∧
          T.baryWeight v ≤
            ((δ₀ : ℝ) * κ ^ (3 / 2 : ℝ) * C.r_mid ^ 2 * S_2 / (Real.sqrt 3 * A_can)) *
              conformalProbMeasure C v) ∧
        (∀ f : C.P_can.Vertex → ℝ,
          cConfUncond δ₀ * discreteVar C.P_can (conformalProbMeasure C) f ≤
            (1 / 2 : ℝ) * ∑ u : C.P_can.Vertex,
              ∑ v ∈ C.P_can.oneSkeleton.neighborFinset u, (f u - f v) ^ 2))) := by
  dsimp only
  have hv7 := thm_3d_canonical_spectral_sandwich_v7 C hseg
  have htr := prop_surface_spectral_transfer C.P_can
  have hmainA := thm_canonical_midsphere_ring_circumradius C hseg
  have hD_slice : boundaryDiam C.P_can ≤ Real.pi * (C.r_mid * C.canCircumradius) :=
    lem_cauchy_planar_slice_diam (by decide) C.P_can C.c
      (mul_pos C.r_mid_pos C.canCircumradius_pos) C.carrier_subset_closedBall_canCircumradius
  have hDel : ∃ D : IntrinsicDelaunay3 C.P_can,
      (∀ s : D.Cell × Fin 3, 0 ≤ D.delaunayEdgeWeight s) ∧
      (∀ u v : C.P_can.Vertex, 0 ≤ D.cotanWeight u v) ∧
      max (Real.pi ^ 2 / (4 * (boundaryDiam C.P_can) ^ 2))
        (Real.pi ^ 2 / ((boundaryDiam C.P_can) ^ 2 + (1 / 4 : ℝ) * Real.pi ^ 2 *
          D.toIntrinsicDeltaComplex.maxEdgeLen ^ 2)) ≤
        cotanSpectralGap D.toIntrinsicDeltaComplex := by
    obtain ⟨D, hD1, hD2⟩ := htr.2.1.2.2.1
    exact ⟨D, hD1, hD2, (htr.2.1.2.1 D.toIntrinsicDeltaComplex).2.2⟩
  have hpart3_R0 : IsSimplicialPolytope C.P_can →
      ∀ {δ₀ : ℕ} {R₀ : ℝ}, 3 ≤ δ₀ → C.P_can.oneSkeleton.maxDegree ≤ δ₀ →
        C.canCircumradius ≤ R₀ →
        let κ := kappaRingExplicit δ₀ R₀
        let A_can := (boundaryArea C.P_can).toReal
        let S_2 := ∑ w : C.P_can.Vertex, C.canTangentLen w ^ 2
        0 < cConfExplicit δ₀ R₀ ∧
        (∀ (T : PullingTriangulation C.P_can) (c : T.Cell),
          let t₀ := C.canTangentLen (T.cellVertex c 0)
          let t₁ := C.canTangentLen (T.cellVertex c 1)
          let t₂ := C.canTangentLen (T.cellVertex c 2)
          let S_c := simplexVolume (T.simplex c) *
            ∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2
          S_c = ((t₀ + t₁) ^ 2 + (t₁ + t₂) ^ 2 + (t₂ + t₀) ^ 2) /
              (4 * Real.sqrt ((t₀ + t₁ + t₂) * t₀ * t₁ * t₂)) ∧
          Real.sqrt 3 ≤ S_c ∧ S_c ≤ Real.sqrt 3 * κ) ∧
        (∀ (T : PullingTriangulation C.P_can) ⦃u v : C.P_can.Vertex⦄,
          C.P_can.oneSkeleton.Adj u v →
          2 / Real.sqrt 3 ≤ A_can * routedConductance C.P_can T u v ∧
          A_can * routedConductance C.P_can T u v ≤ (2 / Real.sqrt 3) * κ ∧
          2 / Real.sqrt 3 ≤ A_can * orbitAvgConductance C.P_can T u v ∧
          A_can * orbitAvgConductance C.P_can T u v ≤ (2 / Real.sqrt 3) * κ) ∧
        (∀ (T : PullingTriangulation C.P_can) (v : C.P_can.Vertex),
          (Real.sqrt 3 * C.r_mid ^ 2 * S_2 / (κ ^ (3 / 2 : ℝ) * A_can)) *
              conformalProbMeasure C v ≤ T.baryWeight v ∧
          T.baryWeight v ≤
            ((δ₀ : ℝ) * κ ^ (3 / 2 : ℝ) * C.r_mid ^ 2 * S_2 / (Real.sqrt 3 * A_can)) *
              conformalProbMeasure C v) ∧
        (∀ f : C.P_can.Vertex → ℝ,
          cConfExplicit δ₀ R₀ * discreteVar C.P_can (conformalProbMeasure C) f ≤
            (1 / 2 : ℝ) * ∑ u : C.P_can.Vertex,
              ∑ v ∈ C.P_can.oneSkeleton.neighborFinset u, (f u - f v) ^ 2) := by
    intro hSimp δ₀ R₀ hδ₀ hdeg hR_le
    dsimp only
    have hR_gt1 : 1 < R₀ := by
      have h1 : 1 < C.canCircumradius ^ 2 := by
        rw [C.canCircumradius_sq_eq]; nlinarith [C.canTangentMax_pos]
      have h2 : 1 < C.canCircumradius := by nlinarith [C.canCircumradius_pos]
      exact h2.trans_le hR_le
    have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR_gt1
    have hxpos := xMinExplicit_pos hδ₀ hR₀_pos
    have hxlt1 := xMinExplicit_lt_one hδ₀ hR₀_pos
    have hκ1 : 1 ≤ kappaRingExplicit δ₀ R₀ := by
      dsimp [kappaRingExplicit]; rw [one_le_div hxpos]; linarith
    have hring := hmainA.2.1 hSimp hδ₀ hdeg hR_le
    refine ⟨cConfExplicit_pos hδ₀ hR₀_pos,
      fun T c ↦ by
        have hst := ring_cell_stiffness_linear C hseg hSimp hκ1 hring T c
        exact ⟨hst.1, hst.2.1, hst.2.2.1.trans hst.2.2.2⟩,
      fun T u v hadj ↦ ring_conductance_linear C hseg hSimp hκ1 hring T hadj,
      fun T v ↦ ring_baryWeight_bounds C hseg hSimp hdeg hκ1 hring T v,
      fun f ↦ ring_conformal_poincare C hseg hSimp hδ₀ hdeg hR_le f⟩
  refine ⟨hv7.1,
    ⟨hv7.2.2.1.1, hD_slice, hDel,
      fun T ↦ ⟨(htr.2.2.2 T).1, (htr.2.2.2 T).2.2.2.2.2.2.1⟩⟩,
    fun hSimp ↦ ?_,
    fun hSimp ↦ ⟨hpart3_R0 hSimp, fun {δ₀} hδ₀ hdeg ↦ ?_⟩⟩
  · have h3 := hv7.2.2.2.2.2.2.2.2.2.2.2 hSimp
    exact ⟨fun T ↦ ⟨(h3.2.1 T).2.1, (h3.2.1 T).2.2⟩,
      h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2.1, h3.2.2.2.2.2⟩
  · have hR_uncond : C.canCircumradius ≤ rMaxBoundedDegree δ₀ := (hmainA.2.2 hSimp hδ₀ hdeg).1
    have hp := hpart3_R0 hSimp hδ₀ hdeg hR_uncond
    exact ⟨hR_uncond, hp.1, fun T c ↦ ⟨(hp.2.1 T c).2.1, (hp.2.1 T c).2.2⟩,
      hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩

/-! ### 4. Remark 13 (`rem_diaconis_stroock_comparison_sharp`) -/

-- tier: T2
/-- **Remark 13 (`rem:diaconis-stroock-comparison`, *Alexandrov & Spectral Polytopes (2026)*)**:
direct comparison of the canonical `τ^{-3}` bound against the Diaconis–Stroock bound
`(3 N_V Δ)⁻¹` on simplicial planar 3-polytopes, exact equivalence, sufficient threshold, and
strict crossover `Δ^{1/3} < (N_V Δ)^{1/5}` for `1 ≤ Δ < N_V`. -/
theorem rem_diaconis_stroock_comparison_sharp (P : ConvexPolytope 3)
    (hSimpP : IsSimplicialPolytope P)
    (C : CanonicalMidsphere3 P) (hseg : C.HasEdgeSegmentTangency)
    (hSimpC : IsSimplicialPolytope C.P_can) :
    let N_V := (Fintype.card P.Vertex : ℝ)
    let E_card := (P.oneSkeleton.edgeFinset.card : ℝ)
    let Δ := (P.combDiam : ℝ)
    let τ := C.canPackingDistortion
    4 ≤ N_V ∧
    1 ≤ Δ ∧
    Δ < N_V ∧
    1 / (3 * N_V * Δ) < 1 / (E_card * Δ) ∧
    1 / (E_card * Δ) ≤ spectralGapRW P ∧
    (1 / (3 * N_V * Δ) < 3 / ((7 * N_V - 8) * τ ^ 3 * (1 + 12 * τ ^ 2 / N_V)) ↔
      τ ^ 3 * (1 + 12 * τ ^ 2 / N_V) < 9 * N_V / (7 * N_V - 8) * Δ) ∧
    (τ ^ 3 ≤ (1 / 2 : ℝ) * Δ → τ ^ 5 ≤ (1 / 24 : ℝ) * (N_V * Δ) →
      1 / (3 * N_V * Δ) < 3 / ((7 * N_V - 8) * τ ^ 3 * (1 + 12 * τ ^ 2 / N_V)) ∧
      1 / (3 * N_V * Δ) < spectralGapRW P) ∧
    Δ ^ (1 / 3 : ℝ) < (N_V * Δ) ^ (1 / 5 : ℝ) := by
  dsimp only
  set N_V := (Fintype.card P.Vertex : ℝ)
  set E_card := (P.oneSkeleton.edgeFinset.card : ℝ)
  set Δ := (P.combDiam : ℝ)
  set τ := C.canPackingDistortion
  have hds := rem_diaconis_stroock_comparison P
  have hN4 : 4 ≤ N_V := hds.1
  have hΔ_lt_N : Δ < N_V := hds.2.2.1
  have hΔ_ge1 : 1 ≤ Δ := by
    have h4 : 4 ≤ Fintype.card P.Vertex := P.oneSkeleton_isThreeConnected.1
    have hconn := oneSkeleton_connected P
    have hed : P.oneSkeleton.ediam ≠ ⊤ := SimpleGraph.connected_iff_ediam_ne_top.mp hconn
    have hne : ∃ u v : P.Vertex, u ≠ v := by
      have : 1 < Fintype.card P.Vertex := by omega
      exact Fintype.exists_pair_of_one_lt_card this
    obtain ⟨u, v, huv⟩ := hne
    have h1 : 1 ≤ P.oneSkeleton.dist u v :=
      Nat.succ_le_of_lt (hconn.pos_dist_of_ne huv)
    have h2 : P.oneSkeleton.dist u v ≤ P.combDiam := SimpleGraph.dist_le_diam hed
    dsimp [Δ]
    exact_mod_cast h1.trans h2
  have hΔ_pos : 0 < Δ := zero_lt_one.trans_le hΔ_ge1
  have hτ_pos : 0 < τ := C.canPackingDistortion_pos
  have hsimp_ds := hds.2.2.2.2.2.1 hSimpP
  have hiff := ds_crossover_iff hN4 hΔ_pos hτ_pos
  have hspec := (thm_canonical_spectral_bounds C hseg).2.2.1 hSimpC
  have hpow15 : Δ ^ (1 / 3 : ℝ) < (N_V * Δ) ^ (1 / 5 : ℝ) := by
    have h5lt3 := ds_branch_pow15 hΔ_ge1 hΔ_lt_N
    have hND_pos : 0 < N_V * Δ := mul_pos (by linarith) hΔ_pos
    have h1 : (Δ ^ (1 / 3 : ℝ)) ^ (15 : ℝ) = Δ ^ (5 : ℕ) := by
      rw [← Real.rpow_mul hΔ_pos.le, show (1 / 3 : ℝ) * 15 = (5 : ℕ) by norm_num,
        Real.rpow_natCast]
    have h2 : ((N_V * Δ) ^ (1 / 5 : ℝ)) ^ (15 : ℝ) = (N_V * Δ) ^ (3 : ℕ) := by
      rw [← Real.rpow_mul hND_pos.le, show (1 / 5 : ℝ) * 15 = (3 : ℕ) by norm_num,
        Real.rpow_natCast]
    by_contra hle; push Not at hle
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hND_pos.le _) hle (by norm_num : (0 : ℝ) ≤ 15)
    rw [h1, h2] at hpow
    linarith
  refine ⟨hN4, hΔ_ge1, hΔ_lt_N, hsimp_ds.2, hds.2.2.2.2.1, hiff, fun h3 h5 ↦ ?_, hpow15⟩
  have hlt := hiff.mpr (ds_crossover_sufficient hN4 hΔ_pos hτ_pos h3 h5)
  exact ⟨hlt, hlt.trans_le hspec.2.2.2.1⟩

/-! ### 5. Sharpness Trichotomy Helpers & Example 14 -/

-- tier: T2
private lemma tentacle_exists_separating_moment_vec (Q : ConvexPolytope 3) :
    ∃ w₀ : Euc 3, ∀ u v : Q.Vertex, u ≠ v → ⟪w₀, u.1 - v.1⟫ ≠ 0 := by
  set N₀ := Fintype.card Q.Vertex
  set M := 2 * N₀ ^ 2 + 1
  let w_fn (k : Fin M) : Euc 3 := WithLp.toLp 2 ![1, (k.1 : ℝ), (k.1 : ℝ) ^ 2]
  by_contra hall
  push Not at hall
  let S_pairs : Finset (Q.Vertex × Q.Vertex) :=
    Finset.univ.filter fun p ↦ p.1 ≠ p.2
  let Fib (p : Q.Vertex × Q.Vertex) : Finset (Fin M) :=
    Finset.univ.filter fun k ↦ ⟪w_fn k, p.1.1 - p.2.1⟫ = 0
  have hcov : (Finset.univ : Finset (Fin M)) ⊆ S_pairs.biUnion Fib := by
    intro k _
    obtain ⟨u, v, huv, h0⟩ := hall (w_fn k)
    exact Finset.mem_biUnion.mpr ⟨(u, v),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩⟩
  have hfib_le2 : ∀ p ∈ S_pairs, (Fib p).card ≤ 2 := by
    intro p hp
    have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    by_contra hgt
    push Not at hgt
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hgt
    rw [Finset.card_eq_three] at hT_card
    obtain ⟨k₁, k₂, k₃, hk12, hk13, hk23, rfl⟩ := hT_card
    have hin3 : ∀ (k : Fin M) (d : Euc 3),
        ⟪w_fn k, d⟫ = d 0 + d 1 * (k.1 : ℝ) + d 2 * (k.1 : ℝ) ^ 2 := fun k d ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [w_fn, mul_comm]
    set a := (p.1.1 - p.2.1) 0; set b := (p.1.1 - p.2.1) 1; set c := (p.1.1 - p.2.1) 2
    set r₁ := (k₁.1 : ℝ); set r₂ := (k₂.1 : ℝ); set r₃ := (k₃.1 : ℝ)
    have e1 : a + b * r₁ + c * r₁ ^ 2 = 0 := by
      rw [← hin3]; exact (Finset.mem_filter.mp (hT_sub (by simp))).2
    have e2 : a + b * r₂ + c * r₂ ^ 2 = 0 := by
      rw [← hin3]; exact (Finset.mem_filter.mp (hT_sub (by simp))).2
    have e3 : a + b * r₃ + c * r₃ ^ 2 = 0 := by
      rw [← hin3]; exact (Finset.mem_filter.mp (hT_sub (by simp))).2
    have hr12 : r₁ ≠ r₂ := fun h ↦ hk12 (Fin.ext (Nat.cast_injective h))
    have hr13 : r₁ ≠ r₃ := fun h ↦ hk13 (Fin.ext (Nat.cast_injective h))
    have hr23 : r₂ ≠ r₃ := fun h ↦ hk23 (Fin.ext (Nat.cast_injective h))
    have d12 : b + c * (r₁ + r₂) = 0 := by
      have h : (r₁ - r₂) * (b + c * (r₁ + r₂)) = 0 := by linear_combination e1 - e2
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hr12)
    have d13 : b + c * (r₁ + r₃) = 0 := by
      have h : (r₁ - r₃) * (b + c * (r₁ + r₃)) = 0 := by linear_combination e1 - e3
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hr13)
    have hc0 : c = 0 := by
      have h : (r₂ - r₃) * c = 0 := by linear_combination d12 - d13
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hr23)
    have hb0 : b = 0 := by linear_combination d12 - (r₁ + r₂) * hc0
    have ha0 : a = 0 := by linear_combination e1 - r₁ * hb0 - r₁ ^ 2 * hc0
    have hd_zero : p.1.1 - p.2.1 = 0 := by
      ext r; fin_cases r <;> simp [ha0, hb0, hc0, a, b, c]
    exact hp_ne (Subtype.ext (sub_eq_zero.mp hd_zero))
  have hS_le : S_pairs.card ≤ N₀ ^ 2 := by
    calc S_pairs.card ≤ (Finset.univ : Finset (Q.Vertex × Q.Vertex)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ = N₀ ^ 2 := by rw [Finset.card_univ, Fintype.card_prod]; ring
  have hM_le : M ≤ 2 * N₀ ^ 2 := by
    calc M = (Finset.univ : Finset (Fin M)).card := by rw [Finset.card_univ, Fintype.card_fin]
      _ ≤ (S_pairs.biUnion Fib).card := Finset.card_le_card hcov
      _ ≤ ∑ p ∈ S_pairs, (Fib p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ S_pairs, 2 := Finset.sum_le_sum hfib_le2
      _ = S_pairs.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * N₀ ^ 2 := by omega
  omega

-- tier: T1
/-- **Vertex-Ascent Complement Connectedness**: if a nonzero linear functional `y ↦ ⟪ν, y⟫`
takes constant value `M_p` on a Finset `S` of vertices of `Q : ConvexPolytope 3` and strictly
smaller values `< M_p` on every vertex `v ∉ S`, then `Q.oneSkeleton \ S` is connected. -/
private lemma tentacle_strict_halfspace_compl_connected (Q : ConvexPolytope 3)
    (S : Finset Q.Vertex) (ν : Euc 3) (M_p : ℝ)
    (hS_ne : S.Nonempty) (hcompl_ne : (Finset.univ \ S).Nonempty)
    (hon : ∀ u ∈ S, ⟪ν, u.1⟫ = M_p)
    (hoff : ∀ v : Q.Vertex, v ∉ S → ⟪ν, v.1⟫ < M_p) :
    ∀ u ∈ Finset.univ \ S, ∀ v ∈ Finset.univ \ S,
      ∃ p : Q.oneSkeleton.Walk u v, ∀ z ∈ p.support, z ∉ S := by
  obtain ⟨u₀, hu₀⟩ := hS_ne
  obtain ⟨v₀, hv₀⟩ := hcompl_ne
  have hv₀_not : v₀ ∉ S := (Finset.mem_sdiff.mp hv₀).2
  obtain ⟨w₀, hw₀⟩ := tentacle_exists_separating_moment_vec Q
  let ℓ_F : Euc 3 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Euc 3) ν
  let S_diff : Finset (Q.Vertex × Q.Vertex) :=
    Finset.univ.filter fun p ↦ ℓ_F p.1.1 ≠ ℓ_F p.2.1
  have hS_diff_ne : S_diff.Nonempty := ⟨(u₀, v₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    change ⟪ν, u₀.1⟫ ≠ ⟪ν, v₀.1⟫; rw [hon u₀ hu₀]; exact (hoff v₀ hv₀_not).ne'⟩⟩
  set gap := S_diff.inf' hS_diff_ne fun p ↦ |ℓ_F p.1.1 - ℓ_F p.2.1|
  have hgap_pos : 0 < gap := by
    obtain ⟨p, hp, hp_eq⟩ := Finset.exists_mem_eq_inf' hS_diff_ne fun p ↦ |ℓ_F p.1.1 - ℓ_F p.2.1|
    dsimp only [gap]; rw [hp_eq]
    exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)
  have hV_ne : (Finset.univ : Finset (Q.Vertex × Q.Vertex)).Nonempty :=
    ⟨(u₀, u₀), Finset.mem_univ _⟩
  set B := (Finset.univ : Finset (Q.Vertex × Q.Vertex)).sup' hV_ne
    (fun p ↦ |⟪w₀, p.1.1 - p.2.1⟫|) + 1
  have hB_pos : 0 < B := by
    have hge : 0 ≤ (Finset.univ : Finset (Q.Vertex × Q.Vertex)).sup' hV_ne
        (fun p ↦ |⟪w₀, p.1.1 - p.2.1⟫|) :=
      (abs_nonneg _).trans (Finset.le_sup' (fun p : Q.Vertex × Q.Vertex ↦ |⟪w₀, p.1.1 - p.2.1⟫|)
        (Finset.mem_univ (u₀, u₀)))
    dsimp [B]; linarith
  set ε := gap / (2 * B)
  have hε_pos : 0 < ε := div_pos hgap_pos (by positivity)
  let L : Euc 3 →L[ℝ] ℝ := (-ℓ_F) + ε • InnerProductSpace.toDual ℝ (Euc 3) w₀
  have hL_diff : ∀ a b : Q.Vertex, L a.1 - L b.1 = (ℓ_F b.1 - ℓ_F a.1) + ε * ⟪w₀, a.1 - b.1⟫ := by
    intro a b
    change (-ℓ_F a.1 + ε * ⟪w₀, a.1⟫) - (-ℓ_F b.1 + ε * ⟪w₀, b.1⟫) = _
    rw [inner_sub_right]; ring
  have hεw_lt : ∀ a b : Q.Vertex, |ε * ⟪w₀, a.1 - b.1⟫| < gap / 2 := fun a b ↦ by
    rw [abs_mul, abs_of_pos hε_pos]
    have hle_B : |⟪w₀, a.1 - b.1⟫| < B := by
      have h1 := Finset.le_sup' (fun p : Q.Vertex × Q.Vertex ↦ |⟪w₀, p.1.1 - p.2.1⟫|)
        (Finset.mem_univ (a, b))
      dsimp [B]; linarith
    calc ε * |⟪w₀, a.1 - b.1⟫| < ε * B := mul_lt_mul_of_pos_left hle_B hε_pos
      _ = gap / 2 := by dsimp [ε]; field_simp [hB_pos.ne']
  have hL_inj : Function.Injective (fun z : Q.Vertex ↦ L z.1) := by
    intro a b hab
    by_contra hne
    have hd0 : L a.1 - L b.1 = 0 := sub_eq_zero.mpr hab
    rw [hL_diff] at hd0
    by_cases hℓ_eq : ℓ_F a.1 = ℓ_F b.1
    · rw [hℓ_eq, sub_self, zero_add] at hd0
      exact hw₀ a b hne ((mul_eq_zero.mp hd0).resolve_left hε_pos.ne')
    · have hmem : (a, b) ∈ S_diff := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ_eq⟩
      have hge_gap : gap ≤ |ℓ_F a.1 - ℓ_F b.1| :=
        Finset.inf'_le (fun p : Q.Vertex × Q.Vertex ↦ |ℓ_F p.1.1 - ℓ_F p.2.1|) hmem
      have habs_eq : |ℓ_F a.1 - ℓ_F b.1| = |ε * ⟪w₀, a.1 - b.1⟫| := by
        have h1 : ℓ_F a.1 - ℓ_F b.1 = ε * ⟪w₀, a.1 - b.1⟫ := by linarith
        rw [h1]
      linarith [hεw_lt a b]
  have hL_sep : ∀ u ∈ S, ∀ v ∉ S, L u.1 < L v.1 := by
    intro u hu v hv
    have hu_eq : ℓ_F u.1 = M_p := hon u hu
    have hv_lt : ℓ_F v.1 < M_p := hoff v hv
    have hmem : (u, v) ∈ S_diff := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
    have hge_gap : gap ≤ |ℓ_F u.1 - ℓ_F v.1| :=
      Finset.inf'_le (fun p : Q.Vertex × Q.Vertex ↦ |ℓ_F p.1.1 - ℓ_F p.2.1|) hmem
    rw [abs_of_pos (by linarith)] at hge_gap
    have herr := (abs_lt.mp (hεw_lt v u)).1
    have hd := hL_diff v u
    linarith
  have hQn : (Finset.univ : Finset Q.Vertex).Nonempty := ⟨u₀, Finset.mem_univ u₀⟩
  obtain ⟨v_top, _, hv_top_eq⟩ := Finset.exists_mem_eq_sup' hQn (fun z : Q.Vertex ↦ L z.1)
  have hL_le_top : ∀ z : Q.Vertex, L z.1 ≤ L v_top.1 := fun z ↦
    (Finset.le_sup' (fun w : Q.Vertex ↦ L w.1) (Finset.mem_univ z)).trans_eq hv_top_eq
  have hexp_self : IsExposed ℝ Q.carrier Q.carrier := fun _ ↦ ⟨0, by simp⟩
  have hwalk_to_top : ∀ (k : ℕ) (v : Q.Vertex), v ∉ S →
      (Finset.univ.filter (fun w : Q.Vertex ↦ L v.1 < L w.1)).card ≤ k →
      ∃ p : Q.oneSkeleton.Walk v v_top, ∀ z ∈ p.support, z ∉ S := by
    intro k
    induction k with
    | zero =>
      intro v hv hcard0
      have hv_eq : v = v_top := by
        apply hL_inj; apply le_antisymm (hL_le_top v)
        by_contra hlt; push Not at hlt
        have hm : v_top ∈ Finset.univ.filter (fun w : Q.Vertex ↦ L v.1 < L w.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        have hc := Finset.card_pos.mpr ⟨v_top, hm⟩; omega
      subst hv_eq
      exact ⟨SimpleGraph.Walk.nil, fun z hz ↦ by simp at hz; subst hz; exact hv⟩
    | succ k ih =>
      intro v hv hcard
      by_cases hex : ∃ w : Q.Vertex, w.1 ∈ Q.carrier ∧ L v.1 < L w.1
      · obtain ⟨w, _, hadj, hlt_vw⟩ := Q.exists_adj_gt_of_lt hexp_self v.2.1 L hex
        have hw_not : w ∉ S := fun hwS ↦ not_lt_of_gt hlt_vw (hL_sep w hwS v hv)
        have hssub : Finset.univ.filter (fun z : Q.Vertex ↦ L w.1 < L z.1) ⊂
            Finset.univ.filter (fun z : Q.Vertex ↦ L v.1 < L z.1) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ z, hlt_vw.trans (Finset.mem_filter.mp hz).2⟩, fun heq ↦ ?_⟩
          have hm : w ∈ Finset.univ.filter (fun z : Q.Vertex ↦ L v.1 < L z.1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ w, hlt_vw⟩
          rw [← heq] at hm; exact lt_irrefl _ (Finset.mem_filter.mp hm).2
        have hlt_c := Finset.card_lt_card hssub
        obtain ⟨p_w, hp_w⟩ := ih w hw_not (by omega)
        refine ⟨SimpleGraph.Walk.cons hadj p_w, fun z hz ↦ ?_⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact hv
        · exact hp_w z hz'
      · push Not at hex
        have hv_eq : v = v_top :=
          hL_inj (le_antisymm (hL_le_top v) (hex v_top v_top.2.1))
        subst hv_eq
        exact ⟨SimpleGraph.Walk.nil, fun z hz ↦ by simp at hz; subst hz; exact hv⟩
  intro u hu v hv
  obtain ⟨pu, hpu⟩ := hwalk_to_top (Fintype.card Q.Vertex) u (Finset.mem_sdiff.mp hu).2
    ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)
  obtain ⟨pv, hpv⟩ := hwalk_to_top (Fintype.card Q.Vertex) v (Finset.mem_sdiff.mp hv).2
    ((Finset.card_filter_le _ _).trans_eq Finset.card_univ)
  refine ⟨pu.append pv.reverse, fun z hz ↦ ?_⟩
  rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
  rcases hz with h1 | h2
  · exact hpu z h1
  · have h2' := List.mem_of_mem_tail h2
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h2'
    exact hpv z h2'

-- tier: T1
/-- Constructing a triangular facet `G : Q.Facet` from a strict supporting hyperplane through
3 non-collinear vertices `w : Fin 3 → Q.Vertex`. -/
private lemma tentacle_facet_of_strict_plane_tri (Q : ConvexPolytope 3) (w : Fin 3 → Q.Vertex)
    (ν : Euc 3) (M_p : ℝ)
    (hc_ne : cross3 ((w 1).1 - (w 0).1) ((w 2).1 - (w 0).1) ≠ 0)
    (hon : ∀ i : Fin 3, ⟪ν, (w i).1⟫ = M_p)
    (hoff : ∀ z : Q.Vertex, z ∉ Finset.univ.image w → ⟪ν, z.1⟫ < M_p) :
    ∃ G : Q.Facet, G.vertices = Finset.univ.image w := by
  set S_w : Set (Euc 3) := Set.range fun i : Fin 3 ↦ (w i).1
  let ℓ : Euc 3 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Euc 3) ν
  have hℓ_vert_le : ∀ z : Q.Vertex, ℓ z.1 ≤ M_p := fun z ↦ by
    by_cases hz : z ∈ Finset.univ.image w
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact (hon i).le
    · exact (hoff z hz).le
  have hℓ_le_Q : ∀ x ∈ Q.carrier, ℓ x ≤ M_p := by
    rw [Q.carrier_eq_convexHull_vertices]
    refine convexHull_min (fun x hx ↦ show x ∈ {y : Euc 3 | ℓ y ≤ M_p} from hℓ_vert_le ⟨x, hx⟩) ?_
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    show ℓ (a • x₁ + b • x₂) ≤ M_p
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc a * ℓ x₁ + b * ℓ x₂ ≤ a * M_p + b * M_p :=
          add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb)
      _ = M_p := by rw [← add_mul, hab, one_mul]
  have hconv_eq : convexHull ℝ S_w = {x ∈ Q.carrier | ∀ z ∈ Q.carrier, ℓ z ≤ ℓ x} := by
    apply Set.Subset.antisymm
    · refine convexHull_min ?_ ?_
      · rintro _ ⟨i, rfl⟩
        exact ⟨(w i).2.1, fun z hz ↦ (hℓ_le_Q z hz).trans_eq (hon i).symm⟩
      · intro x₁ hx₁ x₂ hx₂ a b ha hb hab
        refine ⟨Q.convex hx₁.1 hx₂.1 ha hb hab, fun z hz ↦ ?_⟩
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        calc ℓ z = (a + b) * ℓ z := by rw [hab, one_mul]
          _ = a * ℓ z + b * ℓ z := add_mul a b (ℓ z)
          _ ≤ a * ℓ x₁ + b * ℓ x₂ :=
              add_le_add (mul_le_mul_of_nonneg_left (hx₁.2 z hz) ha)
                (mul_le_mul_of_nonneg_left (hx₂.2 z hz) hb)
    · rintro x ⟨hxQ, hx_max⟩
      have hx_eq : ⟪ν, x⟫ = M_p :=
        le_antisymm (hℓ_le_Q x hxQ) ((hon 0).symm.trans_le (hx_max (w 0).1 (w 0).2.1))
      rw [Q.carrier_eq_convexHull_vertices, convexHull_eq] at hxQ
      obtain ⟨ι, s_f, wt, q_f, hwt₀, hwt₁, hq_mem, hx_cm⟩ := hxQ
      rw [Finset.centerMass_eq_of_sum_1 _ _ hwt₁] at hx_cm; subst hx_cm
      have hmem_Sw : ∀ j ∈ s_f, 0 < wt j → q_f j ∈ S_w := by
        intro j hj hwj_pos
        let vj : Q.Vertex := ⟨q_f j, hq_mem j hj⟩
        by_contra hnot
        have hvj_not : vj ∉ Finset.univ.image w := fun hm ↦ by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
          exact hnot ⟨i, congrArg Subtype.val hi⟩
        have hlt_v : ⟪ν, q_f j⟫ < M_p := hoff vj hvj_not
        have hlt_sum : (∑ m ∈ s_f, wt m * ⟪ν, q_f m⟫) < ∑ m ∈ s_f, wt m * M_p := by
          refine Finset.sum_lt_sum (fun m hm ↦ ?_) ⟨j, hj, mul_lt_mul_of_pos_left hlt_v hwj_pos⟩
          exact mul_le_mul_of_nonneg_left (hℓ_vert_le ⟨q_f m, hq_mem m hm⟩) (hwt₀ m hm)
        rw [inner_sum] at hx_eq; simp only [inner_smul_right] at hx_eq
        rw [← Finset.sum_mul, hwt₁, one_mul] at hlt_sum; linarith
      let q' : ι → Euc 3 := fun j ↦ if 0 < wt j then q_f j else (w 0).1
      have hsum_q' : (∑ j ∈ s_f, wt j • q_f j) = ∑ j ∈ s_f, wt j • q' j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        dsimp only [q']; split_ifs with hp
        · rfl
        · have hw0 : wt j = 0 := le_antisymm (not_lt.mp hp) (hwt₀ j hj); simp [hw0]
      rw [hsum_q']
      exact (convex_convexHull ℝ S_w).sum_mem hwt₀ hwt₁ fun j hj ↦ by
        dsimp only [q']; split_ifs with hp
        · exact subset_convexHull ℝ S_w (hmem_Sw j hj hp)
        · exact subset_convexHull ℝ S_w ⟨0, rfl⟩
  have hfin2 : Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ S_w)) + 1 = 3 := by
    rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
    set u1 := (w 1).1 - (w 0).1
    set u2 := (w 2).1 - (w 0).1
    have hvspan_eq : vectorSpan ℝ S_w = Submodule.span ℝ ({u1, u2} : Set (Euc 3)) := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ (⟨0, rfl⟩ : (w 0).1 ∈ S_w)]
      apply le_antisymm
      · rw [Submodule.span_le]; rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        fin_cases i
        · simp
        · exact Submodule.subset_span (by simp [u1])
        · exact Submodule.subset_span (by simp [u2])
      · rw [Submodule.span_le]; rintro _ (rfl | rfl)
        · exact Submodule.subset_span ⟨(w 1).1, ⟨1, rfl⟩, rfl⟩
        · exact Submodule.subset_span ⟨(w 2).1, ⟨2, rfl⟩, rfl⟩
    rw [hvspan_eq]
    have hli : LinearIndependent ℝ ![u1, u2] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i; rw [Fin.sum_univ_two] at hg; dsimp at hg
      by_contra hgi
      fin_cases i
      · have hcross := congrArg (fun z ↦ cross3 z u2) hg
        have hc_add : cross3 (g 0 • u1 + g 1 • u2) u2 = g 0 • cross3 u1 u2 := by
          ext m; fin_cases m <;> simp [cross3] <;> ring
        rw [hc_add, show cross3 (0 : Euc 3) u2 = 0 by ext m; fin_cases m <;> simp [cross3]]
          at hcross
        exact hc_ne ((smul_eq_zero.mp hcross).resolve_left hgi)
      · have hcross := congrArg (fun z ↦ cross3 u1 z) hg
        have hc_add : cross3 u1 (g 0 • u1 + g 1 • u2) = g 1 • cross3 u1 u2 := by
          ext m; fin_cases m <;> simp [cross3] <;> ring
        rw [hc_add, show cross3 u1 (0 : Euc 3) = 0 by ext m; fin_cases m <;> simp [cross3]]
          at hcross
        exact hc_ne ((smul_eq_zero.mp hcross).resolve_left hgi)
    have hrange2 : Set.range ![u1, u2] = ({u1, u2} : Set (Euc 3)) := by
      ext z; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [← hrange2, finrank_span_eq_card hli, Fintype.card_fin]
  let G : Q.Facet :=
    { carrier := convexHull ℝ S_w
      nonempty := ⟨(w 0).1, subset_convexHull ℝ S_w ⟨0, rfl⟩⟩
      isExposed := fun _ ↦ ⟨ℓ, hconv_eq⟩
      finrank_add_one := hfin2 }
  refine ⟨G, ?_⟩
  ext z
  simp only [ConvexPolytope.Facet.mem_vertices_iff, G, hconv_eq, Set.mem_sep_iff]
  constructor
  · rintro ⟨_, hz_max⟩; by_contra hnot
    exact not_lt_of_ge (hz_max (w 0).1 (w 0).2.1) ((hoff z hnot).trans_eq (hon 0).symm)
  · intro hz; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨(w i).2.1, fun y hy ↦ (hℓ_le_Q y hy).trans_eq (hon i).symm⟩

-- tier: T1
private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

-- tier: T1
private lemma cross3_norm_sq (u v : Euc 3) :
    ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 :=
  norm_cross3_sq u v

-- tier: T1
private lemma cross3_inner_left (u v : Euc 3) : ⟪cross3 u v, u⟫ = 0 :=
  (cross3_cramer_and_wallJump u v 0 0).1

-- tier: T1
private lemma cross3_inner_right (u v : Euc 3) : ⟪cross3 u v, v⟫ = 0 :=
  (cross3_cramer_and_wallJump u v 0 0).2.1

-- tier: T1
private lemma cross3_anticomm (u v : Euc 3) : cross3 u v = -cross3 v u := by
  ext i; fin_cases i <;> simp [cross3] <;> ring

-- tier: T1
private lemma cross3_zero_right (u : Euc 3) : cross3 u 0 = 0 := by
  ext i; fin_cases i <;> simp [cross3]

-- tier: T1
private lemma cross3_left_bac_cab (a b c : Euc 3) :
    cross3 (cross3 a b) c = ⟪c, a⟫ • b - ⟪c, b⟫ • a := by
  rw [cross3_anticomm, cross3_cross3]; module

-- tier: T2
/-- Incenter-plane Euclidean geometry for a canonical 3-cycle: builds the unit normal `ν`,
signed height `d ∈ [0, 1)`, incircle radius squared `r_sq = 1 - d^2 > 0`, proves the 3 closed
primal caps cover the intersection circle `{u ∈ S^2 : ⟪ν, u⟫ = d}`, and rules out any off-cycle
vertex lying on the incenter plane `{y : ⟪ν, y - C.c⟫ = C.r_mid * d}`. -/
private lemma threeCycle_incenter_geom {P : ConvexPolytope 3}
    (C : CanonicalMidsphere3 P) (hseg : C.HasEdgeSegmentTangency)
    (w : Fin 3 → C.P_can.Vertex)
    (hadj01 : C.P_can.oneSkeleton.Adj (w 0) (w 1))
    (hadj12 : C.P_can.oneSkeleton.Adj (w 1) (w 2))
    (hadj20 : C.P_can.oneSkeleton.Adj (w 2) (w 0))
    (x : Fin 3 → Euc 3) (hx_def : ∀ i : Fin 3, x i = C.r_mid⁻¹ • ((w i).1 - C.c)) :
    let t := fun i : Fin 3 ↦ C.canTangentLen (w i)
    let r_sq : ℝ := t 0 * t 1 * t 2 / (t 0 + t 1 + t 2)
    let p_inc : Euc 3 :=
      (2 * (t 0 + t 1 + t 2))⁻¹ •
        ((t 1 + t 2) • x 0 + (t 2 + t 0) • x 1 + (t 0 + t 1) • x 2)
    ∃ (ν : Euc 3) (d : ℝ),
      ‖ν‖ = 1 ∧ 0 ≤ d ∧ d < 1 ∧ 0 < r_sq ∧ d ^ 2 = 1 - r_sq ∧
      p_inc = d • ν ∧
      0 < ‖cross3 (x 1 - x 0) (x 2 - x 0)‖ ∧
      cross3 ((w 1).1 - (w 0).1) ((w 2).1 - (w 0).1) ≠ 0 ∧
      (∀ i : Fin 3, ⟪ν, x i⟫ = d) ∧
      (∀ i : Fin 3, ⟪ν, (w i).1 - C.c⟫ = C.r_mid * d) ∧
      (∀ z : C.P_can.Vertex, z ∉ Finset.univ.image w → ⟪ν, z.1 - C.c⟫ ≠ C.r_mid * d) := by
  dsimp only
  have hr_pos := C.r_mid_pos
  let t (i : Fin 3) : ℝ := C.canTangentLen (w i)
  have ht_pos : ∀ i : Fin 3, 0 < t i := fun i ↦ C.canTangentLen_pos (w i)
  have hx_norm_sq : ∀ i : Fin 3, ‖x i‖ ^ 2 = 1 + t i ^ 2 := fun i ↦ by
    rw [hx_def i]; dsimp [t]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos, mul_pow, inv_pow,
      C.vertex_sub_center_norm_eq (w i), mul_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 hr_pos.ne'),
      ← C.one_add_sq_canTangentLen (w i)]
  have hx_sub_norm : ∀ {i j : Fin 3}, C.P_can.oneSkeleton.Adj (w i) (w j) →
      ‖x i - x j‖ = t i + t j := by
    intro i j hadj
    rw [hx_def i, hx_def j]; dsimp [t]
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hr_pos, C.edge_len_eq_r_mid_mul_add_canTangentLen hseg hadj,
      inv_mul_cancel_left₀ hr_pos.ne']
  have hx_inner : ∀ {i j : Fin 3}, i ≠ j → ⟪x i, x j⟫ = 1 - t i * t j := by
    intro i j hij
    have hadj : C.P_can.oneSkeleton.Adj (w i) (w j) := by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hadj01
      · exact hadj20.symm
      · exact hadj01.symm
      · exact (hij rfl).elim
      · exact hadj12
      · exact hadj20
      · exact hadj12.symm
      · exact (hij rfl).elim
    have hsq := norm_sub_sq_real (x i) (x j)
    rw [hx_sub_norm hadj, hx_norm_sq i, hx_norm_sq j] at hsq
    linarith only [hsq]
  have hS_pos : 0 < t 0 + t 1 + t 2 := by linarith only [ht_pos 0, ht_pos 1, ht_pos 2]
  set r_sq : ℝ := t 0 * t 1 * t 2 / (t 0 + t 1 + t 2)
  have hr_sq_pos : 0 < r_sq :=
    div_pos (mul_pos (mul_pos (ht_pos 0) (ht_pos 1)) (ht_pos 2)) hS_pos
  set d_sq : ℝ := 1 - r_sq
  let p_inc : Euc 3 :=
    (2 * (t 0 + t 1 + t 2))⁻¹ •
      ((t 1 + t 2) • x 0 + (t 2 + t 0) • x 1 + (t 0 + t 1) • x 2)
  have hp_inc_dot : ∀ i : Fin 3, ⟪p_inc, x i⟫ = d_sq := by
    intro i; dsimp [p_inc, d_sq, r_sq]
    rw [real_inner_smul_left, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left]
    rcases fin3_cases i with rfl | rfl | rfl
    · rw [real_inner_self_eq_norm_sq, hx_norm_sq 0, hx_inner (by decide : (1 : Fin 3) ≠ 0),
        hx_inner (by decide : (2 : Fin 3) ≠ 0)]
      field_simp [hS_pos.ne']; ring
    · rw [hx_inner (by decide : (0 : Fin 3) ≠ 1), real_inner_self_eq_norm_sq, hx_norm_sq 1,
        hx_inner (by decide : (2 : Fin 3) ≠ 1)]
      field_simp [hS_pos.ne']; ring
    · rw [hx_inner (by decide : (0 : Fin 3) ≠ 2), hx_inner (by decide : (1 : Fin 3) ≠ 2),
        real_inner_self_eq_norm_sq, hx_norm_sq 2]
      field_simp [hS_pos.ne']; ring
  have hp_inc_norm_sq : ‖p_inc‖ ^ 2 = d_sq := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => arg 2; dsimp only [p_inc]
    rw [inner_smul_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, hp_inc_dot 0, hp_inc_dot 1, hp_inc_dot 2]
    field_simp [hS_pos.ne']; ring
  have hd_sq_nn : 0 ≤ d_sq := hp_inc_norm_sq ▸ sq_nonneg ‖p_inc‖
  set d : ℝ := Real.sqrt d_sq
  have hd_nn : 0 ≤ d := Real.sqrt_nonneg _
  have hd_sq_eq : d ^ 2 = d_sq := Real.sq_sqrt hd_sq_nn
  have hd_lt1 : d < 1 := by
    have hd_sq_eq' : d ^ 2 = 1 - r_sq := hd_sq_eq
    nlinarith only [hd_sq_eq', hr_sq_pos, hd_nn]
  set e1 : Euc 3 := x 1 - x 0
  set e2 : Euc 3 := x 2 - x 0
  have he1_sq : ‖e1‖ ^ 2 = (t 0 + t 1) ^ 2 := by rw [hx_sub_norm hadj01.symm]; ring
  have he2_sq : ‖e2‖ ^ 2 = (t 0 + t 2) ^ 2 := by rw [hx_sub_norm hadj20]; ring
  have he12_dot : ⟪e1, e2⟫ = t 0 ^ 2 + t 0 * t 1 + t 0 * t 2 - t 1 * t 2 := by
    dsimp [e1, e2]
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      hx_inner (by decide : (1 : Fin 3) ≠ 2), hx_inner (by decide : (1 : Fin 3) ≠ 0),
      hx_inner (by decide : (0 : Fin 3) ≠ 2), real_inner_self_eq_norm_sq, hx_norm_sq 0]
    ring
  have hcross_x_sq : ‖cross3 e1 e2‖ ^ 2 = 4 * (t 0 + t 1 + t 2) * t 0 * t 1 * t 2 := by
    rw [cross3_norm_sq, he1_sq, he2_sq, he12_dot]; ring
  have hcross_x_pos : 0 < ‖cross3 e1 e2‖ := by
    have h4 : 0 < 4 * (t 0 + t 1 + t 2) * t 0 * t 1 * t 2 := by
      have := ht_pos 0; have := ht_pos 1; have := ht_pos 2; positivity
    exact lt_of_not_ge fun hle ↦ by
      nlinarith only [hle, h4, hcross_x_sq, norm_nonneg (cross3 e1 e2)]
  have hcross_w_ne : cross3 ((w 1).1 - (w 0).1) ((w 2).1 - (w 0).1) ≠ 0 := by
    intro h0
    have h1 : cross3 e1 e2 = (C.r_mid⁻¹ * C.r_mid⁻¹) •
        cross3 ((w 1).1 - (w 0).1) ((w 2).1 - (w 0).1) := by
      have hs1 : e1 = C.r_mid⁻¹ • ((w 1).1 - (w 0).1) := by
        dsimp [e1]; rw [hx_def 1, hx_def 0, ← smul_sub, sub_sub_sub_cancel_right]
      have hs2 : e2 = C.r_mid⁻¹ • ((w 2).1 - (w 0).1) := by
        dsimp [e2]; rw [hx_def 2, hx_def 0, ← smul_sub, sub_sub_sub_cancel_right]
      rw [hs1, hs2]; ext m; fin_cases m <;> simp [cross3] <;> ring
    rw [h0, smul_zero] at h1
    rw [h1, norm_zero] at hcross_x_pos
    exact lt_irrefl 0 hcross_x_pos
  let ν : Euc 3 :=
    if 0 < d then d⁻¹ • p_inc else ‖cross3 e1 e2‖⁻¹ • cross3 e1 e2
  have hν_norm : ‖ν‖ = 1 := by
    dsimp [ν]; split_ifs with hd0
    · have hp_n : ‖p_inc‖ = d := by
        nlinarith only [hp_inc_norm_sq, hd_sq_eq, norm_nonneg p_inc, hd_nn]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hd0, hp_n, inv_mul_cancel₀ hd0.ne']
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hcross_x_pos,
        inv_mul_cancel₀ hcross_x_pos.ne']
  have hν_dot_x : ∀ i : Fin 3, ⟪ν, x i⟫ = d := by
    intro i; dsimp [ν]; split_ifs with hd0
    · rw [real_inner_smul_left, hp_inc_dot i, ← hd_sq_eq]; field_simp [hd0.ne']
    · have hd_eq0 : d = 0 := le_antisymm (not_lt.mp hd0) hd_nn
      have hdsq0 : d_sq = 0 := by rw [← hd_sq_eq, hd_eq0]; norm_num
      have hp0 : p_inc = 0 := by
        rw [hdsq0] at hp_inc_norm_sq
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp_inc_norm_sq)
      have horth1 : ⟪cross3 e1 e2, x 1⟫ = ⟪cross3 e1 e2, x 0⟫ := by
        have h := cross3_inner_left e1 e2
        rw [inner_sub_right] at h; linarith only [h]
      have horth2 : ⟪cross3 e1 e2, x 2⟫ = ⟪cross3 e1 e2, x 0⟫ := by
        have h := cross3_inner_right e1 e2
        rw [inner_sub_right] at h; linarith only [h]
      have hdot0 : ⟪cross3 e1 e2, x 0⟫ = 0 := by
        have hp_dot : ⟪cross3 e1 e2, p_inc⟫ = 0 := by rw [hp0, inner_zero_right]
        dsimp [p_inc] at hp_dot
        rw [inner_smul_right, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, horth1, horth2] at hp_dot
        have hcomb : (2 * (t 0 + t 1 + t 2))⁻¹ *
            ((t 1 + t 2) * ⟪cross3 e1 e2, x 0⟫ + (t 2 + t 0) * ⟪cross3 e1 e2, x 0⟫ +
              (t 0 + t 1) * ⟪cross3 e1 e2, x 0⟫) = ⟪cross3 e1 e2, x 0⟫ := by
          field_simp [hS_pos.ne']; ring
        linarith only [hp_dot, hcomb]
      rw [real_inner_smul_left, hd_eq0]
      rcases fin3_cases i with rfl | rfl | rfl
      · rw [hdot0, mul_zero]
      · rw [horth1, hdot0, mul_zero]
      · rw [horth2, hdot0, mul_zero]
  have hp_inc_eq_dν : p_inc = d • ν := by
    dsimp [ν]; split_ifs with hd0
    · rw [smul_smul, mul_inv_cancel₀ hd0.ne', one_smul]
    · have hd_eq0 : d = 0 := le_antisymm (not_lt.mp hd0) hd_nn
      have hdsq0 : d_sq = 0 := by rw [← hd_sq_eq, hd_eq0]; norm_num
      rw [hdsq0] at hp_inc_norm_sq
      rw [hd_eq0, zero_smul]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hp_inc_norm_sq)
  have hν_dot_w : ∀ i : Fin 3, ⟪ν, (w i).1 - C.c⟫ = C.r_mid * d := fun i ↦ by
    have hwi : (w i).1 - C.c = C.r_mid • x i := by
      rw [hx_def i, smul_inv_smul₀ hr_pos.ne']
    rw [hwi, inner_smul_right, hν_dot_x i]
  have hcirc_cov : ∀ u : RoundSphere 2 (0 : Euc 3) 1, ⟪ν, u.coeEuc⟫ = d →
      ∃ i : Fin 3, u ∈ C.unitPrimalClosedCap (w i) := by
    intro u hu_d
    have hu_n : ‖u.coeEuc‖ = 1 := norm_coeEuc_unitSphere u
    have hν_orth_e1 : ⟪ν, e1⟫ = 0 := by
      dsimp [e1]; rw [inner_sub_right, hν_dot_x 1, hν_dot_x 0, sub_self]
    have hν_orth_e2 : ⟪ν, e2⟫ = 0 := by
      dsimp [e2]; rw [inner_sub_right, hν_dot_x 2, hν_dot_x 0, sub_self]
    have hdet_pos : 0 < ‖e1‖ ^ 2 * ‖e2‖ ^ 2 - ⟪e1, e2⟫ ^ 2 := by
      rw [← cross3_norm_sq]; exact sq_pos_of_pos hcross_x_pos
    set D := ‖e1‖ ^ 2 * ‖e2‖ ^ 2 - ⟪e1, e2⟫ ^ 2
    set a1 := (‖e2‖ ^ 2 * ⟪u.coeEuc - x 0, e1⟫ - ⟪e1, e2⟫ * ⟪u.coeEuc - x 0, e2⟫) / D
    set a2 := (‖e1‖ ^ 2 * ⟪u.coeEuc - x 0, e2⟫ - ⟪e1, e2⟫ * ⟪u.coeEuc - x 0, e1⟫) / D
    set a0 := 1 - a1 - a2
    have hu_aff : u.coeEuc = a0 • x 0 + a1 • x 1 + a2 • x 2 := by
      set diff : Euc 3 := u.coeEuc - (a0 • x 0 + a1 • x 1 + a2 • x 2)
      have hdiff_eq : diff = (u.coeEuc - x 0) - (a1 • e1 + a2 • e2) := by
        dsimp [diff, a0, e1, e2]; module
      have hD_ne : D ≠ 0 := hdet_pos.ne'
      have hd_e1 : ⟪diff, e1⟫ = 0 := by
        rw [hdiff_eq, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, real_inner_comm e1 e2]
        dsimp only [a1, a2]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, sub_eq_zero, eq_div_iff hD_ne]
        dsimp only [D]; ring
      have hd_e2 : ⟪diff, e2⟫ = 0 := by
        rw [hdiff_eq, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq]
        dsimp only [a1, a2]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, sub_eq_zero, eq_div_iff hD_ne]
        dsimp only [D]; ring
      have hd_ν : ⟪diff, ν⟫ = 0 := by
        rw [hdiff_eq, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          inner_sub_left, real_inner_comm ν u.coeEuc, real_inner_comm ν (x 0),
          real_inner_comm ν e1, real_inner_comm ν e2, hu_d, hν_dot_x 0, hν_orth_e1, hν_orth_e2]
        ring
      have hdiff_cross : cross3 (cross3 e1 e2) diff = 0 := by
        rw [cross3_left_bac_cab, hd_e1, hd_e2, zero_smul, zero_smul, sub_zero]
      have hν_cross : cross3 (cross3 e1 e2) ν = 0 := by
        rw [cross3_left_bac_cab, hν_orth_e1, hν_orth_e2, zero_smul, zero_smul, sub_zero]
      have hν_dot_c_ne : ⟪cross3 e1 e2, ν⟫ ≠ 0 := by
        intro h0
        have hsq := cross3_norm_sq (cross3 e1 e2) ν
        rw [hν_cross, norm_zero, zero_pow (by decide), hν_norm, one_pow, mul_one, h0,
          zero_pow (by decide), sub_zero] at hsq
        nlinarith only [hsq, sq_pos_of_pos hcross_x_pos]
      have hdiff_zero : diff = 0 := by
        have hsq1 := cross3_norm_sq (cross3 e1 e2) diff
        rw [hdiff_cross, norm_zero, zero_pow (by decide)] at hsq1
        have hdot_c : ⟪cross3 e1 e2, diff⟫ = 0 := by
          have hpar : ‖cross3 e1 e2‖ ^ 2 • ν = ⟪cross3 e1 e2, ν⟫ • cross3 e1 e2 := by
            have h2 : cross3 ν (cross3 e1 e2) = 0 := by
              rw [cross3_anticomm, hν_cross, neg_zero]
            have h3 := cross3_cross3 (cross3 e1 e2) ν (cross3 e1 e2)
            rw [h2, cross3_zero_right, real_inner_self_eq_norm_sq] at h3
            exact sub_eq_zero.mp h3.symm
          have hin := congrArg (fun z ↦ ⟪z, diff⟫) hpar
          rw [real_inner_smul_left, real_inner_smul_left, real_inner_comm diff ν, hd_ν,
            mul_zero] at hin
          exact (mul_eq_zero.mp hin.symm).resolve_left hν_dot_c_ne
        rw [hdot_c, zero_pow (by decide), sub_zero] at hsq1
        have hdn2 : ‖diff‖ ^ 2 = 0 :=
          (mul_eq_zero.mp hsq1.symm).resolve_left (sq_pos_of_pos hcross_x_pos).ne'
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hdn2)
      exact sub_eq_zero.mp hdiff_zero
    have hcoeff_nn : ∀ (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
        (ci cj ck : ℝ), ci + cj + ck = 1 → u.coeEuc = ci • x i + cj • x j + ck • x k →
        0 ≤ ci := by
      intro i j k hij hik hjk ci cj ck hsum hu_eq
      have htj := ht_pos j; have htk := ht_pos k; have hti := ht_pos i
      have hjk_pos : 0 < t j + t k := add_pos htj htk
      let m_jk : Euc 3 := (t j + t k)⁻¹ • (t k • x j + t j • x k)
      have hm_norm_sq : ‖m_jk‖ ^ 2 = 1 := by
        dsimp [m_jk]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hjk_pos, mul_pow, inv_pow,
          norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos htk, abs_of_pos htj, mul_pow, mul_pow, hx_norm_sq j, hx_norm_sq k,
          real_inner_smul_left, inner_smul_right, hx_inner hjk]
        field_simp [hjk_pos.ne']; ring
      have hm_pinc : ⟪m_jk, p_inc⟫ = d_sq := by
        dsimp [m_jk]
        rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_comm p_inc (x j), real_inner_comm p_inc (x k), hp_inc_dot j, hp_inc_dot k]
        field_simp [hjk_pos.ne']; ring
      have hm_xi : ⟪m_jk, x i⟫ = 1 - 2 * t i * t j * t k / (t j + t k) := by
        dsimp [m_jk]
        rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          hx_inner hij.symm, hx_inner hik.symm]
        field_simp [hjk_pos.ne']; ring
      have hm_xj : ⟪m_jk, x j⟫ = 1 := by
        dsimp [m_jk]
        rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, hx_norm_sq j, hx_inner hjk.symm]
        field_simp [hjk_pos.ne']; ring
      have hm_xk : ⟪m_jk, x k⟫ = 1 := by
        dsimp [m_jk]
        rw [real_inner_smul_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          hx_inner hjk, real_inner_self_eq_norm_sq, hx_norm_sq k]
        field_simp [hjk_pos.ne']; ring
      set q := p_inc - m_jk
      have hq_norm_sq : ‖q‖ ^ 2 = r_sq := by
        dsimp [q]
        rw [norm_sub_sq_real, hp_inc_norm_sq, hm_norm_sq, real_inner_comm m_jk p_inc, hm_pinc]
        dsimp [d_sq]; ring
      have hq_xj : ⟪q, x j - m_jk⟫ = 0 := by
        dsimp [q]
        rw [inner_sub_left, inner_sub_right, inner_sub_right, hp_inc_dot j,
          real_inner_comm m_jk p_inc, hm_pinc, hm_xj, real_inner_self_eq_norm_sq, hm_norm_sq]
        ring
      have hq_xk : ⟪q, x k - m_jk⟫ = 0 := by
        dsimp [q]
        rw [inner_sub_left, inner_sub_right, inner_sub_right, hp_inc_dot k,
          real_inner_comm m_jk p_inc, hm_pinc, hm_xk, real_inner_self_eq_norm_sq, hm_norm_sq]
        ring
      have hq_xi : ⟪q, x i - m_jk⟫ = 2 * t i * t j * t k / (t j + t k) := by
        dsimp [q]
        rw [inner_sub_left, inner_sub_right, inner_sub_right, hp_inc_dot i,
          real_inner_comm m_jk p_inc, hm_pinc, hm_xi, real_inner_self_eq_norm_sq, hm_norm_sq]
        ring
      have hu_pinc_sq : ‖u.coeEuc - p_inc‖ ^ 2 = r_sq := by
        rw [norm_sub_sq_real, hu_n, one_pow, hp_inc_norm_sq, hp_inc_eq_dν, inner_smul_right,
          real_inner_comm ν u.coeEuc, hu_d]
        have hdd : d * d = 1 - r_sq := by rw [← sq, hd_sq_eq]
        dsimp only [d_sq]; linarith only [hdd]
      have hq_u_nn : 0 ≤ ⟪q, u.coeEuc - m_jk⟫ := by
        have hdecomp : u.coeEuc - m_jk = (u.coeEuc - p_inc) + q := by dsimp [q]; abel
        rw [hdecomp, inner_add_right, real_inner_self_eq_norm_sq]
        have hcs := abs_real_inner_le_norm q (u.coeEuc - p_inc)
        have h1 := (abs_le.mp hcs).1
        have hnorm_eq : ‖q‖ = ‖u.coeEuc - p_inc‖ := by
          nlinarith only [hq_norm_sq, hu_pinc_sq, norm_nonneg q, norm_nonneg (u.coeEuc - p_inc)]
        rw [← hnorm_eq, ← sq] at h1
        linarith only [h1]
      have hq_u_val : ⟪q, u.coeEuc - m_jk⟫ = ci * (2 * t i * t j * t k / (t j + t k)) := by
        have hlin : u.coeEuc - m_jk =
            ci • (x i - m_jk) + cj • (x j - m_jk) + ck • (x k - m_jk) := by
          rw [hu_eq]
          calc ci • x i + cj • x j + ck • x k - m_jk
              = ci • x i + cj • x j + ck • x k - (ci + cj + ck) • m_jk := by rw [hsum, one_smul]
            _ = _ := by module
        rw [hlin, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, hq_xi, hq_xj, hq_xk]
        ring
      rw [hq_u_val] at hq_u_nn
      exact nonneg_of_mul_nonneg_left hq_u_nn (by positivity)
    have ha0_nn : 0 ≤ a0 :=
      hcoeff_nn 0 1 2 (by decide) (by decide) (by decide) a0 a1 a2 (by dsimp [a0]; ring) hu_aff
    have ha1_nn : 0 ≤ a1 :=
      hcoeff_nn 1 0 2 (by decide) (by decide) (by decide) a1 a0 a2 (by dsimp [a0]; ring)
        (by rw [hu_aff]; abel)
    have ha2_nn : 0 ≤ a2 :=
      hcoeff_nn 2 0 1 (by decide) (by decide) (by decide) a2 a0 a1 (by dsimp [a0]; ring)
        (by rw [hu_aff]; abel)
    have hsum1 : a0 * ⟪u.coeEuc, x 0⟫ + a1 * ⟪u.coeEuc, x 1⟫ + a2 * ⟪u.coeEuc, x 2⟫ = 1 := by
      have h1 : ⟪u.coeEuc, a0 • x 0 + a1 • x 1 + a2 • x 2⟫ = 1 := by
        rw [← hu_aff, real_inner_self_eq_norm_sq, hu_n, one_pow]
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right] at h1
      exact h1
    have hex1 : ∃ i : Fin 3, 1 ≤ ⟪u.coeEuc, x i⟫ := by
      by_contra hlt; push Not at hlt
      have h0 := hlt 0; have h1 := hlt 1; have h2 := hlt 2
      have hsum_a : a0 + a1 + a2 = 1 := by dsimp [a0]; ring
      have hmul0 : a0 * ⟪u.coeEuc, x 0⟫ ≤ a0 := mul_le_of_le_one_right ha0_nn h0.le
      have hmul1 : a1 * ⟪u.coeEuc, x 1⟫ ≤ a1 := mul_le_of_le_one_right ha1_nn h1.le
      have hmul2 : a2 * ⟪u.coeEuc, x 2⟫ ≤ a2 := mul_le_of_le_one_right ha2_nn h2.le
      rcases eq_or_lt_of_le ha0_nn with ha0z | ha0p
      · rcases eq_or_lt_of_le ha1_nn with ha1z | ha1p
        · have ha2p : 0 < a2 := by linarith only [hsum_a, ha0z, ha1z]
          have : a2 * ⟪u.coeEuc, x 2⟫ < a2 := (mul_lt_iff_lt_one_right ha2p).mpr h2
          linarith only [hsum1, hsum_a, hmul0, hmul1, this]
        · have : a1 * ⟪u.coeEuc, x 1⟫ < a1 := (mul_lt_iff_lt_one_right ha1p).mpr h1
          linarith only [hsum1, hsum_a, hmul0, hmul2, this]
      · have : a0 * ⟪u.coeEuc, x 0⟫ < a0 := (mul_lt_iff_lt_one_right ha0p).mpr h0
        linarith only [hsum1, hsum_a, hmul1, hmul2, this]
    obtain ⟨i, hi⟩ := hex1
    refine ⟨i, (C.scaleHomeomorph_mem_primalClosedCap_iff (w i) u).mp ?_⟩
    show C.r_mid ^ 2 ≤ ⟪(RoundSphere.scaleHomeomorph 2 C.c hr_pos u).coeEuc - C.c, (w i).1 - C.c⟫
    have hsc : (RoundSphere.scaleHomeomorph 2 C.c hr_pos u).coeEuc - C.c = C.r_mid • u.coeEuc := by
      change (C.c + C.r_mid • u.coeEuc) - C.c = _; exact add_sub_cancel_left C.c _
    have hwi : (w i).1 - C.c = C.r_mid • x i := by rw [hx_def i, smul_inv_smul₀ hr_pos.ne']
    rw [hsc, hwi, real_inner_smul_left, inner_smul_right]
    nlinarith only [hi, sq_pos_of_pos hr_pos]
  have hoff_ne : ∀ z : C.P_can.Vertex, z ∉ Finset.univ.image w → ⟪ν, z.1 - C.c⟫ ≠ C.r_mid * d := by
    intro z hz heq
    set v : Euc 3 := C.r_mid⁻¹ • (z.1 - C.c)
    have hv_norm : 1 < ‖v‖ := by
      dsimp [v]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos,
        C.vertex_sub_center_norm_eq z, inv_mul_cancel_left₀ hr_pos.ne']
      have := C.sq_canTangentLen z
      nlinarith only [this, C.canTangentLen_pos z, C.canVertexNormRatio_pos z]
    have hv_dot : ⟪ν, v⟫ = d := by
      dsimp [v]; rw [inner_smul_right, heq, inv_mul_cancel_left₀ hr_pos.ne']
    set vp : Euc 3 := v - p_inc
    have hvp_sq : r_sq < ‖vp‖ ^ 2 := by
      dsimp [vp]
      rw [norm_sub_sq_real, hp_inc_norm_sq, hp_inc_eq_dν, inner_smul_right,
        real_inner_comm ν v, hv_dot]
      have hdd : d * d = 1 - r_sq := by rw [← sq, hd_sq_eq]
      dsimp only [d_sq]; nlinarith only [hdd, hv_norm]
    have hvp_pos : 0 < ‖vp‖ :=
      lt_of_not_ge fun hle ↦ by nlinarith only [hle, hvp_sq, hr_sq_pos, norm_nonneg vp]
    let u_vec : Euc 3 := p_inc + (Real.sqrt r_sq / ‖vp‖) • vp
    have hvp_orth : ⟪ν, vp⟫ = 0 := by
      dsimp [vp]; rw [inner_sub_right, hv_dot, hp_inc_eq_dν, inner_smul_right,
        real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one, sub_self]
    have hp_orth : ⟪p_inc, vp⟫ = 0 := by
      rw [hp_inc_eq_dν, real_inner_smul_left, hvp_orth, mul_zero]
    have hu_norm : ‖u_vec‖ = 1 := by
      have hsq : ‖u_vec‖ ^ 2 = 1 := by
        dsimp [u_vec]
        rw [norm_add_sq_real, hp_inc_norm_sq, norm_smul, Real.norm_eq_abs,
          abs_of_pos (div_pos (Real.sqrt_pos.mpr hr_sq_pos) hvp_pos),
          div_mul_cancel₀ _ hvp_pos.ne', Real.sq_sqrt hr_sq_pos.le,
          inner_smul_right, hp_orth, mul_zero, mul_zero, add_zero]
        dsimp [d_sq]; ring
      nlinarith only [hsq, norm_nonneg u_vec]
    let u : RoundSphere 2 (0 : Euc 3) 1 := mkUnitSphere u_vec hu_norm
    have hu_d : ⟪ν, u.coeEuc⟫ = d := by
      change ⟪ν, u_vec⟫ = d
      dsimp [u_vec]
      rw [inner_add_right, hp_inc_eq_dν, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one, hvp_orth, mul_zero, add_zero]
    have hu_open_z : u ∈ C.unitPrimalOpenCap z := by
      refine (C.scaleHomeomorph_mem_primalOpenCap_iff z u).mp ?_
      show C.r_mid ^ 2 < ⟪(RoundSphere.scaleHomeomorph 2 C.c hr_pos u).coeEuc - C.c, z.1 - C.c⟫
      have hsc : (RoundSphere.scaleHomeomorph 2 C.c hr_pos u).coeEuc - C.c = C.r_mid • u_vec := by
        change (C.c + C.r_mid • u_vec) - C.c = _; exact add_sub_cancel_left C.c _
      have hz_eq : z.1 - C.c = C.r_mid • v := by dsimp [v]; rw [smul_inv_smul₀ hr_pos.ne']
      rw [hsc, hz_eq, real_inner_smul_left, inner_smul_right]
      have hdot_gt1 : 1 < ⟪u_vec, v⟫ := by
        have hv_decomp : v = p_inc + vp := by dsimp [vp]; abel
        conv_rhs => rw [hv_decomp]
        dsimp [u_vec]
        rw [inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
          hp_inc_norm_sq, hp_orth, real_inner_smul_left, real_inner_smul_left,
          real_inner_comm p_inc vp, hp_orth, mul_zero, add_zero, zero_add,
          real_inner_self_eq_norm_sq]
        have hmul : Real.sqrt r_sq / ‖vp‖ * ‖vp‖ ^ 2 = Real.sqrt r_sq * ‖vp‖ := by
          field_simp [hvp_pos.ne']
        rw [hmul]
        have hgt : Real.sqrt r_sq < ‖vp‖ := by
          rw [← Real.sqrt_sq hvp_pos.le]; exact Real.sqrt_lt_sqrt hr_sq_pos.le hvp_sq
        have hprod : r_sq < Real.sqrt r_sq * ‖vp‖ := by
          calc r_sq = Real.sqrt r_sq * Real.sqrt r_sq := (Real.mul_self_sqrt hr_sq_pos.le).symm
            _ < Real.sqrt r_sq * ‖vp‖ := mul_lt_mul_of_pos_left hgt (Real.sqrt_pos.mpr hr_sq_pos)
        dsimp only [d_sq]; linarith only [hprod]
      nlinarith only [hdot_gt1, sq_pos_of_pos hr_pos]
    obtain ⟨i, hi_closed⟩ := hcirc_cov u hu_d
    have hzne : z ≠ w i := fun h ↦ hz (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact Set.disjoint_left.mp
      (C.unitPrimalOpenCap_disjoint_closedCap hseg hzne) hu_open_z hi_closed
  exact ⟨ν, d, hν_norm, hd_nn, hd_lt1, hr_sq_pos, hd_sq_eq, hp_inc_eq_dν, hcross_x_pos,
    hcross_w_ne, hν_dot_x, hν_dot_w, hoff_ne⟩

-- tier: T2
/-- Preconnectedness of an open spherical cap `{u : S^2 | d < ⟪ν, u⟫}` (`0 ≤ d < 1`) and
nonempty intersection with the open primal cap of any vertex with `C.r_mid * d < ⟪ν, z - c⟫`. -/
private lemma threeCycle_openCap_preconn {P : ConvexPolytope 3}
    (C : CanonicalMidsphere3 P) (ν : Euc 3) (d : ℝ)
    (hν_norm : ‖ν‖ = 1) (hd_nn : 0 ≤ d) (hd_lt1 : d < 1) :
    let D_open : Set (RoundSphere 2 (0 : Euc 3) 1) := {u | d < ⟪ν, u.coeEuc⟫}
    IsOpen D_open ∧ IsPreconnected D_open ∧ mkUnitSphere ν hν_norm ∈ D_open ∧
    ∀ z : C.P_can.Vertex, C.r_mid * d < ⟪ν, z.1 - C.c⟫ →
      (C.unitPrimalOpenCap z ∩ D_open).Nonempty := by
  dsimp only
  have hr_pos := C.r_mid_pos
  set D_open : Set (RoundSphere 2 (0 : Euc 3) 1) := {u | d < ⟪ν, u.coeEuc⟫}
  set u_ν : RoundSphere 2 (0 : Euc 3) 1 := mkUnitSphere ν hν_norm
  have hD_open : IsOpen D_open :=
    isOpen_lt continuous_const (Continuous.inner continuous_const
      (continuous_subtype_val.comp (RoundSphere.homeomorphSphere 2 (0 : Euc 3) 1).continuous))
  have huν_mem : u_ν ∈ D_open := by
    show d < ⟪ν, ν⟫; rw [real_inner_self_eq_norm_sq, hν_norm, one_pow]; exact hd_lt1
  have hD_preconn : IsPreconnected D_open := by
    have hα_pos : 0 < Real.arccos d := by
      rw [← Real.arccos_one]; exact Real.arccos_lt_arccos (by linarith) hd_lt1 le_rfl
    have hα_le : Real.arccos d ≤ Real.pi / 2 := by
      rw [← Real.arccos_zero]; exact Real.arccos_le_arccos hd_nn
    have hball_eq : D_open = Metric.ball u_ν (Real.arccos d) := by
      ext u
      simp only [D_open, Set.mem_ofPred_eq, Metric.mem_ball, dist_unitSphere_eq_arccos, u_ν]
      change d < ⟪ν, u.coeEuc⟫ ↔ Real.arccos ⟪u.coeEuc, ν⟫ < Real.arccos d
      have hbd : -1 ≤ ⟪ν, u.coeEuc⟫ ∧ ⟪ν, u.coeEuc⟫ ≤ 1 := by
        have hcs := abs_real_inner_le_norm ν u.coeEuc
        rw [hν_norm, norm_coeEuc_unitSphere u, mul_one] at hcs; exact abs_le.mp hcs
      rw [real_inner_comm ν u.coeEuc]
      constructor
      · intro hlt; exact Real.arccos_lt_arccos (by linarith) hlt hbd.2
      · intro hlt
        have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _)
          (hα_le.trans (by linarith [Real.pi_pos])) hlt
        rwa [Real.cos_arccos hbd.1 hbd.2, Real.cos_arccos (by linarith) hd_lt1.le] at h1
    rw [hball_eq]
    intro U V hU hV hcov ⟨x1, hx1B, hx1U⟩ ⟨x2, hx2B, hx2V⟩
    have hseg_in : ∀ x ∈ Metric.ball u_ν (Real.arccos d),
        ∃ f : ℝ → RoundSphere 2 (0 : Euc 3) 1, ContinuousOn f (Set.Icc 0 1) ∧
          f 0 = u_ν ∧ f 1 = x ∧ Set.MapsTo f (Set.Icc 0 1) (Metric.ball u_ν (Real.arccos d)) := by
      intro x hx
      have hdx : dist x u_ν < Real.arccos d := Metric.mem_ball.mp hx
      have hdx_pi : dist u_ν x < Real.pi := by rw [dist_comm]; linarith [hα_le, Real.pi_pos]
      have hdot_nn : 0 ≤ ⟪u_ν.coeEuc, x.coeEuc⟫ := by
        have h1 : Real.cos (Real.pi / 2) ≤ Real.cos (dist u_ν x) :=
          Real.cos_le_cos_of_nonneg_of_le_pi dist_nonneg (by linarith [Real.pi_pos])
            (by rw [dist_comm]; linarith [hα_le])
        rw [Real.cos_pi_div_two, dist_unitSphere_eq_arccos, Real.cos_arccos (by
          have hcs := abs_real_inner_le_norm u_ν.coeEuc x.coeEuc
          rw [norm_coeEuc_unitSphere u_ν, norm_coeEuc_unitSphere x, mul_one] at hcs
          exact (abs_le.mp hcs).1) (by
          have hcs := abs_real_inner_le_norm u_ν.coeEuc x.coeEuc
          rw [norm_coeEuc_unitSphere u_ν, norm_coeEuc_unitSphere x, mul_one] at hcs
          exact (abs_le.mp hcs).2)] at h1
        exact h1
      let g (t : ℝ) : Euc 3 := (1 - t) • u_ν.coeEuc + t • x.coeEuc
      have hg_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < ‖g t‖ := fun t ht ↦ by
        have hsq : 0 < ‖g t‖ ^ 2 := by
          dsimp [g]
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            norm_coeEuc_unitSphere u_ν, norm_coeEuc_unitSphere x, mul_one, mul_one,
            sq_abs, sq_abs, real_inner_smul_left, inner_smul_right]
          have h1 : 0 < (1 - t) ^ 2 + t ^ 2 := by nlinarith [sq_nonneg (2 * t - 1)]
          have h2 : 0 ≤ 2 * ((1 - t) * (t * ⟪u_ν.coeEuc, x.coeEuc⟫)) := by
            have := ht.1; have := sub_nonneg.mpr ht.2; positivity
          linarith
        exact lt_of_not_ge fun hle ↦ by nlinarith [norm_nonneg (g t)]
      let f (t : ℝ) : RoundSphere 2 (0 : Euc 3) 1 :=
        let s := Set.projIcc (0 : ℝ) 1 zero_le_one t
        mkUnitSphere (‖g s‖⁻¹ • g s) (by
          have hp := hg_pos s s.2
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp, inv_mul_cancel₀ hp.ne'])
      have hf_cont : Continuous f := by
        have hs : Continuous (fun r : ℝ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one r : ℝ)) :=
          continuous_subtype_val.comp continuous_projIcc
        have hgc : Continuous (fun r : ℝ ↦ g (Set.projIcc (0 : ℝ) 1 zero_le_one r)) := by
          dsimp [g]; fun_prop
        have h1 : Continuous (fun r : ℝ ↦
            (‖g (Set.projIcc (0 : ℝ) 1 zero_le_one r)‖⁻¹ •
              g (Set.projIcc (0 : ℝ) 1 zero_le_one r) : Euc 3)) :=
          (hgc.norm.inv₀ fun r ↦ (hg_pos _ (Set.projIcc _ _ _ r).2).ne').smul hgc
        have h2 : Continuous (fun r : ℝ ↦
            (⟨‖g (Set.projIcc (0 : ℝ) 1 zero_le_one r)‖⁻¹ •
                g (Set.projIcc (0 : ℝ) 1 zero_le_one r),
              mem_sphere_zero_iff_norm.mpr (by
                have hp := hg_pos _ (Set.projIcc (0 : ℝ) 1 zero_le_one r).2
                rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hp,
                  inv_mul_cancel₀ hp.ne'])⟩ : Metric.sphere (0 : Euc 3) 1)) := h1.subtype_mk _
        exact (RoundSphere.homeomorphSphere 2 (0 : Euc 3) 1).symm.continuous.comp h2
      refine ⟨f, hf_cont.continuousOn, ?_, ?_, ?_⟩
      · apply RoundSphere.ext; apply Subtype.ext
        change ‖g (Set.projIcc (0 : ℝ) 1 zero_le_one 0)‖⁻¹ •
            g (Set.projIcc (0 : ℝ) 1 zero_le_one 0) = u_ν.coeEuc
        have h0 : (Set.projIcc (0 : ℝ) 1 zero_le_one 0 : ℝ) = 0 :=
          congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨le_rfl, zero_le_one⟩)
        rw [h0]; simp [g, norm_coeEuc_unitSphere u_ν]
      · apply RoundSphere.ext; apply Subtype.ext
        change ‖g (Set.projIcc (0 : ℝ) 1 zero_le_one 1)‖⁻¹ •
            g (Set.projIcc (0 : ℝ) 1 zero_le_one 1) = x.coeEuc
        have h1 : (Set.projIcc (0 : ℝ) 1 zero_le_one 1 : ℝ) = 1 :=
          congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨zero_le_one, le_rfl⟩)
        rw [h1]; simp [g, norm_coeEuc_unitSphere x]
      · intro t ht
        have hts : (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) = t :=
          congrArg Subtype.val (Set.projIcc_of_mem _ ht)
        have hmem_seg : f t ∈ sphereGeodSeg u_ν x :=
          ⟨t, ht, ‖g t‖⁻¹, inv_pos.mpr (hg_pos t ht), by
            change ‖g (Set.projIcc (0 : ℝ) 1 zero_le_one t)‖⁻¹ •
                g (Set.projIcc (0 : ℝ) 1 zero_le_one t) = _
            rw [hts]⟩
        have hadd := sphereGeodSeg_dist_add hdx_pi hmem_seg
        have hd_le : dist (f t) u_ν ≤ dist x u_ν := by
          rw [dist_comm (f t) u_ν, dist_comm x u_ν]; linarith [dist_nonneg (x := f t) (y := x)]
        exact Metric.mem_ball.mpr (hd_le.trans_lt hdx)
    obtain ⟨f1, hf1c, hf10, hf11, hf1m⟩ := hseg_in x1 hx1B
    obtain ⟨f2, hf2c, hf20, hf21, hf2m⟩ := hseg_in x2 hx2B
    by_cases huU : u_ν ∈ U
    · obtain ⟨z, ⟨t, ht, rfl⟩, hzU, hzV⟩ := (isPreconnected_Icc.image f2 hf2c) U V hU hV
        (by rintro _ ⟨t, ht, rfl⟩; exact hcov (hf2m ht))
        ⟨u_ν, ⟨0, ⟨le_rfl, zero_le_one⟩, hf20⟩, huU⟩
        ⟨x2, ⟨1, ⟨zero_le_one, le_rfl⟩, hf21⟩, hx2V⟩
      exact ⟨f2 t, hf2m ht, hzU, hzV⟩
    · have huB : u_ν ∈ Metric.ball u_ν (Real.arccos d) := by
        rw [Metric.mem_ball, dist_self]; exact hα_pos
      have huV : u_ν ∈ V := (hcov huB).resolve_left huU
      obtain ⟨z, ⟨t, ht, rfl⟩, hzU, hzV⟩ := (isPreconnected_Icc.image f1 hf1c) U V hU hV
        (by rintro _ ⟨t, ht, rfl⟩; exact hcov (hf1m ht))
        ⟨x1, ⟨1, ⟨zero_le_one, le_rfl⟩, hf11⟩, hx1U⟩
        ⟨u_ν, ⟨0, ⟨le_rfl, zero_le_one⟩, hf10⟩, huV⟩
      exact ⟨f1 t, hf1m ht, hzU, hzV⟩
  refine ⟨hD_open, hD_preconn, huν_mem, fun z hgt ↦ ?_⟩
  set v : Euc 3 := C.r_mid⁻¹ • (z.1 - C.c)
  have hv_gt : d < ⟪ν, v⟫ := by
    dsimp [v]; rw [inner_smul_right]; rw [inv_mul_eq_div, lt_div_iff₀ hr_pos]; linarith
  have hv_norm : 1 < ‖v‖ := by
    dsimp [v]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos,
      C.vertex_sub_center_norm_eq z, inv_mul_cancel_left₀ hr_pos.ne']
    have := C.sq_canTangentLen z; nlinarith [C.canTangentLen_pos z, C.canVertexNormRatio_pos z]
  by_cases hproj : d < ⟪ν, (C.unitProj z).coeEuc⟫
  · exact ⟨C.unitProj z,
      Metric.mem_ball.mpr (by rw [dist_self]; exact (C.canCapAngle_mem_Ioo z).1), hproj⟩
  · push Not at hproj
    have hproj_eq : ⟪ν, (C.unitProj z).coeEuc⟫ = ⟪ν, v⟫ / ‖v‖ := by
      simp only [CanonicalMidsphere3.coeEuc_unitProj, inner_smul_right, v, norm_smul,
        Real.norm_eq_abs, abs_inv, abs_of_pos hr_pos]
      field_simp [hr_pos.ne', (C.vertex_sub_center_norm_pos z).ne']
    rw [hproj_eq] at hproj
    have hd_pos : 0 < d := by
      by_contra hle; push Not at hle
      have hd0 : d = 0 := le_antisymm hle hd_nn
      rw [hd0] at hv_gt hproj
      have : 0 < ⟪ν, v⟫ / ‖v‖ := div_pos hv_gt (by linarith)
      linarith
    set r_sq := 1 - d ^ 2
    have hr_sq_pos : 0 < r_sq := by dsimp [r_sq]; nlinarith
    set v3 := ⟪ν, v⟫
    have hv3_pos : 0 < v3 := hd_pos.trans hv_gt
    set v_perp : Euc 3 := v - v3 • ν
    have hvp_orth : ⟪ν, v_perp⟫ = 0 := by
      dsimp only [v_perp]
      rw [inner_sub_right, real_inner_smul_right ν ν v3, real_inner_self_eq_norm_sq, hν_norm,
        one_pow, mul_one]
      dsimp only [v3]; ring
    have hvp_sq : ‖v_perp‖ ^ 2 = ‖v‖ ^ 2 - v3 ^ 2 := by
      dsimp only [v_perp]
      rw [norm_sub_sq_real, norm_smul v3 ν, Real.norm_eq_abs, hν_norm, mul_one,
        real_inner_smul_right v ν v3, real_inner_comm ν v, sq_abs]
      dsimp only [v3]; ring
    have hv_ge : v3 / d ≤ ‖v‖ := by
      rw [div_le_iff₀ hd_pos]
      have := (div_le_iff₀ (by linarith : 0 < ‖v‖)).mp hproj
      linarith
    have hvp_sq_ge : v3 ^ 2 * r_sq / d ^ 2 ≤ ‖v_perp‖ ^ 2 := by
      have hv2 : (v3 / d) ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (by positivity) hv_ge 2
      rw [hvp_sq]
      dsimp [r_sq]; rw [div_pow] at hv2
      have hd2_pos : 0 < d ^ 2 := sq_pos_of_pos hd_pos
      rw [div_le_iff₀ hd2_pos]
      have hmul := (div_le_iff₀ hd2_pos).mp hv2
      nlinarith
    have hvp_pos : 0 < ‖v_perp‖ := by
      have hpos_r : 0 < v3 ^ 2 * r_sq / d ^ 2 := by positivity
      exact lt_of_not_ge fun hle ↦ by nlinarith [norm_nonneg v_perp]
    have hvp_lb : v3 * Real.sqrt r_sq / d ≤ ‖v_perp‖ := by
      have hsq_l : (v3 * Real.sqrt r_sq / d) ^ 2 = v3 ^ 2 * r_sq / d ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt hr_sq_pos.le]
      nlinarith [hvp_sq_ge, hsq_l, norm_nonneg v_perp,
        (by positivity : 0 ≤ v3 * Real.sqrt r_sq / d)]
    have hdot0_gt1 : 1 < d * v3 + Real.sqrt r_sq * ‖v_perp‖ := by
      have h1 : v3 / d ≤ d * v3 + Real.sqrt r_sq * ‖v_perp‖ := by
        have h2 := mul_le_mul_of_nonneg_left hvp_lb (Real.sqrt_nonneg r_sq)
        have h3 : Real.sqrt r_sq * (v3 * Real.sqrt r_sq / d) = v3 * r_sq / d := by
          rw [mul_div_assoc', mul_comm v3, ← mul_assoc, Real.mul_self_sqrt hr_sq_pos.le,
            mul_comm r_sq]
        rw [h3] at h2
        have halg : d * v3 + v3 * (1 - d ^ 2) / d = v3 / d := by field_simp [hd_pos.ne']; ring
        dsimp [r_sq] at h2; linarith
      have hgt1 : 1 < v3 / d := (one_lt_div hd_pos).mpr hv_gt
      linarith
    let φ (s : ℝ) : ℝ := s * v3 + Real.sqrt (1 - s ^ 2) * ‖v_perp‖
    have hφ_cont : ContinuousAt φ d := by dsimp [φ]; fun_prop
    have hnhds : {s : ℝ | 1 < φ s} ∈ nhds d :=
      hφ_cont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hdot0_gt1)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
    set d' := d + min (δ / 2) ((1 - d) / 2)
    have hd'_gt : d < d' := by
      dsimp [d']; linarith [lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hd_lt1))]
    have hd'_lt1 : d' < 1 := by
      have : min (δ / 2) ((1 - d) / 2) ≤ (1 - d) / 2 := min_le_right _ _
      dsimp [d']; linarith
    have hd'_mem : d' ∈ Metric.ball d δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
      have : min (δ / 2) ((1 - d) / 2) ≤ δ / 2 := min_le_left _ _
      dsimp [d']; linarith
    have hφ_gt1 : 1 < φ d' := hδ_sub hd'_mem
    have hr'_pos : 0 < 1 - d' ^ 2 := by nlinarith
    let u_vec : Euc 3 := d' • ν + (Real.sqrt (1 - d' ^ 2) / ‖v_perp‖) • v_perp
    have hu_norm : ‖u_vec‖ = 1 := by
      have hsq : ‖u_vec‖ ^ 2 = 1 := by
        dsimp [u_vec]
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          hν_norm, mul_one, abs_of_pos (div_pos (Real.sqrt_pos.mpr hr'_pos) hvp_pos),
          div_mul_cancel₀ _ hvp_pos.ne', sq_abs, Real.sq_sqrt hr'_pos.le,
          real_inner_smul_left, inner_smul_right, hvp_orth, mul_zero, mul_zero, mul_zero,
          add_zero]
        ring
      nlinarith [norm_nonneg u_vec]
    let u : RoundSphere 2 (0 : Euc 3) 1 := mkUnitSphere u_vec hu_norm
    refine ⟨u, ?_, ?_⟩
    · refine (C.scaleHomeomorph_mem_primalOpenCap_iff z u).mp ?_
      show C.r_mid ^ 2 < ⟪(RoundSphere.scaleHomeomorph 2 C.c hr_pos u).coeEuc - C.c, z.1 - C.c⟫
      have hsc : (RoundSphere.scaleHomeomorph 2 C.c hr_pos u).coeEuc - C.c = C.r_mid • u_vec := by
        change (C.c + C.r_mid • u_vec) - C.c = _; exact add_sub_cancel_left C.c _
      have hz_eq : z.1 - C.c = C.r_mid • v := by dsimp [v]; rw [smul_inv_smul₀ hr_pos.ne']
      rw [hsc, hz_eq, real_inner_smul_left, inner_smul_right]
      have hdot_u : ⟪u_vec, v⟫ = φ d' := by
        have hv_de : v = v3 • ν + v_perp := by dsimp [v_perp]; abel
        rw [show ⟪u_vec, v⟫ = ⟪u_vec, v3 • ν + v_perp⟫ from congrArg (inner ℝ u_vec) hv_de]
        dsimp [u_vec, φ]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right]
        rw [real_inner_self_eq_norm_sq, hν_norm, one_pow, mul_one,
          hvp_orth, real_inner_comm ν v_perp, hvp_orth, real_inner_self_eq_norm_sq]
        field_simp [hvp_pos.ne']; ring
      rw [hdot_u]; nlinarith [sq_pos_of_pos hr_pos]
    · show d < ⟪ν, u_vec⟫
      dsimp [u_vec]
      rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
        hν_norm, one_pow, mul_one, hvp_orth, mul_zero, add_zero]
      exact hd'_gt

-- tier: T2
/-- `d = 0` branch of `threeCycle_incenter_jordan`: when the incenter plane passes through
`C.c`, the geodesic triangle `Γ` is the entire great circle `{⟪ν, u⟫ = 0}`, so `Ω_pos` equals the
open hemisphere `{⟪ν, u⟫ > 0}` and every vertex with `⟪ν, z - C.c⟫ < 0` lies in `Ω_neg`. -/
private lemma threeCycle_d0_lt_neg {P : ConvexPolytope 3}
    (C : CanonicalMidsphere3 P) (w : Fin 3 → C.P_can.Vertex)
    (x : Fin 3 → Euc 3) (hx_def : ∀ i : Fin 3, x i = C.r_mid⁻¹ • ((w i).1 - C.c))
    (ν : Euc 3) (hν_norm : ‖ν‖ = 1)
    (hcross_x_pos : 0 < ‖cross3 (x 1 - x 0) (x 2 - x 0)‖)
    (hν_dot_x : ∀ i : Fin 3, ⟪ν, x i⟫ = 0)
    (hν_dot_w : ∀ i : Fin 3, ⟪ν, (w i).1 - C.c⟫ = 0)
    (h0_comb : (C.canTangentLen (w 1) + C.canTangentLen (w 2)) • x 0 +
      (C.canTangentLen (w 2) + C.canTangentLen (w 0)) • x 1 +
      (C.canTangentLen (w 0) + C.canTangentLen (w 1)) • x 2 = 0)
    {Ω_pos Ω_neg : Set (RoundSphere 2 (0 : Euc 3) 1)}
    (hcnp : IsConnected Ω_pos)
    (hupn : (spherePolygonTrace (by decide : 0 < 3) (fun i ↦ C.unitProj (w i)))ᶜ = Ω_pos ∪ Ω_neg)
    (hD_open : IsOpen {u : RoundSphere 2 (0 : Euc 3) 1 | 0 < ⟪ν, u.coeEuc⟫})
    (hD_sub_p : {u : RoundSphere 2 (0 : Euc 3) 1 | 0 < ⟪ν, u.coeEuc⟫} ⊆ Ω_pos)
    (huν_mem : mkUnitSphere ν hν_norm ∈ {u : RoundSphere 2 (0 : Euc 3) 1 | 0 < ⟪ν, u.coeEuc⟫}) :
    ∀ z : C.P_can.Vertex, ⟪ν, z.1 - C.c⟫ < 0 → C.unitProj z ∈ Ω_neg := by
  have hr_pos := C.r_mid_pos
  set Γ := spherePolygonTrace (by decide : 0 < 3) (fun i ↦ C.unitProj (w i))
  set D_open : Set (RoundSphere 2 (0 : Euc 3) 1) := {u | 0 < ⟪ν, u.coeEuc⟫}
  set u_ν : RoundSphere 2 (0 : Euc 3) 1 := mkUnitSphere ν hν_norm
  set e1 : Euc 3 := x 1 - x 0
  set e2 : Euc 3 := x 2 - x 0
  let t (i : Fin 3) : ℝ := C.canTangentLen (w i)
  have ht_pos : ∀ i : Fin 3, 0 < t i := fun i ↦ C.canTangentLen_pos (w i)
  have hΓ_eq0 : ∀ u ∈ Γ, ⟪ν, u.coeEuc⟫ = 0 := by
    intro u hu; dsimp only [Γ, spherePolygonTrace] at hu; rw [Set.mem_iUnion] at hu
    obtain ⟨i, t_s, _, c0, _, hu_eq⟩ := hu
    rw [hu_eq, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right]
    have hdot0 : ∀ j : Fin 3, ⟪ν, (C.unitProj (w j)).coeEuc⟫ = 0 := fun j ↦ by
      rw [CanonicalMidsphere3.coeEuc_unitProj, inner_smul_right, hν_dot_w j, mul_zero]
    rw [hdot0 i, hdot0 _, mul_zero, mul_zero, add_zero, mul_zero]
  have hzero_mem_Γ : ∀ y : RoundSphere 2 (0 : Euc 3) 1, ⟪ν, y.coeEuc⟫ = 0 → y ∈ Γ := by
    intro y heq
    have hν_orth_e1 : ⟪ν, e1⟫ = 0 := by
      dsimp [e1]; rw [inner_sub_right, hν_dot_x 1, hν_dot_x 0, sub_self]
    have hν_orth_e2 : ⟪ν, e2⟫ = 0 := by
      dsimp [e2]; rw [inner_sub_right, hν_dot_x 2, hν_dot_x 0, sub_self]
    have hdet_pos : 0 < ‖e1‖ ^ 2 * ‖e2‖ ^ 2 - ⟪e1, e2⟫ ^ 2 := by
      rw [← cross3_norm_sq]; exact sq_pos_of_pos hcross_x_pos
    set D := ‖e1‖ ^ 2 * ‖e2‖ ^ 2 - ⟪e1, e2⟫ ^ 2
    set b1 := (‖e2‖ ^ 2 * ⟪y.coeEuc, e1⟫ - ⟪e1, e2⟫ * ⟪y.coeEuc, e2⟫) / D
    set b2 := (‖e1‖ ^ 2 * ⟪y.coeEuc, e2⟫ - ⟪e1, e2⟫ * ⟪y.coeEuc, e1⟫) / D
    have hy_e12 : y.coeEuc = b1 • e1 + b2 • e2 := by
      set diff := y.coeEuc - (b1 • e1 + b2 • e2)
      have hD_ne : D ≠ 0 := hdet_pos.ne'
      have hd1 : ⟪diff, e1⟫ = 0 := by
        dsimp only [diff]; rw [inner_sub_left, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm e1 e2]
        dsimp only [b1, b2]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, sub_eq_zero, eq_div_iff hD_ne]
        dsimp only [D]; ring
      have hd2 : ⟪diff, e2⟫ = 0 := by
        dsimp only [diff]; rw [inner_sub_left, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_self_eq_norm_sq]
        dsimp only [b1, b2]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, sub_eq_zero, eq_div_iff hD_ne]
        dsimp only [D]; ring
      have hdn : ⟪diff, ν⟫ = 0 := by
        dsimp [diff]; rw [inner_sub_left, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, real_inner_comm ν y.coeEuc, real_inner_comm ν e1,
          real_inner_comm ν e2, heq, hν_orth_e1, hν_orth_e2]; ring
      have hc0 : cross3 (cross3 e1 e2) diff = 0 := by
        rw [cross3_left_bac_cab, hd1, hd2, zero_smul, zero_smul, sub_zero]
      have hνc : cross3 (cross3 e1 e2) ν = 0 := by
        rw [cross3_left_bac_cab, hν_orth_e1, hν_orth_e2, zero_smul, zero_smul, sub_zero]
      have hdot_ν_ne : ⟪cross3 e1 e2, ν⟫ ≠ 0 := by
        intro h0'
        have hsq := cross3_norm_sq (cross3 e1 e2) ν
        rw [hνc, norm_zero, zero_pow (by decide), hν_norm, one_pow, mul_one, h0',
          zero_pow (by decide), sub_zero] at hsq
        nlinarith [sq_pos_of_pos hcross_x_pos]
      have hpar : ‖cross3 e1 e2‖ ^ 2 • ν = ⟪cross3 e1 e2, ν⟫ • cross3 e1 e2 := by
        have h3 := cross3_cross3 (cross3 e1 e2) ν (cross3 e1 e2)
        have h2 : cross3 ν (cross3 e1 e2) = 0 := by
          rw [cross3_anticomm, hνc, neg_zero]
        rw [h2, cross3_zero_right, real_inner_self_eq_norm_sq] at h3
        exact sub_eq_zero.mp h3.symm
      have hdot_d : ⟪cross3 e1 e2, diff⟫ = 0 := by
        have hin := congrArg (fun z ↦ ⟪z, diff⟫) hpar
        rw [real_inner_smul_left, real_inner_smul_left, real_inner_comm diff ν,
          hdn, mul_zero] at hin
        exact (mul_eq_zero.mp hin.symm).resolve_left hdot_ν_ne
      have hsq := cross3_norm_sq (cross3 e1 e2) diff
      rw [hc0, norm_zero, zero_pow (by decide), hdot_d, zero_pow (by decide),
        sub_zero] at hsq
      have hdn2 : ‖diff‖ ^ 2 = 0 :=
        (mul_eq_zero.mp hsq.symm).resolve_left (sq_pos_of_pos hcross_x_pos).ne'
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdn2))
    set c0 := -b1 - b2; set c1 := b1; set c2 := b2
    have hy_c : y.coeEuc = c0 • x 0 + c1 • x 1 + c2 • x 2 := by
      rw [hy_e12]; dsimp [c0, c1, c2, e1, e2]; module
    set w0 := t 1 + t 2; set w1 := t 2 + t 0; set w2 := t 0 + t 1
    have hw0 : 0 < w0 := add_pos (ht_pos 1) (ht_pos 2)
    have hw1 : 0 < w1 := add_pos (ht_pos 2) (ht_pos 0)
    have hw2 : 0 < w2 := add_pos (ht_pos 0) (ht_pos 1)
    set lam := min (c0 / w0) (min (c1 / w1) (c2 / w2))
    have hshift : y.coeEuc =
        (c0 - lam * w0) • x 0 + (c1 - lam * w1) • x 1 + (c2 - lam * w2) • x 2 := by
      calc y.coeEuc = (c0 • x 0 + c1 • x 1 + c2 • x 2) -
            lam • (w0 • x 0 + w1 • x 1 + w2 • x 2) := by
            rw [h0_comb, smul_zero, sub_zero, hy_c]
        _ = _ := by module
    have hd0_nn : 0 ≤ c0 - lam * w0 := by
      have h := min_le_left (c0 / w0) (min (c1 / w1) (c2 / w2))
      have h1 := (le_div_iff₀ hw0).mp h; linarith
    have hd1_nn : 0 ≤ c1 - lam * w1 := by
      have h := (min_le_right (c0 / w0) (min (c1 / w1) (c2 / w2))).trans
        (min_le_left (c1 / w1) (c2 / w2))
      have h1 := (le_div_iff₀ hw1).mp h; linarith
    have hd2_nn : 0 ≤ c2 - lam * w2 := by
      have h := (min_le_right (c0 / w0) (min (c1 / w1) (c2 / w2))).trans
        (min_le_right (c1 / w1) (c2 / w2))
      have h1 := (le_div_iff₀ hw2).mp h; linarith
    have hseg_of_nn : ∀ (k : Fin 3) {α β : ℝ}, 0 ≤ α → 0 ≤ β →
        y.coeEuc = α • x k + β • x (cycNextFin (by decide : 0 < 3) k) → y ∈ Γ := by
      intro k α β hα hβ hlin
      have hpos_ab : 0 < α * C.canVertexNormRatio (w k) +
          β * C.canVertexNormRatio (w (cycNextFin (by decide : 0 < 3) k)) := by
        have hRa := C.canVertexNormRatio_pos (w k)
        have hRb := C.canVertexNormRatio_pos (w (cycNextFin (by decide : 0 < 3) k))
        by_contra hle; push Not at hle
        have hα0 : α = 0 := by nlinarith
        have hβ0 : β = 0 := by nlinarith
        rw [hα0, hβ0, zero_smul, zero_smul, add_zero] at hlin
        have hn := norm_coeEuc_unitSphere y; rw [hlin, norm_zero] at hn; norm_num at hn
      set S_ab := α * C.canVertexNormRatio (w k) +
        β * C.canVertexNormRatio (w (cycNextFin (by decide : 0 < 3) k))
      have hx_to_hat : ∀ j : Fin 3,
          x j = C.canVertexNormRatio (w j) • (C.unitProj (w j)).coeEuc := fun j ↦ by
        rw [hx_def j]; dsimp [CanonicalMidsphere3.unitProj]
        rw [smul_smul, C.vertex_sub_center_norm_eq (w j)]
        congr 1; field_simp [hr_pos.ne', (C.canVertexNormRatio_pos (w j)).ne']
      dsimp only [Γ, spherePolygonTrace]
      refine Set.mem_iUnion.mpr ⟨k,
        β * C.canVertexNormRatio (w (cycNextFin (by decide : 0 < 3) k)) / S_ab,
        ⟨div_nonneg (mul_nonneg hβ (C.canVertexNormRatio_pos _).le) hpos_ab.le,
         (div_le_one hpos_ab).mpr (by
           have := mul_nonneg hα (C.canVertexNormRatio_pos (w k)).le
           dsimp [S_ab]; linarith)⟩,
        S_ab, hpos_ab, ?_⟩
      rw [hlin, hx_to_hat k, hx_to_hat (cycNextFin (by decide : 0 < 3) k),
        smul_smul, smul_smul, smul_add, smul_smul, smul_smul]
      congr 1
      · congr 1; rw [mul_sub, mul_one, mul_div_cancel₀ _ hpos_ab.ne']; dsimp only [S_ab]; ring
      · congr 1; rw [mul_div_cancel₀ _ hpos_ab.ne']
    rcases eq_or_lt_of_le (min_le_left (c0 / w0) (min (c1 / w1) (c2 / w2))) with h0 | h0
    · have hc00 : c0 - lam * w0 = 0 := by
        have h1 : lam = c0 / w0 := h0; rw [h1, div_mul_cancel₀ _ hw0.ne', sub_self]
      rw [hc00, zero_smul, zero_add] at hshift
      exact hseg_of_nn 1 hd1_nn hd2_nn hshift
    · rcases eq_or_lt_of_le ((min_le_right (c0 / w0) _).trans
          (min_le_left (c1 / w1) (c2 / w2))) with h1 | h1
      · have hc10 : c1 - lam * w1 = 0 := by
          have h' : lam = c1 / w1 := h1; rw [h', div_mul_cancel₀ _ hw1.ne', sub_self]
        rw [hc10, zero_smul, add_zero] at hshift
        exact hseg_of_nn 2 hd2_nn hd0_nn
          (by rw [show cycNextFin (by decide : 0 < 3) 2 = 0 from rfl, hshift]; abel)
      · have h2 : lam = c2 / w2 := by
          rcases min_cases (c0 / w0) (min (c1 / w1) (c2 / w2)) with ⟨heq', _⟩ | ⟨heq', _⟩
          · exact absurd heq' (ne_of_lt h0)
          · rcases min_cases (c1 / w1) (c2 / w2) with ⟨heq'', _⟩ | ⟨heq'', _⟩
            · exact absurd (heq'.trans heq'') (ne_of_lt h1)
            · exact heq'.trans heq''
        have hc20 : c2 - lam * w2 = 0 := by rw [h2, div_mul_cancel₀ _ hw2.ne', sub_self]
        rw [hc20, zero_smul, add_zero] at hshift
        exact hseg_of_nn 0 hd0_nn hd1_nn hshift
  have hD_eq : Ω_pos = D_open := by
    apply Set.Subset.antisymm _ hD_sub_p
    intro u hu
    by_contra hnot
    have hle0 : ⟪ν, u.coeEuc⟫ ≤ 0 := by dsimp [D_open] at hnot; linarith
    have hlt0 : ⟪ν, u.coeEuc⟫ < 0 := by
      refine lt_of_le_of_ne hle0 fun heq ↦ ?_
      have hu_compl : u ∈ Γᶜ := by rw [hupn]; exact Or.inl hu
      exact hu_compl (hzero_mem_Γ u heq)
    have hOp_sub :
        Ω_pos ⊆ D_open ∪ {y : RoundSphere 2 (0 : Euc 3) 1 | ⟪ν, y.coeEuc⟫ < 0} := by
      intro y hy
      have hy_notΓ : y ∉ Γ := fun hΓ ↦ by
        have hc : y ∈ Γᶜ := by rw [hupn]; exact Or.inl hy
        exact hc hΓ
      rcases lt_trichotomy ⟪ν, y.coeEuc⟫ 0 with hlt | heq | hgt
      · exact Or.inr hlt
      · exact (hy_notΓ (hzero_mem_Γ y heq)).elim
      · exact Or.inl hgt
    have hlt_open : IsOpen {y : RoundSphere 2 (0 : Euc 3) 1 | ⟪ν, y.coeEuc⟫ < 0} :=
      isOpen_lt (Continuous.inner continuous_const
        (continuous_subtype_val.comp (RoundSphere.homeomorphSphere 2 (0 : Euc 3) 1).continuous))
        continuous_const
    obtain ⟨y, _, hy1, hy2⟩ := hcnp.isPreconnected D_open _ hD_open hlt_open hOp_sub
      ⟨u_ν, hD_sub_p huν_mem, huν_mem⟩ ⟨u, hu, hlt0⟩
    change 0 < ⟪ν, y.coeEuc⟫ at hy1
    change ⟪ν, y.coeEuc⟫ < 0 at hy2
    linarith
  intro z hlt
  have hz_not_Γ : C.unitProj z ∉ Γ := by
    intro hΓ
    have h0 := hΓ_eq0 _ hΓ
    rw [CanonicalMidsphere3.coeEuc_unitProj, inner_smul_right] at h0
    have hdot0 : ⟪ν, z.1 - C.c⟫ = 0 :=
      (mul_eq_zero.mp h0).resolve_left (inv_ne_zero (C.vertex_sub_center_norm_pos z).ne')
    linarith
  rcases (hupn ▸ hz_not_Γ : C.unitProj z ∈ Ω_pos ∪ Ω_neg) with hp | hn
  · exfalso
    rw [hD_eq] at hp
    change 0 < ⟪ν, (C.unitProj z).coeEuc⟫ at hp
    rw [CanonicalMidsphere3.coeEuc_unitProj, inner_smul_right] at hp
    have := inv_pos.mpr (C.vertex_sub_center_norm_pos z)
    nlinarith
  · exact hn

-- tier: T2
/-- `d > 0` branch of `threeCycle_incenter_jordan`: the open spherical triangle
`Ω_tri = {u | 0 < ⟪f_i, u⟫}` contains `Ω_pos`, so any off-cycle vertex with
`⟪ν, z - C.c⟫ < C.r_mid * d` cannot lie in `Ω_pos` (else it would lie on the open segment
`(C.c, p_tri) ⊂ interior C.P_can.carrier`, contradicting `vertex_mem_frontier`). -/
private lemma threeCycle_dpos_lt_neg {P : ConvexPolytope 3}
    (C : CanonicalMidsphere3 P) (hseg : C.HasEdgeSegmentTangency)
    (w : Fin 3 → C.P_can.Vertex)
    (hadj01 : C.P_can.oneSkeleton.Adj (w 0) (w 1))
    (hadj12 : C.P_can.oneSkeleton.Adj (w 1) (w 2))
    (hadj20 : C.P_can.oneSkeleton.Adj (w 2) (w 0))
    (x : Fin 3 → Euc 3) (hx_def : ∀ i : Fin 3, x i = C.r_mid⁻¹ • ((w i).1 - C.c))
    (ν : Euc 3) (d : ℝ) (hν_norm : ‖ν‖ = 1) (hd_pos : 0 < d)
    (hcross_x_pos : 0 < ‖cross3 (x 1 - x 0) (x 2 - x 0)‖)
    (hν_dot_x : ∀ i : Fin 3, ⟪ν, x i⟫ = d)
    (hp_inc_eq_dν :
      (2 * (C.canTangentLen (w 0) + C.canTangentLen (w 1) + C.canTangentLen (w 2)))⁻¹ •
        ((C.canTangentLen (w 1) + C.canTangentLen (w 2)) • x 0 +
         (C.canTangentLen (w 2) + C.canTangentLen (w 0)) • x 1 +
         (C.canTangentLen (w 0) + C.canTangentLen (w 1)) • x 2) = d • ν)
    {Ω_pos Ω_neg : Set (RoundSphere 2 (0 : Euc 3) 1)}
    (hcnp : IsConnected Ω_pos)
    (hupn : (spherePolygonTrace (by decide : 0 < 3) (fun i ↦ C.unitProj (w i)))ᶜ = Ω_pos ∪ Ω_neg)
    (huν_pos : mkUnitSphere ν hν_norm ∈ Ω_pos) :
    ∀ z : C.P_can.Vertex, z ∉ Finset.univ.image w →
      ⟪ν, z.1 - C.c⟫ < C.r_mid * d → C.unitProj z ∈ Ω_neg := by
  have hr_pos := C.r_mid_pos
  set Γ := spherePolygonTrace (by decide : 0 < 3) (fun i ↦ C.unitProj (w i))
  set u_ν : RoundSphere 2 (0 : Euc 3) 1 := mkUnitSphere ν hν_norm
  set e1 : Euc 3 := x 1 - x 0
  set e2 : Euc 3 := x 2 - x 0
  let t (i : Fin 3) : ℝ := C.canTangentLen (w i)
  have ht_pos : ∀ i : Fin 3, 0 < t i := fun i ↦ C.canTangentLen_pos (w i)
  have hS_pos : 0 < t 0 + t 1 + t 2 := by linarith [ht_pos 0, ht_pos 1, ht_pos 2]
  have hdet_triple : ⟪cross3 e1 e2, x 0⟫ ≠ 0 := by
    have hpar : ‖cross3 e1 e2‖ ^ 2 • ν = ⟪cross3 e1 e2, ν⟫ • cross3 e1 e2 := by
      have hν_e1 : ⟪ν, e1⟫ = 0 := by
        dsimp [e1]; rw [inner_sub_right, hν_dot_x 1, hν_dot_x 0, sub_self]
      have hν_e2 : ⟪ν, e2⟫ = 0 := by
        dsimp [e2]; rw [inner_sub_right, hν_dot_x 2, hν_dot_x 0, sub_self]
      have hνc : cross3 (cross3 e1 e2) ν = 0 := by
        rw [cross3_left_bac_cab, hν_e1, hν_e2, zero_smul, zero_smul, sub_zero]
      have h3 := cross3_cross3 (cross3 e1 e2) ν (cross3 e1 e2)
      have h2 : cross3 ν (cross3 e1 e2) = 0 := by rw [cross3_anticomm, hνc, neg_zero]
      rw [h2, cross3_zero_right, real_inner_self_eq_norm_sq] at h3
      exact sub_eq_zero.mp h3.symm
    intro h0
    have hin := congrArg (fun z ↦ ⟪z, x 0⟫) hpar
    rw [real_inner_smul_left, real_inner_smul_left, hν_dot_x 0, h0, mul_zero] at hin
    have : 0 < ‖cross3 e1 e2‖ ^ 2 * d := mul_pos (sq_pos_of_pos hcross_x_pos) hd_pos
    linarith
  set det0 := ⟪cross3 (x 1) (x 2), x 0⟫
  have hdet0_eq : det0 = ⟪cross3 e1 e2, x 0⟫ := by
    dsimp [det0, e1, e2]
    have h1 : cross3 (x 1 - x 0) (x 2 - x 0) =
        cross3 (x 1) (x 2) - cross3 (x 1) (x 0) - cross3 (x 0) (x 2) := by
      ext m; fin_cases m <;> simp [cross3] <;> ring
    rw [h1, inner_sub_left, inner_sub_left, cross3_inner_right, cross3_inner_left]
    ring
  have hdet0_ne : det0 ≠ 0 := hdet0_eq.symm ▸ hdet_triple
  let f0 : Euc 3 := det0⁻¹ • cross3 (x 1) (x 2)
  let f1 : Euc 3 := det0⁻¹ • cross3 (x 2) (x 0)
  let f2 : Euc 3 := det0⁻¹ • cross3 (x 0) (x 1)
  have hf_dual :
      ⟪f0, x 0⟫ = 1 ∧ ⟪f0, x 1⟫ = 0 ∧ ⟪f0, x 2⟫ = 0 ∧
      ⟪f1, x 0⟫ = 0 ∧ ⟪f1, x 1⟫ = 1 ∧ ⟪f1, x 2⟫ = 0 ∧
      ⟪f2, x 0⟫ = 0 ∧ ⟪f2, x 1⟫ = 0 ∧ ⟪f2, x 2⟫ = 1 := by
    have hcyc1 : ⟪cross3 (x 2) (x 0), x 1⟫ = det0 := by
      dsimp [det0]; rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three,
        Fin.sum_univ_three]; simp [cross3]; ring
    have hcyc2 : ⟪cross3 (x 0) (x 1), x 2⟫ = det0 := by
      dsimp [det0]; rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_three,
        Fin.sum_univ_three]; simp [cross3]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [f0, f1, f2] <;>
      rw [real_inner_smul_left]
    · exact inv_mul_cancel₀ hdet0_ne
    · rw [cross3_inner_left, mul_zero]
    · rw [cross3_inner_right, mul_zero]
    · rw [cross3_inner_right, mul_zero]
    · rw [hcyc1]; exact inv_mul_cancel₀ hdet0_ne
    · rw [cross3_inner_left, mul_zero]
    · rw [cross3_inner_left, mul_zero]
    · rw [cross3_inner_right, mul_zero]
    · rw [hcyc2]; exact inv_mul_cancel₀ hdet0_ne
  have hdecomp_x : ∀ y : Euc 3, y = ⟪f0, y⟫ • x 0 + ⟪f1, y⟫ • x 1 + ⟪f2, y⟫ • x 2 := by
    intro y
    set diff := y - (⟪f0, y⟫ • x 0 + ⟪f1, y⟫ • x 1 + ⟪f2, y⟫ • x 2)
    have h0 : ⟪f0, diff⟫ = 0 := by
      dsimp [diff]; rw [inner_sub_right, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right, hf_dual.1, hf_dual.2.1,
        hf_dual.2.2.1]; ring
    have h1 : ⟪f1, diff⟫ = 0 := by
      dsimp [diff]; rw [inner_sub_right, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right, hf_dual.2.2.2.1,
        hf_dual.2.2.2.2.1, hf_dual.2.2.2.2.2.1]; ring
    have h2 : ⟪f2, diff⟫ = 0 := by
      dsimp [diff]; rw [inner_sub_right, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right, hf_dual.2.2.2.2.2.2.1,
        hf_dual.2.2.2.2.2.2.2.1, hf_dual.2.2.2.2.2.2.2.2]; ring
    have hcr : ∀ u : Euc 3,
        ⟪cross3 (x 1) (x 2), u⟫ = 0 → ⟪cross3 (x 2) (x 0), u⟫ = 0 →
        ⟪cross3 (x 0) (x 1), u⟫ = 0 → u = 0 := by
      intro u hc0 hc1 hc2
      have hcu : det0 • u =
          ⟪cross3 (x 1) (x 2), u⟫ • x 0 + ⟪cross3 (x 2) (x 0), u⟫ • x 1 +
            ⟪cross3 (x 0) (x 1), u⟫ • x 2 := by
        ext m; fin_cases m <;>
          simp [det0, PiLp.inner_apply, Fin.sum_univ_three, cross3] <;> ring
      rw [hc0, hc1, hc2, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at hcu
      exact (smul_eq_zero.mp hcu).resolve_left hdet0_ne
    have hdiff0 : diff = 0 := hcr diff
      ((mul_eq_zero.mp (by rwa [← real_inner_smul_left])).resolve_left (inv_ne_zero hdet0_ne))
      ((mul_eq_zero.mp (by rwa [← real_inner_smul_left])).resolve_left (inv_ne_zero hdet0_ne))
      ((mul_eq_zero.mp (by rwa [← real_inner_smul_left])).resolve_left (inv_ne_zero hdet0_ne))
    exact sub_eq_zero.mp hdiff0
  set Ω_tri : Set (RoundSphere 2 (0 : Euc 3) 1) :=
    {u | 0 < ⟪f0, u.coeEuc⟫ ∧ 0 < ⟪f1, u.coeEuc⟫ ∧ 0 < ⟪f2, u.coeEuc⟫}
  set Ω_ext : Set (RoundSphere 2 (0 : Euc 3) 1) :=
    {u | ⟪f0, u.coeEuc⟫ < 0 ∨ ⟪f1, u.coeEuc⟫ < 0 ∨ ⟪f2, u.coeEuc⟫ < 0}
  have hcont : ∀ f : Euc 3,
      Continuous (fun u : RoundSphere 2 (0 : Euc 3) 1 ↦ ⟪f, u.coeEuc⟫) := fun f ↦
    Continuous.inner continuous_const
      (continuous_subtype_val.comp (RoundSphere.homeomorphSphere 2 (0 : Euc 3) 1).continuous)
  have hOtri : IsOpen Ω_tri :=
    (isOpen_lt continuous_const (hcont f0)).inter
      ((isOpen_lt continuous_const (hcont f1)).inter (isOpen_lt continuous_const (hcont f2)))
  have hOext : IsOpen Ω_ext :=
    (isOpen_lt (hcont f0) continuous_const).union
      ((isOpen_lt (hcont f1) continuous_const).union (isOpen_lt (hcont f2) continuous_const))
  have hdisj_te : Disjoint Ω_tri Ω_ext := by
    rw [Set.disjoint_left]; rintro u ⟨h0, h1, h2⟩ (h | h | h) <;> linarith
  have huν_tri : u_ν ∈ Ω_tri := by
    have hν_eq : ν = d⁻¹ • ((2 * (t 0 + t 1 + t 2))⁻¹ •
        ((t 1 + t 2) • x 0 + (t 2 + t 0) • x 1 + (t 0 + t 1) • x 2)) := by
      rw [hp_inc_eq_dν, smul_smul, inv_mul_cancel₀ hd_pos.ne', one_smul]
    have hval0 : ⟪f0, ν⟫ = d⁻¹ * (2 * (t 0 + t 1 + t 2))⁻¹ * (t 1 + t 2) := by
      rw [hν_eq, inner_smul_right, inner_smul_right, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right, hf_dual.1, hf_dual.2.1,
        hf_dual.2.2.1]; ring
    have hval1 : ⟪f1, ν⟫ = d⁻¹ * (2 * (t 0 + t 1 + t 2))⁻¹ * (t 2 + t 0) := by
      rw [hν_eq, inner_smul_right, inner_smul_right, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right, hf_dual.2.2.2.1,
        hf_dual.2.2.2.2.1, hf_dual.2.2.2.2.2.1]; ring
    have hval2 : ⟪f2, ν⟫ = d⁻¹ * (2 * (t 0 + t 1 + t 2))⁻¹ * (t 0 + t 1) := by
      rw [hν_eq, inner_smul_right, inner_smul_right, inner_add_right, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_right, hf_dual.2.2.2.2.2.2.1,
        hf_dual.2.2.2.2.2.2.2.1, hf_dual.2.2.2.2.2.2.2.2]; ring
    refine ⟨?_, ?_, ?_⟩
    · change 0 < ⟪f0, ν⟫; rw [hval0]; have := ht_pos 1; have := ht_pos 2; positivity
    · change 0 < ⟪f1, ν⟫; rw [hval1]; have := ht_pos 2; have := ht_pos 0; positivity
    · change 0 < ⟪f2, ν⟫; rw [hval2]; have := ht_pos 0; have := ht_pos 1; positivity
  have hΓc_sub_te : Γᶜ ⊆ Ω_tri ∪ Ω_ext := by
    intro u hu_notΓ
    by_contra hnot
    have hnot_tri : ¬ (0 < ⟪f0, u.coeEuc⟫ ∧ 0 < ⟪f1, u.coeEuc⟫ ∧ 0 < ⟪f2, u.coeEuc⟫) :=
      fun h ↦ hnot (Or.inl h)
    have hnot_ext : ¬ (⟪f0, u.coeEuc⟫ < 0 ∨ ⟪f1, u.coeEuc⟫ < 0 ∨ ⟪f2, u.coeEuc⟫ < 0) :=
      fun h ↦ hnot (Or.inr h)
    push Not at hnot_ext
    have h0nn : 0 ≤ ⟪f0, u.coeEuc⟫ := hnot_ext.1
    have h1nn : 0 ≤ ⟪f1, u.coeEuc⟫ := hnot_ext.2.1
    have h2nn : 0 ≤ ⟪f2, u.coeEuc⟫ := hnot_ext.2.2
    have hseg_of_nn : ∀ (k : Fin 3) {α β : ℝ}, 0 ≤ α → 0 ≤ β →
        u.coeEuc = α • x k + β • x (cycNextFin (by decide : 0 < 3) k) → u ∈ Γ := by
      intro k α β hα hβ hlin
      have hpos_ab : 0 < α * C.canVertexNormRatio (w k) +
          β * C.canVertexNormRatio (w (cycNextFin (by decide : 0 < 3) k)) := by
        have hRa := C.canVertexNormRatio_pos (w k)
        have hRb := C.canVertexNormRatio_pos (w (cycNextFin (by decide : 0 < 3) k))
        by_contra hle; push Not at hle
        have hα0 : α = 0 := by nlinarith
        have hβ0 : β = 0 := by nlinarith
        rw [hα0, hβ0, zero_smul, zero_smul, add_zero] at hlin
        have hn := norm_coeEuc_unitSphere u; rw [hlin, norm_zero] at hn; norm_num at hn
      set S_ab := α * C.canVertexNormRatio (w k) +
        β * C.canVertexNormRatio (w (cycNextFin (by decide : 0 < 3) k))
      have hx_to_hat : ∀ j : Fin 3,
          x j = C.canVertexNormRatio (w j) • (C.unitProj (w j)).coeEuc := fun j ↦ by
        rw [hx_def j]; dsimp [CanonicalMidsphere3.unitProj]
        rw [smul_smul, C.vertex_sub_center_norm_eq (w j)]
        congr 1; field_simp [hr_pos.ne', (C.canVertexNormRatio_pos (w j)).ne']
      dsimp only [Γ, spherePolygonTrace]
      refine Set.mem_iUnion.mpr ⟨k,
        β * C.canVertexNormRatio (w (cycNextFin (by decide : 0 < 3) k)) / S_ab,
        ⟨div_nonneg (mul_nonneg hβ (C.canVertexNormRatio_pos _).le) hpos_ab.le,
         (div_le_one hpos_ab).mpr (by
           have := mul_nonneg hα (C.canVertexNormRatio_pos (w k)).le
           dsimp [S_ab]; linarith)⟩,
        S_ab, hpos_ab, ?_⟩
      rw [hlin, hx_to_hat k, hx_to_hat (cycNextFin (by decide : 0 < 3) k),
        smul_smul, smul_smul, smul_add, smul_smul, smul_smul]
      congr 1
      · congr 1; rw [mul_sub, mul_one, mul_div_cancel₀ _ hpos_ab.ne']; dsimp only [S_ab]; ring
      · congr 1; rw [mul_div_cancel₀ _ hpos_ab.ne']
    have hdec := hdecomp_x u.coeEuc
    rcases eq_or_lt_of_le h0nn with h0eq | h0pos
    · rw [← h0eq, zero_smul, zero_add] at hdec
      exact hu_notΓ (hseg_of_nn 1 h1nn h2nn hdec)
    · rcases eq_or_lt_of_le h1nn with h1eq | h1pos
      · rw [← h1eq, zero_smul, add_zero] at hdec
        exact hu_notΓ (hseg_of_nn 2 h2nn h0nn (hdec.trans (add_comm _ _)))
      · have h2eq : ⟪f2, u.coeEuc⟫ = 0 := by
          by_contra hne; exact hnot_tri ⟨h0pos, h1pos, lt_of_le_of_ne h2nn (Ne.symm hne)⟩
        rw [h2eq, zero_smul, add_zero] at hdec
        exact hu_notΓ (hseg_of_nn 0 h0nn h1nn hdec)
  have hOp_sub_tri : Ω_pos ⊆ Ω_tri := by
    intro u hu
    by_contra hnot
    have hu_ext : u ∈ Ω_ext := (hΓc_sub_te (hupn ▸ Or.inl hu)).resolve_left hnot
    obtain ⟨y, _, hy1, hy2⟩ := hcnp.isPreconnected Ω_tri Ω_ext hOtri hOext
      (fun y hy ↦ hΓc_sub_te (hupn ▸ Or.inl hy))
      ⟨u_ν, huν_pos, huν_tri⟩ ⟨u, hu, hu_ext⟩
    exact Set.disjoint_left.mp hdisj_te hy1 hy2
  intro z hz hlt
  have hadj_cyc : ∀ i : Fin 3,
      C.P_can.oneSkeleton.Adj (w i) (w (cycNextFin (by decide : 0 < 3) i)) := fun i ↦ by
    fin_cases i; exact hadj01; exact hadj12; exact hadj20
  have hz_not_Γ : C.unitProj z ∉ Γ := by
    intro hΓ
    dsimp only [Γ, spherePolygonTrace] at hΓ
    rw [Set.mem_iUnion] at hΓ
    obtain ⟨i, hi⟩ := hΓ
    have h1 : z ≠ w i := fun h ↦ hz (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have h2 : z ≠ w (cycNextFin (by decide : 0 < 3) i) :=
      fun h ↦ hz (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    have hzc : C.unitProj z ∈ C.unitPrimalOpenCap z :=
      Metric.mem_ball.mpr (by rw [dist_self]; exact (C.canCapAngle_mem_Ioo z).1)
    rcases (C.sphereGeodSeg_adj_caps hseg (hadj_cyc i)).2.2.1 hi with ha | hb
    · exact Set.disjoint_left.mp (C.unitPrimalOpenCap_disjoint_closedCap hseg h1) hzc ha
    · exact Set.disjoint_left.mp (C.unitPrimalOpenCap_disjoint_closedCap hseg h2) hzc hb
  rcases (hupn ▸ hz_not_Γ : C.unitProj z ∈ Ω_pos ∪ Ω_neg) with hp | hn
  · exfalso
    obtain ⟨hc0, hc1, hc2⟩ := hOp_sub_tri hp
    have hdec := hdecomp_x (C.unitProj z).coeEuc
    set α0 := ⟪f0, (C.unitProj z).coeEuc⟫
    set α1 := ⟪f1, (C.unitProj z).coeEuc⟫
    set α2 := ⟪f2, (C.unitProj z).coeEuc⟫
    have hsum_pos : 0 < α0 + α1 + α2 := by linarith
    set p_tri : Euc 3 :=
      (α0 / (α0 + α1 + α2)) • (w 0).1 + (α1 / (α0 + α1 + α2)) • (w 1).1 +
        (α2 / (α0 + α1 + α2)) • (w 2).1
    have hp_tri_mem : p_tri ∈ C.P_can.carrier := by
      have hconv := C.P_can.convex
      have h1 : (α0 / (α0 + α1 + α2)) • (w 0).1 + (α1 / (α0 + α1 + α2)) • (w 1).1 +
          (α2 / (α0 + α1 + α2)) • (w 2).1 =
          ∑ i : Fin 3, (![α0 / (α0 + α1 + α2), α1 / (α0 + α1 + α2),
            α2 / (α0 + α1 + α2)] i) • (w i).1 := by
        rw [Fin.sum_univ_three]; simp [add_assoc]
      rw [show p_tri = _ from h1]
      refine hconv.sum_mem (fun i _ ↦ ?_) ?_ (fun i _ ↦ (w i).2.1)
      · fin_cases i <;> dsimp <;> positivity
      · rw [Fin.sum_univ_three]; dsimp; field_simp [hsum_pos.ne']
    have hp_sub : p_tri - C.c = (C.r_mid / (α0 + α1 + α2)) • (C.unitProj z).coeEuc := by
      have hwi : ∀ i : Fin 3, (w i).1 - C.c = C.r_mid • x i := fun i ↦ by
        rw [hx_def i, smul_inv_smul₀ hr_pos.ne']
      have h1 : p_tri - C.c =
          (α0 / (α0 + α1 + α2)) • ((w 0).1 - C.c) +
          (α1 / (α0 + α1 + α2)) • ((w 1).1 - C.c) +
          (α2 / (α0 + α1 + α2)) • ((w 2).1 - C.c) := by
        dsimp [p_tri]
        have hs : α0 / (α0 + α1 + α2) + α1 / (α0 + α1 + α2) + α2 / (α0 + α1 + α2) = 1 := by
          field_simp [hsum_pos.ne']
        calc _ = (α0 / (α0 + α1 + α2)) • (w 0).1 + (α1 / (α0 + α1 + α2)) • (w 1).1 +
                (α2 / (α0 + α1 + α2)) • (w 2).1 -
              (α0 / (α0 + α1 + α2) + α1 / (α0 + α1 + α2) + α2 / (α0 + α1 + α2)) • C.c := by
              rw [hs, one_smul]
          _ = _ := by module
      rw [h1, hwi 0, hwi 1, hwi 2, hdec]
      simp only [smul_smul, smul_add]
      congr 1
      · congr 1
        · congr 1; ring
        · congr 1; ring
      · congr 1; ring
    have hν_z_pos : 0 < ⟪ν, z.1 - C.c⟫ := by
      have h1 : ⟪ν, (C.unitProj z).coeEuc⟫ = (α0 + α1 + α2) * d := by
        rw [hdec, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right, hν_dot_x 0, hν_dot_x 1, hν_dot_x 2]; ring
      have h2 : z.1 - C.c = ‖z.1 - C.c‖ • (C.unitProj z).coeEuc := by
        rw [CanonicalMidsphere3.coeEuc_unitProj,
          smul_inv_smul₀ (C.vertex_sub_center_norm_pos z).ne']
      rw [h2, inner_smul_right, h1]
      exact mul_pos (C.vertex_sub_center_norm_pos z) (mul_pos hsum_pos hd_pos)
    set θ := ⟪ν, z.1 - C.c⟫ / (C.r_mid * d)
    have hθ0 : 0 < θ := div_pos hν_z_pos (mul_pos hr_pos hd_pos)
    have hθ1 : θ < 1 := (div_lt_one (mul_pos hr_pos hd_pos)).mpr hlt
    have hz_eq_seg : z.1 = (1 - θ) • C.c + θ • p_tri := by
      have h1 : ‖z.1 - C.c‖ = θ * (C.r_mid / (α0 + α1 + α2)) := by
        have h2 : ⟪ν, z.1 - C.c⟫ = ‖z.1 - C.c‖ * ((α0 + α1 + α2) * d) := by
          have h3 : z.1 - C.c = ‖z.1 - C.c‖ • (C.unitProj z).coeEuc := by
            rw [CanonicalMidsphere3.coeEuc_unitProj,
              smul_inv_smul₀ (C.vertex_sub_center_norm_pos z).ne']
          conv_lhs => rw [h3]
          rw [inner_smul_right, hdec, inner_add_right, inner_add_right,
            inner_smul_right, inner_smul_right, inner_smul_right, hν_dot_x 0, hν_dot_x 1,
            hν_dot_x 2]
          dsimp only [α0, α1, α2]; ring
        dsimp [θ]; rw [h2]; field_simp [hr_pos.ne', hd_pos.ne', hsum_pos.ne']
      have hz_sub : z.1 - C.c = θ • (p_tri - C.c) := by
        rw [hp_sub, smul_smul, ← h1, CanonicalMidsphere3.coeEuc_unitProj,
          smul_inv_smul₀ (C.vertex_sub_center_norm_pos z).ne']
      calc z.1 = C.c + (z.1 - C.c) := by abel
        _ = C.c + θ • (p_tri - C.c) := by rw [hz_sub]
        _ = (1 - θ) • C.c + θ • p_tri := by module
    obtain ⟨r_b, hr_b, hball⟩ :=
      Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp C.c_mem_interior)
    have hz_int : z.1 ∈ interior C.P_can.carrier := by
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      refine ⟨(1 - θ) * r_b, mul_pos (sub_pos.mpr hθ1) hr_b, fun q hq ↦ ?_⟩
      set q0 : Euc 3 := C.c + (1 - θ)⁻¹ • (q - z.1)
      have hq0_ball : q0 ∈ Metric.ball C.c r_b := by
        rw [Metric.mem_ball, dist_eq_norm] at hq ⊢
        have hsub : q0 - C.c = (1 - θ)⁻¹ • (q - z.1) := add_sub_cancel_left C.c _
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (sub_pos.mpr hθ1),
          inv_mul_lt_iff₀ (sub_pos.mpr hθ1)]
        exact hq
      have hq_comb : q = (1 - θ) • q0 + θ • p_tri := by
        dsimp [q0]; rw [smul_add, smul_inv_smul₀ (sub_pos.mpr hθ1).ne', hz_eq_seg]; module
      rw [hq_comb]
      exact C.P_can.convex (hball hq0_ball) hp_tri_mem (sub_pos.mpr hθ1).le hθ0.le (by ring)
    exact (C.P_can.vertex_mem_frontier (by decide : 1 ≤ 3) z).2 hz_int
  · exact hn

-- tier: T2
/-- **Exact Incenter Plane & Jordan-Component Separation for Any Canonical 3-Cycle**:
for any 3-cycle `c` (`c.ℓ = 3`) in `C.P_can.oneSkeleton`, there exist a unit normal `ν`,
signed height `d ∈ [0, 1)`, and open connected Jordan components `Ω_pos, Ω_neg` of `(Γ(c))ᶜ`
such that `⟪ν, (c.v i).1 - C.c⟫ = C.r_mid * d`, `cross3 ≠ 0`, and for EVERY off-cycle vertex
`z ∉ c.vertexFinset`:
- `C.unitProj z ∈ Ω_pos ↔ C.r_mid * d < ⟪ν, z.1 - C.c⟫`,
- `C.unitProj z ∈ Ω_neg ↔ ⟪ν, z.1 - C.c⟫ < C.r_mid * d`. -/
private lemma threeCycle_incenter_jordan {P : ConvexPolytope 3}
    (C : CanonicalMidsphere3 P) (hseg : C.HasEdgeSegmentTangency)
    (w : Fin 3 → C.P_can.Vertex)
    (hadj01 : C.P_can.oneSkeleton.Adj (w 0) (w 1))
    (hadj12 : C.P_can.oneSkeleton.Adj (w 1) (w 2))
    (hadj20 : C.P_can.oneSkeleton.Adj (w 2) (w 0)) :
    ∃ (ν : Euc 3) (d : ℝ) (Ω_pos Ω_neg : Set (RoundSphere 2 (0 : Euc 3) 1)),
      ‖ν‖ = 1 ∧ 0 ≤ d ∧ d < 1 ∧
      cross3 ((w 1).1 - (w 0).1) ((w 2).1 - (w 0).1) ≠ 0 ∧
      (∀ i : Fin 3, ⟪ν, (w i).1 - C.c⟫ = C.r_mid * d) ∧
      IsOpen Ω_pos ∧ IsOpen Ω_neg ∧ Ω_pos.Nonempty ∧ Ω_neg.Nonempty ∧
      IsConnected Ω_pos ∧ IsConnected Ω_neg ∧ Disjoint Ω_pos Ω_neg ∧
      (spherePolygonTrace (by decide : 0 < 3) (fun i ↦ C.unitProj (w i)))ᶜ = Ω_pos ∪ Ω_neg ∧
      frontier Ω_pos ⊆ spherePolygonTrace (by decide : 0 < 3) (fun i ↦ C.unitProj (w i)) ∧
      frontier Ω_neg ⊆ spherePolygonTrace (by decide : 0 < 3) (fun i ↦ C.unitProj (w i)) ∧
      (∀ z : C.P_can.Vertex, z ∉ Finset.univ.image w →
        ⟪ν, z.1 - C.c⟫ ≠ C.r_mid * d ∧
        (C.unitProj z ∈ Ω_pos ↔ C.r_mid * d < ⟪ν, z.1 - C.c⟫) ∧
        (C.unitProj z ∈ Ω_neg ↔ ⟪ν, z.1 - C.c⟫ < C.r_mid * d)) := by
  have hw_inj : Function.Injective w := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hadj01.ne hij).elim
    · exact (hadj20.ne hij.symm).elim
    · exact (hadj01.ne hij.symm).elim
    · rfl
    · exact (hadj12.ne hij).elim
    · exact (hadj20.ne hij).elim
    · exact (hadj12.ne hij.symm).elim
    · rfl
  let cyc : SimpleGraphCycle C.P_can.oneSkeleton :=
    { ℓ := 3
      hℓ := le_rfl
      v := w
      hinj := hw_inj
      hadj := fun i ↦ by fin_cases i; exact hadj01; exact hadj12; exact hadj20 }
  set Γ := spherePolygonTrace (by decide : 0 < 3) (fun i ↦ C.unitProj (w i))
  have hr_pos := C.r_mid_pos
  let x (i : Fin 3) : Euc 3 := C.r_mid⁻¹ • ((w i).1 - C.c)
  obtain ⟨ν, d, hν_norm, hd_nn, hd_lt1, _, _, hp_inc_eq_dν, hcross_x_pos, hcross_w_ne,
    hν_dot_x, hν_dot_w, hoff_ne⟩ :=
    threeCycle_incenter_geom C hseg w hadj01 hadj12 hadj20 x (fun _ ↦ rfl)
  obtain ⟨Ω₁, Ω₂, hO1, hO2, hne1, hne2, hcn1, hcn2, hd12, hu12, hfr1, hfr2, _, hcap_in⟩ :=
    (lem_cycle_cap_isoperimetric C hseg cyc).2.1.2
  have hΓ_le_d : ∀ u ∈ Γ, ⟪ν, u.coeEuc⟫ ≤ d := by
    intro u hu
    dsimp only [Γ, spherePolygonTrace] at hu
    rw [Set.mem_iUnion] at hu
    obtain ⟨i, t_s, ht_s, c0, hc0, hu_eq⟩ := hu
    set i' := cycNextFin (by decide : 0 < 3) i
    set a := w i; set b := w i'
    set lama := (1 - t_s) * ‖a.1 - C.c‖⁻¹
    set lamb := t_s * ‖b.1 - C.c‖⁻¹
    have hlam_pos : 0 < lama + lamb := by
      have hlama_nn : 0 ≤ lama := mul_nonneg (sub_nonneg.mpr ht_s.2)
        (inv_nonneg.mpr (C.vertex_sub_center_norm_pos a).le)
      have hlamb_nn : 0 ≤ lamb := mul_nonneg ht_s.1
        (inv_nonneg.mpr (C.vertex_sub_center_norm_pos b).le)
      rcases eq_or_lt_of_le ht_s.1 with h0 | hpos
      · have : 0 < lama := mul_pos (by linarith) (inv_pos.mpr (C.vertex_sub_center_norm_pos a))
        linarith
      · have : 0 < lamb := mul_pos hpos (inv_pos.mpr (C.vertex_sub_center_norm_pos b))
        linarith
    set y : Euc 3 := (lama + lamb)⁻¹ • (lama • (a.1 - C.c) + lamb • (b.1 - C.c))
    have hy_eq : u.coeEuc = (c0 * (lama + lamb)) • y := by
      rw [hu_eq, CanonicalMidsphere3.coeEuc_unitProj, CanonicalMidsphere3.coeEuc_unitProj]
      dsimp only [y]
      conv_rhs => rw [smul_smul, mul_assoc, mul_inv_cancel₀ hlam_pos.ne', mul_one]
      dsimp only [lama, lamb]
      rw [smul_smul, smul_smul]
    have hy_norm_ge : C.r_mid ≤ ‖y‖ := by
      set s := lamb / (lama + lamb)
      have hy_seg : C.c + y = (1 - s) • a.1 + s • b.1 := by
        dsimp [y, s]
        have h1ms : 1 - lamb / (lama + lamb) = lama / (lama + lamb) := by
          field_simp [hlam_pos.ne']; ring
        rw [h1ms]
        have hcomb : (lama + lamb)⁻¹ • (lama • (a.1 - C.c) + lamb • (b.1 - C.c)) =
            (lama / (lama + lamb)) • a.1 + (lamb / (lama + lamb)) • b.1 - C.c := by
          have hs' : lama / (lama + lamb) + lamb / (lama + lamb) = 1 := by
            field_simp [hlam_pos.ne']
          calc (lama + lamb)⁻¹ • (lama • (a.1 - C.c) + lamb • (b.1 - C.c))
              = (lama / (lama + lamb)) • (a.1 - C.c) + (lamb / (lama + lamb)) • (b.1 - C.c) := by
                rw [smul_add, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul,
                  mul_comm (lama + lamb)⁻¹, mul_comm (lama + lamb)⁻¹]
            _ = (lama / (lama + lamb)) • a.1 + (lamb / (lama + lamb)) • b.1 -
                  (lama / (lama + lamb) + lamb / (lama + lamb)) • C.c := by module
            _ = _ := by rw [hs', one_smul]
        rw [hcomb]; abel
      have hadj_ab : C.P_can.oneSkeleton.Adj a b := cyc.hadj i
      set p := C.tangencyPoint s(a, b)
      have hp_norm : ‖p - C.c‖ = C.r_mid :=
        mem_sphere_iff_norm.mp
          (C.tangency_mem_sphere (C.P_can.oneSkeleton.mem_edgeSet.mpr hadj_ab))
      have hp_orth : ⟪p - C.c, b.1 - a.1⟫ = 0 := (C.tangency_on_edge_line_orth hadj_ab).2
      have hp_aff : p ∈ affineSpan ℝ ({a.1, b.1} : Set (Euc 3)) :=
        (C.tangency_on_edge_line_orth hadj_ab).1
      obtain ⟨r_p, hr_p⟩ : ∃ r_p : ℝ, p = a.1 + r_p • (b.1 - a.1) := by
        rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hp_aff
        obtain ⟨r_p, hr_p⟩ := hp_aff
        exact ⟨r_p, by rw [← hr_p, AffineMap.lineMap_apply_module]; module⟩
      have hy_diff : y - (p - C.c) = (s - r_p) • (b.1 - a.1) := by
        have h1 : y = (C.c + y) - C.c := by abel
        rw [h1, hy_seg, hr_p]; module
      have hsq : ‖y‖ ^ 2 = C.r_mid ^ 2 + ‖y - (p - C.c)‖ ^ 2 := by
        have hde : y = (p - C.c) + (y - (p - C.c)) := by abel
        conv_lhs => rw [hde]
        rw [norm_add_sq_real, hp_norm, hy_diff, inner_smul_right, hp_orth, mul_zero, mul_zero,
          add_zero]
      nlinarith [norm_nonneg y, sq_nonneg ‖y - (p - C.c)‖]
    have hnorm_u : 1 = (c0 * (lama + lamb)) * ‖y‖ := by
      have hn := congrArg norm hy_eq
      rw [norm_coeEuc_unitSphere u, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos hc0 hlam_pos)] at hn
      exact hn
    have hscale_le : c0 * (lama + lamb) ≤ C.r_mid⁻¹ := by
      have hy_pos : 0 < ‖y‖ := hr_pos.trans_le hy_norm_ge
      rw [le_inv_comm₀ (mul_pos hc0 hlam_pos) hr_pos]
      have : (c0 * (lama + lamb))⁻¹ = ‖y‖ := by
        field_simp [(mul_pos hc0 hlam_pos).ne'] at hnorm_u ⊢; linarith
      linarith
    have hν_y : ⟪ν, y⟫ = C.r_mid * d := by
      dsimp [y]
      rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
        hν_dot_w i, hν_dot_w i']
      field_simp [hlam_pos.ne']
    rw [hy_eq, inner_smul_right, hν_y]
    have hmul := mul_le_mul_of_nonneg_right hscale_le (mul_nonneg hr_pos.le hd_nn)
    rw [inv_mul_cancel_left₀ hr_pos.ne'] at hmul
    exact hmul
  set D_open : Set (RoundSphere 2 (0 : Euc 3) 1) := {u | d < ⟪ν, u.coeEuc⟫}
  set u_ν : RoundSphere 2 (0 : Euc 3) 1 := mkUnitSphere ν hν_norm
  obtain ⟨hD_open, hD_preconn, huν_mem, hinter_cap⟩ :=
    threeCycle_openCap_preconn C ν d hν_norm hd_nn hd_lt1
  have hD_sub : D_open ⊆ Γᶜ := fun u hu hΓ ↦ not_lt_of_ge (hΓ_le_d u hΓ) hu
  have hpick : ∃ Ω_pos Ω_neg : Set (RoundSphere 2 (0 : Euc 3) 1),
      IsOpen Ω_pos ∧ IsOpen Ω_neg ∧ Ω_pos.Nonempty ∧ Ω_neg.Nonempty ∧
      IsConnected Ω_pos ∧ IsConnected Ω_neg ∧ Disjoint Ω_pos Ω_neg ∧
      Γᶜ = Ω_pos ∪ Ω_neg ∧ frontier Ω_pos ⊆ Γ ∧ frontier Ω_neg ⊆ Γ ∧
      D_open ⊆ Ω_pos ∧
      (∀ z : C.P_can.Vertex, z ∉ Finset.univ.image w → C.unitProj z ∈ Ω_neg →
        C.unitPrimalOpenCap z ⊆ Ω_neg) := by
    have hD_in : ∀ {A B : Set (RoundSphere 2 (0 : Euc 3) 1)},
        IsOpen A → IsOpen B → Disjoint A B → Γᶜ = A ∪ B → u_ν ∈ A → D_open ⊆ A := by
      intro A B hA hB hAB huAB huA y hy
      by_contra hyA
      have hyB : y ∈ B := (huAB ▸ hD_sub hy).resolve_left hyA
      obtain ⟨z, _, hzA, hzB⟩ := hD_preconn A B hA hB (fun q hq ↦ huAB ▸ hD_sub hq)
        ⟨u_ν, huν_mem, huA⟩ ⟨y, hy, hyB⟩
      exact Set.disjoint_left.mp hAB hzA hzB
    rcases (hu12 ▸ hD_sub huν_mem : u_ν ∈ Ω₁ ∪ Ω₂) with h1 | h2
    · exact ⟨Ω₁, Ω₂, hO1, hO2, hne1, hne2, hcn1, hcn2, hd12, hu12, hfr1, hfr2,
        hD_in hO1 hO2 hd12 hu12 h1,
        fun z hz hzm ↦ hcap_in Ω₂ (Set.mem_insert_of_mem _ rfl) z hz hzm⟩
    · exact ⟨Ω₂, Ω₁, hO2, hO1, hne2, hne1, hcn2, hcn1, hd12.symm,
        hu12.trans (Set.union_comm _ _), hfr2, hfr1,
        hD_in hO2 hO1 hd12.symm (hu12.trans (Set.union_comm _ _)) h2,
        fun z hz hzm ↦ hcap_in Ω₁ (Set.mem_insert _ _) z hz hzm⟩
  obtain ⟨Ω_pos, Ω_neg, hOp, hOn, hnep, hnen, hcnp, hcnn, hdpn, hupn, hfrp, hfrn, hD_sub_p,
    hcap_n⟩ := hpick
  have hgt_imp_pos : ∀ z : C.P_can.Vertex, z ∉ Finset.univ.image w →
      C.r_mid * d < ⟪ν, z.1 - C.c⟫ → C.unitProj z ∈ Ω_pos := by
    intro z hz hgt
    obtain ⟨u, hu_cap, hu_D⟩ := hinter_cap z hgt
    have hu_p : u ∈ Ω_pos := hD_sub_p hu_D
    have hz_not_Γ : C.unitProj z ∉ Γ := by
      intro hΓ; dsimp only [Γ, spherePolygonTrace] at hΓ; rw [Set.mem_iUnion] at hΓ
      obtain ⟨i, hi⟩ := hΓ
      have h1 : z ≠ w i := fun h ↦ hz (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      have h2 : z ≠ w (cycNextFin (by decide : 0 < 3) i) :=
        fun h ↦ hz (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hzc : C.unitProj z ∈ C.unitPrimalOpenCap z :=
        Metric.mem_ball.mpr (by rw [dist_self]; exact (C.canCapAngle_mem_Ioo z).1)
      rcases (C.sphereGeodSeg_adj_caps hseg (cyc.hadj i)).2.2.1 hi with ha | hb
      · exact Set.disjoint_left.mp (C.unitPrimalOpenCap_disjoint_closedCap hseg h1) hzc ha
      · exact Set.disjoint_left.mp (C.unitPrimalOpenCap_disjoint_closedCap hseg h2) hzc hb
    rcases (hupn ▸ hz_not_Γ : C.unitProj z ∈ Ω_pos ∪ Ω_neg) with hp | hn
    · exact hp
    · exact (Set.disjoint_left.mp hdpn hu_p (hcap_n z hz hn hu_cap)).elim
  have hlt_imp_neg : ∀ z : C.P_can.Vertex, z ∉ Finset.univ.image w →
      ⟪ν, z.1 - C.c⟫ < C.r_mid * d → C.unitProj z ∈ Ω_neg := by
    by_cases hd0 : d = 0
    · have h0_comb : (C.canTangentLen (w 1) + C.canTangentLen (w 2)) • x 0 +
          (C.canTangentLen (w 2) + C.canTangentLen (w 0)) • x 1 +
          (C.canTangentLen (w 0) + C.canTangentLen (w 1)) • x 2 = 0 := by
        have hp0 := hp_inc_eq_dν
        rw [hd0, zero_smul] at hp0
        have hS : 0 < C.canTangentLen (w 0) + C.canTangentLen (w 1) + C.canTangentLen (w 2) := by
          linarith [C.canTangentLen_pos (w 0), C.canTangentLen_pos (w 1), C.canTangentLen_pos (w 2)]
        have := congrArg
          (fun z : Euc 3 ↦ (2 * (C.canTangentLen (w 0) + C.canTangentLen (w 1) +
            C.canTangentLen (w 2))) • z) hp0
        rwa [smul_smul, mul_inv_cancel₀ (by positivity), one_smul, smul_zero] at this
      intro z _ hlt
      rw [hd0, mul_zero] at hlt
      exact threeCycle_d0_lt_neg C w x (fun _ ↦ rfl) ν hν_norm hcross_x_pos
        (fun i ↦ by rw [hν_dot_x i, hd0]) (fun i ↦ by rw [hν_dot_w i, hd0, mul_zero])
        h0_comb hcnp hupn (by rwa [← hd0]) (by rwa [← hd0]) (by rwa [← hd0]) z hlt
    · exact threeCycle_dpos_lt_neg C hseg w hadj01 hadj12 hadj20 x (fun _ ↦ rfl) ν d
        hν_norm (lt_of_le_of_ne hd_nn (Ne.symm hd0)) hcross_x_pos hν_dot_x hp_inc_eq_dν
        hcnp hupn (hD_sub_p huν_mem)
  refine ⟨ν, d, Ω_pos, Ω_neg, hν_norm, hd_nn, hd_lt1, hcross_w_ne, hν_dot_w,
    hOp, hOn, hnep, hnen, hcnp, hcnn, hdpn, hupn, hfrp, hfrn, fun z hz ↦ ?_⟩
  have hne := hoff_ne z hz
  refine ⟨hne, ?_, ?_⟩
  · constructor
    · intro hp
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (Set.disjoint_left.mp hdpn hp (hlt_imp_neg z hz hlt)).elim
      · exact hgt
    · exact hgt_imp_pos z hz
  · constructor
    · intro hn
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt
      · exact (Set.disjoint_left.mp hdpn (hgt_imp_pos z hz hgt) hn).elim
    · exact hlt_imp_neg z hz

-- tier: T1
/-- **Topological Nesting of Disjoint Simple Cycles**: if `c_a, c_b` are vertex-disjoint cycles
with open connected Jordan partitions `(Ω_in_a, Ω_out_a)` and `(Ω_in_b, Ω_out_b)`, and
`V(c_b) ⊂ Ω_in_a` while `V(c_a) ⊂ Ω_out_b`, then `Ω_in_b ⊆ Ω_in_a`. -/
private lemma jordan_nested_of_traces {P : ConvexPolytope 3}
    (C : CanonicalMidsphere3 P) (hseg : C.HasEdgeSegmentTangency)
    (c_a c_b : SimpleGraphCycle C.P_can.oneSkeleton)
    (hdisj : Disjoint c_a.vertexFinset c_b.vertexFinset)
    {Ω_in_a Ω_out_a Ω_in_b Ω_out_b : Set (RoundSphere 2 (0 : Euc 3) 1)}
    (hOia : IsOpen Ω_in_a) (hOoa : IsOpen Ω_out_a)
    (hOib : IsOpen Ω_in_b) (hOob : IsOpen Ω_out_b)
    (hne_ib : Ω_in_b.Nonempty) (hne_ob : Ω_out_b.Nonempty)
    (hcn_ib : IsConnected Ω_in_b)
    (hd_a : Disjoint Ω_in_a Ω_out_a) (hd_b : Disjoint Ω_in_b Ω_out_b)
    (hu_a : (spherePolygonTrace (by have := c_a.hℓ; omega)
      (fun i ↦ C.unitProj (c_a.v i)))ᶜ = Ω_in_a ∪ Ω_out_a)
    (hu_b : (spherePolygonTrace (by have := c_b.hℓ; omega)
      (fun i ↦ C.unitProj (c_b.v i)))ᶜ = Ω_in_b ∪ Ω_out_b)
    (hfr_ib : frontier Ω_in_b ⊆ spherePolygonTrace (by have := c_b.hℓ; omega)
      (fun i ↦ C.unitProj (c_b.v i)))
    (hb_in_a : ∀ i : Fin c_b.ℓ, C.unitProj (c_b.v i) ∈ Ω_in_a)
    (ha_out_b : ∀ i : Fin c_a.ℓ, C.unitProj (c_a.v i) ∈ Ω_out_b) :
    Ω_in_b ⊆ Ω_in_a := by
  have hℓa : 0 < c_a.ℓ := by have := c_a.hℓ; omega
  have hℓb : 0 < c_b.ℓ := by have := c_b.hℓ; omega
  set Γa := spherePolygonTrace hℓa (fun i ↦ C.unitProj (c_a.v i))
  set Γb := spherePolygonTrace hℓb (fun i ↦ C.unitProj (c_b.v i))
  -- Helper: any edge trace of a disjoint cycle stays inside one open component:
  have htrace_sub : ∀ (c1 c2 : SimpleGraphCycle C.P_can.oneSkeleton),
      Disjoint c1.vertexFinset c2.vertexFinset →
      ∀ (A B : Set (RoundSphere 2 (0 : Euc 3) 1)),
        IsOpen A → IsOpen B → Disjoint A B →
        (spherePolygonTrace (by have := c1.hℓ; omega) (fun i ↦ C.unitProj (c1.v i)))ᶜ = A ∪ B →
        (∀ i : Fin c2.ℓ, C.unitProj (c2.v i) ∈ A) →
        spherePolygonTrace (by have := c2.hℓ; omega) (fun i ↦ C.unitProj (c2.v i)) ⊆ A := by
    intro c1 c2 hdj A B hA hB hAB hu1 h2A x hx
    have hℓ1 : 0 < c1.ℓ := by have := c1.hℓ; omega
    have hℓ2 : 0 < c2.ℓ := by have := c2.hℓ; omega
    dsimp only [spherePolygonTrace] at hx
    rw [Set.mem_iUnion] at hx
    obtain ⟨j, hxj⟩ := hx
    set u := c2.v j; set v := c2.v (cycNextFin hℓ2 j)
    have hseg_cov : sphereGeodSeg (C.unitProj u) (C.unitProj v) ⊆ A ∪ B := by
      intro y hy
      rw [← hu1]
      intro hy1
      dsimp only [spherePolygonTrace] at hy1
      rw [Set.mem_iUnion] at hy1
      obtain ⟨k, hyk⟩ := hy1
      have hu_not : u ∉ c1.vertexFinset :=
        Finset.disjoint_right.mp hdj (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      have hv_not : v ∉ c1.vertexFinset :=
        Finset.disjoint_right.mp hdj (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have h1 : c1.v k ≠ u := fun h ↦ hu_not (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))
      have h2 : c1.v k ≠ v := fun h ↦ hv_not (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))
      have h3 : c1.v (cycNextFin hℓ1 k) ≠ u :=
        fun h ↦ hu_not (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have h4 : c1.v (cycNextFin hℓ1 k) ≠ v :=
        fun h ↦ hv_not (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      rcases (C.sphereGeodSeg_adj_caps hseg (c1.hadj k)).2.2.1 hyk with ha | hb
      · exact Set.disjoint_left.mp
          ((C.sphereGeodSeg_adj_caps hseg (c2.hadj j)).2.2.2 _ h1 h2) hy ha
      · exact Set.disjoint_left.mp
          ((C.sphereGeodSeg_adj_caps hseg (c2.hadj j)).2.2.2 _ h3 h4) hy hb
    -- Preconnectedness of `sphereGeodSeg (C.unitProj u) (C.unitProj v)` via `sphereGeodCurve`:
    have hd_pos : 0 < dist (C.unitProj u) (C.unitProj v) := by
      rw [(C.sphereGeodSeg_adj_caps hseg (c2.hadj j)).1]
      exact add_pos (C.canCapAngle_mem_Ioo _).1 (C.canCapAngle_mem_Ioo _).1
    have hd_lt := (C.sphereGeodSeg_adj_caps hseg (c2.hadj j)).2.1
    let g (s : ℝ) : RoundSphere 2 (0 : Euc 3) 1 :=
      mkUnitSphere (sphereGeodCurve (C.unitProj u) (C.unitProj v) s)
        (norm_sphereGeodCurve hd_pos hd_lt s)
    have hg_cont : Continuous g := by
      have h1 : Continuous (sphereGeodCurve (C.unitProj u) (C.unitProj v)) := by
        unfold sphereGeodCurve; fun_prop
      have h2 : Continuous (fun s : ℝ ↦
          (⟨sphereGeodCurve (C.unitProj u) (C.unitProj v) s,
            mem_sphere_zero_iff_norm.mpr (norm_sphereGeodCurve hd_pos hd_lt s)⟩ :
            Metric.sphere (0 : Euc 3) 1)) := h1.subtype_mk _
      exact (RoundSphere.homeomorphSphere 2 (0 : Euc 3) 1).symm.continuous.comp h2
    have hg_img : g '' Set.Icc 0 (dist (C.unitProj u) (C.unitProj v)) =
        sphereGeodSeg (C.unitProj u) (C.unitProj v) := by
      ext y; rw [mem_sphereGeodSeg_iff_exists_arclength hd_pos hd_lt]
      constructor
      · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, rfl⟩
      · rintro ⟨s, hs, hy⟩; exact ⟨s, hs, RoundSphere.ext (Subtype.ext hy.symm)⟩
    have hpre : IsPreconnected (sphereGeodSeg (C.unitProj u) (C.unitProj v)) := by
      rw [← hg_img]; exact isPreconnected_Icc.image g hg_cont.continuousOn
    by_contra hxA
    have hxB : x ∈ B := (hseg_cov hxj).resolve_left hxA
    obtain ⟨z, _, hzA, hzB⟩ := hpre A B hA hB hseg_cov
      ⟨C.unitProj u, left_mem_sphereGeodSeg _ _, h2A j⟩ ⟨x, hxj, hxB⟩
    exact Set.disjoint_left.mp hAB hzA hzB
  have hΓb_in_a : Γb ⊆ Ω_in_a := htrace_sub c_a c_b hdisj Ω_in_a Ω_out_a hOia hOoa hd_a hu_a hb_in_a
  have hΓa_out_b : Γa ⊆ Ω_out_b :=
    htrace_sub c_b c_a hdisj.symm Ω_out_b Ω_in_b hOob hOib hd_b.symm
      (hu_b.trans (Set.union_comm _ _)) ha_out_b
  have hOib_sub : Ω_in_b ⊆ Ω_in_a ∪ Ω_out_a := by
    intro x hx; rw [← hu_a]
    exact fun hxΓa ↦ Set.disjoint_left.mp hd_b hx (hΓa_out_b hxΓa)
  -- Either `Ω_in_b ⊆ Ω_in_a` or `Ω_in_b ⊆ Ω_out_a`; rule out the latter via `frontier Ω_in_b`:
  intro x hx
  by_contra hx_not
  have hx_oa : x ∈ Ω_out_a := (hOib_sub hx).resolve_left hx_not
  have hOib_sub_oa : Ω_in_b ⊆ Ω_out_a := by
    intro y hy
    by_contra hy_not
    have hy_ia : y ∈ Ω_in_a := (hOib_sub hy).resolve_right hy_not
    obtain ⟨z, _, hz1, hz2⟩ := hcn_ib.isPreconnected Ω_in_a Ω_out_a hOia hOoa hOib_sub
      ⟨y, hy, hy_ia⟩ ⟨x, hx, hx_oa⟩
    exact Set.disjoint_left.mp hd_a hz1 hz2
  -- Since `RoundSphere 2 0 1` is connected and `Ω_in_b`, `(closure Ω_in_b)ᶜ ⊇ Ω_out_b` are
  -- nonempty, `frontier Ω_in_b` is nonempty:
  have hfr_ne : (frontier Ω_in_b).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hcl_eq : closure Ω_in_b = Ω_in_b := by
      apply Set.Subset.antisymm _ subset_closure
      intro y hy
      by_contra hyn
      have : y ∈ frontier Ω_in_b := ⟨hy, by rwa [hOib.interior_eq]⟩
      rw [hemp] at this; exact this
    have hclosed : IsClosed Ω_in_b := hcl_eq ▸ isClosed_closure
    have hS2_pre : PreconnectedSpace (RoundSphere 2 (0 : Euc 3) 1) := by
      have hrank : 1 < Module.rank ℝ (Euc 3) := by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
      have hconn_sph : IsConnected (Metric.sphere (0 : Euc 3) 1) :=
        isConnected_sphere hrank 0 zero_le_one
      have : ConnectedSpace (Metric.sphere (0 : Euc 3) 1) := Subtype.connectedSpace hconn_sph
      refine ⟨?_⟩
      have himg : (RoundSphere.homeomorphSphere 2 (0 : Euc 3) 1).symm '' Set.univ = Set.univ :=
        Set.image_univ.trans
          (RoundSphere.homeomorphSphere 2 (0 : Euc 3) 1).symm.surjective.range_eq
      rw [← himg]
      exact isPreconnected_univ.image _
        (RoundSphere.homeomorphSphere 2 (0 : Euc 3) 1).symm.continuous.continuousOn
    have hclopen : IsClopen Ω_in_b := ⟨hclosed, hOib⟩
    rcases isClopen_iff.mp hclopen with hemp' | huniv'
    · exact hne_ib.ne_empty hemp'
    · obtain ⟨y, hy⟩ := hne_ob
      exact Set.disjoint_left.mp hd_b (huniv'.symm ▸ Set.mem_univ y) hy
  obtain ⟨p, hp⟩ := hfr_ne
  have hp_ia : p ∈ Ω_in_a := hΓb_in_a (hfr_ib hp)
  have hp_cl_oa : p ∈ closure Ω_out_a := closure_mono hOib_sub_oa hp.1
  have hp_not_cl : p ∉ closure Ω_out_a := by
    intro hmem
    obtain ⟨q, hq1, hq2⟩ := mem_closure_iff.mp hmem Ω_in_a hOia hp_ia
    exact Set.disjoint_left.mp hd_a hq1 hq2
  exact hp_not_cl hp_cl_oa

-- tier: T1
private lemma tentacle_octVert_natAbs_sum {n : ℕ} (q : OctSubVert n) :
    (octX q).natAbs + (octY q).natAbs + (octZ q).natAbs = n := by
  have h : |octX q| + |octY q| + |octZ q| = (n : ℤ) := q.2
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.abs_eq_natAbs] at h
  exact_mod_cast h

-- tier: T1
private lemma tentacle_octVert_ext {n : ℕ} {q₁ q₂ : OctSubVert n}
    (hx : octX q₁ = octX q₂) (hy : octY q₁ = octY q₂) (hz : octZ q₁ = octZ q₂) : q₁ = q₂ := by
  dsimp [octX, octY, octZ, octCoord] at hx hy hz
  exact Subtype.ext (Prod.ext (Fin.ext (by omega))
    (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

-- tier: T1
private lemma tentacle_octXYZ_mkOctVert (n : ℕ) (x y z : ℤ) (h : |x| + |y| + |z| = (n : ℤ)) :
    octX (mkOctVert n x y z h) = x ∧
    octY (mkOctVert n x y z h) = y ∧
    octZ (mkOctVert n x y z h) = z := by
  have hx1 := neg_abs_le x; have hy1 := neg_abs_le y; have hz1 := neg_abs_le z
  have hx := abs_nonneg x; have hy := abs_nonneg y; have hz := abs_nonneg z
  refine ⟨?_, ?_, ?_⟩ <;> (dsimp [octX, octY, octZ, mkOctVert, octCoord]; omega)

-- tier: T1
private lemma tentacle_octXYZ_octTri {n : ℕ} (hn : 2 ≤ n) (t : OctSubTri n) (i : Fin 3) :
    octX (octTri n hn t i) = octSgn t.1.1 * ((octUnsigned n t i).1 : ℤ) ∧
    octY (octTri n hn t i) = octSgn t.1.2.1 * ((octUnsigned n t i).2.1 : ℤ) ∧
    octZ (octTri n hn t i) = octSgn t.1.2.2 * ((octUnsigned n t i).2.2 : ℤ) := by
  dsimp [octTri]; exact tentacle_octXYZ_mkOctVert n _ _ _ _

-- tier: T1
private lemma tentacle_octSgn_natAbs (z : ℤ) :
    octSgn (decide (0 ≤ z)) * (z.natAbs : ℤ) = z := by
  by_cases h : 0 ≤ z
  · simp [h, octSgn, Int.natAbs_of_nonneg h]
  · simp only [h, decide_false, octSgn, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul]
    have h1 : (z.natAbs : ℤ) = -z := Int.ofNat_natAbs_of_nonpos (le_of_not_ge h)
    linarith

-- tier: T1
private lemma tentacle_octUnsigned_lt {n : ℕ} (t : OctSubTri n) (hlt : t.2.1.1 + t.2.2.1 < n) :
    octUnsigned n t 0 = (t.2.1.1 + 1, t.2.2.1, n - 1 - t.2.1.1 - t.2.2.1) ∧
    octUnsigned n t 1 = (t.2.1.1, t.2.2.1 + 1, n - 1 - t.2.1.1 - t.2.2.1) ∧
    octUnsigned n t 2 = (t.2.1.1, t.2.2.1, n - 1 - t.2.1.1 - t.2.2.1 + 1) := by
  refine ⟨?_, ?_, ?_⟩ <;> (dsimp [octUnsigned]; split_ifs; rfl)

-- tier: T1
private lemma tentacle_octXYZ_octBaseVert (n : ℕ) (hn : 2 ≤ n) :
    (octX (octBaseVert n hn 0) = (n : ℤ) ∧ octY (octBaseVert n hn 0) = 0 ∧
      octZ (octBaseVert n hn 0) = 0) ∧
    (octX (octBaseVert n hn 1) = (n : ℤ) - 1 ∧ octY (octBaseVert n hn 1) = 1 ∧
      octZ (octBaseVert n hn 1) = 0) ∧
    (octX (octBaseVert n hn 2) = (n : ℤ) - 1 ∧ octY (octBaseVert n hn 2) = 0 ∧
      octZ (octBaseVert n hn 2) = 1) := by
  have hlt : (octSpliceTri n hn).2.1.1 + (octSpliceTri n hn).2.2.1 < n := by
    dsimp [octSpliceTri]; omega
  have hu := tentacle_octUnsigned_lt (octSpliceTri n hn) hlt
  have h0 := tentacle_octXYZ_octTri hn (octSpliceTri n hn) 0
  have h1 := tentacle_octXYZ_octTri hn (octSpliceTri n hn) 1
  have h2 := tentacle_octXYZ_octTri hn (octSpliceTri n hn) 2
  rw [hu.1] at h0; rw [hu.2.1] at h1; rw [hu.2.2] at h2
  dsimp [octBaseVert, octSpliceTri, octSgn] at h0 h1 h2 ⊢
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> omega

-- tier: T2
/-- **Combinatorial Diameter Bound for `antiprismTentacle n s`** (`H_{n,s}`):
`combDiam (antiprismTentacle n s hs hsn) ≤ 4 * n`. -/
theorem antiprismTentacle_combDiam_le (n s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ n) :
    (antiprismTentacle n s hs hsn).combDiam ≤ 4 * n := by
  have hn : 2 ≤ n := hs.trans hsn
  let H := antiprismTentacle n s hs hsn
  obtain ⟨_, _, _, _, _, eV, _, hadj_H, _, _⟩ := antiprismTentacle_card_and_maxDegree n s hs hsn
  have hconn := oneSkeleton_connected H
  -- Every `octSub` edge is an edge of `H`:
  have hoct_adj : ∀ (t : OctSubTri n) (i j : Fin 3), i ≠ j →
      H.oneSkeleton.Adj (eV (Sum.inl (octTri n hn t i))) (eV (Sum.inl (octTri n hn t j))) := by
    intro t i j hij
    by_cases hsp : t = octSpliceTri n hn
    · subst hsp
      have hbase : ∀ k : Fin 3, Sum.inl (octTri n hn (octSpliceTri n hn) k) =
          tentacleEmbedVert n s hn (⟨0, by omega⟩, k) := fun _ ↦ rfl
      rw [hadj_H, hbase i, hbase j]
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact ⟨Sum.inr ⟨Sum.inl (⟨0, by omega⟩, 0, true), Sum.inl_ne_inr⟩,
          0, 1, by decide, rfl, rfl⟩
      · exact ⟨Sum.inr ⟨Sum.inl (⟨0, by omega⟩, 2, true), Sum.inl_ne_inr⟩,
          1, 0, by decide, rfl, rfl⟩
      · exact ⟨Sum.inr ⟨Sum.inl (⟨0, by omega⟩, 0, true), Sum.inl_ne_inr⟩,
          1, 0, by decide, rfl, rfl⟩
      · exact (hij rfl).elim
      · exact ⟨Sum.inr ⟨Sum.inl (⟨0, by omega⟩, 1, true), Sum.inl_ne_inr⟩,
          0, 1, by decide, rfl, rfl⟩
      · exact ⟨Sum.inr ⟨Sum.inl (⟨0, by omega⟩, 2, true), Sum.inl_ne_inr⟩,
          0, 1, by decide, rfl, rfl⟩
      · exact ⟨Sum.inr ⟨Sum.inl (⟨0, by omega⟩, 1, true), Sum.inl_ne_inr⟩,
          1, 0, by decide, rfl, rfl⟩
      · exact (hij rfl).elim
    · exact (hadj_H _ _).mpr ⟨Sum.inl ⟨t, hsp⟩, i, j, hij, rfl, rfl⟩
  let q_top : OctSubVert n := mkOctVert n (n : ℤ) 0 0 (by simp)
  let v_top : H.Vertex := eV (Sum.inl q_top)
  have hqtop_xyz := tentacle_octXYZ_mkOctVert n (n : ℤ) 0 0 (by simp)
  -- Helper: if `0 ≤ octX q`, `dist (eV (Sum.inl q)) v_top ≤ n - (octX q).natAbs`:
  have hdist_posX : ∀ k : ℕ, ∀ q : OctSubVert n, 0 ≤ octX q →
      n - (octX q).natAbs ≤ k → H.oneSkeleton.dist (eV (Sum.inl q)) v_top ≤ k := by
    intro k
    induction k with
    | zero =>
      intro q hxq hk0
      have hsum := tentacle_octVert_natAbs_sum q
      have hq_eq : q = q_top := tentacle_octVert_ext
        (by rw [hqtop_xyz.1]; omega) (by rw [hqtop_xyz.2.1]; omega) (by rw [hqtop_xyz.2.2]; omega)
      rw [hq_eq, SimpleGraph.dist_self]
    | succ k ih =>
      intro q hxq hk
      have hsum := tentacle_octVert_natAbs_sum q
      by_cases hXn : (octX q).natAbs = n
      · have hq_eq : q = q_top := tentacle_octVert_ext
          (by rw [hqtop_xyz.1]; omega) (by rw [hqtop_xyz.2.1]; omega) (by rw [hqtop_xyz.2.2]; omega)
        rw [hq_eq, SimpleGraph.dist_self]; exact Nat.zero_le _
      · set X := (octX q).natAbs; set Y := (octY q).natAbs; set Z := (octZ q).natAbs
        have hXlt : X < n := by omega
        set sy : Bool := decide (0 ≤ octY q); set sz : Bool := decide (0 ≤ octZ q)
        have hsy : octSgn sy * (Y : ℤ) = octY q := tentacle_octSgn_natAbs (octY q)
        have hsz : octSgn sz * (Z : ℤ) = octZ q := tentacle_octSgn_natAbs (octZ q)
        by_cases hYpos : 0 < Y
        · let t : OctSubTri n := ((true, sy, sz), (⟨X, hXlt⟩, ⟨Y - 1, by omega⟩))
          have hu := tentacle_octUnsigned_lt t (by dsimp [t]; omega)
          have htx := tentacle_octXYZ_octTri hn t 1
          rw [hu.2.1] at htx
          have ht1 : octTri n hn t 1 = q := tentacle_octVert_ext
            (by rw [htx.1]; dsimp [t, octSgn]; omega)
            (by rw [htx.2.1]; dsimp [t]
                have hY1 : ((Y - 1 : ℕ) : ℤ) + 1 = (Y : ℤ) := by omega
                rw [hY1, hsy])
            (by rw [htx.2.2]; dsimp [t]
                have hZ1 : ((n - 1 - X - (Y - 1) : ℕ) : ℤ) = (Z : ℤ) := by omega
                rw [hZ1, hsz])
          set q' := octTri n hn t 0
          have hq'_X : octX q' = ((X + 1 : ℕ) : ℤ) := by
            have h0 := (tentacle_octXYZ_octTri hn t 0).1
            rw [hu.1] at h0; dsimp [q', t, octSgn] at h0 ⊢; rw [h0]; ring
          have hadj1 : H.oneSkeleton.Adj (eV (Sum.inl q)) (eV (Sum.inl q')) := by
            rw [← ht1]; exact hoct_adj t 1 0 (by decide)
          have hstep : H.oneSkeleton.dist (eV (Sum.inl q)) v_top ≤
              H.oneSkeleton.dist (eV (Sum.inl q)) (eV (Sum.inl q')) +
              H.oneSkeleton.dist (eV (Sum.inl q')) v_top := hconn.dist_triangle
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj1] at hstep
          have hih := ih q' (by omega) (by rw [hq'_X, Int.natAbs_natCast]; omega)
          omega
        · have hZpos : 0 < Z := by omega
          let t : OctSubTri n := ((true, sy, sz), (⟨X, hXlt⟩, ⟨Y, by omega⟩))
          have hu := tentacle_octUnsigned_lt t (by dsimp [t]; omega)
          have htx := tentacle_octXYZ_octTri hn t 2
          rw [hu.2.2] at htx
          have ht2 : octTri n hn t 2 = q := tentacle_octVert_ext
            (by rw [htx.1]; dsimp [t, octSgn]; omega)
            (by rw [htx.2.1]; dsimp [t]; exact hsy)
            (by rw [htx.2.2]; dsimp [t]
                have hZ1 : ((n - 1 - X - Y : ℕ) : ℤ) + 1 = (Z : ℤ) := by omega
                rw [hZ1, hsz])
          set q' := octTri n hn t 0
          have hq'_X : octX q' = ((X + 1 : ℕ) : ℤ) := by
            have h0 := (tentacle_octXYZ_octTri hn t 0).1
            rw [hu.1] at h0; dsimp [q', t, octSgn] at h0 ⊢; rw [h0]; ring
          have hadj1 : H.oneSkeleton.Adj (eV (Sum.inl q)) (eV (Sum.inl q')) := by
            rw [← ht2]; exact hoct_adj t 2 0 (by decide)
          have hstep : H.oneSkeleton.dist (eV (Sum.inl q)) v_top ≤
              H.oneSkeleton.dist (eV (Sum.inl q)) (eV (Sum.inl q')) +
              H.oneSkeleton.dist (eV (Sum.inl q')) v_top := hconn.dist_triangle
          rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj1] at hstep
          have hih := ih q' (by omega) (by rw [hq'_X, Int.natAbs_natCast]; omega)
          omega
  -- Helper: if `octX q ≤ 0`, `dist (eV (Sum.inl q)) v_top ≤ (octX q).natAbs + n`:
  have hdist_negX : ∀ k : ℕ, ∀ q : OctSubVert n, octX q ≤ 0 →
      (octX q).natAbs ≤ k → H.oneSkeleton.dist (eV (Sum.inl q)) v_top ≤ k + n := by
    intro k
    induction k with
    | zero =>
      intro q hxq hk0
      have h1 := hdist_posX n q (by omega) (by omega)
      omega
    | succ k ih =>
      intro q hxq hk
      have hsum := tentacle_octVert_natAbs_sum q
      by_cases hX0 : (octX q).natAbs = 0
      · have h1 := hdist_posX n q (by omega) (by omega); omega
      · set X := (octX q).natAbs; set Y := (octY q).natAbs; set Z := (octZ q).natAbs
        set sy : Bool := decide (0 ≤ octY q); set sz : Bool := decide (0 ≤ octZ q)
        have hsy : octSgn sy * (Y : ℤ) = octY q := tentacle_octSgn_natAbs (octY q)
        have hsz : octSgn sz * (Z : ℤ) = octZ q := tentacle_octSgn_natAbs (octZ q)
        let t : OctSubTri n := ((false, sy, sz), (⟨X - 1, by omega⟩, ⟨Y, by omega⟩))
        have hu := tentacle_octUnsigned_lt t (by dsimp [t]; omega)
        have htx := tentacle_octXYZ_octTri hn t 0
        rw [hu.1] at htx
        have hX_neg : (X : ℤ) = -octX q := Int.ofNat_natAbs_of_nonpos hxq
        have ht0 : octTri n hn t 0 = q := tentacle_octVert_ext
          (by rw [htx.1]; dsimp [t, octSgn]; omega)
          (by rw [htx.2.1]; dsimp [t]; exact hsy)
          (by rw [htx.2.2]; dsimp [t]
              have hZ1 : ((n - 1 - (X - 1) - Y : ℕ) : ℤ) = (Z : ℤ) := by omega
              rw [hZ1, hsz])
        set q' := octTri n hn t 1
        have hq'_X : octX q' = -((X - 1 : ℕ) : ℤ) := by
          have h1 := (tentacle_octXYZ_octTri hn t 1).1
          rw [hu.2.1] at h1; dsimp [q', t, octSgn] at h1 ⊢; rw [h1]; ring
        have hadj1 : H.oneSkeleton.Adj (eV (Sum.inl q)) (eV (Sum.inl q')) := by
          rw [← ht0]; exact hoct_adj t 0 1 (by decide)
        have hstep : H.oneSkeleton.dist (eV (Sum.inl q)) v_top ≤
            H.oneSkeleton.dist (eV (Sum.inl q)) (eV (Sum.inl q')) +
            H.oneSkeleton.dist (eV (Sum.inl q')) v_top := hconn.dist_triangle
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj1] at hstep
        have hih := ih q' (by omega) (by rw [hq'_X, Int.natAbs_neg, Int.natAbs_natCast]; omega)
        omega
  -- Tentacle vertices reach `v_top` in `≤ s + 1 ≤ 2 * n` steps:
  have hdist_tent : ∀ r : Fin s, ∀ j : Fin 3,
      H.oneSkeleton.dist (eV (Sum.inr (r, j))) v_top ≤ r.1 + 2 := by
    intro r
    induction hr_val : r.1 generalizing r with
    | zero =>
      intro j
      have hadj0 : H.oneSkeleton.Adj (eV (Sum.inr (r, j))) (eV (Sum.inl (octBaseVert n hn j))) := by
        rw [hadj_H]
        refine ⟨Sum.inr ⟨Sum.inl (⟨0, by omega⟩, j, false), Sum.inl_ne_inr⟩, 1, 0, by decide,
          ?_, rfl⟩
        cases r with | mk rv hrlt => simp only at hr_val; subst hr_val; rfl
      have hbase_d : H.oneSkeleton.dist (eV (Sum.inl (octBaseVert n hn j))) v_top ≤ 1 := by
        have hbv0 := (tentacle_octXYZ_octBaseVert n hn).1
        have hv0 : octBaseVert n hn 0 = q_top := tentacle_octVert_ext
          (by rw [hbv0.1, hqtop_xyz.1])
          (by rw [hbv0.2.1, hqtop_xyz.2.1])
          (by rw [hbv0.2.2, hqtop_xyz.2.2])
        fin_cases j
        · show H.oneSkeleton.dist (eV (Sum.inl (octBaseVert n hn 0))) (eV (Sum.inl q_top)) ≤ 1
          rw [hv0, SimpleGraph.dist_self]; exact Nat.zero_le 1
        · show H.oneSkeleton.dist (eV (Sum.inl (octBaseVert n hn 1))) (eV (Sum.inl q_top)) ≤ 1
          rw [← hv0]; exact (SimpleGraph.dist_eq_one_iff_adj.mpr
            (hoct_adj (octSpliceTri n hn) 1 0 (by decide))).le
        · show H.oneSkeleton.dist (eV (Sum.inl (octBaseVert n hn 2))) (eV (Sum.inl q_top)) ≤ 1
          rw [← hv0]; exact (SimpleGraph.dist_eq_one_iff_adj.mpr
            (hoct_adj (octSpliceTri n hn) 2 0 (by decide))).le
      have hstep : H.oneSkeleton.dist (eV (Sum.inr (r, j))) v_top ≤
          H.oneSkeleton.dist (eV (Sum.inr (r, j))) (eV (Sum.inl (octBaseVert n hn j))) +
          H.oneSkeleton.dist (eV (Sum.inl (octBaseVert n hn j))) v_top := hconn.dist_triangle
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj0] at hstep
      omega
    | succ k ih =>
      intro j
      set r' : Fin s := ⟨k, by omega⟩
      have hadj_dn : H.oneSkeleton.Adj (eV (Sum.inr (r, j))) (eV (Sum.inr (r', j))) := by
        rw [hadj_H]
        refine ⟨Sum.inr ⟨Sum.inl (⟨k + 1, by omega⟩, j, false), Sum.inl_ne_inr⟩, 1, 0, by decide,
          ?_, rfl⟩
        cases r with | mk rv hrlt => simp only at hr_val; subst hr_val; rfl
      have hstep : H.oneSkeleton.dist (eV (Sum.inr (r, j))) v_top ≤
          H.oneSkeleton.dist (eV (Sum.inr (r, j))) (eV (Sum.inr (r', j))) +
          H.oneSkeleton.dist (eV (Sum.inr (r', j))) v_top := hconn.dist_triangle
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj_dn] at hstep
      have hih := ih r' rfl j
      omega
  -- Every vertex `v : H.Vertex` has `dist v v_top ≤ 2 * n`, hence `H.combDiam ≤ 4 * n`:
  have hdist_all : ∀ v : H.Vertex, H.oneSkeleton.dist v v_top ≤ 2 * n := by
    intro v
    obtain ⟨w, rfl⟩ := eV.surjective v
    rcases w with q | ⟨r, j⟩
    · have hsum := tentacle_octVert_natAbs_sum q
      by_cases hx : 0 ≤ octX q
      · exact (hdist_posX n q hx (by omega)).trans (by omega)
      · exact (hdist_negX n q (by omega) (by omega)).trans (by omega)
    · have hr_lt := r.2
      exact (hdist_tent r j).trans (by omega)
  rw [ConvexPolytope.combDiam, SimpleGraph.diam]
  refine ENat.toNat_le_of_le_natCast ?_
  rw [SimpleGraph.ediam_le_iff]
  intro u v
  have hd : H.oneSkeleton.dist u v ≤ 4 * n := by
    have htri : H.oneSkeleton.dist u v ≤
        H.oneSkeleton.dist u v_top + H.oneSkeleton.dist v_top v := hconn.dist_triangle
    rw [SimpleGraph.dist_comm (u := v_top) (v := v)] at htri
    linarith [hdist_all u, hdist_all v]
  rw [← (hconn u v).coe_dist_eq_edist]
  exact_mod_cast hd

-- tier: T2
/-- **Genuine Nested 3-Cycle Family on `antiprismTentacle n s`** (`T₀, V₁, …, V_s`):
for EVERY canonical realization `C : CanonicalMidsphere3 (antiprismTentacle n s hs hsn)` with
`HasEdgeSegmentTangency`:
1. `IsSimplicialPolytope C.P_can` holds unconditionally;
2. `s + 1 ≤ cycleNestingDepth C 3` (via an explicit `IsNestedCycleFamily C (s + 1)` of triangles);
3. Invoking `thm_combinatorial_log_tau` at `ℓ = 3` yields the sharpened lower bound
   `(3 / (7 * N_V - 8)) * (7 / 3 : ℝ) ^ (s / 2) ≤ C.canPackingDistortion ^ 2`. -/
theorem antiprismTentacle_nested_three_cycles (n s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ n)
    (C : CanonicalMidsphere3 (antiprismTentacle n s hs hsn))
    (hseg : C.HasEdgeSegmentTangency) :
    let N_V : ℝ := ((4 * n ^ 2 + 2 + 3 * s : ℕ) : ℝ)
    IsSimplicialPolytope C.P_can ∧
    C.P_can.oneSkeleton.maxDegree = 8 ∧
    s + 1 ≤ cycleNestingDepth C 3 ∧
    (3 / (7 * N_V - 8)) * (7 / 3 : ℝ) ^ (s / 2) ≤ C.canPackingDistortion ^ 2 := by
  dsimp only
  have hn : 2 ≤ n := hs.trans hsn
  have hL : 3 ≤ s + 1 := by omega
  let H := antiprismTentacle n s hs hsn
  let D := (tentacleClosedData n s hs hsn).toSupportTriData3
  obtain ⟨_, hcardV_H, _, _, hmaxdeg_H, eV, heV_val, hadj_H, _, _⟩ :=
    antiprismTentacle_card_and_maxDegree n s hs hsn
  obtain ⟨hemb_inj, _, htri_inj, _, _, hedge_twin⟩ := tentacle_combinatorial_props hs hn
  let eV_can : TentacleVert n s ≃ C.P_can.Vertex := eV.trans C.iso.symm.toEquiv
  have hadj_can : ∀ x y : TentacleVert n s,
      C.P_can.oneSkeleton.Adj (eV_can x) (eV_can y) ↔
        ∃ (t : TentacleTri n s hn) (i j : Fin 3),
          i ≠ j ∧ tentacleTri n s hs hn t i = x ∧ tentacleTri n s hs hn t j = y := fun x y ↦ by
    change C.P_can.oneSkeleton.Adj (C.iso.symm (eV x)) (C.iso.symm (eV y)) ↔ _
    exact (C.iso.symm.map_adj_iff).trans (hadj_H x y)
  -- Max degree transfer `C.P_can.oneSkeleton.maxDegree = 8`:
  have hmaxdeg_can : C.P_can.oneSkeleton.maxDegree = 8 := by
    rw [← hmaxdeg_H]
    have hdeg_eq : ∀ v : H.Vertex,
        H.oneSkeleton.degree v = C.P_can.oneSkeleton.degree (C.iso.symm v) :=
      fun v ↦ (C.iso.symm.degree_eq v).symm
    apply le_antisymm
    · exact SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun u ↦ by
        have h1 := hdeg_eq (C.iso u)
        rw [C.iso.symm_apply_apply] at h1
        rw [← h1]; exact H.oneSkeleton.degree_le_maxDegree (C.iso u)
    · exact SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v ↦ by
        rw [hdeg_eq v]; exact C.P_can.oneSkeleton.degree_le_maxDegree (C.iso.symm v)
  -- Helper: interior ball around `C.c` guarantees a vertex with `⟪ν, z - C.c⟫ < C.r_mid * d`:
  obtain ⟨r_in, hr_in_pos, hball_in⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp C.c_mem_interior)
  have hex_vert_lt : ∀ (ν : Euc 3) (d : ℝ), ‖ν‖ = 1 → 0 ≤ d →
      ∃ z₀ : C.P_can.Vertex, ⟪ν, z₀.1 - C.c⟫ < C.r_mid * d := by
    intro ν d hν hd
    by_contra hall_ge; push Not at hall_ge
    let p_neg : Euc 3 := C.c - (r_in / 2) • ν
    have hp_ball : p_neg ∈ Metric.ball C.c r_in := by
      have hp_sub : p_neg - C.c = -((r_in / 2) • ν) := by dsimp [p_neg]; abel
      rw [Metric.mem_ball, dist_eq_norm, hp_sub, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity), hν, mul_one]; linarith
    have hp_Q : p_neg ∈ convexHull ℝ C.P_can.vertices :=
      C.P_can.carrier_eq_convexHull_vertices ▸ hball_in hp_ball
    have hsub_ge : convexHull ℝ C.P_can.vertices ⊆ {y : Euc 3 | C.r_mid * d ≤ ⟪ν, y - C.c⟫} :=
      convexHull_min (fun y hy ↦ hall_ge ⟨y, hy⟩) fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ by
        show C.r_mid * d ≤ ⟪ν, (a • y₁ + b • y₂) - C.c⟫
        have hs' : (a • y₁ + b • y₂) - C.c = a • (y₁ - C.c) + b • (y₂ - C.c) := by
          calc (a • y₁ + b • y₂) - C.c = (a • y₁ + b • y₂) - (a + b) • C.c := by rw [hab, one_smul]
            _ = _ := by module
        rw [hs', inner_add_right, inner_smul_right, inner_smul_right]
        calc C.r_mid * d = (a + b) * (C.r_mid * d) := by rw [hab, one_mul]
          _ = a * (C.r_mid * d) + b * (C.r_mid * d) := add_mul _ _ _
          _ ≤ a * ⟪ν, y₁ - C.c⟫ + b * ⟪ν, y₂ - C.c⟫ :=
              add_le_add (mul_le_mul_of_nonneg_left hy₁ ha) (mul_le_mul_of_nonneg_left hy₂ hb)
    have hge : C.r_mid * d ≤ ⟪ν, p_neg - C.c⟫ := hsub_ge hp_Q
    have hp_sub : p_neg - C.c = -((r_in / 2) • ν) := by dsimp [p_neg]; abel
    have hval : ⟪ν, p_neg - C.c⟫ = -(r_in / 2) := by
      rw [hp_sub, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, hν,
        one_pow, mul_one]
    rw [hval] at hge; nlinarith [C.r_mid_pos]
  -- Helper: any walk avoiding a simple cycle stays inside the same open Jordan component:
  have hwalk_same_comp : ∀ (c : SimpleGraphCycle C.P_can.oneSkeleton)
      (A B : Set (RoundSphere 2 (0 : Euc 3) 1)),
      IsOpen A → IsOpen B → Disjoint A B →
      (spherePolygonTrace (by have := c.hℓ; omega) (fun i ↦ C.unitProj (c.v i)))ᶜ = A ∪ B →
      ∀ {u v : C.P_can.Vertex} (p : C.P_can.oneSkeleton.Walk u v),
        (∀ z ∈ p.support, z ∉ c.vertexFinset) → (C.unitProj u ∈ A ↔ C.unitProj v ∈ A) := by
    intro c A B hA hB hAB huAB u v p hp
    have hℓ0 : 0 < c.ℓ := by have := c.hℓ; omega
    have hedge : ∀ a b : C.P_can.Vertex, C.P_can.oneSkeleton.Adj a b →
        a ∉ c.vertexFinset → b ∉ c.vertexFinset → (C.unitProj a ∈ A ↔ C.unitProj b ∈ A) := by
      intro a b hadj ha hb
      have hcov : sphereGeodSeg (C.unitProj a) (C.unitProj b) ⊆ A ∪ B := by
        intro y hy; rw [← huAB]; intro hyΓ
        dsimp only [spherePolygonTrace] at hyΓ
        rw [Set.mem_iUnion] at hyΓ
        obtain ⟨k, hyk⟩ := hyΓ
        have h1 : c.v k ≠ a := fun h ↦ ha (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))
        have h2 : c.v k ≠ b := fun h ↦ hb (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))
        have h3 : c.v (cycNextFin hℓ0 k) ≠ a :=
          fun h ↦ ha (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have h4 : c.v (cycNextFin hℓ0 k) ≠ b :=
          fun h ↦ hb (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
        rcases (C.sphereGeodSeg_adj_caps hseg (c.hadj k)).2.2.1 hyk with hca | hcb
        · exact Set.disjoint_left.mp ((C.sphereGeodSeg_adj_caps hseg hadj).2.2.2 _ h1 h2) hy hca
        · exact Set.disjoint_left.mp ((C.sphereGeodSeg_adj_caps hseg hadj).2.2.2 _ h3 h4) hy hcb
      have hd_pos : 0 < dist (C.unitProj a) (C.unitProj b) := by
        rw [(C.sphereGeodSeg_adj_caps hseg hadj).1]
        exact add_pos (C.canCapAngle_mem_Ioo _).1 (C.canCapAngle_mem_Ioo _).1
      have hd_lt := (C.sphereGeodSeg_adj_caps hseg hadj).2.1
      let g (t0 : ℝ) : RoundSphere 2 (0 : Euc 3) 1 :=
        mkUnitSphere (sphereGeodCurve (C.unitProj a) (C.unitProj b) t0)
          (norm_sphereGeodCurve hd_pos hd_lt t0)
      have hg_cont : Continuous g := by
        have h1 : Continuous (sphereGeodCurve (C.unitProj a) (C.unitProj b)) := by
          unfold sphereGeodCurve; fun_prop
        have h2 : Continuous (fun t0 : ℝ ↦
            (⟨sphereGeodCurve (C.unitProj a) (C.unitProj b) t0,
              mem_sphere_zero_iff_norm.mpr (norm_sphereGeodCurve hd_pos hd_lt t0)⟩ :
              Metric.sphere (0 : Euc 3) 1)) := h1.subtype_mk _
        exact (RoundSphere.homeomorphSphere 2 (0 : Euc 3) 1).symm.continuous.comp h2
      have hg_img : g '' Set.Icc 0 (dist (C.unitProj a) (C.unitProj b)) =
          sphereGeodSeg (C.unitProj a) (C.unitProj b) := by
        ext y; rw [mem_sphereGeodSeg_iff_exists_arclength hd_pos hd_lt]
        constructor
        · rintro ⟨t0, ht0, rfl⟩; exact ⟨t0, ht0, rfl⟩
        · rintro ⟨t0, ht0, hy⟩; exact ⟨t0, ht0, RoundSphere.ext (Subtype.ext hy.symm)⟩
      have hpre : IsPreconnected (sphereGeodSeg (C.unitProj a) (C.unitProj b)) := by
        rw [← hg_img]; exact isPreconnected_Icc.image g hg_cont.continuousOn
      constructor
      · intro haA; by_contra hbA
        have hbB : C.unitProj b ∈ B := (hcov (right_mem_sphereGeodSeg _ _)).resolve_left hbA
        obtain ⟨z, _, hzA, hzB⟩ := hpre A B hA hB hcov
          ⟨C.unitProj a, left_mem_sphereGeodSeg _ _, haA⟩
          ⟨C.unitProj b, right_mem_sphereGeodSeg _ _, hbB⟩
        exact Set.disjoint_left.mp hAB hzA hzB
      · intro hbA; by_contra haA
        have haB : C.unitProj a ∈ B := (hcov (left_mem_sphereGeodSeg _ _)).resolve_left haA
        obtain ⟨z, _, hzA, hzB⟩ := hpre A B hA hB hcov
          ⟨C.unitProj b, right_mem_sphereGeodSeg _ _, hbA⟩
          ⟨C.unitProj a, left_mem_sphereGeodSeg _ _, haB⟩
        exact Set.disjoint_left.mp hAB hzA hzB
    induction p with
    | nil => rfl
    | @cons a b c_v hadj p_rest ih =>
      exact (hedge a b hadj (hp a (by simp)) (hp b (by simp))).trans
        (ih fun z hz ↦
          hp z (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem a hz))
  -- 1. Prove `IsSimplicialPolytope C.P_can` via `threeCycle_incenter_jordan` +
  --    `facets_eq_of_edge_closed_triangles`:
  have hSimp_can : IsSimplicialPolytope C.P_can := by
    have hex_G : ∀ t : TentacleTri n s hn,
        ∃ G_t : C.P_can.Facet,
          G_t.vertices =
            Finset.univ.image (fun i : Fin 3 ↦ eV_can (tentacleTri n s hs hn t i)) := by
      intro t
      let w_t (i : Fin 3) : C.P_can.Vertex := eV_can (tentacleTri n s hs hn t i)
      have hadj_wt : ∀ i j : Fin 3, i ≠ j → C.P_can.oneSkeleton.Adj (w_t i) (w_t j) :=
        fun i j hij ↦ (hadj_can _ _).mpr ⟨t, i, j, hij, rfl, rfl⟩
      obtain ⟨ν_t, d_t, Ωp, Ωn, hν_t, hd_nn, _, hc_ne, hon_t, hOp, hOn, _, _, _, _, hdpn, hupn,
        _, _, hsep⟩ :=
        threeCycle_incenter_jordan C hseg w_t
          (hadj_wt 0 1 (by decide)) (hadj_wt 1 2 (by decide)) (hadj_wt 2 0 (by decide))
      let cyc_t : SimpleGraphCycle C.P_can.oneSkeleton :=
        { ℓ := 3, hℓ := le_rfl, v := w_t,
          hinj := eV_can.injective.comp (htri_inj t),
          hadj := fun i ↦ by fin_cases i; exact hadj_wt 0 1 (by decide)
                             exact hadj_wt 1 2 (by decide); exact hadj_wt 2 0 (by decide) }
      -- Complement of triangle `S_H` in `H` is connected via `D.normal t`:
      let S_H : Finset H.Vertex :=
        Finset.univ.image (fun i : Fin 3 ↦ eV (tentacleTri n s hs hn t i))
      have hne_sdiff : (Finset.univ \ S_H).Nonempty := by
        have hwH_inj : Function.Injective (fun i : Fin 3 ↦ eV (tentacleTri n s hs hn t i)) :=
          eV.injective.comp (htri_inj t)
        have hcardF : S_H.card = 3 := by
          rw [Finset.card_image_of_injective _ hwH_inj, Finset.card_univ, Fintype.card_fin]
        have h4 : 4 ≤ Fintype.card H.Vertex := H.oneSkeleton_isThreeConnected.1
        have hpos : 0 < (Finset.univ \ S_H).card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; omega
        exact Finset.card_pos.mp hpos
      have hconn_H := tentacle_strict_halfspace_compl_connected H S_H (D.normal t) 1
        ⟨eV (tentacleTri n s hs hn t 0), Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩ hne_sdiff
        (fun u hu ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
          rw [heV_val]; exact D.inner_on_tri t i)
        (fun v hv ↦ by
          obtain ⟨x, rfl⟩ := eV.surjective v
          rw [heV_val]
          refine D.inner_lt_off_tri t x fun i hi ↦ hv ?_
          exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, congrArg eV hi⟩)
      have himg_iff : ∀ z : C.P_can.Vertex,
          z ∈ Finset.univ.image w_t ↔ C.iso z ∈ S_H := fun z ↦ by
        simp only [S_H, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by rw [← hi]; exact (C.iso.apply_symm_apply _).symm⟩,
          fun ⟨i, hi⟩ ↦ ⟨i, by
            change C.iso.symm (eV (tentacleTri n s hs hn t i)) = z
            rw [← C.iso.symm_apply_apply z, ← hi]⟩⟩
      obtain ⟨z₀, hz₀_lt⟩ := hex_vert_lt ν_t d_t hν_t hd_nn
      have hz₀_not : z₀ ∉ Finset.univ.image w_t := fun hm ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm; exact hz₀_lt.ne (hon_t i)
      have hoff_lt : ∀ z : C.P_can.Vertex, z ∉ Finset.univ.image w_t →
          ⟪ν_t, z.1⟫ < ⟪ν_t, C.c⟫ + C.r_mid * d_t := by
        intro z hz_not
        obtain ⟨p_H, hp_H⟩ := hconn_H
          (C.iso z₀) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, mt (himg_iff z₀).mpr hz₀_not⟩)
          (C.iso z) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, mt (himg_iff z).mpr hz_not⟩)
        let p_c := p_H.map C.iso.symm.toHom
        have hp_c : ∀ q ∈ p_c.support, q ∉ cyc_t.vertexFinset := by
          intro q hq hm
          rw [SimpleGraph.Walk.support_map, List.mem_map] at hq
          obtain ⟨q_H, hq_H, rfl⟩ := hq
          have hmem := (himg_iff (C.iso.symm.toHom q_H)).mp hm
          change C.iso (C.iso.symm q_H) ∈ S_H at hmem
          rw [C.iso.apply_symm_apply] at hmem
          exact hp_H q_H hq_H hmem
        have hsame := hwalk_same_comp cyc_t Ωn Ωp hOn hOp hdpn.symm
          (hupn.trans (Set.union_comm _ _)) p_c hp_c
        have hz₀_n : C.unitProj (C.iso.symm.toHom (C.iso z₀)) ∈ Ωn := by
          change C.unitProj (C.iso.symm (C.iso z₀)) ∈ Ωn
          rw [C.iso.symm_apply_apply]; exact (hsep z₀ hz₀_not).2.2.mpr hz₀_lt
        have hz_n : C.unitProj z ∈ Ωn := by
          have h1 := hsame.mp hz₀_n
          change C.unitProj (C.iso.symm (C.iso z)) ∈ Ωn at h1
          rwa [C.iso.symm_apply_apply] at h1
        have hz_lt := (hsep z hz_not).2.2.mp hz_n
        rw [inner_sub_right] at hz_lt; linarith
      exact tentacle_facet_of_strict_plane_tri C.P_can w_t ν_t (⟪ν_t, C.c⟫ + C.r_mid * d_t) hc_ne
        (fun i ↦ by have h := hon_t i; rw [inner_sub_right] at h; linarith) hoff_lt
    choose G hG_verts using hex_G
    let S_fac : Finset C.P_can.Facet := Finset.univ.image G
    refine (facets_eq_of_edge_closed_triangles C.P_can S_fac (Finset.subset_univ _)
      ⟨G (Sum.inr ⟨Sum.inr true, by simp⟩), Finset.mem_image_of_mem G (Finset.mem_univ _)⟩ ?_ ?_).2
    · intro F hF; obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hF; rw [hG_verts t]
      have hw_inj : Function.Injective (fun i : Fin 3 ↦ eV_can (tentacleTri n s hs hn t i)) :=
        eV_can.injective.comp (htri_inj t)
      refine ⟨by rw [Finset.card_image_of_injective _ hw_inj, Finset.card_univ, Fintype.card_fin],
        fun u hu v hv huv ↦ ?_⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      exact (hadj_can _ _).mpr ⟨t, i, j, fun h ↦ huv (by rw [h]), rfl, rfl⟩
    · intro F hF u hu v hv huv
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hF; rw [hG_verts t] at hu hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      have hij : i ≠ j := fun h ↦ huv (by rw [h])
      obtain ⟨t', i', j', ht'_ne, hi', hj'⟩ := hedge_twin t i j hij
      refine ⟨G t', Finset.mem_image_of_mem G (Finset.mem_univ t'), ?_, ?_, ?_⟩
      · intro hGt_eq
        have hv_eq : (G t').vertices = (G t).vertices := congrArg _ hGt_eq
        rw [hG_verts t', hG_verts t] at hv_eq
        refine ht'_ne ((tentacleClosedData n s hs hsn).tri_set_inj fun k ↦ ?_)
        have hm : eV_can (tentacleTri n s hs hn t' k) ∈
            Finset.univ.image (fun m : Fin 3 ↦ eV_can (tentacleTri n s hs hn t m)) := by
          rw [← hv_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
        obtain ⟨m, _, hm_eq⟩ := Finset.mem_image.mp hm
        exact ⟨m, eV_can.injective hm_eq⟩
      · rw [hG_verts t', ← hi']; exact Finset.mem_image_of_mem _ (Finset.mem_univ i')
      · rw [hG_verts t', ← hj']; exact Finset.mem_image_of_mem _ (Finset.mem_univ j')
  -- 2. Construct the `s + 1` pairwise vertex-disjoint layer 3-cycles `c_lay r` (`r : Fin (s + 1)`):
  let w_lay (r : Fin (s + 1)) (j : Fin 3) : C.P_can.Vertex :=
    eV_can (tentacleEmbedVert n s hn (r, j))
  have hadj_lay : ∀ (r : Fin (s + 1)) (j : Fin 3),
      C.P_can.oneSkeleton.Adj (w_lay r j) (w_lay r (cycNextFin (by decide : 0 < 3) j)) := by
    intro r j
    rw [hadj_can]
    by_cases hrs : r.1 < s
    · refine ⟨Sum.inr ⟨Sum.inl (⟨r.1, hrs⟩, j, true), Sum.inl_ne_inr⟩, 0, 1, by decide, rfl, ?_⟩
      fin_cases j <;> rfl
    · have hrs_val : r.1 = s := by have := r.2; omega
      have hrs_eq : r = ⟨s, by omega⟩ := Fin.ext hrs_val
      rw [hrs_eq]
      refine ⟨Sum.inr ⟨Sum.inr true, by simp⟩, j, cycNextFin (by decide : 0 < 3) j,
        by fin_cases j <;> decide, ?_, ?_⟩
      · fin_cases j <;> rfl
      · fin_cases j <;> rfl
  let c_lay (r : Fin (s + 1)) : SimpleGraphCycle C.P_can.oneSkeleton :=
    { ℓ := 3
      hℓ := le_rfl
      v := w_lay r
      hinj := fun i j hij ↦ by
        have h1 := hemb_inj (eV_can.injective hij)
        exact congrArg Prod.snd h1
      hadj := hadj_lay r }
  have hdisj_lay : Pairwise (fun r₁ r₂ : Fin (s + 1) ↦
      Disjoint (c_lay r₁).vertexFinset (c_lay r₂).vertexFinset) := by
    intro r₁ r₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨i₂, _, heq⟩ := Finset.mem_image.mp hv2
    exact hne (congrArg Prod.fst (hemb_inj (eV_can.injective heq.symm)))
  -- Connectedness of `Comp_up r` (`m > r`) and `Comp_down r` (`m < r` + `OctSubVert \ T₀`):
  have hwalk_up : ∀ (r : Fin (s + 1)) (m : Fin (s + 1)) (j : Fin 3), r.1 < m.1 →
      ∃ p : C.P_can.oneSkeleton.Walk (w_lay m j) (w_lay ⟨s, by omega⟩ 0),
        ∀ z ∈ p.support, z ∉ (c_lay r).vertexFinset := by
    intro r m j hrm
    -- Walk up vertically from `(m, j)` to `(s, j)`, then horizontally to `(s, 0)`:
    have hvert : ∀ d : ℕ, ∀ (m' : Fin (s + 1)), r.1 < m'.1 → m'.1 + d = s →
        ∃ p : C.P_can.oneSkeleton.Walk (w_lay m' j) (w_lay ⟨s, by omega⟩ j),
          ∀ z ∈ p.support, z ∉ (c_lay r).vertexFinset := by
      intro d
      induction d with
      | zero =>
        intro m' hm' hms
        have heq : m' = ⟨s, by omega⟩ := Fin.ext (by omega)
        rw [heq]
        refine ⟨SimpleGraph.Walk.nil, fun z hz hc ↦ ?_⟩
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; subst hz
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hc
        have := congrArg (fun p : AntiprismVert (s + 1) ↦ p.1.1) (hemb_inj (eV_can.injective hk))
        dsimp at this; omega
      | succ d ih =>
        intro m' hm' hms
        have hm'_lt : m'.1 < s := by omega
        set m'' : Fin (s + 1) := ⟨m'.1 + 1, by omega⟩
        have hadj_up : C.P_can.oneSkeleton.Adj (w_lay m' j) (w_lay m'' j) := by
          rw [hadj_can]
          exact ⟨Sum.inr ⟨Sum.inl (⟨m'.1, hm'_lt⟩, j, false), Sum.inl_ne_inr⟩, 0, 1, by decide,
            rfl, rfl⟩
        obtain ⟨p_rest, hp_rest⟩ := ih m'' (by dsimp [m'']; omega) (by dsimp [m'']; omega)
        refine ⟨SimpleGraph.Walk.cons hadj_up p_rest, fun z hz ↦ ?_⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · intro hc; obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hc
          have := congrArg (fun p : AntiprismVert (s + 1) ↦ p.1.1) (hemb_inj (eV_can.injective hk))
          dsimp at this; omega
        · exact hp_rest z hz'
    obtain ⟨p1, hp1⟩ := hvert (s - m.1) m hrm (by have := m.2; omega)
    have hs_not : ∀ k : Fin 3, w_lay ⟨s, by omega⟩ k ∉ (c_lay r).vertexFinset := fun k hc ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hc
      have := congrArg (fun p : AntiprismVert (s + 1) ↦ p.1.1) (hemb_inj (eV_can.injective hi))
      dsimp at this; have := m.2; omega
    have hhor : ∃ p2 : C.P_can.oneSkeleton.Walk (w_lay ⟨s, by omega⟩ j) (w_lay ⟨s, by omega⟩ 0),
        ∀ z ∈ p2.support, z ∉ (c_lay r).vertexFinset := by
      rcases fin3_cases j with rfl | rfl | rfl
      · exact ⟨SimpleGraph.Walk.nil, fun z hz ↦ by
          rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; subst hz
          exact hs_not 0⟩
      · have h10 : C.P_can.oneSkeleton.Adj (w_lay ⟨s, by omega⟩ 1) (w_lay ⟨s, by omega⟩ 0) :=
          (hadj_lay ⟨s, by omega⟩ 0).symm
        refine ⟨SimpleGraph.Walk.cons h10 SimpleGraph.Walk.nil, fun z hz ↦ ?_⟩
        rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hs_not 1
        · exact hs_not 0
      · have h20 : C.P_can.oneSkeleton.Adj (w_lay ⟨s, by omega⟩ 2) (w_lay ⟨s, by omega⟩ 0) :=
          hadj_lay ⟨s, by omega⟩ 2
        refine ⟨SimpleGraph.Walk.cons h20 SimpleGraph.Walk.nil, fun z hz ↦ ?_⟩
        rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hs_not 2
        · exact hs_not 0
    obtain ⟨p2, hp2⟩ := hhor
    refine ⟨p1.append p2, fun z hz ↦ ?_⟩
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
    rcases hz with h1 | h2
    · exact hp1 z h1
    · exact hp2 z (List.mem_of_mem_tail h2)
  -- Anchor vertex `v_bot = eV_can (Sum.inl (-n, 0, 0))` in the base octahedron outside `T₀`:
  let q_bot : OctSubVert n := mkOctVert n (-(n : ℤ)) 0 0 (by simp)
  let v_bot : C.P_can.Vertex := eV_can (Sum.inl q_bot)
  have hqbot_xyz := tentacle_octXYZ_mkOctVert n (-(n : ℤ)) 0 0 (by simp)
  have hwalk_down : ∀ (r : Fin (s + 1)) (x : TentacleVert n s),
      (match x with
       | Sum.inl q => r.1 > 0 ∨ ¬ ∃ j : Fin 3, octBaseVert n hn j = q
       | Sum.inr (m, _) => m.1 + 1 < r.1) →
      ∃ p : C.P_can.oneSkeleton.Walk (eV_can x) v_bot,
        ∀ z ∈ p.support, z ∉ (c_lay r).vertexFinset := by
    intro r
    have hnot_lay_of_notT0 : ∀ q : OctSubVert n, (¬ ∃ j : Fin 3, octBaseVert n hn j = q) →
        eV_can (Sum.inl q) ∉ (c_lay r).vertexFinset := fun q hq hc ↦ by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hc
      have heq := eV_can.injective hj
      by_cases hr0 : r.1 = 0
      · simp only [tentacleEmbedVert, hr0, ↓reduceDIte, Sum.inl.injEq] at heq
        exact hq ⟨j, heq⟩
      · simp only [tentacleEmbedVert, hr0, ↓reduceDIte] at heq; cases heq
    have hoct_adj_can : ∀ (t : OctSubTri n) (i j : Fin 3), i ≠ j →
        C.P_can.oneSkeleton.Adj (eV_can (Sum.inl (octTri n hn t i)))
          (eV_can (Sum.inl (octTri n hn t j))) := by
      intro t i j hij
      by_cases hsp : t = octSpliceTri n hn
      · subst hsp
        have hbase : ∀ k : Fin 3, Sum.inl (octTri n hn (octSpliceTri n hn) k) =
            tentacleEmbedVert n s hn (⟨0, by omega⟩, k) := fun _ ↦ rfl
        rw [hadj_can, hbase i, hbase j]
        fin_cases i <;> fin_cases j
        · exact (hij rfl).elim
        · exact ⟨Sum.inr ⟨Sum.inl (⟨0, by omega⟩, 0, true), Sum.inl_ne_inr⟩,
            0, 1, by decide, rfl, rfl⟩
        · exact ⟨Sum.inr ⟨Sum.inl (⟨0, by omega⟩, 2, true), Sum.inl_ne_inr⟩,
            1, 0, by decide, rfl, rfl⟩
        · exact ⟨Sum.inr ⟨Sum.inl (⟨0, by omega⟩, 0, true), Sum.inl_ne_inr⟩,
            1, 0, by decide, rfl, rfl⟩
        · exact (hij rfl).elim
        · exact ⟨Sum.inr ⟨Sum.inl (⟨0, by omega⟩, 1, true), Sum.inl_ne_inr⟩,
            0, 1, by decide, rfl, rfl⟩
        · exact ⟨Sum.inr ⟨Sum.inl (⟨0, by omega⟩, 2, true), Sum.inl_ne_inr⟩,
            0, 1, by decide, rfl, rfl⟩
        · exact ⟨Sum.inr ⟨Sum.inl (⟨0, by omega⟩, 1, true), Sum.inl_ne_inr⟩,
            1, 0, by decide, rfl, rfl⟩
        · exact (hij rfl).elim
      · exact (hadj_can _ _).mpr ⟨Sum.inl ⟨t, hsp⟩, i, j, hij, rfl, rfl⟩
    have hT0_x_ge : ∀ j : Fin 3, (n : ℤ) - 1 ≤ octX (octBaseVert n hn j) ∧
        0 ≤ octY (octBaseVert n hn j) ∧ 0 ≤ octZ (octBaseVert n hn j) := by
      have hbv := tentacle_octXYZ_octBaseVert n hn
      intro j; rcases fin3_cases j with rfl | rfl | rfl
      · exact ⟨by rw [hbv.1.1]; omega, by rw [hbv.1.2.1], by rw [hbv.1.2.2]⟩
      · exact ⟨by rw [hbv.2.1.1], by rw [hbv.2.1.2.1]; omega, by rw [hbv.2.1.2.2]⟩
      · exact ⟨by rw [hbv.2.2.1], by rw [hbv.2.2.2.1], by rw [hbv.2.2.2.2]; omega⟩
    have hnotT0_of_xle : ∀ q : OctSubVert n, octX q ≤ (n : ℤ) - 2 →
        ¬ ∃ j : Fin 3, octBaseVert n hn j = q := fun q hx ⟨j, hj⟩ ↦ by
      have := (hT0_x_ge j).1; rw [hj] at this; omega
    have hwalk_negX : ∀ k : ℕ, ∀ q : OctSubVert n, octX q ≤ 0 → n - (octX q).natAbs ≤ k →
        ∃ p : C.P_can.oneSkeleton.Walk (eV_can (Sum.inl q)) v_bot,
          ∀ z ∈ p.support, z ∉ (c_lay r).vertexFinset := by
      intro k; induction k with
      | zero =>
        intro q hxq hk0
        have hsum := tentacle_octVert_natAbs_sum q
        have hq_eq : q = q_bot := tentacle_octVert_ext
          (by rw [hqbot_xyz.1]; omega) (by rw [hqbot_xyz.2.1]; omega) (by rw [hqbot_xyz.2.2]; omega)
        rw [hq_eq]
        exact ⟨SimpleGraph.Walk.nil, fun z hz ↦ by
          rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; subst hz
          exact hnot_lay_of_notT0 q_bot (hnotT0_of_xle q_bot (by rw [hqbot_xyz.1]; omega))⟩
      | succ k ih =>
        intro q hxq hk
        have hsum := tentacle_octVert_natAbs_sum q
        by_cases hXn : (octX q).natAbs = n
        · have hq_eq : q = q_bot := tentacle_octVert_ext
            (by rw [hqbot_xyz.1]; omega) (by rw [hqbot_xyz.2.1]; omega)
            (by rw [hqbot_xyz.2.2]; omega)
          rw [hq_eq]
          exact ⟨SimpleGraph.Walk.nil, fun z hz ↦ by
            rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; subst hz
            exact hnot_lay_of_notT0 q_bot (hnotT0_of_xle q_bot (by rw [hqbot_xyz.1]; omega))⟩
        · set X := (octX q).natAbs; set Y := (octY q).natAbs; set Z := (octZ q).natAbs
          set sy : Bool := decide (0 ≤ octY q); set sz : Bool := decide (0 ≤ octZ q)
          have hsy : octSgn sy * (Y : ℤ) = octY q := tentacle_octSgn_natAbs (octY q)
          have hsz : octSgn sz * (Z : ℤ) = octZ q := tentacle_octSgn_natAbs (octZ q)
          have hX_neg : (X : ℤ) = -octX q := Int.ofNat_natAbs_of_nonpos hxq
          have hq_not : eV_can (Sum.inl q) ∉ (c_lay r).vertexFinset :=
            hnot_lay_of_notT0 q (hnotT0_of_xle q (by omega))
          by_cases hYpos : 0 < Y
          · let t : OctSubTri n := ((false, sy, sz), (⟨X, by omega⟩, ⟨Y - 1, by omega⟩))
            have hu := tentacle_octUnsigned_lt t (by dsimp [t]; omega)
            have htx := tentacle_octXYZ_octTri hn t 1
            rw [hu.2.1] at htx
            have ht1 : octTri n hn t 1 = q := tentacle_octVert_ext
              (by rw [htx.1]; dsimp [t, octSgn]; omega)
              (by rw [htx.2.1]; dsimp [t]
                  have hY1 : ((Y - 1 : ℕ) : ℤ) + 1 = (Y : ℤ) := by omega
                  rw [hY1, hsy])
              (by rw [htx.2.2]; dsimp [t]
                  have hZ1 : ((n - 1 - X - (Y - 1) : ℕ) : ℤ) = (Z : ℤ) := by omega
                  rw [hZ1, hsz])
            set q' := octTri n hn t 0
            have hq'_X : octX q' = -((X + 1 : ℕ) : ℤ) := by
              have h0 := (tentacle_octXYZ_octTri hn t 0).1
              rw [hu.1] at h0; dsimp [q', t, octSgn] at h0 ⊢; rw [h0]; ring
            obtain ⟨p_rest, hp_rest⟩ := ih q' (by omega)
              (by rw [hq'_X, Int.natAbs_neg, Int.natAbs_natCast]; omega)
            refine ⟨SimpleGraph.Walk.cons (ht1 ▸ hoct_adj_can t 1 0 (by decide)) p_rest,
              fun z hz ↦ ?_⟩
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz'; exact hq_not; exact hp_rest z hz'
          · have hZpos : 0 < Z := by omega
            let t : OctSubTri n := ((false, sy, sz), (⟨X, by omega⟩, ⟨Y, by omega⟩))
            have hu := tentacle_octUnsigned_lt t (by dsimp [t]; omega)
            have htx := tentacle_octXYZ_octTri hn t 2
            rw [hu.2.2] at htx
            have ht2 : octTri n hn t 2 = q := tentacle_octVert_ext
              (by rw [htx.1]; dsimp [t, octSgn]; omega)
              (by rw [htx.2.1]; dsimp [t]; exact hsy)
              (by rw [htx.2.2]; dsimp [t]
                  have hZ1 : ((n - 1 - X - Y : ℕ) : ℤ) + 1 = (Z : ℤ) := by omega
                  rw [hZ1, hsz])
            set q' := octTri n hn t 0
            have hq'_X : octX q' = -((X + 1 : ℕ) : ℤ) := by
              have h0 := (tentacle_octXYZ_octTri hn t 0).1
              rw [hu.1] at h0; dsimp [q', t, octSgn] at h0 ⊢; rw [h0]; ring
            obtain ⟨p_rest, hp_rest⟩ := ih q' (by omega)
              (by rw [hq'_X, Int.natAbs_neg, Int.natAbs_natCast]; omega)
            refine ⟨SimpleGraph.Walk.cons (ht2 ▸ hoct_adj_can t 2 0 (by decide)) p_rest,
              fun z hz ↦ ?_⟩
            rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
            rcases hz with rfl | hz'; exact hq_not; exact hp_rest z hz'
    have hwalk_oct_notT0 : ∀ k : ℕ, ∀ q : OctSubVert n, (¬ ∃ j : Fin 3, octBaseVert n hn j = q) →
        (octX q).natAbs ≤ k →
        ∃ p : C.P_can.oneSkeleton.Walk (eV_can (Sum.inl q)) v_bot,
          ∀ z ∈ p.support, z ∉ (c_lay r).vertexFinset := by
      intro k; induction k with
      | zero =>
        intro q _ hk0
        exact hwalk_negX n q (by omega) (by omega)
      | succ k ih =>
        intro q hq_notT0 hk
        have hsum := tentacle_octVert_natAbs_sum q
        by_cases hle0 : octX q ≤ 0
        · exact hwalk_negX n q hle0 (by omega)
        · set X := (octX q).natAbs; set Y := (octY q).natAbs; set Z := (octZ q).natAbs
          have hXpos : 0 < X := by omega
          have hXlt : X < n := by
            by_contra hge
            have hXn : X = n := by omega
            have hbv0 := (tentacle_octXYZ_octBaseVert n hn).1
            have hq0 : octBaseVert n hn 0 = q := tentacle_octVert_ext
              (by rw [hbv0.1]; omega) (by rw [hbv0.2.1]; omega) (by rw [hbv0.2.2]; omega)
            exact hq_notT0 ⟨0, hq0⟩
          set sy : Bool := decide (0 ≤ octY q); set sz : Bool := decide (0 ≤ octZ q)
          have hsy : octSgn sy * (Y : ℤ) = octY q := tentacle_octSgn_natAbs (octY q)
          have hsz : octSgn sz * (Z : ℤ) = octZ q := tentacle_octSgn_natAbs (octZ q)
          let t : OctSubTri n := ((true, sy, sz), (⟨X - 1, by omega⟩, ⟨Y, by omega⟩))
          have hu := tentacle_octUnsigned_lt t (by dsimp [t]; omega)
          have htx := tentacle_octXYZ_octTri hn t 0
          rw [hu.1] at htx
          have ht0 : octTri n hn t 0 = q := tentacle_octVert_ext
            (by rw [htx.1]; dsimp [t, octSgn]; omega)
            (by rw [htx.2.1]; dsimp [t]; exact hsy)
            (by rw [htx.2.2]; dsimp [t]
                have hZ1 : ((n - 1 - (X - 1) - Y : ℕ) : ℤ) = (Z : ℤ) := by omega
                rw [hZ1, hsz])
          set q' := octTri n hn t 1
          have hq'_X : octX q' = ((X - 1 : ℕ) : ℤ) := by
            have h1 := (tentacle_octXYZ_octTri hn t 1).1
            rw [hu.2.1] at h1; dsimp [q', t, octSgn] at h1 ⊢; rw [h1]; ring
          have hq'_notT0 : ¬ ∃ j : Fin 3, octBaseVert n hn j = q' :=
            hnotT0_of_xle q' (by omega)
          obtain ⟨p_rest, hp_rest⟩ := ih q' hq'_notT0 (by rw [hq'_X, Int.natAbs_natCast]; omega)
          refine ⟨SimpleGraph.Walk.cons (ht0 ▸ hoct_adj_can t 0 1 (by decide)) p_rest,
            fun z hz ↦ ?_⟩
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz'; exact hnot_lay_of_notT0 q hq_notT0; exact hp_rest z hz'
    -- When `0 < r.1`, `octBaseVert n hn j` ALSO walks to `v_bot` avoiding `c_lay r`:
    have hwalk_T0 : 0 < r.1 → ∀ j : Fin 3,
        ∃ p : C.P_can.oneSkeleton.Walk (eV_can (Sum.inl (octBaseVert n hn j))) v_bot,
          ∀ z ∈ p.support, z ∉ (c_lay r).vertexFinset := by
      intro hr0 j
      have hT0_not : ∀ k : Fin 3,
          eV_can (Sum.inl (octBaseVert n hn k)) ∉ (c_lay r).vertexFinset := by
        intro k hc; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hc
        have heq := eV_can.injective hi
        have hr_ne0 : r.1 ≠ 0 := by omega
        simp only [tentacleEmbedVert, hr_ne0, ↓reduceDIte] at heq; cases heq
      -- `octBaseVert n hn 0 = (n, 0, 0)` is adjacent to `q_adj = (n - 1, -1, 0) ∉ T₀`:
      let t_adj : OctSubTri n := ((true, false, true), (⟨n - 1, by omega⟩, ⟨0, by omega⟩))
      have hu_a := tentacle_octUnsigned_lt t_adj (by dsimp [t_adj]; omega)
      have htx_a := tentacle_octXYZ_octTri hn t_adj 0
      rw [hu_a.1] at htx_a
      have hbv0 := (tentacle_octXYZ_octBaseVert n hn).1
      have ht_0 : octTri n hn t_adj 0 = octBaseVert n hn 0 := tentacle_octVert_ext
        (by rw [htx_a.1, hbv0.1]; dsimp [t_adj, octSgn]; omega)
        (by rw [htx_a.2.1, hbv0.2.1]; dsimp [t_adj, octSgn])
        (by rw [htx_a.2.2, hbv0.2.2]; dsimp [t_adj, octSgn]; omega)
      set q_adj := octTri n hn t_adj 1
      have hq_adj_not : ¬ ∃ k : Fin 3, octBaseVert n hn k = q_adj := by
        rintro ⟨k, hk⟩
        have hY_ge := (hT0_x_ge k).2.1
        rw [hk] at hY_ge
        have hqY := (tentacle_octXYZ_octTri hn t_adj 1).2.1
        rw [hu_a.2.1] at hqY; dsimp [t_adj, octSgn] at hqY
        dsimp [q_adj] at hY_ge; rw [hqY] at hY_ge; norm_num at hY_ge
      have hq_adj_sum := tentacle_octVert_natAbs_sum q_adj
      obtain ⟨p_adj, hp_adj⟩ := hwalk_oct_notT0 n q_adj hq_adj_not (by omega)
      have hadj_0 : C.P_can.oneSkeleton.Adj (eV_can (Sum.inl (octBaseVert n hn 0)))
          (eV_can (Sum.inl q_adj)) := ht_0 ▸ hoct_adj_can t_adj 0 1 (by decide)
      have hp0 : ∃ p : C.P_can.oneSkeleton.Walk (eV_can (Sum.inl (octBaseVert n hn 0))) v_bot,
          ∀ z ∈ p.support, z ∉ (c_lay r).vertexFinset :=
        ⟨SimpleGraph.Walk.cons hadj_0 p_adj, fun z hz ↦ by
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz'; exact hT0_not 0; exact hp_adj z hz'⟩
      obtain ⟨p0, hp0_s⟩ := hp0
      have hbase_step : ∀ k : Fin 3, k ≠ 0 →
          ∃ p : C.P_can.oneSkeleton.Walk (eV_can (Sum.inl (octBaseVert n hn k))) v_bot,
            ∀ z ∈ p.support, z ∉ (c_lay r).vertexFinset := fun k hk ↦ by
        have hadj_k0 : C.P_can.oneSkeleton.Adj (eV_can (Sum.inl (octBaseVert n hn k)))
            (eV_can (Sum.inl (octBaseVert n hn 0))) := hoct_adj_can (octSpliceTri n hn) k 0 hk
        refine ⟨SimpleGraph.Walk.cons hadj_k0 p0, fun z hz ↦ ?_⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'; exact hT0_not k; exact hp0_s z hz'
      fin_cases j
      · exact ⟨p0, hp0_s⟩
      · exact hbase_step 1 (by decide)
      · exact hbase_step 2 (by decide)
    intro x hx
    rcases x with q | ⟨m, j⟩
    · by_cases hq : ∃ j : Fin 3, octBaseVert n hn j = q
      · obtain ⟨j, rfl⟩ := hq
        exact hwalk_T0 (hx.resolve_right (fun h ↦ h ⟨j, rfl⟩)) j
      · have hq_sum := tentacle_octVert_natAbs_sum q
        exact hwalk_oct_notT0 n q hq (by omega)
    · -- Walk down from `Sum.inr (m, j)` (`m.1 + 1 < r.1`) to `octBaseVert n hn j`, then to `v_bot`:
      have hm_lt_r : m.1 + 1 < r.1 := hx
      have hdown_tent : ∀ k : ℕ, ∀ (m' : Fin s), m'.1 = k → m'.1 + 1 < r.1 →
          ∃ p : C.P_can.oneSkeleton.Walk (eV_can (Sum.inr (m', j)))
            (eV_can (Sum.inl (octBaseVert n hn j))),
            ∀ z ∈ p.support, z ∉ (c_lay r).vertexFinset := by
        intro k; induction k with
        | zero =>
          intro m' hm0 hmr
          have hadj0 : C.P_can.oneSkeleton.Adj (eV_can (Sum.inr (m', j)))
              (eV_can (Sum.inl (octBaseVert n hn j))) := by
            rw [hadj_can]
            refine ⟨Sum.inr ⟨Sum.inl (⟨0, by omega⟩, j, false), Sum.inl_ne_inr⟩, 1, 0,
              by decide, ?_, rfl⟩
            cases m' with | mk mv mlt => simp only at hm0; subst hm0; rfl
          refine ⟨SimpleGraph.Walk.cons hadj0 SimpleGraph.Walk.nil, fun z hz hc ↦ ?_⟩
          rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
            List.mem_singleton] at hz
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hc
          rcases hz with rfl | rfl
          · have hhi : eV_can (tentacleEmbedVert n s hn (r, i)) =
                eV_can (tentacleEmbedVert n s hn (⟨m'.1 + 1, by have := m'.2; omega⟩, j)) := hi
            have h1 := congrArg (fun p : AntiprismVert (s + 1) ↦ p.1.1)
              (hemb_inj (eV_can.injective hhi))
            dsimp at h1; omega
          · have heq := eV_can.injective hi
            have hr_ne0 : r.1 ≠ 0 := by omega
            simp only [tentacleEmbedVert, hr_ne0, ↓reduceDIte] at heq; cases heq
        | succ k ih =>
          intro m' hmk hmr
          set m'' : Fin s := ⟨k, by omega⟩
          have hadj_d : C.P_can.oneSkeleton.Adj (eV_can (Sum.inr (m', j)))
              (eV_can (Sum.inr (m'', j))) := by
            rw [hadj_can]
            refine ⟨Sum.inr ⟨Sum.inl (⟨k + 1, by omega⟩, j, false), Sum.inl_ne_inr⟩, 1, 0,
              by decide, ?_, rfl⟩
            cases m' with | mk mv mlt => simp only at hmk; subst hmk; rfl
          obtain ⟨p_rest, hp_rest⟩ := ih m'' rfl (by dsimp [m'']; omega)
          refine ⟨SimpleGraph.Walk.cons hadj_d p_rest, fun z hz ↦ ?_⟩
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · intro hc; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hc
            have hhi : eV_can (tentacleEmbedVert n s hn (r, i)) =
                eV_can (tentacleEmbedVert n s hn (⟨m'.1 + 1, by have := m'.2; omega⟩, j)) := hi
            have h1 := congrArg (fun p : AntiprismVert (s + 1) ↦ p.1.1)
              (hemb_inj (eV_can.injective hhi))
            dsimp at h1; omega
          · exact hp_rest z hz'
      obtain ⟨p1, hp1⟩ := hdown_tent m.1 m rfl hm_lt_r
      obtain ⟨p2, hp2⟩ := hwalk_T0 (by omega) j
      refine ⟨p1.append p2, fun z hz ↦ ?_⟩
      rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
      rcases hz with h1 | h2
      · exact hp1 z h1
      · exact hp2 z (List.mem_of_mem_tail h2)
  -- No walk in `C.P_can.oneSkeleton` connects `w_lay ⟨s, _⟩ 0` to `v_bot` avoiding `c_lay r`:
  have hno_cross : ∀ (r : Fin (s + 1)), r.1 < s →
      ¬ ∃ p : C.P_can.oneSkeleton.Walk (w_lay ⟨s, by omega⟩ 0) v_bot,
          ∀ z ∈ p.support, z ∉ (c_lay r).vertexFinset := by
    intro r hrs ⟨p, hp⟩
    let isUp : C.P_can.Vertex → Prop := fun z ↦
      match eV_can.symm z with
      | Sum.inl _ => False
      | Sum.inr (m, _) => r.1 ≤ m.1
    have hstart : isUp (w_lay ⟨s, by omega⟩ 0) := by
      dsimp [isUp, w_lay]; rw [eV_can.symm_apply_apply]
      have hs0 : s ≠ 0 := by omega
      simp only [tentacleEmbedVert, hs0, ↓reduceDIte]; omega
    have hend : ¬ isUp v_bot := by
      dsimp [isUp, v_bot]; rw [eV_can.symm_apply_apply]; exact id
    have hstep_pres : ∀ a b : C.P_can.Vertex, C.P_can.oneSkeleton.Adj a b →
        a ∉ (c_lay r).vertexFinset → b ∉ (c_lay r).vertexFinset → isUp a → isUp b := by
      intro a b hadj ha hb hUa
      have hadj' : C.P_can.oneSkeleton.Adj (eV_can (eV_can.symm a)) (eV_can (eV_can.symm b)) := by
        simpa [eV_can.apply_symm_apply] using hadj
      obtain ⟨t, i, j, hij, hti, htj⟩ := (hadj_can _ _).mp hadj'
      have ha_eq : eV_can.symm a = tentacleTri n s hs hn t i := hti.symm
      have hb_eq : eV_can.symm b = tentacleTri n s hs hn t j := htj.symm
      have hlayer : ∀ (u : AntiprismVert (s + 1)),
          eV_can (tentacleEmbedVert n s hn u) ∉ (c_lay r).vertexFinset → u.1.1 ≠ r.1 := by
        intro u hu heq; apply hu
        refine Finset.mem_image.mpr ⟨u.2, Finset.mem_univ _, ?_⟩
        dsimp [c_lay, w_lay]; congr 2; exact Prod.ext (Fin.ext heq.symm) rfl
      rcases t with ⟨t_b, _⟩ | ⟨t_s, ht_s⟩
      · dsimp [isUp] at hUa; rw [ha_eq] at hUa; exact hUa.elim
      · dsimp [tentacleTri] at ha_eq hb_eq
        set ua := antiprismTri (s + 1) hL t_s i
        set ub := antiprismTri (s + 1) hL t_s j
        have hua_ne : ua.1.1 ≠ r.1 := hlayer ua (by
          rw [← ha_eq, eV_can.apply_symm_apply]; exact ha)
        have hub_ne : ub.1.1 ≠ r.1 := hlayer ub (by
          rw [← hb_eq, eV_can.apply_symm_apply]; exact hb)
        have hua_gt : r.1 < ua.1.1 := by
          dsimp [isUp] at hUa; rw [ha_eq] at hUa
          by_cases h0 : ua.1.1 = 0
          · simp only [tentacleEmbedVert, h0, ↓reduceDIte] at hUa
          · simp only [tentacleEmbedVert, h0, ↓reduceDIte] at hUa; omega
        have hdiff_le1 : ua.1.1 ≤ ub.1.1 + 1 := by
          rcases t_s with ⟨⟨ℓ, hℓ⟩, k, b_fl⟩ | b_fl
          · cases b_fl <;> fin_cases i <;> fin_cases j <;>
              dsimp [ua, ub, antiprismTri] <;> omega
          · cases b_fl
            · exact (ht_s rfl).elim
            · fin_cases i <;> fin_cases j <;> dsimp [ua, ub, antiprismTri] <;> omega
        have hub_gt : r.1 < ub.1.1 := by omega
        dsimp [isUp]; rw [hb_eq]
        have h0 : ub.1.1 ≠ 0 := by omega
        simp only [tentacleEmbedVert, h0, ↓reduceDIte]; omega
    have hwalk_pres : ∀ {u v : C.P_can.Vertex} (q : C.P_can.oneSkeleton.Walk u v),
        (∀ z ∈ q.support, z ∉ (c_lay r).vertexFinset) → isUp u → isUp v := by
      intro u v q hq hUu
      induction q with
      | nil => exact hUu
      | @cons a b c_v hadj q_rest ih =>
        exact ih
          (fun z hz ↦
            hq z (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem a hz))
          (hstep_pres a b hadj (hq a (by simp)) (hq b (by simp)) hUu)
    exact hend (hwalk_pres p hp hstart)
  -- 3. For every `r : Fin (s + 1)`, pick `(Ω_in r, Ω_out r)` of `(Γ(c_lay r))ᶜ` such that:
  --    for `r < s`, `w_lay s 0 ∈ Ω_in r` and `v_bot ∈ Ω_out r`;
  --    for `r = s`, `v_bot ∈ Ω_out s`!
  have hcomp_sep : ∀ r : Fin (s + 1),
      ∃ Ω_in Ω_out : Set (RoundSphere 2 (0 : Euc 3) 1),
        IsOpen Ω_in ∧ IsOpen Ω_out ∧ Ω_in.Nonempty ∧ Ω_out.Nonempty ∧
        IsConnected Ω_in ∧ IsConnected Ω_out ∧ Disjoint Ω_in Ω_out ∧
        (spherePolygonTrace (by decide : 0 < 3) (fun i ↦ C.unitProj (w_lay r i)))ᶜ =
          Ω_in ∪ Ω_out ∧
        frontier Ω_in ⊆ spherePolygonTrace (by decide : 0 < 3) (fun i ↦ C.unitProj (w_lay r i)) ∧
        frontier Ω_out ⊆ spherePolygonTrace (by decide : 0 < 3) (fun i ↦ C.unitProj (w_lay r i)) ∧
        C.unitProj v_bot ∈ Ω_out ∧
        (r.1 < s → C.unitProj (w_lay ⟨s, by omega⟩ 0) ∈ Ω_in) := by
    intro r
    obtain ⟨ν, d, Ωp, Ωn, hν, hd_nn, _, _, hon, hOp, hOn, hnep, hnen, hcnp, hcnn, hdpn, hupn,
      hfrp, hfrn, hsep⟩ :=
      threeCycle_incenter_jordan C hseg (w_lay r)
        (hadj_lay r 0) (hadj_lay r 1) (hadj_lay r 2)
    have hvbot_not : v_bot ∉ (c_lay r).vertexFinset := by
      intro hc; obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hc
      have heq := eV_can.injective hj
      by_cases hr0 : r.1 = 0
      · simp only [tentacleEmbedVert, hr0, ↓reduceDIte, Sum.inl.injEq] at heq
        have hX : octX (octBaseVert n hn j) = -(n : ℤ) := by
          rw [heq]; exact hqbot_xyz.1
        have hbv := tentacle_octXYZ_octBaseVert n hn
        have hX_ge : (n : ℤ) - 1 ≤ octX (octBaseVert n hn j) := by
          rcases fin3_cases j with rfl | rfl | rfl
          · rw [hbv.1.1]; omega
          · rw [hbv.2.1.1]
          · rw [hbv.2.2.1]
        omega
      · simp only [tentacleEmbedVert, hr0, ↓reduceDIte] at heq; cases heq
    have hbot_or : C.unitProj v_bot ∈ Ωp ∨ C.unitProj v_bot ∈ Ωn := by
      rcases lt_or_gt_of_ne (hsep v_bot hvbot_not).1 with hlt | hgt
      · exact Or.inr ((hsep v_bot hvbot_not).2.2.mpr hlt)
      · exact Or.inl ((hsep v_bot hvbot_not).2.1.mpr hgt)
    -- If `r.1 < s`, show `w_lay s 0` and `v_bot` are in OPPOSITE components of `{Ωp, Ωn}`:
    have hopp : r.1 < s →
        (C.unitProj v_bot ∈ Ωn → C.unitProj (w_lay ⟨s, by omega⟩ 0) ∈ Ωp) ∧
        (C.unitProj v_bot ∈ Ωp → C.unitProj (w_lay ⟨s, by omega⟩ 0) ∈ Ωn) := by
      intro hrs
      have htop_not : w_lay ⟨s, by omega⟩ 0 ∉ (c_lay r).vertexFinset := fun hc ↦ by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hc
        have h1 := congrArg (fun p : AntiprismVert (s + 1) ↦ p.1.1) (hemb_inj (eV_can.injective hj))
        dsimp at h1; omega
      -- Every vertex `z ∉ c_lay r` walks avoiding `c_lay r` to either `w_lay s 0` or `v_bot`:
      have hall_reach : ∀ z : C.P_can.Vertex, z ∉ (c_lay r).vertexFinset →
          (∃ p : C.P_can.oneSkeleton.Walk z (w_lay ⟨s, by omega⟩ 0),
            ∀ q ∈ p.support, q ∉ (c_lay r).vertexFinset) ∨
          (∃ p : C.P_can.oneSkeleton.Walk z v_bot,
            ∀ q ∈ p.support, q ∉ (c_lay r).vertexFinset) := by
        intro z hz
        obtain ⟨x, rfl⟩ := eV_can.surjective z
        rcases x with q | ⟨m, j⟩
        · right; refine hwalk_down r (Sum.inl q) ?_
          by_cases hr0 : r.1 = 0
          · right; rintro ⟨j, rfl⟩; apply hz
            refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
            dsimp [c_lay, w_lay, tentacleEmbedVert]; simp only [hr0, ↓reduceDIte]
          · left; omega
        · by_cases hlt : m.1 + 1 < r.1
          · exact Or.inr (hwalk_down r (Sum.inr (m, j)) hlt)
          · have hm_lt_s := m.2
            have hne_r : m.1 + 1 ≠ r.1 := fun heq ↦
              hz (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, by
                dsimp [c_lay, w_lay, tentacleEmbedVert]
                have hr0 : r.1 ≠ 0 := by omega
                simp only [hr0, ↓reduceDIte]; congr 2
                exact Prod.ext (Fin.ext (by dsimp; omega)) rfl⟩)
            left
            have h1 := hwalk_up r ⟨m.1 + 1, by omega⟩ j (by show r.1 < m.1 + 1; omega)
            have heq_v : w_lay ⟨m.1 + 1, by omega⟩ j = eV_can (Sum.inr (m, j)) := rfl
            rwa [heq_v] at h1
      constructor
      · intro hbot_n
        rcases lt_or_gt_of_ne (hsep (w_lay ⟨s, by omega⟩ 0) htop_not).1 with htop_lt | htop_gt
        · exfalso
          -- Both `v_bot` and `w_lay s 0` are in `Ωn`, so EVERY vertex `z ∉ c_lay r` is in `Ωn`,
          -- hence `⟪ν, z.1⟫ < ⟪ν, C.c⟫ + C.r_mid * d`, contradicting `hno_cross r hrs`!
          have hall_lt : ∀ z : C.P_can.Vertex, z ∉ (c_lay r).vertexFinset →
              ⟪ν, z.1⟫ < ⟪ν, C.c⟫ + C.r_mid * d := by
            intro z hz
            have hz_n : C.unitProj z ∈ Ωn := by
              rcases hall_reach z hz with ⟨p, hp⟩ | ⟨p, hp⟩
              · exact (hwalk_same_comp (c_lay r) Ωn Ωp hOn hOp hdpn.symm
                  (hupn.trans (Set.union_comm _ _)) p hp).mpr ((hsep _ htop_not).2.2.mpr htop_lt)
              · exact (hwalk_same_comp (c_lay r) Ωn Ωp hOn hOp hdpn.symm
                  (hupn.trans (Set.union_comm _ _)) p hp).mpr hbot_n
            have h1 := (hsep z hz).2.2.mp hz_n; rw [inner_sub_right] at h1; linarith
          have hconn_c := tentacle_strict_halfspace_compl_connected C.P_can (c_lay r).vertexFinset ν
            (⟪ν, C.c⟫ + C.r_mid * d) ⟨w_lay r 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
            ⟨v_bot, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvbot_not⟩⟩
            (fun u hu ↦ by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
              have h := hon i; rw [inner_sub_right] at h; linarith) hall_lt
          exact hno_cross r hrs (hconn_c (w_lay ⟨s, by omega⟩ 0)
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, htop_not⟩) v_bot
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvbot_not⟩))
        · exact (hsep _ htop_not).2.1.mpr htop_gt
      · intro hbot_p
        rcases lt_or_gt_of_ne (hsep (w_lay ⟨s, by omega⟩ 0) htop_not).1 with htop_lt | htop_gt
        · exact (hsep _ htop_not).2.2.mpr htop_lt
        · exfalso
          -- Both `v_bot` and `w_lay s 0` are in `Ωp`, so EVERY vertex `z ∉ c_lay r` has
          -- `⟪-ν, z.1⟫ < ⟪-ν, C.c⟫ - C.r_mid * d`, contradicting `hno_cross r hrs`!
          have hall_lt : ∀ z : C.P_can.Vertex, z ∉ (c_lay r).vertexFinset →
              ⟪-ν, z.1⟫ < ⟪-ν, C.c⟫ - C.r_mid * d := by
            intro z hz
            have hz_p : C.unitProj z ∈ Ωp := by
              rcases hall_reach z hz with ⟨p, hp⟩ | ⟨p, hp⟩
              · exact (hwalk_same_comp (c_lay r) Ωp Ωn hOp hOn hdpn hupn p hp).mpr
                  ((hsep _ htop_not).2.1.mpr htop_gt)
              · exact (hwalk_same_comp (c_lay r) Ωp Ωn hOp hOn hdpn hupn p hp).mpr hbot_p
            have h1 := (hsep z hz).2.1.mp hz_p
            rw [inner_neg_left, inner_neg_left]; rw [inner_sub_right] at h1; linarith
          have hconn_c := tentacle_strict_halfspace_compl_connected C.P_can
            (c_lay r).vertexFinset (-ν)
            (⟪-ν, C.c⟫ - C.r_mid * d) ⟨w_lay r 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
            ⟨v_bot, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvbot_not⟩⟩
            (fun u hu ↦ by
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
              have h := hon i
              rw [inner_neg_left, inner_neg_left]; rw [inner_sub_right] at h; linarith)
            hall_lt
          exact hno_cross r hrs (hconn_c (w_lay ⟨s, by omega⟩ 0)
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, htop_not⟩) v_bot
            (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvbot_not⟩))
    rcases hbot_or with hbot_p | hbot_n
    · exact ⟨Ωn, Ωp, hOn, hOp, hnen, hnep, hcnn, hcnp, hdpn.symm,
        hupn.trans (Set.union_comm _ _), hfrn, hfrp, hbot_p, fun hrs ↦ (hopp hrs).2 hbot_p⟩
    · exact ⟨Ωp, Ωn, hOp, hOn, hnep, hnen, hcnp, hcnn, hdpn, hupn,
        hfrp, hfrn, hbot_n, fun hrs ↦ (hopp hrs).1 hbot_n⟩
  choose Ω_in Ω_out hΩ_spec using hcomp_sep
  -- 4. Verify strict nesting `Ω_in (r + 1) ⊆ Ω_in r` and `V(c_{r+1}) ⊂ Ω_in r`:
  have hnest : ∀ (r : Fin (s + 1)) (hr : r.1 + 1 < s + 1),
      Ω_in ⟨r.1 + 1, hr⟩ ⊆ Ω_in r ∧
      ∀ i : Fin 3, C.unitProj (w_lay ⟨r.1 + 1, hr⟩ i) ∈ Ω_in r := by
    intro r hr
    set r' : Fin (s + 1) := ⟨r.1 + 1, hr⟩
    have hrs : r.1 < s := by omega
    have h_v_in : ∀ i : Fin 3, C.unitProj (w_lay r' i) ∈ Ω_in r := by
      intro i
      obtain ⟨p, hp⟩ := hwalk_up r r' i (by dsimp [r']; omega)
      exact (hwalk_same_comp (c_lay r) (Ω_in r) (Ω_out r) (hΩ_spec r).1 (hΩ_spec r).2.1
        (hΩ_spec r).2.2.2.2.2.2.1 (hΩ_spec r).2.2.2.2.2.2.2.1 p hp).mpr
        ((hΩ_spec r).2.2.2.2.2.2.2.2.2.2.2 hrs)
    have h_r_out : ∀ i : Fin 3, C.unitProj (w_lay r i) ∈ Ω_out r' := by
      intro i
      obtain ⟨p, hp⟩ := hwalk_down r' (tentacleEmbedVert n s hn (r, i)) (by
        by_cases hr0 : r.1 = 0
        · simp only [tentacleEmbedVert, hr0, ↓reduceDIte]; left; dsimp [r']; omega
        · simp only [tentacleEmbedVert, hr0, ↓reduceDIte]; dsimp [r']; omega)
      exact (hwalk_same_comp (c_lay r') (Ω_out r') (Ω_in r') (hΩ_spec r').2.1 (hΩ_spec r').1
        (hΩ_spec r').2.2.2.2.2.2.1.symm
        ((hΩ_spec r').2.2.2.2.2.2.2.1.trans (Set.union_comm _ _)) p hp).mpr
        (hΩ_spec r').2.2.2.2.2.2.2.2.2.2.1
    have hsub := jordan_nested_of_traces C hseg (c_lay r) (c_lay r')
      (hdisj_lay (by intro h; have := congrArg Fin.val h; dsimp [r'] at this; omega))
      (hΩ_spec r).1 (hΩ_spec r).2.1 (hΩ_spec r').1 (hΩ_spec r').2.1
      (hΩ_spec r').2.2.1 (hΩ_spec r').2.2.2.1 (hΩ_spec r').2.2.2.2.1
      (hΩ_spec r).2.2.2.2.2.2.1 (hΩ_spec r').2.2.2.2.2.2.1
      (hΩ_spec r).2.2.2.2.2.2.2.1 (hΩ_spec r').2.2.2.2.2.2.2.1
      (hΩ_spec r').2.2.2.2.2.2.2.2.1 h_v_in h_r_out
    exact ⟨hsub, h_v_in⟩
  -- Assemble `F : IsNestedCycleFamily C (s + 1)` with all cycle lengths `= 3`:
  let F : IsNestedCycleFamily C (s + 1) :=
    { hm := hL
      c := c_lay
      hdisj := hdisj_lay
      Ω_in := Ω_in
      Ω_out := Ω_out
      hopen_in := fun r ↦ (hΩ_spec r).1
      hopen_out := fun r ↦ (hΩ_spec r).2.1
      hne_in := fun r ↦ (hΩ_spec r).2.2.1
      hne_out := fun r ↦ (hΩ_spec r).2.2.2.1
      hdisj_Ω := fun r ↦ (hΩ_spec r).2.2.2.2.2.2.1
      hunion_Ω := fun r ↦ (hΩ_spec r).2.2.2.2.2.2.2.1
      hfr_in := fun r ↦ (hΩ_spec r).2.2.2.2.2.2.2.2.1
      hfr_out := fun r ↦ (hΩ_spec r).2.2.2.2.2.2.2.2.2.1
      hnest := hnest }
  have hν_ge : s + 1 ≤ cycleNestingDepth C 3 :=
    le_csSup (cycleNestingDepthSet_bddAbove C 3) ⟨F, fun _ ↦ le_rfl⟩
  have hmainB := (thm_combinatorial_log_tau C hseg hSimp_can).1.2.2 3 le_rfl (hL.trans hν_ge)
  have hNV_eq : (Fintype.card H.Vertex : ℝ) = ((4 * n ^ 2 + 2 + 3 * s : ℕ) : ℝ) := by
    exact_mod_cast hcardV_H
  have h73 : (1 : ℝ) + 4 / (3 : ℕ) = 7 / 3 := by norm_num
  have hexp_le : s / 2 ≤ (cycleNestingDepth C 3 - 1) / 2 := by omega
  have hpow_le : (7 / 3 : ℝ) ^ (s / 2) ≤ (7 / 3 : ℝ) ^ ((cycleNestingDepth C 3 - 1) / 2) :=
    pow_le_pow_right₀ (by norm_num) hexp_le
  rw [hNV_eq, h73] at hmainB
  have h7N_pos : 0 < 7 * ((4 * n ^ 2 + 2 + 3 * s : ℕ) : ℝ) - 8 := by
    have : (4 : ℝ) ≤ ((4 * n ^ 2 + 2 + 3 * s : ℕ) : ℝ) := by
      exact_mod_cast (by nlinarith : 4 ≤ 4 * n ^ 2 + 2 + 3 * s)
    linarith
  have htau_lb : (3 / (7 * ((4 * n ^ 2 + 2 + 3 * s : ℕ) : ℝ) - 8)) * (7 / 3 : ℝ) ^ (s / 2) ≤
      C.canPackingDistortion ^ 2 :=
    (mul_le_mul_of_nonneg_left hpow_le (by positivity)).trans hmainB
  exact ⟨hSimp_can, hmaxdeg_can, hν_ge, htau_lb⟩

-- tier: T2
/-- **Example 14 (`ex:canonical-bipyramid-and-antiprism`,
*Alexandrov & Spectral Polytopes (2026)*)**: complete sharpness trichotomy tying
into Main Theorem A (`thm_canonical_midsphere_ring_circumradius`), Main Theorem B
(`thm_combinatorial_log_tau`), and Main Theorem C (`thm_canonical_spectral_bounds`):
1. **Bipyramids `B_q` (`q ≥ 4`)**: `R_can(B_q) = csc(π / q)` (proving
   `rMaxBoundedDegree δ₀ ≥ csc(π / δ₀)`), `γ(K_RW(B_q)) = 1 - (1/2) cos(2π/q) > 1/2`, and
   `sin²(π/q) ≤ λ₁^{P₁,can}(B_q) ≤ 6 sin²(π/q) / (1 + sin²(π/q))`.
2. **Stacked antiprisms `A_L` (`L ≥ 3`)**: `γ(K_RW(A_L)) ≤ 4 / (L² - L + 2)`,
   `R_can(A_L) ∈ {√2, 2}`, uniform `cConfExplicit 6 2 > 0` conformal Poincaré for ALL `L ≥ 3`, and
   matching `log τ(A_L) = Θ(L)`.
3. **Tentacle triangulations `H_{n,s}` (`2 ≤ s ≤ n`)**: fast mixing
   `1 / (84 n²) ≤ 1 / (12 n² + 72 n s) ≤ γ(K_RW(H_{n,s})) ≤ 64 / (3 N_V)`, genuine nested
   3-cycle depth `ν₃(H_{n,s}) ≥ s + 1 ≥ 3`, sharpened
   `τ(H_{n,s})² ≥ (3 / (7 N_V - 8)) * (7 / 3) ^ (s / 2)` via `thm_combinatorial_log_tau`,
   and matching `log τ(H_{n,n}) = Θ(√N_V)` via `thm_combinatorial_log_tau` Parts (1) & (2). -/
theorem ex_canonical_sharpness_trichotomy :
    -- Part (1): Bipyramids `B_q` (`q ≥ 4`) + lower bound `rMaxBoundedDegree δ₀ ≥ csc(π / δ₀)`
    (∀ (q : ℕ) (hq : 4 ≤ q),
      let P := canonicalBipyramid q hq
      let C := canonicalBipyramid_midsphere q hq
      let T := canonicalPullingTriangulation P (by decide)
      C.HasEdgeSegmentTangency ∧
      C.canCircumradius = (Real.sin (Real.pi / (q : ℝ)))⁻¹ ∧
      (Real.sin (Real.pi / (q : ℝ)))⁻¹ ≤ rMaxBoundedDegree q ∧
      spectralGapRW P = 1 - (1 / 2 : ℝ) * Real.cos (2 * Real.pi / (q : ℝ)) ∧
      (1 / 2 : ℝ) < spectralGapRW P ∧
      (∀ Δ : IntrinsicDeltaComplex P, Real.sin (Real.pi / (q : ℝ)) ^ 2 ≤ p1SpectralGap Δ) ∧
      p1SpectralGap T.toIntrinsicDeltaComplex ≤
        6 * Real.sin (Real.pi / (q : ℝ)) ^ 2 / (1 + Real.sin (Real.pi / (q : ℝ)) ^ 2)) ∧
    -- Part (2): Stacked antiprisms `A_L` (`L ≥ 3`) + uniform `cConfExplicit 6 2` + `log τ = Θ(L)`
    (0 < cConfExplicit 6 2 ∧
      ∀ (L : ℕ) (hL : 3 ≤ L),
        let P_std := stackedAntiprism L hL
        let P_c := canonicalStackedAntiprism L hL
        let C := canonicalStackedAntiprism_midsphere L hL
        spectralGapRW P_std ≤ 4 / ((L : ℝ) ^ 2 - (L : ℝ) + 2) ∧
        (C.canCircumradius = 2 ∨ C.canCircumradius = Real.sqrt 2) ∧
        (∀ f : P_c.Vertex → ℝ,
          cConfExplicit 6 2 * discreteVar P_c (conformalProbMeasure C) f ≤
            (1 / 2 : ℝ) * ∑ u : P_c.Vertex,
              ∑ v ∈ P_c.oneSkeleton.neighborFinset u, (f u - f v) ^ 2) ∧
        ((L : ℝ) - 1) * Real.log (Real.sqrt 3 + Real.sqrt 2) - Real.log (2 * Real.sqrt 3) ≤
          Real.log C.canPackingDistortion ∧
        Real.log C.canPackingDistortion ≤
          ((L : ℝ) - 1) * Real.log (Real.sqrt 3 + Real.sqrt 2)) ∧
    -- Part (3): Tentacle triangulations `H_{n,s}` (`2 ≤ s ≤ n`), sharpened `(7/3)^{⌊s/2⌋}`,
    -- and matching `log τ(H_{n,n}) = Θ(√N_V)`
    (∀ (n s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ n),
      let H := antiprismTentacle n s hs hsn
      let N_V : ℝ := ((4 * n ^ 2 + 2 + 3 * s : ℕ) : ℝ)
      (84 * (n : ℝ) ^ 2)⁻¹ ≤ (12 * (n : ℝ) ^ 2 + 72 * (n : ℝ) * (s : ℝ))⁻¹ ∧
      (12 * (n : ℝ) ^ 2 + 72 * (n : ℝ) * (s : ℝ))⁻¹ ≤ spectralGapRW H ∧
      spectralGapRW H ≤ 64 / (3 * N_V) ∧
      H.combDiam ≤ 4 * n ∧
      (∀ (C : CanonicalMidsphere3 H), C.HasEdgeSegmentTangency →
        s + 1 ≤ cycleNestingDepth C 3 ∧
        (3 / (7 * N_V - 8)) * (7 / 3 : ℝ) ^ (s / 2) ≤ C.canPackingDistortion ^ 2 ∧
        (s = n →
          (Real.sqrt N_V / 12 - 1 / 4) * Real.log (7 / 3) -
              (1 / 2 : ℝ) * Real.log ((7 * N_V - 8) / 3) ≤ Real.log C.canPackingDistortion ∧
          Real.log C.canPackingDistortion ≤
            2 * Real.sqrt N_V * Real.log (kappaRingUncond 8)))) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part (1): Bipyramids `B_q` (`q ≥ 4`)
    intro q hq
    dsimp only
    obtain ⟨hseg, _, _, _, _, hR_eq⟩ := canonicalBipyramid_midsphere_props q hq
    obtain ⟨_, hSimp, _, _, _, _, _, _, _, hmaxdeg⟩ := canonicalBipyramid_combinatorics q hq
    obtain ⟨_, _, _, _, hgap_eq, hgap_gt⟩ := canonicalBipyramid_spectrum q hq
    obtain ⟨hp1_lo, hp1_hi⟩ := canonicalBipyramid_p1_gap_theta q hq
    have hR_le := ((thm_canonical_midsphere_ring_circumradius
      (canonicalBipyramid_midsphere q hq) hseg).2.2 hSimp (by omega) (le_of_eq hmaxdeg)).1
    have hR_val : (canonicalBipyramid_midsphere q hq).canCircumradius =
        (Real.sin (Real.pi / (q : ℝ)))⁻¹ := hR_eq
    rw [hR_val] at hR_le
    exact ⟨hseg, hR_val, hR_le, hgap_eq, hgap_gt, hp1_lo, hp1_hi⟩
  · -- Part (2): Stacked antiprisms `A_L` (`L ≥ 3`)
    refine ⟨cConfExplicit_pos (by decide) two_pos, fun L hL ↦ ?_⟩
    dsimp only
    have hrw := (stackedAntiprism_rw_gap_theta L hL).2.2.1
    obtain ⟨hseg, hSimp, _, _, hmaxdeg, _, _, hodd, heven⟩ :=
      thm_canonical_stacked_antiprism_closed_form L hL
    have hR_or : (canonicalStackedAntiprism_midsphere L hL).canCircumradius = 2 ∨
        (canonicalStackedAntiprism_midsphere L hL).canCircumradius = Real.sqrt 2 := by
      rcases Nat.even_or_odd L with hev | hod
      · exact Or.inr (heven hev).1
      · exact Or.inl (hodd hod).1
    have hR_le2 : (canonicalStackedAntiprism_midsphere L hL).canCircumradius ≤ 2 := by
      rcases hR_or with h2 | hsq2
      · exact h2.le
      · rw [hsq2]; have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith [Real.sqrt_nonneg 2]
    have hpoinc := ((thm_canonical_spectral_bounds
      (canonicalStackedAntiprism_midsphere L hL) hseg).2.2.2 hSimp).1 (by decide : 3 ≤ 6)
      (le_of_eq hmaxdeg) hR_le2
    -- `log τ(A_L) = Θ(L)` in both parities:
    set a := Real.sqrt 3 + Real.sqrt 2
    set b := Real.sqrt 3 - Real.sqrt 2
    have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hab1 : a * b = 1 := by dsimp [a, b]; nlinarith [hsq3_sq, hsq2_sq]
    have ha_gt1 : 1 < a := by dsimp [a]; nlinarith [hsq3_sq, hsq2_sq, hsq3_pos, hsq2_pos]
    have ha_pos : 0 < a := zero_lt_one.trans ha_gt1
    have hb_pos : 0 < b := by nlinarith
    have hb_le_a : b ≤ a := by dsimp [a, b]; linarith
    have hL1_nn : (0 : ℝ) ≤ (L : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hL; linarith
    have hlog_tau : ((L : ℝ) - 1) * Real.log a - Real.log (2 * Real.sqrt 3) ≤
        Real.log (canonicalStackedAntiprism_midsphere L hL).canPackingDistortion ∧
      Real.log (canonicalStackedAntiprism_midsphere L hL).canPackingDistortion ≤
        ((L : ℝ) - 1) * Real.log a := by
      rcases Nat.even_or_odd L with hev | hod
      · have hτ_eq := (heven hev).2
        have ha_pow_pos : 0 < a ^ (L - 1) := pow_pos ha_pos _
        have hb_pow_pos : 0 < b ^ (L - 1) := pow_pos hb_pos _
        have hlo : a ^ (L - 1) / (2 * Real.sqrt 3) ≤
            (canonicalStackedAntiprism_midsphere L hL).canPackingDistortion := by
          rw [hτ_eq]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
        have hhi : (canonicalStackedAntiprism_midsphere L hL).canPackingDistortion ≤
            a ^ (L - 1) := by
          rw [hτ_eq, div_le_iff₀ (by positivity)]
          have hb_le : b ^ (L - 1) ≤ a ^ (L - 1) := pow_le_pow_left₀ hb_pos.le hb_le_a _
          have hsq3_ge1 : 1 ≤ Real.sqrt 3 := by nlinarith [hsq3_sq, hsq3_pos]
          nlinarith
        have hL_cast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
        constructor
        · have h := Real.log_le_log (by positivity) hlo
          rw [Real.log_div ha_pow_pos.ne' (by positivity), Real.log_pow, hL_cast] at h
          exact h
        · have h := Real.log_le_log
            (canonicalStackedAntiprism_midsphere L hL).canPackingDistortion_pos hhi
          rw [Real.log_pow, hL_cast] at h
          exact h
      · have hτ_eq := (hodd hod).2
        set u := ((L : ℝ) - 1) * Real.log a
        have hu_nn : 0 ≤ u := mul_nonneg hL1_nn (Real.log_nonneg ha_gt1.le)
        have hcosh_eq : Real.cosh u = (Real.exp u + Real.exp (-u)) / 2 := Real.cosh_eq u
        have hlo : Real.exp u / (2 * Real.sqrt 3) ≤
            (canonicalStackedAntiprism_midsphere L hL).canPackingDistortion := by
          rw [hτ_eq, hcosh_eq]
          have h1 : Real.exp u / (2 * Real.sqrt 3) ≤ Real.exp u / 2 :=
            div_le_div_of_nonneg_left (Real.exp_pos u).le two_pos (by nlinarith [hsq3_sq, hsq3_pos])
          have h2 : Real.exp u / 2 ≤ (Real.exp u + Real.exp (-u)) / 2 :=
            div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-u)]) two_pos.le
          exact h1.trans h2
        have hhi : (canonicalStackedAntiprism_midsphere L hL).canPackingDistortion ≤
            Real.exp u := by
          rw [hτ_eq, hcosh_eq]
          have hneg : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.mpr (by linarith)
          linarith
        constructor
        · have h := Real.log_le_log (by positivity) hlo
          rw [Real.log_div (Real.exp_pos u).ne' (by positivity), Real.log_exp] at h
          exact h
        · have h := Real.log_le_log
            (canonicalStackedAntiprism_midsphere L hL).canPackingDistortion_pos hhi
          rwa [Real.log_exp] at h
    exact ⟨hrw, hR_or, hpoinc.2.2.2.2, hlog_tau.1, hlog_tau.2⟩
  · -- Part (3): Tentacle triangulations `H_{n,s}` (`2 ≤ s ≤ n`)
    intro n s hs hsn
    dsimp only
    set H := antiprismTentacle n s hs hsn
    set N_V : ℝ := ((4 * n ^ 2 + 2 + 3 * s : ℕ) : ℝ)
    have hmix := (thm_antiprism_tentacle_fast_mixing_unbounded_tau n s hs hsn).1
    have hdiam := antiprismTentacle_combDiam_le n s hs hsn
    refine ⟨hmix.1, hmix.2.1, hmix.2.2, hdiam, fun C hseg ↦ ?_⟩
    obtain ⟨hSimp_can, hmaxdeg_can, hν3, htau_sq⟩ :=
      antiprismTentacle_nested_three_cycles n s hs hsn C hseg
    refine ⟨hν3, htau_sq, fun hseq ↦ ?_⟩
    subst s
    have hn2 : 2 ≤ n := hs
    have hn_r : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn2
    have hNV_eq : N_V = 4 * (n : ℝ) ^ 2 + 2 + 3 * (n : ℝ) := by
      dsimp [N_V]; push_cast; ring
    have h4n2_le : (2 * (n : ℝ)) ^ 2 ≤ N_V := by rw [hNV_eq]; nlinarith
    have hNV_le_9n2 : N_V ≤ (3 * (n : ℝ)) ^ 2 := by rw [hNV_eq]; nlinarith
    have h2n_le_sq : 2 * (n : ℝ) ≤ Real.sqrt N_V := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))]
      exact Real.sqrt_le_sqrt h4n2_le
    have hsq_le_3n : Real.sqrt N_V ≤ 3 * (n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 * (n : ℝ))]
      exact Real.sqrt_le_sqrt hNV_le_9n2
    have h7N_pos : 0 < 7 * N_V - 8 := by rw [hNV_eq]; nlinarith
    -- Lower bound in `√N_V` from `htau_sq`:
    have hlb : (Real.sqrt N_V / 12 - 1 / 4) * Real.log (7 / 3) -
        (1 / 2 : ℝ) * Real.log ((7 * N_V - 8) / 3) ≤ Real.log C.canPackingDistortion := by
      have hlog := Real.log_le_log (by positivity) htau_sq
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Nat.cast_ofNat] at hlog
      have hinv : Real.log (3 / (7 * N_V - 8)) = -Real.log ((7 * N_V - 8) / 3) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv] at hlog
      have hndiv : (Real.sqrt N_V / 6 - 1 / 2) ≤ ((n / 2 : ℕ) : ℝ) := by
        have h1 : (n : ℝ) - 1 ≤ 2 * ((n / 2 : ℕ) : ℝ) := by
          have : n - 1 ≤ 2 * (n / 2) := by omega
          have hcast : ((n - 1 : ℕ) : ℝ) ≤ ((2 * (n / 2) : ℕ) : ℝ) := Nat.cast_le.mpr this
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hcast
          exact hcast
        linarith
      have hlog73_nn : 0 ≤ Real.log (7 / 3 : ℝ) := Real.log_nonneg (by norm_num)
      have hmul := mul_le_mul_of_nonneg_right hndiv hlog73_nn
      linarith
    -- Upper bound in `√N_V` from `thm_combinatorial_log_tau` Part (2) at `δ₀ = 8`:
    have hub : Real.log C.canPackingDistortion ≤
        2 * Real.sqrt N_V * Real.log (kappaRingUncond 8) := by
      obtain ⟨_, _, _, _, h1, h2, hdiam_eq⟩ :=
        (thm_combinatorial_log_tau C hseg hSimp_can).2.1 (by decide : 3 ≤ 8) (le_of_eq hmaxdeg_can)
      have hlog_ub : Real.log C.canPackingDistortion ≤
          (H.combDiam : ℝ) * Real.log (kappaRingUncond 8) := by
        rw [← hdiam_eq]; exact h1.trans h2
      have hconst := ring_circumradius_constants_pos (by decide : 3 ≤ 8)
      have hR_pos : 0 < rMaxBoundedDegree 8 := by linarith [hconst.2.2.2.2.2.1]
      have hx_pos := xMinExplicit_pos (by decide : 3 ≤ 8) hR_pos
      have hx_lt1 := xMinExplicit_lt_one (by decide : 3 ≤ 8) hR_pos
      have hκ1 : 1 ≤ kappaRingUncond 8 := by
        dsimp [kappaRingUncond, kappaRingExplicit]
        rw [one_le_div hx_pos]; linarith [hconst.2.2.2.2.2.1]
      have hdiam_le : (H.combDiam : ℝ) ≤ 2 * Real.sqrt N_V := by
        have h4n : (H.combDiam : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hdiam
        linarith
      exact hlog_ub.trans (mul_le_mul_of_nonneg_right hdiam_le (Real.log_nonneg hκ1))
    exact ⟨hlb, hub⟩

end

end RoughRicciPolytopes

end
