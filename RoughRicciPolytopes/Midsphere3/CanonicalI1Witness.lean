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
public import RoughRicciPolytopes.BoundaryRoughCD.IcosahedronAndNets

@[expose] public section

/-!
# Exact Closed-Form Canonical Realization $P_{\mathrm{can}}(I_1)$

This file formalizes Proposition `prop:canonical-I1-witness`
(`AlexandrovSpectralPolytopes-2026.tex` L984–1063), constructing the $42$-vertex canonical
realization `canonicalIcosahedronI1 : ConvexPolytope 3` of the first dyadic geodesic icosahedron
$G(I_1)$ in exact real radicals over $\mathbb{Q}(\sqrt{5})$:

1. **Closed-Form $\mathbb{Q}(\sqrt{5})$ Radii and Circle-Packing Tangent Lengths**:
   `goldenRatioPhi := (1 + √5) / 2`, `canI1Alpha := (1 / 2) * arccos(1 / √5)` (`tan α = φ⁻¹`),
   `canI1R2 := √(8 / (5 + √5)) = sec(π / 10)`, `canI1R1 := sec(α - π / 10)` (with both the angle
   secant form and rationalized quadratic root of L990–991), `canI1TanW := √(1 - 2 / √5) =
   tan(π / 10)`, and `canI1TanU := (φ⁻¹ - t_W) / (1 + φ⁻¹ t_W) = tan(α - π / 10)`.
2. **Polytope Face Lattice (`42` Vertices, `120` Edges, `80` Strictly Acute Facets)**:
   exact piecewise-linear cone gauge `canI1Gauge` with strict outer dihedral convexity across both
   the $W$--$W$ central-to-corner and $U$--$W$ corner-to-corner edge orbits (`L1030–1037`).
3. **Unit Midsphere Tangency, Antipodal Centroid Balancing, and Delaunay Structure**:
   `canonicalIcosahedronI1_midsphere : CanonicalMidsphere3 canonicalIcosahedronI1` (`c = 0`,
   `r_mid = 1`, `HasEdgeSegmentTangency`), `canonicalIcosahedronI1_delaunay3 :
   IntrinsicDelaunay3 canonicalIcosahedronI1`, exact conditioning ratio `M_deg^{can}`, and exact
   spherical Voronoi covering ratio `r_max / r_mid = arccos(φ / √3) < π / 8` (`L1009–1012`).
-/

open scoped BigOperators RealInnerProductSpace Sym2
open Set Metric Filter Topology AffineSubspace

namespace RoughRicciPolytopes

/-! ### 1. Tracked Arithmetic Helpers (`tier: T0`) -/

-- tier: T0
theorem v3_canonical_I1_v_count : 12 + 30 = 42 :=
  by
  norm_num

-- tier: T0
theorem v3_canonical_I1_f_split : 20 + 60 = 80 :=
  by
  omega

-- tier: T0
theorem v3_canonical_I1_euler : (42 : ℤ) - 120 + 80 = 2 :=
  by
  norm_num

/-! ### 2. Closed-Form $\mathbb{Q}(\sqrt{5})$ Constants & Exact Trigonometric Identities -/

/-- Golden ratio $\phi := (1 + \sqrt{5}) / 2$ (`L985`). -/
noncomputable def goldenRatioPhi : ℝ :=
  (1 + Real.sqrt 5) / 2

/-- Half-edge central angle $\alpha := \frac{1}{2} \arccos(1 / \sqrt{5})$ of $I_0$ (`L985`). -/
noncomputable def canI1Alpha : ℝ :=
  (1 / 2) * Real.arccos (1 / Real.sqrt 5)

/-- Closed-form canonical midpoint radius $R_2 := \sqrt{8 / (5 + \sqrt{5})} = \sec(\pi / 10)$
(`eq:canonical-I1-radii`, L989). -/
noncomputable def canI1R2 : ℝ :=
  Real.sqrt (8 / (5 + Real.sqrt 5))

/-- Closed-form canonical $I_0$-vertex radius
$R_1 := R_2 / (\cos \alpha + \sin \alpha \sqrt{R_2^2 - 1}) = \sec(\alpha - \pi / 10)$
(`eq:canonical-I1-radii`, L990–991). -/
noncomputable def canI1R1 : ℝ :=
  canI1R2 / (Real.cos canI1Alpha + Real.sin canI1Alpha * Real.sqrt (canI1R2 ^ 2 - 1))

/-- Circle-packing tangent length $t_{w_e} := \sqrt{1 - 2 / \sqrt{5}} = \tan(\pi / 10)$ (`L997`). -/
noncomputable def canI1TanW : ℝ :=
  Real.sqrt (1 - 2 / Real.sqrt 5)

/-- Circle-packing tangent length $t_{u_i} := (\phi^{-1} - t_{w_e}) / (1 + \phi^{-1} t_{w_e}) =
\tan(\alpha - \pi / 10)$ (`L998`). -/
noncomputable def canI1TanU : ℝ :=
  (goldenRatioPhi⁻¹ - canI1TanW) / (1 + goldenRatioPhi⁻¹ * canI1TanW)

-- tier: T1
/-- Exact trigonometric values and angle ordering for `goldenRatioPhi`, `canI1Alpha`, `π / 5`, and
`π / 10` (`AlexandrovSpectralPolytopes-2026.tex` L985, L1018–1024). -/
theorem canI1_trig_identities :
    (1 < goldenRatioPhi ∧ goldenRatioPhi ^ 2 = goldenRatioPhi + 1 ∧
      goldenRatioPhi⁻¹ = (Real.sqrt 5 - 1) / 2) ∧
    Real.cos (2 * canI1Alpha) = 1 / Real.sqrt 5 ∧
    Real.cos canI1Alpha = Real.sqrt ((5 + Real.sqrt 5) / 10) ∧
    Real.sin canI1Alpha = Real.sqrt ((5 - Real.sqrt 5) / 10) ∧
    Real.tan canI1Alpha = goldenRatioPhi⁻¹ ∧
    Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 ∧
    Real.cos (Real.pi / 10) = Real.sqrt ((5 + Real.sqrt 5) / 8) ∧
    Real.sin (Real.pi / 10) = (Real.sqrt 5 - 1) / 4 ∧
    Real.pi / 10 < canI1Alpha ∧ canI1Alpha < Real.pi / 5 := by
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq5_gt2 : 2 < Real.sqrt 5 := by
    refine (sq_lt_sq₀ (by norm_num) hsq5_pos.le).mp ?_
    rw [hsq5_sq]; norm_num
  have hphi_gt1 : 1 < goldenRatioPhi := by dsimp [goldenRatioPhi]; linarith
  have hphi_pos : 0 < goldenRatioPhi := lt_trans zero_lt_one hphi_gt1
  have hphi_sq : goldenRatioPhi ^ 2 = goldenRatioPhi + 1 := by
    dsimp [goldenRatioPhi]
    calc ((1 + Real.sqrt 5) / 2) ^ 2 = (1 + 2 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 4 := by ring
      _ = (1 + Real.sqrt 5) / 2 + 1 := by rw [hsq5_sq]; ring
  have hphi_inv : goldenRatioPhi⁻¹ = (Real.sqrt 5 - 1) / 2 := by
    apply mul_left_cancel₀ hphi_pos.ne'
    rw [mul_inv_cancel₀ hphi_pos.ne']
    dsimp [goldenRatioPhi]
    refine (?_ : (1 + Real.sqrt 5) / 2 * ((Real.sqrt 5 - 1) / 2) = 1).symm
    calc (1 + Real.sqrt 5) / 2 * ((Real.sqrt 5 - 1) / 2)
        = (Real.sqrt 5 ^ 2 - 1) / 4 := by ring
      _ = 1 := by rw [hsq5_sq]; norm_num
  have hinv5_pos : 0 < 1 / Real.sqrt 5 := div_pos one_pos hsq5_pos
  have hinv5_mem : 1 / Real.sqrt 5 ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith, (div_le_one hsq5_pos).mpr (by linarith)⟩
  have hcos_2a : Real.cos (2 * canI1Alpha) = 1 / Real.sqrt 5 := by
    dsimp [canI1Alpha]
    rw [show 2 * (1 / 2 * Real.arccos (1 / Real.sqrt 5)) = Real.arccos (1 / Real.sqrt 5) by ring]
    exact Real.cos_arccos hinv5_mem.1 hinv5_mem.2
  have harc_pos : 0 < Real.arccos (1 / Real.sqrt 5) :=
    Real.arccos_pos.mpr ((div_lt_one hsq5_pos).mpr (by linarith))
  have harc_lt_pi2 : Real.arccos (1 / Real.sqrt 5) < Real.pi / 2 := by
    rw [← Real.arccos_zero]
    exact Real.strictAntiOn_arccos ⟨by norm_num, zero_le_one⟩ hinv5_mem hinv5_pos
  have ha_pos : 0 < canI1Alpha := by dsimp [canI1Alpha]; linarith
  have ha_lt_pi4 : canI1Alpha < Real.pi / 4 := by dsimp [canI1Alpha]; linarith
  have hcosa_pos : 0 < Real.cos canI1Alpha :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsina_pos : 0 < Real.sin canI1Alpha :=
    Real.sin_pos_of_pos_of_lt_pi ha_pos (by linarith [Real.pi_pos])
  have hcosa_sq : Real.cos canI1Alpha ^ 2 = (5 + Real.sqrt 5) / 10 := by
    have hdbl := Real.cos_two_mul canI1Alpha
    rw [hcos_2a] at hdbl
    have h2 : (1 + 1 / Real.sqrt 5) / 2 = (5 + Real.sqrt 5) / 10 := by
      field_simp [hsq5_pos.ne']; ring_nf; rw [hsq5_sq]; ring
    linarith
  have hcosa_eq : Real.cos canI1Alpha = Real.sqrt ((5 + Real.sqrt 5) / 10) := by
    rw [← Real.sqrt_sq hcosa_pos.le, hcosa_sq]
  have hsina_sq : Real.sin canI1Alpha ^ 2 = (5 - Real.sqrt 5) / 10 := by
    have hpyth := Real.sin_sq_add_cos_sq canI1Alpha
    rw [hcosa_sq] at hpyth
    linarith
  have hsina_eq : Real.sin canI1Alpha = Real.sqrt ((5 - Real.sqrt 5) / 10) := by
    rw [← Real.sqrt_sq hsina_pos.le, hsina_sq]
  have htana_eq : Real.tan canI1Alpha = goldenRatioPhi⁻¹ := by
    have ht_pos : 0 < Real.tan canI1Alpha := by
      rw [Real.tan_eq_sin_div_cos]; exact div_pos hsina_pos hcosa_pos
    have hpinv_pos : 0 < goldenRatioPhi⁻¹ := inv_pos.mpr hphi_pos
    have hsq_eq : Real.tan canI1Alpha ^ 2 = (goldenRatioPhi⁻¹) ^ 2 := by
      rw [Real.tan_eq_sin_div_cos, div_pow, hsina_sq, hcosa_sq, hphi_inv,
        div_div_div_cancel_right₀ (by norm_num : (10 : ℝ) ≠ 0),
        div_eq_iff (by positivity : 5 + Real.sqrt 5 ≠ 0)]
      refine (?_ : ((Real.sqrt 5 - 1) / 2) ^ 2 * (5 + Real.sqrt 5) = 5 - Real.sqrt 5).symm
      calc ((Real.sqrt 5 - 1) / 2) ^ 2 * (5 + Real.sqrt 5)
          = (Real.sqrt 5 ^ 2 - 2 * Real.sqrt 5 + 1) * (5 + Real.sqrt 5) / 4 := by ring
        _ = (6 - 2 * Real.sqrt 5) * (5 + Real.sqrt 5) / 4 := by rw [hsq5_sq]; ring
        _ = (30 - 4 * Real.sqrt 5 - 2 * Real.sqrt 5 ^ 2) / 4 := by ring
        _ = 5 - Real.sqrt 5 := by rw [hsq5_sq]; ring
    exact (sq_eq_sq₀ ht_pos.le hpinv_pos.le).mp hsq_eq
  have hcos_pi5 : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := by
    set c5 := Real.cos (Real.pi / 5)
    have hc5_pos : 0 < c5 := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsup : Real.cos (3 * (Real.pi / 5)) = -Real.cos (2 * (Real.pi / 5)) := by
      rw [show 3 * (Real.pi / 5) = Real.pi - 2 * (Real.pi / 5) by ring, Real.cos_pi_sub]
    rw [Real.cos_three_mul, Real.cos_two_mul] at hsup
    have hpoly : (c5 + 1) * (4 * c5 ^ 2 - 2 * c5 - 1) = 0 := by linear_combination hsup
    have hquad : 4 * c5 ^ 2 - 2 * c5 - 1 = 0 :=
      (mul_eq_zero.mp hpoly).resolve_left (by linarith)
    have hsq4 : (4 * c5 - 1) ^ 2 = Real.sqrt 5 ^ 2 := by
      rw [hsq5_sq]; linear_combination 4 * hquad
    have h4c_pos : 0 ≤ 4 * c5 - 1 := by
      by_contra hlt
      push Not at hlt
      have hneg : 1 - 4 * c5 = Real.sqrt 5 :=
        (sq_eq_sq₀ (by linarith) hsq5_pos.le).mp (by linear_combination hsq4)
      linarith
    linarith [(sq_eq_sq₀ h4c_pos hsq5_pos.le).mp hsq4]
  have hc10_pos : 0 < Real.cos (Real.pi / 10) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hs10_pos : 0 < Real.sin (Real.pi / 10) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hc10_sq : Real.cos (Real.pi / 10) ^ 2 = (5 + Real.sqrt 5) / 8 := by
    have hdbl : Real.cos (Real.pi / 5) = 2 * Real.cos (Real.pi / 10) ^ 2 - 1 := by
      rw [show Real.pi / 5 = 2 * (Real.pi / 10) by ring, Real.cos_two_mul]
    rw [hcos_pi5] at hdbl; linarith
  have hc10_eq : Real.cos (Real.pi / 10) = Real.sqrt ((5 + Real.sqrt 5) / 8) := by
    rw [← Real.sqrt_sq hc10_pos.le, hc10_sq]
  have hs10_sq : Real.sin (Real.pi / 10) ^ 2 = (3 - Real.sqrt 5) / 8 := by
    have hpyth := Real.sin_sq_add_cos_sq (Real.pi / 10)
    rw [hc10_sq] at hpyth; linarith
  have hs10_eq : Real.sin (Real.pi / 10) = (Real.sqrt 5 - 1) / 4 := by
    have hrhs_pos : 0 < (Real.sqrt 5 - 1) / 4 := by linarith
    have hsq_eq : Real.sin (Real.pi / 10) ^ 2 = ((Real.sqrt 5 - 1) / 4) ^ 2 := by
      rw [hs10_sq]
      calc (3 - Real.sqrt 5) / 8 = (6 - 2 * Real.sqrt 5) / 16 := by ring
        _ = (Real.sqrt 5 ^ 2 - 2 * Real.sqrt 5 + 1) / 16 := by rw [hsq5_sq]; ring
        _ = ((Real.sqrt 5 - 1) / 4) ^ 2 := by ring
    exact (sq_eq_sq₀ hs10_pos.le hrhs_pos.le).mp hsq_eq
  have hpi10_lt_a : Real.pi / 10 < canI1Alpha := by
    have hcos_lt : Real.cos canI1Alpha < Real.cos (Real.pi / 10) :=
      (sq_lt_sq₀ hcosa_pos.le hc10_pos.le).mp (by rw [hcosa_sq, hc10_sq]; linarith)
    by_contra hle
    push Not at hle
    have hge := Real.strictAntiOn_cos.antitoneOn
      ⟨ha_pos.le, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hle
    linarith
  have ha_lt_pi5 : canI1Alpha < Real.pi / 5 := by
    have hsq5_lt3 : Real.sqrt 5 < 3 :=
      (sq_lt_sq₀ hsq5_pos.le (by norm_num)).mp (by rw [hsq5_sq]; norm_num)
    have hc5_nn : 0 ≤ Real.cos (Real.pi / 5) := by rw [hcos_pi5]; positivity
    have hcos_gt : Real.cos (Real.pi / 5) < Real.cos canI1Alpha := by
      refine (sq_lt_sq₀ hc5_nn hcosa_pos.le).mp ?_
      rw [hcos_pi5, hcosa_sq]
      calc ((1 + Real.sqrt 5) / 4) ^ 2
          = (1 + 2 * Real.sqrt 5 + Real.sqrt 5 ^ 2) / 16 := by ring
        _ = (3 + Real.sqrt 5) / 8 := by rw [hsq5_sq]; ring
        _ < (5 + Real.sqrt 5) / 10 := by linarith
    by_contra hge
    push Not at hge
    have hle := Real.strictAntiOn_cos.antitoneOn
      ⟨by positivity, by linarith [Real.pi_pos]⟩
      ⟨ha_pos.le, by linarith [Real.pi_pos]⟩ hge
    linarith
  exact ⟨⟨hphi_gt1, hphi_sq, hphi_inv⟩, hcos_2a, hcosa_eq, hsina_eq, htana_eq,
    hcos_pi5, hc10_eq, hs10_eq, hpi10_lt_a, ha_lt_pi5⟩

-- tier: T1
/-- Exact algebraic, trigonometric, and radical identities for `goldenRatioPhi`, `canI1Alpha`,
`canI1R2`, `canI1R1`, `canI1TanW`, `canI1TanU`, and $\arccos(\phi / \sqrt{3}) < \pi / 8$
(`AlexandrovSpectralPolytopes-2026.tex` L985–1013, L1022–1027). -/
theorem canI1_trig_and_radical_props :
    (1 < goldenRatioPhi ∧ goldenRatioPhi ^ 2 = goldenRatioPhi + 1 ∧
      goldenRatioPhi⁻¹ = (Real.sqrt 5 - 1) / 2) ∧
    Real.cos (2 * canI1Alpha) = 1 / Real.sqrt 5 ∧
    Real.cos canI1Alpha = Real.sqrt ((5 + Real.sqrt 5) / 10) ∧
    Real.sin canI1Alpha = Real.sqrt ((5 - Real.sqrt 5) / 10) ∧
    Real.tan canI1Alpha = goldenRatioPhi⁻¹ ∧
    Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 ∧
    Real.cos (Real.pi / 10) = Real.sqrt ((5 + Real.sqrt 5) / 8) ∧
    Real.sin (Real.pi / 10) = (Real.sqrt 5 - 1) / 4 ∧
    Real.pi / 10 < canI1Alpha ∧ canI1Alpha < Real.pi / 5 ∧
    canI1R2 = (Real.cos (Real.pi / 10))⁻¹ ∧
    canI1TanW = Real.tan (Real.pi / 10) ∧
    canI1R2 ^ 2 = 1 + canI1TanW ^ 2 ∧
    canI1R1 = (Real.cos (canI1Alpha - Real.pi / 10))⁻¹ ∧
    canI1R1 =
      (canI1R2 * Real.cos canI1Alpha -
        Real.sqrt (canI1R2 ^ 2 * Real.cos canI1Alpha ^ 2 -
          canI1R2 ^ 2 * (1 - canI1R2 ^ 2 * Real.sin canI1Alpha ^ 2))) /
        (1 - canI1R2 ^ 2 * Real.sin canI1Alpha ^ 2) ∧
    canI1TanU = Real.tan (canI1Alpha - Real.pi / 10) ∧
    canI1R1 ^ 2 = 1 + canI1TanU ^ 2 ∧
    canI1TanU = Real.sqrt (canI1R1 ^ 2 - 1) ∧
    1 < canI1R1 ∧ canI1R1 < canI1R2 ∧
    0 < canI1TanU ∧ canI1TanU < canI1TanW ∧ canI1TanW / 2 < canI1TanU ∧
    canI1R1 * canI1R2 * Real.cos canI1Alpha = 1 - canI1TanU * canI1TanW ∧
    canI1R2 ^ 2 * Real.cos (Real.pi / 5) = 1 - canI1TanW ^ 2 ∧
    Real.arccos (goldenRatioPhi / Real.sqrt 3) =
      Real.arccos ((1 + Real.sqrt 5) / (2 * Real.sqrt 3)) ∧
    Real.arccos (goldenRatioPhi / Real.sqrt 3) < Real.pi / 8 := by
  obtain ⟨⟨hphi_gt1, hphi_sq, hphi_inv⟩, hcos_2a, hcosa_eq, hsina_eq, htana_eq,
    hcos_pi5, hc10_eq, hs10_eq, hpi10_lt_a, ha_lt_pi5⟩ := canI1_trig_identities
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq5_lo : (2236 : ℝ) / 1000 < Real.sqrt 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2236 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq5_hi : Real.sqrt 5 < (2237 : ℝ) / 1000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2237 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hphi_pos : 0 < goldenRatioPhi := lt_trans zero_lt_one hphi_gt1
  have hcosa_pos : 0 < Real.cos canI1Alpha := by rw [hcosa_eq]; positivity
  have hsina_pos : 0 < Real.sin canI1Alpha := by
    rw [hsina_eq]; exact Real.sqrt_pos.mpr (by linarith [hsq5_hi])
  have hc10_pos : 0 < Real.cos (Real.pi / 10) := by rw [hc10_eq]; positivity
  have hs10_pos : 0 < Real.sin (Real.pi / 10) := by rw [hs10_eq]; linarith
  have hc10_sq : Real.cos (Real.pi / 10) ^ 2 = (5 + Real.sqrt 5) / 8 := by
    rw [hc10_eq, Real.sq_sqrt (by positivity)]
  have hs10_sq : Real.sin (Real.pi / 10) ^ 2 = (3 - Real.sqrt 5) / 8 := by
    have hpyth := Real.sin_sq_add_cos_sq (Real.pi / 10)
    rw [hc10_sq] at hpyth; linarith
  have hR2_sq : canI1R2 ^ 2 = 8 / (5 + Real.sqrt 5) := Real.sq_sqrt (by positivity)
  have hR2_pos : 0 < canI1R2 := Real.sqrt_pos.mpr (by positivity)
  have hR2_sec : canI1R2 = (Real.cos (Real.pi / 10))⁻¹ := by
    have hinv_pos : 0 < (Real.cos (Real.pi / 10))⁻¹ := inv_pos.mpr hc10_pos
    apply (sq_eq_sq₀ hR2_pos.le hinv_pos.le).mp
    rw [hR2_sq, inv_pow, hc10_sq, inv_div]
  have htW_rad_pos : 0 < 1 - 2 / Real.sqrt 5 := by
    rw [sub_pos, div_lt_one hsq5_pos]; linarith
  have htW_pos : 0 < canI1TanW := Real.sqrt_pos.mpr htW_rad_pos
  have htW_sq : canI1TanW ^ 2 = 1 - 2 / Real.sqrt 5 := Real.sq_sqrt htW_rad_pos.le
  have hR2_one_tW : canI1R2 ^ 2 = 1 + canI1TanW ^ 2 := by
    rw [hR2_sq, htW_sq]
    have h5p : 5 + Real.sqrt 5 ≠ 0 := by positivity
    field_simp [h5p, hsq5_pos.ne']
    ring_nf; rw [hsq5_sq]; ring
  have htW_eq_sqrt_R2 : Real.sqrt (canI1R2 ^ 2 - 1) = canI1TanW := by
    rw [show canI1R2 ^ 2 - 1 = canI1TanW ^ 2 by linarith, Real.sqrt_sq htW_pos.le]
  have htW_tan : canI1TanW = Real.tan (Real.pi / 10) := by
    have htan_pos : 0 < Real.tan (Real.pi / 10) := by
      rw [Real.tan_eq_sin_div_cos]; exact div_pos hs10_pos hc10_pos
    apply (sq_eq_sq₀ htW_pos.le htan_pos.le).mp
    rw [Real.tan_eq_sin_div_cos, div_pow, hs10_sq, hc10_sq,
      div_div_div_cancel_right₀ (by norm_num : (8 : ℝ) ≠ 0), htW_sq]
    have h5p : 5 + Real.sqrt 5 ≠ 0 := by positivity
    field_simp [h5p, hsq5_pos.ne']
    ring_nf; rw [hsq5_sq]; ring
  have hsub_pos : 0 < canI1Alpha - Real.pi / 10 := by linarith
  have hsub_lt_pi10 : canI1Alpha - Real.pi / 10 < Real.pi / 10 := by linarith
  have hc_sub_pos : 0 < Real.cos (canI1Alpha - Real.pi / 10) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hs_sub_pos : 0 < Real.sin (canI1Alpha - Real.pi / 10) :=
    Real.sin_pos_of_pos_of_lt_pi hsub_pos (by linarith [Real.pi_pos])
  have hR1_sec : canI1R1 = (Real.cos (canI1Alpha - Real.pi / 10))⁻¹ := by
    dsimp [canI1R1]
    rw [htW_eq_sqrt_R2, htW_tan, hR2_sec, Real.tan_eq_sin_div_cos, Real.cos_sub]
    have hden_eq : Real.cos canI1Alpha +
        Real.sin canI1Alpha * (Real.sin (Real.pi / 10) / Real.cos (Real.pi / 10)) =
        (Real.cos canI1Alpha * Real.cos (Real.pi / 10) +
          Real.sin canI1Alpha * Real.sin (Real.pi / 10)) / Real.cos (Real.pi / 10) := by
      field_simp [hc10_pos.ne']
    rw [hden_eq, ← Real.cos_sub]
    field_simp [hc10_pos.ne', hc_sub_pos.ne']
  have hR1_rat : canI1R1 =
      (canI1R2 * Real.cos canI1Alpha -
        Real.sqrt (canI1R2 ^ 2 * Real.cos canI1Alpha ^ 2 -
          canI1R2 ^ 2 * (1 - canI1R2 ^ 2 * Real.sin canI1Alpha ^ 2))) /
        (1 - canI1R2 ^ 2 * Real.sin canI1Alpha ^ 2) := by
    have hrad_id : canI1R2 ^ 2 * Real.cos canI1Alpha ^ 2 -
        canI1R2 ^ 2 * (1 - canI1R2 ^ 2 * Real.sin canI1Alpha ^ 2) =
        (canI1R2 * Real.sin canI1Alpha * canI1TanW) ^ 2 := by
      have hpy := Real.sin_sq_add_cos_sq canI1Alpha
      linear_combination canI1R2 ^ 2 * hpy + canI1R2 ^ 2 * Real.sin canI1Alpha ^ 2 * hR2_one_tW
    rw [hrad_id, Real.sqrt_sq (by positivity)]
    have hden_fac : 1 - canI1R2 ^ 2 * Real.sin canI1Alpha ^ 2 =
        (Real.cos canI1Alpha + Real.sin canI1Alpha * canI1TanW) *
          (Real.cos canI1Alpha - Real.sin canI1Alpha * canI1TanW) := by
      have hpy := Real.sin_sq_add_cos_sq canI1Alpha
      calc 1 - canI1R2 ^ 2 * Real.sin canI1Alpha ^ 2
          = (Real.sin canI1Alpha ^ 2 + Real.cos canI1Alpha ^ 2) -
              (1 + canI1TanW ^ 2) * Real.sin canI1Alpha ^ 2 := by rw [hpy, hR2_one_tW]
        _ = (Real.cos canI1Alpha + Real.sin canI1Alpha * canI1TanW) *
              (Real.cos canI1Alpha - Real.sin canI1Alpha * canI1TanW) := by ring
    have hdiff_pos : 0 < Real.cos canI1Alpha - Real.sin canI1Alpha * canI1TanW := by
      have htW_lt1 : canI1TanW < 1 :=
        (sq_lt_sq₀ htW_pos.le zero_le_one).mp (by rw [htW_sq]; linarith [div_pos two_pos hsq5_pos])
      have hp1 : 1 < 1 / goldenRatioPhi⁻¹ := by rw [one_div, inv_inv]; exact hphi_gt1
      have h1 : Real.sin canI1Alpha * canI1TanW <
          Real.sin canI1Alpha * (1 / Real.tan canI1Alpha) := by
        rw [htana_eq]
        exact mul_lt_mul_of_pos_left (lt_trans htW_lt1 hp1) hsina_pos
      have hcos_eq : Real.sin canI1Alpha * (1 / Real.tan canI1Alpha) = Real.cos canI1Alpha := by
        rw [Real.tan_eq_sin_div_cos]; field_simp [hsina_pos.ne', hcosa_pos.ne']
      linarith
    dsimp [canI1R1]
    rw [htW_eq_sqrt_R2, hden_fac]
    have hnum_fac : canI1R2 * Real.cos canI1Alpha -
        canI1R2 * Real.sin canI1Alpha * canI1TanW =
        canI1R2 * (Real.cos canI1Alpha - Real.sin canI1Alpha * canI1TanW) := by ring
    rw [hnum_fac, mul_div_mul_right _ _ hdiff_pos.ne']
  have htU_tan : canI1TanU = Real.tan (canI1Alpha - Real.pi / 10) := by
    dsimp [canI1TanU]
    rw [← htana_eq, htW_tan, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
      Real.tan_eq_sin_div_cos, Real.sin_sub, Real.cos_sub]
    field_simp [hcosa_pos.ne', hc10_pos.ne', hc_sub_pos.ne']
  have htU_pos : 0 < canI1TanU := by
    rw [htU_tan, Real.tan_eq_sin_div_cos]; exact div_pos hs_sub_pos hc_sub_pos
  have hR1_one_tU : canI1R1 ^ 2 = 1 + canI1TanU ^ 2 := by
    rw [hR1_sec, htU_tan, Real.tan_eq_sin_div_cos, inv_pow, div_pow]
    have hpy := Real.sin_sq_add_cos_sq (canI1Alpha - Real.pi / 10)
    have hcsq_ne : Real.cos (canI1Alpha - Real.pi / 10) ^ 2 ≠ 0 := (sq_pos_of_pos hc_sub_pos).ne'
    calc (Real.cos (canI1Alpha - Real.pi / 10) ^ 2)⁻¹
        = (Real.sin (canI1Alpha - Real.pi / 10) ^ 2 +
            Real.cos (canI1Alpha - Real.pi / 10) ^ 2) /
            Real.cos (canI1Alpha - Real.pi / 10) ^ 2 := by rw [hpy, one_div]
      _ = 1 + Real.sin (canI1Alpha - Real.pi / 10) ^ 2 /
            Real.cos (canI1Alpha - Real.pi / 10) ^ 2 := by
          rw [add_div, div_self hcsq_ne, add_comm]
  have htU_sqrt : canI1TanU = Real.sqrt (canI1R1 ^ 2 - 1) := by
    rw [show canI1R1 ^ 2 - 1 = canI1TanU ^ 2 by linarith, Real.sqrt_sq htU_pos.le]
  have hR1_pos : 0 < canI1R1 := by rw [hR1_sec]; exact inv_pos.mpr hc_sub_pos
  have h1_lt_R1 : 1 < canI1R1 :=
    (sq_lt_sq₀ zero_le_one hR1_pos.le).mp (by rw [hR1_one_tU]; linarith [sq_pos_of_pos htU_pos])
  have htU_lt_tW : canI1TanU < canI1TanW := by
    rw [htU_tan, htW_tan]
    exact Real.strictMonoOn_tan
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hsub_lt_pi10
  have hR1_lt_R2 : canI1R1 < canI1R2 :=
    (sq_lt_sq₀ hR1_pos.le hR2_pos.le).mp (by
      rw [hR1_one_tU, hR2_one_tW]
      exact add_lt_add_right (pow_lt_pow_left₀ htU_lt_tW htU_pos.le (by decide : 2 ≠ 0)) 1)
  have htW_div2_lt_tU : canI1TanW / 2 < canI1TanU := by
    have htW_hi : canI1TanW < 33 / 100 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 33 / 100)]
      refine Real.sqrt_lt_sqrt htW_rad_pos.le ?_
      have h2_lo : (2 : ℝ) / (2237 / 1000) < 2 / Real.sqrt 5 :=
        div_lt_div_of_pos_left two_pos hsq5_pos hsq5_hi
      linarith
    have hpinv_lo : 618 / 1000 < goldenRatioPhi⁻¹ := by rw [hphi_inv]; linarith
    have hpinv_hi : goldenRatioPhi⁻¹ < 619 / 1000 := by rw [hphi_inv]; linarith
    have hden_pos : 0 < 1 + goldenRatioPhi⁻¹ * canI1TanW := by positivity
    dsimp [canI1TanU]
    rw [lt_div_iff₀ hden_pos]
    have hmul_hi : goldenRatioPhi⁻¹ * canI1TanW < (619 / 1000) * (33 / 100) :=
      mul_lt_mul'' hpinv_hi htW_hi (by positivity) htW_pos.le
    have hprod_bound : (canI1TanW / 2) * (1 + goldenRatioPhi⁻¹ * canI1TanW) <
        (33 / 200) * (1 + (619 / 1000) * (33 / 100)) :=
      mul_lt_mul'' (by linarith) (by linarith) (by positivity) hden_pos.le
    linarith
  have hprod_UW : canI1R1 * canI1R2 * Real.cos canI1Alpha = 1 - canI1TanU * canI1TanW := by
    have hadd : canI1Alpha = (canI1Alpha - Real.pi / 10) + Real.pi / 10 := by ring
    conv_lhs => rw [hadd, Real.cos_add]
    rw [hR1_sec, hR2_sec, htU_tan, htW_tan, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    set c1 := Real.cos (canI1Alpha - Real.pi / 10)
    set s1 := Real.sin (canI1Alpha - Real.pi / 10)
    set c2 := Real.cos (Real.pi / 10)
    set s2 := Real.sin (Real.pi / 10)
    calc c1⁻¹ * c2⁻¹ * (c1 * c2 - s1 * s2)
        = (c1 * c1⁻¹) * (c2 * c2⁻¹) - (s1 / c1) * (s2 / c2) := by
            simp only [div_eq_mul_inv]; ring
      _ = 1 - s1 / c1 * (s2 / c2) := by
            rw [mul_inv_cancel₀ hc_sub_pos.ne', mul_inv_cancel₀ hc10_pos.ne', one_mul]
  have hprod_WW : canI1R2 ^ 2 * Real.cos (Real.pi / 5) = 1 - canI1TanW ^ 2 := by
    have hdbl : Real.cos (Real.pi / 5) =
        Real.cos (Real.pi / 10) ^ 2 - Real.sin (Real.pi / 10) ^ 2 := by
      rw [show Real.pi / 5 = 2 * (Real.pi / 10) by ring, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (Real.pi / 10)]
    rw [hR2_sec, hdbl, htW_tan, Real.tan_eq_sin_div_cos]
    field_simp [hc10_pos.ne']
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have harc_form : Real.arccos (goldenRatioPhi / Real.sqrt 3) =
      Real.arccos ((1 + Real.sqrt 5) / (2 * Real.sqrt 3)) := by
    congr 1; dsimp [goldenRatioPhi]; ring
  have harc_lt_pi8 : Real.arccos (goldenRatioPhi / Real.sqrt 3) < Real.pi / 8 := by
    have hphi3_pos : 0 < goldenRatioPhi / Real.sqrt 3 := div_pos hphi_pos hsq3_pos
    have hphi3_lt1 : goldenRatioPhi / Real.sqrt 3 < 1 := by
      rw [div_lt_one hsq3_pos]
      exact (sq_lt_sq₀ hphi_pos.le hsq3_pos.le).mp
        (by rw [hphi_sq, hsq3_sq]; dsimp [goldenRatioPhi]; linarith)
    have hc8_pos : 0 < Real.cos (Real.pi / 8) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hc8_sq : Real.cos (Real.pi / 8) ^ 2 = (2 + Real.sqrt 2) / 4 := by
      have hdbl : Real.cos (Real.pi / 4) = 2 * Real.cos (Real.pi / 8) ^ 2 - 1 := by
        rw [show Real.pi / 4 = 2 * (Real.pi / 8) by ring, Real.cos_two_mul]
      rw [Real.cos_pi_div_four] at hdbl; linarith
    have h18_lt_20 : 3 * Real.sqrt 2 < 2 * Real.sqrt 5 :=
      (sq_lt_sq₀ (by positivity) (by positivity)).mp
        (by rw [mul_pow, mul_pow, hsq2_sq, hsq5_sq]; norm_num)
    have hc8_lt_phi3 : Real.cos (Real.pi / 8) < goldenRatioPhi / Real.sqrt 3 :=
      (sq_lt_sq₀ hc8_pos.le hphi3_pos.le).mp
        (by rw [hc8_sq, div_pow, hsq3_sq, hphi_sq]; dsimp [goldenRatioPhi]; linarith)
    rw [← Real.arccos_cos (by positivity : 0 ≤ Real.pi / 8) (by linarith [Real.pi_pos])]
    exact Real.strictAntiOn_arccos
      ⟨by linarith [Real.neg_one_le_cos (Real.pi / 8)], Real.cos_le_one _⟩
      ⟨by linarith, hphi3_lt1.le⟩ hc8_lt_phi3
  exact ⟨⟨hphi_gt1, hphi_sq, hphi_inv⟩, hcos_2a, hcosa_eq, hsina_eq, htana_eq,
    hcos_pi5, hc10_eq, hs10_eq, hpi10_lt_a, ha_lt_pi5, hR2_sec, htW_tan, hR2_one_tW,
    hR1_sec, hR1_rat, htU_tan, hR1_one_tU, htU_sqrt, h1_lt_R1, hR1_lt_R2,
    htU_pos, htU_lt_tW, htW_div2_lt_tU, hprod_UW, hprod_WW, harc_form, harc_lt_pi8⟩

/-! ### 3. Universal Orthogonal Edge-Foot & Sphere-Tangency Helpers -/

/-- Orthogonal projection foot of `0 : Euc d` onto the affine line through `u` and `v`. -/
noncomputable def edgeFoot {d : ℕ} (u v : Euc d) : Euc d :=
  if u = v then u else u - (⟪u, v - u⟫ / ‖v - u‖ ^ 2) • (v - u)

-- tier: T1
/-- Symmetry, oddness under central inversion, affine-line membership, and orthogonality of
`edgeFoot`. -/
theorem edgeFoot_props {d : ℕ} (u v : Euc d) :
    edgeFoot u v = edgeFoot v u ∧
    edgeFoot (-u) (-v) = -edgeFoot u v ∧
    (u ≠ v →
      edgeFoot u v ∈ affineSpan ℝ ({u, v} : Set (Euc d)) ∧
      ⟪edgeFoot u v, v - u⟫ = 0) := by
  refine ⟨?_, ?_, fun hne ↦ ?_⟩
  · by_cases huv : u = v
    · subst huv; rfl
    · have hvu : v ≠ u := Ne.symm huv
      simp only [edgeFoot, huv, hvu, ↓reduceIte]
      have hsub_neg : u - v = -(v - u) := (neg_sub v u).symm
      have hn_eq : ‖u - v‖ ^ 2 = ‖v - u‖ ^ 2 := by rw [norm_sub_rev]
      have hdn_ne : ‖v - u‖ ^ 2 ≠ 0 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hvu)) |>.ne'
      rw [hn_eq, hsub_neg, inner_neg_right, smul_neg, sub_neg_eq_add]
      have hscal : 1 + (-⟪v, v - u⟫ / ‖v - u‖ ^ 2) = -⟪u, v - u⟫ / ‖v - u‖ ^ 2 := by
        have hin : ‖v - u‖ ^ 2 + -⟪v, v - u⟫ = -⟪u, v - u⟫ := by
          have h1 : ⟪v, v - u⟫ - ⟪u, v - u⟫ = ‖v - u‖ ^ 2 := by
            rw [← inner_sub_left, real_inner_self_eq_norm_sq]
          linarith
        calc 1 + (-⟪v, v - u⟫ / ‖v - u‖ ^ 2)
            = (‖v - u‖ ^ 2 + -⟪v, v - u⟫) / ‖v - u‖ ^ 2 := by rw [add_div, div_self hdn_ne]
          _ = -⟪u, v - u⟫ / ‖v - u‖ ^ 2 := by rw [hin]
      calc u - (⟪u, v - u⟫ / ‖v - u‖ ^ 2) • (v - u)
          = u + (-⟪u, v - u⟫ / ‖v - u‖ ^ 2) • (v - u) := by
              rw [neg_div, neg_smul, sub_eq_add_neg]
        _ = u + (1 + (-⟪v, v - u⟫ / ‖v - u‖ ^ 2)) • (v - u) := by rw [hscal]
        _ = v + (-⟪v, v - u⟫ / ‖v - u‖ ^ 2) • (v - u) := by
              rw [add_smul, one_smul]; abel
  · by_cases huv : u = v
    · subst huv; simp [edgeFoot]
    · have hneg : -u ≠ -v := fun h ↦ huv (neg_inj.mp h)
      simp only [edgeFoot, huv, hneg, ↓reduceIte]
      have hd : -v - -u = -(v - u) := by abel
      have hn : ‖-(v - u)‖ ^ 2 = ‖v - u‖ ^ 2 := by rw [norm_neg]
      rw [hd, hn, inner_neg_left, inner_neg_right, neg_neg, smul_neg]
      abel
  · simp only [edgeFoot, hne, ↓reduceIte]
    set t : ℝ := -⟪u, v - u⟫ / ‖v - u‖ ^ 2
    have hline : u - (⟪u, v - u⟫ / ‖v - u‖ ^ 2) • (v - u) = AffineMap.lineMap u v t := by
      simp only [AffineMap.lineMap_apply_module, t, neg_div, neg_smul]
      rw [smul_sub, sub_smul, one_smul, neg_smul]
      abel
    refine ⟨hline ▸ AffineMap.lineMap_mem t
      (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp)), ?_⟩
    have hdn_pos : 0 < ‖v - u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm))
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hdn_pos.ne', sub_self]

-- tier: T1
/-- Universal sphere-tangency evaluation of `edgeFoot u v`: whenever `‖u‖² = r²(1 + a²)`,
`‖v‖² = r²(1 + b²)`, and `⟪u, v⟫ = r²(1 - a b)` with `r, a, b > 0`, the edge length equals
`r(a + b)` and `edgeFoot u v = (b / (a + b)) • u + (a / (a + b)) • v ∈ openSegment ℝ u v` lies on
`Metric.sphere 0 r` with `⟪edgeFoot u v, u⟫ = ⟪edgeFoot u v, v⟫ = r²`. -/
theorem edgeFoot_of_tangent_norms {d : ℕ} {u v : Euc d} {r a b : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hb : 0 < b)
    (hu : ‖u‖ ^ 2 = r ^ 2 * (1 + a ^ 2))
    (hv : ‖v‖ ^ 2 = r ^ 2 * (1 + b ^ 2))
    (huv : ⟪u, v⟫ = r ^ 2 * (1 - a * b)) :
    ‖v - u‖ = r * (a + b) ∧
    edgeFoot u v = (b / (a + b)) • u + (a / (a + b)) • v ∧
    edgeFoot u v ∈ openSegment ℝ u v ∧
    ‖edgeFoot u v‖ = r ∧
    ⟪edgeFoot u v, u⟫ = r ^ 2 ∧
    ⟪edgeFoot u v, v⟫ = r ^ 2 := by
  have hab_pos : 0 < a + b := add_pos ha hb
  have hrab_pos : 0 < r * (a + b) := mul_pos hr hab_pos
  have hdiff_sq : ‖v - u‖ ^ 2 = (r * (a + b)) ^ 2 := by
    have hns := norm_sub_sq_real v u
    rw [real_inner_comm u v] at hns
    rw [hns, hu, hv, huv]
    ring
  have hdiff_norm : ‖v - u‖ = r * (a + b) :=
    (sq_eq_sq₀ (norm_nonneg _) hrab_pos.le).mp hdiff_sq
  have hne : u ≠ v := fun h ↦ by
    rw [h, sub_self, norm_zero] at hdiff_norm
    exact hrab_pos.ne' hdiff_norm.symm
  have hin_u_diff : ⟪u, v - u⟫ = -(r ^ 2 * a * (a + b)) := by
    rw [inner_sub_right, huv, real_inner_self_eq_norm_sq, hu]
    ring
  have hcoeff : ⟪u, v - u⟫ / ‖v - u‖ ^ 2 = -(a / (a + b)) := by
    rw [hin_u_diff, hdiff_sq]
    field_simp [hr.ne', hab_pos.ne']
  have hfoot_eq : edgeFoot u v = (b / (a + b)) • u + (a / (a + b)) • v := by
    simp only [edgeFoot, hne, ↓reduceIte, hcoeff]
    rw [neg_smul, sub_neg_eq_add, smul_sub]
    have hsum1 : 1 - a / (a + b) = b / (a + b) := by field_simp [hab_pos.ne']; ring
    calc u + ((a / (a + b)) • v - (a / (a + b)) • u)
        = ((1 : ℝ) - a / (a + b)) • u + (a / (a + b)) • v := by rw [sub_smul, one_smul]; abel
      _ = (b / (a + b)) • u + (a / (a + b)) • v := by rw [hsum1]
  have hmem_open : edgeFoot u v ∈ openSegment ℝ u v := by
    rw [hfoot_eq]
    refine ⟨b / (a + b), a / (a + b), div_pos hb hab_pos, div_pos ha hab_pos, ?_, rfl⟩
    field_simp [hab_pos.ne']; ring
  have hin_fu : ⟪edgeFoot u v, u⟫ = r ^ 2 := by
    rw [hfoot_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, real_inner_comm u v, hu, huv]
    field_simp [hab_pos.ne']; ring
  have hin_fv : ⟪edgeFoot u v, v⟫ = r ^ 2 := by
    rw [hfoot_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, huv, hv]
    field_simp [hab_pos.ne']; ring
  have hnorm_f : ‖edgeFoot u v‖ = r := by
    have hsq : ‖edgeFoot u v‖ ^ 2 = r ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      conv_lhs => rw [show ⟪edgeFoot u v, edgeFoot u v⟫ =
        ⟪edgeFoot u v, (b / (a + b)) • u + (a / (a + b)) • v⟫ by rw [← hfoot_eq]]
      rw [inner_add_right, inner_smul_right, inner_smul_right, hin_fu, hin_fv]
      field_simp [hab_pos.ne']; ring
    exact (sq_eq_sq₀ (norm_nonneg _) hr.le).mp hsq
  exact ⟨hdiff_norm, hfoot_eq, hmem_open, hnorm_f, hin_fu, hin_fv⟩

/-! ### 4. Construction & Face-Lattice Verification of `canonicalIcosahedronI1` -/

/-- Radial vertex scale on `(icosahedronMesh 1).Vert = Fin 12 ⊕ icosahedronMesh0.EdgeCanon`:
`canI1R1` on the $12$ vertices of $I_0$ and `canI1R2` on the $30$ edge midpoints (`L994`). -/
noncomputable def canI1Rad : (icosahedronMesh 1).Vert → ℝ
  | Sum.inl _ => canI1R1
  | Sum.inr _ => canI1R2

/-- Canonical vertex embedding `canI1Pos : (icosahedronMesh 1).Vert → Euc 3` (`R₁ U ∪ R₂ W`,
`L994`). -/
noncomputable def canI1Pos (v : (icosahedronMesh 1).Vert) : Euc 3 :=
  canI1Rad v • (icosahedronMesh 1).pos v

/-- Antipodal vertex involution on `Fin 12` for `rawIcoVert0` (`icoPos0 (antipodalIco0 v) =
-icoPos0 v`). -/
def antipodalIco0 (v : Fin 12) : Fin 12 :=
  match v.1 with
  | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0
  | 4 => 7 | 5 => 6 | 6 => 5 | 7 => 4
  | 8 => 11 | 9 => 10 | 10 => 9 | _ => 8

-- tier: T1
/-- Canonical representative round-trip on `icosahedronMesh0.EdgeCanon`. -/
theorem icoMesh0_toEdgeCanon_coe (e : icosahedronMesh0.EdgeCanon) :
    icosahedronMesh0.toEdgeCanon e.1 = e := by
  simp [SphericalTriMesh.toEdgeCanon, e.2]

-- tier: T1
/-- In any `SphericalTriMesh`, for every `u ≠ v` there exists a triangle containing `v` and
avoiding `u` (since `deg(v) ≥ 5` while at most `2` triangles contain both `u` and `v`). -/
theorem SphericalTriMesh.exists_tri_avoid (M : SphericalTriMesh) {v u : M.Vert} (huv : u ≠ v) :
    ∃ (t : M.Tri) (i : Fin 3), M.triVert t i = v ∧ ∀ j : Fin 3, M.triVert t j ≠ u := by
  by_contra hall_hit
  push Not at hall_hit
  set F_v := Finset.univ.filter (fun p : M.Tri × Fin 3 ↦ M.triVert p.1 p.2 = v)
  have hcard5 : 5 ≤ F_v.card := M.vert_deg_ge_five v
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 5) hcard5)
  have hp₀_v : M.triVert p₀.1 p₀.2 = v := (Finset.mem_filter.mp hp₀).2
  obtain ⟨j₀, hj₀_u⟩ := hall_hit p₀.1 p₀.2 hp₀_v
  have hj₀_ne : j₀ ≠ p₀.2 := fun h ↦ huv (hj₀_u.symm.trans (h ▸ hp₀_v))
  obtain ⟨s₀, hor_s₀⟩ : ∃ s₀ : Fin 3,
      (p₀.2 = nextFin3 s₀ ∧ j₀ = prevFin3 s₀) ∨ (p₀.2 = prevFin3 s₀ ∧ j₀ = nextFin3 s₀) :=
    (by decide : ∀ x y : Fin 3, x ≠ y → ∃ s₀ : Fin 3,
      (x = nextFin3 s₀ ∧ y = prevFin3 s₀) ∨ (x = prevFin3 s₀ ∧ y = nextFin3 s₀))
      p₀.2 j₀ hj₀_ne.symm
  let t₁ := p₀.1
  let t₂ := (M.twin (t₁, s₀)).1
  have htri_in_pair : ∀ p ∈ F_v, p.1 = t₁ ∨ p.1 = t₂ := by
    intro p hp
    have hp_v : M.triVert p.1 p.2 = v := (Finset.mem_filter.mp hp).2
    obtain ⟨j, hj_u⟩ := hall_hit p.1 p.2 hp_v
    have hjp_ne : j ≠ p.2 := fun h ↦ huv (hj_u.symm.trans (h ▸ hp_v))
    obtain ⟨s', hor_s'⟩ : ∃ s' : Fin 3,
        (p.2 = nextFin3 s' ∧ j = prevFin3 s') ∨ (p.2 = prevFin3 s' ∧ j = nextFin3 s') :=
      (by decide : ∀ x y : Fin 3, x ≠ y → ∃ s' : Fin 3,
        (x = nextFin3 s' ∧ y = prevFin3 s') ∨ (x = prevFin3 s' ∧ y = nextFin3 s'))
        p.2 j hjp_ne.symm
    rcases hor_s₀ with ⟨hn₀, hp₀'⟩ | ⟨hp₀', hn₀⟩ <;>
      rcases hor_s' with ⟨hn', hp'⟩ | ⟨hp', hn'⟩
    · exact Or.inl (Prod.mk.inj (M.edge_unique (p.1, s') (t₁, s₀)
        ((hn' ▸ hp_v).trans (hn₀ ▸ hp₀_v).symm) ((hp' ▸ hj_u).trans (hp₀' ▸ hj₀_u).symm))).1
    · refine Or.inr (Prod.mk.inj (M.edge_unique (p.1, s') (M.twin (t₁, s₀)) ?_ ?_)).1
      · rw [M.twin_src]; exact (hn' ▸ hj_u).trans (hp₀' ▸ hj₀_u).symm
      · rw [M.twin_dst]; exact (hp' ▸ hp_v).trans (hn₀ ▸ hp₀_v).symm
    · refine Or.inr (Prod.mk.inj (M.edge_unique (p.1, s') (M.twin (t₁, s₀)) ?_ ?_)).1
      · rw [M.twin_src]; exact (hn' ▸ hp_v).trans (hp₀' ▸ hp₀_v).symm
      · rw [M.twin_dst]; exact (hp' ▸ hj_u).trans (hn₀ ▸ hj₀_u).symm
    · exact Or.inl (Prod.mk.inj (M.edge_unique (p.1, s') (t₁, s₀)
        ((hn' ▸ hj_u).trans (hn₀ ▸ hj₀_u).symm) ((hp' ▸ hp_v).trans (hp₀' ▸ hp₀_v).symm))).1
  have hfst_inj : Set.InjOn Prod.fst (F_v : Set (M.Tri × Fin 3)) := by
    intro p₁ hp₁ p₂ hp₂ hfst
    have hv₁ := (Finset.mem_filter.mp hp₁).2
    have hv₂ := (Finset.mem_filter.mp hp₂).2
    cases p₁; cases p₂; dsimp at hfst hv₁ hv₂; subst hfst
    exact Prod.ext rfl (M.basic_props.1 _ (hv₁.trans hv₂.symm))
  have hsub2 : F_v.image Prod.fst ⊆ ({t₁, t₂} : Finset M.Tri) := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    rcases htri_in_pair p hp with h1 | h2
    · simp [h1]
    · simp [h2]
  have hcard_le2 : F_v.card ≤ 2 := by
    rw [← Finset.card_image_of_injOn hfst_inj]
    exact (Finset.card_le_card hsub2).trans (Finset.card_insert_le t₁ {t₂})
  omega

/-- Exact $\mathbb{Z}[\varphi]$ properties on `icosahedronMesh0` needed for central symmetry and
outer dihedral convexity of `canI1Pos`. -/
theorem icoPos0_canI1_aux :
    (∀ v : Fin 12, icoPos0 (antipodalIco0 v) = -icoPos0 v) ∧
    (∀ u v : Fin 12, u ≠ v → ⟪icoPos0 u, icoPos0 v⟫ ≤ (Real.sqrt 5)⁻¹) ∧
    (∀ (τ : Fin 20) (i j : Fin 3), i ≠ j →
      ‖icoPos0 (rawIcoTri0 τ i) + icoPos0 (rawIcoTri0 τ j)‖ = 2 * Real.cos canI1Alpha) ∧
    (∀ (τ : Fin 20) (c : Fin 3) (b : Fin 12),
      zphiDot3 (rawIcoVert0 (rawIcoTri0 τ c)) (rawIcoVert0 b) = (0, 1) →
      b ≠ rawIcoTri0 τ (nextFin3 c) → b ≠ rawIcoTri0 τ (prevFin3 c) →
      ⟪icoPos0 (rawIcoTri0 τ (nextFin3 c)) + icoPos0 (rawIcoTri0 τ (prevFin3 c)), icoPos0 b⟫ ≤
        0) ∧
    (∀ v : (icosahedronMesh 1).Vert, ∃ v' : (icosahedronMesh 1).Vert,
      canI1Pos v' = -canI1Pos v) := by
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnorm21_pos : 0 < zphiEval (2, 1) := by dsimp [zphiEval]; linarith
  let rawEuc : (Fin 3 → ZPhi) → Euc 3 := fun u ↦
    WithLp.toLp 2 ![zphiEval (u 0), zphiEval (u 1), zphiEval (u 2)]
  have hadd : ∀ x y : ZPhi, zphiEval (zphiAdd x y) = zphiEval x + zphiEval y := fun x y ↦ by
    dsimp [zphiEval, zphiAdd]; push_cast; ring
  have hmul : ∀ x y : ZPhi, zphiEval (zphiMul x y) = zphiEval x * zphiEval y := fun x y ↦ by
    dsimp [zphiEval, zphiMul]; push_cast
    ring_nf; rw [hsq5_sq]; ring
  have hdot : ∀ u v : Fin 3 → ZPhi, ⟪rawEuc u, rawEuc v⟫ = zphiEval (zphiDot3 u v) := fun u v ↦ by
    simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, rawEuc,
      zphiDot3, hadd, hmul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hin_eval : ∀ u v : Fin 12,
      ⟪icoPos0 u, icoPos0 v⟫ =
        zphiEval (zphiDot3 (rawIcoVert0 u) (rawIcoVert0 v)) / zphiEval (2, 1) := fun u v ↦ by
    dsimp [icoPos0]
    rw [real_inner_smul_left, inner_smul_right, hdot]
    set c0 := (Real.sqrt (zphiEval (2, 1)))⁻¹
    have hc0_sq : c0 ^ 2 = (zphiEval (2, 1))⁻¹ := by
      dsimp [c0]; rw [inv_pow, Real.sq_sqrt hnorm21_pos.le]
    calc c0 * (c0 * zphiEval _) = c0 ^ 2 * zphiEval _ := by ring
      _ = _ := by rw [hc0_sq, div_eq_inv_mul]
  have hphi_div : zphiEval (0, 1) / zphiEval (2, 1) = (Real.sqrt 5)⁻¹ := by
    have hn_ne : zphiEval (2, 1) ≠ 0 := hnorm21_pos.ne'
    dsimp [zphiEval] at hn_ne ⊢
    push_cast at hn_ne ⊢
    field_simp [hn_ne, hsq5_pos.ne']
    ring_nf; rw [hsq5_sq]; ring
  -- 1. Antipodal property on `Fin 12`:
  have hdec_antip : ∀ (v : Fin 12) (k : Fin 3),
      rawIcoVert0 (antipodalIco0 v) k = zphiSub (0, 0) (rawIcoVert0 v k) := by decide
  have hantip0 : ∀ v : Fin 12, icoPos0 (antipodalIco0 v) = -icoPos0 v := fun v ↦ by
    ext k
    fin_cases k <;> (simp [icoPos0, hdec_antip, zphiSub, zphiEval]; ring)
  -- 2. Off-diagonal inner product `≤ (√5)⁻¹`:
  have hdec_off : ∀ u v : Fin 12, u ≠ v →
      zphiDot3 (rawIcoVert0 u) (rawIcoVert0 v) = (0, 1) ∨
      zphiDot3 (rawIcoVert0 u) (rawIcoVert0 v) = (0, -1) ∨
      zphiDot3 (rawIcoVert0 u) (rawIcoVert0 v) = (-2, -1) := by decide
  have hoff_le : ∀ u v : Fin 12, u ≠ v → ⟪icoPos0 u, icoPos0 v⟫ ≤ (Real.sqrt 5)⁻¹ :=
    fun u v huv ↦ by
      rw [hin_eval u v, ← hphi_div]
      refine div_le_div_of_nonneg_right ?_ hnorm21_pos.le
      rcases hdec_off u v huv with h | h | h <;> rw [h] <;> (dsimp [zphiEval]; linarith)
  -- 3. Sum norm `‖u_i + u_j‖ = 2 cos α` on edges of `I_0`:
  have hsum_norm : ∀ (τ : Fin 20) (i j : Fin 3), i ≠ j →
      ‖icoPos0 (rawIcoTri0 τ i) + icoPos0 (rawIcoTri0 τ j)‖ = 2 * Real.cos canI1Alpha :=
    fun τ i j hij ↦ by
      have hcosa := canI1_trig_and_radical_props.2.2.1
      have hcosa_pos : 0 < 2 * Real.cos canI1Alpha := by rw [hcosa]; positivity
      have hcosa_sq : (2 * Real.cos canI1Alpha) ^ 2 = 2 * (1 + (Real.sqrt 5)⁻¹) := by
        rw [hcosa, mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [hsq5_pos.ne']
        nlinarith [hsq5_sq]
      apply (sq_eq_sq₀ (norm_nonneg _) hcosa_pos.le).mp
      rw [norm_add_sq_real, icoPos0_verified_props.1 _, icoPos0_verified_props.1 _,
        icoPos0_verified_props.2.2.2.1 τ i j hij, hcosa_sq]
      ring
  -- 4. Pentagon non-K4 inequality on `I_0`:
  have hdec_pent : ∀ (τ : Fin 20) (c : Fin 3) (b : Fin 12),
      zphiDot3 (rawIcoVert0 (rawIcoTri0 τ c)) (rawIcoVert0 b) = (0, 1) →
      b ≠ rawIcoTri0 τ (nextFin3 c) → b ≠ rawIcoTri0 τ (prevFin3 c) →
      (zphiAdd (zphiDot3 (rawIcoVert0 (rawIcoTri0 τ (nextFin3 c))) (rawIcoVert0 b))
        (zphiDot3 (rawIcoVert0 (rawIcoTri0 τ (prevFin3 c))) (rawIcoVert0 b))).1 ≤ 0 ∧
      (zphiAdd (zphiDot3 (rawIcoVert0 (rawIcoTri0 τ (nextFin3 c))) (rawIcoVert0 b))
        (zphiDot3 (rawIcoVert0 (rawIcoTri0 τ (prevFin3 c))) (rawIcoVert0 b))).2 ≤ 0 := by
    decide
  have hpent : ∀ (τ : Fin 20) (c : Fin 3) (b : Fin 12),
      zphiDot3 (rawIcoVert0 (rawIcoTri0 τ c)) (rawIcoVert0 b) = (0, 1) →
      b ≠ rawIcoTri0 τ (nextFin3 c) → b ≠ rawIcoTri0 τ (prevFin3 c) →
      ⟪icoPos0 (rawIcoTri0 τ (nextFin3 c)) + icoPos0 (rawIcoTri0 τ (prevFin3 c)), icoPos0 b⟫ ≤
        0 := by
    intro τ c b hcb hbn hbp
    rw [inner_add_left, hin_eval, hin_eval, ← add_div, ← hadd]
    set zp := zphiAdd (zphiDot3 (rawIcoVert0 (rawIcoTri0 τ (nextFin3 c))) (rawIcoVert0 b))
      (zphiDot3 (rawIcoVert0 (rawIcoTri0 τ (prevFin3 c))) (rawIcoVert0 b))
    obtain ⟨h1, h2⟩ := hdec_pent τ c b hcb hbn hbp
    refine div_nonpos_of_nonpos_of_nonneg ?_ hnorm21_pos.le
    dsimp [zphiEval]
    have h1r : (zp.1 : ℝ) ≤ 0 := by exact_mod_cast h1
    have h2r : (zp.2 : ℝ) ≤ 0 := by exact_mod_cast h2
    nlinarith [hsq5_pos]
  -- 5. Antipodal closure of `canI1Pos`:
  have hdec_antip_edge : ∀ s : Fin 20 × Fin 3, ∃ s' : Fin 20 × Fin 3,
      rawIcoTri0 s'.1 (prevFin3 s'.2) = antipodalIco0 (rawIcoTri0 s.1 (nextFin3 s.2)) ∧
      rawIcoTri0 s'.1 (nextFin3 s'.2) = antipodalIco0 (rawIcoTri0 s.1 (prevFin3 s.2)) := by
    decide
  have hantip1 : ∀ v : (icosahedronMesh 1).Vert, ∃ v' : (icosahedronMesh 1).Vert,
      canI1Pos v' = -canI1Pos v := by
    rintro (i | e)
    · refine ⟨Sum.inl (antipodalIco0 i), ?_⟩
      change canI1R1 • icoPos0 (antipodalIco0 i) = -(canI1R1 • icoPos0 i)
      rw [hantip0 i, smul_neg]
    · obtain ⟨s', hs'1, hs'2⟩ := hdec_antip_edge e.1
      refine ⟨Sum.inr (icosahedronMesh0.toEdgeCanon s'), ?_⟩
      have hsub_s' := icosahedronMesh0.subdivide_canon_and_pos.2.2.2.1 s'
      change canI1R2 • icosahedronMesh0.subPos (Sum.inr (icosahedronMesh0.toEdgeCanon s')) =
        -(canI1R2 • icosahedronMesh0.subPos (Sum.inr e))
      rw [hsub_s']
      dsimp [icosahedronMesh0, SphericalTriMesh.subPos, SphericalTriMesh.unitMidpoint]
      rw [hs'1, hs'2, hantip0, hantip0,
        show -icoPos0 (rawIcoTri0 e.1.1 (prevFin3 e.1.2)) +
          -icoPos0 (rawIcoTri0 e.1.1 (nextFin3 e.1.2)) =
          -(icoPos0 (rawIcoTri0 e.1.1 (nextFin3 e.1.2)) +
            icoPos0 (rawIcoTri0 e.1.1 (prevFin3 e.1.2))) by abel,
        norm_neg, smul_neg, smul_neg]
  exact ⟨hantip0, hoff_le, hsum_norm, hpent, hantip1⟩

/-- **Exact Closed-Form Canonical Realization $P_{\mathrm{can}}(I_1)$ (`canonicalIcosahedronI1`,
`AlexandrovSpectralPolytopes-2026.tex` L994)**:
$\operatorname{conv}(R_1 U \cup R_2 W) \subset \mathbb{R}^3$. -/
noncomputable def canonicalIcosahedronI1 : ConvexPolytope 3 := by
  let M := icosahedronMesh 1
  let pts : Finset (Euc 3) := Finset.univ.image canI1Pos
  have hpts_eq : (pts : Set (Euc 3)) = Set.range canI1Pos := by
    change ((Finset.univ.image canI1Pos : Finset (Euc 3)) : Set (Euc 3)) = Set.range canI1Pos
    simp
  have h1_lt_R1 : 1 < canI1R1 := canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR1_lt_R2 : canI1R1 < canI1R2 :=
    canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrad_gt1 : ∀ v : M.Vert, 1 < canI1Rad v := by
    rintro (i | e)
    · exact h1_lt_R1
    · exact lt_trans h1_lt_R1 hR1_lt_R2
  -- `0 ∈ convexHull ℝ (Set.range canI1Pos)` via antipodal pair `Sum.inl 0` and `Sum.inl 3`:
  have h0_mem : (0 : Euc 3) ∈ convexHull ℝ (Set.range canI1Pos) := by
    let v_p : M.Vert := Sum.inl (0 : Fin 12)
    let v_m : M.Vert := Sum.inl (3 : Fin 12)
    have hneg : canI1Pos v_m = -canI1Pos v_p := by
      dsimp [canI1Pos, canI1Rad, v_p, v_m, M, icosahedronMesh, SphericalTriMesh.subdivide,
        SphericalTriMesh.subPos, icosahedronMesh0]
      rw [icoPos0_verified_props.2.2.1, smul_neg]
    have hmid : (1 / 2 : ℝ) • canI1Pos v_p + (1 / 2 : ℝ) • canI1Pos v_m = 0 := by
      rw [hneg, smul_neg, add_neg_cancel]
    rw [← hmid]
    exact convex_convexHull ℝ (Set.range canI1Pos)
      (subset_convexHull ℝ (Set.range canI1Pos) ⟨v_p, rfl⟩)
      (subset_convexHull ℝ (Set.range canI1Pos) ⟨v_m, rfl⟩)
      (by norm_num) (by norm_num) (by norm_num)
  -- Since `1 < canI1Rad v`, `(geodesicIcosahedron 1).carrier ⊆ convexHull ℝ (Set.range canI1Pos)`:
  have hgeo_sub : (geodesicIcosahedron 1).carrier ⊆ convexHull ℝ (pts : Set (Euc 3)) := by
    rw [hpts_eq, (geodesicIcosahedron 1).carrier_eq_convexHull]
    have hgeo_pts : ((geodesicIcosahedron 1).pts : Set (Euc 3)) = Set.range M.pos := by
      change ((Finset.univ.image M.pos : Finset (Euc 3)) : Set (Euc 3)) = Set.range M.pos
      simp
    rw [hgeo_pts]
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨v, rfl⟩
    have hr_gt1 := hrad_gt1 v
    have hr_pos : 0 < canI1Rad v := lt_trans zero_lt_one hr_gt1
    have hinv_lt1 : (canI1Rad v)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr_gt1
    have hcomb : M.pos v =
        (1 - (canI1Rad v)⁻¹) • (0 : Euc 3) + (canI1Rad v)⁻¹ • canI1Pos v := by
      dsimp [canI1Pos]
      rw [smul_zero, zero_add, inv_smul_smul₀ hr_pos.ne']
    rw [hcomb]
    exact convex_convexHull ℝ _ h0_mem (subset_convexHull ℝ _ ⟨v, rfl⟩)
      (sub_nonneg.mpr hinv_lt1.le) (inv_nonneg.mpr hr_pos.le) (by ring)
  exact
    { carrier := convexHull ℝ (pts : Set (Euc 3))
      pts := pts
      carrier_eq_convexHull := rfl
      interior_nonempty := ⟨0, interior_mono hgeo_sub (geodesicIcosahedron_structure 1).2.1⟩ }

/-- Outward affine face-normal vector `w_t` of triangle `t : (icosahedronMesh 1).Tri` for
`canI1Pos` (`⟪w_t, canI1Pos (triVert t i)⟫ = 1`). -/
noncomputable def canI1TriNormal (t : (icosahedronMesh 1).Tri) : Euc 3 :=
  let M := icosahedronMesh 1
  faceNormalVec3 (canI1Pos (M.triVert t 0)) (canI1Pos (M.triVert t 1)) (canI1Pos (M.triVert t 2))

/-- Sublinear support gauge `canI1Gauge x := max_{t} ⟪canI1TriNormal t, x⟫` on `Euc 3`. -/
noncomputable def canI1Gauge (x : Euc 3) : ℝ :=
  (Finset.univ : Finset (icosahedronMesh 1).Tri).sup' Finset.univ_nonempty
    (fun t ↦ ⟪canI1TriNormal t, x⟫)

/-- Incidence and uniqueness of `canI1TriNormal` together with midpoint expansion and inverse
radius bounds (`R₁⁻¹ > cos α * R₂⁻¹`, `R₂⁻¹ > cos α * R₁⁻¹`). -/
private theorem canI1TriNormal_on_and_unique :
    let M := icosahedronMesh 1
    (∀ (t : M.Tri) (i : Fin 3), ⟪canI1TriNormal t, canI1Pos (M.triVert t i)⟫ = 1) ∧
    (∀ (t : M.Tri) (n : Euc 3),
      (∀ i : Fin 3, ⟪n, canI1Pos (M.triVert t i)⟫ = 1) → canI1TriNormal t = n) ∧
    Real.cos canI1Alpha * canI1R2⁻¹ < canI1R1⁻¹ ∧
    Real.cos canI1Alpha * canI1R1⁻¹ < canI1R2⁻¹ ∧
    (∀ s : Fin 20 × Fin 3,
      M.pos (Sum.inr (icosahedronMesh0.toEdgeCanon s)) =
        (2 * Real.cos canI1Alpha)⁻¹ •
          (icoPos0 (rawIcoTri0 s.1 (nextFin3 s.2)) + icoPos0 (rawIcoTri0 s.1 (prevFin3 s.2)))) := by
  set M := icosahedronMesh 1
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsina_eq := canI1_trig_and_radical_props.2.2.2.1
  have hpi10_lt_a := canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.1
  have ha_lt_pi5 := canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.1
  have hR2_sec := canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.1
  have hR1_sec := canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h1_lt_R1 := canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR1_lt_R2 := canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR1_pos : 0 < canI1R1 := lt_trans zero_lt_one h1_lt_R1
  have hR2_pos : 0 < canI1R2 := lt_trans hR1_pos hR1_lt_R2
  have hsq5_lt3 : Real.sqrt 5 < 3 :=
    (sq_lt_sq₀ hsq5_pos.le (by norm_num)).mp (by rw [hsq5_sq]; norm_num)
  have hsina_pos : 0 < Real.sin canI1Alpha := by
    rw [hsina_eq]; exact Real.sqrt_pos.mpr (by linarith)
  have hrad_pos : ∀ v : M.Vert, 0 < canI1Rad v := by
    rintro (i | e)
    · exact hR1_pos
    · exact hR2_pos
  have hcr_smul : ∀ (a b : ℝ) (u v : Euc 3), cross3 (a • u) (b • v) = (a * b) • cross3 u v :=
    fun a b u v ↦ by ext k; fin_cases k <;> simp [cross3] <;> ring
  have hdet_pos : ∀ t : M.Tri,
      0 < ⟪cross3 (canI1Pos (M.triVert t 0)) (canI1Pos (M.triVert t 1)),
        canI1Pos (M.triVert t 2)⟫ := fun t ↦ by
    dsimp [canI1Pos]
    rw [hcr_smul, real_inner_smul_left, inner_smul_right]
    exact mul_pos (mul_pos (hrad_pos _) (hrad_pos _))
      (mul_pos (hrad_pos _) (M.basic_props.2.1 t 2))
  have hin_on_tri : ∀ (t : M.Tri) (i : Fin 3),
      ⟪canI1TriNormal t, canI1Pos (M.triVert t i)⟫ = 1 := fun t i ↦ by
    obtain ⟨_, hw0, hw1, hw2, _, _⟩ :=
      (cross3_cramer_and_wallJump (canI1Pos (M.triVert t 0)) (canI1Pos (M.triVert t 1))
        (canI1Pos (M.triVert t 2)) 0).2.2.2.2.2 (hdet_pos t).ne'
    fin_cases i
    · exact hw0
    · exact hw1
    · exact hw2
  have htriNormal_unique : ∀ (t : M.Tri) (n : Euc 3),
      (∀ i : Fin 3, ⟪n, canI1Pos (M.triVert t i)⟫ = 1) → canI1TriNormal t = n := by
    intro t n hn
    apply ext_inner_right ℝ
    intro z
    obtain ⟨hz_exp, _, _, _, hw_lin, _⟩ :=
      (cross3_cramer_and_wallJump (canI1Pos (M.triVert t 0)) (canI1Pos (M.triVert t 1))
        (canI1Pos (M.triVert t 2)) z).2.2.2.2.2 (hdet_pos t).ne'
    conv_lhs => rw [hz_exp]
    conv_rhs => rw [hz_exp]
    dsimp only [canI1TriNormal]
    rw [hw_lin, inner_add_right, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_right, hn 0, hn 1, hn 2]
    ring
  have hR1_inv_gt : Real.cos canI1Alpha * canI1R2⁻¹ < canI1R1⁻¹ := by
    rw [hR1_sec, hR2_sec, inv_inv, inv_inv, Real.cos_sub]
    have hs10_pos : 0 < Real.sin (Real.pi / 10) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
    nlinarith [mul_pos hsina_pos hs10_pos]
  have hR2_inv_gt : Real.cos canI1Alpha * canI1R1⁻¹ < canI1R2⁻¹ := by
    rw [hR1_sec, hR2_sec, inv_inv, inv_inv]
    have hcosa_pos : 0 < Real.cos canI1Alpha := by
      rw [canI1_trig_and_radical_props.2.2.1]; positivity
    have hc_sub_le1 : Real.cos (canI1Alpha - Real.pi / 10) ≤ 1 := Real.cos_le_one _
    have hcosa_lt_c10 : Real.cos canI1Alpha < Real.cos (Real.pi / 10) :=
      Real.strictAntiOn_cos
        ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos, hpi10_lt_a],
          by linarith [Real.pi_pos, ha_lt_pi5]⟩
        hpi10_lt_a
    nlinarith [hcosa_pos]
  have hsum_norm := icoPos0_canI1_aux.2.2.1
  have hsubPos_s : ∀ s : Fin 20 × Fin 3,
      M.pos (Sum.inr (icosahedronMesh0.toEdgeCanon s)) =
        (2 * Real.cos canI1Alpha)⁻¹ •
          (icoPos0 (rawIcoTri0 s.1 (nextFin3 s.2)) + icoPos0 (rawIcoTri0 s.1 (prevFin3 s.2))) := by
    intro s
    have h1 := icosahedronMesh0.subdivide_canon_and_pos.2.2.2.1 s
    change icosahedronMesh0.subPos (Sum.inr (icosahedronMesh0.toEdgeCanon s)) = _
    rw [h1]
    dsimp [icosahedronMesh0, SphericalTriMesh.unitMidpoint]
    rw [hsum_norm s.1 (nextFin3 s.2) (prevFin3 s.2)
      ((by decide : ∀ x : Fin 3, nextFin3 x ≠ prevFin3 x) s.2)]
  exact ⟨hin_on_tri, htriNormal_unique, hR1_inv_gt, hR2_inv_gt, hsubPos_s⟩

/-- Strict wall inequality `⟪canI1TriNormal (τ, Sum.inl c), canI1Pos v⟫ < 1` on the $60$ corner
triangles (`L1030–1034`). -/
private theorem canI1TriNormal_strict_corner (τ : Fin 20) (c : Fin 3)
    (v : (icosahedronMesh 1).Vert)
    (hv_not : ∀ i : Fin 3, (icosahedronMesh 1).triVert (τ, Sum.inl c) i ≠ v) :
    ⟪canI1TriNormal (τ, Sum.inl c), canI1Pos v⟫ < 1 := by
  let M := icosahedronMesh 1
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  set γ : ℝ := (Real.sqrt 5)⁻¹
  have hγ_pos : 0 < γ := inv_pos.mpr hsq5_pos
  have hγ_sq : γ ^ 2 = 1 / 5 := by dsimp [γ]; rw [inv_pow, hsq5_sq]; ring
  have hγ_lt1 : γ < 1 := inv_lt_one_of_one_lt₀ (by
    have : (1 : ℝ) ^ 2 < Real.sqrt 5 ^ 2 := by rw [hsq5_sq]; norm_num
    nlinarith)
  have hcosa_eq := canI1_trig_and_radical_props.2.2.1
  have h1_lt_R1 := canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR1_lt_R2 := canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR1_pos : 0 < canI1R1 := lt_trans zero_lt_one h1_lt_R1
  have hR2_pos : 0 < canI1R2 := lt_trans hR1_pos hR1_lt_R2
  have hcosa_pos : 0 < Real.cos canI1Alpha := by rw [hcosa_eq]; positivity
  have h2cosa_sq : 2 * Real.cos canI1Alpha ^ 2 = 1 + γ := by
    rw [hcosa_eq, Real.sq_sqrt (by positivity)]
    dsimp [γ]; field_simp [hsq5_pos.ne']; ring_nf; rw [hsq5_sq]; ring
  obtain ⟨_, htriNormal_unique, hR1_inv_gt, hR2_inv_gt, hsubPos_s⟩ := canI1TriNormal_on_and_unique
  obtain ⟨_, hoff_le, _, hpent, _⟩ := icoPos0_canI1_aux
  set ic := rawIcoTri0 τ c
  set inx := rawIcoTri0 τ (nextFin3 c)
  set ipr := rawIcoTri0 τ (prevFin3 c)
  set uc := icoPos0 ic
  set un := icoPos0 inx
  set up := icoPos0 ipr
  have hne_cn : c ≠ nextFin3 c := by fin_cases c <;> decide
  have hne_cp : c ≠ prevFin3 c := by fin_cases c <;> decide
  have hne_np : nextFin3 c ≠ prevFin3 c := by fin_cases c <;> decide
  have hin_ip : inx ≠ ipr := fun h ↦ hne_np (icosahedronMesh0.basic_props.1 τ h)
  have hin_uc_un : ⟪uc, un⟫ = γ := icoPos0_verified_props.2.2.2.1 τ c (nextFin3 c) hne_cn
  have hin_uc_up : ⟪uc, up⟫ = γ := icoPos0_verified_props.2.2.2.1 τ c (prevFin3 c) hne_cp
  have hin_un_up : ⟪un, up⟫ = γ :=
    icoPos0_verified_props.2.2.2.1 τ (nextFin3 c) (prevFin3 c) hne_np
  have hdenB_pos : 0 < 1 + γ - 2 * γ ^ 2 := by rw [hγ_sq]; linarith
  set B : ℝ := (2 * Real.cos canI1Alpha * canI1R2⁻¹ - (1 + γ) * canI1R1⁻¹) /
    (1 + γ - 2 * γ ^ 2)
  set A : ℝ := canI1R1⁻¹ - 2 * γ * B
  have hB_pos : 0 < B := by
    dsimp [B]
    refine div_pos ?_ hdenB_pos
    rw [← h2cosa_sq]
    nlinarith [hR2_inv_gt]
  have hAB_pos : 0 < A - B := by
    have hdB : (1 + γ - 2 * γ ^ 2) * B =
        2 * Real.cos canI1Alpha * canI1R2⁻¹ - (1 + γ) * canI1R1⁻¹ :=
      mul_div_cancel₀ _ hdenB_pos.ne'
    have hmul : (1 + γ - 2 * γ ^ 2) * (A - B) =
        2 * (1 + 2 * γ) * (canI1R1⁻¹ - Real.cos canI1Alpha * canI1R2⁻¹) := by
      dsimp only [A]
      linear_combination -(1 + 2 * γ) * hdB
    have hrhs_pos : 0 < 2 * (1 + 2 * γ) * (canI1R1⁻¹ - Real.cos canI1Alpha * canI1R2⁻¹) := by
      have : 0 < canI1R1⁻¹ - Real.cos canI1Alpha * canI1R2⁻¹ := sub_pos.mpr hR1_inv_gt
      positivity
    nlinarith
  have hA_pos : 0 < A := by linarith
  let n_corn : Euc 3 := A • uc + B • (un + up)
  have hn_eq1_A : A + 2 * γ * B = canI1R1⁻¹ := by dsimp [A]; ring
  have hn_eq1_B : A * (1 + γ) + B * (1 + 3 * γ) = 2 * Real.cos canI1Alpha * canI1R2⁻¹ := by
    dsimp [A, B]
    field_simp [hdenB_pos.ne']; ring
  have hn_corn_on : ∀ i : Fin 3,
      ⟪n_corn, canI1Pos (M.triVert (τ, Sum.inl c) i)⟫ = 1 := fun i ↦ by
    change ⟪n_corn, canI1Pos (icosahedronMesh0.subTriVert (τ, Sum.inl c) i)⟫ = 1
    by_cases hic_i : i = c
    · subst hic_i
      simp only [SphericalTriMesh.subTriVert, ↓reduceIte, canI1Pos, canI1Rad]
      change ⟪A • uc + B • (un + up), canI1R1 • uc⟫ = 1
      rw [inner_smul_right, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_add_left, real_inner_self_eq_norm_sq, icoPos0_verified_props.1 ic, one_pow,
        real_inner_comm uc un, real_inner_comm uc up, hin_uc_un, hin_uc_up]
      calc canI1R1 * (A * 1 + B * (γ + γ)) = canI1R1 * (A + 2 * γ * B) := by ring
        _ = 1 := by rw [hn_eq1_A, mul_inv_cancel₀ hR1_pos.ne']
    · by_cases hin_i : i = nextFin3 c
      · subst hin_i
        simp only [SphericalTriMesh.subTriVert, hic_i, ↓reduceIte, canI1Pos, canI1Rad]
        erw [hsubPos_s (τ, prevFin3 c)]
        have hnp_c : nextFin3 (prevFin3 c) = c ∧ prevFin3 (prevFin3 c) = nextFin3 c := by
          fin_cases c <;> decide
        rw [hnp_c.1, hnp_c.2, smul_smul, inner_smul_right]
        change canI1R2 * (2 * Real.cos canI1Alpha)⁻¹ * ⟪A • uc + B • (un + up), uc + un⟫ = 1
        have hin_val : ⟪A • uc + B • (un + up), uc + un⟫ =
            A * (1 + γ) + B * (1 + 3 * γ) := by
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
            inner_add_right, inner_add_right, inner_add_left, inner_add_left,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
            icoPos0_verified_props.1 ic, icoPos0_verified_props.1 inx, one_pow,
            hin_uc_un, real_inner_comm uc un, hin_uc_un,
            real_inner_comm uc up, hin_uc_up, real_inner_comm un up, hin_un_up]
          ring
        rw [hin_val, hn_eq1_B]
        field_simp [hR2_pos.ne', hcosa_pos.ne']
      · have hip_i : i = prevFin3 c := by
          fin_cases i <;> fin_cases c <;> first | contradiction | decide
        subst hip_i
        simp only [SphericalTriMesh.subTriVert, hic_i, hin_i, ↓reduceIte, canI1Pos, canI1Rad]
        erw [hsubPos_s (τ, nextFin3 c)]
        have hnp_c : nextFin3 (nextFin3 c) = prevFin3 c ∧ prevFin3 (nextFin3 c) = c := by
          fin_cases c <;> decide
        rw [hnp_c.1, hnp_c.2, smul_smul, inner_smul_right]
        change canI1R2 * (2 * Real.cos canI1Alpha)⁻¹ * ⟪A • uc + B • (un + up), up + uc⟫ = 1
        have hin_val : ⟪A • uc + B • (un + up), up + uc⟫ =
            A * (1 + γ) + B * (1 + 3 * γ) := by
          rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
            inner_add_right, inner_add_right, inner_add_left, inner_add_left,
            real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
            icoPos0_verified_props.1 ic, icoPos0_verified_props.1 ipr, one_pow,
            hin_uc_up, hin_un_up, real_inner_comm uc un, hin_uc_un,
            real_inner_comm uc up, hin_uc_up]
          ring
        rw [hin_val, hn_eq1_B]
        field_simp [hR2_pos.ne', hcosa_pos.ne']
  rw [htriNormal_unique (τ, Sum.inl c) n_corn hn_corn_on]
  have hnp_sum_le : ∀ z : Fin 12, ⟪un + up, icoPos0 z⟫ ≤ 1 + γ := fun z ↦ by
    rw [inner_add_left]
    by_cases hzn : inx = z
    · subst hzn
      rw [real_inner_self_eq_norm_sq, icoPos0_verified_props.1 _, one_pow]
      have := hoff_le ipr inx hin_ip.symm
      linarith
    · by_cases hzp : ipr = z
      · subst hzp
        rw [real_inner_self_eq_norm_sq, icoPos0_verified_props.1 _, one_pow]
        have := hoff_le inx ipr hin_ip
        linarith
      · linarith [hoff_le inx z hzn, hoff_le ipr z hzp]
  rcases v with z | e
  · let z0 : Fin 12 := z
    have hzc : ic ≠ z0 := fun h ↦ hv_not c (by
      change icosahedronMesh0.subTriVert (τ, Sum.inl c) c = (Sum.inl z0 : M.Vert)
      simp only [SphericalTriMesh.subTriVert, ↓reduceIte]
      exact congrArg Sum.inl h)
    change ⟪A • uc + B • (un + up), canI1R1 • icoPos0 z0⟫ < 1
    rw [inner_smul_right, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 := hoff_le ic z0 hzc
    have h2 := hnp_sum_le z0
    have hlin : A * ⟪uc, icoPos0 z0⟫ + B * ⟪un + up, icoPos0 z0⟫ ≤
        canI1R1⁻¹ - (1 - γ) * (A - B) := by
      have hid : γ * A + (1 + γ) * B = (A + 2 * γ * B) - (1 - γ) * (A - B) := by ring
      rw [← hn_eq1_A, ← hid]
      nlinarith
    have hlt_inv : A * ⟪uc, icoPos0 z0⟫ + B * ⟪un + up, icoPos0 z0⟫ < canI1R1⁻¹ := by
      nlinarith [mul_pos (sub_pos.mpr hγ_lt1) hAB_pos]
    calc canI1R1 * (A * ⟪uc, icoPos0 z0⟫ + B * ⟪un + up, icoPos0 z0⟫)
        < canI1R1 * canI1R1⁻¹ := mul_lt_mul_of_pos_left hlt_inv hR1_pos
      _ = 1 := mul_inv_cancel₀ hR1_pos.ne'
  · let e0 : icosahedronMesh0.EdgeCanon := e
    set s : Fin 20 × Fin 3 := e0.1
    set a := rawIcoTri0 s.1 (nextFin3 s.2)
    set b := rawIcoTri0 s.1 (prevFin3 s.2)
    have hs_np : nextFin3 s.2 ≠ prevFin3 s.2 :=
      (by decide : ∀ x : Fin 3, nextFin3 x ≠ prevFin3 x) s.2
    have he_canon : icosahedronMesh0.toEdgeCanon s = e0 := icoMesh0_toEdgeCanon_coe e0
    have hw_eq : M.pos (Sum.inr e : M.Vert) =
        (2 * Real.cos canI1Alpha)⁻¹ • (icoPos0 a + icoPos0 b) :=
      (congrArg (fun x : icosahedronMesh0.EdgeCanon ↦ M.pos (Sum.inr x : M.Vert))
        he_canon).symm.trans (hsubPos_s s)
    have he_not_p : e0 ≠ icosahedronMesh0.toEdgeCanon (τ, prevFin3 c) := fun h ↦
      hv_not (nextFin3 c) (by
        change icosahedronMesh0.subTriVert (τ, Sum.inl c) (nextFin3 c) = (Sum.inr e0 : M.Vert)
        simp only [SphericalTriMesh.subTriVert, hne_cn.symm, ↓reduceIte]
        exact congrArg Sum.inr h.symm)
    have he_not_n : e0 ≠ icosahedronMesh0.toEdgeCanon (τ, nextFin3 c) := fun h ↦
      hv_not (prevFin3 c) (by
        have hpc : prevFin3 c ≠ c := hne_cp.symm
        have hpn : prevFin3 c ≠ nextFin3 c := hne_np.symm
        change icosahedronMesh0.subTriVert (τ, Sum.inl c) (prevFin3 c) = (Sum.inr e0 : M.Vert)
        simp only [SphericalTriMesh.subTriVert, hpc, hpn, ↓reduceIte]
        exact congrArg Sum.inr h.symm)
    have hnot_pair : ¬ ((a = ic ∧ (b = inx ∨ b = ipr)) ∨ (b = ic ∧ (a = inx ∨ a = ipr))) := by
      have hnp_p : nextFin3 (prevFin3 c) = c ∧ prevFin3 (prevFin3 c) = nextFin3 c := by
        fin_cases c <;> decide
      have hnp_n : nextFin3 (nextFin3 c) = prevFin3 c ∧ prevFin3 (nextFin3 c) = c := by
        fin_cases c <;> decide
      rintro (⟨ha, hb | hb⟩ | ⟨hb, ha | ha⟩)
      · have hs_eq : s = (τ, prevFin3 c) :=
          icosahedronMesh0.edge_unique s (τ, prevFin3 c)
            (ha.trans (congrArg (rawIcoTri0 τ) hnp_p.1.symm))
            (hb.trans (congrArg (rawIcoTri0 τ) hnp_p.2.symm))
        exact he_not_p (he_canon.symm.trans (congrArg _ hs_eq))
      · have hs_eq : s = icosahedronMesh0.twin (τ, nextFin3 c) :=
          icosahedronMesh0.edge_unique s (icosahedronMesh0.twin (τ, nextFin3 c))
            (ha.trans ((congrArg (rawIcoTri0 τ) hnp_n.2.symm).trans
              (icosahedronMesh0.twin_src (τ, nextFin3 c)).symm))
            (hb.trans ((congrArg (rawIcoTri0 τ) hnp_n.1.symm).trans
              (icosahedronMesh0.twin_dst (τ, nextFin3 c)).symm))
        exact he_not_n (he_canon.symm.trans ((congrArg _ hs_eq).trans
          (icosahedronMesh0.subdivide_canon_and_pos.1 _)))
      · have hs_eq : s = icosahedronMesh0.twin (τ, prevFin3 c) :=
          icosahedronMesh0.edge_unique s (icosahedronMesh0.twin (τ, prevFin3 c))
            (ha.trans ((congrArg (rawIcoTri0 τ) hnp_p.2.symm).trans
              (icosahedronMesh0.twin_src (τ, prevFin3 c)).symm))
            (hb.trans ((congrArg (rawIcoTri0 τ) hnp_p.1.symm).trans
              (icosahedronMesh0.twin_dst (τ, prevFin3 c)).symm))
        exact he_not_p (he_canon.symm.trans ((congrArg _ hs_eq).trans
          (icosahedronMesh0.subdivide_canon_and_pos.1 _)))
      · have hs_eq : s = (τ, nextFin3 c) :=
          icosahedronMesh0.edge_unique s (τ, nextFin3 c)
            (ha.trans (congrArg (rawIcoTri0 τ) hnp_n.1.symm))
            (hb.trans (congrArg (rawIcoTri0 τ) hnp_n.2.symm))
        exact he_not_n (he_canon.symm.trans (congrArg _ hs_eq))
    change ⟪n_corn, canI1R2 • M.pos (Sum.inr e)⟫ < 1
    rw [hw_eq, smul_smul, inner_smul_right]
    suffices hlt_sum : ⟪n_corn, icoPos0 a + icoPos0 b⟫ < 2 * Real.cos canI1Alpha * canI1R2⁻¹ by
      have hpos_f : 0 < canI1R2 * (2 * Real.cos canI1Alpha)⁻¹ := by positivity
      calc canI1R2 * (2 * Real.cos canI1Alpha)⁻¹ * ⟪n_corn, icoPos0 a + icoPos0 b⟫
          < canI1R2 * (2 * Real.cos canI1Alpha)⁻¹ * (2 * Real.cos canI1Alpha * canI1R2⁻¹) :=
            mul_lt_mul_of_pos_left hlt_sum hpos_f
        _ = 1 := by field_simp [hR2_pos.ne', hcosa_pos.ne']
    rw [← hn_eq1_B]
    dsimp only [n_corn]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hraw_edge_dot : ∀ (t0 : Fin 20) (i0 j0 : Fin 3), i0 ≠ j0 →
        zphiDot3 (rawIcoVert0 (rawIcoTri0 t0 i0)) (rawIcoVert0 (rawIcoTri0 t0 j0)) = (0, 1) := by
      decide
    by_cases ha_ic : a = ic
    · have hb_not_n : b ≠ inx := fun h ↦ hnot_pair (Or.inl ⟨ha_ic, Or.inl h⟩)
      have hb_not_p : b ≠ ipr := fun h ↦ hnot_pair (Or.inl ⟨ha_ic, Or.inr h⟩)
      have hdot_cb : zphiDot3 (rawIcoVert0 ic) (rawIcoVert0 b) = (0, 1) := by
        rw [← ha_ic]
        exact hraw_edge_dot s.1 (nextFin3 s.2) (prevFin3 s.2) hs_np
      have hp_le0 := hpent τ c b hdot_cb hb_not_n hb_not_p
      have huc_ab : ⟪uc, icoPos0 a + icoPos0 b⟫ = 1 + γ := by
        rw [inner_add_right, ha_ic, real_inner_self_eq_norm_sq,
          icoPos0_verified_props.1 ic, one_pow]
        have hin_ab := icoPos0_verified_props.2.2.2.1 s.1 (nextFin3 s.2) (prevFin3 s.2) hs_np
        rw [show uc = icoPos0 (rawIcoTri0 s.1 (nextFin3 s.2)) from congrArg icoPos0 ha_ic.symm,
          hin_ab]
      have hnp_ab : ⟪un + up, icoPos0 a + icoPos0 b⟫ ≤ 2 * γ := by
        rw [inner_add_right, ha_ic, inner_add_left,
          real_inner_comm uc un, hin_uc_un, real_inner_comm uc up, hin_uc_up]
        linarith
      have hB_mul : B * ⟪un + up, icoPos0 a + icoPos0 b⟫ ≤ B * (2 * γ) :=
        mul_le_mul_of_nonneg_left hnp_ab hB_pos.le
      have hB_strict : 0 < (1 + γ) * B := mul_pos (by positivity) hB_pos
      have hgap : A * (1 + γ) + B * (2 * γ) =
          (A * (1 + γ) + B * (1 + 3 * γ)) - (1 + γ) * B := by ring
      rw [huc_ab]
      linarith
    · by_cases hb_ic : b = ic
      · have ha_not_n : a ≠ inx := fun h ↦ hnot_pair (Or.inr ⟨hb_ic, Or.inl h⟩)
        have ha_not_p : a ≠ ipr := fun h ↦ hnot_pair (Or.inr ⟨hb_ic, Or.inr h⟩)
        have hdot_ca : zphiDot3 (rawIcoVert0 ic) (rawIcoVert0 a) = (0, 1) := by
          rw [← hb_ic]
          exact hraw_edge_dot s.1 (prevFin3 s.2) (nextFin3 s.2) hs_np.symm
        have hp_le0 := hpent τ c a hdot_ca ha_not_n ha_not_p
        have huc_ab : ⟪uc, icoPos0 a + icoPos0 b⟫ = 1 + γ := by
          rw [inner_add_right, hb_ic, real_inner_self_eq_norm_sq,
            icoPos0_verified_props.1 ic, one_pow]
          have hin_ba := icoPos0_verified_props.2.2.2.1 s.1 (prevFin3 s.2) (nextFin3 s.2)
            hs_np.symm
          rw [show uc = icoPos0 (rawIcoTri0 s.1 (prevFin3 s.2)) from congrArg icoPos0 hb_ic.symm,
            hin_ba]
          ring
        have hnp_ab : ⟪un + up, icoPos0 a + icoPos0 b⟫ ≤ 2 * γ := by
          rw [inner_add_right, hb_ic, inner_add_left (x := un) (y := up) (z := uc),
            real_inner_comm uc un, hin_uc_un, real_inner_comm uc up, hin_uc_up]
          linarith
        have hB_mul : B * ⟪un + up, icoPos0 a + icoPos0 b⟫ ≤ B * (2 * γ) :=
          mul_le_mul_of_nonneg_left hnp_ab hB_pos.le
        have hB_strict : 0 < (1 + γ) * B := mul_pos (by positivity) hB_pos
        have hgap : A * (1 + γ) + B * (2 * γ) =
            (A * (1 + γ) + B * (1 + 3 * γ)) - (1 + γ) * B := by ring
        rw [huc_ab]
        linarith
      · have huc_ab : ⟪uc, icoPos0 a + icoPos0 b⟫ ≤ 2 * γ := by
          rw [inner_add_right]
          linarith [hoff_le ic a (Ne.symm ha_ic), hoff_le ic b (Ne.symm hb_ic)]
        have hnp_ab : ⟪un + up, icoPos0 a + icoPos0 b⟫ ≤ 2 + 2 * γ := by
          rw [inner_add_right]
          linarith [hnp_sum_le a, hnp_sum_le b]
        have hA_mul : A * ⟪uc, icoPos0 a + icoPos0 b⟫ ≤ A * (2 * γ) :=
          mul_le_mul_of_nonneg_left huc_ab hA_pos.le
        have hB_mul : B * ⟪un + up, icoPos0 a + icoPos0 b⟫ ≤ B * (2 + 2 * γ) :=
          mul_le_mul_of_nonneg_left hnp_ab hB_pos.le
        have hpos_gap : 0 < (1 - γ) * (A - B) := mul_pos (sub_pos.mpr hγ_lt1) hAB_pos
        have hgap : A * (2 * γ) + B * (2 + 2 * γ) =
            (A * (1 + γ) + B * (1 + 3 * γ)) - (1 - γ) * (A - B) := by ring
        linarith

/-- Strict wall inequality `⟪canI1TriNormal (τ, Sum.inr ()), canI1Pos v⟫ < 1` on the $20$ central
triangles (`L1035–1037`). -/
private theorem canI1TriNormal_strict_central (τ : Fin 20)
    (v : (icosahedronMesh 1).Vert)
    (hv_not : ∀ i : Fin 3, (icosahedronMesh 1).triVert (τ, Sum.inr ()) i ≠ v) :
    ⟪canI1TriNormal (τ, Sum.inr ()), canI1Pos v⟫ < 1 := by
  let M := icosahedronMesh 1
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  set γ : ℝ := (Real.sqrt 5)⁻¹
  have hγ_pos : 0 < γ := inv_pos.mpr hsq5_pos
  have hγ_lt1 : γ < 1 := inv_lt_one_of_one_lt₀ (by
    have : (1 : ℝ) ^ 2 < Real.sqrt 5 ^ 2 := by rw [hsq5_sq]; norm_num
    nlinarith)
  have hcosa_eq := canI1_trig_and_radical_props.2.2.1
  have h1_lt_R1 := canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR1_lt_R2 := canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR1_pos : 0 < canI1R1 := lt_trans zero_lt_one h1_lt_R1
  have hR2_pos : 0 < canI1R2 := lt_trans hR1_pos hR1_lt_R2
  have hcosa_pos : 0 < Real.cos canI1Alpha := by rw [hcosa_eq]; positivity
  obtain ⟨_, htriNormal_unique, hR1_inv_gt, _, hsubPos_s⟩ := canI1TriNormal_on_and_unique
  have hoff_le := icoPos0_canI1_aux.2.1
  set u0 := icoPos0 (rawIcoTri0 τ 0)
  set u1 := icoPos0 (rawIcoTri0 τ 1)
  set u2 := icoPos0 (rawIcoTri0 τ 2)
  set s_vec : Euc 3 := u0 + u1 + u2
  have h12g_pos : 0 < 1 + 2 * γ := by positivity
  let n_cent : Euc 3 := (Real.cos canI1Alpha / (canI1R2 * (1 + 2 * γ))) • s_vec
  have hs_on_tri : ∀ k : Fin 3, ⟪s_vec, icoPos0 (rawIcoTri0 τ k)⟫ = 1 + 2 * γ := fun k ↦ by
    dsimp [s_vec, u0, u1, u2]
    rw [inner_add_left, inner_add_left]
    rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) k with rfl | rfl | rfl
    · rw [real_inner_self_eq_norm_sq, icoPos0_verified_props.1 _, one_pow,
        icoPos0_verified_props.2.2.2.1 τ 1 0 (by decide),
        icoPos0_verified_props.2.2.2.1 τ 2 0 (by decide)]; ring
    · rw [icoPos0_verified_props.2.2.2.1 τ 0 1 (by decide),
        real_inner_self_eq_norm_sq, icoPos0_verified_props.1 _, one_pow,
        icoPos0_verified_props.2.2.2.1 τ 2 1 (by decide)]; ring
    · rw [icoPos0_verified_props.2.2.2.1 τ 0 2 (by decide),
        icoPos0_verified_props.2.2.2.1 τ 1 2 (by decide),
        real_inner_self_eq_norm_sq, icoPos0_verified_props.1 _, one_pow]; ring
  have hs_le_all : ∀ z : Fin 12, ⟪s_vec, icoPos0 z⟫ ≤ 1 + 2 * γ := fun z ↦ by
    by_cases hmem : ∃ k : Fin 3, rawIcoTri0 τ k = z
    · obtain ⟨k, rfl⟩ := hmem; exact (hs_on_tri k).le
    · push Not at hmem
      dsimp [s_vec, u0, u1, u2]
      rw [inner_add_left, inner_add_left]
      have h0 := hoff_le (rawIcoTri0 τ 0) z (hmem 0)
      have h1 := hoff_le (rawIcoTri0 τ 1) z (hmem 1)
      have h2 := hoff_le (rawIcoTri0 τ 2) z (hmem 2)
      linarith [hγ_lt1]
  have hs_lt_out : ∀ z : Fin 12, (∀ k : Fin 3, rawIcoTri0 τ k ≠ z) →
      ⟪s_vec, icoPos0 z⟫ < 1 + 2 * γ := fun z hnot ↦ by
    dsimp [s_vec, u0, u1, u2]
    rw [inner_add_left, inner_add_left]
    have h0 := hoff_le (rawIcoTri0 τ 0) z (hnot 0)
    have h1 := hoff_le (rawIcoTri0 τ 1) z (hnot 1)
    have h2 := hoff_le (rawIcoTri0 τ 2) z (hnot 2)
    linarith [hγ_lt1]
  have hn_cent_on : ∀ i : Fin 3,
      ⟪n_cent, canI1Pos (M.triVert (τ, Sum.inr ()) i)⟫ = 1 := fun i ↦ by
    change ⟪n_cent, canI1R2 • M.pos (Sum.inr (icosahedronMesh0.toEdgeCanon (τ, i)))⟫ = 1
    erw [hsubPos_s (τ, i), smul_smul, inner_smul_right]
    dsimp [n_cent]
    rw [real_inner_smul_left, inner_add_right, hs_on_tri (nextFin3 i), hs_on_tri (prevFin3 i)]
    field_simp [hR2_pos.ne', hcosa_pos.ne', h12g_pos.ne']; ring
  rw [htriNormal_unique (τ, Sum.inr ()) n_cent hn_cent_on]
  rcases v with z | e
  · change ⟪n_cent, canI1R1 • icoPos0 z⟫ < 1
    dsimp [n_cent]
    rw [real_inner_smul_left, inner_smul_right]
    have h1 := hs_le_all z
    have hle_rat : Real.cos canI1Alpha / (canI1R2 * (1 + 2 * γ)) *
        (canI1R1 * ⟪s_vec, icoPos0 z⟫) ≤ canI1R1 * Real.cos canI1Alpha / canI1R2 := by
      have hpos_c : 0 ≤ Real.cos canI1Alpha / (canI1R2 * (1 + 2 * γ)) * canI1R1 := by positivity
      calc Real.cos canI1Alpha / (canI1R2 * (1 + 2 * γ)) * (canI1R1 * ⟪s_vec, icoPos0 z⟫)
          = (Real.cos canI1Alpha / (canI1R2 * (1 + 2 * γ)) * canI1R1) * ⟪s_vec, icoPos0 z⟫ := by
            ring
        _ ≤ (Real.cos canI1Alpha / (canI1R2 * (1 + 2 * γ)) * canI1R1) * (1 + 2 * γ) :=
            mul_le_mul_of_nonneg_left h1 hpos_c
        _ = canI1R1 * Real.cos canI1Alpha / canI1R2 := by
            field_simp [hR2_pos.ne', h12g_pos.ne']
    refine hle_rat.trans_lt ?_
    rw [div_lt_one hR2_pos]
    have hprod_lt := mul_lt_mul_of_pos_left hR1_inv_gt (mul_pos hR1_pos hR2_pos)
    calc canI1R1 * Real.cos canI1Alpha
        = (canI1R1 * canI1R2) * (Real.cos canI1Alpha * canI1R2⁻¹) := by
            field_simp [hR2_pos.ne']
      _ < (canI1R1 * canI1R2) * canI1R1⁻¹ := hprod_lt
      _ = canI1R2 := by field_simp [hR1_pos.ne']
  · let e0 : icosahedronMesh0.EdgeCanon := e
    set s : Fin 20 × Fin 3 := e0.1
    set a := rawIcoTri0 s.1 (nextFin3 s.2)
    set b := rawIcoTri0 s.1 (prevFin3 s.2)
    have hs_np : nextFin3 s.2 ≠ prevFin3 s.2 :=
      (by decide : ∀ x : Fin 3, nextFin3 x ≠ prevFin3 x) s.2
    have he_canon : icosahedronMesh0.toEdgeCanon s = e0 := icoMesh0_toEdgeCanon_coe e0
    have hw_eq : M.pos (Sum.inr e : M.Vert) =
        (2 * Real.cos canI1Alpha)⁻¹ • (icoPos0 a + icoPos0 b) :=
      (congrArg (fun x : icosahedronMesh0.EdgeCanon ↦ M.pos (Sum.inr x : M.Vert))
        he_canon).symm.trans (hsubPos_s s)
    have hab_ne : a ≠ b := fun h ↦ hs_np (icosahedronMesh0.basic_props.1 s.1 h)
    have hnot_both_in_τ : ¬ ((∃ i : Fin 3, rawIcoTri0 τ i = a) ∧
        (∃ j : Fin 3, rawIcoTri0 τ j = b)) := by
      rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
      have hij : i ≠ j := fun h ↦ hab_ne (hi.symm.trans (h ▸ hj))
      obtain ⟨k, hor_k⟩ : ∃ k : Fin 3,
          (i = nextFin3 k ∧ j = prevFin3 k) ∨ (i = prevFin3 k ∧ j = nextFin3 k) := by
        fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
      rcases hor_k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hs_eq : s = (τ, k) := icosahedronMesh0.edge_unique s (τ, k) hi.symm hj.symm
        exact hv_not k (by
          change (Sum.inr (icosahedronMesh0.toEdgeCanon (τ, k)) : M.Vert) = Sum.inr e0
          exact congrArg Sum.inr (hs_eq ▸ he_canon))
      · have hs_eq : s = icosahedronMesh0.twin (τ, k) :=
          icosahedronMesh0.edge_unique s (icosahedronMesh0.twin (τ, k))
            (hi.symm.trans (icosahedronMesh0.twin_src (τ, k)).symm)
            (hj.symm.trans (icosahedronMesh0.twin_dst (τ, k)).symm)
        exact hv_not k (by
          change (Sum.inr (icosahedronMesh0.toEdgeCanon (τ, k)) : M.Vert) = Sum.inr e0
          exact congrArg Sum.inr
            ((icosahedronMesh0.subdivide_canon_and_pos.1 (τ, k)).symm.trans
              (hs_eq ▸ he_canon)))
    have hsum_lt : ⟪s_vec, icoPos0 a + icoPos0 b⟫ < 2 * (1 + 2 * γ) := by
      rw [inner_add_right]
      by_cases ha_in : ∃ i : Fin 3, rawIcoTri0 τ i = a
      · have hb_out : ∀ j : Fin 3, rawIcoTri0 τ j ≠ b := fun j hj ↦
          hnot_both_in_τ ⟨ha_in, ⟨j, hj⟩⟩
        linarith [hs_le_all a, hs_lt_out b hb_out]
      · push Not at ha_in
        linarith [hs_lt_out a ha_in, hs_le_all b]
    change ⟪n_cent, canI1R2 • M.pos (Sum.inr e)⟫ < 1
    rw [hw_eq, smul_smul]
    dsimp [n_cent]
    rw [real_inner_smul_left, inner_smul_right]
    have hpos_f : 0 < Real.cos canI1Alpha / (canI1R2 * (1 + 2 * γ)) *
        (canI1R2 * (2 * Real.cos canI1Alpha)⁻¹) := by positivity
    calc Real.cos canI1Alpha / (canI1R2 * (1 + 2 * γ)) *
          (canI1R2 * (2 * Real.cos canI1Alpha)⁻¹ * ⟪s_vec, icoPos0 a + icoPos0 b⟫)
        = (Real.cos canI1Alpha / (canI1R2 * (1 + 2 * γ)) *
            (canI1R2 * (2 * Real.cos canI1Alpha)⁻¹)) * ⟪s_vec, icoPos0 a + icoPos0 b⟫ := by
          ring
      _ < (Real.cos canI1Alpha / (canI1R2 * (1 + 2 * γ)) *
            (canI1R2 * (2 * Real.cos canI1Alpha)⁻¹)) * (2 * (1 + 2 * γ)) :=
          mul_lt_mul_of_pos_left hsum_lt hpos_f
      _ = 1 := by field_simp [hR2_pos.ne', hcosa_pos.ne', h12g_pos.ne']

/-- Exact evaluation of `canI1TriNormal` on all $20$ central and $60$ corner triangles, strict
wall inequality `⟪canI1TriNormal t, canI1Pos v⟫ < 1` for every `v ∉ t` (`L1030–1037`), and cone
agreement of `canI1Gauge`. -/
theorem canI1TriNormal_and_gauge_props :
    let M := icosahedronMesh 1
    (∀ (t : M.Tri) (i : Fin 3), ⟪canI1TriNormal t, canI1Pos (M.triVert t i)⟫ = 1) ∧
    (∀ (t : M.Tri) (v : M.Vert), (∀ i : Fin 3, M.triVert t i ≠ v) →
      ⟪canI1TriNormal t, canI1Pos v⟫ < 1) ∧
    Continuous canI1Gauge ∧
    canI1Gauge 0 = 0 ∧
    (∀ v : M.Vert, canI1Gauge (canI1Pos v) = 1) ∧
    (∀ (x y : Euc 3) {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      canI1Gauge (a • x + b • y) ≤ a * canI1Gauge x + b * canI1Gauge y) ∧
    (∀ (t : M.Tri) (x : Euc 3), x ∈ M.triCone t → canI1Gauge x = ⟪canI1TriNormal t, x⟫) := by
  set M := icosahedronMesh 1
  have h1_lt_R1 := canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR1_lt_R2 := canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR1_pos : 0 < canI1R1 := lt_trans zero_lt_one h1_lt_R1
  have hR2_pos : 0 < canI1R2 := lt_trans hR1_pos hR1_lt_R2
  have hrad_pos : ∀ v : M.Vert, 0 < canI1Rad v := by
    rintro (i | e)
    · exact hR1_pos
    · exact hR2_pos
  have hin_on_tri := canI1TriNormal_on_and_unique.1
  have hstrict_wall : ∀ (t : M.Tri) (v : M.Vert),
      (∀ i : Fin 3, M.triVert t i ≠ v) → ⟪canI1TriNormal t, canI1Pos v⟫ < 1 := by
    rintro ⟨τ, c | ⟨⟩⟩ v hv_not
    · exact canI1TriNormal_strict_corner τ c v hv_not
    · exact canI1TriNormal_strict_central τ v hv_not
  -- Gauge properties directly from `sup'` of the 80 linear functionals:
  have hin_le1 : ∀ (t : M.Tri) (v : M.Vert), ⟪canI1TriNormal t, canI1Pos v⟫ ≤ 1 := fun t v ↦ by
    by_cases hex : ∃ i : Fin 3, M.triVert t i = v
    · obtain ⟨i, rfl⟩ := hex; exact (hin_on_tri t i).le
    · push Not at hex; exact (hstrict_wall t v hex).le
  have hcont : Continuous canI1Gauge := by
    unfold canI1Gauge
    exact Continuous.finset_sup'_apply Finset.univ_nonempty fun t _ ↦
      continuous_const.inner continuous_id'
  have hg0 : canI1Gauge 0 = 0 := by
    unfold canI1Gauge
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro t _; simp
    · have hle := Finset.le_sup' (fun t : M.Tri ↦ ⟪canI1TriNormal t, (0 : Euc 3)⟫)
        (Finset.mem_univ ((0 : Fin 20), Sum.inr ()))
      rwa [inner_zero_right] at hle
  have hg_vert : ∀ v : M.Vert, canI1Gauge (canI1Pos v) = 1 := fun v ↦ by
    unfold canI1Gauge
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      exact fun t _ ↦ hin_le1 t v
    · obtain ⟨t, i, rfl⟩ := M.vert_surjective v
      exact (hin_on_tri t i).symm.trans_le
        (Finset.le_sup' (fun u : M.Tri ↦ ⟪canI1TriNormal u, canI1Pos (M.triVert t i)⟫)
          (Finset.mem_univ t))
  have hg_sublin : ∀ (x y : Euc 3) {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      canI1Gauge (a • x + b • y) ≤ a * canI1Gauge x + b * canI1Gauge y := by
    intro x y a b ha hb
    unfold canI1Gauge
    rw [Finset.sup'_le_iff]
    intro t _
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    exact add_le_add
      (mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun u : M.Tri ↦ ⟪canI1TriNormal u, x⟫) (Finset.mem_univ t)) ha)
      (mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun u : M.Tri ↦ ⟪canI1TriNormal u, y⟫) (Finset.mem_univ t)) hb)
  have hg_cone : ∀ (t : M.Tri) (x : Euc 3), x ∈ M.triCone t →
      canI1Gauge x = ⟪canI1TriNormal t, x⟫ := by
    intro t x hxt
    have hac_M : ∀ (u : M.Tri) (i j r : Fin 3), i ≠ r → j ≠ r → i ≠ j →
        0 < ⟪M.pos (M.triVert u i) - M.pos (M.triVert u r),
          M.pos (M.triVert u j) - M.pos (M.triVert u r)⟫ :=
      fun u i j r hir hjr hij ↦ ((icosahedronMesh_acute_and_support 1).1 u i j r hir hjr hij).2.1
    obtain ⟨α_m, hα_m, hx_m⟩ := ((M.meshGauge_cramer_and_basic hac_M).2.1 t x).1.mp hxt
    let β : Fin 3 → ℝ := fun i ↦ α_m i / canI1Rad (M.triVert t i)
    have hβ_nn : ∀ i : Fin 3, 0 ≤ β i := fun i ↦ div_nonneg (hα_m i) (hrad_pos _).le
    have hx_β : x = ∑ i : Fin 3, β i • canI1Pos (M.triVert t i) := by
      rw [hx_m]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [β, canI1Pos]
      rw [smul_smul, div_mul_cancel₀ _ (hrad_pos _).ne']
    have hin_t_eq : ⟪canI1TriNormal t, x⟫ = ∑ i : Fin 3, β i := by
      conv_lhs => rw [hx_β]
      rw [inner_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right, hin_on_tri t i, mul_one]
    unfold canI1Gauge
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro u _
      rw [hin_t_eq]
      conv_lhs => rw [hx_β]
      rw [inner_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [inner_smul_right]
      exact mul_le_of_le_one_right (hβ_nn i) (hin_le1 u (M.triVert t i))
    · exact Finset.le_sup' (fun u : M.Tri ↦ ⟪canI1TriNormal u, x⟫) (Finset.mem_univ t)
  exact ⟨hin_on_tri, hstrict_wall, hcont, hg0, hg_vert,
    fun x y {a b} ha hb ↦ hg_sublin x y ha hb, hg_cone⟩

/-- Carrier level-set, interior origin, vertex set (`Set.range canI1Pos`), and `42`-vertex count
of `canonicalIcosahedronI1`. -/
theorem canonicalIcosahedronI1_carrier_and_vertices :
    let P := canonicalIcosahedronI1
    P.carrier = {x : Euc 3 | canI1Gauge x ≤ 1} ∧
    (0 : Euc 3) ∈ interior P.carrier ∧
    P.vertices = Set.range canI1Pos ∧
    Fintype.card P.Vertex = 42 ∧
    Function.Injective canI1Pos ∧
    P.carrier = convexHull ℝ (Set.range canI1Pos) := by
  set P := canonicalIcosahedronI1
  set M := icosahedronMesh 1
  obtain ⟨hin_on_tri, hstrict_wall, hcont_g, hg0, hg_vert, hg_sublin, hg_cone⟩ :=
    canI1TriNormal_and_gauge_props
  have h1_lt_R1 := canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR1_lt_R2 := canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrad_pos : ∀ v : M.Vert, 0 < canI1Rad v := by
    rintro (i | e)
    · exact lt_trans zero_lt_one h1_lt_R1
    · exact lt_trans zero_lt_one (lt_trans h1_lt_R1 hR1_lt_R2)
  have hcanI1Pos_inj : Function.Injective canI1Pos := by
    intro u v huv
    have hnorm : ∀ w : M.Vert, ‖canI1Pos w‖ = canI1Rad w := fun w ↦ by
      dsimp [canI1Pos]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrad_pos w), M.pos_norm w, mul_one]
    have hrad_eq : canI1Rad u = canI1Rad v := by rw [← hnorm u, huv, hnorm v]
    dsimp [canI1Pos] at huv
    have hpos_eq : M.pos u = M.pos v :=
      smul_right_inj (hrad_pos v).ne' |>.mp (hrad_eq ▸ huv)
    exact M.pos_injective hpos_eq
  have hpts_eq : (P.pts : Set (Euc 3)) = Set.range canI1Pos := by
    change ((Finset.univ.image canI1Pos : Finset (Euc 3)) : Set (Euc 3)) = Set.range canI1Pos
    simp
  have hP_conv : P.carrier = convexHull ℝ (Set.range canI1Pos) := by
    rw [P.carrier_eq_convexHull, hpts_eq]
  have hin_le1 : ∀ (t : M.Tri) (v : M.Vert), ⟪canI1TriNormal t, canI1Pos v⟫ ≤ 1 := fun t v ↦ by
    by_cases hex : ∃ i : Fin 3, M.triVert t i = v
    · obtain ⟨i, rfl⟩ := hex; exact (hin_on_tri t i).le
    · push Not at hex; exact (hstrict_wall t v hex).le
  -- 1. `0 ∈ P.carrier`, `P.carrier = {x | canI1Gauge x ≤ 1}`, and `0 ∈ interior P.carrier`:
  have h0_range_conv : (0 : Euc 3) ∈ convexHull ℝ (Set.range canI1Pos) := by
    let v_p : M.Vert := Sum.inl (0 : Fin 12)
    let v_m : M.Vert := Sum.inl (3 : Fin 12)
    have hneg : canI1Pos v_m = -canI1Pos v_p := by
      dsimp [canI1Pos, canI1Rad, v_p, v_m, M, icosahedronMesh, SphericalTriMesh.subdivide,
        SphericalTriMesh.subPos, icosahedronMesh0]
      rw [icoPos0_verified_props.2.2.1, smul_neg]
    have hmid : (1 / 2 : ℝ) • canI1Pos v_p + (1 / 2 : ℝ) • canI1Pos v_m = 0 := by
      rw [hneg, smul_neg, add_neg_cancel]
    rw [← hmid]
    exact convex_convexHull ℝ (Set.range canI1Pos)
      (subset_convexHull ℝ (Set.range canI1Pos) ⟨v_p, rfl⟩)
      (subset_convexHull ℝ (Set.range canI1Pos) ⟨v_m, rfl⟩)
      (by norm_num) (by norm_num) (by norm_num)
  have h0_conv : (0 : Euc 3) ∈ P.carrier := hP_conv.symm ▸ h0_range_conv
  have hac_M : ∀ (u : M.Tri) (i j r : Fin 3), i ≠ r → j ≠ r → i ≠ j →
      0 < ⟪M.pos (M.triVert u i) - M.pos (M.triVert u r),
        M.pos (M.triVert u j) - M.pos (M.triVert u r)⟫ :=
    fun u i j r hir hjr hij ↦ ((icosahedronMesh_acute_and_support 1).1 u i j r hir hjr hij).2.1
  have hcone_both := (M.meshGauge_cramer_and_basic hac_M).2.1
  have hcarrier_eq : P.carrier = {x : Euc 3 | canI1Gauge x ≤ 1} := by
    apply Subset.antisymm
    · rw [hP_conv]
      refine convexHull_min ?_ ?_
      · rintro _ ⟨v, rfl⟩; exact (hg_vert v).le
      · intro x hx y hy a b ha hb hab
        calc canI1Gauge (a • x + b • y)
            ≤ a * canI1Gauge x + b * canI1Gauge y := hg_sublin x y ha hb
          _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx ha)
                (mul_le_mul_of_nonneg_left hy hb)
          _ = 1 := by linarith
    · intro x hx
      obtain ⟨t, α_m, hα_m, rfl⟩ := M.cone_cover x
      let β : Fin 3 → ℝ := fun i ↦ α_m i / canI1Rad (M.triVert t i)
      have hβ_nn : ∀ i : Fin 3, 0 ≤ β i := fun i ↦ div_nonneg (hα_m i) (hrad_pos _).le
      have hx_β : (∑ i : Fin 3, α_m i • M.pos (M.triVert t i)) =
          ∑ i : Fin 3, β i • canI1Pos (M.triVert t i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp [β, canI1Pos]
        rw [smul_smul, div_mul_cancel₀ _ (hrad_pos _).ne']
      have hxt : (∑ i : Fin 3, α_m i • M.pos (M.triVert t i)) ∈ M.triCone t :=
        (hcone_both t _).1.mpr ⟨α_m, hα_m, rfl⟩
      have hsum_le1 : (∑ i : Fin 3, β i) ≤ 1 := by
        have hg_eq := hg_cone t _ hxt
        change canI1Gauge (∑ i : Fin 3, α_m i • M.pos (M.triVert t i)) ≤ 1 at hx
        rw [hg_eq, hx_β, inner_sum] at hx
        have hin_sum : (∑ i : Fin 3, ⟪canI1TriNormal t, β i • canI1Pos (M.triVert t i)⟫) =
            ∑ i : Fin 3, β i :=
          Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right, hin_on_tri t i, mul_one]
        rwa [hin_sum] at hx
      have hsum_nn : 0 ≤ ∑ i : Fin 3, β i := Finset.sum_nonneg fun i _ ↦ hβ_nn i
      rw [hx_β]
      rcases hsum_nn.eq_or_lt with hs0 | hs_pos
      · have hβ0 : ∀ i : Fin 3, β i = 0 := fun i ↦
          le_antisymm
            ((Finset.single_le_sum (fun j _ ↦ hβ_nn j) (Finset.mem_univ i)).trans_eq hs0.symm)
            (hβ_nn i)
        simpa [hβ0] using h0_conv
      · rw [hP_conv]
        set s := ∑ i : Fin 3, β i
        have hp_c : ∑ i : Fin 3, (β i / s) • canI1Pos (M.triVert t i) ∈
            convexHull ℝ (Set.range canI1Pos) := by
          refine (convex_convexHull ℝ _).sum_mem (fun i _ ↦ div_nonneg (hβ_nn i) hs_pos.le) ?_
            (fun i _ ↦ subset_convexHull ℝ _ ⟨M.triVert t i, rfl⟩)
          rw [← Finset.sum_div, div_self hs_pos.ne']
        have hrew : (∑ i : Fin 3, β i • canI1Pos (M.triVert t i)) =
            (1 - s) • (0 : Euc 3) + s • (∑ i : Fin 3, (β i / s) • canI1Pos (M.triVert t i)) := by
          rw [smul_zero, zero_add, Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, mul_div_cancel₀ _ hs_pos.ne']
        rw [hrew]
        exact convex_convexHull ℝ _ h0_range_conv hp_c
          (sub_nonneg.mpr hsum_le1) hs_pos.le (by ring)
  have h0_int : (0 : Euc 3) ∈ interior P.carrier := by
    rw [mem_interior]
    refine ⟨{x : Euc 3 | canI1Gauge x < 1}, ?_, isOpen_lt hcont_g continuous_const, ?_⟩
    · intro x hx; rw [hcarrier_eq]; exact le_of_lt (show canI1Gauge x < 1 from hx)
    · show canI1Gauge 0 < 1; rw [hg0]; exact zero_lt_one
  -- 2. Extreme vertices `P.vertices = Set.range canI1Pos` (`card = 42`):
  have hverts_eq : P.vertices = Set.range canI1Pos := by
    apply Subset.antisymm
    · rw [ConvexPolytope.vertices, hP_conv]
      exact extremePoints_convexHull_subset
    · rintro _ ⟨v, rfl⟩
      change canI1Pos v ∈ P.carrier.extremePoints ℝ
      refine ⟨by rw [hP_conv]; exact subset_convexHull ℝ _ ⟨v, rfl⟩, ?_⟩
      intro x hx y hy hopen
      obtain ⟨a, b, ha, hb, hab, heq⟩ := hopen
      rw [hP_conv, convexHull_eq] at hx hy
      obtain ⟨ι₁, s₁, w₁, q₁, hw₁0, hw₁1, hq₁, rfl⟩ := hx
      obtain ⟨ι₂, s₂, w₂, q₂, hw₂0, hw₂1, hq₂, rfl⟩ := hy
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw₁1,
        Finset.centerMass_eq_of_sum_1 _ _ hw₂1] at heq
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw₁1]
      have hq₁_eq : ∀ m ∈ s₁, 0 < w₁ m → q₁ m = canI1Pos v := by
        intro m hm hwm
        obtain ⟨u, hu_eq⟩ := hq₁ m hm
        by_contra hne_q
        have huv : u ≠ v := fun h ↦ hne_q (hu_eq.symm.trans (congrArg canI1Pos h))
        obtain ⟨t, i, hti, hno_u⟩ := M.exists_tri_avoid huv
        have hlt_u : ⟪canI1TriNormal t, q₁ m⟫ < 1 := hu_eq ▸ hstrict_wall t u hno_u
        have hlt_s1 : ⟪canI1TriNormal t, ∑ r ∈ s₁, w₁ r • q₁ r⟫ < 1 := by
          rw [inner_sum]
          have hlt := Finset.sum_lt_sum
            (f := fun r ↦ ⟪canI1TriNormal t, w₁ r • q₁ r⟫) (g := fun r ↦ w₁ r * 1)
            (fun r hr ↦ by
              obtain ⟨ur, hur⟩ := hq₁ r hr
              rw [inner_smul_right, ← hur]
              exact mul_le_mul_of_nonneg_left (hin_le1 t ur) (hw₁0 r hr))
            ⟨m, hm, by rw [inner_smul_right]; exact mul_lt_mul_of_pos_left hlt_u hwm⟩
          refine hlt.trans_eq ?_
          rw [← Finset.sum_mul, hw₁1, mul_one]
        have hle_s2 : ⟪canI1TriNormal t, ∑ r ∈ s₂, w₂ r • q₂ r⟫ ≤ 1 := by
          rw [inner_sum]
          calc ∑ r ∈ s₂, ⟪canI1TriNormal t, w₂ r • q₂ r⟫
              ≤ ∑ r ∈ s₂, w₂ r * 1 := Finset.sum_le_sum fun r hr ↦ by
                obtain ⟨ur, hur⟩ := hq₂ r hr
                rw [inner_smul_right, ← hur]
                exact mul_le_mul_of_nonneg_left (hin_le1 t ur) (hw₂0 r hr)
            _ = 1 := by rw [← Finset.sum_mul, hw₂1, mul_one]
        have hin_heq := congrArg (fun z ↦ ⟪canI1TriNormal t, z⟫) heq
        rw [inner_add_right, inner_smul_right, inner_smul_right,
          ← hti, hin_on_tri t i] at hin_heq
        nlinarith
      calc ∑ m ∈ s₁, w₁ m • q₁ m
          = ∑ m ∈ s₁, w₁ m • canI1Pos v := Finset.sum_congr rfl fun m hm ↦ by
              rcases (hw₁0 m hm).eq_or_lt with h0 | hp
              · simp [← h0]
              · rw [hq₁_eq m hm hp]
        _ = canI1Pos v := by rw [← Finset.sum_smul, hw₁1, one_smul]
  have hv_mem_range : ∀ u : P.Vertex, ∃ v : M.Vert, canI1Pos v = u.1 := fun u ↦ by
    let x : Euc 3 := u.1
    have hu : x ∈ P.vertices := u.2
    rwa [hverts_eq] at hu
  have hpos_mem_verts : ∀ v : M.Vert, canI1Pos v ∈ P.vertices := fun v ↦ by
    rw [hverts_eq]; exact ⟨v, rfl⟩
  let eVert : M.Vert ≃ P.Vertex :=
    { toFun := fun v ↦ ⟨canI1Pos v, hpos_mem_verts v⟩
      invFun := fun u ↦ Classical.choose (hv_mem_range u)
      left_inv := fun v ↦ hcanI1Pos_inj
        (Classical.choose_spec (hv_mem_range ⟨canI1Pos v, hpos_mem_verts v⟩))
      right_inv := fun u ↦ Subtype.ext (Classical.choose_spec (hv_mem_range u)) }
  have hcard_V : Fintype.card P.Vertex = 42 := by
    rw [← Fintype.card_congr eVert, (icosahedronMesh_counts_and_antipodal 1).1]
    exact v3_canonical_I1_v_count
  exact ⟨hcarrier_eq, h0_int, hverts_eq, hcard_V, hcanI1Pos_inj, hP_conv⟩

/-- Complete face-lattice characterization of `canonicalIcosahedronI1`:
gauge level set `{x | canI1Gauge x ≤ 1}`, `42` vertices (`Set.range canI1Pos`), `80` triangular
facets (`(icosahedronMesh 1).Tri ≃ Facet`), `120` edges, `IsSimplicialPolytope`, and central
inversion symmetry `x ∈ carrier ↔ -x ∈ carrier`. -/
theorem canonicalIcosahedronI1_structure :
    let P := canonicalIcosahedronI1
    let M := icosahedronMesh 1
    P.carrier = {x : Euc 3 | canI1Gauge x ≤ 1} ∧
    (0 : Euc 3) ∈ interior P.carrier ∧
    P.vertices = Set.range canI1Pos ∧
    Fintype.card P.Vertex = 42 ∧
    (∃ eF : M.Tri ≃ P.Facet,
      ∀ t : M.Tri,
        (eF t).carrier = convexHull ℝ (Set.range fun i : Fin 3 ↦ canI1Pos (M.triVert t i)) ∧
        (Subtype.val : P.Vertex → Euc 3) '' ((eF t).vertices : Set P.Vertex) =
          Set.range (fun i : Fin 3 ↦ canI1Pos (M.triVert t i))) ∧
    Fintype.card P.Facet = 80 ∧
    (∀ u v : P.Vertex, P.oneSkeleton.Adj u v ↔
      ∃ (t : M.Tri) (i j : Fin 3), i ≠ j ∧
        canI1Pos (M.triVert t i) = u.1 ∧ canI1Pos (M.triVert t j) = v.1) ∧
    IsSimplicialPolytope P ∧
    P.oneSkeleton.edgeFinset.card = 120 ∧
    (∀ x : Euc 3, x ∈ P.carrier ↔ -x ∈ P.carrier) := by
  set P := canonicalIcosahedronI1
  set M := icosahedronMesh 1
  obtain ⟨hcarrier_eq, h0_int, hverts_eq, hcard_V, hcanI1Pos_inj, hP_conv⟩ :=
    canonicalIcosahedronI1_carrier_and_vertices
  obtain ⟨hin_on_tri, hstrict_wall, hcont_g, _, _, _, hg_cone⟩ :=
    canI1TriNormal_and_gauge_props
  have hin_le1 : ∀ (t : M.Tri) (v : M.Vert), ⟪canI1TriNormal t, canI1Pos v⟫ ≤ 1 := fun t v ↦ by
    by_cases hex : ∃ i : Fin 3, M.triVert t i = v
    · obtain ⟨i, rfl⟩ := hex; exact (hin_on_tri t i).le
    · push Not at hex; exact (hstrict_wall t v hex).le
  have hg_ge_norm : ∀ (t : M.Tri) (x : Euc 3), ⟪canI1TriNormal t, x⟫ ≤ canI1Gauge x :=
    fun t x ↦ Finset.le_sup' (fun u : M.Tri ↦ ⟪canI1TriNormal u, x⟫) (Finset.mem_univ t)
  have hac_M : ∀ (u : M.Tri) (i j r : Fin 3), i ≠ r → j ≠ r → i ≠ j →
      0 < ⟪M.pos (M.triVert u i) - M.pos (M.triVert u r),
        M.pos (M.triVert u j) - M.pos (M.triVert u r)⟫ :=
    fun u i j r hir hjr hij ↦ ((icosahedronMesh_acute_and_support 1).1 u i j r hir hjr hij).2.1
  have hcone_both := (M.meshGauge_cramer_and_basic hac_M).2.1
  have hcone_univ := (M.meshGauge_cramer_and_basic hac_M).2.2.2.1
  have hv_mem_range : ∀ u : P.Vertex, ∃ v : M.Vert, canI1Pos v = u.1 := fun u ↦ by
    let x : Euc 3 := u.1
    have hu : x ∈ P.vertices := u.2
    rwa [hverts_eq] at hu
  have hpos_mem_verts : ∀ v : M.Vert, canI1Pos v ∈ P.vertices := fun v ↦ by
    rw [hverts_eq]; exact ⟨v, rfl⟩
  let eVert : M.Vert ≃ P.Vertex :=
    { toFun := fun v ↦ ⟨canI1Pos v, hpos_mem_verts v⟩
      invFun := fun u ↦ Classical.choose (hv_mem_range u)
      left_inv := fun v ↦ hcanI1Pos_inj
        (Classical.choose_spec (hv_mem_range ⟨canI1Pos v, hpos_mem_verts v⟩))
      right_inv := fun u ↦ Subtype.ext (Classical.choose_spec (hv_mem_range u)) }
  -- 3. Frontier has `canI1Gauge = 1`, `M.Tri ≃ P.Facet` (`card = 80`), and `1`-skeleton:
  have hfrontier_gauge : ∀ x ∈ frontier P.carrier, canI1Gauge x = 1 := fun x hx ↦ by
    have hle : canI1Gauge x ≤ 1 := by
      have hxP := P.isClosed.frontier_subset hx
      rwa [hcarrier_eq] at hxP
    refine le_antisymm hle ?_
    by_contra hlt
    push Not at hlt
    have hx_int : x ∈ interior P.carrier := by
      rw [mem_interior]
      exact ⟨{z : Euc 3 | canI1Gauge z < 1},
        fun z hz ↦ by rw [hcarrier_eq]; exact le_of_lt (show canI1Gauge z < 1 from hz),
        isOpen_lt hcont_g continuous_const, hlt⟩
    exact hx.2 hx_int
  have hexposed_tri : ∀ t : M.Tri,
      IsExposed ℝ P.carrier (convexHull ℝ (Set.range fun i : Fin 3 ↦ canI1Pos (M.triVert t i))) ∧
      Module.finrank ℝ
        (vectorSpan ℝ (convexHull ℝ (Set.range fun i : Fin 3 ↦ canI1Pos (M.triVert t i)))) + 1 =
          3 :=
    fun t ↦ by
      set S_t := Set.range fun i : Fin 3 ↦ canI1Pos (M.triVert t i)
      let ℓ : Euc 3 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Euc 3) (canI1TriNormal t)
      have hℓ_apply : ∀ z : Euc 3, ℓ z = ⟪canI1TriNormal t, z⟫ := fun _ ↦ rfl
      have hℓ_le1 : ∀ z ∈ P.carrier, ℓ z ≤ 1 := fun z hz ↦ by
        rw [hℓ_apply]; rw [hcarrier_eq] at hz; exact (hg_ge_norm t z).trans hz
      have hconv_eq : convexHull ℝ S_t = {x ∈ P.carrier | ∀ z ∈ P.carrier, ℓ z ≤ ℓ x} := by
        apply Subset.antisymm
        · refine convexHull_min ?_ ?_
          · rintro _ ⟨i, rfl⟩
            refine ⟨?_, fun z hz ↦ ?_⟩
            · rw [hP_conv]; exact subset_convexHull ℝ _ ⟨M.triVert t i, rfl⟩
            · dsimp; rw [hℓ_apply (canI1Pos (M.triVert t i)), hin_on_tri t i]; exact hℓ_le1 z hz
          · intro x₁ hx₁ x₂ hx₂ a b ha hb hab
            refine ⟨P.convex hx₁.1 hx₂.1 ha hb hab, fun z hz ↦ ?_⟩
            have h1 := hx₁.2 z hz; have h2 := hx₂.2 z hz
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            calc ℓ z = (a + b) * ℓ z := by rw [hab, one_mul]
              _ = a * ℓ z + b * ℓ z := add_mul a b (ℓ z)
              _ ≤ a * ℓ x₁ + b * ℓ x₂ :=
                  add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
        · rintro x ⟨hxP, hx_max⟩
          have hp0_mem : canI1Pos (M.triVert t 0) ∈ P.carrier := by
            rw [hP_conv]; exact subset_convexHull ℝ _ ⟨M.triVert t 0, rfl⟩
          have hge1 : 1 ≤ ⟪canI1TriNormal t, x⟫ := by
            have := hx_max _ hp0_mem
            rwa [hℓ_apply, hℓ_apply, hin_on_tri t 0] at this
          have hx_eq1 : ⟪canI1TriNormal t, x⟫ = 1 := le_antisymm (hℓ_le1 x hxP) hge1
          rw [hP_conv, convexHull_eq] at hxP
          obtain ⟨ι, s_f, w, q_f, hw₀, hw₁, hq_mem, hx_cm⟩ := hxP
          rw [Finset.centerMass_eq_of_sum_1 _ _ hw₁] at hx_cm
          subst hx_cm
          have hmem_St : ∀ j ∈ s_f, 0 < w j → q_f j ∈ S_t := by
            intro j hj hwj_pos
            obtain ⟨v, hv_qf⟩ := hq_mem j hj
            by_contra hv_not
            have hv_ne : ∀ i : Fin 3, M.triVert t i ≠ v := fun i h ↦
              hv_not ⟨i, (congrArg canI1Pos h).trans hv_qf⟩
            have hlt_v : ⟪canI1TriNormal t, q_f j⟫ < 1 := hv_qf ▸ hstrict_wall t v hv_ne
            have hlt_sum :
                (∑ m ∈ s_f, w m * ⟪canI1TriNormal t, q_f m⟫) < ∑ m ∈ s_f, w m * 1 := by
              refine Finset.sum_lt_sum (fun m hm ↦ ?_) ⟨j, hj, ?_⟩
              · obtain ⟨vm, hvm⟩ := hq_mem m hm
                exact mul_le_mul_of_nonneg_left (hvm ▸ hin_le1 t vm) (hw₀ m hm)
              · exact mul_lt_mul_of_pos_left hlt_v hwj_pos
            rw [inner_sum] at hx_eq1
            simp only [inner_smul_right] at hx_eq1
            rw [← Finset.sum_mul, hw₁, mul_one] at hlt_sum
            linarith
          let q' : ι → Euc 3 := fun j ↦ if 0 < w j then q_f j else canI1Pos (M.triVert t 0)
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
      rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
      set p0 := canI1Pos (M.triVert t 0)
      set u1 := canI1Pos (M.triVert t 1) - p0
      set u2 := canI1Pos (M.triVert t 2) - p0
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
          · exact Submodule.subset_span ⟨canI1Pos (M.triVert t 1), ⟨1, rfl⟩, rfl⟩
          · exact Submodule.subset_span ⟨canI1Pos (M.triVert t 2), ⟨2, rfl⟩, rfl⟩
      rw [hvspan_eq]
      have hli : LinearIndependent ℝ ![u1, u2] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg i
        rw [Fin.sum_univ_two] at hg
        dsimp at hg
        have hc12 : cross3 u1 u2 ≠ 0 := by
          intro hc0
          have hN_eq : cross3 (canI1Pos (M.triVert t 0)) (canI1Pos (M.triVert t 1)) +
              cross3 (canI1Pos (M.triVert t 1)) (canI1Pos (M.triVert t 2)) +
              cross3 (canI1Pos (M.triVert t 2)) (canI1Pos (M.triVert t 0)) =
              cross3 u1 u2 := by
            ext m; fin_cases m <;> simp [u1, u2, p0, cross3] <;> ring
          have hwt_0 : canI1TriNormal t = 0 := by
            dsimp [canI1TriNormal, faceNormalVec3]
            rw [hN_eq, hc0, smul_zero]
          have := hin_on_tri t 0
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
    { carrier := convexHull ℝ (Set.range fun i : Fin 3 ↦ canI1Pos (M.triVert t i))
      nonempty := ⟨canI1Pos (M.triVert t 0), subset_convexHull ℝ _ ⟨0, rfl⟩⟩
      isExposed := (hexposed_tri t).1
      finrank_add_one := (hexposed_tri t).2 }
  have hfacet_verts : ∀ t : M.Tri,
      (facetOfTri t).vertices = Finset.univ.image (fun i : Fin 3 ↦ eVert (M.triVert t i)) := by
    intro t
    ext u
    simp only [ConvexPolytope.Facet.mem_vertices_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hu_car
      obtain ⟨v, hv_eq⟩ := hv_mem_range u
      have hin1 : ⟪canI1TriNormal t, u.1⟫ = 1 := by
        have hconv_1 : convexHull ℝ (Set.range fun i : Fin 3 ↦ canI1Pos (M.triVert t i)) ⊆
            {z : Euc 3 | ⟪canI1TriNormal t, z⟫ = 1} := by
          refine convexHull_min ?_ ?_
          · rintro _ ⟨i, rfl⟩; exact hin_on_tri t i
          · intro x₁ hx₁ x₂ hx₂ a b _ _ hab
            show ⟪canI1TriNormal t, a • x₁ + b • x₂⟫ = 1
            rw [inner_add_right, inner_smul_right, inner_smul_right]
            change a * ⟪canI1TriNormal t, x₁⟫ + b * ⟪canI1TriNormal t, x₂⟫ = 1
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
    set m := F.vertices.card
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    let y₀ : Euc 3 := ∑ u ∈ F.vertices, (m : ℝ)⁻¹ • u.1
    have hy₀_F : y₀ ∈ F.carrier := by
      rw [F.carrier_eq_convexHull_vertices]
      refine (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ inv_nonneg.mpr hm_pos.le) ?_
        (fun u hu ↦ subset_convexHull ℝ _ ⟨u, hu, rfl⟩)
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne']
    have hy₀_g1 : canI1Gauge y₀ = 1 := hfrontier_gauge y₀ (F.subset_frontier hy₀_F)
    obtain ⟨t, hyt⟩ := Set.mem_iUnion.mp (hcone_univ ▸ Set.mem_univ y₀)
    have hin_y₀ : ⟪canI1TriNormal t, y₀⟫ = 1 := (hg_cone t y₀ hyt).symm.trans hy₀_g1
    have hsub_F : F.vertices ⊆ Finset.univ.image (fun i : Fin 3 ↦ eVert (M.triVert t i)) := by
      intro u huF
      by_contra hnot
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hnot
      obtain ⟨v, hv_eq⟩ := hv_mem_range u
      have hv_ne : ∀ i : Fin 3, M.triVert t i ≠ v := fun i h ↦
        hnot i (Subtype.ext (by simp [eVert, h, hv_eq]))
      have hlt_u : ⟪canI1TriNormal t, u.1⟫ < 1 := hv_eq ▸ hstrict_wall t v hv_ne
      have hsum_lt : ⟪canI1TriNormal t, y₀⟫ < 1 := by
        dsimp only [y₀]
        rw [inner_sum]
        have hlt_s : (∑ w ∈ F.vertices, (m : ℝ)⁻¹ * ⟪canI1TriNormal t, w.1⟫) <
            ∑ _ ∈ F.vertices, (m : ℝ)⁻¹ * 1 := by
          refine Finset.sum_lt_sum (fun w _ ↦ ?_) ⟨u, huF, ?_⟩
          · obtain ⟨vw, hvw⟩ := hv_mem_range w
            exact mul_le_mul_of_nonneg_left (hvw ▸ hin_le1 t vw) (inv_nonneg.mpr hm_pos.le)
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
      (eFacet t).carrier = convexHull ℝ (Set.range fun i : Fin 3 ↦ canI1Pos (M.triVert t i)) ∧
      (Subtype.val : P.Vertex → Euc 3) '' ((eFacet t).vertices : Set P.Vertex) =
        Set.range (fun i : Fin 3 ↦ canI1Pos (M.triVert t i)) := fun t ↦ by
    refine ⟨rfl, ?_⟩
    change (Subtype.val : P.Vertex → Euc 3) '' ((facetOfTri t).vertices : Set P.Vertex) = _
    rw [hfacet_verts t]
    ext z
    simp [eVert]
  have hcard_F : Fintype.card P.Facet = 80 := by
    rw [← Fintype.card_congr eFacet, (icosahedronMesh_counts_and_antipodal 1).2.1]
    exact v3_canonical_I1_f_split
  -- 4. $1$-skeleton adjacency, `IsSimplicialPolytope`, `120` edges, and central symmetry:
  have hadj_iff : ∀ u v : P.Vertex, P.oneSkeleton.Adj u v ↔
      ∃ (t : M.Tri) (i j : Fin 3), i ≠ j ∧
        canI1Pos (M.triVert t i) = u.1 ∧ canI1Pos (M.triVert t j) = v.1 := by
    intro u v
    constructor
    · intro hadj
      let mid : Euc 3 := (1 / 2 : ℝ) • u.1 + (1 / 2 : ℝ) • v.1
      have hmid_seg : mid ∈ segment ℝ u.1 v.1 :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
      have hmid_fr : mid ∈ frontier P.carrier := P.edge_subset_frontier (by decide) hadj hmid_seg
      have hmid_g1 : canI1Gauge mid = 1 := hfrontier_gauge mid hmid_fr
      obtain ⟨t, hmt⟩ := Set.mem_iUnion.mp (hcone_univ ▸ Set.mem_univ mid)
      have hin_mid : ⟪canI1TriNormal t, mid⟫ = 1 := (hg_cone t mid hmt).symm.trans hmid_g1
      obtain ⟨vu, hvu⟩ := hv_mem_range u
      obtain ⟨vv, hvv⟩ := hv_mem_range v
      have hle_u : ⟪canI1TriNormal t, u.1⟫ ≤ 1 := hvu ▸ hin_le1 t vu
      have hle_v : ⟪canI1TriNormal t, v.1⟫ ≤ 1 := hvv ▸ hin_le1 t vv
      dsimp only [mid] at hin_mid
      rw [inner_add_right, inner_smul_right, inner_smul_right] at hin_mid
      have hu_eq1 : ⟪canI1TriNormal t, u.1⟫ = 1 := by linarith
      have hv_eq1 : ⟪canI1TriNormal t, v.1⟫ = 1 := by linarith
      have hmem_u : ∃ i : Fin 3, M.triVert t i = vu := by
        by_contra hno; push Not at hno
        have := hstrict_wall t vu hno; rw [hvu] at this; linarith
      have hmem_v : ∃ j : Fin 3, M.triVert t j = vv := by
        by_contra hno; push Not at hno
        have := hstrict_wall t vv hno; rw [hvv] at this; linarith
      obtain ⟨i, hi⟩ := hmem_u
      obtain ⟨j, hj⟩ := hmem_v
      have hij : i ≠ j := fun h ↦ hadj.1 (Subtype.ext (by rw [← hvu, ← hi, h, hj, hvv]))
      exact ⟨t, i, j, hij, (congrArg canI1Pos hi).trans hvu, (congrArg canI1Pos hj).trans hvv⟩
    · rintro ⟨t, i, j, hij, hi_u, hj_v⟩
      have huv_ne : u ≠ v := fun h ↦
        hij (M.basic_props.1 t (hcanI1Pos_inj
          (hi_u.trans ((congrArg Subtype.val h).trans hj_v.symm))))
      refine ⟨huv_ne, fun _ ↦ ?_⟩
      obtain ⟨s, hor_s⟩ : ∃ s : Fin 3,
          (i = nextFin3 s ∧ j = prevFin3 s) ∨ (i = prevFin3 s ∧ j = nextFin3 s) :=
        (by decide : ∀ x y : Fin 3, x ≠ y → ∃ s : Fin 3,
          (x = nextFin3 s ∧ y = prevFin3 s) ∨ (x = prevFin3 s ∧ y = nextFin3 s)) i j hij
      set t' := (M.twin (t, s)).1
      let w_e : Euc 3 := (1 / 2 : ℝ) • (canI1TriNormal t + canI1TriNormal t')
      let ℓ_e : Euc 3 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Euc 3) w_e
      have hℓ_e : ∀ z : Euc 3,
          ℓ_e z = (1 / 2 : ℝ) * (⟪canI1TriNormal t, z⟫ + ⟪canI1TriNormal t', z⟫) := fun z ↦ by
        change ⟪w_e, z⟫ = _
        dsimp only [w_e]; rw [real_inner_smul_left, inner_add_left]
      have hu_t' : ⟪canI1TriNormal t', u.1⟫ = 1 := by
        rw [← hi_u]
        rcases hor_s with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rw [← M.twin_dst (t, s)]; exact hin_on_tri t' _
        · rw [← M.twin_src (t, s)]; exact hin_on_tri t' _
      have hv_t' : ⟪canI1TriNormal t', v.1⟫ = 1 := by
        rw [← hj_v]
        rcases hor_s with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · rw [← M.twin_src (t, s)]; exact hin_on_tri t' _
        · rw [← M.twin_dst (t, s)]; exact hin_on_tri t' _
      have hℓ_le1 : ∀ z ∈ P.carrier, ℓ_e z ≤ 1 := fun z hz ↦ by
        rw [hℓ_e]; rw [hcarrier_eq] at hz
        linarith [(hg_ge_norm t z).trans hz, (hg_ge_norm t' z).trans hz]
      refine ⟨ℓ_e, Subset.antisymm ?_ ?_⟩
      · rw [← convexHull_pair]
        refine convexHull_min ?_ ?_
        · rintro _ (rfl | rfl)
          · exact ⟨u.2.1, fun z hz ↦ by
              rw [hℓ_e u.1, ← hi_u, hin_on_tri t i, hi_u, hu_t']; linarith [hℓ_le1 z hz]⟩
          · exact ⟨v.2.1, fun z hz ↦ by
              rw [hℓ_e v.1, ← hj_v, hin_on_tri t j, hj_v, hv_t']; linarith [hℓ_le1 z hz]⟩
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
          rw [hℓ_e u.1, ← hi_u, hin_on_tri t i, hi_u, hu_t'] at this
          linarith
        have heq_e : ℓ_e x = 1 := le_antisymm (hℓ_le1 x hxP) hge1
        rw [hP_conv, convexHull_eq] at hxP
        obtain ⟨ι, s_f, w, q_f, hw₀, hw₁, hq_mem, hx_cm⟩ := hxP
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw₁] at hx_cm
        subst hx_cm
        have hmem_uv : ∀ m ∈ s_f, 0 < w m → q_f m ∈ ({u.1, v.1} : Set (Euc 3)) := by
          intro m hm hwm
          obtain ⟨vm, hvm_qf⟩ := hq_mem m hm
          by_contra hnot_uv
          rw [← hvm_qf] at hnot_uv
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot_uv
          have hnot_both : ¬ ((∃ a, M.triVert t a = vm) ∧ (∃ b, M.triVert t' b = vm)) := by
            rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
            have ha_ne_s : a ≠ s := by
              rintro rfl
              have hno_t' : ∀ k : Fin 3, M.triVert t' k ≠ M.triVert t a := by
                intro k hk
                have hinv := M.twin_involutive (t, a)
                have hlt_m := (M.meshGauge_cramer_and_basic hac_M).2.2.2.2.2.2.2 (M.twin (t, a))
                rw [hinv] at hlt_m
                have heq1_m : ⟪M.triNormal t', M.pos (M.triVert t' k)⟫ = 1 := by
                  have hc_k : M.pos (M.triVert t' k) ∈ M.triCone t' :=
                    (hcone_both t' _).1.mpr
                      ⟨fun r ↦ if r = k then 1 else 0,
                       fun r ↦ by dsimp; split_ifs <;> norm_num,
                       by simp [Finset.sum_ite_eq']⟩
                  rw [← (hcone_both t' _).2 hc_k,
                    (M.meshGauge_cramer_and_basic hac_M).2.2.2.2.2.1]
                rw [hk] at heq1_m
                linarith
              exact hno_t' b (hb.trans ha.symm)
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
            by_cases hmt_in : ∃ a, M.triVert t a = vm
            · have hno_t' : ∀ b, M.triVert t' b ≠ vm :=
                fun b hb ↦ hnot_both ⟨hmt_in, ⟨b, hb⟩⟩
              linarith [hin_le1 t vm, hstrict_wall t' vm hno_t']
            · push Not at hmt_in
              linarith [hstrict_wall t vm hmt_in, hin_le1 t' vm]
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
  -- Edge count `120` via `2 * |E| = 3 * |F| = 240` (`dim3_edge_incident_facets_card`):
  have hcard_E : P.oneSkeleton.edgeFinset.card = 120 := by
    classical
    let inc : P.Facet → Sym2 P.Vertex → Prop := fun F e ↦
      ∀ v ∈ e, v ∈ F.vertices
    have hsum_e : ∑ e ∈ P.oneSkeleton.edgeFinset,
        (P.facets.filter (fun F ↦ inc F e)).card = 2 * P.oneSkeleton.edgeFinset.card := by
      have heach2 : ∀ e ∈ P.oneSkeleton.edgeFinset,
          (P.facets.filter (fun F ↦ inc F e)).card = 2 := by
        intro e he
        induction e using Sym2.ind with
        | _ a b =>
          have hadj : P.oneSkeleton.Adj a b := P.oneSkeleton.mem_edgeFinset.mp he
          have heq_f : P.facets.filter (fun F ↦ inc F s(a, b)) =
              P.facets.filter (fun F ↦ a ∈ F.vertices ∧ b ∈ F.vertices) := by
            ext F
            simp only [Finset.mem_filter]
            exact ⟨fun ⟨hF, h⟩ ↦ ⟨hF, h a (Sym2.mem_iff.mpr (Or.inl rfl)),
              h b (Sym2.mem_iff.mpr (Or.inr rfl))⟩,
              fun ⟨hF, ha, hb⟩ ↦ ⟨hF, fun v hv ↦
                (Sym2.mem_iff.mp hv).elim (fun e ↦ e ▸ ha) (fun e ↦ e ▸ hb)⟩⟩
          rw [heq_f]
          exact dim3_edge_incident_facets_card P hadj
      rw [Finset.sum_congr rfl heach2, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum_F : ∑ F ∈ P.facets,
        (P.oneSkeleton.edgeFinset.filter (fun e ↦ inc F e)).card = 3 * Fintype.card P.Facet := by
      have heach3 : ∀ F : P.Facet,
          (P.oneSkeleton.edgeFinset.filter (fun e ↦ inc F e)).card = 3 := fun F ↦ by
        obtain ⟨t, rfl⟩ := eFacet.surjective F
        set v0 := eVert (M.triVert t 0)
        set v1 := eVert (M.triVert t 1)
        set v2 := eVert (M.triVert t 2)
        have h01 : v0 ≠ v1 := eVert.injective.ne ((M.basic_props.1 t).ne (by decide))
        have h12 : v1 ≠ v2 := eVert.injective.ne ((M.basic_props.1 t).ne (by decide))
        have h20 : v2 ≠ v0 := eVert.injective.ne ((M.basic_props.1 t).ne (by decide))
        have hfv : (eFacet t).vertices = {v0, v1, v2} := by
          change (facetOfTri t).vertices = {v0, v1, v2}
          rw [hfacet_verts t]
          ext w
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨i, rfl⟩
            rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) i with rfl | rfl | rfl <;>
              simp [v0, v1, v2]
          · rintro (rfl | rfl | rfl)
            · exact ⟨0, rfl⟩
            · exact ⟨1, rfl⟩
            · exact ⟨2, rfl⟩
        have hf_eq : P.oneSkeleton.edgeFinset.filter (fun e ↦ inc (eFacet t) e) =
            {s(v0, v1), s(v1, v2), s(v2, v0)} := by
          ext e
          induction e using Sym2.ind with
          | _ a b =>
            have hinc_iff : inc (eFacet t) s(a, b) ↔
                a ∈ ({v0, v1, v2} : Finset P.Vertex) ∧ b ∈ ({v0, v1, v2} : Finset P.Vertex) := by
              change (∀ v, v ∈ s(a, b) → v ∈ (eFacet t).vertices) ↔ _
              simp only [Sym2.mem_iff, hfv]
              exact ⟨fun h ↦ ⟨h a (Or.inl rfl), h b (Or.inr rfl)⟩,
                fun ⟨ha, hb⟩ v hv ↦ hv.elim (fun h ↦ h ▸ ha) (fun h ↦ h ▸ hb)⟩
            rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hinc_iff]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hadj, ha, hb⟩
              have hab := hadj.ne
              rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
              · exact (hab rfl).elim
              · exact Or.inl rfl
              · exact Or.inr (Or.inr Sym2.eq_swap)
              · exact Or.inl Sym2.eq_swap
              · exact (hab rfl).elim
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · exact Or.inr (Or.inl Sym2.eq_swap)
              · exact (hab rfl).elim
            · have hadj01 : P.oneSkeleton.Adj v0 v1 :=
                (hSimp (eFacet t)).2 v0 (by rw [hfv]; simp) v1 (by rw [hfv]; simp) h01
              have hadj12 : P.oneSkeleton.Adj v1 v2 :=
                (hSimp (eFacet t)).2 v1 (by rw [hfv]; simp) v2 (by rw [hfv]; simp) h12
              have hadj20 : P.oneSkeleton.Adj v2 v0 :=
                (hSimp (eFacet t)).2 v2 (by rw [hfv]; simp) v0 (by rw [hfv]; simp) h20
              intro hmem
              rcases hmem with h | h | h
              · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨hadj01, Or.inl rfl, Or.inr (Or.inl rfl)⟩
                · exact ⟨hadj01.symm, Or.inr (Or.inl rfl), Or.inl rfl⟩
              · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨hadj12, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
                · exact ⟨hadj12.symm, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
              · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨hadj20, Or.inr (Or.inr rfl), Or.inl rfl⟩
                · exact ⟨hadj20.symm, Or.inl rfl, Or.inr (Or.inr rfl)⟩
        rw [hf_eq]
        have hne1 : s(v0, v1) ∉ ({s(v1, v2), s(v2, v0)} : Finset (Sym2 P.Vertex)) := by
          rw [Finset.mem_insert, Finset.mem_singleton]
          rintro (h | h)
          · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact h01 h1
            · exact h20 h1.symm
          · rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact h20 h1.symm
            · exact h12 h2
        have hne2 : s(v1, v2) ≠ s(v2, v0) := fun h ↦ by
          rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact h12 h1
          · exact h01 h1.symm
        rw [Finset.card_insert_of_notMem hne1,
          Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hne2), Finset.card_singleton]
      change ∑ F : P.Facet, (P.oneSkeleton.edgeFinset.filter (fun e ↦ inc F e)).card = _
      rw [Finset.sum_congr rfl fun F _ ↦ heach3 F, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, mul_comm]
    have hswap : (∑ F ∈ P.facets, (P.oneSkeleton.edgeFinset.filter (fun e ↦ inc F e)).card) =
        ∑ e ∈ P.oneSkeleton.edgeFinset, (P.facets.filter (fun F ↦ inc F e)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    rw [hsum_F, hsum_e, hcard_F] at hswap
    omega
  -- Central inversion symmetry `x ∈ P.carrier ↔ -x ∈ P.carrier`:
  have hantip_car : ∀ x : Euc 3, x ∈ P.carrier ↔ -x ∈ P.carrier := by
    have himp : ∀ z : Euc 3, z ∈ P.carrier → -z ∈ P.carrier := by
      intro z hz
      rw [hP_conv, convexHull_eq] at hz ⊢
      obtain ⟨ι, s, w, q, hw0, hw1, hq, rfl⟩ := hz
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
      have hneg_sum : -(∑ i ∈ s, w i • q i) = ∑ i ∈ s, w i • (-q i) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ (smul_neg (w i) (q i)).symm
      rw [hneg_sum, ← Finset.centerMass_eq_of_sum_1 _ _ hw1]
      refine ⟨ι, s, w, fun i ↦ -q i, hw0, hw1, fun i hi ↦ ?_, rfl⟩
      obtain ⟨v, hv⟩ := hq i hi
      obtain ⟨v', hv'⟩ := icoPos0_canI1_aux.2.2.2.2 v
      exact ⟨v', hv'.trans (congrArg Neg.neg hv)⟩
    exact fun x ↦ ⟨himp x, fun hx ↦ neg_neg x ▸ himp (-x) hx⟩
  exact ⟨hcarrier_eq, h0_int, hverts_eq, hcard_V, ⟨eFacet, heFacet_props⟩, hcard_F,
    hadj_iff, hSimp, hcard_E, hantip_car⟩

/-! ### 5. Unit Midsphere Tangency (`canonicalIcosahedronI1_midsphere`) & Delaunay Structure -/

/-- Edge tangency-point assignment `Sym2 canonicalIcosahedronI1.Vertex → Euc 3` via orthogonal
projection foot `edgeFoot`. -/
noncomputable def canI1TangencyPoint : Sym2 canonicalIcosahedronI1.Vertex → Euc 3 :=
  Sym2.lift ⟨fun u v ↦ edgeFoot u.1 v.1, fun u v ↦ (edgeFoot_props u.1 v.1).1⟩

/-- Tangent-length evaluation on `(icosahedronMesh 1).Vert`: `canI1TanU` on `Sum.inl i` and
`canI1TanW` on `Sum.inr e`. -/
noncomputable def canI1TanOf : (icosahedronMesh 1).Vert → ℝ
  | Sum.inl _ => canI1TanU
  | Sum.inr _ => canI1TanW

/-- Exact edge-orbit inner products and unit-sphere segment tangency across all `120` edges of
`canonicalIcosahedronI1` (`L1017–1028`). -/
theorem canonicalIcosahedronI1_edge_tangency :
    let P := canonicalIcosahedronI1
    let M := icosahedronMesh 1
    (∀ (t : M.Tri) (i j : Fin 3), i ≠ j →
      let u := M.triVert t i
      let v := M.triVert t j
      ⟪canI1Pos u, canI1Pos v⟫ = 1 - canI1TanOf u * canI1TanOf v ∧
      ‖canI1Pos v - canI1Pos u‖ = canI1TanOf u + canI1TanOf v ∧
      edgeFoot (canI1Pos u) (canI1Pos v) ∈ openSegment ℝ (canI1Pos u) (canI1Pos v) ∧
      ‖edgeFoot (canI1Pos u) (canI1Pos v)‖ = 1) ∧
    (∀ ⦃u v : P.Vertex⦄, P.oneSkeleton.Adj u v →
      canI1TangencyPoint s(u, v) ∈ Metric.sphere (0 : Euc 3) 1 ∧
      canI1TangencyPoint s(u, v) ∈ openSegment ℝ u.1 v.1 ∧
      canI1TangencyPoint s(u, v) ∈ affineSpan ℝ ({u.1, v.1} : Set (Euc 3)) ∧
      ⟪canI1TangencyPoint s(u, v) - 0, v.1 - u.1⟫ = 0) ∧
    (∑ e ∈ P.oneSkeleton.edgeFinset, (canI1TangencyPoint e - (0 : Euc 3)) = 0) := by
  set P := canonicalIcosahedronI1
  set M := icosahedronMesh 1
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hcosa_eq := canI1_trig_and_radical_props.2.2.1
  have hcos_pi5 := canI1_trig_and_radical_props.2.2.2.2.2.1
  have hR2_one_tW := canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR1_one_tU := canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htU_pos := canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htU_lt_tW := canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htW_pos : 0 < canI1TanW := lt_trans htU_pos htU_lt_tW
  have hprod_UW :=
    canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hprod_WW :=
    canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcosa_pos : 0 < Real.cos canI1Alpha := by rw [hcosa_eq]; positivity
  have h2cosa_sq : 2 * Real.cos canI1Alpha ^ 2 = 1 + (Real.sqrt 5)⁻¹ := by
    rw [hcosa_eq, Real.sq_sqrt (by positivity)]
    field_simp [hsq5_pos.ne']; ring_nf; rw [hsq5_sq]; ring
  have hsum_norm := icoPos0_canI1_aux.2.2.1
  have hsubPos_s : ∀ s : Fin 20 × Fin 3,
      M.pos (Sum.inr (icosahedronMesh0.toEdgeCanon s) : M.Vert) =
        (2 * Real.cos canI1Alpha)⁻¹ •
          (icoPos0 (rawIcoTri0 s.1 (nextFin3 s.2)) + icoPos0 (rawIcoTri0 s.1 (prevFin3 s.2))) := by
    intro s
    have h1 := icosahedronMesh0.subdivide_canon_and_pos.2.2.2.1 s
    change icosahedronMesh0.subPos (Sum.inr (icosahedronMesh0.toEdgeCanon s)) = _
    rw [h1]
    dsimp [icosahedronMesh0, SphericalTriMesh.unitMidpoint]
    rw [hsum_norm s.1 (nextFin3 s.2) (prevFin3 s.2)
      ((by decide : ∀ x : Fin 3, nextFin3 x ≠ prevFin3 x) s.2)]
  -- Norm-squared `‖canI1Pos v‖ ^ 2 = 1 + canI1TanOf v ^ 2` for all `v : M.Vert`:
  have htan_pos : ∀ v : M.Vert, 0 < canI1TanOf v := by
    rintro (i | e)
    · exact htU_pos
    · exact htW_pos
  have hnorm_sq_v : ∀ v : M.Vert, ‖canI1Pos v‖ ^ 2 = 1 ^ 2 * (1 + canI1TanOf v ^ 2) := by
    rintro (i | e)
    · dsimp [canI1Pos, canI1Rad, canI1TanOf]
      rw [norm_smul, Real.norm_eq_abs, M.pos_norm (Sum.inl i), mul_one, sq_abs, one_pow, one_mul,
        hR1_one_tU]
    · dsimp [canI1Pos, canI1Rad, canI1TanOf]
      rw [norm_smul, Real.norm_eq_abs, M.pos_norm (Sum.inr e), mul_one, sq_abs, one_pow, one_mul,
        hR2_one_tW]
  -- Two basic spherical inner-product evaluations on `I_0` (`W-W` and `U-W`):
  have hin_WW : ∀ (τ : Fin 20) (a b : Fin 3), a ≠ b →
      ⟪M.pos (Sum.inr (icosahedronMesh0.toEdgeCanon (τ, a)) : M.Vert),
        M.pos (Sum.inr (icosahedronMesh0.toEdgeCanon (τ, b)) : M.Vert)⟫ =
          Real.cos (Real.pi / 5) := by
    intro τ a b hab
    erw [hsubPos_s (τ, a), hsubPos_s (τ, b)]
    rw [real_inner_smul_left, inner_smul_right, hcos_pi5]
    have hdot_sum : ⟪icoPos0 (rawIcoTri0 τ (nextFin3 a)) + icoPos0 (rawIcoTri0 τ (prevFin3 a)),
        icoPos0 (rawIcoTri0 τ (nextFin3 b)) + icoPos0 (rawIcoTri0 τ (prevFin3 b))⟫ =
        1 + 3 * (Real.sqrt 5)⁻¹ := by
      fin_cases a <;> fin_cases b <;> try exact (hab rfl).elim
      all_goals
        dsimp [nextFin3, prevFin3]
        rw [inner_add_left, inner_add_right, inner_add_right]
        rw [real_inner_self_eq_norm_sq, icoPos0_verified_props.1 _, one_pow]
        repeat first
          | rw [icoPos0_verified_props.2.2.2.1 τ 0 1 (by decide)]
          | rw [icoPos0_verified_props.2.2.2.1 τ 1 0 (by decide)]
          | rw [icoPos0_verified_props.2.2.2.1 τ 0 2 (by decide)]
          | rw [icoPos0_verified_props.2.2.2.1 τ 2 0 (by decide)]
          | rw [icoPos0_verified_props.2.2.2.1 τ 1 2 (by decide)]
          | rw [icoPos0_verified_props.2.2.2.1 τ 2 1 (by decide)]
        ring
    rw [hdot_sum]
    have h4c : (2 * Real.cos canI1Alpha)⁻¹ * ((2 * Real.cos canI1Alpha)⁻¹ *
        (1 + 3 * (Real.sqrt 5)⁻¹)) =
        (1 + 3 * (Real.sqrt 5)⁻¹) / (4 * Real.cos canI1Alpha ^ 2) := by ring
    rw [h4c, show 4 * Real.cos canI1Alpha ^ 2 = 2 * (2 * Real.cos canI1Alpha ^ 2) by ring,
      h2cosa_sq]
    have hden_ne : 2 * (1 + (Real.sqrt 5)⁻¹) ≠ 0 := by positivity
    field_simp [hden_ne, hsq5_pos.ne']
    ring_nf; rw [hsq5_sq]; ring
  have hin_UW : ∀ (τ : Fin 20) (c s : Fin 3), s ≠ c →
      ⟪M.pos (Sum.inl (rawIcoTri0 τ c) : M.Vert),
        M.pos (Sum.inr (icosahedronMesh0.toEdgeCanon (τ, s)) : M.Vert)⟫ = Real.cos canI1Alpha := by
    intro τ c s hsc
    erw [hsubPos_s (τ, s)]
    rw [inner_smul_right]
    change (2 * Real.cos canI1Alpha)⁻¹ *
      ⟪icoPos0 (rawIcoTri0 τ c),
        icoPos0 (rawIcoTri0 τ (nextFin3 s)) + icoPos0 (rawIcoTri0 τ (prevFin3 s))⟫ = _
    have hdot_uw : ⟪icoPos0 (rawIcoTri0 τ c),
        icoPos0 (rawIcoTri0 τ (nextFin3 s)) + icoPos0 (rawIcoTri0 τ (prevFin3 s))⟫ =
        1 + (Real.sqrt 5)⁻¹ := by
      rw [← sub_eq_zero]
      fin_cases c <;> fin_cases s <;> try exact (hsc rfl).elim
      all_goals
        dsimp [nextFin3, prevFin3]
        rw [inner_add_right]
        repeat first
          | rw [icoPos0_verified_props.2.2.2.1 τ 0 1 (by decide)]
          | rw [icoPos0_verified_props.2.2.2.1 τ 1 0 (by decide)]
          | rw [icoPos0_verified_props.2.2.2.1 τ 0 2 (by decide)]
          | rw [icoPos0_verified_props.2.2.2.1 τ 2 0 (by decide)]
          | rw [icoPos0_verified_props.2.2.2.1 τ 1 2 (by decide)]
          | rw [icoPos0_verified_props.2.2.2.1 τ 2 1 (by decide)]
          | rw [real_inner_self_eq_norm_sq, icoPos0_verified_props.1 _, one_pow]
        ring
    rw [hdot_uw, ← h2cosa_sq]
    field_simp [hcosa_pos.ne']
  -- 1. Inner product `⟪canI1Pos u, canI1Pos v⟫ = 1 - canI1TanOf u * canI1TanOf v` on mesh edges:
  have hmesh_edge : ∀ (t : M.Tri) (i j : Fin 3), i ≠ j →
      let u := M.triVert t i
      let v := M.triVert t j
      ⟪canI1Pos u, canI1Pos v⟫ = 1 - canI1TanOf u * canI1TanOf v ∧
      ‖canI1Pos v - canI1Pos u‖ = canI1TanOf u + canI1TanOf v ∧
      edgeFoot (canI1Pos u) (canI1Pos v) ∈ openSegment ℝ (canI1Pos u) (canI1Pos v) ∧
      ‖edgeFoot (canI1Pos u) (canI1Pos v)‖ = 1 := by
    intro t i j hij
    set u := M.triVert t i
    set v := M.triVert t j
    have hin_uv : ⟪canI1Pos u, canI1Pos v⟫ = 1 - canI1TanOf u * canI1TanOf v := by
      rcases t with ⟨τ0, c | ⟨⟩⟩
      · -- Corner triangle `(τ0, Sum.inl c)`:
        let τ : Fin 20 := τ0
        have hed : ∀ a : Fin 3, a ≠ c → ∃ s : Fin 3, s ≠ c ∧
            M.triVert (τ0, Sum.inl c) a =
              (Sum.inr (icosahedronMesh0.toEdgeCanon (τ, s)) : M.Vert) := fun a hac ↦ by
          by_cases han : a = nextFin3 c
          · subst han
            refine ⟨prevFin3 c, (by decide : ∀ x : Fin 3, prevFin3 x ≠ x) c, ?_⟩
            change icosahedronMesh0.subTriVert (τ, Sum.inl c) (nextFin3 c) = _
            have hnc : nextFin3 c ≠ c := (by decide : ∀ x : Fin 3, nextFin3 x ≠ x) c
            simp only [SphericalTriMesh.subTriVert, hnc, ↓reduceIte]
            rfl
          · have hap : a = prevFin3 c :=
              (by decide : ∀ x y : Fin 3, x ≠ y → x ≠ nextFin3 y → x = prevFin3 y) a c hac han
            subst hap
            refine ⟨nextFin3 c, (by decide : ∀ x : Fin 3, nextFin3 x ≠ x) c, ?_⟩
            change icosahedronMesh0.subTriVert (τ, Sum.inl c) (prevFin3 c) = _
            have hpc : prevFin3 c ≠ c := (by decide : ∀ x : Fin 3, prevFin3 x ≠ x) c
            have hpn : prevFin3 c ≠ nextFin3 c :=
              (by decide : ∀ x : Fin 3, prevFin3 x ≠ nextFin3 x) c
            simp only [SphericalTriMesh.subTriVert, hpc, hpn, ↓reduceIte]
            rfl
        have hvc : M.triVert (τ0, Sum.inl c) c = (Sum.inl (rawIcoTri0 τ c) : M.Vert) := by
          change icosahedronMesh0.subTriVert (τ, Sum.inl c) c = _
          simp only [SphericalTriMesh.subTriVert, ↓reduceIte]
          rfl
        by_cases hic : i = c
        · have hjc : j ≠ c := fun h ↦ hij (hic.trans h.symm)
          obtain ⟨s, hsc, hvs⟩ := hed j hjc
          have hui : u = (Sum.inl (rawIcoTri0 τ c) : M.Vert) := by dsimp [u]; rw [hic]; exact hvc
          have hvj : v = (Sum.inr (icosahedronMesh0.toEdgeCanon (τ, s)) : M.Vert) := hvs
          rw [hui, hvj]
          dsimp [canI1Pos, canI1Rad, canI1TanOf]
          rw [real_inner_smul_left, inner_smul_right]
          erw [hin_UW τ c s hsc]
          linarith [hprod_UW]
        · by_cases hjc : j = c
          · obtain ⟨s, hsc, hus⟩ := hed i hic
            have hui : u = (Sum.inr (icosahedronMesh0.toEdgeCanon (τ, s)) : M.Vert) := hus
            have hvj : v = (Sum.inl (rawIcoTri0 τ c) : M.Vert) := by dsimp [v]; rw [hjc]; exact hvc
            rw [hui, hvj]
            dsimp [canI1Pos, canI1Rad, canI1TanOf]
            rw [real_inner_smul_left, inner_smul_right, real_inner_comm]
            erw [hin_UW τ c s hsc]
            linarith [hprod_UW]
          · obtain ⟨s₁, hs₁c, hus⟩ := hed i hic
            obtain ⟨s₂, hs₂c, hvs⟩ := hed j hjc
            have hs_ne : s₁ ≠ s₂ := fun h ↦ by
              have hveq : M.triVert (τ0, Sum.inl c) i = M.triVert (τ0, Sum.inl c) j := by
                rw [hus, hvs, h]
              exact hij (M.basic_props.1 _ hveq)
            have hui : u = (Sum.inr (icosahedronMesh0.toEdgeCanon (τ, s₁)) : M.Vert) := hus
            have hvj : v = (Sum.inr (icosahedronMesh0.toEdgeCanon (τ, s₂)) : M.Vert) := hvs
            rw [hui, hvj]
            dsimp [canI1Pos, canI1Rad, canI1TanOf]
            rw [real_inner_smul_left, inner_smul_right]
            erw [hin_WW τ s₁ s₂ hs_ne]
            linarith [hprod_WW]
      · -- Central triangle `(τ0, Sum.inr ())`:
        let τ : Fin 20 := τ0
        have hui : u = (Sum.inr (icosahedronMesh0.toEdgeCanon (τ, i)) : M.Vert) := rfl
        have hvj : v = (Sum.inr (icosahedronMesh0.toEdgeCanon (τ, j)) : M.Vert) := rfl
        rw [hui, hvj]
        dsimp [canI1Pos, canI1Rad, canI1TanOf]
        rw [real_inner_smul_left, inner_smul_right]
        erw [hin_WW τ i j hij]
        linarith [hprod_WW]
    obtain ⟨hdiff, _, hopen, hnorm1, _, _⟩ := edgeFoot_of_tangent_norms
      one_pos (htan_pos u) (htan_pos v) (hnorm_sq_v u) (hnorm_sq_v v)
      (by rw [one_pow, one_mul]; exact hin_uv)
    rw [one_mul] at hdiff
    exact ⟨hin_uv, hdiff, hopen, hnorm1⟩
  -- 2. Transfer to `P.oneSkeleton.Adj`:
  have hstr := canonicalIcosahedronI1_structure
  have hadj_iff := hstr.2.2.2.2.2.2.1
  have hadj_props : ∀ ⦃u v : P.Vertex⦄, P.oneSkeleton.Adj u v →
      canI1TangencyPoint s(u, v) ∈ Metric.sphere (0 : Euc 3) 1 ∧
      canI1TangencyPoint s(u, v) ∈ openSegment ℝ u.1 v.1 ∧
      canI1TangencyPoint s(u, v) ∈ affineSpan ℝ ({u.1, v.1} : Set (Euc 3)) ∧
      ⟪canI1TangencyPoint s(u, v) - 0, v.1 - u.1⟫ = 0 := by
    intro u v hadj
    obtain ⟨t, i, j, hij, hi_u, hj_v⟩ := (hadj_iff u v).mp hadj
    obtain ⟨_, _, hopen, hnorm1⟩ := hmesh_edge t i j hij
    rw [hi_u, hj_v] at hopen hnorm1
    have hval : canI1TangencyPoint s(u, v) = edgeFoot u.1 v.1 := rfl
    have hne_val : u.1 ≠ v.1 := Subtype.coe_ne_coe.mpr hadj.ne
    obtain ⟨haff, horth⟩ := (edgeFoot_props u.1 v.1).2.2 hne_val
    rw [hval, sub_zero]
    refine ⟨?_, hopen, haff, horth⟩
    rw [Metric.mem_sphere, dist_zero_right]
    exact hnorm1
  -- 3. Antipodal centroid balancing `∑ e ∈ edgeFinset, (canI1TangencyPoint e - 0) = 0`:
  have hbal : ∑ e ∈ P.oneSkeleton.edgeFinset, (canI1TangencyPoint e - (0 : Euc 3)) = 0 := by
    let negLie : Euc 3 ≃ₗᵢ[ℝ] Euc 3 :=
      { toLinearEquiv := LinearEquiv.neg ℝ
        norm_map' := norm_neg }
    have hneg_car : (negLie.toAffineIsometryEquiv : Euc 3 → Euc 3) '' P.carrier = P.carrier := by
      ext x
      simp only [Set.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        change -y ∈ P.carrier
        exact (hstr.2.2.2.2.2.2.2.2.2 y).mp hy
      · intro hx
        refine ⟨-x, (hstr.2.2.2.2.2.2.2.2.2 x).mp hx, ?_⟩
        change -(-x) = x
        exact neg_neg x
    let g_neg : PolytopeSymmetry P := ⟨negLie.toAffineIsometryEquiv, hneg_car⟩
    let φ : Equiv.Perm P.Vertex := g_neg.toPerm
    have hφ_val : ∀ u : P.Vertex, (φ u).1 = -u.1 := fun _ ↦ rfl
    have hφ_edge_mem : ∀ e ∈ P.oneSkeleton.edgeFinset,
        e.map φ ∈ P.oneSkeleton.edgeFinset := by
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [SimpleGraph.mem_edgeFinset] at he ⊢
        exact (g_neg.toPerm_adj_iff a b).mpr he
    have hφ_inv : ∀ u : P.Vertex, φ (φ u) = u := fun u ↦
      Subtype.ext (by rw [hφ_val, hφ_val, neg_neg])
    have hφ_edge_inv : ∀ e : Sym2 P.Vertex, (e.map φ).map φ = e := fun e ↦ by
      induction e using Sym2.ind with
      | _ a b => simp [hφ_inv]
    have htan_neg : ∀ e : Sym2 P.Vertex,
        canI1TangencyPoint (e.map φ) = -canI1TangencyPoint e := fun e ↦ by
      induction e using Sym2.ind with
      | _ a b =>
        change edgeFoot (-a.1) (-b.1) = -edgeFoot a.1 b.1
        exact (edgeFoot_props a.1 b.1).2.1
    set S_sum := ∑ e ∈ P.oneSkeleton.edgeFinset, canI1TangencyPoint e
    have hsum_neg : S_sum = -S_sum := by
      have hbij : (∑ e ∈ P.oneSkeleton.edgeFinset, canI1TangencyPoint e) =
          ∑ e ∈ P.oneSkeleton.edgeFinset, canI1TangencyPoint (e.map φ) := by
        refine Finset.sum_bij (fun e _ ↦ e.map φ) hφ_edge_mem
          (fun e₁ _ e₂ _ h ↦ ?_)
          (fun e he ↦ ⟨e.map φ, hφ_edge_mem e he, hφ_edge_inv e⟩)
          (fun e _ ↦ by rw [hφ_edge_inv])
        have h1 := congrArg (Sym2.map φ) h
        rwa [hφ_edge_inv, hφ_edge_inv] at h1
      dsimp [S_sum]
      conv_lhs => rw [hbij]
      rw [Finset.sum_congr rfl fun e _ ↦ htan_neg e, Finset.sum_neg_distrib]
    have hS0 : S_sum = 0 := by
      ext k
      have hk := congrArg (fun x : Euc 3 ↦ x.ofLp k) hsum_neg
      simp only [PiLp.neg_apply] at hk
      change S_sum.ofLp k = 0
      linarith
    simpa [sub_zero] using hS0
  exact ⟨hmesh_edge, hadj_props, hbal⟩

/-- **Concrete `CanonicalMidsphere3` Witness for `canonicalIcosahedronI1`**
(`prop:canonical-I1-witness`, `AlexandrovSpectralPolytopes-2026.tex` L994, L1017–1029):
centered at `c = 0` with unit midsphere radius `r_mid = 1`. -/
noncomputable def canonicalIcosahedronI1_midsphere :
    CanonicalMidsphere3 canonicalIcosahedronI1 where
  P_can := canonicalIcosahedronI1
  iso := SimpleGraph.Iso.refl
  c := 0
  c_mem_interior := canonicalIcosahedronI1_structure.2.1
  r_mid := 1
  r_mid_pos := one_pos
  tangencyPoint := canI1TangencyPoint
  tangency_mem_sphere := by
    intro e he
    induction e using Sym2.ind with
    | _ u v => exact (canonicalIcosahedronI1_edge_tangency.2.1 he).1
  tangency_on_edge_line_orth := fun _ _ hadj ↦
    ⟨(canonicalIcosahedronI1_edge_tangency.2.1 hadj).2.2.1,
     (canonicalIcosahedronI1_edge_tangency.2.1 hadj).2.2.2⟩
  centroid_balanced := canonicalIcosahedronI1_edge_tangency.2.2

/-- Every edge tangency point of `canonicalIcosahedronI1_midsphere` lies on its closed (in fact
open) edge segment. -/
theorem canonicalIcosahedronI1_hasEdgeSegmentTangency :
    canonicalIcosahedronI1_midsphere.HasEdgeSegmentTangency :=
  fun _ _ hadj ↦ openSegment_subset_segment ℝ _ _
    (canonicalIcosahedronI1_edge_tangency.2.1 hadj).2.1

/-- Strict facet acuteness ($\theta < \pi / 2$) across all $80$ triangular facets of
`canonicalIcosahedronI1`, plus exact corner apex angle $2 \arcsin(t_W / (t_U + t_W)) < \pi / 2$
(`L1000`, `L1040–1041`). -/
theorem canonicalIcosahedronI1_facets_acute :
    let P := canonicalIcosahedronI1
    (∀ (F : P.Facet) {u v w : P.Vertex},
      u ∈ F.vertices → v ∈ F.vertices → w ∈ F.vertices →
      u ≠ w → v ≠ w → u ≠ v →
      0 < Real.cos (InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1)) ∧
      InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1) < Real.pi / 2) ∧
    2 * Real.arcsin (canI1TanW / (canI1TanU + canI1TanW)) < Real.pi / 2 := by
  set P := canonicalIcosahedronI1
  set M := icosahedronMesh 1
  have htU_pos := canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htU_lt_tW := canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htW_div2 := canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htW_pos : 0 < canI1TanW := lt_trans htU_pos htU_lt_tW
  have hstr := canonicalIcosahedronI1_structure
  obtain ⟨eFacet, heFacet⟩ := hstr.2.2.2.2.1
  have hmesh_edge := canonicalIcosahedronI1_edge_tangency.1
  -- `2 * t_W < √2 * (t_U + t_W)` since `t_W / 2 < t_U` gives `3 / 2 * t_W < t_U + t_W`:
  have hleg_sq_gt : (2 * canI1TanW) ^ 2 < 2 * (canI1TanU + canI1TanW) ^ 2 := by
    nlinarith [htW_div2, htW_pos]
  have harcsin_lt : 2 * Real.arcsin (canI1TanW / (canI1TanU + canI1TanW)) < Real.pi / 2 := by
    have hrat_pos : 0 < canI1TanW / (canI1TanU + canI1TanW) := by positivity
    have hrat_lt : canI1TanW / (canI1TanU + canI1TanW) < Real.sin (Real.pi / 4) := by
      rw [Real.sin_pi_div_four, div_lt_div_iff₀ (by positivity) two_pos, mul_comm canI1TanW 2]
      have hsq2 : (2 * canI1TanW) ^ 2 < (Real.sqrt 2 * (canI1TanU + canI1TanW)) ^ 2 := by
        rw [mul_pow (Real.sqrt 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        exact hleg_sq_gt
      have hrhs_pos : 0 < Real.sqrt 2 * (canI1TanU + canI1TanW) := by positivity
      exact (sq_lt_sq₀ (by positivity) hrhs_pos.le).mp hsq2
    have ha_lt : Real.arcsin (canI1TanW / (canI1TanU + canI1TanW)) < Real.pi / 4 := by
      have h1 := Real.arcsin_lt_arcsin (by linarith) hrat_lt (Real.sin_le_one _)
      rwa [Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])] at h1
    linarith
  refine ⟨fun F {u v w} hu hv hw huw hvw huv ↦ ?_, harcsin_lt⟩
  obtain ⟨t, rfl⟩ := eFacet.surjective F
  have himg := (heFacet t).2
  obtain ⟨i, hi⟩ : u.1 ∈ Set.range (fun k : Fin 3 ↦ canI1Pos (M.triVert t k)) :=
    himg ▸ ⟨u, hu, rfl⟩
  obtain ⟨j, hj⟩ : v.1 ∈ Set.range (fun k : Fin 3 ↦ canI1Pos (M.triVert t k)) :=
    himg ▸ ⟨v, hv, rfl⟩
  obtain ⟨r, hr⟩ : w.1 ∈ Set.range (fun k : Fin 3 ↦ canI1Pos (M.triVert t k)) :=
    himg ▸ ⟨w, hw, rfl⟩
  have hir : i ≠ r := fun h ↦
    huw (Subtype.ext (hi.symm.trans ((congrArg _ (congrArg _ h)).trans hr)))
  have hjr : j ≠ r := fun h ↦
    hvw (Subtype.ext (hj.symm.trans ((congrArg _ (congrArg _ h)).trans hr)))
  have hij : i ≠ j := fun h ↦
    huv (Subtype.ext (hi.symm.trans ((congrArg _ (congrArg _ h)).trans hj)))
  have hl_ir : ‖u.1 - w.1‖ = canI1TanOf (M.triVert t r) + canI1TanOf (M.triVert t i) := by
    rw [← hi, ← hr]; exact (hmesh_edge t r i hir.symm).2.1
  have hl_jr : ‖v.1 - w.1‖ = canI1TanOf (M.triVert t r) + canI1TanOf (M.triVert t j) := by
    rw [← hj, ← hr]; exact (hmesh_edge t r j hjr.symm).2.1
  have hl_ij : ‖(u.1 - w.1) - (v.1 - w.1)‖ =
      canI1TanOf (M.triVert t j) + canI1TanOf (M.triVert t i) := by
    rw [show (u.1 - w.1) - (v.1 - w.1) = u.1 - v.1 by abel, ← hi, ← hj]
    exact (hmesh_edge t j i hij.symm).2.1
  have h2in : 2 * ⟪u.1 - w.1, v.1 - w.1⟫ =
      ‖u.1 - w.1‖ ^ 2 + ‖v.1 - w.1‖ ^ 2 - ‖(u.1 - w.1) - (v.1 - w.1)‖ ^ 2 := by
    have := norm_sub_sq_real (u.1 - w.1) (v.1 - w.1); linarith
  have hin_pos : 0 < ⟪u.1 - w.1, v.1 - w.1⟫ := by
    rw [show ⟪u.1 - w.1, v.1 - w.1⟫ = (2 * ⟪u.1 - w.1, v.1 - w.1⟫) / 2 by ring,
      h2in, hl_ir, hl_jr, hl_ij]
    set ti := canI1TanOf (M.triVert t i)
    set tj := canI1TanOf (M.triVert t j)
    set tr := canI1TanOf (M.triVert t r)
    -- Every vertex of `t` has `canI1TanOf ∈ {t_U, t_W}`, so `tr^2 + tr*(ti+tj) - ti*tj > 0`:
    have hti_or : ti = canI1TanU ∨ ti = canI1TanW := by
      dsimp [ti]; cases M.triVert t i <;> simp [canI1TanOf]
    have htj_or : tj = canI1TanU ∨ tj = canI1TanW := by
      dsimp [tj]; cases M.triVert t j <;> simp [canI1TanOf]
    have htr_or : tr = canI1TanU ∨ tr = canI1TanW := by
      dsimp [tr]; cases M.triVert t r <;> simp [canI1TanOf]
    have hsim : ((tr + ti) ^ 2 + (tr + tj) ^ 2 - (tj + ti) ^ 2) / 2 =
        tr ^ 2 + tr * ti + tr * tj - ti * tj := by ring
    rw [hsim]
    rcases htr_or with hrU | hrW <;> rcases hti_or with hiU | hiW <;> rcases htj_or with hjU | hjW
    · rw [hrU, hiU, hjU]; nlinarith [sq_pos_of_pos htU_pos]
    · rw [hrU, hiU, hjW]; nlinarith [sq_pos_of_pos htU_pos, mul_pos htU_pos htW_pos]
    · rw [hrU, hiW, hjU]; nlinarith [sq_pos_of_pos htU_pos, mul_pos htU_pos htW_pos]
    · rw [hrU, hiW, hjW]; nlinarith [hleg_sq_gt]
    · rw [hrW, hiU, hjU]; nlinarith [htU_lt_tW, htU_pos, htW_pos]
    · rw [hrW, hiU, hjW]; nlinarith [sq_pos_of_pos htW_pos, mul_pos htU_pos htW_pos]
    · rw [hrW, hiW, hjU]; nlinarith [sq_pos_of_pos htW_pos, mul_pos htU_pos htW_pos]
    · rw [hrW, hiW, hjW]; nlinarith [sq_pos_of_pos htW_pos]
  have hu_pos : 0 < ‖u.1 - w.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr huw))
  have hv_pos : 0 < ‖v.1 - w.1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hvw))
  have hcos_pos : 0 < Real.cos (InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1)) := by
    have hprod := InnerProductGeometry.cos_angle_mul_norm_mul_norm (u.1 - w.1) (v.1 - w.1)
    exact pos_of_mul_pos_left (hin_pos.trans_eq hprod.symm) (mul_pos hu_pos hv_pos).le
  refine ⟨hcos_pos, ?_⟩
  by_contra hge
  push Not at hge
  have hnp : Real.cos (InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1)) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le hge
      ((InnerProductGeometry.angle_le_pi _ _).trans (by linarith [Real.pi_pos]))
  linarith

/-- Concrete Bobenko–Springborn `IntrinsicDelaunay3 canonicalIcosahedronI1` structure built from
`canonicalPullingTriangulation` and strict facet acuteness (`L1062`). -/
noncomputable def canonicalIcosahedronI1_delaunay3 :
    IntrinsicDelaunay3 canonicalIcosahedronI1 := by
  let P := canonicalIcosahedronI1
  let M := icosahedronMesh 1
  let PT := canonicalPullingTriangulation P (by decide : 3 ≤ 3)
  let T := PT.toIntrinsicDeltaComplex
  let hstr := canonicalIcosahedronI1_structure
  let eFacet : M.Tri ≃ P.Facet := Classical.choose hstr.2.2.2.2.1
  have heFacet := Classical.choose_spec hstr.2.2.2.2.1
  have hSimp : IsSimplicialPolytope P := hstr.2.2.2.2.2.2.2.1
  have hac_facet := canonicalIcosahedronI1_facets_acute.1
  have hcellFacet_bij : Function.Bijective PT.cellFacet := by
    refine ⟨fun c₁ c₂ h ↦ ?_, fun F ↦ ?_⟩
    · have hcard := PT.simplicial_card_cell_per_facet hSimp (PT.cellFacet c₂)
      exact Finset.card_le_one_iff.mp hcard.le
        (Finset.mem_filter.mpr ⟨Finset.mem_univ c₁, h⟩)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ c₂, rfl⟩)
    · have hcard := PT.simplicial_card_cell_per_facet hSimp F
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (hcard.symm ▸ one_pos)
      exact ⟨c, (Finset.mem_filter.mp hc).2⟩
  let eCell : T.Cell ≃ M.Tri := (Equiv.ofBijective PT.cellFacet hcellFacet_bij).trans eFacet.symm
  have heCell_facet : ∀ c : T.Cell, eFacet (eCell c) = PT.cellFacet c :=
    fun c ↦ eFacet.apply_symm_apply (PT.cellFacet c)
  have hex_idx : ∀ (c : T.Cell) (i : Fin 3),
      ∃ r : Fin 3, canI1Pos (M.triVert (eCell c) r) = (T.cellVertex c i).1 := fun c i ↦ by
    have hmem : T.cellVertex c i ∈ (eFacet (eCell c)).vertices := by
      rw [heCell_facet c]; exact PT.cellVertex_mem_facet c i
    have himg : (T.cellVertex c i).1 ∈
        Set.range (fun r : Fin 3 ↦ canI1Pos (M.triVert (eCell c) r)) :=
      (heFacet (eCell c)).2 ▸ ⟨T.cellVertex c i, hmem, rfl⟩
    exact himg
  let toMeshIdx : T.Cell → Fin 3 → Fin 3 := fun c i ↦ Classical.choose (hex_idx c i)
  have htoMeshIdx_spec : ∀ (c : T.Cell) (i : Fin 3),
      canI1Pos (M.triVert (eCell c) (toMeshIdx c i)) = (T.cellVertex c i).1 :=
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
  have htwin_end : ∀ s : T.Cell × Fin 3,
      let u₁ := T.cellVertex s.1 (triangleSideIdx1 s.2)
      let v₁ := T.cellVertex s.1 (triangleSideIdx2 s.2)
      let u₂ := T.cellVertex (twinT s).1 (triangleSideIdx1 (twinT s).2)
      let v₂ := T.cellVertex (twinT s).1 (triangleSideIdx2 (twinT s).2)
      (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
    intro s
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
        (T.cellVertex c i).1 = canI1Pos (M.triVert (eCell c) (eIdx c i)) :=
      fun c i ↦ (htoMeshIdx_spec c i).symm
    set ms := eSide s
    have htw_eCell : eCell (twinT s).1 = (M.twin ms).1 :=
      eCell.apply_symm_apply (M.twin ms).1
    have htw_eIdx : eIdx (twinT s).1 (twinT s).2 = (M.twin ms).2 :=
      (eIdx _).apply_symm_apply (M.twin ms).2
    have hsrc_m : canI1Pos (M.triVert (M.twin ms).1 (nextFin3 (M.twin ms).2)) =
        canI1Pos (M.triVert ms.1 (prevFin3 ms.2)) := congrArg canI1Pos (M.twin_src ms)
    have hdst_m : canI1Pos (M.triVert (M.twin ms).1 (prevFin3 (M.twin ms).2)) =
        canI1Pos (M.triVert ms.1 (nextFin3 ms.2)) := congrArg canI1Pos (M.twin_dst ms)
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
  have hside_acute : ∀ s : T.Cell × Fin 3, sideOppositeAngle T s < Real.pi / 2 := fun s ↦ by
    set c := s.1
    set k_i := s.2
    set i₁ := triangleSideIdx1 k_i
    set i₂ := triangleSideIdx2 k_i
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
    set u_s := (T.simplex c).vertex i₁ - (T.simplex c).vertex k_i
    set v_s := (T.simplex c).vertex i₂ - (T.simplex c).vertex k_i
    set u_e := (T.cellVertex c i₁).1 - (T.cellVertex c k_i).1
    set v_e := (T.cellVertex c i₂).1 - (T.cellVertex c k_i).1
    have hnu : ‖u_s‖ = ‖u_e‖ := hnorm_eq i₁ k_i
    have hnv : ‖v_s‖ = ‖v_e‖ := hnorm_eq i₂ k_i
    have hnuv : ‖u_s - v_s‖ = ‖u_e - v_e‖ := by
      rw [show u_s - v_s = (T.simplex c).vertex i₁ - (T.simplex c).vertex i₂ by
            dsimp [u_s, v_s]; abel,
        show u_e - v_e = (T.cellVertex c i₁).1 - (T.cellVertex c i₂).1 by dsimp [u_e, v_e]; abel]
      exact hnorm_eq i₁ i₂
    have hin_eq : ⟪u_s, v_s⟫ = ⟪u_e, v_e⟫ := by
      have h1 := norm_sub_sq_real u_s v_s
      have h2 := norm_sub_sq_real u_e v_e
      rw [hnu, hnv, hnuv] at h1; linarith
    have hue_pos : 0 < ‖u_e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hu_ne))
    have hve_pos : 0 < ‖v_e‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hv_ne))
    have hin_pos : 0 < ⟪u_s, v_s⟫ := by
      rw [hin_eq, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm u_e v_e]
      exact mul_pos hcos_gt (mul_pos hue_pos hve_pos)
    have hcos_s_pos : 0 < Real.cos (InnerProductGeometry.angle u_s v_s) := by
      have hprod := InnerProductGeometry.cos_angle_mul_norm_mul_norm u_s v_s
      rw [hnu, hnv] at hprod
      exact pos_of_mul_pos_left (hin_pos.trans_eq hprod.symm) (mul_pos hue_pos hve_pos).le
    change InnerProductGeometry.angle u_s v_s < Real.pi / 2
    by_contra hge
    push Not at hge
    have hnp : Real.cos (InnerProductGeometry.angle u_s v_s) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge
      ((InnerProductGeometry.angle_le_pi _ _).trans (by linarith [Real.pi_pos]))
    linarith
  exact
    { toIntrinsicDeltaComplex := T
      twin := twinT
      twin_involutive := htwin_inv
      twin_ne_self := htwin_ne
      twin_endpoints := htwin_end
      delaunay_angle_sum_le_pi := fun s ↦ by
        linarith [hside_acute s, hside_acute (twinT s)] }

/-! ### 6. Exact Conditioning Ratio, Spherical Voronoi Covering Radius, & Headline Witness -/

/-- Exact canonical circumradius `R_can = canI1R2`, vertex tangent lengths `t_{u_i} = canI1TanU`
and `t_{w_e} = canI1TanW`, and exact conditioning ratio `M_deg^{can}` (`L1003–1005`). -/
theorem canonicalIcosahedronI1_conditioning :
    let P := canonicalIcosahedronI1
    let C := canonicalIcosahedronI1_midsphere
    C.canCircumradius = canI1R2 ∧
    (∀ v : P.Vertex,
      ((∃ i : Fin 12, v.1 = canI1Pos (Sum.inl i)) → C.canTangentLen v = canI1TanU) ∧
      ((∃ e : icosahedronMesh0.EdgeCanon, v.1 = canI1Pos (Sum.inr e)) →
        C.canTangentLen v = canI1TanW)) ∧
    (∀ T : PullingTriangulation P,
      maxConductanceDeg P T =
        (2 * canI1TanW ^ 2 + (canI1TanU + canI1TanW) ^ 2) /
          ((canI1TanU + 2 * canI1TanW) * canI1TanU * canI1TanW ^ 2) ∧
      maxConductanceDegOf P (orbitAvgConductance P T) (orbitAvgBaryWeight P T) =
        (2 * canI1TanW ^ 2 + (canI1TanU + canI1TanW) ^ 2) /
          ((canI1TanU + 2 * canI1TanW) * canI1TanU * canI1TanW ^ 2)) := by
  set P := canonicalIcosahedronI1
  set C := canonicalIcosahedronI1_midsphere
  set M := icosahedronMesh 1
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hR2_one_tW := canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htU_sqrt := canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h1_lt_R1 := canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR1_lt_R2 := canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htU_pos := canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htU_lt_tW := canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htW_pos : 0 < canI1TanW := lt_trans htU_pos htU_lt_tW
  have hR1_pos : 0 < canI1R1 := lt_trans zero_lt_one h1_lt_R1
  have hR2_pos : 0 < canI1R2 := lt_trans hR1_pos hR1_lt_R2
  have hstr := canonicalIcosahedronI1_structure
  have hverts_eq := hstr.2.2.1
  obtain ⟨eFacet, heFacet⟩ := hstr.2.2.2.2.1
  have hSimp := hstr.2.2.2.2.2.2.2.1
  have hrad_pos : ∀ w : M.Vert, 0 < canI1Rad w := by
    rintro (i | e)
    · exact hR1_pos
    · exact hR2_pos
  have hcanI1Pos_inj : Function.Injective canI1Pos :=
    canonicalIcosahedronI1_carrier_and_vertices.2.2.2.2.1
  have hv_mem_range : ∀ u : P.Vertex, ∃ w : M.Vert, canI1Pos w = u.1 := fun u ↦ by
    let x : Euc 3 := u.1
    have hu : x ∈ P.vertices := u.2
    rwa [hverts_eq] at hu
  have hpos_mem_verts : ∀ w : M.Vert, canI1Pos w ∈ P.vertices := fun w ↦ by
    rw [hverts_eq]; exact ⟨w, rfl⟩
  let eVert : M.Vert ≃ P.Vertex :=
    { toFun := fun w ↦ ⟨canI1Pos w, hpos_mem_verts w⟩
      invFun := fun u ↦ Classical.choose (hv_mem_range u)
      left_inv := fun w ↦ hcanI1Pos_inj
        (Classical.choose_spec (hv_mem_range ⟨canI1Pos w, hpos_mem_verts w⟩))
      right_inv := fun u ↦ Subtype.ext (Classical.choose_spec (hv_mem_range u)) }
  -- 1. `C.canCircumradius = canI1R2` and `C.canTangentLen` on `U` and `W`:
  have hv_ratio : ∀ w : M.Vert, C.canVertexNormRatio (eVert w) = canI1Rad w := fun w ↦ by
    change ‖canI1Pos w - 0‖ / 1 = canI1Rad w
    rw [sub_zero, div_one]
    dsimp [canI1Pos]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrad_pos w), M.pos_norm w, mul_one]
  have hR_can : C.canCircumradius = canI1R2 := by
    unfold CanonicalMidsphere3.canCircumradius
    apply le_antisymm
    · rw [Finset.sup'_le_iff]
      intro u _
      obtain ⟨w, rfl⟩ := eVert.surjective u
      rw [hv_ratio w]
      rcases w with i | e
      · exact hR1_lt_R2.le
      · exact le_rfl
    · have he₀ : Nonempty icosahedronMesh0.EdgeCanon := by
        have hcard30 : 0 < Fintype.card icosahedronMesh0.EdgeCanon := by
          have := icosahedronMesh0.card_subdivide.1
          change 2 * Fintype.card icosahedronMesh0.EdgeCanon = 3 * Fintype.card (Fin 20) at this
          rw [Fintype.card_fin] at this
          omega
        exact Fintype.card_pos_iff.mp hcard30
      let w₀ : M.Vert := Sum.inr he₀.some
      have hle := Finset.le_sup' (f := C.canVertexNormRatio) (Finset.mem_univ (eVert w₀))
      rwa [hv_ratio w₀] at hle
  have htan_w : ∀ w : M.Vert, C.canTangentLen (eVert w) = canI1TanOf w := fun w ↦ by
    unfold CanonicalMidsphere3.canTangentLen
    rw [hv_ratio w]
    rcases w with i | e
    · dsimp [canI1Rad, canI1TanOf]; exact htU_sqrt.symm
    · dsimp [canI1Rad, canI1TanOf]
      rw [show canI1R2 ^ 2 - 1 = canI1TanW ^ 2 by linarith, Real.sqrt_sq htW_pos.le]
  have htan_U_W : ∀ v : P.Vertex,
      ((∃ i : Fin 12, v.1 = canI1Pos (Sum.inl i)) → C.canTangentLen v = canI1TanU) ∧
      ((∃ e : icosahedronMesh0.EdgeCanon, v.1 = canI1Pos (Sum.inr e)) →
        C.canTangentLen v = canI1TanW) := fun v ↦ by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      let wi : M.Vert := Sum.inl i
      have hv_eq : v = eVert wi := Subtype.ext hi
      rw [hv_eq, htan_w wi]; rfl
    · rintro ⟨e, he⟩
      let we : M.Vert := Sum.inr e
      have hv_eq : v = eVert we := Subtype.ext he
      rw [hv_eq, htan_w we]; rfl
  -- 2. Exact `maxConductanceDeg` (`L1003–1005` & `L1043–1051`):
  have hcond_deg : ∀ T : PullingTriangulation P,
      maxConductanceDeg P T =
        (2 * canI1TanW ^ 2 + (canI1TanU + canI1TanW) ^ 2) /
          ((canI1TanU + 2 * canI1TanW) * canI1TanU * canI1TanW ^ 2) ∧
      maxConductanceDegOf P (orbitAvgConductance P T) (orbitAvgBaryWeight P T) =
        (2 * canI1TanW ^ 2 + (canI1TanU + canI1TanW) ^ 2) /
          ((canI1TanU + 2 * canI1TanW) * canI1TanU * canI1TanW ^ 2) := by
    intro T
    -- Apply `thm_spherical_ring_lemma` Part 3 on each cell `c : T.Cell`:
    have hring3 := (thm_spherical_ring_lemma C canonicalIcosahedronI1_hasEdgeSegmentTangency
      hSimp (le_max_left 3 P.oneSkeleton.maxDegree) (le_max_right 3 P.oneSkeleton.maxDegree)
      (lt_trans h1_lt_R1 hR1_lt_R2) hR_can.le).2.2.1 T
    -- Bijection `eCell : T.Cell ≃ M.Tri` via `T.cellFacet`:
    have hcellFacet_bij : Function.Bijective T.cellFacet := by
      refine ⟨fun c₁ c₂ h ↦ ?_, fun F ↦ ?_⟩
      · have hcard := T.simplicial_card_cell_per_facet hSimp (T.cellFacet c₂)
        exact Finset.card_le_one_iff.mp hcard.le
          (Finset.mem_filter.mpr ⟨Finset.mem_univ c₁, h⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ c₂, rfl⟩)
      · have hcard := T.simplicial_card_cell_per_facet hSimp F
        obtain ⟨c, hc⟩ := Finset.card_pos.mp (hcard.symm ▸ one_pos)
        exact ⟨c, (Finset.mem_filter.mp hc).2⟩
    let eCell : T.Cell ≃ M.Tri := (Equiv.ofBijective T.cellFacet hcellFacet_bij).trans eFacet.symm
    have heCell_verts : ∀ c : T.Cell,
        (T.cellFacet c).vertices =
          Finset.univ.image (fun i : Fin 3 ↦ eVert (M.triVert (eCell c) i)) := by
      intro c
      have hF : T.cellFacet c = eFacet (eCell c) := (eFacet.apply_symm_apply _).symm
      rw [hF]
      ext u
      constructor
      · intro hu
        have himg : u.1 ∈ Set.range (fun i : Fin 3 ↦ canI1Pos (M.triVert (eCell c) i)) :=
          (heFacet (eCell c)).2 ▸ ⟨u, hu, rfl⟩
        obtain ⟨i, hi⟩ := himg
        exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, Subtype.ext hi⟩
      · intro hu
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
        have himg : (eVert (M.triVert (eCell c) i)).1 ∈
            (Subtype.val : P.Vertex → Euc 3) '' ((eFacet (eCell c)).vertices : Set P.Vertex) := by
          rw [(heFacet (eCell c)).2]; exact ⟨i, rfl⟩
        obtain ⟨w, hw, hval⟩ := himg
        rwa [Subtype.ext hval.symm]
    -- Exact area `simplexVolume (T.simplex c)` and stiffness `S_c` on central vs corner cells:
    set A_cent : ℝ := Real.sqrt 3 * canI1TanW ^ 2
    set A_corn : ℝ := canI1TanW * Real.sqrt ((canI1TanU + 2 * canI1TanW) * canI1TanU)
    set S_cent : ℝ := Real.sqrt 3
    set S_corn : ℝ := (2 * canI1TanW ^ 2 + (canI1TanU + canI1TanW) ^ 2) / (2 * A_corn)
    have hAcorn_pos : 0 < A_corn := by dsimp [A_corn]; positivity
    have hAcent_pos : 0 < A_cent := by dsimp [A_cent]; positivity
    have hcell_AS : ∀ c : T.Cell,
        (∀ τ : Fin 20, eCell c = (τ, Sum.inr ()) →
          simplexVolume (T.simplex c) = A_cent ∧
          simplexVolume (T.simplex c) *
            (∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2) = S_cent) ∧
        (∀ (τ : Fin 20) (k : Fin 3), eCell c = (τ, Sum.inl k) →
          simplexVolume (T.simplex c) = A_corn ∧
          simplexVolume (T.simplex c) *
            (∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2) = S_corn) := by
      intro c
      -- Map `Fin 3` of `T.cellVertex c` bijectively to `Fin 3` of `M.triVert (eCell c)`:
      have hex_m : ∀ j : Fin 3, ∃ m : Fin 3, T.cellVertex c j = eVert (M.triVert (eCell c) m) :=
        fun j ↦ by
          have hm := T.cellVertex_mem_facet c j
          rw [heCell_verts c] at hm
          obtain ⟨m, _, hm_eq⟩ := Finset.mem_image.mp hm
          exact ⟨m, hm_eq.symm⟩
      let idxM : Fin 3 → Fin 3 := fun j ↦ Classical.choose (hex_m j)
      have hidxM_spec : ∀ j : Fin 3, T.cellVertex c j = eVert (M.triVert (eCell c) (idxM j)) :=
        fun j ↦ Classical.choose_spec (hex_m j)
      have hidxM_inj : Function.Injective idxM := fun j₁ j₂ h ↦ by
        apply T.cellVertex_injective c
        rw [hidxM_spec j₁, hidxM_spec j₂, h]
      set t₀ := C.canTangentLen (T.cellVertex c 0)
      set t₁ := C.canTangentLen (T.cellVertex c 1)
      set t₂ := C.canTangentLen (T.cellVertex c 2)
      -- Heron volume formula `simplexVolume (T.simplex c) = √((t₀+t₁+t₂) t₀ t₁ t₂)`:
      have hvol_heron : simplexVolume (T.simplex c) =
          Real.sqrt ((t₀ + t₁ + t₂) * t₀ * t₁ * t₂) := by
        set σ := T.simplex c
        have hvol_sin := triangle_simplexVolume_eq_half_sin σ
          (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
        have hdist_edge : ∀ a b : Fin 3, a ≠ b →
            ‖σ.vertex a - σ.vertex b‖ =
              C.canTangentLen (T.cellVertex c a) + C.canTangentLen (T.cellVertex c b) := by
          intro a b hab
          have hadj_ab : P.oneSkeleton.Adj (T.cellVertex c a) (T.cellVertex c b) :=
            hSimp.adj_of_mem_facet (T.cellVertex_mem_facet c a) (T.cellVertex_mem_facet c b)
              ((T.cellVertex_injective c).ne hab)
          have h1 := C.edge_len_eq_r_mid_mul_add_canTangentLen
            canonicalIcosahedronI1_hasEdgeSegmentTangency hadj_ab
          change dist (T.cellVertex c a).1 (T.cellVertex c b).1 =
            1 * (C.canTangentLen (T.cellVertex c a) + C.canTangentLen (T.cellVertex c b)) at h1
          rw [one_mul, dist_eq_norm] at h1
          exact (pullingCell_vertex_dist_eq P T c a b).trans h1
        set vec_a := σ.vertex 0 - σ.vertex 2
        set vec_b := σ.vertex 1 - σ.vertex 2
        have hna : ‖vec_a‖ = t₀ + t₂ := hdist_edge 0 2 (by decide)
        have hnb : ‖vec_b‖ = t₁ + t₂ := hdist_edge 1 2 (by decide)
        have hnab : ‖vec_a - vec_b‖ = t₀ + t₁ := by
          rw [show vec_a - vec_b = σ.vertex 0 - σ.vertex 1 by dsimp [vec_a, vec_b]; abel]
          exact hdist_edge 0 1 (by decide)
        have h2in : 2 * ⟪vec_a, vec_b⟫ = ‖vec_a‖ ^ 2 + ‖vec_b‖ ^ 2 - ‖vec_a - vec_b‖ ^ 2 := by
          have := norm_sub_sq_real vec_a vec_b; linarith
        have hsin_prod := InnerProductGeometry.sin_angle_mul_norm_mul_norm vec_a vec_b
        have hvol_sq : (2 * simplexVolume σ) ^ 2 =
            ‖vec_a‖ ^ 2 * ‖vec_b‖ ^ 2 - ⟪vec_a, vec_b⟫ ^ 2 := by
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
        have ht0_p := C.canTangentLen_pos (T.cellVertex c 0)
        have ht1_p := C.canTangentLen_pos (T.cellVertex c 1)
        have ht2_p := C.canTangentLen_pos (T.cellVertex c 2)
        have h16 : (4 * simplexVolume σ) ^ 2 =
            (4 * Real.sqrt ((t₀ + t₁ + t₂) * t₀ * t₁ * t₂)) ^ 2 := by
          have h4 : (4 * simplexVolume σ) ^ 2 = 4 * (2 * simplexVolume σ) ^ 2 := by ring
          rw [h4, hvol_sq,
            show 4 * (‖vec_a‖ ^ 2 * ‖vec_b‖ ^ 2 - ⟪vec_a, vec_b⟫ ^ 2) =
              4 * ‖vec_a‖ ^ 2 * ‖vec_b‖ ^ 2 - (2 * ⟪vec_a, vec_b⟫) ^ 2 by ring,
            h2in, hna, hnb, hnab, mul_pow, Real.sq_sqrt (by positivity)]
          ring
        have h4eq := (sq_eq_sq₀
          (mul_nonneg (by norm_num) (simplexVolume_pos σ).le) (by positivity)).mp h16
        linarith
      have hstiff := (hring3 c).1
      refine ⟨fun τ hτ ↦ ?_, fun τ k hk ↦ ?_⟩
      · have ht_all : t₀ = canI1TanW ∧ t₁ = canI1TanW ∧ t₂ = canI1TanW := by
          have hj_w : ∀ j : Fin 3, C.canTangentLen (T.cellVertex c j) = canI1TanW := fun j ↦ by
            rw [hidxM_spec j, htan_w, hτ]
            rfl
          exact ⟨hj_w 0, hj_w 1, hj_w 2⟩
        have hv_c : simplexVolume (T.simplex c) = A_cent := by
          rw [hvol_heron, ht_all.1, ht_all.2.1, ht_all.2.2]
          dsimp [A_cent]
          rw [show (canI1TanW + canI1TanW + canI1TanW) * canI1TanW * canI1TanW * canI1TanW =
            3 * (canI1TanW ^ 2) ^ 2 by ring,
            Real.sqrt_mul (by norm_num), Real.sqrt_sq (sq_nonneg _)]
        refine ⟨hv_c, ?_⟩
        rw [hstiff]
        change ((t₀ + t₁) ^ 2 + (t₁ + t₂) ^ 2 + (t₂ + t₀) ^ 2) /
          (4 * Real.sqrt ((t₀ + t₁ + t₂) * t₀ * t₁ * t₂)) = S_cent
        rw [← hvol_heron, hv_c, ht_all.1, ht_all.2.1, ht_all.2.2]
        dsimp [A_cent, S_cent]
        field_simp [hsq3_pos.ne', htW_pos.ne']
        nlinarith [hsq3_sq]
      · -- Exactly one of `idxM 0, idxM 1, idxM 2` equals `k` (`t_U`) and the other two give `t_W`:
        have hj_tan : ∀ j : Fin 3,
            C.canTangentLen (T.cellVertex c j) = if idxM j = k then canI1TanU else canI1TanW := by
          intro j
          rw [hidxM_spec j, htan_w, hk]
          dsimp [M, icosahedronMesh, SphericalTriMesh.subdivide, SphericalTriMesh.subTriVert]
          by_cases hjk : idxM j = k
          · simp [hjk, canI1TanOf]
          · simp only [hjk, ↓reduceIte]
            split_ifs <;> rfl
        have h01 : idxM 0 ≠ idxM 1 := hidxM_inj.ne (by decide)
        have h02 : idxM 0 ≠ idxM 2 := hidxM_inj.ne (by decide)
        have h12 : idxM 1 ≠ idxM 2 := hidxM_inj.ne (by decide)
        have hprod_sum : (t₀ + t₁ + t₂) * t₀ * t₁ * t₂ =
            canI1TanW ^ 2 * ((canI1TanU + 2 * canI1TanW) * canI1TanU) ∧
            (t₀ + t₁) ^ 2 + (t₁ + t₂) ^ 2 + (t₂ + t₀) ^ 2 =
              2 * (2 * canI1TanW ^ 2 + (canI1TanU + canI1TanW) ^ 2) := by
          have ht0 := hj_tan 0; have ht1 := hj_tan 1; have ht2 := hj_tan 2
          change t₀ = _ at ht0; change t₁ = _ at ht1; change t₂ = _ at ht2
          rw [ht0, ht1, ht2]
          generalize idxM 0 = m0 at h01 h02
          generalize idxM 1 = m1 at h01 h12
          generalize idxM 2 = m2 at h02 h12
          fin_cases k <;> fin_cases m0 <;> fin_cases m1 <;> fin_cases m2 <;>
            try (exfalso; first | exact h01 rfl | exact h02 rfl | exact h12 rfl)
          all_goals (simp; constructor <;> ring)
        have hv_c : simplexVolume (T.simplex c) = A_corn := by
          rw [hvol_heron, hprod_sum.1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq htW_pos.le]
        refine ⟨hv_c, ?_⟩
        rw [hstiff]
        change ((t₀ + t₁) ^ 2 + (t₁ + t₂) ^ 2 + (t₂ + t₀) ^ 2) /
          (4 * Real.sqrt ((t₀ + t₁ + t₂) * t₀ * t₁ * t₂)) = S_corn
        rw [← hvol_heron, hv_c, hprod_sum.2]
        dsimp [S_corn]
        field_simp [hAcorn_pos.ne']; ring
    -- Express `(∑ b ∈ neighborFinset u, routedConductance P T u b) / T.baryWeight u` via `c ∋ u`:
    have hA_pos : 0 < (boundaryArea P).toReal := T.boundaryArea_toReal_pos
    have hdeg_ratio_cell : ∀ u : P.Vertex,
        (∑ b ∈ P.oneSkeleton.neighborFinset u, routedConductance P T u b) / T.baryWeight u =
        2 * (∑ c ∈ Finset.univ.filter (fun c : T.Cell ↦ u ∈ (T.cellFacet c).vertices),
          simplexVolume (T.simplex c) * ∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2) /
          (∑ c ∈ Finset.univ.filter (fun c : T.Cell ↦ u ∈ (T.cellFacet c).vertices),
            simplexVolume (T.simplex c)) := by
      intro u
      set C_u := Finset.univ.filter (fun c : T.Cell ↦ u ∈ (T.cellFacet c).vertices)
      -- Barycentric weight at `u`:
      have hbary_u : (3 : ℝ) * (boundaryArea P).toReal * T.baryWeight u =
          ∑ c ∈ C_u, simplexVolume (T.simplex c) := by
        rw [T.baryWeight_eq_sum_cells u]
        have h1 : (3 : ℝ) * (boundaryArea P).toReal *
            (1 / (((3 : ℕ) : ℝ) * (boundaryArea P).toReal) *
              ∑ c : T.Cell, ∑ _i ∈ Finset.univ.filter (fun i : Fin 3 ↦ T.cellVertex c i = u),
                simplexVolume (T.simplex c)) =
            ∑ c : T.Cell, ∑ _i ∈ Finset.univ.filter (fun i : Fin 3 ↦ T.cellVertex c i = u),
              simplexVolume (T.simplex c) := by
          push_cast; field_simp [hA_pos.ne']
        rw [h1]
        have hcard_i : ∀ c : T.Cell,
            (∑ _i ∈ Finset.univ.filter (fun i : Fin 3 ↦ T.cellVertex c i = u),
              simplexVolume (T.simplex c)) =
            if c ∈ C_u then simplexVolume (T.simplex c) else 0 := by
          intro c
          by_cases hc : c ∈ C_u
          · simp only [hc, ↓reduceIte]
            have huF : u ∈ (T.cellFacet c).vertices := (Finset.mem_filter.mp hc).2
            rw [heCell_verts c] at huF
            obtain ⟨m, _, hm⟩ := Finset.mem_image.mp huF
            -- `T.cellVertex c` surjects onto `(T.cellFacet c).vertices`:
            have hex_i : ∃ i : Fin 3, T.cellVertex c i = u := by
              have hcard3 : (Finset.univ.image (T.cellVertex c)).card = 3 := by
                rw [Finset.card_image_of_injective Finset.univ (T.cellVertex_injective c),
                  Finset.card_univ, Fintype.card_fin]
              have hsub_c : Finset.univ.image (T.cellVertex c) ⊆ (T.cellFacet c).vertices := by
                intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
                exact T.cellVertex_mem_facet c j
              have heq_f : Finset.univ.image (T.cellVertex c) = (T.cellFacet c).vertices :=
                Finset.eq_of_subset_of_card_le hsub_c
                  (by rw [(hSimp (T.cellFacet c)).1, hcard3])
              have hu_im : u ∈ Finset.univ.image (T.cellVertex c) := by
                rw [heq_f, heCell_verts c]; exact Finset.mem_image.mpr ⟨m, Finset.mem_univ m, hm⟩
              obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hu_im
              exact ⟨i, hi⟩
            obtain ⟨i₀, hi₀⟩ := hex_i
            have hfilt_eq : Finset.univ.filter (fun i : Fin 3 ↦ T.cellVertex c i = u) = {i₀} := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              exact ⟨fun hj ↦ T.cellVertex_injective c (hj.trans hi₀.symm), fun hj ↦ hj ▸ hi₀⟩
            rw [hfilt_eq, Finset.sum_singleton]
          · simp only [hc, ↓reduceIte]
            refine Finset.sum_eq_zero fun i hi ↦ ?_
            exfalso; apply hc
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ c,
              (Finset.mem_filter.mp hi).2 ▸ T.cellVertex_mem_facet c i⟩
        rw [Finset.sum_congr rfl fun c _ ↦ hcard_i c, ← Finset.sum_filter]
        exact Finset.sum_congr (by ext c; simp) fun _ _ ↦ rfl
      -- Sum of routed conductances at `u`:
      have hcond_u : (3 : ℝ) * (boundaryArea P).toReal *
          (∑ b ∈ P.oneSkeleton.neighborFinset u, routedConductance P T u b) =
          2 * ∑ c ∈ C_u, simplexVolume (T.simplex c) *
            ∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2 := by
        -- For each `b ∈ neighborFinset u` and `c : T.Cell`, the path sum equals `1` iff
        -- `u, b ∈ (T.cellFacet c).vertices`:
        have hb_eq : ∀ b ∈ P.oneSkeleton.neighborFinset u,
            (3 : ℝ) * (boundaryArea P).toReal * routedConductance P T u b =
            ∑ c : T.Cell,
              if u ∈ (T.cellFacet c).vertices ∧ b ∈ (T.cellFacet c).vertices then
                simplexVolume (T.simplex c) * ∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2
              else 0 := by
          intro b hb
          have hadj_ub : P.oneSkeleton.Adj u b := (P.oneSkeleton.mem_neighborFinset u b).mp hb
          simp only [routedConductance, hadj_ub, ↓reduceIte]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hcell_im : Finset.univ.image (T.cellVertex c) = (T.cellFacet c).vertices := by
            apply Finset.eq_of_subset_of_card_le
            · intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
              exact T.cellVertex_mem_facet c j
            · rw [(hSimp (T.cellFacet c)).1,
                Finset.card_image_of_injective Finset.univ (T.cellVertex_injective c),
                Finset.card_univ, Fintype.card_fin]
          have hp_eval : ∀ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p ↦ p.1 < p.2),
              (if s(u, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges
                then ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) else 0) =
              if s(T.cellVertex c p.1, T.cellVertex c p.2) = s(u, b) then 1 else 0 := by
            intro p hp
            have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
            have hadj_p : P.oneSkeleton.Adj (T.cellVertex c p.1) (T.cellVertex c p.2) :=
              hSimp.adj_of_mem_facet (T.cellVertex_mem_facet c p.1) (T.cellVertex_mem_facet c p.2)
                ((T.cellVertex_injective c).ne hlt.ne)
            obtain ⟨hlen1, hed1⟩ := liftedFacetWalk_edges_of_adj P (T.cellFacet c)
              (x := ⟨T.cellVertex c p.1, T.cellVertex_mem_facet c p.1⟩)
              (y := ⟨T.cellVertex c p.2, T.cellVertex_mem_facet c p.2⟩) hadj_p
            have hmem_s : s(u, b) ∈ (cellPairShortestWalk P T c p.1 p.2).edges ↔
                s(T.cellVertex c p.1, T.cellVertex c p.2) = s(u, b) := by
              change s(u, b) ∈ (liftedFacetWalk P (T.cellFacet c) _ _).edges ↔ _
              rw [hed1, List.mem_singleton, eq_comm]
            have hlen_val : ((cellPairShortestWalk P T c p.1 p.2).length : ℝ) = 1 := by
              change ((liftedFacetWalk P (T.cellFacet c) _ _).length : ℝ) = 1
              rw [hlen1, Nat.cast_one]
            by_cases hs_eq : s(T.cellVertex c p.1, T.cellVertex c p.2) = s(u, b)
            · simp only [hmem_s.mpr hs_eq, hs_eq, ↓reduceIte, hlen_val]
            · have hm_not : s(u, b) ∉ (cellPairShortestWalk P T c p.1 p.2).edges :=
                fun hm ↦ hs_eq (hmem_s.mp hm)
              simp only [hm_not, hs_eq, ↓reduceIte]
          rw [Finset.sum_congr rfl hp_eval]
          by_cases hboth : u ∈ (T.cellFacet c).vertices ∧ b ∈ (T.cellFacet c).vertices
          · simp only [hboth, and_self, ↓reduceIte]
            rw [← hcell_im] at hboth
            obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hboth.1
            obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp hboth.2
            have hij_ne : i₀ ≠ j₀ := fun h ↦ hadj_ub.ne (hi₀ ▸ hj₀ ▸ congrArg _ h)
            let p₀ : Fin 3 × Fin 3 := if i₀ < j₀ then (i₀, j₀) else (j₀, i₀)
            have hp₀_mem :
                p₀ ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p ↦ p.1 < p.2) := by
              rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
              dsimp [p₀]; split_ifs with hlt
              · exact hlt
              · exact lt_of_le_of_ne (le_of_not_gt hlt) hij_ne.symm
            have hp₀_eq : s(T.cellVertex c p₀.1, T.cellVertex c p₀.2) = s(u, b) := by
              dsimp [p₀]; split_ifs
              · rw [hi₀, hj₀]
              · rw [hj₀, hi₀, Sym2.eq_swap]
            have hsum1 : (∑ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p ↦ p.1 < p.2),
                if s(T.cellVertex c p.1, T.cellVertex c p.2) = s(u, b)
                  then (1 : ℝ) else 0) = 1 := by
              rw [← Finset.add_sum_erase _ _ hp₀_mem]
              simp only [hp₀_eq, ↓reduceIte]
              have hrest0 : ∑ p ∈ ((Finset.univ : Finset (Fin 3 × Fin 3)).filter
                  (fun p ↦ p.1 < p.2)).erase p₀,
                  (if s(T.cellVertex c p.1, T.cellVertex c p.2) = s(u, b)
                    then (1 : ℝ) else 0) = 0 := by
                refine Finset.sum_eq_zero fun p hp ↦ ?_
                have hp_ne : p ≠ p₀ := (Finset.mem_erase.mp hp).1
                have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_erase.mp hp).2).2
                have hp₀_lt : p₀.1 < p₀.2 := (Finset.mem_filter.mp hp₀_mem).2
                have hne_s : s(T.cellVertex c p.1, T.cellVertex c p.2) ≠ s(u, b) := by
                  intro heq
                  rw [← hp₀_eq, Sym2.eq_iff] at heq
                  rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact hp_ne (Prod.ext (T.cellVertex_injective c h1)
                      (T.cellVertex_injective c h2))
                  · have e1 := T.cellVertex_injective c h1
                    have e2 := T.cellVertex_injective c h2
                    omega
                simp [hne_s]
              rw [hrest0, add_zero]
            rw [hsum1, mul_one]
            push_cast; field_simp [hA_pos.ne']
          · simp only [hboth, ↓reduceIte]
            have hsum0 : (∑ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p ↦ p.1 < p.2),
                if s(T.cellVertex c p.1, T.cellVertex c p.2) = s(u, b)
                  then (1 : ℝ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun p _ ↦ ?_
              have hne_s : s(T.cellVertex c p.1, T.cellVertex c p.2) ≠ s(u, b) := by
                intro heq; apply hboth
                rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact ⟨T.cellVertex_mem_facet c p.1, T.cellVertex_mem_facet c p.2⟩
                · exact ⟨T.cellVertex_mem_facet c p.2, T.cellVertex_mem_facet c p.1⟩
              simp [hne_s]
            rw [hsum0, mul_zero, mul_zero]
        rw [Finset.mul_sum, Finset.sum_congr rfl hb_eq, Finset.sum_comm]
        have hcell_cnt : ∀ c : T.Cell,
            (∑ b ∈ P.oneSkeleton.neighborFinset u,
              if u ∈ (T.cellFacet c).vertices ∧ b ∈ (T.cellFacet c).vertices then
                simplexVolume (T.simplex c) * ∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2
              else 0) =
            if c ∈ C_u then
              2 * (simplexVolume (T.simplex c) *
                ∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2)
            else 0 := by
          intro c
          by_cases hc : c ∈ C_u
          · simp only [hc, ↓reduceIte]
            have huF : u ∈ (T.cellFacet c).vertices := (Finset.mem_filter.mp hc).2
            have heq_f : P.oneSkeleton.neighborFinset u ∩ (T.cellFacet c).vertices =
                (T.cellFacet c).vertices.erase u := by
              ext b
              simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_erase]
              refine ⟨fun ⟨hadj, hb⟩ ↦ ⟨hadj.ne.symm, hb⟩,
                fun ⟨hbu, hb⟩ ↦ ⟨hSimp.adj_of_mem_facet huF hb hbu.symm, hb⟩⟩
            have hcard2 : ((T.cellFacet c).vertices.erase u).card = 2 := by
              have := Finset.card_erase_add_one huF
              rw [(hSimp (T.cellFacet c)).1] at this; omega
            have hrew_s : (∑ b ∈ P.oneSkeleton.neighborFinset u,
                if u ∈ (T.cellFacet c).vertices ∧ b ∈ (T.cellFacet c).vertices then
                  simplexVolume (T.simplex c) * ∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2
                else 0) =
                ∑ _b ∈ (T.cellFacet c).vertices.erase u,
                  (simplexVolume (T.simplex c) *
                    ∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2) := by
              simp only [huF, true_and, ← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              rw [← heq_f]; ext b; simp [Finset.mem_inter]
            rw [hrew_s, Finset.sum_const, hcard2, nsmul_eq_mul]; norm_num
          · simp only [hc, ↓reduceIte]
            have hu_not : u ∉ (T.cellFacet c).vertices := fun hu ↦
              hc (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hu⟩)
            simp [hu_not]
        rw [Finset.sum_congr rfl fun c _ ↦ hcell_cnt c, ← Finset.sum_filter, Finset.mul_sum]
        exact Finset.sum_congr (by ext c; simp) fun _ _ ↦ rfl
      have hbw_pos : 0 < T.baryWeight u := T.baryWeight_pos u
      have h3A_pos : 0 < (3 : ℝ) * (boundaryArea P).toReal := by positivity
      calc (∑ b ∈ P.oneSkeleton.neighborFinset u, routedConductance P T u b) / T.baryWeight u
          = ((3 : ℝ) * (boundaryArea P).toReal *
              ∑ b ∈ P.oneSkeleton.neighborFinset u, routedConductance P T u b) /
              ((3 : ℝ) * (boundaryArea P).toReal * T.baryWeight u) := by
              rw [mul_div_mul_left _ _ h3A_pos.ne']
        _ = _ := by rw [hcond_u, hbary_u]
    -- Target ratio `R_target`:
    set R_target : ℝ := (2 * canI1TanW ^ 2 + (canI1TanU + canI1TanW) ^ 2) /
      ((canI1TanU + 2 * canI1TanW) * canI1TanU * canI1TanW ^ 2)
    have h2Scorn_div : 2 * S_corn / A_corn = R_target := by
      dsimp [S_corn, A_corn, R_target]
      field_simp [hAcorn_pos.ne', htW_pos.ne', htU_pos.ne']
      exact (Real.sq_sqrt (by positivity)).symm
    -- Key inequality `S_cent * A_corn ≤ S_corn * A_cent`:
    have hScent_le : S_cent ≤ (R_target / 2) * A_cent := by
      dsimp [S_cent, A_cent, R_target]
      have hden_pos : 0 < (canI1TanU + 2 * canI1TanW) * canI1TanU * canI1TanW ^ 2 := by positivity
      have hrew : (2 * canI1TanW ^ 2 + (canI1TanU + canI1TanW) ^ 2) /
          ((canI1TanU + 2 * canI1TanW) * canI1TanU * canI1TanW ^ 2) / 2 *
          (Real.sqrt 3 * canI1TanW ^ 2) =
          Real.sqrt 3 * ((2 * canI1TanW ^ 2 + (canI1TanU + canI1TanW) ^ 2) /
            (2 * (canI1TanU + 2 * canI1TanW) * canI1TanU)) := by
        field_simp [hden_pos.ne', htW_pos.ne']
      rw [hrew]
      have hgt1 : 1 ≤ (2 * canI1TanW ^ 2 + (canI1TanU + canI1TanW) ^ 2) /
          (2 * (canI1TanU + 2 * canI1TanW) * canI1TanU) := by
        rw [one_le_div (by positivity), ← sub_nonneg]
        have hfac : 2 * canI1TanW ^ 2 + (canI1TanU + canI1TanW) ^ 2 -
            2 * (canI1TanU + 2 * canI1TanW) * canI1TanU =
            (canI1TanW - canI1TanU) * (3 * canI1TanW + canI1TanU) := by ring
        rw [hfac]
        exact mul_nonneg (sub_nonneg.mpr htU_lt_tW.le) (by positivity)
      exact le_mul_of_one_le_right hsq3_pos.le hgt1
    have hScorn_eq : S_corn = (R_target / 2) * A_corn := by
      rw [← h2Scorn_div]; field_simp [hAcorn_pos.ne']
    -- For EVERY cell `c`, `S_c ≤ (R_target / 2) * A_c`, with equality on every corner cell!
    have hcell_le : ∀ c : T.Cell,
        simplexVolume (T.simplex c) * ∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2 ≤
          (R_target / 2) * simplexVolume (T.simplex c) := by
      intro c
      rcases hec : eCell c with ⟨τ, k | ⟨⟩⟩
      · obtain ⟨hA, hS⟩ := (hcell_AS c).2 τ k hec
        rw [hS, hA, hScorn_eq]
      · obtain ⟨hA, hS⟩ := (hcell_AS c).1 τ hec
        rw [hS, hA]; exact hScent_le
    -- At every `U`-vertex `eVert (Sum.inl i)`, every incident cell is a corner cell (`= R_target`):
    have hratio_U : ∀ i : Fin 12,
        (∑ b ∈ P.oneSkeleton.neighborFinset (eVert (Sum.inl i)),
          routedConductance P T (eVert (Sum.inl i)) b) / T.baryWeight (eVert (Sum.inl i)) =
          R_target := by
      intro i
      rw [hdeg_ratio_cell]
      set C_u := Finset.univ.filter
        (fun c : T.Cell ↦ eVert (Sum.inl i) ∈ (T.cellFacet c).vertices)
      have hCu_ne : C_u.Nonempty := by
        obtain ⟨c₀, j₀, hj₀⟩ := T.vertex_surjective (eVert (Sum.inl i))
        exact ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, hj₀ ▸ T.cellVertex_mem_facet c₀ j₀⟩⟩
      have hden_pos : 0 < ∑ c ∈ C_u, simplexVolume (T.simplex c) :=
        Finset.sum_pos (fun c _ ↦ simplexVolume_pos (T.simplex c)) hCu_ne
      have hnum_eq : ∀ c ∈ C_u,
          simplexVolume (T.simplex c) * ∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2 =
            (R_target / 2) * simplexVolume (T.simplex c) := by
        intro c hc
        have hu_mem : eVert (Sum.inl i) ∈ (T.cellFacet c).vertices := (Finset.mem_filter.mp hc).2
        rw [heCell_verts c] at hu_mem
        obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hu_mem
        have hm_eq : M.triVert (eCell c) m = Sum.inl i := eVert.injective hm
        rcases hec : eCell c with ⟨τ, k | ⟨⟩⟩
        · obtain ⟨hA, hS⟩ := (hcell_AS c).2 τ k hec
          rw [hS, hA, hScorn_eq]
        · rw [hec] at hm_eq
          dsimp [M, icosahedronMesh, SphericalTriMesh.subdivide,
            SphericalTriMesh.subTriVert] at hm_eq
          nomatch hm_eq
      rw [Finset.sum_congr rfl hnum_eq, ← Finset.mul_sum]
      field_simp [hden_pos.ne']
    have hratio_le : ∀ u : P.Vertex,
        (∑ b ∈ P.oneSkeleton.neighborFinset u, routedConductance P T u b) / T.baryWeight u ≤
          R_target := by
      intro u
      rw [hdeg_ratio_cell]
      set C_u := Finset.univ.filter (fun c : T.Cell ↦ u ∈ (T.cellFacet c).vertices)
      have hCu_ne : C_u.Nonempty := by
        obtain ⟨c₀, j₀, hj₀⟩ := T.vertex_surjective u
        exact ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, hj₀ ▸ T.cellVertex_mem_facet c₀ j₀⟩⟩
      have hden_pos : 0 < ∑ c ∈ C_u, simplexVolume (T.simplex c) :=
        Finset.sum_pos (fun c _ ↦ simplexVolume_pos (T.simplex c)) hCu_ne
      rw [div_le_iff₀ hden_pos]
      have hsum_le : ∑ c ∈ C_u,
          (simplexVolume (T.simplex c) * ∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2) ≤
          ∑ c ∈ C_u, (R_target / 2) * simplexVolume (T.simplex c) :=
        Finset.sum_le_sum fun c _ ↦ hcell_le c
      rw [← Finset.mul_sum] at hsum_le
      calc 2 * ∑ c ∈ C_u,
              (simplexVolume (T.simplex c) * ∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2)
          ≤ 2 * ((R_target / 2) * ∑ c ∈ C_u, simplexVolume (T.simplex c)) :=
            mul_le_mul_of_nonneg_left hsum_le zero_le_two
        _ = R_target * ∑ c ∈ C_u, simplexVolume (T.simplex c) := by ring
    let u0_vert : P.Vertex := eVert (Sum.inl (0 : Fin 12))
    have hmax_routed : maxConductanceDeg P T = R_target := by
      unfold maxConductanceDeg maxConductanceDegOf
      apply le_antisymm
      · rw [Finset.sup'_le_iff]; exact fun u _ ↦ hratio_le u
      · exact (hratio_U 0).symm.trans_le
          (Finset.le_sup' (f := fun u ↦
            (∑ b ∈ P.oneSkeleton.neighborFinset u, routedConductance P T u b) / T.baryWeight u)
            (Finset.mem_univ u0_vert))
    -- Orbit-averaged `maxConductanceDegOf`: every `g : PolytopeSymmetry P` fixes vertex centroid
    -- `0`, hence preserves vertex norms (`R₁ < R₂`) and maps `U`-vertices to `U`-vertices!
    have hsum_verts0 : ∑ u : P.Vertex, u.1 = 0 := by
      let negLie : Euc 3 ≃ₗᵢ[ℝ] Euc 3 :=
        { toLinearEquiv := LinearEquiv.neg ℝ
          norm_map' := norm_neg }
      have hneg_car : (negLie.toAffineIsometryEquiv : Euc 3 → Euc 3) '' P.carrier = P.carrier := by
        ext x; simp only [Set.mem_image]
        exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ (hstr.2.2.2.2.2.2.2.2.2 y).mp hy,
          fun hx ↦ ⟨-x, (hstr.2.2.2.2.2.2.2.2.2 x).mp hx, neg_neg x⟩⟩
      let g_neg : PolytopeSymmetry P := ⟨negLie.toAffineIsometryEquiv, hneg_car⟩
      set S_v := ∑ u : P.Vertex, u.1
      have hS_neg : S_v = -S_v := by
        dsimp [S_v]
        conv_lhs => rw [← Equiv.sum_comp g_neg.toPerm (fun u : P.Vertex ↦ u.1)]
        change (∑ u : P.Vertex, -u.1) = -∑ u : P.Vertex, u.1
        exact Finset.sum_neg_distrib (f := fun u : P.Vertex ↦ u.1)
      ext k
      have hk := congrArg (fun x : Euc 3 ↦ x.ofLp k) hS_neg
      simp only [PiLp.neg_apply] at hk
      change S_v.ofLp k = 0
      linarith
    have hg_zero : ∀ g : PolytopeSymmetry P, g.iso 0 = 0 := fun g ↦ by
      have hcard_pos : (0 : ℝ) < (Fintype.card P.Vertex : ℝ) :=
        Nat.cast_pos.mpr (by rw [hstr.2.2.2.1]; decide)
      have hperm_sum : (∑ u : P.Vertex, g.iso u.1) = 0 := by
        have h1 : (∑ u : P.Vertex, g.iso u.1) = ∑ u : P.Vertex, (g.toPerm u).1 :=
          Finset.sum_congr rfl fun u _ ↦ (g.toPerm_val u).symm
        rw [h1, Equiv.sum_comp g.toPerm (fun u : P.Vertex ↦ u.1), hsum_verts0]
      have hlin_decomp : ∀ x : Euc 3, g.iso x = g.iso.linearIsometryEquiv x + g.iso 0 := fun x ↦ by
        have h := g.iso.map_vadd 0 x
        simp only [vadd_eq_add, add_zero] at h
        exact h
      have hsum_lin : (∑ u : P.Vertex, g.iso u.1) =
          (Fintype.card P.Vertex : ℝ) • g.iso 0 := by
        rw [Finset.sum_congr rfl fun u _ ↦ hlin_decomp u.1, Finset.sum_add_distrib,
          ← map_sum g.iso.linearIsometryEquiv (fun u : P.Vertex ↦ u.1) Finset.univ,
          hsum_verts0, map_zero, zero_add,
          Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [hperm_sum] at hsum_lin
      exact (smul_eq_zero.mp hsum_lin.symm).resolve_left hcard_pos.ne'
    have hg_norm : ∀ (g : PolytopeSymmetry P) (u : P.Vertex), ‖(g.toPerm.symm u).1‖ = ‖u.1‖ :=
      fun g u ↦ by
        change ‖(g⁻¹.toPerm u).1‖ = ‖u.1‖
        rw [g⁻¹.toPerm_val, ← dist_zero_right, ← hg_zero g⁻¹, g⁻¹.iso.dist_map, dist_zero_right]
    -- For every `g : PolytopeSymmetry P` and `u : P.Vertex`,
    -- `∑ b ∈ neighborFinset u, pushedConductance P T g u b = ∑ b' ∈ neighborFinset (g⁻¹ u), ...`:
    have hpushed_sum : ∀ (g : PolytopeSymmetry P) (u : P.Vertex),
        ∑ b ∈ P.oneSkeleton.neighborFinset u, pushedConductance P T g u b =
          ∑ b' ∈ P.oneSkeleton.neighborFinset (g.toPerm.symm u),
            routedConductance P T (g.toPerm.symm u) b' := by
      intro g u
      refine Finset.sum_bij (fun b _ ↦ g.toPerm.symm b) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro b hb
        rw [SimpleGraph.mem_neighborFinset] at hb ⊢
        exact ((g⁻¹).toPerm_adj_iff u b).mpr hb
      · intro b₁ _ b₂ _ h; exact g.toPerm.symm.injective h
      · intro b' hb'
        refine ⟨g.toPerm b', ?_, g.toPerm.symm_apply_apply b'⟩
        rw [SimpleGraph.mem_neighborFinset] at hb' ⊢
        have := (g.toPerm_adj_iff (g.toPerm.symm u) b').mpr hb'
        rwa [g.toPerm.apply_symm_apply] at this
    have hcardG_pos : (0 : ℝ) < (Fintype.card (PolytopeSymmetry P) : ℝ) :=
      Nat.cast_pos.mpr Fintype.card_pos
    have horbit_sum_eq : ∀ u : P.Vertex,
        ∑ b ∈ P.oneSkeleton.neighborFinset u, orbitAvgConductance P T u b =
          (Fintype.card (PolytopeSymmetry P) : ℝ)⁻¹ *
            ∑ g : PolytopeSymmetry P,
              ∑ b' ∈ P.oneSkeleton.neighborFinset (g.toPerm.symm u),
                routedConductance P T (g.toPerm.symm u) b' := by
      intro u
      unfold orbitAvgConductance
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun g _ ↦ hpushed_sum g u
    have horbit_le : ∀ u : P.Vertex,
        (∑ b ∈ P.oneSkeleton.neighborFinset u, orbitAvgConductance P T u b) /
          orbitAvgBaryWeight P T u ≤ R_target := by
      intro u
      rw [div_le_iff₀ (orbitAvgBaryWeight_pos P T u), horbit_sum_eq u]
      unfold orbitAvgBaryWeight pushedBaryWeight
      have hterm_le : ∀ g : PolytopeSymmetry P,
          (∑ b' ∈ P.oneSkeleton.neighborFinset (g.toPerm.symm u),
            routedConductance P T (g.toPerm.symm u) b') ≤
          R_target * T.baryWeight (g.toPerm.symm u) := fun g ↦
        (div_le_iff₀ (T.baryWeight_pos _)).mp (hratio_le (g.toPerm.symm u))
      calc (Fintype.card (PolytopeSymmetry P) : ℝ)⁻¹ *
            ∑ g : PolytopeSymmetry P,
              ∑ b' ∈ P.oneSkeleton.neighborFinset (g.toPerm.symm u),
                routedConductance P T (g.toPerm.symm u) b'
          ≤ (Fintype.card (PolytopeSymmetry P) : ℝ)⁻¹ *
              ∑ g : PolytopeSymmetry P, R_target * T.baryWeight (g.toPerm.symm u) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ hterm_le g)
              (inv_nonneg.mpr hcardG_pos.le)
        _ = R_target * ((Fintype.card (PolytopeSymmetry P) : ℝ)⁻¹ *
              ∑ g : PolytopeSymmetry P, T.baryWeight (g.toPerm.symm u)) := by
            rw [← Finset.mul_sum]; ring
    have horbit_U0 :
        (∑ b ∈ P.oneSkeleton.neighborFinset u0_vert,
          orbitAvgConductance P T u0_vert b) /
          orbitAvgBaryWeight P T u0_vert = R_target := by
      rw [div_eq_iff (orbitAvgBaryWeight_pos P T _).ne', horbit_sum_eq]
      unfold orbitAvgBaryWeight pushedBaryWeight
      have hterm_eq : ∀ g : PolytopeSymmetry P,
          (∑ b' ∈ P.oneSkeleton.neighborFinset (g.toPerm.symm u0_vert),
            routedConductance P T (g.toPerm.symm u0_vert) b') =
          R_target * T.baryWeight (g.toPerm.symm u0_vert) := by
        intro g
        obtain ⟨w, hw⟩ := eVert.surjective (g.toPerm.symm u0_vert)
        have hnw := hg_norm g u0_vert
        rw [← hw] at hnw ⊢
        rcases w with i | e
        · exact (div_eq_iff (T.baryWeight_pos _).ne').mp (hratio_U i)
        · exfalso
          have h1 : ‖(eVert (Sum.inr e)).1‖ = canI1R2 := by
            let we : M.Vert := Sum.inr e
            change ‖canI1R2 • M.pos we‖ = canI1R2
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR2_pos, M.pos_norm we, mul_one]
          have h2 : ‖u0_vert.1‖ = canI1R1 := by
            let w0 : M.Vert := Sum.inl (0 : Fin 12)
            change ‖canI1R1 • M.pos w0‖ = canI1R1
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR1_pos, M.pos_norm w0, mul_one]
          rw [h1, h2] at hnw
          exact hR1_lt_R2.ne hnw.symm
      rw [Finset.sum_congr rfl fun g _ ↦ hterm_eq g, ← Finset.mul_sum]
      ring
    have hmax_orbit : maxConductanceDegOf P (orbitAvgConductance P T) (orbitAvgBaryWeight P T) =
        R_target := by
      unfold maxConductanceDegOf
      apply le_antisymm
      · rw [Finset.sup'_le_iff]; exact fun u _ ↦ horbit_le u
      · exact horbit_U0.symm.trans_le
          (Finset.le_sup' (f := fun u ↦
            (∑ b ∈ P.oneSkeleton.neighborFinset u, orbitAvgConductance P T u b) /
              orbitAvgBaryWeight P T u)
            (Finset.mem_univ u0_vert))
    exact ⟨hmax_routed, hmax_orbit⟩
  exact ⟨hR_can, htan_U_W, hcond_deg⟩

/-- Exact spherical Voronoi covering ratio `maxVoronoiRadius C / C.r_mid = arccos(φ / √3) < π / 8`
on `canonicalIcosahedronI1_midsphere` (`eq:canonical-I1-rmax`, `L1009–1012`). -/
theorem canonicalIcosahedronI1_voronoi :
    let C := canonicalIcosahedronI1_midsphere
    maxVoronoiRadius C / C.r_mid = Real.arccos (goldenRatioPhi / Real.sqrt 3) ∧
    maxVoronoiRadius C / C.r_mid < Real.pi / 8 := by
  set P := canonicalIcosahedronI1
  set C := canonicalIcosahedronI1_midsphere
  set M := icosahedronMesh 1
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hphi_gt1 := canI1_trig_and_radical_props.1.1
  have hphi_pos : 0 < goldenRatioPhi := lt_trans zero_lt_one hphi_gt1
  have hphi_sq := canI1_trig_and_radical_props.1.2.1
  have hcosa_eq := canI1_trig_and_radical_props.2.2.1
  have h1_lt_R1 := canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hR1_lt_R2 := canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have harc_lt_pi8 :=
    canI1_trig_and_radical_props.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hR1_pos : 0 < canI1R1 := lt_trans zero_lt_one h1_lt_R1
  have hR2_pos : 0 < canI1R2 := lt_trans hR1_pos hR1_lt_R2
  have hstr := canonicalIcosahedronI1_structure
  have hverts_eq := hstr.2.2.1
  obtain ⟨eFacet, heFacet⟩ := hstr.2.2.2.2.1
  have hrad_pos : ∀ w : M.Vert, 0 < canI1Rad w := by
    rintro (i | e)
    · exact hR1_pos
    · exact hR2_pos
  have hcanI1Pos_inj : Function.Injective canI1Pos :=
    canonicalIcosahedronI1_carrier_and_vertices.2.2.2.2.1
  have hv_mem_range : ∀ u : P.Vertex, ∃ w : M.Vert, canI1Pos w = u.1 := fun u ↦ by
    let x : Euc 3 := u.1
    have hu : x ∈ P.vertices := u.2
    rwa [hverts_eq] at hu
  have hpos_mem_verts : ∀ w : M.Vert, canI1Pos w ∈ P.vertices := fun w ↦ by
    rw [hverts_eq]; exact ⟨w, rfl⟩
  let eVert : M.Vert ≃ P.Vertex :=
    { toFun := fun w ↦ ⟨canI1Pos w, hpos_mem_verts w⟩
      invFun := fun u ↦ Classical.choose (hv_mem_range u)
      left_inv := fun w ↦ hcanI1Pos_inj
        (Classical.choose_spec (hv_mem_range ⟨canI1Pos w, hpos_mem_verts w⟩))
      right_inv := fun u ↦ Subtype.ext (Classical.choose_spec (hv_mem_range u)) }
  -- 3. Exact spherical Voronoi covering radius `maxVoronoiRadius C / C.r_mid = arccos(φ / √3)`:
  have hproj_val : ∀ w : M.Vert,
      (projectedVertex (N := 2) P C.c_mem_interior C.r_mid_pos (eVert w) : Euc 3) = M.pos w := by
    intro w
    have hsub := radialProj_sub_center (0 : Euc 3) 1 (eVert w).1
    change (projectedVertex (N := 2) P C.c_mem_interior C.r_mid_pos (eVert w) : Euc 3) - 0 =
      (1 / ‖canI1Pos w - 0‖) • (canI1Pos w - 0) at hsub
    rw [sub_zero, sub_zero] at hsub
    have hnw : ‖canI1Pos w‖ = canI1Rad w := by
      dsimp [canI1Pos]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hrad_pos w), M.pos_norm w,
        mul_one]
    rw [hsub, hnw]
    dsimp [canI1Pos]
    rw [smul_smul, one_div_mul_cancel (hrad_pos w).ne', one_smul]
  set γ : ℝ := (Real.sqrt 5)⁻¹
  have hγ_pos : 0 < γ := inv_pos.mpr hsq5_pos
  have hγ_sq : γ ^ 2 = 1 / 5 := by dsimp [γ]; rw [inv_pow, hsq5_sq]; ring
  have hcosa_pos : 0 < Real.cos canI1Alpha := by rw [hcosa_eq]; positivity
  have h2cosa_sq : 2 * Real.cos canI1Alpha ^ 2 = 1 + γ := by
    rw [hcosa_eq, Real.sq_sqrt (by positivity)]
    dsimp [γ]; field_simp [hsq5_pos.ne']; ring_nf; rw [hsq5_sq]; ring
  obtain ⟨_, hoff_le, hsum_norm, _, _⟩ := icoPos0_canI1_aux
  have hsubPos_s : ∀ s : Fin 20 × Fin 3,
      M.pos (Sum.inr (icosahedronMesh0.toEdgeCanon s) : M.Vert) =
        (2 * Real.cos canI1Alpha)⁻¹ •
          (icoPos0 (rawIcoTri0 s.1 (nextFin3 s.2)) + icoPos0 (rawIcoTri0 s.1 (prevFin3 s.2))) := by
    intro s
    have h1 := icosahedronMesh0.subdivide_canon_and_pos.2.2.2.1 s
    change icosahedronMesh0.subPos (Sum.inr (icosahedronMesh0.toEdgeCanon s)) = _
    rw [h1]; dsimp [icosahedronMesh0, SphericalTriMesh.unitMidpoint]
    rw [hsum_norm s.1 (nextFin3 s.2) (prevFin3 s.2)
      ((by decide : ∀ x : Fin 3, nextFin3 x ≠ prevFin3 x) s.2)]
  -- Central circumcenter helper for any `τ : Fin 20`:
  have hcent_circum : ∀ τ : Fin 20,
      let s_τ := icoPos0 (rawIcoTri0 τ 0) + icoPos0 (rawIcoTri0 τ 1) + icoPos0 (rawIcoTri0 τ 2)
      ‖s_τ‖ ^ 2 = 3 * (1 + 2 * γ) ∧ 0 < ‖s_τ‖ ∧
      (∀ k : Fin 3,
        ⟪‖s_τ‖⁻¹ • s_τ, M.pos (M.triVert (τ, Sum.inr ()) k)⟫ =
          goldenRatioPhi / Real.sqrt 3) ∧
      (∀ w : M.Vert, ⟪‖s_τ‖⁻¹ • s_τ, M.pos w⟫ ≤ goldenRatioPhi / Real.sqrt 3) := by
    intro τ
    set u0 := icoPos0 (rawIcoTri0 τ 0)
    set u1 := icoPos0 (rawIcoTri0 τ 1)
    set u2 := icoPos0 (rawIcoTri0 τ 2)
    set s_τ := u0 + u1 + u2
    have hs_on : ∀ k : Fin 3, ⟪s_τ, icoPos0 (rawIcoTri0 τ k)⟫ = 1 + 2 * γ := fun k ↦ by
      dsimp [s_τ, u0, u1, u2]
      rw [inner_add_left, inner_add_left]
      rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) k with rfl | rfl | rfl
      · rw [real_inner_self_eq_norm_sq, icoPos0_verified_props.1 _, one_pow,
          icoPos0_verified_props.2.2.2.1 τ 1 0 (by decide),
          icoPos0_verified_props.2.2.2.1 τ 2 0 (by decide)]; ring
      · rw [icoPos0_verified_props.2.2.2.1 τ 0 1 (by decide),
          real_inner_self_eq_norm_sq, icoPos0_verified_props.1 _, one_pow,
          icoPos0_verified_props.2.2.2.1 τ 2 1 (by decide)]; ring
      · rw [icoPos0_verified_props.2.2.2.1 τ 0 2 (by decide),
          icoPos0_verified_props.2.2.2.1 τ 1 2 (by decide),
          real_inner_self_eq_norm_sq, icoPos0_verified_props.1 _, one_pow]; ring
    have hs_sq : ‖s_τ‖ ^ 2 = 3 * (1 + 2 * γ) := by
      rw [← real_inner_self_eq_norm_sq, show ⟪s_τ, s_τ⟫ = ⟪s_τ, u0 + u1 + u2⟫ from rfl,
        inner_add_right, inner_add_right, hs_on 0, hs_on 1, hs_on 2]; ring
    have hs_pos : 0 < ‖s_τ‖ := by
      have : 0 < ‖s_τ‖ ^ 2 := by rw [hs_sq]; positivity
      nlinarith [norm_nonneg s_τ]
    have hs_le_z : ∀ z : Fin 12, ⟪s_τ, icoPos0 z⟫ ≤ 1 + 2 * γ := fun z ↦ by
      by_cases hex : ∃ k : Fin 3, rawIcoTri0 τ k = z
      · obtain ⟨k, rfl⟩ := hex; exact (hs_on k).le
      · push Not at hex
        dsimp [s_τ, u0, u1, u2]
        rw [inner_add_left, inner_add_left]
        have hlt1 : γ < 1 := inv_lt_one_of_one_lt₀ (by
          have : (1 : ℝ) ^ 2 < Real.sqrt 5 ^ 2 := by rw [hsq5_sq]; norm_num
          nlinarith)
        linarith [hoff_le _ _ (hex 0), hoff_le _ _ (hex 1), hoff_le _ _ (hex 2)]
    -- Exact algebraic identity `(1 + 2 γ) / (‖s_τ‖ * cos α) = φ / √3`:
    have hval_phi3 : (1 + 2 * γ) / (‖s_τ‖ * Real.cos canI1Alpha) =
        goldenRatioPhi / Real.sqrt 3 := by
      have hl_pos : 0 < (1 + 2 * γ) / (‖s_τ‖ * Real.cos canI1Alpha) := by positivity
      have hr_pos : 0 < goldenRatioPhi / Real.sqrt 3 := by positivity
      apply (sq_eq_sq₀ hl_pos.le hr_pos.le).mp
      rw [div_pow, div_pow, mul_pow, hs_sq, hsq3_sq, hphi_sq]
      have hc_sq : Real.cos canI1Alpha ^ 2 = (1 + γ) / 2 := by linarith [h2cosa_sq]
      rw [hc_sq]
      dsimp [goldenRatioPhi, γ]
      have hden1 : 3 * (1 + 2 * (Real.sqrt 5)⁻¹) * ((1 + (Real.sqrt 5)⁻¹) / 2) ≠ 0 := by positivity
      rw [div_eq_div_iff hden1 (by norm_num)]
      field_simp [hsq5_pos.ne']
      ring_nf; rw [hsq5_sq]; ring
    have hon_k : ∀ k : Fin 3,
        ⟪‖s_τ‖⁻¹ • s_τ, M.pos (M.triVert (τ, Sum.inr ()) k)⟫ =
          goldenRatioPhi / Real.sqrt 3 := fun k ↦ by
      change ⟪‖s_τ‖⁻¹ • s_τ, M.pos (Sum.inr (icosahedronMesh0.toEdgeCanon (τ, k)) : M.Vert)⟫ = _
      erw [hsubPos_s (τ, k)]
      rw [real_inner_smul_left, inner_smul_right, inner_add_right,
        hs_on (nextFin3 k), hs_on (prevFin3 k), ← hval_phi3]
      field_simp [hs_pos.ne', hcosa_pos.ne']; ring
    have hle_w : ∀ w : M.Vert, ⟪‖s_τ‖⁻¹ • s_τ, M.pos w⟫ ≤ goldenRatioPhi / Real.sqrt 3 := by
      rintro (z | e)
      · let z0 : Fin 12 := z
        change ⟪‖s_τ‖⁻¹ • s_τ, icoPos0 z0⟫ ≤ _
        rw [real_inner_smul_left, ← hval_phi3]
        have hc_le1 : Real.cos canI1Alpha ≤ 1 := Real.cos_le_one _
        have h1 : ⟪s_τ, icoPos0 z0⟫ ≤ (1 + 2 * γ) / Real.cos canI1Alpha := by
          calc ⟪s_τ, icoPos0 z0⟫ ≤ 1 + 2 * γ := hs_le_z z0
            _ ≤ (1 + 2 * γ) / Real.cos canI1Alpha :=
                le_div_self (by positivity) hcosa_pos hc_le1
        calc ‖s_τ‖⁻¹ * ⟪s_τ, icoPos0 z0⟫
            ≤ ‖s_τ‖⁻¹ * ((1 + 2 * γ) / Real.cos canI1Alpha) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hs_pos.le)
          _ = (1 + 2 * γ) / (‖s_τ‖ * Real.cos canI1Alpha) := by ring
      · let e0 : icosahedronMesh0.EdgeCanon := e
        let s : Fin 20 × Fin 3 := e0.1
        have he_self : icosahedronMesh0.toEdgeCanon s = e0 := icoMesh0_toEdgeCanon_coe e0
        change ⟪‖s_τ‖⁻¹ • s_τ, M.pos (Sum.inr e0 : M.Vert)⟫ ≤ _
        erw [← he_self, hsubPos_s s]
        rw [real_inner_smul_left, inner_smul_right, inner_add_right, ← hval_phi3]
        have hsum2 : ⟪s_τ, icoPos0 (rawIcoTri0 s.1 (nextFin3 s.2))⟫ +
            ⟪s_τ, icoPos0 (rawIcoTri0 s.1 (prevFin3 s.2))⟫ ≤ 2 * (1 + 2 * γ) := by
          linarith [hs_le_z (rawIcoTri0 s.1 (nextFin3 s.2)),
            hs_le_z (rawIcoTri0 s.1 (prevFin3 s.2))]
        calc ‖s_τ‖⁻¹ * ((2 * Real.cos canI1Alpha)⁻¹ *
              (⟪s_τ, icoPos0 (rawIcoTri0 s.1 (nextFin3 s.2))⟫ +
                ⟪s_τ, icoPos0 (rawIcoTri0 s.1 (prevFin3 s.2))⟫))
            ≤ ‖s_τ‖⁻¹ * ((2 * Real.cos canI1Alpha)⁻¹ * (2 * (1 + 2 * γ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsum2 (by positivity))
                (inv_nonneg.mpr hs_pos.le)
          _ = (1 + 2 * γ) / (‖s_τ‖ * Real.cos canI1Alpha) := by
              field_simp [hs_pos.ne', hcosa_pos.ne']
    exact ⟨hs_sq, hs_pos, hon_k, hle_w⟩
  -- Lower bound `arccos(φ / √3) ≤ maxVoronoiRadius C` via `τ = 0` circumcenter `z₀`:
  have hrmax_ge : Real.arccos (goldenRatioPhi / Real.sqrt 3) ≤ maxVoronoiRadius C := by
    obtain ⟨_, hs0_pos, _, hle_w0⟩ := hcent_circum 0
    set s₀ := icoPos0 (rawIcoTri0 0 0) + icoPos0 (rawIcoTri0 0 1) + icoPos0 (rawIcoTri0 0 2)
    let z₀_sph : Metric.sphere C.c C.r_mid := ⟨‖s₀‖⁻¹ • s₀, by
      change ‖s₀‖⁻¹ • s₀ ∈ Metric.sphere (0 : Euc 3) 1
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_norm, inv_mul_cancel₀ hs0_pos.ne']⟩
    let z₀ : RoundSphere 2 C.c C.r_mid := RoundSphere.ofSphere z₀_sph
    have hcov := iUnion_voronoiCell (card_can_vertex_pos C) (canonicalProjectedVertexNet C)
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov ▸ Set.mem_univ z₀)
    have hd_le_rmax : dist (canonicalProjectedVertexNet C i₀) z₀ ≤ maxVoronoiRadius C :=
      (dist_le_canonicalVoronoiCellRadius C i₀ hi₀).trans
        (Finset.le_sup' (canonicalVoronoiCellRadius C) (Finset.mem_univ i₀))
    -- Express `canonicalProjectedVertexNet C i₀` as some `eVert w₀`:
    set u_i₀ : P.Vertex := (Fintype.equivFin P.Vertex).symm i₀
    obtain ⟨w₀, hw₀⟩ := eVert.surjective u_i₀
    have hpt_val : (canonicalProjectedVertexNet C i₀).val = M.pos w₀ := by
      have h1 : (canonicalProjectedVertexNet C i₀).toSphere =
          projectedVertex (N := 2) P C.c_mem_interior C.r_mid_pos u_i₀ := rfl
      change (canonicalProjectedVertexNet C i₀).toSphere.1 = M.pos w₀
      rw [h1, ← hw₀, hproj_val w₀]
    have hd_eq : dist (canonicalProjectedVertexNet C i₀) z₀ =
        Real.arccos ⟪M.pos w₀, ‖s₀‖⁻¹ • s₀⟫ := by
      rw [RoundSphere.dist_eq_mul_arccos C.r_mid_pos]
      change 1 * Real.arccos ⟪(1 : ℝ)⁻¹ • ((canonicalProjectedVertexNet C i₀).val - 0),
        (1 : ℝ)⁻¹ • (z₀.val - 0)⟫ = _
      rw [one_mul, inv_one, one_smul, one_smul, sub_zero, sub_zero, hpt_val]
      rfl
    have hin_le : ⟪M.pos w₀, ‖s₀‖⁻¹ • s₀⟫ ≤ goldenRatioPhi / Real.sqrt 3 := by
      rw [real_inner_comm]; exact hle_w0 w₀
    have hin_ge_neg1 : -1 ≤ ⟪M.pos w₀, ‖s₀‖⁻¹ • s₀⟫ := by
      have hcs := neg_le_of_abs_le (abs_real_inner_le_norm (M.pos w₀) (‖s₀‖⁻¹ • s₀))
      have hz_n : ‖‖s₀‖⁻¹ • s₀‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hs0_pos.ne']
      rw [M.pos_norm w₀, hz_n, mul_one] at hcs
      exact hcs
    have hphi3_lt1 : goldenRatioPhi / Real.sqrt 3 ≤ 1 := by
      rw [div_le_one hsq3_pos]
      have : goldenRatioPhi ^ 2 ≤ Real.sqrt 3 ^ 2 := by
        rw [hphi_sq, hsq3_sq]; dsimp [goldenRatioPhi]
        nlinarith [hsq5_sq, hsq5_pos]
      nlinarith
    have harc_ge : Real.arccos (goldenRatioPhi / Real.sqrt 3) ≤
        Real.arccos ⟪M.pos w₀, ‖s₀‖⁻¹ • s₀⟫ :=
      Real.strictAntiOn_arccos.antitoneOn ⟨hin_ge_neg1, hin_le.trans hphi3_lt1⟩
        ⟨by linarith, hphi3_lt1⟩ hin_le
    exact (harc_ge.trans_eq hd_eq.symm).trans hd_le_rmax
  -- Upper bound `maxVoronoiRadius C ≤ maxFacetCircumradius ≤ arccos(φ / √3)`:
  have hrmax_le : maxVoronoiRadius C ≤ Real.arccos (goldenRatioPhi / Real.sqrt 3) := by
    have hle_mfc : maxVoronoiRadius C ≤
        maxFacetCircumradius (N := 2) P C.c_mem_interior C.r_mid_pos := by
      unfold maxVoronoiRadius
      rw [Finset.sup'_le_iff]
      exact fun i _ ↦ canonicalVoronoiCellRadius_le_maxFacetCircumradius C i
    refine hle_mfc.trans ?_
    unfold maxFacetCircumradius
    rw [Finset.sup'_le_iff]
    intro F _
    obtain ⟨t, rfl⟩ := eFacet.surjective F
    rcases t with ⟨τ0, c | ⟨⟩⟩
    · -- Corner facet `(τ0, Sum.inl c)`: test `q := 3 • u_c + u_n + u_p`!
      let τ : Fin 20 := τ0
      set ic := rawIcoTri0 τ c
      set inx := rawIcoTri0 τ (nextFin3 c)
      set ipr := rawIcoTri0 τ (prevFin3 c)
      set uc := icoPos0 ic
      set un := icoPos0 inx
      set up := icoPos0 ipr
      have hne_cn : c ≠ nextFin3 c := by fin_cases c <;> decide
      have hne_cp : c ≠ prevFin3 c := by fin_cases c <;> decide
      have hne_np : nextFin3 c ≠ prevFin3 c := by fin_cases c <;> decide
      have hin_uc_un : ⟪uc, un⟫ = γ := icoPos0_verified_props.2.2.2.1 τ c (nextFin3 c) hne_cn
      have hin_uc_up : ⟪uc, up⟫ = γ := icoPos0_verified_props.2.2.2.1 τ c (prevFin3 c) hne_cp
      have hin_un_up : ⟪un, up⟫ = γ :=
        icoPos0_verified_props.2.2.2.1 τ (nextFin3 c) (prevFin3 c) hne_np
      set q : Euc 3 := (3 : ℝ) • uc + un + up
      have hq_uc : ⟪q, uc⟫ = 3 + 2 * γ := by
        dsimp [q]
        rw [inner_add_left, inner_add_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, icoPos0_verified_props.1 ic, one_pow,
          real_inner_comm uc un, hin_uc_un, real_inner_comm uc up, hin_uc_up]; ring
      have hq_un : ⟪q, un⟫ = 1 + 4 * γ := by
        dsimp [q]
        rw [inner_add_left, inner_add_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, icoPos0_verified_props.1 inx, one_pow,
          hin_uc_un, real_inner_comm un up, hin_un_up]; ring
      have hq_up : ⟪q, up⟫ = 1 + 4 * γ := by
        dsimp [q]
        rw [inner_add_left, inner_add_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, icoPos0_verified_props.1 ipr, one_pow,
          hin_uc_up, hin_un_up]; ring
      have hq_sq : ‖q‖ ^ 2 = 11 + 14 * γ := by
        rw [← real_inner_self_eq_norm_sq, show ⟪q, q⟫ = ⟪q, (3 : ℝ) • uc + un + up⟫ from rfl,
          inner_add_right, inner_add_right, inner_smul_right, hq_uc, hq_un, hq_up]; ring
      have hq_pos : 0 < ‖q‖ := by
        have : 0 < ‖q‖ ^ 2 := by rw [hq_sq]; positivity
        nlinarith [norm_nonneg q]
      let z_q : Metric.sphere C.c C.r_mid := ⟨‖q‖⁻¹ • q, by
        change ‖q‖⁻¹ • q ∈ Metric.sphere (0 : Euc 3) 1
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_norm, inv_mul_cancel₀ hq_pos.ne']⟩
      refine (projectedFacetCircumradius_le P C.c_mem_interior C.r_mid_pos _ z_q).trans ?_
      unfold facetMaxVertexDist
      rw [Finset.sup'_le_iff]
      intro u huF
      have himg : u.1 ∈ Set.range (fun k : Fin 3 ↦ canI1Pos (M.triVert (τ0, Sum.inl c) k)) :=
        (heFacet (τ0, Sum.inl c)).2 ▸ ⟨u, huF, rfl⟩
      obtain ⟨k, hk_u⟩ := himg
      have hu_eq : u = eVert (M.triVert (τ0, Sum.inl c) k) := Subtype.ext hk_u.symm
      rw [hu_eq, sphericalDist_eq_mul_arccos C.r_mid_pos]
      change 1 * Real.arccos ⟪(1 : ℝ)⁻¹ • (‖q‖⁻¹ • q - 0),
        (1 : ℝ)⁻¹ • ((projectedVertex (N := 2) P C.c_mem_interior C.r_mid_pos
          (eVert (M.triVert (τ0, Sum.inl c) k)) : Euc 3) - 0)⟫ ≤ _
      rw [one_mul, inv_one, one_smul, one_smul, sub_zero, sub_zero, hproj_val]
      have hin_ge : goldenRatioPhi / Real.sqrt 3 ≤
          ⟪‖q‖⁻¹ • q, M.pos (M.triVert (τ0, Sum.inl c) k)⟫ := by
        change goldenRatioPhi / Real.sqrt 3 ≤
          ⟪‖q‖⁻¹ • q, icosahedronMesh0.subPos
            (icosahedronMesh0.subTriVert (τ, Sum.inl c) k)⟫
        by_cases hkc : k = c
        · subst hkc
          simp only [SphericalTriMesh.subTriVert, ↓reduceIte, SphericalTriMesh.subPos]
          change goldenRatioPhi / Real.sqrt 3 ≤ ⟪‖q‖⁻¹ • q, uc⟫
          rw [real_inner_smul_left, hq_uc]
          refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
          rw [div_pow, mul_pow, inv_pow, hsq3_sq, hphi_sq, hq_sq, inv_mul_eq_div,
            div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) (by positivity)]
          have h59 : 5 * Real.sqrt 5 < 59 / 5 :=
            (sq_lt_sq₀ (by positivity) (by norm_num)).mp
              (by rw [mul_pow, hsq5_sq]; norm_num)
          have hid : 3 * (3 + 2 * γ) ^ 2 - (goldenRatioPhi + 1) * (11 + 14 * γ) =
              (59 / 5 - 5 * Real.sqrt 5) / 2 := by
            dsimp [goldenRatioPhi, γ]
            field_simp [hsq5_pos.ne']
            ring_nf
            rw [show Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 by ring, hsq5_sq]
            ring
          linarith
        · -- `k = nextFin3 c` or `prevFin3 c`: inner product equals `(4 + 6γ) / (‖q‖ * 2 cos α)`:
          have hval_k : ⟪‖q‖⁻¹ • q, icosahedronMesh0.subPos
              (icosahedronMesh0.subTriVert (τ, Sum.inl c) k)⟫ =
              (4 + 6 * γ) / (‖q‖ * (2 * Real.cos canI1Alpha)) := by
            by_cases hkn : k = nextFin3 c
            · subst hkn
              simp only [SphericalTriMesh.subTriVert, hkc, ↓reduceIte]
              have hs_eq := hsubPos_s (τ, prevFin3 c)
              change ⟪‖q‖⁻¹ • q,
                M.pos (Sum.inr (icosahedronMesh0.toEdgeCanon (τ, prevFin3 c)) : M.Vert)⟫ = _
              erw [hs_eq]
              have hnp_p : nextFin3 (prevFin3 c) = c ∧ prevFin3 (prevFin3 c) = nextFin3 c := by
                fin_cases c <;> decide
              rw [hnp_p.1, hnp_p.2, real_inner_smul_left, inner_smul_right, inner_add_right,
                hq_uc, hq_un]
              ring
            · have hkp : k = prevFin3 c := by
                fin_cases k <;> fin_cases c <;> first | contradiction | decide
              subst hkp
              simp only [SphericalTriMesh.subTriVert, hkc, hkn, ↓reduceIte]
              have hs_eq := hsubPos_s (τ, nextFin3 c)
              change ⟪‖q‖⁻¹ • q,
                M.pos (Sum.inr (icosahedronMesh0.toEdgeCanon (τ, nextFin3 c)) : M.Vert)⟫ = _
              erw [hs_eq]
              have hnp_n : nextFin3 (nextFin3 c) = prevFin3 c ∧ prevFin3 (nextFin3 c) = c := by
                fin_cases c <;> decide
              rw [hnp_n.1, hnp_n.2, real_inner_smul_left, inner_smul_right, inner_add_right,
                hq_up, hq_uc]
              ring
          rw [hval_k]
          refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
          rw [div_pow, div_pow, mul_pow, hsq3_sq, hphi_sq, hq_sq,
            show (2 * Real.cos canI1Alpha) ^ 2 = 2 * (2 * Real.cos canI1Alpha ^ 2) by ring,
            h2cosa_sq]
          rw [div_le_div_iff₀ (by norm_num) (by positivity)]
          have hid32 : 3 * (4 + 6 * γ) ^ 2 -
              (goldenRatioPhi + 1) * ((11 + 14 * γ) * (2 * (1 + γ))) = 16 / 5 := by
            dsimp [goldenRatioPhi, γ]
            field_simp [hsq5_pos.ne']
            ring_nf
            rw [show Real.sqrt 5 ^ 3 = Real.sqrt 5 ^ 2 * Real.sqrt 5 by ring, hsq5_sq]
            ring
          linarith
      have hle1_k : ⟪‖q‖⁻¹ • q, M.pos (M.triVert (τ0, Sum.inl c) k)⟫ ≤ 1 := by
        have hcs := real_inner_le_norm (‖q‖⁻¹ • q) (M.pos (M.triVert (τ0, Sum.inl c) k))
        have hzq_n : ‖‖q‖⁻¹ • q‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hq_pos.ne']
        rwa [hzq_n, M.pos_norm _, mul_one] at hcs
      exact Real.strictAntiOn_arccos.antitoneOn
        ⟨by linarith [div_pos hphi_pos hsq3_pos], hin_ge.trans hle1_k⟩
        ⟨by linarith [div_pos hphi_pos hsq3_pos], hle1_k⟩ hin_ge
    · -- Central facet `(τ0, Sum.inr ())`: test `z_τ = ‖s_τ‖⁻¹ • s_τ`!
      let τ : Fin 20 := τ0
      obtain ⟨_, hs_pos, hon_k, _⟩ := hcent_circum τ
      set s_τ := icoPos0 (rawIcoTri0 τ 0) + icoPos0 (rawIcoTri0 τ 1) + icoPos0 (rawIcoTri0 τ 2)
      let z_τ : Metric.sphere C.c C.r_mid := ⟨‖s_τ‖⁻¹ • s_τ, by
        change ‖s_τ‖⁻¹ • s_τ ∈ Metric.sphere (0 : Euc 3) 1
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_inv, abs_norm, inv_mul_cancel₀ hs_pos.ne']⟩
      refine (projectedFacetCircumradius_le P C.c_mem_interior C.r_mid_pos _ z_τ).trans ?_
      unfold facetMaxVertexDist
      rw [Finset.sup'_le_iff]
      intro u huF
      have himg : u.1 ∈ Set.range (fun k : Fin 3 ↦ canI1Pos (M.triVert (τ0, Sum.inr ()) k)) :=
        (heFacet (τ0, Sum.inr ())).2 ▸ ⟨u, huF, rfl⟩
      obtain ⟨k, hk_u⟩ := himg
      have hu_eq : u = eVert (M.triVert (τ0, Sum.inr ()) k) := Subtype.ext hk_u.symm
      rw [hu_eq, sphericalDist_eq_mul_arccos C.r_mid_pos]
      change 1 * Real.arccos ⟪(1 : ℝ)⁻¹ • (‖s_τ‖⁻¹ • s_τ - 0),
        (1 : ℝ)⁻¹ • ((projectedVertex (N := 2) P C.c_mem_interior C.r_mid_pos
          (eVert (M.triVert (τ, Sum.inr ()) k)) : Euc 3) - 0)⟫ ≤ _
      rw [one_mul, inv_one, one_smul, one_smul, sub_zero, sub_zero, hproj_val, hon_k k]
  have hrmax_eq : maxVoronoiRadius C / C.r_mid = Real.arccos (goldenRatioPhi / Real.sqrt 3) := by
    change maxVoronoiRadius C / 1 = _
    rw [div_one]
    exact le_antisymm hrmax_le hrmax_ge
  exact ⟨hrmax_eq, hrmax_eq ▸ harc_lt_pi8⟩

/-- Combined conditioning and Voronoi bundle for `canonicalIcosahedronI1_midsphere`. -/
theorem canonicalIcosahedronI1_conditioning_and_voronoi :
    let P := canonicalIcosahedronI1
    let C := canonicalIcosahedronI1_midsphere
    C.canCircumradius = canI1R2 ∧
    (∀ v : P.Vertex,
      ((∃ i : Fin 12, v.1 = canI1Pos (Sum.inl i)) → C.canTangentLen v = canI1TanU) ∧
      ((∃ e : icosahedronMesh0.EdgeCanon, v.1 = canI1Pos (Sum.inr e)) →
        C.canTangentLen v = canI1TanW)) ∧
    (∀ T : PullingTriangulation P,
      maxConductanceDeg P T =
        (2 * canI1TanW ^ 2 + (canI1TanU + canI1TanW) ^ 2) /
          ((canI1TanU + 2 * canI1TanW) * canI1TanU * canI1TanW ^ 2) ∧
      maxConductanceDegOf P (orbitAvgConductance P T) (orbitAvgBaryWeight P T) =
        (2 * canI1TanW ^ 2 + (canI1TanU + canI1TanW) ^ 2) /
          ((canI1TanU + 2 * canI1TanW) * canI1TanU * canI1TanW ^ 2)) ∧
    maxVoronoiRadius C / C.r_mid = Real.arccos (goldenRatioPhi / Real.sqrt 3) ∧
    maxVoronoiRadius C / C.r_mid < Real.pi / 8 :=
  ⟨canonicalIcosahedronI1_conditioning.1,
   canonicalIcosahedronI1_conditioning.2.1,
   canonicalIcosahedronI1_conditioning.2.2,
   canonicalIcosahedronI1_voronoi.1,
   canonicalIcosahedronI1_voronoi.2⟩

/-- **Proposition `prop_canonical_I1_witness` (`prop:canonical-I1-witness`,
`AlexandrovSpectralPolytopes-2026.tex` L984–1063)**:
complete closed-form certification of the $42$-vertex canonical geodesic icosahedron
`canonicalIcosahedronI1 : ConvexPolytope 3` with unit midsphere
`canonicalIcosahedronI1_midsphere` (`r_mid = 1, c = 0`), Bobenko–Springborn Delaunay triangulation
`canonicalIcosahedronI1_delaunay3`, `42` vertices, `120` unit-sphere-tangent edges, `80` strictly
acute triangular facets, exact circle-packing tangent lengths `(canI1TanU, canI1TanW)`, exact
canonical conditioning ratio `M_deg^{can}`, and exact spherical Voronoi covering ratio
`maxVoronoiRadius / r_mid = arccos(φ / √3) < π / 8` (certifying simultaneous strong and weak
midsphere non-vacuity!). -/
theorem prop_canonical_I1_witness :
    let P := canonicalIcosahedronI1
    let C := canonicalIcosahedronI1_midsphere
    Fintype.card P.Vertex = 42 ∧
    P.oneSkeleton.edgeFinset.card = 120 ∧
    Fintype.card P.Facet = 80 ∧
    ((Fintype.card P.Vertex : ℤ) - P.oneSkeleton.edgeFinset.card + Fintype.card P.Facet = 2) ∧
    IsSimplicialPolytope P ∧
    C.HasEdgeSegmentTangency ∧
    C.c = 0 ∧ C.r_mid = 1 ∧
    C.canCircumradius = canI1R2 ∧
    canI1R2 = (Real.cos (Real.pi / 10))⁻¹ ∧
    canI1R1 = (Real.cos (canI1Alpha - Real.pi / 10))⁻¹ ∧
    canI1TanW = Real.tan (Real.pi / 10) ∧
    canI1TanU = Real.tan (canI1Alpha - Real.pi / 10) ∧
    (∀ (F : P.Facet) {u v w : P.Vertex},
      u ∈ F.vertices → v ∈ F.vertices → w ∈ F.vertices →
      u ≠ w → v ≠ w → u ≠ v →
      InnerProductGeometry.angle (u.1 - w.1) (v.1 - w.1) < Real.pi / 2) ∧
    (∀ T : PullingTriangulation P,
      maxConductanceDeg P T =
        (2 * canI1TanW ^ 2 + (canI1TanU + canI1TanW) ^ 2) /
          ((canI1TanU + 2 * canI1TanW) * canI1TanU * canI1TanW ^ 2) ∧
      maxConductanceDegOf P (orbitAvgConductance P T) (orbitAvgBaryWeight P T) =
        (2 * canI1TanW ^ 2 + (canI1TanU + canI1TanW) ^ 2) /
          ((canI1TanU + 2 * canI1TanW) * canI1TanU * canI1TanW ^ 2)) ∧
    maxVoronoiRadius C / C.r_mid = Real.arccos (goldenRatioPhi / Real.sqrt 3) ∧
    maxVoronoiRadius C / C.r_mid = Real.arccos ((1 + Real.sqrt 5) / (2 * Real.sqrt 3)) ∧
    maxVoronoiRadius C / C.r_mid < Real.pi / 8 ∧
    Nonempty (IntrinsicDelaunay3 P) := by
  have hstr := canonicalIcosahedronI1_structure
  have htrig := canI1_trig_and_radical_props
  have hcv := canonicalIcosahedronI1_conditioning_and_voronoi
  have hac := canonicalIcosahedronI1_facets_acute.1
  have heuler :
      (Fintype.card canonicalIcosahedronI1.Vertex : ℤ) -
        canonicalIcosahedronI1.oneSkeleton.edgeFinset.card +
        Fintype.card canonicalIcosahedronI1.Facet = 2 := by
    rw [hstr.2.2.2.1, hstr.2.2.2.2.2.2.2.2.1, hstr.2.2.2.2.2.1]
    exact v3_canonical_I1_euler
  exact ⟨hstr.2.2.2.1, hstr.2.2.2.2.2.2.2.2.1, hstr.2.2.2.2.2.1, heuler,
    hstr.2.2.2.2.2.2.2.1, canonicalIcosahedronI1_hasEdgeSegmentTangency,
    rfl, rfl, hcv.1,
    htrig.2.2.2.2.2.2.2.2.2.2.1,
    htrig.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    htrig.2.2.2.2.2.2.2.2.2.2.2.1,
    htrig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun F {u v w} hu hv hw huw hvw huv ↦ (hac F hu hv hw huw hvw huv).2,
    hcv.2.2.1, hcv.2.2.2.1,
    hcv.2.2.2.1.trans htrig.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hcv.2.2.2.2, ⟨canonicalIcosahedronI1_delaunay3⟩⟩

end RoughRicciPolytopes

end

