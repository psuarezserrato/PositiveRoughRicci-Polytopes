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

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
public import RoughRicciPolytopes.Midsphere3.PolarMidsphereAndBalancing
public import RoughRicciPolytopes.Spectral.TheoremA

/-!
# Planar-Slice Boundary Diameter and Spherical Ring Lemma (`Midsphere3/SphericalRingLemma`)

This module establishes two foundational geometric ingredients of MainTheorem B
(`thm:3d-canonical-spectral-sandwich`, `AlexandrovSpectralPolytopes-2026.tex` L1077–1156):

1. **Planar-Slice Boundary Diameter Bound (`lem_cauchy_planar_slice_diam`, `eq:cauchy-planar-slice`,
   L1080–1085, L1120–1124)**:
   For every $d \ge 3$ and every convex $d$-polytope $P \subset \mathbb{R}^d$ contained in a closed
   Euclidean ball $\overline{B}^d(x_0, R_{\mathrm{out}})$, its intrinsic boundary diameter satisfies
   $D_{\partial P} \le \pi\,R_{\mathrm{out}}$.
2. **Canonical Tangent Lengths, Primal Cap Disjointness & Spherical Ring Lemma
   (`thm_spherical_ring_lemma`, L1100–1110, L1135–1156)**:
   - Unconditional strict exterior vertex inequality `C.r_mid < dist u.1 C.c` for every vertex `u`
     of `C.P_can`, normalized canonical circumradius `canCircumradius C > 1`, circle-packing tangent
     lengths `canTangentLen C u > 0`, and cap angular radii `canCapAngle C u ∈ (0, π / 2)`;
   - Segment-tangency predicate `CanonicalMidsphere3.HasEdgeSegmentTangency C` (`p_e ∈ segment u v`,
     automatically upgrading to `openSegment u v`), additive edge-length law
     `‖u.1 - v.1‖ = C.r_mid * (canTangentLen C u + canTangentLen C v)`, and pairwise disjointness of
     open primal vertex caps `primalVertexOpenCap C u` on `RoundSphere 2 C.c C.r_mid`;
   - Intrinsic 2-connected link-cycle induction proving `canTangentLen C u / canTangentLen C v ≤
     sphericalRingConst δ₀ R₀`, the exact homogeneous degree-$0$ simplex stiffness trace identity
     `eq:ring-conductance-identity` bounded in `[√3, √3 κ_ring^2]`, and uniform edgewise canonical
     conductance comparability `2 / √3 ≤ H^2(∂P_can) c_{uv}^{can} ≤ (2 / √3) κ_ring^2`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter Module AffineSubspace
open scoped Classical ENNReal NNReal BigOperators Topology RealInnerProductSpace

namespace RoughRicciPolytopes

/-! ### 0. Pre-Verified Algebraic Helper Lemma (`T0`) -/

-- tier: T0
theorem v3_ring_conductance_upper_bound {t_min u v w κ : ℝ}
    (ht : 0 < t_min) (hu1 : t_min ≤ u) (hv1 : t_min ≤ v) (hw1 : t_min ≤ w)
    (hu2 : u ≤ κ * t_min) (hv2 : v ≤ κ * t_min) (hw2 : w ≤ κ * t_min) :
    ((u + v) ^ 2 + (v + w) ^ 2 + (w + u) ^ 2) /
        (4 * Real.sqrt ((u + v + w) * u * v * w)) ≤
      Real.sqrt 3 * κ ^ 2 := by
  have hu_pos : 0 < u := ht.trans_le hu1
  have hv_pos : 0 < v := ht.trans_le hv1
  have hw_pos : 0 < w := ht.trans_le hw1
  have hκ_ge1 : 1 ≤ κ := by
    have hle : t_min ≤ κ * t_min := hu1.trans hu2
    exact (le_mul_iff_one_le_left ht).mp hle
  have hκ_nn : 0 ≤ κ := by linarith
  have hrad_lb : 3 * t_min ^ 4 ≤ (u + v + w) * u * v * w := by
    have hsum : 3 * t_min ≤ u + v + w := by linarith
    have hp1 : 3 * t_min ^ 2 ≤ (u + v + w) * u := by
      calc 3 * t_min ^ 2 = (3 * t_min) * t_min := by ring
        _ ≤ (u + v + w) * u := mul_le_mul hsum hu1 ht.le (by positivity)
    have hp2 : 3 * t_min ^ 3 ≤ (u + v + w) * u * v := by
      calc 3 * t_min ^ 3 = (3 * t_min ^ 2) * t_min := by ring
        _ ≤ ((u + v + w) * u) * v := mul_le_mul hp1 hv1 ht.le (by positivity)
    calc 3 * t_min ^ 4 = (3 * t_min ^ 3) * t_min := by ring
      _ ≤ ((u + v + w) * u * v) * w := mul_le_mul hp2 hw1 ht.le (by positivity)
  have hsqrt_lb : Real.sqrt 3 * t_min ^ 2 ≤ Real.sqrt ((u + v + w) * u * v * w) := by
    have hlhs : Real.sqrt (3 * t_min ^ 4) = Real.sqrt 3 * t_min ^ 2 := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3),
        show t_min ^ 4 = (t_min ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg t_min)]
    rw [← hlhs]
    exact Real.sqrt_le_sqrt hrad_lb
  have hden_pos : 0 < 4 * Real.sqrt ((u + v + w) * u * v * w) := by
    have hpos_lb : 0 < Real.sqrt 3 * t_min ^ 2 := by positivity
    linarith
  have hnum_ub : (u + v) ^ 2 + (v + w) ^ 2 + (w + u) ^ 2 ≤ 12 * κ ^ 2 * t_min ^ 2 := by
    have h1 : (u + v) ^ 2 ≤ (2 * κ * t_min) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h2 : (v + w) ^ 2 ≤ (2 * κ * t_min) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have h3 : (w + u) ^ 2 ≤ (2 * κ * t_min) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    linarith [show 3 * (2 * κ * t_min) ^ 2 = 12 * κ ^ 2 * t_min ^ 2 by ring]
  rw [div_le_iff₀ hden_pos]
  have hrhs_lb : 12 * κ ^ 2 * t_min ^ 2 ≤
      Real.sqrt 3 * κ ^ 2 * (4 * Real.sqrt ((u + v + w) * u * v * w)) := by
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    calc 12 * κ ^ 2 * t_min ^ 2
        = (4 * Real.sqrt 3 * κ ^ 2) * (Real.sqrt 3 * t_min ^ 2) := by
          calc 12 * κ ^ 2 * t_min ^ 2 = 4 * 3 * κ ^ 2 * t_min ^ 2 := by ring
            _ = 4 * (Real.sqrt 3 * Real.sqrt 3) * κ ^ 2 * t_min ^ 2 := by rw [hsq3]
            _ = (4 * Real.sqrt 3 * κ ^ 2) * (Real.sqrt 3 * t_min ^ 2) := by ring
      _ ≤ (4 * Real.sqrt 3 * κ ^ 2) * Real.sqrt ((u + v + w) * u * v * w) :=
          mul_le_mul_of_nonneg_left hsqrt_lb (by positivity)
      _ = Real.sqrt 3 * κ ^ 2 * (4 * Real.sqrt ((u + v + w) * u * v * w)) := by ring
  exact hnum_ub.trans hrhs_lb

/-! ### 1. Planar-Slice Boundary Diameter Bound (`lem_cauchy_planar_slice_diam`) -/

/-- Extend any submodule `S` of finite dimension `≤ 2` inside `Euc d` (`3 ≤ d`) to an exact
$2$-dimensional submodule `V₂` (`Module.finrank ℝ V₂ = 2` with `S ≤ V₂`). -/
private theorem exists_finrank_two_superset {d : ℕ} (hd : 3 ≤ d)
    (S : Submodule ℝ (Euc d)) (hS : Module.finrank ℝ S ≤ 2) :
    ∃ V₂ : Submodule ℝ (Euc d), S ≤ V₂ ∧ Module.finrank ℝ V₂ = 2 := by
  have hE : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
  have step_up : ∀ (W : Submodule ℝ (Euc d)), Module.finrank ℝ W < 2 →
      ∃ W' : Submodule ℝ (Euc d), W ≤ W' ∧ Module.finrank ℝ W' = Module.finrank ℝ W + 1 := by
    intro W hW
    have hlt_top : Module.finrank ℝ W < Module.finrank ℝ (Euc d) := by omega
    have hne_top : W ≠ ⊤ := fun htop ↦ by
      rw [htop, finrank_top] at hlt_top
      exact lt_irrefl _ hlt_top
    obtain ⟨v, hv_not⟩ : ∃ v : Euc d, v ∉ W := by
      by_contra hall
      push Not at hall
      exact hne_top (eq_top_iff.mpr fun x _ ↦ hall x)
    refine ⟨W ⊔ (ℝ ∙ v), le_sup_left, ?_⟩
    have hv0 : v ≠ 0 := fun h0 ↦ hv_not (h0 ▸ W.zero_mem)
    have hdisj : Disjoint W (ℝ ∙ v) := by
      rw [Submodule.disjoint_def]
      intro z hzW hzv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hzv
      by_cases hc : c = 0
      · simp [hc]
      · exfalso
        have hv_in : v ∈ W := by
          simpa [inv_smul_smul₀ hc] using W.smul_mem c⁻¹ hzW
        exact hv_not hv_in
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq W (ℝ ∙ v)
    rw [disjoint_iff.mp hdisj, finrank_bot, add_zero, finrank_span_singleton hv0] at hadd
    exact hadd
  rcases Nat.eq_or_lt_of_le hS with h2 | hlt2
  · exact ⟨S, le_rfl, h2⟩
  · obtain ⟨W₁, hSW₁, hW₁⟩ := step_up S hlt2
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hlt2) with h1 | h0
    · exact ⟨W₁, hSW₁, by omega⟩
    · obtain ⟨W₂, hW₁W₂, hW₂⟩ := step_up W₁ (by omega)
      exact ⟨W₂, hSW₁.trans hW₁W₂, by omega⟩

/-- **Planar-Slice Boundary Diameter Bound (`eq:cauchy-planar-slice`,
`AlexandrovSpectralPolytopes-2026.tex` L1080–1085, L1120–1124)**:
for every dimension $d \ge 3$ and every convex $d$-polytope $P \subset \mathbb{R}^d$ contained in a
closed Euclidean ball $\overline{B}^d(x_0, R_{\mathrm{out}})$ (`0 < R_out`), the intrinsic boundary
diameter satisfies
$$D_{\partial P} \le \pi\,R_{\mathrm{out}}.$$ -/
theorem lem_cauchy_planar_slice_diam {d : ℕ} (hd : 3 ≤ d) (P : ConvexPolytope d)
    (x₀ : Euc d) {R_out : ℝ} (hR_pos : 0 < R_out)
    (hsub : P.carrier ⊆ Metric.closedBall x₀ R_out) :
    boundaryDiam P ≤ Real.pi * R_out := by
  have hd2 : 2 ≤ d := by omega
  unfold boundaryDiam
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun x _ y _ ↦ ?_
  -- Prove `dist x y ≤ Real.pi * (R_out + ε)` for every `ε > 0`:
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  set ε' : ℝ := ε / (2 * Real.pi)
  have hε'_pos : 0 < ε' := div_pos hε (mul_pos two_pos Real.pi_pos)
  set R' : ℝ := R_out + ε'
  have hR'_gt : R_out < R' := by dsimp [R']; linarith
  have hR'_pos : 0 < R' := hR_pos.trans hR'_gt
  set c_int : Euc d := boundaryCenter P
  have hc_int : c_int ∈ interior P.carrier := boundaryCenter_mem_interior P
  -- Construct a 2D subspace `V₂ ≤ Euc d` containing `x.val - c_int` and `y.val - c_int`:
  let S₀ : Submodule ℝ (Euc d) := Submodule.span ℝ ({x.val - c_int, y.val - c_int} : Set (Euc d))
  have hS₀_le2 : Module.finrank ℝ S₀ ≤ 2 :=
    (finrank_span_le_card ({x.val - c_int, y.val - c_int} : Set (Euc d))).trans
      (by
        classical
        rw [Set.toFinset_insert, Set.toFinset_singleton]
        exact (Finset.card_insert_le _ _).trans (by simp))
  obtain ⟨V₂, hS₀_V₂, hfin2⟩ := exists_finrank_two_superset hd S₀ hS₀_le2
  let b₂ : OrthonormalBasis (Fin 2) ℝ V₂ :=
    (stdOrthonormalBasis ℝ V₂).reindex (Fintype.equivOfCardEq (by simp [hfin2]))
  obtain ⟨e₁, he₁_def⟩ : ∃ v : Euc d, v = (b₂ 0).1 := ⟨_, rfl⟩
  obtain ⟨e₂, he₂_def⟩ : ∃ v : Euc d, v = (b₂ 1).1 := ⟨_, rfl⟩
  have he₁_mem : e₁ ∈ V₂ := he₁_def ▸ (b₂ 0).2
  have he₂_mem : e₂ ∈ V₂ := he₂_def ▸ (b₂ 1).2
  have he₁_norm : ‖e₁‖ = 1 := he₁_def ▸ b₂.orthonormal.1 0
  have he₂_norm : ‖e₂‖ = 1 := he₂_def ▸ b₂.orthonormal.1 1
  have he₁₂_orth : ⟪e₁, e₂⟫ = 0 := by
    rw [he₁_def, he₂_def]
    exact b₂.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
  have he₂₁_orth : ⟪e₂, e₁⟫ = 0 := (real_inner_comm e₁ e₂).trans he₁₂_orth
  have hV₂_decomp : ∀ v ∈ V₂, v = ⟪e₁, v⟫ • e₁ + ⟪e₂, v⟫ • e₂ := by
    intro v hv
    have hrepr := b₂.sum_repr ⟨v, hv⟩
    rw [Fin.sum_univ_two, b₂.repr_apply_apply, b₂.repr_apply_apply] at hrepr
    have hval := (congrArg Subtype.val hrepr).symm
    change v = ⟪(b₂ 0).1, v⟫ • (b₂ 0).1 + ⟪(b₂ 1).1, v⟫ • (b₂ 1).1 at hval
    rwa [← he₁_def, ← he₂_def] at hval
  -- Affine 2-plane `P_slice = c_int + V₂` and planar slice `Q = P.carrier ∩ P_slice`:
  let P_slice : Set (Euc d) := {z : Euc d | z - c_int ∈ V₂}
  have hc_Ps : c_int ∈ P_slice := by show c_int - c_int ∈ V₂; simp [V₂.zero_mem]
  have hx_Ps : x.val ∈ P_slice := hS₀_V₂ (Submodule.subset_span (by simp))
  have hy_Ps : y.val ∈ P_slice := hS₀_V₂ (Submodule.subset_span (by simp))
  let Q : Set (Euc d) := P.carrier ∩ P_slice
  have hPs_closed : IsClosed P_slice :=
    V₂.isClosed_of_finiteDimensional.preimage (continuous_id.sub continuous_const)
  have hQ_compact : IsCompact Q := P.isCompact.inter_right hPs_closed
  have hQ_conv : Convex ℝ Q := by
    refine P.convex.inter fun z₁ hz₁ z₂ hz₂ a b _ _ hab ↦ ?_
    show (a • z₁ + b • z₂) - c_int ∈ V₂
    have hrew : (a • z₁ + b • z₂) - c_int = a • (z₁ - c_int) + b • (z₂ - c_int) := by
      calc (a • z₁ + b • z₂) - c_int = (a • z₁ + b • z₂) - (a + b) • c_int := by rw [hab, one_smul]
        _ = a • (z₁ - c_int) + b • (z₂ - c_int) := by module
    rw [hrew]
    exact V₂.add_mem (V₂.smul_mem a hz₁) (V₂.smul_mem b hz₂)
  have hc_Q : c_int ∈ Q := ⟨interior_subset hc_int, hc_Ps⟩
  have hx_Q : x.val ∈ Q := ⟨P.isClosed.frontier_subset x.mem_frontier, hx_Ps⟩
  have hy_Q : y.val ∈ Q := ⟨P.isClosed.frontier_subset y.mem_frontier, hy_Ps⟩
  -- Orthogonal projection `x₀'` of `x₀` onto `P_slice` satisfies `∀ z ∈ Q, ‖z - x₀'‖ ≤ R_out`:
  let x₀' : Euc d := c_int + (⟪e₁, x₀ - c_int⟫ • e₁ + ⟪e₂, x₀ - c_int⟫ • e₂)
  have hx₀'_Ps : x₀' ∈ P_slice := by
    show x₀' - c_int ∈ V₂
    dsimp [x₀']
    rw [add_sub_cancel_left]
    exact V₂.add_mem (V₂.smul_mem _ he₁_mem) (V₂.smul_mem _ he₂_mem)
  have hx₀'_orth : ∀ v ∈ V₂, ⟪x₀ - x₀', v⟫ = 0 := by
    intro v hv
    rw [hV₂_decomp v hv]
    have hdiff : x₀ - x₀' = (x₀ - c_int) - (⟪e₁, x₀ - c_int⟫ • e₁ + ⟪e₂, x₀ - c_int⟫ • e₂) := by
      dsimp [x₀']; abel
    rw [hdiff, inner_add_right, inner_smul_right, inner_smul_right]
    have h1 : ⟪(x₀ - c_int) - (⟪e₁, x₀ - c_int⟫ • e₁ + ⟪e₂, x₀ - c_int⟫ • e₂), e₁⟫ = 0 := by
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, he₁_norm, he₂₁_orth, real_inner_comm (x₀ - c_int) e₁]
      ring
    have h2 : ⟪(x₀ - c_int) - (⟪e₁, x₀ - c_int⟫ • e₁ + ⟪e₂, x₀ - c_int⟫ • e₂), e₂⟫ = 0 := by
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, he₂_norm, he₁₂_orth, real_inner_comm (x₀ - c_int) e₂]
      ring
    rw [h1, h2]; ring
  have hQ_ball : ∀ z ∈ Q, ‖z - x₀'‖ ≤ R_out := by
    intro z hz
    have hz_in : z - x₀' ∈ V₂ := by
      have hrew : z - x₀' = (z - c_int) - (x₀' - c_int) := by abel
      rw [hrew]
      exact V₂.sub_mem hz.2 hx₀'_Ps
    have horth : ⟪z - x₀', x₀' - x₀⟫ = 0 := by
      have h := hx₀'_orth (z - x₀') hz_in
      rw [real_inner_comm] at h
      have hneg : x₀' - x₀ = -(x₀ - x₀') := by abel
      rw [hneg, inner_neg_right, h, neg_zero]
    have hpyth : ‖z - x₀‖ ^ 2 = ‖z - x₀'‖ ^ 2 + ‖x₀' - x₀‖ ^ 2 := by
      have hsplit : z - x₀ = (z - x₀') + (x₀' - x₀) := by abel
      rw [hsplit, norm_add_sq_real, horth]
      ring
    have hz_R : ‖z - x₀‖ ≤ R_out := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hsub hz.1
    have hsq : ‖z - x₀'‖ ^ 2 ≤ R_out ^ 2 := by
      nlinarith [sq_nonneg ‖x₀' - x₀‖, pow_le_pow_left₀ (norm_nonneg _) hz_R 2]
    exact le_of_sq_le_sq hsq hR_pos.le
  -- Hilbert closest-point projection `projQ : Euc d → Euc d` onto the compact convex set `Q`:
  have hex_proj : ∀ z : Euc d, ∃ q ∈ Q, ∀ w ∈ Q, ‖z - q‖ ≤ ‖z - w‖ := by
    intro z
    have hcont : ContinuousOn (fun w : Euc d ↦ ‖z - w‖) Q :=
      (continuous_const.sub continuous_id).norm.continuousOn
    exact hQ_compact.exists_isMinOn ⟨c_int, hc_Q⟩ hcont
  let projQ : Euc d → Euc d := fun z ↦ Classical.choose (hex_proj z)
  have hprojQ_mem : ∀ z : Euc d, projQ z ∈ Q :=
    fun z ↦ (Classical.choose_spec (hex_proj z)).1
  have hprojQ_min : ∀ (z : Euc d), ∀ w ∈ Q, ‖z - projQ z‖ ≤ ‖z - w‖ :=
    fun z ↦ (Classical.choose_spec (hex_proj z)).2
  -- Variational inequality `⟪z - projQ z, w - projQ z⟫ ≤ 0` for all `w ∈ Q`:
  have hprojQ_var : ∀ (z : Euc d), ∀ w ∈ Q, ⟪z - projQ z, w - projQ z⟫ ≤ 0 := by
    intro z w hw
    by_contra hpos
    push Not at hpos
    set q := projQ z
    set u := z - q
    set v := w - q
    have hv_ne : 0 < ‖v‖ ^ 2 := by
      by_contra h0
      have hv0 : v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (not_lt.mp h0)
        (sq_nonneg _)))
      rw [hv0, inner_zero_right] at hpos
      exact lt_irrefl 0 hpos
    set t : ℝ := min 1 (⟪u, v⟫ / ‖v‖ ^ 2)
    have ht_pos : 0 < t := lt_min one_pos (div_pos hpos hv_ne)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_div : t ≤ ⟪u, v⟫ / ‖v‖ ^ 2 := min_le_right _ _
    let w_t : Euc d := (1 - t) • q + t • w
    have hwt_Q : w_t ∈ Q :=
      hQ_conv (hprojQ_mem z) hw (sub_nonneg.mpr ht_le1) ht_pos.le (by ring)
    have hdiff_wt : z - w_t = u - t • v := by dsimp [w_t, u, v]; module
    have hnorm_lt : ‖z - w_t‖ ^ 2 < ‖u‖ ^ 2 := by
      rw [hdiff_wt, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
        mul_pow, inner_smul_right]
      have htv : t * ‖v‖ ^ 2 ≤ ⟪u, v⟫ := (le_div_iff₀ hv_ne).mp ht_div
      have ht_mul : t ^ 2 * ‖v‖ ^ 2 ≤ t * ⟪u, v⟫ := by
        calc t ^ 2 * ‖v‖ ^ 2 = t * (t * ‖v‖ ^ 2) := by ring
          _ ≤ t * ⟪u, v⟫ := mul_le_mul_of_nonneg_left htv ht_pos.le
      have ht_in_pos : 0 < t * ⟪u, v⟫ := mul_pos ht_pos hpos
      linarith
    have hmin_le := pow_le_pow_left₀ (norm_nonneg _) (hprojQ_min z w_t hwt_Q) 2
    linarith
  -- Uniqueness from variational characterization & 1-Lipschitz non-expansiveness:
  have hprojQ_eq_of_var : ∀ (z q : Euc d), q ∈ Q →
      (∀ w ∈ Q, ⟪z - q, w - q⟫ ≤ 0) → projQ z = q := by
    intro z q hq hvar_q
    have h1 := hprojQ_var z q hq
    have h2 := hvar_q (projQ z) (hprojQ_mem z)
    have hsum : ‖projQ z - q‖ ^ 2 ≤ 0 := by
      have hneg1 : ⟪z - projQ z, projQ z - q⟫ = -⟪z - projQ z, q - projQ z⟫ := by
        rw [show projQ z - q = -(q - projQ z) by abel, inner_neg_right]
      have hid : ‖projQ z - q‖ ^ 2 =
          ⟪z - projQ z, q - projQ z⟫ + ⟪z - q, projQ z - q⟫ := by
        rw [← real_inner_self_eq_norm_sq]
        have hs : projQ z - q = (z - q) - (z - projQ z) := by abel
        conv_lhs => rw [hs, inner_sub_left]
        rw [← hs, hneg1]
        ring
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm hsum (sq_nonneg _))))
  have hprojQ_lip : ∀ z₁ z₂ : Euc d, ‖projQ z₁ - projQ z₂‖ ≤ ‖z₁ - z₂‖ := by
    intro z₁ z₂
    have h1 := hprojQ_var z₁ (projQ z₂) (hprojQ_mem z₂)
    have h2 := hprojQ_var z₂ (projQ z₁) (hprojQ_mem z₁)
    have hin : ‖projQ z₁ - projQ z₂‖ ^ 2 ≤ ⟪z₁ - z₂, projQ z₁ - projQ z₂⟫ := by
      have hneg1 : ⟪z₁ - projQ z₁, projQ z₁ - projQ z₂⟫ =
          -⟪z₁ - projQ z₁, projQ z₂ - projQ z₁⟫ := by
        rw [show projQ z₁ - projQ z₂ = -(projQ z₂ - projQ z₁) by abel, inner_neg_right]
      have hid : ⟪z₁ - z₂, projQ z₁ - projQ z₂⟫ - ‖projQ z₁ - projQ z₂‖ ^ 2 =
          -⟪z₁ - projQ z₁, projQ z₂ - projQ z₁⟫ - ⟪z₂ - projQ z₂, projQ z₁ - projQ z₂⟫ := by
        rw [← real_inner_self_eq_norm_sq]
        conv_lhs => rw [show z₁ - z₂ =
          (z₁ - projQ z₁) - (z₂ - projQ z₂) + (projQ z₁ - projQ z₂) by abel]
        rw [inner_add_left, inner_sub_left, hneg1]
        ring
      linarith
    have hcs : ⟪z₁ - z₂, projQ z₁ - projQ z₂⟫ ≤ ‖z₁ - z₂‖ * ‖projQ z₁ - projQ z₂‖ :=
      real_inner_le_norm _ _
    by_cases h0 : ‖projQ z₁ - projQ z₂‖ = 0
    · rw [h0]; exact norm_nonneg _
    · have hpos : 0 < ‖projQ z₁ - projQ z₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  -- Every `z ∈ P_slice \ Q` projects into `frontier P.carrier`:
  have hprojQ_frontier : ∀ z ∈ P_slice, z ∉ Q → projQ z ∈ frontier P.carrier := by
    intro z hz_Ps hz_notQ
    have hq_P : projQ z ∈ P.carrier := (hprojQ_mem z).1
    refine ⟨subset_closure hq_P, fun hq_int ↦ ?_⟩
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq_int)
    have hzq_ne : z ≠ projQ z := fun heq ↦ hz_notQ (heq ▸ hprojQ_mem z)
    have hnorm_pos : 0 < ‖z - projQ z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzq_ne)
    set s : ℝ := min 1 (δ / (2 * ‖z - projQ z‖))
    have hs_pos : 0 < s := lt_min one_pos (div_pos hδ_pos (mul_pos two_pos hnorm_pos))
    have hs_le1 : s ≤ 1 := min_le_left _ _
    let w_s : Euc d := (1 - s) • projQ z + s • z
    have hws_ball : w_s ∈ Metric.ball (projQ z) δ := by
      rw [Metric.mem_ball, dist_eq_norm, show w_s - projQ z = s • (z - projQ z) by
        dsimp [w_s]; module, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
      have hs_div : s ≤ δ / (2 * ‖z - projQ z‖) := min_le_right _ _
      have hmul := mul_le_mul_of_nonneg_right hs_div hnorm_pos.le
      have hsimp : δ / (2 * ‖z - projQ z‖) * ‖z - projQ z‖ = δ / 2 := by
        field_simp [hnorm_pos.ne']
      linarith
    have hws_Ps : w_s ∈ P_slice := by
      show w_s - c_int ∈ V₂
      have hrew : w_s - c_int = (1 - s) • (projQ z - c_int) + s • (z - c_int) := by
        dsimp [w_s]; module
      rw [hrew]
      exact V₂.add_mem (V₂.smul_mem _ (hprojQ_mem z).2) (V₂.smul_mem _ hz_Ps)
    have hws_Q : w_s ∈ Q := ⟨hball hws_ball, hws_Ps⟩
    have hlt : ‖z - w_s‖ < ‖z - projQ z‖ := by
      rw [show z - w_s = (1 - s) • (z - projQ z) by dsimp [w_s]; module,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs_le1)]
      nlinarith
    exact not_lt_of_ge (hprojQ_min z w_s hws_Q) hlt
  -- Lift any boundary point `p ∈ Q ∩ frontier P.carrier` along an outward normal in `V₂` to
  -- `z_p` on the circle of radius `R'` around `x₀'` in `P_slice` with `projQ z_p = p`:
  have hex_circle_preimage : ∀ p : Euc d, p ∈ Q → p ∈ frontier P.carrier →
      ∃ z_p ∈ P_slice, ‖z_p - x₀'‖ = R' ∧ projQ z_p = p := by
    intro p hp_Q hp_fr
    have hp_fac := hp_fr
    rw [P.frontier_eq_biUnion_facets] at hp_fac
    obtain ⟨F_p, _, hp_Fp⟩ := Set.mem_iUnion₂.mp hp_fac
    obtain ⟨n_p, h_p, _, hh_p_pos, hFp_eq, hFp_le⟩ := F_p.exists_unit_normal hc_int
    let L : Euc d →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Euc d) n_p
    have hL_lt_c : L c_int < L p := by
      change ⟪n_p, c_int⟫ < ⟪n_p, p⟫
      have hp_h := hFp_eq p hp_Fp
      rw [inner_sub_right] at hp_h
      linarith
    have hL_le_P : ∀ w ∈ P.carrier, L w ≤ L p := fun w hw ↦ by
      change ⟪n_p, w⟫ ≤ ⟪n_p, p⟫
      have hp_h := hFp_eq p hp_Fp
      have hw_h := hFp_le w hw
      rw [inner_sub_right] at hp_h hw_h
      linarith
    let ν₀ : Euc d := L e₁ • e₁ + L e₂ • e₂
    have hν₀_V₂ : ν₀ ∈ V₂ := V₂.add_mem (V₂.smul_mem _ he₁_mem) (V₂.smul_mem _ he₂_mem)
    have hν₀_inner : ∀ v ∈ V₂, ⟪ν₀, v⟫ = L v := by
      intro v hv
      rw [hV₂_decomp v hv]
      dsimp [ν₀]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, he₁_norm, he₂_norm, he₁₂_orth, he₂₁_orth,
        map_add, map_smul, smul_eq_mul]
      ring
    have hν₀_ne : ν₀ ≠ 0 := by
      intro h0
      have hpc : p - c_int ∈ V₂ := hp_Q.2
      have hin := hν₀_inner (p - c_int) hpc
      rw [h0, inner_zero_left, map_sub] at hin
      linarith [hL_lt_c]
    have hν₀_pos : 0 < ‖ν₀‖ := norm_pos_iff.mpr hν₀_ne
    let ν : Euc d := ‖ν₀‖⁻¹ • ν₀
    have hν_V₂ : ν ∈ V₂ := V₂.smul_mem _ hν₀_V₂
    have hν_norm : ‖ν‖ = 1 := by
      dsimp [ν]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hν₀_pos),
        inv_mul_cancel₀ hν₀_pos.ne']
    -- Apply IVT to `φ(t) := ‖(p + t • ν) - x₀'‖` on `[0, 2 * R']`:
    let φ : ℝ → ℝ := fun t ↦ ‖(p + t • ν) - x₀'‖
    have hφ_cont : ContinuousOn φ (Set.Icc 0 (2 * R')) := by
      have : Continuous φ := by dsimp [φ]; fun_prop
      exact this.continuousOn
    have hφ0 : φ 0 ≤ R' := by
      dsimp [φ]; rw [zero_smul, add_zero]
      exact (hQ_ball p hp_Q).trans hR'_gt.le
    have hφ_end : R' ≤ φ (2 * R') := by
      dsimp [φ]
      have htri : ‖(2 * R') • ν‖ - ‖p - x₀'‖ ≤ ‖(p + (2 * R') • ν) - x₀'‖ := by
        have h := norm_sub_norm_le ((2 * R') • ν) (x₀' - p)
        rwa [norm_sub_rev x₀' p,
          show (2 * R') • ν - (x₀' - p) = (p + (2 * R') • ν) - x₀' by abel] at h
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos two_pos hR'_pos), hν_norm, mul_one]
        at htri
      linarith [hQ_ball p hp_Q, hR'_gt]
    obtain ⟨t_s, ht_mem, ht_eq⟩ := intermediate_value_Icc (mul_nonneg zero_le_two hR'_pos.le)
      hφ_cont ⟨hφ0, hφ_end⟩
    have ht_pos : 0 < t_s := by
      refine lt_of_le_of_ne ht_mem.1 fun h0 ↦ ?_
      subst h0
      dsimp [φ] at ht_eq
      rw [zero_smul, add_zero] at ht_eq
      linarith [hQ_ball p hp_Q, hR'_gt]
    let z_p : Euc d := p + t_s • ν
    have hzp_Ps : z_p ∈ P_slice := by
      show z_p - c_int ∈ V₂
      rw [show z_p - c_int = (p - c_int) + t_s • ν by dsimp [z_p]; abel]
      exact V₂.add_mem hp_Q.2 (V₂.smul_mem _ hν_V₂)
    refine ⟨z_p, hzp_Ps, ht_eq, hprojQ_eq_of_var z_p p hp_Q fun w hw ↦ ?_⟩
    have hw_sub : w - p ∈ V₂ := by
      rw [show w - p = (w - c_int) - (p - c_int) by abel]
      exact V₂.sub_mem hw.2 hp_Q.2
    have hzp_sub : z_p - p = t_s • ν := by dsimp [z_p]; abel
    rw [hzp_sub]
    dsimp [ν]
    rw [smul_smul, real_inner_smul_left, hν₀_inner (w - p) hw_sub, map_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos ht_pos (inv_pos.mpr hν₀_pos)).le
      (sub_nonpos.mpr (hL_le_P w hw.1))
  obtain ⟨z_x, hzx_Ps, hzx_norm, hzx_proj⟩ := hex_circle_preimage x.val hx_Q x.mem_frontier
  obtain ⟨z_y, hzy_Ps, hzy_norm, hzy_proj⟩ := hex_circle_preimage y.val hy_Q y.mem_frontier
  -- Parameterize the shorter circular arc on `P_slice` from `z_x` to `z_y`:
  obtain ⟨u₁, hu₁_def⟩ : ∃ v : Euc d, v = (R')⁻¹ • (z_x - x₀') := ⟨_, rfl⟩
  obtain ⟨u₂, hu₂_def⟩ : ∃ v : Euc d, v = (R')⁻¹ • (z_y - x₀') := ⟨_, rfl⟩
  have hu₁_V₂ : u₁ ∈ V₂ := by
    rw [hu₁_def, show z_x - x₀' = (z_x - c_int) - (x₀' - c_int) by abel]
    exact V₂.smul_mem _ (V₂.sub_mem hzx_Ps hx₀'_Ps)
  have hu₂_V₂ : u₂ ∈ V₂ := by
    rw [hu₂_def, show z_y - x₀' = (z_y - c_int) - (x₀' - c_int) by abel]
    exact V₂.smul_mem _ (V₂.sub_mem hzy_Ps hx₀'_Ps)
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [hu₁_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR'_pos),
      hzx_norm, inv_mul_cancel₀ hR'_pos.ne']
  have hu₂_norm : ‖u₂‖ = 1 := by
    rw [hu₂_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR'_pos),
      hzy_norm, inv_mul_cancel₀ hR'_pos.ne']
  set θ : ℝ := InnerProductGeometry.angle u₁ u₂
  have hθ_nn : 0 ≤ θ := InnerProductGeometry.angle_nonneg u₁ u₂
  have hθ_le_pi : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi u₁ u₂
  have hcos_θ : ⟪u₁, u₂⟫ = Real.cos θ := by
    have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm u₁ u₂
    rw [hu₁_norm, hu₂_norm, mul_one, mul_one] at h
    exact h.symm
  -- Construct a unit vector `w_⊥ ∈ V₂` orthogonal to `u₁` with `u₂ = cos θ • u₁ + sin θ • w_⊥`:
  have hex_w_orth : ∃ w_orth ∈ V₂, ‖w_orth‖ = 1 ∧ ⟪u₁, w_orth⟫ = 0 ∧
      u₂ = Real.cos θ • u₁ + Real.sin θ • w_orth := by
    let v_perp : Euc d := u₂ - Real.cos θ • u₁
    have hvp_V₂ : v_perp ∈ V₂ := V₂.sub_mem hu₂_V₂ (V₂.smul_mem _ hu₁_V₂)
    have hvp_orth : ⟪u₁, v_perp⟫ = 0 := by
      dsimp [v_perp]
      rw [inner_sub_right, inner_smul_right, hcos_θ, real_inner_self_eq_norm_sq, hu₁_norm]
      ring
    have hvp_norm : ‖v_perp‖ = Real.sin θ := by
      have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ_nn hθ_le_pi
      have hsq : ‖v_perp‖ ^ 2 = Real.sin θ ^ 2 := by
        dsimp [v_perp]
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hu₁_norm, hu₂_norm,
          inner_smul_right, real_inner_comm u₁ u₂, hcos_θ]
        have := Real.sin_sq_add_cos_sq θ
        nlinarith
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hsin_nn]
    by_cases hsin0 : Real.sin θ = 0
    · -- Rotate `u₁` by `90°` inside `V₂` via `(e₁, e₂)`:
      let rot : Euc d := (-⟪e₂, u₁⟫) • e₁ + ⟪e₁, u₁⟫ • e₂
      have hrot_V₂ : rot ∈ V₂ := V₂.add_mem (V₂.smul_mem _ he₁_mem) (V₂.smul_mem _ he₂_mem)
      have hrot_norm : ‖rot‖ = 1 := by
        have hu₁_eq := hV₂_decomp u₁ hu₁_V₂
        have hu₁_sq : 1 = ⟪e₁, u₁⟫ ^ 2 + ⟪e₂, u₁⟫ ^ 2 := by
          have h1 : ‖u₁‖ ^ 2 = 1 := by rw [hu₁_norm, one_pow]
          conv_lhs => rw [← h1, hu₁_eq]
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
            Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, he₁_norm, he₂_norm,
            inner_smul_left, inner_smul_right, he₁₂_orth]
          simp
        have hrot_sq : ‖rot‖ ^ 2 = 1 := by
          dsimp [rot]
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            mul_pow, mul_pow, sq_abs, sq_abs, he₁_norm, he₂_norm,
            inner_smul_left, inner_smul_right, he₁₂_orth]
          simp; linarith
        have hnn_rot := norm_nonneg rot
        exact (sq_eq_one_iff.mp hrot_sq).resolve_right (by linarith)
      have hrot_orth : ⟪u₁, rot⟫ = 0 := by
        conv_lhs => rw [hV₂_decomp u₁ hu₁_V₂]
        dsimp [rot]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
          real_inner_self_eq_norm_sq, he₁_norm, he₂_norm, he₁₂_orth, he₂₁_orth]
        ring
      have hvp0 : v_perp = 0 := norm_eq_zero.mp (hvp_norm.trans hsin0)
      refine ⟨rot, hrot_V₂, hrot_norm, hrot_orth, ?_⟩
      rw [hsin0, zero_smul, add_zero]
      exact sub_eq_zero.mp hvp0
    · have hsin_pos : 0 < Real.sin θ :=
        lt_of_le_of_ne (Real.sin_nonneg_of_nonneg_of_le_pi hθ_nn hθ_le_pi) (Ne.symm hsin0)
      let w_orth : Euc d := (Real.sin θ)⁻¹ • v_perp
      refine ⟨w_orth, V₂.smul_mem _ hvp_V₂, ?_, ?_, ?_⟩
      · dsimp [w_orth]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsin_pos), hvp_norm,
          inv_mul_cancel₀ hsin0]
      · dsimp [w_orth]; rw [inner_smul_right, hvp_orth, mul_zero]
      · dsimp [w_orth, v_perp]
        rw [smul_smul, mul_inv_cancel₀ hsin0, one_smul, add_sub_cancel]
  obtain ⟨w_orth, hw_V₂, hw_norm, hw_orth, hu₂_decomp⟩ := hex_w_orth
  let arc : ℝ → Euc d :=
    fun t ↦ x₀' + R' • (Real.cos (t * θ) • u₁ + Real.sin (t * θ) • w_orth)
  have harc_Ps : ∀ t : ℝ, arc t ∈ P_slice := by
    intro t
    show arc t - c_int ∈ V₂
    rw [show arc t - c_int = (x₀' - c_int) +
        R' • (Real.cos (t * θ) • u₁ + Real.sin (t * θ) • w_orth) by dsimp [arc]; abel]
    exact V₂.add_mem hx₀'_Ps
      (V₂.smul_mem _ (V₂.add_mem (V₂.smul_mem _ hu₁_V₂) (V₂.smul_mem _ hw_V₂)))
  have harc_norm : ∀ t : ℝ, ‖arc t - x₀'‖ = R' := by
    intro t
    dsimp [arc]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hR'_pos]
    have hunit : ‖Real.cos (t * θ) • u₁ + Real.sin (t * θ) • w_orth‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, hu₁_norm, hw_norm,
        inner_smul_left, inner_smul_right, hw_orth]
      simp [Real.cos_sq_add_sin_sq]
    have hnn_u := norm_nonneg (Real.cos (t * θ) • u₁ + Real.sin (t * θ) • w_orth)
    have hn1 : ‖Real.cos (t * θ) • u₁ + Real.sin (t * θ) • w_orth‖ = 1 :=
      (sq_eq_one_iff.mp hunit).resolve_right (by linarith)
    rw [hn1, mul_one]
  have harc_notQ : ∀ t : ℝ, arc t ∉ Q := by
    intro t htQ
    have hle := hQ_ball (arc t) htQ
    rw [harc_norm t] at hle
    linarith
  have harc0 : arc 0 = z_x := by
    dsimp [arc]
    rw [hu₁_def]
    simp [smul_smul, mul_inv_cancel₀ hR'_pos.ne']
  have harc1 : arc 1 = z_y := by
    dsimp [arc]
    rw [one_mul, ← hu₂_decomp, hu₂_def, smul_smul, mul_inv_cancel₀ hR'_pos.ne',
      one_smul, add_sub_cancel]
  -- Chord bound `‖arc s - arc t‖ ≤ (Real.pi * R') * |s - t|`:
  have harc_lip : ∀ s t : ℝ, ‖arc s - arc t‖ ≤ (Real.pi * R') * |s - t| := by
    intro s t
    have hdiff : arc s - arc t =
        R' • ((Real.cos (s * θ) - Real.cos (t * θ)) • u₁ +
          (Real.sin (s * θ) - Real.sin (t * θ)) • w_orth) := by
      dsimp [arc]; module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hR'_pos]
    have hvec_sq :
        ‖(Real.cos (s * θ) - Real.cos (t * θ)) • u₁ +
          (Real.sin (s * θ) - Real.sin (t * θ)) • w_orth‖ ^ 2 =
        4 * Real.sin ((s - t) * θ / 2) ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, hu₁_norm, hw_norm,
        inner_smul_left, inner_smul_right, hw_orth]
      simp only [one_pow, mul_one, mul_zero, RCLike.conj_to_real]
      have hcs1 := Real.cos_sq_add_sin_sq (s * θ)
      have hcs2 := Real.cos_sq_add_sin_sq (t * θ)
      have hsub_cos : Real.cos ((s - t) * θ) =
          Real.cos (s * θ) * Real.cos (t * θ) + Real.sin (s * θ) * Real.sin (t * θ) := by
        rw [show (s - t) * θ = s * θ - t * θ by ring, Real.cos_sub]
      have hhalf : 1 - Real.cos ((s - t) * θ) = 2 * Real.sin ((s - t) * θ / 2) ^ 2 := by
        have h := Real.cos_two_mul ((s - t) * θ / 2)
        have h1 := Real.sin_sq_add_cos_sq ((s - t) * θ / 2)
        rw [show 2 * ((s - t) * θ / 2) = (s - t) * θ by ring] at h
        linarith
      linarith
    have hvec_norm :
        ‖(Real.cos (s * θ) - Real.cos (t * θ)) • u₁ +
          (Real.sin (s * θ) - Real.sin (t * θ)) • w_orth‖ ≤ θ * |s - t| := by
      rw [← Real.sqrt_sq (norm_nonneg _), hvec_sq,
        show 4 * Real.sin ((s - t) * θ / 2) ^ 2 = (2 * |Real.sin ((s - t) * θ / 2)|) ^ 2 by
          rw [mul_pow, sq_abs]; ring,
        Real.sqrt_sq (by positivity)]
      have hsin_le := @Real.abs_sin_le_abs ((s - t) * θ / 2)
      rw [abs_div, abs_mul, abs_of_nonneg hθ_nn, show |(2 : ℝ)| = 2 by norm_num] at hsin_le
      linarith
    calc R' * ‖(Real.cos (s * θ) - Real.cos (t * θ)) • u₁ +
            (Real.sin (s * θ) - Real.sin (t * θ)) • w_orth‖
        ≤ R' * (θ * |s - t|) := mul_le_mul_of_nonneg_left hvec_norm hR'_pos.le
      _ ≤ R' * (Real.pi * |s - t|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hθ_le_pi (abs_nonneg _)) hR'_pos.le
      _ = (Real.pi * R') * |s - t| := by ring
  -- Define the projected curve `δ : ℝ → ↥(frontier P.carrier)` and bound `eVariationOn`:
  let δ : ℝ → ↥(frontier P.carrier) :=
    fun t ↦ ⟨projQ (arc t), hprojQ_frontier (arc t) (harc_Ps t) (harc_notQ t)⟩
  have hδ_lip : ∀ s t : ℝ, dist (δ s) (δ t) ≤ (Real.pi * R') * |s - t| := by
    intro s t
    rw [Subtype.dist_eq, dist_eq_norm]
    exact (hprojQ_lip (arc s) (arc t)).trans (harc_lip s t)
  have hδ_cont : ContinuousOn δ (Set.Icc 0 1) := by
    refine Metric.continuousOn_iff.mpr fun t _ η hη ↦ ?_
    refine ⟨η / (Real.pi * R' + 1), div_pos hη (by positivity), fun s _ hst ↦ ?_⟩
    rw [Real.dist_eq] at hst
    have h1 := hδ_lip s t
    have h2 : (Real.pi * R') * |s - t| < (Real.pi * R' + 1) * (η / (Real.pi * R' + 1)) := by
      calc (Real.pi * R') * |s - t|
          ≤ (Real.pi * R' + 1) * |s - t| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (Real.pi * R' + 1) * (η / (Real.pi * R' + 1)) :=
            mul_lt_mul_of_pos_left hst (by positivity)
    have h3 : (Real.pi * R' + 1) * (η / (Real.pi * R' + 1)) = η :=
      mul_div_cancel₀ η (by positivity)
    linarith
  have hδ0 : δ 0 = x.toFrontier := Subtype.ext (by dsimp [δ]; rw [harc0, hzx_proj]; rfl)
  have hδ1 : δ 1 = y.toFrontier := Subtype.ext (by dsimp [δ]; rw [harc1, hzy_proj]; rfl)
  have hed_le : edist x y ≤ ENNReal.ofReal (Real.pi * R') := by
    rw [BoundaryPoint.boundaryEDist_eq_intrinsicEDist hd2, ← hδ0, ← hδ1]
    refine (TauCeti.intrinsicEDist_le_eVariationOn_Icc (zero_le_one : (0 : ℝ) ≤ 1) hδ_cont).trans ?_
    rw [eVariationOn]
    refine iSup_le fun ⟨n, u, hu_mono, hu_mem⟩ ↦ ?_
    have hsum_tel : ∀ k : ℕ,
        ∑ i ∈ Finset.range k, edist (δ (u (i + 1))) (δ (u i)) ≤
          ENNReal.ofReal ((Real.pi * R') * (u k - u 0)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have hstep_nn : 0 ≤ u (k + 1) - u k := sub_nonneg.mpr (hu_mono (Nat.le_succ k))
        have hk0_nn : 0 ≤ u k - u 0 := sub_nonneg.mpr (hu_mono (Nat.zero_le k))
        have hstep : edist (δ (u (k + 1))) (δ (u k)) ≤
            ENNReal.ofReal ((Real.pi * R') * (u (k + 1) - u k)) := by
          rw [edist_dist]
          refine ENNReal.ofReal_le_ofReal ?_
          simpa [abs_of_nonneg hstep_nn] using hδ_lip (u (k + 1)) (u k)
        calc ∑ i ∈ Finset.range k, edist (δ (u (i + 1))) (δ (u i)) +
              edist (δ (u (k + 1))) (δ (u k))
            ≤ ENNReal.ofReal ((Real.pi * R') * (u k - u 0)) +
                ENNReal.ofReal ((Real.pi * R') * (u (k + 1) - u k)) := add_le_add ih hstep
          _ = ENNReal.ofReal ((Real.pi * R') * (u (k + 1) - u 0)) := by
              rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) hk0_nn)
                (mul_nonneg (by positivity) hstep_nn)]
              congr 1; ring
    refine (hsum_tel n).trans (ENNReal.ofReal_le_ofReal ?_)
    have hu_le1 : u n - u 0 ≤ 1 := by linarith [(hu_mem 0).1, (hu_mem n).2]
    exact mul_le_of_le_one_right (mul_pos Real.pi_pos hR'_pos).le hu_le1
  have hdist_le : dist x y ≤ Real.pi * R' := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed_le
    rwa [edist_dist, ENNReal.toReal_ofReal dist_nonneg,
      ENNReal.toReal_ofReal (by positivity)] at h
  have hcalc : Real.pi * R' = Real.pi * R_out + ε / 2 := by
    dsimp [R', ε']
    field_simp [Real.pi_pos.ne']
  linarith

/-! ### 2. Canonical Vertex Radii, Segment Tangency & Primal Cap Disjointness -/

namespace CanonicalMidsphere3

variable {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P)

/-- Every vertex `u` of a canonical midsphere realization `C.P_can` lies strictly outside the
midsphere (`C.r_mid < dist u.1 C.c`, `AlexandrovSpectralPolytopes-2026.tex` L980). -/
theorem r_mid_lt_dist_vertex_center (u : C.P_can.Vertex) :
    C.r_mid < dist u.1 C.c := by
  -- First obtain some incident edge `Adj u v₀`:
  have hex_adj : ∃ v₀ : C.P_can.Vertex, C.P_can.oneSkeleton.Adj u v₀ := by
    have hcard2 : 2 ≤ Fintype.card C.P_can.Vertex := C.P_can.card_vertex_ge_two (by decide)
    obtain ⟨v', hv'_ne⟩ := Fintype.exists_ne_of_one_lt_card (by omega) u
    obtain ⟨W⟩ := C.P_can.oneSkeleton_connected.preconnected u v'
    cases W with
    | nil => exact (hv'_ne rfl).elim
    | @cons _ w₀ _ hadj _ => exact ⟨w₀, hadj⟩
  obtain ⟨v₀, hadj₀⟩ := hex_adj
  have hle : C.r_mid ≤ dist u.1 C.c :=
    C.r_mid_le_dist_center_of_mem_edge_line hadj₀
      (subset_affineSpan ℝ ({u.1, v₀.1} : Set (Euc 3)) (Set.mem_insert u.1 {v₀.1}))
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have heq' : dist u.1 C.c = C.r_mid := heq.symm
  -- Consider the continuous linear functional `ℓ(x) := ⟪C.c - u.1, x⟫`:
  let ℓ : Euc 3 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Euc 3) (C.c - u.1)
  have hℓ_c_gt : ℓ u.1 < ℓ C.c := by
    change ⟪C.c - u.1, u.1⟫ < ⟪C.c - u.1, C.c⟫
    have hdiff : ⟪C.c - u.1, C.c⟫ - ⟪C.c - u.1, u.1⟫ = dist u.1 C.c ^ 2 := by
      rw [← inner_sub_right, real_inner_self_eq_norm_sq, dist_comm, dist_eq_norm]
    rw [heq'] at hdiff
    linarith [sq_pos_of_pos C.r_mid_pos]
  -- Since `C.c ∈ convexHull ℝ C.P_can.vertices`, some vertex `v` satisfies `ℓ u.1 < ℓ v.1`:
  have hex_v : ∃ v : C.P_can.Vertex, v.1 ∈ C.P_can.carrier ∧ ℓ u.1 < ℓ v.1 := by
    by_contra hall
    push Not at hall
    have hc_le : ℓ C.c ≤ ℓ u.1 := by
      have hc_mem : C.c ∈ convexHull ℝ C.P_can.vertices :=
        C.P_can.carrier_eq_convexHull_vertices ▸ interior_subset C.c_mem_interior
      have hsub_le : convexHull ℝ C.P_can.vertices ⊆ {z : Euc 3 | ℓ z ≤ ℓ u.1} :=
        convexHull_min (fun z hz ↦ hall ⟨z, hz⟩ hz.1)
          (fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ by
            show ℓ (a • z₁ + b • z₂) ≤ ℓ u.1
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            calc a * ℓ z₁ + b * ℓ z₂ ≤ a * ℓ u.1 + b * ℓ u.1 :=
                  add_le_add (mul_le_mul_of_nonneg_left hz₁ ha) (mul_le_mul_of_nonneg_left hz₂ hb)
              _ = ℓ u.1 := by rw [← add_mul, hab, one_mul])
      exact hsub_le hc_mem
    linarith
  have hexp_self : IsExposed ℝ C.P_can.carrier C.P_can.carrier := fun _ ↦ ⟨0, by simp⟩
  obtain ⟨w, _, hadj_uw, hlt_w⟩ := C.P_can.exists_adj_gt_of_lt hexp_self u.2.1 ℓ hex_v
  have hu_eq_p : u.1 = C.tangencyPoint s(u, w) :=
    (C.dist_center_eq_r_mid_iff_eq_tangencyPoint hadj_uw
      (subset_affineSpan ℝ ({u.1, w.1} : Set (Euc 3)) (Set.mem_insert u.1 {w.1}))).mp heq'
  have horth : ⟪u.1 - C.c, w.1 - u.1⟫ = 0 := by
    have h := (C.tangency_on_edge_line_orth hadj_uw).2
    rwa [← hu_eq_p] at h
  have hℓ_eq : ℓ w.1 = ℓ u.1 := by
    change ⟪C.c - u.1, w.1⟫ = ⟪C.c - u.1, u.1⟫
    have h1 : ⟪C.c - u.1, w.1⟫ - ⟪C.c - u.1, u.1⟫ = -⟪u.1 - C.c, w.1 - u.1⟫ := by
      rw [← inner_sub_right, show C.c - u.1 = -(u.1 - C.c) by abel, inner_neg_left]
    linarith
  linarith

/-- Normalized vertex-to-midsphere radius ratio `‖u - c‖ / r_mid > 1`. -/
def canVertexNormRatio (u : C.P_can.Vertex) : ℝ :=
  dist u.1 C.c / C.r_mid

theorem one_lt_canVertexNormRatio (u : C.P_can.Vertex) :
    1 < C.canVertexNormRatio u :=
  (one_lt_div C.r_mid_pos).mpr (C.r_mid_lt_dist_vertex_center u)

theorem canVertexNormRatio_pos (u : C.P_can.Vertex) :
    0 < C.canVertexNormRatio u :=
  one_pos.trans (C.one_lt_canVertexNormRatio u)

/-- Normalized canonical circumradius $R_{\mathrm{can}}(G) := \max_{u \in V} \|u - c\|_2 /
r_{\mathrm{mid}} > 1$ (`AlexandrovSpectralPolytopes-2026.tex` L981). -/
def canCircumradius : ℝ :=
  (Finset.univ : Finset C.P_can.Vertex).sup'
    (Finset.univ_nonempty_iff.mpr (C.P_can.vertex_nonempty (by decide)))
    C.canVertexNormRatio

theorem canVertexNormRatio_le_canCircumradius (u : C.P_can.Vertex) :
    C.canVertexNormRatio u ≤ C.canCircumradius :=
  Finset.le_sup' C.canVertexNormRatio (Finset.mem_univ u)

-- tier: T1
theorem one_lt_canCircumradius : 1 < C.canCircumradius := by
  obtain ⟨u₀⟩ := C.P_can.vertex_nonempty (by decide)
  exact (C.one_lt_canVertexNormRatio u₀).trans_le (C.canVertexNormRatio_le_canCircumradius u₀)

theorem canCircumradius_pos : 0 < C.canCircumradius :=
  one_pos.trans C.one_lt_canCircumradius

theorem carrier_subset_closedBall_canCircumradius :
    C.P_can.carrier ⊆ Metric.closedBall C.c (C.r_mid * C.canCircumradius) := by
  rw [C.P_can.carrier_eq_convexHull_vertices]
  refine convexHull_min ?_ (convex_closedBall C.c _)
  intro x hx
  rw [Metric.mem_closedBall]
  have hle := C.canVertexNormRatio_le_canCircumradius ⟨x, hx⟩
  dsimp [canVertexNormRatio] at hle
  have h := (div_le_iff₀ C.r_mid_pos).mp hle
  linarith

/-- Normalized circle-packing tangent length $t_u := \sqrt{(\|u - c\|_2 / r_{\mathrm{mid}})^2 - 1}
> 0$ (`AlexandrovSpectralPolytopes-2026.tex` L981). -/
def canTangentLen (u : C.P_can.Vertex) : ℝ :=
  Real.sqrt (C.canVertexNormRatio u ^ 2 - 1)

-- tier: T1
theorem canTangentLen_pos (u : C.P_can.Vertex) :
    0 < C.canTangentLen u := by
  unfold canTangentLen
  refine Real.sqrt_pos.mpr ?_
  have h1 := C.one_lt_canVertexNormRatio u
  nlinarith

-- tier: T1
theorem sq_canTangentLen (u : C.P_can.Vertex) :
    C.canTangentLen u ^ 2 = C.canVertexNormRatio u ^ 2 - 1 := by
  unfold canTangentLen
  refine Real.sq_sqrt ?_
  have h1 := C.one_lt_canVertexNormRatio u
  nlinarith

-- tier: T1
theorem one_add_sq_canTangentLen (u : C.P_can.Vertex) :
    1 + C.canTangentLen u ^ 2 = C.canVertexNormRatio u ^ 2 := by
  linarith [C.sq_canTangentLen u]

theorem dist_vertex_tangencyPoint_eq {u v : C.P_can.Vertex}
    (hadj : C.P_can.oneSkeleton.Adj u v) :
    dist u.1 (C.tangencyPoint s(u, v)) = C.r_mid * C.canTangentLen u := by
  have hpyth := C.dist_sq_center_eq_of_mem_edge_line hadj
    (subset_affineSpan ℝ ({u.1, v.1} : Set (Euc 3)) (Set.mem_insert u.1 {v.1}))
  have hsq : dist u.1 (C.tangencyPoint s(u, v)) ^ 2 = (C.r_mid * C.canTangentLen u) ^ 2 := by
    have hcv : C.canVertexNormRatio u = dist u.1 C.c / C.r_mid := rfl
    rw [mul_pow, C.sq_canTangentLen u, hcv]
    field_simp [C.r_mid_pos.ne']
    linarith
  exact (sq_eq_sq₀ dist_nonneg (mul_pos C.r_mid_pos (C.canTangentLen_pos u)).le).mp hsq

/-- Primal vertex cap angular radius $\alpha_u := \arctan t_u \in (0, \pi / 2)$
(`AlexandrovSpectralPolytopes-2026.tex` L1100, L1136). -/
def canCapAngle (u : C.P_can.Vertex) : ℝ :=
  Real.arctan (C.canTangentLen u)

theorem canCapAngle_mem_Ioo (u : C.P_can.Vertex) :
    C.canCapAngle u ∈ Set.Ioo 0 (Real.pi / 2) :=
  ⟨Real.arctan_pos.mpr (C.canTangentLen_pos u), Real.arctan_lt_pi_div_two _⟩

theorem cos_and_sin_canCapAngle (u : C.P_can.Vertex) :
    Real.cos (C.canCapAngle u) = (C.canVertexNormRatio u)⁻¹ ∧
    Real.sin (C.canCapAngle u) = C.canTangentLen u / C.canVertexNormRatio u ∧
    Real.tan (C.canCapAngle u) = C.canTangentLen u := by
  unfold canCapAngle
  have hsqrt : Real.sqrt (1 + C.canTangentLen u ^ 2) = C.canVertexNormRatio u := by
    rw [C.one_add_sq_canTangentLen u, Real.sqrt_sq (C.canVertexNormRatio_pos u).le]
  rw [Real.cos_arctan, Real.sin_arctan, Real.tan_arctan, hsqrt, one_div]
  exact ⟨rfl, rfl, rfl⟩

/-- Explicit segment-tangency property for a canonical midsphere realization
(`AlexandrovSpectralPolytopes-2026.tex` L970, L1160): every edge tangency point `p_e` lies on the
edge segment `segment ℝ u.1 v.1` (and hence automatically in `openSegment ℝ u.1 v.1`). -/
def HasEdgeSegmentTangency (C : CanonicalMidsphere3 P) : Prop :=
  ∀ ⦃u v : C.P_can.Vertex⦄, C.P_can.oneSkeleton.Adj u v →
    C.tangencyPoint s(u, v) ∈ segment ℝ u.1 v.1

/-- Under `HasEdgeSegmentTangency`, every edge tangency point lies strictly in the relative
interior `openSegment ℝ u.1 v.1` (`p_e ∈ relint(e)`). -/
theorem tangencyPoint_mem_openSegment (hseg : C.HasEdgeSegmentTangency)
    {u v : C.P_can.Vertex} (hadj : C.P_can.oneSkeleton.Adj u v) :
    C.tangencyPoint s(u, v) ∈ openSegment ℝ u.1 v.1 := by
  obtain ⟨a, b, ha, hb, hab, hp⟩ := hseg hadj
  have ha_pos : 0 < a := by
    refine lt_of_le_of_ne ha fun h0 ↦ ?_
    subst h0
    have hb1 : b = 1 := by linarith
    subst hb1
    simp only [zero_smul, one_smul, zero_add] at hp
    have hd1 : dist (C.tangencyPoint s(u, v)) C.c = C.r_mid :=
      Metric.mem_sphere.mp (C.tangencyPoint_adj_mem_sphere hadj)
    rw [← hp] at hd1
    exact (ne_of_gt (C.r_mid_lt_dist_vertex_center v)) hd1
  have hb_pos : 0 < b := by
    refine lt_of_le_of_ne hb fun h0 ↦ ?_
    subst h0
    have ha1 : a = 1 := by linarith
    subst ha1
    simp only [zero_smul, one_smul, add_zero] at hp
    have hd1 : dist (C.tangencyPoint s(u, v)) C.c = C.r_mid :=
      Metric.mem_sphere.mp (C.tangencyPoint_adj_mem_sphere hadj)
    rw [← hp] at hd1
    exact (ne_of_gt (C.r_mid_lt_dist_vertex_center u)) hd1
  exact ⟨a, b, ha_pos, hb_pos, hab, hp⟩

/-- **Circle-Packing Edge-Length Formula (`AlexandrovSpectralPolytopes-2026.tex` L981, L1151)**:
for every edge `s(u, v)`, `‖u.1 - v.1‖ = C.r_mid * (C.canTangentLen u + C.canTangentLen v)`. -/
theorem edge_len_eq_r_mid_mul_add_canTangentLen (hseg : C.HasEdgeSegmentTangency)
    {u v : C.P_can.Vertex} (hadj : C.P_can.oneSkeleton.Adj u v) :
    ‖u.1 - v.1‖ = C.r_mid * (C.canTangentLen u + C.canTangentLen v) := by
  obtain ⟨a, b, ha, hb, hab, hp⟩ := C.tangencyPoint_mem_openSegment hseg hadj
  set p := C.tangencyPoint s(u, v)
  have hup : u.1 - p = b • (u.1 - v.1) := by
    calc u.1 - p = (a + b) • u.1 - (a • u.1 + b • v.1) := by rw [hab, one_smul, hp]
      _ = b • (u.1 - v.1) := by module
  have hpv : p - v.1 = a • (u.1 - v.1) := by
    calc p - v.1 = (a • u.1 + b • v.1) - (a + b) • v.1 := by rw [hab, one_smul, hp]
      _ = a • (u.1 - v.1) := by module
  have hdu : dist u.1 p = b * ‖u.1 - v.1‖ := by
    rw [dist_eq_norm, hup, norm_smul, Real.norm_eq_abs, abs_of_pos hb]
  have hdv : dist v.1 p = a * ‖u.1 - v.1‖ := by
    rw [dist_comm, dist_eq_norm, hpv, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  have hsym : C.tangencyPoint s(v, u) = p := by
    dsimp [p]; rw [Sym2.eq_swap]
  have h1 := C.dist_vertex_tangencyPoint_eq hadj
  have h2 := C.dist_vertex_tangencyPoint_eq hadj.symm
  rw [hsym] at h2
  calc ‖u.1 - v.1‖ = (a + b) * ‖u.1 - v.1‖ := by rw [hab, one_mul]
    _ = dist u.1 p + dist v.1 p := by rw [hdu, hdv]; ring
    _ = C.r_mid * (C.canTangentLen u + C.canTangentLen v) := by rw [h1, h2]; ring

/-- Open primal vertex cap $\mathcal{C}_u^\circ := \{z \in S^2(c, r_{\mathrm{mid}}) :
\langle z - c, u - c \rangle > r_{\mathrm{mid}}^2\}$ on `RoundSphere 2 C.c C.r_mid`
(`AlexandrovSpectralPolytopes-2026.tex` L1113, L1136). -/
def primalVertexOpenCap (u : C.P_can.Vertex) : Set (RoundSphere 2 C.c C.r_mid) :=
  {z : RoundSphere 2 C.c C.r_mid | C.r_mid ^ 2 < ⟪z.coeEuc - C.c, u.1 - C.c⟫}

/-- Closed primal vertex cap $\mathcal{C}_u := \{z \in S^2(c, r_{\mathrm{mid}}) :
\langle z - c, u - c \rangle \ge r_{\mathrm{mid}}^2\}$ on `RoundSphere 2 C.c C.r_mid`. -/
def primalVertexClosedCap (u : C.P_can.Vertex) : Set (RoundSphere 2 C.c C.r_mid) :=
  {z : RoundSphere 2 C.c C.r_mid | C.r_mid ^ 2 ≤ ⟪z.coeEuc - C.c, u.1 - C.c⟫}

/-- Equivalence between `primalVertexOpenCap C u` and the open geodesic spherical ball of radius
`C.r_mid * C.canCapAngle u` around `canonicalProjectedVertex C u`. -/
theorem mem_primalVertexOpenCap_iff_dist_lt (u : C.P_can.Vertex)
    (z : RoundSphere 2 C.c C.r_mid) :
    z ∈ C.primalVertexOpenCap u ↔
      dist z (canonicalProjectedVertex C u) < C.r_mid * C.canCapAngle u := by
  have hdist_u_pos : 0 < dist u.1 C.c := C.r_mid_pos.trans (C.r_mid_lt_dist_vertex_center u)
  have hu_norm_pos : 0 < ‖u.1 - C.c‖ := by rwa [← dist_eq_norm]
  have hz_norm : ‖z.coeEuc - C.c‖ = C.r_mid := z.norm_val_sub_center
  have hp_coe : (canonicalProjectedVertex C u).coeEuc - C.c =
      (C.r_mid / ‖u.1 - C.c‖) • (u.1 - C.c) :=
    radialProj_sub_center C.c C.r_mid u.1
  have hang_eq : InnerProductGeometry.angle (z.coeEuc - C.c)
      ((canonicalProjectedVertex C u).coeEuc - C.c) =
      InnerProductGeometry.angle (z.coeEuc - C.c) (u.1 - C.c) := by
    rw [hp_coe, InnerProductGeometry.angle_smul_right_of_pos _ _
      (div_pos C.r_mid_pos hu_norm_pos)]
  have hdist_eq : dist z (canonicalProjectedVertex C u) =
      C.r_mid * InnerProductGeometry.angle (z.coeEuc - C.c) (u.1 - C.c) := by
    rw [RoundSphere.dist_eq_mul_angle C.r_mid_pos]
    exact congrArg (C.r_mid * ·) hang_eq
  rw [hdist_eq]
  set θ := InnerProductGeometry.angle (z.coeEuc - C.c) (u.1 - C.c)
  have hmul_iff : C.r_mid * θ < C.r_mid * C.canCapAngle u ↔ θ < C.canCapAngle u :=
    ⟨fun h ↦ lt_of_mul_lt_mul_left h C.r_mid_pos.le, fun h ↦ mul_lt_mul_of_pos_left h C.r_mid_pos⟩
  rw [hmul_iff]
  have hθ_Icc : θ ∈ Set.Icc 0 Real.pi :=
    ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
  have hα_Icc : C.canCapAngle u ∈ Set.Icc 0 Real.pi := by
    obtain ⟨h0, hpi2⟩ := C.canCapAngle_mem_Ioo u
    exact ⟨h0.le, hpi2.le.trans (by linarith [Real.pi_pos])⟩
  have hcos_θ : Real.cos θ * (C.r_mid * ‖u.1 - C.c‖) = ⟪z.coeEuc - C.c, u.1 - C.c⟫ := by
    have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (z.coeEuc - C.c) (u.1 - C.c)
    rwa [hz_norm] at h
  have hcos_α : Real.cos (C.canCapAngle u) * (C.r_mid * ‖u.1 - C.c‖) = C.r_mid ^ 2 := by
    rw [(C.cos_and_sin_canCapAngle u).1]
    dsimp [canVertexNormRatio]
    rw [dist_eq_norm]
    field_simp [C.r_mid_pos.ne', hu_norm_pos.ne']
  have hm2 : Real.cos (C.canCapAngle u) < Real.cos θ ↔
      Real.cos (C.canCapAngle u) * (C.r_mid * ‖u.1 - C.c‖) <
        Real.cos θ * (C.r_mid * ‖u.1 - C.c‖) :=
    ⟨fun h ↦ mul_lt_mul_of_pos_right h (mul_pos C.r_mid_pos hu_norm_pos),
      fun h ↦ lt_of_mul_lt_mul_right h (mul_pos C.r_mid_pos hu_norm_pos).le⟩
  rw [← Real.strictAntiOn_cos.lt_iff_gt hα_Icc hθ_Icc, hm2, hcos_α, hcos_θ]
  rfl

/-- **Pairwise Disjointness of Open Primal Vertex Caps (`AlexandrovSpectralPolytopes-2026.tex`
L1113, L1137)**: under `HasEdgeSegmentTangency`, the open primal caps `primalVertexOpenCap C u` are
pairwise disjoint across distinct vertices `u ≠ v`. -/
theorem primalVertexOpenCap_pairwiseDisjoint (hseg : C.HasEdgeSegmentTangency) :
    Pairwise fun u v : C.P_can.Vertex ↦
      Disjoint (C.primalVertexOpenCap u) (C.primalVertexOpenCap v) := by
  intro u v huv
  rw [Set.disjoint_left]
  intro z hzu hzv
  -- Any edge `a ~ b` cannot have both `a` and `b` in `{w | r_mid^2 < ⟪z - c, w - c⟫}`:
  have no_adj_both : ∀ a b : C.P_can.Vertex, C.P_can.oneSkeleton.Adj a b →
      C.r_mid ^ 2 < ⟪z.coeEuc - C.c, a.1 - C.c⟫ →
      C.r_mid ^ 2 < ⟪z.coeEuc - C.c, b.1 - C.c⟫ → False := by
    intro a b hab ha hb
    obtain ⟨t₁, t₂, ht₁, ht₂, ht12, hp⟩ := C.tangencyPoint_mem_openSegment hseg hab
    have hp_sub : C.tangencyPoint s(a, b) - C.c =
        t₁ • (a.1 - C.c) + t₂ • (b.1 - C.c) := by
      calc C.tangencyPoint s(a, b) - C.c
          = (t₁ • a.1 + t₂ • b.1) - (t₁ + t₂) • C.c := by rw [← hp, ht12, one_smul]
        _ = t₁ • (a.1 - C.c) + t₂ • (b.1 - C.c) := by module
    have hin_gt : C.r_mid ^ 2 < ⟪z.coeEuc - C.c, C.tangencyPoint s(a, b) - C.c⟫ := by
      rw [hp_sub, inner_add_right, inner_smul_right, inner_smul_right]
      calc C.r_mid ^ 2 = (t₁ + t₂) * C.r_mid ^ 2 := by rw [ht12, one_mul]
        _ = t₁ * C.r_mid ^ 2 + t₂ * C.r_mid ^ 2 := add_mul _ _ _
        _ < t₁ * ⟪z.coeEuc - C.c, a.1 - C.c⟫ + t₂ * ⟪z.coeEuc - C.c, b.1 - C.c⟫ :=
            add_lt_add (mul_lt_mul_of_pos_left ha ht₁) (mul_lt_mul_of_pos_left hb ht₂)
    have hz_norm : ‖z.coeEuc - C.c‖ = C.r_mid := z.norm_val_sub_center
    have hp_norm : ‖C.tangencyPoint s(a, b) - C.c‖ = C.r_mid :=
      C.norm_tangencyPoint_sub_center (C.P_can.oneSkeleton.mem_edgeSet.mpr hab)
    have hin_le : ⟪z.coeEuc - C.c, C.tangencyPoint s(a, b) - C.c⟫ ≤ C.r_mid ^ 2 := by
      calc ⟪z.coeEuc - C.c, C.tangencyPoint s(a, b) - C.c⟫
          ≤ ‖z.coeEuc - C.c‖ * ‖C.tangencyPoint s(a, b) - C.c‖ := real_inner_le_norm _ _
        _ = C.r_mid ^ 2 := by rw [hz_norm, hp_norm, sq]
    linarith
  -- Use `exists_adj_gt_of_lt` on `ℓ(x) := ⟪z.coeEuc - C.c, x⟫` to produce an edge with both > r^2:
  let ℓ : Euc 3 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Euc 3) (z.coeEuc - C.c)
  have hℓ_diff : ∀ w : Euc 3, ℓ w - ℓ C.c = ⟪z.coeEuc - C.c, w - C.c⟫ := fun w ↦ by
    change ⟪z.coeEuc - C.c, w⟫ - ⟪z.coeEuc - C.c, C.c⟫ = _
    rw [← inner_sub_right]
  have hexp_self : IsExposed ℝ C.P_can.carrier C.P_can.carrier := fun _ ↦ ⟨0, by simp⟩
  by_cases hu_max : ∃ w : C.P_can.Vertex, w.1 ∈ C.P_can.carrier ∧ ℓ u.1 < ℓ w.1
  · obtain ⟨w, _, hadj_uw, hlt_w⟩ := C.P_can.exists_adj_gt_of_lt hexp_self u.2.1 ℓ hu_max
    have hw_cap : C.r_mid ^ 2 < ⟪z.coeEuc - C.c, w.1 - C.c⟫ := by
      have hu_cap : C.r_mid ^ 2 < ⟪z.coeEuc - C.c, u.1 - C.c⟫ := hzu
      linarith [hℓ_diff u.1, hℓ_diff w.1]
    exact no_adj_both u w hadj_uw hzu hw_cap
  · by_cases hv_max : ∃ w : C.P_can.Vertex, w.1 ∈ C.P_can.carrier ∧ ℓ v.1 < ℓ w.1
    · obtain ⟨w, _, hadj_vw, hlt_w⟩ := C.P_can.exists_adj_gt_of_lt hexp_self v.2.1 ℓ hv_max
      have hw_cap : C.r_mid ^ 2 < ⟪z.coeEuc - C.c, w.1 - C.c⟫ := by
        have hv_cap : C.r_mid ^ 2 < ⟪z.coeEuc - C.c, v.1 - C.c⟫ := hzv
        linarith [hℓ_diff v.1, hℓ_diff w.1]
      exact no_adj_both v w hadj_vw hzv hw_cap
    · -- Both `u` and `v` maximize `ℓ` over `C.P_can.carrier`!
      push Not at hu_max hv_max
      have hℓ_uv : ℓ u.1 = ℓ v.1 := le_antisymm (hv_max u u.2.1) (hu_max v v.2.1)
      have hℓ_max : ∀ x ∈ C.P_can.carrier, ℓ x ≤ ℓ u.1 := by
        rw [C.P_can.carrier_eq_convexHull_vertices]
        refine convexHull_min
          (fun x hx ↦ show x ∈ {z : Euc 3 | ℓ z ≤ ℓ u.1} from hu_max ⟨x, hx⟩ hx.1) ?_
        intro x₁ hx₁ x₂ hx₂ a b ha hb hab
        show ℓ (a • x₁ + b • x₂) ≤ ℓ u.1
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        calc a * ℓ x₁ + b * ℓ x₂ ≤ a * ℓ u.1 + b * ℓ u.1 :=
              add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb)
          _ = ℓ u.1 := by rw [← add_mul, hab, one_mul]
      let G_max : Set (Euc 3) := {x ∈ C.P_can.carrier | ∀ y ∈ C.P_can.carrier, ℓ y ≤ ℓ x}
      have hG_exp : IsExposed ℝ C.P_can.carrier G_max := fun _ ↦ ⟨ℓ, rfl⟩
      have hu_G : u.1 ∈ G_max := ⟨u.2.1, hℓ_max⟩
      have hv_G : v.1 ∈ G_max := ⟨v.2.1, fun y hy ↦ (hℓ_max y hy).trans_eq hℓ_uv⟩
      obtain ⟨f_v, hf_v⟩ := C.P_can.isExposed_singleton_vertex v ⟨v.1, rfl⟩
      have hfv_gt : f_v u.1 < f_v v.1 := by
        have hv_mem : v.1 ∈ {x ∈ C.P_can.carrier | ∀ y ∈ C.P_can.carrier, f_v y ≤ f_v x} :=
          hf_v ▸ rfl
        refine lt_of_le_of_ne (hv_mem.2 u.1 u.2.1) fun heq ↦ huv (Subtype.ext ?_)
        have hu_mem : u.1 ∈ ({v.1} : Set (Euc 3)) := by
          rw [hf_v]
          exact ⟨u.2.1, fun y hy ↦ (hv_mem.2 y hy).trans_eq heq.symm⟩
        exact Set.mem_singleton_iff.mp hu_mem
      obtain ⟨w, hw_G, hadj_uw, _⟩ :=
        C.P_can.exists_adj_gt_of_lt hG_exp hu_G f_v ⟨v, hv_G, hfv_gt⟩
      have hℓ_wu : ℓ w.1 = ℓ u.1 := le_antisymm (hℓ_max w.1 hw_G.1) (hw_G.2 u.1 u.2.1)
      have hw_cap : C.r_mid ^ 2 < ⟪z.coeEuc - C.c, w.1 - C.c⟫ := by
        have hu_cap : C.r_mid ^ 2 < ⟪z.coeEuc - C.c, u.1 - C.c⟫ := hzu
        linarith [hℓ_diff u.1, hℓ_diff w.1]
      exact no_adj_both u w hadj_uw hzu hw_cap

/-- Exact spherical distance / cosine law between radially projected vertices:
1. For any adjacent `u ~ v`, `InnerProductGeometry.angle (u.1 - C.c) (v.1 - C.c) =
   C.canCapAngle u + C.canCapAngle v`;
2. For any distinct `u ≠ v`, `C.canCapAngle u + C.canCapAngle v ≤
   InnerProductGeometry.angle (u.1 - C.c) (v.1 - C.c)`. -/
theorem canCapAngle_angle_relations (hseg : C.HasEdgeSegmentTangency) :
    (∀ {u v : C.P_can.Vertex}, C.P_can.oneSkeleton.Adj u v →
      InnerProductGeometry.angle (u.1 - C.c) (v.1 - C.c) =
        C.canCapAngle u + C.canCapAngle v) ∧
    (∀ {u v : C.P_can.Vertex}, u ≠ v →
      C.canCapAngle u + C.canCapAngle v ≤
        InnerProductGeometry.angle (u.1 - C.c) (v.1 - C.c)) := by
  constructor
  · intro u v hadj
    have helen := C.edge_len_eq_r_mid_mul_add_canTangentLen hseg hadj
    obtain ⟨hcu, hsu, _⟩ := C.cos_and_sin_canCapAngle u
    obtain ⟨hcv, hsv, _⟩ := C.cos_and_sin_canCapAngle v
    have hdu : ‖u.1 - C.c‖ = C.r_mid * C.canVertexNormRatio u := by
      dsimp [canVertexNormRatio]; rw [dist_eq_norm]; field_simp [C.r_mid_pos.ne']
    have hdv : ‖v.1 - C.c‖ = C.r_mid * C.canVertexNormRatio v := by
      dsimp [canVertexNormRatio]; rw [dist_eq_norm]; field_simp [C.r_mid_pos.ne']
    have hru_pos := C.canVertexNormRatio_pos u
    have hrv_pos := C.canVertexNormRatio_pos v
    have hsub_sq : ‖(u.1 - C.c) - (v.1 - C.c)‖ ^ 2 = ‖u.1 - v.1‖ ^ 2 := by
      rw [show (u.1 - C.c) - (v.1 - C.c) = u.1 - v.1 by abel]
    have hcos_eq : Real.cos (InnerProductGeometry.angle (u.1 - C.c) (v.1 - C.c)) =
        Real.cos (C.canCapAngle u + C.canCapAngle v) := by
      have hprod := InnerProductGeometry.cos_angle_mul_norm_mul_norm (u.1 - C.c) (v.1 - C.c)
      have hnorm_diff := norm_sub_sq_real (u.1 - C.c) (v.1 - C.c)
      rw [hsub_sq, helen, hdu, hdv] at hnorm_diff
      rw [hdu, hdv] at hprod
      rw [Real.cos_add, hcu, hcv, hsu, hsv]
      have h1 := C.one_add_sq_canTangentLen u
      have h2 := C.one_add_sq_canTangentLen v
      have hden_pos : 0 < (C.r_mid * C.canVertexNormRatio u) *
          (C.r_mid * C.canVertexNormRatio v) :=
        mul_pos (mul_pos C.r_mid_pos hru_pos) (mul_pos C.r_mid_pos hrv_pos)
      apply mul_right_cancel₀ hden_pos.ne'
      rw [hprod]
      have hrhs :
          ((C.canVertexNormRatio u)⁻¹ * (C.canVertexNormRatio v)⁻¹ -
            C.canTangentLen u / C.canVertexNormRatio u *
              (C.canTangentLen v / C.canVertexNormRatio v)) *
            (C.r_mid * C.canVertexNormRatio u * (C.r_mid * C.canVertexNormRatio v)) =
          C.r_mid ^ 2 * (1 - C.canTangentLen u * C.canTangentLen v) := by
        field_simp [hru_pos.ne', hrv_pos.ne']
      rw [hrhs]
      nlinarith
    have hang_Icc : InnerProductGeometry.angle (u.1 - C.c) (v.1 - C.c) ∈ Set.Icc 0 Real.pi :=
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    have hsum_Icc : C.canCapAngle u + C.canCapAngle v ∈ Set.Icc 0 Real.pi := by
      obtain ⟨hu0, hupi⟩ := C.canCapAngle_mem_Ioo u
      obtain ⟨hv0, hvpi⟩ := C.canCapAngle_mem_Ioo v
      exact ⟨by linarith, by linarith⟩
    exact Real.injOn_cos hang_Icc hsum_Icc hcos_eq
  · intro u v huv
    by_contra hlt
    push Not at hlt
    set p_u := canonicalProjectedVertex C u
    set p_v := canonicalProjectedVertex C v
    have hdist_eq : dist p_u p_v =
        C.r_mid * InnerProductGeometry.angle (u.1 - C.c) (v.1 - C.c) := by
      have hdu_pos : 0 < ‖u.1 - C.c‖ := by
        rw [← dist_eq_norm]; exact C.r_mid_pos.trans (C.r_mid_lt_dist_vertex_center u)
      have hdv_pos : 0 < ‖v.1 - C.c‖ := by
        rw [← dist_eq_norm]; exact C.r_mid_pos.trans (C.r_mid_lt_dist_vertex_center v)
      have hpu_coe : p_u.coeEuc - C.c = (C.r_mid / ‖u.1 - C.c‖) • (u.1 - C.c) :=
        radialProj_sub_center C.c C.r_mid u.1
      have hpv_coe : p_v.coeEuc - C.c = (C.r_mid / ‖v.1 - C.c‖) • (v.1 - C.c) :=
        radialProj_sub_center C.c C.r_mid v.1
      rw [RoundSphere.dist_eq_mul_angle C.r_mid_pos]
      have hang_uv : InnerProductGeometry.angle (p_u.coeEuc - C.c) (p_v.coeEuc - C.c) =
          InnerProductGeometry.angle (u.1 - C.c) (v.1 - C.c) := by
        rw [hpu_coe, hpv_coe,
          InnerProductGeometry.angle_smul_left_of_pos _ _ (div_pos C.r_mid_pos hdu_pos),
          InnerProductGeometry.angle_smul_right_of_pos _ _ (div_pos C.r_mid_pos hdv_pos)]
      exact congrArg (C.r_mid * ·) hang_uv
    obtain ⟨hgeo⟩ := RoundSphere.isGeodesicSpace_of_pos (by decide : 1 ≤ 2) C.c C.r_mid_pos
    obtain ⟨γ, hγ⟩ := hgeo p_u p_v
    have hαu_pos := (C.canCapAngle_mem_Ioo u).1
    have hαv_pos := (C.canCapAngle_mem_Ioo v).1
    set s : ℝ := C.canCapAngle u / (C.canCapAngle u + C.canCapAngle v)
    have hs_pos : 0 < s := div_pos hαu_pos (add_pos hαu_pos hαv_pos)
    have hs_lt1 : s < 1 := (div_lt_one (add_pos hαu_pos hαv_pos)).mpr (by linarith)
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs_pos.le, hs_lt1.le⟩
    have h1ms : 1 - s = C.canCapAngle v / (C.canCapAngle u + C.canCapAngle v) := by
      dsimp [s]; field_simp [(add_pos hαu_pos hαv_pos).ne']; ring
    have hdist_lt : dist p_u p_v < C.r_mid * (C.canCapAngle u + C.canCapAngle v) := by
      rw [hdist_eq]; exact mul_lt_mul_of_pos_left hlt C.r_mid_pos
    have hγs_u : γ s ∈ C.primalVertexOpenCap u := by
      rw [C.mem_primalVertexOpenCap_iff_dist_lt u, dist_comm]
      have hd : dist p_u (γ s) = s * dist p_u p_v := by
        calc dist p_u (γ s) = dist (γ 0) (γ s) := by rw [hγ.source]
          _ = |(0 : ℝ) - s| * dist p_u p_v := hγ.dist_eq 0 ⟨le_rfl, zero_le_one⟩ s hs_Icc
          _ = s * dist p_u p_v := by rw [zero_sub, abs_neg, abs_of_pos hs_pos]
      rw [hd]
      calc s * dist p_u p_v < s * (C.r_mid * (C.canCapAngle u + C.canCapAngle v)) :=
            mul_lt_mul_of_pos_left hdist_lt hs_pos
        _ = C.r_mid * C.canCapAngle u := by
            dsimp [s]; field_simp [(add_pos hαu_pos hαv_pos).ne']
    have hγs_v : γ s ∈ C.primalVertexOpenCap v := by
      rw [C.mem_primalVertexOpenCap_iff_dist_lt v]
      have hd : dist (γ s) p_v = (1 - s) * dist p_u p_v := by
        calc dist (γ s) p_v = dist (γ s) (γ 1) := by rw [hγ.target]
          _ = |s - 1| * dist p_u p_v := hγ.dist_eq s hs_Icc 1 ⟨zero_le_one, le_rfl⟩
          _ = (1 - s) * dist p_u p_v := by
              rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hs_lt1)]
      rw [hd, h1ms]
      calc (C.canCapAngle v / (C.canCapAngle u + C.canCapAngle v)) * dist p_u p_v
          < (C.canCapAngle v / (C.canCapAngle u + C.canCapAngle v)) *
              (C.r_mid * (C.canCapAngle u + C.canCapAngle v)) :=
            mul_lt_mul_of_pos_left hdist_lt (div_pos hαv_pos (add_pos hαu_pos hαv_pos))
        _ = C.r_mid * C.canCapAngle v := by
            field_simp [(add_pos hαu_pos hαv_pos).ne']
    exact Set.disjoint_left.mp (C.primalVertexOpenCap_pairwiseDisjoint hseg huv) hγs_u hγs_v

end CanonicalMidsphere3

/-! ### 3. 3D Polytope Edge-Facet Incidence, Pulling Simplex Isometry & Vertex-Link Cycle -/

/-- Adapted orthonormal frame `(e₁, e₂, e₃)` along an exposed edge `{u, v}` of a $3$-polytope `P`
relative to `c_int := boundaryCenter P` and edge midpoint `m = (u + v) / 2`: `e₁` points along
`v - u`, `e₂` points along the non-zero orthogonal component of `m - c_int`, and `e₃` is unit
normal to `span {e₁, e₂}`. -/
private theorem dim3_edge_orthonormal_frame (P : ConvexPolytope 3) {u v : P.Vertex}
    (hadj : P.oneSkeleton.Adj u v) :
    let c_int := boundaryCenter P
    let m : Euc 3 := (1 / 2 : ℝ) • u.1 + (1 / 2 : ℝ) • v.1
    ∃ (e₁ e₂ e₃ : Euc 3) (d₂ : ℝ),
      0 < d₂ ∧
      e₁ = ‖v.1 - u.1‖⁻¹ • (v.1 - u.1) ∧
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ‖e₃‖ = 1 ∧
      ⟪e₁, e₂⟫ = 0 ∧ ⟪e₁, e₃⟫ = 0 ∧ ⟪e₂, e₃⟫ = 0 ∧
      ⟪e₂, m - c_int⟫ = d₂ ∧ ⟪e₃, m - c_int⟫ = 0 ∧
      (∀ z : Euc 3, z = ⟪e₁, z⟫ • e₁ + ⟪e₂, z⟫ • e₂ + ⟪e₃, z⟫ • e₃) := by
  dsimp only
  set c_int := boundaryCenter P
  have hc_int : c_int ∈ interior P.carrier := boundaryCenter_mem_interior P
  let m : Euc 3 := (1 / 2 : ℝ) • u.1 + (1 / 2 : ℝ) • v.1
  have hm_seg : m ∈ segment ℝ u.1 v.1 :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hm_fr : m ∈ frontier P.carrier := P.edge_subset_frontier (by decide) hadj hm_seg
  let d₁ : Euc 3 := v.1 - u.1
  have hd₁_ne : d₁ ≠ 0 := sub_ne_zero.mpr (Subtype.val_injective.ne hadj.ne.symm)
  have hd₁_pos : 0 < ‖d₁‖ := norm_pos_iff.mpr hd₁_ne
  obtain ⟨e₁, he₁_def⟩ : ∃ w : Euc 3, w = ‖d₁‖⁻¹ • d₁ := ⟨_, rfl⟩
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [he₁_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd₁_pos),
      inv_mul_cancel₀ hd₁_pos.ne']
  let d₂_raw : Euc 3 := (m - c_int) - ⟪e₁, m - c_int⟫ • e₁
  have hd₂_orth : ⟪e₁, d₂_raw⟫ = 0 := by
    dsimp [d₂_raw]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he₁_norm]
    ring
  have hd₂_ne : d₂_raw ≠ 0 := by
    intro h0
    obtain ⟨ℓ_e, hℓ_e⟩ := hadj.2 ⟨u.1, left_mem_segment ℝ u.1 v.1⟩
    have hu_mem : u.1 ∈ {x ∈ P.carrier | ∀ z ∈ P.carrier, ℓ_e z ≤ ℓ_e x} :=
      hℓ_e ▸ left_mem_segment ℝ u.1 v.1
    have hv_mem : v.1 ∈ {x ∈ P.carrier | ∀ z ∈ P.carrier, ℓ_e z ≤ ℓ_e x} :=
      hℓ_e ▸ right_mem_segment ℝ u.1 v.1
    have hℓ_uv : ℓ_e u.1 = ℓ_e v.1 :=
      le_antisymm (hv_mem.2 u.1 u.2.1) (hu_mem.2 v.1 v.2.1)
    have hℓ_e1 : ℓ_e e₁ = 0 := by
      rw [he₁_def]; dsimp [d₁]
      rw [map_smul, map_sub, hℓ_uv, sub_self, smul_zero]
    have hmc : m - c_int = ⟪e₁, m - c_int⟫ • e₁ := sub_eq_zero.mp h0
    have hℓ_mc : ℓ_e m = ℓ_e c_int := by
      have h := congrArg ℓ_e hmc
      rw [map_sub, map_smul, hℓ_e1, smul_zero] at h
      exact sub_eq_zero.mp h
    have hℓ_mu : ℓ_e m = ℓ_e u.1 := by
      dsimp [m]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hℓ_uv]
      ring
    have hc_seg : c_int ∈ segment ℝ u.1 v.1 := by
      rw [hℓ_e]
      exact ⟨interior_subset hc_int, fun z hz ↦ (hu_mem.2 z hz).trans_eq (hℓ_mu.symm.trans hℓ_mc)⟩
    exact (P.edge_subset_frontier (by decide) hadj hc_seg).2 hc_int
  have hd₂_pos : 0 < ‖d₂_raw‖ := norm_pos_iff.mpr hd₂_ne
  obtain ⟨e₂, he₂_def⟩ : ∃ w : Euc 3, w = ‖d₂_raw‖⁻¹ • d₂_raw := ⟨_, rfl⟩
  have he₂_norm : ‖e₂‖ = 1 := by
    rw [he₂_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hd₂_pos),
      inv_mul_cancel₀ hd₂_pos.ne']
  have he₁₂_orth : ⟪e₁, e₂⟫ = 0 := by
    rw [he₂_def, inner_smul_right, hd₂_orth, mul_zero]
  have he₂₁_orth : ⟪e₂, e₁⟫ = 0 := (real_inner_comm e₁ e₂).trans he₁₂_orth
  have hmc_eq_12 : m - c_int = ⟪e₁, m - c_int⟫ • e₁ + ‖d₂_raw‖ • e₂ := by
    rw [he₂_def, smul_smul, mul_inv_cancel₀ hd₂_pos.ne', one_smul]
    dsimp [d₂_raw]; abel
  have he₂_mc : ⟪e₂, m - c_int⟫ = ‖d₂_raw‖ := by
    conv_lhs => rw [hmc_eq_12]
    rw [inner_add_right, inner_smul_right, inner_smul_right, he₂₁_orth,
      real_inner_self_eq_norm_sq, he₂_norm]
    ring
  let S₁₂ : Submodule ℝ (Euc 3) := Submodule.span ℝ ({e₁, e₂} : Set (Euc 3))
  have hfin_perp : Module.finrank ℝ S₁₂ᗮ = 1 := by
    have hli : LinearIndependent ℝ ![e₁, e₂] := by
      refine Orthonormal.linearIndependent ⟨fun i ↦ by fin_cases i <;> assumption, fun i j hij ↦ ?_⟩
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact he₁₂_orth
      · exact he₂₁_orth
      · exact (hij rfl).elim
    have hrng : Set.range ![e₁, e₂] = ({e₁, e₂} : Set (Euc 3)) := by
      ext z
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    have hS_eq : S₁₂ = Submodule.span ℝ (Set.range ![e₁, e₂]) := by dsimp [S₁₂]; rw [hrng]
    have hfin12 : Module.finrank ℝ S₁₂ = 2 := by
      rw [hS_eq, finrank_span_eq_card hli, Fintype.card_fin]
    have hsum := Submodule.finrank_add_finrank_orthogonal S₁₂
    have hE : Module.finrank ℝ (Euc 3) = 3 := finrank_euclideanSpace_fin
    omega
  let b₃ : OrthonormalBasis (Fin 1) ℝ S₁₂ᗮ :=
    (stdOrthonormalBasis ℝ S₁₂ᗮ).reindex (Fintype.equivOfCardEq (by simp [hfin_perp]))
  obtain ⟨e₃, he₃_def⟩ : ∃ w : Euc 3, w = (b₃ 0).1 := ⟨_, rfl⟩
  have he₃_norm : ‖e₃‖ = 1 := he₃_def ▸ b₃.orthonormal.1 0
  have he₁₃_orth : ⟪e₁, e₃⟫ = 0 := by
    rw [he₃_def]; exact (b₃ 0).2 e₁ (Submodule.subset_span (by simp))
  have he₂₃_orth : ⟪e₂, e₃⟫ = 0 := by
    rw [he₃_def]; exact (b₃ 0).2 e₂ (Submodule.subset_span (by simp))
  have he₃₁_orth : ⟪e₃, e₁⟫ = 0 := (real_inner_comm e₁ e₃).trans he₁₃_orth
  have he₃₂_orth : ⟪e₃, e₂⟫ = 0 := (real_inner_comm e₂ e₃).trans he₂₃_orth
  have he₃_mc : ⟪e₃, m - c_int⟫ = 0 := by
    rw [hmc_eq_12, inner_add_right, inner_smul_right, inner_smul_right, he₃₁_orth, he₃₂_orth]
    ring
  have hdecomp3 : ∀ z : Euc 3, z = ⟪e₁, z⟫ • e₁ + ⟪e₂, z⟫ • e₂ + ⟪e₃, z⟫ • e₃ := by
    intro z
    let z_perp : Euc 3 := z - (⟪e₁, z⟫ • e₁ + ⟪e₂, z⟫ • e₂)
    have hzp_mem : z_perp ∈ S₁₂ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
        (fun a x _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hw
      rintro _ (rfl | rfl)
      · dsimp [z_perp]
        rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
          real_inner_self_eq_norm_sq, he₁_norm, he₁₂_orth]
        ring
      · dsimp [z_perp]
        rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
          he₂₁_orth, real_inner_self_eq_norm_sq, he₂_norm]
        ring
    have hrepr := b₃.sum_repr ⟨z_perp, hzp_mem⟩
    rw [Fin.sum_univ_one, b₃.repr_apply_apply] at hrepr
    have hzp_eq : z_perp = ⟪e₃, z_perp⟫ • e₃ := by
      have hval := (congrArg Subtype.val hrepr).symm
      change z_perp = ⟪(b₃ 0).1, z_perp⟫ • (b₃ 0).1 at hval
      rwa [← he₃_def] at hval
    have he₃_zp : ⟪e₃, z_perp⟫ = ⟪e₃, z⟫ := by
      dsimp [z_perp]
      rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
        he₃₁_orth, he₃₂_orth]
      ring
    rw [he₃_zp] at hzp_eq
    dsimp [z_perp] at hzp_eq
    calc z = (⟪e₁, z⟫ • e₁ + ⟪e₂, z⟫ • e₂) + (z - (⟪e₁, z⟫ • e₁ + ⟪e₂, z⟫ • e₂)) := by abel
      _ = ⟪e₁, z⟫ • e₁ + ⟪e₂, z⟫ • e₂ + ⟪e₃, z⟫ • e₃ := by rw [hzp_eq]
  exact ⟨e₁, e₂, e₃, ‖d₂_raw‖, hd₂_pos, he₁_def, he₁_norm, he₂_norm, he₃_norm,
    he₁₂_orth, he₁₃_orth, he₂₃_orth, he₂_mc, he₃_mc, hdecomp3⟩

/-- Every edge `{u, v}` of a full-dimensional convex $3$-polytope `P` belongs to **exactly two**
facets of `P` (`(P.facets.filter (fun F ↦ u ∈ F.vertices ∧ v ∈ F.vertices)).card = 2`). -/
theorem dim3_edge_incident_facets_card (P : ConvexPolytope 3) {u v : P.Vertex}
    (hadj : P.oneSkeleton.Adj u v) :
    (P.facets.filter (fun F : P.Facet ↦ u ∈ F.vertices ∧ v ∈ F.vertices)).card = 2 := by
  set c_int := boundaryCenter P
  have hc_int : c_int ∈ interior P.carrier := boundaryCenter_mem_interior P
  let m : Euc 3 := (1 / 2 : ℝ) • u.1 + (1 / 2 : ℝ) • v.1
  have hm_seg : m ∈ segment ℝ u.1 v.1 :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
  have hm_fr : m ∈ frontier P.carrier := P.edge_subset_frontier (by decide) hadj hm_seg
  let d₁ : Euc 3 := v.1 - u.1
  have hd₁_ne : d₁ ≠ 0 := sub_ne_zero.mpr (Subtype.val_injective.ne hadj.ne.symm)
  have hd₁_pos : 0 < ‖d₁‖ := norm_pos_iff.mpr hd₁_ne
  obtain ⟨e₁, e₂, e₃, d₂, hd₂_pos, he₁_def, he₁_norm, he₂_norm, he₃_norm,
      he₁₂_orth, he₁₃_orth, he₂₃_orth, he₂_mc, he₃_mc, hdecomp3⟩ :=
    dim3_edge_orthonormal_frame P hadj
  have he₃₁_orth : ⟪e₃, e₁⟫ = 0 := (real_inner_comm e₁ e₃).trans he₁₃_orth
  set S_uv := P.facets.filter (fun F : P.Facet ↦ u ∈ F.vertices ∧ v ∈ F.vertices)
  have hfacet_side : ∀ F ∈ S_uv, ∃ w ∈ F.vertices, ⟪e₃, w.1 - m⟫ ≠ 0 := by
    intro F hF
    by_contra hall0
    push Not at hall0
    obtain ⟨n_F, h_F, _, hh_pos, hF_eq, _⟩ := F.exists_unit_normal hc_int
    have huF : u ∈ F.vertices := (Finset.mem_filter.mp hF).2.1
    have hvF : v ∈ F.vertices := (Finset.mem_filter.mp hF).2.2
    have hmF : m ∈ F.carrier :=
      F.convex (F.mem_vertices_iff u |>.mp huF) (F.mem_vertices_iff v |>.mp hvF)
        (by norm_num) (by norm_num) (by norm_num)
    have hn_mc : ⟪n_F, m - c_int⟫ = h_F := hF_eq m hmF
    have hvspan_le : vectorSpan ℝ F.carrier ≤
        (Submodule.span ℝ ({n_F, e₃} : Set (Euc 3)))ᗮ := by
      have hu_img : u.1 ∈ Subtype.val '' (F.vertices : Set P.Vertex) := ⟨u, huF, rfl⟩
      rw [F.carrier_eq_convexHull_vertices, ← direction_affineSpan, affineSpan_convexHull,
        direction_affineSpan, vectorSpan_eq_span_vsub_set_right ℝ hu_img, Submodule.span_le]
      rintro _ ⟨_, ⟨w, hwF, rfl⟩, rfl⟩
      dsimp only
      rw [SetLike.mem_coe, Submodule.mem_orthogonal]
      intro q hq
      have hsub_w : Submodule.span ℝ ({n_F, e₃} : Set (Euc 3)) ≤
          (Submodule.span ℝ ({w.1 - u.1} : Set (Euc 3)))ᗮ := by
        rw [Submodule.span_le]
        rintro _ (rfl | rfl)
        · rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left,
            show w.1 - u.1 = (w.1 - c_int) - (u.1 - c_int) by abel, inner_sub_right,
            hF_eq w.1 ((F.mem_vertices_iff w).mp hwF),
            hF_eq u.1 ((F.mem_vertices_iff u).mp huF), sub_self]
        · rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left,
            show w.1 - u.1 = (w.1 - m) - (u.1 - m) by abel, inner_sub_right,
            hall0 w hwF, hall0 u huF, sub_self]
      have hm_q := hsub_w hq
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hm_q
      simpa [vsub_eq_sub] using hm_q
    have hli_ne3 : LinearIndependent ℝ ![n_F, e₃] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      rw [Fin.sum_univ_two] at hg
      dsimp at hg
      have hg0 : g 0 = 0 := by
        have hin := congrArg (fun q ↦ ⟪q, m - c_int⟫) hg
        have he₃_mc' : ⟪e₃, m - c_int⟫ = 0 := he₃_mc
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_zero_left,
          hn_mc, he₃_mc', mul_zero, add_zero] at hin
        exact (mul_eq_zero.mp hin).resolve_right hh_pos.ne'
      fin_cases i
      · exact hg0
      · rw [hg0, zero_smul, zero_add] at hg
        have hn := congrArg (fun q ↦ ‖q‖) hg
        rw [norm_smul, norm_zero, he₃_norm, mul_one, Real.norm_eq_abs, abs_eq_zero] at hn
        exact hn
    have hrng_ne3 : Set.range ![n_F, e₃] = ({n_F, e₃} : Set (Euc 3)) := by
      ext q
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
    have hfin_span : Module.finrank ℝ (Submodule.span ℝ ({n_F, e₃} : Set (Euc 3))) = 2 := by
      rw [← hrng_ne3, finrank_span_eq_card hli_ne3, Fintype.card_fin]
    have hsum := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℝ ({n_F, e₃} : Set (Euc 3)))
    have hE : Module.finrank ℝ (Euc 3) = 3 := finrank_euclideanSpace_fin
    have hle1 : Module.finrank ℝ (vectorSpan ℝ F.carrier) ≤ 1 := by
      have := Submodule.finrank_mono hvspan_le; omega
    have := F.finrank_add_one
    omega
  have hfacet_unique_sign : ∀ (sgn : ℝ), sgn = 1 ∨ sgn = -1 →
      ∀ F₁ ∈ S_uv, ∀ F₂ ∈ S_uv,
      (∃ w₁ ∈ F₁.vertices, 0 < sgn * ⟪e₃, w₁.1 - m⟫) →
      (∃ w₂ ∈ F₂.vertices, 0 < sgn * ⟪e₃, w₂.1 - m⟫) →
      F₁ = F₂ := by
    intro sgn hsgn F₁ hF₁ F₂ hF₂ ⟨w₁, hw₁F, hw₁_pos⟩ ⟨w₂, hw₂F, hw₂_pos⟩
    obtain ⟨n₁, h₁, hn₁, hh₁_pos, hF₁_eq, hF₁_le⟩ := F₁.exists_unit_normal hc_int
    obtain ⟨n₂, h₂, hn₂, hh₂_pos, hF₂_eq, hF₂_le⟩ := F₂.exists_unit_normal hc_int
    obtain ⟨ν₁, hν₁_def⟩ : ∃ w : Euc 3, w = h₁⁻¹ • n₁ := ⟨_, rfl⟩
    obtain ⟨ν₂, hν₂_def⟩ : ∃ w : Euc 3, w = h₂⁻¹ • n₂ := ⟨_, rfl⟩
    have hν_decomp : ∀ (F : P.Facet) (hF : F ∈ S_uv) (n : Euc 3) (h : ℝ),
        0 < h → (∀ y ∈ F.carrier, ⟪n, y - c_int⟫ = h) →
        h⁻¹ • n = d₂⁻¹ • e₂ + ⟪e₃, h⁻¹ • n⟫ • e₃ := by
      intro F hF n h hh_pos hFeq
      have huF := (Finset.mem_filter.mp hF).2.1
      have hvF := (Finset.mem_filter.mp hF).2.2
      have hmF : m ∈ F.carrier :=
        F.convex ((F.mem_vertices_iff u).mp huF) ((F.mem_vertices_iff v).mp hvF)
          (by norm_num) (by norm_num) (by norm_num)
      have he₁_0 : ⟪e₁, h⁻¹ • n⟫ = 0 := by
        rw [he₁_def, real_inner_smul_left, inner_smul_right,
          show v.1 - u.1 = (v.1 - c_int) - (u.1 - c_int) by abel,
          inner_sub_left, real_inner_comm n (v.1 - c_int), hFeq v.1 ((F.mem_vertices_iff v).mp hvF),
          real_inner_comm n (u.1 - c_int), hFeq u.1 ((F.mem_vertices_iff u).mp huF), sub_self]
        ring
      have he₂_c : ⟪e₂, h⁻¹ • n⟫ = d₂⁻¹ := by
        have hmc : ⟪h⁻¹ • n, m - c_int⟫ = 1 := by
          rw [real_inner_smul_left, hFeq m hmF, inv_mul_cancel₀ hh_pos.ne']
        conv_lhs at hmc => rw [hdecomp3 (h⁻¹ • n)]
        rw [he₁_0, zero_smul, zero_add, inner_add_left, real_inner_smul_left,
          real_inner_smul_left, he₂_mc, he₃_mc, mul_zero, add_zero] at hmc
        exact eq_inv_of_mul_eq_one_left hmc
      conv_lhs => rw [hdecomp3 (h⁻¹ • n)]
      rw [he₁_0, he₂_c, zero_smul, zero_add]
    have hν₁_eq : ν₁ = d₂⁻¹ • e₂ + ⟪e₃, ν₁⟫ • e₃ := by
      rw [hν₁_def]; exact hν_decomp F₁ hF₁ n₁ h₁ hh₁_pos hF₁_eq
    have hν₂_eq : ν₂ = d₂⁻¹ • e₂ + ⟪e₃, ν₂⟫ • e₃ := by
      rw [hν₂_def]; exact hν_decomp F₂ hF₂ n₂ h₂ hh₂_pos hF₂_eq
    set τ₁ := ⟪e₃, ν₁⟫
    set τ₂ := ⟪e₃, ν₂⟫
    have hmF₁ : m ∈ F₁.carrier :=
      F₁.convex ((F₁.mem_vertices_iff u).mp (Finset.mem_filter.mp hF₁).2.1)
        ((F₁.mem_vertices_iff v).mp (Finset.mem_filter.mp hF₁).2.2)
        (by norm_num) (by norm_num) (by norm_num)
    have hmF₂ : m ∈ F₂.carrier :=
      F₂.convex ((F₂.mem_vertices_iff u).mp (Finset.mem_filter.mp hF₂).2.1)
        ((F₂.mem_vertices_iff v).mp (Finset.mem_filter.mp hF₂).2.2)
        (by norm_num) (by norm_num) (by norm_num)
    have h1_w1 : d₂⁻¹ * ⟪e₂, w₁.1 - m⟫ + τ₁ * ⟪e₃, w₁.1 - m⟫ = 0 := by
      have h : ⟪ν₁, w₁.1 - m⟫ = 0 := by
        rw [hν₁_def, real_inner_smul_left, show w₁.1 - m = (w₁.1 - c_int) - (m - c_int) by abel,
          inner_sub_right, hF₁_eq w₁.1 ((F₁.mem_vertices_iff w₁).mp hw₁F),
          hF₁_eq m hmF₁, sub_self, mul_zero]
      rw [hν₁_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left] at h
      exact h
    have h2_w1 : d₂⁻¹ * ⟪e₂, w₁.1 - m⟫ + τ₂ * ⟪e₃, w₁.1 - m⟫ ≤ 0 := by
      have h : ⟪ν₂, w₁.1 - m⟫ ≤ 0 := by
        rw [hν₂_def, real_inner_smul_left, show w₁.1 - m = (w₁.1 - c_int) - (m - c_int) by abel,
          inner_sub_right, hF₂_eq m hmF₂]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hh₂_pos.le)
          (sub_nonpos.mpr (hF₂_le w₁.1 w₁.2.1))
      rw [hν₂_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left] at h
      exact h
    have h2_w2 : d₂⁻¹ * ⟪e₂, w₂.1 - m⟫ + τ₂ * ⟪e₃, w₂.1 - m⟫ = 0 := by
      have h : ⟪ν₂, w₂.1 - m⟫ = 0 := by
        rw [hν₂_def, real_inner_smul_left, show w₂.1 - m = (w₂.1 - c_int) - (m - c_int) by abel,
          inner_sub_right, hF₂_eq w₂.1 ((F₂.mem_vertices_iff w₂).mp hw₂F),
          hF₂_eq m hmF₂, sub_self, mul_zero]
      rw [hν₂_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left] at h
      exact h
    have h1_w2 : d₂⁻¹ * ⟪e₂, w₂.1 - m⟫ + τ₁ * ⟪e₃, w₂.1 - m⟫ ≤ 0 := by
      have h : ⟪ν₁, w₂.1 - m⟫ ≤ 0 := by
        rw [hν₁_def, real_inner_smul_left, show w₂.1 - m = (w₂.1 - c_int) - (m - c_int) by abel,
          inner_sub_right, hF₁_eq m hmF₁]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hh₁_pos.le)
          (sub_nonpos.mpr (hF₁_le w₂.1 w₂.2.1))
      rw [hν₁_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left] at h
      exact h
    have hτ_eq : τ₁ = τ₂ := by
      have hd1 : (τ₂ - τ₁) * ⟪e₃, w₁.1 - m⟫ ≤ 0 := by linarith
      have hd2 : (τ₁ - τ₂) * ⟪e₃, w₂.1 - m⟫ ≤ 0 := by linarith
      rcases hsgn with rfl | rfl
      · simp only [one_mul] at hw₁_pos hw₂_pos; nlinarith
      · simp only [neg_one_mul, neg_pos] at hw₁_pos hw₂_pos; nlinarith
    have hν_eq : ν₁ = ν₂ := by
      rw [hν₁_eq, hν₂_eq, hτ_eq]
    have hh_eq : h₁ = h₂ := by
      have hn1_norm : ‖ν₁‖ = h₁⁻¹ := by
        rw [hν₁_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh₁_pos), hn₁, mul_one]
      have hn2_norm : ‖ν₂‖ = h₂⁻¹ := by
        rw [hν₂_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh₂_pos), hn₂, mul_one]
      exact inv_injective (hn1_norm.symm.trans ((congrArg norm hν_eq).trans hn2_norm))
    have hn_eq : n₁ = n₂ := by
      have h : h₁ • ν₁ = h₁ • ν₂ := congrArg (fun q ↦ h₁ • q) hν_eq
      rwa [hν₁_def, hν₂_def, hh_eq, smul_inv_smul₀ hh₂_pos.ne', smul_inv_smul₀ hh₂_pos.ne'] at h
    have hmem_iff : ∀ (F : P.Facet) (n : Euc 3) (h : ℝ),
        ‖n‖ = 1 → 0 < h → (∀ y ∈ F.carrier, ⟪n, y - c_int⟫ = h) →
        (∀ y ∈ P.carrier, ⟪n, y - c_int⟫ ≤ h) →
        ∀ x ∈ P.carrier, x ∈ F.carrier ↔ ⟪n, x - c_int⟫ = h := by
      intro F n h hn_u _ hFeq _ x hxP
      refine ⟨fun hxF ↦ hFeq x hxF, fun hx_eq ↦ ?_⟩
      obtain ⟨y₀, hy₀⟩ := F.nonempty
      have hy₀_eq : ⟪n, y₀ - c_int⟫ = h := hFeq y₀ hy₀
      have hdir_le : vectorSpan ℝ F.carrier ≤ (Submodule.span ℝ ({n} : Set (Euc 3)))ᗮ := by
        rw [vectorSpan_eq_span_vsub_set_right ℝ hy₀, Submodule.span_le]
        rintro _ ⟨y, hy, rfl⟩
        dsimp only
        rw [vsub_eq_sub, SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left,
          show y - y₀ = (y - c_int) - (y₀ - c_int) by abel, inner_sub_left,
          real_inner_comm n (y - c_int), hFeq y hy,
          real_inner_comm n (y₀ - c_int), hy₀_eq, sub_self]
      have hn0 : n ≠ 0 := fun hz ↦ by rw [hz, norm_zero] at hn_u; norm_num at hn_u
      have hfin_perp_n : Module.finrank ℝ (Submodule.span ℝ ({n} : Set (Euc 3)))ᗮ = 2 := by
        have hs := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({n} : Set (Euc 3)))
        have hE : Module.finrank ℝ (Euc 3) = 3 := finrank_euclideanSpace_fin
        rw [hE, finrank_span_singleton hn0] at hs; omega
      have hfin_F : Module.finrank ℝ (vectorSpan ℝ F.carrier) = 2 := by
        have := F.finrank_add_one; omega
      have hdir_eq := Submodule.eq_of_le_of_finrank_eq hdir_le (hfin_F.trans hfin_perp_n.symm)
      have hxy₀ : x - y₀ ∈ vectorSpan ℝ F.carrier := by
        rw [hdir_eq, Submodule.mem_orthogonal_singleton_iff_inner_left,
          show x - y₀ = (x - c_int) - (y₀ - c_int) by abel, inner_sub_left,
          real_inner_comm n (x - c_int), hx_eq,
          real_inner_comm n (y₀ - c_int), hy₀_eq, sub_self]
      obtain ⟨ℓ, hℓ⟩ := F.isExposed F.nonempty
      have hy₀_m : y₀ ∈ {z ∈ P.carrier | ∀ w ∈ P.carrier, ℓ w ≤ ℓ z} := hℓ ▸ hy₀
      have hker : vectorSpan ℝ F.carrier ≤ LinearMap.ker ℓ.toLinearMap := by
        rw [vectorSpan_eq_span_vsub_set_right ℝ hy₀, Submodule.span_le]
        rintro _ ⟨y, hy, rfl⟩
        have hy_m : y ∈ {z ∈ P.carrier | ∀ w ∈ P.carrier, ℓ w ≤ ℓ z} := hℓ ▸ hy
        have heq_ℓ := le_antisymm (hy₀_m.2 y hy_m.1) (hy_m.2 y₀ hy₀_m.1)
        show ℓ (y - y₀) = 0; rw [map_sub, heq_ℓ, sub_self]
      have hℓ_xy : ℓ x = ℓ y₀ := by
        have h0 : ℓ (x - y₀) = 0 := hker hxy₀
        rw [map_sub] at h0; exact sub_eq_zero.mp h0
      rw [hℓ]
      exact ⟨hxP, fun w hw ↦ (hy₀_m.2 w hw).trans_eq hℓ_xy.symm⟩
    apply ConvexPolytope.Facet.ext
    ext x
    constructor
    · intro hx1
      have hxP := F₁.subset_carrier hx1
      exact (hmem_iff F₂ n₂ h₂ hn₂ hh₂_pos hF₂_eq hF₂_le x hxP).mpr
        (hn_eq ▸ hh_eq ▸ hF₁_eq x hx1)
    · intro hx2
      have hxP := F₂.subset_carrier hx2
      exact (hmem_iff F₁ n₁ h₁ hn₁ hh₁_pos hF₁_eq hF₁_le x hxP).mpr
        (hn_eq.symm ▸ hh_eq.symm ▸ hF₂_eq x hx2)
  have hex_facet_sign : ∀ (sgn : ℝ), sgn = 1 ∨ sgn = -1 →
      ∃ F ∈ S_uv, ∃ w ∈ F.vertices, 0 < sgn * ⟪e₃, w.1 - m⟫ := by
    intro sgn hsgn
    let z_seq : ℕ → Euc 3 := fun k ↦ m + ((k : ℝ) + 1)⁻¹ • (sgn • e₃)
    have hzs_ne_c : ∀ k : ℕ, z_seq k ≠ c_int := by
      intro k heq
      have h := congrArg (fun q ↦ ⟪e₂, q - c_int⟫) heq
      dsimp [z_seq] at h
      rw [sub_self, inner_zero_right, show m + ((k : ℝ) + 1)⁻¹ • (sgn • e₃) - c_int =
        (m - c_int) + ((k : ℝ) + 1)⁻¹ • (sgn • e₃) by abel,
        inner_add_right, inner_smul_right, inner_smul_right, he₂_mc, he₂₃_orth] at h
      simp only [mul_zero, add_zero] at h
      exact hd₂_pos.ne' h
    let H_rad := radialBoundaryHomeomorph P hc_int one_pos
    let dir_seq : ℕ → Metric.sphere c_int 1 := fun k ↦
      ⟨c_int + ‖z_seq k - c_int‖⁻¹ • (z_seq k - c_int), by
        rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (hzs_ne_c k)))),
          inv_mul_cancel₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (hzs_ne_c k))).ne']⟩
    let q_seq : ℕ → ↥(frontier P.carrier) := fun k ↦ H_rad.symm (dir_seq k)
    have hmc_ne : m - c_int ≠ 0 := fun h0 ↦ by
      rw [h0, inner_zero_right] at he₂_mc; exact hd₂_pos.ne' he₂_mc.symm
    let dir_lim : Metric.sphere c_int 1 :=
      ⟨c_int + ‖m - c_int‖⁻¹ • (m - c_int), by
        rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hmc_ne)),
          inv_mul_cancel₀ (norm_pos_iff.mpr hmc_ne).ne']⟩
    have hH_m : H_rad ⟨m, hm_fr⟩ = dir_lim := by
      apply Subtype.ext
      rw [coe_radialBoundaryHomeomorph_apply]
      dsimp [dir_lim, radialProj]; rw [one_div]
    have hq_lim_m : H_rad.symm dir_lim = ⟨m, hm_fr⟩ := by
      rw [← hH_m, H_rad.symm_apply_apply]
    have hzs_tend : Tendsto z_seq atTop (𝓝 m) := by
      have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [z_seq] using tendsto_const_nhds.add (hinv.smul_const (sgn • e₃))
    have hdir_tend : Tendsto dir_seq atTop (𝓝 dir_lim) := by
      rw [tendsto_subtype_rng]
      have hsub_t : Tendsto (fun k ↦ z_seq k - c_int) atTop (𝓝 (m - c_int)) :=
        hzs_tend.sub tendsto_const_nhds
      exact tendsto_const_nhds.add ((hsub_t.norm.inv₀ (norm_ne_zero_iff.mpr hmc_ne)).smul hsub_t)
    have hq_tend : Tendsto (fun k ↦ (q_seq k).1) atTop (𝓝 m) := by
      have h := (H_rad.symm.continuous.tendsto dir_lim).comp hdir_tend
      rw [hq_lim_m] at h
      exact continuous_subtype_val.tendsto _ |>.comp h
    have hq_pos_e3 : ∀ k : ℕ, 0 < sgn * ⟪e₃, (q_seq k).1 - m⟫ := by
      intro k
      have hsymm := coe_radialBoundaryHomeomorph_symm_apply P hc_int one_pos (dir_seq k)
      set g_k := gauge (polytopeGaugeSet P c_int) ((dir_seq k).1 - c_int)
      have hgk_pos : 0 < g_k := by
        have hne : (dir_seq k).1 - c_int ≠ 0 := by
          intro h0
          have h1 : ‖(dir_seq k).1 - c_int‖ = 1 := by
            simpa [dist_eq_norm] using Metric.mem_sphere.mp (dir_seq k).2
          rw [h0, norm_zero] at h1; exact zero_ne_one h1
        exact gauge_polytopeGaugeSet_pos P hc_int hne
      have hgk_eq : gauge (polytopeGaugeSet P c_int) (‖z_seq k - c_int‖⁻¹ • (z_seq k - c_int)) =
          g_k := by
        dsimp [g_k, dir_seq]; rw [add_sub_cancel_left]
      have hqk_sub : (q_seq k).1 - c_int =
          (g_k⁻¹ * ‖z_seq k - c_int‖⁻¹) • (z_seq k - c_int) := by
        dsimp [q_seq]
        rw [hsymm]
        dsimp [radialBoundaryInv, dir_seq]
        rw [add_sub_cancel_left, add_sub_cancel_left, hgk_eq, smul_smul]
      set lam := g_k⁻¹ * ‖z_seq k - c_int‖⁻¹
      have hlam_pos : 0 < lam :=
        mul_pos (inv_pos.mpr hgk_pos)
          (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (hzs_ne_c k))))
      have he3_q : ⟪e₃, (q_seq k).1 - m⟫ = lam * ((k : ℝ) + 1)⁻¹ * sgn := by
        rw [show (q_seq k).1 - m = ((q_seq k).1 - c_int) - (m - c_int) by abel,
          inner_sub_right, hqk_sub, inner_smul_right, he₃_mc, sub_zero]
        dsimp [z_seq]
        rw [show m + ((k : ℝ) + 1)⁻¹ • (sgn • e₃) - c_int =
          (m - c_int) + ((k : ℝ) + 1)⁻¹ • (sgn • e₃) by abel,
          inner_add_right, he₃_mc, zero_add, inner_smul_right, inner_smul_right,
          real_inner_self_eq_norm_sq, he₃_norm]
        ring
      rw [he3_q]
      have hsgn_sq : sgn * sgn = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      have hrew : sgn * (lam * ((k : ℝ) + 1)⁻¹ * sgn) = lam * ((k : ℝ) + 1)⁻¹ * (sgn * sgn) := by
        ring
      rw [hrew, hsgn_sq, mul_one]
      exact mul_pos hlam_pos (inv_pos.mpr (by positivity))
    have hex_freq : ∃ F ∈ P.facets, ∃ᶠ k in atTop, (q_seq k).1 ∈ F.carrier := by
      by_contra hno
      push Not at hno
      have hall_ev : ∀ S : Finset P.Facet,
          (∀ F ∈ S, ∀ᶠ k in atTop, (q_seq k).1 ∉ F.carrier) →
          ∀ᶠ k in atTop, ∀ F ∈ S, (q_seq k).1 ∉ F.carrier := by
        intro S
        refine Finset.induction_on S (fun _ ↦ Eventually.of_forall fun _ _ hm ↦
          (Finset.notMem_empty _ hm).elim) fun F S _ ih hFS ↦ ?_
        exact ((hFS F (Finset.mem_insert_self F S)).and
          (ih fun G hG ↦ hFS G (Finset.mem_insert_of_mem hG))).mono
          fun _ ⟨h1, h2⟩ G hG ↦ (Finset.mem_insert.mp hG).elim (fun h ↦ h ▸ h1) (h2 G)
      obtain ⟨k₀, hk₀⟩ := (hall_ev P.facets hno).exists
      let q₀ : Euc 3 := (q_seq k₀).1
      have hmem_fr : q₀ ∈ frontier P.carrier := (q_seq k₀).2
      rw [P.frontier_eq_biUnion_facets] at hmem_fr
      obtain ⟨F₀, hF₀, hqF₀⟩ := Set.mem_iUnion₂.mp hmem_fr
      exact hk₀ F₀ hF₀ hqF₀
    obtain ⟨F, hF_mem, hfreq⟩ := hex_freq
    have hm_F : m ∈ F.carrier := by
      by_contra hm_not
      have hev_not : ∀ᶠ k in atTop, (q_seq k).1 ∈ F.carrierᶜ :=
        hq_tend.eventually (F.isClosed.isOpen_compl.mem_nhds hm_not)
      exact (hfreq.and_eventually hev_not).exists.elim fun k ⟨h1, h2⟩ ↦ h2 h1
    have hm_open_uv : m ∈ openSegment ℝ u.1 v.1 :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
    have huF : u ∈ F.vertices :=
      (F.mem_vertices_iff u).mpr
        (F.isExposed.isExtreme.left_mem_of_mem_openSegment u.2.1 v.2.1 hm_F hm_open_uv)
    have hvF : v ∈ F.vertices :=
      (F.mem_vertices_iff v).mpr
        (F.isExposed.isExtreme.right_mem_of_mem_openSegment u.2.1 v.2.1 hm_F hm_open_uv)
    obtain ⟨k₁, hk₁_F⟩ := hfreq.exists
    have hex_w : ∃ w ∈ F.vertices, 0 < sgn * ⟪e₃, w.1 - m⟫ := by
      by_contra hall_le
      push Not at hall_le
      have hconv_le : F.carrier ⊆ {x : Euc 3 | sgn * ⟪e₃, x - m⟫ ≤ 0} := by
        rw [F.carrier_eq_convexHull_vertices]
        refine convexHull_min ?_ ?_
        · rintro _ ⟨w, hwF, rfl⟩; exact hall_le w hwF
        · intro x₁ hx₁ x₂ hx₂ a b ha hb hab
          change sgn * ⟪e₃, x₁ - m⟫ ≤ 0 at hx₁
          change sgn * ⟪e₃, x₂ - m⟫ ≤ 0 at hx₂
          show sgn * ⟪e₃, (a • x₁ + b • x₂) - m⟫ ≤ 0
          have hrew : (a • x₁ + b • x₂) - m = a • (x₁ - m) + b • (x₂ - m) := by
            calc (a • x₁ + b • x₂) - m = (a • x₁ + b • x₂) - (a + b) • m := by rw [hab, one_smul]
              _ = a • (x₁ - m) + b • (x₂ - m) := by module
          rw [hrew, inner_add_right, inner_smul_right, inner_smul_right]
          have h1 : sgn * (a * ⟪e₃, x₁ - m⟫ + b * ⟪e₃, x₂ - m⟫) =
              a * (sgn * ⟪e₃, x₁ - m⟫) + b * (sgn * ⟪e₃, x₂ - m⟫) := by ring
          rw [h1]
          exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx₁)
            (mul_nonpos_of_nonneg_of_nonpos hb hx₂)
      have hle0 : sgn * ⟪e₃, (q_seq k₁).1 - m⟫ ≤ 0 := hconv_le hk₁_F
      linarith [hq_pos_e3 k₁]
    exact ⟨F, Finset.mem_filter.mpr ⟨hF_mem, huF, hvF⟩, hex_w⟩
  obtain ⟨F_pos, hFp_mem, hw_pos⟩ := hex_facet_sign 1 (Or.inl rfl)
  obtain ⟨F_neg, hFn_mem, hw_neg⟩ := hex_facet_sign (-1) (Or.inr rfl)
  have hFp_ne_Fn : F_pos ≠ F_neg := by
    intro heq
    subst heq
    obtain ⟨w₁, hw₁F, hw₁_p⟩ := hw_pos
    obtain ⟨w₂, hw₂F, hw₂_n⟩ := hw_neg
    rw [one_mul] at hw₁_p
    have hw₂_neg : ⟪e₃, w₂.1 - m⟫ < 0 := by linarith
    set a₁ := ⟪e₃, w₁.1 - m⟫
    set a₂ := -⟪e₃, w₂.1 - m⟫
    have ha₁_pos : 0 < a₁ := hw₁_p
    have ha₂_pos : 0 < a₂ := neg_pos.mpr hw₂_neg
    have hsum_a_pos : 0 < a₁ + a₂ := add_pos ha₁_pos ha₂_pos
    have hsum_w1 : a₂ / (a₁ + a₂) + a₁ / (a₁ + a₂) = 1 := by
      rw [← add_div, add_comm a₂ a₁, div_self hsum_a_pos.ne']
    let p_mid : Euc 3 := (a₂ / (a₁ + a₂)) • w₁.1 + (a₁ / (a₁ + a₂)) • w₂.1
    have hp_F : p_mid ∈ F_pos.carrier :=
      F_pos.convex ((F_pos.mem_vertices_iff w₁).mp hw₁F) ((F_pos.mem_vertices_iff w₂).mp hw₂F)
        (div_nonneg ha₂_pos.le hsum_a_pos.le) (div_nonneg ha₁_pos.le hsum_a_pos.le) hsum_w1
    have hp_e3 : ⟪e₃, p_mid - m⟫ = 0 := by
      have hrew : p_mid - m =
          (a₂ / (a₁ + a₂)) • (w₁.1 - m) + (a₁ / (a₁ + a₂)) • (w₂.1 - m) := by
        dsimp [p_mid]
        calc (a₂ / (a₁ + a₂)) • w₁.1 + (a₁ / (a₁ + a₂)) • w₂.1 - m
            = (a₂ / (a₁ + a₂)) • w₁.1 + (a₁ / (a₁ + a₂)) • w₂.1 -
                (a₂ / (a₁ + a₂) + a₁ / (a₁ + a₂)) • m := by rw [hsum_w1, one_smul]
          _ = _ := by module
      rw [hrew, inner_add_right, inner_smul_right, inner_smul_right,
        div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
      have hz : a₂ * ⟪e₃, w₁.1 - m⟫ + a₁ * ⟪e₃, w₂.1 - m⟫ = 0 := by
        dsimp only [a₁, a₂]; ring
      rw [hz, zero_div]
    obtain ⟨n_F, h_F, _, hh_pos, hF_eq, _⟩ := F_pos.exists_unit_normal hc_int
    have hmF : m ∈ F_pos.carrier :=
      F_pos.convex ((F_pos.mem_vertices_iff u).mp (Finset.mem_filter.mp hFp_mem).2.1)
        ((F_pos.mem_vertices_iff v).mp (Finset.mem_filter.mp hFp_mem).2.2)
        (by norm_num) (by norm_num) (by norm_num)
    have he₁_nF : ⟪e₁, n_F⟫ = 0 := by
      rw [he₁_def, real_inner_smul_left, show v.1 - u.1 = (v.1 - c_int) - (u.1 - c_int) by abel,
        inner_sub_left, real_inner_comm n_F (v.1 - c_int),
        hF_eq v.1 ((F_pos.mem_vertices_iff v).mp (Finset.mem_filter.mp hFp_mem).2.2),
        real_inner_comm n_F (u.1 - c_int),
        hF_eq u.1 ((F_pos.mem_vertices_iff u).mp (Finset.mem_filter.mp hFp_mem).2.1),
        sub_self, mul_zero]
    have he₂_nF_ne : ⟪e₂, n_F⟫ ≠ 0 := by
      intro h0
      have hmc_nF : ⟪n_F, m - c_int⟫ = h_F := hF_eq m hmF
      have he₃_mc' : ⟪e₃, m - c_int⟫ = 0 := he₃_mc
      conv_lhs at hmc_nF => rw [hdecomp3 n_F]
      rw [he₁_nF, h0, zero_smul, zero_smul, zero_add, zero_add,
        real_inner_smul_left, he₃_mc', mul_zero] at hmc_nF
      exact hh_pos.ne' hmc_nF.symm
    have he₂_pm : ⟪e₂, p_mid - m⟫ = 0 := by
      have hn_pm : ⟪n_F, p_mid - m⟫ = 0 := by
        rw [show p_mid - m = (p_mid - c_int) - (m - c_int) by abel, inner_sub_right,
          hF_eq p_mid hp_F, hF_eq m hmF, sub_self]
      conv_lhs at hn_pm => rw [hdecomp3 n_F]
      rw [he₁_nF, zero_smul, zero_add, inner_add_left, real_inner_smul_left,
        real_inner_smul_left, hp_e3, mul_zero, add_zero] at hn_pm
      exact (mul_eq_zero.mp hn_pm).resolve_left he₂_nF_ne
    have hpm_span : p_mid = m + ⟪e₁, p_mid - m⟫ • e₁ := by
      have hd := hdecomp3 (p_mid - m)
      rw [he₂_pm, hp_e3, zero_smul, zero_smul, add_zero, add_zero] at hd
      exact (add_sub_cancel m p_mid).symm.trans (congrArg (fun z ↦ m + z) hd)
    set c_e1 := ⟪e₁, p_mid - m⟫ / ‖d₁‖
    let t₀ : ℝ := min (1 / 2) (1 / (4 * (|c_e1| + 1)))
    have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (div_pos one_pos (by positivity))
    have ht₀_lt1 : t₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let q_in : Euc 3 := (1 - t₀) • m + t₀ • p_mid
    have hqin_seg : q_in ∈ segment ℝ u.1 v.1 := by
      have hqin_eq : q_in = (1 / 2 - t₀ * c_e1) • u.1 + (1 / 2 + t₀ * c_e1) • v.1 := by
        set r_e1 := ⟪e₁, p_mid - m⟫
        have hsc_eq : r_e1 * ‖v.1 - u.1‖⁻¹ = c_e1 := div_eq_mul_inv _ _ |>.symm
        have hpm_u : r_e1 • e₁ = c_e1 • (v.1 - u.1) := by
          rw [he₁_def, smul_smul, hsc_eq]
        dsimp only [q_in]
        rw [hpm_span]
        change (1 - t₀) • m + t₀ • (m + r_e1 • e₁) = _
        rw [hpm_u]
        dsimp only [m]
        module
      have htc_abs : |t₀ * c_e1| ≤ 1 / 4 := by
        rw [abs_mul, abs_of_pos ht₀_pos]
        have hle : t₀ ≤ 1 / (4 * (|c_e1| + 1)) := min_le_right _ _
        have h1 : t₀ * |c_e1| ≤ (1 / (4 * (|c_e1| + 1))) * (|c_e1| + 1) :=
          mul_le_mul hle (by linarith) (abs_nonneg _) (by positivity)
        have h2 : (1 / (4 * (|c_e1| + 1))) * (|c_e1| + 1) = 1 / 4 := by
          rw [one_div_mul_eq_div, eq_div_iff (by norm_num : (4 : ℝ) ≠ 0),
            div_mul_eq_mul_div, div_eq_iff (show (4 * (|c_e1| + 1) : ℝ) ≠ 0 by positivity)]
          ring
        linarith
      have htc_lo : -(1 / 4 : ℝ) ≤ t₀ * c_e1 := (abs_le.mp htc_abs).1
      have htc_hi : t₀ * c_e1 ≤ 1 / 4 := (abs_le.mp htc_abs).2
      exact ⟨1 / 2 - t₀ * c_e1, 1 / 2 + t₀ * c_e1, by linarith, by linarith, by ring, hqin_eq.symm⟩
    have hm_P : m ∈ P.carrier := P.convex u.2.1 v.2.1 (by norm_num) (by norm_num) (by norm_num)
    have hpm_P : p_mid ∈ P.carrier := F_pos.subset_carrier hp_F
    have hpm_seg : p_mid ∈ segment ℝ u.1 v.1 :=
      hadj.2.isExtreme.right_mem_of_mem_openSegment hm_P hpm_P hqin_seg
        ⟨1 - t₀, t₀, sub_pos.mpr ht₀_lt1, ht₀_pos, by ring, rfl⟩
    have hw₁_seg : w₁.1 ∈ segment ℝ u.1 v.1 :=
      hadj.2.isExtreme.left_mem_of_mem_openSegment w₁.2.1 w₂.2.1 hpm_seg
        ⟨a₂ / (a₁ + a₂), a₁ / (a₁ + a₂), div_pos ha₂_pos hsum_a_pos,
          div_pos ha₁_pos hsum_a_pos, hsum_w1, rfl⟩
    obtain ⟨c_u, c_v, _, _, hcuv, hw₁_uv⟩ := hw₁_seg
    have hw₁_zero : ⟪e₃, w₁.1 - m⟫ = 0 := by
      have hrew : w₁.1 - m = (c_v - 1 / 2) • d₁ := by
        dsimp [m, d₁]
        rw [← hw₁_uv]
        have hcu : c_u = 1 - c_v := by linarith
        rw [hcu]; module
      have hd1_e1 : d₁ = ‖d₁‖ • e₁ := by
        rw [he₁_def]; dsimp [d₁]
        rw [smul_smul, mul_inv_cancel₀ hd₁_pos.ne', one_smul]
      rw [hrew, hd1_e1, smul_smul, inner_smul_right, he₃₁_orth, mul_zero]
    linarith
  have hSub_eq : S_uv = {F_pos, F_neg} := by
    ext F
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hF ↦ ?_, ?_⟩
    · obtain ⟨w, hwF, hwnz⟩ := hfacet_side F hF
      rcases lt_or_gt_of_ne hwnz with hneg | hpos
      · right
        exact hfacet_unique_sign (-1) (Or.inr rfl) F hF F_neg hFn_mem
          ⟨w, hwF, by linarith⟩ hw_neg
      · left
        exact hfacet_unique_sign 1 (Or.inl rfl) F hF F_pos hFp_mem
          ⟨w, hwF, by linarith⟩ hw_pos
    · rintro (rfl | rfl) <;> assumption
  rw [hSub_eq, Finset.card_pair hFp_ne_Fn]

/-- Every cell `c` of a `PullingTriangulation P` (`3 ≤ d`) has model vertex distances equal to the
ambient Euclidean vertex distances `‖(T.simplex c).vertex i - (T.simplex c).vertex j‖ =
‖(T.cellVertex c i).1 - (T.cellVertex c j).1‖`. -/
theorem pullingCell_vertex_dist_eq {d : ℕ} (P : ConvexPolytope d) (T : PullingTriangulation P)
    (c : T.Cell) (i j : Fin d) :
    ‖(T.simplex c).vertex i - (T.simplex c).vertex j‖ =
      ‖(T.cellVertex c i).1 - (T.cellVertex c j).1‖ := by
  set σ := T.simplex c
  let f : Euc (d - 1) → Euc d := fun y ↦ (T.chart c y).val
  have hf_cont : ContinuousOn f σ.carrier := by
    refine Metric.continuousOn_iff.mpr fun y hy ε hε ↦ ?_
    obtain ⟨δ, hδ, hchart_δ⟩ := Metric.continuousOn_iff.mp (T.continuousOn_chart c) y hy ε hε
    refine ⟨δ, hδ, fun y' hy' hdist ↦ ?_⟩
    rw [dist_eq_norm]
    exact (BoundaryPoint.dist_le_boundaryDist _ _).trans_lt (hchart_δ y' hy' hdist)
  have hf_dist_eq : ∀ y₁ ∈ σ.carrier, ∀ y₂ ∈ σ.carrier,
      dist (T.chart c y₁) (T.chart c y₂) = ‖f y₁ - f y₂‖ := by
    intro y₁ hy₁ y₂ hy₂
    have hm₁ : (T.chart c y₁).val ∈ (T.cellFacet c).carrier :=
      T.closedCell_subset_facetSet c ⟨y₁, hy₁, rfl⟩
    have hm₂ : (T.chart c y₂).val ∈ (T.cellFacet c).carrier :=
      T.closedCell_subset_facetSet c ⟨y₂, hy₂, rfl⟩
    exact facet_segment_boundaryDist_eq_norm P T.two_le_dim (T.cellFacet c) hm₁ hm₂
  -- Global isometry of `f` on `σ.openCarrier` via local Hilbert parallelogram midpoint linearity:
  have hf_open_iso : ∀ y₀ ∈ σ.openCarrier, ∀ y₁ ∈ σ.openCarrier,
      ‖f y₁ - f y₀‖ = ‖y₁ - y₀‖ := by
    intro y₀ hy₀ y₁ hy₁
    let γ : ℝ → Euc (d - 1) := fun t ↦ (1 - t) • y₀ + t • y₁
    have hγ_open : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ σ.openCarrier :=
      fun t ht ↦ σ.convex_carrier.interior hy₀ hy₁ (sub_nonneg.mpr ht.2) ht.1 (by ring)
    let g : ℝ → Euc d := f ∘ γ
    let h_aff : ℝ → Euc d := fun t ↦ g t - ((1 - t) • g 0 + t • g 1)
    have hh_cont : ContinuousOn h_aff (Set.Icc 0 1) := by
      have hγ_cont : Continuous γ := by dsimp [γ]; fun_prop
      have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
        hf_cont.comp hγ_cont.continuousOn fun t ht ↦ σ.openCarrier_subset_carrier (hγ_open t ht)
      exact hg_cont.sub (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)).continuousOn
    have hh0 : h_aff 0 = 0 := by simp [h_aff]
    have hh1 : h_aff 1 = 0 := by simp [h_aff]
    -- Local midpoint-harmonicity of `h_aff` around every `t₀ ∈ (0, 1)`:
    have hh_loc_mid : ∀ t₀ ∈ Set.Ioo (0 : ℝ) 1, ∃ δ > 0,
        ∀ ε : ℝ, |ε| < δ → t₀ - ε ∈ Set.Icc (0 : ℝ) 1 → t₀ + ε ∈ Set.Icc (0 : ℝ) 1 →
        h_aff t₀ = (1 / 2 : ℝ) • (h_aff (t₀ - ε) + h_aff (t₀ + ε)) := by
      intro t₀ ht₀
      obtain ⟨r, hr_pos, hball_sub, hdist_loc, _⟩ :=
        T.chart_localIsometry_open c (γ t₀) (hγ_open t₀ ⟨ht₀.1.le, ht₀.2.le⟩)
      set δ := r / (‖y₁ - y₀‖ + 1)
      have hδ_pos : 0 < δ := div_pos hr_pos (by positivity)
      refine ⟨δ, hδ_pos, fun ε hε hm_in hp_in ↦ ?_⟩
      have hγ_ball : ∀ s : ℝ, |s - t₀| < δ → γ s ∈ Metric.ball (γ t₀) r := by
        intro s hs
        rw [Metric.mem_ball, dist_eq_norm, show γ s - γ t₀ = (s - t₀) • (y₁ - y₀) by
          dsimp [γ]; module, norm_smul, Real.norm_eq_abs]
        have h1 : |s - t₀| * ‖y₁ - y₀‖ ≤ |s - t₀| * (‖y₁ - y₀‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        have h2 : |s - t₀| * (‖y₁ - y₀‖ + 1) < δ * (‖y₁ - y₀‖ + 1) :=
          mul_lt_mul_of_pos_right hs (by positivity)
        have h3 : δ * (‖y₁ - y₀‖ + 1) = r := div_mul_cancel₀ r (by positivity)
        linarith
      have hb0 : γ t₀ ∈ Metric.ball (γ t₀) r := Metric.mem_ball_self hr_pos
      have hbm : γ (t₀ - ε) ∈ Metric.ball (γ t₀) r := hγ_ball (t₀ - ε) (by simpa using hε)
      have hbp : γ (t₀ + ε) ∈ Metric.ball (γ t₀) r := hγ_ball (t₀ + ε) (by simpa using hε)
      have hn_m : ‖g t₀ - g (t₀ - ε)‖ = |ε| * ‖y₁ - y₀‖ := by
        dsimp [g]
        rw [← hf_dist_eq _ (σ.openCarrier_subset_carrier (hball_sub hb0)) _
          (σ.openCarrier_subset_carrier (hball_sub hbm)),
          hdist_loc _ hb0 _ hbm, dist_eq_norm,
          show γ t₀ - γ (t₀ - ε) = ε • (y₁ - y₀) by dsimp [γ]; module,
          norm_smul, Real.norm_eq_abs]
      have hn_p : ‖g (t₀ + ε) - g t₀‖ = |ε| * ‖y₁ - y₀‖ := by
        dsimp [g]
        rw [← hf_dist_eq _ (σ.openCarrier_subset_carrier (hball_sub hbp)) _
          (σ.openCarrier_subset_carrier (hball_sub hb0)),
          hdist_loc _ hbp _ hb0, dist_eq_norm,
          show γ (t₀ + ε) - γ t₀ = ε • (y₁ - y₀) by dsimp [γ]; module,
          norm_smul, Real.norm_eq_abs]
      have hn_mp : ‖g (t₀ + ε) - g (t₀ - ε)‖ = (2 * |ε|) * ‖y₁ - y₀‖ := by
        dsimp [g]
        rw [← hf_dist_eq _ (σ.openCarrier_subset_carrier (hball_sub hbp)) _
          (σ.openCarrier_subset_carrier (hball_sub hbm)),
          hdist_loc _ hbp _ hbm, dist_eq_norm,
          show γ (t₀ + ε) - γ (t₀ - ε) = (2 * ε) • (y₁ - y₀) by dsimp [γ]; module,
          norm_smul, Real.norm_eq_abs, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
      -- Parallelogram law forces `g t₀ = (1/2) • (g (t₀ - ε) + g (t₀ + ε))`:
      let u_m := g t₀ - g (t₀ - ε)
      let u_p := g (t₀ + ε) - g t₀
      have hpar := parallelogram_law_with_norm ℝ u_m u_p
      have hup_add : u_m + u_p = g (t₀ + ε) - g (t₀ - ε) := by dsimp [u_m, u_p]; abel
      have hup_sub : u_m - u_p = 2 • g t₀ - (g (t₀ - ε) + g (t₀ + ε)) := by
        dsimp [u_m, u_p]; module
      rw [hup_add, hup_sub, hn_mp, hn_m, hn_p] at hpar
      have hsq0 : ‖(2 : ℝ) • g t₀ - (g (t₀ - ε) + g (t₀ + ε))‖ ^ 2 = 0 := by
        rw [two_smul] at hpar ⊢
        nlinarith
      have hge0 : (2 : ℝ) • g t₀ - (g (t₀ - ε) + g (t₀ + ε)) = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      have hg_mid : g t₀ = (1 / 2 : ℝ) • (g (t₀ - ε) + g (t₀ + ε)) := by
        have h2 : (2 : ℝ) • g t₀ = g (t₀ - ε) + g (t₀ + ε) := sub_eq_zero.mp hge0
        calc g t₀ = (1 / 2 : ℝ) • ((2 : ℝ) • g t₀) := by rw [smul_smul]; norm_num
          _ = (1 / 2 : ℝ) • (g (t₀ - ε) + g (t₀ + ε)) := by rw [h2]
      dsimp [h_aff]
      rw [hg_mid]
      module
    -- Maximum principle on `[0, 1]` shows `h_aff t = 0`:
    have hh_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, h_aff t = 0 := by
      intro t ht
      apply ext_inner_left ℝ
      intro w
      rw [inner_zero_right]
      have hle_w : ∀ q : Euc d, ⟪q, h_aff t⟫ ≤ 0 := by
        intro q
        let ψ : ℝ → ℝ := fun s ↦ ⟪q, h_aff s⟫
        have hψ_cont : ContinuousOn ψ (Set.Icc 0 1) :=
          (continuous_const.inner continuous_id).comp_continuousOn hh_cont
        obtain ⟨t_m, htm_Icc, htm_max⟩ :=
          isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hψ_cont
        set M := ψ t_m
        by_contra hpos
        push Not at hpos
        have hM_pos : 0 < M := lt_of_lt_of_le hpos (htm_max ht)
        let K_max : Set ℝ := Set.Icc 0 1 ∩ {s : ℝ | ψ s = M}
        have hK_closed : IsClosed K_max := by
          have hseq : IsClosed (Set.Icc (0 : ℝ) 1 ∩ ψ ⁻¹' {M}) :=
            hψ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
          exact hseq
        have hK_ne : K_max.Nonempty := ⟨t_m, htm_Icc, rfl⟩
        have hK_bdd : BddBelow K_max := ⟨0, fun s hs ↦ hs.1.1⟩
        set t_s := sInf K_max
        have hts_mem : t_s ∈ K_max := hK_closed.csInf_mem hK_ne hK_bdd
        have hts_eq_M : ψ t_s = M := hts_mem.2
        have hψ0 : ψ 0 = 0 := by simp [ψ, hh0]
        have hψ1 : ψ 1 = 0 := by simp [ψ, hh1]
        have hts_gt0 : 0 < t_s := lt_of_le_of_ne hts_mem.1.1 fun h0 ↦ by
          have heq := hts_eq_M; rw [← h0, hψ0] at heq; linarith
        have hts_lt1 : t_s < 1 := lt_of_le_of_ne hts_mem.1.2 fun h1 ↦ by
          have heq := hts_eq_M; rw [h1, hψ1] at heq; linarith
        obtain ⟨δ, hδ_pos, hmid⟩ := hh_loc_mid t_s ⟨hts_gt0, hts_lt1⟩
        set ε₀ := min (δ / 2) (min (t_s / 2) ((1 - t_s) / 2))
        have hε₀_pos : 0 < ε₀ :=
          lt_min (half_pos hδ_pos) (lt_min (half_pos hts_gt0) (half_pos (sub_pos.mpr hts_lt1)))
        have hε₀_lt_δ : |ε₀| < δ := by
          rw [abs_of_pos hε₀_pos]
          linarith [min_le_left (δ / 2) (min (t_s / 2) ((1 - t_s) / 2))]
        have hm_Icc : t_s - ε₀ ∈ Set.Icc (0 : ℝ) 1 := by
          have hle : ε₀ ≤ t_s / 2 := (min_le_right _ _).trans (min_le_left _ _)
          exact ⟨by linarith, by linarith⟩
        have hp_Icc : t_s + ε₀ ∈ Set.Icc (0 : ℝ) 1 := by
          have hle : ε₀ ≤ (1 - t_s) / 2 := (min_le_right _ _).trans (min_le_right _ _)
          exact ⟨by linarith, by linarith⟩
        have hψ_mid : ψ t_s = (1 / 2 : ℝ) * (ψ (t_s - ε₀) + ψ (t_s + ε₀)) := by
          dsimp [ψ]
          rw [hmid ε₀ hε₀_lt_δ hm_Icc hp_Icc, inner_smul_right, inner_add_right]
        have hle_m : ψ (t_s - ε₀) ≤ M := htm_max hm_Icc
        have hle_p : ψ (t_s + ε₀) ≤ M := htm_max hp_Icc
        have heq_m : ψ (t_s - ε₀) = M := by linarith [hts_eq_M]
        have hinf_le : t_s ≤ t_s - ε₀ := csInf_le hK_bdd ⟨hm_Icc, heq_m⟩
        linarith
      exact le_antisymm (hle_w w) (by have := hle_w (-w); rw [inner_neg_left] at this; linarith)
    -- Now use local isometry near `y₀ ∈ σ.openCarrier` (`t = 0`):
    obtain ⟨r, hr_pos, hball_sub, hdist_loc, _⟩ := T.chart_localIsometry_open c y₀ hy₀
    set t₁ := min (1 / 2) (r / (2 * (‖y₁ - y₀‖ + 1)))
    have ht₁_pos : 0 < t₁ := lt_min (by norm_num) (div_pos hr_pos (by positivity))
    have ht₁_le1 : t₁ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hb0 : γ 0 ∈ Metric.ball y₀ r := by
      simpa [γ] using Metric.mem_ball_self (x := y₀) hr_pos
    have hbt₁ : γ t₁ ∈ Metric.ball y₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, show γ t₁ - y₀ = t₁ • (y₁ - y₀) by dsimp [γ]; module,
        norm_smul, Real.norm_eq_abs, abs_of_pos ht₁_pos]
      have hle : t₁ ≤ r / (2 * (‖y₁ - y₀‖ + 1)) := min_le_right _ _
      have h1 : t₁ * ‖y₁ - y₀‖ ≤ (r / (2 * (‖y₁ - y₀‖ + 1))) * (‖y₁ - y₀‖ + 1) :=
        mul_le_mul hle (by linarith) (norm_nonneg _) (by positivity)
      have h2 : (r / (2 * (‖y₁ - y₀‖ + 1))) * (‖y₁ - y₀‖ + 1) = r / 2 := by
        field_simp [(show 0 < ‖y₁ - y₀‖ + 1 by positivity).ne']
      linarith
    have hg_lin : g t₁ - g 0 = t₁ • (g 1 - g 0) := by
      have hz := hh_zero t₁ ⟨ht₁_pos.le, ht₁_le1⟩
      dsimp [h_aff] at hz
      have h1 := sub_eq_zero.mp hz
      calc g t₁ - g 0 = ((1 - t₁) • g 0 + t₁ • g 1) - g 0 := by rw [h1]
        _ = t₁ • (g 1 - g 0) := by module
    have hloc_eq : ‖g t₁ - g 0‖ = t₁ * ‖y₁ - y₀‖ := by
      dsimp [g]
      rw [← hf_dist_eq _ (σ.openCarrier_subset_carrier (hball_sub hbt₁)) _
        (σ.openCarrier_subset_carrier (hball_sub hb0)),
        hdist_loc _ hbt₁ _ hb0, dist_eq_norm,
        show γ t₁ - γ 0 = t₁ • (y₁ - y₀) by dsimp [γ]; module,
        norm_smul, Real.norm_eq_abs, abs_of_pos ht₁_pos]
    rw [hg_lin, norm_smul, Real.norm_eq_abs, abs_of_pos ht₁_pos] at hloc_eq
    have hg10 : g 1 - g 0 = f y₁ - f y₀ := by simp [g, γ]
    rw [← hg10]
    exact mul_left_cancel₀ ht₁_pos.ne' hloc_eq
  -- Pass from `σ.openCarrier` to vertices `σ.vertex i, σ.vertex j` by continuity along explicit
  -- positive barycentric weights converging to `1` at `r`:
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr T.one_le_dim
  let w_seq : Fin d → ℕ → Fin d → ℝ := fun r k m ↦
    if m = r then 1 - ((d : ℝ) - 1) / ((d : ℝ) * ((k : ℝ) + 2))
    else 1 / ((d : ℝ) * ((k : ℝ) + 2))
  have hw_sum : ∀ (r : Fin d) (k : ℕ), ∑ m : Fin d, w_seq r k m = 1 := by
    intro r k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
    have hr_val : w_seq r k r = 1 - ((d : ℝ) - 1) / ((d : ℝ) * ((k : ℝ) + 2)) := by simp [w_seq]
    have hrest : ∑ m ∈ Finset.univ.erase r, w_seq r k m =
        ((d : ℝ) - 1) / ((d : ℝ) * ((k : ℝ) + 2)) := by
      have hcongr : ∀ m ∈ Finset.univ.erase r,
          w_seq r k m = 1 / ((d : ℝ) * ((k : ℝ) + 2)) := by
        intro m hm
        have hne : m ≠ r := (Finset.mem_erase.mp hm).1
        simp [w_seq, hne]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub T.one_le_dim, Nat.cast_one]
      ring
    rw [hr_val, hrest, sub_add_cancel]
  have hw_pos : ∀ (r : Fin d) (k : ℕ) (m : Fin d), 0 < w_seq r k m := by
    intro r k m
    have hden_pos : 0 < (d : ℝ) * ((k : ℝ) + 2) := by positivity
    dsimp [w_seq]
    split_ifs with hmr
    · rw [sub_pos, div_lt_one hden_pos]
      have hk_nn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    · exact div_pos one_pos hden_pos
  let p_seq : Fin d → ℕ → Euc (d - 1) := fun r k ↦ ∑ m : Fin d, w_seq r k m • σ.vertex m
  have hp_open : ∀ (r : Fin d) (k : ℕ), p_seq r k ∈ σ.openCarrier := by
    intro r k
    rw [mem_openCarrier_iff_baryCoord_pos]
    intro m
    dsimp [p_seq]
    rw [baryCoord_combination σ (hw_sum r k) m]
    exact hw_pos r k m
  have hp_tend : ∀ r : Fin d, Tendsto (p_seq r) atTop (𝓝 (σ.vertex r)) := by
    intro r
    have hinv_tend : Tendsto (fun k : ℕ ↦ ((d : ℝ) * ((k : ℝ) + 2))⁻¹) atTop (𝓝 0) := by
      have hlin : Tendsto (fun k : ℕ ↦ (d : ℝ) * ((k : ℝ) + 2)) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hd_pos
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact tendsto_inv_atTop_zero.comp hlin
    let v_shift : Euc (d - 1) := ∑ m ∈ Finset.univ.erase r, (σ.vertex m - σ.vertex r)
    have hp_rew : ∀ k : ℕ,
        p_seq r k = σ.vertex r + ((d : ℝ) * ((k : ℝ) + 2))⁻¹ • v_shift := by
      intro k
      dsimp [p_seq, v_shift]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      have hr_w : w_seq r k r = 1 - ((d : ℝ) - 1) * ((d : ℝ) * ((k : ℝ) + 2))⁻¹ := by
        simp [w_seq, div_eq_mul_inv]
      have hrest_w : ∑ m ∈ Finset.univ.erase r, w_seq r k m • σ.vertex m =
          ((d : ℝ) * ((k : ℝ) + 2))⁻¹ • ∑ m ∈ Finset.univ.erase r, σ.vertex m := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hne : m ≠ r := (Finset.mem_erase.mp hm).1
        simp [w_seq, hne, one_div]
      have hsum_sub : ∑ m ∈ Finset.univ.erase r, (σ.vertex m - σ.vertex r) =
          (∑ m ∈ Finset.univ.erase r, σ.vertex m) - ((d : ℝ) - 1) • σ.vertex r := by
        rw [Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_sub T.one_le_dim, Nat.cast_one]
      rw [hr_w, hrest_w, hsum_sub]
      module
    have hconv : Tendsto (fun k : ℕ ↦ σ.vertex r + ((d : ℝ) * ((k : ℝ) + 2))⁻¹ • v_shift)
        atTop (𝓝 (σ.vertex r + (0 : ℝ) • v_shift)) :=
      tendsto_const_nhds.add (hinv_tend.smul_const v_shift)
    simp only [zero_smul, add_zero] at hconv
    exact hconv.congr fun k ↦ (hp_rew k).symm
  have hfp_tend : ∀ r : Fin d, Tendsto (fun k ↦ f (p_seq r k)) atTop (𝓝 (f (σ.vertex r))) := by
    intro r
    exact (hf_cont.continuousWithinAt (σ.vertex_mem_carrier r)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hp_tend r)
        (Eventually.of_forall fun k ↦ σ.openCarrier_subset_carrier (hp_open r k)))
  have hnorm_lhs : Tendsto (fun k ↦ ‖f (p_seq i k) - f (p_seq j k)‖) atTop
      (𝓝 ‖f (σ.vertex i) - f (σ.vertex j)‖) :=
    ((hfp_tend i).sub (hfp_tend j)).norm
  have hnorm_rhs : Tendsto (fun k ↦ ‖p_seq i k - p_seq j k‖) atTop
      (𝓝 ‖σ.vertex i - σ.vertex j‖) :=
    ((hp_tend i).sub (hp_tend j)).norm
  have heq_seq : (fun k ↦ ‖f (p_seq i k) - f (p_seq j k)‖) =
      (fun k ↦ ‖p_seq i k - p_seq j k‖) :=
    funext fun k ↦ hf_open_iso (p_seq j k) (hp_open j k) (p_seq i k) (hp_open i k)
  have hf_ij : ‖f (σ.vertex i) - f (σ.vertex j)‖ = ‖σ.vertex i - σ.vertex j‖ :=
    tendsto_nhds_unique hnorm_lhs (heq_seq ▸ hnorm_rhs)
  have hvi : f (σ.vertex i) = (T.cellVertex c i).1 := by
    dsimp [f]; rw [T.chart_vertex c i]; rfl
  have hvj : f (σ.vertex j) = (T.cellVertex c j).1 := by
    dsimp [f]; rw [T.chart_vertex c j]; rfl
  rw [← hf_ij, hvi, hvj]

/-! ### 4. Intrinsic 2-Connected Link Induction & Spherical Ring Lemma -/

/-- Vertex-link graph on the neighbor set `P.oneSkeleton.neighborFinset v` of a vertex `v` in a
convex $3$-polytope `P`: two distinct neighbors `x, y` are link-adjacent iff `{v, x, y}` belong to a
common facet `F ∈ P.facets`. -/
def vertexLinkGraph (P : ConvexPolytope 3) (v : P.Vertex) :
    SimpleGraph ↥(P.oneSkeleton.neighborFinset v) where
  Adj x y := x ≠ y ∧ ∃ F ∈ P.facets, v ∈ F.vertices ∧ x.1 ∈ F.vertices ∧ y.1 ∈ F.vertices
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨F, hF, hv, hx, hy⟩ := h.2; ⟨F, hF, hv, hy, hx⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Unit orthogonal projection of `w.1 - c₀` onto `(ℝ ∙ (v.1 - c₀))ᗮ` for `w` adjacent to `v`. -/
def unitLinkDir (P : ConvexPolytope 3) (c₀ : Euc 3) (v : P.Vertex) (w : P.Vertex) : Euc 3 :=
  let v_hat := ‖v.1 - c₀‖⁻¹ • (v.1 - c₀)
  let p_perp := (w.1 - c₀) - ⟪v_hat, w.1 - c₀⟫ • v_hat
  ‖p_perp‖⁻¹ • p_perp

/-- Orthogonal link plane `((ℝ ∙ v_hat)ᗮ)` around vertex `v` wrt interior center `c₀`. -/
private def linkPlane (P : ConvexPolytope 3) (c₀ : Euc 3) (v : P.Vertex) :
    Submodule ℝ (Euc 3) :=
  (Submodule.span ℝ ({‖v.1 - c₀‖⁻¹ • (v.1 - c₀)} : Set (Euc 3)))ᗮ

/-- Unit tangent-plane link direction map is well-defined, orthogonal to `v.1 - c₀`, and injective
on `P.oneSkeleton.neighborFinset v`, with `3 ≤ (P.oneSkeleton.neighborFinset v).card`. -/
private theorem unitLinkDir_props_and_inj (P : ConvexPolytope 3)
    {c₀ : Euc 3} (hc₀ : c₀ ∈ interior P.carrier) (v : P.Vertex) :
    3 ≤ (P.oneSkeleton.neighborFinset v).card ∧
    (∀ w : ↥(P.oneSkeleton.neighborFinset v),
      (w.1.1 - c₀) -
          ⟪‖v.1 - c₀‖⁻¹ • (v.1 - c₀), w.1.1 - c₀⟫ • (‖v.1 - c₀‖⁻¹ • (v.1 - c₀)) ≠ 0 ∧
      ‖(w.1.1 - c₀) -
          ⟪‖v.1 - c₀‖⁻¹ • (v.1 - c₀), w.1.1 - c₀⟫ • (‖v.1 - c₀‖⁻¹ • (v.1 - c₀))‖ •
        unitLinkDir P c₀ v w.1 =
      (w.1.1 - c₀) -
          ⟪‖v.1 - c₀‖⁻¹ • (v.1 - c₀), w.1.1 - c₀⟫ • (‖v.1 - c₀‖⁻¹ • (v.1 - c₀))) ∧
    (∀ w : ↥(P.oneSkeleton.neighborFinset v),
      ‖unitLinkDir P c₀ v w.1‖ = 1 ∧ ⟪v.1 - c₀, unitLinkDir P c₀ v w.1⟫ = 0) ∧
    Function.Injective (fun w : ↥(P.oneSkeleton.neighborFinset v) ↦ unitLinkDir P c₀ v w.1) := by
  set N_v := P.oneSkeleton.neighborFinset v
  let u_dir : ↥N_v → Euc 3 := fun w ↦ unitLinkDir P c₀ v w.1
  have hv_ne_c : v.1 - c₀ ≠ 0 := by
    intro h0
    have hv_eq : v.1 = c₀ := sub_eq_zero.mp h0
    exact (P.vertex_mem_frontier (by decide) v).2 (hv_eq ▸ hc₀)
  have hv_pos : 0 < ‖v.1 - c₀‖ := norm_pos_iff.mpr hv_ne_c
  obtain ⟨v_hat, hv_hat_def⟩ : ∃ u : Euc 3, u = ‖v.1 - c₀‖⁻¹ • (v.1 - c₀) := ⟨_, rfl⟩
  have hv_hat_norm : ‖v_hat‖ = 1 := by
    rw [hv_hat_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
      inv_mul_cancel₀ hv_pos.ne']
  have hv_vhat_all : v.1 - c₀ = ‖v.1 - c₀‖ • v_hat := by
    rw [hv_hat_def, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
  have hcard_Nv : 3 ≤ N_v.card := by
    by_contra hlt3
    push Not at hlt3
    have hcard4 : 4 ≤ Fintype.card P.Vertex :=
      vertex_card_ge_four_of_three_le (le_refl 3) P.card_vertex_ge_succ
    have hcard_le2 : N_v.card ≤ 2 := by omega
    have hconn_del := P.oneSkeleton_isThreeConnected.2 N_v hcard_le2
    have hv_not_Nv : v ∉ N_v := fun hm ↦
      (P.oneSkeleton.mem_neighborFinset v v |>.mp hm).ne rfl
    have hex_other : ∃ z : P.Vertex, z ≠ v ∧ z ∉ N_v := by
      have hcard_ins : (insert v N_v).card ≤ 3 :=
        (Finset.card_insert_le v N_v).trans (by omega)
      have hlt_univ : (insert v N_v).card < (Finset.univ : Finset P.Vertex).card := by
        rw [Finset.card_univ]; omega
      obtain ⟨z, _, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
      rw [Finset.mem_insert, not_or] at hz_not
      exact ⟨z, hz_not.1, hz_not.2⟩
    obtain ⟨z, hzv, hz_not⟩ := hex_other
    obtain ⟨walk_vz⟩ := hconn_del.preconnected ⟨v, hv_not_Nv⟩ ⟨z, hz_not⟩
    cases walk_vz with
    | nil => exact hzv rfl
    | @cons _ w_next _ hadj_vw _ =>
      exact w_next.2 ((P.oneSkeleton.mem_neighborFinset v w_next.1).mpr hadj_vw)
  let p_perp : ↥N_v → Euc 3 := fun w ↦ (w.1.1 - c₀) - ⟪v_hat, w.1.1 - c₀⟫ • v_hat
  have hu_dir_eq : ∀ w : ↥N_v, u_dir w = ‖p_perp w‖⁻¹ • p_perp w := fun w ↦ by
    dsimp [u_dir, unitLinkDir, p_perp]; rw [hv_hat_def]
  have hp_perp_orth : ∀ w : ↥N_v, ⟪v_hat, p_perp w⟫ = 0 := by
    intro w
    dsimp [p_perp]
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hv_hat_norm]
    ring
  have hp_perp_ne : ∀ w : ↥N_v, p_perp w ≠ 0 := by
    intro w h0
    have hadj_vw : P.oneSkeleton.Adj v w.1 := (P.oneSkeleton.mem_neighborFinset v w.1).mp w.2
    have hwc_eq : w.1.1 - c₀ = ⟪v_hat, w.1.1 - c₀⟫ • v_hat := sub_eq_zero.mp h0
    set s := ⟪v_hat, w.1.1 - c₀⟫ / ‖v.1 - c₀‖
    have hwc_v : w.1.1 - c₀ = s • (v.1 - c₀) := by
      rw [hwc_eq]
      dsimp only [s]
      rw [hv_hat_def, smul_smul, div_eq_mul_inv]
    rcases le_or_gt s 0 with hs_np | hs_pos
    · have hc_seg : c₀ ∈ segment ℝ v.1 w.1.1 := by
        let a : ℝ := (-s) / (1 - s)
        let b : ℝ := 1 / (1 - s)
        have h1ms : 0 < 1 - s := by linarith
        have ha_b_sum : a + b = 1 := by
          apply mul_right_cancel₀ h1ms.ne'
          calc (a + b) * (1 - s) = a * (1 - s) + b * (1 - s) := add_mul _ _ _
            _ = (-s) + 1 := by
                dsimp only [a, b]
                rw [div_mul_cancel₀ _ h1ms.ne', div_mul_cancel₀ _ h1ms.ne']
            _ = 1 * (1 - s) := by ring
        refine ⟨a, b, div_nonneg (by linarith) h1ms.le, div_nonneg zero_le_one h1ms.le,
          ha_b_sum, ?_⟩
        have hw_val : w.1.1 = c₀ + s • (v.1 - c₀) := eq_add_of_sub_eq' hwc_v
        rw [hw_val]
        have hcomb : a • v.1 + b • (c₀ + s • (v.1 - c₀)) =
            (a + b * s) • v.1 + (b * (1 - s)) • c₀ := by module
        have has : a + b * s = 0 := by
          apply mul_right_cancel₀ h1ms.ne'
          calc (a + b * s) * (1 - s) = a * (1 - s) + (b * (1 - s)) * s := by ring
            _ = (-s) + 1 * s := by
                dsimp only [a, b]
                rw [div_mul_cancel₀ _ h1ms.ne', div_mul_cancel₀ _ h1ms.ne']
            _ = 0 * (1 - s) := by ring
        have hbs : b * (1 - s) = 1 := div_mul_cancel₀ 1 h1ms.ne'
        rw [hcomb, has, hbs, zero_smul, one_smul, zero_add]
      exact (P.edge_subset_frontier (by decide) hadj_vw hc_seg).2 hc₀
    · have hproj_eq : projectedVertex (N := 2) P hc₀ one_pos w.1 =
          projectedVertex (N := 2) P hc₀ one_pos v := by
        apply Subtype.ext
        dsimp [projectedVertex, radialProj]
        rw [hwc_v, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, smul_smul]
        congr 2
        field_simp [hs_pos.ne', hv_pos.ne']
      exact hadj_vw.ne ((projectedVertexEmbedding (N := 2) P hc₀ one_pos).injective hproj_eq).symm
  have hu_dir_props : ∀ w : ↥N_v, ‖u_dir w‖ = 1 ∧ ⟪v.1 - c₀, u_dir w⟫ = 0 := by
    intro w
    have hp_pos : 0 < ‖p_perp w‖ := norm_pos_iff.mpr (hp_perp_ne w)
    refine ⟨?_, ?_⟩
    · rw [hu_dir_eq w, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp_pos),
        inv_mul_cancel₀ hp_pos.ne']
    · rw [hu_dir_eq w, hv_vhat_all, real_inner_smul_left, inner_smul_right,
        hp_perp_orth w, mul_zero, mul_zero]
  have hu_dir_vhat : ∀ w : ↥N_v, ⟪v_hat, u_dir w⟫ = 0 := by
    intro w
    rw [hv_hat_def, real_inner_smul_left, (hu_dir_props w).2, mul_zero]
  have hb_udir : ∀ w : ↥N_v, ‖p_perp w‖ • u_dir w = p_perp w := fun w ↦ by
    rw [hu_dir_eq w, smul_smul, mul_inv_cancel₀ (norm_pos_iff.mpr (hp_perp_ne w)).ne', one_smul]
  have hu_dir_inj : Function.Injective u_dir := by
    intro w₁ w₂ heq
    by_contra hne
    have hadj₁ : P.oneSkeleton.Adj v w₁.1 := (P.oneSkeleton.mem_neighborFinset v w₁.1).mp w₁.2
    have hadj₂ : P.oneSkeleton.Adj v w₂.1 := (P.oneSkeleton.mem_neighborFinset v w₂.1).mp w₂.2
    set b₁ := ‖p_perp w₁‖
    set b₂ := ‖p_perp w₂‖
    have hb₁_pos : 0 < b₁ := norm_pos_iff.mpr (hp_perp_ne w₁)
    have hb₂_pos : 0 < b₂ := norm_pos_iff.mpr (hp_perp_ne w₂)
    set a₁ := ⟪v_hat, w₁.1.1 - c₀⟫
    set a₂ := ⟪v_hat, w₂.1.1 - c₀⟫
    have hw₁_decomp : w₁.1.1 - c₀ = a₁ • v_hat + b₁ • u_dir w₁ := by
      rw [hb_udir w₁]; dsimp [p_perp, a₁]; abel
    have hw₂_decomp : w₂.1.1 - c₀ = a₂ • v_hat + b₂ • u_dir w₁ := by
      rw [heq, hb_udir w₂]; dsimp [p_perp, a₂]; abel
    set η : ℝ := min (b₁ / (2 * (|a₁| + ‖v.1 - c₀‖))) (b₂ / (2 * (|a₂| + ‖v.1 - c₀‖)))
    have hη_pos : 0 < η := lt_min (div_pos hb₁_pos (by positivity))
      (div_pos hb₂_pos (by positivity))
    let den₁ := b₁ + η * (‖v.1 - c₀‖ - a₁)
    let den₂ := b₂ + η * (‖v.1 - c₀‖ - a₂)
    have hden₁_gt : η * ‖v.1 - c₀‖ < den₁ := by
      dsimp [den₁]
      have hle : η ≤ b₁ / (2 * (|a₁| + ‖v.1 - c₀‖)) := min_le_left _ _
      have h1 : η * |a₁| ≤ (b₁ / (2 * (|a₁| + ‖v.1 - c₀‖))) * (|a₁| + ‖v.1 - c₀‖) :=
        mul_le_mul hle (by linarith) (abs_nonneg _) (by positivity)
      have h2 : (b₁ / (2 * (|a₁| + ‖v.1 - c₀‖))) * (|a₁| + ‖v.1 - c₀‖) = b₁ / 2 := by
        field_simp [(show 0 < |a₁| + ‖v.1 - c₀‖ by positivity).ne']
      have hηa : η * a₁ ≤ η * |a₁| := mul_le_mul_of_nonneg_left (le_abs_self a₁) hη_pos.le
      linarith [hb₁_pos]
    have hden₂_gt : η * ‖v.1 - c₀‖ < den₂ := by
      dsimp [den₂]
      have hle : η ≤ b₂ / (2 * (|a₂| + ‖v.1 - c₀‖)) := min_le_right _ _
      have h1 : η * |a₂| ≤ (b₂ / (2 * (|a₂| + ‖v.1 - c₀‖))) * (|a₂| + ‖v.1 - c₀‖) :=
        mul_le_mul hle (by linarith) (abs_nonneg _) (by positivity)
      have h2 : (b₂ / (2 * (|a₂| + ‖v.1 - c₀‖))) * (|a₂| + ‖v.1 - c₀‖) = b₂ / 2 := by
        field_simp [(show 0 < |a₂| + ‖v.1 - c₀‖ by positivity).ne']
      have hηa : η * a₂ ≤ η * |a₂| := mul_le_mul_of_nonneg_left (le_abs_self a₂) hη_pos.le
      linarith [hb₂_pos]
    have hden₁_pos : 0 < den₁ := (mul_pos hη_pos hv_pos).trans hden₁_gt
    have hden₂_pos : 0 < den₂ := (mul_pos hη_pos hv_pos).trans hden₂_gt
    let t₁ := (η * ‖v.1 - c₀‖) / den₁
    let t₂ := (η * ‖v.1 - c₀‖) / den₂
    have ht₁_pos : 0 < t₁ := div_pos (mul_pos hη_pos hv_pos) hden₁_pos
    have ht₁_lt1 : t₁ < 1 := (div_lt_one hden₁_pos).mpr hden₁_gt
    have ht₂_pos : 0 < t₂ := div_pos (mul_pos hη_pos hv_pos) hden₂_pos
    have ht₂_lt1 : t₂ < 1 := (div_lt_one hden₂_pos).mpr hden₂_gt
    let q₁ : Euc 3 := (1 - t₁) • v.1 + t₁ • w₁.1.1
    let q₂ : Euc 3 := (1 - t₂) • v.1 + t₂ • w₂.1.1
    have hq₁_fr : q₁ ∈ frontier P.carrier :=
      P.edge_subset_frontier (by decide) hadj₁ ⟨1 - t₁, t₁, (sub_pos.mpr ht₁_lt1).le,
        ht₁_pos.le, by ring, rfl⟩
    have hq₂_fr : q₂ ∈ frontier P.carrier :=
      P.edge_subset_frontier (by decide) hadj₂ ⟨1 - t₂, t₂, (sub_pos.mpr ht₂_lt1).le,
        ht₂_pos.le, by ring, rfl⟩
    let lam₁ := (b₁ * ‖v.1 - c₀‖) / den₁
    let lam₂ := (b₂ * ‖v.1 - c₀‖) / den₂
    have hlam₁_pos : 0 < lam₁ := div_pos (mul_pos hb₁_pos hv_pos) hden₁_pos
    have hlam₂_pos : 0 < lam₂ := div_pos (mul_pos hb₂_pos hv_pos) hden₂_pos
    have hq₁_ray : q₁ - c₀ = lam₁ • (v_hat + η • u_dir w₁) := by
      have hrew : q₁ - c₀ = (1 - t₁) • (v.1 - c₀) + t₁ • (w₁.1.1 - c₀) := by dsimp [q₁]; module
      rw [hrew, hv_vhat_all, hw₁_decomp]
      have hcomb : (1 - t₁) • (‖v.1 - c₀‖ • v_hat) + t₁ • (a₁ • v_hat + b₁ • u_dir w₁) =
          ((1 - t₁) * ‖v.1 - c₀‖ + t₁ * a₁) • v_hat + (t₁ * b₁) • u_dir w₁ := by module
      have hc_v : (1 - t₁) * ‖v.1 - c₀‖ + t₁ * a₁ = lam₁ := by
        apply mul_right_cancel₀ hden₁_pos.ne'
        calc ((1 - t₁) * ‖v.1 - c₀‖ + t₁ * a₁) * den₁
            = ‖v.1 - c₀‖ * den₁ - (t₁ * den₁) * (‖v.1 - c₀‖ - a₁) := by ring
          _ = ‖v.1 - c₀‖ * den₁ - (η * ‖v.1 - c₀‖) * (‖v.1 - c₀‖ - a₁) := by
              dsimp only [t₁]; rw [div_mul_cancel₀ _ hden₁_pos.ne']
          _ = b₁ * ‖v.1 - c₀‖ := by dsimp only [den₁]; ring
          _ = lam₁ * den₁ := by dsimp only [lam₁]; exact (div_mul_cancel₀ _ hden₁_pos.ne').symm
      have hc_u : t₁ * b₁ = lam₁ * η := by
        apply mul_right_cancel₀ hden₁_pos.ne'
        calc (t₁ * b₁) * den₁ = (t₁ * den₁) * b₁ := by ring
          _ = (η * ‖v.1 - c₀‖) * b₁ := by dsimp only [t₁]; rw [div_mul_cancel₀ _ hden₁_pos.ne']
          _ = (b₁ * ‖v.1 - c₀‖) * η := by ring
          _ = (lam₁ * den₁) * η := by
              dsimp only [lam₁]; rw [div_mul_cancel₀ _ hden₁_pos.ne']
          _ = (lam₁ * η) * den₁ := by ring
      rw [hcomb, hc_v, hc_u, smul_add, smul_smul]
    have hq₂_ray : q₂ - c₀ = lam₂ • (v_hat + η • u_dir w₁) := by
      have hrew : q₂ - c₀ = (1 - t₂) • (v.1 - c₀) + t₂ • (w₂.1.1 - c₀) := by dsimp [q₂]; module
      rw [hrew, hv_vhat_all, hw₂_decomp]
      have hcomb : (1 - t₂) • (‖v.1 - c₀‖ • v_hat) + t₂ • (a₂ • v_hat + b₂ • u_dir w₁) =
          ((1 - t₂) * ‖v.1 - c₀‖ + t₂ * a₂) • v_hat + (t₂ * b₂) • u_dir w₁ := by module
      have hc_v : (1 - t₂) * ‖v.1 - c₀‖ + t₂ * a₂ = lam₂ := by
        apply mul_right_cancel₀ hden₂_pos.ne'
        calc ((1 - t₂) * ‖v.1 - c₀‖ + t₂ * a₂) * den₂
            = ‖v.1 - c₀‖ * den₂ - (t₂ * den₂) * (‖v.1 - c₀‖ - a₂) := by ring
          _ = ‖v.1 - c₀‖ * den₂ - (η * ‖v.1 - c₀‖) * (‖v.1 - c₀‖ - a₂) := by
              dsimp only [t₂]; rw [div_mul_cancel₀ _ hden₂_pos.ne']
          _ = b₂ * ‖v.1 - c₀‖ := by dsimp only [den₂]; ring
          _ = lam₂ * den₂ := by dsimp only [lam₂]; exact (div_mul_cancel₀ _ hden₂_pos.ne').symm
      have hc_u : t₂ * b₂ = lam₂ * η := by
        apply mul_right_cancel₀ hden₂_pos.ne'
        calc (t₂ * b₂) * den₂ = (t₂ * den₂) * b₂ := by ring
          _ = (η * ‖v.1 - c₀‖) * b₂ := by dsimp only [t₂]; rw [div_mul_cancel₀ _ hden₂_pos.ne']
          _ = (b₂ * ‖v.1 - c₀‖) * η := by ring
          _ = (lam₂ * den₂) * η := by
              dsimp only [lam₂]; rw [div_mul_cancel₀ _ hden₂_pos.ne']
          _ = (lam₂ * η) * den₂ := by ring
      rw [hcomb, hc_v, hc_u, smul_add, smul_smul]
    let H_rad := radialBoundaryHomeomorph P hc₀ one_pos
    have hH_eq : H_rad ⟨q₁, hq₁_fr⟩ = H_rad ⟨q₂, hq₂_fr⟩ := by
      apply Subtype.ext
      rw [coe_radialBoundaryHomeomorph_apply, coe_radialBoundaryHomeomorph_apply]
      dsimp only [radialProj]
      rw [hq₁_ray, hq₂_ray, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hlam₁_pos, abs_of_pos hlam₂_pos, smul_smul, smul_smul]
      have hdir_pos : 0 < ‖v_hat + η • u_dir w₁‖ := by
        have hsq : ‖v_hat + η • u_dir w₁‖ ^ 2 = 1 + η ^ 2 := by
          rw [norm_add_sq_real, hv_hat_norm, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
            (hu_dir_props w₁).1, inner_smul_right, hu_dir_vhat w₁]
          ring
        exact norm_pos_iff.mpr fun h0 ↦ by rw [h0, norm_zero] at hsq; nlinarith
      congr 2
      have hc1 : 1 / (lam₁ * ‖v_hat + η • u_dir w₁‖) * lam₁ = ‖v_hat + η • u_dir w₁‖⁻¹ := by
        field_simp [hlam₁_pos.ne', hdir_pos.ne']
      have hc2 : 1 / (lam₂ * ‖v_hat + η • u_dir w₁‖) * lam₂ = ‖v_hat + η • u_dir w₁‖⁻¹ := by
        field_simp [hlam₂_pos.ne', hdir_pos.ne']
      rw [hc1, hc2]
    have hq_eq : q₁ = q₂ := congrArg Subtype.val (H_rad.injective hH_eq)
    have hq₂_seg₁ : q₂ ∈ segment ℝ v.1 w₁.1.1 :=
      hq_eq ▸ ⟨1 - t₁, t₁, (sub_pos.mpr ht₁_lt1).le, ht₁_pos.le, by ring, rfl⟩
    have hq₂_oseg₂ : q₂ ∈ openSegment ℝ v.1 w₂.1.1 :=
      ⟨1 - t₂, t₂, sub_pos.mpr ht₂_lt1, ht₂_pos, by ring, rfl⟩
    have hw₂_in_seg₁ : w₂.1.1 ∈ segment ℝ v.1 w₁.1.1 :=
      hadj₁.2.isExtreme.right_mem_of_mem_openSegment v.2.1 w₂.1.2.1 hq₂_seg₁ hq₂_oseg₂
    have hextr := w₂.1.2.2
    obtain ⟨a_s, b_s, ha_s, hb_s, hab_s, hw₂_comb⟩ := hw₂_in_seg₁
    rcases ha_s.eq_or_lt with rfl | ha_pos
    · have hb1 : b_s = 1 := by linarith
      subst hb1
      simp only [zero_smul, one_smul, zero_add] at hw₂_comb
      exact hne (Subtype.ext (Subtype.ext hw₂_comb))
    · rcases hb_s.eq_or_lt with rfl | hb_pos
      · have ha1 : a_s = 1 := by linarith
        subst ha1
        simp only [zero_smul, one_smul, add_zero] at hw₂_comb
        exact hadj₂.ne (Subtype.ext hw₂_comb)
      · have hopen : w₂.1.1 ∈ openSegment ℝ v.1 w₁.1.1 :=
          ⟨a_s, b_s, ha_pos, hb_pos, hab_s, hw₂_comb⟩
        have hv_eq_w2 := hextr v.2.1 w₁.1.2.1 hopen
        exact hadj₂.ne (Subtype.ext hv_eq_w2)
  refine ⟨hcard_Nv, fun w ↦ ?_, hu_dir_props, hu_dir_inj⟩
  have hp_eq : (w.1.1 - c₀) - ⟪‖v.1 - c₀‖⁻¹ • (v.1 - c₀), w.1.1 - c₀⟫ •
      (‖v.1 - c₀‖⁻¹ • (v.1 - c₀)) = p_perp w := by
    dsimp [p_perp]; rw [hv_hat_def]
  rw [hp_eq]
  exact ⟨hp_perp_ne w, hb_udir w⟩

/-- Orthonormal frame `(f₁, f₂)` for the $2$-dimensional link plane `linkPlane P c₀ v`, together
with a small radial boundary circle trace `qOf` landing strictly inside the vertex star of `v`. -/
private theorem exists_vertexLink_trace (P : ConvexPolytope 3)
    {c₀ : Euc 3} (hc₀ : c₀ ∈ interior P.carrier) (v : P.Vertex) :
    ∃ (f₁ f₂ : Euc 3) (η₀ : ℝ) (qOf : {u : Euc 3 // u ∈ linkPlane P c₀ v ∧ ‖u‖ = 1} → Euc 3),
      0 < η₀ ∧
      Module.finrank ℝ (linkPlane P c₀ v) = 2 ∧
      f₁ ∈ linkPlane P c₀ v ∧ f₂ ∈ linkPlane P c₀ v ∧
      ‖f₁‖ = 1 ∧ ‖f₂‖ = 1 ∧ ⟪f₁, f₂⟫ = 0 ∧
      (∀ u ∈ linkPlane P c₀ v, u = ⟪f₁, u⟫ • f₁ + ⟪f₂, u⟫ • f₂) ∧
      (∀ w : ↥(P.oneSkeleton.neighborFinset v), unitLinkDir P c₀ v w.1 ∈ linkPlane P c₀ v) ∧
      Continuous qOf ∧
      (∀ u, ∃ F ∈ P.facets.filter (fun F : P.Facet ↦ v ∈ F.vertices), qOf u ∈ F.carrier) ∧
      (∀ u, ∃ lam : ℝ, 0 < lam ∧
        qOf u - c₀ = lam • ((‖v.1 - c₀‖⁻¹ • (v.1 - c₀)) + η₀ • u.1)) ∧
      (∀ w : ↥(P.oneSkeleton.neighborFinset v),
        ∀ (hw : unitLinkDir P c₀ v w.1 ∈ linkPlane P c₀ v ∧ ‖unitLinkDir P c₀ v w.1‖ = 1),
        qOf ⟨unitLinkDir P c₀ v w.1, hw⟩ ∈ openSegment ℝ v.1 w.1.1) := by
  obtain ⟨hcard_Nv, hp_perp_all, hu_dir_props, _⟩ := unitLinkDir_props_and_inj P hc₀ v
  let u_dir : ↥(P.oneSkeleton.neighborFinset v) → Euc 3 := fun w ↦ unitLinkDir P c₀ v w.1
  have hv_ne_c : v.1 - c₀ ≠ 0 := by
    intro h0
    have hv_eq : v.1 = c₀ := sub_eq_zero.mp h0
    exact (P.vertex_mem_frontier (by decide) v).2 (hv_eq ▸ hc₀)
  have hv_pos : 0 < ‖v.1 - c₀‖ := norm_pos_iff.mpr hv_ne_c
  obtain ⟨v_hat, hv_hat_def⟩ : ∃ u : Euc 3, u = ‖v.1 - c₀‖⁻¹ • (v.1 - c₀) := ⟨_, rfl⟩
  have hv_hat_norm : ‖v_hat‖ = 1 := by
    rw [hv_hat_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
      inv_mul_cancel₀ hv_pos.ne']
  have hv_vhat_all : v.1 - c₀ = ‖v.1 - c₀‖ • v_hat := by
    rw [hv_hat_def, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
  let p_perp : ↥(P.oneSkeleton.neighborFinset v) → Euc 3 :=
    fun w ↦ (w.1.1 - c₀) - ⟪v_hat, w.1.1 - c₀⟫ • v_hat
  have hp_perp_ne : ∀ w : ↥(P.oneSkeleton.neighborFinset v), p_perp w ≠ 0 := fun w ↦ by
    have h := (hp_perp_all w).1
    rwa [← hv_hat_def] at h
  have hb_udir : ∀ w : ↥(P.oneSkeleton.neighborFinset v),
      ‖p_perp w‖ • u_dir w = p_perp w := fun w ↦ by
    have h := (hp_perp_all w).2
    rwa [← hv_hat_def] at h
  have hu_dir_vhat : ∀ w : ↥(P.oneSkeleton.neighborFinset v), ⟪v_hat, u_dir w⟫ = 0 := by
    intro w
    rw [hv_hat_def, real_inner_smul_left, (hu_dir_props w).2, mul_zero]
  have hHv_eq : linkPlane P c₀ v = (Submodule.span ℝ ({v_hat} : Set (Euc 3)))ᗮ := by
    dsimp [linkPlane]; rw [hv_hat_def]
  have hv_orth_H : ∀ z ∈ linkPlane P c₀ v, ⟪v_hat, z⟫ = 0 := fun z hz ↦ by
    rw [hHv_eq] at hz
    exact (real_inner_comm _ _).trans (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hz)
  have hv_hat_ne : v_hat ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hv_hat_norm; norm_num at hv_hat_norm
  have hfin_Hv : Module.finrank ℝ (linkPlane P c₀ v) = 2 := by
    rw [hHv_eq]
    have hs := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({v_hat} : Set (Euc 3)))
    have hE : Module.finrank ℝ (Euc 3) = 3 := finrank_euclideanSpace_fin
    rw [hE, finrank_span_singleton hv_hat_ne] at hs
    omega
  have hu_dir_Hv : ∀ w : ↥(P.oneSkeleton.neighborFinset v), u_dir w ∈ linkPlane P c₀ v := fun w ↦ by
    rw [hHv_eq, Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm]
    exact hu_dir_vhat w
  let onb_H : OrthonormalBasis (Fin 2) ℝ (linkPlane P c₀ v) :=
    (stdOrthonormalBasis ℝ (linkPlane P c₀ v)).reindex (Fintype.equivOfCardEq (by simp [hfin_Hv]))
  obtain ⟨f₁, hf₁_def⟩ : ∃ u : Euc 3, u = (onb_H 0).1 := ⟨_, rfl⟩
  obtain ⟨f₂, hf₂_def⟩ : ∃ u : Euc 3, u = (onb_H 1).1 := ⟨_, rfl⟩
  have hf₁_Hv : f₁ ∈ linkPlane P c₀ v := hf₁_def ▸ (onb_H 0).2
  have hf₂_Hv : f₂ ∈ linkPlane P c₀ v := hf₂_def ▸ (onb_H 1).2
  have hf₁_norm : ‖f₁‖ = 1 := hf₁_def ▸ onb_H.orthonormal.1 0
  have hf₂_norm : ‖f₂‖ = 1 := hf₂_def ▸ onb_H.orthonormal.1 1
  have hf₁₂_orth : ⟪f₁, f₂⟫ = 0 := by
    rw [hf₁_def, hf₂_def]; exact onb_H.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
  have hHv_decomp : ∀ u ∈ linkPlane P c₀ v, u = ⟪f₁, u⟫ • f₁ + ⟪f₂, u⟫ • f₂ := by
    intro u hu
    have hrepr := onb_H.sum_repr ⟨u, hu⟩
    rw [Fin.sum_univ_two, onb_H.repr_apply_apply, onb_H.repr_apply_apply] at hrepr
    have hval := (congrArg Subtype.val hrepr).symm
    change u = ⟪(onb_H 0).1, u⟫ • (onb_H 0).1 + ⟪(onb_H 1).1, u⟫ • (onb_H 1).1 at hval
    rwa [← hf₁_def, ← hf₂_def] at hval
  set F_v := P.facets.filter (fun F : P.Facet ↦ v ∈ F.vertices)
  set F_far := P.facets.filter (fun F : P.Facet ↦ v ∉ F.vertices)
  let K_far : Set (Euc 3) := ⋃ F ∈ F_far, F.carrier
  have hK_far_closed : IsClosed K_far := isClosed_biUnion_finset fun F _ ↦ F.isClosed
  have hv_not_far : v.1 ∉ K_far := by
    intro hmem
    obtain ⟨F, hF, hvF⟩ := Set.mem_iUnion₂.mp hmem
    exact (Finset.mem_filter.mp hF).2 ((F.mem_vertices_iff v).mpr hvF)
  let H_rad := radialBoundaryHomeomorph P hc₀ one_pos
  let sp_v : Metric.sphere c₀ 1 := ⟨c₀ + v_hat, by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, hv_hat_norm]⟩
  have hH_v : H_rad ⟨v.1, P.vertex_mem_frontier (by decide) v⟩ = sp_v := by
    apply Subtype.ext
    rw [coe_radialBoundaryHomeomorph_apply]
    dsimp [sp_v, radialProj]
    rw [hv_hat_def, one_div]
  have hHsymm_v : (H_rad.symm sp_v).1 = v.1 := by
    rw [← hH_v, H_rad.symm_apply_apply]
  obtain ⟨δ_rad, hδ_rad_pos, hball_far⟩ := Metric.isOpen_iff.mp
    ((continuous_subtype_val.comp H_rad.symm.continuous).isOpen_preimage K_farᶜ
      hK_far_closed.isOpen_compl)
    sp_v (by show (H_rad.symm sp_v).1 ∉ K_far; rw [hHsymm_v]; exact hv_not_far)
  have hNv_ne : (P.oneSkeleton.neighborFinset v).Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hcard_Nv)
  let η_min : ℝ := (Finset.univ : Finset ↥(P.oneSkeleton.neighborFinset v)).inf'
    (Finset.univ_nonempty_iff.mpr ⟨⟨hNv_ne.choose, hNv_ne.choose_spec⟩⟩)
    (fun w ↦ ‖p_perp w‖ / (2 * (|⟪v_hat, w.1.1 - c₀⟫| + ‖v.1 - c₀‖)))
  have hη_min_pos : 0 < η_min := by
    rw [Finset.lt_inf'_iff]
    intro w _
    exact div_pos (norm_pos_iff.mpr (hp_perp_ne w)) (by positivity)
  set η₀ : ℝ := min (η_min / 2) (δ_rad / 4)
  have hη₀_pos : 0 < η₀ := lt_min (half_pos hη_min_pos) (by positivity)
  have hnorm_vη : ∀ u ∈ linkPlane P c₀ v, ‖u‖ = 1 →
      ‖v_hat + η₀ • u‖ = Real.sqrt (1 + η₀ ^ 2) := by
    intro u hu hun
    rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, hv_hat_norm, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, hun, inner_smul_right, hv_orth_H u hu]
    congr 1; ring
  have hsqrt_pos : 0 < Real.sqrt (1 + η₀ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  let spOf : {u : Euc 3 // u ∈ linkPlane P c₀ v ∧ ‖u‖ = 1} → Metric.sphere c₀ 1 := fun u ↦
    ⟨c₀ + (Real.sqrt (1 + η₀ ^ 2))⁻¹ • (v_hat + η₀ • u.1), by
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hsqrt_pos), hnorm_vη u.1 u.2.1 u.2.2,
        inv_mul_cancel₀ hsqrt_pos.ne']⟩
  have hsp_sub : ∀ u : {u : Euc 3 // u ∈ linkPlane P c₀ v ∧ ‖u‖ = 1},
      (spOf u).1 - c₀ = (Real.sqrt (1 + η₀ ^ 2))⁻¹ • (v_hat + η₀ • u.1) := fun u ↦ by
    dsimp only [spOf]
    exact add_sub_cancel_left c₀ _
  let qOf : {u : Euc 3 // u ∈ linkPlane P c₀ v ∧ ‖u‖ = 1} → Euc 3 :=
    fun u ↦ (H_rad.symm (spOf u)).1
  have hqOf_cont : Continuous qOf := by
    have hsp_cont : Continuous spOf := Continuous.subtype_mk (by fun_prop) _
    exact continuous_subtype_val.comp (H_rad.symm.continuous.comp hsp_cont)
  have hspOf_ball : ∀ u : {u : Euc 3 // u ∈ linkPlane P c₀ v ∧ ‖u‖ = 1},
      spOf u ∈ Metric.ball sp_v δ_rad := by
    intro u
    rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
    dsimp [spOf, sp_v]
    have hdiff : (c₀ + (Real.sqrt (1 + η₀ ^ 2))⁻¹ • (v_hat + η₀ • u.1)) - (c₀ + v_hat) =
        ((Real.sqrt (1 + η₀ ^ 2))⁻¹ - 1) • v_hat +
          ((Real.sqrt (1 + η₀ ^ 2))⁻¹ * η₀) • u.1 := by module
    rw [hdiff]
    have htri := norm_add_le (((Real.sqrt (1 + η₀ ^ 2))⁻¹ - 1) • v_hat)
      (((Real.sqrt (1 + η₀ ^ 2))⁻¹ * η₀) • u.1)
    rw [norm_smul, norm_smul, hv_hat_norm, u.2.2, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs] at htri
    have hsqrt_gt1 : 1 ≤ Real.sqrt (1 + η₀ ^ 2) :=
      Real.le_sqrt_of_sq_le (by linarith [sq_nonneg η₀] : 1 ^ 2 ≤ 1 + η₀ ^ 2)
    have hinv_le1 : (Real.sqrt (1 + η₀ ^ 2))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt_gt1
    have hsqrt_le : Real.sqrt (1 + η₀ ^ 2) ≤ 1 + η₀ :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have h1m_inv : 1 - (Real.sqrt (1 + η₀ ^ 2))⁻¹ ≤ η₀ := by
      have h1 : 1 - (Real.sqrt (1 + η₀ ^ 2))⁻¹ =
          (Real.sqrt (1 + η₀ ^ 2) - 1) / Real.sqrt (1 + η₀ ^ 2) := by
        field_simp [hsqrt_pos.ne']
      rw [h1, div_le_iff₀ hsqrt_pos]
      nlinarith
    have h_abs1 : |(Real.sqrt (1 + η₀ ^ 2))⁻¹ - 1| ≤ η₀ := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hinv_le1)]
      exact h1m_inv
    have h_abs2 : |(Real.sqrt (1 + η₀ ^ 2))⁻¹ * η₀| ≤ η₀ := by
      rw [abs_of_pos (mul_pos (inv_pos.mpr hsqrt_pos) hη₀_pos)]
      nlinarith
    have hη_le : η₀ ≤ δ_rad / 4 := min_le_right _ _
    linarith
  have hqOf_mem_Fv : ∀ u : {u : Euc 3 // u ∈ linkPlane P c₀ v ∧ ‖u‖ = 1},
      ∃ F ∈ F_v, qOf u ∈ F.carrier := by
    intro u
    have hnot_far : qOf u ∉ K_far := hball_far (hspOf_ball u)
    have hfr : qOf u ∈ frontier P.carrier := (H_rad.symm (spOf u)).2
    rw [P.frontier_eq_biUnion_facets] at hfr
    obtain ⟨F, hF, hqF⟩ := Set.mem_iUnion₂.mp hfr
    by_cases hvF : v ∈ F.vertices
    · exact ⟨F, Finset.mem_filter.mpr ⟨hF, hvF⟩, hqF⟩
    · exfalso
      exact hnot_far (Set.mem_iUnion₂.mpr ⟨F, Finset.mem_filter.mpr ⟨hF, hvF⟩, hqF⟩)
  have hqOf_ray : ∀ u : {u : Euc 3 // u ∈ linkPlane P c₀ v ∧ ‖u‖ = 1},
      ∃ lam : ℝ, 0 < lam ∧ qOf u - c₀ = lam • ((‖v.1 - c₀‖⁻¹ • (v.1 - c₀)) + η₀ • u.1) := by
    intro u
    have hsymm := coe_radialBoundaryHomeomorph_symm_apply P hc₀ one_pos (spOf u)
    set g_u := gauge (polytopeGaugeSet P c₀) ((spOf u).1 - c₀)
    have hgu_pos : 0 < g_u := by
      have hne : (spOf u).1 - c₀ ≠ 0 := by
        intro h0
        have h1 : ‖(spOf u).1 - c₀‖ = 1 := by
          simpa [dist_eq_norm] using Metric.mem_sphere.mp (spOf u).2
        rw [h0, norm_zero] at h1; exact zero_ne_one h1
      exact gauge_polytopeGaugeSet_pos P hc₀ hne
    refine ⟨g_u⁻¹ * (Real.sqrt (1 + η₀ ^ 2))⁻¹,
      mul_pos (inv_pos.mpr hgu_pos) (inv_pos.mpr hsqrt_pos), ?_⟩
    dsimp only [qOf]
    rw [hsymm, radialBoundaryInv, add_sub_cancel_left]
    change g_u⁻¹ • ((spOf u).1 - c₀) = _
    rw [hsp_sub u, smul_smul, ← hv_hat_def]
  have hqOf_vertex_openSeg : ∀ w : ↥(P.oneSkeleton.neighborFinset v),
      ∀ (hw : u_dir w ∈ linkPlane P c₀ v ∧ ‖u_dir w‖ = 1),
      qOf ⟨u_dir w, hw⟩ ∈ openSegment ℝ v.1 w.1.1 := by
    intro w hw
    have hadj_vw : P.oneSkeleton.Adj v w.1 := (P.oneSkeleton.mem_neighborFinset v w.1).mp w.2
    set b_w := ‖p_perp w‖
    have hbw_pos : 0 < b_w := norm_pos_iff.mpr (hp_perp_ne w)
    set a_w := ⟪v_hat, w.1.1 - c₀⟫
    have hη_lt : η₀ < b_w / (2 * (|a_w| + ‖v.1 - c₀‖)) := by
      have h1 : η₀ ≤ η_min / 2 := min_le_left _ _
      have h2 : η_min ≤ b_w / (2 * (|a_w| + ‖v.1 - c₀‖)) :=
        Finset.inf'_le _ (Finset.mem_univ w)
      linarith
    let den_w := b_w + η₀ * (‖v.1 - c₀‖ - a_w)
    have hden_gt : η₀ * ‖v.1 - c₀‖ < den_w := by
      dsimp [den_w]
      have h1 : η₀ * |a_w| < (b_w / (2 * (|a_w| + ‖v.1 - c₀‖))) * (|a_w| + ‖v.1 - c₀‖) :=
        mul_lt_mul'' hη_lt (by linarith) hη₀_pos.le (abs_nonneg _)
      have h2 : (b_w / (2 * (|a_w| + ‖v.1 - c₀‖))) * (|a_w| + ‖v.1 - c₀‖) = b_w / 2 := by
        field_simp [(show 0 < |a_w| + ‖v.1 - c₀‖ by positivity).ne']
      have hηa : η₀ * a_w ≤ η₀ * |a_w| := mul_le_mul_of_nonneg_left (le_abs_self a_w) hη₀_pos.le
      linarith [hbw_pos]
    have hden_pos : 0 < den_w := (mul_pos hη₀_pos hv_pos).trans hden_gt
    let t_w := (η₀ * ‖v.1 - c₀‖) / den_w
    have htw_pos : 0 < t_w := div_pos (mul_pos hη₀_pos hv_pos) hden_pos
    have htw_lt1 : t_w < 1 := (div_lt_one hden_pos).mpr hden_gt
    let q_seg : Euc 3 := (1 - t_w) • v.1 + t_w • w.1.1
    have hq_seg_open : q_seg ∈ openSegment ℝ v.1 w.1.1 :=
      ⟨1 - t_w, t_w, sub_pos.mpr htw_lt1, htw_pos, by ring, rfl⟩
    have hq_seg_fr : q_seg ∈ frontier P.carrier :=
      P.edge_subset_frontier (by decide) hadj_vw
        (openSegment_subset_segment ℝ v.1 w.1.1 hq_seg_open)
    have hw_decomp : w.1.1 - c₀ = a_w • v_hat + b_w • u_dir w := by
      rw [hb_udir w]; dsimp [p_perp, a_w]; abel
    let lam_w := (b_w * ‖v.1 - c₀‖) / den_w
    have hlam_pos : 0 < lam_w := div_pos (mul_pos hbw_pos hv_pos) hden_pos
    have hq_ray : q_seg - c₀ = lam_w • (v_hat + η₀ • u_dir w) := by
      have hrew : q_seg - c₀ = (1 - t_w) • (v.1 - c₀) + t_w • (w.1.1 - c₀) := by
        dsimp [q_seg]; module
      rw [hrew, hv_vhat_all, hw_decomp]
      have hcomb : (1 - t_w) • (‖v.1 - c₀‖ • v_hat) + t_w • (a_w • v_hat + b_w • u_dir w) =
          ((1 - t_w) * ‖v.1 - c₀‖ + t_w * a_w) • v_hat + (t_w * b_w) • u_dir w := by module
      have hc_v : (1 - t_w) * ‖v.1 - c₀‖ + t_w * a_w = lam_w := by
        apply mul_right_cancel₀ hden_pos.ne'
        calc ((1 - t_w) * ‖v.1 - c₀‖ + t_w * a_w) * den_w
            = ‖v.1 - c₀‖ * den_w - (t_w * den_w) * (‖v.1 - c₀‖ - a_w) := by ring
          _ = ‖v.1 - c₀‖ * den_w - (η₀ * ‖v.1 - c₀‖) * (‖v.1 - c₀‖ - a_w) := by
              dsimp only [t_w]; rw [div_mul_cancel₀ _ hden_pos.ne']
          _ = b_w * ‖v.1 - c₀‖ := by dsimp only [den_w]; ring
          _ = lam_w * den_w := by dsimp only [lam_w]; exact (div_mul_cancel₀ _ hden_pos.ne').symm
      have hc_u : t_w * b_w = lam_w * η₀ := by
        apply mul_right_cancel₀ hden_pos.ne'
        calc (t_w * b_w) * den_w = (t_w * den_w) * b_w := by ring
          _ = (η₀ * ‖v.1 - c₀‖) * b_w := by dsimp only [t_w]; rw [div_mul_cancel₀ _ hden_pos.ne']
          _ = (b_w * ‖v.1 - c₀‖) * η₀ := by ring
          _ = (lam_w * den_w) * η₀ := by
              dsimp only [lam_w]; rw [div_mul_cancel₀ _ hden_pos.ne']
          _ = (lam_w * η₀) * den_w := by ring
      rw [hcomb, hc_v, hc_u, smul_add, smul_smul]
    have hH_eq : H_rad ⟨q_seg, hq_seg_fr⟩ = spOf ⟨u_dir w, hw⟩ := by
      apply Subtype.ext
      rw [coe_radialBoundaryHomeomorph_apply]
      dsimp only [radialProj, spOf]
      rw [hq_ray, norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos,
        hnorm_vη (u_dir w) hw.1 hw.2, smul_smul]
      congr 2
      have hc : 1 / (lam_w * Real.sqrt (1 + η₀ ^ 2)) * lam_w = (Real.sqrt (1 + η₀ ^ 2))⁻¹ := by
        field_simp [hlam_pos.ne', hsqrt_pos.ne']
      rw [hc]
    have hq_eq : qOf ⟨u_dir w, hw⟩ = q_seg := by
      dsimp [qOf]
      rw [← hH_eq, H_rad.symm_apply_apply]
    rwa [hq_eq]
  exact ⟨f₁, f₂, η₀, qOf, hη₀_pos, hfin_Hv, hf₁_Hv, hf₂_Hv, hf₁_norm, hf₂_norm, hf₁₂_orth,
    hHv_decomp, hu_dir_Hv, hqOf_cont, hqOf_mem_Fv, hqOf_ray, hqOf_vertex_openSeg⟩

/-- Small spherical circle radial trace around `v` on `frontier P.carrier`, landing inside the
vertex star `F_v = {F ∈ P.facets | v ∈ F.vertices}` and decomposing into positive conical sectors
along `(vertexLinkGraph P v)`. -/
private theorem exists_vertexLink_radialCircle (P : ConvexPolytope 3)
    (hSimp : IsSimplicialPolytope P) {c₀ : Euc 3} (hc₀ : c₀ ∈ interior P.carrier)
    (v : P.Vertex) :
    ∃ (f₁ f₂ : Euc 3) (qOf : {u : Euc 3 // u ∈ linkPlane P c₀ v ∧ ‖u‖ = 1} → Euc 3),
      Module.finrank ℝ (linkPlane P c₀ v) = 2 ∧
      f₁ ∈ linkPlane P c₀ v ∧ f₂ ∈ linkPlane P c₀ v ∧
      ‖f₁‖ = 1 ∧ ‖f₂‖ = 1 ∧ ⟪f₁, f₂⟫ = 0 ∧
      (∀ u ∈ linkPlane P c₀ v, u = ⟪f₁, u⟫ • f₁ + ⟪f₂, u⟫ • f₂) ∧
      (∀ w : ↥(P.oneSkeleton.neighborFinset v), unitLinkDir P c₀ v w.1 ∈ linkPlane P c₀ v) ∧
      Continuous qOf ∧
      (∀ u, ∃ F ∈ P.facets.filter (fun F : P.Facet ↦ v ∈ F.vertices), qOf u ∈ F.carrier) ∧
      (∀ w : ↥(P.oneSkeleton.neighborFinset v),
        ∀ (hw : unitLinkDir P c₀ v w.1 ∈ linkPlane P c₀ v ∧ ‖unitLinkDir P c₀ v w.1‖ = 1),
        qOf ⟨unitLinkDir P c₀ v w.1, hw⟩ ∈ openSegment ℝ v.1 w.1.1) ∧
      (∀ F ∈ P.facets.filter (fun F : P.Facet ↦ v ∈ F.vertices),
        ∃ x y : ↥(P.oneSkeleton.neighborFinset v),
          (vertexLinkGraph P v).Adj x y ∧ F.vertices = {v, x.1, y.1}) ∧
      (∀ u (F : P.Facet) (x y : ↥(P.oneSkeleton.neighborFinset v)),
        F ∈ P.facets.filter (fun F : P.Facet ↦ v ∈ F.vertices) →
        F.vertices = {v, x.1, y.1} → qOf u ∈ F.carrier →
        (∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
          u.1 = c₁ • unitLinkDir P c₀ v x.1 + c₂ • unitLinkDir P c₀ v y.1) ∧
        unitLinkDir P c₀ v x.1 + unitLinkDir P c₀ v y.1 ≠ 0) ∧
      (∀ u (a : ↥(P.oneSkeleton.neighborFinset v)) (F₁ F₂ : P.Facet),
        F₁ ∈ P.facets.filter (fun F : P.Facet ↦ v ∈ F.vertices) →
        F₂ ∈ P.facets.filter (fun F : P.Facet ↦ v ∈ F.vertices) →
        u.1 ≠ unitLinkDir P c₀ v a.1 → qOf u ∈ F₁.carrier → qOf u ∈ F₂.carrier →
        ∃ w : ↥(P.oneSkeleton.neighborFinset v),
          w ≠ a ∧ w.1 ∈ F₁.vertices ∧ w.1 ∈ F₂.vertices) := by
  obtain ⟨_, hp_perp_all, hu_dir_props, _⟩ := unitLinkDir_props_and_inj P hc₀ v
  obtain ⟨f₁, f₂, η₀, qOf, hη₀_pos, hfin_Hv, hf₁_Hv, hf₂_Hv, hf₁_norm, hf₂_norm, hf₁₂_orth,
      hHv_decomp, hu_dir_Hv, hqOf_cont, hqOf_mem_Fv, hqOf_ray_raw, hqOf_vertex_openSeg⟩ :=
    exists_vertexLink_trace P hc₀ v
  let u_dir : ↥(P.oneSkeleton.neighborFinset v) → Euc 3 := fun w ↦ unitLinkDir P c₀ v w.1
  have hv_ne_c : v.1 - c₀ ≠ 0 := by
    intro h0
    have hv_eq : v.1 = c₀ := sub_eq_zero.mp h0
    exact (P.vertex_mem_frontier (by decide) v).2 (hv_eq ▸ hc₀)
  have hv_pos : 0 < ‖v.1 - c₀‖ := norm_pos_iff.mpr hv_ne_c
  obtain ⟨v_hat, hv_hat_def⟩ : ∃ u : Euc 3, u = ‖v.1 - c₀‖⁻¹ • (v.1 - c₀) := ⟨_, rfl⟩
  have hv_hat_norm : ‖v_hat‖ = 1 := by
    rw [hv_hat_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
      inv_mul_cancel₀ hv_pos.ne']
  have hv_vhat_all : v.1 - c₀ = ‖v.1 - c₀‖ • v_hat := by
    rw [hv_hat_def, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
  let p_perp : ↥(P.oneSkeleton.neighborFinset v) → Euc 3 :=
    fun w ↦ (w.1.1 - c₀) - ⟪v_hat, w.1.1 - c₀⟫ • v_hat
  have hp_perp_ne : ∀ w : ↥(P.oneSkeleton.neighborFinset v), p_perp w ≠ 0 := fun w ↦ by
    have h := (hp_perp_all w).1
    rwa [← hv_hat_def] at h
  have hb_udir : ∀ w : ↥(P.oneSkeleton.neighborFinset v),
      ‖p_perp w‖ • u_dir w = p_perp w := fun w ↦ by
    have h := (hp_perp_all w).2
    rwa [← hv_hat_def] at h
  have hu_dir_vhat : ∀ w : ↥(P.oneSkeleton.neighborFinset v), ⟪v_hat, u_dir w⟫ = 0 := by
    intro w
    rw [hv_hat_def, real_inner_smul_left, (hu_dir_props w).2, mul_zero]
  have hv_orth_H : ∀ z ∈ linkPlane P c₀ v, ⟪v_hat, z⟫ = 0 := fun z hz ↦ by
    have hHv_eq : linkPlane P c₀ v = (Submodule.span ℝ ({v_hat} : Set (Euc 3)))ᗮ := by
      dsimp [linkPlane]; rw [hv_hat_def]
    rw [hHv_eq] at hz
    exact (real_inner_comm _ _).trans (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hz)
  have hqOf_ray : ∀ u : {u : Euc 3 // u ∈ linkPlane P c₀ v ∧ ‖u‖ = 1},
      ∃ lam : ℝ, 0 < lam ∧ qOf u - c₀ = lam • (v_hat + η₀ • u.1) := fun u ↦ by
    obtain ⟨lam, hlam, hray⟩ := hqOf_ray_raw u
    exact ⟨lam, hlam, hv_hat_def ▸ hray⟩
  set F_v := P.facets.filter (fun F : P.Facet ↦ v ∈ F.vertices)
  have hFv_pair : ∀ F ∈ F_v, ∃ x y : ↥(P.oneSkeleton.neighborFinset v),
      (vertexLinkGraph P v).Adj x y ∧ F.vertices = {v, x.1, y.1} := by
    intro F hF
    have hF_mem : F ∈ P.facets := (Finset.mem_filter.mp hF).1
    have hvF : v ∈ F.vertices := (Finset.mem_filter.mp hF).2
    have hcard2 : (F.vertices.erase v).card = 2 := by
      rw [Finset.card_erase_of_mem hvF, hSimp.facet_card_eq F]
    obtain ⟨x₀, y₀, hxy_ne, herase_eq⟩ := Finset.card_eq_two.mp hcard2
    have hx₀_er : x₀ ∈ F.vertices.erase v := by rw [herase_eq]; simp
    have hy₀_er : y₀ ∈ F.vertices.erase v := by rw [herase_eq]; simp
    have hx₀_F : x₀ ∈ F.vertices := Finset.erase_subset v F.vertices hx₀_er
    have hy₀_F : y₀ ∈ F.vertices := Finset.erase_subset v F.vertices hy₀_er
    have hx₀_ne_v : x₀ ≠ v := (Finset.mem_erase.mp hx₀_er).1
    have hy₀_ne_v : y₀ ≠ v := (Finset.mem_erase.mp hy₀_er).1
    have hx₀_Nv : x₀ ∈ P.oneSkeleton.neighborFinset v :=
      (P.oneSkeleton.mem_neighborFinset v x₀).mpr (hSimp.adj_of_mem_facet hvF hx₀_F hx₀_ne_v.symm)
    have hy₀_Nv : y₀ ∈ P.oneSkeleton.neighborFinset v :=
      (P.oneSkeleton.mem_neighborFinset v y₀).mpr (hSimp.adj_of_mem_facet hvF hy₀_F hy₀_ne_v.symm)
    refine ⟨⟨x₀, hx₀_Nv⟩, ⟨y₀, hy₀_Nv⟩,
      ⟨fun h ↦ hxy_ne (congrArg Subtype.val h), ⟨F, hF_mem, hvF, hx₀_F, hy₀_F⟩⟩, ?_⟩
    rw [← Finset.insert_erase hvF, herase_eq]
  have hqOf_cone : ∀ (u : {u : Euc 3 // u ∈ linkPlane P c₀ v ∧ ‖u‖ = 1}) (F : P.Facet)
      (x y : ↥(P.oneSkeleton.neighborFinset v)),
      F ∈ F_v → F.vertices = {v, x.1, y.1} → qOf u ∈ F.carrier →
      (∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ u.1 = c₁ • u_dir x + c₂ • u_dir y) ∧
      u_dir x + u_dir y ≠ 0 := by
    intro u F x y _ hFverts hqF
    have hnon_anti : u_dir x + u_dir y ≠ 0 := by
      intro hanti
      have huy : u_dir y = -u_dir x := eq_neg_of_add_eq_zero_right hanti
      obtain ⟨n_F, h_F, _, hh_pos, hFeq, _⟩ := F.exists_unit_normal hc₀
      have hv_in : v.1 ∈ F.carrier := (F.mem_vertices_iff v).mp (by rw [hFverts]; simp)
      have hx_in : x.1.1 ∈ F.carrier := (F.mem_vertices_iff x.1).mp (by rw [hFverts]; simp)
      have hy_in : y.1.1 ∈ F.carrier := (F.mem_vertices_iff y.1).mp (by rw [hFverts]; simp)
      have hn_vhat : ⟪n_F, v_hat⟫ = h_F * ‖v.1 - c₀‖⁻¹ := by
        rw [hv_hat_def, inner_smul_right, hFeq v.1 hv_in, mul_comm]
      have hx_dec : x.1.1 - c₀ = ⟪v_hat, x.1.1 - c₀⟫ • v_hat + ‖p_perp x‖ • u_dir x := by
        rw [hb_udir x]; dsimp [p_perp]; abel
      have hy_dec : y.1.1 - c₀ = ⟪v_hat, y.1.1 - c₀⟫ • v_hat - ‖p_perp y‖ • u_dir x := by
        have hp' : ‖p_perp y‖ • u_dir x = -p_perp y := by
          calc ‖p_perp y‖ • u_dir x = -(‖p_perp y‖ • (-u_dir x)) := by rw [smul_neg, neg_neg]
            _ = -(‖p_perp y‖ • u_dir y) := by rw [huy]
            _ = -p_perp y := by rw [hb_udir y]
        rw [hp']
        dsimp [p_perp]; abel
      have hbx_pos : 0 < ‖p_perp x‖ := norm_pos_iff.mpr (hp_perp_ne x)
      have hby_pos : 0 < ‖p_perp y‖ := norm_pos_iff.mpr (hp_perp_ne y)
      have hin_x := hFeq x.1.1 hx_in
      have hin_y := hFeq y.1.1 hy_in
      rw [hx_dec, inner_add_right, inner_smul_right, inner_smul_right, hn_vhat] at hin_x
      rw [hy_dec, inner_sub_right, inner_smul_right, inner_smul_right, hn_vhat] at hin_y
      have hsum_b_pos : 0 < ‖p_perp x‖ + ‖p_perp y‖ := add_pos hbx_pos hby_pos
      have hcomb_h : (‖p_perp y‖ * ⟪v_hat, x.1.1 - c₀⟫ + ‖p_perp x‖ * ⟪v_hat, y.1.1 - c₀⟫) *
          (h_F * ‖v.1 - c₀‖⁻¹) = (‖p_perp y‖ + ‖p_perp x‖) * h_F := by nlinarith
      have hcomb_a : ‖p_perp y‖ * ⟪v_hat, x.1.1 - c₀⟫ + ‖p_perp x‖ * ⟪v_hat, y.1.1 - c₀⟫ =
          (‖p_perp y‖ + ‖p_perp x‖) * ‖v.1 - c₀‖ := by
        have hh_ne : h_F ≠ 0 := hh_pos.ne'
        have h1 : (‖p_perp y‖ * ⟪v_hat, x.1.1 - c₀⟫ + ‖p_perp x‖ * ⟪v_hat, y.1.1 - c₀⟫) *
            ‖v.1 - c₀‖⁻¹ = ‖p_perp y‖ + ‖p_perp x‖ :=
          mul_right_cancel₀ hh_ne (by linarith)
        calc ‖p_perp y‖ * ⟪v_hat, x.1.1 - c₀⟫ + ‖p_perp x‖ * ⟪v_hat, y.1.1 - c₀⟫
            = ((‖p_perp y‖ * ⟪v_hat, x.1.1 - c₀⟫ + ‖p_perp x‖ * ⟪v_hat, y.1.1 - c₀⟫) *
                ‖v.1 - c₀‖⁻¹) * ‖v.1 - c₀‖ := by field_simp [hv_pos.ne']
          _ = (‖p_perp y‖ + ‖p_perp x‖) * ‖v.1 - c₀‖ := by rw [h1]
      have hv_open : v.1 ∈ openSegment ℝ x.1.1 y.1.1 := by
        refine ⟨‖p_perp y‖ / (‖p_perp x‖ + ‖p_perp y‖),
          ‖p_perp x‖ / (‖p_perp x‖ + ‖p_perp y‖),
          div_pos hby_pos hsum_b_pos, div_pos hbx_pos hsum_b_pos,
          by rw [← add_div, add_comm, div_self hsum_b_pos.ne'], ?_⟩
        have hsub_eq : (‖p_perp y‖ / (‖p_perp x‖ + ‖p_perp y‖)) • (x.1.1 - c₀) +
            (‖p_perp x‖ / (‖p_perp x‖ + ‖p_perp y‖)) • (y.1.1 - c₀) = v.1 - c₀ := by
          rw [hx_dec, hy_dec, hv_vhat_all]
          have hvec : (‖p_perp y‖ / (‖p_perp x‖ + ‖p_perp y‖)) •
              (⟪v_hat, x.1.1 - c₀⟫ • v_hat + ‖p_perp x‖ • u_dir x) +
              (‖p_perp x‖ / (‖p_perp x‖ + ‖p_perp y‖)) •
              (⟪v_hat, y.1.1 - c₀⟫ • v_hat - ‖p_perp y‖ • u_dir x) =
              ((‖p_perp y‖ * ⟪v_hat, x.1.1 - c₀⟫ + ‖p_perp x‖ * ⟪v_hat, y.1.1 - c₀⟫) /
                (‖p_perp x‖ + ‖p_perp y‖)) • v_hat := by module
          rw [hvec, hcomb_a]
          congr 1
          rw [add_comm ‖p_perp y‖, mul_div_cancel_left₀ _ hsum_b_pos.ne']
        calc (‖p_perp y‖ / (‖p_perp x‖ + ‖p_perp y‖)) • x.1.1 +
              (‖p_perp x‖ / (‖p_perp x‖ + ‖p_perp y‖)) • y.1.1
            = ((‖p_perp y‖ / (‖p_perp x‖ + ‖p_perp y‖) +
                ‖p_perp x‖ / (‖p_perp x‖ + ‖p_perp y‖)) • c₀) +
                ((‖p_perp y‖ / (‖p_perp x‖ + ‖p_perp y‖)) • (x.1.1 - c₀) +
                  (‖p_perp x‖ / (‖p_perp x‖ + ‖p_perp y‖)) • (y.1.1 - c₀)) := by module
          _ = c₀ + (v.1 - c₀) := by
              rw [← add_div, add_comm ‖p_perp y‖, div_self hsum_b_pos.ne', one_smul, hsub_eq]
          _ = v.1 := add_sub_cancel _ _
      have hx_eq_v := v.2.2 x.1.2.1 y.1.2.1 hv_open
      have hadj_vx : P.oneSkeleton.Adj v x.1 := (P.oneSkeleton.mem_neighborFinset v x.1).mp x.2
      exact hadj_vx.ne (Subtype.ext hx_eq_v.symm)
    refine ⟨?_, hnon_anti⟩
    have hcar_eq : F.carrier = convexHull ℝ ({v.1, x.1.1, y.1.1} : Set (Euc 3)) := by
      rw [F.carrier_eq_convexHull_vertices, hFverts]
      simp
    rw [hcar_eq, convexHull_eq] at hqF
    obtain ⟨ι, s_f, wt, pt, hwt0, hwt1, hpt_mem, hq_cm⟩ := hqF
    rw [Finset.centerMass_eq_of_sum_1 _ _ hwt1] at hq_cm
    obtain ⟨lam, hlam_pos, hq_ray⟩ := hqOf_ray u
    let π_H : Euc 3 →ₗ[ℝ] Euc 3 :=
      LinearMap.id - (InnerProductSpace.toDual ℝ (Euc 3) v_hat).toLinearMap.smulRight v_hat
    have hπ_apply : ∀ z : Euc 3, π_H z = z - ⟪v_hat, z⟫ • v_hat := fun _ ↦ rfl
    have hπ_v : π_H (v.1 - c₀) = 0 := by
      rw [hπ_apply, hv_vhat_all, inner_smul_right, real_inner_self_eq_norm_sq, hv_hat_norm]
      simp
    have hπ_w : ∀ w : ↥(P.oneSkeleton.neighborFinset v),
        π_H (w.1.1 - c₀) = ‖p_perp w‖ • u_dir w := fun w ↦ by
      rw [hπ_apply, hb_udir w]
    have hπ_lhs : π_H (qOf u - c₀) = (lam * η₀) • u.1 := by
      rw [hq_ray, map_smul, map_add, map_smul, hπ_apply v_hat, hπ_apply u.1,
        real_inner_self_eq_norm_sq, hv_hat_norm, hv_orth_H u.1 u.2.1]
      simp [smul_smul]
    have hq_sub_sum : qOf u - c₀ = ∑ i ∈ s_f, wt i • (pt i - c₀) := by
      rw [← hq_cm]
      calc (∑ i ∈ s_f, wt i • pt i) - c₀
          = (∑ i ∈ s_f, wt i • pt i) - (∑ i ∈ s_f, wt i) • c₀ := by rw [hwt1, one_smul]
        _ = ∑ i ∈ s_f, wt i • (pt i - c₀) := by
            rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
    have hπ_rhs := congrArg π_H hq_sub_sum
    rw [hπ_lhs, map_sum] at hπ_rhs
    let α_i : ι → ℝ := fun i ↦ if pt i = x.1.1 then wt i * ‖p_perp x‖ else 0
    let β_i : ι → ℝ := fun i ↦
      if pt i = x.1.1 then 0 else if pt i = y.1.1 then wt i * ‖p_perp y‖ else 0
    have hterm_eq : ∀ i ∈ s_f, π_H (wt i • (pt i - c₀)) =
        α_i i • u_dir x + β_i i • u_dir y := by
      intro i hi
      rw [map_smul]
      rcases hpt_mem i hi with hpv | hpx | hpy
      · rw [Set.mem_singleton_iff.mp hpv, hπ_v, smul_zero]
        have h1 : v.1 ≠ x.1.1 := fun h ↦
          ((P.oneSkeleton.mem_neighborFinset v x.1).mp x.2).ne (Subtype.ext h)
        have h2 : v.1 ≠ y.1.1 := fun h ↦
          ((P.oneSkeleton.mem_neighborFinset v y.1).mp y.2).ne (Subtype.ext h)
        dsimp [α_i, β_i]
        rw [Set.mem_singleton_iff.mp hpv]
        simp [h1, h2]
      · have hp_eq : pt i = x.1.1 := Set.mem_singleton_iff.mp hpx
        dsimp [α_i, β_i]
        rw [hp_eq, hπ_w x]
        simp [smul_smul]
      · have hp_eq : pt i = y.1.1 := hpy
        dsimp [α_i, β_i]
        rw [hp_eq]
        by_cases hxy : y.1.1 = x.1.1
        · have hx_eq_y : y = x := Subtype.ext (Subtype.ext hxy)
          rw [hx_eq_y, hπ_w x]; simp [smul_smul]
        · rw [hπ_w y]; simp [hxy, smul_smul]
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_add_distrib, ← Finset.sum_smul,
      ← Finset.sum_smul] at hπ_rhs
    have hden_le : 0 < lam * η₀ := mul_pos hlam_pos hη₀_pos
    refine ⟨(lam * η₀)⁻¹ * ∑ i ∈ s_f, α_i i, (lam * η₀)⁻¹ * ∑ i ∈ s_f, β_i i,
      mul_nonneg (inv_nonneg.mpr hden_le.le)
        (Finset.sum_nonneg fun i hi ↦ by
          dsimp [α_i]
          split_ifs
          · exact mul_nonneg (hwt0 i hi) (norm_nonneg _)
          · exact le_rfl),
      mul_nonneg (inv_nonneg.mpr hden_le.le)
        (Finset.sum_nonneg fun i hi ↦ by
          dsimp [β_i]
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (hwt0 i hi) (norm_nonneg _)
          · exact le_rfl), ?_⟩
    have hmul := congrArg (fun q ↦ (lam * η₀)⁻¹ • q) hπ_rhs
    rw [smul_add, smul_smul, smul_smul, smul_smul, inv_mul_cancel₀ hden_le.ne', one_smul] at hmul
    exact hmul
  have hoverlap_shared_ne : ∀ (u : {u : Euc 3 // u ∈ linkPlane P c₀ v ∧ ‖u‖ = 1})
      (a : ↥(P.oneSkeleton.neighborFinset v)) (F₁ F₂ : P.Facet),
      F₁ ∈ F_v → F₂ ∈ F_v → u.1 ≠ u_dir a → qOf u ∈ F₁.carrier → qOf u ∈ F₂.carrier →
      ∃ w : ↥(P.oneSkeleton.neighborFinset v),
        w ≠ a ∧ w.1 ∈ F₁.vertices ∧ w.1 ∈ F₂.vertices := by
    intro u a F₁ F₂ hF₁ _ hu_ne_a hq₁ hq₂
    obtain ⟨ℓ₁, hℓ₁⟩ := F₁.isExposed F₁.nonempty
    obtain ⟨ℓ₂, hℓ₂⟩ := F₂.isExposed F₂.nonempty
    have hinter_exp : IsExposed ℝ P.carrier (F₁.carrier ∩ F₂.carrier) := by
      intro _
      refine ⟨ℓ₁ + ℓ₂, ?_⟩
      have hq1_m : qOf u ∈ {z ∈ P.carrier | ∀ y ∈ P.carrier, ℓ₁ y ≤ ℓ₁ z} := hℓ₁ ▸ hq₁
      have hq2_m : qOf u ∈ {z ∈ P.carrier | ∀ y ∈ P.carrier, ℓ₂ y ≤ ℓ₂ z} := hℓ₂ ▸ hq₂
      ext z
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, add_apply]
      constructor
      · rintro ⟨hz1, hz2⟩
        have hz1_m : z ∈ {x ∈ P.carrier | ∀ y ∈ P.carrier, ℓ₁ y ≤ ℓ₁ x} := hℓ₁ ▸ hz1
        have hz2_m : z ∈ {x ∈ P.carrier | ∀ y ∈ P.carrier, ℓ₂ y ≤ ℓ₂ x} := hℓ₂ ▸ hz2
        exact ⟨hz1_m.1, fun y hy ↦ add_le_add (hz1_m.2 y hy) (hz2_m.2 y hy)⟩
      · rintro ⟨hzP, hz_max⟩
        have hle1 := hq1_m.2 z hzP
        have hle2 := hq2_m.2 z hzP
        have hge_sum := hz_max (qOf u) hq1_m.1
        have heq1 : ℓ₁ z = ℓ₁ (qOf u) := by linarith
        have heq2 : ℓ₂ z = ℓ₂ (qOf u) := by linarith
        refine ⟨?_, ?_⟩
        · rw [hℓ₁]; exact ⟨hzP, fun y hy ↦ (hq1_m.2 y hy).trans_eq heq1.symm⟩
        · rw [hℓ₂]; exact ⟨hzP, fun y hy ↦ (hq2_m.2 y hy).trans_eq heq2.symm⟩
    have hconv_inter := P.exposed_eq_convexHull_vertices hinter_exp
    have hq_in_conv : qOf u ∈ convexHull ℝ (P.vertices ∩ (F₁.carrier ∩ F₂.carrier)) :=
      hconv_inter ▸ ⟨hq₁, hq₂⟩
    by_contra hno_w
    push Not at hno_w
    have hsub_va : P.vertices ∩ (F₁.carrier ∩ F₂.carrier) ⊆ ({v.1, a.1.1} : Set (Euc 3)) := by
      rintro z ⟨hzV, hz1, hz2⟩
      let wz : P.Vertex := ⟨z, hzV⟩
      by_cases hwv : wz = v
      · left; exact congrArg Subtype.val hwv
      · right
        have hw1 : wz ∈ F₁.vertices := (F₁.mem_vertices_iff wz).mpr hz1
        have hw2 : wz ∈ F₂.vertices := (F₂.mem_vertices_iff wz).mpr hz2
        have hv1 : v ∈ F₁.vertices := (Finset.mem_filter.mp hF₁).2
        have hw_Nv : wz ∈ P.oneSkeleton.neighborFinset v :=
          (P.oneSkeleton.mem_neighborFinset v wz).mpr
            (hSimp.adj_of_mem_facet hv1 hw1 (Ne.symm hwv))
        by_cases hwa : (⟨wz, hw_Nv⟩ : ↥(P.oneSkeleton.neighborFinset v)) = a
        · exact congrArg (fun q : ↥(P.oneSkeleton.neighborFinset v) ↦ q.1.1) hwa
        · exfalso; exact hno_w ⟨wz, hw_Nv⟩ hwa hw1 hw2
    have hq_seg : qOf u ∈ segment ℝ v.1 a.1.1 := by
      rw [← convexHull_pair]
      exact convexHull_mono hsub_va hq_in_conv
    obtain ⟨c_v, c_a, _, hca_nn, hcva, hq_comb⟩ := hq_seg
    obtain ⟨lam, hlam_pos, hq_ray⟩ := hqOf_ray u
    have hsub_va_eq : qOf u - c₀ = c_v • (v.1 - c₀) + c_a • (a.1.1 - c₀) := by
      rw [← hq_comb]
      calc (c_v • v.1 + c_a • a.1.1) - c₀
          = (c_v • v.1 + c_a • a.1.1) - (c_v + c_a) • c₀ := by rw [hcva, one_smul]
        _ = c_v • (v.1 - c₀) + c_a • (a.1.1 - c₀) := by module
    have hperp_lhs : (qOf u - c₀) - ⟪v_hat, qOf u - c₀⟫ • v_hat = (lam * η₀) • u.1 := by
      rw [hq_ray, inner_smul_right, inner_add_right, inner_smul_right,
        real_inner_self_eq_norm_sq, hv_hat_norm, hv_orth_H u.1 u.2.1]
      module
    have hperp_rhs : (qOf u - c₀) - ⟪v_hat, qOf u - c₀⟫ • v_hat =
        (c_a * ‖p_perp a‖) • u_dir a := by
      have ha_dec : a.1.1 - c₀ = ⟪v_hat, a.1.1 - c₀⟫ • v_hat + ‖p_perp a‖ • u_dir a := by
        rw [hb_udir a]; dsimp [p_perp]; abel
      rw [hsub_va_eq, hv_vhat_all, ha_dec]
      simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
        hv_hat_norm, hu_dir_vhat a, one_pow, mul_one, mul_zero, add_zero]
      module
    have heq_u := hperp_lhs.symm.trans hperp_rhs
    have hnorm_eq := congrArg norm heq_u
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (mul_pos hlam_pos hη₀_pos), u.2.2, (hu_dir_props a).1, mul_one, mul_one,
      abs_of_nonneg (mul_nonneg hca_nn (norm_nonneg _))] at hnorm_eq
    rw [← hnorm_eq] at heq_u
    have hu_eq_a : u.1 = u_dir a := by
      have h := congrArg (fun q ↦ (lam * η₀)⁻¹ • q) heq_u
      have hd_ne : lam * η₀ ≠ 0 := (mul_pos hlam_pos hη₀_pos).ne'
      rw [smul_smul, smul_smul, inv_mul_cancel₀ hd_ne, one_smul, one_smul] at h
      exact h
    exact hu_ne_a hu_eq_a
  exact ⟨f₁, f₂, qOf, hfin_Hv, hf₁_Hv, hf₂_Hv, hf₁_norm, hf₂_norm, hf₁₂_orth, hHv_decomp,
    hu_dir_Hv, hqOf_cont, hqOf_mem_Fv, hqOf_vertex_openSeg, hFv_pair, hqOf_cone,
    hoverlap_shared_ne⟩

/-- Deleting any single neighbor `a` from `vertexLinkGraph P v` leaves a connected graph
(via connectedness of the punctured link circle `Ioo 0 (2 * Real.pi)`). -/
private theorem simplicial_vertexLink_del_connected (P : ConvexPolytope 3)
    (hSimp : IsSimplicialPolytope P) {c₀ : Euc 3} (hc₀ : c₀ ∈ interior P.carrier)
    (v : P.Vertex) (a : ↥(P.oneSkeleton.neighborFinset v)) :
    ((vertexLinkGraph P v).induce
      {w : ↥(P.oneSkeleton.neighborFinset v) | w ≠ a}).Connected := by
  let u_dir : ↥(P.oneSkeleton.neighborFinset v) → Euc 3 := fun w ↦ unitLinkDir P c₀ v w.1
  obtain ⟨hcard_Nv, _, hu_dir_props, hu_dir_inj⟩ := unitLinkDir_props_and_inj P hc₀ v
  obtain ⟨f₁, f₂, qOf, _, hf₁_Hv, hf₂_Hv, hf₁_norm, hf₂_norm, hf₁₂_orth, hHv_decomp,
      hu_dir_Hv, hqOf_cont, hqOf_mem_Fv, hqOf_vertex_openSeg, _, _, hoverlap_shared_ne⟩ :=
    exists_vertexLink_radialCircle P hSimp hc₀ v
  set F_v := P.facets.filter (fun F : P.Facet ↦ v ∈ F.vertices)
  have hf₂₁_orth : ⟪f₂, f₁⟫ = 0 := (real_inner_comm f₁ f₂).trans hf₁₂_orth
  have hex_ne_a : ∃ w₀ : ↥(P.oneSkeleton.neighborFinset v), w₀ ≠ a := by
    have hcard_er : 2 ≤ ((P.oneSkeleton.neighborFinset v).erase a.1).card := by
      rw [Finset.card_erase_of_mem a.2]; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp
      (by omega : 0 < ((P.oneSkeleton.neighborFinset v).erase a.1).card)
    exact ⟨⟨z, Finset.erase_subset _ _ hz⟩,
      fun h ↦ (Finset.mem_erase.mp hz).1 (congrArg Subtype.val h)⟩
  obtain ⟨w₀, hw₀_ne⟩ := hex_ne_a
  let G_a := (vertexLinkGraph P v).induce {w : ↥(P.oneSkeleton.neighborFinset v) | w ≠ a}
  refine { preconnected := fun x_s y_s ↦ ?_, nonempty := ⟨⟨w₀, hw₀_ne⟩⟩ }
  by_contra hnot_reach
  let u_a := u_dir a
  let u_a_perp : Euc 3 := (-⟪f₂, u_a⟫) • f₁ + ⟪f₁, u_a⟫ • f₂
  have hua_p_Hv : u_a_perp ∈ linkPlane P c₀ v :=
    (linkPlane P c₀ v).add_mem ((linkPlane P c₀ v).smul_mem _ hf₁_Hv)
      ((linkPlane P c₀ v).smul_mem _ hf₂_Hv)
  have hua_sq : 1 = ⟪f₁, u_a⟫ ^ 2 + ⟪f₂, u_a⟫ ^ 2 := by
    have h1 : ‖u_a‖ ^ 2 = 1 := by rw [(hu_dir_props a).1, one_pow]
    conv_lhs => rw [← h1, hHv_decomp u_a (hu_dir_Hv a)]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, hf₁_norm, hf₂_norm,
      real_inner_smul_left, inner_smul_right, hf₁₂_orth]
    ring
  have hua_p_norm : ‖u_a_perp‖ = 1 := by
    have hsq : ‖u_a_perp‖ ^ 2 = 1 := by
      dsimp [u_a_perp]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, hf₁_norm, hf₂_norm,
        real_inner_smul_left, inner_smul_right, hf₁₂_orth]
      linarith
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg u_a_perp])
  have hua_orth : ⟪u_a, u_a_perp⟫ = 0 := by
    conv_lhs => rw [hHv_decomp u_a (hu_dir_Hv a)]
    dsimp only [u_a_perp]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hf₁_norm, hf₂_norm, hf₁₂_orth, hf₂₁_orth]
    ring
  let ψ : ℝ → {u : Euc 3 // u ∈ linkPlane P c₀ v ∧ ‖u‖ = 1} := fun t ↦
    ⟨Real.cos t • u_a + Real.sin t • u_a_perp,
      (linkPlane P c₀ v).add_mem ((linkPlane P c₀ v).smul_mem _ (hu_dir_Hv a))
        ((linkPlane P c₀ v).smul_mem _ hua_p_Hv), by
        have hsq : ‖Real.cos t • u_a + Real.sin t • u_a_perp‖ ^ 2 = 1 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            mul_pow, mul_pow, sq_abs, sq_abs, (hu_dir_props a).1, hua_p_norm,
            real_inner_smul_left, inner_smul_right, hua_orth]
          linarith [Real.cos_sq_add_sin_sq t]
        have hnn_ψ := norm_nonneg (Real.cos t • u_a + Real.sin t • u_a_perp)
        exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith)⟩
  have hψ_cont : Continuous (fun t : ℝ ↦ qOf (ψ t)) :=
    hqOf_cont.comp (Continuous.subtype_mk (by fun_prop) _)
  have hψ_ne_a : ∀ t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), (ψ t).1 ≠ u_a := by
    intro t ht heq
    have hin := congrArg (fun q ↦ ⟪u_a, q⟫) heq
    dsimp [ψ] at hin
    rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
      (hu_dir_props a).1, hua_orth] at hin
    simp only [one_pow, mul_one, mul_zero, add_zero] at hin
    have hhalf : 2 * Real.sin (t / 2) ^ 2 = 1 - Real.cos t := by
      have h := Real.cos_two_mul (t / 2)
      have h1 := Real.sin_sq_add_cos_sq (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h
      linarith
    have hsin_pos : 0 < Real.sin (t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])
    nlinarith
  have hex_Ioo_of_ne : ∀ w : {w : ↥(P.oneSkeleton.neighborFinset v) | w ≠ a},
      ∃ t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), (ψ t).1 = u_dir w.1 := by
    intro w
    have hw_span : u_dir w.1 = ⟪u_a, u_dir w.1⟫ • u_a + ⟪u_a_perp, u_dir w.1⟫ • u_a_perp := by
      set c₁ := ⟪f₁, u_a⟫
      set c₂ := ⟪f₂, u_a⟫
      set d₁ := ⟪f₁, u_dir w.1⟫
      set d₂ := ⟪f₂, u_dir w.1⟫
      have hua_f : u_a = c₁ • f₁ + c₂ • f₂ := hHv_decomp u_a (hu_dir_Hv a)
      have hw_f : u_dir w.1 = d₁ • f₁ + d₂ • f₂ := hHv_decomp (u_dir w.1) (hu_dir_Hv w.1)
      have hup : u_a_perp = (-c₂) • f₁ + c₁ • f₂ := rfl
      have hin1 : ⟪u_a, u_dir w.1⟫ = c₁ * d₁ + c₂ * d₂ := by
        rw [hua_f, hw_f]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
          real_inner_self_eq_norm_sq, hf₁_norm, hf₂_norm, hf₁₂_orth, hf₂₁_orth]
        ring
      have hin2 : ⟪u_a_perp, u_dir w.1⟫ = -c₂ * d₁ + c₁ * d₂ := by
        rw [hup, hw_f]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
          real_inner_self_eq_norm_sq, hf₁_norm, hf₂_norm, hf₁₂_orth, hf₂₁_orth]
        ring
      rw [hin1, hin2, hua_f, hup]
      have hcomb : (c₁ * d₁ + c₂ * d₂) • (c₁ • f₁ + c₂ • f₂) +
          (-c₂ * d₁ + c₁ * d₂) • ((-c₂) • f₁ + c₁ • f₂) =
          ((c₁ ^ 2 + c₂ ^ 2) * d₁) • f₁ + ((c₁ ^ 2 + c₂ ^ 2) * d₂) • f₂ := by module
      have hcs1 : c₁ ^ 2 + c₂ ^ 2 = 1 := hua_sq.symm
      rw [hcomb, hcs1, one_mul, one_mul, ← hw_f]
    set cx := ⟪u_a, u_dir w.1⟫
    set sy := ⟪u_a_perp, u_dir w.1⟫
    have hcs_sq : cx ^ 2 + sy ^ 2 = 1 := by
      have h1 : ‖u_dir w.1‖ ^ 2 = 1 := by rw [(hu_dir_props w.1).1, one_pow]
      rw [← h1, hw_span, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, (hu_dir_props a).1, hua_p_norm,
        real_inner_smul_left, inner_smul_right, hua_orth]
      ring
    have hcx_lt1 : cx < 1 := by
      have hle1 : cx ≤ 1 := by nlinarith [sq_nonneg sy]
      refine lt_of_le_of_ne hle1 fun h1 ↦ ?_
      have hsy0 : sy = 0 := sq_eq_zero_iff.mp (by nlinarith)
      have heq_ua : u_dir w.1 = u_a := by rw [hw_span, h1, hsy0]; simp
      exact w.2 (hu_dir_inj heq_ua)
    have hcx_ge : -1 ≤ cx := by nlinarith [sq_nonneg sy]
    set θ₀ := Real.arccos cx
    have hθ₀_pos : 0 < θ₀ := Real.arccos_pos.mpr hcx_lt1
    have hθ₀_le_pi : θ₀ ≤ Real.pi := Real.arccos_le_pi cx
    have hcos_θ₀ : Real.cos θ₀ = cx := Real.cos_arccos hcx_ge hcx_lt1.le
    have hsin_θ₀ : Real.sin θ₀ = Real.sqrt (1 - cx ^ 2) := Real.sin_arccos cx
    have hsy_abs : |sy| = Real.sin θ₀ := by
      rw [hsin_θ₀, show 1 - cx ^ 2 = sy ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 sy with hsy_nn | hsy_neg
    · have hsy_eq : Real.sin θ₀ = sy := by
        rw [← hsy_abs, abs_of_nonneg hsy_nn]
      refine ⟨θ₀, ⟨hθ₀_pos, by linarith [Real.pi_pos]⟩, ?_⟩
      dsimp [ψ]
      rw [hcos_θ₀, hsy_eq, ← hw_span]
    · have hθ₀_lt_pi : θ₀ < Real.pi := by
        refine lt_of_le_of_ne hθ₀_le_pi fun hpi ↦ ?_
        have h0 : Real.sin θ₀ = 0 := by rw [hpi, Real.sin_pi]
        rw [h0] at hsy_abs
        have hsy0 : sy = 0 := abs_eq_zero.mp hsy_abs
        linarith
      have hsy_eq : Real.sin (2 * Real.pi - θ₀) = sy := by
        rw [Real.sin_two_pi_sub, ← hsy_abs, abs_of_neg hsy_neg, neg_neg]
      have hcos_sub : Real.cos (2 * Real.pi - θ₀) = cx := by
        rw [Real.cos_two_pi_sub, hcos_θ₀]
      refine ⟨2 * Real.pi - θ₀, ⟨by linarith, by linarith⟩, ?_⟩
      dsimp [ψ]
      rw [hcos_sub, hsy_eq, ← hw_span]
  let inComp0 : P.Facet → Prop := fun F ↦
    ∃ w : {w : ↥(P.oneSkeleton.neighborFinset v) | w ≠ a},
      w.1.1 ∈ F.vertices ∧ G_a.Reachable x_s w
  let A_set : Set ℝ :=
    ⋃ F ∈ F_v.filter (fun F ↦ inComp0 F), {t : ℝ | qOf (ψ t) ∈ F.carrier}
  let B_set : Set ℝ :=
    ⋃ F ∈ F_v.filter (fun F ↦ ¬ inComp0 F), {t : ℝ | qOf (ψ t) ∈ F.carrier}
  have hA_closed : IsClosed A_set :=
    isClosed_biUnion_finset fun F _ ↦ F.isClosed.preimage hψ_cont
  have hB_closed : IsClosed B_set :=
    isClosed_biUnion_finset fun F _ ↦ F.isClosed.preimage hψ_cont
  have hcover_Ioo : Set.Ioo (0 : ℝ) (2 * Real.pi) ⊆ A_set ∪ B_set := by
    intro t _
    obtain ⟨F, hF, hqF⟩ := hqOf_mem_Fv (ψ t)
    by_cases hc0 : inComp0 F
    · left; exact Set.mem_iUnion₂.mpr ⟨F, Finset.mem_filter.mpr ⟨hF, hc0⟩, hqF⟩
    · right; exact Set.mem_iUnion₂.mpr ⟨F, Finset.mem_filter.mpr ⟨hF, hc0⟩, hqF⟩
  have hnot_inComp0_of_mem : ∀ (F : P.Facet), F ∈ F_v →
      ∀ w : {w : ↥(P.oneSkeleton.neighborFinset v) | w ≠ a},
        w.1.1 ∈ F.vertices → ¬ G_a.Reachable x_s w → ¬ inComp0 F := by
    intro F hF w hwF hnot_w ⟨w', hw'F, hreach_w'⟩
    apply hnot_w
    by_cases hww' : w' = w
    · rwa [← hww']
    · have hadj_link : G_a.Adj w' w :=
        ⟨fun h ↦ hww' (Subtype.ext h),
          ⟨F, (Finset.mem_filter.mp hF).1, (Finset.mem_filter.mp hF).2, hw'F, hwF⟩⟩
      exact hreach_w'.trans hadj_link.reachable
  have hdisj_Ioo : Set.Ioo (0 : ℝ) (2 * Real.pi) ∩ (A_set ∩ B_set) = ∅ := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro ht htA htB
    obtain ⟨F₁, hF₁_f, hq₁⟩ := Set.mem_iUnion₂.mp htA
    obtain ⟨F₂, hF₂_f, hq₂⟩ := Set.mem_iUnion₂.mp htB
    obtain ⟨hF₁, hc₁⟩ := Finset.mem_filter.mp hF₁_f
    obtain ⟨hF₂, hnc₂⟩ := Finset.mem_filter.mp hF₂_f
    obtain ⟨w, hwa, hw₁, hw₂⟩ :=
      hoverlap_shared_ne (ψ t) a F₁ F₂ hF₁ hF₂ (hψ_ne_a t ht) hq₁ hq₂
    let ws : {w : ↥(P.oneSkeleton.neighborFinset v) | w ≠ a} := ⟨w, hwa⟩
    by_cases hrw : G_a.Reachable x_s ws
    · exact hnc₂ ⟨ws, hw₂, hrw⟩
    · exact hnot_inComp0_of_mem F₁ hF₁ ws hw₁ hrw hc₁
  obtain ⟨t_x, htx_Ioo, hψ_tx⟩ := hex_Ioo_of_ne x_s
  obtain ⟨t_y, hty_Ioo, hψ_ty⟩ := hex_Ioo_of_ne y_s
  have htx_A : t_x ∈ A_set := by
    obtain ⟨F, hF, hqF⟩ := hqOf_mem_Fv (ψ t_x)
    have hopen : qOf (ψ t_x) ∈ openSegment ℝ v.1 x_s.1.1.1 := by
      have hψ_eq : ψ t_x = ⟨u_dir x_s.1, hu_dir_Hv x_s.1, (hu_dir_props x_s.1).1⟩ :=
        Subtype.ext hψ_tx
      rw [hψ_eq]
      exact hqOf_vertex_openSeg x_s.1 _
    have hx_in_F : x_s.1.1 ∈ F.vertices :=
      (F.mem_vertices_iff x_s.1.1).mpr
        (F.isExposed.isExtreme.right_mem_of_mem_openSegment v.2.1 x_s.1.1.2.1 hqF hopen)
    exact Set.mem_iUnion₂.mpr ⟨F,
      Finset.mem_filter.mpr ⟨hF, ⟨x_s, hx_in_F, SimpleGraph.Reachable.refl x_s⟩⟩, hqF⟩
  have hty_B : t_y ∈ B_set := by
    obtain ⟨F, hF, hqF⟩ := hqOf_mem_Fv (ψ t_y)
    have hopen : qOf (ψ t_y) ∈ openSegment ℝ v.1 y_s.1.1.1 := by
      have hψ_eq : ψ t_y = ⟨u_dir y_s.1, hu_dir_Hv y_s.1, (hu_dir_props y_s.1).1⟩ :=
        Subtype.ext hψ_ty
      rw [hψ_eq]
      exact hqOf_vertex_openSeg y_s.1 _
    have hy_in_F : y_s.1.1 ∈ F.vertices :=
      (F.mem_vertices_iff y_s.1.1).mpr
        (F.isExposed.isExtreme.right_mem_of_mem_openSegment v.2.1 y_s.1.1.2.1 hqF hopen)
    exact Set.mem_iUnion₂.mpr ⟨F,
      Finset.mem_filter.mpr ⟨hF, hnot_inComp0_of_mem F hF y_s hy_in_F hnot_reach⟩, hqF⟩
  have hU_open : IsOpen B_setᶜ := hB_closed.isOpen_compl
  have hV_open : IsOpen A_setᶜ := hA_closed.isOpen_compl
  have hIoo_sub_UV : Set.Ioo (0 : ℝ) (2 * Real.pi) ⊆ B_setᶜ ∪ A_setᶜ := by
    intro t ht
    by_cases htA : t ∈ A_set
    · left; intro htB
      exact Set.eq_empty_iff_forall_notMem.mp hdisj_Ioo t ⟨ht, htA, htB⟩
    · right; exact htA
  have htx_in : t_x ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) ∩ B_setᶜ :=
    ⟨htx_Ioo, fun htB ↦ Set.eq_empty_iff_forall_notMem.mp hdisj_Ioo t_x ⟨htx_Ioo, htx_A, htB⟩⟩
  have hty_in : t_y ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) ∩ A_setᶜ :=
    ⟨hty_Ioo, fun htA ↦ Set.eq_empty_iff_forall_notMem.mp hdisj_Ioo t_y ⟨hty_Ioo, htA, hty_B⟩⟩
  obtain ⟨t_m, htm_Ioo, htm_notB, htm_notA⟩ :=
    isPreconnected_Ioo (a := (0 : ℝ)) (b := 2 * Real.pi) B_setᶜ A_setᶜ hU_open hV_open
      hIoo_sub_UV ⟨t_x, htx_in⟩ ⟨t_y, hty_in⟩
  rcases hcover_Ioo htm_Ioo with hmA | hmB
  · exact htm_notA hmA
  · exact htm_notB hmB

/-- On any simplicial $3$-polytope `P` with interior center `c₀ ∈ interior P.carrier` and any vertex
`v : P.Vertex`:
1. `unitLinkDir P c₀ v` maps `neighborFinset v` injectively into unit vectors orthogonal to
   `v.1 - c₀`;
2. `vertexLinkGraph P v` is connected and remains connected after deleting any single neighbor `a`
   ($2$-connectivity of the link cycle);
3. Some incident facet `F ∈ P.facets` (`F = {v, x, y}`) has link dihedral angle
   `InnerProductGeometry.angle (unitLinkDir P c₀ v x) (unitLinkDir P c₀ v y) ≥
   Real.pi / ((P.oneSkeleton.degree v : ℝ) + 1)`. -/
theorem simplicial_vertexLink_twoConnected_and_angle (P : ConvexPolytope 3)
    (hSimp : IsSimplicialPolytope P) {c₀ : Euc 3} (hc₀ : c₀ ∈ interior P.carrier)
    (v : P.Vertex) :
    let N_v := P.oneSkeleton.neighborFinset v
    let u_dir : ↥N_v → Euc 3 := fun w ↦ unitLinkDir P c₀ v w.1
    (∀ w : ↥N_v, ‖u_dir w‖ = 1 ∧ ⟪v.1 - c₀, u_dir w⟫ = 0) ∧
    Function.Injective u_dir ∧
    (vertexLinkGraph P v).Connected ∧
    (∀ a : ↥N_v, ((vertexLinkGraph P v).induce {w : ↥N_v | w ≠ a}).Connected) ∧
    (∃ x y : ↥N_v, (vertexLinkGraph P v).Adj x y ∧
      Real.pi / ((P.oneSkeleton.degree v : ℝ) + 1) ≤
        InnerProductGeometry.angle (u_dir x) (u_dir y)) := by
  dsimp only
  obtain ⟨hcard_Nv, _, hu_dir_props, hu_dir_inj⟩ := unitLinkDir_props_and_inj P hc₀ v
  obtain ⟨_, _, qOf, _, _, _, _, _, _, _, hu_dir_Hv, _, hqOf_mem_Fv, _, hFv_pair, hqOf_cone, _⟩ :=
    exists_vertexLink_radialCircle P hSimp hc₀ v
  have hdel_connected := simplicial_vertexLink_del_connected P hSimp hc₀ v
  have hNv_ne : (P.oneSkeleton.neighborFinset v).Nonempty := Finset.card_pos.mp (by omega)
  have hlink_connected : (vertexLinkGraph P v).Connected := by
    let w₀ : ↥(P.oneSkeleton.neighborFinset v) := ⟨hNv_ne.choose, hNv_ne.choose_spec⟩
    refine { preconnected := fun x y ↦ ?_, nonempty := ⟨w₀⟩ }
    by_cases hxy : x = y
    · subst hxy; exact SimpleGraph.Reachable.refl x
    · have hex_third : ∃ a : ↥(P.oneSkeleton.neighborFinset v), a ≠ x ∧ a ≠ y := by
        have hc_ins : ({x.1, y.1} : Finset P.Vertex).card ≤ 2 := Finset.card_insert_le _ _
        have hlt : ({x.1, y.1} : Finset P.Vertex).card <
            (P.oneSkeleton.neighborFinset v).card := by omega
        obtain ⟨z, hz_Nv, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hz_not
        exact ⟨⟨z, hz_Nv⟩, fun h ↦ hz_not.1 (congrArg Subtype.val h),
          fun h ↦ hz_not.2 (congrArg Subtype.val h)⟩
      obtain ⟨a, hax, hay⟩ := hex_third
      obtain ⟨walk_a⟩ := (hdel_connected a).preconnected ⟨x, hax.symm⟩ ⟨y, hay.symm⟩
      exact (walk_a.map (SimpleGraph.Embedding.induce _).toHom).reachable
  have hex_big_angle : ∃ x y : ↥(P.oneSkeleton.neighborFinset v),
      (vertexLinkGraph P v).Adj x y ∧
      Real.pi / ((P.oneSkeleton.degree v : ℝ) + 1) ≤
        InnerProductGeometry.angle (unitLinkDir P c₀ v x.1) (unitLinkDir P c₀ v y.1) := by
    let w₀ : ↥(P.oneSkeleton.neighborFinset v) := ⟨hNv_ne.choose, hNv_ne.choose_spec⟩
    let u_opp : {u : Euc 3 // u ∈ linkPlane P c₀ v ∧ ‖u‖ = 1} :=
      ⟨-unitLinkDir P c₀ v w₀.1, (linkPlane P c₀ v).neg_mem (hu_dir_Hv w₀),
        by rw [norm_neg, (hu_dir_props w₀).1]⟩
    obtain ⟨F_opp, hF_opp, hq_opp⟩ := hqOf_mem_Fv u_opp
    obtain ⟨x_opp, y_opp, hadj_opp, hFv_opp⟩ := hFv_pair F_opp hF_opp
    obtain ⟨⟨c₁, c₂, hc₁, hc₂, hu_comb⟩, _⟩ :=
      hqOf_cone u_opp F_opp x_opp y_opp hF_opp hFv_opp hq_opp
    have hang_cone_le : InnerProductGeometry.angle u_opp.1 (unitLinkDir P c₀ v x_opp.1) ≤
        InnerProductGeometry.angle (unitLinkDir P c₀ v x_opp.1) (unitLinkDir P c₀ v y_opp.1) := by
      have hux_n := (hu_dir_props x_opp).1
      have huy_n := (hu_dir_props y_opp).1
      have huo_n : ‖u_opp.1‖ = 1 := u_opp.2.2
      suffices hcos_ge :
          Real.cos (InnerProductGeometry.angle
            (unitLinkDir P c₀ v x_opp.1) (unitLinkDir P c₀ v y_opp.1)) ≤
          Real.cos (InnerProductGeometry.angle u_opp.1 (unitLinkDir P c₀ v x_opp.1)) by
        by_contra hgt
        push Not at hgt
        have hlt_cos := Real.strictAntiOn_cos
          ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
          ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ hgt
        linarith
      have hcos1 : Real.cos (InnerProductGeometry.angle
            (unitLinkDir P c₀ v x_opp.1) (unitLinkDir P c₀ v y_opp.1)) =
          ⟪unitLinkDir P c₀ v x_opp.1, unitLinkDir P c₀ v y_opp.1⟫ := by
        have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm
          (unitLinkDir P c₀ v x_opp.1) (unitLinkDir P c₀ v y_opp.1)
        rwa [hux_n, huy_n, mul_one, mul_one] at h
      have hcos2 : Real.cos (InnerProductGeometry.angle u_opp.1 (unitLinkDir P c₀ v x_opp.1)) =
          ⟪u_opp.1, unitLinkDir P c₀ v x_opp.1⟫ := by
        have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm
          u_opp.1 (unitLinkDir P c₀ v x_opp.1)
        rwa [huo_n, hux_n, mul_one, mul_one] at h
      rw [hcos1, hcos2, hu_comb, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hux_n, one_pow, mul_one,
        real_inner_comm (unitLinkDir P c₀ v x_opp.1) (unitLinkDir P c₀ v y_opp.1)]
      set C_xy := ⟪unitLinkDir P c₀ v x_opp.1, unitLinkDir P c₀ v y_opp.1⟫
      have hC_le1 : C_xy ≤ 1 := by
        calc C_xy ≤ ‖unitLinkDir P c₀ v x_opp.1‖ * ‖unitLinkDir P c₀ v y_opp.1‖ :=
              real_inner_le_norm _ _
          _ = 1 := by rw [hux_n, huy_n, mul_one]
      have hnorm1 : 1 = c₁ ^ 2 + c₂ ^ 2 + 2 * c₁ * c₂ * C_xy := by
        have h1 : ‖u_opp.1‖ ^ 2 = 1 := by rw [huo_n, one_pow]
        rw [← h1, hu_comb, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, hux_n, huy_n,
          real_inner_smul_left, inner_smul_right]
        dsimp only [C_xy]; ring
      rcases le_or_gt 0 C_xy with hC_nn | hC_neg
      · have hsum_sq : 1 ≤ (c₁ + c₂) ^ 2 := by nlinarith [mul_nonneg hc₁ hc₂, hC_le1]
        have hsum_ge1 : 1 ≤ c₁ + c₂ := by nlinarith [add_nonneg hc₁ hc₂]
        nlinarith
      · rcases le_or_gt 0 (c₁ + c₂ * C_xy) with hpos_lhs | hneg_lhs
        · linarith
        · have hc₂_ge1 : 1 ≤ c₂ ^ 2 := by
            have h2neg : c₁ + 2 * c₂ * C_xy ≤ 0 := by nlinarith
            have hprod_np : c₁ * (c₁ + 2 * c₂ * C_xy) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos hc₁ h2neg
            nlinarith
          have h1mC : 0 ≤ 1 - C_xy ^ 2 := by
            have hC_ge : -1 ≤ C_xy := by
              have h := abs_real_inner_le_norm
                (unitLinkDir P c₀ v x_opp.1) (unitLinkDir P c₀ v y_opp.1)
              rw [hux_n, huy_n, mul_one] at h
              exact (abs_le.mp h).1
            nlinarith
          have hsq_le : (c₁ + c₂ * C_xy) ^ 2 ≤ C_xy ^ 2 := by
            have hid : C_xy ^ 2 - (c₁ + c₂ * C_xy) ^ 2 =
                (c₂ ^ 2 - 1) * (1 - C_xy ^ 2) +
                  (1 - (c₁ ^ 2 + c₂ ^ 2 + 2 * c₁ * c₂ * C_xy)) := by ring
            rw [← hnorm1] at hid
            nlinarith [mul_nonneg (sub_nonneg.mpr hc₂_ge1) h1mC]
          nlinarith
    obtain ⟨walk_0⟩ := hlink_connected.preconnected w₀ x_opp
    let p_path := walk_0.toPath
    have hp_len : p_path.1.length < Fintype.card ↥(P.oneSkeleton.neighborFinset v) :=
      p_path.2.length_lt
    have hcard_deg : Fintype.card ↥(P.oneSkeleton.neighborFinset v) = P.oneSkeleton.degree v := by
      rw [Fintype.card_coe, P.oneSkeleton.card_neighborFinset_eq_degree]
    let EdgeFin : Finset (↥(P.oneSkeleton.neighborFinset v) × ↥(P.oneSkeleton.neighborFinset v)) :=
      Finset.univ.filter fun e ↦ (vertexLinkGraph P v).Adj e.1 e.2
    have hEdge_ne : EdgeFin.Nonempty :=
      ⟨(x_opp, y_opp), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_opp⟩⟩
    obtain ⟨e_max, he_max_mem, he_max⟩ :=
      EdgeFin.exists_max_image
        (fun e ↦ InnerProductGeometry.angle
          (unitLinkDir P c₀ v e.1.1) (unitLinkDir P c₀ v e.2.1)) hEdge_ne
    set γ_max := InnerProductGeometry.angle
      (unitLinkDir P c₀ v e_max.1.1) (unitLinkDir P c₀ v e_max.2.1)
    have hγ_max_nn : 0 ≤ γ_max := InnerProductGeometry.angle_nonneg _ _
    have hwalk_ang : ∀ {a b : ↥(P.oneSkeleton.neighborFinset v)}
        (W : (vertexLinkGraph P v).Walk a b),
        InnerProductGeometry.angle (unitLinkDir P c₀ v a.1) (unitLinkDir P c₀ v b.1) ≤
          (W.length : ℝ) * γ_max := by
      intro a b W
      induction W with
      | @nil u_nil =>
        have hua_ne : unitLinkDir P c₀ v u_nil.1 ≠ 0 := by
          intro h0
          have hn1 : ‖unitLinkDir P c₀ v u_nil.1‖ = 1 := (hu_dir_props u_nil).1
          rw [h0, norm_zero] at hn1; norm_num at hn1
        rw [InnerProductGeometry.angle_self hua_ne]
        simp
      | @cons a₁ b₁ c₁ hadj_ab W_rest ih =>
        have hadj_le : InnerProductGeometry.angle
            (unitLinkDir P c₀ v a₁.1) (unitLinkDir P c₀ v b₁.1) ≤ γ_max :=
          he_max (a₁, b₁) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_ab⟩)
        calc InnerProductGeometry.angle (unitLinkDir P c₀ v a₁.1) (unitLinkDir P c₀ v c₁.1)
            ≤ InnerProductGeometry.angle (unitLinkDir P c₀ v a₁.1) (unitLinkDir P c₀ v b₁.1) +
                InnerProductGeometry.angle (unitLinkDir P c₀ v b₁.1) (unitLinkDir P c₀ v c₁.1) :=
              InnerProductGeometry.angle_le_angle_add_angle _ _ _
          _ ≤ γ_max + (W_rest.length : ℝ) * γ_max := add_le_add hadj_le ih
          _ = ((SimpleGraph.Walk.cons hadj_ab W_rest).length : ℝ) * γ_max := by
              simp [SimpleGraph.Walk.length_cons, add_mul, one_mul, add_comm]
    have hopp_le_max : InnerProductGeometry.angle
        (unitLinkDir P c₀ v x_opp.1) (unitLinkDir P c₀ v y_opp.1) ≤ γ_max :=
      he_max (x_opp, y_opp) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_opp⟩)
    have huw₀_ne : unitLinkDir P c₀ v w₀.1 ≠ 0 := by
      intro h0; have := (hu_dir_props w₀).1; rw [h0, norm_zero] at this; norm_num at this
    have hpi_le : Real.pi ≤ ((P.oneSkeleton.degree v : ℝ) + 1) * γ_max := by
      calc Real.pi
          = InnerProductGeometry.angle (unitLinkDir P c₀ v w₀.1) u_opp.1 :=
            (InnerProductGeometry.angle_self_neg_of_ne_zero huw₀_ne).symm
        _ ≤ InnerProductGeometry.angle (unitLinkDir P c₀ v w₀.1) (unitLinkDir P c₀ v x_opp.1) +
              InnerProductGeometry.angle (unitLinkDir P c₀ v x_opp.1) u_opp.1 :=
            InnerProductGeometry.angle_le_angle_add_angle _ _ _
        _ = InnerProductGeometry.angle (unitLinkDir P c₀ v w₀.1) (unitLinkDir P c₀ v x_opp.1) +
              InnerProductGeometry.angle u_opp.1 (unitLinkDir P c₀ v x_opp.1) := by
            rw [InnerProductGeometry.angle_comm u_opp.1]
        _ ≤ (p_path.1.length : ℝ) * γ_max + γ_max :=
            add_le_add (hwalk_ang p_path.1) (hang_cone_le.trans hopp_le_max)
        _ = ((p_path.1.length : ℝ) + 1) * γ_max := by ring
        _ ≤ ((P.oneSkeleton.degree v : ℝ) + 1) * γ_max := by
            refine mul_le_mul_of_nonneg_right ?_ hγ_max_nn
            have hle_deg : p_path.1.length ≤ P.oneSkeleton.degree v := by omega
            exact_mod_cast Nat.add_le_add_right hle_deg 1
    exact ⟨e_max.1, e_max.2, (Finset.mem_filter.mp he_max_mem).2,
      (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
  exact ⟨hu_dir_props, hu_dir_inj, hlink_connected, hdel_connected, hex_big_angle⟩

/-- Recursive step $\mu_{k+1} = \mu_k^2 / (2\,\delta_0)$ of the intrinsic $2$-connected link
induction bounding $\xi_u = \sqrt{t_u / (t_v + t_u)}$ from below. -/
def sphericalRingIter (δ₀ : ℕ) (R₀ : ℝ) : ℕ → ℝ
  | 0 => Real.sin (Real.pi / (2 * ((δ₀ : ℝ) + 1))) / R₀
  | k + 1 => (sphericalRingIter δ₀ R₀ k) ^ 2 / (2 * (δ₀ : ℝ))

/-- Explicit Spherical Ring-Lemma ratio constant $\kappa_{\mathrm{ring}}(\delta_0, R_0) :=
(\mu_{\delta_0 - 2}(\delta_0, R_0))^{-2} > 1$ (`AlexandrovSpectralPolytopes-2026.tex` L1100,
L1149). -/
def sphericalRingConst (δ₀ : ℕ) (R₀ : ℝ) : ℝ :=
  ((sphericalRingIter δ₀ R₀ (δ₀ - 2)) ^ 2)⁻¹

theorem sphericalRingIter_pos {δ₀ : ℕ} {R₀ : ℝ} (hδ₀ : 3 ≤ δ₀) (hR₀ : 1 < R₀) :
    ∀ k : ℕ, 0 < sphericalRingIter δ₀ R₀ k
  | 0 => by
    dsimp [sphericalRingIter]
    have hden_pos : 0 < 2 * ((δ₀ : ℝ) + 1) := by positivity
    have hang_pos : 0 < Real.pi / (2 * ((δ₀ : ℝ) + 1)) := div_pos Real.pi_pos hden_pos
    have hang_lt_pi : Real.pi / (2 * ((δ₀ : ℝ) + 1)) < Real.pi :=
      (div_lt_self Real.pi_pos (by
        have : (3 : ℝ) ≤ (δ₀ : ℝ) := by exact_mod_cast hδ₀
        linarith))
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hang_pos hang_lt_pi) (one_pos.trans hR₀)
  | k + 1 => by
    dsimp [sphericalRingIter]
    have hk := sphericalRingIter_pos hδ₀ hR₀ k
    have hδ_pos : 0 < 2 * (δ₀ : ℝ) := by positivity
    exact div_pos (sq_pos_of_pos hk) hδ_pos

theorem one_lt_sphericalRingConst {δ₀ : ℕ} {R₀ : ℝ} (hδ₀ : 3 ≤ δ₀) (hR₀ : 1 < R₀) :
    1 < sphericalRingConst δ₀ R₀ := by
  have hiter_lt1 : ∀ k : ℕ, sphericalRingIter δ₀ R₀ k < 1 := by
    intro k
    induction k with
    | zero =>
      dsimp [sphericalRingIter]
      rw [div_lt_one (one_pos.trans hR₀)]
      exact (Real.sin_le_one _).trans_lt hR₀
    | succ k ih =>
      dsimp [sphericalRingIter]
      have hk_pos := sphericalRingIter_pos hδ₀ hR₀ k
      have hsq_lt1 : (sphericalRingIter δ₀ R₀ k) ^ 2 < 1 := by nlinarith
      have hδ_ge6 : (6 : ℝ) ≤ 2 * (δ₀ : ℝ) := by
        have : (3 : ℝ) ≤ (δ₀ : ℝ) := by exact_mod_cast hδ₀
        linarith
      rw [div_lt_one (by linarith)]
      linarith
  unfold sphericalRingConst
  have hpos := sq_pos_of_pos (sphericalRingIter_pos hδ₀ hR₀ (δ₀ - 2))
  have hlt := hiter_lt1 (δ₀ - 2)
  have hsq_lt : (sphericalRingIter δ₀ R₀ (δ₀ - 2)) ^ 2 < 1 := by
    nlinarith [sphericalRingIter_pos hδ₀ hR₀ (δ₀ - 2)]
  exact one_lt_inv_iff₀.mpr ⟨hpos, hsq_lt⟩

/-- First-hitting simple-path prefix on a finite graph: any walk from `x ∉ T_set` to `y ∈ T_set`
yields a walk of length `< Fintype.card V_t` to some `a ∈ T_set` avoiding `T_set` internally. -/
private theorem first_hit_walk {V_t : Type} [Fintype V_t] [DecidableEq V_t]
    (G_t : SimpleGraph V_t) {x y : V_t} (T_set : Finset V_t)
    (hx_not : x ∉ T_set) (hy_in : y ∈ T_set) (W₀ : G_t.Walk x y) :
    ∃ a ∈ T_set, ∃ W' : G_t.Walk x a,
      W'.length < Fintype.card V_t ∧ ∀ d ∈ W'.darts, d.fst ∉ T_set := by
  let P₀ := W₀.toPath
  have hlen_lt : P₀.1.length < Fintype.card V_t := P₀.2.length_lt
  have hrec : ∀ {p q : V_t} (Wp : G_t.Walk p q),
      p ∉ T_set → q ∈ T_set →
      ∃ a ∈ T_set, ∃ W' : G_t.Walk p a,
        W'.length ≤ Wp.length ∧ ∀ d ∈ W'.darts, d.fst ∉ T_set := by
    intro p q Wp hp_not hq_in
    induction Wp with
    | nil => exact (hp_not hq_in).elim
    | @cons p₁ p₂ p₃ hadj W_tail ih =>
      by_cases hp₂ : p₂ ∈ T_set
      · refine ⟨p₂, hp₂, SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil,
          Nat.succ_le_succ (Nat.zero_le _), ?_⟩
        simp [hp_not]
      · obtain ⟨a, ha_T, W', hW'_len, hW'_darts⟩ := ih hp₂ hq_in
        refine ⟨a, ha_T, SimpleGraph.Walk.cons hadj W',
          Nat.succ_le_succ hW'_len, ?_⟩
        intro d hd
        simp only [SimpleGraph.Walk.darts_cons, List.mem_cons] at hd
        rcases hd with rfl | hd_rest
        · exact hp_not
        · exact hW'_darts d hd_rest
  obtain ⟨a, ha_T, W', hle, hd⟩ := hrec P₀.1 hx_not hy_in
  exact ⟨a, ha_T, W', lt_of_le_of_lt hle hlen_lt, hd⟩

/-- Spherical Soddy / cosine-law pair inequality around `v` on `C.P_can`: for any distinct
neighbors `w₁ ≠ w₂` of `v`, `R_v * ξ(w₁) * ξ(w₂) ≤ sin(θ_{12} / 2)` (equal when `w₁ ~ w₂`). -/
private theorem spherical_ring_soddy_pair {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P)
    (hseg : C.HasEdgeSegmentTangency) (v : C.P_can.Vertex)
    (hu_dir_props : ∀ w : ↥(C.P_can.oneSkeleton.neighborFinset v),
      ‖unitLinkDir C.P_can C.c v w.1‖ = 1 ∧ ⟪v.1 - C.c, unitLinkDir C.P_can C.c v w.1⟫ = 0)
    (w₁ w₂ : ↥(C.P_can.oneSkeleton.neighborFinset v)) (hw_ne : w₁ ≠ w₂) :
    C.canVertexNormRatio v *
        Real.sqrt (C.canTangentLen w₁.1 / (C.canTangentLen v + C.canTangentLen w₁.1)) *
        Real.sqrt (C.canTangentLen w₂.1 / (C.canTangentLen v + C.canTangentLen w₂.1)) ≤
      Real.sin (InnerProductGeometry.angle
        (unitLinkDir C.P_can C.c v w₁.1) (unitLinkDir C.P_can C.c v w₂.1) / 2) ∧
    (C.P_can.oneSkeleton.Adj w₁.1 w₂.1 →
      Real.sin (InnerProductGeometry.angle
          (unitLinkDir C.P_can C.c v w₁.1) (unitLinkDir C.P_can C.c v w₂.1) / 2) =
        C.canVertexNormRatio v *
          Real.sqrt (C.canTangentLen w₁.1 / (C.canTangentLen v + C.canTangentLen w₁.1)) *
          Real.sqrt (C.canTangentLen w₂.1 / (C.canTangentLen v + C.canTangentLen w₂.1))) := by
  let u_dir : ↥(C.P_can.oneSkeleton.neighborFinset v) → Euc 3 :=
    fun w ↦ unitLinkDir C.P_can C.c v w.1
  let ξ : ↥(C.P_can.oneSkeleton.neighborFinset v) → ℝ :=
    fun w ↦ Real.sqrt (C.canTangentLen w.1 / (C.canTangentLen v + C.canTangentLen w.1))
  obtain ⟨hadj_ang, hne_ang⟩ := C.canCapAngle_angle_relations hseg
  have hnv_pos : 0 < ‖v.1 - C.c‖ := by
    rw [← dist_eq_norm]; exact C.r_mid_pos.trans (C.r_mid_lt_dist_vertex_center v)
  have hnw1_pos : 0 < ‖w₁.1.1 - C.c‖ := by
    rw [← dist_eq_norm]; exact C.r_mid_pos.trans (C.r_mid_lt_dist_vertex_center w₁.1)
  have hnw2_pos : 0 < ‖w₂.1.1 - C.c‖ := by
    rw [← dist_eq_norm]; exact C.r_mid_pos.trans (C.r_mid_lt_dist_vertex_center w₂.1)
  obtain ⟨v_hat, hv_hat_def⟩ : ∃ q : Euc 3, q = ‖v.1 - C.c‖⁻¹ • (v.1 - C.c) := ⟨_, rfl⟩
  have hvh_n : ‖v_hat‖ = 1 := by
    rw [hv_hat_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv_pos),
      inv_mul_cancel₀ hnv_pos.ne']
  let w₁_hat : Euc 3 := ‖w₁.1.1 - C.c‖⁻¹ • (w₁.1.1 - C.c)
  let w₂_hat : Euc 3 := ‖w₂.1.1 - C.c‖⁻¹ • (w₂.1.1 - C.c)
  have hw_polar : ∀ w : ↥(C.P_can.oneSkeleton.neighborFinset v),
      ‖w.1.1 - C.c‖⁻¹ • (w.1.1 - C.c) =
        Real.cos (C.canCapAngle v + C.canCapAngle w.1) • v_hat +
          Real.sin (C.canCapAngle v + C.canCapAngle w.1) • u_dir w := by
    intro w
    set A_w := C.canCapAngle v + C.canCapAngle w.1
    have hadjw : C.P_can.oneSkeleton.Adj v w.1 :=
      (C.P_can.oneSkeleton.mem_neighborFinset v w.1).mp w.2
    have hang_vw : InnerProductGeometry.angle (v.1 - C.c) (w.1.1 - C.c) = A_w :=
      hadj_ang hadjw
    have hnw_pos : 0 < ‖w.1.1 - C.c‖ := by
      rw [← dist_eq_norm]; exact C.r_mid_pos.trans (C.r_mid_lt_dist_vertex_center w.1)
    have hwh_n : ‖‖w.1.1 - C.c‖⁻¹ • (w.1.1 - C.c)‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnw_pos),
        inv_mul_cancel₀ hnw_pos.ne']
    have hin_vw : ⟪v_hat, ‖w.1.1 - C.c‖⁻¹ • (w.1.1 - C.c)⟫ = Real.cos A_w := by
      have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (v.1 - C.c) (w.1.1 - C.c)
      rw [hang_vw] at h
      rw [hv_hat_def, real_inner_smul_left, inner_smul_right, ← h]
      field_simp [hnv_pos.ne', hnw_pos.ne']
    let p_w := (w.1.1 - C.c) - ⟪v_hat, w.1.1 - C.c⟫ • v_hat
    have hpw_eq : ‖w.1.1 - C.c‖⁻¹ • p_w =
        (‖w.1.1 - C.c‖⁻¹ • (w.1.1 - C.c)) - Real.cos A_w • v_hat := by
      dsimp [p_w]
      rw [smul_sub, smul_smul, ← hin_vw, inner_smul_right]
    have hsin_pos : 0 < Real.sin A_w :=
      Real.sin_pos_of_pos_of_lt_pi
        (add_pos (C.canCapAngle_mem_Ioo v).1 (C.canCapAngle_mem_Ioo w.1).1)
        (by linarith [(C.canCapAngle_mem_Ioo v).2, (C.canCapAngle_mem_Ioo w.1).2])
    have hnorm_pw : ‖‖w.1.1 - C.c‖⁻¹ • p_w‖ = Real.sin A_w := by
      have hsq : ‖‖w.1.1 - C.c‖⁻¹ • p_w‖ ^ 2 = Real.sin A_w ^ 2 := by
        rw [hpw_eq, norm_sub_sq_real, hwh_n, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          hvh_n, inner_smul_right,
          real_inner_comm v_hat (‖w.1.1 - C.c‖⁻¹ • (w.1.1 - C.c)), hin_vw]
        have := Real.sin_sq_add_cos_sq A_w
        nlinarith
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hsin_pos.le]
    have hpw_pos : 0 < ‖p_w‖ := by
      by_contra hnp
      have h0 : p_w = 0 := norm_le_zero_iff.mp (not_lt.mp hnp)
      rw [h0, smul_zero, norm_zero] at hnorm_pw
      linarith
    have hudir_eq : Real.sin A_w • u_dir w = ‖w.1.1 - C.c‖⁻¹ • p_w := by
      have hud_def : u_dir w = ‖p_w‖⁻¹ • p_w := by
        dsimp [u_dir, unitLinkDir, p_w]; rw [hv_hat_def]
      rw [hud_def, ← hnorm_pw, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnw_pos),
        smul_smul, mul_assoc, mul_inv_cancel₀ hpw_pos.ne', mul_one]
    rw [hudir_eq, hpw_eq]
    abel
  set A₁ := C.canCapAngle v + C.canCapAngle w₁.1
  set A₂ := C.canCapAngle v + C.canCapAngle w₂.1
  set θ := InnerProductGeometry.angle (u_dir w₁) (u_dir w₂)
  have hθ_half_Icc : θ / 2 ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨div_nonneg (InnerProductGeometry.angle_nonneg _ _) zero_le_two,
      by linarith [InnerProductGeometry.angle_le_pi (u_dir w₁) (u_dir w₂)]⟩
  have hsin_half_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ_half_Icc.1
      (hθ_half_Icc.2.trans (by linarith [Real.pi_pos]))
  have hin_w12 : ⟪w₁_hat, w₂_hat⟫ =
      Real.cos A₁ * Real.cos A₂ + Real.sin A₁ * Real.sin A₂ * Real.cos θ := by
    have hp1 : w₁_hat = Real.cos A₁ • v_hat + Real.sin A₁ • u_dir w₁ := hw_polar w₁
    have hp2 : w₂_hat = Real.cos A₂ • v_hat + Real.sin A₂ • u_dir w₂ := hw_polar w₂
    have hv_u1 : ⟪v_hat, u_dir w₁⟫ = 0 := by
      rw [hv_hat_def, real_inner_smul_left, (hu_dir_props w₁).2, mul_zero]
    have hv_u2 : ⟪v_hat, u_dir w₂⟫ = 0 := by
      rw [hv_hat_def, real_inner_smul_left, (hu_dir_props w₂).2, mul_zero]
    have hu12 : ⟪u_dir w₁, u_dir w₂⟫ = Real.cos θ := by
      have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (u_dir w₁) (u_dir w₂)
      have hn1 : ‖u_dir w₁‖ = 1 := (hu_dir_props w₁).1
      have hn2 : ‖u_dir w₂‖ = 1 := (hu_dir_props w₂).1
      rw [hn1, hn2, mul_one, mul_one] at h
      exact h.symm
    rw [hp1, hp2, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hvh_n, hv_u2, real_inner_comm v_hat (u_dir w₁), hv_u1, hu12]
    ring
  have hin_ang12 : ⟪w₁_hat, w₂_hat⟫ =
      Real.cos (InnerProductGeometry.angle (w₁.1.1 - C.c) (w₂.1.1 - C.c)) := by
    have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (w₁.1.1 - C.c) (w₂.1.1 - C.c)
    dsimp [w₁_hat, w₂_hat]
    rw [real_inner_smul_left, inner_smul_right, ← h]
    field_simp [hnw1_pos.ne', hnw2_pos.ne']
  obtain ⟨hcv, hsv, _⟩ := C.cos_and_sin_canCapAngle v
  obtain ⟨hc1, hs1, _⟩ := C.cos_and_sin_canCapAngle w₁.1
  obtain ⟨hc2, hs2, _⟩ := C.cos_and_sin_canCapAngle w₂.1
  let tv := C.canTangentLen v
  let t1 := C.canTangentLen w₁.1
  let t2 := C.canTangentLen w₂.1
  let Rv := C.canVertexNormRatio v
  let R1 := C.canVertexNormRatio w₁.1
  let R2 := C.canVertexNormRatio w₂.1
  have hRv_pos : 0 < Rv := C.canVertexNormRatio_pos v
  have hR1_pos : 0 < R1 := C.canVertexNormRatio_pos w₁.1
  have hR2_pos : 0 < R2 := C.canVertexNormRatio_pos w₂.1
  have htv_pos : 0 < tv := C.canTangentLen_pos v
  have ht1_pos : 0 < t1 := C.canTangentLen_pos w₁.1
  have ht2_pos : 0 < t2 := C.canTangentLen_pos w₂.1
  have hcos_clear {a b r₁ r₂ : ℝ} (h1 : r₁ ≠ 0) (h2 : r₂ ≠ 0) :
      (r₁⁻¹ * r₂⁻¹ - a / r₁ * (b / r₂)) * (r₁ * r₂) = 1 - a * b := by
    field_simp
  have hsin_clear {a b r₁ r₂ : ℝ} (h1 : r₁ ≠ 0) (h2 : r₂ ≠ 0) :
      (a / r₁ * r₂⁻¹ + r₁⁻¹ * (b / r₂)) * (r₁ * r₂) = a + b := by
    field_simp
  have hdiv_clear {x d : ℝ} (hd : d ≠ 0) : (2 / d) * x * d = 2 * x := by
    field_simp
  have hsq_clear {r a b v₀ : ℝ} (h1 : v₀ + a ≠ 0) (h2 : v₀ + b ≠ 0) :
      r ^ 2 * (a / (v₀ + a)) * (b / (v₀ + b)) = (r ^ 2 * a * b) / ((v₀ + a) * (v₀ + b)) := by
    field_simp
  have htrig_id :
      Real.cos (C.canCapAngle w₁.1 + C.canCapAngle w₂.1) - ⟪w₁_hat, w₂_hat⟫ =
      (2 / (Rv ^ 2 * R1 * R2)) *
        ((tv + t1) * (tv + t2) * Real.sin (θ / 2) ^ 2 - Rv ^ 2 * t1 * t2) := by
    have hcos_th : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      have h1 := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      linarith
    have hden_ne : Rv ^ 2 * R1 * R2 ≠ 0 := by positivity
    apply mul_right_cancel₀ hden_ne
    have hcA1 : Real.cos A₁ * (Rv * R1) = 1 - tv * t1 := by
      dsimp only [A₁, Rv, R1, tv, t1]
      rw [Real.cos_add, hcv, hsv, hc1, hs1]
      exact hcos_clear hRv_pos.ne' hR1_pos.ne'
    have hsA1 : Real.sin A₁ * (Rv * R1) = tv + t1 := by
      dsimp only [A₁, Rv, R1, tv, t1]
      rw [Real.sin_add, hcv, hsv, hc1, hs1]
      exact hsin_clear hRv_pos.ne' hR1_pos.ne'
    have hcA2 : Real.cos A₂ * (Rv * R2) = 1 - tv * t2 := by
      dsimp only [A₂, Rv, R2, tv, t2]
      rw [Real.cos_add, hcv, hsv, hc2, hs2]
      exact hcos_clear hRv_pos.ne' hR2_pos.ne'
    have hsA2 : Real.sin A₂ * (Rv * R2) = tv + t2 := by
      dsimp only [A₂, Rv, R2, tv, t2]
      rw [Real.sin_add, hcv, hsv, hc2, hs2]
      exact hsin_clear hRv_pos.ne' hR2_pos.ne'
    have hc12_p : Real.cos (C.canCapAngle w₁.1 + C.canCapAngle w₂.1) * (R1 * R2) =
        1 - t1 * t2 := by
      dsimp only [R1, R2, t1, t2]
      rw [Real.cos_add, hc1, hs1, hc2, hs2]
      exact hcos_clear hR1_pos.ne' hR2_pos.ne'
    have hlhs : (Real.cos (C.canCapAngle w₁.1 + C.canCapAngle w₂.1) - ⟪w₁_hat, w₂_hat⟫) *
        (Rv ^ 2 * R1 * R2) =
        Rv ^ 2 * (Real.cos (C.canCapAngle w₁.1 + C.canCapAngle w₂.1) * (R1 * R2)) -
          ((Real.cos A₁ * (Rv * R1)) * (Real.cos A₂ * (Rv * R2)) +
            (Real.sin A₁ * (Rv * R1)) * (Real.sin A₂ * (Rv * R2)) * Real.cos θ) := by
      rw [hin_w12]; ring
    have hrhs : (2 / (Rv ^ 2 * R1 * R2)) *
        ((tv + t1) * (tv + t2) * Real.sin (θ / 2) ^ 2 - Rv ^ 2 * t1 * t2) *
        (Rv ^ 2 * R1 * R2) =
        2 * ((tv + t1) * (tv + t2) * Real.sin (θ / 2) ^ 2 - Rv ^ 2 * t1 * t2) :=
      hdiv_clear hden_ne
    have hRv_sq : 1 + tv ^ 2 = Rv ^ 2 := C.one_add_sq_canTangentLen v
    rw [hlhs, hrhs, hc12_p, hcA1, hcA2, hsA1, hsA2, hcos_th, ← hRv_sq]
    ring
  have hξ_prod_sq : (Rv * ξ w₁ * ξ w₂) ^ 2 =
      (Rv ^ 2 * t1 * t2) / ((tv + t1) * (tv + t2)) := by
    dsimp only [ξ, Rv, tv, t1, t2]
    rw [mul_pow, mul_pow,
      Real.sq_sqrt (div_nonneg ht1_pos.le (add_pos htv_pos ht1_pos).le),
      Real.sq_sqrt (div_nonneg ht2_pos.le (add_pos htv_pos ht2_pos).le)]
    exact hsq_clear (add_pos htv_pos ht1_pos).ne' (add_pos htv_pos ht2_pos).ne'
  have hw_ne_val : w₁.1 ≠ w₂.1 := fun h ↦ hw_ne (Subtype.ext h)
  have hang_ge := hne_ang hw_ne_val
  have hcos_le : ⟪w₁_hat, w₂_hat⟫ ≤ Real.cos (C.canCapAngle w₁.1 + C.canCapAngle w₂.1) := by
    rw [hin_ang12]
    exact Real.antitoneOn_cos
      ⟨by linarith [(C.canCapAngle_mem_Ioo w₁.1).1, (C.canCapAngle_mem_Ioo w₂.1).1],
        by linarith [(C.canCapAngle_mem_Ioo w₁.1).2, (C.canCapAngle_mem_Ioo w₂.1).2]⟩
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ hang_ge
  have hdiff_nn : 0 ≤ (tv + t1) * (tv + t2) * Real.sin (θ / 2) ^ 2 - Rv ^ 2 * t1 * t2 := by
    have hpos_f : 0 < 2 / (Rv ^ 2 * R1 * R2) := by positivity
    nlinarith [htrig_id, hcos_le]
  have hsq_ineq : (Rv * ξ w₁ * ξ w₂) ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    rw [hξ_prod_sq, div_le_iff₀ (mul_pos (add_pos htv_pos ht1_pos) (add_pos htv_pos ht2_pos))]
    linarith
  refine ⟨le_of_sq_le_sq hsq_ineq hsin_half_nn, fun hadj12 ↦ ?_⟩
  have hang_eq12 := hadj_ang hadj12
  have hcos_eq12 : ⟪w₁_hat, w₂_hat⟫ = Real.cos (C.canCapAngle w₁.1 + C.canCapAngle w₂.1) := by
    rw [hin_ang12, hang_eq12]
  have hdiff_eq0 : (tv + t1) * (tv + t2) * Real.sin (θ / 2) ^ 2 - Rv ^ 2 * t1 * t2 = 0 := by
    have hpos_f : 0 < 2 / (Rv ^ 2 * R1 * R2) := by positivity
    have h0 : (2 / (Rv ^ 2 * R1 * R2)) *
        ((tv + t1) * (tv + t2) * Real.sin (θ / 2) ^ 2 - Rv ^ 2 * t1 * t2) = 0 := by
      linarith [htrig_id, hcos_eq12]
    exact (mul_eq_zero.mp h0).resolve_left hpos_f.ne'
  have hsq_eq : Real.sin (θ / 2) ^ 2 = (Rv * ξ w₁ * ξ w₂) ^ 2 := by
    rw [hξ_prod_sq,
      eq_div_iff (mul_pos (add_pos htv_pos ht1_pos) (add_pos htv_pos ht2_pos)).ne']
    linarith
  exact (sq_eq_sq₀ hsin_half_nn (by positivity)).mp hsq_eq

/-- Intrinsic $2$-connected link induction establishing `(sphericalRingIter δ₀ R₀ (δ₀ - 2)) ^ 2 ≤
C.canTangentLen u / C.canTangentLen v` whenever `C.P_can.oneSkeleton.Adj v u`. -/
private theorem spherical_ring_ratio_lower {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P)
    (hseg : C.HasEdgeSegmentTangency) (hSimp : IsSimplicialPolytope C.P_can)
    {δ₀ : ℕ} (hδ₀ : 3 ≤ δ₀) (hdeg : C.P_can.oneSkeleton.maxDegree ≤ δ₀)
    {R₀ : ℝ} (hR₀ : 1 < R₀) (hR_can : C.canCircumradius ≤ R₀)
    {v u : C.P_can.Vertex} (hadj_vu : C.P_can.oneSkeleton.Adj v u) :
    (sphericalRingIter δ₀ R₀ (δ₀ - 2)) ^ 2 ≤ C.canTangentLen u / C.canTangentLen v := by
  set N_v := C.P_can.oneSkeleton.neighborFinset v
  obtain ⟨hu_dir_props, _, hlink_conn, hdel_conn, hex_big⟩ :=
    simplicial_vertexLink_twoConnected_and_angle C.P_can hSimp C.c_mem_interior v
  let u_dir : ↥N_v → Euc 3 := fun w ↦ unitLinkDir C.P_can C.c v w.1
  let ξ : ↥N_v → ℝ :=
    fun w ↦ Real.sqrt (C.canTangentLen w.1 / (C.canTangentLen v + C.canTangentLen w.1))
  have hξ_pos : ∀ w : ↥N_v, 0 < ξ w := fun w ↦
    Real.sqrt_pos.mpr (div_pos (C.canTangentLen_pos w.1)
      (add_pos (C.canTangentLen_pos v) (C.canTangentLen_pos w.1)))
  have hξ_lt1 : ∀ w : ↥N_v, ξ w < 1 := fun w ↦ by
    dsimp [ξ]
    refine (Real.sqrt_lt' one_pos).mpr ?_
    rw [one_pow, div_lt_one (add_pos (C.canTangentLen_pos v) (C.canTangentLen_pos w.1))]
    linarith [C.canTangentLen_pos v]
  have hsoddy_pair : ∀ w₁ w₂ : ↥N_v, w₁ ≠ w₂ →
      C.canVertexNormRatio v * ξ w₁ * ξ w₂ ≤
        Real.sin (InnerProductGeometry.angle (u_dir w₁) (u_dir w₂) / 2) ∧
      (C.P_can.oneSkeleton.Adj w₁.1 w₂.1 →
        Real.sin (InnerProductGeometry.angle (u_dir w₁) (u_dir w₂) / 2) =
          C.canVertexNormRatio v * ξ w₁ * ξ w₂) :=
    spherical_ring_soddy_pair C hseg v hu_dir_props
  have hsin_half_subadd : ∀ {α β γ : ℝ},
      0 ≤ α → α ≤ Real.pi → 0 ≤ β → β ≤ Real.pi → 0 ≤ γ → γ ≤ Real.pi →
      α ≤ β + γ → Real.sin (α / 2) ≤ Real.sin (β / 2) + Real.sin (γ / 2) := by
    intro α β γ hα0 hαpi hβ0 hβpi hγ0 hγpi hle
    by_cases hsum_pi : β + γ ≤ Real.pi
    · have hmono : Real.sin (α / 2) ≤ Real.sin ((β + γ) / 2) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
      rw [show (β + γ) / 2 = β / 2 + γ / 2 by ring, Real.sin_add] at hmono
      have hc1 : Real.cos (γ / 2) ≤ 1 := Real.cos_le_one _
      have hc2 : Real.cos (β / 2) ≤ 1 := Real.cos_le_one _
      have hs1 : 0 ≤ Real.sin (β / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hs2 : 0 ≤ Real.sin (γ / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      nlinarith
    · push Not at hsum_pi
      have hsin_le1 : Real.sin (α / 2) ≤ 1 := Real.sin_le_one _
      have hgt : Real.pi / 2 - γ / 2 < β / 2 := by linarith
      have hs_gt : Real.cos (γ / 2) ≤ Real.sin (β / 2) := by
        rw [← Real.sin_pi_div_two_sub]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hgt.le
      have hc_nn : 0 ≤ Real.cos (γ / 2) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      have hs_nn : 0 ≤ Real.sin (γ / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hsum_ge1 : 1 ≤ Real.cos (γ / 2) + Real.sin (γ / 2) := by
        have hsq := Real.sin_sq_add_cos_sq (γ / 2)
        nlinarith [mul_nonneg hc_nn hs_nn]
      linarith
  have hwalk_soddy : ∀ {a b : ↥N_v} (W : (vertexLinkGraph C.P_can v).Walk a b),
      Real.sin (InnerProductGeometry.angle (u_dir a) (u_dir b) / 2) ≤
        C.canVertexNormRatio v *
          ((W.darts.map fun d ↦ ξ d.fst * ξ d.snd).sum) := by
    intro a b W
    induction W with
    | @nil u_nil =>
      have hua_ne : u_dir u_nil ≠ 0 := by
        intro h0
        have hn1 : ‖u_dir u_nil‖ = 1 := (hu_dir_props u_nil).1
        rw [h0, norm_zero] at hn1; norm_num at hn1
      rw [InnerProductGeometry.angle_self hua_ne]
      simp
    | @cons a₁ b₁ c₁ hadj_ab W_rest ih =>
      simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons, mul_add]
      have ⟨hne_ab, F_ab, _, _, hx_F, hy_F⟩ := hadj_ab
      have hadj_1skel : C.P_can.oneSkeleton.Adj a₁.1 b₁.1 :=
        hSimp.adj_of_mem_facet hx_F hy_F (fun h ↦ hne_ab (Subtype.ext h))
      have heq_ab := (hsoddy_pair a₁ b₁ hne_ab).2 hadj_1skel
      have htri := InnerProductGeometry.angle_le_angle_add_angle (u_dir a₁) (u_dir b₁) (u_dir c₁)
      have hsub := hsin_half_subadd
        (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _)
        (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _)
        (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _) htri
      rw [heq_ab, mul_assoc] at hsub
      linarith
  obtain ⟨a₀, b₀, hadj_ab₀, hang_ab₀⟩ := hex_big
  change Real.pi / ((C.P_can.oneSkeleton.degree v : ℝ) + 1) ≤
    InnerProductGeometry.angle (u_dir a₀) (u_dir b₀) at hang_ab₀
  have ⟨hne_ab₀, F_0, _, _, ha₀_F, hb₀_F⟩ := hadj_ab₀
  have hadj_1skel₀ : C.P_can.oneSkeleton.Adj a₀.1 b₀.1 :=
    hSimp.adj_of_mem_facet ha₀_F hb₀_F (fun h ↦ hne_ab₀ (Subtype.ext h))
  have heq_ab₀ := (hsoddy_pair a₀ b₀ hne_ab₀).2 hadj_1skel₀
  have hdeg_v_le : C.P_can.oneSkeleton.degree v ≤ δ₀ :=
    (C.P_can.oneSkeleton.degree_le_maxDegree v).trans hdeg
  have hμ0_le : ∀ w ∈ ({a₀, b₀} : Finset ↥N_v), sphericalRingIter δ₀ R₀ 0 ≤ ξ w := by
    intro w hw
    have hsin_lb : Real.sin (Real.pi / (2 * ((δ₀ : ℝ) + 1))) ≤
        Real.sin (InnerProductGeometry.angle (u_dir a₀) (u_dir b₀) / 2) := by
      refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_
        (by linarith [InnerProductGeometry.angle_le_pi (u_dir a₀) (u_dir b₀)]) ?_
      · have hnn : (0 : ℝ) ≤ Real.pi / (2 * ((δ₀ : ℝ) + 1)) :=
          div_nonneg Real.pi_pos.le (by positivity)
        linarith [Real.pi_pos]
      · have h1 : Real.pi / (2 * ((δ₀ : ℝ) + 1)) ≤
            Real.pi / (2 * ((C.P_can.oneSkeleton.degree v : ℝ) + 1)) := by
          refine div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ?_
          have : (C.P_can.oneSkeleton.degree v : ℝ) ≤ (δ₀ : ℝ) := by exact_mod_cast hdeg_v_le
          linarith
        have h2 : Real.pi / (2 * ((C.P_can.oneSkeleton.degree v : ℝ) + 1)) =
            (Real.pi / ((C.P_can.oneSkeleton.degree v : ℝ) + 1)) / 2 := by
          rw [div_div, mul_comm]
        linarith
    rw [heq_ab₀] at hsin_lb
    have hRv_le : C.canVertexNormRatio v ≤ R₀ :=
      (C.canVertexNormRatio_le_canCircumradius v).trans hR_can
    rcases Finset.mem_insert.mp hw with hwa | hwb
    · rw [hwa]
      dsimp [sphericalRingIter]
      rw [div_le_iff₀ (one_pos.trans hR₀)]
      have hlt1 := hξ_lt1 b₀
      have hpos_a := hξ_pos a₀
      have hRv_pos := C.canVertexNormRatio_pos v
      have hprod_le : C.canVertexNormRatio v * ξ a₀ * ξ b₀ ≤ R₀ * ξ a₀ := by
        calc C.canVertexNormRatio v * ξ a₀ * ξ b₀
            ≤ C.canVertexNormRatio v * ξ a₀ * 1 :=
              mul_le_mul_of_nonneg_left hlt1.le (mul_pos hRv_pos hpos_a).le
          _ = C.canVertexNormRatio v * ξ a₀ := mul_one _
          _ ≤ R₀ * ξ a₀ := mul_le_mul_of_nonneg_right hRv_le hpos_a.le
      linarith
    · rw [Finset.mem_singleton.mp hwb]
      dsimp [sphericalRingIter]
      rw [div_le_iff₀ (one_pos.trans hR₀)]
      have hlt1 := hξ_lt1 a₀
      have hpos_b := hξ_pos b₀
      have hprod_le : C.canVertexNormRatio v * ξ a₀ * ξ b₀ ≤ R₀ * ξ b₀ := by
        calc C.canVertexNormRatio v * ξ a₀ * ξ b₀
            ≤ (R₀ * 1) * ξ b₀ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hRv_le hlt1.le (hξ_pos a₀).le (one_pos.trans hR₀).le) hpos_b.le
          _ = R₀ * ξ b₀ := by ring
      linarith
  have hind_step : ∀ (S_big : Finset ↥N_v) (μ : ℝ),
      0 < μ → 2 ≤ S_big.card → (∀ w ∈ S_big, μ ≤ ξ w) →
      (Finset.univ \ S_big).Nonempty →
      ∃ z_s ∈ Finset.univ \ S_big, μ ^ 2 / (2 * (δ₀ : ℝ)) ≤ ξ z_s := by
    intro S_big μ hμ_pos hS_card hS_lb hrem_ne
    obtain ⟨z_s, hzs_mem, hzs_max⟩ := (Finset.univ \ S_big).exists_max_image ξ hrem_ne
    have hzs_not : z_s ∉ S_big := (Finset.mem_sdiff.mp hzs_mem).2
    have hS_ne : S_big.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨W₀_1⟩ := hlink_conn.preconnected z_s hS_ne.choose
    obtain ⟨a₁, ha₁_S, W₁, hW₁_len, hW₁_darts⟩ :=
      first_hit_walk (vertexLinkGraph C.P_can v) S_big hzs_not hS_ne.choose_spec W₀_1
    have hSer_ne : (S_big.erase a₁).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem ha₁_S]; omega)
    let b₀_cand : {w : ↥N_v | w ≠ a₁} :=
      ⟨hSer_ne.choose, (Finset.mem_erase.mp hSer_ne.choose_spec).1⟩
    let zs_sub : {w : ↥N_v | w ≠ a₁} := ⟨z_s, fun h ↦ hzs_not (h ▸ ha₁_S)⟩
    let T_sub : Finset {w : ↥N_v | w ≠ a₁} :=
      Finset.univ.filter fun w ↦ w.1 ∈ S_big
    have hzs_not_sub : zs_sub ∉ T_sub := fun hm ↦ hzs_not (Finset.mem_filter.mp hm).2
    have hb₀_in_sub : b₀_cand ∈ T_sub :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.erase_subset _ _ hSer_ne.choose_spec⟩
    obtain ⟨W₀_2⟩ := (hdel_conn a₁).preconnected zs_sub b₀_cand
    obtain ⟨b₁_sub, hb₁_T, W₂_sub, hW₂_len_sub, hW₂_darts_sub⟩ :=
      first_hit_walk ((vertexLinkGraph C.P_can v).induce {w : ↥N_v | w ≠ a₁}) T_sub
        hzs_not_sub hb₀_in_sub W₀_2
    let b₁ : ↥N_v := b₁_sub.1
    have hb₁_S : b₁ ∈ S_big := (Finset.mem_filter.mp hb₁_T).2
    have hab₁_ne : a₁ ≠ b₁ := b₁_sub.2.symm
    let emb_a₁ : ((vertexLinkGraph C.P_can v).induce {w : ↥N_v | w ≠ a₁}) →g
        vertexLinkGraph C.P_can v :=
      (SimpleGraph.Embedding.induce {w : ↥N_v | w ≠ a₁}).toHom
    let W₂ : (vertexLinkGraph C.P_can v).Walk z_s b₁ := W₂_sub.map emb_a₁
    have hW₂_len : W₂.length < Fintype.card ↥N_v := by
      have hm : W₂.length = W₂_sub.length := W₂_sub.length_map emb_a₁
      have hcard_le : Fintype.card {w : ↥N_v | w ≠ a₁} ≤ Fintype.card ↥N_v :=
        Fintype.card_subtype_le _
      omega
    let W_tot : (vertexLinkGraph C.P_can v).Walk a₁ b₁ := W₁.reverse.append W₂
    have hdart_bound : ∀ d ∈ W_tot.darts, ξ d.fst * ξ d.snd ≤ ξ z_s := by
      intro d hd
      rw [SimpleGraph.Walk.darts_append, List.mem_append] at hd
      rcases hd with hd1 | hd2
      · rw [SimpleGraph.Walk.darts_reverse, List.mem_reverse, List.mem_map] at hd1
        obtain ⟨d', hd'_mem, rfl⟩ := hd1
        have hnot_S : d'.fst ∉ S_big := hW₁_darts d' hd'_mem
        have hle_zs : ξ d'.fst ≤ ξ z_s :=
          hzs_max d'.fst (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot_S⟩)
        have hlt1 := (hξ_lt1 d'.snd).le
        change ξ d'.snd * ξ d'.fst ≤ ξ z_s
        nlinarith [hξ_pos d'.fst, hξ_pos d'.snd]
      · change d ∈ (W₂_sub.map emb_a₁).darts at hd2
        rw [SimpleGraph.Walk.darts_map, List.mem_map] at hd2
        obtain ⟨d', hd'_mem, rfl⟩ := hd2
        have hnot_sub : d'.fst ∉ T_sub := hW₂_darts_sub d' hd'_mem
        have hnot_S : d'.fst.1 ∉ S_big := fun hm ↦
          hnot_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
        have hle_zs : ξ d'.fst.1 ≤ ξ z_s :=
          hzs_max d'.fst.1 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot_S⟩)
        have hlt1 := (hξ_lt1 d'.snd.1).le
        change ξ d'.fst.1 * ξ d'.snd.1 ≤ ξ z_s
        nlinarith [hξ_pos d'.fst.1, hξ_pos d'.snd.1]
    have hlb_sin := (hsoddy_pair a₁ b₁ hab₁_ne).1
    rw [mul_assoc] at hlb_sin
    have hub_sin := hwalk_soddy W_tot
    have hRv_pos := C.canVertexNormRatio_pos v
    have hsum_le : (W_tot.darts.map fun d ↦ ξ d.fst * ξ d.snd).sum ≤
        (W_tot.darts.length : ℝ) * ξ z_s := by
      have hlist_le : ∀ L : List (SimpleGraph.Dart (vertexLinkGraph C.P_can v)),
          (∀ d ∈ L, ξ d.fst * ξ d.snd ≤ ξ z_s) →
          (L.map fun d ↦ ξ d.fst * ξ d.snd).sum ≤ (L.length : ℝ) * ξ z_s := by
        intro L hL
        induction L with
        | nil => simp
        | cons d₀ L_tail ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have h0 := hL d₀ (by simp)
          have ht := ih (fun d hd ↦ hL d (List.mem_cons_of_mem _ hd))
          linarith
      exact hlist_le W_tot.darts hdart_bound
    have hlen_tot : (W_tot.darts.length : ℝ) ≤ 2 * (δ₀ : ℝ) := by
      rw [SimpleGraph.Walk.length_darts]
      dsimp [W_tot]
      rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
      have hcard_deg : Fintype.card ↥N_v = C.P_can.oneSkeleton.degree v := by
        rw [Fintype.card_coe, C.P_can.oneSkeleton.card_neighborFinset_eq_degree]
      have hW₁_len' : W₁.length < Fintype.card ↥N_v := hW₁_len
      have hle_2deg : W₁.length + W₂.length ≤ 2 * δ₀ := by omega
      exact_mod_cast hle_2deg
    have hprod_le : ξ a₁ * ξ b₁ ≤ 2 * (δ₀ : ℝ) * ξ z_s := by
      have h1 : C.canVertexNormRatio v * (ξ a₁ * ξ b₁) ≤
          C.canVertexNormRatio v * ((W_tot.darts.map fun d ↦ ξ d.fst * ξ d.snd).sum) := by
        linarith
      have h2 := le_of_mul_le_mul_left h1 hRv_pos
      have h3 : (W_tot.darts.length : ℝ) * ξ z_s ≤ 2 * (δ₀ : ℝ) * ξ z_s :=
        mul_le_mul_of_nonneg_right hlen_tot (hξ_pos z_s).le
      exact h2.trans (hsum_le.trans h3)
    have ha₁_μ : μ ≤ ξ a₁ := hS_lb a₁ ha₁_S
    have hb₁_μ : μ ≤ ξ b₁ := hS_lb b₁ hb₁_S
    have hμ2_le : μ ^ 2 ≤ ξ a₁ * ξ b₁ := by nlinarith
    refine ⟨z_s, hzs_mem, (div_le_iff₀ (by positivity)).mpr ?_⟩
    linarith
  have hiter_finset : ∀ k : ℕ,
      ∃ S_k : Finset ↥N_v, min (2 + k) (Fintype.card ↥N_v) ≤ S_k.card ∧
        ∀ w ∈ S_k, sphericalRingIter δ₀ R₀ k ≤ ξ w := by
    intro k
    induction k with
    | zero =>
      refine ⟨{a₀, b₀}, ?_, hμ0_le⟩
      rw [Finset.card_pair hne_ab₀]
      exact min_le_left _ _
    | succ k ih =>
      obtain ⟨S_k, hSk_card, hSk_lb⟩ := ih
      have hμk_pos := sphericalRingIter_pos hδ₀ hR₀ k
      have hμ_mono : sphericalRingIter δ₀ R₀ (k + 1) ≤ sphericalRingIter δ₀ R₀ k := by
        dsimp [sphericalRingIter]
        rw [div_le_iff₀ (by positivity)]
        have hlt1 : sphericalRingIter δ₀ R₀ k < 1 := by
          have hall_lt1 : ∀ m : ℕ, sphericalRingIter δ₀ R₀ m < 1 := by
            intro m
            induction m with
            | zero =>
              dsimp [sphericalRingIter]
              rw [div_lt_one (one_pos.trans hR₀)]
              exact (Real.sin_le_one _).trans_lt hR₀
            | succ m ihm =>
              dsimp [sphericalRingIter]
              have hm_pos := sphericalRingIter_pos hδ₀ hR₀ m
              have hδ6 : (6 : ℝ) ≤ 2 * (δ₀ : ℝ) := by
                have : (3 : ℝ) ≤ (δ₀ : ℝ) := by exact_mod_cast hδ₀
                linarith
              rw [div_lt_one (by linarith)]
              nlinarith
          exact hall_lt1 k
        have hδ6 : (6 : ℝ) ≤ 2 * (δ₀ : ℝ) := by
          have : (3 : ℝ) ≤ (δ₀ : ℝ) := by exact_mod_cast hδ₀
          linarith
        nlinarith
      by_cases hrem : (Finset.univ \ S_k).Nonempty
      · have hcard2 : 2 ≤ S_k.card := by
          have h2 : 2 ≤ Fintype.card ↥N_v := by
            have hsub : ({a₀, b₀} : Finset ↥N_v).card ≤
                (Finset.univ : Finset ↥N_v).card := Finset.card_le_univ _
            rw [Finset.card_pair hne_ab₀, Finset.card_univ] at hsub
            exact hsub
          omega
        obtain ⟨z_s, hzs_mem, hzs_lb⟩ :=
          hind_step S_k (sphericalRingIter δ₀ R₀ k) hμk_pos hcard2 hSk_lb hrem
        have hzs_not : z_s ∉ S_k := (Finset.mem_sdiff.mp hzs_mem).2
        refine ⟨insert z_s S_k, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hzs_not]
          omega
        · intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw_Sk
          · exact hzs_lb
          · exact hμ_mono.trans (hSk_lb w hw_Sk)
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hrem
        have hSk_eq : S_k = Finset.univ :=
          Finset.eq_univ_of_forall fun w ↦ hrem (Finset.mem_univ w)
        refine ⟨Finset.univ, by rw [Finset.card_univ]; exact min_le_right _ _, ?_⟩
        intro w _
        exact hμ_mono.trans (hSk_lb w (hSk_eq ▸ Finset.mem_univ w))
  obtain ⟨S_fin, hSfin_card, hSfin_lb⟩ := hiter_finset (δ₀ - 2)
  have hcard_Nv_le : Fintype.card ↥N_v ≤ δ₀ := by
    rw [Fintype.card_coe, C.P_can.oneSkeleton.card_neighborFinset_eq_degree]
    exact hdeg_v_le
  have hSfin_eq_univ : S_fin = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ]
    omega
  let u_sub : ↥N_v := ⟨u, (C.P_can.oneSkeleton.mem_neighborFinset v u).mpr hadj_vu⟩
  have hξ_u_lb : sphericalRingIter δ₀ R₀ (δ₀ - 2) ≤ ξ u_sub :=
    hSfin_lb u_sub (hSfin_eq_univ ▸ Finset.mem_univ u_sub)
  have hiter_nn : 0 ≤ sphericalRingIter δ₀ R₀ (δ₀ - 2) :=
    (sphericalRingIter_pos hδ₀ hR₀ (δ₀ - 2)).le
  have hsq_lb : (sphericalRingIter δ₀ R₀ (δ₀ - 2)) ^ 2 ≤ (ξ u_sub) ^ 2 :=
    pow_le_pow_left₀ hiter_nn hξ_u_lb 2
  have hξ_sq_eq : (ξ u_sub) ^ 2 = C.canTangentLen u / (C.canTangentLen v + C.canTangentLen u) :=
    Real.sq_sqrt (div_nonneg (C.canTangentLen_pos u).le
      (add_pos (C.canTangentLen_pos v) (C.canTangentLen_pos u)).le)
  rw [hξ_sq_eq] at hsq_lb
  have hfrac_le : C.canTangentLen u / (C.canTangentLen v + C.canTangentLen u) ≤
      C.canTangentLen u / C.canTangentLen v :=
    div_le_div_of_nonneg_left (C.canTangentLen_pos u).le (C.canTangentLen_pos v)
      (by linarith [C.canTangentLen_pos u])
  exact hsq_lb.trans hfrac_le

/-- Homogeneous degree-$0$ simplex stiffness identity (`eq:ring-conductance-identity`) and
two-sided bounds `[√3, √3 * sphericalRingConst δ₀ R₀ ^ 2]`. -/
private theorem spherical_ring_cell_stiffness {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P)
    (hseg : C.HasEdgeSegmentTangency) (hSimp : IsSimplicialPolytope C.P_can)
    {δ₀ : ℕ} (hδ₀ : 3 ≤ δ₀) {R₀ : ℝ} (hR₀ : 1 < R₀)
    (hpart2 : ∀ ⦃u v : C.P_can.Vertex⦄, C.P_can.oneSkeleton.Adj u v →
      C.canTangentLen u / C.canTangentLen v ≤ sphericalRingConst δ₀ R₀)
    (T : PullingTriangulation C.P_can) (c : T.Cell) :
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
      Real.sqrt 3 * sphericalRingConst δ₀ R₀ ^ 2 := by
  dsimp only
  set σ := T.simplex c
  set u₀ := T.cellVertex c 0
  set u₁ := T.cellVertex c 1
  set u₂ := T.cellVertex c 2
  set t₀ := C.canTangentLen u₀
  set t₁ := C.canTangentLen u₁
  set t₂ := C.canTangentLen u₂
  have ht₀_pos := C.canTangentLen_pos u₀
  have ht₁_pos := C.canTangentLen_pos u₁
  have ht₂_pos := C.canTangentLen_pos u₂
  have hadj01 : C.P_can.oneSkeleton.Adj u₀ u₁ :=
    hSimp.adj_of_mem_facet (T.cellVertex_mem_facet c 0) (T.cellVertex_mem_facet c 1)
      ((T.cellVertex_injective c).ne (by decide))
  have hadj12 : C.P_can.oneSkeleton.Adj u₁ u₂ :=
    hSimp.adj_of_mem_facet (T.cellVertex_mem_facet c 1) (T.cellVertex_mem_facet c 2)
      ((T.cellVertex_injective c).ne (by decide))
  have hadj20 : C.P_can.oneSkeleton.Adj u₂ u₀ :=
    hSimp.adj_of_mem_facet (T.cellVertex_mem_facet c 2) (T.cellVertex_mem_facet c 0)
      ((T.cellVertex_injective c).ne (by decide))
  have hl01 : ‖σ.vertex 0 - σ.vertex 1‖ = C.r_mid * (t₀ + t₁) :=
    (pullingCell_vertex_dist_eq C.P_can T c 0 1).trans
      (C.edge_len_eq_r_mid_mul_add_canTangentLen hseg hadj01)
  have hl12 : ‖σ.vertex 1 - σ.vertex 2‖ = C.r_mid * (t₁ + t₂) :=
    (pullingCell_vertex_dist_eq C.P_can T c 1 2).trans
      (C.edge_len_eq_r_mid_mul_add_canTangentLen hseg hadj12)
  have hl20 : ‖σ.vertex 2 - σ.vertex 0‖ = C.r_mid * (t₂ + t₀) :=
    (pullingCell_vertex_dist_eq C.P_can T c 2 0).trans
      (C.edge_len_eq_r_mid_mul_add_canTangentLen hseg hadj20)
  have hvol_eq : simplexVolume σ =
      C.r_mid ^ 2 * Real.sqrt ((t₀ + t₁ + t₂) * t₀ * t₁ * t₂) := by
    have hvol_sin := triangle_simplexVolume_eq_half_sin σ
      (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
    set vec_a := σ.vertex 0 - σ.vertex 2
    set vec_b := σ.vertex 1 - σ.vertex 2
    have hna : ‖vec_a‖ = C.r_mid * (t₂ + t₀) := by
      dsimp [vec_a]; rw [norm_sub_rev, hl20]
    have hnb : ‖vec_b‖ = C.r_mid * (t₁ + t₂) := hl12
    have hnab : ‖vec_a - vec_b‖ = C.r_mid * (t₀ + t₁) := by
      rw [show vec_a - vec_b = σ.vertex 0 - σ.vertex 1 by dsimp [vec_a, vec_b]; abel, hl01]
    have h2in : 2 * ⟪vec_a, vec_b⟫ = ‖vec_a‖ ^ 2 + ‖vec_b‖ ^ 2 - ‖vec_a - vec_b‖ ^ 2 := by
      have := norm_sub_sq_real vec_a vec_b; linarith
    have hsin_prod := InnerProductGeometry.sin_angle_mul_norm_mul_norm vec_a vec_b
    have hvol_sq :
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
    have h16_vol : (4 * simplexVolume σ) ^ 2 =
        16 * C.r_mid ^ 4 * ((t₀ + t₁ + t₂) * t₀ * t₁ * t₂) := by
      have h4 : (4 * simplexVolume σ) ^ 2 = 4 * (2 * simplexVolume σ) ^ 2 := by ring
      rw [h4, hvol_sq]
      have halg : 4 * (‖vec_a‖ ^ 2 * ‖vec_b‖ ^ 2 - ⟪vec_a, vec_b⟫ ^ 2) =
          4 * ‖vec_a‖ ^ 2 * ‖vec_b‖ ^ 2 - (2 * ⟪vec_a, vec_b⟫) ^ 2 := by ring
      rw [halg, h2in, hna, hnb, hnab]
      ring
    have hrhs_sq : 16 * C.r_mid ^ 4 * ((t₀ + t₁ + t₂) * t₀ * t₁ * t₂) =
        (4 * (C.r_mid ^ 2 * Real.sqrt ((t₀ + t₁ + t₂) * t₀ * t₁ * t₂))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hrhs_sq] at h16_vol
    have hnn_lhs : 0 ≤ 4 * simplexVolume σ :=
      mul_nonneg (by norm_num) (simplexVolume_pos σ).le
    have hnn_rhs : 0 ≤ 4 * (C.r_mid ^ 2 * Real.sqrt ((t₀ + t₁ + t₂) * t₀ * t₁ * t₂)) :=
      mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    have h4eq := (sq_eq_sq₀ hnn_lhs hnn_rhs).mp h16_vol
    linarith
  have hcot_sum := triangle_area_sum_inv_altitude_sq_eq_sum_cot σ
  have hcot_k : ∀ {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k),
      Real.cot (triangleOppositeAngle σ i j k) =
        (‖σ.vertex i - σ.vertex k‖ ^ 2 + ‖σ.vertex j - σ.vertex k‖ ^ 2 -
          ‖σ.vertex i - σ.vertex j‖ ^ 2) / (4 * simplexVolume σ) := by
    intro i j k hij hik hjk
    have hvol_k := triangle_simplexVolume_eq_half_sin σ hij hik hjk
    have hcos_k := InnerProductGeometry.cos_angle_mul_norm_mul_norm
      (σ.vertex i - σ.vertex k) (σ.vertex j - σ.vertex k)
    have h2in_k : 2 * ⟪σ.vertex i - σ.vertex k, σ.vertex j - σ.vertex k⟫ =
        ‖σ.vertex i - σ.vertex k‖ ^ 2 + ‖σ.vertex j - σ.vertex k‖ ^ 2 -
          ‖σ.vertex i - σ.vertex j‖ ^ 2 := by
      have h := norm_sub_sq_real (σ.vertex i - σ.vertex k) (σ.vertex j - σ.vertex k)
      rw [show (σ.vertex i - σ.vertex k) - (σ.vertex j - σ.vertex k) =
        σ.vertex i - σ.vertex j by abel] at h
      linarith
    have hu_pos : 0 < ‖σ.vertex i - σ.vertex k‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (σ.vertex_injective.ne hik))
    have hw_pos : 0 < ‖σ.vertex j - σ.vertex k‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr (σ.vertex_injective.ne hjk))
    have hsin_pos : 0 < Real.sin (triangleOppositeAngle σ i j k) :=
      sin_triangleOppositeAngle_pos σ hij hik hjk
    rw [Real.cot_eq_cos_div_sin, hvol_k]
    change Real.cos (InnerProductGeometry.angle _ _) /
        Real.sin (triangleOppositeAngle σ i j k) = _
    have hcos_div : Real.cos (InnerProductGeometry.angle (σ.vertex i - σ.vertex k)
          (σ.vertex j - σ.vertex k)) =
        ⟪σ.vertex i - σ.vertex k, σ.vertex j - σ.vertex k⟫ /
          (‖σ.vertex i - σ.vertex k‖ * ‖σ.vertex j - σ.vertex k‖) := by
      rw [eq_div_iff (mul_pos hu_pos hw_pos).ne']
      exact hcos_k
    rw [hcos_div]
    field_simp [hu_pos.ne', hw_pos.ne', hsin_pos.ne']
    linarith
  have hid_exact : simplexVolume σ * (∑ r : Fin 3, (simplexAltitude σ r)⁻¹ ^ 2) =
      ((t₀ + t₁) ^ 2 + (t₁ + t₂) ^ 2 + (t₂ + t₀) ^ 2) /
        (4 * Real.sqrt ((t₀ + t₁ + t₂) * t₀ * t₁ * t₂)) := by
    rw [hcot_sum,
      hcot_k (by decide) (by decide) (by decide),
      hcot_k (by decide) (by decide) (by decide),
      hcot_k (by decide) (by decide) (by decide),
      norm_sub_rev (σ.vertex 1) (σ.vertex 0),
      norm_sub_rev (σ.vertex 0) (σ.vertex 2),
      norm_sub_rev (σ.vertex 2) (σ.vertex 1),
      hl01, hl12, hl20, ← add_div, ← add_div, hvol_eq]
    have hrad_pos : 0 < Real.sqrt ((t₀ + t₁ + t₂) * t₀ * t₁ * t₂) :=
      Real.sqrt_pos.mpr (by positivity)
    have hr2_pos : 0 < C.r_mid ^ 2 := sq_pos_of_pos C.r_mid_pos
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hlb_sqrt3 : Real.sqrt 3 ≤
      ((t₀ + t₁) ^ 2 + (t₁ + t₂) ^ 2 + (t₂ + t₀) ^ 2) /
        (4 * Real.sqrt ((t₀ + t₁ + t₂) * t₀ * t₁ * t₂)) := by
    have hrad_pos : 0 < Real.sqrt ((t₀ + t₁ + t₂) * t₀ * t₁ * t₂) :=
      Real.sqrt_pos.mpr (by positivity)
    rw [le_div_iff₀ (mul_pos (by norm_num) hrad_pos)]
    have hsq_le : (Real.sqrt 3 * (4 * Real.sqrt ((t₀ + t₁ + t₂) * t₀ * t₁ * t₂))) ^ 2 ≤
        ((t₀ + t₁) ^ 2 + (t₁ + t₂) ^ 2 + (t₂ + t₀) ^ 2) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
        Real.sq_sqrt (by positivity)]
      have hsos : ((t₀ + t₁) ^ 2 + (t₁ + t₂) ^ 2 + (t₂ + t₀) ^ 2) ^ 2 -
          3 * (16 * ((t₀ + t₁ + t₂) * t₀ * t₁ * t₂)) =
          2 * (((t₀ + t₁) ^ 2 - (t₁ + t₂) ^ 2) ^ 2 +
            ((t₁ + t₂) ^ 2 - (t₂ + t₀) ^ 2) ^ 2 +
            ((t₂ + t₀) ^ 2 - (t₀ + t₁) ^ 2) ^ 2) := by ring
      nlinarith [sq_nonneg ((t₀ + t₁) ^ 2 - (t₁ + t₂) ^ 2),
        sq_nonneg ((t₁ + t₂) ^ 2 - (t₂ + t₀) ^ 2),
        sq_nonneg ((t₂ + t₀) ^ 2 - (t₀ + t₁) ^ 2)]
    exact le_of_sq_le_sq hsq_le (by positivity)
  have hub_ring :
      ((t₀ + t₁) ^ 2 + (t₁ + t₂) ^ 2 + (t₂ + t₀) ^ 2) /
        (4 * Real.sqrt ((t₀ + t₁ + t₂) * t₀ * t₁ * t₂)) ≤
      Real.sqrt 3 * sphericalRingConst δ₀ R₀ ^ 2 := by
    set t_min := min t₀ (min t₁ t₂)
    have ht_min_pos : 0 < t_min := lt_min ht₀_pos (lt_min ht₁_pos ht₂_pos)
    have ht0_ge : t_min ≤ t₀ := min_le_left _ _
    have ht1_ge : t_min ≤ t₁ := (min_le_right _ _).trans (min_le_left _ _)
    have ht2_ge : t_min ≤ t₂ := (min_le_right _ _).trans (min_le_right _ _)
    have hκ_ge1 : 1 ≤ sphericalRingConst δ₀ R₀ := (one_lt_sphericalRingConst hδ₀ hR₀).le
    have ht_ub : ∀ z : Fin 3,
        C.canTangentLen (T.cellVertex c z) ≤ sphericalRingConst δ₀ R₀ * t_min := by
      intro z
      have hmin_eq : t_min = t₀ ∨ t_min = t₁ ∨ t_min = t₂ := by
        dsimp only [t_min]
        rcases min_choice t₁ t₂ with h1 | h2
        · rw [h1]
          rcases min_choice t₀ t₁ with h0 | h1'
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1')
        · rw [h2]
          rcases min_choice t₀ t₂ with h0 | h2'
          · exact Or.inl h0
          · exact Or.inr (Or.inr h2')
      have hpair_ub : ∀ i j : Fin 3,
          C.canTangentLen (T.cellVertex c i) ≤
            sphericalRingConst δ₀ R₀ * C.canTangentLen (T.cellVertex c j) := by
        intro i j
        by_cases hij : i = j
        · subst hij
          nlinarith [C.canTangentLen_pos (T.cellVertex c i)]
        · have hadj_ij : C.P_can.oneSkeleton.Adj (T.cellVertex c i) (T.cellVertex c j) :=
            hSimp.adj_of_mem_facet (T.cellVertex_mem_facet c i) (T.cellVertex_mem_facet c j)
              ((T.cellVertex_injective c).ne hij)
          exact (div_le_iff₀ (C.canTangentLen_pos (T.cellVertex c j))).mp (hpart2 hadj_ij)
      rcases hmin_eq with hm0 | hm1 | hm2
      · rw [hm0]; exact hpair_ub z 0
      · rw [hm1]; exact hpair_ub z 1
      · rw [hm2]; exact hpair_ub z 2
    exact v3_ring_conductance_upper_bound ht_min_pos ht0_ge ht1_ge ht2_ge
      (ht_ub 0) (ht_ub 1) (ht_ub 2)
  exact ⟨hid_exact, hid_exact ▸ hlb_sqrt3, hid_exact ▸ hub_ring⟩

/-- **Spherical Ring Lemma & Canonical Conductance Comparability (`thm_spherical_ring_lemma`,
`AlexandrovSpectralPolytopes-2026.tex` L1100–1110, L1135–1156)**:
for any canonical realization `C : CanonicalMidsphere3 P` with `HasEdgeSegmentTangency C`,
`IsSimplicialPolytope C.P_can`, maximum degree `C.P_can.oneSkeleton.maxDegree ≤ δ₀` (`3 ≤ δ₀`), and
`C.canCircumradius ≤ R₀` (`1 < R₀`):
1. Every vertex cap angular radius satisfies
   `C.canCapAngle v ≤ Real.arctan (Real.sqrt (R₀ ^ 2 - 1)) < Real.pi / 2`;
2. **Spherical Ring Lemma**: for every adjacent pair `u ~ v` in `C.P_can.oneSkeleton`,
   `C.canTangentLen u / C.canTangentLen v ≤ sphericalRingConst δ₀ R₀`;
3. **Homogeneous Degree-$0$ Simplex Stiffness Identity (`eq:ring-conductance-identity`)**:
   for every pulling triangulation `T : PullingTriangulation C.P_can` and every cell `c : T.Cell`
   with vertices `(u, v, w) = (T.cellVertex c 0, T.cellVertex c 1, T.cellVertex c 2)`,
   `simplexVolume (T.simplex c) * ∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2 =
     ((t_u + t_v)^2 + (t_v + t_w)^2 + (t_w + t_u)^2) / (4 * √((t_u + t_v + t_w) t_u t_v t_w))
     ∈ [√3, √3 * sphericalRingConst δ₀ R₀ ^ 2]`;
4. **Uniform Edgewise Conductance Comparability**: for every `T : PullingTriangulation C.P_can`
   and every edge `Adj u v` in `C.P_can.oneSkeleton`, both `routedConductance C.P_can T u v` and
   `orbitAvgConductance C.P_can T u v` satisfy
   `2 / Real.sqrt 3 ≤ (boundaryArea C.P_can).toReal * c_{uv} ≤
     (2 / Real.sqrt 3) * sphericalRingConst δ₀ R₀ ^ 2`. -/
theorem thm_spherical_ring_lemma {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P)
    (hseg : C.HasEdgeSegmentTangency) (hSimp : IsSimplicialPolytope C.P_can)
    {δ₀ : ℕ} (hδ₀ : 3 ≤ δ₀) (hdeg : C.P_can.oneSkeleton.maxDegree ≤ δ₀)
    {R₀ : ℝ} (hR₀ : 1 < R₀) (hR_can : C.canCircumradius ≤ R₀) :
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
      2 / Real.sqrt 3 ≤ (boundaryArea C.P_can).toReal * orbitAvgConductance C.P_can T u v ∧
      (boundaryArea C.P_can).toReal * orbitAvgConductance C.P_can T u v ≤
        (2 / Real.sqrt 3) * sphericalRingConst δ₀ R₀ ^ 2) := by
  have hpart1 : ∀ v : C.P_can.Vertex,
      C.canCapAngle v ≤ Real.arctan (Real.sqrt (R₀ ^ 2 - 1)) ∧
      Real.arctan (Real.sqrt (R₀ ^ 2 - 1)) < Real.pi / 2 := by
    intro v
    refine ⟨Real.arctan_mono (Real.sqrt_le_sqrt ?_), Real.arctan_lt_pi_div_two _⟩
    have hv_le : C.canVertexNormRatio v ≤ R₀ :=
      (C.canVertexNormRatio_le_canCircumradius v).trans hR_can
    have hv_pos := (C.canVertexNormRatio_pos v).le
    nlinarith
  have hpart2 : ∀ ⦃u v : C.P_can.Vertex⦄, C.P_can.oneSkeleton.Adj u v →
      C.canTangentLen u / C.canTangentLen v ≤ sphericalRingConst δ₀ R₀ := by
    intro u v hadj_uv
    have hlb := spherical_ring_ratio_lower C hseg hSimp hδ₀ hdeg hR₀ hR_can hadj_uv
    have hpos_it := sq_pos_of_pos (sphericalRingIter_pos hδ₀ hR₀ (δ₀ - 2))
    have hinv := inv_anti₀ hpos_it hlb
    rwa [inv_div] at hinv
  have hpart3 := spherical_ring_cell_stiffness C hseg hSimp hδ₀ hR₀ hpart2
  refine ⟨hpart1, hpart2, hpart3, fun T u v hadj_uv ↦ ?_⟩
  have hrouted_bounds : ∀ ⦃a b : C.P_can.Vertex⦄, C.P_can.oneSkeleton.Adj a b →
      2 / Real.sqrt 3 ≤ (boundaryArea C.P_can).toReal * routedConductance C.P_can T a b ∧
      (boundaryArea C.P_can).toReal * routedConductance C.P_can T a b ≤
        (2 / Real.sqrt 3) * sphericalRingConst δ₀ R₀ ^ 2 := by
    intro a b hadj_ab
    have hA_pos : 0 < (boundaryArea C.P_can).toReal := T.boundaryArea_toReal_pos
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
        Finset.univ.image (T.cellVertex c) = (T.cellFacet c).vertices := by
      intro c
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
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            dsimp [p₀]
            split_ifs with hlt
            · exact hlt
            · exact lt_of_le_of_ne (le_of_not_gt hlt) hij_ne.symm
          have hp₀_eq : s(T.cellVertex c p₀.1, T.cellVertex c p₀.2) = s(a, b) := by
            dsimp [p₀]
            split_ifs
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
                  omega
              simp [hne_s]
            rw [hrest0, add_zero]
          rw [hsum1, mul_one]
          push_cast
          calc (boundaryArea C.P_can).toReal *
                (simplexVolume (T.simplex c) / (3 * (boundaryArea C.P_can).toReal) *
                  ∑ w : Fin 3, (simplexAltitude (T.simplex c) w)⁻¹ ^ 2)
              = ((boundaryArea C.P_can).toReal / (3 * (boundaryArea C.P_can).toReal)) *
                  (simplexVolume (T.simplex c) *
                    ∑ w : Fin 3, (simplexAltitude (T.simplex c) w)⁻¹ ^ 2) := by ring
            _ = (1 / 3 : ℝ) *
                  (simplexVolume (T.simplex c) *
                    ∑ w : Fin 3, (simplexAltitude (T.simplex c) w)⁻¹ ^ 2) := by
                rw [show (boundaryArea C.P_can).toReal / (3 * (boundaryArea C.P_can).toReal) =
                  1 / 3 by field_simp [hA_pos.ne']]
        · simp only [hc_in, ↓reduceIte]
          have hsum0 : (∑ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p ↦ p.1 < p.2),
              if s(T.cellVertex c p.1, T.cellVertex c p.2) = s(a, b) then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun p _ ↦ ?_
            have hne_s : s(T.cellVertex c p.1, T.cellVertex c p.2) ≠ s(a, b) := by
              intro heq
              apply hc_in
              rw [Finset.mem_filter]
              refine ⟨Finset.mem_univ c, ?_⟩
              rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact ⟨T.cellVertex_mem_facet c p.1, T.cellVertex_mem_facet c p.2⟩
              · exact ⟨T.cellVertex_mem_facet c p.2, T.cellVertex_mem_facet c p.1⟩
            simp [hne_s]
          rw [hsum0, mul_zero, mul_zero]
      rw [Finset.sum_congr rfl fun c _ ↦ hterm c, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext c
      simp
    rw [hrouted_eq]
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    refine ⟨?_, ?_⟩
    · calc 2 / Real.sqrt 3
          = (2 : ℝ) * ((1 / 3 : ℝ) * Real.sqrt 3) := by
              field_simp [hsqrt3_pos.ne']
              nlinarith [hsq3]
        _ = ∑ _c ∈ S_cell, (1 / 3 : ℝ) * Real.sqrt 3 := by
              rw [Finset.sum_const, hScell_card, nsmul_eq_mul]; norm_num
        _ ≤ ∑ c ∈ S_cell, (1 / 3 : ℝ) *
              (simplexVolume (T.simplex c) *
                ∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2) :=
            Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hpart3 T c).2.1 (by norm_num)
    · calc ∑ c ∈ S_cell, (1 / 3 : ℝ) *
              (simplexVolume (T.simplex c) *
                ∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2)
          ≤ ∑ _c ∈ S_cell, (1 / 3 : ℝ) * (Real.sqrt 3 * sphericalRingConst δ₀ R₀ ^ 2) :=
            Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (hpart3 T c).2.2 (by norm_num)
        _ = (2 : ℝ) * ((1 / 3 : ℝ) * (Real.sqrt 3 * sphericalRingConst δ₀ R₀ ^ 2)) := by
              rw [Finset.sum_const, hScell_card, nsmul_eq_mul]; norm_num
        _ = (2 / Real.sqrt 3) * sphericalRingConst δ₀ R₀ ^ 2 := by
              field_simp [hsqrt3_pos.ne']
              nlinarith [hsq3]
  obtain ⟨hlb_uv, hub_uv⟩ := hrouted_bounds hadj_uv
  have hcard_aut_pos : 0 < (Fintype.card (PolytopeSymmetry C.P_can) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have horbit_eq : (boundaryArea C.P_can).toReal * orbitAvgConductance C.P_can T u v =
      (Fintype.card (PolytopeSymmetry C.P_can) : ℝ)⁻¹ *
        ∑ g : PolytopeSymmetry C.P_can,
          (boundaryArea C.P_can).toReal *
            routedConductance C.P_can T (g.toPerm.symm u) (g.toPerm.symm v) := by
    unfold orbitAvgConductance pushedConductance
    calc (boundaryArea C.P_can).toReal *
          ((Fintype.card (PolytopeSymmetry C.P_can) : ℝ)⁻¹ *
            ∑ g : PolytopeSymmetry C.P_can,
              routedConductance C.P_can T (g.toPerm.symm u) (g.toPerm.symm v))
        = (Fintype.card (PolytopeSymmetry C.P_can) : ℝ)⁻¹ *
            ((boundaryArea C.P_can).toReal *
              ∑ g : PolytopeSymmetry C.P_can,
                routedConductance C.P_can T (g.toPerm.symm u) (g.toPerm.symm v)) := by ring
      _ = _ := by rw [Finset.mul_sum]
  have hadj_symm : ∀ g : PolytopeSymmetry C.P_can,
      C.P_can.oneSkeleton.Adj (g.toPerm.symm u) (g.toPerm.symm v) :=
    fun g ↦ ((g⁻¹).toPerm_adj_iff u v).mpr hadj_uv
  refine ⟨hlb_uv, hub_uv, ?_, ?_⟩
  · rw [horbit_eq]
    calc 2 / Real.sqrt 3
        = (Fintype.card (PolytopeSymmetry C.P_can) : ℝ)⁻¹ *
            ∑ _g : PolytopeSymmetry C.P_can, (2 / Real.sqrt 3) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            inv_mul_cancel_left₀ hcard_aut_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun g _ ↦ (hrouted_bounds (hadj_symm g)).1)
            (inv_nonneg.mpr hcard_aut_pos.le)
  · rw [horbit_eq]
    calc _ ≤ (Fintype.card (PolytopeSymmetry C.P_can) : ℝ)⁻¹ *
            ∑ _g : PolytopeSymmetry C.P_can,
              ((2 / Real.sqrt 3) * sphericalRingConst δ₀ R₀ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun g _ ↦ (hrouted_bounds (hadj_symm g)).2)
            (inv_nonneg.mpr hcard_aut_pos.le)
      _ = (2 / Real.sqrt 3) * sphericalRingConst δ₀ R₀ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            inv_mul_cancel_left₀ hcard_aut_pos.ne']

end RoughRicciPolytopes

end



