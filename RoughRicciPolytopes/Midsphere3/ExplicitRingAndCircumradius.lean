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

public import Mathlib.Data.Nat.Fib.Basic
public import RoughRicciPolytopes.Midsphere3.CanonicalTauAndTentacles
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-!
# Explicit Fibonacci Ring Lemma, Stereographic Neighbor Identities, and Bounded Circumradius

This module formalizes Section 3 (`lem:cap-packing-dual-cover`, `lem:explicit-horocycle-ring`,
`rem:ring-lemma-elementary-selfcontained`, and `thm:canonical-midsphere-ring-circumradius`, i.e.,
DCG MainTheorem A) of `AlexandrovSpectralPolytopes-DCG-2026.tex` (L640–913):

1. **Primal-Dual Cap Packings and Stereographic Neighbor Identities (`lem_cap_packing_dual_cover`,
   DCG Lemma 6)**:
   rescaled stereographic projection `rescaledStereoProj` (`r_v = tan(α_v / 2)`) and its inverse
   `invRescaledStereoProj`, cyclic neighbor disk packing `B_i' ⊆ closedBall 0 1` with cyclic gaps
   `Δθ_i ∈ (0, π)` summing to `2π`, exact ratio formula
   `x_i = ρ_i' / (1 - ρ_i') = sin α_{w_i} / sin(α_v + α_{w_i})` and
   `x_i = t_{w_i} √(1 + t_v^2) / (t_v + t_{w_i})`,
   pairwise gap bound `sin^2((θ_j - θ_i) / 2) ≥ x_i x_j` (equality at adjacent edges), exact
   tangency radius `1 - |q_i|^2 = 4 x_i x_{i+1} / (2 x_i x_{i+1} + x_i + x_{i+1})`, and dual-cap
   area upper bound `H^2(U_F) ≤ 2π r_in(F)^2 ≤ (2π / 3) min{t_u^2 + t_v^2 + t_w^2, t_max^2}`.
2. **Sharp Hansen–Aharonov Euclidean Ring Lemma & Explicit Horocycle Ring Lemma
   (`thm_hansen_aharonov_euclidean_ring_lemma`, `xMinExplicit`, `lem_explicit_horocycle_ring`,
   `rem_ring_lemma_elementary_selfcontained`, DCG Lemma 7 & Remark 8)**:
   elementary horocycle induction `u_j ≤ ∏_{m=1}^{k-3}(1 + √m)`, sharp Fibonacci horocycle
   adjacent-pair bound `u_r^2 + u_{r+1}^2 ≤ F_{2k - 3}`, unconditional sharp Euclidean Ring Lemma
   `r_j ≥ r_0 / (F_{2k - 3} - 1)`, and Cayley + Möbius inversion proof of `x_i ≥ xMinExplicit δ₀ X`.
3. **DCG MainTheorem A (`thm_canonical_midsphere_ring_circumradius`)**:
   universal cap-packing inequalities, explicit Fibonacci spherical Ring Lemma
   `t_u / t_v ≤ kappaRingExplicit δ₀ R₀`, and **unconditional** uniform bounded-degree circumradius
   bound `C.canCircumradius ≤ rMaxBoundedDegree δ₀` and edgewise ratio bound
   `t_u / t_v ≤ kappaRingUncond δ₀` with zero `R₀` hypothesis.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter AffineSubspace
open scoped Classical ENNReal NNReal BigOperators RealInnerProductSpace Topology Sym2

namespace RoughRicciPolytopes

/-! ### 0. Escalated Tier-`T0` Algebraic, Polynomial, and Fibonacci Helper Lemmas -/

-- tier: T0
theorem dcg_stereo_tangency_radius_alg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 - (x + y - 2 * x * y) / (x + y + 2 * x * y) =
      4 * x * y / (2 * x * y + x + y) ∧
    4 * x * y / (2 * x * y + x + y) = 4 / (2 + x⁻¹ + y⁻¹) := by
  have hd1 : x + y + 2 * x * y ≠ 0 := by positivity
  have hd2 : 2 * x * y + x + y ≠ 0 := by positivity
  have hd3 : 2 + x⁻¹ + y⁻¹ ≠ 0 := by positivity
  constructor
  · field_simp [hd1, hd2]
    ring
  · field_simp [hx.ne', hy.ne', hd2, hd3]
    ring

-- tier: T0
theorem dcg_dual_cap_amgm_bound {a b c M : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (haM : a ≤ M) (hbM : b ≤ M) (hcM : c ≤ M) :
    3 * (a * b * c) ≤ (a + b + c) * min (a ^ 2 + b ^ 2 + c ^ 2) (M ^ 2) := by
  have h1 : 3 * (a * b * c) ≤ (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) := by
    have hsos : (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) - 3 * (a * b * c) =
        (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 2 +
          (a ^ 2 * b + a * b ^ 2 + b ^ 2 * c + b * c ^ 2 + c ^ 2 * a + c * a ^ 2) := by ring
    have hnn : 0 ≤ (a + b + c) * (a ^ 2 + b ^ 2 + c ^ 2) - 3 * (a * b * c) := by
      rw [hsos]; positivity
    linarith
  have h2 : 3 * (a * b * c) ≤ (a + b + c) * M ^ 2 := by
    have hab : a * b ≤ M ^ 2 := by nlinarith
    have hbc : b * c ≤ M ^ 2 := by nlinarith
    have hca : c * a ≤ M ^ 2 := by nlinarith
    nlinarith
  exact le_min h1 h2 |> fun h ↦ by rwa [← mul_min_of_nonneg _ _ (by linarith : 0 ≤ a + b + c)] at h

-- tier: T0
theorem dcg_fib_two_mul_sub_three_ge_two {k : ℕ} (hk : 3 ≤ k) :
    2 ≤ Nat.fib (2 * k - 3) := by
  have h3 : 3 ≤ 2 * k - 3 := by omega
  have hmono : Nat.fib 3 ≤ Nat.fib (2 * k - 3) := Nat.fib_mono h3
  have hfib3 : Nat.fib 3 = 2 := by decide
  omega

-- tier: T0
theorem dcg_fib_sq_add_sq_eq {n : ℕ} (hn : 1 ≤ n) :
    Nat.fib n ^ 2 + Nat.fib (n - 1) ^ 2 = Nat.fib (2 * n - 1) := by
  have hgen : ∀ a b : ℕ,
      Nat.fib (a + b + 1) = Nat.fib a * Nat.fib b + Nat.fib (a + 1) * Nat.fib (b + 1) := by
    intro a b
    induction b generalizing a with
    | zero => simp [Nat.fib_zero, Nat.fib_one]
    | succ b ih =>
      have h1 : a + (b + 1) + 1 = (a + 1) + b + 1 := by omega
      rw [h1, ih (a + 1), Nat.fib_add_two, Nat.fib_add_two]
      ring
  have hspec := hgen (n - 1) (n - 1)
  have hidx1 : (n - 1) + (n - 1) + 1 = 2 * n - 1 := by omega
  have hidx2 : (n - 1) + 1 = n := by omega
  rw [hidx1, hidx2] at hspec
  linarith [sq (Nat.fib n), sq (Nat.fib (n - 1))]

-- tier: T0
theorem dcg_crossing_index_W_lt {a b u v W : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a * b < 1)
    (hu : 0 < u) (hv : 0 < v) (hW : 0 < W)
    (hsum : a + b = W / (u * v)) (h1 : W / u ^ 2 < a ^ 2 + 1) (h2 : W / v ^ 2 < b ^ 2 + 1) :
    W < u ^ 2 + v ^ 2 := by
  have hb_lt : b < u / v := by
    have hm1 : b * (W / u ^ 2) < b * (a ^ 2 + 1) := mul_lt_mul_of_pos_left h1 hb
    have hm2 : b * (a ^ 2 + 1) ≤ a + b := by
      have : b * (a ^ 2 + 1) = a * (a * b) + b := by ring
      rw [this]; nlinarith
    have hm3 : b * (W / u ^ 2) < W / (u * v) := by linarith
    have hrew : b * (W / u ^ 2) = (W / u) * (b / u) := by ring
    have hrew2 : W / (u * v) = (W / u) * (1 / v) := by ring
    rw [hrew, hrew2] at hm3
    have hbu : b / u < 1 / v := lt_of_mul_lt_mul_left hm3 (div_pos hW hu).le
    rw [div_lt_div_iff₀ hu hv] at hbu
    exact (lt_div_iff₀ hv).mpr (by linarith)
  have ha_lt : a < v / u := by
    rcases ha.eq_or_lt with rfl | ha_pos
    · exact div_pos hv hu
    · have hm1 : a * (W / v ^ 2) < a * (b ^ 2 + 1) := mul_lt_mul_of_pos_left h2 ha_pos
      have hm2 : a * (b ^ 2 + 1) ≤ a + b := by
        have : a * (b ^ 2 + 1) = b * (a * b) + a := by ring
        rw [this]; nlinarith
      have hm3 : a * (W / v ^ 2) < W / (u * v) := by linarith
      have hrew : a * (W / v ^ 2) = (W / v) * (a / v) := by ring
      have hrew2 : W / (u * v) = (W / v) * (1 / u) := by ring
      rw [hrew, hrew2] at hm3
      have hav : a / v < 1 / u := lt_of_mul_lt_mul_left hm3 (div_pos hW hv).le
      rw [div_lt_div_iff₀ hv hu] at hav
      exact (lt_div_iff₀ hu).mpr (by linarith)
  have hadd : W / (u * v) < v / u + u / v := by linarith
  have hrhs : v / u + u / v = (u ^ 2 + v ^ 2) / (u * v) := by
    field_simp [hu.ne', hv.ne']; ring
  rw [hrhs, div_lt_div_iff_of_pos_right (mul_pos hu hv)] at hadd
  exact hadd

-- tier: T0
theorem dcg_sq_sum_le_of_sum_le {x y A B : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hB0 : 0 ≤ B)
    (hBA : B ≤ A) (hxA : x ≤ A) (hyA : y ≤ A) (hxy : x + y ≤ A + B) :
    x ^ 2 + y ^ 2 ≤ A ^ 2 + B ^ 2 := by
  by_cases hxB : B ≤ x
  · have hy_le : y ≤ A + B - x := by linarith
    have hy_sq : y ^ 2 ≤ (A + B - x) ^ 2 := by nlinarith
    have hid : x ^ 2 + (A + B - x) ^ 2 - (A ^ 2 + B ^ 2) = 2 * (x - A) * (x - B) := by ring
    nlinarith
  · push Not at hxB
    by_cases hyB : B ≤ y
    · have hx_le : x ≤ A + B - y := by linarith
      have hx_sq : x ^ 2 ≤ (A + B - y) ^ 2 := by nlinarith
      have hid : y ^ 2 + (A + B - y) ^ 2 - (A ^ 2 + B ^ 2) = 2 * (y - A) * (y - B) := by ring
      nlinarith
    · push Not at hyB
      nlinarith

-- tier: T0
theorem dcg_quasiconcave_rat {s1 s s2 a : ℝ} (hs1 : 0 < s1) (h1 : s1 ≤ s) (h2 : s ≤ s2)
    (ha : 0 < a) :
    min (s1 / (s1 ^ 2 + a ^ 2)) (s2 / (s2 ^ 2 + a ^ 2)) ≤ s / (s ^ 2 + a ^ 2) := by
  have hs : 0 < s := hs1.trans_le h1
  have hs2 : 0 < s2 := hs.trans_le h2
  by_cases hsa : s ≤ a
  · refine (min_le_left _ _).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hid : s * (s1 ^ 2 + a ^ 2) - s1 * (s ^ 2 + a ^ 2) = (s - s1) * (a ^ 2 - s1 * s) := by ring
    have hnn : 0 ≤ (s - s1) * (a ^ 2 - s1 * s) := mul_nonneg (by linarith) (by nlinarith)
    linarith
  · push Not at hsa
    refine (min_le_right _ _).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hid : s * (s2 ^ 2 + a ^ 2) - s2 * (s ^ 2 + a ^ 2) = (s2 - s) * (s * s2 - a ^ 2) := by ring
    have hnn : 0 ≤ (s2 - s) * (s * s2 - a ^ 2) := mul_nonneg (by linarith) (by nlinarith)
    linarith

-- tier: T0
theorem dcg_case2_sector_poly_id (x1 x2 r2 : ℝ) :
    (1 - x1 * x2) * (1 + r2) ^ 2 + ((1 - x2) + (1 + x2) * r2) ^ 2 -
      2 * (1 - x1 * x2) * (1 + r2) * ((1 - x2) + (1 + x2) * r2) - 4 * r2 * (x1 * x2) =
      x2 * ((x1 + x2 + 2 * x1 * x2) * r2 - (x1 + x2 - 2 * x1 * x2)) * (r2 - 1) := by
  ring

-- tier: T0
theorem dcg_case2_c1_lower {x y x_star : ℝ} (hs : 0 < x_star) (hx : x_star ≤ x)
    (hy : x_star ≤ y) :
    2 * x_star / (1 + x_star) ≤ 4 / (2 + x⁻¹ + y⁻¹) := by
  have hx_pos : 0 < x := hs.trans_le hx
  have hy_pos : 0 < y := hs.trans_le hy
  have hinv_x : x⁻¹ ≤ x_star⁻¹ := inv_anti₀ hs hx
  have hinv_y : y⁻¹ ≤ x_star⁻¹ := inv_anti₀ hs hy
  have hden_pos : 0 < 2 + x⁻¹ + y⁻¹ := by positivity
  have hden_le : 2 + x⁻¹ + y⁻¹ ≤ 2 + 2 * x_star⁻¹ := by linarith
  have hrew : 2 * x_star / (1 + x_star) = 4 / (2 + 2 * x_star⁻¹) := by
    field_simp [hs.ne', (by linarith : 1 + x_star ≠ 0), (by positivity : 2 + 2 * x_star⁻¹ ≠ 0)]
    ring
  rw [hrew]
  exact div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le

-- tier: T0
theorem dcg_case2_e3_bound {s c1 z2 r2 : ℝ} (hs : 0 < s) (hc1 : 0 < c1) (hsc : s < c1 / 4)
    (hr1 : 1 - 2 * s ≤ r2) (hr2 : r2 ≤ 1) (hz0 : 0 ≤ z2) (hz1 : z2 ≤ 1 - c1) :
    (z2 - r2) / (z2 + r2) < -c1 / 4 := by
  have hnum_lt : z2 - r2 < -c1 / 2 := by linarith
  have hden_pos : 0 < z2 + r2 := by linarith
  have hden_le : z2 + r2 ≤ 2 := by linarith
  rw [div_lt_iff₀ hden_pos]
  nlinarith

-- tier: T0
theorem dcg_case1_rho_le_one_sub {x1 ρ : ℝ} (hx1 : 0 < x1) (hρ : 0 < ρ)
    (h : x1 / (1 + x1) + ρ ≤ (1 - ρ) + (1 - x1 / (1 + x1))) :
    ρ ≤ (1 + x1)⁻¹ := by
  have _ := hρ
  have h1x : 0 < 1 + x1 := by linarith
  have hsub : 1 - x1 / (1 + x1) = (1 + x1)⁻¹ := by
    field_simp [h1x.ne']; ring
  linarith

-- tier: T0
theorem dcg_case1_inner_bound {d : ℝ} (hd0 : 0 ≤ d) (hd : d ≤ 81 / 100) :
    (1 / 2 : ℝ) < 1 - d ^ 2 / 2 := by
  nlinarith

/-! ### 1. Rescaled Stereographic Projection & Primal-Dual Cap Packing (`DCG Lemma 6`) -/

/-- Rescaled stereographic projection $\Phi_r \colon S^2(0, 1) \setminus \{+e_3\} \to \mathbb{C}$
with respect to an orthonormal frame `(e₁, e₂, e₃)` of `Euc 3` and scale parameter `r > 0`:
$$\Phi_r(y) := r \cdot \frac{\langle y, e_1 \rangle + i \langle y, e_2 \rangle}
  {1 - \langle y, e_3 \rangle}.$$
When $r = \tan(\alpha_v / 2)$, $\Phi_r$ sends $\{\langle y, e_3 \rangle \ge \cos\alpha_v\}$
\setminus \{e_3\}$ onto $\{|z| \ge 1\}$ and $S^2(0, 1) \setminus \mathcal{V}_v^\circ$ onto
$\overline{\mathbb{D}}$. -/
def rescaledStereoProj (e₁ e₂ e₃ : Euc 3) (r : ℝ) (y : Euc 3) : ℂ :=
  ((r / (1 - ⟪y, e₃⟫) : ℝ) : ℂ) * ⟨⟪y, e₁⟫, ⟪y, e₂⟫⟩

/-- Inverse rescaled stereographic projection
$\Psi_r \colon \mathbb{C} \to S^2(0, 1) \setminus \{+e_3\}$
with respect to an orthonormal frame `(e₁, e₂, e₃)` of `Euc 3` and scale parameter `r > 0`
(`DCG L863`):
$$\Psi_r(z) := \frac{2 r \operatorname{Re} z}{|z|^2 + r^2} e_1
  + \frac{2 r \operatorname{Im} z}{|z|^2 + r^2} e_2
  + \frac{|z|^2 - r^2}{|z|^2 + r^2} e_3.$$ -/
def invRescaledStereoProj (e₁ e₂ e₃ : Euc 3) (r : ℝ) (z : ℂ) : Euc 3 :=
  ((2 * r * z.re) / (Complex.normSq z + r ^ 2)) • e₁ +
  ((2 * r * z.im) / (Complex.normSq z + r ^ 2)) • e₂ +
  ((Complex.normSq z - r ^ 2) / (Complex.normSq z + r ^ 2)) • e₃

-- tier: T1
/-- Orthonormal coordinate inner products of `invRescaledStereoProj`. -/
theorem inner_invRescaledStereoProj {e₁ e₂ e₃ : Euc 3}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h3 : ‖e₃‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0) (h23 : ⟪e₂, e₃⟫ = 0)
    (r : ℝ) (z : ℂ) :
    ⟪invRescaledStereoProj e₁ e₂ e₃ r z, e₁⟫ = (2 * r * z.re) / (Complex.normSq z + r ^ 2) ∧
    ⟪invRescaledStereoProj e₁ e₂ e₃ r z, e₂⟫ = (2 * r * z.im) / (Complex.normSq z + r ^ 2) ∧
    ⟪invRescaledStereoProj e₁ e₂ e₃ r z, e₃⟫ =
      (Complex.normSq z - r ^ 2) / (Complex.normSq z + r ^ 2) := by
  have h21 : ⟪e₂, e₁⟫ = 0 := (real_inner_comm e₁ e₂).trans h12
  have h31 : ⟪e₃, e₁⟫ = 0 := (real_inner_comm e₁ e₃).trans h13
  have h32 : ⟪e₃, e₂⟫ = 0 := (real_inner_comm e₂ e₃).trans h23
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [invRescaledStereoProj, inner_add_left, real_inner_smul_left,
      h1, h2, h3, h12, h13, h23, h21, h31, h32]

-- tier: T1
/-- `invRescaledStereoProj` lands on the unit sphere `S^2(0, 1)` away from `+e₃`. -/
theorem invRescaledStereoProj_unit_and_lt {e₁ e₂ e₃ : Euc 3}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h3 : ‖e₃‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0) (h23 : ⟪e₂, e₃⟫ = 0)
    {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ‖invRescaledStereoProj e₁ e₂ e₃ r z‖ = 1 ∧
    ⟪invRescaledStereoProj e₁ e₂ e₃ r z, e₃⟫ < 1 := by
  have hden : 0 < Complex.normSq z + r ^ 2 :=
    add_pos_of_nonneg_of_pos (Complex.normSq_nonneg z) (sq_pos_of_pos hr)
  have h21 : ⟪e₂, e₁⟫ = 0 := (real_inner_comm e₁ e₂).trans h12
  have h31 : ⟪e₃, e₁⟫ = 0 := (real_inner_comm e₁ e₃).trans h13
  have h32 : ⟪e₃, e₂⟫ = 0 := (real_inner_comm e₂ e₃).trans h23
  have hsq : ‖invRescaledStereoProj e₁ e₂ e₃ r z‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [invRescaledStereoProj, inner_add_left, inner_add_right, real_inner_smul_left,
      inner_smul_right, real_inner_self_eq_norm_sq, h1, h2, h3, h12, h13, h23, h21, h31, h32,
      one_pow, mul_one, mul_zero, add_zero, zero_add]
    have hns : Complex.normSq z = z.re * z.re + z.im * z.im := Complex.normSq_apply z
    field_simp [hden.ne']
    rw [hns]; ring
  refine ⟨(sq_eq_one_iff.mp hsq).resolve_right
    (by linarith [norm_nonneg (invRescaledStereoProj e₁ e₂ e₃ r z)]), ?_⟩
  rw [(inner_invRescaledStereoProj h1 h2 h3 h12 h13 h23 r z).2.2, div_lt_one hden]
  nlinarith [sq_pos_of_pos hr]

-- tier: T1
/-- Left and right inverse identities between `rescaledStereoProj` and `invRescaledStereoProj`. -/
theorem rescaledStereoProj_inv_identities {e₁ e₂ e₃ : Euc 3}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h3 : ‖e₃‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0) (h23 : ⟪e₂, e₃⟫ = 0)
    {r : ℝ} (hr : 0 < r) :
    (∀ z : ℂ, rescaledStereoProj e₁ e₂ e₃ r (invRescaledStereoProj e₁ e₂ e₃ r z) = z) ∧
    (∀ y : Euc 3, ‖y‖ = 1 → ⟪y, e₃⟫ < 1 →
      invRescaledStereoProj e₁ e₂ e₃ r (rescaledStereoProj e₁ e₂ e₃ r y) = y) := by
  have h21 : ⟪e₂, e₁⟫ = 0 := (real_inner_comm e₁ e₂).trans h12
  have h31 : ⟪e₃, e₁⟫ = 0 := (real_inner_comm e₁ e₃).trans h13
  have h32 : ⟪e₃, e₂⟫ = 0 := (real_inner_comm e₂ e₃).trans h23
  -- Decomposition of any vector in `Euc 3` along the orthonormal basis `(e₁, e₂, e₃)`:
  have hdecomp : ∀ y : Euc 3, y = ⟪y, e₁⟫ • e₁ + ⟪y, e₂⟫ • e₂ + ⟪y, e₃⟫ • e₃ := by
    intro y
    have hli : LinearIndependent ℝ ![e₁, e₂, e₃] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      rw [Fin.sum_univ_three] at hg
      dsimp at hg
      have h0 : g 0 = 0 := by
        have := congrArg (⟪·, e₁⟫) hg
        simp [inner_add_left, real_inner_smul_left, h1, h21, h31] at this
        exact this
      have h1' : g 1 = 0 := by
        have := congrArg (⟪·, e₂⟫) hg
        simp [inner_add_left, real_inner_smul_left, h2, h12, h32] at this
        exact this
      have h2' : g 2 = 0 := by
        have := congrArg (⟪·, e₃⟫) hg
        simp [inner_add_left, real_inner_smul_left, h3, h13, h23] at this
        exact this
      fin_cases i <;> assumption
    have hspan : Submodule.span ℝ (Set.range ![e₁, e₂, e₃]) = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        ((finrank_span_eq_card hli).trans (by rw [Fintype.card_fin, finrank_euclideanSpace_fin]))
    set d := y - (⟪y, e₁⟫ • e₁ + ⟪y, e₂⟫ • e₂ + ⟪y, e₃⟫ • e₃)
    have hd_orth : ∀ v ∈ (⊤ : Submodule ℝ (Euc 3)), ⟪d, v⟫ = 0 := by
      rw [← hspan]
      intro v hv
      refine Submodule.span_induction (fun q hq ↦ ?_) (inner_zero_right _)
        (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
        (fun c a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hv
      obtain ⟨i, rfl⟩ := hq
      fin_cases i <;>
        simp [d, inner_sub_left, inner_add_left, real_inner_smul_left,
          h1, h2, h3, h12, h13, h23, h21, h31, h32]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp (hd_orth d trivial))
  constructor
  · intro z
    have hden : 0 < Complex.normSq z + r ^ 2 :=
      add_pos_of_nonneg_of_pos (Complex.normSq_nonneg z) (sq_pos_of_pos hr)
    obtain ⟨hi1, hi2, hi3⟩ := inner_invRescaledStereoProj h1 h2 h3 h12 h13 h23 r z
    dsimp only [rescaledStereoProj]
    rw [hi1, hi2, hi3]
    have h1m : 1 - (Complex.normSq z - r ^ 2) / (Complex.normSq z + r ^ 2) =
        2 * r ^ 2 / (Complex.normSq z + r ^ 2) := by
      field_simp [hden.ne']; ring
    rw [h1m]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      field_simp [hden.ne', hr.ne']
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      field_simp [hden.ne', hr.ne']
  · intro y hy hy3
    set u₁ := ⟪y, e₁⟫
    set u₂ := ⟪y, e₂⟫
    set u₃ := ⟪y, e₃⟫
    have h1m : 0 < 1 - u₃ := sub_pos.mpr hy3
    have hsum_sq : u₁ ^ 2 + u₂ ^ 2 + u₃ ^ 2 = 1 := by
      have h1y : ‖y‖ ^ 2 = 1 := by rw [hy, one_pow]
      rw [← real_inner_self_eq_norm_sq] at h1y
      conv_lhs at h1y => rw [hdecomp y]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, h1, h2, h3, h12, h13, h23, h21, h31, h32,
        one_pow, mul_one, mul_zero, add_zero, zero_add] at h1y
      linarith [sq u₁, sq u₂, sq u₃]
    set z := rescaledStereoProj e₁ e₂ e₃ r y
    have hz_re : z.re = (r / (1 - u₃)) * u₁ := by
      simp only [z, rescaledStereoProj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, u₁, u₃]
    have hz_im : z.im = (r / (1 - u₃)) * u₂ := by
      simp only [z, rescaledStereoProj, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, u₂, u₃]
    have hz_ns : Complex.normSq z = r ^ 2 * (1 + u₃) / (1 - u₃) := by
      rw [Complex.normSq_apply, hz_re, hz_im]
      have h12sq : u₁ ^ 2 + u₂ ^ 2 = (1 - u₃) * (1 + u₃) := by nlinarith
      field_simp [h1m.ne']
      nlinarith
    have hden : Complex.normSq z + r ^ 2 = 2 * r ^ 2 / (1 - u₃) := by
      rw [hz_ns]; field_simp [h1m.ne']; ring
    conv_rhs => rw [hdecomp y]
    dsimp only [invRescaledStereoProj]
    rw [hz_re, hz_im, hden, hz_ns]
    congr 1
    · congr 1
      · congr 1; field_simp [h1m.ne', hr.ne']; rfl
      · congr 1; field_simp [h1m.ne', hr.ne']; rfl
    · congr 1; field_simp [h1m.ne', hr.ne']; ring

-- tier: T1
/-- Exact chordal-distance identity for `invRescaledStereoProj` and `2 / r` global Lipschitz bound:
$$\|\Psi_r(z) - \Psi_r(w)\| = \frac{2 r \|z - w\|}{\sqrt{|z|^2 + r^2}\sqrt{|w|^2 + r^2}}
  \le \frac{2}{r} \|z - w\|.$$ -/
theorem norm_invRescaledStereoProj_sub_le {e₁ e₂ e₃ : Euc 3}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h3 : ‖e₃‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0) (h23 : ⟪e₂, e₃⟫ = 0)
    {r : ℝ} (hr : 0 < r) (z w : ℂ) :
    ‖invRescaledStereoProj e₁ e₂ e₃ r z - invRescaledStereoProj e₁ e₂ e₃ r w‖ ^ 2 =
      4 * r ^ 2 * Complex.normSq (z - w) /
        ((Complex.normSq z + r ^ 2) * (Complex.normSq w + r ^ 2)) ∧
    ‖invRescaledStereoProj e₁ e₂ e₃ r z - invRescaledStereoProj e₁ e₂ e₃ r w‖ ≤
      (2 / r) * ‖z - w‖ := by
  have h21 : ⟪e₂, e₁⟫ = 0 := (real_inner_comm e₁ e₂).trans h12
  have h31 : ⟪e₃, e₁⟫ = 0 := (real_inner_comm e₁ e₃).trans h13
  have h32 : ⟪e₃, e₂⟫ = 0 := (real_inner_comm e₂ e₃).trans h23
  have hdz : 0 < Complex.normSq z + r ^ 2 :=
    add_pos_of_nonneg_of_pos (Complex.normSq_nonneg z) (sq_pos_of_pos hr)
  have hdw : 0 < Complex.normSq w + r ^ 2 :=
    add_pos_of_nonneg_of_pos (Complex.normSq_nonneg w) (sq_pos_of_pos hr)
  have hnz := (invRescaledStereoProj_unit_and_lt h1 h2 h3 h12 h13 h23 hr z).1
  have hnw := (invRescaledStereoProj_unit_and_lt h1 h2 h3 h12 h13 h23 hr w).1
  have hin : ⟪invRescaledStereoProj e₁ e₂ e₃ r z, invRescaledStereoProj e₁ e₂ e₃ r w⟫ =
      (4 * r ^ 2 * (z.re * w.re + z.im * w.im) +
        (Complex.normSq z - r ^ 2) * (Complex.normSq w - r ^ 2)) /
      ((Complex.normSq z + r ^ 2) * (Complex.normSq w + r ^ 2)) := by
    simp only [invRescaledStereoProj, inner_add_left, inner_add_right, real_inner_smul_left,
      inner_smul_right, real_inner_self_eq_norm_sq, h1, h2, h3, h12, h13, h23, h21, h31, h32,
      one_pow, mul_one, mul_zero, add_zero, zero_add]
    field_simp [hdz.ne', hdw.ne']
    ring
  have hsq : ‖invRescaledStereoProj e₁ e₂ e₃ r z - invRescaledStereoProj e₁ e₂ e₃ r w‖ ^ 2 =
      4 * r ^ 2 * Complex.normSq (z - w) /
        ((Complex.normSq z + r ^ 2) * (Complex.normSq w + r ^ 2)) := by
    rw [norm_sub_sq_real, hnz, hnw, hin]
    have hns_sub : Complex.normSq (z - w) = (z.re - w.re) * (z.re - w.re) +
        (z.im - w.im) * (z.im - w.im) := by
      simp [Complex.normSq_apply]
    have hns_z : Complex.normSq z = z.re * z.re + z.im * z.im := Complex.normSq_apply z
    have hns_w : Complex.normSq w = w.re * w.re + w.im * w.im := Complex.normSq_apply w
    field_simp [hdz.ne', hdw.ne']
    rw [hns_sub, hns_z, hns_w]; ring
  refine ⟨hsq, ?_⟩
  have hle_sq : ‖invRescaledStereoProj e₁ e₂ e₃ r z - invRescaledStereoProj e₁ e₂ e₃ r w‖ ^ 2 ≤
      ((2 / r) * ‖z - w‖) ^ 2 := by
    rw [hsq, mul_pow, ← Complex.normSq_eq_norm_sq]
    have hden_ge : r ^ 4 ≤ (Complex.normSq z + r ^ 2) * (Complex.normSq w + r ^ 2) := by
      have hz0 := Complex.normSq_nonneg z
      have hw0 := Complex.normSq_nonneg w
      nlinarith
    have hrhs : (2 / r) ^ 2 * Complex.normSq (z - w) =
        4 * r ^ 2 * Complex.normSq (z - w) / r ^ 4 := by
      field_simp [hr.ne']; ring
    rw [hrhs]
    exact div_le_div_of_nonneg_left (mul_nonneg (by positivity) (Complex.normSq_nonneg _))
      (by positivity) hden_ge
  exact le_of_sq_le_sq hle_sq (by positivity)

-- tier: T1
/-- Under `invRescaledStereoProj` with `r = tan(α_v / 2)`, `|z| ≤ 1` iff `⟪Ψ_r(z), e₃⟫ ≤ cos α_v`,
and `|z| < 1` iff `⟪Ψ_r(z), e₃⟫ < cos α_v`. -/
theorem invRescaledStereoProj_mem_closedBall_iff {e₁ e₂ e₃ : Euc 3}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h3 : ‖e₃‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0) (h23 : ⟪e₂, e₃⟫ = 0)
    {α : ℝ} (hα0 : 0 < α) (hαpi : α < Real.pi) (z : ℂ) :
    let r := Real.tan (α / 2)
    (‖z‖ ≤ 1 ↔ ⟪invRescaledStereoProj e₁ e₂ e₃ r z, e₃⟫ ≤ Real.cos α) ∧
    (1 ≤ ‖z‖ ↔ Real.cos α ≤ ⟪invRescaledStereoProj e₁ e₂ e₃ r z, e₃⟫) ∧
    (‖z‖ < 1 ↔ ⟪invRescaledStereoProj e₁ e₂ e₃ r z, e₃⟫ < Real.cos α) := by
  dsimp only
  set r := Real.tan (α / 2)
  have hcos_half_pos : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin_half_pos : 0 < Real.sin (α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hr_pos : 0 < r := by
    dsimp [r]; rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin_half_pos hcos_half_pos
  have hcos_eq : Real.cos α = (1 - r ^ 2) / (1 + r ^ 2) := by
    have h2 := Real.cos_two_mul (α / 2)
    have hsc := Real.sin_sq_add_cos_sq (α / 2)
    rw [show 2 * (α / 2) = α by ring] at h2
    dsimp [r]; rw [Real.tan_eq_sin_div_cos]
    have hcs_ne : Real.cos (α / 2) ^ 2 + Real.sin (α / 2) ^ 2 ≠ 0 := by positivity
    field_simp [hcos_half_pos.ne', hcs_ne]
    nlinarith
  have hden : 0 < Complex.normSq z + r ^ 2 :=
    add_pos_of_nonneg_of_pos (Complex.normSq_nonneg z) (sq_pos_of_pos hr_pos)
  have hden1 : 0 < 1 + r ^ 2 := by positivity
  have h3_eq := (inner_invRescaledStereoProj h1 h2 h3 h12 h13 h23 r z).2.2
  have hns_iff_le : ‖z‖ ≤ 1 ↔ Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg z], fun h ↦ by nlinarith [norm_nonneg z]⟩
  have hns_iff_ge : 1 ≤ ‖z‖ ↔ 1 ≤ Complex.normSq z := by
    rw [Complex.normSq_eq_norm_sq]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg z], fun h ↦ by nlinarith [norm_nonneg z]⟩
  have hns_iff_lt : ‖z‖ < 1 ↔ Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    exact ⟨fun h ↦ by nlinarith [norm_nonneg z], fun h ↦ by nlinarith [norm_nonneg z]⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [h3_eq, hcos_eq, hns_iff_le, div_le_div_iff₀ hden hden1]
    constructor <;> intro h <;> nlinarith [sq_pos_of_pos hr_pos]
  · rw [h3_eq, hcos_eq, hns_iff_ge, div_le_div_iff₀ hden1 hden]
    constructor <;> intro h <;> nlinarith [sq_pos_of_pos hr_pos]
  · rw [h3_eq, hcos_eq, hns_iff_lt, div_lt_div_iff₀ hden hden1]
    constructor <;> intro h <;> nlinarith [sq_pos_of_pos hr_pos]

-- tier: T1
/-- **Exact Stereographic Disk-Cap Equivalence (`DCG L678–685`)**:
for a spherical cap centered at `a = sin(α_v + α_w) (cos θ e₁ + sin θ e₂) + cos(α_v + α_w) e₃`
of angular radius `α_w` (`α_v, α_w ∈ (0, π / 2)`), with `r = tan(α_v / 2)`,
`x = sin α_w / sin(α_v + α_w)`, `ρ = x / (1 + x)`, and `z₀ = (1 - ρ) e^{i θ}`:
1. `⟪Ψ_r(z), a⟫ ≥ cos α_w ↔ z ∈ Metric.closedBall z₀ ρ ↔ ‖z - e^{i θ}‖^2 ≤ x (1 - ‖z‖^2)`;
2. `⟪Ψ_r(z), a⟫ > cos α_w ↔ z ∈ Metric.ball z₀ ρ ↔ ‖z - e^{i θ}‖^2 < x (1 - ‖z‖^2)`. -/
theorem invRescaledStereoProj_cap_iff_closedBall {e₁ e₂ e₃ : Euc 3}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h3 : ‖e₃‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (h13 : ⟪e₁, e₃⟫ = 0) (h23 : ⟪e₂, e₃⟫ = 0)
    {α_v α_w θ : ℝ} (hαv : α_v ∈ Set.Ioo 0 (Real.pi / 2)) (hαw : α_w ∈ Set.Ioo 0 (Real.pi / 2))
    (z : ℂ) :
    let r := Real.tan (α_v / 2)
    let x := Real.sin α_w / Real.sin (α_v + α_w)
    let ρ := x / (1 + x)
    let uθ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    let z₀ : ℂ := ((1 - ρ : ℝ) : ℂ) * uθ
    let a : Euc 3 := Real.sin (α_v + α_w) • (Real.cos θ • e₁ + Real.sin θ • e₂) +
      Real.cos (α_v + α_w) • e₃
    (Real.cos α_w ≤ ⟪invRescaledStereoProj e₁ e₂ e₃ r z, a⟫ ↔ z ∈ Metric.closedBall z₀ ρ) ∧
    (z ∈ Metric.closedBall z₀ ρ ↔ Complex.normSq (z - uθ) ≤ x * (1 - Complex.normSq z)) ∧
    (Real.cos α_w < ⟪invRescaledStereoProj e₁ e₂ e₃ r z, a⟫ ↔ z ∈ Metric.ball z₀ ρ) ∧
    (z ∈ Metric.ball z₀ ρ ↔ Complex.normSq (z - uθ) < x * (1 - Complex.normSq z)) := by
  dsimp only
  set r := Real.tan (α_v / 2)
  set A := α_v + α_w
  have hA_pos : 0 < A := add_pos hαv.1 hαw.1
  have hA_lt_pi : A < Real.pi := by linarith [hαv.2, hαw.2]
  have hsinA : 0 < Real.sin A := Real.sin_pos_of_pos_of_lt_pi hA_pos hA_lt_pi
  have hsinw : 0 < Real.sin α_w := Real.sin_pos_of_pos_of_lt_pi hαw.1 (by linarith [hαw.2])
  have hch_pos : 0 < Real.cos (α_v / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hαv.1, Real.pi_pos], by linarith [hαv.2]⟩
  have hsh_pos : 0 < Real.sin (α_v / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hαv.1]) (by linarith [hαv.2])
  have hr_pos : 0 < r := by
    dsimp [r]; rw [Real.tan_eq_sin_div_cos]; exact div_pos hsh_pos hch_pos
  set x := Real.sin α_w / Real.sin A
  have hx_pos : 0 < x := div_pos hsinw hsinA
  have h1x_pos : 0 < 1 + x := by linarith
  set ρ := x / (1 + x)
  have h1mρ : 1 - ρ = (1 + x)⁻¹ := by dsimp [ρ]; field_simp [h1x_pos.ne']; ring
  set uθ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have huθ_re : uθ.re = Real.cos θ := by
    dsimp [uθ]; rw [Complex.exp_ofReal_mul_I_re]
  have huθ_im : uθ.im = Real.sin θ := by
    dsimp [uθ]; rw [Complex.exp_ofReal_mul_I_im]
  have huθ_ns : Complex.normSq uθ = 1 := by
    rw [Complex.normSq_apply, huθ_re, huθ_im]
    linarith [Real.cos_sq_add_sin_sq θ]
  set z₀ : ℂ := ((1 - ρ : ℝ) : ℂ) * uθ
  have hdist_alg : Complex.normSq (z - z₀) - ρ ^ 2 =
      (1 + x)⁻¹ * (Complex.normSq (z - uθ) - x * (1 - Complex.normSq z)) := by
    have hz₀_re : z₀.re = (1 - ρ) * Real.cos θ := by simp [z₀, huθ_re]
    have hz₀_im : z₀.im = (1 - ρ) * Real.sin θ := by simp [z₀, huθ_im]
    rw [Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, hz₀_re, hz₀_im, huθ_re, huθ_im]
    have hcs : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
      linarith [Real.cos_sq_add_sin_sq θ]
    rw [h1mρ]; dsimp only [ρ]
    field_simp [h1x_pos.ne']
    nlinarith [hcs]
  have hcb_iff : z ∈ Metric.closedBall z₀ ρ ↔
      Complex.normSq (z - uθ) ≤ x * (1 - Complex.normSq z) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hρ_nn : 0 ≤ ρ := by dsimp [ρ]; positivity
    have hsq : ‖z - z₀‖ ≤ ρ ↔ Complex.normSq (z - z₀) ≤ ρ ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      exact ⟨fun h ↦ by nlinarith [norm_nonneg (z - z₀)],
        fun h ↦ by nlinarith [norm_nonneg (z - z₀)]⟩
    rw [hsq, ← sub_nonpos, hdist_alg, mul_nonpos_iff]
    have hinv_pos : 0 < (1 + x)⁻¹ := inv_pos.mpr h1x_pos
    constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · linarith
      · linarith
    · intro h
      exact Or.inl ⟨hinv_pos.le, by linarith⟩
  have hb_iff : z ∈ Metric.ball z₀ ρ ↔
      Complex.normSq (z - uθ) < x * (1 - Complex.normSq z) := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
    have hsq : ‖z - z₀‖ < ρ ↔ Complex.normSq (z - z₀) < ρ ^ 2 := by
      rw [Complex.normSq_eq_norm_sq]
      exact ⟨fun h ↦ by nlinarith [norm_nonneg (z - z₀)],
        fun h ↦ by nlinarith [norm_nonneg (z - z₀)]⟩
    rw [hsq, ← sub_neg, hdist_alg, mul_neg_iff]
    have hinv_pos : 0 < (1 + x)⁻¹ := inv_pos.mpr h1x_pos
    constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · linarith
      · linarith
    · intro h
      exact Or.inl ⟨hinv_pos, by linarith⟩
  -- Key trigonometric identity relating `⟪Ψ_r(z), a⟫ - cos α_w` to `x(1 - |z|^2) - |z - uθ|^2`:
  set a : Euc 3 := Real.sin A • (Real.cos θ • e₁ + Real.sin θ • e₂) + Real.cos A • e₃
  obtain ⟨hi1, hi2, hi3⟩ := inner_invRescaledStereoProj h1 h2 h3 h12 h13 h23 r z
  have hden : 0 < Complex.normSq z + r ^ 2 :=
    add_pos_of_nonneg_of_pos (Complex.normSq_nonneg z) (sq_pos_of_pos hr_pos)
  have hinner_a : ⟪invRescaledStereoProj e₁ e₂ e₃ r z, a⟫ =
      (2 * r * Real.sin A * (z.re * Real.cos θ + z.im * Real.sin θ) +
        Real.cos A * (Complex.normSq z - r ^ 2)) / (Complex.normSq z + r ^ 2) := by
    dsimp only [a]
    rw [inner_add_right, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, hi1, hi2, hi3]
    field_simp [hden.ne']
  -- Trig identities for `cos α_w - cos A` and `cos α_w + cos A`:
  have hcv1 : Real.cos α_v = 1 - 2 * Real.sin (α_v / 2) ^ 2 := by
    have h := Real.cos_two_mul (α_v / 2)
    have hsc := Real.sin_sq_add_cos_sq (α_v / 2)
    rw [show 2 * (α_v / 2) = α_v by ring] at h; linarith
  have hcv2 : Real.cos α_v = 2 * Real.cos (α_v / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (α_v / 2)
    have hsc := Real.sin_sq_add_cos_sq (α_v / 2)
    rw [show 2 * (α_v / 2) = α_v by ring] at h; linarith
  have hsv : Real.sin α_v = 2 * Real.sin (α_v / 2) * Real.cos (α_v / 2) := by
    have h := Real.sin_two_mul (α_v / 2)
    rwa [show 2 * (α_v / 2) = α_v by ring] at h
  have htrig1 : Real.cos α_w - Real.cos A = r * Real.sin A * (1 + x) := by
    have hcA : Real.cos α_w - Real.cos A =
        2 * Real.sin (α_v / 2) ^ 2 * Real.cos α_w +
          2 * Real.sin (α_v / 2) * Real.cos (α_v / 2) * Real.sin α_w := by
      dsimp only [A]; rw [Real.cos_add, hcv1, hsv]; ring
    have hsA : Real.sin A + Real.sin α_w =
        2 * Real.sin (α_v / 2) * Real.cos (α_v / 2) * Real.cos α_w +
          2 * Real.cos (α_v / 2) ^ 2 * Real.sin α_w := by
      dsimp only [A]; rw [Real.sin_add, hcv2, hsv]; ring
    dsimp only [x, r]
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hsinA.ne', hch_pos.ne']
    rw [hcA, hsA]
    ring
  have htrig2 : r ^ 2 * (Real.cos α_w + Real.cos A) = r * Real.sin A * (1 - x) := by
    have hcA : Real.cos α_w + Real.cos A =
        2 * Real.cos (α_v / 2) ^ 2 * Real.cos α_w -
          2 * Real.sin (α_v / 2) * Real.cos (α_v / 2) * Real.sin α_w := by
      dsimp only [A]; rw [Real.cos_add, hcv2, hsv]; ring
    have hsA : Real.sin A - Real.sin α_w =
        2 * Real.sin (α_v / 2) * Real.cos (α_v / 2) * Real.cos α_w -
          2 * Real.sin (α_v / 2) ^ 2 * Real.sin α_w := by
      dsimp only [A]; rw [Real.sin_add, hcv1, hsv]; ring
    dsimp only [x, r]
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hsinA.ne', hch_pos.ne']
    rw [hcA, hsA]
    ring
  have hmain_id : (Complex.normSq z + r ^ 2) *
      (⟪invRescaledStereoProj e₁ e₂ e₃ r z, a⟫ - Real.cos α_w) =
      r * Real.sin A * (x * (1 - Complex.normSq z) - Complex.normSq (z - uθ)) := by
    rw [hinner_a]
    have hlhs : (Complex.normSq z + r ^ 2) *
        ((2 * r * Real.sin A * (z.re * Real.cos θ + z.im * Real.sin θ) +
          Real.cos A * (Complex.normSq z - r ^ 2)) / (Complex.normSq z + r ^ 2) - Real.cos α_w) =
        2 * r * Real.sin A * (z.re * Real.cos θ + z.im * Real.sin θ) -
          (Real.cos α_w - Real.cos A) * Complex.normSq z -
          r ^ 2 * (Real.cos α_w + Real.cos A) := by
      field_simp [hden.ne']; ring
    rw [hlhs, htrig1, htrig2]
    have hns_sub : Complex.normSq (z - uθ) =
        Complex.normSq z + 1 - 2 * (z.re * Real.cos θ + z.im * Real.sin θ) := by
      rw [Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, huθ_re, huθ_im]
      have hcs : Real.cos θ * Real.cos θ + Real.sin θ * Real.sin θ = 1 := by
        linarith [Real.cos_sq_add_sin_sq θ]
      linear_combination hcs
    rw [hns_sub]; ring
  have hrA_pos : 0 < r * Real.sin A := mul_pos hr_pos hsinA
  refine ⟨?_, hcb_iff, ?_, hb_iff⟩
  · rw [hcb_iff, ← sub_nonneg, ← sub_nonneg (b := Complex.normSq (z - uθ))]
    constructor
    · intro h
      have hmul : 0 ≤ (Complex.normSq z + r ^ 2) *
          (⟪invRescaledStereoProj e₁ e₂ e₃ r z, a⟫ - Real.cos α_w) := mul_nonneg hden.le h
      rw [hmain_id] at hmul
      exact nonneg_of_mul_nonneg_right hmul hrA_pos
    · intro h
      have hmul : 0 ≤ r * Real.sin A * (x * (1 - Complex.normSq z) - Complex.normSq (z - uθ)) :=
        mul_nonneg hrA_pos.le h
      rw [← hmain_id] at hmul
      exact nonneg_of_mul_nonneg_right hmul hden
  · rw [hb_iff, ← sub_pos, ← sub_pos (b := Complex.normSq (z - uθ))]
    constructor
    · intro h
      have hmul : 0 < (Complex.normSq z + r ^ 2) *
          (⟪invRescaledStereoProj e₁ e₂ e₃ r z, a⟫ - Real.cos α_w) := mul_pos hden h
      rw [hmain_id] at hmul
      exact pos_of_mul_pos_right hmul hrA_pos.le
    · intro h
      have hmul : 0 < r * Real.sin A * (x * (1 - Complex.normSq z) - Complex.normSq (z - uθ)) :=
        mul_pos hrA_pos h
      rw [← hmain_id] at hmul
      exact pos_of_mul_pos_right hmul hden.le

namespace CanonicalMidsphere3

variable {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P)

/-- Normalized stereographic neighbor ratio
$$x_w(v) := \frac{\sin\alpha_w}{\sin(\alpha_v + \alpha_w)}
  = \frac{t_w\sqrt{1 + t_v^2}}{t_v + t_w} > 0$$
(`DCG eq:stereo-xi-formula`, L648–652). -/
def stereoNeighborRatio (v w : C.P_can.Vertex) : ℝ :=
  Real.sin (C.canCapAngle w) / Real.sin (C.canCapAngle v + C.canCapAngle w)

-- tier: T1
/-- Exact radical formula `eq:stereo-xi-formula`:
`C.stereoNeighborRatio v w = C.canTangentLen w * √(1 + C.canTangentLen v ^ 2) / (t_v + t_w)`. -/
theorem stereoNeighborRatio_eq_tangent (v w : C.P_can.Vertex) :
    0 < C.stereoNeighborRatio v w ∧
    C.stereoNeighborRatio v w =
      C.canTangentLen w * Real.sqrt (1 + C.canTangentLen v ^ 2) /
        (C.canTangentLen v + C.canTangentLen w) ∧
    C.stereoNeighborRatio v w =
      C.canTangentLen w * C.canVertexNormRatio v /
        (C.canTangentLen v + C.canTangentLen w) := by
  obtain ⟨hcv, hsv, _⟩ := C.cos_and_sin_canCapAngle v
  obtain ⟨hcw, hsw, _⟩ := C.cos_and_sin_canCapAngle w
  have hRv_pos := C.canVertexNormRatio_pos v
  have hRw_pos := C.canVertexNormRatio_pos w
  have htv_pos := C.canTangentLen_pos v
  have htw_pos := C.canTangentLen_pos w
  have hsqrt : Real.sqrt (1 + C.canTangentLen v ^ 2) = C.canVertexNormRatio v := by
    rw [C.one_add_sq_canTangentLen v, Real.sqrt_sq hRv_pos.le]
  have hsin_add : Real.sin (C.canCapAngle v + C.canCapAngle w) =
      (C.canTangentLen v + C.canTangentLen w) /
        (C.canVertexNormRatio v * C.canVertexNormRatio w) := by
    rw [Real.sin_add, hcv, hsv, hcw, hsw]
    field_simp [hRv_pos.ne', hRw_pos.ne']
  have heq : C.stereoNeighborRatio v w =
      C.canTangentLen w * C.canVertexNormRatio v / (C.canTangentLen v + C.canTangentLen w) := by
    dsimp [stereoNeighborRatio]
    rw [hsw, hsin_add]
    have htw_ne : C.canTangentLen v + C.canTangentLen w ≠ 0 := by positivity
    field_simp [hRv_pos.ne', hRw_pos.ne', htw_ne]
  refine ⟨?_, ?_, heq⟩
  · rw [heq]; positivity
  · rw [hsqrt, heq]

-- tier: T1
/-- Every edge tangency point `C.tangencyPoint s(u, v)` belongs to both closed primal caps
`C.primalVertexClosedCap u` and `C.primalVertexClosedCap v`. -/
theorem tangencyPoint_mem_primalVertexClosedCap {u v : C.P_can.Vertex}
    (hadj : C.P_can.oneSkeleton.Adj u v) :
    let p : RoundSphere 2 C.c C.r_mid :=
      RoundSphere.ofSphere ⟨C.tangencyPoint s(u, v), C.tangencyPoint_adj_mem_sphere hadj⟩
    p ∈ C.primalVertexClosedCap u ∧ p ∈ C.primalVertexClosedCap v := by
  dsimp only
  have hu := C.inner_tangencyPoint_eq_sq_of_mem_edge_line hadj
    (subset_affineSpan ℝ ({u.1, v.1} : Set (Euc 3)) (Set.mem_insert u.1 {v.1}))
  have hv := C.inner_tangencyPoint_eq_sq_of_mem_edge_line hadj
    (subset_affineSpan ℝ ({u.1, v.1} : Set (Euc 3))
      (Set.mem_insert_of_mem u.1 (Set.mem_singleton v.1)))
  exact ⟨hu.ge, hv.ge⟩

-- tier: T1
/-- Distinct edges of `C.P_can.oneSkeleton` have distinct tangency points under
`HasEdgeSegmentTangency`. -/
theorem tangencyPoint_injective_on_edges (hseg : C.HasEdgeSegmentTangency)
    {e₁ e₂ : Sym2 C.P_can.Vertex}
    (he₁ : e₁ ∈ C.P_can.oneSkeleton.edgeFinset)
    (he₂ : e₂ ∈ C.P_can.oneSkeleton.edgeFinset)
    (heq : C.tangencyPoint e₁ = C.tangencyPoint e₂) :
    e₁ = e₂ := by
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      have ha₁ : C.P_can.oneSkeleton.Adj u₁ v₁ :=
        C.P_can.oneSkeleton.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he₁)
      have ha₂ : C.P_can.oneSkeleton.Adj u₂ v₂ :=
        C.P_can.oneSkeleton.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp he₂)
      have hp₁ := C.tangencyPoint_mem_openSegment hseg ha₁
      have hp₂ := C.tangencyPoint_mem_openSegment hseg ha₂
      have hp₂_in₁ : C.tangencyPoint s(u₂, v₂) ∈ segment ℝ u₁.1 v₁.1 :=
        heq ▸ openSegment_subset_segment ℝ u₁.1 v₁.1 hp₁
      -- Since `segment ℝ u₁.1 v₁.1` is an exposed face (hence extreme!), both `u₂, v₂` lie in it:
      have hu₂_seg : u₂.1 ∈ segment ℝ u₁.1 v₁.1 :=
        ha₁.2.isExtreme.left_mem_of_mem_openSegment u₂.2.1 v₂.2.1 hp₂_in₁ hp₂
      have hv₂_seg : v₂.1 ∈ segment ℝ u₁.1 v₁.1 :=
        ha₁.2.isExtreme.right_mem_of_mem_openSegment u₂.2.1 v₂.2.1 hp₂_in₁ hp₂
      have hvert_eq : ∀ w : C.P_can.Vertex, w.1 ∈ segment ℝ u₁.1 v₁.1 → w = u₁ ∨ w = v₁ := by
        intro w ⟨a, b, ha, hb, hab, hw⟩
        rcases ha.eq_or_lt with rfl | ha_pos
        · right; apply Subtype.ext; have hb1 : b = 1 := by linarith
          simpa [hb1] using hw.symm
        · rcases hb.eq_or_lt with rfl | hb_pos
          · left; apply Subtype.ext; have ha1 : a = 1 := by linarith
            simpa [ha1] using hw.symm
          · exfalso
            have hop : w.1 ∈ openSegment ℝ u₁.1 v₁.1 := ⟨a, b, ha_pos, hb_pos, hab, hw⟩
            have hwu := w.2.2 u₁.2.1 v₁.2.1 hop
            have hwv := w.2.2 v₁.2.1 u₁.2.1 (openSegment_symm ℝ u₁.1 v₁.1 ▸ hop)
            exact ha₁.ne (Subtype.ext (hwu.trans hwv.symm))
      rcases hvert_eq u₂ hu₂_seg with rfl | rfl <;> rcases hvert_eq v₂ hv₂_seg with rfl | rfl
      · exact (ha₂.ne rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (ha₂.ne rfl).elim

-- tier: T1
/-- **Unit-Sphere Dual Cap Measure Identity and Area Upper Bound (`DCG eq:dual-cap-area-ub`,
L662–665)**:
for every simplicial facet `F` with distinct vertices `u, v, w ∈ F.vertices`:
$$\mathcal{H}^2(\mathcal{U}_F) = 2\pi(1 - s_F) \le 2\pi(1 - s_F^2)
  \le \frac{2\pi}{3}\min\{t_u^2 + t_v^2 + t_w^2,\; t_{\max}(G)^2\}.$$ -/
theorem dualFacetClosedCap_area_le (hseg : C.HasEdgeSegmentTangency)
    (hSimp : IsSimplicialPolytope C.P_can) (F : C.P_can.Facet)
    {u v w : C.P_can.Vertex} (hu : u ∈ F.vertices) (hv : v ∈ F.vertices) (hw : w ∈ F.vertices)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    let H_scale := RoundSphere.scaleHomeomorph 2 C.c C.r_mid_pos
    roundSphereMeasure 2 (0 : Euc 3) 1 (H_scale ⁻¹' C.dualFacetClosedCap F) =
      ENNReal.ofReal (2 * Real.pi * (1 - C.facetSupportRatio F)) ∧
    2 * Real.pi * (1 - C.facetSupportRatio F) ≤
      2 * Real.pi * (1 - C.facetSupportRatio F ^ 2) ∧
    2 * Real.pi * (1 - C.facetSupportRatio F ^ 2) ≤
      (2 * Real.pi / 3) *
        min (C.canTangentLen u ^ 2 + C.canTangentLen v ^ 2 + C.canTangentLen w ^ 2)
            (C.canTangentMax ^ 2) := by
  dsimp only
  set H_scale := RoundSphere.scaleHomeomorph 2 C.c C.r_mid_pos
  obtain ⟨_, hs0, hs1⟩ := C.facetSupportDist_lt_r_mid hseg F
  have hiff : H_scale ⁻¹' C.dualFacetClosedCap F =
      {z : RoundSphere 2 (0 : Euc 3) 1 |
        C.facetSupportRatio F ≤ ⟪C.facetOutwardNormal F, z.coeEuc⟫} := by
    ext z
    simp only [Set.mem_preimage, dualFacetClosedCap, Set.mem_ofPred_eq, H_scale,
      RoundSphere.scaleHomeomorph, facetSupportRatio]
    change C.facetSupportDist F ≤
      ⟪C.facetOutwardNormal F, (RoundSphere.scaleEquiv 2 C.c C.r_mid_pos z).coeEuc - C.c⟫ ↔ _
    rw [RoundSphere.coeEuc_scaleEquiv, add_sub_cancel_left, inner_smul_right,
      div_le_iff₀ C.r_mid_pos, mul_comm]
  -- Evaluate `roundSphereMeasure 2 0 1` on `{z | s ≤ ⟪n, z.coeEuc⟫}` via `unitSphereProbMeasure`:
  set n := C.facetOutwardNormal F
  have hn : ‖n‖ = 1 := C.norm_facetOutwardNormal F
  set s := C.facetSupportRatio F
  let u₀ : RoundSphere 2 (0 : Euc 3) 1 := RoundSphere.ofSphere ⟨n, mem_sphere_zero_iff_norm.mpr hn⟩
  obtain ⟨h4pi, hball_eq⟩ := unitSphereProbMeasure_dim3_ball_eq_sin_half_sq u₀
  have hprob_eq : unitSphereProbMeasure 3 (H_scale ⁻¹' C.dualFacetClosedCap F) =
      ENNReal.ofReal ((1 - s) / 2) := by
    rw [hiff]
    set α := Real.arccos s
    have hα_pos : 0 < α := Real.arccos_pos.mpr hs1
    have hα_lt_pi2 : α < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hs0
    have hα_le_pi : α ≤ Real.pi := hα_lt_pi2.le.trans (by linarith [Real.pi_pos])
    have hcos_α : Real.cos α = s := Real.cos_arccos (by linarith) hs1.le
    have hsin_sq : Real.sin (α / 2) ^ 2 = (1 - s) / 2 := by
      have h1 := Real.cos_two_mul (α / 2)
      have h2 := Real.sin_sq_add_cos_sq (α / 2)
      rw [show 2 * (α / 2) = α by ring, hcos_α] at h1; linarith
    have hopen_eq : {z : RoundSphere 2 0 1 | s < ⟪n, z.coeEuc⟫} = Metric.ball u₀ α := by
      ext z
      simp only [Set.mem_ofPred_eq, Metric.mem_ball]
      rw [RoundSphere.dist_eq_mul_angle one_pos, one_mul]
      have hz_n : ‖z.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp z.toSphere.2
      have hang_eq : InnerProductGeometry.angle (z.val - 0) (u₀.val - 0) =
          InnerProductGeometry.angle n z.coeEuc := by
        rw [sub_zero, sub_zero, InnerProductGeometry.angle_comm]; rfl
      rw [hang_eq, ← Real.strictAntiOn_cos.lt_iff_gt ⟨hα_pos.le, hα_le_pi⟩
        ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩,
        hcos_α, InnerProductGeometry.cos_angle, hn, hz_n, one_mul, div_one]
    have hm_open : unitSphereProbMeasure 3 {z : RoundSphere 2 0 1 | s < ⟪n, z.coeEuc⟫} =
        ENNReal.ofReal ((1 - s) / 2) := by
      rw [hopen_eq, hball_eq hα_pos hα_le_pi, hsin_sq]
    refine le_antisymm ?_ (hm_open ▸ measure_mono fun z (hz : s < _) ↦ hz.le)
    have hclosed_le : ∀ ε : ℝ, 0 < ε → α + ε ≤ Real.pi →
        unitSphereProbMeasure 3 {z : RoundSphere 2 0 1 | s ≤ ⟪n, z.coeEuc⟫} ≤
          ENNReal.ofReal (Real.sin ((α + ε) / 2) ^ 2) := by
      intro ε hε hαε_pi
      rw [← hball_eq (add_pos hα_pos hε) hαε_pi]
      refine measure_mono fun z (hz : s ≤ ⟪n, z.coeEuc⟫) ↦ ?_
      rw [Metric.mem_ball, RoundSphere.dist_eq_mul_angle one_pos, one_mul]
      have hz_n : ‖z.coeEuc‖ = 1 := mem_sphere_zero_iff_norm.mp z.toSphere.2
      have hang_eq : InnerProductGeometry.angle (z.val - 0) (u₀.val - 0) =
          InnerProductGeometry.angle n z.coeEuc := by
        rw [sub_zero, sub_zero, InnerProductGeometry.angle_comm]; rfl
      rw [hang_eq]
      have hcos_ge : Real.cos α ≤ Real.cos (InnerProductGeometry.angle n z.coeEuc) := by
        rwa [hcos_α, InnerProductGeometry.cos_angle, hn, hz_n, one_mul, div_one]
      have hle_α : InnerProductGeometry.angle n z.coeEuc ≤ α := by
        by_contra hgt; push Not at hgt
        have hlt := Real.strictAntiOn_cos ⟨hα_pos.le, hα_le_pi⟩
          ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩ hgt
        linarith
      linarith
    have htend : Tendsto (fun k : ℕ ↦
        ENNReal.ofReal (Real.sin ((α + min (Real.pi / 4) (((k : ℝ) + 1)⁻¹)) / 2) ^ 2))
        atTop (𝓝 (ENNReal.ofReal ((1 - s) / 2))) := by
      rw [← hsin_sq]
      have ht0 : Tendsto (fun k : ℕ ↦ min (Real.pi / 4) (((k : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
        have hinv : Tendsto (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹ : ℝ)) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact (min_eq_right (by positivity : (0 : ℝ) ≤ Real.pi / 4)) ▸ (tendsto_const_nhds.min hinv)
      have hcont : Continuous (fun ε : ℝ ↦ ENNReal.ofReal (Real.sin ((α + ε) / 2) ^ 2)) :=
        ENNReal.continuous_ofReal.comp
          ((Real.continuous_sin.comp ((continuous_const.add continuous_id).div_const 2)).pow 2)
      have hcomp := (hcont.tendsto 0).comp ht0
      rwa [add_zero] at hcomp
    refine ge_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
    exact hclosed_le _ (lt_min (by positivity) (by positivity))
      (by have : min (Real.pi / 4) (((k : ℝ) + 1)⁻¹) ≤ Real.pi / 4 := min_le_left _ _; linarith)
  have hmeas_eq : roundSphereMeasure 2 (0 : Euc 3) 1 (H_scale ⁻¹' C.dualFacetClosedCap F) =
      ENNReal.ofReal (2 * Real.pi * (1 - s)) := by
    have hrel : unitSphereProbMeasure 3 (H_scale ⁻¹' C.dualFacetClosedCap F) =
        (ENNReal.ofReal (4 * Real.pi))⁻¹ *
          roundSphereMeasure 2 (0 : Euc 3) 1 (H_scale ⁻¹' C.dualFacetClosedCap F) := by
      simp [unitSphereProbMeasure, h4pi]
    rw [hrel] at hprob_eq
    have h4pi_ne0 : ENNReal.ofReal (4 * Real.pi) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hmul := congrArg (ENNReal.ofReal (4 * Real.pi) * ·) hprob_eq
    rw [← mul_assoc, ENNReal.mul_inv_cancel h4pi_ne0 ENNReal.ofReal_ne_top, one_mul,
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * Real.pi)] at hmul
    convert hmul using 2
    ring
  have hinr := (C.simplicial_facet_inradius_sq_eq hseg hSimp F hu hv hw huv huw hvw).1
  have hamgm := dcg_dual_cap_amgm_bound (C.canTangentLen_pos u) (C.canTangentLen_pos v)
    (C.canTangentLen_pos w) (C.le_canTangentMax u) (C.le_canTangentMax v) (C.le_canTangentMax w)
  have hsum_pos : 0 < C.canTangentLen u + C.canTangentLen v + C.canTangentLen w := by
    have := C.canTangentLen_pos u; have := C.canTangentLen_pos v; have := C.canTangentLen_pos w
    linarith
  have hrin_le : 1 - s ^ 2 ≤
      (1 / 3 : ℝ) * min (C.canTangentLen u ^ 2 + C.canTangentLen v ^ 2 + C.canTangentLen w ^ 2)
        (C.canTangentMax ^ 2) := by
    rw [hinr, div_le_iff₀ hsum_pos]
    linarith
  refine ⟨hmeas_eq, ?_, ?_⟩
  · have : 1 - s ≤ 1 - s ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  · calc 2 * Real.pi * (1 - s ^ 2)
        ≤ 2 * Real.pi * ((1 / 3 : ℝ) *
            min (C.canTangentLen u ^ 2 + C.canTangentLen v ^ 2 + C.canTangentLen w ^ 2)
              (C.canTangentMax ^ 2)) :=
          mul_le_mul_of_nonneg_left hrin_le (by positivity)
      _ = (2 * Real.pi / 3) *
            min (C.canTangentLen u ^ 2 + C.canTangentLen v ^ 2 + C.canTangentLen w ^ 2)
              (C.canTangentMax ^ 2) := by ring

-- tier: T1
/-- Open primal vertex caps are disjoint from closed primal vertex caps of distinct vertices. -/
theorem primalVertexOpenCap_disjoint_closedCap (hseg : C.HasEdgeSegmentTangency)
    {u v : C.P_can.Vertex} (huv : u ≠ v) :
    Disjoint (C.primalVertexOpenCap u) (C.primalVertexClosedCap v) := by
  rw [Set.disjoint_left]
  intro z hzu hzv
  have hdisj := C.primalVertexOpenCap_pairwiseDisjoint hseg huv
  -- Perturb `z` slightly toward `v.1 - C.c` along `RoundSphere 2 C.c C.r_mid`:
  have hnv_pos : 0 < ‖v.1 - C.c‖ := by
    rw [← dist_eq_norm]; exact C.r_mid_pos.trans (C.r_mid_lt_dist_vertex_center v)
  let x_v : Euc 3 := ‖v.1 - C.c‖⁻¹ • (v.1 - C.c)
  let x_z : Euc 3 := C.r_mid⁻¹ • (z.coeEuc - C.c)
  have hxv_n : ‖x_v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnv_pos, inv_mul_cancel₀ hnv_pos.ne']
  have hxz_n : ‖x_z‖ = 1 := by
    have hz_n : ‖z.coeEuc - C.c‖ = C.r_mid := z.norm_val_sub_center
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos C.r_mid_pos, hz_n,
      inv_mul_cancel₀ C.r_mid_pos.ne']
  have hzv_pos : 0 < ⟪x_z, x_v⟫ := by
    dsimp [x_z, x_v]
    rw [real_inner_smul_left, inner_smul_right]
    have h1 : C.r_mid ^ 2 ≤ ⟪z.coeEuc - C.c, v.1 - C.c⟫ := hzv
    exact mul_pos (inv_pos.mpr C.r_mid_pos)
      (mul_pos (inv_pos.mpr hnv_pos) (lt_of_lt_of_le (sq_pos_of_pos C.r_mid_pos) h1))
  let q_fn (t : ℝ) : Euc 3 := (1 - t) • x_z + t • x_v
  have hq_bounds : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 < ‖q_fn t‖ ∧ ‖q_fn t‖ ≤ 1 := by
    intro t ⟨ht0, ht1⟩
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    have hn1 : ‖(1 - t) • x_z‖ = 1 - t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos h1t, hxz_n, mul_one]
    have hn2 : ‖t • x_v‖ = t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hxv_n, mul_one]
    refine ⟨?_, ?_⟩
    · have hsq : 0 < ‖q_fn t‖ ^ 2 := by
        dsimp [q_fn]; rw [norm_add_sq_real, hn1, hn2, real_inner_smul_left, inner_smul_right]
        nlinarith [mul_pos (mul_pos h1t ht0) hzv_pos]
      exact norm_pos_iff.mpr (norm_ne_zero_iff.mp (sq_pos_iff.mp hsq))
    · calc ‖(1 - t) • x_z + t • x_v‖ ≤ ‖(1 - t) • x_z‖ + ‖t • x_v‖ := norm_add_le _ _
        _ = (1 - t) + t := by rw [hn1, hn2]
        _ = 1 := sub_add_cancel 1 t
  have hcont : ContinuousAt (fun t : ℝ ↦ ⟪(C.r_mid / ‖q_fn t‖) • q_fn t, u.1 - C.c⟫) 0 := by
    have hq0 : ‖q_fn 0‖ ≠ 0 := by simp [q_fn, hxz_n]
    have hq_cont : Continuous q_fn :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hsc : ContinuousAt (fun t : ℝ ↦ (C.r_mid / ‖q_fn t‖) • q_fn t) 0 :=
      (continuousAt_const.div hq_cont.norm.continuousAt hq0).smul hq_cont.continuousAt
    exact hsc.inner continuousAt_const
  have hval0 : ⟪(C.r_mid / ‖q_fn 0‖) • q_fn 0, u.1 - C.c⟫ = ⟪z.coeEuc - C.c, u.1 - C.c⟫ := by
    have hq0 : q_fn 0 = x_z := by simp [q_fn]
    rw [hq0, hxz_n, div_one]
    dsimp [x_z]
    rw [smul_smul, mul_inv_cancel₀ C.r_mid_pos.ne', one_smul]
  have hgt0 : C.r_mid ^ 2 < ⟪(C.r_mid / ‖q_fn 0‖) • q_fn 0, u.1 - C.c⟫ := hval0.symm ▸ hzu
  obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp
    (hcont.eventually (Ioi_mem_nhds hgt0))
  set t := min (δ / 2) (1 / 2)
  have ht_Ioo : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (half_pos hδ0) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨hqt_pos, hqt_le1⟩ := hq_bounds t ht_Ioo
  let z_t : RoundSphere 2 C.c C.r_mid := RoundSphere.ofSphere
    ⟨C.c + (C.r_mid / ‖q_fn t‖) • q_fn t, by
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos C.r_mid_pos hqt_pos), div_mul_cancel₀ _ hqt_pos.ne']⟩
  have hzt_u : z_t ∈ C.primalVertexOpenCap u := by
    change C.r_mid ^ 2 < ⟪(C.c + (C.r_mid / ‖q_fn t‖) • q_fn t) - C.c, u.1 - C.c⟫
    rw [add_sub_cancel_left]
    exact hδ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_Ioo.1]; linarith [min_le_left (δ / 2) (1 / 2)])
  have hzt_v : z_t ∈ C.primalVertexOpenCap v := by
    change C.r_mid ^ 2 < ⟪(C.c + (C.r_mid / ‖q_fn t‖) • q_fn t) - C.c, v.1 - C.c⟫
    rw [add_sub_cancel_left, real_inner_smul_left]
    have hqv_gt : ⟪x_z, v.1 - C.c⟫ < ⟪q_fn t, v.1 - C.c⟫ := by
      have hxv_ip : ⟪x_v, v.1 - C.c⟫ = ‖v.1 - C.c‖ := by
        dsimp [x_v]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
        field_simp [hnv_pos.ne']
      have hxz_lt : ⟪x_z, v.1 - C.c⟫ < ‖v.1 - C.c‖ := by
        by_contra hge
        push Not at hge
        have hle : ⟪x_z, v.1 - C.c⟫ ≤ ‖v.1 - C.c‖ := by
          calc ⟪x_z, v.1 - C.c⟫ ≤ ‖x_z‖ * ‖v.1 - C.c‖ := real_inner_le_norm _ _
            _ = ‖v.1 - C.c‖ := by rw [hxz_n, one_mul]
        have heq : ⟪x_z, v.1 - C.c⟫ = ‖v.1 - C.c‖ := le_antisymm hle hge
        have hz_open_v : z ∈ C.primalVertexOpenCap v := by
          change C.r_mid ^ 2 < ⟪z.coeEuc - C.c, v.1 - C.c⟫
          have hrel : ⟪z.coeEuc - C.c, v.1 - C.c⟫ = C.r_mid * ⟪x_z, v.1 - C.c⟫ := by
            dsimp [x_z]; rw [real_inner_smul_left]; field_simp [C.r_mid_pos.ne']
          rw [hrel, heq]
          have hgt := C.r_mid_lt_dist_vertex_center v
          rw [dist_eq_norm] at hgt
          nlinarith [C.r_mid_pos]
        exact Set.disjoint_left.mp hdisj hzu hz_open_v
      dsimp only [q_fn]
      rw [inner_add_left, real_inner_smul_left x_z (v.1 - C.c) (1 - t),
        real_inner_smul_left x_v (v.1 - C.c) t, hxv_ip]
      nlinarith [ht_Ioo.1]
    have hxz_ge : C.r_mid ≤ ⟪x_z, v.1 - C.c⟫ := by
      have hrel : ⟪z.coeEuc - C.c, v.1 - C.c⟫ = C.r_mid * ⟪x_z, v.1 - C.c⟫ := by
        dsimp [x_z]; rw [real_inner_smul_left]; field_simp [C.r_mid_pos.ne']
      have h1 : C.r_mid ^ 2 ≤ ⟪z.coeEuc - C.c, v.1 - C.c⟫ := hzv
      nlinarith [C.r_mid_pos]
    have hdiv_ge : C.r_mid ≤ C.r_mid / ‖q_fn t‖ :=
      (le_div_iff₀ hqt_pos).mpr (by nlinarith [C.r_mid_pos])
    nlinarith [C.r_mid_pos]
  exact Set.disjoint_left.mp hdisj hzt_u hzt_v

-- tier: T1
/-- Membership of `C.c + C.r_mid • y` (`‖y‖ = 1`) in `primalVertexClosedCap`/`OpenCap` in terms of
`⟪y, ‖u.1 - C.c‖⁻¹ • (u.1 - C.c)⟫` and `Real.cos (C.canCapAngle u)`. -/
theorem mem_primalVertexCap_iff_cos (u : C.P_can.Vertex) {y : Euc 3} (hy : ‖y‖ = 1) :
    let z : RoundSphere 2 C.c C.r_mid := RoundSphere.ofSphere
      ⟨C.c + C.r_mid • y, by
        rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos C.r_mid_pos, hy, mul_one]⟩
    (z ∈ C.primalVertexClosedCap u ↔
      Real.cos (C.canCapAngle u) ≤ ⟪y, ‖u.1 - C.c‖⁻¹ • (u.1 - C.c)⟫) ∧
    (z ∈ C.primalVertexOpenCap u ↔
      Real.cos (C.canCapAngle u) < ⟪y, ‖u.1 - C.c‖⁻¹ • (u.1 - C.c)⟫) := by
  dsimp only
  have hnu_pos : 0 < ‖u.1 - C.c‖ := by
    rw [← dist_eq_norm]; exact C.r_mid_pos.trans (C.r_mid_lt_dist_vertex_center u)
  have hcos : Real.cos (C.canCapAngle u) = C.r_mid / ‖u.1 - C.c‖ := by
    rw [(C.cos_and_sin_canCapAngle u).1]; dsimp [canVertexNormRatio]
    rw [dist_eq_norm, inv_div]
  have hscale : 0 < C.r_mid * ‖u.1 - C.c‖ := mul_pos C.r_mid_pos hnu_pos
  have hid1 : C.r_mid ^ 2 = (C.r_mid * ‖u.1 - C.c‖) * Real.cos (C.canCapAngle u) := by
    rw [hcos]; field_simp [hnu_pos.ne']
  have hid2 : ⟪(C.c + C.r_mid • y) - C.c, u.1 - C.c⟫ =
      (C.r_mid * ‖u.1 - C.c‖) * ⟪y, ‖u.1 - C.c‖⁻¹ • (u.1 - C.c)⟫ := by
    rw [add_sub_cancel_left, real_inner_smul_left, inner_smul_right]
    field_simp [hnu_pos.ne']
  constructor
  · change C.r_mid ^ 2 ≤ ⟪(C.c + C.r_mid • y) - C.c, u.1 - C.c⟫ ↔ _
    rw [hid1, hid2]
    exact ⟨fun h ↦ le_of_mul_le_mul_left h hscale, fun h ↦ mul_le_mul_of_nonneg_left h hscale.le⟩
  · change C.r_mid ^ 2 < ⟪(C.c + C.r_mid • y) - C.c, u.1 - C.c⟫ ↔ _
    rw [hid1, hid2]
    exact ⟨fun h ↦ lt_of_mul_lt_mul_left h hscale.le, fun h ↦ mul_lt_mul_of_pos_left h hscale⟩

-- tier: T1
/-- Algebraic complex-norm identity for two disks internally tangent to `∂D` at angles `θ_i, θ_j`
with radii `ρ_i, ρ_j`: `|(1 - ρ_i) e^{i θ_i} - (1 - ρ_j) e^{i θ_j}|^2 - (ρ_i + ρ_j)^2 =
4 (1 - ρ_i) (1 - ρ_j) sin^2((θ_j - θ_i) / 2) - 4 ρ_i ρ_j`. -/
theorem normSq_sub_stereoCenters_sub_sq (ρ_i ρ_j θ_i θ_j : ℝ) :
    Complex.normSq (((1 - ρ_i : ℝ) : ℂ) * Complex.exp ((θ_i : ℂ) * Complex.I) -
        ((1 - ρ_j : ℝ) : ℂ) * Complex.exp ((θ_j : ℂ) * Complex.I)) - (ρ_i + ρ_j) ^ 2 =
      4 * (1 - ρ_i) * (1 - ρ_j) * Real.sin ((θ_j - θ_i) / 2) ^ 2 - 4 * ρ_i * ρ_j := by
  set z_i : ℂ := ((1 - ρ_i : ℝ) : ℂ) * Complex.exp ((θ_i : ℂ) * Complex.I)
  set z_j : ℂ := ((1 - ρ_j : ℝ) : ℂ) * Complex.exp ((θ_j : ℂ) * Complex.I)
  have hzi_re : z_i.re = (1 - ρ_i) * Real.cos θ_i := by
    simp [z_i, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hzi_im : z_i.im = (1 - ρ_i) * Real.sin θ_i := by
    simp [z_i, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hzj_re : z_j.re = (1 - ρ_j) * Real.cos θ_j := by
    simp [z_j, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hzj_im : z_j.im = (1 - ρ_j) * Real.sin θ_j := by
    simp [z_j, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, hzi_re, hzi_im, hzj_re, hzj_im]
  have hc1 : Real.cos θ_i ^ 2 + Real.sin θ_i ^ 2 = 1 := Real.cos_sq_add_sin_sq θ_i
  have hc2 : Real.cos θ_j ^ 2 + Real.sin θ_j ^ 2 = 1 := Real.cos_sq_add_sin_sq θ_j
  have hcd : Real.cos (θ_j - θ_i) =
      Real.cos θ_j * Real.cos θ_i + Real.sin θ_j * Real.sin θ_i := Real.cos_sub θ_j θ_i
  have hhalf : 1 - Real.cos (θ_j - θ_i) = 2 * Real.sin ((θ_j - θ_i) / 2) ^ 2 := by
    have h1 := Real.cos_two_mul ((θ_j - θ_i) / 2)
    have h2 := Real.sin_sq_add_cos_sq ((θ_j - θ_i) / 2)
    rw [show 2 * ((θ_j - θ_i) / 2) = θ_j - θ_i by ring] at h1; linarith
  have hexp : ((1 - ρ_i) * Real.cos θ_i - (1 - ρ_j) * Real.cos θ_j) *
        ((1 - ρ_i) * Real.cos θ_i - (1 - ρ_j) * Real.cos θ_j) +
      ((1 - ρ_i) * Real.sin θ_i - (1 - ρ_j) * Real.sin θ_j) *
        ((1 - ρ_i) * Real.sin θ_i - (1 - ρ_j) * Real.sin θ_j) =
      (1 - ρ_i) ^ 2 * (Real.cos θ_i ^ 2 + Real.sin θ_i ^ 2) +
      (1 - ρ_j) ^ 2 * (Real.cos θ_j ^ 2 + Real.sin θ_j ^ 2) -
      2 * (1 - ρ_i) * (1 - ρ_j) *
        (Real.cos θ_j * Real.cos θ_i + Real.sin θ_j * Real.sin θ_i) := by ring
  rw [hexp, hc1, hc2, ← hcd]
  have hcos_eq : Real.cos (θ_j - θ_i) = 1 - 2 * Real.sin ((θ_j - θ_i) / 2) ^ 2 := by linarith
  rw [hcos_eq]; ring

-- tier: T2
/-- Helper for `exists_cyclic_stereo_neighbor_disks`: constructs the orthonormal tangent frame
`(e₁, e₂, unitV v)`, sorted cyclic angles `θ : Fin k → ℝ` in `(-π, π]`, neighbor ordering
`w : Fin k ≃ ↥N_v`, polar neighbor decomposition, and cyclic gaps `Δθ i ∈ (0, π)` summing to `2π`.
-/
theorem exists_cyclic_neighbor_angles (hseg : C.HasEdgeSegmentTangency) (v : C.P_can.Vertex) :
    let k := C.P_can.oneSkeleton.degree v
    let N_v := C.P_can.oneSkeleton.neighborFinset v
    let r_v := Real.tan (C.canCapAngle v / 2)
    let unitV : C.P_can.Vertex → Euc 3 := fun u ↦ ‖u.1 - C.c‖⁻¹ • (u.1 - C.c)
    3 ≤ k ∧ 0 < r_v ∧
    ∃ (e₁ e₂ : Euc 3) (w : Fin k ≃ ↥N_v) (θ : Fin k → ℝ),
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ‖unitV v‖ = 1 ∧
      ⟪e₁, e₂⟫ = 0 ∧ ⟪e₁, unitV v⟫ = 0 ∧ ⟪e₂, unitV v⟫ = 0 ∧
      StrictMono θ ∧ (∀ i, θ i ∈ Set.Ioc (-Real.pi) Real.pi) ∧
      (let gap (i : Fin k) : ℝ :=
          if h : i.1 + 1 < k then θ ⟨i.1 + 1, h⟩ - θ i
          else θ ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.2⟩ + 2 * Real.pi - θ i;
        (∀ i, 0 < gap i ∧ gap i < Real.pi) ∧ ∑ i : Fin k, gap i = 2 * Real.pi) ∧
      (∀ i : Fin k,
        unitV (w i).1 =
          Real.sin (C.canCapAngle v + C.canCapAngle (w i).1) •
            (Real.cos (θ i) • e₁ + Real.sin (θ i) • e₂) +
          Real.cos (C.canCapAngle v + C.canCapAngle (w i).1) • unitV v) := by
  dsimp only
  set k := C.P_can.oneSkeleton.degree v
  set N_v := C.P_can.oneSkeleton.neighborFinset v
  set r_v := Real.tan (C.canCapAngle v / 2)
  let unitV : C.P_can.Vertex → Euc 3 := fun u ↦ ‖u.1 - C.c‖⁻¹ • (u.1 - C.c)
  have hk_ge3 : 3 ≤ k :=
    SimpleGraph.IsThreeConnected.three_le_degree C.oneSkeleton_isThreeConnected v
  have hk_card : N_v.card = k := C.P_can.oneSkeleton.card_neighborFinset_eq_degree v
  have hαv := C.canCapAngle_mem_Ioo v
  have hrv_pos : 0 < r_v := by
    dsimp [r_v]; rw [Real.tan_eq_sin_div_cos]
    exact div_pos
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hαv.1]) (by linarith [hαv.2, Real.pi_pos]))
      (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hαv.1, Real.pi_pos], by linarith [hαv.2, Real.pi_pos]⟩)
  have hnv_pos : ∀ u : C.P_can.Vertex, 0 < ‖u.1 - C.c‖ := fun u ↦ by
    rw [← dist_eq_norm]; exact C.r_mid_pos.trans (C.r_mid_lt_dist_vertex_center u)
  have hunitV_n : ∀ u : C.P_can.Vertex, ‖unitV u‖ = 1 := fun u ↦ by
    dsimp [unitV]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hnv_pos u),
      inv_mul_cancel₀ (hnv_pos u).ne']
  set v_hat := unitV v
  have hvh_n : ‖v_hat‖ = 1 := hunitV_n v
  obtain ⟨hadj_ang, hne_ang⟩ := C.canCapAngle_angle_relations hseg
  -- Polar decomposition of every neighbor `u ∈ N_v`:
  let u_dir : ↥N_v → Euc 3 := fun u ↦ unitLinkDir C.P_can C.c v u.1
  have hu_polar : ∀ u : ↥N_v,
      ‖u_dir u‖ = 1 ∧ ⟪v_hat, u_dir u⟫ = 0 ∧
      unitV u.1 = Real.cos (C.canCapAngle v + C.canCapAngle u.1) • v_hat +
        Real.sin (C.canCapAngle v + C.canCapAngle u.1) • u_dir u ∧
      0 < ‖(u.1.1 - C.c) - ⟪v_hat, u.1.1 - C.c⟫ • v_hat‖ ∧
      ‖(u.1.1 - C.c) - ⟪v_hat, u.1.1 - C.c⟫ • v_hat‖ • u_dir u =
        (u.1.1 - C.c) - ⟪v_hat, u.1.1 - C.c⟫ • v_hat := by
    intro u
    set A := C.canCapAngle v + C.canCapAngle u.1
    have hadju : C.P_can.oneSkeleton.Adj v u.1 :=
      (C.P_can.oneSkeleton.mem_neighborFinset v u.1).mp u.2
    have hang_vu : InnerProductGeometry.angle (v.1 - C.c) (u.1.1 - C.c) = A := hadj_ang hadju
    have hin_vu : ⟪v_hat, unitV u.1⟫ = Real.cos A := by
      have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (v.1 - C.c) (u.1.1 - C.c)
      rw [hang_vu] at h
      dsimp [v_hat, unitV]
      rw [real_inner_smul_left, inner_smul_right, ← h]
      field_simp [(hnv_pos v).ne', (hnv_pos u.1).ne']
    set p_u := (u.1.1 - C.c) - ⟪v_hat, u.1.1 - C.c⟫ • v_hat
    have hpu_eq : ‖u.1.1 - C.c‖⁻¹ • p_u = unitV u.1 - Real.cos A • v_hat := by
      dsimp [p_u, unitV]; rw [smul_sub, smul_smul, ← hin_vu, inner_smul_right]
    have hsinA_pos : 0 < Real.sin A :=
      Real.sin_pos_of_pos_of_lt_pi (add_pos hαv.1 (C.canCapAngle_mem_Ioo u.1).1)
        (by linarith [hαv.2, (C.canCapAngle_mem_Ioo u.1).2])
    have hnorm_pu : ‖‖u.1.1 - C.c‖⁻¹ • p_u‖ = Real.sin A := by
      have hsq : ‖‖u.1.1 - C.c‖⁻¹ • p_u‖ ^ 2 = Real.sin A ^ 2 := by
        rw [hpu_eq, norm_sub_sq_real, hunitV_n u.1, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          hvh_n, inner_smul_right, real_inner_comm v_hat (unitV u.1), hin_vu]
        nlinarith [Real.sin_sq_add_cos_sq A]
      rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq hsinA_pos.le]
    have hpu_pos : 0 < ‖p_u‖ := by
      by_contra hnp
      have h0 : p_u = 0 := norm_le_zero_iff.mp (not_lt.mp hnp)
      rw [h0, smul_zero, norm_zero] at hnorm_pu; linarith
    have hud_def : u_dir u = ‖p_u‖⁻¹ • p_u := rfl
    have hud_n : ‖u_dir u‖ = 1 := by
      rw [hud_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpu_pos,
        inv_mul_cancel₀ hpu_pos.ne']
    have hud_orth : ⟪v_hat, u_dir u⟫ = 0 := by
      have hv1 : ⟪v_hat, v_hat⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hvh_n, one_pow]
      have hp_orth : ⟪v_hat, p_u⟫ = 0 := by
        dsimp only [p_u]; rw [inner_sub_right, real_inner_smul_right, hv1, mul_one, sub_self]
      rw [hud_def, real_inner_smul_right, hp_orth, mul_zero]
    have hud_eq : Real.sin A • u_dir u = ‖u.1.1 - C.c‖⁻¹ • p_u := by
      rw [hud_def, ← hnorm_pu, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hnv_pos u.1),
        smul_smul, mul_assoc, mul_inv_cancel₀ hpu_pos.ne', mul_one]
    have hmul_u : ‖p_u‖ • u_dir u = p_u := by
      rw [hud_def, smul_smul, mul_inv_cancel₀ hpu_pos.ne', one_smul]
    refine ⟨hud_n, hud_orth, ?_, hpu_pos, hmul_u⟩
    rw [hud_eq, hpu_eq]; abel
  -- Orthonormal basis `(e₁, e₂)` of `K_perp := (ℝ ∙ v_hat)ᗮ`:
  set K_perp := (Submodule.span ℝ ({v_hat} : Set (Euc 3)))ᗮ
  have hfin_K : Module.finrank ℝ K_perp = 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({v_hat} : Set (Euc 3)))
    have hsp1 : Module.finrank ℝ (Submodule.span ℝ ({v_hat} : Set (Euc 3))) = 1 :=
      finrank_span_singleton (fun h0 ↦ by rw [h0, norm_zero] at hvh_n; norm_num at hvh_n)
    have heuc3 : Module.finrank ℝ (Euc 3) = 3 := finrank_euclideanSpace_fin
    dsimp only [K_perp]; omega
  let ob := stdOrthonormalBasis ℝ K_perp
  let e₁ : Euc 3 := (ob ⟨0, by omega⟩).1
  let e₂ : Euc 3 := (ob ⟨1, by omega⟩).1
  have he₁_n : ‖e₁‖ = 1 := ob.norm_eq_one ⟨0, by omega⟩
  have he₂_n : ‖e₂‖ = 1 := ob.norm_eq_one ⟨1, by omega⟩
  have he₁₂ : ⟪e₁, e₂⟫ = 0 := by
    change ⟪ob ⟨0, by omega⟩, ob ⟨1, by omega⟩⟫ = 0
    exact ob.orthonormal.2 (fun h ↦ by have := congrArg Fin.val h; norm_num at this)
  have he₁v : ⟪e₁, v_hat⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (ob ⟨0, by omega⟩).2
  have he₂v : ⟪e₂, v_hat⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (ob ⟨1, by omega⟩).2
  have hK_decomp : ∀ q ∈ K_perp, q = ⟪e₁, q⟫ • e₁ + ⟪e₂, q⟫ • e₂ := by
    intro q hq
    let qK : K_perp := ⟨q, hq⟩
    have hrep := ob.sum_repr qK
    have hfin2 : (Finset.univ : Finset (Fin (Module.finrank ℝ K_perp))) =
        {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hi : i.1 < 2 := i.2.trans_eq hfin_K
      rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h0 | h1
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h1)
    rw [hfin2, Finset.sum_pair (fun h ↦ by have := congrArg Fin.val h; norm_num at this)] at hrep
    have hval := congrArg Subtype.val hrep
    simpa [e₁, e₂, qK, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
      using hval.symm
  have hud_K : ∀ u : ↥N_v, u_dir u ∈ K_perp := fun u ↦
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      ((real_inner_comm _ _).trans (hu_polar u).2.1)
  let zOf : ↥N_v → ℂ := fun u ↦ ⟨⟪e₁, u_dir u⟫, ⟪e₂, u_dir u⟫⟩
  have hz_norm : ∀ u : ↥N_v, ‖zOf u‖ = 1 := by
    intro u
    have h1 : ‖u_dir u‖ ^ 2 = 1 := by rw [(hu_polar u).1, one_pow]
    rw [hK_decomp (u_dir u) (hud_K u), norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, he₁_n, he₂_n,
      real_inner_smul_left, inner_smul_right, he₁₂] at h1
    rw [Complex.norm_def, Complex.normSq_mk]
    have hsq : ⟪e₁, u_dir u⟫ * ⟪e₁, u_dir u⟫ + ⟪e₂, u_dir u⟫ * ⟪e₂, u_dir u⟫ = 1 := by linarith
    rw [hsq, Real.sqrt_one]
  have hz_ne0 : ∀ u : ↥N_v, zOf u ≠ 0 := fun u h0 ↦ by
    have := hz_norm u; rw [h0, norm_zero] at this; norm_num at this
  let θOf : ↥N_v → ℝ := fun u ↦ Complex.arg (zOf u)
  have hcos_θ : ∀ u : ↥N_v, Real.cos (θOf u) = ⟪e₁, u_dir u⟫ := fun u ↦ by
    have h := Complex.cos_arg (hz_ne0 u); rwa [hz_norm u, div_one] at h
  have hsin_θ : ∀ u : ↥N_v, Real.sin (θOf u) = ⟪e₂, u_dir u⟫ := fun u ↦ by
    have h := Complex.sin_arg (zOf u); rwa [hz_norm u, div_one] at h
  have hud_trig : ∀ u : ↥N_v, u_dir u = Real.cos (θOf u) • e₁ + Real.sin (θOf u) • e₂ := fun u ↦ by
    rw [hcos_θ u, hsin_θ u]; exact hK_decomp (u_dir u) (hud_K u)
  -- Pairwise disjointness implies `u_dir` (and `θOf`) are injective on `↥N_v`:
  have hθ_inj : Function.Injective θOf := by
    intro u₁ u₂ heq
    by_contra hne
    have h12 : u₁.1 ≠ u₂.1 := fun h ↦ hne (Subtype.ext h)
    have hu_eq : u_dir u₁ = u_dir u₂ := by rw [hud_trig u₁, hud_trig u₂, heq]
    set A₁ := C.canCapAngle v + C.canCapAngle u₁.1
    set A₂ := C.canCapAngle v + C.canCapAngle u₂.1
    have hin_eq : ⟪unitV u₁.1, unitV u₂.1⟫ = Real.cos (A₁ - A₂) := by
      rw [(hu_polar u₁).2.2.1, (hu_polar u₂).2.2.1, hu_eq, Real.cos_sub]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, hvh_n, (hu_polar u₂).1, (hu_polar u₂).2.1,
        show ⟪u_dir u₂, v_hat⟫ = 0 from (real_inner_comm _ _).trans (hu_polar u₂).2.1]
      ring
    have hin_ang : ⟪unitV u₁.1, unitV u₂.1⟫ =
        Real.cos (InnerProductGeometry.angle (u₁.1.1 - C.c) (u₂.1.1 - C.c)) := by
      have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (u₁.1.1 - C.c) (u₂.1.1 - C.c)
      dsimp [unitV]; rw [real_inner_smul_left, inner_smul_right, ← h]
      field_simp [(hnv_pos u₁.1).ne', (hnv_pos u₂.1).ne']
    have hle_cos : ⟪unitV u₁.1, unitV u₂.1⟫ ≤
        Real.cos (C.canCapAngle u₁.1 + C.canCapAngle u₂.1) := by
      rw [hin_ang]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨add_nonneg (C.canCapAngle_mem_Ioo u₁.1).1.le (C.canCapAngle_mem_Ioo u₂.1).1.le,
          by linarith [(C.canCapAngle_mem_Ioo u₁.1).2, (C.canCapAngle_mem_Ioo u₂.1).2]⟩
        ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
        (hne_ang h12)
    rw [hin_eq] at hle_cos
    have habs_lt : |A₁ - A₂| < C.canCapAngle u₁.1 + C.canCapAngle u₂.1 := by
      dsimp [A₁, A₂]; rw [show C.canCapAngle v + C.canCapAngle u₁.1 -
        (C.canCapAngle v + C.canCapAngle u₂.1) = C.canCapAngle u₁.1 - C.canCapAngle u₂.1 by ring]
      rw [abs_lt]
      constructor <;> linarith [(C.canCapAngle_mem_Ioo u₁.1).1, (C.canCapAngle_mem_Ioo u₂.1).1]
    have hcos_abs : Real.cos (A₁ - A₂) = Real.cos |A₁ - A₂| := by
      rcases le_or_gt 0 (A₁ - A₂) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.cos_neg]
    rw [hcos_abs] at hle_cos
    have hstrict := Real.strictAntiOn_cos
      ⟨abs_nonneg _, (habs_lt.trans
        (by linarith [(C.canCapAngle_mem_Ioo u₁.1).2, (C.canCapAngle_mem_Ioo u₂.1).2])).le⟩
      ⟨add_nonneg (C.canCapAngle_mem_Ioo u₁.1).1.le (C.canCapAngle_mem_Ioo u₂.1).1.le,
        by linarith [(C.canCapAngle_mem_Ioo u₁.1).2, (C.canCapAngle_mem_Ioo u₂.1).2]⟩
      habs_lt
    linarith
  -- Sort the `k` angles `θ_0 < θ_1 < ... < θ_{k-1}` in `(-π, π]`:
  set S_θ : Finset ℝ := (Finset.univ : Finset ↥N_v).image θOf
  have hcard_Sθ : S_θ.card = k := by
    rw [Finset.card_image_of_injective _ hθ_inj, Finset.card_univ, Fintype.card_coe, hk_card]
  let iso_θ : Fin k ≃o ↥S_θ := S_θ.orderIsoOfFin hcard_Sθ
  let θ : Fin k → ℝ := fun i ↦ (iso_θ i).1
  have hθ_mono : StrictMono θ := fun a b hab ↦ iso_θ.strictMono hab
  have hmem_orig : ∀ i : Fin k, ∃ u : ↥N_v, θOf u = θ i := fun i ↦
    Finset.mem_image.mp (iso_θ i).2 |>.imp fun _ hu ↦ hu.2
  let wFun (i : Fin k) : ↥N_v := Classical.choose (hmem_orig i)
  have hwFun_θ : ∀ i : Fin k, θOf (wFun i) = θ i := fun i ↦ Classical.choose_spec (hmem_orig i)
  have hwFun_inj : Function.Injective wFun := fun i j h ↦
    iso_θ.injective (Subtype.ext ((hwFun_θ i).symm.trans (h ▸ hwFun_θ j)))
  let w : Fin k ≃ ↥N_v := Equiv.ofBijective wFun
    ((Fintype.bijective_iff_injective_and_card wFun).mpr
      ⟨hwFun_inj, by rw [Fintype.card_fin, Fintype.card_coe, hk_card]⟩)
  have hw_θ : ∀ i : Fin k, θOf (w i) = θ i := hwFun_θ
  have hθ_Ioc : ∀ i : Fin k, θ i ∈ Set.Ioc (-Real.pi) Real.pi := fun i ↦
    (hw_θ i) ▸ Complex.arg_mem_Ioc (zOf (w i))
  -- Cyclic gaps `gap i ∈ (0, π)` summing to `2π`:
  let gap (i : Fin k) : ℝ :=
    if h : i.1 + 1 < k then θ ⟨i.1 + 1, h⟩ - θ i
    else θ ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.2⟩ + 2 * Real.pi - θ i
  have hgap_pos : ∀ i : Fin k, 0 < gap i := by
    intro i; dsimp only [gap]; split_ifs with hi
    · exact sub_pos.mpr (hθ_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)))
    · linarith [(hθ_Ioc ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.2⟩).1, (hθ_Ioc i).2]
  have hgap_sum : ∑ i : Fin k, gap i = 2 * Real.pi := by
    let gVal (r : ℕ) : ℝ := if hr : r < k then θ ⟨r, hr⟩ else 0
    have htel : ∀ m : ℕ, (∑ j ∈ Finset.range m, (gVal (j + 1) - gVal j)) = gVal m - gVal 0 := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    let gNat (j : ℕ) : ℝ := if hj : j < k then gap ⟨j, hj⟩ else 0
    have h1 : ∑ i : Fin k, gap i = ∑ i : Fin k, gNat i.1 :=
      Finset.sum_congr rfl fun i _ ↦ by simp only [gNat, i.2, ↓reduceDIte]
    have hsplit : ∑ i : Fin k, gap i =
        (∑ j ∈ Finset.range (k - 1), gNat j) + gNat (k - 1) := by
      rw [h1, Fin.sum_univ_eq_sum_range gNat k]
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      exact Finset.sum_range_succ gNat (k - 1)
    rw [hsplit]
    have hhead : (∑ j ∈ Finset.range (k - 1), gNat j) = gVal (k - 1) - gVal 0 := by
      rw [← htel (k - 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : j + 1 < k := by have := Finset.mem_range.mp hj; omega
      have hjk : j < k := by omega
      simp only [gNat, gVal, hjk, hj1, ↓reduceDIte]
      change gap ⟨j, hjk⟩ = θ ⟨j + 1, hj1⟩ - θ ⟨j, hjk⟩
      dsimp only [gap]; rw [dite_eq_left_of_eq_true (eq_true hj1)]
    have htail : gNat (k - 1) = gVal 0 + 2 * Real.pi - gVal (k - 1) := by
      have hk1 : k - 1 < k := by omega
      have hnot : ¬ ((k - 1) + 1 < k) := by omega
      simp only [gNat, gVal, hk1, (by omega : 0 < k), ↓reduceDIte]
      dsimp only [gap]; rw [dite_eq_right_of_eq_false (eq_false hnot)]
    rw [hhead, htail]; ring
  -- Prove `gap i < π` for every `i : Fin k` via `exists_adj_gt_of_lt` + `C.c_mem_interior`:
  have hgap_lt_pi : ∀ i : Fin k, gap i < Real.pi := by
    intro i
    by_contra hge
    push Not at hge
    set φ_mid := θ i + gap i / 2
    have hcos_nonpos : ∀ j : Fin k, Real.cos (θ j - φ_mid) ≤ 0 := by
      intro j
      have hcos_half : ∀ t : ℝ, Real.pi / 2 ≤ t → t ≤ 3 * Real.pi / 2 → Real.cos t ≤ 0 := by
        intro t ht1 ht2
        have hrew : Real.cos t = -Real.sin (t - Real.pi / 2) := by
          conv_lhs => rw [show t = (t - Real.pi / 2) + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
        rw [hrew]
        have hsn : 0 ≤ Real.sin (t - Real.pi / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        linarith
      by_cases hi : i.1 + 1 < k
      · have hgi : gap i = θ ⟨i.1 + 1, hi⟩ - θ i := by
          dsimp only [gap]; rw [dite_eq_left_of_eq_true (eq_true hi)]
        have hθi_le0 : θ i ≤ 0 := by linarith [(hθ_Ioc ⟨i.1 + 1, hi⟩).2]
        have hθi1_ge0 : 0 ≤ θ ⟨i.1 + 1, hi⟩ := by linarith [(hθ_Ioc i).1]
        by_cases hji : j ≤ i
        · rw [← Real.cos_neg, neg_sub]
          have hle_θ : θ j ≤ θ i := hθ_mono.monotone hji
          exact hcos_half (φ_mid - θ j) (by dsimp [φ_mid]; linarith)
            (by dsimp [φ_mid]; linarith [(hθ_Ioc j).1, (hθ_Ioc ⟨i.1 + 1, hi⟩).2])
        · have hij : ⟨i.1 + 1, hi⟩ ≤ j := Fin.mk_le_mk.mpr (by omega)
          have hge_θ : θ ⟨i.1 + 1, hi⟩ ≤ θ j := hθ_mono.monotone hij
          exact hcos_half (θ j - φ_mid) (by dsimp [φ_mid]; linarith)
            (by dsimp [φ_mid]; linarith [(hθ_Ioc j).2, (hθ_Ioc i).1])
      · have hi_eq : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hgi : gap i = θ ⟨0, by omega⟩ + 2 * Real.pi - θ i := by
          dsimp only [gap]; rw [dite_eq_right_of_eq_false (eq_false hi)]
        have hθ0_le : θ ⟨0, by omega⟩ ≤ θ j := hθ_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
        have hθj_le : θ j ≤ θ i :=
          hθ_mono.monotone (by rw [hi_eq]; exact Fin.mk_le_mk.mpr (by omega))
        set t := θ j - (θ ⟨0, by omega⟩ + θ i) / 2
        have hrew : θ j - φ_mid = t - Real.pi := by dsimp [t, φ_mid]; linarith
        rw [hrew, Real.cos_sub_pi]
        have ht1 : -(Real.pi / 2) ≤ t := by dsimp [t]; linarith
        have ht2 : t ≤ Real.pi / 2 := by dsimp [t]; linarith
        linarith [Real.cos_nonneg_of_mem_Icc ⟨ht1, ht2⟩]
    let ξ : Euc 3 := Real.cos φ_mid • e₁ + Real.sin φ_mid • e₂
    have hξ_n : ‖ξ‖ = 1 := by
      have hsq : ‖ξ‖ ^ 2 = 1 := by
        dsimp [ξ]; rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, mul_pow, sq_abs, sq_abs, he₁_n, he₂_n, real_inner_smul_left, inner_smul_right,
          he₁₂]
        linarith [Real.cos_sq_add_sin_sq φ_mid]
      exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg ξ])
    have hξ_v : ⟪ξ, v_hat⟫ = 0 := by
      dsimp [ξ]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, he₁v, he₂v]; ring
    have hξ_vc : ⟪ξ, v.1 - C.c⟫ = 0 := by
      have hrew : v.1 - C.c = ‖v.1 - C.c‖ • v_hat := by
        dsimp [v_hat, unitV]; rw [smul_smul, mul_inv_cancel₀ (hnv_pos v).ne', one_smul]
      rw [hrew, inner_smul_right, hξ_v, mul_zero]
    have hξ_nbr : ∀ u : ↥N_v, ⟪ξ, u.1.1 - v.1⟫ ≤ 0 := by
      intro u
      obtain ⟨j, rfl⟩ := w.surjective u
      have hsplit : (w j).1.1 - v.1 =
          ((w j).1.1 - C.c - ⟪v_hat, (w j).1.1 - C.c⟫ • v_hat) +
            (⟪v_hat, (w j).1.1 - C.c⟫ • v_hat - (v.1 - C.c)) := by abel
      have hrest : ⟪ξ, ⟪v_hat, (w j).1.1 - C.c⟫ • v_hat - (v.1 - C.c)⟫ = 0 := by
        rw [inner_sub_right, inner_smul_right, hξ_v, hξ_vc, mul_zero, sub_zero]
      rw [hsplit, inner_add_right, hrest, add_zero, ← (hu_polar (w j)).2.2.2.2, inner_smul_right]
      have hip : ⟪ξ, u_dir (w j)⟫ = Real.cos (θ j - φ_mid) := by
        rw [hud_trig (w j), hw_θ j, Real.cos_sub]
        dsimp [ξ]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
          real_inner_self_eq_norm_sq, he₁_n, he₂_n, he₁₂,
          show ⟪e₂, e₁⟫ = 0 from (real_inner_comm e₁ e₂).trans he₁₂]
        ring
      rw [hip]
      exact mul_nonpos_of_nonneg_of_nonpos (hu_polar (w j)).2.2.2.1.le (hcos_nonpos j)
    let ℓ : Euc 3 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Euc 3) ξ
    have hℓ_le_v : ∀ u : C.P_can.Vertex, ℓ u.1 ≤ ℓ v.1 := by
      intro u
      by_contra hgt
      push Not at hgt
      have hexp : IsExposed ℝ C.P_can.carrier C.P_can.carrier := fun _ ↦ ⟨0, by simp⟩
      obtain ⟨u', _, hadj', hlt'⟩ := C.P_can.exists_adj_gt_of_lt hexp v.2.1 ℓ ⟨u, u.2.1, hgt⟩
      have hmem' : u' ∈ N_v := (C.P_can.oneSkeleton.mem_neighborFinset v u').mpr hadj'
      have hle' := hξ_nbr ⟨u', hmem'⟩
      have hdiff : ℓ u'.1 - ℓ v.1 = ⟪ξ, u'.1 - v.1⟫ := by
        change ⟪ξ, u'.1⟫ - ⟪ξ, v.1⟫ = _; rw [← inner_sub_right]
      linarith
    have hℓ_carrier : ∀ x ∈ C.P_can.carrier, ℓ x ≤ ℓ v.1 := by
      change C.P_can.carrier ⊆ {x : Euc 3 | ℓ x ≤ ℓ v.1}
      rw [C.P_can.carrier_eq_convexHull_vertices]
      refine convexHull_min (fun x hx ↦ hℓ_le_v ⟨x, hx⟩) ?_
      intro x₁ hx₁ x₂ hx₂ a b ha hb hab
      show ℓ (a • x₁ + b • x₂) ≤ ℓ v.1
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      calc a * ℓ x₁ + b * ℓ x₂ ≤ a * ℓ v.1 + b * ℓ v.1 :=
            add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb)
        _ = ℓ v.1 := by rw [← add_mul, hab, one_mul]
    obtain ⟨ε, hε0, hball⟩ := Metric.isOpen_iff.mp isOpen_interior C.c C.c_mem_interior
    have hpt_in : C.c + (ε / 2) • ξ ∈ C.P_can.carrier := by
      refine interior_subset (hball ?_)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (half_pos hε0), hξ_n, mul_one]
      linarith
    have hle_pt := hℓ_carrier _ hpt_in
    have hdiff_pt : ℓ (C.c + (ε / 2) • ξ) - ℓ v.1 = ε / 2 := by
      change ⟪ξ, C.c + (ε / 2) • ξ⟫ - ⟪ξ, v.1⟫ = _
      rw [← inner_sub_right, show C.c + (ε / 2) • ξ - v.1 = (ε / 2) • ξ - (v.1 - C.c) by abel,
        inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hξ_n, hξ_vc]
      ring
    linarith
  have hunit_w : ∀ i : Fin k,
      unitV (w i).1 =
        Real.sin (C.canCapAngle v + C.canCapAngle (w i).1) •
          (Real.cos (θ i) • e₁ + Real.sin (θ i) • e₂) +
        Real.cos (C.canCapAngle v + C.canCapAngle (w i).1) • v_hat := fun i ↦ by
    rw [(hu_polar (w i)).2.2.1, hud_trig (w i), hw_θ i]; abel
  exact ⟨hk_ge3, hrv_pos, e₁, e₂, w, θ, he₁_n, he₂_n, hvh_n, he₁₂, he₁v, he₂v,
    hθ_mono, hθ_Ioc, ⟨fun i ↦ ⟨hgap_pos i, hgap_lt_pi i⟩, hgap_sum⟩, hunit_w⟩

-- tier: T1
/-- Complex norm-squared identity for the stereographic tangency point `q` of two adjacent disks
(`DCG eq:stereo-tangency-radius`). -/
theorem stereo_tangency_normSq_alg {x_i x_j θ_i θ_j : ℝ}
    (hxi_pos : 0 < x_i) (hxj_pos : 0 < x_j)
    (hsin_eq : Real.sin ((θ_j - θ_i) / 2) ^ 2 = x_i * x_j) :
    ‖(((x_j : ℝ) : ℂ) * Complex.exp ((θ_i : ℂ) * Complex.I) +
        ((x_i : ℝ) : ℂ) * Complex.exp ((θ_j : ℂ) * Complex.I)) /
      (((x_i + x_j + 2 * x_i * x_j : ℝ) : ℂ))‖ ^ 2 =
      (x_i + x_j - 2 * x_i * x_j) / (x_i + x_j + 2 * x_i * x_j) := by
  rw [← Complex.normSq_eq_norm_sq, map_div₀, Complex.normSq_ofReal]
  have hnum : Complex.normSq (((x_j : ℝ) : ℂ) * Complex.exp ((θ_i : ℂ) * Complex.I) +
      ((x_i : ℝ) : ℂ) * Complex.exp ((θ_j : ℂ) * Complex.I)) =
      (x_i + x_j - 2 * x_i * x_j) * (x_i + x_j + 2 * x_i * x_j) := by
    rw [Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    have hc1 := Real.cos_sq_add_sin_sq θ_i
    have hc2 := Real.cos_sq_add_sin_sq θ_j
    have hcd : Real.cos (θ_j - θ_i) = Real.cos θ_j * Real.cos θ_i +
        Real.sin θ_j * Real.sin θ_i := Real.cos_sub θ_j θ_i
    have hcos_val : Real.cos (θ_j - θ_i) = 1 - 2 * x_i * x_j := by
      have h1 := Real.cos_two_mul ((θ_j - θ_i) / 2)
      have h2 := Real.sin_sq_add_cos_sq ((θ_j - θ_i) / 2)
      rw [show 2 * ((θ_j - θ_i) / 2) = θ_j - θ_i by ring] at h1
      linarith [hsin_eq]
    have hexp : (x_j * Real.cos θ_i + x_i * Real.cos θ_j) *
          (x_j * Real.cos θ_i + x_i * Real.cos θ_j) +
        (x_j * Real.sin θ_i + x_i * Real.sin θ_j) *
          (x_j * Real.sin θ_i + x_i * Real.sin θ_j) =
        x_j ^ 2 * (Real.cos θ_i ^ 2 + Real.sin θ_i ^ 2) +
        x_i ^ 2 * (Real.cos θ_j ^ 2 + Real.sin θ_j ^ 2) +
        2 * x_i * x_j *
          (Real.cos θ_j * Real.cos θ_i + Real.sin θ_j * Real.sin θ_i) := by ring
    rw [hexp, hc1, hc2, ← hcd, hcos_val]; ring
  rw [hnum]
  have hd_ne : x_i + x_j + 2 * x_i * x_j ≠ 0 := by positivity
  exact mul_div_mul_right _ _ hd_ne

-- tier: T2
/-- Helper for `exists_cyclic_stereo_neighbor_disks`: proves exact tangency equality
`sin^2((θ_j - θ_i)/2) = x_i x_j` and `eq:stereo-tangency-radius` whenever `w_i ~ w_j`. -/
theorem stereo_adj_tangency_formula (hseg : C.HasEdgeSegmentTangency) (v : C.P_can.Vertex)
    {e₁ e₂ : Euc 3}
    {w : Fin (C.P_can.oneSkeleton.degree v) ≃ ↥(C.P_can.oneSkeleton.neighborFinset v)}
    {θ : Fin (C.P_can.oneSkeleton.degree v) → ℝ}
    (hrv_pos : 0 < Real.tan (C.canCapAngle v / 2))
    (he₁_n : ‖e₁‖ = 1) (he₂_n : ‖e₂‖ = 1)
    (hvh_n : ‖‖v.1 - C.c‖⁻¹ • (v.1 - C.c)‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫ = 0)
    (he₁v : ⟪e₁, ‖v.1 - C.c‖⁻¹ • (v.1 - C.c)⟫ = 0)
    (he₂v : ⟪e₂, ‖v.1 - C.c‖⁻¹ • (v.1 - C.c)⟫ = 0)
    (hdisk_props : ∀ i : Fin (C.P_can.oneSkeleton.degree v),
      let x_i := C.stereoNeighborRatio v (w i).1
      let ρ_i := x_i / (1 + x_i)
      let z_i : ℂ := ((1 - ρ_i : ℝ) : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I)
      0 < ρ_i ∧ ρ_i < 1 ∧
      ∀ z : ℂ, Real.cos (C.canCapAngle (w i).1) ≤
        ⟪invRescaledStereoProj e₁ e₂ (‖v.1 - C.c‖⁻¹ • (v.1 - C.c))
          (Real.tan (C.canCapAngle v / 2)) z,
          ‖(w i).1.1 - C.c‖⁻¹ • ((w i).1.1 - C.c)⟫ ↔ z ∈ Metric.closedBall z_i ρ_i)
    (hpair_sin : ∀ i j : Fin (C.P_can.oneSkeleton.degree v), i ≠ j →
      C.stereoNeighborRatio v (w i).1 * C.stereoNeighborRatio v (w j).1 ≤
        Real.sin ((θ j - θ i) / 2) ^ 2)
    (i j : Fin (C.P_can.oneSkeleton.degree v))
    (hadj_ij : C.P_can.oneSkeleton.Adj (w i).1 (w j).1) :
    let r_v := Real.tan (C.canCapAngle v / 2)
    let v_hat : Euc 3 := ‖v.1 - C.c‖⁻¹ • (v.1 - C.c)
    let x_i := C.stereoNeighborRatio v (w i).1
    let x_j := C.stereoNeighborRatio v (w j).1
    let ρ_i := x_i / (1 + x_i)
    let ρ_j := x_j / (1 + x_j)
    let z_i : ℂ := ((1 - ρ_i : ℝ) : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I)
    let z_j : ℂ := ((1 - ρ_j : ℝ) : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)
    let q := rescaledStereoProj e₁ e₂ v_hat r_v
      (C.r_mid⁻¹ • (C.tangencyPoint s((w i).1, (w j).1) - C.c))
    Real.sin ((θ j - θ i) / 2) ^ 2 = x_i * x_j ∧
    q ∈ Metric.closedBall z_i ρ_i ∧ q ∈ Metric.closedBall z_j ρ_j ∧
    q = (((x_j : ℝ) : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I) +
          ((x_i : ℝ) : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)) /
        (((x_i + x_j + 2 * x_i * x_j : ℝ) : ℂ)) ∧
    1 - ‖q‖ ^ 2 = 4 * x_i * x_j / (2 * x_i * x_j + x_i + x_j) ∧
    1 - ‖q‖ ^ 2 = 4 / (2 + x_i⁻¹ + x_j⁻¹) := by
  dsimp only
  set r_v := Real.tan (C.canCapAngle v / 2)
  set v_hat : Euc 3 := ‖v.1 - C.c‖⁻¹ • (v.1 - C.c)
  have hαv := C.canCapAngle_mem_Ioo v
  have hij : i ≠ j := fun h ↦ hadj_ij.ne (congrArg (fun idx ↦ (w idx).1) h)
  set x_i := C.stereoNeighborRatio v (w i).1
  set x_j := C.stereoNeighborRatio v (w j).1
  have hxi_pos : 0 < x_i := (C.stereoNeighborRatio_eq_tangent v (w i).1).1
  have hxj_pos : 0 < x_j := (C.stereoNeighborRatio_eq_tangent v (w j).1).1
  set ρ_i := x_i / (1 + x_i)
  set ρ_j := x_j / (1 + x_j)
  have hρi_pos : 0 < ρ_i := (hdisk_props i).1
  have hρi_lt1 : ρ_i < 1 := (hdisk_props i).2.1
  have hρj_pos : 0 < ρ_j := (hdisk_props j).1
  have hρj_lt1 : ρ_j < 1 := (hdisk_props j).2.1
  set uθ_i : ℂ := Complex.exp ((θ i : ℂ) * Complex.I)
  set uθ_j : ℂ := Complex.exp ((θ j : ℂ) * Complex.I)
  set z_i : ℂ := ((1 - ρ_i : ℝ) : ℂ) * uθ_i
  set z_j : ℂ := ((1 - ρ_j : ℝ) : ℂ) * uθ_j
  set p_ij : Euc 3 := C.r_mid⁻¹ • (C.tangencyPoint s((w i).1, (w j).1) - C.c)
  have hp_n : ‖p_ij‖ = 1 := by
    dsimp [p_ij]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos C.r_mid_pos,
      C.norm_tangencyPoint_sub_center (C.P_can.oneSkeleton.mem_edgeSet.mpr hadj_ij),
      inv_mul_cancel₀ C.r_mid_pos.ne']
  have hp_eq_sph : C.c + C.r_mid • p_ij = C.tangencyPoint s((w i).1, (w j).1) := by
    dsimp [p_ij]; rw [smul_smul, mul_inv_cancel₀ C.r_mid_pos.ne', one_smul, add_sub_cancel]
  have hp_mem_caps := C.tangencyPoint_mem_primalVertexClosedCap hadj_ij
  have hp_not_open_v : ⟪p_ij, v_hat⟫ ≤ Real.cos (C.canCapAngle v) := by
    have hv_ne_wi : v ≠ (w i).1 :=
      ((C.P_can.oneSkeleton.mem_neighborFinset v (w i).1).mp (w i).2).ne
    have hnot := Set.disjoint_right.mp (C.primalVertexOpenCap_disjoint_closedCap hseg hv_ne_wi)
      hp_mem_caps.1
    have hiff := (C.mem_primalVertexCap_iff_cos v hp_n).2
    have hsph_eq : RoundSphere.ofSphere ⟨C.c + C.r_mid • p_ij, by
        rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos C.r_mid_pos, hp_n, mul_one]⟩ =
        RoundSphere.ofSphere ⟨C.tangencyPoint s((w i).1, (w j).1),
          C.tangencyPoint_adj_mem_sphere hadj_ij⟩ := by
      congr 1; exact Subtype.ext hp_eq_sph
    rw [hsph_eq] at hiff
    exact not_lt.mp (mt hiff.mpr hnot)
  have hcos_lt1 : Real.cos (C.canCapAngle v) < 1 := by
    have h1 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hαv.1.le, by linarith [hαv.2, Real.pi_pos]⟩ hαv.1
    simpa using h1
  set q := rescaledStereoProj e₁ e₂ v_hat r_v p_ij
  have hinv_q := (rescaledStereoProj_inv_identities he₁_n he₂_n hvh_n he₁₂ he₁v he₂v hrv_pos).2
    p_ij hp_n (hp_not_open_v.trans_lt hcos_lt1)
  have hq_Bi : q ∈ Metric.closedBall z_i ρ_i := by
    refine ((hdisk_props i).2.2 q).mp ?_
    rw [hinv_q]
    have hiff := (C.mem_primalVertexCap_iff_cos (w i).1 hp_n).1
    have hsph_eq : RoundSphere.ofSphere ⟨C.c + C.r_mid • p_ij, by
        rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos C.r_mid_pos, hp_n, mul_one]⟩ =
        RoundSphere.ofSphere ⟨C.tangencyPoint s((w i).1, (w j).1),
          C.tangencyPoint_adj_mem_sphere hadj_ij⟩ := by
      congr 1; exact Subtype.ext hp_eq_sph
    exact hiff.mp (hsph_eq.symm ▸ hp_mem_caps.1)
  have hq_Bj : q ∈ Metric.closedBall z_j ρ_j := by
    refine ((hdisk_props j).2.2 q).mp ?_
    rw [hinv_q]
    have hiff := (C.mem_primalVertexCap_iff_cos (w j).1 hp_n).1
    have hsph_eq : RoundSphere.ofSphere ⟨C.c + C.r_mid • p_ij, by
        rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos C.r_mid_pos, hp_n, mul_one]⟩ =
        RoundSphere.ofSphere ⟨C.tangencyPoint s((w i).1, (w j).1),
          C.tangencyPoint_adj_mem_sphere hadj_ij⟩ := by
      congr 1; exact Subtype.ext hp_eq_sph
    exact hiff.mp (hsph_eq.symm ▸ hp_mem_caps.2)
  have hdist_le : ‖z_i - z_j‖ ≤ ρ_i + ρ_j := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hq_Bi hq_Bj
    calc ‖z_i - z_j‖ = ‖(z_i - q) + (q - z_j)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖z_i - q‖ + ‖q - z_j‖ := norm_add_le _ _
      _ = ‖q - z_i‖ + ‖q - z_j‖ := by rw [norm_sub_rev]
      _ ≤ ρ_i + ρ_j := add_le_add hq_Bi hq_Bj
  have hsin_ge : x_i * x_j ≤ Real.sin ((θ j - θ i) / 2) ^ 2 := hpair_sin i j hij
  have hns_expand : Complex.normSq (z_i - z_j) - (ρ_i + ρ_j) ^ 2 =
      4 * (1 - ρ_i) * (1 - ρ_j) * Real.sin ((θ j - θ i) / 2) ^ 2 - 4 * ρ_i * ρ_j :=
    normSq_sub_stereoCenters_sub_sq ρ_i ρ_j (θ i) (θ j)
  have hsin_eq : Real.sin ((θ j - θ i) / 2) ^ 2 = x_i * x_j := by
    have hle0 : 4 * (1 - ρ_i) * (1 - ρ_j) * Real.sin ((θ j - θ i) / 2) ^ 2 - 4 * ρ_i * ρ_j ≤ 0 := by
      rw [← hns_expand, Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (z_i - z_j)]
    have hxi_eq : ρ_i / (1 - ρ_i) = x_i := by
      dsimp [ρ_i]; field_simp [(by linarith : 1 + x_i ≠ 0)]; ring
    have hxj_eq : ρ_j / (1 - ρ_j) = x_j := by
      dsimp [ρ_j]; field_simp [(by linarith : 1 + x_j ≠ 0)]; ring
    have hd_pos : 0 < (1 - ρ_i) * (1 - ρ_j) := mul_pos (by linarith) (by linarith)
    have hle_x : Real.sin ((θ j - θ i) / 2) ^ 2 ≤ x_i * x_j := by
      rw [← hxi_eq, ← hxj_eq, div_mul_div_comm, le_div_iff₀ hd_pos]; linarith
    exact le_antisymm hle_x hsin_ge
  have hdist_eq : ‖z_j - z_i‖ = ρ_i + ρ_j := by
    have hns0 : Complex.normSq (z_i - z_j) = (ρ_i + ρ_j) ^ 2 := by
      have hxi_eq : ρ_i = x_i * (1 - ρ_i) := by
        dsimp [ρ_i]; field_simp [(by linarith : 1 + x_i ≠ 0)]; ring
      have hxj_eq : ρ_j = x_j * (1 - ρ_j) := by
        dsimp [ρ_j]; field_simp [(by linarith : 1 + x_j ≠ 0)]; ring
      have : 4 * (1 - ρ_i) * (1 - ρ_j) * Real.sin ((θ j - θ i) / 2) ^ 2 - 4 * ρ_i * ρ_j = 0 := by
        rw [hsin_eq]
        linear_combination -4 * ρ_j * hxi_eq - 4 * x_i * (1 - ρ_i) * hxj_eq
      linarith
    rw [norm_sub_rev]
    rw [Complex.normSq_eq_norm_sq] at hns0
    exact (sq_eq_sq₀ (norm_nonneg _) (by linarith)).mp hns0
  have hq_lin : ((ρ_j : ℝ) : ℂ) * (q - z_i) = ((ρ_i : ℝ) : ℂ) * (z_j - q) := by
    set u := q - z_i
    set v' := z_j - q
    have huv_eq : u + v' = z_j - z_i := by dsimp [u, v']; ring
    have hu_le : ‖u‖ ≤ ρ_i := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hq_Bi; exact hq_Bi
    have hv_le : ‖v'‖ ≤ ρ_j := by
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] at hq_Bj; exact hq_Bj
    have hpar : Complex.normSq (((ρ_j : ℝ) : ℂ) * u - ((ρ_i : ℝ) : ℂ) * v') +
        ρ_i * ρ_j * Complex.normSq (u + v') =
        ρ_j * (ρ_i + ρ_j) * Complex.normSq u + ρ_i * (ρ_i + ρ_j) * Complex.normSq v' := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero]
      ring
    have hle0 : Complex.normSq (((ρ_j : ℝ) : ℂ) * u - ((ρ_i : ℝ) : ℂ) * v') ≤ 0 := by
      rw [huv_eq, Complex.normSq_eq_norm_sq (z_j - z_i), Complex.normSq_eq_norm_sq u,
        Complex.normSq_eq_norm_sq v', hdist_eq] at hpar
      have hu2 : ‖u‖ ^ 2 ≤ ρ_i ^ 2 := by nlinarith [norm_nonneg u]
      have hv2 : ‖v'‖ ^ 2 ≤ ρ_j ^ 2 := by nlinarith [norm_nonneg v']
      nlinarith [mul_nonneg hρj_pos.le (by linarith : 0 ≤ ρ_i + ρ_j),
        mul_nonneg hρi_pos.le (by linarith : 0 ≤ ρ_i + ρ_j)]
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp (le_antisymm hle0 (Complex.normSq_nonneg _)))
  have hq_formula : q = (((x_j : ℝ) : ℂ) * uθ_i + ((x_i : ℝ) : ℂ) * uθ_j) /
      (((x_i + x_j + 2 * x_i * x_j : ℝ) : ℂ)) := by
    have hden_ne : (((x_i + x_j + 2 * x_i * x_j : ℝ) : ℂ)) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have h1i : (1 + x_i : ℝ) ≠ 0 := by linarith
    have h1j : (1 + x_j : ℝ) ≠ 0 := by linarith
    have hsum_q : ((ρ_i + ρ_j : ℝ) : ℂ) * q = ((ρ_j : ℝ) : ℂ) * z_i + ((ρ_i : ℝ) : ℂ) * z_j := by
      push_cast; linear_combination hq_lin
    have h1m_i : 1 - ρ_i = (1 + x_i)⁻¹ := by dsimp [ρ_i]; field_simp [h1i]; ring
    have h1m_j : 1 - ρ_j = (1 + x_j)⁻¹ := by dsimp [ρ_j]; field_simp [h1j]; ring
    have hscale : (ρ_i + ρ_j : ℝ) = (x_i + x_j + 2 * x_i * x_j) / ((1 + x_i) * (1 + x_j)) := by
      dsimp [ρ_i, ρ_j]; field_simp [h1i, h1j]; ring
    have hc1 : ρ_j * (1 - ρ_i) = x_j / ((1 + x_i) * (1 + x_j)) := by
      rw [h1m_i]; dsimp [ρ_j]; field_simp [h1i, h1j]
    have hc2 : ρ_i * (1 - ρ_j) = x_i / ((1 + x_i) * (1 + x_j)) := by
      rw [h1m_j]; dsimp [ρ_i]; field_simp [h1i, h1j]
    rw [eq_div_iff hden_ne]
    have hmul := congrArg ((((1 + x_i) * (1 + x_j) : ℝ) : ℂ) * ·) hsum_q
    have hprod_ne : ((1 + x_i) * (1 + x_j) : ℝ) ≠ 0 := mul_ne_zero h1i h1j
    have hlhs_r : ((1 + x_i) * (1 + x_j)) * (ρ_i + ρ_j) = x_i + x_j + 2 * x_i * x_j := by
      rw [hscale]; field_simp [hprod_ne]
    have hr1_r : ((1 + x_i) * (1 + x_j)) * ρ_j * (1 - ρ_i) = x_j := by
      rw [mul_assoc, hc1]; field_simp [hprod_ne]
    have hr2_r : ((1 + x_i) * (1 + x_j)) * ρ_i * (1 - ρ_j) = x_i := by
      rw [mul_assoc, hc2]; field_simp [hprod_ne]
    calc q * (((x_i + x_j + 2 * x_i * x_j : ℝ) : ℂ))
        = (((1 + x_i) * (1 + x_j) : ℝ) : ℂ) * (((ρ_i + ρ_j : ℝ) : ℂ) * q) := by
          rw [← mul_assoc, ← Complex.ofReal_mul, hlhs_r, mul_comm]
      _ = (((1 + x_i) * (1 + x_j) : ℝ) : ℂ) *
            (((ρ_j : ℝ) : ℂ) * z_i + ((ρ_i : ℝ) : ℂ) * z_j) := hmul
      _ = ((x_j : ℝ) : ℂ) * uθ_i + ((x_i : ℝ) : ℂ) * uθ_j := by
          dsimp [z_i, z_j]
          rw [mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
            ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
            ← Complex.ofReal_mul, hr1_r, hr2_r]
  have hq_norm_sq : ‖q‖ ^ 2 = (x_i + x_j - 2 * x_i * x_j) / (x_i + x_j + 2 * x_i * x_j) := by
    rw [hq_formula]
    exact stereo_tangency_normSq_alg hxi_pos hxj_pos hsin_eq
  obtain ⟨halg1, halg2⟩ := dcg_stereo_tangency_radius_alg hxi_pos hxj_pos
  exact ⟨hsin_eq, hq_Bi, hq_Bj, hq_formula, by rw [hq_norm_sq, halg1],
    by rw [hq_norm_sq, halg1, halg2]⟩

-- tier: T1
/-- A point `y ∈ C.P_can.carrier` achieving equality `⟪n_F, y - C.c⟫ = d_F` lies in `F.carrier`. -/
theorem mem_facet_of_inner_facetOutwardNormal_eq (F : C.P_can.Facet) {y : Euc 3}
    (hyP : y ∈ C.P_can.carrier) (heq : ⟪C.facetOutwardNormal F, y - C.c⟫ = C.facetSupportDist F) :
    y ∈ F.carrier := by
  obtain ⟨y₀, hy₀⟩ := F.nonempty
  obtain ⟨ℓ, hℓ⟩ := F.isExposed F.nonempty
  have hy₀_mem : y₀ ∈ {x ∈ C.P_can.carrier | ∀ z ∈ C.P_can.carrier, ℓ z ≤ ℓ x} := hℓ ▸ hy₀
  have hℓ_eq : ∀ q ∈ F.carrier, ℓ q = ℓ y₀ := fun q hq ↦ by
    have hqm : q ∈ {x ∈ C.P_can.carrier | ∀ z ∈ C.P_can.carrier, ℓ z ≤ ℓ x} := hℓ ▸ hq
    exact le_antisymm (hy₀_mem.2 q hqm.1) (hqm.2 y₀ hy₀_mem.1)
  set nF := C.facetOutwardNormal F
  have hnF_n : ‖nF‖ = 1 := C.norm_facetOutwardNormal F
  set K : Submodule ℝ (Euc 3) := (Submodule.span ℝ ({nF} : Set (Euc 3)))ᗮ
  have hfin_K : Module.finrank ℝ K = 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({nF} : Set (Euc 3)))
    have hsp1 : Module.finrank ℝ (Submodule.span ℝ ({nF} : Set (Euc 3))) = 1 :=
      finrank_span_singleton (fun h0 ↦ by rw [h0, norm_zero] at hnF_n; norm_num at hnF_n)
    have heuc3 : Module.finrank ℝ (Euc 3) = 3 := finrank_euclideanSpace_fin
    dsimp only [K]; omega
  have hfin_V : Module.finrank ℝ (vectorSpan ℝ F.carrier) = 2 := by
    have := F.finrank_add_one; omega
  have hV_le_K : vectorSpan ℝ F.carrier ≤ K := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨q₁, hq₁, q₂, hq₂, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right]
    dsimp only
    rw [show q₁ -ᵥ q₂ = (q₁ - C.c) - (q₂ - C.c) by simp [vsub_eq_sub], inner_sub_right,
      C.inner_facetOutwardNormal_eq_on_facet F hq₁, C.inner_facetOutwardNormal_eq_on_facet F hq₂,
      sub_self]
  have hV_eq_K : vectorSpan ℝ F.carrier = K :=
    Submodule.eq_of_le_of_finrank_eq hV_le_K (hfin_V.trans hfin_K.symm)
  have hV_le_ker : vectorSpan ℝ F.carrier ≤ LinearMap.ker ℓ.toLinearMap := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro v ⟨q₁, hq₁, q₂, hq₂, rfl⟩
    change ℓ (q₁ - q₂) = 0
    rw [map_sub, hℓ_eq q₁ hq₁, hℓ_eq q₂ hq₂, sub_self]
  have hy_sub_K : y - y₀ ∈ K := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
      show y - y₀ = (y - C.c) - (y₀ - C.c) by abel, inner_sub_right, heq,
      C.inner_facetOutwardNormal_eq_on_facet F hy₀, sub_self]
  have hy_ker : ℓ (y - y₀) = 0 := hV_le_ker (hV_eq_K.symm ▸ hy_sub_K)
  have hℓy : ℓ y = ℓ y₀ := sub_eq_zero.mp (by rwa [map_sub] at hy_ker)
  rw [hℓ]
  exact ⟨hyP, fun z hz ↦ (hy₀_mem.2 z hz).trans_eq hℓy.symm⟩

-- tier: T2
/-- Helper for `exists_cyclic_stereo_neighbor_disks`: when `C.P_can` is simplicial, every cyclic
pair `(w_i, w_{i+1})` around `v` forms an incident triangular facet `{v, w_i, w_{i+1}}`. -/
theorem simplicial_cyclic_neighbor_facets (hseg : C.HasEdgeSegmentTangency)
    (hSimp : IsSimplicialPolytope C.P_can) (v : C.P_can.Vertex)
    {e₁ e₂ : Euc 3}
    {w : Fin (C.P_can.oneSkeleton.degree v) ≃ ↥(C.P_can.oneSkeleton.neighborFinset v)}
    {θ : Fin (C.P_can.oneSkeleton.degree v) → ℝ}
    (hk_ge3 : 3 ≤ C.P_can.oneSkeleton.degree v)
    (hrv_pos : 0 < Real.tan (C.canCapAngle v / 2))
    (he₁_n : ‖e₁‖ = 1) (he₂_n : ‖e₂‖ = 1)
    (hvh_n : ‖‖v.1 - C.c‖⁻¹ • (v.1 - C.c)‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫ = 0)
    (he₁v : ⟪e₁, ‖v.1 - C.c‖⁻¹ • (v.1 - C.c)⟫ = 0)
    (he₂v : ⟪e₂, ‖v.1 - C.c‖⁻¹ • (v.1 - C.c)⟫ = 0)
    (hθ_mono : StrictMono θ) (hθ_Ioc : ∀ i, θ i ∈ Set.Ioc (-Real.pi) Real.pi)
    (hp_proj : ∀ i : Fin (C.P_can.oneSkeleton.degree v),
      rescaledStereoProj e₁ e₂ (‖v.1 - C.c‖⁻¹ • (v.1 - C.c)) (Real.tan (C.canCapAngle v / 2))
        (C.r_mid⁻¹ • (C.tangencyPoint s(v, (w i).1) - C.c)) =
        Complex.exp ((θ i : ℂ) * Complex.I)) :
    ∀ i : Fin (C.P_can.oneSkeleton.degree v),
      let k := C.P_can.oneSkeleton.degree v
      let nxt : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩
      C.P_can.oneSkeleton.Adj (w i).1 (w nxt).1 ∧
      ∃ F ∈ C.P_can.facets, F.vertices = {v, (w i).1, (w nxt).1} := by
  let k := C.P_can.oneSkeleton.degree v
  let N_v := C.P_can.oneSkeleton.neighborFinset v
  let r_v := Real.tan (C.canCapAngle v / 2)
  let v_hat : Euc 3 := ‖v.1 - C.c‖⁻¹ • (v.1 - C.c)
  have hαv := C.canCapAngle_mem_Ioo v
  have hnv_pos : 0 < ‖v.1 - C.c‖ := by
    rw [← dist_eq_norm]; exact C.r_mid_pos.trans (C.r_mid_lt_dist_vertex_center v)
  set F_v := C.P_can.facets.filter (fun F : C.P_can.Facet ↦ v ∈ F.vertices)
  have hFv_card : F_v.card = k := simplicial_incident_facets_card_eq_degree C.P_can hSimp v
  let nxt : Fin k → Fin k := fun i ↦ ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
  let AdjPairs : Finset (Sym2 (Fin k)) := Finset.univ.image fun i : Fin k ↦ s(i, nxt i)
  have hnxt_inj : Function.Injective (fun i : Fin k ↦ (s(i, nxt i) : Sym2 (Fin k))) := by
    intro i j heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1
    · exfalso
      have hv1 : i.1 = (j.1 + 1) % k := congrArg Fin.val h1
      have hv2 : (i.1 + 1) % k = j.1 := congrArg Fin.val h2
      have hlt_j := j.2
      have hmod : (j.1 + 2) % k = j.1 := by
        have hstep : ((j.1 + 1) % k + 1) % k = (j.1 + 2) % k := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j.1 + 1 + 1 = j.1 + 2 by omega]
        rw [← hstep, ← hv1, hv2]
      rcases lt_or_ge (j.1 + 2) k with hlt | hge
      · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
      · have hlt2 : j.1 + 2 - k < k := by omega
        have : (j.1 + 2) % k = j.1 + 2 - k := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2]
        omega
  have hAdj_card : AdjPairs.card = k := by
    rw [Finset.card_image_of_injective _ hnxt_inj, Finset.card_univ, Fintype.card_fin]
  have hp_lin : ∀ l : Fin k,
      C.r_mid⁻¹ • (C.tangencyPoint s(v, (w l).1) - C.c) =
        Real.cos (C.canCapAngle v) • v_hat +
          Real.sin (C.canCapAngle v) • (Real.cos (θ l) • e₁ + Real.sin (θ l) • e₂) := by
    intro l
    set p_u : Euc 3 := C.r_mid⁻¹ • (C.tangencyPoint s(v, (w l).1) - C.c)
    have hproj : rescaledStereoProj e₁ e₂ v_hat r_v p_u =
        Complex.exp ((θ l : ℂ) * Complex.I) := hp_proj l
    have hadj_l : C.P_can.oneSkeleton.Adj v (w l).1 :=
      (C.P_can.oneSkeleton.mem_neighborFinset v (w l).1).mp (w l).2
    have hpu_n : ‖p_u‖ = 1 := by
      dsimp [p_u]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos C.r_mid_pos,
        C.norm_tangencyPoint_sub_center (C.P_can.oneSkeleton.mem_edgeSet.mpr hadj_l),
        inv_mul_cancel₀ C.r_mid_pos.ne']
    have hpu_v : ⟪p_u, v_hat⟫ = Real.cos (C.canCapAngle v) := by
      have hin := C.inner_tangencyPoint_eq_sq_of_mem_edge_line hadj_l
        (subset_affineSpan ℝ ({v.1, (w l).1.1} : Set (Euc 3)) (Set.mem_insert v.1 _))
      rw [(C.cos_and_sin_canCapAngle v).1]
      dsimp [p_u, v_hat, canVertexNormRatio]
      rw [real_inner_smul_left, inner_smul_right, hin, dist_eq_norm]
      field_simp [C.r_mid_pos.ne', hnv_pos.ne']
    have hcos_lt1 : Real.cos (C.canCapAngle v) < 1 := by
      have h1 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hαv.1.le, by linarith [hαv.2, Real.pi_pos]⟩ hαv.1
      simpa using h1
    have hinv := (rescaledStereoProj_inv_identities he₁_n he₂_n hvh_n he₁₂ he₁v he₂v hrv_pos).2
      p_u hpu_n (hpu_v ▸ hcos_lt1)
    rw [← hinv, hproj]
    dsimp only [invRescaledStereoProj]
    have hu_ns : Complex.normSq (Complex.exp ((θ l : ℂ) * Complex.I)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
    have hu_re : (Complex.exp ((θ l : ℂ) * Complex.I)).re = Real.cos (θ l) :=
      Complex.exp_ofReal_mul_I_re (θ l)
    have hu_im : (Complex.exp ((θ l : ℂ) * Complex.I)).im = Real.sin (θ l) :=
      Complex.exp_ofReal_mul_I_im (θ l)
    rw [hu_ns, hu_re, hu_im]
    have hch_pos : 0 < Real.cos (C.canCapAngle v / 2) :=
      Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hαv.1, Real.pi_pos], by linarith [hαv.2, Real.pi_pos]⟩
    have h2r : 2 * r_v / (1 + r_v ^ 2) = Real.sin (C.canCapAngle v) := by
      have h1 := Real.sin_two_mul (C.canCapAngle v / 2)
      have hsc := Real.sin_sq_add_cos_sq (C.canCapAngle v / 2)
      rw [show 2 * (C.canCapAngle v / 2) = C.canCapAngle v by ring] at h1
      dsimp [r_v]; rw [Real.tan_eq_sin_div_cos, h1]
      field_simp [hch_pos.ne', (by positivity :
        Real.cos (C.canCapAngle v / 2) ^ 2 + Real.sin (C.canCapAngle v / 2) ^ 2 ≠ 0)]
      rw [show Real.cos (C.canCapAngle v / 2) ^ 2 + Real.sin (C.canCapAngle v / 2) ^ 2 = 1
        by linarith]; ring
    have h1mr : (1 - r_v ^ 2) / (1 + r_v ^ 2) = Real.cos (C.canCapAngle v) := by
      have h1 := Real.cos_two_mul (C.canCapAngle v / 2)
      have hsc := Real.sin_sq_add_cos_sq (C.canCapAngle v / 2)
      rw [show 2 * (C.canCapAngle v / 2) = C.canCapAngle v by ring] at h1
      dsimp [r_v]; rw [Real.tan_eq_sin_div_cos, h1]
      field_simp [hch_pos.ne', (by positivity :
        Real.cos (C.canCapAngle v / 2) ^ 2 + Real.sin (C.canCapAngle v / 2) ^ 2 ≠ 0)]
      rw [show Real.cos (C.canCapAngle v / 2) ^ 2 + Real.sin (C.canCapAngle v / 2) ^ 2 = 1
        by linarith]
      linear_combination -hsc
    rw [h1mr,
      show 2 * r_v * Real.cos (θ l) / (1 + r_v ^ 2) = (2 * r_v / (1 + r_v ^ 2)) * Real.cos (θ l)
        by ring,
      show 2 * r_v * Real.sin (θ l) / (1 + r_v ^ 2) = (2 * r_v / (1 + r_v ^ 2)) * Real.sin (θ l)
        by ring,
      h2r]
    module
  have hFv_pair : ∀ F ∈ F_v, ∃ i j : Fin k, i ≠ j ∧
      F.vertices = {v, (w i).1, (w j).1} ∧ s(i, j) ∈ AdjPairs := by
    intro F hF
    obtain ⟨hF_mem, hvF⟩ := Finset.mem_filter.mp hF
    have hc2 : (F.vertices.erase v).card = 2 := by
      rw [Finset.card_erase_of_mem hvF, hSimp.facet_card_eq F]
    obtain ⟨x₀, y₀, hxy_ne, herase⟩ := Finset.card_eq_two.mp hc2
    have hx₀_er : x₀ ∈ F.vertices.erase v := by rw [herase]; simp
    have hy₀_er : y₀ ∈ F.vertices.erase v := by rw [herase]; simp
    have hx₀_F : x₀ ∈ F.vertices := Finset.erase_subset v _ hx₀_er
    have hy₀_F : y₀ ∈ F.vertices := Finset.erase_subset v _ hy₀_er
    have hx₀_Nv : x₀ ∈ N_v := (C.P_can.oneSkeleton.mem_neighborFinset v x₀).mpr
      (hSimp.adj_of_mem_facet hvF hx₀_F (Finset.mem_erase.mp hx₀_er).1.symm)
    have hy₀_Nv : y₀ ∈ N_v := (C.P_can.oneSkeleton.mem_neighborFinset v y₀).mpr
      (hSimp.adj_of_mem_facet hvF hy₀_F (Finset.mem_erase.mp hy₀_er).1.symm)
    set i := w.symm ⟨x₀, hx₀_Nv⟩
    set j := w.symm ⟨y₀, hy₀_Nv⟩
    have hij : i ≠ j := fun h ↦ hxy_ne (congrArg (fun q : ↥N_v ↦ q.1) (w.symm.injective h))
    have hFverts : F.vertices = {v, (w i).1, (w j).1} := by
      have hw1 : (w i).1 = x₀ := congrArg Subtype.val (w.apply_symm_apply ⟨x₀, hx₀_Nv⟩)
      have hw2 : (w j).1 = y₀ := congrArg Subtype.val (w.apply_symm_apply ⟨y₀, hy₀_Nv⟩)
      rw [hw1, hw2, ← Finset.insert_erase hvF, herase]
    set nF := C.facetOutwardNormal F
    set dF := C.facetSupportDist F
    have hFv_in : v.1 ∈ F.carrier := (F.mem_vertices_iff v).mp hvF
    have hnF_v : ⟪nF, v.1 - C.c⟫ = dF := C.inner_facetOutwardNormal_eq_on_facet F hFv_in
    have hnF_lt : ∀ l : Fin k, l ≠ i → l ≠ j → ⟪nF, (w l).1.1 - v.1⟫ < 0 := by
      intro l hli hlj
      have hnotF : (w l).1 ∉ F.vertices := by
        rw [hFverts]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        have hne_v : (w l).1 ≠ v :=
          ((C.P_can.oneSkeleton.mem_neighborFinset v (w l).1).mp (w l).2).ne.symm
        exact ⟨hne_v, fun h ↦ hli (w.injective (Subtype.ext h)),
          fun h ↦ hlj (w.injective (Subtype.ext h))⟩
      have hnotC : (w l).1.1 ∉ F.carrier := mt (F.mem_vertices_iff (w l).1).mpr hnotF
      have hle := C.inner_facetOutwardNormal_le_on_carrier F (w l).1.2.1
      have hlt : ⟪nF, (w l).1.1 - C.c⟫ < dF :=
        lt_of_le_of_ne hle fun heq ↦ hnotC
          (C.mem_facet_of_inner_facetOutwardNormal_eq F (w l).1.2.1 heq)
      rw [show (w l).1.1 - v.1 = ((w l).1.1 - C.c) - (v.1 - C.c) by abel,
        inner_sub_right, hnF_v]
      linarith
    have hnF_eq : ∀ l : Fin k, (l = i ∨ l = j) → ⟪nF, (w l).1.1 - v.1⟫ = 0 := by
      intro l hl
      have hmem : (w l).1 ∈ F.vertices := by
        rw [hFverts]; rcases hl with rfl | rfl <;> simp
      rw [show (w l).1.1 - v.1 = ((w l).1.1 - C.c) - (v.1 - C.c) by abel,
        inner_sub_right, C.inner_facetOutwardNormal_eq_on_facet F ((F.mem_vertices_iff _).mp hmem),
        hnF_v, sub_self]
    set n₁ := ⟪nF, e₁⟫
    set n₂ := ⟪nF, e₂⟫
    let gFn (l : Fin k) : ℝ := n₁ * Real.cos (θ l) + n₂ * Real.sin (θ l)
    set c_F := C.r_mid * Real.cos (C.canCapAngle v) * ⟪nF, v_hat⟫ - ⟪nF, v.1 - C.c⟫
    have hg_sign : ∀ l : Fin k,
        (l = i ∨ l = j → c_F + C.r_mid * Real.sin (C.canCapAngle v) * gFn l = 0) ∧
        (l ≠ i → l ≠ j → c_F + C.r_mid * Real.sin (C.canCapAngle v) * gFn l < 0) := by
      intro l
      have hadj_l : C.P_can.oneSkeleton.Adj v (w l).1 :=
        (C.P_can.oneSkeleton.mem_neighborFinset v (w l).1).mp (w l).2
      obtain ⟨a_s, b_s, _, hb_pos, hab_s, hp_seg⟩ := C.tangencyPoint_mem_openSegment hseg hadj_l
      have hsub_p : C.tangencyPoint s(v, (w l).1) - v.1 = b_s • ((w l).1.1 - v.1) := by
        calc C.tangencyPoint s(v, (w l).1) - v.1
            = (a_s • v.1 + b_s • (w l).1.1) - (a_s + b_s) • v.1 := by rw [← hp_seg, hab_s, one_smul]
          _ = b_s • ((w l).1.1 - v.1) := by module
      have hval_eq : ⟪nF, C.tangencyPoint s(v, (w l).1) - v.1⟫ =
          c_F + C.r_mid * Real.sin (C.canCapAngle v) * gFn l := by
        have hp_eq : C.tangencyPoint s(v, (w l).1) - C.c =
            C.r_mid • (C.r_mid⁻¹ • (C.tangencyPoint s(v, (w l).1) - C.c)) := by
          rw [smul_smul, mul_inv_cancel₀ C.r_mid_pos.ne', one_smul]
        rw [show C.tangencyPoint s(v, (w l).1) - v.1 =
          (C.tangencyPoint s(v, (w l).1) - C.c) - (v.1 - C.c) by abel,
          inner_sub_right, hp_eq, hp_lin l]
        dsimp [c_F, gFn, n₁, n₂]
        simp only [inner_smul_right, inner_add_right]
        ring
      rw [← hval_eq, hsub_p, inner_smul_right]
      exact ⟨fun hl ↦ by rw [hnF_eq l hl, mul_zero],
        fun hli hlj ↦ mul_neg_of_pos_of_neg hb_pos (hnF_lt l hli hlj)⟩
    have hsinv_pos : 0 < C.r_mid * Real.sin (C.canCapAngle v) :=
      mul_pos C.r_mid_pos (Real.sin_pos_of_pos_of_lt_pi hαv.1 (by linarith [hαv.2, Real.pi_pos]))
    have hgi_eq_gj : gFn i = gFn j := by
      have h1 := (hg_sign i).1 (Or.inl rfl)
      have h2 := (hg_sign j).1 (Or.inr rfl)
      nlinarith
    have hgl_lt : ∀ l : Fin k, l ≠ i → l ≠ j → gFn l < gFn i := by
      intro l hli hlj
      have h1 := (hg_sign i).1 (Or.inl rfl)
      have h2 := (hg_sign l).2 hli hlj
      nlinarith
    have hex_l0 : ∃ l₀ : Fin k, l₀ ≠ i ∧ l₀ ≠ j := by
      have hcard_pair : ({i, j} : Finset (Fin k)).card ≤ 2 := Finset.card_insert_le i {j}
      have hlt : ({i, j} : Finset (Fin k)).card < (Finset.univ : Finset (Fin k)).card := by
        rw [Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨l₀, _, hl₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hl₀
      exact ⟨l₀, hl₀.1, hl₀.2⟩
    obtain ⟨l₀, hl₀i, hl₀j⟩ := hex_l0
    set z_n : ℂ := ⟨n₁, n₂⟩
    have hzn_ne0 : z_n ≠ 0 := by
      intro h0
      have hn1 : n₁ = 0 := congrArg Complex.re h0
      have hn2 : n₂ = 0 := congrArg Complex.im h0
      have hlt := hgl_lt l₀ hl₀i hl₀j
      dsimp [gFn] at hlt; rw [hn1, hn2] at hlt; simp at hlt
    set φ_n := Complex.arg z_n
    have hzn_pos : 0 < ‖z_n‖ := norm_pos_iff.mpr hzn_ne0
    have hg_cos : ∀ l : Fin k, gFn l = ‖z_n‖ * Real.cos (θ l - φ_n) := fun l ↦ by
      have hc := Complex.cos_arg hzn_ne0
      have hs := Complex.sin_arg z_n
      dsimp [gFn, φ_n]
      rw [Real.cos_sub, hc, hs]
      change n₁ * Real.cos (θ l) + n₂ * Real.sin (θ l) =
        ‖z_n‖ * (Real.cos (θ l) * (n₁ / ‖z_n‖) + Real.sin (θ l) * (n₂ / ‖z_n‖))
      field_simp [hzn_pos.ne']
    have hab_adj : ∀ a b : Fin k, a < b →
        Real.cos (θ a - φ_n) = Real.cos (θ b - φ_n) →
        (∀ l : Fin k, l ≠ a → l ≠ b → Real.cos (θ l - φ_n) < Real.cos (θ a - φ_n)) →
        s(a, b) ∈ AdjPairs := by
      intro a b hab hcos_ab hcos_lt
      set A := θ a - φ_n
      set B := θ b - φ_n
      have hBA_pos : 0 < B - A := by dsimp [A, B]; linarith [hθ_mono hab]
      have hBA_lt : B - A < 2 * Real.pi := by
        dsimp [A, B]; linarith [(hθ_Ioc a).1, (hθ_Ioc b).2]
      have hsin_prod : Real.sin ((A + B) / 2) * Real.sin ((B - A) / 2) = 0 := by
        have hsub := Real.cos_sub_cos A B
        rw [hcos_ab, sub_self] at hsub
        have hrew : (A - B) / 2 = -((B - A) / 2) := by ring
        rw [hrew, Real.sin_neg] at hsub
        linarith
      have hsin_half_pos : 0 < Real.sin ((B - A) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hsin_mid0 : Real.sin ((A + B) / 2) = 0 :=
        (mul_eq_zero.mp hsin_prod).resolve_right hsin_half_pos.ne'
      rw [Real.sin_eq_zero_iff] at hsin_mid0
      obtain ⟨m, hm⟩ := hsin_mid0
      set δ := (B - A) / 2
      have hδ_Ioo : δ ∈ Set.Ioo 0 Real.pi := ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
      have hA_eq : A = (m : ℝ) * Real.pi - δ := by dsimp [δ]; linarith
      have hB_eq : B = (m : ℝ) * Real.pi + δ := by dsimp [δ]; linarith
      rcases Int.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hno_between : ∀ l : Fin k, ¬ (a < l ∧ l < b) := by
          intro l ⟨hal, hlb⟩
          set t := θ l - φ_n
          have htA : A < t := by dsimp [A, t]; linarith [hθ_mono hal]
          have htB : t < B := by dsimp [B, t]; linarith [hθ_mono hlb]
          have hcos_t : Real.cos t = Real.cos (t - (m : ℝ) * Real.pi) := by
            have hmr : (m : ℝ) = 2 * (r : ℝ) := by rw [hr]; push_cast; ring
            conv_lhs => rw [show t = (t - (m : ℝ) * Real.pi) + (r : ℝ) * (2 * Real.pi)
              by rw [hmr]; ring, Real.cos_add_int_mul_two_pi]
          have hcos_A : Real.cos A = Real.cos δ := by
            have hmr : (m : ℝ) = 2 * (r : ℝ) := by rw [hr]; push_cast; ring
            conv_lhs => rw [show A = (-δ) + (r : ℝ) * (2 * Real.pi) by rw [hA_eq, hmr]; ring,
              Real.cos_add_int_mul_two_pi, Real.cos_neg]
          have habs_lt : |t - (m : ℝ) * Real.pi| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
          have hcos_gt : Real.cos δ < Real.cos (t - (m : ℝ) * Real.pi) := by
            have hc_abs : Real.cos (t - (m : ℝ) * Real.pi) = Real.cos |t - (m : ℝ) * Real.pi| := by
              rcases le_or_gt 0 (t - (m : ℝ) * Real.pi) with h | h
              · rw [abs_of_nonneg h]
              · rw [abs_of_neg h, Real.cos_neg]
            rw [hc_abs]
            exact Real.strictAntiOn_cos ⟨abs_nonneg _, (habs_lt.trans hδ_Ioo.2).le⟩
              ⟨hδ_Ioo.1.le, hδ_Ioo.2.le⟩ habs_lt
          have hlt := hcos_lt l hal.ne' hlb.ne
          change Real.cos t < Real.cos A at hlt
          rw [hcos_t, hcos_A] at hlt
          linarith
        have hb_eq : b = nxt a := by
          apply Fin.ext
          have h1 : a.1 + 1 ≤ b.1 := hab
          have h2 : ¬ (a.1 + 1 < b.1) := fun hlt ↦
            hno_between ⟨a.1 + 1, by omega⟩ ⟨Fin.mk_lt_mk.mpr (by omega), Fin.mk_lt_mk.mpr hlt⟩
          have heq_b : b.1 = a.1 + 1 := by omega
          dsimp [nxt]; rw [heq_b, Nat.mod_eq_of_lt (by omega)]
        rw [hb_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
      · have hcos_A : Real.cos A = -Real.cos δ := by
          have hmr : (m : ℝ) = 2 * (r : ℝ) + 1 := by rw [hr]; push_cast; ring
          rw [show A = (Real.pi - δ) + (r : ℝ) * (2 * Real.pi) by rw [hA_eq, hmr]; ring,
            Real.cos_add_int_mul_two_pi, Real.cos_pi_sub]
        have hno_below : ∀ l : Fin k, ¬ (l < a) := by
          intro l hla
          set t := θ l - φ_n
          have htA : t < A := by dsimp [A, t]; linarith [hθ_mono hla]
          have ht_lo : B - 2 * Real.pi < t := by
            dsimp [B, t]; linarith [(hθ_Ioc l).1, (hθ_Ioc b).2]
          set s := ((m : ℝ) - 1) * Real.pi - t
          have hs_Ioo : s ∈ Set.Ioo (-(Real.pi - δ)) (Real.pi - δ) := by
            constructor <;> dsimp [s] <;> linarith
          have hcos_t : Real.cos t = Real.cos s := by
            have hmr : (m : ℝ) - 1 = 2 * (r : ℝ) := by rw [hr]; push_cast; ring
            rw [show s = (-t) + (r : ℝ) * (2 * Real.pi) by dsimp [s]; rw [hmr]; ring,
              Real.cos_add_int_mul_two_pi, Real.cos_neg]
          have hneg_cos : -Real.cos δ = Real.cos (Real.pi - δ) := (Real.cos_pi_sub δ).symm
          have habs_lt : |s| < Real.pi - δ := abs_lt.mpr hs_Ioo
          have hcos_gt : Real.cos (Real.pi - δ) < Real.cos s := by
            have hc_abs : Real.cos s = Real.cos |s| := by
              rcases le_or_gt 0 s with h | h
              · rw [abs_of_nonneg h]
              · rw [abs_of_neg h, Real.cos_neg]
            rw [hc_abs]
            exact Real.strictAntiOn_cos ⟨abs_nonneg _, (habs_lt.trans (by linarith [hδ_Ioo.1])).le⟩
              ⟨by linarith [hδ_Ioo.2], by linarith [hδ_Ioo.1]⟩ habs_lt
          have hlt := hcos_lt l hla.ne (hla.trans hab).ne
          change Real.cos t < Real.cos A at hlt
          rw [hcos_t, hcos_A, hneg_cos] at hlt
          linarith
        have hno_above : ∀ l : Fin k, ¬ (b < l) := by
          intro l hbl
          set t := θ l - φ_n
          have htB : B < t := by dsimp [B, t]; linarith [hθ_mono hbl]
          have ht_hi : t < A + 2 * Real.pi := by
            dsimp [A, t]; linarith [(hθ_Ioc a).1, (hθ_Ioc l).2]
          set s := t - ((m : ℝ) + 1) * Real.pi
          have hs_Ioo : s ∈ Set.Ioo (-(Real.pi - δ)) (Real.pi - δ) := by
            constructor <;> dsimp [s] <;> linarith
          have hcos_t : Real.cos t = Real.cos s := by
            have hmr : (m : ℝ) + 1 = 2 * ((r : ℝ) + 1) := by rw [hr]; push_cast; ring
            rw [show t = s + ((r + 1 : ℤ) : ℝ) * (2 * Real.pi) by
              dsimp [s]; push_cast; rw [hmr]; ring, Real.cos_add_int_mul_two_pi]
          have hneg_cos : -Real.cos δ = Real.cos (Real.pi - δ) := (Real.cos_pi_sub δ).symm
          have habs_lt : |s| < Real.pi - δ := abs_lt.mpr hs_Ioo
          have hcos_gt : Real.cos (Real.pi - δ) < Real.cos s := by
            have hc_abs : Real.cos s = Real.cos |s| := by
              rcases le_or_gt 0 s with h | h
              · rw [abs_of_nonneg h]
              · rw [abs_of_neg h, Real.cos_neg]
            rw [hc_abs]
            exact Real.strictAntiOn_cos ⟨abs_nonneg _, (habs_lt.trans (by linarith [hδ_Ioo.1])).le⟩
              ⟨by linarith [hδ_Ioo.2], by linarith [hδ_Ioo.1]⟩ habs_lt
          have hlt := hcos_lt l (hab.trans hbl).ne' hbl.ne'
          change Real.cos t < Real.cos A at hlt
          rw [hcos_t, hcos_A, hneg_cos] at hlt
          linarith
        have ha0 : a = ⟨0, by omega⟩ := Fin.ext (by
          by_contra h0
          have hpos : 0 < a.1 := Nat.pos_of_ne_zero h0
          exact hno_below ⟨0, by omega⟩ (Fin.mk_lt_mk.mpr hpos))
        have hb_last : b = ⟨k - 1, by omega⟩ := Fin.ext (by
          by_contra h1
          dsimp only at h1
          have hb_lt := b.2
          exact hno_above ⟨k - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega)))
        have hnxt_b : nxt b = a := by
          rw [ha0, hb_last]; apply Fin.ext; dsimp [nxt]
          rw [show k - 1 + 1 = k by omega, Nat.mod_self]
        rw [Sym2.eq_swap, ← hnxt_b]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
    have hcos_ij : Real.cos (θ i - φ_n) = Real.cos (θ j - φ_n) := by
      have h := hgi_eq_gj; rw [hg_cos i, hg_cos j] at h
      exact mul_left_cancel₀ hzn_pos.ne' h
    have hcos_lt' : ∀ l : Fin k, l ≠ i → l ≠ j →
        Real.cos (θ l - φ_n) < Real.cos (θ i - φ_n) := fun l hli hlj ↦ by
      have h := hgl_lt l hli hlj; rw [hg_cos l, hg_cos i] at h
      exact lt_of_mul_lt_mul_left h hzn_pos.le
    refine ⟨i, j, hij, hFverts, ?_⟩
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hab_adj i j hlt hcos_ij hcos_lt'
    · rw [Sym2.eq_swap]
      exact hab_adj j i hgt hcos_ij.symm (fun l hlj hli ↦ hcos_ij ▸ hcos_lt' l hli hlj)
  let pairOf (F : C.P_can.Facet) : Sym2 (Fin k) :=
    if hF : F ∈ F_v then
      let i := (hFv_pair F hF).choose
      let j := (hFv_pair F hF).choose_spec.choose
      s(i, j)
    else s(⟨0, by omega⟩, ⟨0, by omega⟩)
  have hpair_mem : ∀ F ∈ F_v, pairOf F ∈ AdjPairs := fun F hF ↦ by
    dsimp only [pairOf]; rw [dite_eq_left_of_eq_true (eq_true hF)]
    exact (hFv_pair F hF).choose_spec.choose_spec.2.2
  have hpair_verts : ∀ F (hF : F ∈ F_v),
      ∃ i j : Fin k, F.vertices = {v, (w i).1, (w j).1} ∧ pairOf F = s(i, j) := fun F hF ↦
    ⟨(hFv_pair F hF).choose, (hFv_pair F hF).choose_spec.choose,
      (hFv_pair F hF).choose_spec.choose_spec.2.1,
      by dsimp only [pairOf]; rw [dite_eq_left_of_eq_true (eq_true hF)]⟩
  have hpair_inj : Set.InjOn pairOf (F_v : Set C.P_can.Facet) := by
    intro F₁ hF₁ F₂ hF₂ heq
    obtain ⟨i₁, j₁, hv₁, hp₁⟩ := hpair_verts F₁ hF₁
    obtain ⟨i₂, j₂, hv₂, hp₂⟩ := hpair_verts F₂ hF₂
    rw [hp₁, hp₂, Sym2.eq_iff] at heq
    have hverts_eq : F₁.vertices = F₂.vertices := by
      rw [hv₁, hv₂]
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    apply ConvexPolytope.Facet.ext
    rw [F₁.carrier_eq_convexHull_vertices, F₂.carrier_eq_convexHull_vertices, hverts_eq]
  have himg_eq : F_v.image pairOf = AdjPairs := by
    refine Finset.eq_of_subset_of_card_le (fun p hp ↦ ?_) ?_
    · obtain ⟨F, hF, rfl⟩ := Finset.mem_image.mp hp; exact hpair_mem F hF
    · rw [Finset.card_image_of_injOn hpair_inj, hFv_card, hAdj_card]
  intro i
  have hmem : s(i, nxt i) ∈ F_v.image pairOf := by
    rw [himg_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨F, hF, hpair_eq⟩ := Finset.mem_image.mp hmem
  obtain ⟨i₁, j₁, hvF, hpF⟩ := hpair_verts F hF
  rw [hpF, Sym2.eq_iff] at hpair_eq
  have hF_eq_i : F.vertices = {v, (w i).1, (w (nxt i)).1} := by
    rw [hvF]
    rcases hpair_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · ext q; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hwi_ne : (w i).1 ≠ (w (nxt i)).1 := by
    intro h
    have hi_eq : i = nxt i := w.injective (Subtype.ext h)
    have hval := congrArg Fin.val hi_eq
    dsimp [nxt] at hval
    have hlt := i.2
    by_cases h1 : i.1 + 1 < k
    · rw [Nat.mod_eq_of_lt h1] at hval; omega
    · have : i.1 + 1 = k := by omega
      rw [this, Nat.mod_self] at hval; omega
  have hadj_i : C.P_can.oneSkeleton.Adj (w i).1 (w (nxt i)).1 :=
    hSimp.adj_of_mem_facet (by rw [hF_eq_i]; simp) (by rw [hF_eq_i]; simp) hwi_ne
  exact ⟨hadj_i, F, (Finset.mem_filter.mp hF).1, hF_eq_i⟩

-- tier: T2
/-- **Cyclic Stereographic Neighbor Disk Packing around a Vertex (`DCG Lemma 6(2)`, L645–659)**:
for any vertex `v : C.P_can.Vertex` of degree `k := C.P_can.oneSkeleton.degree v` (`3 ≤ k`), there
exist an orthonormal frame `(e₁, e₂, e₃)` with `e₃ = ‖v.1 - C.c‖⁻¹ • (v.1 - C.c)`, a cyclic
ordering `w : Fin k ≃ ↥(C.P_can.oneSkeleton.neighborFinset v)`, strictly increasing angles
`θ : Fin k → ℝ` in `(-π, π]` with cyclic gaps `Δθ i ∈ (0, π)` summing to `2π`, and pairwise
interior-disjoint closed disks `B_i' = closedBall (z' i) (ρ' i) ⊆ closedBall 0 1` internally tangent
to `∂D` at `e^{i θ_i}` satisfying `eq:stereo-xi-formula`, `sin^2((θ_j - θ_i) / 2) ≥ x_i x_j`,
`eq:stereo-tangency-radius` at every adjacent pair `w_i ~ w_{i+1}`, and (when `C.P_can` is
simplicial) an incident facet `F_i` with `F_i.vertices = {v, w_i, w_{i+1}}` for every `i : Fin k`.
-/
theorem exists_cyclic_stereo_neighbor_disks (hseg : C.HasEdgeSegmentTangency) (v : C.P_can.Vertex) :
    let k := C.P_can.oneSkeleton.degree v
    let N_v := C.P_can.oneSkeleton.neighborFinset v
    let r_v := Real.tan (C.canCapAngle v / 2)
    let unitV : C.P_can.Vertex → Euc 3 := fun u ↦ ‖u.1 - C.c‖⁻¹ • (u.1 - C.c)
    3 ≤ k ∧ 0 < r_v ∧
    ∃ (e₁ e₂ : Euc 3) (w : Fin k ≃ ↥N_v) (θ : Fin k → ℝ),
      ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ‖unitV v‖ = 1 ∧
      ⟪e₁, e₂⟫ = 0 ∧ ⟪e₁, unitV v⟫ = 0 ∧ ⟪e₂, unitV v⟫ = 0 ∧
      StrictMono θ ∧ (∀ i, θ i ∈ Set.Ioc (-Real.pi) Real.pi) ∧
      (let gap (i : Fin k) : ℝ :=
          if h : i.1 + 1 < k then θ ⟨i.1 + 1, h⟩ - θ i
          else θ ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.2⟩ + 2 * Real.pi - θ i;
        (∀ i, 0 < gap i ∧ gap i < Real.pi) ∧ ∑ i : Fin k, gap i = 2 * Real.pi) ∧
      (∀ i : Fin k,
        let x_i := C.stereoNeighborRatio v (w i).1
        let ρ_i := x_i / (1 + x_i)
        let uθ_i : ℂ := Complex.exp ((θ i : ℂ) * Complex.I)
        let z_i : ℂ := ((1 - ρ_i : ℝ) : ℂ) * uθ_i
        0 < ρ_i ∧ ρ_i < 1 ∧
        Metric.closedBall z_i ρ_i ⊆ Metric.closedBall (0 : ℂ) 1 ∧
        rescaledStereoProj e₁ e₂ (unitV v) r_v
          (C.r_mid⁻¹ • (C.tangencyPoint s(v, (w i).1) - C.c)) = uθ_i ∧
        (∀ z : ℂ,
          (Real.cos (C.canCapAngle (w i).1) ≤
              ⟪invRescaledStereoProj e₁ e₂ (unitV v) r_v z, unitV (w i).1⟫ ↔
            z ∈ Metric.closedBall z_i ρ_i) ∧
          (Real.cos (C.canCapAngle (w i).1) <
              ⟪invRescaledStereoProj e₁ e₂ (unitV v) r_v z, unitV (w i).1⟫ ↔
            z ∈ Metric.ball z_i ρ_i))) ∧
      (∀ i j : Fin k, i ≠ j →
        let x_i := C.stereoNeighborRatio v (w i).1
        let x_j := C.stereoNeighborRatio v (w j).1
        let ρ_i := x_i / (1 + x_i)
        let ρ_j := x_j / (1 + x_j)
        let z_i : ℂ := ((1 - ρ_i : ℝ) : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I)
        let z_j : ℂ := ((1 - ρ_j : ℝ) : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)
        Disjoint (Metric.ball z_i ρ_i) (Metric.ball z_j ρ_j) ∧
        x_i * x_j ≤ Real.sin ((θ j - θ i) / 2) ^ 2) ∧
      (∀ i j : Fin k, C.P_can.oneSkeleton.Adj (w i).1 (w j).1 →
        let x_i := C.stereoNeighborRatio v (w i).1
        let x_j := C.stereoNeighborRatio v (w j).1
        let ρ_i := x_i / (1 + x_i)
        let ρ_j := x_j / (1 + x_j)
        let z_i : ℂ := ((1 - ρ_i : ℝ) : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I)
        let z_j : ℂ := ((1 - ρ_j : ℝ) : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)
        let q := rescaledStereoProj e₁ e₂ (unitV v) r_v
          (C.r_mid⁻¹ • (C.tangencyPoint s((w i).1, (w j).1) - C.c))
        Real.sin ((θ j - θ i) / 2) ^ 2 = x_i * x_j ∧
        q ∈ Metric.closedBall z_i ρ_i ∧ q ∈ Metric.closedBall z_j ρ_j ∧
        q = (((x_j : ℝ) : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I) +
              ((x_i : ℝ) : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)) /
            (((x_i + x_j + 2 * x_i * x_j : ℝ) : ℂ)) ∧
        1 - ‖q‖ ^ 2 = 4 * x_i * x_j / (2 * x_i * x_j + x_i + x_j) ∧
        1 - ‖q‖ ^ 2 = 4 / (2 + x_i⁻¹ + x_j⁻¹)) ∧
      (IsSimplicialPolytope C.P_can → ∀ i : Fin k,
        let nxt : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩
        C.P_can.oneSkeleton.Adj (w i).1 (w nxt).1 ∧
        ∃ F ∈ C.P_can.facets, F.vertices = {v, (w i).1, (w nxt).1}) := by
  dsimp only
  set k := C.P_can.oneSkeleton.degree v
  set N_v := C.P_can.oneSkeleton.neighborFinset v
  set r_v := Real.tan (C.canCapAngle v / 2)
  let unitV : C.P_can.Vertex → Euc 3 := fun u ↦ ‖u.1 - C.c‖⁻¹ • (u.1 - C.c)
  set v_hat := unitV v
  have hαv := C.canCapAngle_mem_Ioo v
  have hnv_pos : ∀ u : C.P_can.Vertex, 0 < ‖u.1 - C.c‖ := fun u ↦ by
    rw [← dist_eq_norm]; exact C.r_mid_pos.trans (C.r_mid_lt_dist_vertex_center u)
  obtain ⟨hk_ge3, hrv_pos, e₁, e₂, w, θ, he₁_n, he₂_n, hvh_n, he₁₂, he₁v, he₂v,
    hθ_mono, hθ_Ioc, hgap, hunit_w⟩ := C.exists_cyclic_neighbor_angles hseg v
  -- Per-neighbor stereographic disk properties:
  have hdisk_props : ∀ i : Fin k,
      let x_i := C.stereoNeighborRatio v (w i).1
      let ρ_i := x_i / (1 + x_i)
      let uθ_i : ℂ := Complex.exp ((θ i : ℂ) * Complex.I)
      let z_i : ℂ := ((1 - ρ_i : ℝ) : ℂ) * uθ_i
      0 < ρ_i ∧ ρ_i < 1 ∧
      Metric.closedBall z_i ρ_i ⊆ Metric.closedBall (0 : ℂ) 1 ∧
      rescaledStereoProj e₁ e₂ v_hat r_v
        (C.r_mid⁻¹ • (C.tangencyPoint s(v, (w i).1) - C.c)) = uθ_i ∧
      (∀ z : ℂ,
        (Real.cos (C.canCapAngle (w i).1) ≤
            ⟪invRescaledStereoProj e₁ e₂ v_hat r_v z, unitV (w i).1⟫ ↔
          z ∈ Metric.closedBall z_i ρ_i) ∧
        (Real.cos (C.canCapAngle (w i).1) <
            ⟪invRescaledStereoProj e₁ e₂ v_hat r_v z, unitV (w i).1⟫ ↔
          z ∈ Metric.ball z_i ρ_i)) := by
    intro i
    dsimp only
    set x_i := C.stereoNeighborRatio v (w i).1
    have hx_pos : 0 < x_i := (C.stereoNeighborRatio_eq_tangent v (w i).1).1
    set ρ_i := x_i / (1 + x_i)
    have hρ_pos : 0 < ρ_i := div_pos hx_pos (by linarith)
    have hρ_lt1 : ρ_i < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    set uθ_i : ℂ := Complex.exp ((θ i : ℂ) * Complex.I)
    have huθ_n : ‖uθ_i‖ = 1 := Complex.norm_exp_ofReal_mul_I (θ i)
    set z_i : ℂ := ((1 - ρ_i : ℝ) : ℂ) * uθ_i
    have hsub_D : Metric.closedBall z_i ρ_i ⊆ Metric.closedBall (0 : ℂ) 1 := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      have hzi_n : ‖z_i‖ = 1 - ρ_i := by
        dsimp [z_i]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
          huθ_n, mul_one]
      calc ‖z‖ = ‖(z - z_i) + z_i‖ := by rw [sub_add_cancel]
        _ ≤ ‖z - z_i‖ + ‖z_i‖ := norm_add_le _ _
        _ ≤ ρ_i + (1 - ρ_i) := by linarith
        _ = 1 := by ring
    have hcap_iff : ∀ z : ℂ,
        (Real.cos (C.canCapAngle (w i).1) ≤
            ⟪invRescaledStereoProj e₁ e₂ v_hat r_v z, unitV (w i).1⟫ ↔
          z ∈ Metric.closedBall z_i ρ_i) ∧
        (Real.cos (C.canCapAngle (w i).1) <
            ⟪invRescaledStereoProj e₁ e₂ v_hat r_v z, unitV (w i).1⟫ ↔
          z ∈ Metric.ball z_i ρ_i) := fun z ↦ by
      have huw : unitV (w i).1 =
          Real.sin (C.canCapAngle v + C.canCapAngle (w i).1) •
            (Real.cos (θ i) • e₁ + Real.sin (θ i) • e₂) +
          Real.cos (C.canCapAngle v + C.canCapAngle (w i).1) • v_hat := hunit_w i
      rw [huw]
      have h := invRescaledStereoProj_cap_iff_closedBall he₁_n he₂_n hvh_n he₁₂ he₁v he₂v
        hαv (C.canCapAngle_mem_Ioo (w i).1) (θ := θ i) z
      exact ⟨h.1, h.2.2.1⟩
    -- Prove `rescaledStereoProj ... p_{v w_i} = uθ_i`:
    have hp_proj : rescaledStereoProj e₁ e₂ v_hat r_v
        (C.r_mid⁻¹ • (C.tangencyPoint s(v, (w i).1) - C.c)) = uθ_i := by
      have hadj_i : C.P_can.oneSkeleton.Adj v (w i).1 :=
        (C.P_can.oneSkeleton.mem_neighborFinset v (w i).1).mp (w i).2
      set p_u : Euc 3 := C.r_mid⁻¹ • (C.tangencyPoint s(v, (w i).1) - C.c)
      have hpu_n : ‖p_u‖ = 1 := by
        dsimp [p_u]
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos C.r_mid_pos,
          C.norm_tangencyPoint_sub_center (C.P_can.oneSkeleton.mem_edgeSet.mpr hadj_i),
          inv_mul_cancel₀ C.r_mid_pos.ne']
      have hpu_v : ⟪p_u, v_hat⟫ = Real.cos (C.canCapAngle v) := by
        have hin := C.inner_tangencyPoint_eq_sq_of_mem_edge_line hadj_i
          (subset_affineSpan ℝ ({v.1, (w i).1.1} : Set (Euc 3)) (Set.mem_insert v.1 _))
        rw [(C.cos_and_sin_canCapAngle v).1]
        dsimp [p_u, v_hat, unitV, canVertexNormRatio]
        rw [real_inner_smul_left, inner_smul_right, hin, dist_eq_norm]
        field_simp [C.r_mid_pos.ne', (hnv_pos v).ne']
      have hcos_lt1 : Real.cos (C.canCapAngle v) < 1 := by
        have h1 := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
          ⟨hαv.1.le, by linarith [hαv.2, Real.pi_pos]⟩ hαv.1
        simpa using h1
      have hpu_w : Real.cos (C.canCapAngle (w i).1) ≤ ⟪p_u, unitV (w i).1⟫ := by
        have hin := C.inner_tangencyPoint_eq_sq_of_mem_edge_line hadj_i
          (subset_affineSpan ℝ ({v.1, (w i).1.1} : Set (Euc 3))
            (Set.mem_insert_of_mem v.1 (Set.mem_singleton _)))
        rw [(C.cos_and_sin_canCapAngle (w i).1).1]
        dsimp [p_u, unitV, canVertexNormRatio]
        rw [real_inner_smul_left, inner_smul_right, hin, dist_eq_norm]
        have heq : C.r_mid⁻¹ * (‖(w i).1.1 - C.c‖⁻¹ * C.r_mid ^ 2) =
            (‖(w i).1.1 - C.c‖ / C.r_mid)⁻¹ := by
          field_simp [C.r_mid_pos.ne', (hnv_pos (w i).1).ne']
        exact heq.ge
      set z_p := rescaledStereoProj e₁ e₂ v_hat r_v p_u
      have hinv_p := (rescaledStereoProj_inv_identities he₁_n he₂_n hvh_n he₁₂ he₁v he₂v hrv_pos).2
        p_u hpu_n (hpu_v ▸ hcos_lt1)
      have hz_mem_B : z_p ∈ Metric.closedBall z_i ρ_i :=
        (hcap_iff z_p).1.mp (hinv_p.symm ▸ hpu_w)
      have hz_norm1 : ‖z_p‖ = 1 := by
        have hiff := invRescaledStereoProj_mem_closedBall_iff he₁_n he₂_n hvh_n he₁₂ he₁v he₂v
          hαv.1 (by linarith [hαv.2, Real.pi_pos]) z_p
        have hle1 : ‖z_p‖ ≤ 1 := hiff.1.mpr (by rw [hinv_p, hpu_v])
        have hge1 : 1 ≤ ‖z_p‖ := hiff.2.1.mpr (by rw [hinv_p, hpu_v])
        exact le_antisymm hle1 hge1
      have hns_eq : Complex.normSq (z_p - uθ_i) ≤ x_i * (1 - Complex.normSq z_p) := by
        have h := (invRescaledStereoProj_cap_iff_closedBall he₁_n he₂_n hvh_n he₁₂ he₁v he₂v
          hαv (C.canCapAngle_mem_Ioo (w i).1) (θ := θ i) z_p).2.1
        exact h.mp hz_mem_B
      rw [Complex.normSq_eq_norm_sq z_p, hz_norm1, one_pow, sub_self, mul_zero] at hns_eq
      have h0 : Complex.normSq (z_p - uθ_i) = 0 := le_antisymm hns_eq (Complex.normSq_nonneg _)
      exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp h0)
    exact ⟨hρ_pos, hρ_lt1, hsub_D, hp_proj, hcap_iff⟩
  -- Pairwise disjointness `ball z_i ρ_i` / `ball z_j ρ_j` and `x_i x_j ≤ sin^2((θ j - θ i) / 2)`:
  have hpair_disj : ∀ i j : Fin k, i ≠ j →
      let x_i := C.stereoNeighborRatio v (w i).1
      let x_j := C.stereoNeighborRatio v (w j).1
      let ρ_i := x_i / (1 + x_i)
      let ρ_j := x_j / (1 + x_j)
      let z_i : ℂ := ((1 - ρ_i : ℝ) : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I)
      let z_j : ℂ := ((1 - ρ_j : ℝ) : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)
      Disjoint (Metric.ball z_i ρ_i) (Metric.ball z_j ρ_j) ∧
      x_i * x_j ≤ Real.sin ((θ j - θ i) / 2) ^ 2 := by
    intro i j hij
    dsimp only
    set x_i := C.stereoNeighborRatio v (w i).1
    set x_j := C.stereoNeighborRatio v (w j).1
    set ρ_i := x_i / (1 + x_i)
    set ρ_j := x_j / (1 + x_j)
    set z_i : ℂ := ((1 - ρ_i : ℝ) : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I)
    set z_j : ℂ := ((1 - ρ_j : ℝ) : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)
    have hdisj_ball : Disjoint (Metric.ball z_i ρ_i) (Metric.ball z_j ρ_j) := by
      rw [Set.disjoint_left]
      intro z hzi hzj
      have hy_u := (invRescaledStereoProj_unit_and_lt he₁_n he₂_n hvh_n he₁₂ he₁v he₂v hrv_pos z).1
      have hwi_open := (C.mem_primalVertexCap_iff_cos (w i).1 hy_u).2.mpr
        (((hdisk_props i).2.2.2.2 z).2.mpr hzi)
      have hwj_open := (C.mem_primalVertexCap_iff_cos (w j).1 hy_u).2.mpr
        (((hdisk_props j).2.2.2.2 z).2.mpr hzj)
      have hw_ne : (w i).1 ≠ (w j).1 := fun h ↦ hij (w.injective (Subtype.ext h))
      exact Set.disjoint_left.mp
        (C.primalVertexOpenCap_pairwiseDisjoint hseg hw_ne) hwi_open hwj_open
    have hρi_pos : 0 < ρ_i := (hdisk_props i).1
    have hρi_lt1 : ρ_i < 1 := (hdisk_props i).2.1
    have hρj_pos : 0 < ρ_j := (hdisk_props j).1
    have hρj_lt1 : ρ_j < 1 := (hdisk_props j).2.1
    have hdist_ge : ρ_i + ρ_j ≤ ‖z_i - z_j‖ := by
      by_contra hlt
      push Not at hlt
      let z_m : ℂ := ((ρ_j / (ρ_i + ρ_j) : ℝ) : ℂ) * z_i + ((ρ_i / (ρ_i + ρ_j) : ℝ) : ℂ) * z_j
      have hsum_neC : ((ρ_i : ℂ) + (ρ_j : ℂ)) ≠ 0 := by
        rw [← Complex.ofReal_add]; exact Complex.ofReal_ne_zero.mpr (by linarith)
      have hd1 : z_m - z_i = ((ρ_i / (ρ_i + ρ_j) : ℝ) : ℂ) * (z_j - z_i) := by
        dsimp [z_m]; push_cast; field_simp [hsum_neC]; ring
      have hd2 : z_m - z_j = ((ρ_j / (ρ_i + ρ_j) : ℝ) : ℂ) * (z_i - z_j) := by
        dsimp [z_m]; push_cast; field_simp [hsum_neC]; ring
      have hm1 : z_m ∈ Metric.ball z_i ρ_i := by
        rw [Metric.mem_ball, dist_eq_norm, hd1, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos hρi_pos (by linarith)), norm_sub_rev]
        have : ρ_i / (ρ_i + ρ_j) * ‖z_i - z_j‖ < ρ_i / (ρ_i + ρ_j) * (ρ_i + ρ_j) :=
          mul_lt_mul_of_pos_left hlt (div_pos hρi_pos (by linarith))
        rwa [div_mul_cancel₀ _ (by linarith : ρ_i + ρ_j ≠ 0)] at this
      have hm2 : z_m ∈ Metric.ball z_j ρ_j := by
        rw [Metric.mem_ball, dist_eq_norm, hd2, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos hρj_pos (by linarith))]
        have : ρ_j / (ρ_i + ρ_j) * ‖z_i - z_j‖ < ρ_j / (ρ_i + ρ_j) * (ρ_i + ρ_j) :=
          mul_lt_mul_of_pos_left hlt (div_pos hρj_pos (by linarith))
        rwa [div_mul_cancel₀ _ (by linarith : ρ_i + ρ_j ≠ 0)] at this
      exact Set.disjoint_left.mp hdisj_ball hm1 hm2
    have hns_expand : Complex.normSq (z_i - z_j) - (ρ_i + ρ_j) ^ 2 =
        4 * (1 - ρ_i) * (1 - ρ_j) * Real.sin ((θ j - θ i) / 2) ^ 2 - 4 * ρ_i * ρ_j :=
      normSq_sub_stereoCenters_sub_sq ρ_i ρ_j (θ i) (θ j)
    have hge0 : 0 ≤ 4 * (1 - ρ_i) * (1 - ρ_j) * Real.sin ((θ j - θ i) / 2) ^ 2 - 4 * ρ_i * ρ_j := by
      rw [← hns_expand, Complex.normSq_eq_norm_sq]; nlinarith
    have hxi_eq : ρ_i / (1 - ρ_i) = x_i := by
      have hx_pos := (C.stereoNeighborRatio_eq_tangent v (w i).1).1
      dsimp [ρ_i]; field_simp [(by linarith : 1 + x_i ≠ 0)]; ring
    have hxj_eq : ρ_j / (1 - ρ_j) = x_j := by
      have hx_pos := (C.stereoNeighborRatio_eq_tangent v (w j).1).1
      dsimp [ρ_j]; field_simp [(by linarith : 1 + x_j ≠ 0)]; ring
    refine ⟨hdisj_ball, ?_⟩
    rw [← hxi_eq, ← hxj_eq]
    have hd_pos : 0 < (1 - ρ_i) * (1 - ρ_j) := mul_pos (by linarith) (by linarith)
    rw [div_mul_div_comm, div_le_iff₀ hd_pos]
    linarith
  have hadj_tang := fun i j hadj_ij ↦
    C.stereo_adj_tangency_formula hseg v hrv_pos he₁_n he₂_n hvh_n he₁₂ he₁v he₂v
      (fun l ↦ ⟨(hdisk_props l).1, (hdisk_props l).2.1, fun z ↦ ((hdisk_props l).2.2.2.2 z).1⟩)
      (fun a b hab ↦ (hpair_disj a b hab).2) i j hadj_ij
  have hsimp_facets := fun hSimp ↦
    C.simplicial_cyclic_neighbor_facets hseg hSimp v hk_ge3 hrv_pos he₁_n he₂_n hvh_n he₁₂ he₁v
      he₂v hθ_mono hθ_Ioc (fun l ↦ (hdisk_props l).2.2.2.1)
  exact ⟨hk_ge3, hrv_pos, e₁, e₂, w, θ, he₁_n, he₂_n, hvh_n, he₁₂, he₁v, he₂v, hθ_mono, hθ_Ioc,
    hgap, hdisk_props, hpair_disj, hadj_tang, hsimp_facets⟩

end CanonicalMidsphere3

-- tier: T2
/-- **DCG Lemma 6 (`lem:cap-packing-dual-cover`, `AlexandrovSpectralPolytopes-DCG-2026.tex`
L640–709)**:
for every planar $3$-connected convex $3$-polytope `P` and canonical midsphere realization
`C : CanonicalMidsphere3 P` with `HasEdgeSegmentTangency`:
1. Open primal vertex caps `{C.primalVertexOpenCap u}` and open dual facet caps
   `{C.dualFacetOpenCap F}` are each pairwise disjoint, and adjacent primal caps meet at
   `C.tangencyPoint s(u, v)` with spherical center distance `α_u + α_v`;
2. Every vertex `v` of degree `k ≥ 3` admits a rescaled stereographic projection
   (`r_v = tan(α_v/2)`)
   sending neighbors onto pairwise interior-disjoint closed disks `B_i' ⊆ closedBall 0 1` in cyclic
   order with gaps `Δθ_i ∈ (0, π)` summing to `2π`, exact `eq:stereo-xi-formula`,
   `sin^2((θ_j - θ_i)/2) ≥ x_i x_j` (equality on edges), and exact `eq:stereo-tangency-radius`;
3. When `C.P_can` is simplicial, vertex stars `C.vertexStarCap v` cover `S^2(c, r_mid)` with
   overlap multiplicity `≤ 4`, and every triangular facet `F = uvw` obeys `eq:dual-cap-area-ub`:
   `H^2(U_F) ≤ 2π r_in(F)^2 ≤ (2π / 3) min{t_u^2 + t_v^2 + t_w^2, t_max^2}`. -/
theorem lem_cap_packing_dual_cover {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P)
    (hseg : C.HasEdgeSegmentTangency) :
    -- Part (1): Primal & dual cap disjointness and edge tangency
    (Pairwise (fun u v : C.P_can.Vertex ↦
        Disjoint (C.primalVertexOpenCap u) (C.primalVertexOpenCap v)) ∧
      Pairwise (fun F₁ F₂ : C.P_can.Facet ↦
        Disjoint (C.dualFacetOpenCap F₁) (C.dualFacetOpenCap F₂)) ∧
      ∀ ⦃u v : C.P_can.Vertex⦄ (hadj : C.P_can.oneSkeleton.Adj u v),
        let p : RoundSphere 2 C.c C.r_mid :=
          RoundSphere.ofSphere ⟨C.tangencyPoint s(u, v), C.tangencyPoint_adj_mem_sphere hadj⟩
        p ∈ C.primalVertexClosedCap u ∧ p ∈ C.primalVertexClosedCap v ∧
        InnerProductGeometry.angle (u.1 - C.c) (v.1 - C.c) =
          C.canCapAngle u + C.canCapAngle v) ∧
    -- Part (2): Rescaled stereographic cyclic neighbor disks + tangency formulas
    (∀ v : C.P_can.Vertex,
      (∀ w : C.P_can.Vertex,
        0 < C.stereoNeighborRatio v w ∧
        C.stereoNeighborRatio v w =
          C.canTangentLen w * Real.sqrt (1 + C.canTangentLen v ^ 2) /
            (C.canTangentLen v + C.canTangentLen w)) ∧
      (let k := C.P_can.oneSkeleton.degree v
       let N_v := C.P_can.oneSkeleton.neighborFinset v
       let r_v := Real.tan (C.canCapAngle v / 2)
       let unitV : C.P_can.Vertex → Euc 3 := fun u ↦ ‖u.1 - C.c‖⁻¹ • (u.1 - C.c)
       3 ≤ k ∧ 0 < r_v ∧
       ∃ (e₁ e₂ : Euc 3) (w : Fin k ≃ ↥N_v) (θ : Fin k → ℝ),
         ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ‖unitV v‖ = 1 ∧
         ⟪e₁, e₂⟫ = 0 ∧ ⟪e₁, unitV v⟫ = 0 ∧ ⟪e₂, unitV v⟫ = 0 ∧
         StrictMono θ ∧ (∀ i, θ i ∈ Set.Ioc (-Real.pi) Real.pi) ∧
         (let gap (i : Fin k) : ℝ :=
             if h : i.1 + 1 < k then θ ⟨i.1 + 1, h⟩ - θ i
             else θ ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.2⟩ + 2 * Real.pi - θ i;
           (∀ i, 0 < gap i ∧ gap i < Real.pi) ∧ ∑ i : Fin k, gap i = 2 * Real.pi) ∧
         (∀ i : Fin k,
           let x_i := C.stereoNeighborRatio v (w i).1
           let ρ_i := x_i / (1 + x_i)
           let uθ_i : ℂ := Complex.exp ((θ i : ℂ) * Complex.I)
           let z_i : ℂ := ((1 - ρ_i : ℝ) : ℂ) * uθ_i
           0 < ρ_i ∧ ρ_i < 1 ∧
           Metric.closedBall z_i ρ_i ⊆ Metric.closedBall (0 : ℂ) 1 ∧
           rescaledStereoProj e₁ e₂ (unitV v) r_v
             (C.r_mid⁻¹ • (C.tangencyPoint s(v, (w i).1) - C.c)) = uθ_i) ∧
         (∀ i j : Fin k, i ≠ j →
           C.stereoNeighborRatio v (w i).1 * C.stereoNeighborRatio v (w j).1 ≤
             Real.sin ((θ j - θ i) / 2) ^ 2) ∧
         (∀ i j : Fin k, C.P_can.oneSkeleton.Adj (w i).1 (w j).1 →
           let x_i := C.stereoNeighborRatio v (w i).1
           let x_j := C.stereoNeighborRatio v (w j).1
           let q := rescaledStereoProj e₁ e₂ (unitV v) r_v
             (C.r_mid⁻¹ • (C.tangencyPoint s((w i).1, (w j).1) - C.c))
           Real.sin ((θ j - θ i) / 2) ^ 2 = x_i * x_j ∧
           1 - ‖q‖ ^ 2 = 4 * x_i * x_j / (2 * x_i * x_j + x_i + x_j) ∧
           1 - ‖q‖ ^ 2 = 4 / (2 + x_i⁻¹ + x_j⁻¹)))) ∧
    -- Part (3): Simplicial vertex-star covering (`overlap ≤ 4`) & dual-cap area bound
    (IsSimplicialPolytope C.P_can →
      (⋃ v : C.P_can.Vertex, C.vertexStarCap v) = Set.univ ∧
      (∀ z : RoundSphere 2 C.c C.r_mid,
        ((Finset.univ : Finset C.P_can.Vertex).filter (fun v ↦ z ∈ C.vertexStarCap v)).card ≤ 4) ∧
      (∀ (F : C.P_can.Facet) {u v w : C.P_can.Vertex},
        u ∈ F.vertices → v ∈ F.vertices → w ∈ F.vertices →
        u ≠ v → u ≠ w → v ≠ w →
        let H_scale := RoundSphere.scaleHomeomorph 2 C.c C.r_mid_pos
        roundSphereMeasure 2 (0 : Euc 3) 1 (H_scale ⁻¹' C.dualFacetClosedCap F) =
          ENNReal.ofReal (2 * Real.pi * (1 - C.facetSupportRatio F)) ∧
        2 * Real.pi * (1 - C.facetSupportRatio F) ≤
          2 * Real.pi * (1 - C.facetSupportRatio F ^ 2) ∧
        2 * Real.pi * (1 - C.facetSupportRatio F ^ 2) ≤
          (2 * Real.pi / 3) *
            min (C.canTangentLen u ^ 2 + C.canTangentLen v ^ 2 + C.canTangentLen w ^ 2)
                (C.canTangentMax ^ 2))) := by
  refine ⟨⟨C.primalVertexOpenCap_pairwiseDisjoint hseg,
      (C.dualFacetOpenCap_pairwiseDisjoint hseg).2,
      fun u v hadj ↦ ⟨(C.tangencyPoint_mem_primalVertexClosedCap hadj).1,
        (C.tangencyPoint_mem_primalVertexClosedCap hadj).2,
        (C.canCapAngle_angle_relations hseg).1 hadj⟩⟩,
    fun v ↦ ?_,
    fun hSimp ↦ ⟨C.vertexStarCap_iUnion_eq_univ,
      fun z ↦ (C.vertexStarCap_overlap_le_four hseg hSimp z).1,
      fun F u v w hu hv hw huv huw hvw ↦
        C.dualFacetClosedCap_area_le hseg hSimp F hu hv hw huv huw hvw⟩⟩
  refine ⟨fun w ↦ ⟨(C.stereoNeighborRatio_eq_tangent v w).1,
      (C.stereoNeighborRatio_eq_tangent v w).2.1⟩, ?_⟩
  obtain ⟨hk, hrv, e₁, e₂, w, θ, he₁, he₂, hvh, h12, h1v, h2v, hmono, hIoc, hgap, hdisks, hdisj,
    htang, _⟩ := C.exists_cyclic_stereo_neighbor_disks hseg v
  exact ⟨hk, hrv, e₁, e₂, w, θ, he₁, he₂, hvh, h12, h1v, h2v, hmono, hIoc, hgap,
    fun i ↦ ⟨(hdisks i).1, (hdisks i).2.1, (hdisks i).2.2.1, (hdisks i).2.2.2.1⟩,
    fun i j hij ↦ (hdisj i j hij).2,
    fun i j hadj ↦ ⟨(htang i j hadj).1, (htang i j hadj).2.2.2.2.1,
      (htang i j hadj).2.2.2.2.2⟩⟩

/-! ### 2. Sharp Hansen–Aharonov Euclidean Ring Lemma & Explicit Horocycle Ring (`DCG Lemma 7`,
`Remark 8`) -/

/-- Sum of adjacent horocycle steps $\sum_{j=a}^{b-1} (u_j u_{j+1})^{-1}$ for `u : Fin n → ℝ`. -/
def horoStepSum {n : ℕ} (u : Fin n → ℝ) (a b : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico a b, if h : j + 1 < n then (u ⟨j, by omega⟩ * u ⟨j + 1, h⟩)⁻¹ else 0

-- tier: T1
theorem horoStepSum_add {n : ℕ} (u : Fin n → ℝ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    horoStepSum u a b + horoStepSum u b c = horoStepSum u a c :=
  Finset.sum_Ico_consecutive _ hab hbc

-- tier: T1
theorem horoStepSum_single {n : ℕ} (u : Fin n → ℝ) {a : ℕ} (ha : a + 1 < n) :
    horoStepSum u a (a + 1) = (u ⟨a, by omega⟩ * u ⟨a + 1, ha⟩)⁻¹ := by
  simp only [horoStepSum, Nat.Ico_succ_singleton, Finset.sum_singleton, ha, ↓reduceDIte]

-- tier: T1
theorem horoStepSum_subchain_left {n m : ℕ} (hm : m ≤ n) (u : Fin n → ℝ) (a b : ℕ)
    (hb : b ≤ m - 1) :
    horoStepSum (fun j : Fin m ↦ u ⟨j.1, by omega⟩) a b = horoStepSum u a b := by
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjb : j < b := (Finset.mem_Ico.mp hj).2
  have hj1 : j + 1 < m := by omega
  have hj2 : j + 1 < n := by omega
  simp only [hj1, hj2, ↓reduceDIte]

-- tier: T1
theorem horoStepSum_subchain_right {n s : ℕ} (hs : s < n) (u : Fin n → ℝ) (a b : ℕ)
    (hb : b ≤ n - s - 1) :
    horoStepSum (fun j : Fin (n - s) ↦ u ⟨s + j.1, by omega⟩) a b =
      horoStepSum u (s + a) (s + b) := by
  unfold horoStepSum
  rw [add_comm s a, add_comm s b, ← Finset.sum_Ico_add']
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjb : j < b := (Finset.mem_Ico.mp hj).2
  have hj1 : j + 1 < n - s := by omega
  have hj2 : j + s + 1 < n := by omega
  simp only [hj1, hj2, ↓reduceDIte]
  congr 2
  · congr 1; exact Fin.ext (by dsimp; omega)
  · congr 1; exact Fin.ext (by dsimp; omega)

-- tier: T1
/-- Generalized elementary horocycle induction (`DCG Remark 8`, L773–777) for arbitrary positive
endpoints `u 0, u (n - 1) > 0`. -/
theorem horocycle_chain_elementary_ub :
    ∀ (n : ℕ) (hn : 2 ≤ n) (u : Fin n → ℝ),
      (∀ j, 0 < u j) →
      (∀ a b : Fin n, a < b → (u a * u b)⁻¹ ≤ horoStepSum u a.1 b.1) →
      ∀ j : Fin n,
        u j ≤ (∏ m ∈ Finset.Icc 1 (n - 2), (1 + Real.sqrt (m : ℝ))) *
          max (u ⟨0, by omega⟩) (u ⟨n - 1, by omega⟩) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn u hu_pos hdisj j
    set M := max (u ⟨0, by omega⟩) (u ⟨n - 1, by omega⟩)
    have hM_pos : 0 < M := (hu_pos ⟨0, by omega⟩).trans_le (le_max_left _ _)
    have hprod_ge1 : ∀ k : ℕ, 1 ≤ ∏ m ∈ Finset.Icc 1 k, (1 + Real.sqrt (m : ℝ)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ihk =>
        rw [Finset.prod_Icc_succ_top (Nat.succ_pos k)]
        have h1 : (1 : ℝ) ≤ 1 + Real.sqrt ((k + 1 : ℕ) : ℝ) := by
          linarith [Real.sqrt_nonneg ((k + 1 : ℕ) : ℝ)]
        nlinarith
    have hprod_mono : ∀ {a b : ℕ}, a ≤ b →
        ∏ m ∈ Finset.Icc 1 a, (1 + Real.sqrt (m : ℝ)) ≤
          ∏ m ∈ Finset.Icc 1 b, (1 + Real.sqrt (m : ℝ)) := by
      intro a b hab
      induction hab with
      | refl => exact le_rfl
      | @step m hle ihk =>
        rw [Finset.prod_Icc_succ_top (by omega)]
        exact ihk.trans (le_mul_of_one_le_right (by linarith [hprod_ge1 m])
          (by linarith [Real.sqrt_nonneg ((m + 1 : ℕ) : ℝ)]))
    by_cases hn2 : n = 2
    · subst hn2
      have hIcc : Finset.Icc 1 (2 - 2) = ∅ := by decide
      rw [hIcc, Finset.prod_empty, one_mul]
      rcases (by omega : j.1 = 0 ∨ j.1 = 1) with h0 | h1
      · rw [show j = ⟨0, by omega⟩ from Fin.ext h0]; exact le_max_left _ _
      · rw [show j = ⟨1, by omega⟩ from Fin.ext h1]; exact le_max_right _ _
    · have hn3 : 3 ≤ n := by omega
      have hint_ne : (Finset.Ioo 0 (n - 1)).Nonempty :=
        ⟨1, Finset.mem_Ioo.mpr ⟨by omega, by omega⟩⟩
      let uNat (i : ℕ) : ℝ := if h : i < n then u ⟨i, h⟩ else 0
      obtain ⟨r, hr_mem, hr_min⟩ := Finset.exists_min_image (Finset.Ioo 0 (n - 1)) uNat hint_ne
      obtain ⟨hr_pos, hr_lt⟩ := Finset.mem_Ioo.mp hr_mem
      have hr_n : r < n := by omega
      have huNat_eq : ∀ {i : ℕ} (hi : i < n), uNat i = u ⟨i, hi⟩ := fun {i} hi ↦ by
        simp only [uNat, hi, ↓reduceDIte]
      have hr_le : ∀ {i : ℕ} (hi : 0 < i) (hi2 : i < n - 1),
          u ⟨r, hr_n⟩ ≤ u ⟨i, by omega⟩ := fun {i} hi hi2 ↦ by
        have h := hr_min i (Finset.mem_Ioo.mpr ⟨hi, hi2⟩)
        rwa [huNat_eq hr_n, huNat_eq (by omega)] at h
      have hur_bound : u ⟨r, hr_n⟩ ≤ (1 + Real.sqrt ((n - 2 : ℕ) : ℝ)) * M := by
        by_cases hleM : u ⟨r, hr_n⟩ ≤ M
        · exact hleM.trans (le_mul_of_one_le_left hM_pos.le
            (by linarith [Real.sqrt_nonneg ((n - 2 : ℕ) : ℝ)]))
        · push Not at hleM
          set ur := u ⟨r, hr_n⟩
          set u0 := u ⟨0, by omega⟩
          set un := u ⟨n - 1, by omega⟩
          have hu0_pos : 0 < u0 := hu_pos ⟨0, by omega⟩
          have hun_pos : 0 < un := hu_pos ⟨n - 1, by omega⟩
          have hur_pos : 0 < ur := hu_pos ⟨r, hr_n⟩
          have hbig := hdisj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
          have hsplit1 : horoStepSum u 0 (n - 1) =
              horoStepSum u 0 1 + horoStepSum u 1 (n - 2) + horoStepSum u (n - 2) (n - 1) := by
            rw [horoStepSum_add u (by omega : 0 ≤ 1) (by omega : 1 ≤ n - 2),
              horoStepSum_add u (by omega : 0 ≤ n - 2) (by omega : n - 2 ≤ n - 1)]
          have htail_step : horoStepSum u (n - 2) (n - 1) = (u ⟨n - 2, by omega⟩ * un)⁻¹ := by
            rw [show n - 1 = (n - 2) + 1 by omega, horoStepSum_single u (by omega)]
            congr 2; congr 1; exact Fin.ext (by dsimp; omega)
          rw [hsplit1, horoStepSum_single u (by omega : 0 + 1 < n), htail_step] at hbig
          have h1_le : (u0 * u ⟨1, by omega⟩)⁻¹ ≤ (u0 * ur)⁻¹ :=
            inv_anti₀ (mul_pos hu0_pos hur_pos)
              (mul_le_mul_of_nonneg_left (hr_le (by omega) (by omega)) hu0_pos.le)
          have hlast_le : (u ⟨n - 2, by omega⟩ * un)⁻¹ ≤ (ur * un)⁻¹ :=
            inv_anti₀ (mul_pos hur_pos hun_pos)
              (mul_le_mul_of_nonneg_right (hr_le (by omega) (by omega)) hun_pos.le)
          have hmid_le : horoStepSum u 1 (n - 2) ≤ ((n - 3 : ℕ) : ℝ) * (ur ^ 2)⁻¹ := by
            unfold horoStepSum
            calc ∑ i ∈ Finset.Ico 1 (n - 2),
                    (if h : i + 1 < n then (u ⟨i, by omega⟩ * u ⟨i + 1, h⟩)⁻¹ else 0)
                ≤ ∑ _i ∈ Finset.Ico 1 (n - 2), (ur ^ 2)⁻¹ := by
                  refine Finset.sum_le_sum fun i hi ↦ ?_
                  obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
                  have hlt : i + 1 < n := by omega
                  simp only [hlt, ↓reduceDIte]
                  rw [sq]
                  exact inv_anti₀ (mul_pos hur_pos hur_pos)
                    (mul_le_mul (hr_le hi1 (by omega)) (hr_le (by omega) (by omega))
                      hur_pos.le (hu_pos _).le)
              _ = ((n - 3 : ℕ) : ℝ) * (ur ^ 2)⁻¹ := by
                  rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
                    show n - 2 - 1 = n - 3 by omega]
          have hcomb : (u0 * un)⁻¹ ≤ (u0 * ur)⁻¹ + ((n - 3 : ℕ) : ℝ) * (ur ^ 2)⁻¹ +
              (ur * un)⁻¹ := by linarith
          have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ u0 * un * ur ^ 2)
          have hlhs : u0 * un * ur ^ 2 * (u0 * un)⁻¹ = ur ^ 2 := by
            field_simp [hu0_pos.ne', hun_pos.ne']
          have hrhs : u0 * un * ur ^ 2 *
              ((u0 * ur)⁻¹ + ((n - 3 : ℕ) : ℝ) * (ur ^ 2)⁻¹ + (ur * un)⁻¹) =
              (u0 + un) * ur + ((n - 3 : ℕ) : ℝ) * (u0 * un) := by
            field_simp [hu0_pos.ne', hun_pos.ne', hur_pos.ne']; ring
          rw [hlhs, hrhs] at hmul
          have hu0_M : u0 ≤ M := le_max_left _ _
          have hun_M : un ≤ M := le_max_right _ _
          have hquad : (ur - M) ^ 2 ≤ ((n - 2 : ℕ) : ℝ) * M ^ 2 := by
            have hcast : ((n - 3 : ℕ) : ℝ) + 1 = ((n - 2 : ℕ) : ℝ) := by
              have : n - 3 + 1 = n - 2 := by omega
              exact_mod_cast this
            have hprod_le : u0 * un ≤ M ^ 2 := by nlinarith
            have hterm : ((n - 3 : ℕ) : ℝ) * (u0 * un) ≤ ((n - 3 : ℕ) : ℝ) * M ^ 2 :=
              mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
            nlinarith
          have hsq_rhs : ((n - 2 : ℕ) : ℝ) * M ^ 2 =
              (Real.sqrt ((n - 2 : ℕ) : ℝ) * M) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          rw [hsq_rhs] at hquad
          have hdiff : ur - M ≤ Real.sqrt ((n - 2 : ℕ) : ℝ) * M := by
            have hsum_pos : 0 < (ur - M) + Real.sqrt ((n - 2 : ℕ) : ℝ) * M := by
              have := Real.sqrt_nonneg ((n - 2 : ℕ) : ℝ)
              nlinarith
            nlinarith
          linarith
      have hprod_split :
          (∏ m ∈ Finset.Icc 1 (n - 3), (1 + Real.sqrt (m : ℝ))) *
            (1 + Real.sqrt ((n - 2 : ℕ) : ℝ)) =
          ∏ m ∈ Finset.Icc 1 (n - 2), (1 + Real.sqrt (m : ℝ)) := by
        have hrew : n - 2 = (n - 3) + 1 := by omega
        rw [hrew, Finset.prod_Icc_succ_top (by omega : 1 ≤ (n - 3) + 1)]
      by_cases hjr : j.1 ≤ r
      · let uL : Fin (r + 1) → ℝ := fun i ↦ u ⟨i.1, by omega⟩
        have hL := ih (r + 1) (by omega) (by omega) uL (fun i ↦ hu_pos _)
          (fun a b hab ↦ by
            have h := hdisj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ (Fin.mk_lt_mk.mpr hab)
            rwa [horoStepSum_subchain_left (by omega : r + 1 ≤ n) u a.1 b.1 (by omega)])
          ⟨j.1, by omega⟩
        have hM_L : max (uL ⟨0, by omega⟩) (uL ⟨r + 1 - 1, by omega⟩) ≤
            (1 + Real.sqrt ((n - 2 : ℕ) : ℝ)) * M := by
          refine max_le ?_ ?_
          · exact (le_max_left _ _).trans
              (le_mul_of_one_le_left hM_pos.le (by linarith [Real.sqrt_nonneg ((n - 2 : ℕ) : ℝ)]))
          · have hlastL : uL ⟨r + 1 - 1, by omega⟩ = u ⟨r, hr_n⟩ := rfl
            rw [hlastL]; exact hur_bound
        calc u j = uL ⟨j.1, by omega⟩ := rfl
          _ ≤ (∏ m ∈ Finset.Icc 1 (r + 1 - 2), (1 + Real.sqrt (m : ℝ))) *
                max (uL ⟨0, by omega⟩) (uL ⟨r + 1 - 1, by omega⟩) := hL
          _ ≤ (∏ m ∈ Finset.Icc 1 (n - 3), (1 + Real.sqrt (m : ℝ))) *
                ((1 + Real.sqrt ((n - 2 : ℕ) : ℝ)) * M) :=
              mul_le_mul (hprod_mono (by omega)) hM_L (le_trans (hu_pos _).le (le_max_left _ _))
                (by linarith [hprod_ge1 (n - 3)])
          _ = (∏ m ∈ Finset.Icc 1 (n - 2), (1 + Real.sqrt (m : ℝ))) * M := by
              rw [← mul_assoc, hprod_split]
      · let uR : Fin (n - r) → ℝ := fun i ↦ u ⟨r + i.1, by omega⟩
        have hR := ih (n - r) (by omega) (by omega) uR (fun i ↦ hu_pos _)
          (fun a b hab ↦ by
            have h := hdisj ⟨r + a.1, by omega⟩ ⟨r + b.1, by omega⟩
              (Fin.mk_lt_mk.mpr (by omega))
            rwa [horoStepSum_subchain_right hr_n u a.1 b.1 (by omega)])
          ⟨j.1 - r, by omega⟩
        have hM_R : max (uR ⟨0, by omega⟩) (uR ⟨n - r - 1, by omega⟩) ≤
            (1 + Real.sqrt ((n - 2 : ℕ) : ℝ)) * M := by
          refine max_le ?_ ?_
          · have hfirstR : uR ⟨0, by omega⟩ = u ⟨r, hr_n⟩ := rfl
            rw [hfirstR]; exact hur_bound
          · have hlast : uR ⟨n - r - 1, by omega⟩ = u ⟨n - 1, by omega⟩ := by
              dsimp [uR]; congr 1; exact Fin.ext (by dsimp; omega)
            rw [hlast]
            exact (le_max_right _ _).trans
              (le_mul_of_one_le_left hM_pos.le (by linarith [Real.sqrt_nonneg ((n - 2 : ℕ) : ℝ)]))
        have hj_eq : u j = uR ⟨j.1 - r, by omega⟩ := by
          dsimp [uR]; congr 1; exact Fin.ext (by dsimp; omega)
        calc u j = uR ⟨j.1 - r, by omega⟩ := hj_eq
          _ ≤ (∏ m ∈ Finset.Icc 1 (n - r - 2), (1 + Real.sqrt (m : ℝ))) *
                max (uR ⟨0, by omega⟩) (uR ⟨n - r - 1, by omega⟩) := hR
          _ ≤ (∏ m ∈ Finset.Icc 1 (n - 3), (1 + Real.sqrt (m : ℝ))) *
                ((1 + Real.sqrt ((n - 2 : ℕ) : ℝ)) * M) :=
              mul_le_mul (hprod_mono (by omega)) hM_R (le_trans (hu_pos _).le (le_max_left _ _))
                (by linarith [hprod_ge1 (n - 3)])
          _ = (∏ m ∈ Finset.Icc 1 (n - 2), (1 + Real.sqrt (m : ℝ))) * M := by
              rw [← mul_assoc, hprod_split]

-- tier: T1
/-- **DCG Remark 8 (`rem:ring-lemma-elementary-selfcontained`, L773–778)**:
elementary 6-line horocycle induction bounding every `u j := √(H / d_j)` with `u 0 = u (k - 2) = 1`
and pairwise disjointness `(u a * u b)⁻¹ ≤ ∑_{j=a}^{b-1} (u j * u (j + 1))⁻¹` by
`u j ≤ ∏_{m=1}^{k-3} (1 + √m)` (exact at `k = 3, 4`). -/
theorem rem_ring_lemma_elementary_selfcontained {k : ℕ} (hk : 3 ≤ k)
    (u : Fin (k - 1) → ℝ) (hu_pos : ∀ j, 0 < u j)
    (hu0 : u ⟨0, by omega⟩ = 1) (hulast : u ⟨k - 2, by omega⟩ = 1)
    (hdisj : ∀ a b : Fin (k - 1), a < b → (u a * u b)⁻¹ ≤ horoStepSum u a.1 b.1) :
    ∀ j : Fin (k - 1),
      u j ≤ ∏ m ∈ Finset.Icc 1 (k - 3), (1 + Real.sqrt (m : ℝ)) := by
  intro j
  have h := horocycle_chain_elementary_ub (k - 1) (by omega) u hu_pos hdisj j
  have hmax : max (u ⟨0, by omega⟩) (u ⟨k - 1 - 1, by omega⟩) = 1 := by
    have hl : u ⟨k - 1 - 1, by omega⟩ = 1 := by
      convert hulast using 2
    rw [hu0, hl, max_self]
  rw [hmax, mul_one, show k - 1 - 2 = k - 3 by omega] at h
  exact h

/-- Recursive Hansen–Aharonov linear envelope for horocycle chains:
`horoFibMax 0 x y u v = x * u + y * v`,
`horoFibMax (k + 1) x y u v = max (horoFibMax k (x + y) y u v) (horoFibMax k x (x + y) u v)`. -/
def horoFibMax : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
  | 0, x, y, u, v => x * u + y * v
  | k + 1, x, y, u, v => max (horoFibMax k (x + y) y u v) (horoFibMax k x (x + y) u v)

-- tier: T1
theorem horoFibMax_mono_xy {k : ℕ} {x₁ x₂ y₁ y₂ u v : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    horoFibMax k x₁ y₁ u v ≤ horoFibMax k x₂ y₂ u v := by
  induction k generalizing x₁ x₂ y₁ y₂ with
  | zero => exact add_le_add (mul_le_mul_of_nonneg_right hx hu) (mul_le_mul_of_nonneg_right hy hv)
  | succ k ih =>
    simp only [horoFibMax]
    exact max_le_max (ih (by linarith) hy) (ih hx (by linarith))

-- tier: T1
theorem horoFibMax_mono_uv {k : ℕ} {x y u₁ u₂ v₁ v₂ : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    horoFibMax k x y u₁ v₁ ≤ horoFibMax k x y u₂ v₂ := by
  induction k generalizing x y with
  | zero => exact add_le_add (mul_le_mul_of_nonneg_left hu hx) (mul_le_mul_of_nonneg_left hv hy)
  | succ k ih =>
    simp only [horoFibMax]
    exact max_le_max (ih (by linarith) hy) (ih hx (by linarith))

-- tier: T1
theorem horoFibMax_le_succ {k : ℕ} {x y u v : ℝ} (hy : 0 ≤ y)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    horoFibMax k x y u v ≤ horoFibMax (k + 1) x y u v := by
  simp only [horoFibMax]
  exact le_trans (horoFibMax_mono_xy (by linarith : x ≤ x + y) le_rfl hu hv) (le_max_left _ _)

-- tier: T1
theorem horoFibMax_mono_k {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {x y u v : ℝ}
    (_hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    horoFibMax k₁ x y u v ≤ horoFibMax k₂ x y u v := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (horoFibMax_le_succ hy hu hv)

-- tier: T1
theorem horoFibMax_comp {k₁ k₂ : ℕ} {a b u v : ℝ}
    (h1 : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → p * a + q * b ≤ horoFibMax k₁ p q u v) :
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      horoFibMax k₂ x y a b ≤ horoFibMax (k₂ + k₁) x y u v := by
  induction k₂ with
  | zero =>
    intro x y hx hy
    simpa [horoFibMax] using h1 x y hx hy
  | succ k₂ ih =>
    intro x y hx hy
    rw [show (k₂ + 1) + k₁ = (k₂ + k₁) + 1 by omega]
    simp only [horoFibMax]
    exact max_le_max (ih (x + y) y (by linarith) hy) (ih x (x + y) hx (by linarith))

-- tier: T1
theorem horoFibMax_one_one_le_fib (k : ℕ) :
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      horoFibMax k x y 1 1 ≤
        (Nat.fib (k + 2) : ℝ) * max x y + (Nat.fib (k + 1) : ℝ) * min x y := by
  induction k with
  | zero =>
    intro x y _ _
    have hf1 : Nat.fib 1 = 1 := by decide
    have hf2 : Nat.fib 2 = 1 := by decide
    simp only [horoFibMax, mul_one, hf1, hf2, Nat.cast_one, one_mul]
    rw [max_add_min]
  | succ k ih =>
    intro x y hx hy
    simp only [horoFibMax]
    have hfib : (Nat.fib (k + 3) : ℝ) = (Nat.fib (k + 2) : ℝ) + (Nat.fib (k + 1) : ℝ) := by
      rw [show k + 3 = (k + 1) + 2 by omega, Nat.fib_add_two]; push_cast; ring
    have hstep : ∀ a b : ℝ,
        (Nat.fib (k + 2) : ℝ) * (a + b) + (Nat.fib (k + 1) : ℝ) * max a b ≤
          (Nat.fib (k + 3) : ℝ) * max a b + (Nat.fib (k + 2) : ℝ) * min a b := by
      intro a b
      rw [hfib]
      have h1 : a + b = max a b + min a b := (max_add_min a b).symm
      rw [h1]; ring_nf; exact le_rfl
    refine max_le ?_ ?_
    · refine (ih (x + y) y (by linarith) hy).trans ?_
      rw [max_eq_left (by linarith : y ≤ x + y), min_eq_right (by linarith : y ≤ x + y)]
      have h1 : (Nat.fib (k + 2) : ℝ) * (x + y) + (Nat.fib (k + 1) : ℝ) * y ≤
          (Nat.fib (k + 2) : ℝ) * (x + y) + (Nat.fib (k + 1) : ℝ) * max x y :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_right x y) (Nat.cast_nonneg _))
      exact h1.trans (hstep x y)
    · refine (ih x (x + y) hx (by linarith)).trans ?_
      rw [max_eq_right (by linarith : x ≤ x + y), min_eq_left (by linarith : x ≤ x + y)]
      have h1 : (Nat.fib (k + 2) : ℝ) * (x + y) + (Nat.fib (k + 1) : ℝ) * x ≤
          (Nat.fib (k + 2) : ℝ) * (x + y) + (Nat.fib (k + 1) : ℝ) * max x y :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left x y) (Nat.cast_nonneg _))
      exact h1.trans (hstep x y)

-- tier: T1
/-- Base case `n = 4` of the sharp weighted horocycle linear bound (`horoFibMax 2`). -/
theorem horocycle_linear_pair_bound_n4 (u : Fin 4 → ℝ) (hu_pos : ∀ j, 0 < u j)
    (hdisj : ∀ a b : Fin 4, a < b → (u a * u b)⁻¹ ≤ horoStepSum u a.1 b.1)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (r : Fin 3) :
    x * u ⟨r.1, by omega⟩ + y * u ⟨r.1 + 1, by omega⟩ ≤
      horoFibMax 2 x y (u 0) (u 3) := by
  set u0 := u 0
  set u1 := u 1
  set u2 := u 2
  set u3 := u 3
  have h0 : 0 < u0 := hu_pos 0
  have h1 : 0 < u1 := hu_pos 1
  have h2 : 0 < u2 := hu_pos 2
  have h3 : 0 < u3 := hu_pos 3
  -- Extract the three non-adjacent inequalities `(0, 2)`, `(1, 3)`, `(0, 3)`:
  have h02 : u1 ≤ u0 + u2 := by
    have h := hdisj ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide)
    dsimp only at h
    rw [← horoStepSum_add u (by decide : 0 ≤ 1) (by decide : 1 ≤ 2),
      horoStepSum_single u (by decide : 0 + 1 < 4),
      horoStepSum_single u (by decide : 1 + 1 < 4)] at h
    have hm := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ u0 * u1 * u2)
    have hL : u0 * u1 * u2 * (u0 * u2)⁻¹ = u1 := by field_simp [h0.ne', h2.ne']
    have hR : u0 * u1 * u2 * ((u0 * u1)⁻¹ + (u1 * u2)⁻¹) = u2 + u0 := by
      field_simp [h0.ne', h1.ne', h2.ne']
    change u0 * u1 * u2 * (u0 * u2)⁻¹ ≤ u0 * u1 * u2 * ((u0 * u1)⁻¹ + (u1 * u2)⁻¹) at hm
    rw [hL, hR] at hm; linarith
  have h13 : u2 ≤ u1 + u3 := by
    have h := hdisj ⟨1, by decide⟩ ⟨3, by decide⟩ (by decide)
    dsimp only at h
    rw [← horoStepSum_add u (by decide : 1 ≤ 2) (by decide : 2 ≤ 3),
      horoStepSum_single u (by decide : 1 + 1 < 4),
      horoStepSum_single u (by decide : 2 + 1 < 4)] at h
    have hm := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ u1 * u2 * u3)
    have hL : u1 * u2 * u3 * (u1 * u3)⁻¹ = u2 := by field_simp [h1.ne', h3.ne']
    have hR : u1 * u2 * u3 * ((u1 * u2)⁻¹ + (u2 * u3)⁻¹) = u3 + u1 := by
      field_simp [h1.ne', h2.ne', h3.ne']
    change u1 * u2 * u3 * (u1 * u3)⁻¹ ≤ u1 * u2 * u3 * ((u1 * u2)⁻¹ + (u2 * u3)⁻¹) at hm
    rw [hL, hR] at hm; linarith
  have h03_exact : u1 * u2 ≤ u2 * u3 + u0 * u3 + u0 * u1 := by
    have h := hdisj ⟨0, by decide⟩ ⟨3, by decide⟩ (by decide)
    dsimp only at h
    rw [← horoStepSum_add u (by decide : 0 ≤ 2) (by decide : 2 ≤ 3),
      ← horoStepSum_add u (by decide : 0 ≤ 1) (by decide : 1 ≤ 2),
      horoStepSum_single u (by decide : 0 + 1 < 4),
      horoStepSum_single u (by decide : 1 + 1 < 4),
      horoStepSum_single u (by decide : 2 + 1 < 4)] at h
    have hm := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ u0 * u1 * u2 * u3)
    have hL : u0 * u1 * u2 * u3 * (u0 * u3)⁻¹ = u1 * u2 := by field_simp [h0.ne', h3.ne']
    have hR : u0 * u1 * u2 * u3 * ((u0 * u1)⁻¹ + (u1 * u2)⁻¹ + (u2 * u3)⁻¹) =
        u2 * u3 + u0 * u3 + u0 * u1 := by
      field_simp [h0.ne', h1.ne', h2.ne', h3.ne']
    change u0 * u1 * u2 * u3 * (u0 * u3)⁻¹ ≤
      u0 * u1 * u2 * u3 * ((u0 * u1)⁻¹ + (u1 * u2)⁻¹ + (u2 * u3)⁻¹) at hm
    rw [hL, hR] at hm; exact hm
  have hu1_ub : u1 ≤ 2 * u0 + u3 := by
    by_cases hle : u1 ≤ u0 + u3
    · linarith
    · have h03' : u2 * (u1 - u3) ≤ u0 * (u1 + u3) := by linarith
      have h1' : (u1 - u0) * (u1 - u3) ≤ u2 * (u1 - u3) := by nlinarith
      have h2' : (u1 - u0) * (u1 - u3) ≤ u0 * (u1 + u3) := h1'.trans h03'
      nlinarith
  have hu2_ub : u2 ≤ u0 + 2 * u3 := by
    by_cases hle : u2 ≤ u0 + u3
    · linarith
    · have h1' : (u2 - u3) * (u2 - u0) ≤ u1 * (u2 - u0) := by nlinarith
      have h2' : u1 * (u2 - u0) ≤ u3 * (u2 + u0) := by linarith
      nlinarith
  -- Evaluate the four branches of `horoFibMax 2 x y u0 u3`:
  have hB1 : (x + 2 * y) * u0 + y * u3 ≤ horoFibMax 2 x y u0 u3 := by
    simp only [horoFibMax]
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_left _ _)
    linarith
  have hB2 : (x + y) * u0 + (x + 2 * y) * u3 ≤ horoFibMax 2 x y u0 u3 := by
    simp only [horoFibMax]
    refine le_trans ?_ (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    linarith
  have hB3 : (2 * x + y) * u0 + (x + y) * u3 ≤ horoFibMax 2 x y u0 u3 := by
    simp only [horoFibMax]
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_left _ _)
    linarith
  have hB4 : x * u0 + (2 * x + y) * u3 ≤ horoFibMax 2 x y u0 u3 := by
    simp only [horoFibMax]
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (le_max_right _ _)
    linarith
  fin_cases r
  · -- `r = 0`: `x u0 + y u1 ≤ (x + 2 y) u0 + y u3`
    exact (by nlinarith : x * u0 + y * u1 ≤ (x + 2 * y) * u0 + y * u3).trans hB1
  · -- `r = 1`: `x u1 + y u2 ≤ max B2 B3`
    by_cases h1_le : u1 ≤ u0 + u3
    · exact (by nlinarith : x * u1 + y * u2 ≤ (x + y) * u0 + (x + 2 * y) * u3).trans hB2
    · push Not at h1_le
      set t := u1 - (u0 + u3)
      have ht0 : 0 < t := by dsimp [t]; linarith
      have htu0 : t ≤ u0 := by dsimp [t]; linarith
      have hu1_eq : u1 = u0 + u3 + t := by dsimp [t]; ring
      have hu2_frac : u2 ≤ u0 * (u0 + 2 * u3 + t) / (u0 + t) := by
        rw [le_div_iff₀ (by linarith : 0 < u0 + t)]
        have : (u1 - u3) * u2 ≤ u0 * (u1 + u3) := by linarith
        rw [hu1_eq] at this
        linarith
      have hconv : x * u1 + y * (u0 * (u0 + 2 * u3 + t) / (u0 + t)) ≤
          ((u0 - t) / u0) * ((x + y) * u0 + (x + 2 * y) * u3) +
            (t / u0) * ((2 * x + y) * u0 + (x + y) * u3) := by
        have hdiff : ((u0 - t) / u0) * ((x + y) * u0 + (x + 2 * y) * u3) +
              (t / u0) * ((2 * x + y) * u0 + (x + y) * u3) -
              (x * (u0 + u3 + t) + y * (u0 * (u0 + 2 * u3 + t) / (u0 + t))) =
            y * u3 * t * (u0 - t) / (u0 * (u0 + t)) := by
          field_simp [h0.ne', (by linarith : u0 + t ≠ 0)]
          ring
        have hnn : 0 ≤ y * u3 * t * (u0 - t) / (u0 * (u0 + t)) := by
          apply div_nonneg _ (by positivity)
          exact mul_nonneg (mul_nonneg (mul_nonneg hy h3.le) ht0.le) (by linarith)
        rw [hu1_eq]; linarith
      have hmax_conv : ((u0 - t) / u0) * ((x + y) * u0 + (x + 2 * y) * u3) +
            (t / u0) * ((2 * x + y) * u0 + (x + y) * u3) ≤ horoFibMax 2 x y u0 u3 := by
        have h1w : 0 ≤ (u0 - t) / u0 := div_nonneg (by linarith) h0.le
        have h2w : 0 ≤ t / u0 := div_nonneg ht0.le h0.le
        have hsumw : (u0 - t) / u0 + t / u0 = 1 := by field_simp [h0.ne']; ring
        calc ((u0 - t) / u0) * ((x + y) * u0 + (x + 2 * y) * u3) +
              (t / u0) * ((2 * x + y) * u0 + (x + y) * u3)
            ≤ ((u0 - t) / u0) * horoFibMax 2 x y u0 u3 +
                (t / u0) * horoFibMax 2 x y u0 u3 :=
              add_le_add (mul_le_mul_of_nonneg_left hB2 h1w) (mul_le_mul_of_nonneg_left hB3 h2w)
          _ = horoFibMax 2 x y u0 u3 := by rw [← add_mul, hsumw, one_mul]
      calc x * u1 + y * u2 ≤ x * u1 + y * (u0 * (u0 + 2 * u3 + t) / (u0 + t)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hu2_frac hy)
        _ ≤ horoFibMax 2 x y u0 u3 := hconv.trans hmax_conv
  · -- `r = 2`: `x u2 + y u3 ≤ x u0 + (2 x + y) u3`
    exact (by nlinarith : x * u2 + y * u3 ≤ x * u0 + (2 * x + y) * u3).trans hB4

-- tier: T2
/-- **Sharp Weighted Horocycle Linear Bound (Hansen–Aharonov horocycle theorem)**:
for every horocycle chain `u : Fin n → ℝ` (`2 ≤ n`, `u j > 0`) obeying
`(u a * u b)⁻¹ ≤ horoStepSum u a b` for all `a < b`, every adjacent pair `(u r, u (r + 1))` and
nonnegative weights `x, y ≥ 0` satisfy
`x * u r + y * u (r + 1) ≤ horoFibMax (n - 2) x y (u 0) (u (n - 1))`. -/
theorem horocycle_linear_pair_bound :
    ∀ (n : ℕ) (hn : 2 ≤ n) (u : Fin n → ℝ),
      (∀ j, 0 < u j) →
      (∀ a b : Fin n, a < b → (u a * u b)⁻¹ ≤ horoStepSum u a.1 b.1) →
      ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → ∀ r : Fin (n - 1),
        x * u ⟨r.1, by omega⟩ + y * u ⟨r.1 + 1, by omega⟩ ≤
          horoFibMax (n - 2) x y (u ⟨0, by omega⟩) (u ⟨n - 1, by omega⟩) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn u hu_pos hdisj x y hx hy r
    -- Handle small cases `n = 2, 3, 4` directly:
    by_cases hn2 : n = 2
    · subst hn2
      have hr0 : r.1 = 0 := by omega
      rw [show (⟨r.1, by omega⟩ : Fin 2) = ⟨0, by omega⟩ from Fin.ext hr0,
        show (⟨r.1 + 1, by omega⟩ : Fin 2) = ⟨1, by omega⟩ from Fin.ext (by dsimp; omega)]
      exact le_rfl
    by_cases hn3 : n = 3
    · subst hn3
      have h02 : u ⟨1, by omega⟩ ≤ u ⟨0, by omega⟩ + u ⟨2, by omega⟩ := by
        have h := hdisj ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide)
        dsimp only at h
        rw [← horoStepSum_add u (by decide : 0 ≤ 1) (by decide : 1 ≤ 2),
          horoStepSum_single u (by decide : 0 + 1 < 3),
          horoStepSum_single u (by decide : 1 + 1 < 3)] at h
        have h0 := hu_pos ⟨0, by omega⟩
        have h1 := hu_pos ⟨1, by omega⟩
        have h2 := hu_pos ⟨2, by omega⟩
        set a0 := u ⟨0, by omega⟩
        set a1 := u ⟨1, by omega⟩
        set a2 := u ⟨2, by omega⟩
        have hm := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ a0 * a1 * a2)
        have hL : a0 * a1 * a2 * (a0 * a2)⁻¹ = a1 := by field_simp [h0.ne', h2.ne']
        have hR : a0 * a1 * a2 * ((a0 * a1)⁻¹ + (a1 * a2)⁻¹) = a2 + a0 := by
          field_simp [h0.ne', h1.ne', h2.ne']
        change a0 * a1 * a2 * (a0 * a2)⁻¹ ≤ a0 * a1 * a2 * ((a0 * a1)⁻¹ + (a1 * a2)⁻¹) at hm
        rw [hL, hR] at hm; linarith
      simp only [horoFibMax]
      rcases (by omega : r.1 = 0 ∨ r.1 = 1) with hr0 | hr1
      · refine le_trans ?_ (le_max_left _ _)
        simp only [hr0]; nlinarith
      · refine le_trans ?_ (le_max_right _ _)
        simp only [hr1]; nlinarith
    by_cases hn4 : n = 4
    · subst hn4
      exact horocycle_linear_pair_bound_n4 u hu_pos hdisj hx hy r
    have hn5 : 5 ≤ n := by omega
    set u0 := u ⟨0, by omega⟩
    set un := u ⟨n - 1, by omega⟩
    set m₀ := min u0 un
    have hm₀_pos : 0 < m₀ := lt_min (hu_pos _) (hu_pos _)
    -- Helper: splitting at an interior index `s` with `v s ≤ m₀`:
    have hsplit_min : ∀ (v : Fin n → ℝ), (∀ j, 0 < v j) →
        v ⟨0, by omega⟩ = u0 → v ⟨n - 1, by omega⟩ = un →
        (∀ a b : Fin n, a < b → (v a * v b)⁻¹ ≤ horoStepSum v a.1 b.1) →
        (∃ s : Fin n, 0 < s.1 ∧ s.1 < n - 1 ∧ v s ≤ m₀) →
        x * v ⟨r.1, by omega⟩ + y * v ⟨r.1 + 1, by omega⟩ ≤ horoFibMax (n - 2) x y u0 un := by
      intro v hv_pos hv0 hvn hv_disj ⟨s, hs0, hsn, hvs_le⟩
      by_cases hrs : r.1 + 1 ≤ s.1
      · let vL : Fin (s.1 + 1) → ℝ := fun i ↦ v ⟨i.1, by omega⟩
        have hL := ih (s.1 + 1) (by omega) (by omega) vL (fun i ↦ hv_pos _)
          (fun a b hab ↦ by
            have h := hv_disj ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ (Fin.mk_lt_mk.mpr hab)
            rwa [horoStepSum_subchain_left (by omega : s.1 + 1 ≤ n) v a.1 b.1 (by omega)])
          hx hy ⟨r.1, by omega⟩
        have hvL0 : vL ⟨0, by omega⟩ = u0 := hv0
        have hvLs : vL ⟨s.1 + 1 - 1, by omega⟩ ≤ un := by
          have : vL ⟨s.1 + 1 - 1, by omega⟩ = v s := rfl
          rw [this]; exact hvs_le.trans (min_le_right _ _)
        calc x * v ⟨r.1, by omega⟩ + y * v ⟨r.1 + 1, by omega⟩
            ≤ horoFibMax (s.1 + 1 - 2) x y (vL ⟨0, by omega⟩) (vL ⟨s.1 + 1 - 1, by omega⟩) := hL
          _ ≤ horoFibMax (s.1 + 1 - 2) x y u0 un :=
              horoFibMax_mono_uv hx hy hvL0.le hvLs
          _ ≤ horoFibMax (n - 2) x y u0 un :=
              horoFibMax_mono_k (by omega) hx hy (hu_pos _).le (hu_pos _).le
      · let vR : Fin (n - s.1) → ℝ := fun i ↦ v ⟨s.1 + i.1, by omega⟩
        have hR := ih (n - s.1) (by omega) (by omega) vR (fun i ↦ hv_pos _)
          (fun a b hab ↦ by
            have h := hv_disj ⟨s.1 + a.1, by omega⟩ ⟨s.1 + b.1, by omega⟩
              (Fin.mk_lt_mk.mpr (by omega))
            rwa [horoStepSum_subchain_right s.2 v a.1 b.1 (by omega)])
          hx hy ⟨r.1 - s.1, by omega⟩
        have hvR0 : vR ⟨0, by omega⟩ ≤ u0 := by
          have : vR ⟨0, by omega⟩ = v s := rfl
          rw [this]; exact hvs_le.trans (min_le_left _ _)
        have hvRn : vR ⟨n - s.1 - 1, by omega⟩ = un := by
          have : vR ⟨n - s.1 - 1, by omega⟩ = v ⟨n - 1, by omega⟩ := by
            dsimp [vR]; congr 1; exact Fin.ext (by dsimp; omega)
          rw [this, hvn]
        have heq1 : v ⟨r.1, by omega⟩ = vR ⟨r.1 - s.1, by omega⟩ := by
          dsimp [vR]; congr 1; exact Fin.ext (by dsimp; omega)
        have heq2 : v ⟨r.1 + 1, by omega⟩ = vR ⟨r.1 - s.1 + 1, by omega⟩ := by
          dsimp [vR]; congr 1; exact Fin.ext (by dsimp; omega)
        calc x * v ⟨r.1, by omega⟩ + y * v ⟨r.1 + 1, by omega⟩
            = x * vR ⟨r.1 - s.1, by omega⟩ + y * vR ⟨r.1 - s.1 + 1, by omega⟩ := by rw [heq1, heq2]
          _ ≤ horoFibMax (n - s.1 - 2) x y (vR ⟨0, by omega⟩) (vR ⟨n - s.1 - 1, by omega⟩) := hR
          _ ≤ horoFibMax (n - s.1 - 2) x y u0 un :=
              horoFibMax_mono_uv hx hy hvR0 hvRn.le
          _ ≤ horoFibMax (n - 2) x y u0 un :=
              horoFibMax_mono_k (by omega) hx hy (hu_pos _).le (hu_pos _).le
    -- If `u` already has an interior value `≤ m₀`, split immediately:
    by_cases hu_low : ∃ s : Fin n, 0 < s.1 ∧ s.1 < n - 1 ∧ u s ≤ m₀
    · exact hsplit_min u hu_pos rfl rfl hdisj hu_low
    push Not at hu_low
    -- Compact feasible set `K ⊂ (Fin n → ℝ)` inside the box `[m₀, M₀]^n`:
    set B_elem := (∏ m ∈ Finset.Icc 1 (n - 2), (1 + Real.sqrt (m : ℝ))) * max u0 un
    set M₀ := 1 + B_elem
    let box : Set (Fin n → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc m₀ M₀
    have hbox_comp : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
    let safeInv (z : ℝ) : ℝ := (max z m₀)⁻¹
    have hsafe_cont : Continuous safeInv :=
      (continuous_id.max continuous_const).inv₀ fun z ↦
        (hm₀_pos.trans_le (le_max_right z m₀)).ne'
    let K : Set (Fin n → ℝ) :=
      box ∩ {v | v ⟨0, by omega⟩ = u0} ∩ {v | v ⟨n - 1, by omega⟩ = un} ∩
      ⋂ (a : Fin n), ⋂ (b : Fin n), ⋂ (_ : a < b),
        {v | safeInv (v a) * safeInv (v b) ≤
          ∑ j ∈ Finset.Ico a.1 b.1,
            if h : j + 1 < n then safeInv (v ⟨j, by omega⟩) * safeInv (v ⟨j + 1, h⟩) else 0}
    have hsafe_eq : ∀ {v : Fin n → ℝ}, (∀ j, m₀ ≤ v j) → ∀ j, safeInv (v j) = (v j)⁻¹ := by
      intro v hv j; simp [safeInv, max_eq_left (hv j)]
    have hK_iff : ∀ v : Fin n → ℝ, v ∈ K ↔
        v ⟨0, by omega⟩ = u0 ∧ v ⟨n - 1, by omega⟩ = un ∧ (∀ j, m₀ ≤ v j ∧ v j ≤ M₀) ∧
        (∀ a b : Fin n, a < b → (v a * v b)⁻¹ ≤ horoStepSum v a.1 b.1) := by
      intro v
      constructor
      · rintro ⟨⟨⟨hv_box, hv0⟩, hvn⟩, hI⟩
        have hbounds : ∀ j, m₀ ≤ v j ∧ v j ≤ M₀ := fun j ↦ hv_box j (Set.mem_univ j)
        refine ⟨hv0, hvn, hbounds, fun a b hab ↦ ?_⟩
        have h := Set.mem_iInter.mp (Set.mem_iInter.mp (Set.mem_iInter.mp hI a) b) hab
        change safeInv (v a) * safeInv (v b) ≤ _ at h
        rw [hsafe_eq (fun j ↦ (hbounds j).1) a, hsafe_eq (fun j ↦ (hbounds j).1) b,
          ← mul_inv] at h
        refine h.trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
        split_ifs with hj
        · rw [hsafe_eq (fun i ↦ (hbounds i).1), hsafe_eq (fun i ↦ (hbounds i).1), ← mul_inv]
        · rfl
      · rintro ⟨hv0, hvn, hbounds, hv_disj⟩
        refine ⟨⟨⟨fun j _ ↦ hbounds j, hv0⟩, hvn⟩, ?_⟩
        rw [Set.mem_iInter]; intro a; rw [Set.mem_iInter]; intro b; rw [Set.mem_iInter]; intro hab
        change safeInv (v a) * safeInv (v b) ≤ _
        rw [hsafe_eq (fun j ↦ (hbounds j).1) a, hsafe_eq (fun j ↦ (hbounds j).1) b, ← mul_inv]
        refine (hv_disj a b hab).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
        split_ifs with hj
        · rw [hsafe_eq (fun i ↦ (hbounds i).1), hsafe_eq (fun i ↦ (hbounds i).1), ← mul_inv]
        · rfl
    have hK_closed : IsClosed K := by
      refine ((hbox_comp.isClosed.inter (isClosed_eq (continuous_apply _) continuous_const)).inter
        (isClosed_eq (continuous_apply _) continuous_const)).inter ?_
      refine isClosed_iInter fun a ↦ isClosed_iInter fun b ↦ isClosed_iInter fun _ ↦ ?_
      refine isClosed_le ((hsafe_cont.comp (continuous_apply a)).mul
        (hsafe_cont.comp (continuous_apply b))) ?_
      refine Finset.induction_on (Finset.Ico a.1 b.1) (by simpa using continuous_const)
        fun j s hjs ihs ↦ ?_
      have hterm : Continuous fun v : Fin n → ℝ ↦
          if h : j + 1 < n then safeInv (v ⟨j, by omega⟩) * safeInv (v ⟨j + 1, h⟩) else 0 := by
        split_ifs with hj
        · exact (hsafe_cont.comp (continuous_apply _)).mul (hsafe_cont.comp (continuous_apply _))
        · exact continuous_const
      exact (hterm.add ihs).congr fun v ↦ by rw [Pi.add_apply, Finset.sum_insert hjs]
    have hK_comp : IsCompact K := hbox_comp.of_isClosed_subset hK_closed
      (fun _ hv ↦ hv.1.1.1)
    have hu_K : u ∈ K := by
      rw [hK_iff]
      refine ⟨rfl, rfl, fun j ↦ ⟨?_, ?_⟩, hdisj⟩
      · by_cases h0 : j.1 = 0
        · rw [show j = ⟨0, by omega⟩ from Fin.ext h0]; exact min_le_left _ _
        · by_cases hl : j.1 = n - 1
          · rw [show j = ⟨n - 1, by omega⟩ from Fin.ext hl]; exact min_le_right _ _
          · exact (hu_low j (by omega) (by omega)).le
      · have hub := horocycle_chain_elementary_ub n hn u hu_pos hdisj j
        linarith
    let Φ : (Fin n → ℝ) → ℝ := fun v ↦ x * v ⟨r.1, by omega⟩ + y * v ⟨r.1 + 1, by omega⟩
    have hΦ_cont : Continuous Φ :=
      (continuous_const.mul (continuous_apply _)).add (continuous_const.mul (continuous_apply _))
    obtain ⟨v, hvK, hv_max⟩ := hK_comp.exists_isMaxOn ⟨u, hu_K⟩ hΦ_cont.continuousOn
    obtain ⟨hv0, hvn, hv_bounds, hv_disj⟩ := (hK_iff v).mp hvK
    have hv_pos : ∀ j, 0 < v j := fun j ↦ hm₀_pos.trans_le (hv_bounds j).1
    have hΦ_u_le : Φ u ≤ Φ v := hv_max hu_K
    refine hΦ_u_le.trans ?_
    -- Case A: some interior `v s = m₀` → split at `s`:
    by_cases hv_low : ∃ s : Fin n, 0 < s.1 ∧ s.1 < n - 1 ∧ v s ≤ m₀
    · exact hsplit_min v hv_pos hv0 hvn hv_disj hv_low
    push Not at hv_low
    -- Case B: some proper non-adjacent pair `(a, b)` is tight → shortcut via `horoFibMax_comp`:
    by_cases hv_tight : ∃ a b : Fin n, a.1 + 2 ≤ b.1 ∧ ¬ (a.1 = 0 ∧ b.1 = n - 1) ∧
        (v a * v b)⁻¹ = horoStepSum v a.1 b.1
    · obtain ⟨a, b, hab2, hproper, htight⟩ := hv_tight
      set d := b.1 - a.1 - 1
      have hd_pos : 0 < d := by dsimp [d]; omega
      set n₁ := n - d
      have hn₁_eq : n₁ + d = n := by dsimp [n₁, d]; omega
      have ha_lt_n₁ : a.1 + 1 < n₁ := by dsimp [n₁, d]; omega
      have hn₁_ge2 : 2 ≤ n₁ := by dsimp [n₁, d]; omega
      have hn₁_lt : n₁ < n := by dsimp [n₁, d]; omega
      let idxO (i : Fin n₁) : Fin n :=
        if h : i.1 ≤ a.1 then ⟨i.1, by omega⟩ else ⟨i.1 + d, by omega⟩
      let vO : Fin n₁ → ℝ := fun i ↦ v (idxO i)
      have hvO_step : ∀ p q : Fin n₁, p < q →
          horoStepSum vO p.1 q.1 =
            if hq : q.1 ≤ a.1 then horoStepSum v p.1 q.1
            else if hp : a.1 + 1 ≤ p.1 then horoStepSum v (p.1 + d) (q.1 + d)
            else horoStepSum v p.1 a.1 + (v a * v b)⁻¹ + horoStepSum v b.1 (q.1 + d) := by
        intro p q hpq
        have hstep1 : ∀ (j : ℕ) (hj : j + 1 < n₁),
            (vO ⟨j, by omega⟩ * vO ⟨j + 1, hj⟩)⁻¹ =
              if j < a.1 then (v ⟨j, by omega⟩ * v ⟨j + 1, by omega⟩)⁻¹
              else if j = a.1 then (v a * v b)⁻¹
              else (v ⟨j + d, by omega⟩ * v ⟨j + d + 1, by omega⟩)⁻¹ := by
          intro j hj
          by_cases hlt : j < a.1
          · simp only [hlt, ↓reduceIte, vO, idxO, (by omega : j ≤ a.1), (by omega : j + 1 ≤ a.1),
              ↓reduceDIte]
          · by_cases heq : j = a.1
            · subst heq
              have h1 : vO ⟨a.1, by omega⟩ = v a := by
                dsimp only [vO, idxO]; rw [dite_eq_left_of_eq_true (eq_true le_rfl)]
              have h2 : vO ⟨a.1 + 1, hj⟩ = v b := by
                dsimp only [vO, idxO]
                rw [dite_eq_right_of_eq_false (eq_false (by omega))]
                congr 1; exact Fin.ext (by dsimp [d]; omega)
              simp only [lt_irrefl, ↓reduceIte, h1, h2]
            · have h1 : ¬ (j ≤ a.1) := by omega
              have h2 : ¬ (j + 1 ≤ a.1) := by omega
              simp only [hlt, heq, ↓reduceIte, vO, idxO, h1, h2, ↓reduceDIte]
              congr 2
              congr 1; exact Fin.ext (by dsimp; omega)
        split_ifs with hq hp
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjb := (Finset.mem_Ico.mp hj).2
          simp only [(by omega : j + 1 < n₁), (by omega : j + 1 < n), ↓reduceDIte]
          rw [hstep1 j (by omega), ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim)]
        · unfold horoStepSum
          rw [← Finset.sum_Ico_add' _ p.1 q.1 d]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          obtain ⟨hjp, hjq⟩ := Finset.mem_Ico.mp hj
          simp only [(by omega : j + 1 < n₁), (by omega : j + d + 1 < n), ↓reduceDIte]
          rw [hstep1 j (by omega),
            ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
        · rw [← horoStepSum_add vO (by omega : p.1 ≤ a.1) (by omega : a.1 ≤ q.1),
            ← horoStepSum_add vO (by omega : a.1 ≤ a.1 + 1) (by omega : a.1 + 1 ≤ q.1),
            ← add_assoc]
          have hL : horoStepSum vO p.1 a.1 = horoStepSum v p.1 a.1 := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hja := (Finset.mem_Ico.mp hj).2
            simp only [(by omega : j + 1 < n₁), (by omega : j + 1 < n), ↓reduceDIte]
            rw [hstep1 j (by omega), ite_eq_left_iff.mpr (fun h ↦ (h hja).elim)]
          have hM : horoStepSum vO a.1 (a.1 + 1) = (v a * v b)⁻¹ := by
            rw [horoStepSum_single vO (by omega), hstep1 a.1 (by omega),
              ite_eq_right_iff.mpr (fun h ↦ (lt_irrefl _ h).elim),
              ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
          have hR : horoStepSum vO (a.1 + 1) q.1 = horoStepSum v b.1 (q.1 + d) := by
            unfold horoStepSum
            rw [show b.1 = (a.1 + 1) + d by dsimp [d]; omega, ← Finset.sum_Ico_add']
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            obtain ⟨hj1, hjq⟩ := Finset.mem_Ico.mp hj
            simp only [(by omega : j + 1 < n₁), (by omega : j + d + 1 < n), ↓reduceDIte]
            rw [hstep1 j (by omega),
              ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_right_iff.mpr (fun h ↦ by omega)]
          rw [hL, hM, hR]
      have hvO_disj : ∀ p q : Fin n₁, p < q → (vO p * vO q)⁻¹ ≤ horoStepSum vO p.1 q.1 := by
        intro p q hpq
        rw [hvO_step p q hpq]
        have hlt_idx : idxO p < idxO q := by
          dsimp [idxO]; split_ifs <;> exact Fin.mk_lt_mk.mpr (by omega)
        have h := hv_disj (idxO p) (idxO q) hlt_idx
        dsimp only [vO]
        split_ifs with hq hp
        · have hp' : idxO p = ⟨p.1, by omega⟩ := by
            dsimp only [idxO]; rw [dite_eq_left_of_eq_true (eq_true (by omega))]
          have hq' : idxO q = ⟨q.1, by omega⟩ := by
            dsimp only [idxO]; rw [dite_eq_left_of_eq_true (eq_true hq)]
          rw [hp', hq'] at h ⊢; exact h
        · have hp' : idxO p = ⟨p.1 + d, by omega⟩ := by
            dsimp only [idxO]; rw [dite_eq_right_of_eq_false (eq_false (by omega))]
          have hq' : idxO q = ⟨q.1 + d, by omega⟩ := by
            dsimp only [idxO]; rw [dite_eq_right_of_eq_false (eq_false (by omega))]
          rw [hp', hq'] at h ⊢; exact h
        · have hp' : idxO p = ⟨p.1, by omega⟩ := by
            dsimp only [idxO]; rw [dite_eq_left_of_eq_true (eq_true (by omega))]
          have hq' : idxO q = ⟨q.1 + d, by omega⟩ := by
            dsimp only [idxO]; rw [dite_eq_right_of_eq_false (eq_false (by omega))]
          rw [hp', hq'] at h ⊢
          have hsp : horoStepSum v p.1 (q.1 + d) =
              horoStepSum v p.1 a.1 + horoStepSum v a.1 b.1 + horoStepSum v b.1 (q.1 + d) := by
            rw [horoStepSum_add v (by omega : p.1 ≤ a.1) (by omega : a.1 ≤ b.1),
              horoStepSum_add v (by omega : p.1 ≤ b.1) (by omega : b.1 ≤ q.1 + d)]
          rw [hsp, ← htight] at h
          exact h
      have hvO0 : vO ⟨0, by omega⟩ = u0 := by
        dsimp only [vO, idxO]; rw [dite_eq_left_of_eq_true (eq_true (Nat.zero_le a.1))]; exact hv0
      have hvOn : vO ⟨n₁ - 1, by omega⟩ = un := by
        dsimp only [vO, idxO]
        have hnot : ¬ (n₁ - 1 ≤ a.1) := by dsimp [n₁, d]; omega
        rw [dite_eq_right_of_eq_false (eq_false hnot)]
        have : (⟨n₁ - 1 + d, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
          Fin.ext (by dsimp [n₁, d]; omega)
        rw [this, hvn]
      by_cases hr_left : r.1 + 1 ≤ a.1
      · have hO := ih n₁ hn₁_lt hn₁_ge2 vO (fun i ↦ hv_pos _) hvO_disj hx hy ⟨r.1, by omega⟩
        have h1 : vO ⟨r.1, by omega⟩ = v ⟨r.1, by omega⟩ := by
          dsimp only [vO, idxO]; rw [dite_eq_left_of_eq_true (eq_true (by omega))]
        have h2 : vO ⟨r.1 + 1, by omega⟩ = v ⟨r.1 + 1, by omega⟩ := by
          dsimp only [vO, idxO]; rw [dite_eq_left_of_eq_true (eq_true hr_left)]
        rw [h1, h2, hvO0, hvOn] at hO
        exact hO.trans (horoFibMax_mono_k (by omega) hx hy (hu_pos _).le (hu_pos _).le)
      · by_cases hr_right : b.1 ≤ r.1
        · have hO := ih n₁ hn₁_lt hn₁_ge2 vO (fun i ↦ hv_pos _) hvO_disj hx hy
            ⟨r.1 - d, by dsimp [n₁, d]; omega⟩
          have h1 : vO ⟨r.1 - d, by dsimp [n₁, d]; omega⟩ = v ⟨r.1, by omega⟩ := by
            dsimp only [vO, idxO]
            rw [dite_eq_right_of_eq_false (eq_false (by dsimp [d]; omega))]
            congr 1; exact Fin.ext (by dsimp [d]; omega)
          have h2 : vO ⟨r.1 - d + 1, by dsimp [n₁, d]; omega⟩ = v ⟨r.1 + 1, by omega⟩ := by
            dsimp only [vO, idxO]
            rw [dite_eq_right_of_eq_false (eq_false (by dsimp [d]; omega))]
            congr 1; exact Fin.ext (by dsimp [d]; omega)
          rw [h1, h2, hvO0, hvOn] at hO
          exact hO.trans (horoFibMax_mono_k (by omega) hx hy (hu_pos _).le (hu_pos _).le)
        · -- `(r, r + 1)` lies inside the inner chain `[a, b]` of length `n₂ := b - a + 1`:
          set n₂ := b.1 - a.1 + 1
          have hn₂_ge2 : 2 ≤ n₂ := by dsimp [n₂]; omega
          have hn₂_lt : n₂ < n := by dsimp [n₂]; omega
          let vI : Fin n₂ → ℝ := fun i ↦ v ⟨a.1 + i.1, by omega⟩
          have hvI_disj : ∀ p q : Fin n₂, p < q → (vI p * vI q)⁻¹ ≤ horoStepSum vI p.1 q.1 := by
            intro p q hpq
            have h := hv_disj ⟨a.1 + p.1, by omega⟩ ⟨a.1 + q.1, by omega⟩
              (Fin.mk_lt_mk.mpr (by omega))
            have hsum : horoStepSum vI p.1 q.1 = horoStepSum v (a.1 + p.1) (a.1 + q.1) := by
              unfold horoStepSum
              rw [add_comm a.1 p.1, add_comm a.1 q.1, ← Finset.sum_Ico_add']
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hjq := (Finset.mem_Ico.mp hj).2
              simp only [(by omega : j + 1 < n₂), (by omega : j + a.1 + 1 < n), ↓reduceDIte]
              congr 2
              · dsimp only [vI]; congr 1; exact Fin.ext (Nat.add_comm a.1 j)
              · dsimp only [vI]; congr 1; exact Fin.ext (by dsimp; omega)
            rw [hsum]; exact h
          have hI := ih n₂ hn₂_lt hn₂_ge2 vI (fun i ↦ hv_pos _) hvI_disj hx hy
            ⟨r.1 - a.1, by dsimp [n₂]; omega⟩
          have heq1 : vI ⟨r.1 - a.1, by dsimp [n₂]; omega⟩ = v ⟨r.1, by omega⟩ := by
            dsimp [vI]; congr 1; exact Fin.ext (by dsimp; omega)
          have heq2 : vI ⟨r.1 - a.1 + 1, by dsimp [n₂]; omega⟩ = v ⟨r.1 + 1, by omega⟩ := by
            dsimp [vI]; congr 1; exact Fin.ext (by dsimp; omega)
          have hvI0 : vI ⟨0, by omega⟩ = v a := rfl
          have hvIn : vI ⟨n₂ - 1, by omega⟩ = v b := by
            dsimp [vI]; congr 1; exact Fin.ext (by dsimp [n₂]; omega)
          rw [heq1, heq2, hvI0, hvIn] at hI
          have hO_pair : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q →
              p * v a + q * v b ≤ horoFibMax (n₁ - 2) p q u0 un := by
            intro p q hp hq
            have hO := ih n₁ hn₁_lt hn₁_ge2 vO (fun i ↦ hv_pos _) hvO_disj hp hq
              ⟨a.1, by dsimp [n₁, d]; omega⟩
            have ha' : vO ⟨a.1, by dsimp [n₁, d]; omega⟩ = v a := by
              dsimp only [vO, idxO]; rw [dite_eq_left_of_eq_true (eq_true le_rfl)]
            have hb' : vO ⟨a.1 + 1, by dsimp [n₁, d]; omega⟩ = v b := by
              dsimp only [vO, idxO]; rw [dite_eq_right_of_eq_false (eq_false (by omega))]
              congr 1; exact Fin.ext (by dsimp [d]; omega)
            rwa [ha', hb', hvO0, hvOn] at hO
          have hcomp := horoFibMax_comp (k₁ := n₁ - 2) (k₂ := n₂ - 2) hO_pair x y hx hy
          have hk_sum : (n₂ - 2) + (n₁ - 2) = n - 2 := by dsimp [n₁, n₂, d]; omega
          rw [hk_sum] at hcomp
          exact hI.trans hcomp
    -- Case C: all interior `v j > m₀`, all `v j < M₀`, and all proper pairs strict → perturb!
    push Not at hv_tight
    have hr_lt_n1 : r.1 < n - 1 := r.2
    -- Handle boundary constant cases first:
    by_cases hconst : (x = 0 ∧ y = 0) ∨ (r.1 = 0 ∧ y = 0) ∨ (r.1 = n - 2 ∧ x = 0)
    · have hbase : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a * u0 + b * un ≤ horoFibMax (n - 2) a b u0 un :=
        fun a b ha hb ↦ by
          simpa [horoFibMax] using
            horoFibMax_mono_k (Nat.zero_le (n - 2)) ha hb (hu_pos _).le (hu_pos _).le
      rcases hconst with ⟨rfl, rfl⟩ | ⟨hr0, rfl⟩ | ⟨hrn, rfl⟩
      · simpa [Φ] using hbase 0 0 le_rfl le_rfl
      · have : Φ v = x * u0 + 0 * un := by
          dsimp [Φ]; simp only [hr0, zero_mul, add_zero, hv0]
        rw [this]; exact hbase x 0 hx le_rfl
      · have : Φ v = 0 * u0 + y * un := by
          dsimp [Φ]; simp only [zero_mul, zero_add]
          have : (⟨r.1 + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [this, hvn]
        rw [this]; exact hbase 0 y le_rfl hy
    -- Otherwise some interior `t ∈ {r, r + 1}` has positive weight `w_t > 0` in `Φ`:
    exfalso
    have hex_t : ∃ t : Fin n, 0 < t.1 ∧ t.1 < n - 1 ∧
        (t.1 = r.1 ∧ 0 < x ∨ t.1 = r.1 + 1 ∧ 0 < y) := by
      by_cases h1 : 0 < r.1 ∧ 0 < x
      · exact ⟨⟨r.1, by omega⟩, h1.1, by dsimp; omega, Or.inl ⟨rfl, h1.2⟩⟩
      · refine ⟨⟨r.1 + 1, by omega⟩, Nat.succ_pos r.1, ?_, Or.inr ⟨rfl, ?_⟩⟩
        · by_contra hge
          dsimp only at hge
          have hr_eq : r.1 = n - 2 := by omega
          have hx0 : x = 0 := by
            rcases hx.eq_or_lt with h | h
            · exact h.symm
            · exfalso; exact h1 ⟨by omega, h⟩
          exact hconst (Or.inr (Or.inr ⟨hr_eq, hx0⟩))
        · rcases hy.eq_or_lt with h | h
          · exfalso
            by_cases hr0 : r.1 = 0
            · exact hconst (Or.inr (Or.inl ⟨hr0, h.symm⟩))
            · have hx0 : x = 0 := by
                rcases hx.eq_or_lt with hx' | hx'
                · exact hx'.symm
                · exfalso; exact h1 ⟨by omega, hx'⟩
              exact hconst (Or.inl ⟨hx0, h.symm⟩)
          · exact h
    obtain ⟨t, ht0, htn, ht_wt⟩ := hex_t
    -- Pick an interior index `s ∉ {r, r + 1}` (possible since `n ≥ 5`):
    have hex_s : ∃ s : Fin n, 0 < s.1 ∧ s.1 < n - 1 ∧ s.1 ≠ r.1 ∧ s.1 ≠ r.1 + 1 := by
      by_cases h1 : r.1 ≠ 1 ∧ r.1 + 1 ≠ 1
      · exact ⟨⟨1, by omega⟩, by dsimp; omega, by dsimp; omega, h1.1.symm, h1.2.symm⟩
      · exact ⟨⟨n - 2, by omega⟩, by dsimp; omega, by dsimp; omega,
          by dsimp; omega, by dsimp; omega⟩
    obtain ⟨s, hs0, hsn, hsr, hsr1⟩ := hex_s
    have hst : s ≠ t := fun h ↦ by
      rcases ht_wt with ⟨htr, _⟩ | ⟨htr, _⟩
      · exact hsr (by rw [← htr, h])
      · exact hsr1 (by rw [← htr, h])
    -- Define perturbation `v_ε` decreasing `v s` by `ε` and increasing `v t` by `c * ε`:
    let A (i : Fin n) (hi0 : 0 < i.1) (hin : i.1 < n - 1) : ℝ :=
      (v i ^ 2)⁻¹ * ((v ⟨i.1 - 1, by omega⟩)⁻¹ + (v ⟨i.1 + 1, by omega⟩)⁻¹)
    have hAs_pos : 0 < A s hs0 hsn := by
      dsimp [A]; exact mul_pos (inv_pos.mpr (sq_pos_of_pos (hv_pos s)))
        (add_pos (inv_pos.mpr (hv_pos _)) (inv_pos.mpr (hv_pos _)))
    have hAt_pos : 0 < A t ht0 htn := by
      dsimp [A]; exact mul_pos (inv_pos.mpr (sq_pos_of_pos (hv_pos t)))
        (add_pos (inv_pos.mpr (hv_pos _)) (inv_pos.mpr (hv_pos _)))
    set c := A s hs0 hsn / (2 * A t ht0 htn)
    have hc_pos : 0 < c := div_pos hAs_pos (by positivity)
    let dir (j : Fin n) : ℝ := if j = s then -1 else if j = t then c else 0
    let vEps (ε : ℝ) (j : Fin n) : ℝ := v j + ε * dir j
    have hvEps_deriv : ∀ j : Fin n, HasDerivAt (fun ε ↦ vEps ε j) (dir j) 0 := fun j ↦ by
      have h := (hasDerivAt_id (0 : ℝ)).mul_const (dir j)
      simpa [vEps] using h.const_add (v j)
    -- Derivative of `S(ε) := horoStepSum (vEps ε) 0 (n - 1)` at `ε = 0` equals `A s / 2 > 0`:
    let S (ε : ℝ) : ℝ := horoStepSum (vEps ε) 0 (n - 1)
    have hS_deriv : HasDerivAt S (A s hs0 hsn / 2) 0 := by
      have hterm : ∀ j ∈ Finset.Ico 0 (n - 1),
          HasDerivAt (fun ε ↦ if h : j + 1 < n then
              (vEps ε ⟨j, by omega⟩ * vEps ε ⟨j + 1, h⟩)⁻¹ else 0)
            (if h : j + 1 < n then
              -(dir ⟨j, by omega⟩ * (v ⟨j, by omega⟩ ^ 2 * v ⟨j + 1, h⟩)⁻¹ +
                dir ⟨j + 1, h⟩ * (v ⟨j, by omega⟩ * v ⟨j + 1, h⟩ ^ 2)⁻¹) else 0) 0 := by
        intro j hj
        have hlt : j + 1 < n := by have := (Finset.mem_Ico.mp hj).2; omega
        simp only [hlt, ↓reduceDIte]
        have hmul := (hvEps_deriv ⟨j, by omega⟩).mul (hvEps_deriv ⟨j + 1, hlt⟩)
        have h0_ne : vEps 0 ⟨j, by omega⟩ * vEps 0 ⟨j + 1, hlt⟩ ≠ 0 := by
          simp only [vEps, zero_mul, add_zero]
          exact (mul_pos (hv_pos _) (hv_pos _)).ne'
        have hinv : HasDerivAt (fun ε ↦ (vEps ε ⟨j, by omega⟩ * vEps ε ⟨j + 1, hlt⟩)⁻¹)
            (-(dir ⟨j, by omega⟩ * vEps 0 ⟨j + 1, hlt⟩ +
                vEps 0 ⟨j, by omega⟩ * dir ⟨j + 1, hlt⟩) /
              (vEps 0 ⟨j, by omega⟩ * vEps 0 ⟨j + 1, hlt⟩) ^ 2) 0 := hmul.inv h0_ne
        have h1ne : v ⟨j, by omega⟩ ≠ 0 := (hv_pos _).ne'
        have h2ne : v ⟨j + 1, hlt⟩ ≠ 0 := (hv_pos _).ne'
        have hderiv_eq :
            -(dir ⟨j, by omega⟩ * vEps 0 ⟨j + 1, hlt⟩ +
                vEps 0 ⟨j, by omega⟩ * dir ⟨j + 1, hlt⟩) /
              (vEps 0 ⟨j, by omega⟩ * vEps 0 ⟨j + 1, hlt⟩) ^ 2 =
            -(dir ⟨j, by omega⟩ * (v ⟨j, by omega⟩ ^ 2 * v ⟨j + 1, hlt⟩)⁻¹ +
                dir ⟨j + 1, hlt⟩ * (v ⟨j, by omega⟩ * v ⟨j + 1, hlt⟩ ^ 2)⁻¹) := by
          simp only [vEps, zero_mul, add_zero]
          field_simp [h1ne, h2ne]
        rwa [hderiv_eq] at hinv
      have hsum := HasDerivAt.fun_sum hterm
      -- Evaluate the sum of derivatives as `A s - c * A t = A s / 2`:
      have hval : (∑ j ∈ Finset.Ico 0 (n - 1),
          if h : j + 1 < n then
            -(dir ⟨j, by omega⟩ * (v ⟨j, by omega⟩ ^ 2 * v ⟨j + 1, h⟩)⁻¹ +
              dir ⟨j + 1, h⟩ * (v ⟨j, by omega⟩ * v ⟨j + 1, h⟩ ^ 2)⁻¹) else 0) =
          A s hs0 hsn / 2 := by
        have hsplit_sum :
            (∑ j ∈ Finset.Ico 0 (n - 1),
              if h : j + 1 < n then
                -(dir ⟨j, by omega⟩ * (v ⟨j, by omega⟩ ^ 2 * v ⟨j + 1, h⟩)⁻¹ +
                  dir ⟨j + 1, h⟩ * (v ⟨j, by omega⟩ * v ⟨j + 1, h⟩ ^ 2)⁻¹) else 0) =
            (∑ j ∈ Finset.Ico 0 (n - 1),
              if h : j + 1 < n then -(dir ⟨j, by omega⟩ * (v ⟨j, by omega⟩ ^ 2 * v ⟨j + 1, h⟩)⁻¹)
              else 0) +
            (∑ j ∈ Finset.Ico 0 (n - 1),
              if h : j + 1 < n then -(dir ⟨j + 1, h⟩ * (v ⟨j, by omega⟩ * v ⟨j + 1, h⟩ ^ 2)⁻¹)
              else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hlt : j + 1 < n := by have := (Finset.mem_Ico.mp hj).2; omega
          simp only [hlt, ↓reduceDIte]; ring
        rw [hsplit_sum]
        have hsum_two : ∀ (F : ℕ → ℝ) (i₁ i₂ : ℕ), i₁ ∈ Finset.Ico 0 (n - 1) →
            i₂ ∈ Finset.Ico 0 (n - 1) → i₁ ≠ i₂ →
            (∀ j ∈ Finset.Ico 0 (n - 1), j ≠ i₁ → j ≠ i₂ → F j = 0) →
            ∑ j ∈ Finset.Ico 0 (n - 1), F j = F i₁ + F i₂ := by
          intro F i₁ i₂ hi₁ hi₂ hne hzero
          rw [← Finset.add_sum_erase _ _ hi₁]
          have hi₂' : i₂ ∈ (Finset.Ico 0 (n - 1)).erase i₁ := Finset.mem_erase.mpr ⟨hne.symm, hi₂⟩
          rw [← Finset.add_sum_erase _ _ hi₂']
          have h0 : ∑ j ∈ ((Finset.Ico 0 (n - 1)).erase i₁).erase i₂, F j = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              obtain ⟨hj2, hj'⟩ := Finset.mem_erase.mp hj
              obtain ⟨hj1, hjm⟩ := Finset.mem_erase.mp hj'
              exact hzero j hjm hj1 hj2
          rw [h0, add_zero]
        have h1 : (∑ j ∈ Finset.Ico 0 (n - 1),
            if h : j + 1 < n then -(dir ⟨j, by omega⟩ * (v ⟨j, by omega⟩ ^ 2 * v ⟨j + 1, h⟩)⁻¹)
            else 0) =
            (v s ^ 2 * v ⟨s.1 + 1, by omega⟩)⁻¹ - c * (v t ^ 2 * v ⟨t.1 + 1, by omega⟩)⁻¹ := by
          rw [hsum_two _ s.1 t.1 (Finset.mem_Ico.mpr ⟨by omega, hsn⟩)
            (Finset.mem_Ico.mpr ⟨by omega, htn⟩) (fun h ↦ hst (Fin.ext h)) (fun j hj hjs hjt ↦ ?_)]
          · simp only [(by omega : s.1 + 1 < n), (by omega : t.1 + 1 < n), ↓reduceDIte, dir,
              show (⟨s.1, by omega⟩ : Fin n) = s from Fin.eta s _,
              show (⟨t.1, by omega⟩ : Fin n) = t from Fin.eta t _,
              hst.symm, ↓reduceIte]
            ring
          · have hlt : j + 1 < n := by have := (Finset.mem_Ico.mp hj).2; omega
            have hne_s : (⟨j, by omega⟩ : Fin n) ≠ s := fun h ↦ hjs (congrArg Fin.val h)
            have hne_t : (⟨j, by omega⟩ : Fin n) ≠ t := fun h ↦ hjt (congrArg Fin.val h)
            simp only [hlt, ↓reduceDIte, dir, hne_s, hne_t, ↓reduceIte, zero_mul, neg_zero]
        have h2 : (∑ j ∈ Finset.Ico 0 (n - 1),
            if h : j + 1 < n then -(dir ⟨j + 1, h⟩ * (v ⟨j, by omega⟩ * v ⟨j + 1, h⟩ ^ 2)⁻¹)
            else 0) =
            (v ⟨s.1 - 1, by omega⟩ * v s ^ 2)⁻¹ - c * (v ⟨t.1 - 1, by omega⟩ * v t ^ 2)⁻¹ := by
          rw [hsum_two _ (s.1 - 1) (t.1 - 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
            (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (fun h ↦ hst (Fin.ext (by omega)))
            (fun j hj hjs hjt ↦ ?_)]
          · simp only [(by omega : s.1 - 1 + 1 < n), (by omega : t.1 - 1 + 1 < n), ↓reduceDIte,
              dir, show (⟨s.1 - 1 + 1, by omega⟩ : Fin n) = s from Fin.ext (by dsimp; omega),
              show (⟨t.1 - 1 + 1, by omega⟩ : Fin n) = t from Fin.ext (by dsimp; omega),
              hst.symm, ↓reduceIte]
            ring
          · have hlt : j + 1 < n := by have := (Finset.mem_Ico.mp hj).2; omega
            have hne_s : (⟨j + 1, hlt⟩ : Fin n) ≠ s := fun h ↦
              hjs (by have := congrArg Fin.val h; dsimp at this; omega)
            have hne_t : (⟨j + 1, hlt⟩ : Fin n) ≠ t := fun h ↦
              hjt (by have := congrArg Fin.val h; dsimp at this; omega)
            simp only [hlt, ↓reduceDIte, dir, hne_s, hne_t, ↓reduceIte, zero_mul, neg_zero]
        rw [h1, h2]
        have hAs_eq : A s hs0 hsn =
            (v s ^ 2 * v ⟨s.1 + 1, by omega⟩)⁻¹ + (v ⟨s.1 - 1, by omega⟩ * v s ^ 2)⁻¹ := by
          dsimp [A]; field_simp [(hv_pos s).ne', (hv_pos _).ne']; ring
        have hAt_eq : A t ht0 htn =
            (v t ^ 2 * v ⟨t.1 + 1, by omega⟩)⁻¹ + (v ⟨t.1 - 1, by omega⟩ * v t ^ 2)⁻¹ := by
          dsimp [A]; field_simp [(hv_pos t).ne', (hv_pos _).ne']; ring
        have hc_mul : c * A t ht0 htn = A s hs0 hsn / 2 := by
          dsimp [c]; field_simp [hAt_pos.ne']
        rw [hAs_eq, hAt_eq] at hc_mul
        linarith
      rwa [hval] at hsum
    -- Extract `δ₁ > 0` where `S ε > S 0` for all `ε ∈ (0, δ₁)`:
    have hS_inc : ∃ δ₁ > 0, ∀ ε ∈ Set.Ioo 0 δ₁, S 0 < S ε := by
      have htend := hS_deriv.tendsto_slope_zero_right
      have hev := htend.eventually (lt_mem_nhds (half_pos hAs_pos))
      rw [nhdsWithin, Filter.eventually_inf_principal, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ₁, hδ₁, hmem⟩ := hev
      refine ⟨δ₁, hδ₁, fun ε hε ↦ ?_⟩
      have hpos : 0 < ε⁻¹ * (S ε - S 0) := by
        have h := hmem (by rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; exact hε.2) hε.1
        simpa [smul_eq_mul] using h
      have : 0 < S ε - S 0 := pos_of_mul_pos_right hpos (inv_pos.mpr hε.1).le
      linarith
    obtain ⟨δ₁, hδ₁, hS_gt⟩ := hS_inc
    -- Strict upper bound `v j < M₀` by `horocycle_chain_elementary_ub`:
    have hv_lt_M0 : ∀ j : Fin n, v j < M₀ := fun j ↦ by
      have hub := horocycle_chain_elementary_ub n hn v hv_pos hv_disj j
      rw [hv0, hvn] at hub; dsimp [M₀, B_elem]; linarith
    -- Continuity of proper non-adjacent gaps gives a positive `ε` where `vEps ε ∈ K`:
    have hv_strict_pair : ∀ a b : Fin n, a.1 + 2 ≤ b.1 → ¬ (a.1 = 0 ∧ b.1 = n - 1) →
        (v a * v b)⁻¹ < horoStepSum v a.1 b.1 := fun a b hab2 hprop ↦
      lt_of_le_of_ne (hv_disj a b (Fin.mk_lt_mk.mpr (by omega)))
        (hv_tight a b hab2 (fun h0 h1 ↦ hprop ⟨h0, h1⟩))
    have hcont_vEps : Continuous vEps := continuous_pi fun j ↦
      continuous_const.add (continuous_id.mul continuous_const)
    have hopen_box : ∀ᶠ ε in 𝓝 (0 : ℝ),
        (∀ j : Fin n, m₀ ≤ vEps ε j ∧ vEps ε j ≤ M₀) ∧
        (∀ a b : Fin n, a.1 + 2 ≤ b.1 → ¬ (a.1 = 0 ∧ b.1 = n - 1) →
          (vEps ε a * vEps ε b)⁻¹ ≤ horoStepSum (vEps ε) a.1 b.1) := by
      have h1 : ∀ j : Fin n, ∀ᶠ ε in 𝓝 (0 : ℝ), m₀ ≤ vEps ε j ∧ vEps ε j ≤ M₀ := by
        intro j
        by_cases hj0 : j.1 = 0
        · refine Filter.Eventually.of_forall fun ε ↦ ?_
          have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
          have hne_s : j ≠ s := fun h ↦ by rw [h] at hj0; omega
          have hne_t : j ≠ t := fun h ↦ by rw [h] at hj0; omega
          simp only [vEps, dir, hne_s, hne_t, ↓reduceIte, mul_zero, add_zero]
          exact hv_bounds j
        · by_cases hjn : j.1 = n - 1
          · refine Filter.Eventually.of_forall fun ε ↦ ?_
            have hne_s : j ≠ s := fun h ↦ by rw [h] at hjn; omega
            have hne_t : j ≠ t := fun h ↦ by rw [h] at hjn; omega
            simp only [vEps, dir, hne_s, hne_t, ↓reduceIte, mul_zero, add_zero]
            exact hv_bounds j
          · have hgt : m₀ < vEps 0 j := by
              simp only [vEps, zero_mul, add_zero]; exact hv_low j (by omega) (by omega)
            have hlt : vEps 0 j < M₀ := by
              simp only [vEps, zero_mul, add_zero]; exact hv_lt_M0 j
            have hc : ContinuousAt (fun ε ↦ vEps ε j) 0 :=
              (continuous_apply j).comp hcont_vEps |>.continuousAt
            exact (hc.eventually (Ioo_mem_nhds hgt hlt)).mono fun ε hε ↦ ⟨hε.1.le, hε.2.le⟩
      have h2 : ∀ a b : Fin n, ∀ᶠ ε in 𝓝 (0 : ℝ),
          a.1 + 2 ≤ b.1 → ¬ (a.1 = 0 ∧ b.1 = n - 1) →
            (vEps ε a * vEps ε b)⁻¹ ≤ horoStepSum (vEps ε) a.1 b.1 := by
        intro a b
        by_cases hcond : a.1 + 2 ≤ b.1 ∧ ¬ (a.1 = 0 ∧ b.1 = n - 1)
        · have hstrict : (vEps 0 a * vEps 0 b)⁻¹ < horoStepSum (vEps 0) a.1 b.1 := by
            have h0 : vEps 0 = v := funext fun j ↦ by simp [vEps]
            rw [h0]; exact hv_strict_pair a b hcond.1 hcond.2
          have hcL : ContinuousAt (fun ε ↦ (vEps ε a * vEps ε b)⁻¹) 0 := by
            refine ContinuousAt.inv₀
              (((continuous_apply a).comp hcont_vEps).continuousAt.mul
                ((continuous_apply b).comp hcont_vEps).continuousAt) ?_
            simp only [vEps, zero_mul, add_zero]; exact (mul_pos (hv_pos a) (hv_pos b)).ne'
          have hcR : ContinuousAt (fun ε ↦ horoStepSum (vEps ε) a.1 b.1) 0 := by
            unfold horoStepSum
            refine Finset.induction_on (Finset.Ico a.1 b.1) (by simpa using continuousAt_const)
              fun j s hjs ihs ↦ ?_
            have hterm : ContinuousAt (fun ε ↦ if h : j + 1 < n then
                (vEps ε ⟨j, by omega⟩ * vEps ε ⟨j + 1, h⟩)⁻¹ else 0) 0 := by
              split_ifs with hj
              · refine ContinuousAt.inv₀
                  (((continuous_apply _).comp hcont_vEps).continuousAt.mul
                    ((continuous_apply _).comp hcont_vEps).continuousAt) ?_
                simp only [vEps, zero_mul, add_zero]; exact (mul_pos (hv_pos _) (hv_pos _)).ne'
              · exact continuousAt_const
            exact (hterm.add ihs).congr (Filter.Eventually.of_forall fun ε ↦ by
              dsimp only; rw [Pi.add_apply, Finset.sum_insert hjs])
          exact ((hcR.sub hcL).eventually (lt_mem_nhds (sub_pos.mpr hstrict))).mono
            fun ε hε _ _ ↦ sub_pos.mp hε |>.le
        · exact Filter.Eventually.of_forall fun _ h1 h2 ↦ (hcond ⟨h1, h2⟩).elim
      exact (Filter.eventually_all.mpr h1).and
        (Filter.eventually_all.mpr fun a ↦ Filter.eventually_all.mpr fun b ↦ h2 a b)
    rw [Metric.eventually_nhds_iff] at hopen_box
    obtain ⟨δ₂, hδ₂, hbox_ev⟩ := hopen_box
    set ε := min (δ₁ / 2) (δ₂ / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hδ₁) (half_pos hδ₂)
    have hε_d1 : ε ∈ Set.Ioo 0 δ₁ := ⟨hε_pos, (min_le_left _ _).trans_lt (half_lt_self hδ₁)⟩
    have hε_d2 : dist ε 0 < δ₂ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ₂)
    obtain ⟨hve_bounds, hve_prop⟩ := hbox_ev hε_d2
    have hve_K : vEps ε ∈ K := by
      rw [hK_iff]
      refine ⟨?_, ?_, hve_bounds, fun a b hab ↦ ?_⟩
      · have hne_s : (⟨0, by omega⟩ : Fin n) ≠ s := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        have hne_t : (⟨0, by omega⟩ : Fin n) ≠ t := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp only [vEps, dir, hne_s, hne_t, ↓reduceIte, mul_zero, add_zero, hv0]
      · have hne_s : (⟨n - 1, by omega⟩ : Fin n) ≠ s := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        have hne_t : (⟨n - 1, by omega⟩ : Fin n) ≠ t := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        simp only [vEps, dir, hne_s, hne_t, ↓reduceIte, mul_zero, add_zero, hvn]
      · by_cases hadj : b.1 = a.1 + 1
        · have hbeq : b = ⟨a.1 + 1, by omega⟩ := Fin.ext hadj
          rw [hbeq, horoStepSum_single _ (by omega)]
        · by_cases hfull : a.1 = 0 ∧ b.1 = n - 1
          · have ha0 : a = ⟨0, by omega⟩ := Fin.ext hfull.1
            have hbn : b = ⟨n - 1, by omega⟩ := Fin.ext hfull.2
            have h0_eq : vEps ε ⟨0, by omega⟩ = v ⟨0, by omega⟩ := by
              have hne_s : (⟨0, by omega⟩ : Fin n) ≠ s := fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega
              have hne_t : (⟨0, by omega⟩ : Fin n) ≠ t := fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega
              simp only [vEps, dir, hne_s, hne_t, ↓reduceIte, mul_zero, add_zero]
            have hn_eq : vEps ε ⟨n - 1, by omega⟩ = v ⟨n - 1, by omega⟩ := by
              have hne_s : (⟨n - 1, by omega⟩ : Fin n) ≠ s := fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega
              have hne_t : (⟨n - 1, by omega⟩ : Fin n) ≠ t := fun h ↦ by
                have := congrArg Fin.val h; dsimp at this; omega
              simp only [vEps, dir, hne_s, hne_t, ↓reduceIte, mul_zero, add_zero]
            rw [ha0, hbn, h0_eq, hn_eq]
            have hS0 : S 0 = horoStepSum v 0 (n - 1) := by
              have h0 : vEps 0 = v := funext fun j ↦ by simp [vEps]
              simp only [S, h0]
            exact (hv_disj ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))).trans
              (hS0 ▸ (hS_gt ε hε_d1).le)
          · exact hve_prop a b (by omega) hfull
    -- Yet `Φ (vEps ε) > Φ v`, contradicting maximality of `v`:
    have hΦ_gt : Φ v < Φ (vEps ε) := by
      have hne_rs : (⟨r.1, by omega⟩ : Fin n) ≠ s := fun h ↦ hsr (congrArg Fin.val h).symm
      have hne_r1s : (⟨r.1 + 1, by omega⟩ : Fin n) ≠ s := fun h ↦ hsr1 (congrArg Fin.val h).symm
      rcases ht_wt with ⟨htr, hx_pos⟩ | ⟨htr, hy_pos⟩
      · have hrt : (⟨r.1, by omega⟩ : Fin n) = t := Fin.ext htr.symm
        have hr1t : (⟨r.1 + 1, by omega⟩ : Fin n) ≠ t := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        have hd1 : dir ⟨r.1, by omega⟩ = c := by
          dsimp only [dir]; rw [ite_eq_right_iff.mpr (fun h ↦ (hne_rs h).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h hrt).elim)]
        have hd2 : dir ⟨r.1 + 1, by omega⟩ = 0 := by
          dsimp only [dir]; rw [ite_eq_right_iff.mpr (fun h ↦ (hne_r1s h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (hr1t h).elim)]
        dsimp only [Φ, vEps]; rw [hd1, hd2]
        nlinarith [mul_pos hx_pos (mul_pos hε_pos hc_pos)]
      · have hrt : (⟨r.1, by omega⟩ : Fin n) ≠ t := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        have hr1t : (⟨r.1 + 1, by omega⟩ : Fin n) = t := Fin.ext htr.symm
        have hd1 : dir ⟨r.1, by omega⟩ = 0 := by
          dsimp only [dir]; rw [ite_eq_right_iff.mpr (fun h ↦ (hne_rs h).elim),
            ite_eq_right_iff.mpr (fun h ↦ (hrt h).elim)]
        have hd2 : dir ⟨r.1 + 1, by omega⟩ = c := by
          dsimp only [dir]; rw [ite_eq_right_iff.mpr (fun h ↦ (hne_r1s h).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h hr1t).elim)]
        dsimp only [Φ, vEps]; rw [hd1, hd2]
        nlinarith [mul_pos hy_pos (mul_pos hε_pos hc_pos)]
    exact not_lt_of_ge (hv_max hve_K) hΦ_gt

-- tier: T1
/-- Sharp Fibonacci adjacent-pair squared-sum bound for unit-endpoint horocycle chains:
`u r ^ 2 + u (r + 1) ^ 2 ≤ Nat.fib (2 * n - 1)`. -/
theorem horocycle_chain_adj_sq_sum_le_fib {n : ℕ} (hn : 2 ≤ n) (u : Fin n → ℝ)
    (hu_pos : ∀ j, 0 < u j) (hu0 : u ⟨0, by omega⟩ = 1) (hun : u ⟨n - 1, by omega⟩ = 1)
    (hdisj : ∀ a b : Fin n, a < b → (u a * u b)⁻¹ ≤ horoStepSum u a.1 b.1)
    (r : Fin (n - 1)) :
    u ⟨r.1, by omega⟩ ^ 2 + u ⟨r.1 + 1, by omega⟩ ^ 2 ≤ (Nat.fib (2 * n - 1) : ℝ) := by
  have hr1 : u ⟨r.1, by omega⟩ ≤ (Nat.fib n : ℝ) := by
    have h := horocycle_linear_pair_bound n hn u hu_pos hdisj (x := 1) (y := 0)
      zero_le_one le_rfl r
    rw [hu0, hun, one_mul, zero_mul, add_zero] at h
    have hf := horoFibMax_one_one_le_fib (n - 2) 1 0 zero_le_one le_rfl
    rw [max_eq_left zero_le_one, min_eq_right zero_le_one, mul_one, mul_zero, add_zero,
      show n - 2 + 2 = n by omega] at hf
    exact h.trans hf
  have hr2 : u ⟨r.1 + 1, by omega⟩ ≤ (Nat.fib n : ℝ) := by
    have h := horocycle_linear_pair_bound n hn u hu_pos hdisj (x := 0) (y := 1)
      le_rfl zero_le_one r
    rw [hu0, hun, zero_mul, one_mul, zero_add] at h
    have hf := horoFibMax_one_one_le_fib (n - 2) 0 1 le_rfl zero_le_one
    rw [max_eq_right zero_le_one, min_eq_left zero_le_one, mul_one, mul_zero, add_zero,
      show n - 2 + 2 = n by omega] at hf
    exact h.trans hf
  have hsum : u ⟨r.1, by omega⟩ + u ⟨r.1 + 1, by omega⟩ ≤
      (Nat.fib n : ℝ) + (Nat.fib (n - 1) : ℝ) := by
    have h := horocycle_linear_pair_bound n hn u hu_pos hdisj (x := 1) (y := 1)
      zero_le_one zero_le_one r
    rw [hu0, hun, one_mul, one_mul] at h
    have hf := horoFibMax_one_one_le_fib (n - 2) 1 1 zero_le_one zero_le_one
    rw [max_self, min_self, mul_one, mul_one, show n - 2 + 2 = n by omega,
      show n - 2 + 1 = n - 1 by omega] at hf
    exact h.trans hf
  have hfib_mono : (Nat.fib (n - 1) : ℝ) ≤ (Nat.fib n : ℝ) :=
    Nat.cast_le.mpr (Nat.fib_mono (by omega))
  have hsq := dcg_sq_sum_le_of_sum_le (hu_pos _).le (hu_pos _).le (Nat.cast_nonneg _)
    hfib_mono hr1 hr2 hsum
  have hid : (Nat.fib n : ℝ) ^ 2 + (Nat.fib (n - 1) : ℝ) ^ 2 = (Nat.fib (2 * n - 1) : ℝ) := by
    exact_mod_cast dcg_fib_sq_add_sq_eq (by omega : 1 ≤ n)
  rwa [hid] at hsq

-- tier: T2
/-- **Sharp Euclidean Ring Lemma of Hansen (1988) & Aharonov (1997)** (`DCG L747`):
for any closed tangent `k`-ring (`3 ≤ k`) of pairwise interior-disjoint closed Euclidean disks
`C_i = closedBall (z i) (r i)` externally tangent to a central disk `C₀ = closedBall z₀ r₀`
(`r₀ > 0`) and surrounding `C₀` in cyclic order (every cyclic angular gap `< π`), every disk in the
ring satisfies
$$r_j \ge \frac{r_0}{F_{2k - 3} - 1}.$$ -/
theorem thm_hansen_aharonov_euclidean_ring_lemma {k : ℕ} (hk : 3 ≤ k)
    {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (z : Fin k → ℂ) (r : Fin k → ℝ) (hr : ∀ i, 0 < r i)
    (α : Fin k → ℝ) (hα_mono : StrictMono α)
    (hα_span : α ⟨k - 1, by omega⟩ - α ⟨0, by omega⟩ < 2 * Real.pi)
    (hgap_lt_pi : ∀ i : Fin k,
      (if h : i.1 + 1 < k then α ⟨i.1 + 1, h⟩ - α i
       else α ⟨0, by omega⟩ + 2 * Real.pi - α i) < Real.pi)
    (htang₀ : ∀ i : Fin k, z i - z₀ = ((r₀ + r i : ℝ) : ℂ) * Complex.exp ((α i : ℂ) * Complex.I))
    (hdisj : ∀ i j : Fin k, i ≠ j → r i + r j ≤ ‖z i - z j‖)
    (htang_adj : ∀ i : Fin k,
      let nxt : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
      ‖z i - z nxt‖ = r i + r nxt) :
    ∀ j₀ : Fin k, r₀ / ((Nat.fib (2 * k - 3) : ℝ) - 1) ≤ r j₀ := by
  intro j₀
  let ρ (i : Fin k) : ℝ := r i / r₀
  have hρ_pos : ∀ i, 0 < ρ i := fun i ↦ div_pos (hr i) hr₀
  let gap (i : Fin k) : ℝ :=
    if h : i.1 + 1 < k then α ⟨i.1 + 1, h⟩ - α i else α ⟨0, by omega⟩ + 2 * Real.pi - α i
  have hgap_pos : ∀ i : Fin k, 0 < gap i := fun i ↦ by
    dsimp only [gap]; split_ifs with h
    · exact sub_pos.mpr (hα_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)))
    · have hle : α i ≤ α ⟨k - 1, by omega⟩ :=
        hα_mono.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith
  have hgap_sum : ∑ i : Fin k, gap i = 2 * Real.pi := by
    let gVal (m : ℕ) : ℝ := if hm : m < k then α ⟨m, hm⟩ else 0
    have htel : ∀ m : ℕ, (∑ j ∈ Finset.range m, (gVal (j + 1) - gVal j)) = gVal m - gVal 0 := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    let gNat (j : ℕ) : ℝ := if hj : j < k then gap ⟨j, hj⟩ else 0
    have h1 : ∑ i : Fin k, gap i = ∑ i : Fin k, gNat i.1 :=
      Finset.sum_congr rfl fun i _ ↦ by simp only [gNat, i.2, ↓reduceDIte]
    rw [h1, Fin.sum_univ_eq_sum_range gNat k,
      show k = (k - 1) + 1 by omega, Finset.sum_range_succ]
    have hhead : (∑ j ∈ Finset.range (k - 1), gNat j) = gVal (k - 1) - gVal 0 := by
      rw [← htel (k - 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : j + 1 < k := by have := Finset.mem_range.mp hj; omega
      simp only [gNat, gVal, (by omega : j < k), hj1, ↓reduceDIte]
      change gap ⟨j, by omega⟩ = α ⟨j + 1, hj1⟩ - α ⟨j, by omega⟩
      dsimp only [gap]; rw [dite_eq_left_of_eq_true (eq_true hj1)]
    have htail : gNat (k - 1) = gVal 0 + 2 * Real.pi - gVal (k - 1) := by
      simp only [gNat, gVal, (by omega : k - 1 < k), (by omega : 0 < k), ↓reduceDIte]
      dsimp only [gap]; rw [dite_eq_right_of_eq_false (eq_false (by omega))]
    rw [hhead, htail]; ring
  -- Cosine/sine distance identity for disks externally tangent to `C₀`:
  have hring_sin : ∀ i j : Fin k,
      ‖z i - z j‖ ^ 2 - (r i + r j) ^ 2 =
        4 * r₀ ^ 2 * ((1 + ρ i) * (1 + ρ j) * Real.sin ((α j - α i) / 2) ^ 2 - ρ i * ρ j) := by
    intro i j
    have hdiff : z i - z j =
        ((r₀ + r i : ℝ) : ℂ) * Complex.exp ((α i : ℂ) * Complex.I) -
        ((r₀ + r j : ℝ) : ℂ) * Complex.exp ((α j : ℂ) * Complex.I) := by
      rw [← htang₀ i, ← htang₀ j]; ring
    rw [← Complex.normSq_eq_norm_sq, hdiff]
    have hns := CanonicalMidsphere3.normSq_sub_stereoCenters_sub_sq (-ρ i) (-ρ j) (α i) (α j)
    have hscale : ((r₀ + r i : ℝ) : ℂ) * Complex.exp ((α i : ℂ) * Complex.I) -
        ((r₀ + r j : ℝ) : ℂ) * Complex.exp ((α j : ℂ) * Complex.I) =
        ((r₀ : ℝ) : ℂ) * (((1 - (-ρ i) : ℝ) : ℂ) * Complex.exp ((α i : ℂ) * Complex.I) -
          ((1 - (-ρ j) : ℝ) : ℂ) * Complex.exp ((α j : ℂ) * Complex.I)) := by
      dsimp [ρ]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr₀.ne']; ring
    rw [hscale, map_mul, Complex.normSq_ofReal]
    have hr_rew : (r i + r j) ^ 2 = r₀ ^ 2 * (-ρ i + -ρ j) ^ 2 := by
      dsimp [ρ]; field_simp [hr₀.ne']; ring
    rw [hr_rew]
    have hns' : Complex.normSq (((1 - (-ρ i) : ℝ) : ℂ) * Complex.exp ((α i : ℂ) * Complex.I) -
        ((1 - (-ρ j) : ℝ) : ℂ) * Complex.exp ((α j : ℂ) * Complex.I)) - (-ρ i + -ρ j) ^ 2 =
        4 * (1 + ρ i) * (1 + ρ j) * Real.sin ((α j - α i) / 2) ^ 2 - 4 * ρ i * ρ j := by
      convert hns using 1; ring
    have : r₀ * r₀ * Complex.normSq (((1 - (-ρ i) : ℝ) : ℂ) * Complex.exp ((α i : ℂ) * Complex.I) -
        ((1 - (-ρ j) : ℝ) : ℂ) * Complex.exp ((α j : ℂ) * Complex.I)) -
        r₀ ^ 2 * (-ρ i + -ρ j) ^ 2 =
        r₀ ^ 2 * (Complex.normSq (((1 - (-ρ i) : ℝ) : ℂ) * Complex.exp ((α i : ℂ) * Complex.I) -
          ((1 - (-ρ j) : ℝ) : ℂ) * Complex.exp ((α j : ℂ) * Complex.I)) -
          (-ρ i + -ρ j) ^ 2) := by ring
    rw [this, hns']; ring
  -- Cyclic shift starting after `j₀`:
  let shift (s : ℕ) : Fin k := ⟨(j₀.1 + s) % k, Nat.mod_lt _ (by omega)⟩
  let g (s : ℕ) : ℝ := gap (shift s)
  have hg_Ioo : ∀ s : ℕ, 0 < g s ∧ g s < Real.pi := fun s ↦ ⟨hgap_pos _, hgap_lt_pi _⟩
  have hg_sum : ∑ s ∈ Finset.range k, g s = 2 * Real.pi := by
    rw [← hgap_sum]
    have hbij : Finset.univ.image (fun i : Fin k ↦ shift i.1) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_image_of_injective _ (fun a b hab ↦ ?_), Finset.card_univ]
      have hv := congrArg Fin.val hab; dsimp [shift] at hv
      have h1 : (j₀.1 + a.1) % k = (j₀.1 + b.1) % k := hv
      apply Fin.ext
      rcases lt_or_ge (j₀.1 + a.1) k with ha | ha <;> rcases lt_or_ge (j₀.1 + b.1) k with hb | hb
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1; omega
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod hb, Nat.mod_eq_of_lt (by omega)] at h1; omega
      · rw [Nat.mod_eq_sub_mod ha, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at h1; omega
      · rw [Nat.mod_eq_sub_mod ha, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod hb, Nat.mod_eq_of_lt (by omega)] at h1; omega
    calc ∑ s ∈ Finset.range k, g s = ∑ i : Fin k, gap (shift i.1) :=
          (Fin.sum_univ_eq_sum_range g k).symm
      _ = ∑ i ∈ Finset.univ.image (fun i : Fin k ↦ shift i.1), gap i := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          have hv := congrArg Fin.val hab; dsimp [shift] at hv
          apply Fin.ext
          rcases lt_or_ge (j₀.1 + a.1) k with ha | ha <;>
            rcases lt_or_ge (j₀.1 + b.1) k with hb | hb
          · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; omega
          · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod hb,
              Nat.mod_eq_of_lt (by omega)] at hv; omega
          · rw [Nat.mod_eq_sub_mod ha, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt hb] at hv; omega
          · rw [Nat.mod_eq_sub_mod ha, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_sub_mod hb, Nat.mod_eq_of_lt (by omega)] at hv; omega
      _ = ∑ i : Fin k, gap i := by rw [hbij]
  let idx (t : Fin (k - 1)) : Fin k := shift (t.1 + 1)
  let β (t : Fin (k - 1)) : ℝ := ∑ s ∈ Finset.range (t.1 + 1), g s
  have hβ_mono : StrictMono β := fun a b hab ↦ by
    dsimp [β]
    have hsplit : Finset.range (b.1 + 1) =
        Finset.range (a.1 + 1) ∪ Finset.Ico (a.1 + 1) (b.1 + 1) := by
      ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
      have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega)]
    have hpos : 0 < ∑ s ∈ Finset.Ico (a.1 + 1) (b.1 + 1), g s :=
      Finset.sum_pos (fun s _ ↦ (hg_Ioo s).1) ⟨a.1 + 1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    linarith
  have hβ_0 : β ⟨0, by omega⟩ = g 0 := by simp [β]
  have hβ_last : β ⟨k - 2, by omega⟩ = 2 * Real.pi - g (k - 1) := by
    have h := hg_sum
    rw [show k = (k - 1) + 1 by omega, Finset.sum_range_succ] at h
    dsimp [β]; rw [show k - 2 + 1 = k - 1 by omega]; linarith
  have hβ_step : ∀ {t : ℕ} (ht : t + 1 < k - 1),
      β ⟨t + 1, ht⟩ - β ⟨t, by omega⟩ = g (t + 1) := fun {t} ht ↦ by
    dsimp [β]; rw [Finset.sum_range_succ]; ring
  -- Relate `sin((β b - β a)/2)^2` to `sin((α (idx b) - α (idx a))/2)^2`:
  have hβ_mod2pi : ∀ s : ℕ, ∃ m : ℤ,
      (∑ i ∈ Finset.range s, g i) = α (shift s) - α j₀ + (m : ℝ) * (2 * Real.pi) := by
    intro s
    induction s with
    | zero =>
      refine ⟨0, ?_⟩
      have h0 : shift 0 = j₀ := Fin.ext (Nat.mod_eq_of_lt j₀.2)
      rw [h0]; simp
    | succ s ih =>
      obtain ⟨m, hm⟩ := ih
      rw [Finset.sum_range_succ, hm]
      have hnxt : shift (s + 1) = ⟨((shift s).1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp [shift]
        symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      dsimp [g, gap]
      split_ifs with hlt
      · refine ⟨m, ?_⟩
        have hsh : shift (s + 1) = ⟨(shift s).1 + 1, hlt⟩ := by
          rw [hnxt]; exact Fin.ext (Nat.mod_eq_of_lt hlt)
        rw [hsh]; ring
      · refine ⟨m + 1, ?_⟩
        have hsh : shift (s + 1) = ⟨0, by omega⟩ := by
          rw [hnxt]; apply Fin.ext; dsimp
          have h1 : (shift s).1 + 1 = k := by have := (shift s).2; omega
          rw [h1, Nat.mod_self]
        rw [hsh]; push_cast; ring
  have hsin_sq_shift : ∀ {s₁ s₂ : ℕ},
      Real.sin (((∑ i ∈ Finset.range s₂, g i) - (∑ i ∈ Finset.range s₁, g i)) / 2) ^ 2 =
        Real.sin ((α (shift s₂) - α (shift s₁)) / 2) ^ 2 := by
    intro s₁ s₂
    obtain ⟨m₁, hm₁⟩ := hβ_mod2pi s₁
    obtain ⟨m₂, hm₂⟩ := hβ_mod2pi s₂
    rw [hm₁, hm₂]
    have hrew : ((α (shift s₂) - α j₀ + (m₂ : ℝ) * (2 * Real.pi)) -
        (α (shift s₁) - α j₀ + (m₁ : ℝ) * (2 * Real.pi))) / 2 =
        (α (shift s₂) - α (shift s₁)) / 2 + ((m₂ - m₁ : ℤ) : ℝ) * Real.pi := by
      push_cast; ring
    rw [hrew, Real.sin_add_int_mul_pi, mul_pow]
    have hm1sq : ((-1 : ℝ) ^ (m₂ - m₁)) ^ 2 = 1 := by
      rcases Int.even_or_odd (m₂ - m₁) with ⟨r, hr⟩ | ⟨r, hr⟩
      · rw [hr, show r + r = 2 * r by ring, zpow_mul]; norm_num
      · rw [hr, zpow_add₀ (by norm_num), zpow_mul]; norm_num
    rw [hm1sq, one_mul]
  -- Define horocycle coordinates `c t = tan((β t - π) / 2)`, `d t`, `W = 1 + (ρ j₀)⁻¹`, `u t`:
  let A (t : Fin (k - 1)) : ℝ := (β t - Real.pi) / 2
  have hA_Ioo : ∀ t : Fin (k - 1), A t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun t ↦ by
    have hlo : 0 < β t :=
      (hg_Ioo 0).1.trans_le (hβ_0 ▸ hβ_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
    have hhi : β t < 2 * Real.pi :=
      (hβ_mono.monotone (Fin.mk_le_mk.mpr (by omega : t.1 ≤ k - 2))).trans_lt
        (by rw [hβ_last]; linarith [(hg_Ioo (k - 1)).1])
    exact ⟨by dsimp [A]; linarith, by dsimp [A]; linarith⟩
  have hcosA_pos : ∀ t : Fin (k - 1), 0 < Real.cos (A t) := fun t ↦
    Real.cos_pos_of_mem_Ioo (hA_Ioo t)
  have hcosA_eq_sin : ∀ t : Fin (k - 1), Real.cos (A t) = Real.sin (β t / 2) := fun t ↦ by
    dsimp [A]; rw [show (β t - Real.pi) / 2 = β t / 2 - Real.pi / 2 by ring,
      Real.cos_sub_pi_div_two]
  let c (t : Fin (k - 1)) : ℝ := Real.tan (A t)
  have hc_mono : StrictMono c := fun a b hab ↦
    Real.strictMonoOn_tan (hA_Ioo a) (hA_Ioo b) (by dsimp [A]; linarith [hβ_mono hab])
  have hc0_neg : c ⟨0, by omega⟩ < 0 := by
    have hA0 : A ⟨0, by omega⟩ < 0 := by dsimp [A]; rw [hβ_0]; linarith [(hg_Ioo 0).2]
    dsimp [c]; rw [Real.tan_eq_sin_div_cos]
    exact div_neg_of_neg_of_pos
      (Real.sin_neg_of_neg_of_neg_pi_lt hA0 (by linarith [(hA_Ioo ⟨0, by omega⟩).1, Real.pi_pos]))
      (hcosA_pos _)
  have hclast_pos : 0 < c ⟨k - 2, by omega⟩ := by
    have hAl : 0 < A ⟨k - 2, by omega⟩ := by dsimp [A]; rw [hβ_last]; linarith [(hg_Ioo (k - 1)).2]
    dsimp [c]; rw [Real.tan_eq_sin_div_cos]
    exact div_pos
      (Real.sin_pos_of_pos_of_lt_pi hAl (by linarith [(hA_Ioo ⟨k - 2, by omega⟩).2, Real.pi_pos]))
      (hcosA_pos _)
  have h1c_eq : ∀ t : Fin (k - 1), 1 + c t ^ 2 = (Real.cos (A t) ^ 2)⁻¹ := fun t ↦ by
    dsimp [c]; rw [Real.tan_eq_sin_div_cos, div_pow]
    field_simp [(hcosA_pos t).ne']
    linarith [Real.cos_sq_add_sin_sq (A t)]
  let d (t : Fin (k - 1)) : ℝ := (ρ (idx t) / (1 + ρ (idx t))) * (1 + c t ^ 2)
  have hd_pos : ∀ t, 0 < d t := fun t ↦
    mul_pos (div_pos (hρ_pos _) (by linarith [hρ_pos (idx t)])) (by positivity)
  have hd_lt : ∀ t, d t < 1 + c t ^ 2 := fun t ↦ by
    dsimp [d]
    exact mul_lt_of_lt_one_left (by positivity)
      ((div_lt_one (by linarith [hρ_pos (idx t)])).mpr (by linarith))
  set W := 1 + (ρ j₀)⁻¹
  have hW_pos : 0 < W := by have := hρ_pos j₀; dsimp [W]; positivity
  have hsin_eq_adj : ∀ s : ℕ,
      Real.sin (g s / 2) ^ 2 =
        (ρ (shift s) / (1 + ρ (shift s))) * (ρ (shift (s + 1)) / (1 + ρ (shift (s + 1)))) := by
    intro s
    have hnxt : shift (s + 1) = ⟨((shift s).1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp [shift]
      symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    have h0 := htang_adj (shift s)
    dsimp only at h0; rw [← hnxt] at h0
    have hr_id := hring_sin (shift s) (shift (s + 1))
    rw [h0, sub_self] at hr_id
    have hsin_g : Real.sin (g s / 2) ^ 2 =
        Real.sin ((α (shift (s + 1)) - α (shift s)) / 2) ^ 2 := by
      have h := hsin_sq_shift (s₁ := s) (s₂ := s + 1)
      rw [Finset.sum_range_succ, add_sub_cancel_left] at h; exact h
    rw [hsin_g]
    have hzero : (1 + ρ (shift s)) * (1 + ρ (shift (s + 1))) *
        Real.sin ((α (shift (s + 1)) - α (shift s)) / 2) ^ 2 -
        ρ (shift s) * ρ (shift (s + 1)) = 0 := by
      have h4 : 4 * r₀ ^ 2 ≠ 0 := by positivity
      exact (mul_eq_zero.mp hr_id.symm).resolve_left h4
    have hd1 : (1 + ρ (shift s)) ≠ 0 := by linarith [hρ_pos (shift s)]
    have hd2 : (1 + ρ (shift (s + 1))) ≠ 0 := by linarith [hρ_pos (shift (s + 1))]
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hd1 hd2)]
    linarith
  have hd0 : d ⟨0, by omega⟩ = W := by
    dsimp [d]; rw [h1c_eq, hcosA_eq_sin, hβ_0, hsin_eq_adj 0]
    have hs0 : shift 0 = j₀ := Fin.ext (Nat.mod_eq_of_lt j₀.2)
    have hs1 : idx ⟨0, by omega⟩ = shift 1 := rfl
    rw [hs0, hs1]
    dsimp [W]
    have hp0 := hρ_pos j₀
    have hp1 := hρ_pos (shift 1)
    field_simp [hp0.ne', hp1.ne', (by linarith : 1 + ρ j₀ ≠ 0), (by linarith : 1 + ρ (shift 1) ≠ 0)]
    ring
  have hdlast : d ⟨k - 2, by omega⟩ = W := by
    dsimp [d]; rw [h1c_eq, hcosA_eq_sin, hβ_last,
      show (2 * Real.pi - g (k - 1)) / 2 = Real.pi - g (k - 1) / 2 by ring, Real.sin_pi_sub,
      hsin_eq_adj (k - 1)]
    have hsk : shift (k - 1 + 1) = j₀ := by
      apply Fin.ext; dsimp [shift]
      rw [show j₀.1 + (k - 1 + 1) = j₀.1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j₀.2]
    have hsk1 : idx ⟨k - 2, by omega⟩ = shift (k - 1) := by
      dsimp [idx]; congr 1; omega
    rw [hsk, hsk1]
    dsimp [W]
    have hp0 := hρ_pos j₀
    have hp1 := hρ_pos (shift (k - 1))
    field_simp [hp0.ne', hp1.ne', (by linarith : 1 + ρ j₀ ≠ 0),
      (by linarith : 1 + ρ (shift (k - 1)) ≠ 0)]
    ring
  have hc_sub_sq : ∀ a b : Fin (k - 1), a < b →
      Real.sqrt (d a * d b) ≤ c b - c a := by
    intro a b hab
    have htan_sub : c b - c a =
        Real.sin ((β b - β a) / 2) / (Real.cos (A a) * Real.cos (A b)) := by
      dsimp [c]; rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
      have hsub := Real.sin_sub (A b) (A a)
      have harg : A b - A a = (β b - β a) / 2 := by dsimp [A]; ring
      rw [harg] at hsub
      field_simp [(hcosA_pos a).ne', (hcosA_pos b).ne']
      linarith
    have hidx_ne : idx a ≠ idx b := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [idx, shift] at hv
      have ha_lt : a.1 + 1 < k := by omega
      have hb_lt : b.1 + 1 < k := by omega
      rcases lt_or_ge (j₀.1 + (a.1 + 1)) k with ha | ha <;>
        rcases lt_or_ge (j₀.1 + (b.1 + 1)) k with hb | hb
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; omega
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod hb, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_sub_mod ha, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at hv; omega
      · rw [Nat.mod_eq_sub_mod ha, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod hb, Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hge0 : 0 ≤ ‖z (idx a) - z (idx b)‖ ^ 2 - (r (idx a) + r (idx b)) ^ 2 := by
      have h := hdisj (idx a) (idx b) hidx_ne
      nlinarith [hr (idx a), hr (idx b)]
    rw [hring_sin] at hge0
    have hsin_ge : (ρ (idx a) / (1 + ρ (idx a))) * (ρ (idx b) / (1 + ρ (idx b))) ≤
        Real.sin ((β b - β a) / 2) ^ 2 := by
      have h0 : 0 ≤ (1 + ρ (idx a)) * (1 + ρ (idx b)) *
          Real.sin ((α (idx b) - α (idx a)) / 2) ^ 2 - ρ (idx a) * ρ (idx b) :=
        nonneg_of_mul_nonneg_right hge0 (by positivity)
      rw [← hsin_sq_shift (s₁ := a.1 + 1) (s₂ := b.1 + 1)] at h0
      rw [div_mul_div_comm, div_le_iff₀ (mul_pos (by linarith [hρ_pos (idx a)])
        (by linarith [hρ_pos (idx b)]))]
      linarith
    have hsq_le : d a * d b ≤ (c b - c a) ^ 2 := by
      rw [htan_sub, div_pow, mul_pow]
      dsimp [d]; rw [h1c_eq a, h1c_eq b]
      have hd_pos' : 0 < Real.cos (A a) ^ 2 * Real.cos (A b) ^ 2 :=
        mul_pos (sq_pos_of_pos (hcosA_pos a)) (sq_pos_of_pos (hcosA_pos b))
      calc (ρ (idx a) / (1 + ρ (idx a))) * (Real.cos (A a) ^ 2)⁻¹ *
              ((ρ (idx b) / (1 + ρ (idx b))) * (Real.cos (A b) ^ 2)⁻¹)
          = (ρ (idx a) / (1 + ρ (idx a))) * (ρ (idx b) / (1 + ρ (idx b))) /
              (Real.cos (A a) ^ 2 * Real.cos (A b) ^ 2) := by ring
        _ ≤ Real.sin ((β b - β a) / 2) ^ 2 / (Real.cos (A a) ^ 2 * Real.cos (A b) ^ 2) :=
            div_le_div_of_nonneg_right hsin_ge hd_pos'.le
    have hpos_sub : 0 ≤ c b - c a := sub_nonneg.mpr (hc_mono hab).le
    calc Real.sqrt (d a * d b) ≤ Real.sqrt ((c b - c a) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = c b - c a := Real.sqrt_sq hpos_sub
  have hc_step_eq : ∀ {t : ℕ} (ht : t + 1 < k - 1),
      c ⟨t + 1, ht⟩ - c ⟨t, by omega⟩ =
        Real.sqrt (d ⟨t, by omega⟩ * d ⟨t + 1, ht⟩) := by
    intro t ht
    have htan_sub : c ⟨t + 1, ht⟩ - c ⟨t, by omega⟩ =
        Real.sin (g (t + 1) / 2) / (Real.cos (A ⟨t, by omega⟩) * Real.cos (A ⟨t + 1, ht⟩)) := by
      dsimp [c]; rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
      have hsub := Real.sin_sub (A ⟨t + 1, ht⟩) (A ⟨t, by omega⟩)
      have harg : A ⟨t + 1, ht⟩ - A ⟨t, by omega⟩ = g (t + 1) / 2 := by
        dsimp [A]; rw [← hβ_step ht]; ring
      rw [harg] at hsub
      field_simp [(hcosA_pos _).ne']; linarith
    have hsq_eq : (c ⟨t + 1, ht⟩ - c ⟨t, by omega⟩) ^ 2 =
        d ⟨t, by omega⟩ * d ⟨t + 1, ht⟩ := by
      rw [htan_sub, div_pow, mul_pow, hsin_eq_adj (t + 1)]
      dsimp [d]; rw [h1c_eq, h1c_eq]
      have h1 : idx ⟨t, by omega⟩ = shift (t + 1) := rfl
      have h2 : idx ⟨t + 1, ht⟩ = shift (t + 1 + 1) := rfl
      rw [h1, h2]; ring
    have hpos_sub : 0 ≤ c ⟨t + 1, ht⟩ - c ⟨t, by omega⟩ :=
      sub_nonneg.mpr (hc_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self t))).le
    rw [← hsq_eq, Real.sqrt_sq hpos_sub]
  -- Build unit-endpoint horocycle chain `u t := √(W / d t)`:
  let u (t : Fin (k - 1)) : ℝ := Real.sqrt (W / d t)
  have hu_pos : ∀ t, 0 < u t := fun t ↦ Real.sqrt_pos.mpr (div_pos hW_pos (hd_pos t))
  have hu0 : u ⟨0, by omega⟩ = 1 := by dsimp [u]; rw [hd0, div_self hW_pos.ne', Real.sqrt_one]
  have hulast : u ⟨k - 2, by omega⟩ = 1 := by
    dsimp [u]; rw [hdlast, div_self hW_pos.ne', Real.sqrt_one]
  have hu_step_prod : ∀ a b : Fin (k - 1), W / (u a * u b) = Real.sqrt (d a * d b) := fun a b ↦ by
    dsimp [u]
    rw [← Real.sqrt_mul (div_pos hW_pos (hd_pos a)).le,
      show W / d a * (W / d b) = W ^ 2 / (d a * d b) by rw [div_mul_div_comm, sq],
      Real.sqrt_div (sq_nonneg W), Real.sqrt_sq hW_pos.le,
      div_div_eq_mul_div, mul_div_cancel_left₀ _ hW_pos.ne']
  have hu_disj : ∀ a b : Fin (k - 1), a < b → (u a * u b)⁻¹ ≤ horoStepSum u a.1 b.1 := by
    intro a b hab
    have htel : c b - c a = W * horoStepSum u a.1 b.1 := by
      unfold horoStepSum
      rw [Finset.mul_sum]
      have hcongr : ∑ j ∈ Finset.Ico a.1 b.1,
          W * (if h : j + 1 < k - 1 then (u ⟨j, by omega⟩ * u ⟨j + 1, h⟩)⁻¹ else 0) =
          ∑ j ∈ Finset.Ico a.1 b.1,
            ((if h : j + 1 < k - 1 then c ⟨j + 1, h⟩ else 0) -
             (if h : j < k - 1 then c ⟨j, h⟩ else 0)) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjb : j < b.1 := (Finset.mem_Ico.mp hj).2
        have hj1 : j + 1 < k - 1 := by omega
        have hj0 : j < k - 1 := by omega
        simp only [hj1, hj0, ↓reduceDIte]
        rw [← div_eq_mul_inv, hu_step_prod ⟨j, hj0⟩ ⟨j + 1, hj1⟩, ← hc_step_eq hj1]
      rw [hcongr]
      let f (m : ℕ) : ℝ := if h : m < k - 1 then c ⟨m, h⟩ else 0
      change c b - c a = ∑ j ∈ Finset.Ico a.1 b.1, (f (j + 1) - f j)
      have hsum_Ico : ∀ m : ℕ, a.1 ≤ m →
          (∑ j ∈ Finset.Ico a.1 m, (f (j + 1) - f j)) = f m - f a.1 := by
        intro m hm
        induction hm with
        | refl => simp
        | step hle ih =>
          rw [Finset.sum_Ico_succ_top hle, ih]; ring
      rw [hsum_Ico b.1 hab.le]
      simp only [f, a.2, b.2, ↓reduceDIte]
    have hle := hc_sub_sq a b hab
    rw [htel, ← hu_step_prod a b, div_eq_mul_inv] at hle
    exact le_of_mul_le_mul_left hle hW_pos
  -- Crossing index `r_c` with `c r_c ≤ 0 < c (r_c + 1)`:
  let S_le : Finset (Fin (k - 1)) := Finset.univ.filter fun t ↦ c t ≤ 0
  have hS_ne : S_le.Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc0_neg.le⟩⟩
  set r_c := S_le.max' hS_ne
  have hrc_le : c r_c ≤ 0 := (Finset.mem_filter.mp (Finset.max'_mem S_le hS_ne)).2
  have hrc_lt : r_c.1 + 1 < k - 1 := by
    by_contra hge
    have hrc_lt2 : r_c.1 < k - 1 := r_c.2
    have heq : r_c = ⟨k - 2, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [heq] at hrc_le; linarith
  have hrc1_pos : 0 < c ⟨r_c.1 + 1, hrc_lt⟩ := by
    by_contra hle
    push Not at hle
    have hmem : (⟨r_c.1 + 1, hrc_lt⟩ : Fin (k - 1)) ∈ S_le :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
    have hmax := Finset.le_max' S_le _ hmem
    have : r_c.1 + 1 ≤ r_c.1 := hmax
    omega
  have hab_lt1 : (-c r_c) * c ⟨r_c.1 + 1, hrc_lt⟩ < 1 := by
    have hcos_pos : 0 < Real.cos (g (r_c.1 + 1) / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [(hg_Ioo (r_c.1 + 1)).1, Real.pi_pos],
        by linarith [(hg_Ioo (r_c.1 + 1)).2]⟩
    have h1plus : 1 + c r_c * c ⟨r_c.1 + 1, hrc_lt⟩ =
        Real.cos (g (r_c.1 + 1) / 2) / (Real.cos (A r_c) * Real.cos (A ⟨r_c.1 + 1, hrc_lt⟩)) := by
      dsimp [c]; rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
      have hsub := Real.cos_sub (A ⟨r_c.1 + 1, hrc_lt⟩) (A r_c)
      have harg : A ⟨r_c.1 + 1, hrc_lt⟩ - A r_c = g (r_c.1 + 1) / 2 := by
        dsimp [A]; rw [← hβ_step hrc_lt]; ring
      rw [harg] at hsub
      field_simp [(hcosA_pos _).ne']; linarith
    have hpos : 0 < 1 + c r_c * c ⟨r_c.1 + 1, hrc_lt⟩ := by
      rw [h1plus]; exact div_pos hcos_pos (mul_pos (hcosA_pos _) (hcosA_pos _))
    linarith
  have hW_lt : W < u r_c ^ 2 + u ⟨r_c.1 + 1, hrc_lt⟩ ^ 2 := by
    refine dcg_crossing_index_W_lt (a := -c r_c) (b := c ⟨r_c.1 + 1, hrc_lt⟩)
      (by linarith) hrc1_pos hab_lt1 (hu_pos _) (hu_pos _) hW_pos ?_ ?_ ?_
    · rw [hu_step_prod, ← hc_step_eq hrc_lt]; ring
    · have : W / u r_c ^ 2 = d r_c := by
        dsimp [u]; rw [Real.sq_sqrt (div_pos hW_pos (hd_pos r_c)).le]
        field_simp [hW_pos.ne', (hd_pos r_c).ne']
      rw [this]; linarith [hd_lt r_c]
    · have : W / u ⟨r_c.1 + 1, hrc_lt⟩ ^ 2 = d ⟨r_c.1 + 1, hrc_lt⟩ := by
        dsimp [u]; rw [Real.sq_sqrt (div_pos hW_pos (hd_pos _)).le]
        field_simp [hW_pos.ne', (hd_pos _).ne']
      rw [this]; linarith [hd_lt ⟨r_c.1 + 1, hrc_lt⟩]
  have hfib_le := horocycle_chain_adj_sq_sum_le_fib (by omega : 2 ≤ k - 1) u hu_pos hu0 hulast
    hu_disj ⟨r_c.1, by omega⟩
  rw [show 2 * (k - 1) - 1 = 2 * k - 3 by omega] at hfib_le
  have hfib_ge2 : (2 : ℝ) ≤ (Nat.fib (2 * k - 3) : ℝ) :=
    Nat.cast_le.mpr (dcg_fib_two_mul_sub_three_ge_two hk)
  have hW_le : 1 + (ρ j₀)⁻¹ ≤ (Nat.fib (2 * k - 3) : ℝ) := hW_lt.le.trans hfib_le
  have hinv_le : r₀ / r j₀ ≤ (Nat.fib (2 * k - 3) : ℝ) - 1 := by
    have : (ρ j₀)⁻¹ = r₀ / r j₀ := by dsimp [ρ]; rw [inv_div]
    linarith
  exact (div_le_iff₀ (by linarith : 0 < (Nat.fib (2 * k - 3) : ℝ) - 1)).mpr
    (by have h := (div_le_iff₀ (hr j₀)).mp hinv_le; linarith)

/-- Explicit Fibonacci lower bound constant $x_{\min}(\delta_0, X)$ (`DCG eq:xmin-explicit`,
L716–719):
$$x_{\min}(\delta_0, X) := \frac{1}{2(F_{2\delta_0 - 3} - 1)} \min\!\left\{
  \frac{\sin(\pi / \delta_0)}{\sin^2(\pi / \delta_0) + (\delta_0 - 2)^2},\;
  \frac{X}{X^2 + (\delta_0 - 2)^2}\right\}.$$ -/
def xMinExplicit (δ₀ : ℕ) (X : ℝ) : ℝ :=
  (2 * ((Nat.fib (2 * δ₀ - 3) : ℝ) - 1))⁻¹ *
    min (Real.sin (Real.pi / (δ₀ : ℝ)) /
          (Real.sin (Real.pi / (δ₀ : ℝ)) ^ 2 + ((δ₀ : ℝ) - 2) ^ 2))
        (X / (X ^ 2 + ((δ₀ : ℝ) - 2) ^ 2))

-- tier: T1
theorem xMinExplicit_pos {δ₀ : ℕ} (hδ₀ : 3 ≤ δ₀) {X : ℝ} (hX : 0 < X) :
    0 < xMinExplicit δ₀ X := by
  unfold xMinExplicit
  have hfib : (2 : ℝ) ≤ (Nat.fib (2 * δ₀ - 3) : ℝ) :=
    Nat.cast_le.mpr (dcg_fib_two_mul_sub_three_ge_two hδ₀)
  have hδ_pos : (0 : ℝ) < (δ₀ : ℝ) := by positivity
  have hsin_pos : 0 < Real.sin (Real.pi / (δ₀ : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hδ_pos)
      (by
        rw [div_lt_iff₀ hδ_pos]
        have h3 : (3 : ℝ) ≤ (δ₀ : ℝ) := Nat.cast_le.mpr hδ₀
        nlinarith [Real.pi_pos])
  have h1 : 0 < Real.sin (Real.pi / (δ₀ : ℝ)) /
      (Real.sin (Real.pi / (δ₀ : ℝ)) ^ 2 + ((δ₀ : ℝ) - 2) ^ 2) :=
    div_pos hsin_pos (by positivity)
  have h2 : 0 < X / (X ^ 2 + ((δ₀ : ℝ) - 2) ^ 2) := div_pos hX (by positivity)
  exact mul_pos (inv_pos.mpr (by linarith)) (lt_min h1 h2)

-- tier: T1
/-- Monotonicity of `xMinExplicit k X` in the degree bound `3 ≤ k ≤ δ₀` (`DCG L769`). -/
theorem xMinExplicit_anti_k {k δ₀ : ℕ} (hk : 3 ≤ k) (hkδ : k ≤ δ₀) {X : ℝ} (hX : 0 < X) :
    xMinExplicit δ₀ X ≤ xMinExplicit k X := by
  have hstep : ∀ m : ℕ, 3 ≤ m → xMinExplicit (m + 1) X ≤ xMinExplicit m X := by
    intro m hm
    unfold xMinExplicit
    have hm_r : (3 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    have hm1_r : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    have hfib_m : (2 : ℝ) ≤ (Nat.fib (2 * m - 3) : ℝ) :=
      Nat.cast_le.mpr (dcg_fib_two_mul_sub_three_ge_two hm)
    have hfib_mono : (Nat.fib (2 * m - 3) : ℝ) ≤ (Nat.fib (2 * (m + 1) - 3) : ℝ) :=
      Nat.cast_le.mpr (Nat.fib_mono (by omega))
    have hpref : (2 * ((Nat.fib (2 * (m + 1) - 3) : ℝ) - 1))⁻¹ ≤
        (2 * ((Nat.fib (2 * m - 3) : ℝ) - 1))⁻¹ :=
      inv_anti₀ (by linarith) (by linarith)
    set s₁ := Real.sin (Real.pi / (m : ℝ))
    set s₂ := Real.sin (Real.pi / ((m + 1 : ℕ) : ℝ))
    have hs₁_pos : 0 < s₁ := Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by linarith))
      ((div_lt_iff₀ (by linarith : (0 : ℝ) < m)).mpr (by nlinarith [Real.pi_pos]))
    have hs₂_pos : 0 < s₂ := Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity))
      ((div_lt_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))).mpr
        (by rw [hm1_r]; nlinarith [Real.pi_pos]))
    have hs₂_le_s₁ : s₂ ≤ s₁ := by
      refine Real.strictMonoOn_sin.monotoneOn ?_ ?_ ?_
      · refine ⟨by linarith [div_pos Real.pi_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)),
          Real.pi_pos], ?_⟩
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2), hm1_r]
        nlinarith [Real.pi_pos]
      · refine ⟨by linarith [div_pos Real.pi_pos (by linarith : (0 : ℝ) < m), Real.pi_pos], ?_⟩
        rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
        nlinarith [Real.pi_pos]
      · exact div_le_div_of_nonneg_left Real.pi_pos.le (by linarith) (by rw [hm1_r]; linarith)
    have hs₁_le1 : s₁ ≤ 1 := Real.sin_le_one _
    have hbranch1 : s₂ / (s₂ ^ 2 + (((m + 1 : ℕ) : ℝ) - 2) ^ 2) ≤
        s₁ / (s₁ ^ 2 + ((m : ℝ) - 2) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity), hm1_r]
      have h1 : s₂ * (((m : ℝ) + 1 - 2) ^ 2 - ((m : ℝ) - 2) ^ 2) =
          s₂ * (2 * (m : ℝ) - 3) := by ring
      have hdiff : s₁ * (s₂ ^ 2 + ((m : ℝ) + 1 - 2) ^ 2) - s₂ * (s₁ ^ 2 + ((m : ℝ) - 2) ^ 2) =
          (s₁ - s₂) * (((m : ℝ) - 2) ^ 2 - s₁ * s₂) + s₁ * (2 * (m : ℝ) - 3) := by ring
      have hnn1 : 0 ≤ (s₁ - s₂) * (((m : ℝ) - 2) ^ 2 - s₁ * s₂) :=
        mul_nonneg (by linarith) (by nlinarith)
      have hnn2 : 0 ≤ s₁ * (2 * (m : ℝ) - 3) := mul_nonneg hs₁_pos.le (by linarith)
      linarith
    have hbranch2 : X / (X ^ 2 + (((m + 1 : ℕ) : ℝ) - 2) ^ 2) ≤
        X / (X ^ 2 + ((m : ℝ) - 2) ^ 2) := by
      refine div_le_div_of_nonneg_left hX.le (by positivity) ?_
      rw [hm1_r]; nlinarith
    have hmin_le : min (s₂ / (s₂ ^ 2 + (((m + 1 : ℕ) : ℝ) - 2) ^ 2))
          (X / (X ^ 2 + (((m + 1 : ℕ) : ℝ) - 2) ^ 2)) ≤
        min (s₁ / (s₁ ^ 2 + ((m : ℝ) - 2) ^ 2)) (X / (X ^ 2 + ((m : ℝ) - 2) ^ 2)) :=
      min_le_min hbranch1 hbranch2
    have hmin_nn : 0 ≤ min (s₂ / (s₂ ^ 2 + (((m + 1 : ℕ) : ℝ) - 2) ^ 2))
        (X / (X ^ 2 + (((m + 1 : ℕ) : ℝ) - 2) ^ 2)) :=
      le_min (div_pos hs₂_pos (by positivity)).le (div_pos hX (by positivity)).le
    exact mul_le_mul hpref hmin_le hmin_nn (inv_nonneg.mpr (by linarith))
  induction hkδ with
  | refl => exact le_rfl
  | step hle ih => exact (hstep _ (hk.trans hle)).trans ih

-- tier: T1
/-- Algebraic chordal-distance identity for two circles of radii `R₁, R₂ > 0` externally tangent
to a circle of radius `r₀ > 0` at polar angles `α₁, α₂`. -/
theorem horocycle_inv_dist_id {r₀ R₁ R₂ : ℝ} (hr₀ : 0 < r₀) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (α₁ α₂ : ℝ) :
    ‖(((r₀ + R₁ : ℝ) : ℂ) * Complex.exp ((α₁ : ℂ) * Complex.I)) -
        (((r₀ + R₂ : ℝ) : ℂ) * Complex.exp ((α₂ : ℂ) * Complex.I))‖ ^ 2 - (R₁ + R₂) ^ 2 =
      4 * (r₀ + R₁) * (r₀ + R₂) *
        (Real.sin ((α₂ - α₁) / 2) ^ 2 - (R₁ / (r₀ + R₁)) * (R₂ / (r₀ + R₂))) := by
  rw [← Complex.normSq_eq_norm_sq]
  have hscale : ((r₀ + R₁ : ℝ) : ℂ) * Complex.exp ((α₁ : ℂ) * Complex.I) -
      ((r₀ + R₂ : ℝ) : ℂ) * Complex.exp ((α₂ : ℂ) * Complex.I) =
      ((r₀ : ℝ) : ℂ) * (((1 - (-(R₁ / r₀)) : ℝ) : ℂ) * Complex.exp ((α₁ : ℂ) * Complex.I) -
        ((1 - (-(R₂ / r₀)) : ℝ) : ℂ) * Complex.exp ((α₂ : ℂ) * Complex.I)) := by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr₀.ne']; ring
  rw [hscale, map_mul, Complex.normSq_ofReal]
  have hns := CanonicalMidsphere3.normSq_sub_stereoCenters_sub_sq (-(R₁ / r₀)) (-(R₂ / r₀)) α₁ α₂
  have hRa_pos : 0 < r₀ + R₁ := add_pos hr₀ hR₁
  have hRb_pos : 0 < r₀ + R₂ := add_pos hr₀ hR₂
  have hns_val : Complex.normSq
        (((1 - (-(R₁ / r₀)) : ℝ) : ℂ) * Complex.exp ((α₁ : ℂ) * Complex.I) -
          ((1 - (-(R₂ / r₀)) : ℝ) : ℂ) * Complex.exp ((α₂ : ℂ) * Complex.I)) =
      (-(R₁ / r₀) + -(R₂ / r₀)) ^ 2 +
        4 * (1 - -(R₁ / r₀)) * (1 - -(R₂ / r₀)) * Real.sin ((α₂ - α₁) / 2) ^ 2 -
        4 * (-(R₁ / r₀)) * (-(R₂ / r₀)) := by linarith
  rw [hns_val]
  field_simp [hr₀.ne', hRa_pos.ne', hRb_pos.ne']; ring

-- tier: T1
/-- Half-angle sine-squared identities for `arctan` polar coordinates in the inverted horocycle
ring (`H_ε > 0`). -/
theorem horocycle_inv_sin_identities {Hε x₀ a b : ℝ} (hHε : 0 < Hε) :
    Real.sin ((Real.pi / 2 + 2 * Real.arctan ((a - x₀) / Hε) - -(Real.pi / 2)) / 2) ^ 2 =
      Hε ^ 2 / ((a - x₀) ^ 2 + Hε ^ 2) ∧
    Real.sin ((Real.pi / 2 + 2 * Real.arctan ((b - x₀) / Hε) -
        (Real.pi / 2 + 2 * Real.arctan ((a - x₀) / Hε))) / 2) ^ 2 =
      (b - a) ^ 2 * Hε ^ 2 / (((a - x₀) ^ 2 + Hε ^ 2) * ((b - x₀) ^ 2 + Hε ^ 2)) := by
  set ta := (a - x₀) / Hε
  set tb := (b - x₀) / Hε
  constructor
  · rw [show (Real.pi / 2 + 2 * Real.arctan ta - -(Real.pi / 2)) / 2 =
        Real.arctan ta + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two, Real.cos_arctan, div_pow, one_pow,
      Real.sq_sqrt (by positivity : 0 ≤ 1 + ta ^ 2)]
    dsimp [ta]; field_simp [hHε.ne', (by positivity : (a - x₀) ^ 2 + Hε ^ 2 ≠ 0)]; ring
  · rw [show (Real.pi / 2 + 2 * Real.arctan tb - (Real.pi / 2 + 2 * Real.arctan ta)) / 2 =
        Real.arctan tb - Real.arctan ta by ring,
      Real.sin_sub, Real.sin_arctan, Real.sin_arctan, Real.cos_arctan, Real.cos_arctan]
    have hsqa : Real.sqrt (1 + ta ^ 2) ^ 2 = 1 + ta ^ 2 := Real.sq_sqrt (by positivity)
    have hsqb : Real.sqrt (1 + tb ^ 2) ^ 2 = 1 + tb ^ 2 := Real.sq_sqrt (by positivity)
    have hnum_eq : tb / Real.sqrt (1 + tb ^ 2) * (1 / Real.sqrt (1 + ta ^ 2)) -
          (1 / Real.sqrt (1 + tb ^ 2)) * (ta / Real.sqrt (1 + ta ^ 2)) =
        (tb - ta) / (Real.sqrt (1 + ta ^ 2) * Real.sqrt (1 + tb ^ 2)) := by
      have hpa : Real.sqrt (1 + ta ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hpb : Real.sqrt (1 + tb ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hpa, hpb]
    rw [hnum_eq, div_pow, mul_pow, hsqa, hsqb]
    dsimp [ta, tb]
    field_simp [hHε.ne', (by positivity : (a - x₀) ^ 2 + Hε ^ 2 ≠ 0),
      (by positivity : (b - x₀) ^ 2 + Hε ^ 2 ≠ 0)]
    ring

-- tier: T2
/-- Fixed-`ε` Möbius inversion step for `horocycle_strip_diam_lower_via_ring_lemma`: inverting the
horocycle strip `{0 ≤ Im w ≤ H}` about `p_ε = (c 0 + c 1)/2 + i(H - ε)` produces a closed tangent
`k`-ring surrounding `C₀`, yielding the explicit `ε`-perturbed Fibonacci lower bound on `d j`. -/
theorem horocycle_strip_diam_eps_bound {k : ℕ} (hk : 3 ≤ k) {H : ℝ} (hH : 0 < H)
    (c d : Fin (k - 1) → ℝ) (hc_mono : StrictMono c)
    (hd_pos : ∀ j, 0 < d j) (hd_le : ∀ j, d j ≤ H)
    (hd0 : d ⟨0, by omega⟩ = H) (hdlast : d ⟨k - 2, by omega⟩ = H)
    (hdisj : ∀ a b : Fin (k - 1), a < b → Real.sqrt (d a * d b) ≤ c b - c a)
    (hadj : ∀ {j : ℕ} (hj : j + 1 < k - 1),
      c ⟨j + 1, hj⟩ - c ⟨j, by omega⟩ = Real.sqrt (d ⟨j, by omega⟩ * d ⟨j + 1, hj⟩))
    {ε : ℝ} (hε_pos : 0 < ε) (hε_H : ε < H / 2) (hε_d1 : ε < d ⟨1, by omega⟩ / 4) :
    ∀ j : Fin (k - 1),
      ((Nat.fib (2 * k - 3) : ℝ) - 1)⁻¹ ≤
        (H - ε) * d j /
          ((c j - (c ⟨0, by omega⟩ + c ⟨1, by omega⟩) / 2) ^ 2 + (H - ε) * (H - ε - d j)) := by
  set x₀ : ℝ := (c ⟨0, by omega⟩ + c ⟨1, by omega⟩) / 2
  have hc10 : c ⟨1, by omega⟩ - c ⟨0, by omega⟩ = Real.sqrt (H * d ⟨1, by omega⟩) := by
    have h := hadj (j := 0) (by omega); rwa [hd0] at h
  have hcx_sq_ge : ∀ j : Fin (k - 1), H * d ⟨1, by omega⟩ / 4 ≤ (c j - x₀) ^ 2 := by
    intro j
    have h0_eq : c ⟨0, by omega⟩ - x₀ = -Real.sqrt (H * d ⟨1, by omega⟩) / 2 := by
      dsimp [x₀]; linarith
    have h1_eq : c ⟨1, by omega⟩ - x₀ = Real.sqrt (H * d ⟨1, by omega⟩) / 2 := by
      dsimp [x₀]; linarith
    by_cases hj0 : j.1 = 0
    · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, h0_eq]
      rw [show (-Real.sqrt (H * d ⟨1, by omega⟩) / 2) ^ 2 =
        Real.sqrt (H * d ⟨1, by omega⟩) ^ 2 / 4 by ring,
        Real.sq_sqrt (mul_pos hH (hd_pos _)).le]
    · have h1_le : c ⟨1, by omega⟩ ≤ c j :=
        hc_mono.monotone (Fin.mk_le_mk.mpr (by omega))
      have hnn : 0 ≤ Real.sqrt (H * d ⟨1, by omega⟩) / 2 := by positivity
      have hle : Real.sqrt (H * d ⟨1, by omega⟩) / 2 ≤ c j - x₀ := by linarith
      have hsq : (Real.sqrt (H * d ⟨1, by omega⟩) / 2) ^ 2 ≤ (c j - x₀) ^ 2 := by nlinarith
      rw [div_pow, Real.sq_sqrt (mul_pos hH (hd_pos _)).le] at hsq
      linarith
  have hHε_pos : 0 < H - ε := by linarith
  have hden_pos : ∀ j : Fin (k - 1), 0 < (c j - x₀) ^ 2 + (H - ε) * (H - ε - d j) := fun j ↦ by
    have h1 := hcx_sq_ge j
    have h2 : -ε * H ≤ (H - ε) * (H - ε - d j) := by
      have hle : -ε ≤ H - ε - d j := by linarith [hd_le j]
      nlinarith [hd_pos j]
    nlinarith
  let r₀ : ℝ := (2 * (H - ε))⁻¹
  have hr₀_pos : 0 < r₀ := inv_pos.mpr (by positivity)
  let t (j : Fin (k - 1)) : ℝ := (c j - x₀) / (H - ε)
  have ht_mono : StrictMono t := fun a b hab ↦
    div_lt_div_of_pos_right (sub_lt_sub_right (hc_mono hab) x₀) hHε_pos
  have ht0_eq : t ⟨0, by omega⟩ = -Real.sqrt (H * d ⟨1, by omega⟩) / (2 * (H - ε)) := by
    dsimp [t, x₀]
    rw [show (c ⟨0, by omega⟩ - (c ⟨0, by omega⟩ + c ⟨1, by omega⟩) / 2) =
      -(c ⟨1, by omega⟩ - c ⟨0, by omega⟩) / 2 by ring, hc10, div_div]
  have ht1_eq : t ⟨1, by omega⟩ = Real.sqrt (H * d ⟨1, by omega⟩) / (2 * (H - ε)) := by
    dsimp [t, x₀]
    rw [show (c ⟨1, by omega⟩ - (c ⟨0, by omega⟩ + c ⟨1, by omega⟩) / 2) =
      (c ⟨1, by omega⟩ - c ⟨0, by omega⟩) / 2 by ring, hc10, div_div]
  have ht0_neg : t ⟨0, by omega⟩ < 0 := by
    rw [ht0_eq]; exact div_neg_of_neg_of_pos
      (neg_lt_zero.mpr (Real.sqrt_pos.mpr (mul_pos hH (hd_pos _)))) (by positivity)
  have ht1_pos : 0 < t ⟨1, by omega⟩ := by
    rw [ht1_eq]; exact div_pos (Real.sqrt_pos.mpr (mul_pos hH (hd_pos _))) (by positivity)
  have ht1_lt1 : t ⟨1, by omega⟩ < 1 := by
    rw [ht1_eq, div_lt_one (by positivity)]
    have hsq : H * d ⟨1, by omega⟩ < (2 * (H - ε)) ^ 2 := by nlinarith [hd_le ⟨1, by omega⟩]
    calc Real.sqrt (H * d ⟨1, by omega⟩) < Real.sqrt ((2 * (H - ε)) ^ 2) :=
          Real.sqrt_lt_sqrt (mul_pos hH (hd_pos _)).le hsq
      _ = 2 * (H - ε) := Real.sqrt_sq (by linarith)
  let α (m : Fin k) : ℝ :=
    if h : m.1 = 0 then -(Real.pi / 2)
    else Real.pi / 2 + 2 * Real.arctan (t ⟨m.1 - 1, by omega⟩)
  have hα0 : α ⟨0, by omega⟩ = -(Real.pi / 2) := rfl
  have hα_succ : ∀ j : Fin (k - 1),
      α ⟨j.1 + 1, by omega⟩ = Real.pi / 2 + 2 * Real.arctan (t j) := fun j ↦ by
    dsimp only [α]
    rw [dite_eq_right_of_eq_false (eq_false (Nat.succ_ne_zero j.1))]
    have hidx : (⟨j.1 + 1 - 1, by omega⟩ : Fin (k - 1)) = j := Fin.ext (by dsimp)
    rw [hidx]
  let R (m : Fin k) : ℝ :=
    if h : m.1 = 0 then (2 * ε)⁻¹
    else (d ⟨m.1 - 1, by omega⟩ / 2) /
      ((c ⟨m.1 - 1, by omega⟩ - x₀) ^ 2 + (H - ε) * (H - ε - d ⟨m.1 - 1, by omega⟩))
  have hR0 : R ⟨0, by omega⟩ = (2 * ε)⁻¹ := rfl
  have hR_succ : ∀ j : Fin (k - 1),
      R ⟨j.1 + 1, by omega⟩ =
        (d j / 2) / ((c j - x₀) ^ 2 + (H - ε) * (H - ε - d j)) := fun j ↦ by
    dsimp only [R]
    rw [dite_eq_right_of_eq_false (eq_false (Nat.succ_ne_zero j.1))]
    have hidx : (⟨j.1 + 1 - 1, by omega⟩ : Fin (k - 1)) = j := Fin.ext (by dsimp)
    rw [hidx]
  let Z (m : Fin k) : ℂ := ((r₀ + R m : ℝ) : ℂ) * Complex.exp ((α m : ℂ) * Complex.I)
  have hR_pos : ∀ m : Fin k, 0 < R m := fun m ↦ by
    dsimp [R]; split_ifs with hm
    · exact inv_pos.mpr (by positivity)
    · exact div_pos (half_pos (hd_pos _)) (hden_pos _)
  have hα_mono : StrictMono α := by
    intro a b hab
    dsimp [α]; split_ifs with ha hb
    · omega
    · linarith [Real.neg_pi_div_two_lt_arctan (t ⟨b.1 - 1, by omega⟩)]
    · omega
    · have hlt_fin : (⟨a.1 - 1, by omega⟩ : Fin (k - 1)) < ⟨b.1 - 1, by omega⟩ :=
        Fin.mk_lt_mk.mpr (by omega)
      have hlt := Real.arctan_strictMono (ht_mono hlt_fin)
      linarith
  have hα_span : α ⟨k - 1, by omega⟩ - α ⟨0, by omega⟩ < 2 * Real.pi := by
    have hlast : (⟨k - 1, by omega⟩ : Fin k) = ⟨(k - 2) + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hlast, hα_succ ⟨k - 2, by omega⟩, hα0]
    linarith [Real.arctan_lt_pi_div_two (t ⟨k - 2, by omega⟩)]
  have hgap_lt_pi : ∀ m : Fin k,
      (if h : m.1 + 1 < k then α ⟨m.1 + 1, h⟩ - α m
       else α ⟨0, by omega⟩ + 2 * Real.pi - α m) < Real.pi := by
    intro m
    split_ifs with hm
    · by_cases hm0 : m.1 = 0
      · have hαm : α m = -(Real.pi / 2) := by rw [show m = ⟨0, by omega⟩ from Fin.ext hm0, hα0]
        have hαm1 : α ⟨m.1 + 1, hm⟩ = Real.pi / 2 + 2 * Real.arctan (t ⟨0, by omega⟩) := by
          rw [show (⟨m.1 + 1, hm⟩ : Fin k) = ⟨(0 : ℕ) + 1, by omega⟩ from Fin.ext (by dsimp; omega),
            hα_succ ⟨0, by omega⟩]
        rw [hαm, hαm1]
        have hlt0 : Real.arctan (t ⟨0, by omega⟩) < 0 := by
          rw [← Real.arctan_zero]; exact Real.arctan_strictMono ht0_neg
        linarith
      · by_cases hm1 : m.1 = 1
        · have hαm : α m = Real.pi / 2 + 2 * Real.arctan (t ⟨0, by omega⟩) := by
            rw [show m = ⟨(0 : ℕ) + 1, by omega⟩ from Fin.ext (by dsimp; omega),
              hα_succ ⟨0, by omega⟩]
          have hαm1 : α ⟨m.1 + 1, hm⟩ = Real.pi / 2 + 2 * Real.arctan (t ⟨1, by omega⟩) := by
            rw [show (⟨m.1 + 1, hm⟩ : Fin k) = ⟨(1 : ℕ) + 1, by omega⟩ from
                Fin.ext (by dsimp; omega),
              hα_succ ⟨1, by omega⟩]
          rw [hαm, hαm1]
          have hneg : t ⟨0, by omega⟩ = -t ⟨1, by omega⟩ := by rw [ht0_eq, ht1_eq]; ring
          rw [hneg, Real.arctan_neg]
          have hlt4 : Real.arctan (t ⟨1, by omega⟩) < Real.pi / 4 := by
            rw [← Real.arctan_one]; exact Real.arctan_strictMono ht1_lt1
          linarith
        · have hαm : α m = Real.pi / 2 + 2 * Real.arctan (t ⟨m.1 - 1, by omega⟩) := by
            dsimp only [α]; rw [dite_eq_right_of_eq_false (eq_false hm0)]
          have hαm1 : α ⟨m.1 + 1, hm⟩ = Real.pi / 2 + 2 * Real.arctan (t ⟨m.1, by omega⟩) :=
            hα_succ ⟨m.1, by omega⟩
          rw [hαm, hαm1]
          have ht_ge : t ⟨1, by omega⟩ ≤ t ⟨m.1 - 1, by omega⟩ :=
            ht_mono.monotone (Fin.mk_le_mk.mpr (by omega))
          have hpos_a : 0 < Real.arctan (t ⟨m.1 - 1, by omega⟩) := by
            rw [← Real.arctan_zero]; exact Real.arctan_strictMono (ht1_pos.trans_le ht_ge)
          linarith [Real.arctan_lt_pi_div_two (t ⟨m.1, by omega⟩)]
    · have hαm : α m = Real.pi / 2 + 2 * Real.arctan (t ⟨m.1 - 1, by omega⟩) := by
        dsimp only [α]; rw [dite_eq_right_of_eq_false (eq_false (by omega))]
      rw [hαm, hα0]
      have ht_ge : t ⟨1, by omega⟩ ≤ t ⟨m.1 - 1, by omega⟩ :=
        ht_mono.monotone (Fin.mk_le_mk.mpr (by omega))
      have hpos_a : 0 < Real.arctan (t ⟨m.1 - 1, by omega⟩) := by
        rw [← Real.arctan_zero]; exact Real.arctan_strictMono (ht1_pos.trans_le ht_ge)
      linarith
  have hR0_rat : R ⟨0, by omega⟩ / (r₀ + R ⟨0, by omega⟩) = (H - ε) / H := by
    rw [hR0]; dsimp only [r₀]
    have hden_ne : (2 * (H - ε))⁻¹ + (2 * ε)⁻¹ ≠ 0 := by positivity
    field_simp [hHε_pos.ne', hε_pos.ne', hH.ne', hden_ne]; ring
  have hRj_rat : ∀ j : Fin (k - 1),
      R ⟨j.1 + 1, by omega⟩ / (r₀ + R ⟨j.1 + 1, by omega⟩) =
        (H - ε) * d j / ((c j - x₀) ^ 2 + (H - ε) ^ 2) := by
    intro j
    have hDj : 0 < (c j - x₀) ^ 2 + (H - ε) * (H - ε - d j) := hden_pos j
    have hsum_pos : 0 < (c j - x₀) ^ 2 + (H - ε) ^ 2 := by positivity
    rw [hR_succ j]; dsimp only [r₀]
    have htot : (2 * (H - ε))⁻¹ + d j / 2 / ((c j - x₀) ^ 2 + (H - ε) * (H - ε - d j)) =
        ((c j - x₀) ^ 2 + (H - ε) ^ 2) /
          (2 * (H - ε) * ((c j - x₀) ^ 2 + (H - ε) * (H - ε - d j))) := by
      field_simp [hHε_pos.ne', hDj.ne']; ring
    rw [htot]
    field_simp [hHε_pos.ne', hDj.ne', hsum_pos.ne']
  have hdist_id : ∀ a b : Fin k,
      ‖Z a - Z b‖ ^ 2 - (R a + R b) ^ 2 =
        4 * (r₀ + R a) * (r₀ + R b) *
          (Real.sin ((α b - α a) / 2) ^ 2 -
            (R a / (r₀ + R a)) * (R b / (r₀ + R b))) :=
    fun a b ↦ horocycle_inv_dist_id hr₀_pos (hR_pos a) (hR_pos b) (α a) (α b)
  have hsin0_sq : ∀ j : Fin (k - 1),
      Real.sin ((α ⟨j.1 + 1, by omega⟩ - α ⟨0, by omega⟩) / 2) ^ 2 =
        (H - ε) ^ 2 / ((c j - x₀) ^ 2 + (H - ε) ^ 2) := fun j ↦ by
    rw [hα_succ j, hα0]
    exact (horocycle_inv_sin_identities (x₀ := x₀) (a := c j) (b := c j) hHε_pos).1
  have hsinjj_sq : ∀ a b : Fin (k - 1),
      Real.sin ((α ⟨b.1 + 1, by omega⟩ - α ⟨a.1 + 1, by omega⟩) / 2) ^ 2 =
        (c b - c a) ^ 2 * (H - ε) ^ 2 /
          (((c a - x₀) ^ 2 + (H - ε) ^ 2) * ((c b - x₀) ^ 2 + (H - ε) ^ 2)) := fun a b ↦ by
    rw [hα_succ a, hα_succ b]
    exact (horocycle_inv_sin_identities (x₀ := x₀) (a := c a) (b := c b) hHε_pos).2
  -- Verify pairwise disjointness `hZ_disj` and cyclic tangency `hZ_adj`:
  have hZ_disj : ∀ a b : Fin k, a ≠ b → R a + R b ≤ ‖Z a - Z b‖ := by
    have hsym : ∀ a b : Fin k, a < b → R a + R b ≤ ‖Z a - Z b‖ := by
      intro a b hab
      suffices hsq : 0 ≤ ‖Z a - Z b‖ ^ 2 - (R a + R b) ^ 2 by
        nlinarith [norm_nonneg (Z a - Z b), hR_pos a, hR_pos b]
      rw [hdist_id]
      have hRa_pos := hR_pos a
      have hRb_pos := hR_pos b
      refine mul_nonneg (by positivity) ?_
      by_cases ha0 : a.1 = 0
      · have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
        have hb_eq : b = ⟨(b.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        set jb : Fin (k - 1) := ⟨b.1 - 1, by omega⟩
        rw [ha_eq, hb_eq, hsin0_sq jb, hR0_rat, hRj_rat jb]
        have hsub : (H - ε) ^ 2 / ((c jb - x₀) ^ 2 + (H - ε) ^ 2) -
            (H - ε) / H * ((H - ε) * d jb / ((c jb - x₀) ^ 2 + (H - ε) ^ 2)) =
            (H - ε) ^ 2 * (H - d jb) / (H * ((c jb - x₀) ^ 2 + (H - ε) ^ 2)) := by
          field_simp [hH.ne', (by positivity : (c jb - x₀) ^ 2 + (H - ε) ^ 2 ≠ 0)]
        rw [hsub]
        exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hd_le jb])) (by positivity)
      · set ja : Fin (k - 1) := ⟨a.1 - 1, by omega⟩
        set jb : Fin (k - 1) := ⟨b.1 - 1, by omega⟩
        have ha_eq : a = ⟨ja.1 + 1, by omega⟩ := Fin.ext (by dsimp [ja]; omega)
        have hb_eq : b = ⟨jb.1 + 1, by omega⟩ := Fin.ext (by dsimp [jb]; omega)
        rw [ha_eq, hb_eq, hsinjj_sq ja jb, hRj_rat ja, hRj_rat jb]
        have hdiff_ge : d ja * d jb ≤ (c jb - c ja) ^ 2 := by
          have h := hdisj ja jb (Fin.mk_lt_mk.mpr (by omega))
          have hsq := sq_le_sq' (by linarith [Real.sqrt_nonneg (d ja * d jb), h]) h
          rwa [Real.sq_sqrt (mul_pos (hd_pos ja) (hd_pos jb)).le] at hsq
        have hsub : (c jb - c ja) ^ 2 * (H - ε) ^ 2 /
              (((c ja - x₀) ^ 2 + (H - ε) ^ 2) * ((c jb - x₀) ^ 2 + (H - ε) ^ 2)) -
            (H - ε) * d ja / ((c ja - x₀) ^ 2 + (H - ε) ^ 2) *
              ((H - ε) * d jb / ((c jb - x₀) ^ 2 + (H - ε) ^ 2)) =
            ((c jb - c ja) ^ 2 - d ja * d jb) * (H - ε) ^ 2 /
              (((c ja - x₀) ^ 2 + (H - ε) ^ 2) * ((c jb - x₀) ^ 2 + (H - ε) ^ 2)) := by
          field_simp [(by positivity : (c ja - x₀) ^ 2 + (H - ε) ^ 2 ≠ 0),
            (by positivity : (c jb - x₀) ^ 2 + (H - ε) ^ 2 ≠ 0)]
        rw [hsub]
        exact div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by positivity)
    intro a b hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact hsym a b h
    · rw [add_comm, norm_sub_rev]; exact hsym b a h
  have hZ_adj : ∀ m : Fin k,
      let nxt : Fin k := ⟨(m.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
      ‖Z m - Z nxt‖ = R m + R nxt := by
    intro m
    dsimp only
    set nxt : Fin k := ⟨(m.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
    suffices h0 : ‖Z m - Z nxt‖ ^ 2 - (R m + R nxt) ^ 2 = 0 by
      have hsq : ‖Z m - Z nxt‖ ^ 2 = (R m + R nxt) ^ 2 := by linarith
      exact (sq_eq_sq₀ (norm_nonneg _) (by linarith [hR_pos m, hR_pos nxt])).mp hsq
    rw [hdist_id]
    suffices hzero : Real.sin ((α nxt - α m) / 2) ^ 2 -
        (R m / (r₀ + R m)) * (R nxt / (r₀ + R nxt)) = 0 by rw [hzero, mul_zero]
    by_cases hm0 : m.1 = 0
    · have hm_eq : m = ⟨0, by omega⟩ := Fin.ext hm0
      have hnxt_eq : nxt = ⟨(0 : ℕ) + 1, by omega⟩ := by
        apply Fin.ext; dsimp [nxt]; rw [hm0, Nat.mod_eq_of_lt (by omega)]
      rw [hm_eq, hnxt_eq, hsin0_sq ⟨0, by omega⟩, hR0_rat, hRj_rat ⟨0, by omega⟩, hd0]
      have hne0 : (c ⟨0, by omega⟩ - x₀) ^ 2 + (H - ε) ^ 2 ≠ 0 := by positivity
      field_simp [hH.ne', hne0]; ring
    · by_cases hml : m.1 + 1 = k
      · have hm_eq : m = ⟨(k - 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hnxt_eq : nxt = ⟨0, by omega⟩ := by
          apply Fin.ext; dsimp [nxt]; rw [hml, Nat.mod_self]
        rw [hm_eq, hnxt_eq, show (α ⟨0, by omega⟩ - α ⟨(k - 2) + 1, by omega⟩) / 2 =
            -((α ⟨(k - 2) + 1, by omega⟩ - α ⟨0, by omega⟩) / 2) by ring,
          Real.sin_neg, neg_sq, hsin0_sq ⟨k - 2, by omega⟩, hR0_rat,
          hRj_rat ⟨k - 2, by omega⟩, hdlast]
        have hnel : (c ⟨k - 2, by omega⟩ - x₀) ^ 2 + (H - ε) ^ 2 ≠ 0 := by positivity
        field_simp [hH.ne', hnel]; ring
      · set jm : Fin (k - 1) := ⟨m.1 - 1, by omega⟩
        set jn : Fin (k - 1) := ⟨m.1, by omega⟩
        have hm_eq : m = ⟨jm.1 + 1, by omega⟩ := Fin.ext (by dsimp [jm]; omega)
        have hnxt_eq : nxt = ⟨jn.1 + 1, by omega⟩ := by
          apply Fin.ext; dsimp [nxt, jn]; rw [Nat.mod_eq_of_lt (by omega)]
        rw [hm_eq, hnxt_eq, hsinjj_sq jm jn, hRj_rat jm, hRj_rat jn]
        have hstep : (c jn - c jm) ^ 2 = d jm * d jn := by
          have hjm_lt : jm.1 + 1 < k - 1 := by change m.1 - 1 + 1 < k - 1; omega
          have h := hadj (j := jm.1) hjm_lt
          have hjn_eq : (⟨jm.1 + 1, hjm_lt⟩ : Fin (k - 1)) = jn :=
            Fin.ext (by change m.1 - 1 + 1 = m.1; omega)
          rw [hjn_eq] at h
          rw [h, Real.sq_sqrt (mul_pos (hd_pos jm) (hd_pos jn)).le]
        rw [hstep]
        have hnem : (c jm - x₀) ^ 2 + (H - ε) ^ 2 ≠ 0 := by positivity
        have hnen : (c jn - x₀) ^ 2 + (H - ε) ^ 2 ≠ 0 := by positivity
        field_simp [hnem, hnen]; ring
  -- Apply `thm_hansen_aharonov_euclidean_ring_lemma`!
  have hHA := thm_hansen_aharonov_euclidean_ring_lemma hk (z₀ := 0) hr₀_pos Z R hR_pos α hα_mono
    hα_span hgap_lt_pi (fun m ↦ by simp [Z]) hZ_disj hZ_adj
  intro j
  have hj_lb := hHA ⟨j.1 + 1, by omega⟩
  rw [hR_succ j] at hj_lb
  dsimp only [r₀] at hj_lb
  have hfib_ge2 : (2 : ℝ) ≤ (Nat.fib (2 * k - 3) : ℝ) :=
    Nat.cast_le.mpr (dcg_fib_two_mul_sub_three_ge_two hk)
  have hF1_pos : 0 < (Nat.fib (2 * k - 3) : ℝ) - 1 := by linarith
  have h1 : (2 * (H - ε))⁻¹ / ((Nat.fib (2 * k - 3) : ℝ) - 1) *
      ((c j - x₀) ^ 2 + (H - ε) * (H - ε - d j)) ≤ d j / 2 :=
    (le_div_iff₀ (hden_pos j)).mp hj_lb
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * (H - ε))
  have hlhs : 2 * (H - ε) * ((2 * (H - ε))⁻¹ / ((Nat.fib (2 * k - 3) : ℝ) - 1) *
      ((c j - x₀) ^ 2 + (H - ε) * (H - ε - d j))) =
      ((Nat.fib (2 * k - 3) : ℝ) - 1)⁻¹ * ((c j - x₀) ^ 2 + (H - ε) * (H - ε - d j)) := by
    field_simp [hHε_pos.ne', hF1_pos.ne']
  have hrhs : 2 * (H - ε) * (d j / 2) = (H - ε) * d j := by ring
  rw [hlhs, hrhs] at h2
  exact (le_div_iff₀ (hden_pos j)).mpr h2

-- tier: T2
/-- **Horocycle Strip Diameter Lower Bound via Möbius Inversion & Hansen–Aharonov Ring Lemma**:
for any chain of `k - 1` pairwise interior-disjoint horocycle disks `D_j` of diameters
`0 < d j ≤ H` (`d 0 = d (k - 2) = H`) in the strip `{0 ≤ Im w ≤ H}` tangent to `ℝ` at
`c 0 < c 1 < ... < c (k - 2)` with `c b - c a ≥ √(d a * d b)` (equality for adjacent `b = a + 1`),
letting `ε → 0⁺` in `horocycle_strip_diam_eps_bound` yields `d j ≥ H / (2 (F_{2k - 3} - 1))`. -/
theorem horocycle_strip_diam_lower_via_ring_lemma {k : ℕ} (hk : 3 ≤ k) {H : ℝ} (hH : 0 < H)
    (c d : Fin (k - 1) → ℝ) (hc_mono : StrictMono c)
    (hd_pos : ∀ j, 0 < d j) (hd_le : ∀ j, d j ≤ H)
    (hd0 : d ⟨0, by omega⟩ = H) (hdlast : d ⟨k - 2, by omega⟩ = H)
    (hdisj : ∀ a b : Fin (k - 1), a < b → Real.sqrt (d a * d b) ≤ c b - c a)
    (hadj : ∀ {j : ℕ} (hj : j + 1 < k - 1),
      c ⟨j + 1, hj⟩ - c ⟨j, by omega⟩ = Real.sqrt (d ⟨j, by omega⟩ * d ⟨j + 1, hj⟩)) :
    ∀ j : Fin (k - 1), H / (2 * ((Nat.fib (2 * k - 3) : ℝ) - 1)) ≤ d j := by
  set x₀ : ℝ := (c ⟨0, by omega⟩ + c ⟨1, by omega⟩) / 2
  -- Let `ε → 0⁺` in `horocycle_strip_diam_eps_bound` to get `H / (2 * (F_{2k - 3} - 1)) ≤ d j`:
  intro j
  have hfib_ge2 : (2 : ℝ) ≤ (Nat.fib (2 * k - 3) : ℝ) :=
    Nat.cast_le.mpr (dcg_fib_two_mul_sub_three_ge_two hk)
  have hF1_pos : 0 < (Nat.fib (2 * k - 3) : ℝ) - 1 := by linarith
  by_cases hdj_eq : d j = H
  · rw [hdj_eq]
    exact (div_le_self hH.le (by linarith)).trans le_rfl
  · have hdj_lt : d j < H := lt_of_le_of_ne (hd_le j) hdj_eq
    suffices hstep : ((Nat.fib (2 * k - 3) : ℝ) - 1)⁻¹ * (H - d j) ≤ d j by
      have hmul := mul_le_mul_of_nonneg_left hstep hF1_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hF1_pos.ne', one_mul] at hmul
      have hF_le : (Nat.fib (2 * k - 3) : ℝ) ≤ 2 * ((Nat.fib (2 * k - 3) : ℝ) - 1) := by linarith
      rw [div_le_iff₀ (by positivity : 0 < 2 * ((Nat.fib (2 * k - 3) : ℝ) - 1))]
      nlinarith [hd_pos j]
    by_contra hlt
    push Not at hlt
    set gap := ((Nat.fib (2 * k - 3) : ℝ) - 1)⁻¹ * (H - d j) - d j
    have hgap_pos : 0 < gap := by dsimp [gap]; linarith
    set ε := min (min (H / 4) (d ⟨1, by omega⟩ / 8))
      (min ((H - d j) / 2) (gap * ((Nat.fib (2 * k - 3) : ℝ) - 1) / 2))
    have hε_pos : 0 < ε := by
      dsimp [ε]
      exact lt_min (lt_min (by linarith) (by linarith [hd_pos ⟨1, by omega⟩]))
        (lt_min (by linarith) (by positivity))
    have hε_H : ε < H / 2 := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    have hε_d1 : ε < d ⟨1, by omega⟩ / 4 :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (by linarith [hd_pos ⟨1, by omega⟩])
    have hε_Hd : ε < H - d j :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith)
    have hε_gap : ε ≤ gap * ((Nat.fib (2 * k - 3) : ℝ) - 1) / 2 :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hlb := horocycle_strip_diam_eps_bound hk hH c d hc_mono hd_pos hd_le hd0 hdlast hdisj
      hadj hε_pos hε_H hε_d1 j
    have hden_ge : (H - ε) * (H - ε - d j) ≤ (c j - x₀) ^ 2 + (H - ε) * (H - ε - d j) := by
      nlinarith [sq_nonneg (c j - x₀)]
    have hden_small_pos : 0 < (H - ε) * (H - ε - d j) := mul_pos (by linarith) (by linarith)
    have hub : (H - ε) * d j / ((c j - x₀) ^ 2 + (H - ε) * (H - ε - d j)) ≤
        d j / (H - ε - d j) := by
      calc (H - ε) * d j / ((c j - x₀) ^ 2 + (H - ε) * (H - ε - d j))
          ≤ (H - ε) * d j / ((H - ε) * (H - ε - d j)) :=
            div_le_div_of_nonneg_left (mul_pos (by linarith) (hd_pos j)).le hden_small_pos hden_ge
        _ = d j / (H - ε - d j) := mul_div_mul_left _ _ (by linarith : H - ε ≠ 0)
    have hcomb : ((Nat.fib (2 * k - 3) : ℝ) - 1)⁻¹ * (H - ε - d j) ≤ d j :=
      (le_div_iff₀ (by linarith : 0 < H - ε - d j)).mp (hlb.trans hub)
    have hε_scaled : ((Nat.fib (2 * k - 3) : ℝ) - 1)⁻¹ * ε ≤ gap / 2 := by
      have := mul_le_mul_of_nonneg_left hε_gap (inv_nonneg.mpr hF1_pos.le)
      have hrhs : ((Nat.fib (2 * k - 3) : ℝ) - 1)⁻¹ *
          (gap * ((Nat.fib (2 * k - 3) : ℝ) - 1) / 2) = gap / 2 := by
        field_simp [hF1_pos.ne']
      rwa [hrhs] at this
    dsimp [gap] at hε_scaled hgap_pos
    linarith

-- tier: T2
/-- Abstract cyclic stereographic-ratio version of `DCG Lemma 7`: Cayley transform
`c_j = -cot(φ_j / 2)` + `horocycle_strip_diam_lower_via_ring_lemma` + `dcg_quasiconcave_rat` +
`xMinExplicit_anti_k`. -/
theorem explicit_horocycle_ring_abstract {k δ₀ : ℕ} (hk : 3 ≤ k) (hkδ : k ≤ δ₀)
    {X : ℝ} (θ x : Fin k → ℝ)
    (hθ_mono : StrictMono θ) (hθ_Ioc : ∀ i, θ i ∈ Set.Ioc (-Real.pi) Real.pi)
    (hgap_lt_pi : ∀ i : Fin k,
      (if h : i.1 + 1 < k then θ ⟨i.1 + 1, h⟩ - θ i else θ ⟨0, by omega⟩ + 2 * Real.pi - θ i) <
        Real.pi)
    (hx_pos : ∀ i, 0 < x i) (hx_le : ∀ i, x i ≤ X)
    (hpair_le : ∀ i j : Fin k, i ≠ j → x i * x j ≤ Real.sin ((θ j - θ i) / 2) ^ 2)
    (hadj_eq : ∀ i : Fin k,
      let nxt : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
      Real.sin ((θ nxt - θ i) / 2) ^ 2 = x i * x nxt) :
    ∀ i : Fin k, xMinExplicit δ₀ X ≤ x i := by
  have hX_pos : 0 < X := (hx_pos ⟨0, by omega⟩).trans_le (hx_le ⟨0, by omega⟩)
  -- Pick `M : Fin k` maximizing `x M`:
  obtain ⟨M, _, hM_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k)) x
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  set xM := x M
  have hxM_pos : 0 < xM := hx_pos M
  have hxM_leX : xM ≤ X := hx_le M
  let gap (i : Fin k) : ℝ :=
    if h : i.1 + 1 < k then θ ⟨i.1 + 1, h⟩ - θ i else θ ⟨0, by omega⟩ + 2 * Real.pi - θ i
  have hgap_pos : ∀ i : Fin k, 0 < gap i := fun i ↦ by
    dsimp [gap]; split_ifs with h
    · exact sub_pos.mpr (hθ_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)))
    · linarith [(hθ_Ioc ⟨0, by omega⟩).1, (hθ_Ioc i).2]
  have hgap_sum : ∑ i : Fin k, gap i = 2 * Real.pi := by
    let gVal (m : ℕ) : ℝ := if hm : m < k then θ ⟨m, hm⟩ else 0
    have htel : ∀ m : ℕ, (∑ j ∈ Finset.range m, (gVal (j + 1) - gVal j)) = gVal m - gVal 0 := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih]; ring
    let gNat (j : ℕ) : ℝ := if hj : j < k then gap ⟨j, hj⟩ else 0
    have h1 : ∑ i : Fin k, gap i = ∑ i : Fin k, gNat i.1 :=
      Finset.sum_congr rfl fun i _ ↦ by simp only [gNat, i.2, ↓reduceDIte]
    rw [h1, Fin.sum_univ_eq_sum_range gNat k,
      show k = (k - 1) + 1 by omega, Finset.sum_range_succ]
    have hhead : (∑ j ∈ Finset.range (k - 1), gNat j) = gVal (k - 1) - gVal 0 := by
      rw [← htel (k - 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : j + 1 < k := by have := Finset.mem_range.mp hj; omega
      simp only [gNat, gVal, (by omega : j < k), hj1, ↓reduceDIte]
      change gap ⟨j, by omega⟩ = θ ⟨j + 1, hj1⟩ - θ ⟨j, by omega⟩
      dsimp only [gap]; rw [dite_eq_left_of_eq_true (eq_true hj1)]
    have htail : gNat (k - 1) = gVal 0 + 2 * Real.pi - gVal (k - 1) := by
      simp only [gNat, gVal, (by omega : k - 1 < k), (by omega : 0 < k), ↓reduceDIte]
      dsimp only [gap]; rw [dite_eq_right_of_eq_false (eq_false (by omega))]
    rw [hhead, htail]; ring
  -- Lower bound `xM ≥ sin(π / k)` via average gap `2π / k`:
  have hxM_ge_sin : Real.sin (Real.pi / (k : ℝ)) ≤ xM := by
    obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k)) gap
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hgap_ge : 2 * Real.pi / (k : ℝ) ≤ gap i₀ := by
      have hsum_le : ∑ i : Fin k, gap i ≤ (k : ℝ) * gap i₀ := by
        calc ∑ i : Fin k, gap i ≤ ∑ _i : Fin k, gap i₀ :=
              Finset.sum_le_sum fun i _ ↦ hi₀_max i (Finset.mem_univ i)
          _ = (k : ℝ) * gap i₀ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hgap_sum] at hsum_le
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < k)).mpr (by linarith)
    set nxt0 : Fin k := ⟨(i₀.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hsin_eq : Real.sin (gap i₀ / 2) ^ 2 = x i₀ * x nxt0 := by
      have h := hadj_eq i₀; dsimp only at h
      have hsin_g : Real.sin (gap i₀ / 2) ^ 2 = Real.sin ((θ nxt0 - θ i₀) / 2) ^ 2 := by
        dsimp [gap, nxt0]; split_ifs with hlt
        · rw [show (⟨(i₀.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨i₀.1 + 1, hlt⟩
            from Fin.ext (Nat.mod_eq_of_lt hlt)]
        · have h0 : (⟨(i₀.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ := by
            apply Fin.ext; dsimp
            have : i₀.1 + 1 = k := by have := i₀.2; omega
            rw [this, Nat.mod_self]
          rw [h0, show (θ ⟨0, by omega⟩ + 2 * Real.pi - θ i₀) / 2 =
              (θ ⟨0, by omega⟩ - θ i₀) / 2 + Real.pi by ring,
            Real.sin_add_pi, neg_sq]
      rw [hsin_g]; exact h
    have hsin_mono : Real.sin (Real.pi / (k : ℝ)) ≤ Real.sin (gap i₀ / 2) := by
      refine Real.strictMonoOn_sin.monotoneOn ?_ ?_ (by rw [mul_div_assoc] at hgap_ge; linarith)
      · exact ⟨by linarith [div_pos Real.pi_pos (by positivity : (0 : ℝ) < k), Real.pi_pos],
          (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)).mpr
            (by have hk_r : (3 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk; nlinarith [Real.pi_pos])⟩
      · exact ⟨by linarith [hgap_pos i₀, Real.pi_pos], by linarith [hgap_lt_pi i₀]⟩
    have hsq_le : Real.sin (Real.pi / (k : ℝ)) ^ 2 ≤ xM ^ 2 := by
      have hsin_nn : 0 ≤ Real.sin (Real.pi / (k : ℝ)) :=
        (Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity))
          ((div_lt_iff₀ (by positivity : (0 : ℝ) < k)).mpr
            (by have hk_r : (3 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk; nlinarith [Real.pi_pos]))).le
      calc Real.sin (Real.pi / (k : ℝ)) ^ 2 ≤ Real.sin (gap i₀ / 2) ^ 2 := by nlinarith
        _ = x i₀ * x nxt0 := hsin_eq
        _ ≤ xM * xM := mul_le_mul (hM_max i₀ (Finset.mem_univ _)) (hM_max nxt0 (Finset.mem_univ _))
              (hx_pos _).le hxM_pos.le
        _ = xM ^ 2 := (sq xM).symm
    nlinarith [hxM_pos, Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity))
      ((div_lt_iff₀ (by positivity : (0 : ℝ) < k)).mpr
        (by have hk_r : (3 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk; nlinarith [Real.pi_pos]))]
  -- Cyclic relabeling after `M` and Cayley horocycle coordinates `c_j = -cot(φ_j / 2)`:
  let shift (s : ℕ) : Fin k := ⟨(M.1 + s) % k, Nat.mod_lt _ (by omega)⟩
  let g (s : ℕ) : ℝ := gap (shift s)
  have hg_Ioo : ∀ s : ℕ, 0 < g s ∧ g s < Real.pi := fun s ↦ ⟨hgap_pos _, hgap_lt_pi _⟩
  have hg_sum : ∑ s ∈ Finset.range k, g s = 2 * Real.pi := by
    rw [← hgap_sum]
    have hshift_inj : Function.Injective (fun i : Fin k ↦ shift i.1) := by
      intro a b hab
      have hv := congrArg Fin.val hab; dsimp [shift] at hv
      apply Fin.ext
      rcases lt_or_ge (M.1 + a.1) k with ha | ha <;> rcases lt_or_ge (M.1 + b.1) k with hb | hb
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; omega
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod hb, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_sub_mod ha, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at hv; omega
      · rw [Nat.mod_eq_sub_mod ha, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod hb, Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hbij : Finset.univ.image (fun i : Fin k ↦ shift i.1) = Finset.univ :=
      Finset.eq_univ_of_card _
        (by rw [Finset.card_image_of_injective _ hshift_inj, Finset.card_univ])
    calc ∑ s ∈ Finset.range k, g s = ∑ i : Fin k, gap (shift i.1) :=
          (Fin.sum_univ_eq_sum_range g k).symm
      _ = ∑ i ∈ Finset.univ.image (fun i : Fin k ↦ shift i.1), gap i := by
          rw [Finset.sum_image (fun a _ b _ h ↦ hshift_inj h)]
      _ = ∑ i : Fin k, gap i := by rw [hbij]
  let idx (j : Fin (k - 1)) : Fin k := shift (j.1 + 1)
  let φ (j : Fin (k - 1)) : ℝ := ∑ s ∈ Finset.range (j.1 + 1), g s
  have hφ_mono : StrictMono φ := fun a b hab ↦ by
    dsimp [φ]
    have hsplit : Finset.range (b.1 + 1) =
        Finset.range (a.1 + 1) ∪ Finset.Ico (a.1 + 1) (b.1 + 1) := by
      ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
      have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega)]
    have hpos : 0 < ∑ s ∈ Finset.Ico (a.1 + 1) (b.1 + 1), g s :=
      Finset.sum_pos (fun s _ ↦ (hg_Ioo s).1) ⟨a.1 + 1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    linarith
  have hφ_0 : φ ⟨0, by omega⟩ = g 0 := by simp [φ]
  have hφ_last : φ ⟨k - 2, by omega⟩ = 2 * Real.pi - g (k - 1) := by
    have h := hg_sum; rw [show k = (k - 1) + 1 by omega, Finset.sum_range_succ] at h
    dsimp [φ]; rw [show k - 2 + 1 = k - 1 by omega]; linarith
  have hφ_mod2pi : ∀ s : ℕ, ∃ m : ℤ,
      (∑ i ∈ Finset.range s, g i) = θ (shift s) - θ M + (m : ℝ) * (2 * Real.pi) := by
    intro s
    induction s with
    | zero =>
      refine ⟨0, ?_⟩
      have h0 : shift 0 = M := Fin.ext (Nat.mod_eq_of_lt M.2)
      rw [h0]; simp
    | succ s ih =>
      obtain ⟨m, hm⟩ := ih
      rw [Finset.sum_range_succ, hm]
      have hnxt : shift (s + 1) = ⟨((shift s).1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp [shift]
        symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
      dsimp [g, gap]
      split_ifs with hlt
      · refine ⟨m, ?_⟩
        rw [show shift (s + 1) = ⟨(shift s).1 + 1, hlt⟩ by
          rw [hnxt]; exact Fin.ext (Nat.mod_eq_of_lt hlt)]
        ring
      · refine ⟨m + 1, ?_⟩
        have hsh : shift (s + 1) = ⟨0, by omega⟩ := by
          rw [hnxt]; apply Fin.ext; dsimp
          have : (shift s).1 + 1 = k := by have := (shift s).2; omega
          rw [this, Nat.mod_self]
        rw [hsh]; push_cast; ring
  have hsin_sq_shift : ∀ {s₁ s₂ : ℕ},
      Real.sin (((∑ i ∈ Finset.range s₂, g i) - (∑ i ∈ Finset.range s₁, g i)) / 2) ^ 2 =
        Real.sin ((θ (shift s₂) - θ (shift s₁)) / 2) ^ 2 := by
    intro s₁ s₂
    obtain ⟨m₁, hm₁⟩ := hφ_mod2pi s₁
    obtain ⟨m₂, hm₂⟩ := hφ_mod2pi s₂
    rw [hm₁, hm₂]
    have hrew : ((θ (shift s₂) - θ M + (m₂ : ℝ) * (2 * Real.pi)) -
        (θ (shift s₁) - θ M + (m₁ : ℝ) * (2 * Real.pi))) / 2 =
        (θ (shift s₂) - θ (shift s₁)) / 2 + ((m₂ - m₁ : ℤ) : ℝ) * Real.pi := by
      push_cast; ring
    rw [hrew, Real.sin_add_int_mul_pi, mul_pow]
    have hm1sq : ((-1 : ℝ) ^ (m₂ - m₁)) ^ 2 = 1 := by
      rcases Int.even_or_odd (m₂ - m₁) with ⟨r, hr⟩ | ⟨r, hr⟩
      · rw [hr, show r + r = 2 * r by ring, zpow_mul]; norm_num
      · rw [hr, zpow_add₀ (by norm_num), zpow_mul]; norm_num
    rw [hm1sq, one_mul]
  let A (j : Fin (k - 1)) : ℝ := (φ j - Real.pi) / 2
  have hA_Ioo : ∀ j : Fin (k - 1), A j ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := fun j ↦ by
    have hlo : 0 < φ j :=
      (hg_Ioo 0).1.trans_le (hφ_0 ▸ hφ_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)))
    have hhi : φ j < 2 * Real.pi :=
      (hφ_mono.monotone (Fin.mk_le_mk.mpr (by omega : j.1 ≤ k - 2))).trans_lt
        (by rw [hφ_last]; linarith [(hg_Ioo (k - 1)).1])
    exact ⟨by dsimp [A]; linarith, by dsimp [A]; linarith⟩
  have hcosA_pos : ∀ j, 0 < Real.cos (A j) := fun j ↦ Real.cos_pos_of_mem_Ioo (hA_Ioo j)
  have hcosA_eq_sin : ∀ j, Real.cos (A j) = Real.sin (φ j / 2) := fun j ↦ by
    dsimp [A]
    rw [show (φ j - Real.pi) / 2 = φ j / 2 - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
  let c (j : Fin (k - 1)) : ℝ := Real.tan (A j)
  have hc_mono : StrictMono c := fun a b hab ↦
    Real.strictMonoOn_tan (hA_Ioo a) (hA_Ioo b) (by dsimp [A]; linarith [hφ_mono hab])
  have hc0_neg : c ⟨0, by omega⟩ < 0 := by
    have hA0 : A ⟨0, by omega⟩ < 0 := by dsimp [A]; rw [hφ_0]; linarith [(hg_Ioo 0).2]
    dsimp [c]; rw [Real.tan_eq_sin_div_cos]
    exact div_neg_of_neg_of_pos
      (Real.sin_neg_of_neg_of_neg_pi_lt hA0 (by linarith [(hA_Ioo ⟨0, by omega⟩).1, Real.pi_pos]))
      (hcosA_pos _)
  have hclast_pos : 0 < c ⟨k - 2, by omega⟩ := by
    have hAl : 0 < A ⟨k - 2, by omega⟩ := by dsimp [A]; rw [hφ_last]; linarith [(hg_Ioo (k - 1)).2]
    dsimp [c]; rw [Real.tan_eq_sin_div_cos]
    exact div_pos
      (Real.sin_pos_of_pos_of_lt_pi hAl (by linarith [(hA_Ioo ⟨k - 2, by omega⟩).2, Real.pi_pos]))
      (hcosA_pos _)
  have h1c_eq : ∀ j, 1 + c j ^ 2 = (Real.cos (A j) ^ 2)⁻¹ := fun j ↦ by
    dsimp [c]; rw [Real.tan_eq_sin_div_cos, div_pow]
    field_simp [(hcosA_pos j).ne']; linarith [Real.cos_sq_add_sin_sq (A j)]
  set H := xM⁻¹
  have hH_pos : 0 < H := inv_pos.mpr hxM_pos
  let d (j : Fin (k - 1)) : ℝ := x (idx j) * (1 + c j ^ 2)
  have hd_pos : ∀ j, 0 < d j := fun j ↦ mul_pos (hx_pos _) (by positivity)
  have hshift_ne0 : ∀ j : Fin (k - 1), shift (j.1 + 1) ≠ M := fun j h ↦ by
    have hv := congrArg Fin.val h; dsimp [shift] at hv
    rcases lt_or_ge (M.1 + (j.1 + 1)) k with h1 | h1
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hd_le : ∀ j, d j ≤ H := fun j ↦ by
    dsimp [d, H]; rw [h1c_eq, hcosA_eq_sin]
    have hpair := hpair_le M (idx j) (hshift_ne0 j).symm
    have hs0 : shift 0 = M := Fin.ext (Nat.mod_eq_of_lt M.2)
    have hsin_eq : Real.sin (φ j / 2) ^ 2 = Real.sin ((θ (idx j) - θ M) / 2) ^ 2 := by
      have h := hsin_sq_shift (s₁ := 0) (s₂ := j.1 + 1)
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, hs0] at h; exact h
    rw [hsin_eq]
    have hsin_pos : 0 < Real.sin ((θ (idx j) - θ M) / 2) ^ 2 :=
      (mul_pos hxM_pos (hx_pos _)).trans_le hpair
    rw [← div_eq_mul_inv, div_le_iff₀ hsin_pos, inv_mul_eq_div, le_div_iff₀ hxM_pos]
    linarith
  have hadj_g : ∀ s : ℕ, Real.sin (g s / 2) ^ 2 = x (shift s) * x (shift (s + 1)) := by
    intro s
    have hnxt : shift (s + 1) = ⟨((shift s).1 + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp [shift]
      symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    have h := hadj_eq (shift s); dsimp only at h; rw [← hnxt] at h
    have hs := hsin_sq_shift (s₁ := s) (s₂ := s + 1)
    rw [Finset.sum_range_succ, add_sub_cancel_left] at hs
    rw [hs]; exact h
  have hd0 : d ⟨0, by omega⟩ = H := by
    dsimp [d, H]; rw [h1c_eq, hcosA_eq_sin, hφ_0, hadj_g 0]
    have hs0 : shift 0 = M := Fin.ext (Nat.mod_eq_of_lt M.2)
    rw [hs0]; change x (shift 1) * (xM * x (shift 1))⁻¹ = xM⁻¹
    field_simp [hxM_pos.ne', (hx_pos _).ne']
  have hdlast : d ⟨k - 2, by omega⟩ = H := by
    dsimp [d, H]; rw [h1c_eq, hcosA_eq_sin, hφ_last,
      show (2 * Real.pi - g (k - 1)) / 2 = Real.pi - g (k - 1) / 2 by ring, Real.sin_pi_sub,
      hadj_g (k - 1)]
    have hsk : shift (k - 1 + 1) = M := by
      apply Fin.ext; dsimp [shift]
      rw [show M.1 + (k - 1 + 1) = M.1 + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt M.2]
    have hsk1 : idx ⟨k - 2, by omega⟩ = shift (k - 1) := by dsimp [idx]; congr 1; omega
    rw [hsk, hsk1]; change x (shift (k - 1)) * (x (shift (k - 1)) * xM)⁻¹ = xM⁻¹
    field_simp [hxM_pos.ne', (hx_pos _).ne']
  have hc_disj : ∀ a b : Fin (k - 1), a < b → Real.sqrt (d a * d b) ≤ c b - c a := by
    intro a b hab
    have htan_sub : c b - c a =
        Real.sin ((φ b - φ a) / 2) / (Real.cos (A a) * Real.cos (A b)) := by
      dsimp [c]; rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
      have hsub := Real.sin_sub (A b) (A a)
      have harg : A b - A a = (φ b - φ a) / 2 := by dsimp [A]; ring
      rw [harg] at hsub; field_simp [(hcosA_pos a).ne', (hcosA_pos b).ne']; linarith
    have hidx_ne : idx a ≠ idx b := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [idx, shift] at hv
      rcases lt_or_ge (M.1 + (a.1 + 1)) k with ha | ha <;>
        rcases lt_or_ge (M.1 + (b.1 + 1)) k with hb | hb
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; omega
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod hb, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [Nat.mod_eq_sub_mod ha, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at hv; omega
      · rw [Nat.mod_eq_sub_mod ha, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod hb, Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hpair := hpair_le (idx a) (idx b) hidx_ne
    rw [← hsin_sq_shift (s₁ := a.1 + 1) (s₂ := b.1 + 1)] at hpair
    have hsq_le : d a * d b ≤ (c b - c a) ^ 2 := by
      rw [htan_sub, div_pow, mul_pow]; dsimp [d]; rw [h1c_eq a, h1c_eq b]
      calc x (idx a) * (Real.cos (A a) ^ 2)⁻¹ * (x (idx b) * (Real.cos (A b) ^ 2)⁻¹)
          = x (idx a) * x (idx b) / (Real.cos (A a) ^ 2 * Real.cos (A b) ^ 2) := by ring
        _ ≤ Real.sin ((φ b - φ a) / 2) ^ 2 / (Real.cos (A a) ^ 2 * Real.cos (A b) ^ 2) :=
            div_le_div_of_nonneg_right hpair (by positivity)
    calc Real.sqrt (d a * d b) ≤ Real.sqrt ((c b - c a) ^ 2) := Real.sqrt_le_sqrt hsq_le
      _ = c b - c a := Real.sqrt_sq (sub_nonneg.mpr (hc_mono hab).le)
  have hc_adj : ∀ {j : ℕ} (hj : j + 1 < k - 1),
      c ⟨j + 1, hj⟩ - c ⟨j, by omega⟩ = Real.sqrt (d ⟨j, by omega⟩ * d ⟨j + 1, hj⟩) := by
    intro j hj
    have htan_sub : c ⟨j + 1, hj⟩ - c ⟨j, by omega⟩ =
        Real.sin (g (j + 1) / 2) / (Real.cos (A ⟨j, by omega⟩) * Real.cos (A ⟨j + 1, hj⟩)) := by
      dsimp [c]; rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
      have hsub := Real.sin_sub (A ⟨j + 1, hj⟩) (A ⟨j, by omega⟩)
      have harg : A ⟨j + 1, hj⟩ - A ⟨j, by omega⟩ = g (j + 1) / 2 := by
        dsimp [A, φ]; rw [Finset.sum_range_succ]; ring
      rw [harg] at hsub; field_simp [(hcosA_pos _).ne']; linarith
    have hsq_eq : (c ⟨j + 1, hj⟩ - c ⟨j, by omega⟩) ^ 2 = d ⟨j, by omega⟩ * d ⟨j + 1, hj⟩ := by
      rw [htan_sub, div_pow, mul_pow, hadj_g (j + 1)]
      dsimp [d]; rw [h1c_eq, h1c_eq]; ring
    rw [← hsq_eq,
      Real.sqrt_sq (sub_nonneg.mpr (hc_mono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))).le)]
  -- Invoke `horocycle_strip_diam_lower_via_ring_lemma`!
  have hd_lb := horocycle_strip_diam_lower_via_ring_lemma hk hH_pos c d hc_mono hd_pos hd_le
    hd0 hdlast hc_disj hc_adj
  -- Bound `|c j| < c (k - 2) - c 0 ≤ (k - 2) * H`:
  have hc_abs_le : ∀ j : Fin (k - 1), |c j| ≤ ((k : ℝ) - 2) * H := by
    intro j
    have htel : c ⟨k - 2, by omega⟩ - c ⟨0, by omega⟩ =
        ∑ r : Fin (k - 2), (c ⟨r.1 + 1, by omega⟩ - c ⟨r.1, by omega⟩) := by
      let f (m : ℕ) : ℝ := if h : m < k - 1 then c ⟨m, h⟩ else 0
      have hsum : ∀ m : ℕ, m ≤ k - 2 →
          (∑ r ∈ Finset.range m, (f (r + 1) - f r)) = f m - f 0 := by
        intro m _; induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih (by omega)]; ring
      have h := hsum (k - 2) le_rfl
      simp only [f, (by omega : k - 2 < k - 1), (by omega : 0 < k - 1), ↓reduceDIte] at h
      rw [← h, ← Fin.sum_univ_eq_sum_range (fun r ↦ f (r + 1) - f r) (k - 2)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [f, (by omega : r.1 + 1 < k - 1), (by omega : r.1 < k - 1), ↓reduceDIte]
    have hspan_le : c ⟨k - 2, by omega⟩ - c ⟨0, by omega⟩ ≤ ((k : ℝ) - 2) * H := by
      rw [htel]
      calc ∑ r : Fin (k - 2), (c ⟨r.1 + 1, by omega⟩ - c ⟨r.1, by omega⟩)
          ≤ ∑ _r : Fin (k - 2), H := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            rw [hc_adj (by omega)]
            have hd1 := hd_le ⟨r.1, by omega⟩
            have hd2 := hd_le ⟨r.1 + 1, by omega⟩
            have hp1 := hd_pos ⟨r.1, by omega⟩
            have hp2 := hd_pos ⟨r.1 + 1, by omega⟩
            calc Real.sqrt (d ⟨r.1, by omega⟩ * d ⟨r.1 + 1, by omega⟩)
                ≤ Real.sqrt (H ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
              _ = H := Real.sqrt_sq hH_pos.le
        _ = ((k : ℝ) - 2) * H := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            congr 1; rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
    have hlo : c ⟨0, by omega⟩ ≤ c j := hc_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have hhi : c j ≤ c ⟨k - 2, by omega⟩ := hc_mono.monotone (Fin.mk_le_mk.mpr (by omega))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  -- Conclude `xMinExplicit δ₀ X ≤ x i` for every `i : Fin k`:
  have hanti := xMinExplicit_anti_k hk hkδ hX_pos
  intro i
  refine hanti.trans ?_
  by_cases hiM : i = M
  · subst hiM
    unfold xMinExplicit
    have hfib_ge2 : (2 : ℝ) ≤ (Nat.fib (2 * k - 3) : ℝ) :=
      Nat.cast_le.mpr (dcg_fib_two_mul_sub_three_ge_two hk)
    have hsin_pos : 0 < Real.sin (Real.pi / (k : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity))
        ((div_lt_iff₀ (by positivity : (0 : ℝ) < k)).mpr
          (by have hk_r : (3 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk; nlinarith [Real.pi_pos]))
    have hden_ge1 : (1 : ℝ) ≤ Real.sin (Real.pi / (k : ℝ)) ^ 2 + ((k : ℝ) - 2) ^ 2 := by
      have hk_r : (3 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      nlinarith [sq_nonneg (Real.sin (Real.pi / (k : ℝ)))]
    have hle1 : Real.sin (Real.pi / (k : ℝ)) /
        (Real.sin (Real.pi / (k : ℝ)) ^ 2 + ((k : ℝ) - 2) ^ 2) ≤ Real.sin (Real.pi / (k : ℝ)) :=
      div_le_self hsin_pos.le hden_ge1
    have hinv_le1 : (2 * ((Nat.fib (2 * k - 3) : ℝ) - 1))⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith)
    calc (2 * ((Nat.fib (2 * k - 3) : ℝ) - 1))⁻¹ *
            min (Real.sin (Real.pi / (k : ℝ)) /
                  (Real.sin (Real.pi / (k : ℝ)) ^ 2 + ((k : ℝ) - 2) ^ 2))
                (X / (X ^ 2 + ((k : ℝ) - 2) ^ 2))
        ≤ 1 * (Real.sin (Real.pi / (k : ℝ)) /
            (Real.sin (Real.pi / (k : ℝ)) ^ 2 + ((k : ℝ) - 2) ^ 2)) :=
          mul_le_mul hinv_le1 (min_le_left _ _)
            (le_min (div_pos hsin_pos (by positivity)).le (div_pos hX_pos (by positivity)).le)
            zero_le_one
      _ ≤ Real.sin (Real.pi / (k : ℝ)) := by rwa [one_mul]
      _ ≤ xM := hxM_ge_sin
  · -- Write `i = idx j` for a unique `j : Fin (k - 1)`:
    let d_nat : ℕ := (i.1 + k - M.1) % k
    have hd_pos_nat : 0 < d_nat := by
      dsimp [d_nat]
      by_contra h0
      have hdiv : k ∣ (i.1 + k - M.1) := Nat.dvd_of_mod_eq_zero (by omega)
      obtain ⟨q, hq⟩ := hdiv
      have hi_lt := i.2; have hM_lt := M.2
      have hpos_sub : 0 < i.1 + k - M.1 := by omega
      have hlt_2k : i.1 + k - M.1 < 2 * k := by omega
      have hq1 : q = 1 := by
        rcases q with _ | _ | q'
        · simp at hq; omega
        · rfl
        · have hge : 2 * k ≤ k * (q' + 1 + 1) := by nlinarith
          omega
      rw [hq1, mul_one] at hq
      have : i.1 = M.1 := by omega
      exact hiM (Fin.ext this)
    have hd_lt_k : d_nat < k := Nat.mod_lt _ (by omega)
    set j : Fin (k - 1) := ⟨d_nat - 1, by omega⟩
    have hidx_eq : idx j = i := by
      apply Fin.ext; dsimp [idx, shift, j, d_nat]
      rw [show (i.1 + k - M.1) % k - 1 + 1 = (i.1 + k - M.1) % k by omega,
        Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show M.1 + (i.1 + k - M.1) = i.1 + k by have := M.2; omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    have hcj_sq : c j ^ 2 ≤ (((k : ℝ) - 2) * H) ^ 2 := by
      have h := hc_abs_le j
      rw [← sq_abs (c j)]
      nlinarith [abs_nonneg (c j)]
    have h1c_le : 1 + c j ^ 2 ≤ (xM ^ 2 + ((k : ℝ) - 2) ^ 2) / xM ^ 2 := by
      have hrew : (xM ^ 2 + ((k : ℝ) - 2) ^ 2) / xM ^ 2 = 1 + (((k : ℝ) - 2) * H) ^ 2 := by
        dsimp [H]; field_simp [hxM_pos.ne']
      linarith
    have hx_ge_xM : (2 * ((Nat.fib (2 * k - 3) : ℝ) - 1))⁻¹ *
        (xM / (xM ^ 2 + ((k : ℝ) - 2) ^ 2)) ≤ x i := by
      have hxj : x i = d j / (1 + c j ^ 2) := by
        rw [← hidx_eq]; dsimp [d]; field_simp [(by positivity : 1 + c j ^ 2 ≠ 0)]
      rw [hxj]
      have hfib_ge2 : (2 : ℝ) ≤ (Nat.fib (2 * k - 3) : ℝ) :=
        Nat.cast_le.mpr (dcg_fib_two_mul_sub_three_ge_two hk)
      calc (2 * ((Nat.fib (2 * k - 3) : ℝ) - 1))⁻¹ * (xM / (xM ^ 2 + ((k : ℝ) - 2) ^ 2))
          = (H / (2 * ((Nat.fib (2 * k - 3) : ℝ) - 1))) /
              ((xM ^ 2 + ((k : ℝ) - 2) ^ 2) / xM ^ 2) := by
            dsimp [H]; field_simp [hxM_pos.ne', (by linarith : (Nat.fib (2 * k - 3) : ℝ) - 1 ≠ 0),
              (by positivity : xM ^ 2 + ((k : ℝ) - 2) ^ 2 ≠ 0)]
        _ ≤ d j / (1 + c j ^ 2) :=
            div_le_div₀ (hd_pos j).le (hd_lb j) (by positivity) h1c_le
    have hsin_pos : 0 < Real.sin (Real.pi / (k : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity))
        ((div_lt_iff₀ (by positivity : (0 : ℝ) < k)).mpr
          (by have hk_r : (3 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk; nlinarith [Real.pi_pos]))
    have hqc := dcg_quasiconcave_rat hsin_pos hxM_ge_sin hxM_leX
      (by have hk_r : (3 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk; linarith : (0 : ℝ) < (k : ℝ) - 2)
    have hfib_ge2 : (2 : ℝ) ≤ (Nat.fib (2 * k - 3) : ℝ) :=
      Nat.cast_le.mpr (dcg_fib_two_mul_sub_three_ge_two hk)
    unfold xMinExplicit
    exact (mul_le_mul_of_nonneg_left hqc (inv_nonneg.mpr (by linarith))).trans hx_ge_xM

-- tier: T2
/-- **DCG Lemma 7 (`lem:explicit-horocycle-ring`, `AlexandrovSpectralPolytopes-DCG-2026.tex`
L722–771)**:
for every simplicial canonical midsphere realization `C : CanonicalMidsphere3 P` with
`HasEdgeSegmentTangency`, any vertex `v` of degree `k ≤ δ₀`, and any threshold `X` bounding
all stereographic neighbor ratios `C.stereoNeighborRatio v w ≤ X` (`w ∈ N_v`), every neighbor
`w ∈ N_v` obeys the explicit Fibonacci lower bound `C.stereoNeighborRatio v w ≥ xMinExplicit δ₀ X`.
-/
theorem lem_explicit_horocycle_ring {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P)
    (hseg : C.HasEdgeSegmentTangency) (hSimp : IsSimplicialPolytope C.P_can)
    (v : C.P_can.Vertex) {δ₀ : ℕ} (hdeg : C.P_can.oneSkeleton.degree v ≤ δ₀)
    {X : ℝ} (hX : ∀ w ∈ C.P_can.oneSkeleton.neighborFinset v, C.stereoNeighborRatio v w ≤ X) :
    ∀ w ∈ C.P_can.oneSkeleton.neighborFinset v,
      xMinExplicit δ₀ X ≤ C.stereoNeighborRatio v w := by
  obtain ⟨hk_ge3, _, _, _, w, θ, _, _, _, _, _, _, hθ_mono, hθ_Ioc, hgap, _, hdisj, htang,
    hsimp_f⟩ := C.exists_cyclic_stereo_neighbor_disks hseg v
  have habs := explicit_horocycle_ring_abstract hk_ge3 hdeg θ
    (fun i ↦ C.stereoNeighborRatio v (w i).1) hθ_mono hθ_Ioc (fun i ↦ (hgap.1 i).2)
    (fun i ↦ (C.stereoNeighborRatio_eq_tangent v (w i).1).1)
    (fun i ↦ hX (w i).1 (w i).2)
    (fun i j hij ↦ (hdisj i j hij).2)
    (fun i ↦ (htang i ⟨(i.1 + 1) % C.P_can.oneSkeleton.degree v, Nat.mod_lt _ (by omega)⟩
      (hsimp_f hSimp i).1).1)
  intro u hu
  obtain ⟨i, hi⟩ := w.surjective ⟨u, hu⟩
  have hu_eq : (w i).1 = u := congrArg Subtype.val hi
  rw [← hu_eq]
  exact habs i

/-! ### 3. Explicit Spherical Ring Lemma & Uniform Bounded-Degree Circumradius (`MainTheorem A`) -/

/-- Explicit Fibonacci spherical Ring-Lemma constant
$\kappa_{\mathrm{ring}}(\delta_0, R_0) := R_0 / x_{\min}(\delta_0, R_0)$
(`DCG eq:explicit-ring-R0`, L805). -/
def kappaRingExplicit (δ₀ : ℕ) (R₀ : ℝ) : ℝ :=
  R₀ / xMinExplicit δ₀ R₀

/-- Bounded-degree threshold $X_*(\delta_0) := 12(\delta_0 - 1)$ (`DCG L811`). -/
def XStar (δ₀ : ℕ) : ℝ :=
  12 * ((δ₀ : ℝ) - 1)

/-- Bounded-degree horocycle lower bound $x_*(\delta_0) := x_{\min}(\delta_0, X_*(\delta_0))$
(`DCG L811`). -/
def xStar (δ₀ : ℕ) : ℝ :=
  xMinExplicit δ₀ (XStar δ₀)

/-- Bounded-degree Case-2 radial margin
$c_1(\delta_0) := 2 x_*(\delta_0) / (1 + x_*(\delta_0))$ (`DCG L811`). -/
def c1Const (δ₀ : ℕ) : ℝ :=
  2 * xStar δ₀ / (1 + xStar δ₀)

/-- Explicit uniform bounded-degree circumradius upper bound
$R_{\max}(\delta_0) := \max\{4,\; 4\delta_0 / (3 c_1(\delta_0))\}$
(`DCG eq:Rmax-delta0`, L813). -/
def rMaxBoundedDegree (δ₀ : ℕ) : ℝ :=
  max 4 (4 * (δ₀ : ℝ) / (3 * c1Const δ₀))

/-- Unconditional bounded-degree edgewise Ring-Lemma constant
$\kappa_{\mathrm{ring}}(\delta_0) := \kappa_{\mathrm{ring}}(\delta_0, R_{\max}(\delta_0))$
(`DCG eq:unconditional-ring`, L822). -/
def kappaRingUncond (δ₀ : ℕ) : ℝ :=
  kappaRingExplicit δ₀ (rMaxBoundedDegree δ₀)

-- tier: T1
/-- Universal upper bound `xMinExplicit δ₀ X < 1` for `3 ≤ δ₀` and `0 < X`. -/
theorem xMinExplicit_lt_one {δ₀ : ℕ} (hδ : 3 ≤ δ₀) {X : ℝ} (hX : 0 < X) :
    xMinExplicit δ₀ X < 1 := by
  unfold xMinExplicit
  have hfib : (2 : ℝ) ≤ (Nat.fib (2 * δ₀ - 3) : ℝ) :=
    Nat.cast_le.mpr (dcg_fib_two_mul_sub_three_ge_two hδ)
  have hδ_r : (3 : ℝ) ≤ (δ₀ : ℝ) := Nat.cast_le.mpr hδ
  have hsin_pos : 0 < Real.sin (Real.pi / (δ₀ : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity))
      ((div_lt_iff₀ (by positivity : (0 : ℝ) < δ₀)).mpr (by nlinarith [Real.pi_pos]))
  set s := Real.sin (Real.pi / (δ₀ : ℝ))
  have hfrac_le : s / (s ^ 2 + ((δ₀ : ℝ) - 2) ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    nlinarith [sq_nonneg (s - 1), sq_nonneg ((δ₀ : ℝ) - 3)]
  have hinv_le : (2 * ((Nat.fib (2 * δ₀ - 3) : ℝ) - 1))⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
  have hmin_nn : 0 ≤ min (s / (s ^ 2 + ((δ₀ : ℝ) - 2) ^ 2)) (X / (X ^ 2 + ((δ₀ : ℝ) - 2) ^ 2)) :=
    le_min (div_pos hsin_pos (by positivity)).le (div_pos hX (by positivity)).le
  calc (2 * ((Nat.fib (2 * δ₀ - 3) : ℝ) - 1))⁻¹ *
        min (s / (s ^ 2 + ((δ₀ : ℝ) - 2) ^ 2)) (X / (X ^ 2 + ((δ₀ : ℝ) - 2) ^ 2))
      ≤ (1 / 2) * (s / (s ^ 2 + ((δ₀ : ℝ) - 2) ^ 2)) :=
        mul_le_mul hinv_le (min_le_left _ _) hmin_nn (by norm_num)
    _ ≤ (1 / 2) * (1 / 2) := by linarith
    _ < 1 := by norm_num

-- tier: T1
/-- Strict positivity of `kappaRingExplicit δ₀ R₀` for `3 ≤ δ₀` and `0 < R₀`. -/
theorem kappaRingExplicit_pos {δ₀ : ℕ} (hδ : 3 ≤ δ₀) {R₀ : ℝ} (hR₀ : 0 < R₀) :
    0 < kappaRingExplicit δ₀ R₀ :=
  div_pos hR₀ (xMinExplicit_pos hδ hR₀)

-- tier: T1
/-- Strict positivity and numerical bounds for the DCG Section 3 bounded-degree constants. -/
theorem dcg_section3_constants_pos {δ₀ : ℕ} (hδ : 3 ≤ δ₀) :
    24 ≤ XStar δ₀ ∧ 0 < xStar δ₀ ∧ xStar δ₀ < 1 ∧ 0 < c1Const δ₀ ∧ c1Const δ₀ < 1 ∧
    4 ≤ rMaxBoundedDegree δ₀ ∧ 4 * (δ₀ : ℝ) / (3 * c1Const δ₀) ≤ rMaxBoundedDegree δ₀ ∧
    0 < kappaRingUncond δ₀ := by
  have hδ_r : (3 : ℝ) ≤ (δ₀ : ℝ) := Nat.cast_le.mpr hδ
  have hX24 : 24 ≤ XStar δ₀ := by dsimp [XStar]; linarith
  have hX_pos : 0 < XStar δ₀ := by linarith
  have hx_pos : 0 < xStar δ₀ := xMinExplicit_pos hδ hX_pos
  have hx_lt1 : xStar δ₀ < 1 := xMinExplicit_lt_one hδ hX_pos
  have hc1_pos : 0 < c1Const δ₀ := div_pos (by linarith) (by linarith)
  have hc1_lt1 : c1Const δ₀ < 1 := by
    dsimp [c1Const]; rw [div_lt_one (by linarith)]; linarith
  have hR4 : 4 ≤ rMaxBoundedDegree δ₀ := le_max_left _ _
  have hR_rat : 4 * (δ₀ : ℝ) / (3 * c1Const δ₀) ≤ rMaxBoundedDegree δ₀ := le_max_right _ _
  have hκ_pos : 0 < kappaRingUncond δ₀ := kappaRingExplicit_pos hδ (by linarith)
  exact ⟨hX24, hx_pos, hx_lt1, hc1_pos, hc1_lt1, hR4, hR_rat, hκ_pos⟩

-- tier: T1
/-- Half-sector algebraic radius bound: in a curvilinear triangle between two externally tangent
horocycle disks `(x₁, x₂)` with half-angle `α ∈ (0, π / 2)` (`sin^2 α = x₁ x₂`) and the dual facet
disk, any point `ρ e^{i ψ}` (`0 ≤ ψ ≤ α`, `¬(ρ = 1 ∧ ψ = α)`) outside the dual disk and the right
primal disk obeys `ρ^2 ≤ (x₁ + x₂ - 2 x₁ x₂) / (x₁ + x₂ + 2 x₁ x₂)`. -/
theorem stereo_half_sector_norm_sq_le {x₁ x₂ α ρ ψ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hα0 : 0 < α) (hαpi : α < Real.pi / 2)
    (hsin_eq : Real.sin α ^ 2 = x₁ * x₂) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hψ0 : 0 ≤ ψ) (hψα : ψ ≤ α) (hne : ¬ (ρ = 1 ∧ ψ = α))
    (hnot_F : 2 * ρ * Real.cos ψ ≤ Real.cos α * (ρ ^ 2 + 1))
    (hnot_B2 : 2 * ρ * Real.cos (α - ψ) ≤ (1 - x₂) + (1 + x₂) * ρ ^ 2) :
    ρ ^ 2 ≤ (x₁ + x₂ - 2 * x₁ * x₂) / (x₁ + x₂ + 2 * x₁ * x₂) := by
  by_contra hgt
  push Not at hgt
  have hcosα_pos : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hαpi⟩
  have hcosα_sq : Real.cos α ^ 2 = 1 - x₁ * x₂ := by linarith [Real.cos_sq_add_sin_sq α]
  have hprod_lt1 : x₁ * x₂ < 1 := by nlinarith
  have hden_pos : 0 < x₁ + x₂ + 2 * x₁ * x₂ := by positivity
  -- Rule out `ρ = 1` using `hnot_F` and strict antitonicity of `cos` on `[0, π]`:
  have hρ_lt1 : ρ < 1 := by
    refine lt_of_le_of_ne hρ1 fun hρeq ↦ ?_
    rw [hρeq] at hnot_F
    have hcos_le : Real.cos ψ ≤ Real.cos α := by linarith
    have hψ_eq : ψ = α := by
      refine le_antisymm hψα ?_
      by_contra hlt; push Not at hlt
      have := Real.strictAntiOn_cos ⟨hψ0, by linarith⟩ ⟨hα0.le, by linarith⟩ hlt
      linarith
    exact hne ⟨hρeq, hψ_eq⟩
  -- Define `q2 := |q|^2 ∈ (0, ρ^2)` and normalized cosine upper bounds `A, B < 1`:
  set q2 := (x₁ + x₂ - 2 * x₁ * x₂) / (x₁ + x₂ + 2 * x₁ * x₂)
  have hq2_pos : 0 < q2 := by
    dsimp [q2]; refine div_pos ?_ hden_pos
    have hsq := sq_nonneg (x₁ - x₂)
    have h4 : 4 * (x₁ * x₂) ≤ (x₁ + x₂) ^ 2 := by nlinarith
    have hlt4 : (2 * x₁ * x₂) ^ 2 < 4 * (x₁ * x₂) := by
      have : 4 * (x₁ * x₂) - (2 * x₁ * x₂) ^ 2 = 4 * (x₁ * x₂) * (1 - x₁ * x₂) := by ring
      nlinarith [mul_pos hx₁ hx₂]
    nlinarith
  have hq2_lt1 : q2 < 1 := by
    dsimp [q2]; rw [div_lt_one hden_pos]; nlinarith [mul_pos hx₁ hx₂]
  set A := Real.cos α * (1 + ρ ^ 2) / (2 * ρ)
  set B := ((1 - x₂) + (1 + x₂) * ρ ^ 2) / (2 * ρ)
  have hcosψ_leA : Real.cos ψ ≤ A := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hcosαψ_leB : Real.cos (α - ψ) ≤ B := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hcosα_le_ψ : Real.cos α ≤ Real.cos ψ :=
    Real.strictAntiOn_cos.antitoneOn ⟨hψ0, by linarith⟩ ⟨hα0.le, by linarith⟩ hψα
  have hcosα_le_αψ : Real.cos α ≤ Real.cos (α - ψ) :=
    Real.strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩ ⟨hα0.le, by linarith⟩ (by linarith)
  have hA_pos : 0 < A := hcosα_pos.trans_le (hcosα_le_ψ.trans hcosψ_leA)
  have hB_pos : 0 < B := hcosα_pos.trans_le (hcosα_le_αψ.trans hcosαψ_leB)
  have hA_lt1 : A < 1 := by
    have hq2_4 : (1 - x₁ * x₂) * (1 + q2) ^ 2 ≤ 4 * q2 := by
      have hdiff : 4 * q2 - (1 - x₁ * x₂) * (1 + q2) ^ 2 =
          4 * x₁ * x₂ * (x₁ - x₂) ^ 2 / (x₁ + x₂ + 2 * x₁ * x₂) ^ 2 := by
        dsimp [q2]; field_simp [hden_pos.ne']; ring
      have hnn : 0 ≤ 4 * x₁ * x₂ * (x₁ - x₂) ^ 2 / (x₁ + x₂ + 2 * x₁ * x₂) ^ 2 := by positivity
      linarith
    have hmono : 4 * q2 / (1 + q2) ^ 2 < 4 * ρ ^ 2 / (1 + ρ ^ 2) ^ 2 := by
      have hdiff : 4 * ρ ^ 2 / (1 + ρ ^ 2) ^ 2 - 4 * q2 / (1 + q2) ^ 2 =
          4 * (ρ ^ 2 - q2) * (1 - ρ ^ 2 * q2) / ((1 + ρ ^ 2) ^ 2 * (1 + q2) ^ 2) := by
        field_simp [(by positivity : (1 + ρ ^ 2) ^ 2 ≠ 0), (by positivity : (1 + q2) ^ 2 ≠ 0)]
        ring
      have hρ2_lt1 : ρ ^ 2 < 1 := by nlinarith only [hρ0, hρ_lt1]
      have hq2_lt_ρ2 : q2 < ρ ^ 2 := hgt
      have hρ2q2 : ρ ^ 2 * q2 < 1 := by nlinarith only [hq2_pos, hq2_lt1, hρ2_lt1]
      have hnum : 0 < 4 * (ρ ^ 2 - q2) * (1 - ρ ^ 2 * q2) :=
        mul_pos (by linarith) (by linarith)
      have hpos : 0 < 4 * ρ ^ 2 / (1 + ρ ^ 2) ^ 2 - 4 * q2 / (1 + q2) ^ 2 := by
        rw [hdiff]; exact div_pos hnum (by positivity)
      linarith
    have hq2_div : 1 - x₁ * x₂ ≤ 4 * q2 / (1 + q2) ^ 2 := (le_div_iff₀ (by positivity)).mpr hq2_4
    have hlt_sq : (1 - x₁ * x₂) * (1 + ρ ^ 2) ^ 2 < 4 * ρ ^ 2 :=
      (lt_div_iff₀ (by positivity)).mp (hq2_div.trans_lt hmono)
    have hA_sq : A ^ 2 < 1 := by
      dsimp [A]; rw [div_pow, mul_pow, hcosα_sq, div_lt_one (by positivity)]; linarith
    nlinarith only [hA_pos, hA_sq]
  have hB_lt1 : B < 1 := by
    dsimp [B]; rw [div_lt_one (by positivity)]
    have hfac : 2 * ρ - ((1 - x₂) + (1 + x₂) * ρ ^ 2) = (1 - ρ) * ((1 + x₂) * ρ - (1 - x₂)) := by
      ring
    suffices hlin : 1 - x₂ < (1 + x₂) * ρ by nlinarith only [hfac, hρ_lt1, hlin]
    by_cases hx2_ge : 1 ≤ x₂
    · nlinarith only [hx2_ge, hρ0]
    · push Not at hx2_ge
      have hq2_gt : (1 - x₂) ^ 2 / (1 + x₂) ^ 2 < q2 := by
        have hdiff : q2 - (1 - x₂) ^ 2 / (1 + x₂) ^ 2 =
            4 * x₂ ^ 2 * (1 - x₁ * x₂) / ((x₁ + x₂ + 2 * x₁ * x₂) * (1 + x₂) ^ 2) := by
          dsimp [q2]; field_simp [hden_pos.ne', (by positivity : (1 + x₂) ^ 2 ≠ 0)]; ring
        have hpos : 0 < q2 - (1 - x₂) ^ 2 / (1 + x₂) ^ 2 := by
          rw [hdiff]
          exact div_pos (by nlinarith only [sq_pos_of_pos hx₂, hprod_lt1]) (by positivity)
        linarith
      have hq2_lt_ρ2 : q2 < ρ ^ 2 := hgt
      have hsq_lt : (1 - x₂) ^ 2 < ((1 + x₂) * ρ) ^ 2 := by
        have hm := (div_lt_iff₀ (by positivity : 0 < (1 + x₂) ^ 2)).mp (hq2_gt.trans hq2_lt_ρ2)
        rw [mul_pow]; linarith
      have hpos : 0 < (1 + x₂) * ρ := by positivity
      nlinarith only [hsq_lt, hpos, hx2_ge]
  -- Apply `arccos` to `cos ψ ≤ A` and `cos (α - ψ) ≤ B`, sum, and take `cos`:
  have harcA_le : Real.arccos A ≤ ψ := by
    by_contra hlt; push Not at hlt
    have := Real.strictAntiOn_cos ⟨hψ0, by linarith⟩
      ⟨Real.arccos_nonneg A, Real.arccos_le_pi A⟩ hlt
    rw [Real.cos_arccos (by linarith) hA_lt1.le] at this
    linarith
  have harcB_le : Real.arccos B ≤ α - ψ := by
    by_contra hlt; push Not at hlt
    have := Real.strictAntiOn_cos ⟨by linarith, by linarith⟩
      ⟨Real.arccos_nonneg B, Real.arccos_le_pi B⟩ hlt
    rw [Real.cos_arccos (by linarith) hB_lt1.le] at this
    linarith
  have hsum_le : Real.arccos A + Real.arccos B ≤ α := by linarith
  have hcos_sum : Real.cos α ≤ Real.cos (Real.arccos A + Real.arccos B) :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨add_nonneg (Real.arccos_nonneg A) (Real.arccos_nonneg B), by linarith⟩
      ⟨hα0.le, by linarith⟩ hsum_le
  rw [Real.cos_add, Real.cos_arccos (by linarith) hA_lt1.le,
    Real.cos_arccos (by linarith) hB_lt1.le, Real.sin_arccos, Real.sin_arccos] at hcos_sum
  have hsqrt_le : Real.sqrt (1 - A ^ 2) * Real.sqrt (1 - B ^ 2) ≤ A * B - Real.cos α := by linarith
  have hsq_ge : (1 - A ^ 2) * (1 - B ^ 2) ≤ (A * B - Real.cos α) ^ 2 := by
    have hnn1 : 0 ≤ Real.sqrt (1 - A ^ 2) * Real.sqrt (1 - B ^ 2) := by positivity
    have hsq := sq_le_sq' (by linarith) hsqrt_le
    rw [mul_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)] at hsq
    exact hsq
  have hquad_ge : 0 ≤ A ^ 2 + B ^ 2 - 2 * A * B * Real.cos α - Real.sin α ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq α]
  have hpoly_ge : 0 ≤ 4 * ρ ^ 2 * (A ^ 2 + B ^ 2 - 2 * A * B * Real.cos α - Real.sin α ^ 2) :=
    mul_nonneg (by positivity) hquad_ge
  have hpoly_eq : 4 * ρ ^ 2 * (A ^ 2 + B ^ 2 - 2 * A * B * Real.cos α - Real.sin α ^ 2) =
      (1 - x₁ * x₂) * (1 + ρ ^ 2) ^ 2 + ((1 - x₂) + (1 + x₂) * ρ ^ 2) ^ 2 -
        2 * (1 - x₁ * x₂) * (1 + ρ ^ 2) * ((1 - x₂) + (1 + x₂) * ρ ^ 2) -
          4 * ρ ^ 2 * (x₁ * x₂) := by
    dsimp [A, B]; rw [hsin_eq]
    have hρ_ne : ρ ≠ 0 := hρ0.ne'
    have h1 : 4 * ρ ^ 2 * ((Real.cos α * (1 + ρ ^ 2) / (2 * ρ)) ^ 2 +
        ((1 - x₂ + (1 + x₂) * ρ ^ 2) / (2 * ρ)) ^ 2 -
        2 * (Real.cos α * (1 + ρ ^ 2) / (2 * ρ)) * ((1 - x₂ + (1 + x₂) * ρ ^ 2) / (2 * ρ)) *
          Real.cos α - x₁ * x₂) =
        Real.cos α ^ 2 * (1 + ρ ^ 2) ^ 2 + ((1 - x₂) + (1 + x₂) * ρ ^ 2) ^ 2 -
          2 * Real.cos α ^ 2 * (1 + ρ ^ 2) * ((1 - x₂) + (1 + x₂) * ρ ^ 2) -
          4 * ρ ^ 2 * (x₁ * x₂) := by
      field_simp [hρ_ne]; ring
    rw [h1, hcosα_sq]
  rw [hpoly_eq, dcg_case2_sector_poly_id] at hpoly_ge
  have hfac1 : 0 < (x₁ + x₂ + 2 * x₁ * x₂) * ρ ^ 2 - (x₁ + x₂ - 2 * x₁ * x₂) := by
    have := (div_lt_iff₀ hden_pos).mp hgt
    linarith
  have hfac2 : ρ ^ 2 - 1 < 0 := by nlinarith only [hρ0, hρ_lt1]
  have hneg : x₂ * ((x₁ + x₂ + 2 * x₁ * x₂) * ρ ^ 2 - (x₁ + x₂ - 2 * x₁ * x₂)) * (ρ ^ 2 - 1) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hx₂ hfac1) hfac2
  linarith

-- tier: T1
/-- Full symmetric sector algebraic radius bound (`ψ ∈ [-α, α]`). -/
theorem stereo_sector_norm_sq_le {x₁ x₂ α ρ ψ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hα0 : 0 < α) (hαpi : α < Real.pi / 2)
    (hsin_eq : Real.sin α ^ 2 = x₁ * x₂) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hψ_lo : -α ≤ ψ) (hψ_hi : ψ ≤ α)
    (hne1 : ¬ (ρ = 1 ∧ ψ = -α)) (hne2 : ¬ (ρ = 1 ∧ ψ = α))
    (hnot_F : 2 * ρ * Real.cos ψ ≤ Real.cos α * (ρ ^ 2 + 1))
    (hnot_B1 : 2 * ρ * Real.cos (ψ + α) ≤ (1 - x₁) + (1 + x₁) * ρ ^ 2)
    (hnot_B2 : 2 * ρ * Real.cos (α - ψ) ≤ (1 - x₂) + (1 + x₂) * ρ ^ 2) :
    ρ ^ 2 ≤ (x₁ + x₂ - 2 * x₁ * x₂) / (x₁ + x₂ + 2 * x₁ * x₂) := by
  by_cases hψ0 : 0 ≤ ψ
  · exact stereo_half_sector_norm_sq_le hx₁ hx₂ hα0 hαpi hsin_eq hρ0 hρ1 hψ0 hψ_hi hne2
      hnot_F hnot_B2
  · push Not at hψ0
    have h := stereo_half_sector_norm_sq_le hx₂ hx₁ hα0 hαpi (by rw [mul_comm]; exact hsin_eq)
      hρ0 hρ1 (by linarith : 0 ≤ -ψ) (by linarith : -ψ ≤ α)
      (fun ⟨h1, h2⟩ ↦ hne1 ⟨h1, by linarith⟩)
      (by rwa [Real.cos_neg])
      (by rw [show α - -ψ = ψ + α by ring]; exact hnot_B1)
    have hsym : (x₂ + x₁ - 2 * x₂ * x₁) / (x₂ + x₁ + 2 * x₂ * x₁) =
        (x₁ + x₂ - 2 * x₁ * x₂) / (x₁ + x₂ + 2 * x₁ * x₂) := by ring
    rwa [hsym] at h

-- tier: T1
/-- Case-1 distance bound in the two sectors adjacent to the dominant disk `B_M'` (`xM ≥ 24`):
any point `z` outside `(B_M')^\circ` with `‖z‖^2 ≤ |q|^2` lies within `28 / 100` of
`-e^{i θ_M}`. -/
theorem stereo_case1_adjacent_sector_bound {xM x₂ gap θM : ℝ} {z : ℂ}
    (hxM : 24 ≤ xM) (hx₂ : 0 < x₂) (hx₂_le : x₂ ≤ xM⁻¹)
    (hsin_eq : Real.sin (gap / 2) ^ 2 = xM * x₂)
    (hgap_lo : 11 * Real.pi / 12 < gap) (hgap_hi : gap < Real.pi)
    (hz_le : ‖z‖ ^ 2 ≤ (xM + x₂ - 2 * xM * x₂) / (xM + x₂ + 2 * xM * x₂))
    (hnot_BM : 2 * (z.re * Real.cos θM + z.im * Real.sin θM) ≤
      (1 + xM) * Complex.normSq z + (1 - xM)) :
    ‖z - (-Complex.exp ((θM : ℂ) * Complex.I))‖ ≤ 28 / 100 := by
  have hxM_pos : 0 < xM := by linarith
  set w : ℂ := z * Complex.exp (((-θM : ℝ) : ℂ) * Complex.I)
  have hexp_n : ‖Complex.exp (((-θM : ℝ) : ℂ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I (-θM)
  have hnorm_eq : ‖z - (-Complex.exp ((θM : ℂ) * Complex.I))‖ = ‖w + 1‖ := by
    have hmul : (z - (-Complex.exp ((θM : ℂ) * Complex.I))) *
        Complex.exp (((-θM : ℝ) : ℂ) * Complex.I) = w + 1 := by
      dsimp [w]; rw [sub_neg_eq_add, add_mul, ← Complex.exp_add]
      have h0 : (θM : ℂ) * Complex.I + ((-θM : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero]
    rw [← mul_one ‖z - (-Complex.exp ((θM : ℂ) * Complex.I))‖, ← hexp_n, ← norm_mul, hmul]
  rw [hnorm_eq]
  have hw_re : w.re = z.re * Real.cos θM + z.im * Real.sin θM := by
    dsimp [w]; rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Real.cos_neg, Real.sin_neg]; ring
  have hw_ns : Complex.normSq w = Complex.normSq z := by
    dsimp [w]
    rw [map_mul, Complex.normSq_eq_norm_sq (Complex.exp (((-θM : ℝ) : ℂ) * Complex.I)),
      hexp_n, one_pow, mul_one]
  have hw1_sq : ‖w + 1‖ ^ 2 = Complex.normSq z + 2 * w.re + 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, add_zero, ← hw_ns, Complex.normSq_apply]; ring
  have h1 : ‖w + 1‖ ^ 2 ≤ (2 + xM) * ‖z‖ ^ 2 - (xM - 2) := by
    rw [Complex.normSq_eq_norm_sq] at hnot_BM
    rw [hw1_sq, hw_re, Complex.normSq_eq_norm_sq]; linarith
  have hden_pos : 0 < xM + x₂ + 2 * xM * x₂ := by positivity
  have h2 : (2 + xM) * ‖z‖ ^ 2 - (xM - 2) ≤
      4 * (xM * (1 - xM * x₂) + x₂) / (xM + x₂ + 2 * xM * x₂) := by
    have hmul := mul_le_mul_of_nonneg_left hz_le (by linarith : 0 ≤ 2 + xM)
    have hrew : (2 + xM) * ((xM + x₂ - 2 * xM * x₂) / (xM + x₂ + 2 * xM * x₂)) - (xM - 2) =
        4 * (xM * (1 - xM * x₂) + x₂) / (xM + x₂ + 2 * xM * x₂) := by
      field_simp [hden_pos.ne']; ring
    linarith
  have h1m : 1 - xM * x₂ ≤ (Real.pi / 24) ^ 2 := by
    have hcos : 1 - xM * x₂ = Real.sin ((Real.pi - gap) / 2) ^ 2 := by
      rw [← hsin_eq, show (Real.pi - gap) / 2 = Real.pi / 2 - gap / 2 by ring,
        Real.sin_pi_div_two_sub]
      linarith [Real.cos_sq_add_sin_sq (gap / 2)]
    rw [hcos]
    have harg0 : 0 ≤ (Real.pi - gap) / 2 := by linarith
    have harg_le : (Real.pi - gap) / 2 ≤ Real.pi / 24 := by linarith
    have hsin_le : Real.sin ((Real.pi - gap) / 2) ≤ Real.pi / 24 :=
      (Real.sin_le harg0).trans harg_le
    have hsin_nn : 0 ≤ Real.sin ((Real.pi - gap) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi harg0 (by linarith)
    nlinarith
  have hpi_lt : Real.pi < (315 : ℝ) / 100 := by linarith [Real.pi_lt_d2]
  have hnum_le : 4 * (xM * (1 - xM * x₂) + x₂) ≤
      4 * (xM * ((315 : ℝ) / 2400) ^ 2 + xM⁻¹) := by
    have hpi_sq : (Real.pi / 24) ^ 2 ≤ ((315 : ℝ) / 2400) ^ 2 := by
      have : Real.pi / 24 ≤ (315 : ℝ) / 2400 := by linarith
      nlinarith [Real.pi_pos]
    nlinarith
  have hden_ge : xM ≤ xM + x₂ + 2 * xM * x₂ := by nlinarith [mul_pos hxM_pos hx₂]
  have hfrac_le : 4 * (xM * (1 - xM * x₂) + x₂) / (xM + x₂ + 2 * xM * x₂) ≤ (28 / 100 : ℝ) ^ 2 := by
    calc 4 * (xM * (1 - xM * x₂) + x₂) / (xM + x₂ + 2 * xM * x₂)
        ≤ 4 * (xM * ((315 : ℝ) / 2400) ^ 2 + xM⁻¹) / xM :=
          div_le_div₀ (by positivity) hnum_le hxM_pos hden_ge
      _ = 4 * (((315 : ℝ) / 2400) ^ 2 + (xM ^ 2)⁻¹) := by field_simp [hxM_pos.ne']
      _ ≤ 4 * (((315 : ℝ) / 2400) ^ 2 + (24 ^ 2 : ℝ)⁻¹) := by
          have hinv : (xM ^ 2)⁻¹ ≤ (24 ^ 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by nlinarith)
          linarith
      _ ≤ (28 / 100 : ℝ) ^ 2 := by norm_num
  have hsq : ‖w + 1‖ ^ 2 ≤ (28 / 100 : ℝ) ^ 2 := h1.trans (h2.trans hfrac_le)
  nlinarith [norm_nonneg (w + 1)]

-- tier: T1
/-- Case-1 distance bound in the far arc `|φ - (θ_M + π)| ≤ π / 12`: any `z ∈ closedBall 0 1`
outside `(B_M')^\circ` (`xM ≥ 24`) with polar angle within `π / 12` of `θ_M + π` lies within
`28 / 100` of `-e^{i θ_M}`. -/
theorem stereo_case1_far_arc_bound {xM θM δ : ℝ} {z : ℂ}
    (hxM : 24 ≤ xM) (hz1 : ‖z‖ ≤ 1)
    (hnot_BM : ‖z - (((1 - xM / (1 + xM) : ℝ) : ℂ) * Complex.exp ((θM : ℂ) * Complex.I))‖ ≥
      xM / (1 + xM))
    (hδ : |δ| ≤ Real.pi / 12)
    (hz_polar : z = (‖z‖ : ℂ) * (-Complex.exp (((θM + δ : ℝ) : ℂ) * Complex.I))) :
    ‖z - (-Complex.exp ((θM : ℂ) * Complex.I))‖ ≤ 28 / 100 := by
  have hxM_pos : 0 < xM := by linarith
  have hρ_ge : (24 / 25 : ℝ) ≤ xM / (1 + xM) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 25) (by linarith)]; linarith
  have hz_ge : (23 / 25 : ℝ) ≤ ‖z‖ := by
    have hcenter_n : ‖(((1 - xM / (1 + xM) : ℝ) : ℂ) * Complex.exp ((θM : ℂ) * Complex.I))‖ =
        1 - xM / (1 + xM) := by
      have hlt1 : xM / (1 + xM) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith),
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have htri := norm_sub_le z (((1 - xM / (1 + xM) : ℝ) : ℂ) * Complex.exp ((θM : ℂ) * Complex.I))
    rw [hcenter_n] at htri
    linarith
  have hdiff_eq : z - (-Complex.exp ((θM : ℂ) * Complex.I)) =
      Complex.exp ((θM : ℂ) * Complex.I) * (1 - (‖z‖ : ℂ) * Complex.exp ((δ : ℂ) * Complex.I)) := by
    conv_lhs => rw [hz_polar]
    have hexp : Complex.exp (((θM + δ : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((θM : ℂ) * Complex.I) * Complex.exp ((δ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hexp]; ring
  rw [hdiff_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsq : ‖1 - (‖z‖ : ℂ) * Complex.exp ((δ : ℂ) * Complex.I)‖ ^ 2 =
      (1 - ‖z‖) ^ 2 + 4 * ‖z‖ * Real.sin (δ / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero, zero_sub]
    have hcos_id : Real.cos δ = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
      have h := Real.cos_two_mul (δ / 2)
      rw [show 2 * (δ / 2) = δ by ring] at h
      linarith [Real.cos_sq_add_sin_sq (δ / 2)]
    have hcs := Real.cos_sq_add_sin_sq δ
    nlinarith [sq (Real.cos δ), sq (Real.sin δ)]
  have hpi_lt : Real.pi < (315 : ℝ) / 100 := by linarith [Real.pi_lt_d2]
  have hsin_sq : Real.sin (δ / 2) ^ 2 ≤ ((315 : ℝ) / 2400) ^ 2 := by
    have habs : |Real.sin (δ / 2)| ≤ |δ / 2| := Real.abs_sin_le_abs
    have hle : |δ / 2| ≤ (315 : ℝ) / 2400 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have := habs.trans hle
    rw [← sq_abs (Real.sin (δ / 2))]
    nlinarith [abs_nonneg (Real.sin (δ / 2))]
  have hle_sq : ‖1 - (‖z‖ : ℂ) * Complex.exp ((δ : ℂ) * Complex.I)‖ ^ 2 ≤ (28 / 100 : ℝ) ^ 2 := by
    rw [hsq]
    have h1 : (1 - ‖z‖) ^ 2 ≤ (2 / 25 : ℝ) ^ 2 := by nlinarith
    have h2 : 4 * ‖z‖ * Real.sin (δ / 2) ^ 2 ≤ 4 * ((315 : ℝ) / 2400) ^ 2 := by
      nlinarith [sq_nonneg (Real.sin (δ / 2)), norm_nonneg z]
    linarith [show (2 / 25 : ℝ) ^ 2 + 4 * ((315 : ℝ) / 2400) ^ 2 ≤ (28 / 100 : ℝ) ^ 2 by norm_num]
  nlinarith [norm_nonneg (1 - (‖z‖ : ℂ) * Complex.exp ((δ : ℂ) * Complex.I))]

-- tier: T1
/-- Sector decomposition of `ℂ \ {0}` by cyclic angles `θ : Fin k → ℝ` in `(-π, π]`. -/
theorem exists_sector_of_ne_zero {k : ℕ} (hk : 3 ≤ k) {θ : Fin k → ℝ}
    (_hθ_mono : StrictMono θ) (hθ_Ioc : ∀ i, θ i ∈ Set.Ioc (-Real.pi) Real.pi)
    {z : ℂ} (_hz : z ≠ 0) :
    let gap (i : Fin k) : ℝ :=
      if h : i.1 + 1 < k then θ ⟨i.1 + 1, h⟩ - θ i else θ ⟨0, by omega⟩ + 2 * Real.pi - θ i
    ∃ (i : Fin k) (ψ : ℝ),
      -(gap i / 2) ≤ ψ ∧ ψ ≤ gap i / 2 ∧
      z = (‖z‖ : ℂ) * Complex.exp (((θ i + gap i / 2 + ψ : ℝ) : ℂ) * Complex.I) := by
  dsimp only
  let gap (i : Fin k) : ℝ :=
    if h : i.1 + 1 < k then θ ⟨i.1 + 1, h⟩ - θ i else θ ⟨0, by omega⟩ + 2 * Real.pi - θ i
  set φ := z.arg
  have hφ_Ioc : φ ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc z
  have hz_eq : z = (‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I z).symm
  have hgap_last : gap ⟨k - 1, by omega⟩ = θ ⟨0, by omega⟩ + 2 * Real.pi - θ ⟨k - 1, by omega⟩ := by
    dsimp only [gap]; rw [dite_eq_right_of_eq_false (eq_false (by omega))]
  by_cases hlt0 : φ < θ ⟨0, by omega⟩
  · refine ⟨⟨k - 1, by omega⟩,
      (φ + 2 * Real.pi) - (θ ⟨k - 1, by omega⟩ + gap ⟨k - 1, by omega⟩ / 2),
      ?_, ?_, ?_⟩
    · rw [hgap_last]; linarith [(hθ_Ioc ⟨k - 1, by omega⟩).2, hφ_Ioc.1]
    · rw [hgap_last]; linarith
    · rw [show θ ⟨k - 1, by omega⟩ + gap ⟨k - 1, by omega⟩ / 2 +
          ((φ + 2 * Real.pi) - (θ ⟨k - 1, by omega⟩ + gap ⟨k - 1, by omega⟩ / 2)) =
          φ + 2 * Real.pi by ring]
      conv_lhs => rw [hz_eq]
      congr 1
      rw [show ((φ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
        (φ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  · push Not at hlt0
    by_cases hge_last : θ ⟨k - 1, by omega⟩ ≤ φ
    · refine ⟨⟨k - 1, by omega⟩, φ - (θ ⟨k - 1, by omega⟩ + gap ⟨k - 1, by omega⟩ / 2),
        ?_, ?_, ?_⟩
      · rw [hgap_last]; linarith
      · rw [hgap_last]; linarith [(hθ_Ioc ⟨0, by omega⟩).1, hφ_Ioc.2]
      · rw [show θ ⟨k - 1, by omega⟩ + gap ⟨k - 1, by omega⟩ / 2 +
            (φ - (θ ⟨k - 1, by omega⟩ + gap ⟨k - 1, by omega⟩ / 2)) = φ by ring]
        exact hz_eq
    · push Not at hge_last
      let S : Finset (Fin k) := Finset.univ.filter fun l ↦ θ l ≤ φ
      have hS_ne : S.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt0⟩⟩
      obtain ⟨i, hiS, hi_max⟩ := S.exists_max_image (fun l : Fin k ↦ l.1) hS_ne
      have hi_le : θ i ≤ φ := (Finset.mem_filter.mp hiS).2
      have hi_lt : i.1 + 1 < k := by
        by_contra hge
        have heq : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; have := i.2; omega)
        rw [heq] at hi_le; linarith
      have hi_next : φ < θ ⟨i.1 + 1, hi_lt⟩ := by
        by_contra hle; push Not at hle
        have hmem : (⟨i.1 + 1, hi_lt⟩ : Fin k) ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
        have := hi_max ⟨i.1 + 1, hi_lt⟩ hmem
        dsimp at this; omega
      have hgap_i : gap i = θ ⟨i.1 + 1, hi_lt⟩ - θ i := by
        dsimp only [gap]; rw [dite_eq_left_of_eq_true (eq_true hi_lt)]
      refine ⟨i, φ - (θ i + gap i / 2), ?_, ?_, ?_⟩
      · rw [hgap_i]; linarith
      · rw [hgap_i]; linarith
      · rw [show θ i + gap i / 2 + (φ - (θ i + gap i / 2)) = φ by ring]; exact hz_eq

namespace CanonicalMidsphere3

variable {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P)

-- tier: T2
/-- **Dual Facet Stereographic Disk Characterization**: for an incident facet `F` containing vertex
`v` and two neighbors `w₁, w₂` whose stereographic tangency angles `θ₁ < θ₂` have gap
`θ₂ - θ₁ ∈ (0, π)`, the half-space inequality `⟪n_F, Ψ_r(z)⟫ ≤ s_F` on `S^2(0, 1)` is equivalent
to the exact stereographic disk exclusion inequality
`2 (z.re cos m + z.im sin m) ≤ cos α (|z|^2 + 1)`, where `m = (θ₁ + θ₂)/2` and `α = (θ₂ - θ₁)/2`.
-/
theorem dual_facet_stereo_ineq (hseg : C.HasEdgeSegmentTangency) (v : C.P_can.Vertex)
    {e₁ e₂ : Euc 3}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (hvh : ‖‖v.1 - C.c‖⁻¹ • (v.1 - C.c)‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫ = 0)
    (he₁v : ⟪e₁, ‖v.1 - C.c‖⁻¹ • (v.1 - C.c)⟫ = 0)
    (he₂v : ⟪e₂, ‖v.1 - C.c‖⁻¹ • (v.1 - C.c)⟫ = 0)
    {w₁ w₂ : C.P_can.Vertex}
    (hadj₁ : C.P_can.oneSkeleton.Adj v w₁) (hadj₂ : C.P_can.oneSkeleton.Adj v w₂)
    {θ₁ θ₂ : ℝ} (hΔ_pos : 0 < θ₂ - θ₁) (hΔ_lt : θ₂ - θ₁ < Real.pi)
    (hp₁ : rescaledStereoProj e₁ e₂ (‖v.1 - C.c‖⁻¹ • (v.1 - C.c))
      (Real.tan (C.canCapAngle v / 2)) (C.r_mid⁻¹ • (C.tangencyPoint s(v, w₁) - C.c)) =
        Complex.exp ((θ₁ : ℂ) * Complex.I))
    (hp₂ : rescaledStereoProj e₁ e₂ (‖v.1 - C.c‖⁻¹ • (v.1 - C.c))
      (Real.tan (C.canCapAngle v / 2)) (C.r_mid⁻¹ • (C.tangencyPoint s(v, w₂) - C.c)) =
        Complex.exp ((θ₂ : ℂ) * Complex.I))
    {F : C.P_can.Facet} (hvF : v ∈ F.vertices) (hw₁F : w₁ ∈ F.vertices) (hw₂F : w₂ ∈ F.vertices)
    (z : ℂ) :
    ⟪C.facetOutwardNormal F,
        invRescaledStereoProj e₁ e₂ (‖v.1 - C.c‖⁻¹ • (v.1 - C.c))
          (Real.tan (C.canCapAngle v / 2)) z⟫ ≤ C.facetSupportRatio F ↔
      2 * (z.re * Real.cos ((θ₁ + θ₂) / 2) + z.im * Real.sin ((θ₁ + θ₂) / 2)) ≤
        Real.cos ((θ₂ - θ₁) / 2) * (Complex.normSq z + 1) := by
  set v_hat : Euc 3 := ‖v.1 - C.c‖⁻¹ • (v.1 - C.c)
  set r : ℝ := Real.tan (C.canCapAngle v / 2)
  set n : Euc 3 := C.facetOutwardNormal F
  set sF : ℝ := C.facetSupportRatio F
  set m : ℝ := (θ₁ + θ₂) / 2
  set α : ℝ := (θ₂ - θ₁) / 2
  have hαv := C.canCapAngle_mem_Ioo v
  have hr_pos : 0 < r := Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos hαv.1)
    (by linarith [hαv.2, Real.pi_pos])
  have hsF_pos : 0 < sF := div_pos (C.facetSupportDist_pos F) C.r_mid_pos
  have hcosα_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by dsimp [α]; linarith [Real.pi_pos], by dsimp [α]; linarith⟩
  have hsinα_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [α]; linarith) (by dsimp [α]; linarith [Real.pi_pos])
  have hsinαv_pos : 0 < Real.sin (C.canCapAngle v) :=
    Real.sin_pos_of_pos_of_lt_pi hαv.1 (by linarith [hαv.2, Real.pi_pos])
  -- Half-angle tangent identities for `r = tan(α_v / 2)`:
  have hcos_half_pos : 0 < Real.cos (C.canCapAngle v / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hαv.1, Real.pi_pos], by linarith [hαv.2, Real.pi_pos]⟩
  have h1r2 : 1 + r ^ 2 = (Real.cos (C.canCapAngle v / 2) ^ 2)⁻¹ := by
    dsimp [r]; rw [Real.tan_eq_sin_div_cos, div_pow]
    field_simp [hcos_half_pos.ne']; linarith [Real.cos_sq_add_sin_sq (C.canCapAngle v / 2)]
  have hsin_r : Real.sin (C.canCapAngle v) = 2 * r / (1 + r ^ 2) := by
    rw [show C.canCapAngle v = 2 * (C.canCapAngle v / 2) by ring, Real.sin_two_mul, h1r2]
    dsimp [r]; rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_half_pos.ne']
  have hcos_r : Real.cos (C.canCapAngle v) = (1 - r ^ 2) / (1 + r ^ 2) := by
    rw [show C.canCapAngle v = 2 * (C.canCapAngle v / 2) by ring, Real.cos_two_mul, h1r2]
    dsimp [r]; rw [Real.tan_eq_sin_div_cos, div_pow]
    field_simp [hcos_half_pos.ne']; linarith [Real.cos_sq_add_sin_sq (C.canCapAngle v / 2)]
  -- Step 1: `⟪n, v_hat⟫ = sF * cos α_v`:
  have hnv_pos : 0 < ‖v.1 - C.c‖ := by
    rw [← dist_eq_norm]; exact C.r_mid_pos.trans (C.r_mid_lt_dist_vertex_center v)
  have hn3 : ⟪n, v_hat⟫ = sF * Real.cos (C.canCapAngle v) := by
    rw [(C.cos_and_sin_canCapAngle v).1]
    dsimp [v_hat, sF, facetSupportRatio, canVertexNormRatio]
    rw [inner_smul_right, C.inner_facetOutwardNormal_eq_on_facet F ((F.mem_vertices_iff v).mp hvF),
      dist_eq_norm]
    field_simp [C.r_mid_pos.ne', hnv_pos.ne']
  -- Step 2: `⟪n, Ψ_r(e^{i θ₁})⟫ = sF` and `⟪n, Ψ_r(e^{i θ₂})⟫ = sF`:
  have hpt_eq : ∀ {w : C.P_can.Vertex} (hadj : C.P_can.oneSkeleton.Adj v w)
      (hwF : w ∈ F.vertices) {θ : ℝ},
      rescaledStereoProj e₁ e₂ v_hat r (C.r_mid⁻¹ • (C.tangencyPoint s(v, w) - C.c)) =
        Complex.exp ((θ : ℂ) * Complex.I) →
      ⟪n, e₁⟫ * Real.cos θ + ⟪n, e₂⟫ * Real.sin θ = sF * Real.sin (C.canCapAngle v) := by
    intro w hadj hwF θ hproj
    set p_u : Euc 3 := C.r_mid⁻¹ • (C.tangencyPoint s(v, w) - C.c)
    have hpu_n : ‖p_u‖ = 1 := by
      dsimp [p_u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos C.r_mid_pos,
        C.norm_tangencyPoint_sub_center (C.P_can.oneSkeleton.mem_edgeSet.mpr hadj),
        inv_mul_cancel₀ C.r_mid_pos.ne']
    have hpu_v : ⟪p_u, v_hat⟫ = Real.cos (C.canCapAngle v) := by
      have hin := C.inner_tangencyPoint_eq_sq_of_mem_edge_line hadj
        (subset_affineSpan ℝ ({v.1, w.1} : Set (Euc 3)) (Set.mem_insert v.1 _))
      rw [(C.cos_and_sin_canCapAngle v).1]
      dsimp [p_u, v_hat, canVertexNormRatio]
      rw [real_inner_smul_left, inner_smul_right, hin, dist_eq_norm]
      field_simp [C.r_mid_pos.ne', hnv_pos.ne']
    have hcos_lt1 : Real.cos (C.canCapAngle v) < 1 := by
      simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hαv.1.le, by linarith [hαv.2, Real.pi_pos]⟩ hαv.1
    have hinv_eq : invRescaledStereoProj e₁ e₂ v_hat r
        (Complex.exp ((θ : ℂ) * Complex.I)) = p_u := by
      rw [← hproj]
      exact (rescaledStereoProj_inv_identities he₁ he₂ hvh he₁₂ he₁v he₂v hr_pos).2
        p_u hpu_n (hpu_v ▸ hcos_lt1)
    have hpu_F : C.tangencyPoint s(v, w) ∈ F.carrier :=
      F.convex.segment_subset ((F.mem_vertices_iff v).mp hvF) ((F.mem_vertices_iff w).mp hwF)
        (hseg hadj)
    have hnpu : ⟪n, p_u⟫ = sF := by
      dsimp [p_u, sF, facetSupportRatio]
      rw [inner_smul_right, C.inner_facetOutwardNormal_eq_on_facet F hpu_F, inv_mul_eq_div]
    rw [← hinv_eq] at hnpu
    have hns1 : Complex.normSq (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
    simp only [invRescaledStereoProj, inner_add_right, inner_smul_right, hns1,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hn3] at hnpu
    have hrew : 2 * r * Real.cos θ / (1 + r ^ 2) * ⟪n, e₁⟫ +
        2 * r * Real.sin θ / (1 + r ^ 2) * ⟪n, e₂⟫ +
        (1 - r ^ 2) / (1 + r ^ 2) * (sF * Real.cos (C.canCapAngle v)) =
        Real.sin (C.canCapAngle v) * (⟪n, e₁⟫ * Real.cos θ + ⟪n, e₂⟫ * Real.sin θ) +
        sF * Real.cos (C.canCapAngle v) ^ 2 := by
      rw [hsin_r, hcos_r]; ring
    rw [hrew] at hnpu
    have hcs := Real.cos_sq_add_sin_sq (C.canCapAngle v)
    have hsub : Real.sin (C.canCapAngle v) * (⟪n, e₁⟫ * Real.cos θ + ⟪n, e₂⟫ * Real.sin θ) =
        Real.sin (C.canCapAngle v) * (sF * Real.sin (C.canCapAngle v)) := by
      linear_combination hnpu - sF * hcs
    exact mul_left_cancel₀ hsinαv_pos.ne' hsub
  have heq1 := hpt_eq hadj₁ hw₁F hp₁
  have heq2 := hpt_eq hadj₂ hw₂F hp₂
  -- Step 3: Solve the 2×2 system for `(⟪n, e₁⟫, ⟪n, e₂⟫)`:
  set A := ⟪n, e₁⟫ * Real.cos m + ⟪n, e₂⟫ * Real.sin m
  set B := -⟪n, e₁⟫ * Real.sin m + ⟪n, e₂⟫ * Real.cos m
  have hsys1 : A * Real.cos α - B * Real.sin α = sF * Real.sin (C.canCapAngle v) := by
    have hθ₁ : θ₁ = m - α := by dsimp [m, α]; ring
    rw [hθ₁, Real.cos_sub, Real.sin_sub] at heq1
    dsimp [A, B]; linarith
  have hsys2 : A * Real.cos α + B * Real.sin α = sF * Real.sin (C.canCapAngle v) := by
    have hθ₂ : θ₂ = m + α := by dsimp [m, α]; ring
    rw [hθ₂, Real.cos_add, Real.sin_add] at heq2
    dsimp [A, B]; linarith
  have hB0 : B = 0 := by nlinarith only [hsys1, hsys2, hsinα_pos]
  have hA_eq : A = sF * Real.sin (C.canCapAngle v) / Real.cos α :=
    eq_div_of_mul_eq hcosα_pos.ne' (by linarith)
  have hn1 : ⟪n, e₁⟫ = (sF * Real.sin (C.canCapAngle v) / Real.cos α) * Real.cos m := by
    have hid : ⟪n, e₁⟫ = A * Real.cos m - B * Real.sin m := by
      dsimp [A, B]; linear_combination -⟪n, e₁⟫ * Real.cos_sq_add_sin_sq m
    rw [hid, hA_eq, hB0, zero_mul, sub_zero]
  have hn2 : ⟪n, e₂⟫ = (sF * Real.sin (C.canCapAngle v) / Real.cos α) * Real.sin m := by
    have hid : ⟪n, e₂⟫ = A * Real.sin m + B * Real.cos m := by
      dsimp [A, B]; linear_combination -⟪n, e₂⟫ * Real.cos_sq_add_sin_sq m
    rw [hid, hA_eq, hB0, zero_mul, add_zero]
  -- Step 4: Evaluate `⟪n, Ψ_r(z)⟫ - sF` exactly:
  have hden_pos : 0 < Complex.normSq z + r ^ 2 :=
    add_pos_of_nonneg_of_pos (Complex.normSq_nonneg z) (sq_pos_of_pos hr_pos)
  have hdiff : ⟪n, invRescaledStereoProj e₁ e₂ v_hat r z⟫ - sF =
      (sF * (2 * r ^ 2 / (1 + r ^ 2)) / ((Complex.normSq z + r ^ 2) * Real.cos α)) *
        (2 * (z.re * Real.cos m + z.im * Real.sin m) - Real.cos α * (Complex.normSq z + 1)) := by
    simp only [invRescaledStereoProj, inner_add_right, inner_smul_right, hn1, hn2, hn3]
    rw [hsin_r, hcos_r]
    field_simp [hden_pos.ne', hcosα_pos.ne', (by positivity : 1 + r ^ 2 ≠ 0)]; ring
  have hcoeff_pos :
      0 < sF * (2 * r ^ 2 / (1 + r ^ 2)) / ((Complex.normSq z + r ^ 2) * Real.cos α) := by
    positivity
  constructor
  · intro hle
    have : ⟪n, invRescaledStereoProj e₁ e₂ v_hat r z⟫ - sF ≤ 0 := sub_nonpos.mpr hle
    rw [hdiff] at this
    have := nonpos_of_mul_nonpos_right this hcoeff_pos
    linarith
  · intro hle
    suffices ⟪n, invRescaledStereoProj e₁ e₂ v_hat r z⟫ - sF ≤ 0 by linarith
    rw [hdiff]
    exact mul_nonpos_of_nonneg_of_nonpos hcoeff_pos.le (by linarith)

-- tier: T2
/-- Stereographic image properties of every edge tangency point `C.tangencyPoint e` relative to
the cyclic neighbor disk packing around a vertex `v` in a simplicial canonical midsphere
realization: `z_e ∈ closedBall 0 1`, avoids all open primal neighbor disks `ball z_i ρ_i` and all
open dual facet disks `D_{F_i}^\circ`, and (when `v ∉ e`) avoids every boundary point `e^{i θ_i}`.
-/
theorem stereo_edge_outside_caps (hseg : C.HasEdgeSegmentTangency)
    (_hSimp : IsSimplicialPolytope C.P_can) (v : C.P_can.Vertex)
    {e₁ e₂ : Euc 3} {w : Fin (C.P_can.oneSkeleton.degree v) ≃
      ↥(C.P_can.oneSkeleton.neighborFinset v)}
    {θ : Fin (C.P_can.oneSkeleton.degree v) → ℝ}
    (hk : 3 ≤ C.P_can.oneSkeleton.degree v)
    (hrv : 0 < Real.tan (C.canCapAngle v / 2))
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (hvh : ‖‖v.1 - C.c‖⁻¹ • (v.1 - C.c)‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫ = 0)
    (he₁v : ⟪e₁, ‖v.1 - C.c‖⁻¹ • (v.1 - C.c)⟫ = 0)
    (he₂v : ⟪e₂, ‖v.1 - C.c‖⁻¹ • (v.1 - C.c)⟫ = 0)
    (hgap : ∀ i : Fin (C.P_can.oneSkeleton.degree v),
      let k := C.P_can.oneSkeleton.degree v
      let g := if h : i.1 + 1 < k then θ ⟨i.1 + 1, h⟩ - θ i else θ ⟨0, by omega⟩ + 2 * Real.pi - θ i
      0 < g ∧ g < Real.pi)
    (hdisks : ∀ i : Fin (C.P_can.oneSkeleton.degree v),
      let x_i := C.stereoNeighborRatio v (w i).1
      let ρ_i := x_i / (1 + x_i)
      let uθ_i : ℂ := Complex.exp ((θ i : ℂ) * Complex.I)
      let z_i : ℂ := ((1 - ρ_i : ℝ) : ℂ) * uθ_i
      0 < ρ_i ∧ ρ_i < 1 ∧
      Metric.closedBall z_i ρ_i ⊆ Metric.closedBall (0 : ℂ) 1 ∧
      rescaledStereoProj e₁ e₂ (‖v.1 - C.c‖⁻¹ • (v.1 - C.c)) (Real.tan (C.canCapAngle v / 2))
        (C.r_mid⁻¹ • (C.tangencyPoint s(v, (w i).1) - C.c)) = uθ_i ∧
      (∀ z : ℂ,
        (Real.cos (C.canCapAngle (w i).1) ≤
            ⟪invRescaledStereoProj e₁ e₂ (‖v.1 - C.c‖⁻¹ • (v.1 - C.c))
                (Real.tan (C.canCapAngle v / 2)) z,
              ‖(w i).1.1 - C.c‖⁻¹ • ((w i).1.1 - C.c)⟫ ↔
          z ∈ Metric.closedBall z_i ρ_i) ∧
        (Real.cos (C.canCapAngle (w i).1) <
            ⟪invRescaledStereoProj e₁ e₂ (‖v.1 - C.c‖⁻¹ • (v.1 - C.c))
                (Real.tan (C.canCapAngle v / 2)) z,
              ‖(w i).1.1 - C.c‖⁻¹ • ((w i).1.1 - C.c)⟫ ↔
          z ∈ Metric.ball z_i ρ_i)))
    (hsimp_f : ∀ i : Fin (C.P_can.oneSkeleton.degree v),
      let k := C.P_can.oneSkeleton.degree v
      let nxt : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
      C.P_can.oneSkeleton.Adj (w i).1 (w nxt).1 ∧
      ∃ F ∈ C.P_can.facets, F.vertices = {v, (w i).1, (w nxt).1})
    {e : Sym2 C.P_can.Vertex} (he : e ∈ C.P_can.oneSkeleton.edgeFinset) :
    let k := C.P_can.oneSkeleton.degree v
    let v_hat : Euc 3 := ‖v.1 - C.c‖⁻¹ • (v.1 - C.c)
    let r_v : ℝ := Real.tan (C.canCapAngle v / 2)
    let p_u : Euc 3 := C.r_mid⁻¹ • (C.tangencyPoint e - C.c)
    let z_e : ℂ := rescaledStereoProj e₁ e₂ v_hat r_v p_u
    let gap (i : Fin k) : ℝ :=
      if h : i.1 + 1 < k then θ ⟨i.1 + 1, h⟩ - θ i else θ ⟨0, by omega⟩ + 2 * Real.pi - θ i
    ‖p_u‖ = 1 ∧ ⟪p_u, v_hat⟫ ≤ Real.cos (C.canCapAngle v) ∧
    invRescaledStereoProj e₁ e₂ v_hat r_v z_e = p_u ∧ ‖z_e‖ ≤ 1 ∧
    (∀ i : Fin k,
      let x_i := C.stereoNeighborRatio v (w i).1
      let ρ_i := x_i / (1 + x_i)
      let z_i : ℂ := ((1 - ρ_i : ℝ) : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I)
      z_e ∉ Metric.ball z_i ρ_i ∧
      2 * (z_e.re * Real.cos (θ i) + z_e.im * Real.sin (θ i)) ≤
        (1 - x_i) + (1 + x_i) * Complex.normSq z_e) ∧
    (∀ i : Fin k,
      2 * (z_e.re * Real.cos (θ i + gap i / 2) + z_e.im * Real.sin (θ i + gap i / 2)) ≤
        Real.cos (gap i / 2) * (Complex.normSq z_e + 1)) ∧
    (v ∈ e → ⟪p_u, v_hat⟫ = Real.cos (C.canCapAngle v)) ∧
    (∀ i : Fin k, e ≠ s(v, (w i).1) → z_e ≠ Complex.exp ((θ i : ℂ) * Complex.I)) := by
  dsimp only
  let k := C.P_can.oneSkeleton.degree v
  set v_hat : Euc 3 := ‖v.1 - C.c‖⁻¹ • (v.1 - C.c)
  set r_v : ℝ := Real.tan (C.canCapAngle v / 2)
  set p_u : Euc 3 := C.r_mid⁻¹ • (C.tangencyPoint e - C.c)
  set z_e : ℂ := rescaledStereoProj e₁ e₂ v_hat r_v p_u
  let gap (i : Fin k) : ℝ :=
    if h : i.1 + 1 < k then θ ⟨i.1 + 1, h⟩ - θ i else θ ⟨0, by omega⟩ + 2 * Real.pi - θ i
  have he_edge : e ∈ C.P_can.oneSkeleton.edgeSet := SimpleGraph.mem_edgeFinset.mp he
  induction e using Sym2.ind with | _ a b =>
  have hadj_ab : C.P_can.oneSkeleton.Adj a b := C.P_can.oneSkeleton.mem_edgeSet.mp he_edge
  have hpu_n : ‖p_u‖ = 1 := by
    dsimp [p_u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos C.r_mid_pos,
      C.norm_tangencyPoint_sub_center he_edge, inv_mul_cancel₀ C.r_mid_pos.ne']
  -- Helper: for every vertex `u : C.P_can.Vertex`, `⟪p_u, unitV u⟫ ≤ cos α_u`:
  have hpu_le_all : ∀ u : C.P_can.Vertex,
      ⟪p_u, ‖u.1 - C.c‖⁻¹ • (u.1 - C.c)⟫ ≤ Real.cos (C.canCapAngle u) := by
    intro u
    have hnu_pos : 0 < ‖u.1 - C.c‖ := by
      rw [← dist_eq_norm]; exact C.r_mid_pos.trans (C.r_mid_lt_dist_vertex_center u)
    by_cases hua : u = a
    · subst hua
      have hin := C.inner_tangencyPoint_eq_sq_of_mem_edge_line hadj_ab
        (subset_affineSpan ℝ ({u.1, b.1} : Set (Euc 3)) (Set.mem_insert u.1 _))
      rw [(C.cos_and_sin_canCapAngle u).1]
      dsimp [p_u, canVertexNormRatio]
      rw [real_inner_smul_left, inner_smul_right, hin, dist_eq_norm]
      have : C.r_mid⁻¹ * (‖u.1 - C.c‖⁻¹ * C.r_mid ^ 2) = (‖u.1 - C.c‖ / C.r_mid)⁻¹ := by
        field_simp [C.r_mid_pos.ne', hnu_pos.ne']
      exact this.le
    · have hp_closed : RoundSphere.ofSphere ⟨C.tangencyPoint s(a, b),
          C.tangencyPoint_adj_mem_sphere hadj_ab⟩ ∈ C.primalVertexClosedCap a :=
        (C.tangencyPoint_mem_primalVertexClosedCap hadj_ab).1
      have hp_not_open : RoundSphere.ofSphere ⟨C.tangencyPoint s(a, b),
          C.tangencyPoint_adj_mem_sphere hadj_ab⟩ ∉ C.primalVertexOpenCap u :=
        Set.disjoint_left.mp (C.primalVertexOpenCap_disjoint_closedCap hseg hua) |> fun h ↦
          fun huo ↦ h huo hp_closed
      have hsph_eq : RoundSphere.ofSphere ⟨C.c + C.r_mid • p_u, by
            rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_eq_abs, abs_of_pos C.r_mid_pos, hpu_n, mul_one]⟩ =
          RoundSphere.ofSphere ⟨C.tangencyPoint s(a, b),
            C.tangencyPoint_adj_mem_sphere hadj_ab⟩ := by
        congr 1; apply Subtype.ext; dsimp [p_u]
        rw [smul_inv_smul₀ C.r_mid_pos.ne', add_sub_cancel]
      rw [← hsph_eq] at hp_not_open
      by_contra hgt; push Not at hgt
      exact hp_not_open ((C.mem_primalVertexCap_iff_cos u hpu_n).2.mpr hgt)
  have hpu_v_le : ⟪p_u, v_hat⟫ ≤ Real.cos (C.canCapAngle v) := hpu_le_all v
  have hαv := C.canCapAngle_mem_Ioo v
  have hcos_lt1 : Real.cos (C.canCapAngle v) < 1 := by
    simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hαv.1.le, by linarith [hαv.2, Real.pi_pos]⟩ hαv.1
  have hinv_ze : invRescaledStereoProj e₁ e₂ v_hat r_v z_e = p_u :=
    (rescaledStereoProj_inv_identities he₁ he₂ hvh he₁₂ he₁v he₂v hrv).2
      p_u hpu_n (hpu_v_le.trans_lt hcos_lt1)
  have hze_le1 : ‖z_e‖ ≤ 1 := by
    have hiff := (invRescaledStereoProj_mem_closedBall_iff he₁ he₂ hvh he₁₂ he₁v he₂v
      hαv.1 (by linarith [hαv.2, Real.pi_pos]) z_e).1
    exact hiff.mpr (by rw [hinv_ze]; exact hpu_v_le)
  have hnot_balls : ∀ i : Fin k,
      let x_i := C.stereoNeighborRatio v (w i).1
      let ρ_i := x_i / (1 + x_i)
      let z_i : ℂ := ((1 - ρ_i : ℝ) : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I)
      z_e ∉ Metric.ball z_i ρ_i ∧
      2 * (z_e.re * Real.cos (θ i) + z_e.im * Real.sin (θ i)) ≤
        (1 - x_i) + (1 + x_i) * Complex.normSq z_e := by
    intro i; dsimp only
    set x_i := C.stereoNeighborRatio v (w i).1
    set ρ_i := x_i / (1 + x_i)
    set z_i : ℂ := ((1 - ρ_i : ℝ) : ℂ) * Complex.exp ((θ i : ℂ) * Complex.I)
    have hx_pos : 0 < x_i := (C.stereoNeighborRatio_eq_tangent v (w i).1).1
    have hnot : z_e ∉ Metric.ball z_i ρ_i := by
      intro hmem
      have hgt := ((hdisks i).2.2.2.2 z_e).2.mpr hmem
      rw [hinv_ze] at hgt
      linarith [hpu_le_all (w i).1]
    refine ⟨hnot, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
    have hsq : ρ_i ^ 2 ≤ Complex.normSq (z_e - z_i) := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [(hdisks i).1]
    have hcs := Real.cos_sq_add_sin_sq (θ i)
    have hexp_ns : Complex.normSq (z_e - z_i) =
        Complex.normSq z_e - 2 * (1 - ρ_i) * (z_e.re * Real.cos (θ i) + z_e.im * Real.sin (θ i)) +
          (1 - ρ_i) ^ 2 := by
      rw [Complex.normSq_apply, Complex.normSq_apply]
      simp only [z_i, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
      linear_combination (1 - ρ_i) ^ 2 * hcs
    rw [hexp_ns] at hsq
    have h1 : 2 * (1 - ρ_i) * (z_e.re * Real.cos (θ i) + z_e.im * Real.sin (θ i)) ≤
        Complex.normSq z_e + (1 - 2 * ρ_i) := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 1 + x_i)
    have h1ρ : (1 + x_i) * (1 - ρ_i) = 1 := by
      dsimp [ρ_i]; field_simp [(by linarith : 1 + x_i ≠ 0)]; ring
    have h2ρ : (1 + x_i) * (1 - 2 * ρ_i) = 1 - x_i := by
      dsimp [ρ_i]; field_simp [(by linarith : 1 + x_i ≠ 0)]; ring
    have hlhs : (1 + x_i) * (2 * (1 - ρ_i) * (z_e.re * Real.cos (θ i) + z_e.im * Real.sin (θ i))) =
        2 * (z_e.re * Real.cos (θ i) + z_e.im * Real.sin (θ i)) := by
      linear_combination 2 * (z_e.re * Real.cos (θ i) + z_e.im * Real.sin (θ i)) * h1ρ
    have hrhs : (1 + x_i) * (Complex.normSq z_e + (1 - 2 * ρ_i)) =
        (1 - x_i) + (1 + x_i) * Complex.normSq z_e := by
      linear_combination h2ρ
    linarith
  have hnot_facets : ∀ i : Fin k,
      2 * (z_e.re * Real.cos (θ i + gap i / 2) + z_e.im * Real.sin (θ i + gap i / 2)) ≤
        Real.cos (gap i / 2) * (Complex.normSq z_e + 1) := by
    intro i
    set nxt : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
    obtain ⟨_, F, _, hFv⟩ := hsimp_f i
    set θ₂ := θ i + gap i
    have hΔ_pos : 0 < θ₂ - θ i := by dsimp [θ₂]; linarith [(hgap i).1]
    have hΔ_lt : θ₂ - θ i < Real.pi := by dsimp [θ₂]; linarith [(hgap i).2]
    have hexp₂ : Complex.exp ((θ₂ : ℂ) * Complex.I) = Complex.exp ((θ nxt : ℂ) * Complex.I) := by
      dsimp only [θ₂, gap, nxt]
      split_ifs with hlt
      · have hnxt_eq : (⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨i.1 + 1, hlt⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hlt)
        rw [hnxt_eq, add_sub_cancel]
      · have hnxt_eq : (⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ := by
          apply Fin.ext; dsimp
          have : i.1 + 1 = k := by have := i.2; omega
          rw [this, Nat.mod_self]
        rw [hnxt_eq, show θ i + (θ ⟨0, by omega⟩ + 2 * Real.pi - θ i) =
          θ ⟨0, by omega⟩ + 2 * Real.pi by ring,
          show ((θ ⟨0, by omega⟩ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
            (θ ⟨0, by omega⟩ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hadj1 : C.P_can.oneSkeleton.Adj v (w i).1 :=
      (C.P_can.oneSkeleton.mem_neighborFinset v (w i).1).mp (w i).2
    have hadj2 : C.P_can.oneSkeleton.Adj v (w nxt).1 :=
      (C.P_can.oneSkeleton.mem_neighborFinset v (w nxt).1).mp (w nxt).2
    have hp_carr : C.tangencyPoint s(a, b) ∈ C.P_can.carrier :=
      C.P_can.convex.segment_subset
        (C.P_can.carrier_eq_convexHull_vertices.symm ▸ subset_convexHull ℝ C.P_can.vertices a.2)
        (C.P_can.carrier_eq_convexHull_vertices.symm ▸ subset_convexHull ℝ C.P_can.vertices b.2)
        (hseg hadj_ab)
    have hle_F : ⟪C.facetOutwardNormal F, invRescaledStereoProj e₁ e₂ v_hat r_v z_e⟫ ≤
        C.facetSupportRatio F := by
      rw [hinv_ze]; dsimp [p_u, facetSupportRatio]
      rw [inner_smul_right, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (C.inner_facetOutwardNormal_le_on_carrier F hp_carr)
        C.r_mid_pos.le
    have hvF : v ∈ F.vertices := by rw [hFv]; exact Finset.mem_insert_self _ _
    have hw1F : (w i).1 ∈ F.vertices := by
      rw [hFv]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hw2F : (w nxt).1 ∈ F.vertices := by
      rw [hFv]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hiff := C.dual_facet_stereo_ineq hseg v he₁ he₂ hvh he₁₂ he₁v he₂v hadj1 hadj2
      hΔ_pos hΔ_lt (hdisks i).2.2.2.1 (by rw [hexp₂]; exact (hdisks nxt).2.2.2.1)
      hvF hw1F hw2F z_e
    have hres := hiff.mp hle_F
    rw [show (θ i + θ₂) / 2 = θ i + gap i / 2 by dsimp [θ₂]; ring,
      show (θ₂ - θ i) / 2 = gap i / 2 by dsimp [θ₂]; ring] at hres
    exact hres
  have hmem_v_eq : v ∈ s(a, b) → ⟪p_u, v_hat⟫ = Real.cos (C.canCapAngle v) := by
    intro hv_mem
    have hnv_pos : 0 < ‖v.1 - C.c‖ := by
      rw [← dist_eq_norm]; exact C.r_mid_pos.trans (C.r_mid_lt_dist_vertex_center v)
    have hv_line : v.1 ∈ affineSpan ℝ ({a.1, b.1} : Set (Euc 3)) := by
      rcases Sym2.mem_iff.mp hv_mem with rfl | rfl
      · exact subset_affineSpan ℝ _ (Set.mem_insert _ _)
      · exact subset_affineSpan ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hin := C.inner_tangencyPoint_eq_sq_of_mem_edge_line hadj_ab hv_line
    rw [(C.cos_and_sin_canCapAngle v).1]
    dsimp [p_u, v_hat, canVertexNormRatio]
    rw [real_inner_smul_left, inner_smul_right, hin, dist_eq_norm]
    field_simp [C.r_mid_pos.ne', hnv_pos.ne']
  have hne_bdry : ∀ i : Fin k, s(a, b) ≠ s(v, (w i).1) →
      z_e ≠ Complex.exp ((θ i : ℂ) * Complex.I) := by
    intro i hne heq
    have hadj_i : C.P_can.oneSkeleton.Adj v (w i).1 :=
      (C.P_can.oneSkeleton.mem_neighborFinset v (w i).1).mp (w i).2
    have hp_i_n : ‖C.r_mid⁻¹ • (C.tangencyPoint s(v, (w i).1) - C.c)‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos C.r_mid_pos,
        C.norm_tangencyPoint_sub_center (C.P_can.oneSkeleton.mem_edgeSet.mpr hadj_i),
        inv_mul_cancel₀ C.r_mid_pos.ne']
    have hp_i_v : ⟪C.r_mid⁻¹ • (C.tangencyPoint s(v, (w i).1) - C.c), v_hat⟫ < 1 := by
      have hin := C.inner_tangencyPoint_eq_sq_of_mem_edge_line hadj_i
        (subset_affineSpan ℝ ({v.1, (w i).1.1} : Set (Euc 3)) (Set.mem_insert v.1 _))
      have hnv_pos : 0 < ‖v.1 - C.c‖ := by
        rw [← dist_eq_norm]; exact C.r_mid_pos.trans (C.r_mid_lt_dist_vertex_center v)
      have hval : ⟪C.r_mid⁻¹ • (C.tangencyPoint s(v, (w i).1) - C.c), v_hat⟫ =
          Real.cos (C.canCapAngle v) := by
        rw [(C.cos_and_sin_canCapAngle v).1]
        dsimp [v_hat, canVertexNormRatio]
        rw [real_inner_smul_left, inner_smul_right, hin, dist_eq_norm]
        field_simp [C.r_mid_pos.ne', hnv_pos.ne']
      exact hval.trans_lt hcos_lt1
    have hinv_i : invRescaledStereoProj e₁ e₂ v_hat r_v (Complex.exp ((θ i : ℂ) * Complex.I)) =
        C.r_mid⁻¹ • (C.tangencyPoint s(v, (w i).1) - C.c) := by
      rw [← (hdisks i).2.2.2.1]
      exact (rescaledStereoProj_inv_identities he₁ he₂ hvh he₁₂ he₁v he₂v hrv).2 _ hp_i_n hp_i_v
    have hpu_eq : p_u = C.r_mid⁻¹ • (C.tangencyPoint s(v, (w i).1) - C.c) := by
      rw [← hinv_ze, heq, hinv_i]
    have htp_eq : C.tangencyPoint s(a, b) = C.tangencyPoint s(v, (w i).1) := by
      have := congrArg (fun q : Euc 3 ↦ C.c + C.r_mid • q) hpu_eq
      dsimp [p_u] at this
      rwa [smul_inv_smul₀ C.r_mid_pos.ne', smul_inv_smul₀ C.r_mid_pos.ne',
        add_sub_cancel, add_sub_cancel] at this
    exact hne (C.tangencyPoint_injective_on_edges hseg he
      (SimpleGraph.mem_edgeFinset.mpr (C.P_can.oneSkeleton.mem_edgeSet.mpr hadj_i)) htp_eq)
  exact ⟨hpu_n, hpu_v_le, hinv_ze, hze_le1, hnot_balls, hnot_facets, hmem_v_eq, hne_bdry⟩

end CanonicalMidsphere3

-- tier: T1
/-- Pure complex-plane sector radius bound given cyclic horocycle parameters `θ, x` and a point
`z ∈ closedBall 0 1` avoiding all open disks `ball z_i ρ_i` and all dual facet half-disks. -/
theorem stereo_cyclic_sector_ub {k : ℕ} (hk : 3 ≤ k) {θ x : Fin k → ℝ}
    (hx_pos : ∀ i, 0 < x i)
    (hgap : ∀ i : Fin k,
      let g := if h : i.1 + 1 < k then θ ⟨i.1 + 1, h⟩ - θ i else θ ⟨0, by omega⟩ + 2 * Real.pi - θ i
      0 < g ∧ g < Real.pi)
    (hadj_sin : ∀ i : Fin k,
      let nxt : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
      Real.sin ((θ nxt - θ i) / 2) ^ 2 = x i * x nxt)
    {z : ℂ} (hz1 : ‖z‖ ≤ 1)
    (hnot_B : ∀ i : Fin k,
      2 * (z.re * Real.cos (θ i) + z.im * Real.sin (θ i)) ≤
        (1 - x i) + (1 + x i) * Complex.normSq z)
    (hnot_F : ∀ i : Fin k,
      let g := if h : i.1 + 1 < k then θ ⟨i.1 + 1, h⟩ - θ i else θ ⟨0, by omega⟩ + 2 * Real.pi - θ i
      2 * (z.re * Real.cos (θ i + g / 2) + z.im * Real.sin (θ i + g / 2)) ≤
        Real.cos (g / 2) * (Complex.normSq z + 1))
    (i : Fin k) (ψ : ℝ) :
    let gap (l : Fin k) : ℝ :=
      if h : l.1 + 1 < k then θ ⟨l.1 + 1, h⟩ - θ l else θ ⟨0, by omega⟩ + 2 * Real.pi - θ l
    let nxt : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
    z ≠ 0 → -(gap i / 2) ≤ ψ → ψ ≤ gap i / 2 →
    z = (‖z‖ : ℂ) * Complex.exp (((θ i + gap i / 2 + ψ : ℝ) : ℂ) * Complex.I) →
    ¬ (‖z‖ = 1 ∧ ψ = -(gap i / 2)) → ¬ (‖z‖ = 1 ∧ ψ = gap i / 2) →
    ‖z‖ ^ 2 ≤ (x i + x nxt - 2 * x i * x nxt) / (x i + x nxt + 2 * x i * x nxt) := by
  dsimp only
  let gap (l : Fin k) : ℝ :=
    if h : l.1 + 1 < k then θ ⟨l.1 + 1, h⟩ - θ l else θ ⟨0, by omega⟩ + 2 * Real.pi - θ l
  set nxt : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
  intro hne0 hψ_lo hψ_hi hz_pol hne1 hne2
  have hdot_polar : ∀ β : ℝ,
      z.re * Real.cos β + z.im * Real.sin β = ‖z‖ * Real.cos (θ i + gap i / 2 + ψ - β) := fun β ↦ by
    conv_lhs => rw [hz_pol]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
    rw [Real.cos_sub]; ring
  have hF_i : 2 * ‖z‖ * Real.cos ψ ≤ Real.cos (gap i / 2) * (‖z‖ ^ 2 + 1) := by
    have h := hnot_F i; dsimp only at h
    rw [hdot_polar, show θ i + gap i / 2 + ψ - (θ i + gap i / 2) = ψ by ring,
      Complex.normSq_eq_norm_sq] at h
    linarith
  have hB1_i : 2 * ‖z‖ * Real.cos (ψ + gap i / 2) ≤ (1 - x i) + (1 + x i) * ‖z‖ ^ 2 := by
    have h := hnot_B i
    rw [hdot_polar, show θ i + gap i / 2 + ψ - θ i = ψ + gap i / 2 by ring,
      Complex.normSq_eq_norm_sq] at h
    linarith
  have hB2_i : 2 * ‖z‖ * Real.cos (gap i / 2 - ψ) ≤ (1 - x nxt) + (1 + x nxt) * ‖z‖ ^ 2 := by
    have h := hnot_B nxt
    have hcos_nxt : Real.cos (θ nxt) = Real.cos (θ i + gap i) := by
      dsimp only [nxt, gap]; split_ifs with hlt
      · rw [show (⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨i.1 + 1, hlt⟩ from
          Fin.ext (Nat.mod_eq_of_lt hlt), add_sub_cancel]
      · have h0 : (⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ := by
          apply Fin.ext; dsimp
          have : i.1 + 1 = k := by have := i.2; omega
          rw [this, Nat.mod_self]
        rw [h0, show θ i + (θ ⟨0, by omega⟩ + 2 * Real.pi - θ i) =
          θ ⟨0, by omega⟩ + 2 * Real.pi by ring, Real.cos_add_two_pi]
    have hsin_nxt : Real.sin (θ nxt) = Real.sin (θ i + gap i) := by
      dsimp only [nxt, gap]; split_ifs with hlt
      · rw [show (⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨i.1 + 1, hlt⟩ from
          Fin.ext (Nat.mod_eq_of_lt hlt), add_sub_cancel]
      · have h0 : (⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ := by
          apply Fin.ext; dsimp
          have : i.1 + 1 = k := by have := i.2; omega
          rw [this, Nat.mod_self]
        rw [h0, show θ i + (θ ⟨0, by omega⟩ + 2 * Real.pi - θ i) =
          θ ⟨0, by omega⟩ + 2 * Real.pi by ring, Real.sin_add_two_pi]
    rw [hcos_nxt, hsin_nxt, hdot_polar,
      show θ i + gap i / 2 + ψ - (θ i + gap i) = -(gap i / 2 - ψ) by ring, Real.cos_neg,
      Complex.normSq_eq_norm_sq] at h
    linarith
  have hsin_eq_i : Real.sin (gap i / 2) ^ 2 = x i * x nxt := by
    have ht := hadj_sin i; dsimp only at ht
    have hsin_g : Real.sin (gap i / 2) ^ 2 = Real.sin ((θ nxt - θ i) / 2) ^ 2 := by
      dsimp only [gap, nxt]; split_ifs with hlt
      · rw [show (⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨i.1 + 1, hlt⟩ from
          Fin.ext (Nat.mod_eq_of_lt hlt)]
      · have h0 : (⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ := by
          apply Fin.ext; dsimp
          have : i.1 + 1 = k := by have := i.2; omega
          rw [this, Nat.mod_self]
        rw [h0, show (θ ⟨0, by omega⟩ + 2 * Real.pi - θ i) / 2 =
          (θ ⟨0, by omega⟩ - θ i) / 2 + Real.pi by ring, Real.sin_add_pi, neg_sq]
    rw [hsin_g]; exact ht
  exact stereo_sector_norm_sq_le (hx_pos i) (hx_pos nxt) (half_pos (hgap i).1)
    (by linarith [(hgap i).2]) hsin_eq_i (norm_pos_iff.mpr hne0) hz1 hψ_lo hψ_hi hne1 hne2
    hF_i hB1_i hB2_i

-- tier: T1
/-- Pure complex-plane Case-1 cluster lemma: when `x M ≥ XStar δ₀ = 12 (δ₀ - 1)` (`3 ≤ k ≤ δ₀`),
every point `z ∈ closedBall 0 1` avoiding `e^{i θ M}`, all open primal disks, and all open dual
facet disks satisfies `‖z - (-e^{i θ M})‖ ≤ 28 / 100`. -/
theorem stereo_case1_disk_cluster {k δ₀ : ℕ} (hk : 3 ≤ k) (hkδ : k ≤ δ₀)
    {θ x : Fin k → ℝ} (hθ_mono : StrictMono θ) (hθ_Ioc : ∀ i, θ i ∈ Set.Ioc (-Real.pi) Real.pi)
    (hx_pos : ∀ i, 0 < x i)
    (hgap : ∀ i : Fin k,
      let g := if h : i.1 + 1 < k then θ ⟨i.1 + 1, h⟩ - θ i else θ ⟨0, by omega⟩ + 2 * Real.pi - θ i
      0 < g ∧ g < Real.pi)
    (hgap_sum : ∑ i : Fin k,
      (if h : i.1 + 1 < k then θ ⟨i.1 + 1, h⟩ - θ i else θ ⟨0, by omega⟩ + 2 * Real.pi - θ i) =
        2 * Real.pi)
    (hpair : ∀ i j : Fin k, i ≠ j → x i * x j ≤ Real.sin ((θ j - θ i) / 2) ^ 2)
    (hadj_sin : ∀ i : Fin k,
      let nxt : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
      Real.sin ((θ nxt - θ i) / 2) ^ 2 = x i * x nxt)
    {M : Fin k} (hcase1 : XStar δ₀ ≤ x M)
    {z : ℂ} (hz1 : ‖z‖ ≤ 1) (hz_ne_uM : z ≠ Complex.exp ((θ M : ℂ) * Complex.I))
    (hnot_BM_ge : ‖z - (((1 - x M / (1 + x M) : ℝ) : ℂ) * Complex.exp ((θ M : ℂ) * Complex.I))‖ ≥
      x M / (1 + x M))
    (hnot_B : ∀ i : Fin k,
      2 * (z.re * Real.cos (θ i) + z.im * Real.sin (θ i)) ≤
        (1 - x i) + (1 + x i) * Complex.normSq z)
    (hnot_F : ∀ i : Fin k,
      let g := if h : i.1 + 1 < k then θ ⟨i.1 + 1, h⟩ - θ i else θ ⟨0, by omega⟩ + 2 * Real.pi - θ i
      2 * (z.re * Real.cos (θ i + g / 2) + z.im * Real.sin (θ i + g / 2)) ≤
        Real.cos (g / 2) * (Complex.normSq z + 1)) :
    ‖z - (-Complex.exp ((θ M : ℂ) * Complex.I))‖ ≤ 28 / 100 := by
  have hδ : 3 ≤ δ₀ := hk.trans hkδ
  have hxM_ge24 : 24 ≤ x M := (dcg_section3_constants_pos hδ).1.trans hcase1
  have hxM_pos : 0 < x M := by linarith
  have hx_le_inv : ∀ j : Fin k, j ≠ M → x j ≤ (x M)⁻¹ := fun j hj ↦ by
    have hle1 : x M * x j ≤ 1 := (hpair M j hj.symm).trans (Real.sin_sq_le_one _)
    have h := (le_div_iff₀ hxM_pos).mpr (by linarith : x j * x M ≤ 1)
    rwa [one_div] at h
  let gap (i : Fin k) : ℝ :=
    if h : i.1 + 1 < k then θ ⟨i.1 + 1, h⟩ - θ i else θ ⟨0, by omega⟩ + 2 * Real.pi - θ i
  let shift (s : ℕ) : Fin k := ⟨(M.1 + s) % k, Nat.mod_lt _ (by omega)⟩
  let g (s : ℕ) : ℝ := gap (shift s)
  have hshift_inj : Function.Injective (fun i : Fin k ↦ shift i.1) := by
    intro a b hab
    have hv := congrArg Fin.val hab; dsimp [shift] at hv
    apply Fin.ext
    rcases lt_or_ge (M.1 + a.1) k with ha | ha <;> rcases lt_or_ge (M.1 + b.1) k with hb | hb
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv; omega
    · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_sub_mod hb, Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod ha, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at hv; omega
    · rw [Nat.mod_eq_sub_mod ha, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod hb, Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hg_sum : ∑ s ∈ Finset.range k, g s = 2 * Real.pi := by
    have hcard : (Finset.univ.image (fun i : Fin k ↦ shift i.1)).card =
        (Finset.univ : Finset (Fin k)).card :=
      Finset.card_image_of_injective _ hshift_inj
    have hbij : Finset.univ.image (fun i : Fin k ↦ shift i.1) = Finset.univ :=
      Finset.eq_univ_of_card _ (hcard.trans (by rw [Finset.card_univ]))
    calc ∑ s ∈ Finset.range k, g s = ∑ i : Fin k, gap (shift i.1) :=
          (Fin.sum_univ_eq_sum_range g k).symm
      _ = ∑ i ∈ Finset.univ.image (fun i : Fin k ↦ shift i.1), gap i := by
          rw [Finset.sum_image (fun a _ b _ h ↦ hshift_inj h)]
      _ = ∑ i : Fin k, gap i := by rw [hbij]
      _ = 2 * Real.pi := hgap_sum
  have hshift_neM : ∀ s : ℕ, 1 ≤ s → s < k → shift s ≠ M := fun s hs1 hsk heq ↦ by
    have hv := congrArg Fin.val heq; dsimp [shift] at hv
    rcases lt_or_ge (M.1 + s) k with h1 | h1
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hshift_nxt : ∀ s : ℕ,
      (⟨((shift s).1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = shift (s + 1) := fun s ↦ by
    apply Fin.ext; dsimp [shift]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
  have hsin_g : ∀ s : ℕ, Real.sin (g s / 2) ^ 2 = x (shift s) * x (shift (s + 1)) := fun s ↦ by
    have ht := hadj_sin (shift s); dsimp only at ht; rw [hshift_nxt s] at ht
    have hsg : Real.sin (g s / 2) ^ 2 =
        Real.sin ((θ (shift (s + 1)) - θ (shift s)) / 2) ^ 2 := by
      dsimp only [g, gap]; split_ifs with hlt
      · rw [show shift (s + 1) = ⟨(shift s).1 + 1, hlt⟩ by
          rw [← hshift_nxt s]; exact Fin.ext (Nat.mod_eq_of_lt hlt)]
      · have h0 : shift (s + 1) = ⟨0, by omega⟩ := by
          rw [← hshift_nxt s]; apply Fin.ext; dsimp
          have : (shift s).1 + 1 = k := by have := (shift s).2; omega
          rw [this, Nat.mod_self]
        rw [h0, show (θ ⟨0, by omega⟩ + 2 * Real.pi - θ (shift s)) / 2 =
          (θ ⟨0, by omega⟩ - θ (shift s)) / 2 + Real.pi by ring, Real.sin_add_pi, neg_sq]
    rw [hsg]; exact ht
  have hmid_sum_lt : ∑ s ∈ Finset.Ico 1 (k - 1), g s < Real.pi / 12 := by
    have hterm : ∀ s ∈ Finset.Ico 1 (k - 1), g s ≤ Real.pi / x M := by
      intro s hs
      obtain ⟨hs1, hsk⟩ := Finset.mem_Ico.mp hs
      have hx1 := hx_le_inv (shift s) (hshift_neM s hs1 (by omega))
      have hx2 := hx_le_inv (shift (s + 1)) (hshift_neM (s + 1) (by omega) (by omega))
      have hsin_le : Real.sin (g s / 2) ≤ (x M)⁻¹ := by
        have hsq : Real.sin (g s / 2) ^ 2 ≤ ((x M)⁻¹) ^ 2 := by
          rw [hsin_g s, sq]; exact mul_le_mul hx1 hx2 (hx_pos _).le (inv_nonneg.mpr hxM_pos.le)
        have hnn : 0 ≤ Real.sin (g s / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (half_pos (hgap (shift s)).1).le
            (by linarith [(hgap (shift s)).2, Real.pi_pos])
        have hinv_nn : 0 ≤ (x M)⁻¹ := inv_nonneg.mpr hxM_pos.le
        nlinarith only [hsq, hnn, hinv_nn]
      have hjord := Real.mul_le_sin (half_pos (hgap (shift s)).1).le
        (by linarith [(hgap (shift s)).2])
      have hlin : g s / Real.pi ≤ (x M)⁻¹ := by
        have : 2 / Real.pi * (g s / 2) = g s / Real.pi := by ring
        linarith
      exact (div_le_iff₀ Real.pi_pos).mp hlin |> fun h ↦ by rwa [inv_mul_eq_div] at h
    have hsum_le : ∑ s ∈ Finset.Ico 1 (k - 1), g s ≤ ((k - 2 : ℕ) : ℝ) * (Real.pi / x M) := by
      calc ∑ s ∈ Finset.Ico 1 (k - 1), g s ≤ ∑ _s ∈ Finset.Ico 1 (k - 1), (Real.pi / x M) :=
            Finset.sum_le_sum hterm
        _ = ((k - 2 : ℕ) : ℝ) * (Real.pi / x M) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, show k - 1 - 1 = k - 2 by omega]
    have hk2_lt : ((k - 2 : ℕ) : ℝ) < (δ₀ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 2 ≤ k)]
      have : (k : ℝ) ≤ (δ₀ : ℝ) := Nat.cast_le.mpr hkδ
      norm_num; linarith
    have hmul_lt : ((k - 2 : ℕ) : ℝ) * (Real.pi / x M) < ((δ₀ : ℝ) - 1) * (Real.pi / x M) :=
      mul_lt_mul_of_pos_right hk2_lt (div_pos Real.pi_pos hxM_pos)
    have hle_pi12 : ((δ₀ : ℝ) - 1) * (Real.pi / x M) ≤ Real.pi / 12 := by
      have hxM_ge : 12 * ((δ₀ : ℝ) - 1) ≤ x M := hcase1
      rw [mul_div_assoc', div_le_div_iff₀ hxM_pos (by norm_num : (0 : ℝ) < 12)]
      nlinarith only [hxM_ge, Real.pi_pos]
    exact hsum_le.trans_lt (hmul_lt.trans_le hle_pi12)
  have hg_split : g 0 + (∑ s ∈ Finset.Ico 1 (k - 1), g s) + g (k - 1) = 2 * Real.pi := by
    have hsum_k : ∑ s ∈ Finset.range (k - 1), g s + g (k - 1) = 2 * Real.pi := by
      have hk1 : k = (k - 1) + 1 := by omega
      have h := hg_sum
      conv_lhs at h => rw [hk1, Finset.sum_range_succ]
      exact h
    have hpart : Finset.range (k - 1) = insert 0 (Finset.Ico 1 (k - 1)) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hpart, Finset.sum_insert (by simp)] at hsum_k
    exact hsum_k
  have hg0_lo : 11 * Real.pi / 12 < g 0 := by linarith [(hgap (shift (k - 1))).2]
  have hg_last_lo : 11 * Real.pi / 12 < g (k - 1) := by linarith [(hgap (shift 0)).2]
  have hexp_cum : ∀ s : ℕ,
      Complex.exp ((θ (shift s) : ℂ) * Complex.I) =
        Complex.exp (((θ M + ∑ j ∈ Finset.range s, g j : ℝ) : ℂ) * Complex.I) := by
    intro s
    induction s with
    | zero =>
      have hs0 : shift 0 = M := Fin.ext (Nat.mod_eq_of_lt M.2)
      simp [hs0]
    | succ s ih =>
      rw [Finset.sum_range_succ, ← add_assoc,
        show ((θ M + ∑ j ∈ Finset.range s, g j + g s : ℝ) : ℂ) * Complex.I =
          ((θ M + ∑ j ∈ Finset.range s, g j : ℝ) : ℂ) * Complex.I + (g s : ℂ) * Complex.I by
            push_cast; ring,
        Complex.exp_add, ← ih, ← Complex.exp_add]
      dsimp only [g, gap]; split_ifs with hlt
      · rw [show shift (s + 1) = ⟨(shift s).1 + 1, hlt⟩ by
          rw [← hshift_nxt s]; exact Fin.ext (Nat.mod_eq_of_lt hlt)]
        congr 1; push_cast; ring
      · have h0 : shift (s + 1) = ⟨0, by omega⟩ := by
          rw [← hshift_nxt s]; apply Fin.ext; dsimp
          have : (shift s).1 + 1 = k := by have := (shift s).2; omega
          rw [this, Nat.mod_self]
        rw [h0, show (θ (shift s) : ℂ) * Complex.I +
            ((θ ⟨0, by omega⟩ + 2 * Real.pi - θ (shift s) : ℝ) : ℂ) * Complex.I =
            (θ ⟨0, by omega⟩ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hz_ne0 : z ≠ 0 := by
    intro hz0
    have hrew := hnot_BM_ge
    have hlt1 : x M / (1 + x M) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    rw [hz0, zero_sub, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith), Complex.norm_exp_ofReal_mul_I, mul_one] at hrew
    have hρ_gt : (1 / 2 : ℝ) < x M / (1 + x M) := by
      rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by linarith)]; linarith
    linarith
  obtain ⟨i, ψ, hψ_lo, hψ_hi, hz_pol⟩ := exists_sector_of_ne_zero hk hθ_mono hθ_Ioc hz_ne0
  set s_idx : ℕ := (i.1 + k - M.1) % k
  have hs_lt : s_idx < k := Nat.mod_lt _ (by omega)
  have hshift_s : shift s_idx = i := by
    apply Fin.ext; dsimp [shift, s_idx]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show M.1 + (i.1 + k - M.1) = i.1 + k by have := M.2; omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  by_cases hs0 : s_idx = 0
  · have hiM : i = M := by rw [← hshift_s, hs0]; exact Fin.ext (Nat.mod_eq_of_lt M.2)
    rw [hiM] at hψ_lo hψ_hi hz_pol
    have hne1 : ¬ (‖z‖ = 1 ∧ ψ = -(gap M / 2)) := by
      rintro ⟨hn1, rfl⟩
      rw [hn1, Complex.ofReal_one, one_mul,
        show θ M + gap M / 2 + -(gap M / 2) = θ M by ring] at hz_pol
      exact hz_ne_uM hz_pol
    by_cases heq2 : ‖z‖ = 1 ∧ ψ = gap M / 2
    · refine stereo_case1_far_arc_bound hxM_ge24 hz1 hnot_BM_ge (δ := gap M - Real.pi) ?_ ?_
      · have hg0_eq : gap M = g 0 := by
          dsimp [g]; rw [show shift 0 = M from Fin.ext (Nat.mod_eq_of_lt M.2)]
        rw [abs_le]
        exact ⟨by linarith [hg0_eq, hg0_lo], by linarith [(hgap M).2, Real.pi_pos]⟩
      · conv_lhs => rw [hz_pol]
        rw [heq2.2, show θ M + gap M / 2 + gap M / 2 = θ M + (gap M - Real.pi) + Real.pi by ring,
          show ((θ M + (gap M - Real.pi) + Real.pi : ℝ) : ℂ) * Complex.I =
            ((θ M + (gap M - Real.pi) : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I by
              push_cast; ring,
          Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
    · set nxtM : Fin k := ⟨(M.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
      have hnxt_eq : nxtM = shift 1 := rfl
      have hz_sq := stereo_cyclic_sector_ub hk hx_pos hgap hadj_sin hz1 hnot_B hnot_F
        M ψ hz_ne0 hψ_lo hψ_hi hz_pol hne1 heq2
      have hg0_eq : gap M = g 0 := by
        dsimp [g]; rw [show shift 0 = M from Fin.ext (Nat.mod_eq_of_lt M.2)]
      have hsin0 : Real.sin (gap M / 2) ^ 2 = x M * x nxtM := by
        rw [hg0_eq, hsin_g 0, show shift 0 = M from Fin.ext (Nat.mod_eq_of_lt M.2), hnxt_eq]
      exact stereo_case1_adjacent_sector_bound hxM_ge24 (hx_pos nxtM)
        (hx_le_inv nxtM (hnxt_eq ▸ hshift_neM 1 le_rfl (by omega))) hsin0
        (hg0_eq ▸ hg0_lo) (hgap M).2 hz_sq (by linarith [hnot_B M])
  · by_cases hsk : s_idx = k - 1
    · have hsh_k1 : shift (k - 1) = i := by rw [← hsk, hshift_s]
      have hnxt_M : (⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = M := by
        rw [← hsh_k1, hshift_nxt (k - 1)]
        apply Fin.ext; dsimp [shift]
        rw [show M.1 + (k - 1 + 1) = M.1 + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt M.2]
      have hsum_k1 : ∑ j ∈ Finset.range (k - 1), g j = 2 * Real.pi - g (k - 1) := by
        have hk1 : k = (k - 1) + 1 := by omega
        have h := hg_sum
        conv_lhs at h => rw [hk1, Finset.sum_range_succ]
        linarith
      have hgk : gap i = g (k - 1) := by dsimp [g]; rw [hsh_k1]
      have hne2 : ¬ (‖z‖ = 1 ∧ ψ = gap i / 2) := by
        rintro ⟨hn1, rfl⟩
        have hexp_eq : Complex.exp (((θ i + gap i / 2 + gap i / 2 : ℝ) : ℂ) * Complex.I) =
            Complex.exp ((θ M : ℂ) * Complex.I) := by
          rw [show θ i + gap i / 2 + gap i / 2 = θ i + gap i by ring]
          have h2 := hexp_cum (k - 1)
          rw [hsh_k1] at h2
          rw [show ((θ i + gap i : ℝ) : ℂ) * Complex.I =
              (θ i : ℂ) * Complex.I + (gap i : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_add, h2, ← Complex.exp_add, hsum_k1, hgk,
            show ((θ M + (2 * Real.pi - g (k - 1)) : ℝ) : ℂ) * Complex.I +
                (g (k - 1) : ℂ) * Complex.I = (θ M : ℂ) * Complex.I + 2 * Real.pi * Complex.I by
                  push_cast; ring,
            Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
        rw [hn1, Complex.ofReal_one, one_mul, hexp_eq] at hz_pol
        exact hz_ne_uM hz_pol
      by_cases heq1 : ‖z‖ = 1 ∧ ψ = -(gap i / 2)
      · refine stereo_case1_far_arc_bound hxM_ge24 hz1 hnot_BM_ge
          (δ := Real.pi - g (k - 1)) ?_ ?_
        · have hgl_lt : g (k - 1) < Real.pi := (hgap (shift (k - 1))).2
          rw [abs_le]
          exact ⟨by linarith [hgl_lt, Real.pi_pos], by linarith [hg_last_lo]⟩
        · conv_lhs => rw [hz_pol]
          rw [heq1.2, show θ i + gap i / 2 + -(gap i / 2) = θ i by ring]
          congr 1
          have h2 := hexp_cum (k - 1)
          rw [hsh_k1] at h2
          rw [h2, hsum_k1, show ((θ M + (2 * Real.pi - g (k - 1)) : ℝ) : ℂ) * Complex.I =
            ((θ M + (Real.pi - g (k - 1)) : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I by
              push_cast; ring,
            Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
      · have hz_sq := stereo_cyclic_sector_ub hk hx_pos hgap hadj_sin hz1 hnot_B hnot_F
          i ψ hz_ne0 hψ_lo hψ_hi hz_pol heq1 hne2
        rw [hnxt_M] at hz_sq
        have hsym : (x i + x M - 2 * x i * x M) / (x i + x M + 2 * x i * x M) =
            (x M + x i - 2 * x M * x i) / (x M + x i + 2 * x M * x i) := by ring
        rw [hsym] at hz_sq
        have hsin_l : Real.sin (gap i / 2) ^ 2 = x M * x i := by
          have h := hsin_g (k - 1)
          have hsk_M : shift (k - 1 + 1) = M := by
            apply Fin.ext; dsimp [shift]
            rw [show M.1 + (k - 1 + 1) = M.1 + k by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt M.2]
          rw [hsh_k1, hsk_M] at h
          rw [hgk, h, mul_comm]
        have hi_neM : i ≠ M := by rw [← hshift_s]; exact hshift_neM s_idx (by omega) hs_lt
        exact stereo_case1_adjacent_sector_bound hxM_ge24 (hx_pos i) (hx_le_inv i hi_neM)
          hsin_l (hgk ▸ hg_last_lo) (hgap i).2 hz_sq (by linarith [hnot_B M])
    · set Φ_z := (∑ j ∈ Finset.range s_idx, g j) + gap i / 2 + ψ
      have hΦ_lo : 11 * Real.pi / 12 < Φ_z := by
        have h0_mem : 0 ∈ Finset.range s_idx := Finset.mem_range.mpr (by omega)
        have hg0_le : g 0 ≤ ∑ j ∈ Finset.range s_idx, g j :=
          Finset.single_le_sum (fun j _ ↦ (hgap (shift j)).1.le) h0_mem
        dsimp [Φ_z]; linarith
      have hΦ_hi : Φ_z < 13 * Real.pi / 12 := by
        have hsub : Finset.range (s_idx + 1) ⊆ Finset.range (k - 1) := Finset.range_mono (by omega)
        have hsum_le : ∑ j ∈ Finset.range (s_idx + 1), g j ≤ ∑ j ∈ Finset.range (k - 1), g j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ ↦ (hgap (shift j)).1.le)
        have hsum_k1 : ∑ j ∈ Finset.range (k - 1), g j = 2 * Real.pi - g (k - 1) := by
          have hk1 : k = (k - 1) + 1 := by omega
          have h := hg_sum
          conv_lhs at h => rw [hk1, Finset.sum_range_succ]
          linarith
        rw [Finset.sum_range_succ] at hsum_le
        have hgs_eq : g s_idx = gap i := by dsimp [g]; rw [hshift_s]
        dsimp [Φ_z]; linarith
      refine stereo_case1_far_arc_bound hxM_ge24 hz1 hnot_BM_ge (δ := Φ_z - Real.pi)
        (abs_le.mpr ⟨by linarith, by linarith⟩) ?_
      conv_lhs => rw [hz_pol]
      congr 1
      have hc := hexp_cum s_idx
      rw [hshift_s] at hc
      rw [show ((θ i + gap i / 2 + ψ : ℝ) : ℂ) * Complex.I =
          (θ i : ℂ) * Complex.I + ((gap i / 2 + ψ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, hc, ← Complex.exp_add,
        show ((θ M + ∑ j ∈ Finset.range s_idx, g j : ℝ) : ℂ) * Complex.I +
            ((gap i / 2 + ψ : ℝ) : ℂ) * Complex.I =
          ((θ M + (Φ_z - Real.pi) : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I by
            dsimp [Φ_z]; push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]

-- tier: T1
/-- Pure complex-plane Case-2 radial margin lemma: when every neighbor ratio satisfies
`xStar δ₀ ≤ x i`, every point `z ∈ closedBall 0 1` avoiding all boundary points `e^{i θ i}`, all
open primal disks, and all open dual facet disks satisfies `‖z‖ ^ 2 ≤ 1 - c1Const δ₀`. -/
theorem stereo_case2_norm_sq_bound {k δ₀ : ℕ} (hk : 3 ≤ k) (hδ : 3 ≤ δ₀)
    {θ x : Fin k → ℝ} (hθ_mono : StrictMono θ) (hθ_Ioc : ∀ i, θ i ∈ Set.Ioc (-Real.pi) Real.pi)
    (hx_pos : ∀ i, 0 < x i) (hx_ge : ∀ i, xStar δ₀ ≤ x i)
    (hgap : ∀ i : Fin k,
      let g := if h : i.1 + 1 < k then θ ⟨i.1 + 1, h⟩ - θ i else θ ⟨0, by omega⟩ + 2 * Real.pi - θ i
      0 < g ∧ g < Real.pi)
    (hadj_sin : ∀ i : Fin k,
      let nxt : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
      Real.sin ((θ nxt - θ i) / 2) ^ 2 = x i * x nxt)
    {z : ℂ} (hz1 : ‖z‖ ≤ 1)
    (hne_bdry : ∀ i : Fin k, z ≠ Complex.exp ((θ i : ℂ) * Complex.I))
    (hnot_B : ∀ i : Fin k,
      2 * (z.re * Real.cos (θ i) + z.im * Real.sin (θ i)) ≤
        (1 - x i) + (1 + x i) * Complex.normSq z)
    (hnot_F : ∀ i : Fin k,
      let g := if h : i.1 + 1 < k then θ ⟨i.1 + 1, h⟩ - θ i else θ ⟨0, by omega⟩ + 2 * Real.pi - θ i
      2 * (z.re * Real.cos (θ i + g / 2) + z.im * Real.sin (θ i + g / 2)) ≤
        Real.cos (g / 2) * (Complex.normSq z + 1)) :
    ‖z‖ ^ 2 ≤ 1 - c1Const δ₀ := by
  obtain ⟨_, hxStar_pos, _, _, hc1_lt1, _, _, _⟩ := dcg_section3_constants_pos hδ
  by_cases hz0 : z = 0
  · rw [hz0, norm_zero, zero_pow (by norm_num)]; linarith
  · obtain ⟨i, ψ, hψ_lo, hψ_hi, hz_pol⟩ := exists_sector_of_ne_zero hk hθ_mono hθ_Ioc hz0
    let gap (l : Fin k) : ℝ :=
      if h : l.1 + 1 < k then θ ⟨l.1 + 1, h⟩ - θ l else θ ⟨0, by omega⟩ + 2 * Real.pi - θ l
    set nxt : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hne1 : ¬ (‖z‖ = 1 ∧ ψ = -(gap i / 2)) := by
      rintro ⟨hn1, rfl⟩
      rw [hn1, Complex.ofReal_one, one_mul,
        show θ i + gap i / 2 + -(gap i / 2) = θ i by ring] at hz_pol
      exact hne_bdry i hz_pol
    have hne2 : ¬ (‖z‖ = 1 ∧ ψ = gap i / 2) := by
      rintro ⟨hn1, rfl⟩
      have hexp_eq : Complex.exp (((θ i + gap i / 2 + gap i / 2 : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θ nxt : ℂ) * Complex.I) := by
        rw [show θ i + gap i / 2 + gap i / 2 = θ i + gap i by ring]
        dsimp only [gap, nxt]; split_ifs with hlt
        · rw [show (⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨i.1 + 1, hlt⟩ from
            Fin.ext (Nat.mod_eq_of_lt hlt), add_sub_cancel]
        · have h0 : (⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ := by
            apply Fin.ext; dsimp
            have : i.1 + 1 = k := by have := i.2; omega
            rw [this, Nat.mod_self]
          rw [h0, show θ i + (θ ⟨0, by omega⟩ + 2 * Real.pi - θ i) =
            θ ⟨0, by omega⟩ + 2 * Real.pi by ring,
            show ((θ ⟨0, by omega⟩ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
              (θ ⟨0, by omega⟩ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
            Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      rw [hn1, Complex.ofReal_one, one_mul, hexp_eq] at hz_pol
      exact hne_bdry nxt hz_pol
    have hsec := stereo_cyclic_sector_ub hk hx_pos hgap hadj_sin hz1 hnot_B hnot_F
      i ψ hz0 hψ_lo hψ_hi hz_pol hne1 hne2
    have halg := dcg_stereo_tangency_radius_alg (hx_pos i) (hx_pos nxt)
    have hc1_le := dcg_case2_c1_lower hxStar_pos (hx_ge i) (hx_ge nxt)
    change c1Const δ₀ ≤ 4 / (2 + (x i)⁻¹ + (x nxt)⁻¹) at hc1_le
    linarith [halg.1, halg.2]

-- tier: T2
/-- **Uniform Bounded-Degree Circumradius Bound (`DCG MainTheorem A(3)`,
`eq:bounded-degree-Rcan`, L810–913)**:
every simplicial canonical midsphere realization `C : CanonicalMidsphere3 P` with
`HasEdgeSegmentTangency` and maximum degree `≤ δ₀` (`3 ≤ δ₀`) unconditionally satisfies
`C.canCircumradius ≤ rMaxBoundedDegree δ₀` with ZERO prior circumradius hypothesis. -/
theorem bounded_degree_canCircumradius_le {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P)
    (hseg : C.HasEdgeSegmentTangency) (hSimp : IsSimplicialPolytope C.P_can)
    {δ₀ : ℕ} (hδ : 3 ≤ δ₀) (hmax : C.P_can.oneSkeleton.maxDegree ≤ δ₀) :
    C.canCircumradius ≤ rMaxBoundedDegree δ₀ := by
  by_contra hgt
  push Not at hgt
  obtain ⟨_, _, _, hc1_pos, _, hR4, hR_rat, _⟩ := dcg_section3_constants_pos hδ
  have hR_gt4 : 4 < C.canCircumradius := hR4.trans_lt hgt
  have huniv_ne : (Finset.univ : Finset C.P_can.Vertex).Nonempty :=
    Finset.univ_nonempty_iff.mpr (C.P_can.vertex_nonempty (by decide))
  obtain ⟨v_star, _, hv_eq⟩ := Finset.exists_mem_eq_sup' huniv_ne C.canVertexNormRatio
  have hv_norm : C.canVertexNormRatio v_star = C.canCircumradius := hv_eq.symm
  set s := C.canCircumradius⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (by linarith)
  have hs_lt_quarter : s < 1 / 4 := by
    dsimp [s]; rw [inv_eq_one_div, div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hcos_v : Real.cos (C.canCapAngle v_star) = s := by
    rw [(C.cos_and_sin_canCapAngle v_star).1, hv_norm]
  set r := Real.tan (C.canCapAngle v_star / 2)
  have hαv := C.canCapAngle_mem_Ioo v_star
  have hr_pos : 0 < r := Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos hαv.1)
    (by linarith [hαv.2, Real.pi_pos])
  have hr_sq_eq : r ^ 2 = (1 - s) / (1 + s) := by
    have hcos_half_pos : 0 < Real.cos (C.canCapAngle v_star / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hαv.1, Real.pi_pos], by linarith [hαv.2, Real.pi_pos]⟩
    have hcos_2 : Real.cos (C.canCapAngle v_star) = (1 - r ^ 2) / (1 + r ^ 2) := by
      have h1r : 1 + r ^ 2 = (Real.cos (C.canCapAngle v_star / 2) ^ 2)⁻¹ := by
        dsimp [r]; rw [Real.tan_eq_sin_div_cos, div_pow]
        field_simp [hcos_half_pos.ne']; linarith [Real.cos_sq_add_sin_sq (C.canCapAngle v_star / 2)]
      rw [show C.canCapAngle v_star = 2 * (C.canCapAngle v_star / 2) by ring,
        Real.cos_two_mul, h1r]
      dsimp [r]; rw [Real.tan_eq_sin_div_cos, div_pow]
      field_simp [hcos_half_pos.ne']; linarith [Real.cos_sq_add_sin_sq (C.canCapAngle v_star / 2)]
    rw [hcos_v] at hcos_2
    have h1r_ne : 1 + r ^ 2 ≠ 0 := by positivity
    have h1s_ne : 1 + s ≠ 0 := by linarith
    exact (eq_div_iff h1s_ne).mpr (by linarith [(eq_div_iff h1r_ne).mp hcos_2])
  have hr_sq_gt : 3 / 5 < r ^ 2 := by
    rw [hr_sq_eq, div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 5) (by linarith)]; linarith
  have hr_sq_le1 : r ^ 2 ≤ 1 := by
    rw [hr_sq_eq, div_le_one (by linarith)]; linarith
  have hr_sq_ge_lin : 1 - 2 * s ≤ r ^ 2 := by
    rw [hr_sq_eq, le_div_iff₀ (by linarith)]; nlinarith only [hs_pos]
  set k := C.P_can.oneSkeleton.degree v_star
  have hk_le_δ₀ : k ≤ δ₀ := (C.P_can.oneSkeleton.degree_le_maxDegree v_star).trans hmax
  obtain ⟨hk_ge3, hrv_pos, e₁, e₂, w, θ, he₁, he₂, hvh, he₁₂, he₁v, he₂v, hθ_mono, hθ_Ioc, hgap,
    hdisks, hdisj, htang, hsimp_f⟩ := C.exists_cyclic_stereo_neighbor_disks hseg v_star
  set v_hat : Euc 3 := ‖v_star.1 - C.c‖⁻¹ • (v_star.1 - C.c)
  let x : Fin k → ℝ := fun i ↦ C.stereoNeighborRatio v_star (w i).1
  have hx_pos : ∀ i : Fin k, 0 < x i := fun i ↦ (C.stereoNeighborRatio_eq_tangent v_star (w i).1).1
  have hadj_sin : ∀ i : Fin k,
      let nxt : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
      Real.sin ((θ nxt - θ i) / 2) ^ 2 = x i * x nxt := fun i ↦
    (htang i ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ (hsimp_f hSimp i).1).1
  obtain ⟨h4_V, _, hE_card⟩ := simplicial_polytope3_euler C.P_can hSimp
  have hk_le_V : k ≤ Fintype.card C.P_can.Vertex - 1 := by
    have hcard_lt : (C.P_can.oneSkeleton.neighborFinset v_star).card <
        Fintype.card C.P_can.Vertex := by
      have hss : C.P_can.oneSkeleton.neighborFinset v_star ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun h ↦ ?_⟩
        exact C.P_can.oneSkeleton.notMem_neighborFinset_self v_star (h ▸ Finset.mem_univ v_star)
      exact (Finset.card_lt_card hss).trans_eq Finset.card_univ
    change (C.P_can.oneSkeleton.neighborFinset v_star).card ≤ Fintype.card C.P_can.Vertex - 1
    omega
  obtain ⟨M, _, hM_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k)) x
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  by_cases hcase1 : XStar δ₀ ≤ x M
  · -- **Case 1 (`x M ≥ XStar δ₀ = 12 (δ₀ - 1)`)**:
    set uM : ℂ := Complex.exp ((θ M : ℂ) * Complex.I)
    set q_star : Euc 3 := invRescaledStereoProj e₁ e₂ v_hat r (-uM)
    have hq_norm : ‖q_star‖ = 1 :=
      (invRescaledStereoProj_unit_and_lt he₁ he₂ hvh he₁₂ he₁v he₂v hr_pos (-uM)).1
    set eM : Sym2 C.P_can.Vertex := s(v_star, (w M).1)
    have heM_mem : eM ∈ C.P_can.oneSkeleton.edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr (C.P_can.oneSkeleton.mem_edgeSet.mpr
        ((C.P_can.oneSkeleton.mem_neighborFinset v_star (w M).1).mp (w M).2))
    have hinner_gt : ∀ e ∈ C.P_can.oneSkeleton.edgeFinset.erase eM,
        (1 / 2 : ℝ) < ⟪C.r_mid⁻¹ • (C.tangencyPoint e - C.c), q_star⟫ := by
      intro e he_er
      obtain ⟨hne_eM, he_mem⟩ := Finset.mem_erase.mp he_er
      obtain ⟨hpu_n, _, hinv_ze, hze_le1, hnot_B, hnot_F, _, hne_bdry⟩ :=
        C.stereo_edge_outside_caps hseg hSimp v_star hk_ge3 hrv_pos he₁ he₂ hvh he₁₂ he₁v he₂v
          hgap.1 hdisks (hsimp_f hSimp) he_mem
      set p_u : Euc 3 := C.r_mid⁻¹ • (C.tangencyPoint e - C.c)
      set z_e : ℂ := rescaledStereoProj e₁ e₂ v_hat r p_u
      have hnot_BM_ge : ‖z_e - (((1 - x M / (1 + x M) : ℝ) : ℂ) * uM)‖ ≥ x M / (1 + x M) := by
        have h := (hnot_B M).1; rwa [Metric.mem_ball, dist_eq_norm, not_lt] at h
      have hze_dist : ‖z_e - (-uM)‖ ≤ 28 / 100 :=
        stereo_case1_disk_cluster hk_ge3 hk_le_δ₀ hθ_mono hθ_Ioc hx_pos hgap.1 hgap.2
          (fun i j hij ↦ (hdisj i j hij).2) hadj_sin hcase1 hze_le1 (hne_bdry M hne_eM)
          hnot_BM_ge (fun i ↦ (hnot_B i).2) hnot_F
      have hlip := (norm_invRescaledStereoProj_sub_le he₁ he₂ hvh he₁₂ he₁v he₂v hr_pos z_e (-uM)).2
      rw [hinv_ze] at hlip
      have hdist_le : ‖p_u - q_star‖ ≤ 81 / 100 := by
        have h1 : ‖p_u - q_star‖ ≤ (2 / r) * (28 / 100) :=
          hlip.trans (mul_le_mul_of_nonneg_left hze_dist (by positivity))
        have hsq : ((2 / r) * (28 / 100)) ^ 2 ≤ (81 / 100 : ℝ) ^ 2 := by
          rw [mul_pow, div_pow, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hr_pos)]
          nlinarith only [hr_sq_gt]
        have h2r_pos : 0 < 2 / r := div_pos (by norm_num) hr_pos
        have h2 : (2 / r) * (28 / 100) ≤ 81 / 100 := by nlinarith only [hsq, h2r_pos]
        exact h1.trans h2
      have hin_eq : ⟪p_u, q_star⟫ = 1 - ‖p_u - q_star‖ ^ 2 / 2 := by
        have h := norm_sub_sq_real p_u q_star; rw [hpu_n, hq_norm] at h; linarith
      rw [hin_eq]
      exact dcg_case1_inner_bound (norm_nonneg _) hdist_le
    have hsum0 : ∑ e ∈ C.P_can.oneSkeleton.edgeFinset,
        ⟪C.r_mid⁻¹ • (C.tangencyPoint e - C.c), q_star⟫ = 0 := by
      have h := congrArg (fun q : Euc 3 ↦ ⟪C.r_mid⁻¹ • q, q_star⟫) C.centroid_balanced
      simp only [smul_zero, inner_zero_left, Finset.smul_sum, sum_inner] at h; exact h
    rw [← Finset.add_sum_erase _ _ heM_mem] at hsum0
    have heM_ge : (-1 : ℝ) ≤ ⟪C.r_mid⁻¹ • (C.tangencyPoint eM - C.c), q_star⟫ := by
      have hnorm_eM : ‖C.r_mid⁻¹ • (C.tangencyPoint eM - C.c)‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos C.r_mid_pos,
          C.norm_tangencyPoint_sub_center (SimpleGraph.mem_edgeFinset.mp heM_mem),
          inv_mul_cancel₀ C.r_mid_pos.ne']
      have hcs := abs_real_inner_le_norm (C.r_mid⁻¹ • (C.tangencyPoint eM - C.c)) q_star
      rw [hnorm_eM, hq_norm, mul_one] at hcs
      exact (abs_le.mp hcs).1
    have hcard_er : 5 ≤ (C.P_can.oneSkeleton.edgeFinset.erase eM).card := by
      rw [Finset.card_erase_of_mem heM_mem]; omega
    have hsum_er_gt : ((C.P_can.oneSkeleton.edgeFinset.erase eM).card : ℝ) * (1 / 2) <
        ∑ e ∈ C.P_can.oneSkeleton.edgeFinset.erase eM,
          ⟪C.r_mid⁻¹ • (C.tangencyPoint e - C.c), q_star⟫ := by
      calc ((C.P_can.oneSkeleton.edgeFinset.erase eM).card : ℝ) * (1 / 2)
          = ∑ _e ∈ C.P_can.oneSkeleton.edgeFinset.erase eM, (1 / 2 : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ e ∈ C.P_can.oneSkeleton.edgeFinset.erase eM,
              ⟪C.r_mid⁻¹ • (C.tangencyPoint e - C.c), q_star⟫ :=
            Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) hinner_gt
    have hcard_r : (5 : ℝ) ≤ ((C.P_can.oneSkeleton.edgeFinset.erase eM).card : ℝ) :=
      Nat.cast_le.mpr hcard_er
    linarith
  · -- **Case 2 (`x M < XStar δ₀`)**:
    push Not at hcase1
    have hx_le_X : ∀ u ∈ C.P_can.oneSkeleton.neighborFinset v_star,
        C.stereoNeighborRatio v_star u ≤ XStar δ₀ := by
      intro u hu
      obtain ⟨i, hi⟩ := w.surjective ⟨u, hu⟩
      have hu_eq : (w i).1 = u := congrArg Subtype.val hi
      rw [← hu_eq]
      exact (hM_max i (Finset.mem_univ i)).trans hcase1.le
    have hx_ge_star : ∀ i : Fin k, xStar δ₀ ≤ x i := fun i ↦
      lem_explicit_horocycle_ring C hseg hSimp v_star hk_le_δ₀ hx_le_X (w i).1 (w i).2
    have hδ_r : (3 : ℝ) ≤ (δ₀ : ℝ) := Nat.cast_le.mpr hδ
    have hs_lt_c1 : s < 3 * c1Const δ₀ / (4 * (δ₀ : ℝ)) := by
      have hR_lt : 4 * (δ₀ : ℝ) / (3 * c1Const δ₀) < C.canCircumradius := hR_rat.trans_lt hgt
      dsimp [s]; rw [inv_eq_one_div, div_lt_div_iff₀ (by linarith) (by positivity)]
      have hmul := (div_lt_iff₀ (by positivity : 0 < 3 * c1Const δ₀)).mp hR_lt
      linarith
    have hs_lt_c14 : s < c1Const δ₀ / 4 := by
      have hle : 3 * c1Const δ₀ / (4 * (δ₀ : ℝ)) ≤ c1Const δ₀ / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
        nlinarith only [hδ_r, hc1_pos]
      exact hs_lt_c1.trans_le hle
    let E_inc := C.P_can.oneSkeleton.edgeFinset.filter (fun e ↦ v_star ∈ e)
    let E_out := C.P_can.oneSkeleton.edgeFinset.filter (fun e ↦ v_star ∉ e)
    have hinc_card : E_inc.card = k := by
      have himg : Finset.univ.image (fun i : Fin k ↦ s(v_star, (w i).1)) = E_inc := by
        ext e
        simp only [E_inc, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
          SimpleGraph.mem_edgeFinset]
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨C.P_can.oneSkeleton.mem_edgeSet.mpr
            ((C.P_can.oneSkeleton.mem_neighborFinset v_star (w i).1).mp (w i).2),
            Sym2.mem_mk_left _ _⟩
        · rintro ⟨he_edge, hv_mem⟩
          obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hv_mem
          have hu_mem : u ∈ C.P_can.oneSkeleton.neighborFinset v_star :=
            (C.P_can.oneSkeleton.mem_neighborFinset v_star u).mpr
              (C.P_can.oneSkeleton.mem_edgeSet.mp he_edge)
          obtain ⟨i, hi⟩ := w.surjective ⟨u, hu_mem⟩
          exact ⟨i, by rw [congrArg Subtype.val hi]⟩
      rw [← himg, Finset.card_image_of_injective]
      · exact Fintype.card_fin k
      · intro i j hij
        rw [Sym2.eq_iff] at hij
        rcases hij with ⟨_, h⟩ | ⟨h, _⟩
        · exact w.injective (Subtype.ext h)
        · exfalso
          have hmem : (w j).1 ∈ C.P_can.oneSkeleton.neighborFinset v_star := (w j).2
          rw [← h] at hmem
          exact C.P_can.oneSkeleton.notMem_neighborFinset_self v_star hmem
    have hout_card : 3 ≤ E_out.card := by
      have htot : E_inc.card + E_out.card = C.P_can.oneSkeleton.edgeFinset.card := by
        simpa [E_inc, E_out] using Finset.sum_filter_add_sum_filter_not
          C.P_can.oneSkeleton.edgeFinset (fun e ↦ v_star ∈ e) (fun _ ↦ (1 : ℕ))
      omega
    have hout_lt : ∀ e ∈ E_out, ⟪C.r_mid⁻¹ • (C.tangencyPoint e - C.c), v_hat⟫ <
        -(c1Const δ₀) / 4 := by
      intro e he_out
      obtain ⟨he_mem, hv_not⟩ := Finset.mem_filter.mp he_out
      obtain ⟨_, _, hinv_ze, hze_le1, hnot_B, hnot_F, _, hne_bdry⟩ :=
        C.stereo_edge_outside_caps hseg hSimp v_star hk_ge3 hrv_pos he₁ he₂ hvh he₁₂ he₁v he₂v
          hgap.1 hdisks (hsimp_f hSimp) he_mem
      set p_u : Euc 3 := C.r_mid⁻¹ • (C.tangencyPoint e - C.c)
      set z_e : ℂ := rescaledStereoProj e₁ e₂ v_hat r p_u
      have hz_sq_le : ‖z_e‖ ^ 2 ≤ 1 - c1Const δ₀ :=
        stereo_case2_norm_sq_bound hk_ge3 hδ hθ_mono hθ_Ioc hx_pos hx_ge_star hgap.1 hadj_sin
          hze_le1 (fun i ↦ hne_bdry i (fun heq ↦ hv_not (heq ▸ Sym2.mem_mk_left _ _)))
          (fun i ↦ (hnot_B i).2) hnot_F
      have he3_eq : ⟪p_u, v_hat⟫ = (‖z_e‖ ^ 2 - r ^ 2) / (‖z_e‖ ^ 2 + r ^ 2) := by
        rw [← hinv_ze, (inner_invRescaledStereoProj he₁ he₂ hvh he₁₂ he₁v he₂v r z_e).2.2,
          Complex.normSq_eq_norm_sq]
      rw [he3_eq]
      exact dcg_case2_e3_bound hs_pos hc1_pos hs_lt_c14 hr_sq_ge_lin hr_sq_le1
        (sq_nonneg _) hz_sq_le
    have hinc_eq : ∀ e ∈ E_inc, ⟪C.r_mid⁻¹ • (C.tangencyPoint e - C.c), v_hat⟫ = s := by
      intro e he_inc
      obtain ⟨he_mem, hv_in⟩ := Finset.mem_filter.mp he_inc
      have h := (C.stereo_edge_outside_caps hseg hSimp v_star hk_ge3 hrv_pos he₁ he₂ hvh he₁₂
        he₁v he₂v hgap.1 hdisks (hsimp_f hSimp) he_mem).2.2.2.2.2.2.1 hv_in
      rwa [hcos_v] at h
    have hsum0 : ∑ e ∈ C.P_can.oneSkeleton.edgeFinset,
        ⟪C.r_mid⁻¹ • (C.tangencyPoint e - C.c), v_hat⟫ = 0 := by
      have h := congrArg (fun q : Euc 3 ↦ ⟪C.r_mid⁻¹ • q, v_hat⟫) C.centroid_balanced
      simp only [smul_zero, inner_zero_left, Finset.smul_sum, sum_inner] at h; exact h
    rw [← Finset.sum_filter_add_sum_filter_not C.P_can.oneSkeleton.edgeFinset
      (fun e ↦ v_star ∈ e)] at hsum0
    have hsum_inc : ∑ e ∈ E_inc, ⟪C.r_mid⁻¹ • (C.tangencyPoint e - C.c), v_hat⟫ = (k : ℝ) * s := by
      rw [Finset.sum_congr rfl hinc_eq, Finset.sum_const, hinc_card, nsmul_eq_mul]
    have hsum_out_lt : ∑ e ∈ E_out, ⟪C.r_mid⁻¹ • (C.tangencyPoint e - C.c), v_hat⟫ <
        (E_out.card : ℝ) * (-(c1Const δ₀) / 4) := by
      calc ∑ e ∈ E_out, ⟪C.r_mid⁻¹ • (C.tangencyPoint e - C.c), v_hat⟫
          < ∑ _e ∈ E_out, (-(c1Const δ₀) / 4) :=
            Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) hout_lt
        _ = (E_out.card : ℝ) * (-(c1Const δ₀) / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hks_lt : (k : ℝ) * s < 3 * c1Const δ₀ / 4 := by
      have hk_r : (k : ℝ) ≤ (δ₀ : ℝ) := Nat.cast_le.mpr hk_le_δ₀
      have h1 : (k : ℝ) * s ≤ (δ₀ : ℝ) * s := mul_le_mul_of_nonneg_right hk_r hs_pos.le
      have h2 : (δ₀ : ℝ) * s < (δ₀ : ℝ) * (3 * c1Const δ₀ / (4 * (δ₀ : ℝ))) :=
        mul_lt_mul_of_pos_left hs_lt_c1 (by linarith)
      have h3 : (δ₀ : ℝ) * (3 * c1Const δ₀ / (4 * (δ₀ : ℝ))) = 3 * c1Const δ₀ / 4 := by
        field_simp [(by linarith : (δ₀ : ℝ) ≠ 0)]
      linarith
    have hout_le3 : (E_out.card : ℝ) * (-(c1Const δ₀) / 4) ≤ -(3 * c1Const δ₀ / 4) := by
      have h3 : (3 : ℝ) ≤ (E_out.card : ℝ) := Nat.cast_le.mpr hout_card
      nlinarith only [h3, hc1_pos]
    change (∑ e ∈ E_inc, _) + (∑ e ∈ E_out, _) = 0 at hsum0
    linarith

-- tier: T2
/-- **DCG MainTheorem A (`thm:canonical-midsphere-ring-circumradius`,
`AlexandrovSpectralPolytopes-DCG-2026.tex` L782–913)**:
for every planar $3$-connected convex $3$-polytope `P` and centered canonical midsphere
realization `C : CanonicalMidsphere3 P` with `HasEdgeSegmentTangency`:
1. *Universal cap-packing inequalities*:
   `eq:cap-degree-bound`, `eq:cap-tmin-bound`, `eq:cap-Rcan-bound`, and (for triangulations)
   `eq:cap-tmax-sum-bounds` together with `R_can ≤ R₀ → ∑ t_v^2 ≤ 2 R₀ (R₀ + 1)`;
2. *Explicit spherical Ring Lemma*:
   for every triangulation with `maxDegree ≤ δ₀` (`3 ≤ δ₀`) and `R_can ≤ R₀`, every adjacent pair
   obeys `t_u / t_v ≤ kappaRingExplicit δ₀ R₀ := R₀ / xMinExplicit δ₀ R₀` (`eq:explicit-ring-R0`);
3. *Uniform circumradius bound under bounded degree (unconditional, NO `R₀` hypothesis)*:
   every triangulation with `maxDegree ≤ δ₀` (`3 ≤ δ₀`) satisfies
   `C.canCircumradius ≤ rMaxBoundedDegree δ₀` (`eq:bounded-degree-Rcan`) and unconditionally obeys
   `t_u / t_v ≤ kappaRingUncond δ₀ := kappaRingExplicit δ₀ (rMaxBoundedDegree δ₀)`
   (`eq:unconditional-ring`). -/
theorem thm_canonical_midsphere_ring_circumradius {P : ConvexPolytope 3}
    (C : CanonicalMidsphere3 P) (hseg : C.HasEdgeSegmentTangency) :
    let N_V := (Fintype.card P.Vertex : ℝ)
    let τ := C.canPackingDistortion
    -- Part (1): Universal cap-packing inequalities
    (0 < Real.arcsin ((1 + τ)⁻¹) ∧
      (C.P_can.oneSkeleton.maxDegree : ℝ) < Real.pi / Real.arcsin ((1 + τ)⁻¹) ∧
      (P.oneSkeleton.maxDegree : ℝ) < Real.pi / Real.arcsin ((1 + τ)⁻¹) ∧
      Real.pi / Real.arcsin ((1 + τ)⁻¹) < Real.pi * (1 + τ) ∧
      4 ≤ N_V ∧
      C.canTangentMin ^ 2 ≤ 4 * (N_V - 1) / (N_V - 2) ^ 2 ∧
      4 * (N_V - 1) / (N_V - 2) ^ 2 ≤ 12 / N_V ∧
      C.canCircumradius ^ 2 = 1 + C.canTangentMax ^ 2 ∧
      C.canCircumradius ^ 2 ≤ 1 + 12 * τ ^ 2 / N_V ∧
      (IsSimplicialPolytope C.P_can →
        12 / (3 + 2 * (C.P_can.oneSkeleton.maxDegree : ℝ)) ≤
          ∑ v : C.P_can.Vertex, C.canTangentLen v ^ 2 ∧
        12 / (7 * N_V - 8) ≤ C.canTangentMax ^ 2) ∧
      (∀ {R₀ : ℝ}, 1 < R₀ → C.canCircumradius ≤ R₀ →
        ∑ v : C.P_can.Vertex, C.canTangentLen v ^ 2 ≤ 2 * R₀ * (R₀ + 1))) ∧
    -- Part (2): Explicit Fibonacci spherical Ring Lemma under `R_can ≤ R₀`
    (IsSimplicialPolytope C.P_can →
      ∀ {δ₀ : ℕ} {R₀ : ℝ}, 3 ≤ δ₀ → C.P_can.oneSkeleton.maxDegree ≤ δ₀ →
        C.canCircumradius ≤ R₀ →
        ∀ ⦃u v : C.P_can.Vertex⦄, C.P_can.oneSkeleton.Adj u v →
          C.canTangentLen u / C.canTangentLen v ≤ kappaRingExplicit δ₀ R₀) ∧
    -- Part (3): Uniform bounded-degree circumradius & unconditional Ring Lemma (no `R₀` bound)
    (IsSimplicialPolytope C.P_can →
      ∀ {δ₀ : ℕ}, 3 ≤ δ₀ → C.P_can.oneSkeleton.maxDegree ≤ δ₀ →
        C.canCircumradius ≤ rMaxBoundedDegree δ₀ ∧
        ∀ ⦃u v : C.P_can.Vertex⦄, C.P_can.oneSkeleton.Adj u v →
          C.canTangentLen u / C.canTangentLen v ≤ kappaRingUncond δ₀) := by
  dsimp only
  have hdeg := canonical_degree_lt_of_packingDistortion C hseg
  have htmin := canonical_tmin_and_circumradius_bounds C hseg
  have hsum_b := C.sum_canTangentLen_sq_bounds hseg
  have hcap := lem_cap_packing_dual_cover C hseg
  -- Part (2) proof: combine `lem_cap_packing_dual_cover(2)` with `lem_explicit_horocycle_ring`:
  have hpart2 : IsSimplicialPolytope C.P_can →
      ∀ {δ₀ : ℕ} {R₀ : ℝ}, 3 ≤ δ₀ → C.P_can.oneSkeleton.maxDegree ≤ δ₀ →
        C.canCircumradius ≤ R₀ →
        ∀ ⦃u v : C.P_can.Vertex⦄, C.P_can.oneSkeleton.Adj u v →
          C.canTangentLen u / C.canTangentLen v ≤ kappaRingExplicit δ₀ R₀ := by
    intro hSimp δ₀ R₀ hδ hmax hR₀ u v hadj
    have hR₀_pos : 0 < R₀ := (zero_lt_one.trans C.one_lt_canCircumradius).trans_le hR₀
    have hsqrt_u : Real.sqrt (1 + C.canTangentLen u ^ 2) = C.canVertexNormRatio u := by
      rw [C.sq_canTangentLen u, add_sub_cancel, Real.sqrt_sq (C.canVertexNormRatio_pos u).le]
    have hX_ub : ∀ w ∈ C.P_can.oneSkeleton.neighborFinset u,
        C.stereoNeighborRatio u w ≤ R₀ := fun w _ ↦ by
      rw [(hcap.2.1 u).1 w |>.2, hsqrt_u]
      have htw := C.canTangentLen_pos w
      have htu := C.canTangentLen_pos u
      have hfrac_le1 : C.canTangentLen w / (C.canTangentLen u + C.canTangentLen w) ≤ 1 :=
        (div_le_one (by linarith)).mpr (by linarith)
      calc C.canTangentLen w * C.canVertexNormRatio u / (C.canTangentLen u + C.canTangentLen w)
          = (C.canTangentLen w / (C.canTangentLen u + C.canTangentLen w)) *
              C.canVertexNormRatio u := by ring
        _ ≤ 1 * C.canVertexNormRatio u :=
            mul_le_mul_of_nonneg_right hfrac_le1 (C.canVertexNormRatio_pos u).le
        _ = C.canVertexNormRatio u := one_mul _
        _ ≤ C.canCircumradius := C.canVertexNormRatio_le_canCircumradius u
        _ ≤ R₀ := hR₀
    have hxmin_le : xMinExplicit δ₀ R₀ ≤ C.stereoNeighborRatio u v :=
      lem_explicit_horocycle_ring C hseg hSimp u
        ((C.P_can.oneSkeleton.degree_le_maxDegree u).trans hmax) hX_ub v
        ((C.P_can.oneSkeleton.mem_neighborFinset u v).mpr hadj)
    have hratio_eq := ((hcap.2.1 u).1 v).2
    rw [hratio_eq, hsqrt_u] at hxmin_le
    have htu := C.canTangentLen_pos u
    have htv := C.canTangentLen_pos v
    have hxmin_pos : 0 < xMinExplicit δ₀ R₀ := xMinExplicit_pos hδ hR₀_pos
    have hub_uv : C.canTangentLen v * C.canVertexNormRatio u /
        (C.canTangentLen u + C.canTangentLen v) ≤ C.canTangentLen v * R₀ / C.canTangentLen u := by
      refine div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left ((C.canVertexNormRatio_le_canCircumradius u).trans hR₀) htv.le)
        htu (by linarith)
    have hcomb := hxmin_le.trans hub_uv
    rw [le_div_iff₀ htu] at hcomb
    dsimp [kappaRingExplicit]
    rw [div_le_div_iff₀ htv hxmin_pos]
    linarith
  refine ⟨⟨hdeg.1, hdeg.2.2.1, hdeg.2.2.2.1, hdeg.2.2.2.2, htmin.1, htmin.2.1, htmin.2.2.1,
      htmin.2.2.2.1, htmin.2.2.2.2, ?_, fun h1 hR ↦ hsum_b.1 h1 hR⟩,
    hpart2, ?_⟩
  · intro hSimp
    obtain ⟨u₀⟩ := C.P_can.vertex_nonempty (by decide)
    have h3_max : 3 ≤ C.P_can.oneSkeleton.maxDegree :=
      ((hcap.2.1 u₀).2.1).trans (C.P_can.oneSkeleton.degree_le_maxDegree u₀)
    exact ⟨hsum_b.2 hSimp h3_max le_rfl, (canonical_tmax_sq_ge C hseg hSimp).2.2.1⟩
  · intro hSimp δ₀ hδ hmax
    have hR := bounded_degree_canCircumradius_le C hseg hSimp hδ hmax
    exact ⟨hR, hpart2 hSimp hδ hmax hR⟩

end RoughRicciPolytopes
