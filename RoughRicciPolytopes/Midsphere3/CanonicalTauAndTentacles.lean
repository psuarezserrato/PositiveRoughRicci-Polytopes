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

public import RoughRicciPolytopes.Midsphere3.BipyramidAndAntiprism
public import RoughRicciPolytopes.Midsphere3.CanonicalI1Witness
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

/-!
# Canonical Packing Distortion $\tau(G)$, Diaconis–Stroock Crossover, Spheroid Antiprisms,
# and Tentacles

This module formalizes the V7 Wave `V7-W2` canonical $3$D spectral upgrades and witness families
from `AlexandrovSpectralPolytopes-V7-2026.tex` (L1307–1545 & Table 4):

1. **Upgraded Canonical $3$D Spectral Sandwich (`thm_3d_canonical_spectral_sandwich_v7`)**:
   conformal Poincaré inequality (`eq:canonical-conformal-poincare`), stereographic disk-flower
   degree bound $\delta_{\max} < \pi / \arcsin((1 + \tau)^{-1}) < \pi(1 + \tau)$, vertex-cap and
   circumradius bounds $t_{\min}^2 \le 4(N_V - 1)/(N_V - 2)^2 \le 12/N_V$ and
   $R_{\mathrm{can}}^2 \le 1 + 12\tau^2 / N_V$, simplicial Euler relation $|F| = 2 N_V - 4$ and
   $t_{\max}^2 \ge 12/(7 N_V - 8)$, Cauchy–Binet local stiffness eigenvalue bound
   $\le (\sqrt{3}/2)\tau$,
   $M_{\mathrm{deg}}^{\mathrm{can}} \le 2\tau / (r_{\mathrm{mid}}^2 t_{\min}^2)$,
   and the sharpened $\tau^{-3}$ random-walk lower bound (`eq:canonical-tau-rw-lb`) giving
   $\Theta_{\tau_0}(N_V^{-1})$ scaling under $\tau(G) \le \tau_0$ alone.
2. **Diaconis–Stroock Crossover (`rem_diaconis_stroock_comparison`)**:
   strict canonical-path lower bounds $\gamma(K_{\mathrm{RW}}) \ge (|E|\Delta)^{-1} >
   2 / (\delta_{\max} N_V^2)$ (and $> 1 / (3 N_V^2)$ on triangulations) together with the exact
   algebraic crossover condition $3\delta_{\max} N_V^2 > 2(7 N_V - 8)\tau^3(1 + 12\tau^2 / N_V)$
   and two-branch asymptotic regime $\tau \ll \min\{(\delta_{\max} N_V)^{1/3},
   (\delta_{\max} N_V^2)^{1/5}\}$.
3. **Closed-Form Canonical Stacked Antiprism (`canonicalStackedAntiprism`)**:
   explicit spheroid realization on $(x^2 + y^2)/4 + z^2 = 1$ instantiating `CanonicalMidsphere3`
   and `HasEdgeSegmentTangency` unconditionally for all $L \ge 3$, proving both exact formulas
   for odd $L$ ($R_{\mathrm{can}} = 2$, $\tau = \cosh((L - 1)\log(\sqrt{3} + \sqrt{2}))$) and even
   $L$ ($R_{\mathrm{can}} = \sqrt{2}$,
   $\tau = ((\sqrt{3} + \sqrt{2})^{L - 1} + (\sqrt{3} - \sqrt{2})^{L - 1}) / (2\sqrt{3})$).
4. **Antiprism-Tentacle Triangulations (`antiprismTentacle`,
   `thm_antiprism_tentacle_fast_mixing_unbounded_tau`)**:
   simplicial $3$-polytopes $H_{n, s}$ ($N_V = 4n^2 + 2 + 3s$, $\delta_{\max} = 8$, $2 \le s \le n$)
   splicing $s$ nested antiprism layers into one facet of the $n$-subdivided octahedron $H_n$,
   simultaneously satisfying $\gamma(K_{\mathrm{RW}}(H_{n, s})) = \Theta(N_V^{-1})$ and
   $\tau^2 > \frac{9}{2(7 N_V - 8)}(5/4)^{s/2}$ on every canonical midsphere realization.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter AffineSubspace Matrix
open scoped ENNReal NNReal BigOperators RealInnerProductSpace Topology Sym2

namespace RoughRicciPolytopes

-- tier: T1
@[simp]
private lemma vec3_val_one {α : Type*} (a b c : α) : ![a, b, c] 1 = b := rfl

-- tier: T1
@[simp]
private lemma vec3_val_two {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl

-- tier: T1
private lemma fin3_cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

/-! ### 0. Tier-`T0` Algebraic & Polynomial Helper Lemmas -/

-- tier: T0
theorem v7_vertex_cap_tmin_sq_ub {N : ℝ} (hN : 4 ≤ N) :
    4 * (N - 1) / (N - 2) ^ 2 ≤ 12 / N := by
  have hN_pos : 0 < N := by linarith
  have hden_pos : 0 < (N - 2) ^ 2 := sq_pos_of_pos (by linarith)
  rw [div_le_div_iff₀ hden_pos hN_pos]
  nlinarith [sq_nonneg (N - 4)]

-- tier: T0
theorem v7_stiffness_poly_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((1 + (1 + a)) ^ 2 + ((1 + a) + (1 + a + b)) ^ 2 + ((1 + a + b) + 1) ^ 2) ^ 2 *
        (1 + a + b) ^ 2 ≤
      12 * (1 + (1 + a) + (1 + a + b)) * (1 + a) * (1 + a + b) * ((1 + a + b) ^ 2 + 1) ^ 2 := by
  have hid :
      12 * (1 + (1 + a) + (1 + a + b)) * (1 + a) * (1 + a + b) * ((1 + a + b) ^ 2 + 1) ^ 2 -
        ((1 + (1 + a)) ^ 2 + ((1 + a) + (1 + a + b)) ^ 2 + ((1 + a + b) + 1) ^ 2) ^ 2 *
          (1 + a + b) ^ 2 =
      24 * a ^ 7 + 132 * a ^ 6 * b + 144 * a ^ 6 + 300 * a ^ 5 * b ^ 2 + 708 * a ^ 5 * b +
        360 * a ^ 5 + 360 * a ^ 4 * b ^ 3 + 1380 * a ^ 4 * b ^ 2 + 1560 * a ^ 4 * b +
        464 * a ^ 4 + 240 * a ^ 3 * b ^ 4 + 1344 * a ^ 3 * b ^ 3 + 2504 * a ^ 3 * b ^ 2 +
        1752 * a ^ 3 * b + 304 * a ^ 3 + 84 * a ^ 2 * b ^ 5 + 668 * a ^ 2 * b ^ 4 +
        1832 * a ^ 2 * b ^ 3 + 2172 * a ^ 2 * b ^ 2 + 992 * a ^ 2 * b + 80 * a ^ 2 +
        12 * a * b ^ 6 + 148 * a * b ^ 5 + 584 * a * b ^ 4 + 1032 * a * b ^ 3 +
        832 * a * b ^ 2 + 224 * a * b + 8 * b ^ 6 + 56 * b ^ 5 + 144 * b ^ 4 +
        176 * b ^ 3 + 80 * b ^ 2 := by
    ring
  have hpos :
      0 ≤ 24 * a ^ 7 + 132 * a ^ 6 * b + 144 * a ^ 6 + 300 * a ^ 5 * b ^ 2 + 708 * a ^ 5 * b +
        360 * a ^ 5 + 360 * a ^ 4 * b ^ 3 + 1380 * a ^ 4 * b ^ 2 + 1560 * a ^ 4 * b +
        464 * a ^ 4 + 240 * a ^ 3 * b ^ 4 + 1344 * a ^ 3 * b ^ 3 + 2504 * a ^ 3 * b ^ 2 +
        1752 * a ^ 3 * b + 304 * a ^ 3 + 84 * a ^ 2 * b ^ 5 + 668 * a ^ 2 * b ^ 4 +
        1832 * a ^ 2 * b ^ 3 + 2172 * a ^ 2 * b ^ 2 + 992 * a ^ 2 * b + 80 * a ^ 2 +
        12 * a * b ^ 6 + 148 * a * b ^ 5 + 584 * a * b ^ 4 + 1032 * a * b ^ 3 +
        832 * a * b ^ 2 + 224 * a * b + 8 * b ^ 6 + 56 * b ^ 5 + 144 * b ^ 4 +
        176 * b ^ 3 + 80 * b ^ 2 := by
    positivity
  linarith

-- tier: T0
theorem v7_diaconis_stroock_crossover_iff {δ N τ : ℝ}
    (hN : 4 ≤ N) (hδ : 0 < δ) (hτ : 0 < τ) :
    2 / (δ * N ^ 2) < 3 / ((7 * N - 8) * τ ^ 3 * (1 + 12 * τ ^ 2 / N)) ↔
      2 * (7 * N - 8) * τ ^ 3 * (1 + 12 * τ ^ 2 / N) < 3 * δ * N ^ 2 := by
  have hN_pos : 0 < N := by linarith
  have h7N : 0 < 7 * N - 8 := by linarith
  have hden1 : 0 < δ * N ^ 2 := by positivity
  have hden2 : 0 < (7 * N - 8) * τ ^ 3 * (1 + 12 * τ ^ 2 / N) := by positivity
  rw [div_lt_div_iff₀ hden1 hden2]
  constructor <;> intro h <;> linarith

-- tier: T0
theorem v7_diaconis_stroock_sufficient_alg {δ N τ : ℝ}
    (hN : 4 ≤ N) (hδ : 3 ≤ δ) (hτ : 1 ≤ τ)
    (h1 : τ ^ 3 ≤ (1 / 64 : ℝ) * (δ * N))
    (h2 : τ ^ 5 ≤ (1 / 1024 : ℝ) * (δ * N ^ 2)) :
    2 * (7 * N - 8) * τ ^ 3 * (1 + 12 * τ ^ 2 / N) < 3 * δ * N ^ 2 := by
  have hN_pos : 0 < N := by linarith
  have h7N : 0 < 7 * N - 8 := by linarith
  have h7N_le : 7 * N - 8 ≤ 7 * N := by linarith
  have hexp :
      2 * (7 * N - 8) * τ ^ 3 * (1 + 12 * τ ^ 2 / N) =
        2 * (7 * N - 8) * τ ^ 3 + (24 * (7 * N - 8) / N) * τ ^ 5 := by
    field_simp [hN_pos.ne']
    ring
  have hterm1 : 2 * (7 * N - 8) * τ ^ 3 ≤ (7 / 32 : ℝ) * (δ * N ^ 2) := by
    have ha : 2 * (7 * N - 8) * τ ^ 3 ≤ 14 * N * ((1 / 64 : ℝ) * (δ * N)) :=
      mul_le_mul (by linarith) h1 (by positivity) (by positivity)
    linarith
  have hfrac : 24 * (7 * N - 8) / N ≤ 168 := by
    rw [div_le_iff₀ hN_pos]
    linarith
  have hterm2 : (24 * (7 * N - 8) / N) * τ ^ 5 ≤ (168 / 1024 : ℝ) * (δ * N ^ 2) := by
    have hb : (24 * (7 * N - 8) / N) * τ ^ 5 ≤ 168 * ((1 / 1024 : ℝ) * (δ * N ^ 2)) :=
      mul_le_mul hfrac h2 (by positivity) (by positivity)
    linarith
  have hpos_dn : 0 < δ * N ^ 2 := by positivity
  linarith

-- tier: T0
theorem v7_spheroid_up_gap_pos {q k : ℝ} (hq : 9 < q) (hk0 : 0 < k)
    (h : k ≤ q⁻¹ ∨ q ^ 2 ≤ k) :
    0 < (k - q) * (2 * q * k - k - q + 2) := by
  have hq_pos : 0 < q := by linarith
  rcases h with hle | hge
  · have hkq : k * q ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right hle hq_pos.le
      rwa [inv_mul_cancel₀ hq_pos.ne'] at hm
    have hk_lt1 : k < 1 := by nlinarith
    have hf1 : k - q < 0 := by linarith
    have hf2 : 2 * q * k - k - q + 2 < 0 := by linarith
    exact mul_pos_of_neg_of_neg hf1 hf2
  · have hf1 : 0 < k - q := by nlinarith
    have hf2 : 0 < 2 * q * k - k - q + 2 := by nlinarith
    exact mul_pos hf1 hf2

-- tier: T0
theorem v7_spheroid_dn_gap_pos {q k : ℝ} (hq : 9 < q) (hk0 : 0 < k)
    (h : k ≤ q⁻¹ ∨ q ^ 2 ≤ k) :
    0 < (k - 1) * (k * q - 2 * k - 2 * q ^ 2 + q) := by
  have hq_pos : 0 < q := by linarith
  rcases h with hle | hge
  · have hkq : k * q ≤ 1 := by
      have hm := mul_le_mul_of_nonneg_right hle hq_pos.le
      rwa [inv_mul_cancel₀ hq_pos.ne'] at hm
    have hk_lt1 : k < 1 := by nlinarith
    have hf1 : k - 1 < 0 := by linarith
    have hf2 : k * q - 2 * k - 2 * q ^ 2 + q < 0 := by nlinarith
    exact mul_pos_of_neg_of_neg hf1 hf2
  · have hf1 : 0 < k - 1 := by nlinarith
    have hf2 : 0 < k * q - 2 * k - 2 * q ^ 2 + q := by nlinarith
    exact mul_pos hf1 hf2

-- tier: T0
theorem v7_tentacle_rw_denom_bound {n s : ℝ} (hs : 2 ≤ s) (hsn : s ≤ n) :
    (84 * n ^ 2)⁻¹ ≤ (12 * n ^ 2 + 72 * n * s)⁻¹ := by
  have hn_pos : 0 < n := by linarith
  have hd1 : 0 < 12 * n ^ 2 + 72 * n * s := by positivity
  exact inv_anti₀ hd1 (by nlinarith)

/-! ### 1. Packing Distortion $\tau(G)$, Conformal Measure $\mu_{\mathrm{conf}}$, and Upgraded
`MainTheorem A` (`thm_3d_canonical_spectral_sandwich_v7`) -/

namespace CanonicalMidsphere3

variable {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P)

/-- Minimum normalized vertex tangent length $t_{\min}(G) := \min_{v \in V} t_v > 0$. -/
def canTangentMin : ℝ :=
  (Finset.univ : Finset C.P_can.Vertex).inf'
    (@Finset.univ_nonempty _ _ (C.P_can.vertex_nonempty (by decide))) C.canTangentLen

/-- Maximum normalized vertex tangent length $t_{\max}(G) := \max_{v \in V} t_v > 0$. -/
def canTangentMax : ℝ :=
  (Finset.univ : Finset C.P_can.Vertex).sup'
    (@Finset.univ_nonempty _ _ (C.P_can.vertex_nonempty (by decide))) C.canTangentLen

/-- Canonical circle-packing distortion $\tau(G) := t_{\max}(G) / t_{\min}(G) \ge 1$
(`AlexandrovSpectralPolytopes-V7-2026.tex` L1315). -/
def canPackingDistortion : ℝ :=
  C.canTangentMax / C.canTangentMin

/-- Canonical conformal probability measure
$\mu_{\mathrm{conf}}(\{v\}) := t_v^2 / \sum_{w \in V} t_w^2$
(`AlexandrovSpectralPolytopes-V7-2026.tex` L1315). -/
def canConformalWeight (v : C.P_can.Vertex) : ℝ :=
  C.canTangentLen v ^ 2 / ∑ w : C.P_can.Vertex, C.canTangentLen w ^ 2

-- tier: T1
theorem canTangentMin_le (v : C.P_can.Vertex) : C.canTangentMin ≤ C.canTangentLen v :=
  Finset.inf'_le C.canTangentLen (Finset.mem_univ v)

-- tier: T1
theorem le_canTangentMax (v : C.P_can.Vertex) : C.canTangentLen v ≤ C.canTangentMax :=
  Finset.le_sup' C.canTangentLen (Finset.mem_univ v)

-- tier: T1
theorem exists_eq_canTangentMin : ∃ v : C.P_can.Vertex, C.canTangentLen v = C.canTangentMin := by
  have := C.P_can.vertex_nonempty (by decide)
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty C.canTangentLen
  exact ⟨v, hv.symm⟩

-- tier: T1
theorem exists_eq_canTangentMax : ∃ v : C.P_can.Vertex, C.canTangentLen v = C.canTangentMax := by
  have := C.P_can.vertex_nonempty (by decide)
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty C.canTangentLen
  exact ⟨v, hv.symm⟩

-- tier: T1
theorem canTangentMin_pos : 0 < C.canTangentMin := by
  obtain ⟨v, hv⟩ := C.exists_eq_canTangentMin
  exact hv ▸ C.canTangentLen_pos v

-- tier: T1
theorem canTangentMax_pos : 0 < C.canTangentMax := by
  obtain ⟨v, hv⟩ := C.exists_eq_canTangentMax
  exact hv ▸ C.canTangentLen_pos v

-- tier: T1
theorem canTangentMin_le_canTangentMax : C.canTangentMin ≤ C.canTangentMax := by
  obtain ⟨v, _⟩ := C.exists_eq_canTangentMin
  exact (C.canTangentMin_le v).trans (C.le_canTangentMax v)

-- tier: T1
theorem one_le_canPackingDistortion : 1 ≤ C.canPackingDistortion :=
  (one_le_div C.canTangentMin_pos).mpr C.canTangentMin_le_canTangentMax

-- tier: T1
theorem canPackingDistortion_pos : 0 < C.canPackingDistortion :=
  zero_lt_one.trans_le C.one_le_canPackingDistortion

-- tier: T1
theorem canTangentLen_le_mul_canPackingDistortion (u v : C.P_can.Vertex) :
    C.canTangentLen u ≤ C.canPackingDistortion * C.canTangentLen v := by
  have hmin_pos := C.canTangentMin_pos
  calc C.canTangentLen u
      ≤ C.canTangentMax := C.le_canTangentMax u
    _ = C.canPackingDistortion * C.canTangentMin := by
        dsimp [canPackingDistortion]; field_simp [hmin_pos.ne']
    _ ≤ C.canPackingDistortion * C.canTangentLen v :=
        mul_le_mul_of_nonneg_left (C.canTangentMin_le v) C.canPackingDistortion_pos.le

-- tier: T1
/-- Exact Pythagorean identity $R_{\mathrm{can}}(G)^2 = 1 + t_{\max}(G)^2$
(`AlexandrovSpectralPolytopes-V7-2026.tex` L1359). -/
theorem canCircumradius_sq_eq : C.canCircumradius ^ 2 = 1 + C.canTangentMax ^ 2 := by
  have := C.P_can.vertex_nonempty (by decide)
  apply le_antisymm
  · obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty C.canVertexNormRatio
    have hRv_eq : C.canCircumradius = C.canVertexNormRatio v := hv
    rw [hRv_eq]
    have hsq := C.sq_canTangentLen v
    have hle := pow_le_pow_left₀ (C.canTangentLen_pos v).le (C.le_canTangentMax v) 2
    linarith
  · obtain ⟨v, hv⟩ := C.exists_eq_canTangentMax
    rw [← hv]
    have hsq := C.sq_canTangentLen v
    have hle := pow_le_pow_left₀ (C.canVertexNormRatio_pos v).le
      (C.canVertexNormRatio_le_canCircumradius v) 2
    linarith

-- tier: T1
theorem sum_canTangentLen_sq_pos : 0 < ∑ w : C.P_can.Vertex, C.canTangentLen w ^ 2 := by
  have := C.P_can.vertex_nonempty (by decide)
  exact Finset.sum_pos (fun w _ ↦ sq_pos_of_pos (C.canTangentLen_pos w)) Finset.univ_nonempty

-- tier: T1
theorem canConformalWeight_pos (v : C.P_can.Vertex) : 0 < C.canConformalWeight v :=
  div_pos (sq_pos_of_pos (C.canTangentLen_pos v)) C.sum_canTangentLen_sq_pos

-- tier: T1
theorem sum_canConformalWeight_eq_one : ∑ v : C.P_can.Vertex, C.canConformalWeight v = 1 := by
  dsimp [canConformalWeight]
  rw [← Finset.sum_div, div_self C.sum_canTangentLen_sq_pos.ne']

end CanonicalMidsphere3

/-- Explicit conformal Poincaré constant
$c_{\mathrm{conf}}(\delta_0, R_0) := \frac{9}{2(3 + 2\delta_0) R_0^2
\kappa_{\mathrm{ring}}(\delta_0, R_0)^{7/2}} > 0$
(`AlexandrovSpectralPolytopes-V7-2026.tex` L1350). -/
def canonicalConformalPoincareConst (δ₀ : ℕ) (R₀ : ℝ) : ℝ :=
  9 / (2 * (3 + 2 * (δ₀ : ℝ)) * R₀ ^ 2 * sphericalRingConst δ₀ R₀ ^ (7 / 2 : ℝ))

-- tier: T1
theorem canonicalConformalPoincareConst_pos {δ₀ : ℕ} {R₀ : ℝ}
    (hδ₀ : 3 ≤ δ₀) (hR₀ : 1 < R₀) :
    0 < canonicalConformalPoincareConst δ₀ R₀ := by
  unfold canonicalConformalPoincareConst
  have hκ_pos : 0 < sphericalRingConst δ₀ R₀ :=
    zero_lt_one.trans (one_lt_sphericalRingConst hδ₀ hR₀)
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR₀
  exact div_pos (by norm_num)
    (mul_pos (mul_pos (by positivity) (sq_pos_of_pos hR₀_pos)) (Real.rpow_pos_of_pos hκ_pos _))

-- tier: T2
/-- Exact Heron area identity `simplexVolume (T.simplex c) = C.r_mid ^ 2 * √((t₀+t₁+t₂) t₀ t₁ t₂)`
for every cell `c` of a pulling triangulation `T` on a simplicial `C.P_can`. -/
theorem canonical_cell_simplexVolume_eq {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P)
    (hseg : C.HasEdgeSegmentTangency) (hSimp : IsSimplicialPolytope C.P_can)
    (T : PullingTriangulation C.P_can) (c : T.Cell) :
    let t₀ := C.canTangentLen (T.cellVertex c 0)
    let t₁ := C.canTangentLen (T.cellVertex c 1)
    let t₂ := C.canTangentLen (T.cellVertex c 2)
    simplexVolume (T.simplex c) =
      C.r_mid ^ 2 * Real.sqrt ((t₀ + t₁ + t₂) * t₀ * t₁ * t₂) := by
  dsimp only
  set σ := T.simplex c
  set u₀ := T.cellVertex c 0
  set u₁ := T.cellVertex c 1
  set u₂ := T.cellVertex c 2
  set a := C.canTangentLen u₀
  set b := C.canTangentLen u₁
  set g := C.canTangentLen u₂
  have ha_pos : 0 < a := C.canTangentLen_pos u₀
  have hb_pos : 0 < b := C.canTangentLen_pos u₁
  have hg_pos : 0 < g := C.canTangentLen_pos u₂
  have hd01 : ‖σ.vertex 0 - σ.vertex 1‖ = C.r_mid * (a + b) := by
    rw [pullingCell_vertex_dist_eq C.P_can T c 0 1,
      C.edge_len_eq_r_mid_mul_add_canTangentLen hseg
        (hSimp.adj_of_mem_facet (T.cellVertex_mem_facet c 0) (T.cellVertex_mem_facet c 1)
          ((T.cellVertex_injective c).ne (by decide)))]
  have hd12 : ‖σ.vertex 1 - σ.vertex 2‖ = C.r_mid * (b + g) := by
    rw [pullingCell_vertex_dist_eq C.P_can T c 1 2,
      C.edge_len_eq_r_mid_mul_add_canTangentLen hseg
        (hSimp.adj_of_mem_facet (T.cellVertex_mem_facet c 1) (T.cellVertex_mem_facet c 2)
          ((T.cellVertex_injective c).ne (by decide)))]
  have hd20 : ‖σ.vertex 2 - σ.vertex 0‖ = C.r_mid * (g + a) := by
    rw [pullingCell_vertex_dist_eq C.P_can T c 2 0,
      C.edge_len_eq_r_mid_mul_add_canTangentLen hseg
        (hSimp.adj_of_mem_facet (T.cellVertex_mem_facet c 2) (T.cellVertex_mem_facet c 0)
          ((T.cellVertex_injective c).ne (by decide)))]
  have hvol_sin := triangle_simplexVolume_eq_half_sin σ
    (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
  set vec_a := σ.vertex 0 - σ.vertex 2
  set vec_b := σ.vertex 1 - σ.vertex 2
  have hna : ‖vec_a‖ = C.r_mid * (g + a) := by dsimp [vec_a]; rw [norm_sub_rev, hd20]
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
  have h16_vol : (4 * simplexVolume σ) ^ 2 =
      (4 * (C.r_mid ^ 2 * Real.sqrt ((a + b + g) * a * b * g))) ^ 2 := by
    have h4 : (4 * simplexVolume σ) ^ 2 = 4 * (2 * simplexVolume σ) ^ 2 := by ring
    have halg : 4 * (‖vec_a‖ ^ 2 * ‖vec_b‖ ^ 2 - ⟪vec_a, vec_b⟫ ^ 2) =
        4 * ‖vec_a‖ ^ 2 * ‖vec_b‖ ^ 2 - (2 * ⟪vec_a, vec_b⟫) ^ 2 := by ring
    rw [h4, h2vol_sq, halg, h2in, hna, hnb, hnab]
    simp_rw [mul_pow]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have h4eq := (sq_eq_sq₀ (mul_nonneg (by norm_num) (simplexVolume_pos σ).le)
    (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)))).mp h16_vol
  linarith

-- tier: T2
/-- **Conformal Poincaré Inequality (`eq:canonical-conformal-poincare`,
`AlexandrovSpectralPolytopes-V7-2026.tex` L1343–1351, L1405–1410)**:
for any simplicial canonical midsphere realization `C` with `maxDegree ≤ δ₀` (`3 ≤ δ₀`) and
`C.canCircumradius ≤ R₀` (`1 < R₀`), every `f : C.P_can.Vertex → ℝ` satisfies
$$\frac{1}{2}\sum_{u \in V}\sum_{v \sim u} (f(u) - f(v))^2
  = 2|E|\,\mathcal{E}_{\mathrm{RW}}(f)
  \ge c_{\mathrm{conf}}(\delta_0, R_0)\,\mathrm{Var}_{\mu_{\mathrm{conf}}}(f).$$ -/
theorem canonical_conformal_poincare {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P)
    (hseg : C.HasEdgeSegmentTangency) (hSimp : IsSimplicialPolytope C.P_can)
    {δ₀ : ℕ} (hδ₀ : 3 ≤ δ₀) (hdeg : C.P_can.oneSkeleton.maxDegree ≤ δ₀)
    {R₀ : ℝ} (hR₀ : 1 < R₀) (hR_can : C.canCircumradius ≤ R₀)
    (f : C.P_can.Vertex → ℝ) :
    (1 / 2 : ℝ) *
        (∑ u : C.P_can.Vertex, ∑ v ∈ C.P_can.oneSkeleton.neighborFinset u, (f u - f v) ^ 2) =
      2 * (C.P_can.oneSkeleton.edgeFinset.card : ℝ) *
        graphDirichletForm C.P_can (conductanceRW C.P_can) f ∧
    canonicalConformalPoincareConst δ₀ R₀ * discreteVar C.P_can C.canConformalWeight f ≤
      (1 / 2 : ℝ) *
        ∑ u : C.P_can.Vertex, ∑ v ∈ C.P_can.oneSkeleton.neighborFinset u, (f u - f v) ^ 2 := by
  have hE_pos_nat : 0 < C.P_can.oneSkeleton.edgeFinset.card :=
    oneSkeleton_edgeFinset_card_pos C.P_can (by decide)
  have h2E_pos : 0 < 2 * (C.P_can.oneSkeleton.edgeFinset.card : ℝ) := by
    have : (0 : ℝ) < (C.P_can.oneSkeleton.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hE_pos_nat
    linarith
  have hrw_eq :
      (1 / 2 : ℝ) *
          (∑ u : C.P_can.Vertex, ∑ v ∈ C.P_can.oneSkeleton.neighborFinset u, (f u - f v) ^ 2) =
        2 * (C.P_can.oneSkeleton.edgeFinset.card : ℝ) *
          graphDirichletForm C.P_can (conductanceRW C.P_can) f := by
    unfold graphDirichletForm conductanceRW
    have hinner : ∀ u : C.P_can.Vertex,
        (∑ v ∈ C.P_can.oneSkeleton.neighborFinset u,
          (if C.P_can.oneSkeleton.Adj u v then
            1 / (2 * (C.P_can.oneSkeleton.edgeFinset.card : ℝ)) else 0) * (f u - f v) ^ 2) =
        (1 / (2 * (C.P_can.oneSkeleton.edgeFinset.card : ℝ))) *
          ∑ v ∈ C.P_can.oneSkeleton.neighborFinset u, (f u - f v) ^ 2 := by
      intro u
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hadj : C.P_can.oneSkeleton.Adj u v :=
        (C.P_can.oneSkeleton.mem_neighborFinset u v).mp hv
      simp only [hadj, ↓reduceIte]
    simp_rw [hinner, ← Finset.mul_sum]
    field_simp [h2E_pos.ne']
  refine ⟨hrw_eq, ?_⟩
  obtain ⟨T⟩ := exists_pullingTriangulation C.P_can (by decide)
  have hring := thm_spherical_ring_lemma C hseg hSimp hδ₀ hdeg hR₀ hR_can
  have hring_ratio := hring.2.1
  have hring_cond := hring.2.2.2 T
  have hS2_lb : 12 / (3 + 2 * (δ₀ : ℝ)) ≤ ∑ w : C.P_can.Vertex, C.canTangentLen w ^ 2 :=
    (lem_dual_facet_caps_disjoint C hseg).2.2.2.2.2.2 hSimp hδ₀ hdeg
  set κ := sphericalRingConst δ₀ R₀
  have hκ_gt1 : 1 < κ := one_lt_sphericalRingConst hδ₀ hR₀
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ_gt1
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR₀
  set A_can := (boundaryArea C.P_can).toReal
  have hA_pos : 0 < A_can := T.boundaryArea_toReal_pos
  set S_2 := ∑ w : C.P_can.Vertex, C.canTangentLen w ^ 2
  have hS2_pos : 0 < S_2 := C.sum_canTangentLen_sq_pos
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  -- Step 1: Lower bound `T.baryWeight v ≥ (√3 * C.r_mid^2 * S_2 / (κ^(3/2) * A_can)) * μ_conf v`:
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
  have hbary_lb : ∀ v : C.P_can.Vertex,
      (Real.sqrt 3 * C.r_mid ^ 2 * S_2 / (κ ^ (3 / 2 : ℝ) * A_can)) *
        C.canConformalWeight v ≤ T.baryWeight v := by
    intro v
    set S_v := Finset.univ.filter (fun c : T.Cell ↦ ∃ i : Fin 3, T.cellVertex c i = v)
    have hbw_eq : T.baryWeight v =
        (1 / (3 * A_can)) * ∑ c ∈ S_v, simplexVolume (T.simplex c) := by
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
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun hj ↦ T.cellVertex_injective c (hj.trans hi₀.symm), fun hj ↦ hj ▸ hi₀⟩
        rw [hsing, Finset.sum_singleton]
      · simp only [hex, ↓reduceIte]
        have hemp : Finset.univ.filter (fun i : Fin 3 ↦ T.cellVertex c i = v) = ∅ := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          exact fun hj ↦ hex ⟨j, hj⟩
        rw [hemp, Finset.sum_empty]
    have hcell_lb : ∀ c ∈ S_v,
        Real.sqrt 3 * C.r_mid ^ 2 * C.canTangentLen v ^ 2 / κ ^ (3 / 2 : ℝ) ≤
          simplexVolume (T.simplex c) := by
      intro c hc
      obtain ⟨i₀, hi₀⟩ := (Finset.mem_filter.mp hc).2
      rw [canonical_cell_simplexVolume_eq C hseg hSimp T c]
      set t₀ := C.canTangentLen (T.cellVertex c 0)
      set t₁ := C.canTangentLen (T.cellVertex c 1)
      set t₂ := C.canTangentLen (T.cellVertex c 2)
      set t_v := C.canTangentLen v
      have htv_pos : 0 < t_v := C.canTangentLen_pos v
      have htr_ge : ∀ r : Fin 3, t_v / κ ≤ C.canTangentLen (T.cellVertex c r) := by
        intro r
        by_cases hr : r = i₀
        · subst hr
          rw [hi₀, div_le_iff₀ hκ_pos]
          nlinarith [hκ_gt1]
        · have hadj : C.P_can.oneSkeleton.Adj v (T.cellVertex c r) := by
            rw [← hi₀]
            exact hSimp.adj_of_mem_facet (T.cellVertex_mem_facet c i₀)
              (T.cellVertex_mem_facet c r) ((T.cellVertex_injective c).ne (Ne.symm hr))
          have hub := hring_ratio hadj
          rw [div_le_iff₀ hκ_pos]
          have hm := (div_le_iff₀ (C.canTangentLen_pos (T.cellVertex c r))).mp hub
          linarith
      have hprod_ge : 3 * (t_v ^ 4 / κ ^ 3) ≤ (t₀ + t₁ + t₂) * t₀ * t₁ * t₂ := by
        have h0 := htr_ge 0
        have h1 := htr_ge 1
        have h2 := htr_ge 2
        have htv_div_nn : 0 ≤ t_v / κ := div_nonneg htv_pos.le hκ_pos.le
        have hsum_ge : 3 * (t_v / κ) ≤ t₀ + t₁ + t₂ := by linarith
        have h3prod : (t_v / κ) * (t_v / κ) * t_v ≤ t₀ * t₁ * t₂ := by
          fin_cases i₀
          · have hv0 : t₀ = t_v := congrArg C.canTangentLen hi₀
            rw [hv0]
            have hm12 : (t_v / κ) * (t_v / κ) ≤ t₁ * t₂ :=
              mul_le_mul h1 h2 htv_div_nn (C.canTangentLen_pos _).le
            linarith [mul_le_mul_of_nonneg_right hm12 htv_pos.le]
          · have hv1 : t₁ = t_v := congrArg C.canTangentLen hi₀
            rw [hv1]
            have hm02 : (t_v / κ) * (t_v / κ) ≤ t₀ * t₂ :=
              mul_le_mul h0 h2 htv_div_nn (C.canTangentLen_pos _).le
            linarith [mul_le_mul_of_nonneg_right hm02 htv_pos.le]
          · have hv2 : t₂ = t_v := congrArg C.canTangentLen hi₀
            rw [hv2]
            have hm01 : (t_v / κ) * (t_v / κ) ≤ t₀ * t₁ :=
              mul_le_mul h0 h1 htv_div_nn (C.canTangentLen_pos _).le
            exact mul_le_mul_of_nonneg_right hm01 htv_pos.le
        calc 3 * (t_v ^ 4 / κ ^ 3)
            = (3 * (t_v / κ)) * ((t_v / κ) * (t_v / κ) * t_v) := by
              field_simp [hκ_pos.ne']
          _ ≤ (t₀ + t₁ + t₂) * (t₀ * t₁ * t₂) :=
              mul_le_mul hsum_ge h3prod
                (mul_nonneg (mul_nonneg htv_div_nn htv_div_nn) htv_pos.le)
                (add_nonneg
                  (add_nonneg (C.canTangentLen_pos _).le (C.canTangentLen_pos _).le)
                  (C.canTangentLen_pos _).le)
          _ = (t₀ + t₁ + t₂) * t₀ * t₁ * t₂ := by ring
      have hκ3_eq : (κ ^ (3 / 2 : ℝ)) ^ 2 = κ ^ 3 := by
        rw [← Real.rpow_natCast (κ ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hκ_pos.le]
        norm_num
      have hsqrt_ge : Real.sqrt 3 * t_v ^ 2 / κ ^ (3 / 2 : ℝ) ≤
          Real.sqrt ((t₀ + t₁ + t₂) * t₀ * t₁ * t₂) := by
        have hrpow_pos : 0 < κ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hκ_pos _
        rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 3 * t_v ^ 2 / κ ^ (3 / 2 : ℝ))]
        refine Real.sqrt_le_sqrt ?_
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hκ3_eq]
        convert hprod_ge using 1
        ring
      calc Real.sqrt 3 * C.r_mid ^ 2 * t_v ^ 2 / κ ^ (3 / 2 : ℝ)
          = C.r_mid ^ 2 * (Real.sqrt 3 * t_v ^ 2 / κ ^ (3 / 2 : ℝ)) := by ring
        _ ≤ C.r_mid ^ 2 * Real.sqrt ((t₀ + t₁ + t₂) * t₀ * t₁ * t₂) :=
            mul_le_mul_of_nonneg_left hsqrt_ge (sq_nonneg _)
    have hSv_lo : (3 : ℝ) ≤ (S_v.card : ℝ) := by
      rw [hcell_inc_card v]
      exact_mod_cast SimpleGraph.IsThreeConnected.three_le_degree C.oneSkeleton_isThreeConnected v
    rw [hbw_eq]
    have hrpow_pos : 0 < κ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hκ_pos _
    calc (Real.sqrt 3 * C.r_mid ^ 2 * S_2 / (κ ^ (3 / 2 : ℝ) * A_can)) * C.canConformalWeight v
        = (1 / (3 * A_can)) *
            (3 * (Real.sqrt 3 * C.r_mid ^ 2 * C.canTangentLen v ^ 2 / κ ^ (3 / 2 : ℝ))) := by
          change (Real.sqrt 3 * C.r_mid ^ 2 * S_2 / (κ ^ (3 / 2 : ℝ) * A_can)) *
              (C.canTangentLen v ^ 2 / S_2) =
            (1 / (3 * A_can)) *
              (3 * (Real.sqrt 3 * C.r_mid ^ 2 * C.canTangentLen v ^ 2 / κ ^ (3 / 2 : ℝ)))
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
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c hc ↦ hcell_lb c hc) (by positivity)
  -- Step 2: Variance comparison `discreteVar μ_conf f ≤ ... * discreteVar T.baryWeight f`:
  set α_m := Real.sqrt 3 * C.r_mid ^ 2 * S_2 / (κ ^ (3 / 2 : ℝ) * A_can)
  have hrm_pos : 0 < C.r_mid := C.r_mid_pos
  have hαm_pos : 0 < α_m := by
    dsimp [α_m]
    exact div_pos (by positivity) (mul_pos (Real.rpow_pos_of_pos hκ_pos _) hA_pos)
  have hvar_cmp : α_m * discreteVar C.P_can C.canConformalWeight f ≤
      discreteVar C.P_can T.baryWeight f := by
    set μ_b := discreteMean C.P_can T.baryWeight f
    set μ_c := discreteMean C.P_can C.canConformalWeight f
    have hvar_min : discreteVar C.P_can C.canConformalWeight f ≤
        ∑ v : C.P_can.Vertex, C.canConformalWeight v * (f v - μ_b) ^ 2 := by
      have hid : (∑ v : C.P_can.Vertex, C.canConformalWeight v * (f v - μ_b) ^ 2) -
          discreteVar C.P_can C.canConformalWeight f = (μ_c - μ_b) ^ 2 := by
        change (∑ v : C.P_can.Vertex, C.canConformalWeight v * (f v - μ_b) ^ 2) -
            (∑ v : C.P_can.Vertex, (f v - μ_c) ^ 2 * C.canConformalWeight v) =
          (μ_c - μ_b) ^ 2
        have h1 : ∀ v : C.P_can.Vertex,
            C.canConformalWeight v * (f v - μ_b) ^ 2 -
              (f v - μ_c) ^ 2 * C.canConformalWeight v =
            2 * (μ_c - μ_b) * (f v * C.canConformalWeight v) +
              (μ_b ^ 2 - μ_c ^ 2) * C.canConformalWeight v := fun _ ↦ by ring
        rw [← Finset.sum_sub_distrib]
        simp_rw [h1]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          C.sum_canConformalWeight_eq_one]
        change 2 * (μ_c - μ_b) * discreteMean C.P_can C.canConformalWeight f +
          (μ_b ^ 2 - μ_c ^ 2) * 1 = (μ_c - μ_b) ^ 2
        dsimp [μ_c]
        ring
      nlinarith [sq_nonneg (μ_c - μ_b)]
    calc α_m * discreteVar C.P_can C.canConformalWeight f
        ≤ α_m * ∑ v : C.P_can.Vertex, C.canConformalWeight v * (f v - μ_b) ^ 2 :=
          mul_le_mul_of_nonneg_left hvar_min hαm_pos.le
      _ = ∑ v : C.P_can.Vertex, (α_m * C.canConformalWeight v) * (f v - μ_b) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ v : C.P_can.Vertex, T.baryWeight v * (f v - μ_b) ^ 2 :=
          Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (hbary_lb v) (sq_nonneg _)
      _ = discreteVar C.P_can T.baryWeight f := by
          unfold discreteVar; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  -- Step 3: Poincaré on `(routedConductance, baryWeight)` + conductance upper bound:
  have hD_pos : 0 < boundaryDiam C.P_can := boundaryDiam_pos C.P_can (by decide)
  have hD_ub : boundaryDiam C.P_can ≤ Real.pi * (C.r_mid * R₀) := by
    have h1 := lem_cauchy_planar_slice_diam (by decide) C.P_can C.c
      (mul_pos C.r_mid_pos C.canCircumradius_pos) C.carrier_subset_closedBall_canCircumradius
    exact h1.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hR_can C.r_mid_pos.le) Real.pi_pos.le)
  have hgap_routed : 1 / (4 * C.r_mid ^ 2 * R₀ ^ 2) ≤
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
  have hpoinc_routed :
      (1 / (4 * C.r_mid ^ 2 * R₀ ^ 2)) * discreteVar C.P_can T.baryWeight f ≤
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
  have hdir_ub :
      graphDirichletForm C.P_can (routedConductance C.P_can T) f ≤
        (2 * κ ^ 2 / (Real.sqrt 3 * A_can)) *
          ((1 / 2 : ℝ) *
            ∑ u : C.P_can.Vertex, ∑ v ∈ C.P_can.oneSkeleton.neighborFinset u, (f u - f v) ^ 2) := by
    unfold graphDirichletForm
    rw [← mul_assoc, mul_comm (2 * κ ^ 2 / (Real.sqrt 3 * A_can)) (1 / 2 : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hadj : C.P_can.oneSkeleton.Adj u v :=
      (C.P_can.oneSkeleton.mem_neighborFinset u v).mp hv
    have hub := (hring_cond hadj).2.1
    rw [le_div_iff₀ (mul_pos hsq3_pos hA_pos)]
    have hmul := mul_le_mul_of_nonneg_left hub hsq3_pos.le
    have hrhs : Real.sqrt 3 * (2 / Real.sqrt 3 * κ ^ 2) = 2 * κ ^ 2 := by
      field_simp [hsq3_pos.ne']
    linarith
  -- Step 4: Combine and cancel `A_can` and `C.r_mid^2`:
  have hκ72 : κ ^ (3 / 2 : ℝ) * κ ^ 2 = κ ^ (7 / 2 : ℝ) := by
    rw [← Real.rpow_natCast κ 2, ← Real.rpow_add hκ_pos]
    norm_num
  have hsq3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  set E_unw := (1 / 2 : ℝ) *
    ∑ u : C.P_can.Vertex, ∑ v ∈ C.P_can.oneSkeleton.neighborFinset u, (f u - f v) ^ 2
  have hchain :
      (1 / (4 * C.r_mid ^ 2 * R₀ ^ 2)) * (α_m * discreteVar C.P_can C.canConformalWeight f) ≤
      (2 * κ ^ 2 / (Real.sqrt 3 * A_can)) * E_unw :=
    (mul_le_mul_of_nonneg_left hvar_cmp (by positivity)).trans (hpoinc_routed.trans hdir_ub)
  have hc_pos : 0 < 2 * κ ^ 2 / (Real.sqrt 3 * A_can) := by positivity
  have hdiv_le : ((1 / (4 * C.r_mid ^ 2 * R₀ ^ 2)) * α_m) / (2 * κ ^ 2 / (Real.sqrt 3 * A_can)) *
      discreteVar C.P_can C.canConformalWeight f ≤ E_unw := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc_pos]
    linarith
  have hcoef_ge : canonicalConformalPoincareConst δ₀ R₀ ≤
      ((1 / (4 * C.r_mid ^ 2 * R₀ ^ 2)) * α_m) / (2 * κ ^ 2 / (Real.sqrt 3 * A_can)) := by
    have hsimp : ((1 / (4 * C.r_mid ^ 2 * R₀ ^ 2)) * α_m) / (2 * κ ^ 2 / (Real.sqrt 3 * A_can)) =
        (3 * S_2) / (8 * R₀ ^ 2 * κ ^ (7 / 2 : ℝ)) := by
      dsimp [α_m]
      have hrp1 : 0 < κ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hκ_pos _
      have hrp2 : 0 < κ ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos hκ_pos _
      rw [div_eq_div_iff (by positivity) (by positivity)]
      calc 1 / (4 * C.r_mid ^ 2 * R₀ ^ 2) *
              (Real.sqrt 3 * C.r_mid ^ 2 * S_2 / (κ ^ (3 / 2 : ℝ) * A_can)) *
              (8 * R₀ ^ 2 * κ ^ (7 / 2 : ℝ))
          = (1 / (4 * C.r_mid ^ 2 * R₀ ^ 2) *
              (Real.sqrt 3 * C.r_mid ^ 2 * S_2 / (κ ^ (3 / 2 : ℝ) * A_can)) *
              (8 * R₀ ^ 2 * (κ ^ (3 / 2 : ℝ) * κ ^ 2))) := by rw [hκ72]
        _ = 2 * Real.sqrt 3 * S_2 * κ ^ 2 / A_can := by
            field_simp [C.r_mid_pos.ne', hR₀_pos.ne', hrp1.ne', hA_pos.ne']
            ring
        _ = 3 * S_2 * (2 * κ ^ 2 / (Real.sqrt 3 * A_can)) := by
            field_simp [hsq3_pos.ne', hA_pos.ne']
            nlinarith [hsq3_sq]
    rw [hsimp]
    unfold canonicalConformalPoincareConst
    have hrp2 : 0 < κ ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos hκ_pos _
    have hd_pos : 0 < 3 + 2 * (δ₀ : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul_S2 := (div_le_iff₀ hd_pos).mp hS2_lb
    have hpos_f : 0 < R₀ ^ 2 * κ ^ (7 / 2 : ℝ) := by positivity
    nlinarith
  have hvar_c_nn : 0 ≤ discreteVar C.P_can C.canConformalWeight f :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (sq_nonneg _) (C.canConformalWeight_pos v).le
  exact (mul_le_mul_of_nonneg_right hcoef_ge hvar_c_nn).trans hdiv_le

-- tier: T2
/-- **Stereographic Disk-Flower Degree Bound (`AlexandrovSpectralPolytopes-V7-2026.tex` L1357,
L1412–1415)**:
for EVERY canonical midsphere realization `C : CanonicalMidsphere3 P` with `HasEdgeSegmentTangency`
(without any simpliciality assumption!), every vertex `v` and maximum degree `δ_max` satisfy
$$\deg_G(v) \le \delta_{\max}(G) < \frac{\pi}{\arcsin\bigl((1 + \tau(G))^{-1}\bigr)}
  < \pi\bigl(1 + \tau(G)\bigr).$$ -/
theorem canonical_degree_lt_of_packingDistortion {P : ConvexPolytope 3}
    (C : CanonicalMidsphere3 P) (hseg : C.HasEdgeSegmentTangency) :
    let τ := C.canPackingDistortion
    0 < Real.arcsin ((1 + τ)⁻¹) ∧
    (∀ v : C.P_can.Vertex,
      (C.P_can.oneSkeleton.degree v : ℝ) < Real.pi / Real.arcsin ((1 + τ)⁻¹)) ∧
    (C.P_can.oneSkeleton.maxDegree : ℝ) < Real.pi / Real.arcsin ((1 + τ)⁻¹) ∧
    (P.oneSkeleton.maxDegree : ℝ) < Real.pi / Real.arcsin ((1 + τ)⁻¹) ∧
    Real.pi / Real.arcsin ((1 + τ)⁻¹) < Real.pi * (1 + τ) := by
  dsimp only
  set τ := C.canPackingDistortion
  have hτ_ge1 : 1 ≤ τ := C.one_le_canPackingDistortion
  have h1τ_pos : 0 < 1 + τ := by linarith
  have hinv_pos : 0 < (1 + τ)⁻¹ := inv_pos.mpr h1τ_pos
  have hinv_le_half : (1 + τ)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hinv_lt1 : (1 + τ)⁻¹ < 1 := by linarith
  have harc_pos : 0 < Real.arcsin ((1 + τ)⁻¹) := Real.arcsin_pos.mpr hinv_pos
  have harc_lt_pi2 : Real.arcsin ((1 + τ)⁻¹) < Real.pi / 2 :=
    (Real.arcsin_lt_pi_div_two).mpr hinv_lt1
  have hupper_lt : Real.pi / Real.arcsin ((1 + τ)⁻¹) < Real.pi * (1 + τ) := by
    have hsin_lt : (1 + τ)⁻¹ < Real.arcsin ((1 + τ)⁻¹) := by
      have h := Real.sin_lt harc_pos
      rwa [Real.sin_arcsin (by linarith) hinv_lt1.le] at h
    calc Real.pi / Real.arcsin ((1 + τ)⁻¹)
        < Real.pi / (1 + τ)⁻¹ := div_lt_div_of_pos_left Real.pi_pos hinv_pos hsin_lt
      _ = Real.pi * (1 + τ) := div_inv_eq_mul Real.pi (1 + τ)
  -- Per-vertex stereographic / Soddy angle-gap bound around `v`:
  have hdeg_v : ∀ v : C.P_can.Vertex,
      (C.P_can.oneSkeleton.degree v : ℝ) < Real.pi / Real.arcsin ((1 + τ)⁻¹) := by
    intro v
    set N_v := C.P_can.oneSkeleton.neighborFinset v
    have hk_ge3 : 3 ≤ N_v.card := by
      rw [C.P_can.oneSkeleton.card_neighborFinset_eq_degree]
      exact SimpleGraph.IsThreeConnected.three_le_degree C.oneSkeleton_isThreeConnected v
    obtain ⟨hadj_ang, hne_ang⟩ := C.canCapAngle_angle_relations hseg
    have hnv_pos : 0 < ‖v.1 - C.c‖ := by
      rw [← dist_eq_norm]; exact C.r_mid_pos.trans (C.r_mid_lt_dist_vertex_center v)
    set v_hat : Euc 3 := ‖v.1 - C.c‖⁻¹ • (v.1 - C.c)
    have hvh_n : ‖v_hat‖ = 1 := by
      dsimp [v_hat]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv_pos),
        inv_mul_cancel₀ hnv_pos.ne']
    let u_dir : ↥N_v → Euc 3 := fun w ↦ unitLinkDir C.P_can C.c v w.1
    -- Unit norm, orthogonality to `v_hat`, and polar decomposition for every `w : ↥N_v`:
    have hw_polar : ∀ w : ↥N_v,
        ‖u_dir w‖ = 1 ∧ ⟪v_hat, u_dir w⟫ = 0 ∧
        ‖w.1.1 - C.c‖⁻¹ • (w.1.1 - C.c) =
          Real.cos (C.canCapAngle v + C.canCapAngle w.1) • v_hat +
            Real.sin (C.canCapAngle v + C.canCapAngle w.1) • u_dir w := by
      intro w
      set A_w := C.canCapAngle v + C.canCapAngle w.1
      have hadjw : C.P_can.oneSkeleton.Adj v w.1 :=
        (C.P_can.oneSkeleton.mem_neighborFinset v w.1).mp w.2
      have hang_vw : InnerProductGeometry.angle (v.1 - C.c) (w.1.1 - C.c) = A_w := hadj_ang hadjw
      have hnw_pos : 0 < ‖w.1.1 - C.c‖ := by
        rw [← dist_eq_norm]; exact C.r_mid_pos.trans (C.r_mid_lt_dist_vertex_center w.1)
      have hwh_n : ‖‖w.1.1 - C.c‖⁻¹ • (w.1.1 - C.c)‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnw_pos),
          inv_mul_cancel₀ hnw_pos.ne']
      have hin_vw : ⟪v_hat, ‖w.1.1 - C.c‖⁻¹ • (w.1.1 - C.c)⟫ = Real.cos A_w := by
        have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (v.1 - C.c) (w.1.1 - C.c)
        rw [hang_vw] at h
        dsimp [v_hat]
        rw [real_inner_smul_left, inner_smul_right, ← h]
        field_simp [hnv_pos.ne', hnw_pos.ne']
      set p_w := (w.1.1 - C.c) - ⟪v_hat, w.1.1 - C.c⟫ • v_hat
      have hpw_eq : ‖w.1.1 - C.c‖⁻¹ • p_w =
          (‖w.1.1 - C.c‖⁻¹ • (w.1.1 - C.c)) - Real.cos A_w • v_hat := by
        dsimp [p_w]; rw [smul_sub, smul_smul, ← hin_vw, inner_smul_right]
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
      have hud_def : u_dir w = ‖p_w‖⁻¹ • p_w := rfl
      have hud_n : ‖u_dir w‖ = 1 := by
        rw [hud_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpw_pos),
          inv_mul_cancel₀ hpw_pos.ne']
      have hud_orth : ⟪v_hat, u_dir w⟫ = 0 := by
        have hv1 : ⟪v_hat, v_hat⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hvh_n, one_pow]
        have hp_orth : ⟪v_hat, p_w⟫ = 0 := by
          dsimp only [p_w]
          rw [inner_sub_right, real_inner_smul_right, hv1, mul_one, sub_self]
        rw [hud_def, real_inner_smul_right, hp_orth, mul_zero]
      have hudir_eq : Real.sin A_w • u_dir w = ‖w.1.1 - C.c‖⁻¹ • p_w := by
        rw [hud_def, ← hnorm_pw, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnw_pos),
          smul_smul, mul_assoc, mul_inv_cancel₀ hpw_pos.ne', mul_one]
      refine ⟨hud_n, hud_orth, ?_⟩
      rw [hudir_eq, hpw_eq]
      abel
    -- Pairwise strict inner-product upper bound `⟪u_dir w₁, u_dir w₂⟫ < 1 - 2 * (1 + τ)⁻¹ ^ 2`:
    have hpair_inner_lt : ∀ w₁ w₂ : ↥N_v, w₁ ≠ w₂ →
        ⟪u_dir w₁, u_dir w₂⟫ < 1 - 2 * ((1 + τ)⁻¹) ^ 2 := by
      intro w₁ w₂ hw_ne
      have hw12_ne : w₁.1 ≠ w₂.1 := fun h ↦ hw_ne (Subtype.ext h)
      set A₁ := C.canCapAngle v + C.canCapAngle w₁.1
      set A₂ := C.canCapAngle v + C.canCapAngle w₂.1
      have hnw1_pos : 0 < ‖w₁.1.1 - C.c‖ := by
        rw [← dist_eq_norm]; exact C.r_mid_pos.trans (C.r_mid_lt_dist_vertex_center w₁.1)
      have hnw2_pos : 0 < ‖w₂.1.1 - C.c‖ := by
        rw [← dist_eq_norm]; exact C.r_mid_pos.trans (C.r_mid_lt_dist_vertex_center w₂.1)
      set w₁_hat : Euc 3 := ‖w₁.1.1 - C.c‖⁻¹ • (w₁.1.1 - C.c)
      set w₂_hat : Euc 3 := ‖w₂.1.1 - C.c‖⁻¹ • (w₂.1.1 - C.c)
      have hin_w12 : ⟪w₁_hat, w₂_hat⟫ =
          Real.cos A₁ * Real.cos A₂ + Real.sin A₁ * Real.sin A₂ * ⟪u_dir w₁, u_dir w₂⟫ := by
        obtain ⟨vh, hvh_eq⟩ : ∃ q : Euc 3, q = v_hat := ⟨v_hat, rfl⟩
        have hvh1 : ⟪vh, vh⟫ = 1 := by rw [hvh_eq, real_inner_self_eq_norm_sq, hvh_n, one_pow]
        have hv_u2 : ⟪vh, u_dir w₂⟫ = 0 := hvh_eq ▸ (hw_polar w₂).2.1
        have hu1_v : ⟪u_dir w₁, vh⟫ = 0 := hvh_eq ▸ (real_inner_comm _ _).trans (hw_polar w₁).2.1
        have hp1 : w₁_hat = Real.cos A₁ • vh + Real.sin A₁ • u_dir w₁ :=
          hvh_eq ▸ (hw_polar w₁).2.2
        have hp2 : w₂_hat = Real.cos A₂ • vh + Real.sin A₂ • u_dir w₂ :=
          hvh_eq ▸ (hw_polar w₂).2.2
        rw [hp1, hp2, inner_add_left, inner_add_right, inner_add_right,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_smul_right, hvh1, hv_u2, hu1_v]
        ring
      have hin_le_cos : ⟪w₁_hat, w₂_hat⟫ ≤
          Real.cos (C.canCapAngle w₁.1 + C.canCapAngle w₂.1) := by
        have hcos_ang : ⟪w₁_hat, w₂_hat⟫ =
            Real.cos (InnerProductGeometry.angle (w₁.1.1 - C.c) (w₂.1.1 - C.c)) := by
          have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (w₁.1.1 - C.c) (w₂.1.1 - C.c)
          dsimp [w₁_hat, w₂_hat]
          rw [real_inner_smul_left, inner_smul_right, ← h]
          field_simp [hnw1_pos.ne', hnw2_pos.ne']
        rw [hcos_ang]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨add_nonneg (C.canCapAngle_mem_Ioo w₁.1).1.le (C.canCapAngle_mem_Ioo w₂.1).1.le,
            by linarith [(C.canCapAngle_mem_Ioo w₁.1).2, (C.canCapAngle_mem_Ioo w₂.1).2]⟩
          ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
          (hne_ang hw12_ne)
      obtain ⟨hcv, hsv, _⟩ := C.cos_and_sin_canCapAngle v
      obtain ⟨hc1, hs1, _⟩ := C.cos_and_sin_canCapAngle w₁.1
      obtain ⟨hc2, hs2, _⟩ := C.cos_and_sin_canCapAngle w₂.1
      set tv := C.canTangentLen v
      set t1 := C.canTangentLen w₁.1
      set t2 := C.canTangentLen w₂.1
      set Rv := C.canVertexNormRatio v
      set R1 := C.canVertexNormRatio w₁.1
      set R2 := C.canVertexNormRatio w₂.1
      have hRv_gt1 : 1 < Rv := C.one_lt_canVertexNormRatio v
      have hRv_pos : 0 < Rv := zero_lt_one.trans hRv_gt1
      have hR1_pos : 0 < R1 := C.canVertexNormRatio_pos w₁.1
      have hR2_pos : 0 < R2 := C.canVertexNormRatio_pos w₂.1
      have htv_pos : 0 < tv := C.canTangentLen_pos v
      have ht1_pos : 0 < t1 := C.canTangentLen_pos w₁.1
      have ht2_pos : 0 < t2 := C.canTangentLen_pos w₂.1
      have hcosA1 : Real.cos A₁ = (1 - tv * t1) / (Rv * R1) := by
        dsimp [A₁]; rw [Real.cos_add, hcv, hsv, hc1, hs1]; field_simp [hRv_pos.ne', hR1_pos.ne']
      have hsinA1 : Real.sin A₁ = (tv + t1) / (Rv * R1) := by
        dsimp [A₁]; rw [Real.sin_add, hcv, hsv, hc1, hs1]
        field_simp [hRv_pos.ne', hR1_pos.ne']
      have hcosA2 : Real.cos A₂ = (1 - tv * t2) / (Rv * R2) := by
        dsimp [A₂]; rw [Real.cos_add, hcv, hsv, hc2, hs2]; field_simp [hRv_pos.ne', hR2_pos.ne']
      have hsinA2 : Real.sin A₂ = (tv + t2) / (Rv * R2) := by
        dsimp [A₂]; rw [Real.sin_add, hcv, hsv, hc2, hs2]
        field_simp [hRv_pos.ne', hR2_pos.ne']
      have hcos12 : Real.cos (C.canCapAngle w₁.1 + C.canCapAngle w₂.1) =
          (1 - t1 * t2) / (R1 * R2) := by
        rw [Real.cos_add, hc1, hs1, hc2, hs2]; field_simp [hR1_pos.ne', hR2_pos.ne']
      have hRv_sq : Rv ^ 2 = 1 + tv ^ 2 := by
        have h := C.sq_canTangentLen v; dsimp [Rv, tv]; linarith
      rw [hin_w12, hcosA1, hsinA1, hcosA2, hsinA2, hcos12] at hin_le_cos
      have hmul_ineq := mul_le_mul_of_nonneg_left hin_le_cos
        (by positivity : 0 ≤ Rv ^ 2 * R1 * R2)
      have hlhs_simp : Rv ^ 2 * R1 * R2 *
          ((1 - tv * t1) / (Rv * R1) * ((1 - tv * t2) / (Rv * R2)) +
            (tv + t1) / (Rv * R1) * ((tv + t2) / (Rv * R2)) * ⟪u_dir w₁, u_dir w₂⟫) =
          (1 - tv * t1) * (1 - tv * t2) + (tv + t1) * (tv + t2) * ⟪u_dir w₁, u_dir w₂⟫ := by
        field_simp [hRv_pos.ne', hR1_pos.ne', hR2_pos.ne']
      have hrhs_simp : Rv ^ 2 * R1 * R2 * ((1 - t1 * t2) / (R1 * R2)) =
          (1 + tv ^ 2) * (1 - t1 * t2) := by
        rw [← hRv_sq]; field_simp [hR1_pos.ne', hR2_pos.ne']
      rw [hlhs_simp, hrhs_simp] at hmul_ineq
      -- `(tv + t1)*(tv + t2)*(1 - ⟪u_dir w₁, u_dir w₂⟫) ≥ 2 * (1 + tv^2) * t1 * t2`:
      have hdiff_ge : 2 * Rv ^ 2 * t1 * t2 ≤
          (tv + t1) * (tv + t2) * (1 - ⟪u_dir w₁, u_dir w₂⟫) := by
        rw [hRv_sq]
        have hid_alg :
            (tv + t1) * (tv + t2) -
                ((1 + tv ^ 2) * (1 - t1 * t2) - (1 - tv * t1) * (1 - tv * t2)) =
              2 * (1 + tv ^ 2) * t1 * t2 := by ring
        linarith
      have ht1_ratio : (1 + τ)⁻¹ ≤ t1 / (tv + t1) := by
        rw [inv_eq_one_div, div_le_div_iff₀ h1τ_pos (by positivity)]
        have := C.canTangentLen_le_mul_canPackingDistortion v w₁.1
        linarith
      have ht2_ratio : (1 + τ)⁻¹ ≤ t2 / (tv + t2) := by
        rw [inv_eq_one_div, div_le_div_iff₀ h1τ_pos (by positivity)]
        have := C.canTangentLen_le_mul_canPackingDistortion v w₂.1
        linarith
      have hstrict : 2 * ((1 + τ)⁻¹) ^ 2 < 1 - ⟪u_dir w₁, u_dir w₂⟫ := by
        have hp_le : ((1 + τ)⁻¹) ^ 2 ≤ (t1 / (tv + t1)) * (t2 / (tv + t2)) := by
          rw [sq]
          exact mul_le_mul ht1_ratio ht2_ratio hinv_pos.le (by positivity)
        have hRv_sq_gt1 : 1 < Rv ^ 2 := by rw [hRv_sq]; linarith [sq_pos_of_pos htv_pos]
        have hlt_prod : 2 * ((t1 / (tv + t1)) * (t2 / (tv + t2))) <
            2 * Rv ^ 2 * t1 * t2 / ((tv + t1) * (tv + t2)) := by
          have hrew : 2 * ((t1 / (tv + t1)) * (t2 / (tv + t2))) =
              (2 * t1 * t2) / ((tv + t1) * (tv + t2)) := by
            field_simp [(by positivity : tv + t1 ≠ 0), (by positivity : tv + t2 ≠ 0)]
          rw [hrew]
          refine div_lt_div_of_pos_right ?_ (by positivity)
          have hm : 2 * t1 * t2 < Rv ^ 2 * (2 * t1 * t2) :=
            lt_mul_of_one_lt_left (by positivity) hRv_sq_gt1
          linarith
        have hle_1m : 2 * Rv ^ 2 * t1 * t2 / ((tv + t1) * (tv + t2)) ≤
            1 - ⟪u_dir w₁, u_dir w₂⟫ :=
          (div_le_iff₀ (by positivity)).mpr (by linarith [hdiff_ge])
        linarith
      linarith
    -- Construct orthonormal basis `(e₁, e₂)` of `(ℝ ∙ v_hat)ᗮ` and assign angles in `(-π, π]`:
    set K_perp := (Submodule.span ℝ ({v_hat} : Set (Euc 3)))ᗮ
    have hfin_K : Module.finrank ℝ K_perp = 2 := by
      have hsum := Submodule.finrank_add_finrank_orthogonal
        (Submodule.span ℝ ({v_hat} : Set (Euc 3)))
      have hsp1 : Module.finrank ℝ (Submodule.span ℝ ({v_hat} : Set (Euc 3))) = 1 :=
        finrank_span_singleton (by intro h0; rw [h0, norm_zero] at hvh_n; norm_num at hvh_n)
      have heuc3 : Module.finrank ℝ (Euc 3) = 3 := finrank_euclideanSpace_fin
      dsimp only [K_perp]; omega
    -- Use `stdOrthonormalBasis` of `K_perp` of rank 2:
    let ob := stdOrthonormalBasis ℝ K_perp
    let f₁ : Euc 3 := (ob ⟨0, by omega⟩).1
    let f₂ : Euc 3 := (ob ⟨1, by omega⟩).1
    have hf₁_n : ‖f₁‖ = 1 := ob.norm_eq_one ⟨0, by omega⟩
    have hf₂_n : ‖f₂‖ = 1 := ob.norm_eq_one ⟨1, by omega⟩
    have hf₁₂_orth : ⟪f₁, f₂⟫ = 0 := by
      change ⟪ob ⟨0, by omega⟩, ob ⟨1, by omega⟩⟫ = 0
      exact ob.orthonormal.2 (fun h ↦ by have := congrArg Fin.val h; norm_num at this)
    have hud_mem_K : ∀ w : ↥N_v, u_dir w ∈ K_perp := fun w ↦
      Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
        ((real_inner_comm _ _).trans (hw_polar w).2.1)
    have hud_decomp : ∀ w : ↥N_v, u_dir w = ⟪f₁, u_dir w⟫ • f₁ + ⟪f₂, u_dir w⟫ • f₂ := by
      intro w
      let uw : K_perp := ⟨u_dir w, hud_mem_K w⟩
      have hrep := ob.sum_repr uw
      have hfin2 : (Finset.univ : Finset (Fin (Module.finrank ℝ K_perp))) =
          {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hi : i.1 < 2 := i.2.trans_eq hfin_K
        rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h0 | h1
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext h1)
      rw [hfin2, Finset.sum_pair
        (fun h ↦ by have := congrArg Fin.val h; norm_num at this)] at hrep
      have hval := congrArg Subtype.val hrep
      simpa [f₁, f₂, uw, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
        using hval.symm
    let zOf : ↥N_v → ℂ := fun w ↦ ⟨⟪f₁, u_dir w⟫, ⟪f₂, u_dir w⟫⟩
    have hz_norm : ∀ w : ↥N_v, ‖zOf w‖ = 1 := by
      intro w
      have h1 : ‖u_dir w‖ ^ 2 = 1 := by rw [(hw_polar w).1, one_pow]
      rw [hud_decomp w, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, hf₁_n, hf₂_n,
        real_inner_smul_left, inner_smul_right, hf₁₂_orth] at h1
      rw [Complex.norm_def, Complex.normSq_mk]
      have hsq : ⟪f₁, u_dir w⟫ * ⟪f₁, u_dir w⟫ + ⟪f₂, u_dir w⟫ * ⟪f₂, u_dir w⟫ = 1 := by linarith
      rw [hsq, Real.sqrt_one]
    have hz_ne0 : ∀ w : ↥N_v, zOf w ≠ 0 := fun w h0 ↦ by
      have := hz_norm w; rw [h0, norm_zero] at this; norm_num at this
    let θOf : ↥N_v → ℝ := fun w ↦ Complex.arg (zOf w)
    have hcos_θ : ∀ w : ↥N_v, Real.cos (θOf w) = ⟪f₁, u_dir w⟫ := fun w ↦ by
      have h := Complex.cos_arg (hz_ne0 w)
      rw [hz_norm w, div_one] at h
      exact h
    have hsin_θ : ∀ w : ↥N_v, Real.sin (θOf w) = ⟪f₂, u_dir w⟫ := fun w ↦ by
      have h := Complex.sin_arg (zOf w)
      rw [hz_norm w, div_one] at h
      exact h
    have hcos_diff : ∀ w₁ w₂ : ↥N_v,
        Real.cos (θOf w₂ - θOf w₁) = ⟪u_dir w₁, u_dir w₂⟫ := by
      intro w₁ w₂
      rw [Real.cos_sub, hcos_θ, hcos_θ, hsin_θ, hsin_θ]
      conv_rhs => rw [hud_decomp w₁, hud_decomp w₂]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, hf₁_n, hf₂_n, hf₁₂_orth,
        show ⟪f₂, f₁⟫ = 0 from (real_inner_comm f₁ f₂).trans hf₁₂_orth]
      ring
    have hθ_inj : Function.Injective θOf := by
      intro w₁ w₂ heq
      by_contra hne
      have hlt := hpair_inner_lt w₁ w₂ hne
      have hc1 : ⟪u_dir w₁, u_dir w₂⟫ = 1 := by
        rw [← hcos_diff, heq, sub_self, Real.cos_zero]
      nlinarith [sq_pos_of_pos hinv_pos]
    -- Sort the `k := N_v.card` angles `θ_0 < θ_1 < ... < θ_{k-1}` in `(-π, π]`:
    set k := N_v.card
    set S_θ : Finset ℝ := (Finset.univ : Finset ↥N_v).image θOf
    have hcard_Sθ : S_θ.card = k := by
      rw [Finset.card_image_of_injective _ hθ_inj, Finset.card_univ, Fintype.card_coe]
    let iso_θ : Fin k ≃o ↥S_θ := S_θ.orderIsoOfFin hcard_Sθ
    have hmem_orig : ∀ i : Fin k, ∃ w : ↥N_v, θOf w = (iso_θ i).1 := fun i ↦
      Finset.mem_image.mp (iso_θ i).2 |>.imp fun _ hw ↦ hw.2
    let wAt (i : Fin k) : ↥N_v := Classical.choose (hmem_orig i)
    have hwAt_spec : ∀ i : Fin k, θOf (wAt i) = (iso_θ i).1 :=
      fun i ↦ Classical.choose_spec (hmem_orig i)
    have hwAt_ne : ∀ i j : Fin k, i ≠ j → wAt i ≠ wAt j := fun i j hij heq ↦
      hij (iso_θ.injective (Subtype.ext ((hwAt_spec i).symm.trans (heq ▸ hwAt_spec j))))
    -- Helper: any gap `Δ ∈ (0, 2π)` with `cos Δ < 1 - 2 * (1 + τ)⁻¹ ^ 2` satisfies
    -- `2 * arcsin((1 + τ)⁻¹) < Δ`:
    have hgap_gt : ∀ Δ : ℝ, 0 < Δ → Δ < 2 * Real.pi →
        Real.cos Δ < 1 - 2 * ((1 + τ)⁻¹) ^ 2 → 2 * Real.arcsin ((1 + τ)⁻¹) < Δ := by
      intro Δ hΔ0 hΔ2pi hcos_lt
      by_cases hΔ_pi : Real.pi ≤ Δ
      · linarith
      · push Not at hΔ_pi
        have hsin_sq : ((1 + τ)⁻¹) ^ 2 < Real.sin (Δ / 2) ^ 2 := by
          have hdbl : Real.cos Δ = 1 - 2 * Real.sin (Δ / 2) ^ 2 := by
            have h1 := Real.cos_two_mul (Δ / 2)
            have h2 := Real.sin_sq_add_cos_sq (Δ / 2)
            rw [show 2 * (Δ / 2) = Δ by ring] at h1
            linarith
          linarith
        have hsin_pos : 0 ≤ Real.sin (Δ / 2) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        have hlt_sin : (1 + τ)⁻¹ < Real.sin (Δ / 2) :=
          (sq_lt_sq₀ hinv_pos.le hsin_pos).mp hsin_sq
        rw [← Real.sin_arcsin (by linarith) hinv_lt1.le] at hlt_sin
        have hlt_half : Real.arcsin ((1 + τ)⁻¹) < Δ / 2 :=
          Real.strictMonoOn_sin.lt_iff_lt
            ⟨by linarith [Real.pi_pos], harc_lt_pi2.le⟩
            ⟨by linarith [Real.pi_pos], by linarith⟩ |>.mp hlt_sin
        linarith
    let gap (i : Fin k) : ℝ :=
      if h : i.1 + 1 < k then
        (iso_θ ⟨i.1 + 1, h⟩).1 - (iso_θ i).1
      else
        (iso_θ ⟨0, by omega⟩).1 + 2 * Real.pi - (iso_θ i).1
    have hgap_each : ∀ i : Fin k, 2 * Real.arcsin ((1 + τ)⁻¹) < gap i := by
      intro i
      by_cases hi : i.1 + 1 < k
      · dsimp only [gap]
        rw [dite_eq_left_of_eq_true (eq_true hi)]
        set i' : Fin k := ⟨i.1 + 1, hi⟩
        have hilt : i < i' := Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)
        have hlt_θ : (iso_θ i).1 < (iso_θ i').1 := iso_θ.strictMono hilt
        have hIoc_i : (iso_θ i).1 ∈ Set.Ioc (-Real.pi) Real.pi :=
          (hwAt_spec i) ▸ Complex.arg_mem_Ioc (zOf (wAt i))
        have hIoc_i' : (iso_θ i').1 ∈ Set.Ioc (-Real.pi) Real.pi :=
          (hwAt_spec i') ▸ Complex.arg_mem_Ioc (zOf (wAt i'))
        refine hgap_gt _ (by linarith) (by linarith [hIoc_i.1, hIoc_i'.2]) ?_
        rw [← hwAt_spec i, ← hwAt_spec i', hcos_diff]
        exact hpair_inner_lt (wAt i) (wAt i') (hwAt_ne i i' hilt.ne)
      · dsimp only [gap]
        rw [dite_eq_right_of_eq_false (eq_false hi)]
        set i0 : Fin k := ⟨0, by omega⟩
        have hi_lt : i.1 < k := i.2
        have hi_eq : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        have hi0_lt : i0 < i := by rw [hi_eq]; exact Fin.mk_lt_mk.mpr (by omega)
        have hlt_θ : (iso_θ i0).1 < (iso_θ i).1 := iso_θ.strictMono hi0_lt
        have hIoc_0 : (iso_θ i0).1 ∈ Set.Ioc (-Real.pi) Real.pi :=
          (hwAt_spec i0) ▸ Complex.arg_mem_Ioc (zOf (wAt i0))
        have hIoc_i : (iso_θ i).1 ∈ Set.Ioc (-Real.pi) Real.pi :=
          (hwAt_spec i) ▸ Complex.arg_mem_Ioc (zOf (wAt i))
        refine hgap_gt _ (by linarith [hIoc_0.1, hIoc_i.2]) (by linarith) ?_
        have hcos_per : Real.cos ((iso_θ i0).1 + 2 * Real.pi - (iso_θ i).1) =
            Real.cos ((iso_θ i0).1 - (iso_θ i).1) := by
          rw [show (iso_θ i0).1 + 2 * Real.pi - (iso_θ i).1 =
            ((iso_θ i0).1 - (iso_θ i).1) + 2 * Real.pi by ring, Real.cos_add_two_pi]
        rw [hcos_per, ← hwAt_spec i0, ← hwAt_spec i, hcos_diff]
        exact hpair_inner_lt (wAt i) (wAt i0) (hwAt_ne i i0 hi0_lt.ne')
    -- Telescoping sum `∑ i : Fin k, gap i = 2 * Real.pi`:
    have hsum_gaps : ∑ i : Fin k, gap i = 2 * Real.pi := by
      let gVal (r : ℕ) : ℝ := if hr : r < k then (iso_θ ⟨r, hr⟩).1 else 0
      have htel_g : ∀ m : ℕ, (∑ j ∈ Finset.range m, (gVal (j + 1) - gVal j)) =
          gVal m - gVal 0 := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm => rw [Finset.sum_range_succ, ihm]; ring
      let gNat (j : ℕ) : ℝ := if hj : j < k then gap ⟨j, hj⟩ else 0
      have h1 : ∑ i : Fin k, gap i = ∑ i : Fin k, gNat i.1 :=
        Finset.sum_congr rfl fun i _ ↦ by simp only [gNat, i.2, ↓reduceDIte]
      have hsplit : ∑ i : Fin k, gap i =
          (∑ j ∈ Finset.range (k - 1), gNat j) + gNat (k - 1) := by
        rw [h1, Fin.sum_univ_eq_sum_range gNat k]
        have hk_succ : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk_succ]
        exact Finset.sum_range_succ gNat (k - 1)
      rw [hsplit]
      have hhead : (∑ j ∈ Finset.range (k - 1), gNat j) = gVal (k - 1) - gVal 0 := by
        rw [← htel_g (k - 1)]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 : j + 1 < k := by have := Finset.mem_range.mp hj; omega
        have hjk : j < k := by omega
        simp only [gNat, gVal, hjk, hj1, ↓reduceDIte]
        change gap ⟨j, hjk⟩ = (iso_θ ⟨j + 1, hj1⟩).1 - (iso_θ ⟨j, hjk⟩).1
        dsimp only [gap]
        rw [dite_eq_left_of_eq_true (eq_true hj1)]
      have htail : gNat (k - 1) = gVal 0 + 2 * Real.pi - gVal (k - 1) := by
        have hk1 : k - 1 < k := by omega
        have hnot : ¬ ((k - 1) + 1 < k) := by omega
        simp only [gNat, gVal, hk1, (by omega : 0 < k), ↓reduceDIte]
        dsimp only [gap]
        rw [dite_eq_right_of_eq_false (eq_false hnot)]
      rw [hhead, htail]
      ring
    have hsum_lt : (k : ℝ) * (2 * Real.arcsin ((1 + τ)⁻¹)) < 2 * Real.pi := by
      have hk_ne : (Finset.univ : Finset (Fin k)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
      have hlt := Finset.sum_lt_sum_of_nonempty hk_ne fun i _ ↦ hgap_each i
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_gaps] at hlt
      exact hlt
    have hk_deg : (k : ℝ) = (C.P_can.oneSkeleton.degree v : ℝ) := by
      dsimp only [k, N_v]; rw [C.P_can.oneSkeleton.card_neighborFinset_eq_degree]
    rw [← hk_deg, lt_div_iff₀ harc_pos]
    linarith
  -- Deduce `maxDegree < π / arcsin((1 + τ)⁻¹)` on both `C.P_can` and `P`:
  have hmax_can : (C.P_can.oneSkeleton.maxDegree : ℝ) < Real.pi / Real.arcsin ((1 + τ)⁻¹) := by
    have := C.P_can.vertex_nonempty (by decide)
    obtain ⟨v_m, hv_m⟩ := C.P_can.oneSkeleton.exists_maximal_degree_vertex
    have hm_r : (C.P_can.oneSkeleton.maxDegree : ℝ) = (C.P_can.oneSkeleton.degree v_m : ℝ) := by
      exact_mod_cast hv_m
    rw [hm_r]
    exact hdeg_v v_m
  have hmax_P : (P.oneSkeleton.maxDegree : ℝ) < Real.pi / Real.arcsin ((1 + τ)⁻¹) := by
    have hm_eq := (spectralGapRW_le_two_and_iso C.P_can (by decide)).2 P (by decide) C.iso
    rwa [← hm_eq.2.1]
  exact ⟨harc_pos, hdeg_v, hmax_can, hmax_P, hupper_lt⟩

-- tier: T2
/-- Exact `unitSphereProbMeasure 3` evaluation on open and closed halfspace caps on
`RoundSphere 2 0 1`. -/
private theorem v7_unitSphereProbMeasure_halfspace_caps {n : Euc 3} (hn : ‖n‖ = 1)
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
      rw [sub_zero, sub_zero, InnerProductGeometry.angle_comm]; rfl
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

-- tier: T2
/-- **Vertex-Cap $t_{\min}^2$ and Circumradius $R_{\mathrm{can}}^2$ Bounds
(`AlexandrovSpectralPolytopes-V7-2026.tex` L1358–1359, L1416)**:
for EVERY canonical midsphere realization `C : CanonicalMidsphere3 P` with `HasEdgeSegmentTangency`:
$$t_{\min}(G)^2 \le \frac{4(N_V - 1)}{(N_V - 2)^2} \le \frac{12}{N_V},
  \qquad R_{\mathrm{can}}(G)^2 = 1 + t_{\max}(G)^2 \le 1 + \frac{12\,\tau(G)^2}{N_V}.$$ -/
theorem canonical_tmin_and_circumradius_bounds {P : ConvexPolytope 3}
    (C : CanonicalMidsphere3 P) (hseg : C.HasEdgeSegmentTangency) :
    let N_V := (Fintype.card P.Vertex : ℝ)
    4 ≤ N_V ∧
    C.canTangentMin ^ 2 ≤ 4 * (N_V - 1) / (N_V - 2) ^ 2 ∧
    4 * (N_V - 1) / (N_V - 2) ^ 2 ≤ 12 / N_V ∧
    C.canCircumradius ^ 2 = 1 + C.canTangentMax ^ 2 ∧
    C.canCircumradius ^ 2 ≤ 1 + 12 * C.canPackingDistortion ^ 2 / N_V := by
  dsimp only
  have hcard_eq : Fintype.card C.P_can.Vertex = Fintype.card P.Vertex :=
    (spectralGapRW_le_two_and_iso C.P_can (by decide)).2 P (by decide) C.iso |>.2.2.1
  have h4_nat : 4 ≤ Fintype.card C.P_can.Vertex := C.oneSkeleton_isThreeConnected.1
  set N_V := (Fintype.card P.Vertex : ℝ)
  have h4_NV : 4 ≤ N_V := by dsimp [N_V]; rw [← hcard_eq]; exact_mod_cast h4_nat
  have hNV_pos : 0 < N_V := by linarith
  -- Disjoint primal vertex open caps on `RoundSphere 2 0 1`:
  let H_scale : RoundSphere 2 (0 : Euc 3) 1 ≃ₜ RoundSphere 2 C.c C.r_mid :=
    RoundSphere.scaleHomeomorph 2 C.c C.r_mid_pos
  let U_pOpen (v : C.P_can.Vertex) : Set (RoundSphere 2 (0 : Euc 3) 1) :=
    H_scale ⁻¹' C.primalVertexOpenCap v
  have hUp_meas : ∀ v : C.P_can.Vertex,
      unitSphereProbMeasure 3 (U_pOpen v) =
        ENNReal.ofReal ((1 - (C.canVertexNormRatio v)⁻¹) / 2) ∧
      MeasurableSet (U_pOpen v) := by
    intro v
    have hRv_gt1 : 1 < C.canVertexNormRatio v := C.one_lt_canVertexNormRatio v
    have hRv_pos : 0 < C.canVertexNormRatio v := zero_lt_one.trans hRv_gt1
    have hnv : ‖v.1 - C.c‖ = C.r_mid * C.canVertexNormRatio v := by
      dsimp [CanonicalMidsphere3.canVertexNormRatio]
      rw [dist_eq_norm]; field_simp [C.r_mid_pos.ne']
    have hp : 0 < ‖v.1 - C.c‖ := by rw [hnv]; exact mul_pos C.r_mid_pos hRv_pos
    let x_v : Euc 3 := ‖v.1 - C.c‖⁻¹ • (v.1 - C.c)
    have hunit_v : ‖x_v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
    have hiff : U_pOpen v = {u : RoundSphere 2 0 1 |
        (C.canVertexNormRatio v)⁻¹ < ⟪x_v, u.coeEuc⟫} := by
      ext u
      simp only [U_pOpen, Set.mem_preimage, CanonicalMidsphere3.primalVertexOpenCap,
        Set.mem_ofPred_eq, H_scale, RoundSphere.scaleHomeomorph]
      change C.r_mid ^ 2 <
        ⟪(RoundSphere.scaleEquiv 2 C.c C.r_mid_pos u).coeEuc - C.c, v.1 - C.c⟫ ↔ _
      rw [RoundSphere.coeEuc_scaleEquiv, add_sub_cancel_left, real_inner_smul_left]
      have hlhs : C.r_mid ^ 2 = (C.r_mid * ‖v.1 - C.c‖) * (C.canVertexNormRatio v)⁻¹ := by
        rw [hnv]; field_simp [C.r_mid_pos.ne', hRv_pos.ne']
      have hrhs : C.r_mid * ⟪u.coeEuc, v.1 - C.c⟫ =
          (C.r_mid * ‖v.1 - C.c‖) * ⟪x_v, u.coeEuc⟫ := by
        dsimp [x_v]
        rw [real_inner_smul_left, real_inner_comm (v.1 - C.c) u.coeEuc]
        field_simp [hp.ne']
      rw [hlhs, hrhs]
      exact ⟨fun h ↦ lt_of_mul_lt_mul_left h (mul_pos C.r_mid_pos hp).le,
        fun h ↦ mul_lt_mul_of_pos_left h (mul_pos C.r_mid_pos hp)⟩
    have hm_cap := (v7_unitSphereProbMeasure_halfspace_caps hunit_v
      (inv_pos.mpr hRv_pos) (inv_lt_one_of_one_lt₀ hRv_gt1)).1
    have ho : IsOpen (U_pOpen v) := by
      rw [hiff]
      exact isOpen_lt continuous_const
        (continuous_const.inner (continuous_subtype_val.comp RoundSphere.continuous_toSphere))
    exact ⟨hiff ▸ hm_cap, ho.measurableSet⟩
  have hsum_le1 : ∑ v : C.P_can.Vertex, (1 - (C.canVertexNormRatio v)⁻¹) / 2 ≤ 1 := by
    have hdisj : Pairwise fun u v : C.P_can.Vertex ↦ Disjoint (U_pOpen u) (U_pOpen v) :=
      fun u v huv ↦ (C.primalVertexOpenCap_pairwiseDisjoint hseg huv).preimage H_scale
    have hbi : (∑ v ∈ (Finset.univ : Finset C.P_can.Vertex),
        unitSphereProbMeasure 3 (U_pOpen v)) =
        unitSphereProbMeasure 3 (⋃ v ∈ (Finset.univ : Finset C.P_can.Vertex), U_pOpen v) :=
      (measure_biUnion_finset (fun u _ v _ huv ↦ hdisj huv) (fun v _ ↦ (hUp_meas v).2)).symm
    have huniv1 : unitSphereProbMeasure 3 (Set.univ : Set (RoundSphere 2 (0 : Euc 3) 1)) = 1 := by
      have : IsProbabilityMeasure (unitSphereProbMeasure 3) :=
        isProbabilityMeasure_unitSphereProbMeasure (by decide)
      exact measure_univ
    have hle_u : unitSphereProbMeasure 3
        (⋃ v ∈ (Finset.univ : Finset C.P_can.Vertex), U_pOpen v) ≤ 1 :=
      huniv1 ▸ measure_mono (Set.subset_univ _)
    rw [← hbi] at hle_u
    have hnn : ∀ v : C.P_can.Vertex, 0 ≤ (1 - (C.canVertexNormRatio v)⁻¹) / 2 := fun v ↦ by
      have := inv_lt_one_of_one_lt₀ (C.one_lt_canVertexNormRatio v); linarith
    simp_rw [(hUp_meas _).1] at hle_u
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ hnn v), ← ENNReal.ofReal_one] at hle_u
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hle_u
  set R_min := Real.sqrt (1 + C.canTangentMin ^ 2)
  have hRmin_pos : 0 < R_min := Real.sqrt_pos.mpr (by positivity)
  have hRv_ge_Rmin : ∀ v : C.P_can.Vertex, R_min ≤ C.canVertexNormRatio v := fun v ↦ by
    have hsq : C.canVertexNormRatio v ^ 2 = 1 + C.canTangentLen v ^ 2 := by
      linarith [C.sq_canTangentLen v]
    have hle := pow_le_pow_left₀ C.canTangentMin_pos.le (C.canTangentMin_le v) 2
    rw [← Real.sqrt_sq (C.canVertexNormRatio_pos v).le, hsq]
    exact Real.sqrt_le_sqrt (by linarith)
  have hNV_cap : N_V * ((1 - R_min⁻¹) / 2) ≤ 1 := by
    have hcard_r : (Fintype.card C.P_can.Vertex : ℝ) = N_V := by
      dsimp [N_V]; exact_mod_cast hcard_eq
    calc N_V * ((1 - R_min⁻¹) / 2)
        = ∑ _v : C.P_can.Vertex, (1 - R_min⁻¹) / 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_r]
      _ ≤ ∑ v : C.P_can.Vertex, (1 - (C.canVertexNormRatio v)⁻¹) / 2 := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          have hinv := inv_anti₀ hRmin_pos (hRv_ge_Rmin v)
          linarith
      _ ≤ 1 := hsum_le1
  have hRmin_inv_ge : (N_V - 2) / N_V ≤ R_min⁻¹ := by
    have h1 : 1 - R_min⁻¹ ≤ 2 / N_V := by
      rw [le_div_iff₀ hNV_pos]; linarith
    have h2 : 1 - 2 / N_V = (N_V - 2) / N_V := by field_simp [hNV_pos.ne']
    linarith
  have hRmin_le : R_min ≤ N_V / (N_V - 2) := by
    have hpos_sub : 0 < (N_V - 2) / N_V := div_pos (by linarith) hNV_pos
    have h := inv_anti₀ hpos_sub hRmin_inv_ge
    rwa [inv_inv, inv_div] at h
  have htmin_sq : C.canTangentMin ^ 2 ≤ 4 * (N_V - 1) / (N_V - 2) ^ 2 := by
    have hsq := pow_le_pow_left₀ hRmin_pos.le hRmin_le 2
    have hRmin_sq : R_min ^ 2 = 1 + C.canTangentMin ^ 2 := Real.sq_sqrt (by positivity)
    rw [hRmin_sq, div_pow] at hsq
    have hden_pos : 0 < (N_V - 2) ^ 2 := sq_pos_of_pos (by linarith)
    rw [le_div_iff₀ hden_pos]
    have hmul := (le_div_iff₀ hden_pos).mp (show 1 + C.canTangentMin ^ 2 ≤
      N_V ^ 2 / (N_V - 2) ^ 2 from hsq)
    linarith
  have hub12 := v7_vertex_cap_tmin_sq_ub h4_NV
  have htmin_12 : C.canTangentMin ^ 2 ≤ 12 / N_V := htmin_sq.trans hub12
  have hRcan_sq := C.canCircumradius_sq_eq
  have hRcan_ub : C.canCircumradius ^ 2 ≤ 1 + 12 * C.canPackingDistortion ^ 2 / N_V := by
    have htmax_eq : C.canTangentMax = C.canPackingDistortion * C.canTangentMin := by
      dsimp [CanonicalMidsphere3.canPackingDistortion]
      field_simp [C.canTangentMin_pos.ne']
    rw [hRcan_sq, htmax_eq, mul_pow]
    have hm := mul_le_mul_of_nonneg_left htmin_12 (sq_nonneg C.canPackingDistortion)
    linarith [show C.canPackingDistortion ^ 2 * (12 / N_V) =
      12 * C.canPackingDistortion ^ 2 / N_V by ring]
  exact ⟨h4_NV, htmin_sq, hub12, hRcan_sq, hRcan_ub⟩

-- tier: T2
private theorem simplicial_polytope3_schlegel_setup (P : ConvexPolytope 3)
    (hSimp : IsSimplicialPolytope P) :
    4 ≤ Fintype.card P.Vertex ∧
    ∃ (F₀ : P.Facet) (u₀ u₁ u₂ : P.Vertex) (c_in b₀ z₀ ξ ξ_perp : Euc 3) (ε : ℝ)
      (nOf : P.Facet → Euc 3) (dOf : P.Facet → ℝ),
      F₀ ∈ P.facets ∧
      (P.facets.erase F₀).Nonempty ∧
      u₀ ≠ u₁ ∧ u₀ ≠ u₂ ∧ u₁ ≠ u₂ ∧
      F₀.vertices = {u₀, u₁, u₂} ∧
      0 < ε ∧
      (∀ F : P.Facet,
        ‖nOf F‖ = 1 ∧ 0 < dOf F ∧
        (∀ y ∈ F.carrier, ⟪nOf F, y - c_in⟫ = dOf F) ∧
        (∀ y ∈ P.carrier, ⟪nOf F, y - c_in⟫ ≤ dOf F) ∧
        (∀ y ∈ P.carrier, ⟪nOf F, y - c_in⟫ = dOf F → y ∈ F.carrier)) ∧
      P.carrier = {x : Euc 3 | ∀ F ∈ P.facets, ⟪nOf F, x - c_in⟫ ≤ dOf F} ∧
      ⟪nOf F₀, b₀ - c_in⟫ = dOf F₀ ∧
      (∀ v : P.Vertex, ∃ F ∈ P.facets.erase F₀, v ∈ F.vertices) ∧
      (let n₀ := nOf F₀
       let denom := fun x : Euc 3 ↦ ε - ⟪n₀, x - b₀⟫
       let πProj := fun x : Euc 3 ↦ z₀ + (ε / denom x) • (x - z₀)
       let H₀_dir := (Submodule.span ℝ ({n₀} : Set (Euc 3)))ᗮ
       (∀ x ∈ P.carrier, ε ≤ denom x) ∧
       ((∀ x ∈ P.carrier, ⟪n₀, πProj x - b₀⟫ = 0 ∧ πProj x ∈ F₀.carrier) ∧
        (∀ x ∈ F₀.carrier, πProj x = x) ∧
        (∀ v : P.Vertex, v ∉ F₀.vertices →
          ∀ F ∈ P.facets.erase F₀, ⟪nOf F, πProj v.1 - c_in⟫ < dOf F) ∧
        (∀ (F₁ F₂ : P.Facet), F₁ ∈ P.facets.erase F₀ → F₂ ∈ P.facets.erase F₀ →
          ∀ x₁ ∈ F₁.carrier, ∀ x₂ ∈ F₂.carrier, πProj x₁ = πProj x₂ → x₁ = x₂)) ∧
       (∀ y ∈ F₀.carrier, ∃ F ∈ P.facets.erase F₀, ∃ x ∈ F.carrier, πProj x = y) ∧
       (∀ (F : P.Facet) {v a b : P.Vertex},
          F.vertices = {v, a, b} → ∀ x ∈ F.carrier,
          ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
            πProj x = w₀ • πProj v.1 + w₁ • πProj a.1 + w₂ • πProj b.1) ∧
       ξ ∈ H₀_dir ∧ ξ_perp ∈ H₀_dir ∧ ‖ξ_perp‖ = 1 ∧ ⟪ξ, ξ_perp⟫ = 0 ∧
       (∀ u w : P.Vertex, πProj u.1 - πProj w.1 ∈ H₀_dir) ∧
       (∀ u w : P.Vertex, u ≠ w → ⟪ξ, πProj u.1⟫ ≠ ⟪ξ, πProj w.1⟫) ∧
       (∀ w ∈ H₀_dir, ‖w‖ = 1 → ⟪ξ, w⟫ = 0 → w = ξ_perp ∨ w = -ξ_perp)) := by
  have h4_V : 4 ≤ Fintype.card P.Vertex := P.oneSkeleton_isThreeConnected.1
  obtain ⟨c_in, hc_in⟩ := P.interior_nonempty
  -- Step 1: Extract strict exposing unit normals `(n_F, d_F)` for every facet `F`:
  have hex_strict_norm : ∀ F : P.Facet,
      ∃ (n_F : Euc 3) (d_F : ℝ), ‖n_F‖ = 1 ∧ 0 < d_F ∧
        (∀ y ∈ F.carrier, ⟪n_F, y - c_in⟫ = d_F) ∧
        (∀ y ∈ P.carrier, ⟪n_F, y - c_in⟫ ≤ d_F) ∧
        (∀ y ∈ P.carrier, ⟪n_F, y - c_in⟫ = d_F → y ∈ F.carrier) := by
    intro F
    obtain ⟨y₀, hy₀⟩ := F.nonempty
    obtain ⟨ℓ, hℓ⟩ := F.isExposed F.nonempty
    have hy₀_mem : y₀ ∈ {x ∈ P.carrier | ∀ z ∈ P.carrier, ℓ z ≤ ℓ x} := hℓ ▸ hy₀
    have hℓ_eq (y : Euc 3) (hy : y ∈ F.carrier) : ℓ y = ℓ y₀ := by
      have hy_mem : y ∈ {x ∈ P.carrier | ∀ z ∈ P.carrier, ℓ z ≤ ℓ x} := hℓ ▸ hy
      exact le_antisymm (hy₀_mem.2 y hy_mem.1) (hy_mem.2 y₀ hy₀_mem.1)
    have hc_lt : ℓ c_in < ℓ y₀ := by
      refine lt_of_le_of_ne (hy₀_mem.2 c_in (interior_subset hc_in)) fun hce ↦ ?_
      have hcF : c_in ∈ F.carrier := by
        rw [hℓ]; exact ⟨interior_subset hc_in, fun z hz ↦ (hy₀_mem.2 z hz).trans_eq hce.symm⟩
      exact F.notMem_of_mem_interior hc_in hcF
    let w : Euc 3 := (InnerProductSpace.toDual ℝ (Euc 3)).symm ℓ
    have hw_apply (v : Euc 3) : ⟪w, v⟫ = ℓ v := InnerProductSpace.toDual_symm_apply.trans rfl
    have hw_ne : w ≠ 0 := fun hw0 ↦ by
      have : ℓ y₀ - ℓ c_in = 0 := by rw [← map_sub, ← hw_apply, hw0, inner_zero_left]
      linarith
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    refine ⟨‖w‖⁻¹ • w, ‖w‖⁻¹ * (ℓ y₀ - ℓ c_in),
      by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hw_pos.ne'],
      mul_pos (inv_pos.mpr hw_pos) (by linarith),
      fun y hy ↦ by rw [real_inner_smul_left, hw_apply, map_sub, hℓ_eq y hy],
      fun y hy ↦ by
        rw [real_inner_smul_left, hw_apply, map_sub]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hy₀_mem.2 y hy) _)
          (inv_nonneg.mpr hw_pos.le),
      fun y hy heq ↦ ?_⟩
    rw [real_inner_smul_left, hw_apply, map_sub] at heq
    have hly : ℓ y = ℓ y₀ := by
      have hm := mul_left_cancel₀ (inv_pos.mpr hw_pos).ne' heq
      linarith
    rw [hℓ]
    exact ⟨hy, fun z hz ↦ (hy₀_mem.2 z hz).trans_eq hly.symm⟩
  let nOf (F : P.Facet) : Euc 3 := (hex_strict_norm F).choose
  let dOf (F : P.Facet) : ℝ := (hex_strict_norm F).choose_spec.choose
  have hn_spec (F : P.Facet) := (hex_strict_norm F).choose_spec.choose_spec
  -- Halfspace characterization `P.carrier = {x | ∀ F ∈ P.facets, ⟪nOf F, x - c_in⟫ ≤ dOf F}`:
  have hcarrier_half : P.carrier =
      {x : Euc 3 | ∀ F ∈ P.facets, ⟪nOf F, x - c_in⟫ ≤ dOf F} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun hx F _ ↦ (hn_spec F).2.2.2.1 x hx, fun hall ↦ ?_⟩
    by_contra hxP
    have hxc : x ≠ c_in := fun h ↦ hxP (h ▸ interior_subset hc_in)
    -- Walk along segment `[c_in, x]` via Minkowski gauge on `polytopeGaugeSet P c_in`:
    have hconv : Convex ℝ (polytopeGaugeSet P c_in) := P.convex.translate_preimage_right c_in
    have hnhds : polytopeGaugeSet P c_in ∈ 𝓝 (0 : Euc 3) :=
      (continuous_const_add c_in).continuousAt.preimage_mem_nhds
        (by simpa using mem_interior_iff_mem_nhds.mp hc_in)
    have hclosed : IsClosed (polytopeGaugeSet P c_in) :=
      P.isClosed.preimage (continuous_const_add c_in)
    set g_val := gauge (polytopeGaugeSet P c_in) (x - c_in)
    have hg_gt1 : 1 < g_val := by
      by_contra hle
      push Not at hle
      have hmem := (gauge_le_one_iff_mem_closure hconv hnhds).mp hle
      rw [hclosed.closure_eq] at hmem
      change c_in + (x - c_in) ∈ P.carrier at hmem
      rw [add_sub_cancel] at hmem
      exact hxP hmem
    have hg_pos : 0 < g_val := zero_lt_one.trans hg_gt1
    let y_bd : Euc 3 := c_in + g_val⁻¹ • (x - c_in)
    have hy_fr : y_bd ∈ frontier P.carrier := by
      -- `g_val⁻¹ • (x - c_in)` has gauge `1`, so lies in `frontier (polytopeGaugeSet P c_in)`:
      have hg_bd : gauge (polytopeGaugeSet P c_in) (g_val⁻¹ • (x - c_in)) = 1 := by
        rw [gauge_smul_of_nonneg (inv_nonneg.mpr hg_pos.le), smul_eq_mul,
          inv_mul_cancel₀ hg_pos.ne']
      have hcl_mem : g_val⁻¹ • (x - c_in) ∈ closure (polytopeGaugeSet P c_in) :=
        (gauge_le_one_iff_mem_closure hconv hnhds).mp hg_bd.le
      rw [hclosed.closure_eq] at hcl_mem
      have hy_in_cl : y_bd ∈ closure P.carrier := subset_closure hcl_mem
      have hnot_int : y_bd ∉ interior P.carrier := by
        intro hy_in
        have hin0 : g_val⁻¹ • (x - c_in) ∈ interior (polytopeGaugeSet P c_in) := by
          rw [mem_interior_iff_mem_nhds]
          exact (continuous_const_add c_in).continuousAt.preimage_mem_nhds
            (mem_interior_iff_mem_nhds.mp hy_in)
        have hlt1 := (gauge_lt_one_iff_mem_interior hconv hnhds).mpr hin0
        linarith
      exact ⟨hy_in_cl, hnot_int⟩
    rw [P.frontier_eq_biUnion_facets] at hy_fr
    obtain ⟨F, hF_mem, hyF⟩ := Set.mem_iUnion₂.mp hy_fr
    have hon := (hn_spec F).2.2.1 y_bd hyF
    dsimp [y_bd] at hon
    rw [add_sub_cancel_left, inner_smul_right] at hon
    have hdF_pos := (hn_spec F).2.1
    have hx_le := hall F hF_mem
    have hmul_eq : ⟪nOf F, x - c_in⟫ = g_val * dOf F := by
      have hm := congrArg (g_val * ·) hon
      field_simp [hg_pos.ne'] at hm
      linarith
    nlinarith
  -- Step 2: Choose base facet `F₀ = {u₀, u₁, u₂}` and perspective pole `z₀ = b₀ + ε • n₀`:
  obtain ⟨v_any⟩ := P.vertex_nonempty (by decide)
  have hv_fr := P.vertex_mem_frontier (by decide) v_any
  rw [P.frontier_eq_biUnion_facets] at hv_fr
  obtain ⟨F₀, hF₀_mem, _⟩ := Set.mem_iUnion₂.mp hv_fr
  have hc3_F₀ := hSimp.facet_card_eq F₀
  rw [Finset.card_eq_three] at hc3_F₀
  obtain ⟨u₀, u₁, u₂, hu01, hu02, hu12, hF₀_verts⟩ := hc3_F₀
  have hu0_F₀ : u₀.1 ∈ F₀.carrier :=
    (F₀.mem_vertices_iff u₀).mp (hF₀_verts ▸ by simp)
  have hu1_F₀ : u₁.1 ∈ F₀.carrier :=
    (F₀.mem_vertices_iff u₁).mp (hF₀_verts ▸ by simp)
  have hu2_F₀ : u₂.1 ∈ F₀.carrier :=
    (F₀.mem_vertices_iff u₂).mp (hF₀_verts ▸ by simp)
  set b₀ : Euc 3 := (1 / 3 : ℝ) • u₀.1 + (1 / 3 : ℝ) • u₁.1 + (1 / 3 : ℝ) • u₂.1
  have hb₀_F₀ : b₀ ∈ F₀.carrier := by
    let w3 : Fin 3 → ℝ := fun _ ↦ 1 / 3
    let z3 : Fin 3 → Euc 3 := ![u₀.1, u₁.1, u₂.1]
    have hcm := F₀.convex.sum_mem (t := Finset.univ) (w := w3) (z := z3)
      (fun _ _ ↦ by dsimp [w3]; norm_num) (by simp [w3])
      (fun i _ ↦ by fin_cases i <;> assumption)
    simpa [Fin.sum_univ_three, w3, z3, b₀, add_assoc] using hcm
  have hb₀_strict : ∀ F ∈ P.facets.erase F₀, ⟪nOf F, b₀ - c_in⟫ < dOf F := by
    intro F hF_er
    have hF_ne : F ≠ F₀ := (Finset.mem_erase.mp hF_er).1
    refine lt_of_le_of_ne ((hn_spec F).2.2.2.1 b₀ (F₀.subset_carrier hb₀_F₀)) fun heq ↦ ?_
    have hbF : b₀ ∈ F.carrier := (hn_spec F).2.2.2.2 b₀ (F₀.subset_carrier hb₀_F₀) heq
    have hsub_u : ∀ q : P.Vertex, q ∈ ({u₀, u₁, u₂} : Finset P.Vertex) → q ∈ F.vertices := by
      intro q hq
      rw [F.mem_vertices_iff]
      apply (hn_spec F).2.2.2.2 q.1 q.2.1
      have hle0 := (hn_spec F).2.2.2.1 u₀.1 u₀.2.1
      have hle1 := (hn_spec F).2.2.2.1 u₁.1 u₁.2.1
      have hle2 := (hn_spec F).2.2.2.1 u₂.1 u₂.2.1
      have hb_exp : b₀ - c_in =
          (1 / 3 : ℝ) • (u₀.1 - c_in) + (1 / 3 : ℝ) • (u₁.1 - c_in) +
            (1 / 3 : ℝ) • (u₂.1 - c_in) := by
        dsimp [b₀]; module
      rw [hb_exp, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right] at heq
      rcases Finset.mem_insert.mp hq with rfl | hq1
      · linarith
      · rcases Finset.mem_insert.mp hq1 with rfl | hq2
        · linarith
        · rw [Finset.mem_singleton.mp hq2]; linarith
    have hverts_eq : F₀.vertices = F.vertices := by
      apply Finset.eq_of_subset_of_card_le
      · rw [hF₀_verts]; exact hsub_u
      · rw [hSimp.facet_card_eq F, hSimp.facet_card_eq F₀]
    have hcar_eq : F.carrier = F₀.carrier := by
      rw [F.carrier_eq_convexHull_vertices, F₀.carrier_eq_convexHull_vertices, hverts_eq]
    exact hF_ne (ConvexPolytope.Facet.ext hcar_eq)
  -- Every vertex belongs to at least two facets in `P.facets.erase F₀`:
  have hvert_in_erase : ∀ v : P.Vertex,
      ∃ F ∈ P.facets.erase F₀, v ∈ F.vertices := by
    intro v
    have hdeg3 : 3 ≤ P.oneSkeleton.degree v :=
      SimpleGraph.IsThreeConnected.three_le_degree P.oneSkeleton_isThreeConnected v
    have hinc := CanonicalMidsphere3.simplicial_incident_facets_card_eq_degree P hSimp v
    have hsub : (P.facets.filter (fun F ↦ v ∈ F.vertices)).erase F₀ ⊆
        (P.facets.erase F₀).filter (fun F ↦ v ∈ F.vertices) := by
      intro F hF
      rw [Finset.mem_erase, Finset.mem_filter] at hF
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hF.1, hF.2.1⟩, hF.2.2⟩
    have hcard_er : 2 ≤ ((P.facets.filter (fun F ↦ v ∈ F.vertices)).erase F₀).card := by
      have := Finset.card_erase_le (s := P.facets.filter (fun F ↦ v ∈ F.vertices)) (a := F₀)
      by_cases hm : F₀ ∈ P.facets.filter (fun F ↦ v ∈ F.vertices)
      · rw [Finset.card_erase_of_mem hm, hinc]; omega
      · rw [Finset.erase_eq_of_notMem hm, hinc]; omega
    obtain ⟨F, hF⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2)
      (hcard_er.trans (Finset.card_le_card hsub)))
    exact ⟨F, (Finset.mem_filter.mp hF).1, (Finset.mem_filter.mp hF).2⟩
  have herase_ne : (P.facets.erase F₀).Nonempty := by
    obtain ⟨F, hF, _⟩ := hvert_in_erase u₀; exact ⟨F, hF⟩
  set ε : ℝ := (1 / 2 : ℝ) *
    (P.facets.erase F₀).inf' herase_ne (fun F ↦ dOf F - ⟪nOf F, b₀ - c_in⟫)
  have hε_pos : 0 < ε := by
    dsimp [ε]
    refine mul_pos (by norm_num) ?_
    rw [Finset.lt_inf'_iff]
    intro F hF
    linarith [hb₀_strict F hF]
  set n₀ := nOf F₀
  set d₀ := dOf F₀
  set z₀ : Euc 3 := b₀ + ε • n₀
  have hz₀_strict : ∀ F ∈ P.facets.erase F₀, ⟪nOf F, z₀ - c_in⟫ < dOf F := by
    intro F hF
    have hinf : (P.facets.erase F₀).inf' herase_ne (fun G ↦ dOf G - ⟪nOf G, b₀ - c_in⟫) ≤
        dOf F - ⟪nOf F, b₀ - c_in⟫ :=
      Finset.inf'_le (fun G ↦ dOf G - ⟪nOf G, b₀ - c_in⟫) hF
    have hε_le : ε ≤ (1 / 2 : ℝ) * (dOf F - ⟪nOf F, b₀ - c_in⟫) := by dsimp [ε]; linarith
    have hcs : ⟪nOf F, n₀⟫ ≤ 1 := by
      calc ⟪nOf F, n₀⟫ ≤ ‖nOf F‖ * ‖n₀‖ := real_inner_le_norm _ _
        _ = 1 := by rw [(hn_spec F).1, (hn_spec F₀).1, mul_one]
    have hsub_z : z₀ - c_in = (b₀ - c_in) + ε • n₀ := by dsimp [z₀]; abel
    rw [hsub_z, inner_add_right, inner_smul_right]
    have hgap_pos : 0 < dOf F - ⟪nOf F, b₀ - c_in⟫ := sub_pos.mpr (hb₀_strict F hF)
    nlinarith [hε_pos]
  -- Perspective projection `πProj : Euc 3 → Euc 3`:
  let denom (x : Euc 3) : ℝ := ε - ⟪n₀, x - b₀⟫
  let πProj (x : Euc 3) : Euc 3 := z₀ + (ε / denom x) • (x - z₀)
  have hb₀_n0 : ⟪n₀, b₀ - c_in⟫ = d₀ := (hn_spec F₀).2.2.1 b₀ hb₀_F₀
  have hdenom_ge : ∀ x ∈ P.carrier, ε ≤ denom x := by
    intro x hx
    dsimp [denom]
    have hle := (hn_spec F₀).2.2.2.1 x hx
    have hrel : ⟪n₀, x - b₀⟫ = ⟪n₀, x - c_in⟫ - ⟪n₀, b₀ - c_in⟫ := by
      rw [← inner_sub_right]; congr 1; abel
    linarith
  have hπ_props :
      (∀ x ∈ P.carrier, ⟪n₀, πProj x - b₀⟫ = 0 ∧ πProj x ∈ F₀.carrier) ∧
      (∀ x ∈ F₀.carrier, πProj x = x) ∧
      (∀ v : P.Vertex, v ∉ F₀.vertices →
        ∀ F ∈ P.facets.erase F₀, ⟪nOf F, πProj v.1 - c_in⟫ < dOf F) ∧
      (∀ (F₁ F₂ : P.Facet), F₁ ∈ P.facets.erase F₀ → F₂ ∈ P.facets.erase F₀ →
        ∀ x₁ ∈ F₁.carrier, ∀ x₂ ∈ F₂.carrier, πProj x₁ = πProj x₂ → x₁ = x₂) := by
    have hn0_norm : ‖n₀‖ = 1 := (hn_spec F₀).1
    have hz0_b0 : ⟪n₀, z₀ - b₀⟫ = ε := by
      dsimp [z₀]; rw [add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq, hn0_norm]
      ring
    have h1 : ∀ x ∈ P.carrier, ⟪n₀, πProj x - b₀⟫ = 0 ∧ πProj x ∈ F₀.carrier := by
      intro x hx
      have hd_pos : 0 < denom x := hε_pos.trans_le (hdenom_ge x hx)
      have horth : ⟪n₀, πProj x - b₀⟫ = 0 := by
        have hsub : πProj x - b₀ = (z₀ - b₀) + (ε / denom x) • ((x - b₀) - (z₀ - b₀)) := by
          dsimp [πProj]; module
        rw [hsub, inner_add_right, inner_smul_right, hz0_b0, inner_sub_right, hz0_b0]
        have hdx : ⟪n₀, x - b₀⟫ = ε - denom x := by dsimp [denom]; ring
        rw [hdx]
        field_simp [hd_pos.ne']
        ring
      refine ⟨horth, ?_⟩
      -- `πProj x` is a convex combination `(ε / denom x) • x + (1 - ε / denom x) • z₀`:
      set α := ε / denom x
      have hα_pos : 0 < α := div_pos hε_pos hd_pos
      have hα_le1 : α ≤ 1 := (div_le_one hd_pos).mpr (hdenom_ge x hx)
      have hcomb : πProj x - c_in = α • (x - c_in) + (1 - α) • (z₀ - c_in) := by
        dsimp [πProj, α]; module
      have hπ_n0 : ⟪n₀, πProj x - c_in⟫ = d₀ := by
        have hsplit : πProj x - c_in = (πProj x - b₀) + (b₀ - c_in) := by abel
        rw [hsplit, inner_add_right, horth, zero_add, hb₀_n0]
      have hπ_in_P : πProj x ∈ P.carrier := by
        rw [hcarrier_half]
        intro F hF
        by_cases hFF0 : F = F₀
        · subst hFF0; exact hπ_n0.le
        · have hF_er : F ∈ P.facets.erase F₀ := Finset.mem_erase.mpr ⟨hFF0, hF⟩
          rw [hcomb, inner_add_right, inner_smul_right, inner_smul_right]
          have hxF := (hn_spec F).2.2.2.1 x hx
          have hzF := (hz₀_strict F hF_er).le
          nlinarith
      exact (hn_spec F₀).2.2.2.2 (πProj x) hπ_in_P hπ_n0
    have h2 : ∀ x ∈ F₀.carrier, πProj x = x := by
      intro x hx
      have hx_n0 : ⟪n₀, x - b₀⟫ = 0 := by
        have hsplit : x - b₀ = (x - c_in) - (b₀ - c_in) := by abel
        rw [hsplit, inner_sub_right, (hn_spec F₀).2.2.1 x hx, hb₀_n0, sub_self]
      have hd_eq : denom x = ε := by dsimp [denom]; rw [hx_n0, sub_zero]
      dsimp [πProj]
      rw [hd_eq, div_self hε_pos.ne', one_smul, add_sub_cancel]
    have h3 : ∀ v : P.Vertex, v ∉ F₀.vertices →
        ∀ F ∈ P.facets.erase F₀, ⟪nOf F, πProj v.1 - c_in⟫ < dOf F := by
      intro v hv_not F hF_er
      have hv_not_car : v.1 ∉ F₀.carrier := fun h ↦ hv_not ((F₀.mem_vertices_iff v).mpr h)
      have hv_lt_d0 : ⟪n₀, v.1 - c_in⟫ < d₀ :=
        lt_of_le_of_ne ((hn_spec F₀).2.2.2.1 v.1 v.2.1)
          (fun heq ↦ hv_not_car ((hn_spec F₀).2.2.2.2 v.1 v.2.1 heq))
      have hd_gt : ε < denom v.1 := by
        dsimp [denom]
        have hrel : ⟪n₀, v.1 - b₀⟫ = ⟪n₀, v.1 - c_in⟫ - d₀ := by
          rw [← hb₀_n0, ← inner_sub_right]; congr 1; abel
        linarith
      set α := ε / denom v.1
      have hα_pos : 0 < α := div_pos hε_pos (hε_pos.trans hd_gt)
      have hα_lt1 : α < 1 := (div_lt_one (hε_pos.trans hd_gt)).mpr hd_gt
      have hcomb : πProj v.1 - c_in = α • (v.1 - c_in) + (1 - α) • (z₀ - c_in) := by
        dsimp [πProj, α]; module
      rw [hcomb, inner_add_right, inner_smul_right, inner_smul_right]
      have hvF := (hn_spec F).2.2.2.1 v.1 v.2.1
      have hzF := hz₀_strict F hF_er
      nlinarith
    have h4 : ∀ (F₁ F₂ : P.Facet), F₁ ∈ P.facets.erase F₀ → F₂ ∈ P.facets.erase F₀ →
        ∀ x₁ ∈ F₁.carrier, ∀ x₂ ∈ F₂.carrier, πProj x₁ = πProj x₂ → x₁ = x₂ := by
      intro F₁ F₂ hF₁ hF₂ x₁ hx₁ x₂ hx₂ heq
      set t₁ := denom x₁ / ε
      set t₂ := denom x₂ / ε
      have ht₁_pos : 0 < t₁ := div_pos (hε_pos.trans_le (hdenom_ge x₁ (F₁.subset_carrier hx₁)))
        hε_pos
      have ht₂_pos : 0 < t₂ := div_pos (hε_pos.trans_le (hdenom_ge x₂ (F₂.subset_carrier hx₂)))
        hε_pos
      have hx₁_ray : x₁ - z₀ = t₁ • (πProj x₁ - z₀) := by
        dsimp [πProj, t₁]
        rw [add_sub_cancel_left, smul_smul,
          div_mul_div_cancel₀ hε_pos.ne', div_self (hε_pos.trans_le
            (hdenom_ge x₁ (F₁.subset_carrier hx₁))).ne', one_smul]
      have hx₂_ray : x₂ - z₀ = t₂ • (πProj x₂ - z₀) := by
        dsimp [πProj, t₂]
        rw [add_sub_cancel_left, smul_smul,
          div_mul_div_cancel₀ hε_pos.ne', div_self (hε_pos.trans_le
            (hdenom_ge x₂ (F₂.subset_carrier hx₂))).ne', one_smul]
      rcases lt_trichotomy t₁ t₂ with hlt | hteq | hgt
      · exfalso
        set r := t₁ / t₂
        have hr0 : 0 < r := div_pos ht₁_pos ht₂_pos
        have hr1 : r < 1 := (div_lt_one ht₂_pos).mpr hlt
        have hrel : x₁ - c_in = r • (x₂ - c_in) + (1 - r) • (z₀ - c_in) := by
          have hd : x₁ - z₀ = r • (x₂ - z₀) := by
            rw [hx₁_ray, heq, hx₂_ray, smul_smul]
            dsimp [r]; rw [div_mul_cancel₀ _ ht₂_pos.ne']
          calc x₁ - c_in = (x₁ - z₀) + (z₀ - c_in) := by abel
            _ = r • (x₂ - z₀) + (z₀ - c_in) := by rw [hd]
            _ = r • (x₂ - c_in) + (1 - r) • (z₀ - c_in) := by module
        have hon1 := (hn_spec F₁).2.2.1 x₁ hx₁
        have hle2 := (hn_spec F₁).2.2.2.1 x₂ (F₂.subset_carrier hx₂)
        have hltz := hz₀_strict F₁ hF₁
        rw [hrel, inner_add_right, inner_smul_right, inner_smul_right] at hon1
        nlinarith
      · have hd : x₁ - z₀ = x₂ - z₀ := by rw [hx₁_ray, hteq, heq, hx₂_ray]
        exact sub_left_inj.mp hd
      · exfalso
        set r := t₂ / t₁
        have hr0 : 0 < r := div_pos ht₂_pos ht₁_pos
        have hr1 : r < 1 := (div_lt_one ht₁_pos).mpr hgt
        have hrel : x₂ - c_in = r • (x₁ - c_in) + (1 - r) • (z₀ - c_in) := by
          have hd : x₂ - z₀ = r • (x₁ - z₀) := by
            rw [hx₂_ray, ← heq, hx₁_ray, smul_smul]
            dsimp [r]; rw [div_mul_cancel₀ _ ht₁_pos.ne']
          calc x₂ - c_in = (x₂ - z₀) + (z₀ - c_in) := by abel
            _ = r • (x₁ - z₀) + (z₀ - c_in) := by rw [hd]
            _ = r • (x₁ - c_in) + (1 - r) • (z₀ - c_in) := by module
        have hon2 := (hn_spec F₂).2.2.1 x₂ hx₂
        have hle1 := (hn_spec F₂).2.2.2.1 x₁ (F₁.subset_carrier hx₁)
        have hltz := hz₀_strict F₂ hF₂
        rw [hrel, inner_add_right, inner_smul_right, inner_smul_right] at hon2
        nlinarith
    exact ⟨h1, h2, h3, h4⟩
  -- Surjectivity: every `y ∈ F₀.carrier` equals `πProj x_*` for some `F ∈ P.facets.erase F₀` and
  -- `x_* ∈ F.carrier`:
  have hπ_surj : ∀ y ∈ F₀.carrier,
      ∃ F ∈ P.facets.erase F₀, ∃ x ∈ F.carrier, πProj x = y := by
    intro y hy
    have hy_n0 : ⟪n₀, y - b₀⟫ = 0 := by
      have hs : y - b₀ = (y - c_in) - (b₀ - c_in) := by abel
      rw [hs, inner_sub_right, (hn_spec F₀).2.2.1 y hy, hb₀_n0, sub_self]
    have hyz_n0 : ⟪n₀, y - z₀⟫ = -ε := by
      have hs : y - z₀ = (y - b₀) - ε • n₀ := by dsimp [z₀]; abel
      rw [hs, inner_sub_right, hy_n0, inner_smul_right, real_inner_self_eq_norm_sq,
        (hn_spec F₀).1]
      ring
    have hyz_ne : y - z₀ ≠ 0 := fun h0 ↦ by rw [h0, inner_zero_right] at hyz_n0; linarith
    set B_y := (P.facets.erase F₀).filter (fun F ↦ 0 < ⟪nOf F, y - z₀⟫)
    have hBy_ne : B_y.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      obtain ⟨D_bd, hD_bd⟩ := Metric.isBounded_iff.mp P.isBounded
      have hhz_pos : 0 < ‖y - z₀‖ := norm_pos_iff.mpr hyz_ne
      set T_big : ℝ := max 1 ((max D_bd 0 + ‖z₀ - y‖ + 1) / ‖y - z₀‖)
      have hT_ge1 : 1 ≤ T_big := le_max_left _ _
      let q_big : Euc 3 := z₀ + T_big • (y - z₀)
      have hq_in : q_big ∈ P.carrier := by
        rw [hcarrier_half]
        intro F hF
        by_cases hFF0 : F = F₀
        · rw [hFF0]
          have hs : q_big - c_in = (y - c_in) + (T_big - 1) • (y - z₀) := by
            dsimp [q_big, z₀]; module
          rw [hs, inner_add_right, inner_smul_right, (hn_spec F₀).2.2.1 y hy, hyz_n0]
          nlinarith
        · have hF_er : F ∈ P.facets.erase F₀ := Finset.mem_erase.mpr ⟨hFF0, hF⟩
          have hnp : ⟪nOf F, y - z₀⟫ ≤ 0 := by
            by_contra hpos; push Not at hpos
            have hm : F ∈ B_y := Finset.mem_filter.mpr ⟨hF_er, hpos⟩
            rw [hemp] at hm; exact Finset.notMem_empty F hm
          have hs : q_big - c_in = (z₀ - c_in) + T_big • (y - z₀) := by dsimp [q_big]; abel
          rw [hs, inner_add_right, inner_smul_right]
          have hzF := (hz₀_strict F hF_er).le
          nlinarith
      have hdist_le : dist q_big y ≤ D_bd := hD_bd hq_in (F₀.subset_carrier hy)
      have hdist_eq : dist q_big y = (T_big - 1) * ‖y - z₀‖ := by
        rw [dist_eq_norm, show q_big - y = (T_big - 1) • (y - z₀) by dsimp [q_big]; module,
          norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have hT_hi : (max D_bd 0 + ‖z₀ - y‖ + 1) / ‖y - z₀‖ ≤ T_big := le_max_right _ _
      have hmul_hi := (div_le_iff₀ hhz_pos).mp hT_hi
      rw [norm_sub_rev z₀ y] at hmul_hi
      have hD_nn : D_bd ≤ max D_bd 0 := le_max_left _ _
      linarith
    obtain ⟨F_star, hFstar_mem, hFstar_min⟩ := Finset.exists_min_image B_y
      (fun F ↦ (dOf F - ⟪nOf F, z₀ - c_in⟫) / ⟪nOf F, y - z₀⟫) hBy_ne
    have hFstar_er : F_star ∈ P.facets.erase F₀ := (Finset.mem_filter.mp hFstar_mem).1
    have hFstar_pos : 0 < ⟪nOf F_star, y - z₀⟫ := (Finset.mem_filter.mp hFstar_mem).2
    set t_star := (dOf F_star - ⟪nOf F_star, z₀ - c_in⟫) / ⟪nOf F_star, y - z₀⟫
    have htstar_ge1 : 1 ≤ t_star := by
      dsimp [t_star]
      rw [one_le_div hFstar_pos]
      have hy_le := (hn_spec F_star).2.2.2.1 y (F₀.subset_carrier hy)
      have hs : y - c_in = (z₀ - c_in) + (y - z₀) := by abel
      rw [hs, inner_add_right] at hy_le
      linarith
    let x_star : Euc 3 := z₀ + t_star • (y - z₀)
    have hxstar_F : x_star ∈ F_star.carrier := by
      have hxstar_in_P : x_star ∈ P.carrier := by
        rw [hcarrier_half]
        intro F hF
        by_cases hFF0 : F = F₀
        · rw [hFF0]
          have hs : x_star - c_in = (y - c_in) + (t_star - 1) • (y - z₀) := by
            dsimp [x_star]; module
          rw [hs, inner_add_right, inner_smul_right, (hn_spec F₀).2.2.1 y hy, hyz_n0]
          nlinarith
        · have hF_er : F ∈ P.facets.erase F₀ := Finset.mem_erase.mpr ⟨hFF0, hF⟩
          have hs : x_star - c_in = (z₀ - c_in) + t_star • (y - z₀) := by dsimp [x_star]; abel
          rw [hs, inner_add_right, inner_smul_right]
          by_cases hpos : 0 < ⟪nOf F, y - z₀⟫
          · have hle_t := hFstar_min F (Finset.mem_filter.mpr ⟨hF_er, hpos⟩)
            have hm := (le_div_iff₀ hpos).mp hle_t
            linarith
          · push Not at hpos
            have hzF := (hz₀_strict F hF_er).le
            nlinarith
      apply (hn_spec F_star).2.2.2.2 x_star hxstar_in_P
      have hs : x_star - c_in = (z₀ - c_in) + t_star • (y - z₀) := by dsimp [x_star]; abel
      rw [hs, inner_add_right, inner_smul_right]
      dsimp [t_star]
      field_simp [hFstar_pos.ne']
      ring
    have hπ_xstar : πProj x_star = y := by
      have hd_eq : denom x_star = t_star * ε := by
        dsimp [denom, x_star]
        have hs : z₀ + t_star • (y - z₀) - b₀ = ε • n₀ + t_star • (y - z₀) := by dsimp [z₀]; abel
        rw [hs, inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
          (hn_spec F₀).1, hyz_n0]
        ring
      dsimp [πProj, x_star]
      rw [hd_eq, add_sub_cancel_left, smul_smul]
      have ht_ne : t_star ≠ 0 := by linarith
      have hmul1 : ε / (t_star * ε) * t_star = 1 := by field_simp [hε_pos.ne', ht_ne]
      rw [hmul1, one_smul]
      abel
    exact ⟨F_star, hFstar_er, x_star, hxstar_F, hπ_xstar⟩
  -- Perspective image of each `F.carrier` lies inside `conv(πProj '' F.vertices)`:
  have hπ_facet_conv : ∀ (F : P.Facet) {v a b : P.Vertex},
      F.vertices = {v, a, b} → ∀ x ∈ F.carrier,
      ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        πProj x = w₀ • πProj v.1 + w₁ • πProj a.1 + w₂ • πProj b.1 := by
    intro F v a b hFv x hx
    have hsub_img : ((Subtype.val : P.Vertex → Euc 3) ''
        (({v, a, b} : Finset P.Vertex) : Set P.Vertex)) = {v.1, a.1, b.1} := by
      ext q; simp
    have hx0 : x ∈ convexHull ℝ ({v.1, a.1, b.1} : Set (Euc 3)) := by
      rwa [F.carrier_eq_convexHull_vertices, hFv, hsub_img] at hx
    rw [convexHull_eq] at hx0
    obtain ⟨_, s, c_w, z_f, hcw0, hcw1, hzf, hx_cm⟩ := hx0
    rw [Finset.centerMass_eq_of_sum_1 _ _ hcw1] at hx_cm
    -- Aggregate weights onto `0, 1, 2`:
    let μ₀ : ℝ := ∑ i ∈ s.filter (fun i ↦ z_f i = v.1), c_w i
    let μ₁ : ℝ := ∑ i ∈ s.filter (fun i ↦ z_f i ≠ v.1 ∧ z_f i = a.1), c_w i
    let μ₂ : ℝ := ∑ i ∈ s.filter (fun i ↦ z_f i ≠ v.1 ∧ z_f i ≠ a.1), c_w i
    have hμ0_nn : 0 ≤ μ₀ := Finset.sum_nonneg fun i hi ↦ hcw0 i (Finset.mem_filter.mp hi).1
    have hμ1_nn : 0 ≤ μ₁ := Finset.sum_nonneg fun i hi ↦ hcw0 i (Finset.mem_filter.mp hi).1
    have hμ2_nn : 0 ≤ μ₂ := Finset.sum_nonneg fun i hi ↦ hcw0 i (Finset.mem_filter.mp hi).1
    have hμ_sum : μ₀ + μ₁ + μ₂ = 1 := by
      rw [← hcw1]
      dsimp [μ₀, μ₁, μ₂]
      simp_rw [Finset.sum_filter]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h0 : z_f i = v.1
      · rw [ite_eq_left_iff.mpr fun h ↦ (h h0).elim,
          ite_eq_right_iff.mpr fun h ↦ (h.1 h0).elim,
          ite_eq_right_iff.mpr fun h ↦ (h.1 h0).elim, add_zero, add_zero]
      · by_cases h1 : z_f i = a.1
        · rw [ite_eq_right_iff.mpr fun h ↦ (h0 h).elim,
            ite_eq_left_iff.mpr fun h ↦ (h ⟨h0, h1⟩).elim,
            ite_eq_right_iff.mpr fun h ↦ (h.2 h1).elim, zero_add, add_zero]
        · rw [ite_eq_right_iff.mpr fun h ↦ (h0 h).elim,
            ite_eq_right_iff.mpr fun h ↦ (h1 h.2).elim,
            ite_eq_left_iff.mpr fun h ↦ (h ⟨h0, h1⟩).elim, zero_add, zero_add]
    have hx_lin : x = μ₀ • v.1 + μ₁ • a.1 + μ₂ • b.1 := by
      rw [← hx_cm]
      dsimp [μ₀, μ₁, μ₂]
      simp_rw [Finset.sum_filter, Finset.sum_smul]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hmem3 := hzf i hi
      rcases Set.mem_insert_iff.mp hmem3 with hv_i | hrest
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hv_i).elim,
          ite_eq_right_iff.mpr fun h ↦ (h.1 hv_i).elim,
          ite_eq_right_iff.mpr fun h ↦ (h.1 hv_i).elim,
          zero_smul, zero_smul, add_zero, add_zero, hv_i]
      · rcases Set.mem_insert_iff.mp hrest with ha_i | hb_i
        · by_cases hv_i : z_f i = v.1
          · rw [ite_eq_left_iff.mpr fun h ↦ (h hv_i).elim,
              ite_eq_right_iff.mpr fun h ↦ (h.1 hv_i).elim,
              ite_eq_right_iff.mpr fun h ↦ (h.1 hv_i).elim,
              zero_smul, zero_smul, add_zero, add_zero, hv_i]
          · rw [ite_eq_right_iff.mpr fun h ↦ (hv_i h).elim,
              ite_eq_left_iff.mpr fun h ↦ (h ⟨hv_i, ha_i⟩).elim,
              ite_eq_right_iff.mpr fun h ↦ (h.2 ha_i).elim,
              zero_smul, zero_smul, zero_add, add_zero, ha_i]
        · have hb_eq : z_f i = b.1 := Set.mem_singleton_iff.mp hb_i
          by_cases hv_i : z_f i = v.1
          · rw [ite_eq_left_iff.mpr fun h ↦ (h hv_i).elim,
              ite_eq_right_iff.mpr fun h ↦ (h.1 hv_i).elim,
              ite_eq_right_iff.mpr fun h ↦ (h.1 hv_i).elim,
              zero_smul, zero_smul, add_zero, add_zero, hv_i]
          · by_cases ha_i : z_f i = a.1
            · rw [ite_eq_right_iff.mpr fun h ↦ (hv_i h).elim,
                ite_eq_left_iff.mpr fun h ↦ (h ⟨hv_i, ha_i⟩).elim,
                ite_eq_right_iff.mpr fun h ↦ (h.2 ha_i).elim,
                zero_smul, zero_smul, zero_add, add_zero, ha_i]
            · rw [ite_eq_right_iff.mpr fun h ↦ (hv_i h).elim,
                ite_eq_right_iff.mpr fun h ↦ (ha_i h.2).elim,
                ite_eq_left_iff.mpr fun h ↦ (h ⟨hv_i, ha_i⟩).elim,
                zero_smul, zero_smul, zero_add, zero_add, hb_eq]
    have hx_P : x ∈ P.carrier := by
      rw [hx_lin]
      let wt3 : Fin 3 → ℝ := ![μ₀, μ₁, μ₂]
      let pt3 : Fin 3 → Euc 3 := ![v.1, a.1, b.1]
      have hcm := P.convex.sum_mem (t := Finset.univ) (w := wt3) (z := pt3)
        (fun j _ ↦ by fin_cases j <;> assumption)
        (by simp [Fin.sum_univ_three, wt3, hμ_sum])
        (fun j _ ↦ by fin_cases j; exact v.2.1; exact a.2.1; exact b.2.1)
      simpa [Fin.sum_univ_three, wt3, pt3, add_assoc] using hcm
    -- Express `πProj x` as convex combination of `πProj v.1, πProj a.1, πProj b.1`:
    have hdv_pos : 0 < denom v.1 := hε_pos.trans_le (hdenom_ge v.1 v.2.1)
    have hda_pos : 0 < denom a.1 := hε_pos.trans_le (hdenom_ge a.1 a.2.1)
    have hdb_pos : 0 < denom b.1 := hε_pos.trans_le (hdenom_ge b.1 b.2.1)
    have hdx_eq : denom x = μ₀ * denom v.1 + μ₁ * denom a.1 + μ₂ * denom b.1 := by
      dsimp [denom]
      have hxb : x - b₀ = μ₀ • (v.1 - b₀) + μ₁ • (a.1 - b₀) + μ₂ • (b.1 - b₀) := by
        rw [hx_lin]
        calc (μ₀ • v.1 + μ₁ • a.1 + μ₂ • b.1) - b₀
            = (μ₀ • v.1 + μ₁ • a.1 + μ₂ • b.1) - (μ₀ + μ₁ + μ₂) • b₀ := by rw [hμ_sum, one_smul]
          _ = _ := by module
      rw [hxb, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right]
      have hε_sum : ε = (μ₀ + μ₁ + μ₂) * ε := by rw [hμ_sum, one_mul]
      linarith
    have hdx_pos : 0 < denom x := hε_pos.trans_le (hdenom_ge x hx_P)
    refine ⟨μ₀ * denom v.1 / denom x, μ₁ * denom a.1 / denom x, μ₂ * denom b.1 / denom x,
      by positivity, by positivity, by positivity,
      by rw [← add_div, ← add_div, ← hdx_eq, div_self hdx_pos.ne'], ?_⟩
    dsimp [πProj]
    have hxz : x - z₀ = μ₀ • (v.1 - z₀) + μ₁ • (a.1 - z₀) + μ₂ • (b.1 - z₀) := by
      rw [hx_lin]
      calc (μ₀ • v.1 + μ₁ • a.1 + μ₂ • b.1) - z₀
          = (μ₀ • v.1 + μ₁ • a.1 + μ₂ • b.1) - (μ₀ + μ₁ + μ₂) • z₀ := by rw [hμ_sum, one_smul]
        _ = _ := by module
    have hw_sum1 : μ₀ * denom v.1 / denom x + μ₁ * denom a.1 / denom x +
        μ₂ * denom b.1 / denom x = 1 := by
      rw [← add_div, ← add_div, ← hdx_eq, div_self hdx_pos.ne']
    have sc0 : (μ₀ * denom v.1 / denom x) * (ε / denom v.1) = (ε / denom x) * μ₀ := by
      field_simp [hdx_pos.ne', hdv_pos.ne']
    have sc1 : (μ₁ * denom a.1 / denom x) * (ε / denom a.1) = (ε / denom x) * μ₁ := by
      field_simp [hdx_pos.ne', hda_pos.ne']
    have sc2 : (μ₂ * denom b.1 / denom x) * (ε / denom b.1) = (ε / denom x) * μ₂ := by
      field_simp [hdx_pos.ne', hdb_pos.ne']
    calc z₀ + (ε / denom x) • (x - z₀)
        = (μ₀ * denom v.1 / denom x + μ₁ * denom a.1 / denom x + μ₂ * denom b.1 / denom x) • z₀ +
            (ε / denom x) • (μ₀ • (v.1 - z₀) + μ₁ • (a.1 - z₀) + μ₂ • (b.1 - z₀)) := by
          rw [hw_sum1, one_smul, hxz]
      _ = (μ₀ * denom v.1 / denom x) • z₀ + ((ε / denom x) * μ₀) • (v.1 - z₀) +
            ((μ₁ * denom a.1 / denom x) • z₀ + ((ε / denom x) * μ₁) • (a.1 - z₀)) +
            ((μ₂ * denom b.1 / denom x) • z₀ + ((ε / denom x) * μ₂) • (b.1 - z₀)) := by
          ext r; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; ring
      _ = _ := by
          rw [← sc0, ← sc1, ← sc2]
          simp only [smul_add, smul_smul]
  -- Step 3: Injectivity of `v ↦ πProj v.1` on `P.Vertex` and generic direction `(ξ, ξ_⊥)` in
  -- `H₀_dir := (ℝ ∙ n₀)ᗮ`:
  have hπ_vert_inj : Function.Injective (fun v : P.Vertex ↦ πProj v.1) := by
    intro v₁ v₂ heq
    obtain ⟨F₁, hF₁, hv₁⟩ := hvert_in_erase v₁
    obtain ⟨F₂, hF₂, hv₂⟩ := hvert_in_erase v₂
    exact Subtype.ext (hπ_props.2.2.2 F₁ F₂ hF₁ hF₂ v₁.1
      ((F₁.mem_vertices_iff v₁).mp hv₁) v₂.1 ((F₂.mem_vertices_iff v₂).mp hv₂) heq)
  set H₀_dir := (Submodule.span ℝ ({n₀} : Set (Euc 3)))ᗮ
  have hfin_H0 : Module.finrank ℝ H₀_dir = 2 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℝ ({n₀} : Set (Euc 3)))
    have hsp1 : Module.finrank ℝ (Submodule.span ℝ ({n₀} : Set (Euc 3))) = 1 :=
      finrank_span_singleton (by
        intro h0; have hn1 := (hn_spec F₀).1; change ‖n₀‖ = 1 at hn1
        rw [h0, norm_zero] at hn1; norm_num at hn1)
    have heuc3 : Module.finrank ℝ (Euc 3) = 3 := finrank_euclideanSpace_fin
    dsimp only [H₀_dir]; omega
  obtain ⟨e₁, e₂, he₁_H0, he₂_H0, he₁_n, he₂_n, he₁₂_orth, hH0_decomp⟩ :
      ∃ e₁ e₂ : Euc 3, e₁ ∈ H₀_dir ∧ e₂ ∈ H₀_dir ∧ ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧
        ∀ w ∈ H₀_dir, w = ⟪e₁, w⟫ • e₁ + ⟪e₂, w⟫ • e₂ := by
    let ob0 := stdOrthonormalBasis ℝ H₀_dir
    let u₁ : Euc 3 := (ob0 ⟨0, by omega⟩).1
    let u₂ : Euc 3 := (ob0 ⟨1, by omega⟩).1
    refine ⟨u₁, u₂, (ob0 ⟨0, by omega⟩).2, (ob0 ⟨1, by omega⟩).2,
      ob0.norm_eq_one ⟨0, by omega⟩, ob0.norm_eq_one ⟨1, by omega⟩, ?_, ?_⟩
    · change ⟪ob0 ⟨0, by omega⟩, ob0 ⟨1, by omega⟩⟫ = 0
      exact ob0.orthonormal.2 (fun h ↦ by have := congrArg Fin.val h; norm_num at this)
    · intro w hw
      let uw : H₀_dir := ⟨w, hw⟩
      have hrep := ob0.sum_repr uw
      have hfin2 : (Finset.univ : Finset (Fin (Module.finrank ℝ H₀_dir))) =
          {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hi : i.1 < 2 := i.2.trans_eq hfin_H0
        rcases (by omega : i.1 = 0 ∨ i.1 = 1) with h0 | h1
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext h1)
      rw [hfin2, Finset.sum_pair
        (fun h ↦ by have := congrArg Fin.val h; norm_num at this)] at hrep
      simpa [u₁, u₂, uw, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply] using (congrArg Subtype.val hrep).symm
  have hπ_diff_H0 : ∀ u w : P.Vertex, πProj u.1 - πProj w.1 ∈ H₀_dir := by
    intro u w
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    have hs : πProj u.1 - πProj w.1 = (πProj u.1 - b₀) - (πProj w.1 - b₀) := by abel
    rw [real_inner_comm, hs, inner_sub_right, (hπ_props.1 u.1 u.2.1).1,
      (hπ_props.1 w.1 w.2.1).1, sub_self]
  -- Pick `t₀ : ℝ` avoiding `{t | ⟪e₁ + t • e₂, πProj u.1 - πProj w.1⟫ = 0}` for all `u ≠ w`:
  let BadT : Set ℝ :=
    ⋃ p ∈ (Finset.univ : Finset (P.Vertex × P.Vertex)).filter (fun p ↦ p.1 ≠ p.2),
      {t : ℝ | ⟪e₁ + t • e₂, πProj p.1.1 - πProj p.2.1⟫ = 0}
  have hBadT_fin : BadT.Finite := by
    refine Finset.finite_toSet _ |>.biUnion fun p hp ↦ ?_
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have hd_ne : πProj p.1.1 - πProj p.2.1 ≠ 0 :=
      sub_ne_zero.mpr (hπ_vert_inj.ne hne)
    refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ ↦ ?_
    by_contra ht_ne
    simp only [Set.mem_ofPred_eq, inner_add_left, real_inner_smul_left] at ht₁ ht₂
    have he2_0 : ⟪e₂, πProj p.1.1 - πProj p.2.1⟫ = 0 := by
      have hsub : (t₁ - t₂) * ⟪e₂, πProj p.1.1 - πProj p.2.1⟫ = 0 := by linarith
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ht_ne)
    have he1_0 : ⟪e₁, πProj p.1.1 - πProj p.2.1⟫ = 0 := by
      rw [he2_0, mul_zero, add_zero] at ht₁; exact ht₁
    have h0 := hH0_decomp _ (hπ_diff_H0 p.1 p.2)
    rw [he1_0, he2_0, zero_smul, zero_smul, add_zero] at h0
    exact hd_ne h0
  obtain ⟨t₀, ht₀⟩ := (Set.infinite_univ.sdiff hBadT_fin).nonempty
  have ht₀_not : t₀ ∉ BadT := ht₀.2
  set nv := Real.sqrt (1 + t₀ ^ 2)
  have hnv_pos : 0 < nv := Real.sqrt_pos.mpr (by positivity)
  set ξ : Euc 3 := nv⁻¹ • (e₁ + t₀ • e₂)
  set ξ_perp : Euc 3 := nv⁻¹ • ((-t₀) • e₁ + e₂)
  have hξ_H0 : ξ ∈ H₀_dir :=
    H₀_dir.smul_mem _ (H₀_dir.add_mem he₁_H0 (H₀_dir.smul_mem _ he₂_H0))
  have hξp_H0 : ξ_perp ∈ H₀_dir :=
    H₀_dir.smul_mem _ (H₀_dir.add_mem (H₀_dir.smul_mem _ he₁_H0) he₂_H0)
  have hξp_norm : ‖ξ_perp‖ = 1 := by
    have hsq : ‖ξ_perp‖ ^ 2 = 1 := by
      dsimp [ξ_perp]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
        show nv ^ 2 = 1 + t₀ ^ 2 from Real.sq_sqrt (by positivity),
        norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, he₁_n, he₂_n,
        real_inner_smul_left, he₁₂_orth]
      field_simp [(by positivity : 1 + t₀ ^ 2 ≠ 0)]
      ring
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg ξ_perp])
  have hξ_orth : ⟪ξ, ξ_perp⟫ = 0 := by
    dsimp [ξ, ξ_perp]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, he₁_n, he₂_n, he₁₂_orth,
      show ⟪e₂, e₁⟫ = 0 from (real_inner_comm e₁ e₂).trans he₁₂_orth]
    ring
  have hξ_inj : ∀ u w : P.Vertex, u ≠ w → ⟪ξ, πProj u.1⟫ ≠ ⟪ξ, πProj w.1⟫ := by
    intro u w hne heq
    apply ht₀_not
    refine Set.mem_iUnion₂.mpr ⟨(u, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, ?_⟩
    simp only [Set.mem_ofPred_eq]
    have h0 : ⟪ξ, πProj u.1 - πProj w.1⟫ = 0 := by rw [inner_sub_right, heq, sub_self]
    dsimp [ξ] at h0
    rw [real_inner_smul_left] at h0
    exact (mul_eq_zero.mp h0).resolve_left (inv_pos.mpr hnv_pos).ne'
  -- Unit vectors in `H₀_dir` orthogonal to `ξ` are `{ξ_perp, -ξ_perp}`:
  have hunit_orth_ξ : ∀ w ∈ H₀_dir, ‖w‖ = 1 → ⟪ξ, w⟫ = 0 → w = ξ_perp ∨ w = -ξ_perp := by
    intro w hw hnw h0
    have hw_eq := hH0_decomp w hw
    set x₁ := ⟪e₁, w⟫
    set x₂ := ⟪e₂, w⟫
    have hx_sq : x₁ ^ 2 + x₂ ^ 2 = 1 := by
      have h1 : ‖w‖ ^ 2 = 1 := by rw [hnw, one_pow]
      rw [hw_eq, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, sq_abs, he₁_n, he₂_n, real_inner_smul_left, inner_smul_right,
        he₁₂_orth] at h1
      linarith
    have hx1_eq : x₁ = -t₀ * x₂ := by
      dsimp [ξ] at h0
      rw [hw_eq, real_inner_smul_left] at h0
      have hlin := (mul_eq_zero.mp h0).resolve_left (inv_pos.mpr hnv_pos).ne'
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, he₁_n, he₂_n, he₁₂_orth,
        show ⟪e₂, e₁⟫ = 0 from (real_inner_comm e₁ e₂).trans he₁₂_orth] at hlin
      linarith
    have hx2_sq : x₂ ^ 2 = (nv ^ 2)⁻¹ := by
      have hnv2 : nv ^ 2 = 1 + t₀ ^ 2 := Real.sq_sqrt (by positivity)
      have hprod : x₂ ^ 2 * nv ^ 2 = 1 := by
        rw [hnv2]
        calc x₂ ^ 2 * (1 + t₀ ^ 2) = (-t₀ * x₂) ^ 2 + x₂ ^ 2 := by ring
          _ = x₁ ^ 2 + x₂ ^ 2 := by rw [← hx1_eq]
          _ = 1 := hx_sq
      exact eq_inv_of_mul_eq_one_left hprod
    have hx2_pm : x₂ = nv⁻¹ ∨ x₂ = -nv⁻¹ := by
      rw [← inv_pow] at hx2_sq
      exact sq_eq_sq_iff_eq_or_eq_neg.mp hx2_sq
    rcases hx2_pm with hx2 | hx2
    · left
      rw [hw_eq, hx1_eq, hx2]
      dsimp only [ξ_perp]
      rw [smul_add, smul_smul, mul_comm (-t₀) nv⁻¹]
    · right
      rw [hw_eq, hx1_eq, hx2]
      dsimp only [ξ_perp]
      module
  exact ⟨h4_V, F₀, u₀, u₁, u₂, c_in, b₀, z₀, ξ, ξ_perp, ε, nOf, dOf,
    hF₀_mem, herase_ne, hu01, hu02, hu12, hF₀_verts, hε_pos, hn_spec, hcarrier_half,
    hb₀_n0, hvert_in_erase, hdenom_ge, hπ_props, hπ_surj, hπ_facet_conv,
    hξ_H0, hξp_H0, hξp_norm, hξ_orth, hπ_diff_H0, hξ_inj, hunit_orth_ξ⟩

-- tier: T1
private theorem perspective_pullback_two {z₀ b₀ n₀ x₀ x₁ : Euc 3} {ε c₀ c₁ : ℝ}
    (_hε : 0 < ε) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hd₀ : 0 < ε - ⟪n₀, x₀ - b₀⟫) (hd₁ : 0 < ε - ⟪n₀, x₁ - b₀⟫) :
    let d₀ := ε - ⟪n₀, x₀ - b₀⟫
    let d₁ := ε - ⟪n₀, x₁ - b₀⟫
    let W := c₀ / d₀ + c₁ / d₁
    let μ₀ := (c₀ / d₀) / W
    let μ₁ := (c₁ / d₁) / W
    let C := c₀ + c₁
    let π := fun x : Euc 3 ↦ z₀ + (ε / (ε - ⟪n₀, x - b₀⟫)) • (x - z₀)
    0 < W ∧ 0 < μ₀ ∧ 0 < μ₁ ∧ μ₀ + μ₁ = 1 ∧
    π (μ₀ • x₀ + μ₁ • x₁) = (c₀ / C) • π x₀ + (c₁ / C) • π x₁ := by
  dsimp only
  set d₀ := ε - ⟪n₀, x₀ - b₀⟫
  set d₁ := ε - ⟪n₀, x₁ - b₀⟫
  set W := c₀ / d₀ + c₁ / d₁
  have hW : 0 < W := by positivity
  have hC : 0 < c₀ + c₁ := by positivity
  set μ₀ := (c₀ / d₀) / W
  set μ₁ := (c₁ / d₁) / W
  have hμ_sum : μ₀ + μ₁ = 1 := by
    dsimp [μ₀, μ₁]; rw [← add_div, div_self hW.ne']
  refine ⟨hW, by positivity, by positivity, hμ_sum, ?_⟩
  have hden : ε - ⟪n₀, (μ₀ • x₀ + μ₁ • x₁) - b₀⟫ = (c₀ + c₁) / W := by
    have hs : (μ₀ • x₀ + μ₁ • x₁) - b₀ = μ₀ • (x₀ - b₀) + μ₁ • (x₁ - b₀) := by
      calc (μ₀ • x₀ + μ₁ • x₁) - b₀ = (μ₀ • x₀ + μ₁ • x₁) - (μ₀ + μ₁) • b₀ := by
            rw [hμ_sum, one_smul]
        _ = _ := by module
    rw [hs, inner_add_right, inner_smul_right, inner_smul_right]
    have hx₀ : ⟪n₀, x₀ - b₀⟫ = ε - d₀ := by dsimp [d₀]; ring
    have hx₁ : ⟪n₀, x₁ - b₀⟫ = ε - d₁ := by dsimp [d₁]; ring
    rw [hx₀, hx₁]
    dsimp [μ₀, μ₁, W]
    field_simp [hW.ne', hd₀.ne', hd₁.ne']
    ring
  rw [hden]
  have hsz : (μ₀ • x₀ + μ₁ • x₁) - z₀ = μ₀ • (x₀ - z₀) + μ₁ • (x₁ - z₀) := by
    calc (μ₀ • x₀ + μ₁ • x₁) - z₀ = (μ₀ • x₀ + μ₁ • x₁) - (μ₀ + μ₁) • z₀ := by
          rw [hμ_sum, one_smul]
      _ = _ := by module
  rw [hsz, smul_add, smul_smul, smul_smul]
  have k₀ : ε / ((c₀ + c₁) / W) * μ₀ = (c₀ / (c₀ + c₁)) * (ε / d₀) := by
    dsimp [μ₀]; field_simp [hC.ne', hW.ne', hd₀.ne']
  have k₁ : ε / ((c₀ + c₁) / W) * μ₁ = (c₁ / (c₀ + c₁)) * (ε / d₁) := by
    dsimp [μ₁]; field_simp [hC.ne', hW.ne', hd₁.ne']
  rw [k₀, k₁]
  have hs_c : c₀ / (c₀ + c₁) + c₁ / (c₀ + c₁) = 1 := by rw [← add_div, div_self hC.ne']
  calc z₀ + ((c₀ / (c₀ + c₁) * (ε / d₀)) • (x₀ - z₀) +
          (c₁ / (c₀ + c₁) * (ε / d₁)) • (x₁ - z₀))
      = (c₀ / (c₀ + c₁) + c₁ / (c₀ + c₁)) • z₀ +
          ((c₀ / (c₀ + c₁) * (ε / d₀)) • (x₀ - z₀) +
            (c₁ / (c₀ + c₁) * (ε / d₁)) • (x₁ - z₀)) := by rw [hs_c, one_smul]
    _ = _ := by module

-- tier: T1
private theorem perspective_pullback_three {z₀ b₀ n₀ x₀ x₁ x₂ : Euc 3} {ε c₀ c₁ c₂ : ℝ}
    (_hε : 0 < ε) (hc₀ : 0 ≤ c₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hd₀ : 0 < ε - ⟪n₀, x₀ - b₀⟫) (hd₁ : 0 < ε - ⟪n₀, x₁ - b₀⟫)
    (hd₂ : 0 < ε - ⟪n₀, x₂ - b₀⟫) :
    let d₀ := ε - ⟪n₀, x₀ - b₀⟫
    let d₁ := ε - ⟪n₀, x₁ - b₀⟫
    let d₂ := ε - ⟪n₀, x₂ - b₀⟫
    let W := c₀ / d₀ + c₁ / d₁ + c₂ / d₂
    let μ₀ := (c₀ / d₀) / W
    let μ₁ := (c₁ / d₁) / W
    let μ₂ := (c₂ / d₂) / W
    let C := c₀ + c₁ + c₂
    let π := fun x : Euc 3 ↦ z₀ + (ε / (ε - ⟪n₀, x - b₀⟫)) • (x - z₀)
    0 < W ∧ 0 ≤ μ₀ ∧ (0 < c₀ → 0 < μ₀) ∧ 0 < μ₁ ∧ 0 < μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
    π (μ₀ • x₀ + μ₁ • x₁ + μ₂ • x₂) =
      (c₀ / C) • π x₀ + (c₁ / C) • π x₁ + (c₂ / C) • π x₂ := by
  dsimp only
  set d₀ := ε - ⟪n₀, x₀ - b₀⟫
  set d₁ := ε - ⟪n₀, x₁ - b₀⟫
  set d₂ := ε - ⟪n₀, x₂ - b₀⟫
  set W := c₀ / d₀ + c₁ / d₁ + c₂ / d₂
  have hW : 0 < W := by positivity
  have hC : 0 < c₀ + c₁ + c₂ := by positivity
  set μ₀ := (c₀ / d₀) / W
  set μ₁ := (c₁ / d₁) / W
  set μ₂ := (c₂ / d₂) / W
  have hμ_sum : μ₀ + μ₁ + μ₂ = 1 := by
    dsimp [μ₀, μ₁, μ₂]; rw [← add_div, ← add_div, div_self hW.ne']
  refine ⟨hW, by positivity, fun h ↦ by positivity, by positivity, by positivity, hμ_sum, ?_⟩
  have hden : ε - ⟪n₀, (μ₀ • x₀ + μ₁ • x₁ + μ₂ • x₂) - b₀⟫ = (c₀ + c₁ + c₂) / W := by
    have hs : (μ₀ • x₀ + μ₁ • x₁ + μ₂ • x₂) - b₀ =
        μ₀ • (x₀ - b₀) + μ₁ • (x₁ - b₀) + μ₂ • (x₂ - b₀) := by
      calc (μ₀ • x₀ + μ₁ • x₁ + μ₂ • x₂) - b₀
          = (μ₀ • x₀ + μ₁ • x₁ + μ₂ • x₂) - (μ₀ + μ₁ + μ₂) • b₀ := by rw [hμ_sum, one_smul]
        _ = _ := by module
    rw [hs, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right]
    have hx₀ : ⟪n₀, x₀ - b₀⟫ = ε - d₀ := by dsimp [d₀]; ring
    have hx₁ : ⟪n₀, x₁ - b₀⟫ = ε - d₁ := by dsimp [d₁]; ring
    have hx₂ : ⟪n₀, x₂ - b₀⟫ = ε - d₂ := by dsimp [d₂]; ring
    rw [hx₀, hx₁, hx₂]
    dsimp [μ₀, μ₁, μ₂, W]
    field_simp [hW.ne', hd₀.ne', hd₁.ne', hd₂.ne']
    ring
  rw [hden]
  have hsz : (μ₀ • x₀ + μ₁ • x₁ + μ₂ • x₂) - z₀ =
      μ₀ • (x₀ - z₀) + μ₁ • (x₁ - z₀) + μ₂ • (x₂ - z₀) := by
    calc (μ₀ • x₀ + μ₁ • x₁ + μ₂ • x₂) - z₀
        = (μ₀ • x₀ + μ₁ • x₁ + μ₂ • x₂) - (μ₀ + μ₁ + μ₂) • z₀ := by rw [hμ_sum, one_smul]
      _ = _ := by module
  rw [hsz, smul_add, smul_add, smul_smul, smul_smul, smul_smul]
  have k₀ : ε / ((c₀ + c₁ + c₂) / W) * μ₀ = (c₀ / (c₀ + c₁ + c₂)) * (ε / d₀) := by
    dsimp [μ₀]; field_simp [hC.ne', hW.ne', hd₀.ne']
  have k₁ : ε / ((c₀ + c₁ + c₂) / W) * μ₁ = (c₁ / (c₀ + c₁ + c₂)) * (ε / d₁) := by
    dsimp [μ₁]; field_simp [hC.ne', hW.ne', hd₁.ne']
  have k₂ : ε / ((c₀ + c₁ + c₂) / W) * μ₂ = (c₂ / (c₀ + c₁ + c₂)) * (ε / d₂) := by
    dsimp [μ₂]; field_simp [hC.ne', hW.ne', hd₂.ne']
  rw [k₀, k₁, k₂]
  have hs_c : c₀ / (c₀ + c₁ + c₂) + c₁ / (c₀ + c₁ + c₂) + c₂ / (c₀ + c₁ + c₂) = 1 := by
    rw [← add_div, ← add_div, div_self hC.ne']
  calc z₀ + ((c₀ / (c₀ + c₁ + c₂) * (ε / d₀)) • (x₀ - z₀) +
          (c₁ / (c₀ + c₁ + c₂) * (ε / d₁)) • (x₁ - z₀) +
          (c₂ / (c₀ + c₁ + c₂) * (ε / d₂)) • (x₂ - z₀))
      = (c₀ / (c₀ + c₁ + c₂) + c₁ / (c₀ + c₁ + c₂) + c₂ / (c₀ + c₁ + c₂)) • z₀ +
          ((c₀ / (c₀ + c₁ + c₂) * (ε / d₀)) • (x₀ - z₀) +
            (c₁ / (c₀ + c₁ + c₂) * (ε / d₁)) • (x₁ - z₀) +
            (c₂ / (c₀ + c₁ + c₂) * (ε / d₂)) • (x₂ - z₀)) := by rw [hs_c, one_smul]
    _ = _ := by module

-- tier: T1
private lemma convex_three_eq_top {α₀ α₁ α₂ a₀ a₁ a₂ d : ℝ}
    (h0 : 0 ≤ α₀) (h1 : 0 ≤ α₁) (h2 : 0 ≤ α₂) (hs : α₀ + α₁ + α₂ = 1)
    (ha0 : a₀ ≤ d) (ha1 : a₁ ≤ d) (ha2 : a₂ ≤ d)
    (heq : α₀ * a₀ + α₁ * a₁ + α₂ * a₂ = d) :
    (0 < α₀ → a₀ = d) ∧ (0 < α₁ → a₁ = d) ∧ (0 < α₂ → a₂ = d) := by
  have hd : α₀ * d + α₁ * d + α₂ * d = d := by rw [← add_mul, ← add_mul, hs, one_mul]
  have hm0 := mul_le_mul_of_nonneg_left ha0 h0
  have hm1 := mul_le_mul_of_nonneg_left ha1 h1
  have hm2 := mul_le_mul_of_nonneg_left ha2 h2
  refine ⟨fun hp0 ↦ le_antisymm ha0 ?_, fun hp1 ↦ le_antisymm ha1 ?_,
    fun hp2 ↦ le_antisymm ha2 ?_⟩
  · by_contra hlt; push Not at hlt; linarith [mul_lt_mul_of_pos_left hlt hp0]
  · by_contra hlt; push Not at hlt; linarith [mul_lt_mul_of_pos_left hlt hp1]
  · by_contra hlt; push Not at hlt; linarith [mul_lt_mul_of_pos_left hlt hp2]

-- tier: T2
private theorem simplicial_polytope3_unique_facet_for_ray (P : ConvexPolytope 3)
    (hSimp : IsSimplicialPolytope P)
    (F₀ : P.Facet) (c_in b₀ z₀ ξ : Euc 3) (ε : ℝ)
    (nOf : P.Facet → Euc 3) (dOf : P.Facet → ℝ)
    (hε_pos : 0 < ε)
    (hn_spec : ∀ F : P.Facet,
      ‖nOf F‖ = 1 ∧ 0 < dOf F ∧
      (∀ y ∈ F.carrier, ⟪nOf F, y - c_in⟫ = dOf F) ∧
      (∀ y ∈ P.carrier, ⟪nOf F, y - c_in⟫ ≤ dOf F) ∧
      (∀ y ∈ P.carrier, ⟪nOf F, y - c_in⟫ = dOf F → y ∈ F.carrier))
    (hdenom_ge : ∀ x ∈ P.carrier, ε ≤ ε - ⟪nOf F₀, x - b₀⟫)
    (hπ_inj :
      let denom := fun x : Euc 3 ↦ ε - ⟪nOf F₀, x - b₀⟫
      let πProj := fun x : Euc 3 ↦ z₀ + (ε / denom x) • (x - z₀)
      ∀ (F₁ F₂ : P.Facet), F₁ ∈ P.facets.erase F₀ → F₂ ∈ P.facets.erase F₀ →
        ∀ x₁ ∈ F₁.carrier, ∀ x₂ ∈ F₂.carrier, πProj x₁ = πProj x₂ → x₁ = x₂)
    (hπ_facet_conv :
      let denom := fun x : Euc 3 ↦ ε - ⟪nOf F₀, x - b₀⟫
      let πProj := fun x : Euc 3 ↦ z₀ + (ε / denom x) • (x - z₀)
      ∀ (F : P.Facet) {v a b : P.Vertex},
        F.vertices = {v, a, b} → ∀ x ∈ F.carrier,
        ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
          πProj x = w₀ • πProj v.1 + w₁ • πProj a.1 + w₂ • πProj b.1)
    (hξ_inj :
      let denom := fun x : Euc 3 ↦ ε - ⟪nOf F₀, x - b₀⟫
      let πProj := fun x : Euc 3 ↦ z₀ + (ε / denom x) • (x - z₀)
      ∀ u w : P.Vertex, u ≠ w → ⟪ξ, πProj u.1⟫ ≠ ⟪ξ, πProj w.1⟫)
    (v : P.Vertex) (u_s : Euc 3) (hu_n : ‖u_s‖ = 1) (hu_orth : ⟪ξ, u_s⟫ = 0)
    (F₁ F₂ : P.Facet) (hF₁ : F₁ ∈ P.facets.erase F₀) (hF₂ : F₂ ∈ P.facets.erase F₀)
    (hw₁ :
      let denom := fun x : Euc 3 ↦ ε - ⟪nOf F₀, x - b₀⟫
      let πProj := fun x : Euc 3 ↦ z₀ + (ε / denom x) • (x - z₀)
      ∃ x ∈ F₁.carrier, ∃ a ∈ F₁.vertices, ∃ b ∈ F₁.vertices,
        ∃ μ₀ μ₁ μ₂ : ℝ, 0 < μ₀ ∧ 0 < μ₁ ∧ 0 < μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
          x = μ₀ • v.1 + μ₁ • a.1 + μ₂ • b.1 ∧
          ∃ δ : ℝ, 0 < δ ∧ πProj x = πProj v.1 + δ • u_s)
    (hw₂ :
      let denom := fun x : Euc 3 ↦ ε - ⟪nOf F₀, x - b₀⟫
      let πProj := fun x : Euc 3 ↦ z₀ + (ε / denom x) • (x - z₀)
      ∃ x ∈ F₂.carrier, ∃ a ∈ F₂.vertices, ∃ b ∈ F₂.vertices,
        ∃ μ₀ μ₁ μ₂ : ℝ, 0 < μ₀ ∧ 0 < μ₁ ∧ 0 < μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
          x = μ₀ • v.1 + μ₁ • a.1 + μ₂ • b.1 ∧
          ∃ δ : ℝ, 0 < δ ∧ πProj x = πProj v.1 + δ • u_s) :
    F₁ = F₂ := by
  let denom (x : Euc 3) : ℝ := ε - ⟪nOf F₀, x - b₀⟫
  let πProj (x : Euc 3) : Euc 3 := z₀ + (ε / denom x) • (x - z₀)
  obtain ⟨x₁, hx₁, a₁, ha₁, b₁, hb₁, μ₀, μ₁, μ₂, hμ₀, hμ₁, hμ₂, hμ_s, hx₁_eq, δ₁, hδ₁, hp₁⟩ := hw₁
  obtain ⟨x₂, hx₂, a₂, ha₂, b₂, hb₂, ν₀, ν₁, ν₂, hν₀, hν₁, hν₂, hν_s, hx₂_eq, δ₂, hδ₂, hp₂⟩ := hw₂
  change πProj x₁ = πProj v.1 + δ₁ • u_s at hp₁
  change πProj x₂ = πProj v.1 + δ₂ • u_s at hp₂
  have hex_on_seg : ∀ (F : P.Facet) (x : Euc 3) (hx : x ∈ F.carrier)
      (hvF : v ∈ F.vertices) (δ : ℝ) (hδ : 0 < δ) (hp : πProj x = πProj v.1 + δ • u_s)
      (δ' : ℝ) (hδ'0 : 0 < δ') (hδ'_le : δ' ≤ δ),
      ∃ y ∈ F.carrier, πProj y = πProj v.1 + δ' • u_s := by
    intro F x hx hvF δ hδ hp δ' hδ'0 hδ'_le
    rcases hδ'_le.eq_or_lt with rfl | hlt
    · exact ⟨x, hx, hp⟩
    · have hdx : 0 < denom x := hε_pos.trans_le (hdenom_ge x (F.subset_carrier hx))
      have hdv : 0 < denom v.1 := hε_pos.trans_le (hdenom_ge v.1 v.2.1)
      obtain ⟨_, hα0, hα1, hα_s, hπ_y0⟩ :=
        perspective_pullback_two (z₀ := z₀) (b₀ := b₀) (n₀ := nOf F₀)
          (x₀ := v.1) (x₁ := x) (c₀ := δ - δ') (c₁ := δ')
          hε_pos (sub_pos.mpr hlt) hδ'0 hdv hdx
      set w₀ := ((δ - δ') / denom v.1) / ((δ - δ') / denom v.1 + δ' / denom x)
      set w₁ := (δ' / denom x) / ((δ - δ') / denom v.1 + δ' / denom x)
      refine ⟨w₀ • v.1 + w₁ • x,
        F.convex ((F.mem_vertices_iff v).mp hvF) hx hα0.le hα1.le hα_s, ?_⟩
      have hc_eq : (δ - δ') + δ' = δ := sub_add_cancel δ δ'
      have hs1 : (δ - δ') / δ + δ' / δ = 1 := by rw [← add_div, hc_eq, div_self hδ.ne']
      have hsc : (δ' / δ) * δ = δ' := div_mul_cancel₀ δ' hδ.ne'
      dsimp only [πProj, denom]
      refine hπ_y0.trans ?_
      rw [hc_eq]
      change ((δ - δ') / δ) • πProj v.1 + (δ' / δ) • πProj x = πProj v.1 + δ' • u_s
      rw [hp]
      calc ((δ - δ') / δ) • πProj v.1 + (δ' / δ) • (πProj v.1 + δ • u_s)
          = ((δ - δ') / δ + δ' / δ) • πProj v.1 + ((δ' / δ) * δ) • u_s := by module
        _ = πProj v.1 + δ' • u_s := by rw [hs1, one_smul, hsc]
  have hvF₁ : v ∈ F₁.vertices := by
    rw [F₁.mem_vertices_iff]
    apply (hn_spec F₁).2.2.2.2 v.1 v.2.1
    have hon := (hn_spec F₁).2.2.1 x₁ hx₁
    have hs : x₁ - c_in = μ₀ • (v.1 - c_in) + μ₁ • (a₁.1 - c_in) + μ₂ • (b₁.1 - c_in) := by
      rw [hx₁_eq]
      calc (μ₀ • v.1 + μ₁ • a₁.1 + μ₂ • b₁.1) - c_in
          = (μ₀ • v.1 + μ₁ • a₁.1 + μ₂ • b₁.1) - (μ₀ + μ₁ + μ₂) • c_in := by
            rw [hμ_s, one_smul]
        _ = _ := by module
    rw [hs, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right] at hon
    exact (convex_three_eq_top hμ₀.le hμ₁.le hμ₂.le hμ_s
      ((hn_spec F₁).2.2.2.1 v.1 v.2.1) ((hn_spec F₁).2.2.2.1 a₁.1 a₁.2.1)
      ((hn_spec F₁).2.2.2.1 b₁.1 b₁.2.1) hon).1 hμ₀
  have hvF₂ : v ∈ F₂.vertices := by
    rw [F₂.mem_vertices_iff]
    apply (hn_spec F₂).2.2.2.2 v.1 v.2.1
    have hon := (hn_spec F₂).2.2.1 x₂ hx₂
    have hs : x₂ - c_in = ν₀ • (v.1 - c_in) + ν₁ • (a₂.1 - c_in) + ν₂ • (b₂.1 - c_in) := by
      rw [hx₂_eq]
      calc (ν₀ • v.1 + ν₁ • a₂.1 + ν₂ • b₂.1) - c_in
          = (ν₀ • v.1 + ν₁ • a₂.1 + ν₂ • b₂.1) - (ν₀ + ν₁ + ν₂) • c_in := by
            rw [hν_s, one_smul]
        _ = _ := by module
    rw [hs, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right] at hon
    exact (convex_three_eq_top hν₀.le hν₁.le hν₂.le hν_s
      ((hn_spec F₂).2.2.2.1 v.1 v.2.1) ((hn_spec F₂).2.2.2.1 a₂.1 a₂.2.1)
      ((hn_spec F₂).2.2.2.1 b₂.1 b₂.2.1) hon).1 hν₀
  set δ_m := min δ₁ δ₂
  have hδm_pos : 0 < δ_m := lt_min hδ₁ hδ₂
  obtain ⟨y₁, hy₁_F₁, hπ_y₁⟩ :=
    hex_on_seg F₁ x₁ hx₁ hvF₁ δ₁ hδ₁ hp₁ δ_m hδm_pos (min_le_left _ _)
  obtain ⟨y₂, hy₂_F₂, hπ_y₂⟩ :=
    hex_on_seg F₂ x₂ hx₂ hvF₂ δ₂ hδ₂ hp₂ δ_m hδm_pos (min_le_right _ _)
  have hy_eq : y₁ = y₂ := hπ_inj F₁ F₂ hF₁ hF₂ y₁ hy₁_F₁ y₂ hy₂_F₂ (hπ_y₁.trans hπ_y₂.symm)
  have hy₁_F₂ : y₁ ∈ F₂.carrier := hy_eq ▸ hy₂_F₂
  have hc2_1 : (F₁.vertices.erase v).card = 2 := by
    rw [Finset.card_erase_of_mem hvF₁, hSimp.facet_card_eq F₁]
  obtain ⟨p₁, p₂, _, her1⟩ := Finset.card_eq_two.mp hc2_1
  have hp₁_F₁ : p₁ ∈ F₁.vertices := Finset.erase_subset v _ (by rw [her1]; simp)
  have hp₂_F₁ : p₂ ∈ F₁.vertices := Finset.erase_subset v _ (by rw [her1]; simp)
  have hp₁_ne : p₁ ≠ v := (Finset.mem_erase.mp (by rw [her1]; simp)).1
  have hp₂_ne : p₂ ≠ v := (Finset.mem_erase.mp (by rw [her1]; simp)).1
  have hF₁_eq : F₁.vertices = {v, p₁, p₂} := by rw [← Finset.insert_erase hvF₁, her1]
  obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hws, hπ_y1_comb⟩ := hπ_facet_conv F₁ hF₁_eq y₁ hy₁_F₁
  change πProj y₁ = w₀ • πProj v.1 + w₁ • πProj p₁.1 + w₂ • πProj p₂.1 at hπ_y1_comb
  have hw₁_pos : 0 < w₁ := by
    rcases hw₁.eq_or_lt with rfl | hp
    · exfalso
      have hrel : δ_m • u_s = w₂ • (πProj p₂.1 - πProj v.1) := by
        have h := congrArg (· - πProj v.1) (hπ_y₁.symm.trans hπ_y1_comb)
        rw [add_sub_cancel_left] at h; rw [h]
        calc (w₀ • πProj v.1 + (0 : ℝ) • πProj p₁.1 + w₂ • πProj p₂.1) - πProj v.1
            = (w₀ • πProj v.1 + (0 : ℝ) • πProj p₁.1 + w₂ • πProj p₂.1) -
                (w₀ + 0 + w₂) • πProj v.1 := by rw [hws, one_smul]
          _ = w₂ • (πProj p₂.1 - πProj v.1) := by module
      have hin := congrArg (fun q ↦ ⟪ξ, q⟫) hrel
      rw [inner_smul_right, hu_orth, mul_zero, inner_smul_right, inner_sub_right] at hin
      have hne_val : ⟪ξ, πProj p₂.1⟫ - ⟪ξ, πProj v.1⟫ ≠ 0 :=
        sub_ne_zero.mpr (hξ_inj p₂ v hp₂_ne)
      have hw₂_0 : w₂ = 0 := (mul_eq_zero.mp hin.symm).resolve_right hne_val
      rw [hw₂_0, zero_smul] at hrel
      have hn := congrArg norm hrel
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδm_pos, hu_n, mul_one, norm_zero] at hn
      linarith
    · exact hp
  have hw₂_pos : 0 < w₂ := by
    rcases hw₂.eq_or_lt with rfl | hp
    · exfalso
      have hrel : δ_m • u_s = w₁ • (πProj p₁.1 - πProj v.1) := by
        have h := congrArg (· - πProj v.1) (hπ_y₁.symm.trans hπ_y1_comb)
        rw [add_sub_cancel_left] at h; rw [h]
        calc (w₀ • πProj v.1 + w₁ • πProj p₁.1 + (0 : ℝ) • πProj p₂.1) - πProj v.1
            = (w₀ • πProj v.1 + w₁ • πProj p₁.1 + (0 : ℝ) • πProj p₂.1) -
                (w₀ + w₁ + 0) • πProj v.1 := by rw [hws, one_smul]
          _ = w₁ • (πProj p₁.1 - πProj v.1) := by module
      have hin := congrArg (fun q ↦ ⟪ξ, q⟫) hrel
      rw [inner_smul_right, hu_orth, mul_zero, inner_smul_right, inner_sub_right] at hin
      have hne_val : ⟪ξ, πProj p₁.1⟫ - ⟪ξ, πProj v.1⟫ ≠ 0 :=
        sub_ne_zero.mpr (hξ_inj p₁ v hp₁_ne)
      have hw₁_0 : w₁ = 0 := (mul_eq_zero.mp hin.symm).resolve_right hne_val
      linarith
    · exact hp
  have hdv_d : 0 < denom v.1 := hε_pos.trans_le (hdenom_ge v.1 v.2.1)
  have hdp1_d : 0 < denom p₁.1 := hε_pos.trans_le (hdenom_ge p₁.1 p₁.2.1)
  have hdp2_d : 0 < denom p₂.1 := hε_pos.trans_le (hdenom_ge p₂.1 p₂.2.1)
  obtain ⟨_, hα₀_nn, _, hα₁_pos, hα₂_pos, hα_sum, hπ_z0⟩ :=
    perspective_pullback_three (z₀ := z₀) (b₀ := b₀) (n₀ := nOf F₀)
      (x₀ := v.1) (x₁ := p₁.1) (x₂ := p₂.1) (c₀ := w₀) (c₁ := w₁) (c₂ := w₂)
      hε_pos hw₀ hw₁_pos hw₂_pos hdv_d hdp1_d hdp2_d
  set W_tot := w₀ / denom v.1 + w₁ / denom p₁.1 + w₂ / denom p₂.1
  set α₀ := (w₀ / denom v.1) / W_tot
  set α₁ := (w₁ / denom p₁.1) / W_tot
  set α₂ := (w₂ / denom p₂.1) / W_tot
  let z_pull : Euc 3 := α₀ • v.1 + α₁ • p₁.1 + α₂ • p₂.1
  have hz_F₁ : z_pull ∈ F₁.carrier := by
    let wt3 : Fin 3 → ℝ := ![α₀, α₁, α₂]
    let pt3 : Fin 3 → Euc 3 := ![v.1, p₁.1, p₂.1]
    have hcm := F₁.convex.sum_mem (t := Finset.univ) (w := wt3) (z := pt3)
      (fun i _ ↦ by fin_cases i; exact hα₀_nn; exact hα₁_pos.le; exact hα₂_pos.le)
      (by simpa [Fin.sum_univ_three, wt3, add_assoc] using hα_sum)
      (fun i _ ↦ by
        fin_cases i
        · exact (F₁.mem_vertices_iff v).mp hvF₁
        · exact (F₁.mem_vertices_iff p₁).mp hp₁_F₁
        · exact (F₁.mem_vertices_iff p₂).mp hp₂_F₁)
    simpa [Fin.sum_univ_three, wt3, pt3, z_pull, add_assoc] using hcm
  have hπ_z : πProj z_pull = πProj y₁ := by
    rw [hπ_y1_comb]
    dsimp only [πProj, denom, z_pull]
    refine hπ_z0.trans ?_
    rw [hws, div_one, div_one, div_one]
  have hz_eq_y₁ : z_pull = y₁ := hπ_inj F₁ F₁ hF₁ hF₁ z_pull hz_F₁ y₁ hy₁_F₁ hπ_z
  have hz_F₂ : z_pull ∈ F₂.carrier := hz_eq_y₁.symm ▸ hy₁_F₂
  have hon_z := (hn_spec F₂).2.2.1 z_pull hz_F₂
  have hsz : z_pull - c_in = α₀ • (v.1 - c_in) + α₁ • (p₁.1 - c_in) + α₂ • (p₂.1 - c_in) := by
    dsimp [z_pull]
    calc (α₀ • v.1 + α₁ • p₁.1 + α₂ • p₂.1) - c_in
        = (α₀ • v.1 + α₁ • p₁.1 + α₂ • p₂.1) - (α₀ + α₁ + α₂) • c_in := by rw [hα_sum, one_smul]
      _ = _ := by module
  rw [hsz, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
    inner_smul_right] at hon_z
  have htop_z := convex_three_eq_top hα₀_nn hα₁_pos.le hα₂_pos.le hα_sum
    ((hn_spec F₂).2.2.2.1 v.1 v.2.1) ((hn_spec F₂).2.2.2.1 p₁.1 p₁.2.1)
    ((hn_spec F₂).2.2.2.1 p₂.1 p₂.2.1) hon_z
  have hp₁_F₂ : p₁ ∈ F₂.vertices :=
    (F₂.mem_vertices_iff p₁).mpr ((hn_spec F₂).2.2.2.2 p₁.1 p₁.2.1 (htop_z.2.1 hα₁_pos))
  have hp₂_F₂ : p₂ ∈ F₂.vertices :=
    (F₂.mem_vertices_iff p₂).mpr ((hn_spec F₂).2.2.2.2 p₂.1 p₂.2.1 (htop_z.2.2 hα₂_pos))
  have hsub12 : F₁.vertices ⊆ F₂.vertices := by
    rw [hF₁_eq]
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw1
    · exact hvF₂
    · rcases Finset.mem_insert.mp hw1 with rfl | hw2
      · exact hp₁_F₂
      · rw [Finset.mem_singleton.mp hw2]; exact hp₂_F₂
  have hv_eq12 : F₁.vertices = F₂.vertices :=
    Finset.eq_of_subset_of_card_le hsub12 (by rw [hSimp.facet_card_eq F₂, hSimp.facet_card_eq F₁])
  exact ConvexPolytope.Facet.ext (by
    rw [F₁.carrier_eq_convexHull_vertices, F₂.carrier_eq_convexHull_vertices, hv_eq12])

-- tier: T2
private theorem simplicial_polytope3_ray_bijection (P : ConvexPolytope 3)
    (hSimp : IsSimplicialPolytope P)
    (F₀ : P.Facet) (c_in b₀ z₀ ξ ξ_perp : Euc 3) (ε : ℝ)
    (nOf : P.Facet → Euc 3) (dOf : P.Facet → ℝ)
    (hε_pos : 0 < ε)
    (hn_spec : ∀ F : P.Facet,
      ‖nOf F‖ = 1 ∧ 0 < dOf F ∧
      (∀ y ∈ F.carrier, ⟪nOf F, y - c_in⟫ = dOf F) ∧
      (∀ y ∈ P.carrier, ⟪nOf F, y - c_in⟫ ≤ dOf F) ∧
      (∀ y ∈ P.carrier, ⟪nOf F, y - c_in⟫ = dOf F → y ∈ F.carrier))
    (hvert_in_erase : ∀ v : P.Vertex, ∃ F ∈ P.facets.erase F₀, v ∈ F.vertices)
    (hdenom_ge : ∀ x ∈ P.carrier, ε ≤ ε - ⟪nOf F₀, x - b₀⟫)
    (hπ_props :
      let n₀ := nOf F₀
      let denom := fun x : Euc 3 ↦ ε - ⟪n₀, x - b₀⟫
      let πProj := fun x : Euc 3 ↦ z₀ + (ε / denom x) • (x - z₀)
      (∀ x ∈ P.carrier, ⟪n₀, πProj x - b₀⟫ = 0 ∧ πProj x ∈ F₀.carrier) ∧
      (∀ x ∈ F₀.carrier, πProj x = x) ∧
      (∀ v : P.Vertex, v ∉ F₀.vertices →
        ∀ F ∈ P.facets.erase F₀, ⟪nOf F, πProj v.1 - c_in⟫ < dOf F) ∧
      (∀ (F₁ F₂ : P.Facet), F₁ ∈ P.facets.erase F₀ → F₂ ∈ P.facets.erase F₀ →
        ∀ x₁ ∈ F₁.carrier, ∀ x₂ ∈ F₂.carrier, πProj x₁ = πProj x₂ → x₁ = x₂))
    (hπ_surj :
      let denom := fun x : Euc 3 ↦ ε - ⟪nOf F₀, x - b₀⟫
      let πProj := fun x : Euc 3 ↦ z₀ + (ε / denom x) • (x - z₀)
      ∀ y ∈ F₀.carrier, ∃ F ∈ P.facets.erase F₀, ∃ x ∈ F.carrier, πProj x = y)
    (hπ_facet_conv :
      let denom := fun x : Euc 3 ↦ ε - ⟪nOf F₀, x - b₀⟫
      let πProj := fun x : Euc 3 ↦ z₀ + (ε / denom x) • (x - z₀)
      ∀ (F : P.Facet) {v a b : P.Vertex},
        F.vertices = {v, a, b} → ∀ x ∈ F.carrier,
        ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
          πProj x = w₀ • πProj v.1 + w₁ • πProj a.1 + w₂ • πProj b.1)
    (hξp_norm : ‖ξ_perp‖ = 1)
    (hξ_orth : ⟪ξ, ξ_perp⟫ = 0)
    (hπ_diff_H0 :
      let denom := fun x : Euc 3 ↦ ε - ⟪nOf F₀, x - b₀⟫
      let πProj := fun x : Euc 3 ↦ z₀ + (ε / denom x) • (x - z₀)
      ∀ u w : P.Vertex, πProj u.1 - πProj w.1 ∈ (Submodule.span ℝ ({nOf F₀} : Set (Euc 3)))ᗮ)
    (hξ_inj :
      let denom := fun x : Euc 3 ↦ ε - ⟪nOf F₀, x - b₀⟫
      let πProj := fun x : Euc 3 ↦ z₀ + (ε / denom x) • (x - z₀)
      ∀ u w : P.Vertex, u ≠ w → ⟪ξ, πProj u.1⟫ ≠ ⟪ξ, πProj w.1⟫)
    (hunit_orth_ξ :
      ∀ w ∈ (Submodule.span ℝ ({nOf F₀} : Set (Euc 3)))ᗮ, ‖w‖ = 1 → ⟪ξ, w⟫ = 0 →
        w = ξ_perp ∨ w = -ξ_perp) :
    let n₀ := nOf F₀
    let denom := fun x : Euc 3 ↦ ε - ⟪n₀, x - b₀⟫
    let πProj := fun x : Euc 3 ↦ z₀ + (ε / denom x) • (x - z₀)
    let hVal := fun v : P.Vertex ↦ ⟪ξ, πProj v.1⟫
    let IsSignChange := fun (v : P.Vertex) (F : P.Facet) ↦
      v ∈ F.vertices ∧ (∃ a ∈ F.vertices, hVal a < hVal v) ∧ (∃ b ∈ F.vertices, hVal v < hVal b)
    (∀ F ∈ P.facets.erase F₀,
      (Finset.univ.filter (fun v : P.Vertex ↦ IsSignChange v F)).card = 1) ∧
    ∃ rayOf : ∀ (v : P.Vertex) (F : P.Facet), F ∈ P.facets.erase F₀ → IsSignChange v F → Bool,
      (∀ (v : P.Vertex) (F : P.Facet) (hF : F ∈ P.facets.erase F₀) (hsc : IsSignChange v F),
        ∃ x ∈ F.carrier, ∃ δ : ℝ, 0 < δ ∧
          πProj x = πProj v.1 + δ • (if rayOf v F hF hsc then ξ_perp else -ξ_perp)) ∧
      (∀ (v : P.Vertex) (F₁ F₂ : P.Facet)
          (hF₁ : F₁ ∈ P.facets.erase F₀) (hF₂ : F₂ ∈ P.facets.erase F₀)
          (hsc₁ : IsSignChange v F₁) (hsc₂ : IsSignChange v F₂),
        rayOf v F₁ hF₁ hsc₁ = rayOf v F₂ hF₂ hsc₂ → F₁ = F₂) ∧
      (∀ (v : P.Vertex) (s : Bool),
        (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
          πProj v.1 + δ • (if s then ξ_perp else -ξ_perp) ∈ F₀.carrier) →
        ∃ (F : P.Facet) (hF : F ∈ P.facets.erase F₀) (hsc : IsSignChange v F),
          rayOf v F hF hsc = s) := by
  dsimp only
  let n₀ := nOf F₀
  let denom (x : Euc 3) : ℝ := ε - ⟪n₀, x - b₀⟫
  let πProj (x : Euc 3) : Euc 3 := z₀ + (ε / denom x) • (x - z₀)
  let H₀_dir := (Submodule.span ℝ ({n₀} : Set (Euc 3)))ᗮ
  let hVal (v : P.Vertex) : ℝ := ⟪ξ, πProj v.1⟫
  let IsSignChange (v : P.Vertex) (F : P.Facet) : Prop :=
    v ∈ F.vertices ∧ (∃ a ∈ F.vertices, hVal a < hVal v) ∧ (∃ b ∈ F.vertices, hVal v < hVal b)
  have hcount_per_facet : ∀ F ∈ P.facets.erase F₀,
      (Finset.univ.filter (fun v : P.Vertex ↦ IsSignChange v F)).card = 1 := by
    intro F _
    have hc3 := hSimp.facet_card_eq F
    obtain ⟨x₀, x₁, x₂, hx01, hx02, hx12, hF_raw⟩ := Finset.card_eq_three.mp hc3
    have hsort3 : ∃ q₀ q₁ q₂ : P.Vertex,
        ({q₀, q₁, q₂} : Finset P.Vertex) = {x₀, x₁, x₂} ∧
        hVal q₀ < hVal q₁ ∧ hVal q₁ < hVal q₂ := by
      have hne01 : hVal x₀ ≠ hVal x₁ := hξ_inj x₀ x₁ hx01
      have hne02 : hVal x₀ ≠ hVal x₂ := hξ_inj x₀ x₂ hx02
      have hne12 : hVal x₁ ≠ hVal x₂ := hξ_inj x₁ x₂ hx12
      rcases lt_or_gt_of_ne hne01 with h01 | h10 <;>
        rcases lt_or_gt_of_ne hne02 with h02 | h20 <;>
        rcases lt_or_gt_of_ne hne12 with h12 | h21
      · exact ⟨x₀, x₁, x₂, rfl, h01, h12⟩
      · exact ⟨x₀, x₂, x₁, by ext; simp [or_comm], h02, h21⟩
      · exfalso; linarith
      · exact ⟨x₂, x₀, x₁, by ext; simp [or_comm, or_left_comm], h20, h01⟩
      · exact ⟨x₁, x₀, x₂, by ext; simp [or_left_comm], h10, h02⟩
      · exfalso; linarith
      · exact ⟨x₁, x₂, x₀, by ext; simp [or_comm, or_left_comm], h12, h20⟩
      · exact ⟨x₂, x₁, x₀, by ext; simp [or_comm, or_left_comm], h21, h10⟩
    obtain ⟨q₀, q₁, q₂, hq_set, h01_lt, h12_lt⟩ := hsort3
    have hF_set : F.vertices = {q₀, q₁, q₂} := hF_raw.trans hq_set.symm
    have hfilt_eq : Finset.univ.filter (fun v : P.Vertex ↦ IsSignChange v F) = {q₁} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hvF, ⟨a, haF, ha_lt⟩, ⟨b, hbF, hb_gt⟩⟩
        rw [hF_set] at hvF haF hbF
        rcases Finset.mem_insert.mp hvF with rfl | hv1
        · exfalso
          rcases Finset.mem_insert.mp haF with rfl | ha1
          · exact lt_irrefl _ ha_lt
          · rcases Finset.mem_insert.mp ha1 with rfl | ha2
            · linarith
            · rw [Finset.mem_singleton.mp ha2] at ha_lt; linarith
        · rcases Finset.mem_insert.mp hv1 with rfl | hv2
          · rfl
          · exfalso
            rw [Finset.mem_singleton.mp hv2] at hb_gt
            rcases Finset.mem_insert.mp hbF with rfl | hb1
            · linarith
            · rcases Finset.mem_insert.mp hb1 with rfl | hb2
              · linarith
              · rw [Finset.mem_singleton.mp hb2] at hb_gt; exact lt_irrefl _ hb_gt
      · rintro rfl
        exact ⟨by rw [hF_set]; simp,
          ⟨q₀, by rw [hF_set]; simp, h01_lt⟩,
          ⟨q₂, by rw [hF_set]; simp, h12_lt⟩⟩
    rw [hfilt_eq, Finset.card_singleton]
  have hπ_contOn : ContinuousOn πProj P.carrier := by
    refine continuousOn_const.add
      (ContinuousOn.smul (f := fun x ↦ ε / denom x) (g := fun x ↦ x - z₀)
        ?_ (continuousOn_id.sub continuousOn_const))
    refine continuousOn_const.div ?_ (fun x hx ↦ (hε_pos.trans_le (hdenom_ge x hx)).ne')
    exact continuousOn_const.sub
      (continuousOn_const.inner (continuousOn_id.sub continuousOn_const))
  have hex_local_facet : ∀ (v : P.Vertex) (w : Euc 3), ‖w‖ = 1 →
      (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → πProj v.1 + δ • w ∈ F₀.carrier) →
      ∃ F ∈ P.facets.erase F₀, v ∈ F.vertices ∧
        ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
          ∃ a ∈ F.vertices, ∃ b ∈ F.vertices, a ≠ v ∧ b ≠ v ∧ a ≠ b ∧
            (w = c₁ • (πProj a.1 - πProj v.1) + c₂ • (πProj b.1 - πProj v.1) ∨
              ∃ d : ℝ, 0 < d ∧ w = d • (πProj a.1 - πProj v.1)) := by
    intro v w hnw ⟨δ₀, hδ₀_pos, hray_F0⟩
    let BadF := (P.facets.erase F₀).filter (fun F ↦ v ∉ F.vertices)
    let K_bad : Set (Euc 3) := ⋃ F ∈ BadF, πProj '' F.carrier
    have hK_closed : IsClosed K_bad :=
      isClosed_biUnion_finset fun F _ ↦
        (F.isCompact.image_of_continuousOn (hπ_contOn.mono F.subset_carrier)).isClosed
    have hv_not_K : πProj v.1 ∉ K_bad := by
      intro hvK
      obtain ⟨F, hF_bad, x, hxF, hx_eq⟩ := Set.mem_iUnion₂.mp hvK
      obtain ⟨F_v, hFv_er, hv_Fv⟩ := hvert_in_erase v
      have hF_er : F ∈ P.facets.erase F₀ := (Finset.mem_filter.mp hF_bad).1
      have hv_notF : v ∉ F.vertices := (Finset.mem_filter.mp hF_bad).2
      have hxeq := hπ_props.2.2.2 F F_v hF_er hFv_er x hxF v.1
        ((F_v.mem_vertices_iff v).mp hv_Fv) hx_eq
      exact hv_notF ((F.mem_vertices_iff v).mpr (hxeq ▸ hxF))
    obtain ⟨r_sep, hr_sep_pos, hball_disj⟩ :=
      Metric.mem_nhds_iff.mp (hK_closed.isOpen_compl.mem_nhds hv_not_K)
    set δ : ℝ := min δ₀ (r_sep / 2)
    have hδ_pos : 0 < δ := lt_min hδ₀_pos (half_pos hr_sep_pos)
    have hy_F0 : πProj v.1 + δ • w ∈ F₀.carrier := hray_F0 δ hδ_pos (min_le_left _ _)
    obtain ⟨F, hF_er, x_s, hxs_F, hπ_xs⟩ := hπ_surj _ hy_F0
    change πProj x_s = πProj v.1 + δ • w at hπ_xs
    have hv_in_F : v ∈ F.vertices := by
      by_contra hv_not
      have hm_K : πProj x_s ∈ K_bad :=
        Set.mem_iUnion₂.mpr ⟨F, Finset.mem_filter.mpr ⟨hF_er, hv_not⟩, ⟨x_s, hxs_F, rfl⟩⟩
      rw [hπ_xs] at hm_K
      have hm_ball : πProj v.1 + δ • w ∈ Metric.ball (πProj v.1) r_sep := by
        rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos hδ_pos, hnw, mul_one]
        exact (min_le_right δ₀ (r_sep / 2)).trans_lt (half_lt_self hr_sep_pos)
      exact hball_disj hm_ball hm_K
    have hc2_er : (F.vertices.erase v).card = 2 := by
      rw [Finset.card_erase_of_mem hv_in_F, hSimp.facet_card_eq F]
    obtain ⟨a, b, hab_ne, her_eq⟩ := Finset.card_eq_two.mp hc2_er
    have ha_er : a ∈ F.vertices.erase v := by rw [her_eq]; simp
    have hb_er : b ∈ F.vertices.erase v := by rw [her_eq]; simp
    have ha_F : a ∈ F.vertices := Finset.erase_subset v _ ha_er
    have hb_F : b ∈ F.vertices := Finset.erase_subset v _ hb_er
    have ha_ne : a ≠ v := (Finset.mem_erase.mp ha_er).1
    have hb_ne : b ≠ v := (Finset.mem_erase.mp hb_er).1
    have hFv_eq : F.vertices = {v, a, b} := by rw [← Finset.insert_erase hv_in_F, her_eq]
    obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, hcomb⟩ := hπ_facet_conv F hFv_eq x_s hxs_F
    change πProj x_s = w₀ • πProj v.1 + w₁ • πProj a.1 + w₂ • πProj b.1 at hcomb
    rw [hπ_xs] at hcomb
    have hdw : δ • w = w₁ • (πProj a.1 - πProj v.1) + w₂ • (πProj b.1 - πProj v.1) := by
      have h1 : (w₀ • πProj v.1 + w₁ • πProj a.1 + w₂ • πProj b.1) - πProj v.1 =
          w₁ • (πProj a.1 - πProj v.1) + w₂ • (πProj b.1 - πProj v.1) := by
        calc (w₀ • πProj v.1 + w₁ • πProj a.1 + w₂ • πProj b.1) - πProj v.1
            = (w₀ • πProj v.1 + w₁ • πProj a.1 + w₂ • πProj b.1) -
                (w₀ + w₁ + w₂) • πProj v.1 := by rw [hw_sum, one_smul]
          _ = _ := by module
      rw [← hcomb, add_sub_cancel_left] at h1
      exact h1
    have hw_eq_c : w = (w₁ / δ) • (πProj a.1 - πProj v.1) + (w₂ / δ) • (πProj b.1 - πProj v.1) := by
      have hm := congrArg (δ⁻¹ • ·) hdw
      rw [inv_smul_smul₀ hδ_pos.ne', smul_add, smul_smul, smul_smul] at hm
      simpa [div_eq_inv_mul] using hm
    refine ⟨F, hF_er, hv_in_F, ?_⟩
    rcases hw₁.eq_or_lt with rfl | hw₁_pos
    · rcases hw₂.eq_or_lt with rfl | hw₂_pos
      · exfalso; simp at hw_eq_c; rw [hw_eq_c, norm_zero] at hnw; norm_num at hnw
      · exact ⟨1, 1, zero_lt_one, zero_lt_one, b, hb_F, a, ha_F, hb_ne, ha_ne, hab_ne.symm,
          Or.inr ⟨w₂ / δ, div_pos hw₂_pos hδ_pos, by simpa using hw_eq_c⟩⟩
    · rcases hw₂.eq_or_lt with rfl | hw₂_pos
      · exact ⟨1, 1, zero_lt_one, zero_lt_one, a, ha_F, b, hb_F, ha_ne, hb_ne, hab_ne,
          Or.inr ⟨w₁ / δ, div_pos hw₁_pos hδ_pos, by simpa using hw_eq_c⟩⟩
      · exact ⟨w₁ / δ, w₂ / δ, div_pos hw₁_pos hδ_pos, div_pos hw₂_pos hδ_pos,
          a, ha_F, b, hb_F, ha_ne, hb_ne, hab_ne, Or.inl hw_eq_c⟩
  have hsign_gives_ray : ∀ (v : P.Vertex) (F : P.Facet),
      F ∈ P.facets.erase F₀ → IsSignChange v F →
      ∃! s : Bool,
        ∃ x ∈ F.carrier, ∃ a ∈ F.vertices, ∃ b ∈ F.vertices,
          ∃ μ₀ μ₁ μ₂ : ℝ, 0 < μ₀ ∧ 0 < μ₁ ∧ 0 < μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
            x = μ₀ • v.1 + μ₁ • a.1 + μ₂ • b.1 ∧
            ∃ δ : ℝ, 0 < δ ∧
              πProj x = πProj v.1 + δ • (if s then ξ_perp else -ξ_perp) := by
    intro v F hF_er ⟨hvF, ⟨a, haF, ha_lt⟩, ⟨b, hbF, hb_gt⟩⟩
    have ha_ne_v : a ≠ v := fun h ↦ ha_lt.ne (congrArg hVal h)
    set da := hVal v - hVal a
    set db := hVal b - hVal v
    have hda_pos : 0 < da := sub_pos.mpr ha_lt
    have hdb_pos : 0 < db := sub_pos.mpr hb_gt
    set q_dir : Euc 3 := db • (πProj a.1 - πProj v.1) + da • (πProj b.1 - πProj v.1)
    have hq_H0 : q_dir ∈ H₀_dir :=
      H₀_dir.add_mem (H₀_dir.smul_mem _ (hπ_diff_H0 a v)) (H₀_dir.smul_mem _ (hπ_diff_H0 b v))
    have hq_orth_ξ : ⟪ξ, q_dir⟫ = 0 := by
      dsimp [q_dir, da, db, hVal]
      simp only [inner_add_right, inner_smul_right, inner_sub_right]
      ring
    have hdv_d : 0 < denom v.1 := hε_pos.trans_le (hdenom_ge v.1 v.2.1)
    have hda_d : 0 < denom a.1 := hε_pos.trans_le (hdenom_ge a.1 a.2.1)
    have hdb_d : 0 < denom b.1 := hε_pos.trans_le (hdenom_ge b.1 b.2.1)
    obtain ⟨hSm_pos, _, hμ₀_pos', hμ₁_pos, hμ₂_pos, hμ_sum1, hπ_pull⟩ :=
      perspective_pullback_three (z₀ := z₀) (b₀ := b₀) (n₀ := n₀)
        (x₀ := v.1) (x₁ := a.1) (x₂ := b.1) (c₀ := 1) (c₁ := db) (c₂ := da)
        hε_pos zero_le_one hdb_pos hda_pos hdv_d hda_d hdb_d
    have hμ₀_pos : 0 < (1 / denom v.1) / (1 / denom v.1 + db / denom a.1 + da / denom b.1) :=
      hμ₀_pos' zero_lt_one
    set W_m := 1 / denom v.1 + db / denom a.1 + da / denom b.1
    set μ₀ := (1 / denom v.1) / W_m
    set μ₁ := (db / denom a.1) / W_m
    set μ₂ := (da / denom b.1) / W_m
    let x_m : Euc 3 := μ₀ • v.1 + μ₁ • a.1 + μ₂ • b.1
    have hx_m_F : x_m ∈ F.carrier := by
      let wt3 : Fin 3 → ℝ := ![μ₀, μ₁, μ₂]
      let pt3 : Fin 3 → Euc 3 := ![v.1, a.1, b.1]
      have hcm := F.convex.sum_mem (t := Finset.univ) (w := wt3) (z := pt3)
        (fun i _ ↦ by fin_cases i <;> exact le_of_lt ‹_›)
        (by simpa [Fin.sum_univ_three, wt3, add_assoc] using hμ_sum1)
        (fun i _ ↦ by
          fin_cases i
          · exact (F.mem_vertices_iff v).mp hvF
          · exact (F.mem_vertices_iff a).mp haF
          · exact (F.mem_vertices_iff b).mp hbF)
      simpa [Fin.sum_univ_three, wt3, pt3, x_m, add_assoc] using hcm
    have hπ_eq_q : πProj x_m = πProj v.1 + (1 / (1 + db + da)) • q_dir := by
      have h1_pos : 0 < 1 + db + da := by positivity
      have hs1 : (1 : ℝ) / (1 + db + da) + db / (1 + db + da) + da / (1 + db + da) = 1 := by
        rw [← add_div, ← add_div, div_self h1_pos.ne']
      dsimp only [πProj, denom, x_m]
      refine hπ_pull.trans ?_
      change (1 / (1 + db + da)) • πProj v.1 + (db / (1 + db + da)) • πProj a.1 +
          (da / (1 + db + da)) • πProj b.1 = πProj v.1 + (1 / (1 + db + da)) • q_dir
      dsimp only [q_dir]
      calc (1 / (1 + db + da)) • πProj v.1 + (db / (1 + db + da)) • πProj a.1 +
              (da / (1 + db + da)) • πProj b.1
          = (1 / (1 + db + da) + db / (1 + db + da) + da / (1 + db + da)) • πProj v.1 +
              (1 / (1 + db + da)) • (db • (πProj a.1 - πProj v.1) +
                da • (πProj b.1 - πProj v.1)) := by
            simp only [div_eq_inv_mul]; module
        _ = _ := by rw [hs1, one_smul]
    have hq_ne0 : q_dir ≠ 0 := by
      intro h0
      have hxm_ne_v : x_m ≠ v.1 := by
        intro heq
        have hlin : (db / denom a.1) • (a.1 - v.1) + (da / denom b.1) • (b.1 - v.1) = 0 := by
          have hm := congrArg (W_m • ·) (sub_eq_zero.mpr heq)
          dsimp [x_m, μ₀, μ₁, μ₂] at hm
          rw [smul_zero, smul_sub, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
            mul_div_cancel₀ _ hSm_pos.ne', mul_div_cancel₀ _ hSm_pos.ne',
            mul_div_cancel₀ _ hSm_pos.ne'] at hm
          calc (db / denom a.1) • (a.1 - v.1) + (da / denom b.1) • (b.1 - v.1)
              = ((1 / denom v.1) • v.1 + (db / denom a.1) • a.1 + (da / denom b.1) • b.1) -
                  W_m • v.1 := by dsimp [W_m]; module
            _ = 0 := hm
        set tot := db / denom a.1 + da / denom b.1
        have htot_pos : 0 < tot := by positivity
        have hv_open : v.1 ∈ openSegment ℝ a.1 b.1 := by
          refine ⟨(db / denom a.1) / tot, (da / denom b.1) / tot, by positivity, by positivity,
            by rw [← add_div, div_self htot_pos.ne'], ?_⟩
          have hm := congrArg (tot⁻¹ • ·) hlin
          rw [smul_zero, smul_add, smul_smul, smul_smul] at hm
          have h1 : (db / denom a.1) / tot + (da / denom b.1) / tot = 1 := by
            rw [← add_div, div_self htot_pos.ne']
          calc ((db / denom a.1) / tot) • a.1 + ((da / denom b.1) / tot) • b.1
              = ((db / denom a.1) / tot + (da / denom b.1) / tot) • v.1 +
                  ((tot⁻¹ * (db / denom a.1)) • (a.1 - v.1) +
                    (tot⁻¹ * (da / denom b.1)) • (b.1 - v.1)) := by
                simp only [div_eq_inv_mul]; module
            _ = v.1 := by rw [h1, one_smul, hm, add_zero]
        exact ha_ne_v (Subtype.ext (v.2.2 a.2.1 b.2.1 hv_open))
      rw [h0, smul_zero, add_zero] at hπ_eq_q
      exact hxm_ne_v (hπ_props.2.2.2 F F hF_er hF_er x_m hx_m_F v.1
        ((F.mem_vertices_iff v).mp hvF) hπ_eq_q)
    have hq_pos : 0 < ‖q_dir‖ := norm_pos_iff.mpr hq_ne0
    set u_q : Euc 3 := ‖q_dir‖⁻¹ • q_dir
    have huq_H0 : u_q ∈ H₀_dir := H₀_dir.smul_mem _ hq_H0
    have huq_n : ‖u_q‖ = 1 := by
      dsimp [u_q]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq_pos),
        inv_mul_cancel₀ hq_pos.ne']
    have huq_orth : ⟪ξ, u_q⟫ = 0 := by
      dsimp [u_q]; rw [inner_smul_right, hq_orth_ξ, mul_zero]
    have hpm := hunit_orth_ξ u_q huq_H0 huq_n huq_orth
    have hπ_xm : πProj x_m = πProj v.1 + (‖q_dir‖ / (1 + db + da)) • u_q := by
      rw [hπ_eq_q]; dsimp [u_q]; rw [smul_smul]; field_simp [hq_pos.ne']
    have hno_both : ∀ (x₁ x₂ : Euc 3), x₁ ∈ F.carrier → x₂ ∈ F.carrier →
        ∀ δ₁ : ℝ, 0 < δ₁ → ∀ δ₂ : ℝ, 0 < δ₂ →
          πProj x₁ = πProj v.1 + δ₁ • ξ_perp →
          πProj x₂ = πProj v.1 + δ₂ • (-ξ_perp) → False := by
      intro x₁ x₂ hx₁ hx₂ δ₁ hδ₁ δ₂ hδ₂ hp₁ hp₂
      have hd1_pos : 0 < denom x₁ := hε_pos.trans_le (hdenom_ge x₁ (F.subset_carrier hx₁))
      have hd2_pos : 0 < denom x₂ := hε_pos.trans_le (hdenom_ge x₂ (F.subset_carrier hx₂))
      obtain ⟨_, hμ1_0, hμ2_0, hμ12_s, hπ_mid0⟩ :=
        perspective_pullback_two (z₀ := z₀) (b₀ := b₀) (n₀ := n₀)
          (x₀ := x₁) (x₁ := x₂) (c₀ := δ₂) (c₁ := δ₁) hε_pos hδ₂ hδ₁ hd1_pos hd2_pos
      set w₁ := (δ₂ / denom x₁) / (δ₂ / denom x₁ + δ₁ / denom x₂)
      set w₂ := (δ₁ / denom x₂) / (δ₂ / denom x₁ + δ₁ / denom x₂)
      let x_mid : Euc 3 := w₁ • x₁ + w₂ • x₂
      have hx_mid_F : x_mid ∈ F.carrier := F.convex hx₁ hx₂ hμ1_0.le hμ2_0.le hμ12_s
      have hπ_mid : πProj x_mid = πProj v.1 := by
        have hd_sum_pos : 0 < δ₂ + δ₁ := by positivity
        have hs1 : δ₂ / (δ₂ + δ₁) + δ₁ / (δ₂ + δ₁) = 1 := by
          rw [← add_div, div_self hd_sum_pos.ne']
        dsimp only [πProj, denom, x_mid]
        refine hπ_mid0.trans ?_
        change (δ₂ / (δ₂ + δ₁)) • πProj x₁ + (δ₁ / (δ₂ + δ₁)) • πProj x₂ = πProj v.1
        rw [hp₁, hp₂]
        have hc : δ₂ / (δ₂ + δ₁) * δ₁ = δ₁ / (δ₂ + δ₁) * δ₂ := by ring
        calc (δ₂ / (δ₂ + δ₁)) • (πProj v.1 + δ₁ • ξ_perp) +
                (δ₁ / (δ₂ + δ₁)) • (πProj v.1 + δ₂ • -ξ_perp)
            = (δ₂ / (δ₂ + δ₁) + δ₁ / (δ₂ + δ₁)) • πProj v.1 +
                ((δ₂ / (δ₂ + δ₁) * δ₁) • ξ_perp - (δ₁ / (δ₂ + δ₁) * δ₂) • ξ_perp) := by
              simp only [smul_neg]; module
          _ = πProj v.1 := by rw [hs1, one_smul, hc, sub_self, add_zero]
      have hx_eq_v : x_mid = v.1 :=
        hπ_props.2.2.2 F F hF_er hF_er x_mid hx_mid_F v.1 ((F.mem_vertices_iff v).mp hvF) hπ_mid
      have hv_open : v.1 ∈ openSegment ℝ x₁ x₂ := ⟨w₁, w₂, hμ1_0, hμ2_0, hμ12_s, hx_eq_v⟩
      have hx1_eq_v : x₁ = v.1 :=
        v.2.2 (F.subset_carrier hx₁) (F.subset_carrier hx₂) hv_open
      rw [hx1_eq_v] at hp₁
      have hdiff0 : πProj v.1 + δ₁ • ξ_perp - πProj v.1 = 0 := by rw [← hp₁, sub_self]
      rw [add_sub_cancel_left] at hdiff0
      have hn0_f := congrArg norm hdiff0
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ₁, hξp_norm, mul_one, norm_zero] at hn0_f
      linarith
    rcases hpm with hpos_q | hneg_q
    · refine ⟨true, ⟨x_m, hx_m_F, a, haF, b, hbF, μ₀, μ₁, μ₂,
        hμ₀_pos, hμ₁_pos, hμ₂_pos, hμ_sum1, rfl,
        ‖q_dir‖ / (1 + db + da), by positivity, by simpa [hpos_q] using hπ_xm⟩, ?_⟩
      intro s hs
      cases s
      · exfalso
        obtain ⟨x₂, hx₂, _, _, _, _, _, _, _, _, _, _, _, _, δ₂, hδ₂, hp₂⟩ := hs
        exact hno_both x_m x₂ hx_m_F hx₂ (‖q_dir‖ / (1 + db + da)) (by positivity) δ₂ hδ₂
          (hpos_q ▸ hπ_xm) hp₂
      · rfl
    · refine ⟨false, ⟨x_m, hx_m_F, a, haF, b, hbF, μ₀, μ₁, μ₂,
        hμ₀_pos, hμ₁_pos, hμ₂_pos, hμ_sum1, rfl,
        ‖q_dir‖ / (1 + db + da), by positivity, by simpa [hneg_q] using hπ_xm⟩, ?_⟩
      intro s hs
      cases s
      · rfl
      · exfalso
        obtain ⟨x₁, hx₁, _, _, _, _, _, _, _, _, _, _, _, _, δ₁, hδ₁, hp₁⟩ := hs
        exact hno_both x₁ x_m hx₁ hx_m_F δ₁ hδ₁ (‖q_dir‖ / (1 + db + da)) (by positivity)
          hp₁ (hneg_q ▸ hπ_xm)
  have hray_gives_sign : ∀ (v : P.Vertex) (s : Bool),
      (let u_s := if s then ξ_perp else -ξ_perp
        ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → πProj v.1 + δ • u_s ∈ F₀.carrier) →
      ∃ (F : P.Facet) (hF_er : F ∈ P.facets.erase F₀) (hsc : IsSignChange v F),
        (hsign_gives_ray v F hF_er hsc).choose = s := by
    intro v s hray
    set u_s := if s then ξ_perp else -ξ_perp
    have hu_n : ‖u_s‖ = 1 := by dsimp [u_s]; cases s <;> simp [hξp_norm]
    have hu_orth : ⟪ξ, u_s⟫ = 0 := by dsimp [u_s]; cases s <;> simp [hξ_orth]
    obtain ⟨F, hF_er, hvF, c₁, c₂, hc₁, hc₂, a, haF, b, hbF, ha_ne, _, _, hcone_or_ray⟩ :=
      hex_local_facet v u_s hu_n hray
    rcases hcone_or_ray with hcone | ⟨d, hd_pos, hpar⟩
    · have hin := congrArg (fun q ↦ ⟪ξ, q⟫) hcone
      rw [hu_orth, inner_add_right, inner_smul_right, inner_smul_right,
        inner_sub_right, inner_sub_right] at hin
      have hsc : IsSignChange v F := by
        rcases lt_or_gt_of_ne (hξ_inj a v ha_ne) with ha_lt | ha_gt
        · have hb_gt : hVal v < hVal b := by
            have h1 : c₁ * (⟪ξ, πProj a.1⟫ - ⟪ξ, πProj v.1⟫) < 0 :=
              mul_neg_of_pos_of_neg hc₁ (sub_neg.mpr ha_lt)
            have h2 : 0 < c₂ * (hVal b - hVal v) := by dsimp [hVal]; linarith only [hin, h1]
            exact sub_pos.mp ((mul_pos_iff_of_pos_left hc₂).mp h2)
          exact ⟨hvF, ⟨a, haF, ha_lt⟩, ⟨b, hbF, hb_gt⟩⟩
        · have hb_lt : hVal b < hVal v := by
            have h1 : 0 < c₁ * (⟪ξ, πProj a.1⟫ - ⟪ξ, πProj v.1⟫) :=
              mul_pos hc₁ (sub_pos.mpr ha_gt)
            have h2 : c₂ * (hVal b - hVal v) < 0 := by dsimp [hVal]; linarith only [hin, h1]
            have hbv_neg : hVal b - hVal v < 0 := by
              by_contra hnn; push Not at hnn; linarith [mul_nonneg hc₂.le hnn]
            exact sub_neg.mp hbv_neg
          exact ⟨hvF, ⟨b, hbF, hb_lt⟩, ⟨a, haF, ha_gt⟩⟩
      refine ⟨F, hF_er, hsc, ?_⟩
      symm
      apply (hsign_gives_ray v F hF_er hsc).choose_spec.2
      have hdv : 0 < denom v.1 := hε_pos.trans_le (hdenom_ge v.1 v.2.1)
      have hda : 0 < denom a.1 := hε_pos.trans_le (hdenom_ge a.1 a.2.1)
      have hdb : 0 < denom b.1 := hε_pos.trans_le (hdenom_ge b.1 b.2.1)
      obtain ⟨_, _, hμ₀_p, hμ₁_pos, hμ₂_pos, hμ_s, hπ_xc0⟩ :=
        perspective_pullback_three (z₀ := z₀) (b₀ := b₀) (n₀ := n₀)
          (x₀ := v.1) (x₁ := a.1) (x₂ := b.1) (c₀ := 1) (c₁ := c₁) (c₂ := c₂)
          hε_pos zero_le_one hc₁ hc₂ hdv hda hdb
      have hμ₀_pos := hμ₀_p zero_lt_one
      set W_c := 1 / denom v.1 + c₁ / denom a.1 + c₂ / denom b.1
      set μ₀ := (1 / denom v.1) / W_c
      set μ₁ := (c₁ / denom a.1) / W_c
      set μ₂ := (c₂ / denom b.1) / W_c
      let x_c : Euc 3 := μ₀ • v.1 + μ₁ • a.1 + μ₂ • b.1
      have hxc_F : x_c ∈ F.carrier := by
        let wt3 : Fin 3 → ℝ := ![μ₀, μ₁, μ₂]
        let pt3 : Fin 3 → Euc 3 := ![v.1, a.1, b.1]
        have hcm := F.convex.sum_mem (t := Finset.univ) (w := wt3) (z := pt3)
          (fun i _ ↦ by fin_cases i <;> exact le_of_lt ‹_›)
          (by simpa [Fin.sum_univ_three, wt3, add_assoc] using hμ_s)
          (fun i _ ↦ by
            fin_cases i
            · exact (F.mem_vertices_iff v).mp hvF
            · exact (F.mem_vertices_iff a).mp haF
            · exact (F.mem_vertices_iff b).mp hbF)
        simpa [Fin.sum_univ_three, wt3, pt3, x_c, add_assoc] using hcm
      have hπ_xc : πProj x_c = πProj v.1 + (1 / (1 + c₁ + c₂)) • u_s := by
        have h1c_pos : 0 < 1 + c₁ + c₂ := by positivity
        have hs1 : (1 : ℝ) / (1 + c₁ + c₂) + c₁ / (1 + c₁ + c₂) + c₂ / (1 + c₁ + c₂) = 1 := by
          rw [← add_div, ← add_div, div_self h1c_pos.ne']
        refine hπ_xc0.trans ?_
        rw [hcone]
        calc (1 / (1 + c₁ + c₂)) • πProj v.1 + (c₁ / (1 + c₁ + c₂)) • πProj a.1 +
                (c₂ / (1 + c₁ + c₂)) • πProj b.1
            = (1 / (1 + c₁ + c₂) + c₁ / (1 + c₁ + c₂) + c₂ / (1 + c₁ + c₂)) • πProj v.1 +
                (1 / (1 + c₁ + c₂)) • (c₁ • (πProj a.1 - πProj v.1) +
                  c₂ • (πProj b.1 - πProj v.1)) := by
              simp only [div_eq_inv_mul]; module
          _ = _ := by rw [hs1, one_smul]
      exact ⟨x_c, hxc_F, a, haF, b, hbF, μ₀, μ₁, μ₂,
        hμ₀_pos, hμ₁_pos, hμ₂_pos, hμ_s, rfl,
        1 / (1 + c₁ + c₂), by positivity, hπ_xc⟩
    · exfalso
      have hin := congrArg (fun q ↦ ⟪ξ, q⟫) hpar
      rw [hu_orth, inner_smul_right, inner_sub_right] at hin
      exact hξ_inj a v ha_ne (sub_eq_zero.mp ((mul_eq_zero.mp hin.symm).resolve_left hd_pos.ne'))
  refine ⟨hcount_per_facet, fun v F hF hsc ↦ (hsign_gives_ray v F hF hsc).choose, ?_, ?_, ?_⟩
  · intro v F hF hsc
    obtain ⟨x, hx, _, _, _, _, _, _, _, _, _, _, _, _, δ, hδ, hp⟩ :=
      (hsign_gives_ray v F hF hsc).choose_spec.1
    exact ⟨x, hx, δ, hδ, hp⟩
  · intro v F₁ F₂ hF₁ hF₂ hsc₁ hsc₂ heq
    have h1 := (hsign_gives_ray v F₁ hF₁ hsc₁).choose_spec.1
    have h2 := (hsign_gives_ray v F₂ hF₂ hsc₂).choose_spec.1
    obtain ⟨s_r, hs_r2⟩ : ∃ b : Bool, (hsign_gives_ray v F₂ hF₂ hsc₂).choose = b := ⟨_, rfl⟩
    have hs_r1 : (hsign_gives_ray v F₁ hF₁ hsc₁).choose = s_r := heq.trans hs_r2
    rw [hs_r1] at h1
    rw [hs_r2] at h2
    exact simplicial_polytope3_unique_facet_for_ray P hSimp F₀ c_in b₀ z₀ ξ ε nOf dOf
      hε_pos hn_spec hdenom_ge hπ_props.2.2.2 hπ_facet_conv hξ_inj v
      (if s_r then ξ_perp else -ξ_perp)
      (by cases s_r <;> simp [hξp_norm]) (by cases s_r <;> simp [hξ_orth])
      F₁ F₂ hF₁ hF₂ h1 h2
  · intro v s hray
    obtain ⟨F, hF_er, hsc, hch⟩ := hray_gives_sign v s hray
    exact ⟨F, hF_er, hsc, hch⟩

-- tier: T1
private lemma openSegment_of_opposite_ray {p m y u : Euc 3} {L δ : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hu : u = L⁻¹ • (m - p)) (hy : y = p + δ • (-u)) :
    p ∈ openSegment ℝ m y := by
  have hd : L + δ ≠ 0 := (add_pos hL hδ).ne'
  refine ⟨δ / (L + δ), L / (L + δ), by positivity, by positivity,
    by rw [← add_div, add_comm δ L, div_self hd], ?_⟩
  have hm_eq : m = p + L • u := by
    rw [hu, smul_smul, mul_inv_cancel₀ hL.ne', one_smul]; abel
  rw [hm_eq, hy, smul_neg, smul_add, smul_add, smul_neg, smul_smul, smul_smul]
  have hs1 : δ / (L + δ) + L / (L + δ) = 1 := by rw [← add_div, add_comm δ L, div_self hd]
  have hc : δ / (L + δ) * L = L / (L + δ) * δ := by ring
  calc (δ / (L + δ)) • p + (δ / (L + δ) * L) • u + ((L / (L + δ)) • p + -((L / (L + δ) * δ) • u))
      = (δ / (L + δ) + L / (L + δ)) • p +
          ((δ / (L + δ) * L) • u - (L / (L + δ) * δ) • u) := by
        rw [add_smul]; abel
    _ = p := by rw [hs1, one_smul, hc, sub_self, add_zero]

-- tier: T2
/-- **Simplicial $3$-Polytope Euler Relations (`|F| = 2 N_V - 4`, `|E| = 3 N_V - 6`)**:
proved unconditionally via perspective Schlegel projection onto one facet plane and generic
Banchoff critical-sector double-counting in `Euc 3`. -/
theorem simplicial_polytope3_euler (P : ConvexPolytope 3) (hSimp : IsSimplicialPolytope P) :
    4 ≤ Fintype.card P.Vertex ∧
    P.facets.card = 2 * Fintype.card P.Vertex - 4 ∧
    P.oneSkeleton.edgeFinset.card = 3 * Fintype.card P.Vertex - 6 := by
  obtain ⟨h4_V, F₀, u₀, u₁, u₂, c_in, b₀, z₀, ξ, ξ_perp, ε, nOf, dOf,
    hF₀_mem, herase_ne, hu01, hu02, hu12, hF₀_verts, hε_pos, hn_spec, hcarrier_half,
    hb₀_n0, hvert_in_erase, hdenom_ge, hπ_props, hπ_surj, hπ_facet_conv,
    _, hξp_H0, hξp_norm, hξ_orth, hπ_diff_H0, hξ_inj, hunit_orth_ξ⟩ :=
    simplicial_polytope3_schlegel_setup P hSimp
  obtain ⟨hcount_per_facet, rayOf, hrayOf_spec, hrayOf_inj, hray_surj⟩ :=
    simplicial_polytope3_ray_bijection P hSimp F₀ c_in b₀ z₀ ξ ξ_perp ε nOf dOf
      hε_pos hn_spec hvert_in_erase hdenom_ge hπ_props hπ_surj hπ_facet_conv
      hξp_norm hξ_orth hπ_diff_H0 hξ_inj hunit_orth_ξ
  let n₀ := nOf F₀
  let d₀ := dOf F₀
  let denom (x : Euc 3) : ℝ := ε - ⟪n₀, x - b₀⟫
  let πProj (x : Euc 3) : Euc 3 := z₀ + (ε / denom x) • (x - z₀)
  let H₀_dir := (Submodule.span ℝ ({n₀} : Set (Euc 3)))ᗮ
  let hVal (v : P.Vertex) : ℝ := ⟪ξ, πProj v.1⟫
  let IsSignChange (v : P.Vertex) (F : P.Facet) : Prop :=
    v ∈ F.vertices ∧ (∃ a ∈ F.vertices, hVal a < hVal v) ∧ (∃ b ∈ F.vertices, hVal v < hVal b)
  have hcount_interior : ∀ v : P.Vertex, v ∉ F₀.vertices →
      ((P.facets.erase F₀).filter (fun F ↦ IsSignChange v F)).card = 2 := by
    intro v hv_not
    have hboth_enter : ∀ s : Bool,
        ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
          πProj v.1 + δ • (if s then ξ_perp else -ξ_perp) ∈ F₀.carrier := by
      intro s
      set u_s := if s then ξ_perp else -ξ_perp
      have hu_H0 : u_s ∈ H₀_dir := by
        dsimp [u_s]; cases s
        · exact H₀_dir.neg_mem hξp_H0
        · exact hξp_H0
      have hu_n : ‖u_s‖ = 1 := by dsimp [u_s]; cases s <;> simp [hξp_norm]
      have hu_n0 : ⟪n₀, u_s⟫ = 0 :=
        (real_inner_comm _ _).trans (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hu_H0)
      set δ₀ : ℝ := (1 / 2 : ℝ) *
        (P.facets.erase F₀).inf' herase_ne (fun F ↦ dOf F - ⟪nOf F, πProj v.1 - c_in⟫)
      have hδ₀_pos : 0 < δ₀ := by
        dsimp [δ₀]; refine mul_pos (by norm_num) ?_
        rw [Finset.lt_inf'_iff]; intro F hF; linarith [hπ_props.2.2.1 v hv_not F hF]
      refine ⟨δ₀, hδ₀_pos, fun δ hδ0 hδ_le ↦ ?_⟩
      have h_n0_eq : ⟪n₀, (πProj v.1 + δ • u_s) - c_in⟫ = d₀ := by
        have hs : (πProj v.1 + δ • u_s) - c_in = (πProj v.1 - b₀) + (b₀ - c_in) + δ • u_s := by
          abel
        rw [hs, inner_add_right, inner_add_right, (hπ_props.1 v.1 v.2.1).1, zero_add,
          hb₀_n0, inner_smul_right, hu_n0, mul_zero, add_zero]
      have h_in_P : πProj v.1 + δ • u_s ∈ P.carrier := by
        rw [hcarrier_half]
        intro F hF
        by_cases hFF0 : F = F₀
        · subst hFF0; exact h_n0_eq.le
        · have hF_er : F ∈ P.facets.erase F₀ := Finset.mem_erase.mpr ⟨hFF0, hF⟩
          have hinf : (P.facets.erase F₀).inf' herase_ne
              (fun G ↦ dOf G - ⟪nOf G, πProj v.1 - c_in⟫) ≤
              dOf F - ⟪nOf F, πProj v.1 - c_in⟫ :=
            Finset.inf'_le (fun G ↦ dOf G - ⟪nOf G, πProj v.1 - c_in⟫) hF_er
          have hδ_lt : δ < dOf F - ⟪nOf F, πProj v.1 - c_in⟫ := by
            have hp : 0 < dOf F - ⟪nOf F, πProj v.1 - c_in⟫ :=
              sub_pos.mpr (hπ_props.2.2.1 v hv_not F hF_er)
            dsimp [δ₀] at hδ_le
            linarith
          have hcs : ⟪nOf F, u_s⟫ ≤ 1 := by
            calc ⟪nOf F, u_s⟫ ≤ ‖nOf F‖ * ‖u_s‖ := real_inner_le_norm _ _
              _ = 1 := by rw [(hn_spec F).1, hu_n, mul_one]
          have hs : (πProj v.1 + δ • u_s) - c_in = (πProj v.1 - c_in) + δ • u_s := by abel
          rw [hs, inner_add_right, inner_smul_right]
          nlinarith
      exact (hn_spec F₀).2.2.2.2 _ h_in_P h_n0_eq
    set S_sc := (P.facets.erase F₀).filter (fun F ↦ IsSignChange v F)
    have hcard_bool : S_sc.card = Fintype.card Bool := by
      apply Finset.card_bij (fun F hF ↦
        rayOf v F (Finset.mem_filter.mp hF).1 (Finset.mem_filter.mp hF).2)
      · intro _ _; exact Finset.mem_univ _
      · intro F₁ hF₁ F₂ hF₂ heq
        exact hrayOf_inj v F₁ F₂ (Finset.mem_filter.mp hF₁).1 (Finset.mem_filter.mp hF₂).1
          (Finset.mem_filter.mp hF₁).2 (Finset.mem_filter.mp hF₂).2 heq
      · intro s _
        obtain ⟨F, hF_er, hsc, hch⟩ := hray_surj v s (hboth_enter s)
        exact ⟨F, Finset.mem_filter.mpr ⟨hF_er, hsc⟩, hch⟩
    simpa using hcard_bool
  have hsort_F0 : ∃ q₀ q₁ q₂ : P.Vertex,
      ({q₀, q₁, q₂} : Finset P.Vertex) = {u₀, u₁, u₂} ∧
      hVal q₀ < hVal q₁ ∧ hVal q₁ < hVal q₂ := by
    have hne01 : hVal u₀ ≠ hVal u₁ := hξ_inj u₀ u₁ hu01
    have hne02 : hVal u₀ ≠ hVal u₂ := hξ_inj u₀ u₂ hu02
    have hne12 : hVal u₁ ≠ hVal u₂ := hξ_inj u₁ u₂ hu12
    rcases lt_or_gt_of_ne hne01 with h01 | h10 <;>
      rcases lt_or_gt_of_ne hne02 with h02 | h20 <;>
      rcases lt_or_gt_of_ne hne12 with h12 | h21
    · exact ⟨u₀, u₁, u₂, rfl, h01, h12⟩
    · exact ⟨u₀, u₂, u₁,
        by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h02, h21⟩
    · exfalso; linarith
    · exact ⟨u₂, u₀, u₁,
        by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h20, h01⟩
    · exact ⟨u₁, u₀, u₂,
        by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h10, h02⟩
    · exfalso; linarith
    · exact ⟨u₁, u₂, u₀,
        by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h12, h20⟩
    · exact ⟨u₂, u₁, u₀,
        by ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto, h21, h10⟩
  obtain ⟨w₀_s, w₁_s, w₂_s, hw_set_s, hw01_s, hw12_s⟩ := hsort_F0
  let wF0 : Fin 3 → P.Vertex := ![w₀_s, w₁_s, w₂_s]
  have hw01_lt : hVal (wF0 0) < hVal (wF0 1) := hw01_s
  have hw12_lt : hVal (wF0 1) < hVal (wF0 2) := hw12_s
  have hw_ne01 : wF0 0 ≠ wF0 1 := fun h ↦ hw01_lt.ne (congrArg hVal h)
  have hw_ne02 : wF0 0 ≠ wF0 2 := fun h ↦ (hw01_lt.trans hw12_lt).ne (congrArg hVal h)
  have hw_ne12 : wF0 1 ≠ wF0 2 := fun h ↦ hw12_lt.ne (congrArg hVal h)
  have hF0_eq_w : F₀.vertices = {wF0 0, wF0 1, wF0 2} := by
    simpa only [wF0, Matrix.cons_val_zero, vec3_val_one, vec3_val_two, hw_set_s] using hF₀_verts
  have hwF0_mem : ∀ i : Fin 3, wF0 i ∈ F₀.vertices := fun i ↦ by
    rw [hF0_eq_w]; fin_cases i <;> simp
  -- Every `y ∈ F₀.carrier` has `hVal (wF0 0) ≤ ⟪ξ, y⟫ ≤ hVal (wF0 2)`:
  have hF0_h_bounds : ∀ y ∈ F₀.carrier, hVal (wF0 0) ≤ ⟪ξ, y⟫ ∧ ⟪ξ, y⟫ ≤ hVal (wF0 2) := by
    intro y hy
    have hπ_w : ∀ i : Fin 3, πProj (wF0 i).1 = (wF0 i).1 :=
      fun i ↦ hπ_props.2.1 (wF0 i).1 ((F₀.mem_vertices_iff (wF0 i)).mp (hwF0_mem i))
    have himg_eq : ((Subtype.val : P.Vertex → Euc 3) '' (F₀.vertices : Set P.Vertex)) =
        {(wF0 0).1, (wF0 1).1, (wF0 2).1} := by
      rw [hF0_eq_w]
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
    rw [F₀.carrier_eq_convexHull_vertices, himg_eq] at hy
    let S_bd : Set (Euc 3) := {z : Euc 3 | hVal (wF0 0) ≤ ⟪ξ, z⟫ ∧ ⟪ξ, z⟫ ≤ hVal (wF0 2)}
    have hS_conv : Convex ℝ S_bd := by
      intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      refine ⟨?_, ?_⟩
      · calc hVal (wF0 0) = (a + b) * hVal (wF0 0) := by rw [hab, one_mul]
          _ = a * hVal (wF0 0) + b * hVal (wF0 0) := add_mul a b _
          _ ≤ a * ⟪ξ, z₁⟫ + b * ⟪ξ, z₂⟫ :=
              add_le_add (mul_le_mul_of_nonneg_left hz₁.1 ha)
                (mul_le_mul_of_nonneg_left hz₂.1 hb)
          _ = ⟪ξ, a • z₁ + b • z₂⟫ := by rw [inner_add_right, inner_smul_right, inner_smul_right]
      · calc ⟪ξ, a • z₁ + b • z₂⟫ = a * ⟪ξ, z₁⟫ + b * ⟪ξ, z₂⟫ := by
              rw [inner_add_right, inner_smul_right, inner_smul_right]
          _ ≤ a * hVal (wF0 2) + b * hVal (wF0 2) :=
              add_le_add (mul_le_mul_of_nonneg_left hz₁.2 ha)
                (mul_le_mul_of_nonneg_left hz₂.2 hb)
          _ = hVal (wF0 2) := by rw [← add_mul, hab, one_mul]
    have hsub_bd : ({(wF0 0).1, (wF0 1).1, (wF0 2).1} : Set (Euc 3)) ⊆ S_bd := by
      rintro p (rfl | rfl | rfl)
      · exact ⟨by rw [← hπ_w 0], by rw [← hπ_w 0]; exact (hw01_lt.trans hw12_lt).le⟩
      · exact ⟨by rw [← hπ_w 1]; exact hw01_lt.le, by rw [← hπ_w 1]; exact hw12_lt.le⟩
      · exact ⟨by rw [← hπ_w 2]; exact (hw01_lt.trans hw12_lt).le, by rw [← hπ_w 2]⟩
    exact convexHull_min hsub_bd hS_conv hy
  have hcount_w0 : ((P.facets.erase F₀).filter (fun F ↦ IsSignChange (wF0 0) F)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro F _ ⟨_, ⟨a, _, ha_lt⟩, _⟩
    have hle := (hF0_h_bounds (πProj a.1) (hπ_props.1 a.1 a.2.1).2).1
    dsimp [hVal] at ha_lt
    linarith
  have hcount_w2 : ((P.facets.erase F₀).filter (fun F ↦ IsSignChange (wF0 2) F)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro F _ ⟨_, _, ⟨b, _, hb_gt⟩⟩
    have hle := (hF0_h_bounds (πProj b.1) (hπ_props.1 b.1 b.2.1).2).2
    dsimp [hVal] at hb_gt
    linarith
  have hcount_w1 : ((P.facets.erase F₀).filter (fun F ↦ IsSignChange (wF0 1) F)).card = 1 := by
    -- At `wF0 1`, the chord from `(wF0 1).1` to the unique `ξ`-level point `m_pt` on
    -- `openSegment (wF0 0).1 (wF0 2).1` gives ONE entering ray `s₀ : Bool`, while `-u_{s₀}`
    -- cannot enter `F₀.carrier` because `(wF0 1).1` is an extreme point of `P.carrier`!
    have hπ_w : ∀ i : Fin 3, πProj (wF0 i).1 = (wF0 i).1 :=
      fun i ↦ hπ_props.2.1 (wF0 i).1 ((F₀.mem_vertices_iff (wF0 i)).mp (hwF0_mem i))
    set d01 := hVal (wF0 1) - hVal (wF0 0)
    set d12 := hVal (wF0 2) - hVal (wF0 1)
    have hd01_pos : 0 < d01 := sub_pos.mpr hw01_lt
    have hd12_pos : 0 < d12 := sub_pos.mpr hw12_lt
    let m_pt : Euc 3 :=
      (d12 / (d01 + d12)) • (wF0 0).1 + (d01 / (d01 + d12)) • (wF0 2).1
    have hm_F0 : m_pt ∈ F₀.carrier :=
      F₀.convex ((F₀.mem_vertices_iff _).mp (hwF0_mem 0))
        ((F₀.mem_vertices_iff _).mp (hwF0_mem 2)) (by positivity) (by positivity)
        (by rw [← add_div, add_comm d12 d01, div_self (by positivity : d01 + d12 ≠ 0)])
    have hm_open : m_pt ∈ openSegment ℝ (wF0 0).1 (wF0 2).1 :=
      ⟨d12 / (d01 + d12), d01 / (d01 + d12), by positivity, by positivity,
        by rw [← add_div, add_comm d12 d01, div_self (by positivity : d01 + d12 ≠ 0)], rfl⟩
    have hm_ne_w1 : m_pt ≠ (wF0 1).1 := fun heq ↦
      hw_ne01 (Subtype.ext ((wF0 1).2.2 (wF0 0).2.1 (wF0 2).2.1 (heq ▸ hm_open)))
    have hm_orth : ⟪ξ, m_pt - (wF0 1).1⟫ = 0 := by
      dsimp [m_pt, d01, d12, hVal]
      rw [hπ_w 0, hπ_w 1, hπ_w 2, inner_sub_right, inner_add_right, inner_smul_right,
        inner_smul_right]
      have hden_ne : (⟪ξ, (wF0 1).1⟫ - ⟪ξ, (wF0 0).1⟫) +
          (⟪ξ, (wF0 2).1⟫ - ⟪ξ, (wF0 1).1⟫) ≠ 0 := by
        have hp : 0 < (hVal (wF0 1) - hVal (wF0 0)) + (hVal (wF0 2) - hVal (wF0 1)) :=
          add_pos hd01_pos hd12_pos
        dsimp [hVal] at hp
        rw [hπ_w 0, hπ_w 1, hπ_w 2] at hp
        exact hp.ne'
      field_simp [hden_ne]
      ring
    have hm_H0 : m_pt - (wF0 1).1 ∈ H₀_dir := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      have hs : m_pt - (wF0 1).1 = (m_pt - c_in) - ((wF0 1).1 - c_in) := by abel
      rw [real_inner_comm, hs, inner_sub_right, (hn_spec F₀).2.2.1 m_pt hm_F0,
        (hn_spec F₀).2.2.1 (wF0 1).1 ((F₀.mem_vertices_iff _).mp (hwF0_mem 1)), sub_self]
    have hnm_pos : 0 < ‖m_pt - (wF0 1).1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hm_ne_w1)
    set u_m : Euc 3 := ‖m_pt - (wF0 1).1‖⁻¹ • (m_pt - (wF0 1).1)
    have hum_n : ‖u_m‖ = 1 := by
      dsimp [u_m]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnm_pos),
        inv_mul_cancel₀ hnm_pos.ne']
    have hum_pm := hunit_orth_ξ u_m (H₀_dir.smul_mem _ hm_H0) hum_n
      (by dsimp [u_m]; rw [inner_smul_right, hm_orth, mul_zero])
    obtain ⟨s₀, hs₀_def⟩ : ∃ b : Bool, b = (if u_m = ξ_perp then true else false) := ⟨_, rfl⟩
    have hus₀_eq : (if s₀ then ξ_perp else -ξ_perp) = u_m := by
      by_cases h : u_m = ξ_perp
      · have hs : s₀ = true := hs₀_def.trans (ite_eq_left_iff.mpr fun hn ↦ (hn h).elim)
        rw [hs]; simp [h]
      · have hs : s₀ = false := hs₀_def.trans (ite_eq_right_iff.mpr fun hp ↦ (h hp).elim)
        rw [hs]; simp [hum_pm.resolve_left h]
    have hs₀_enter : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        πProj (wF0 1).1 + δ • (if s₀ then ξ_perp else -ξ_perp) ∈ F₀.carrier := by
      refine ⟨‖m_pt - (wF0 1).1‖, hnm_pos, fun δ hδ0 hδ_le ↦ ?_⟩
      rw [hπ_w 1, hus₀_eq]
      dsimp [u_m]
      set t := δ * ‖m_pt - (wF0 1).1‖⁻¹
      have ht0 : 0 ≤ t := by positivity
      have ht1 : t ≤ 1 := by dsimp [t]; rw [ ← div_eq_mul_inv]; exact (div_le_one hnm_pos).mpr hδ_le
      have hcomb : (wF0 1).1 + δ • (‖m_pt - (wF0 1).1‖⁻¹ • (m_pt - (wF0 1).1)) =
          (1 - t) • (wF0 1).1 + t • m_pt := by dsimp [t]; module
      rw [hcomb]
      exact F₀.convex ((F₀.mem_vertices_iff _).mp (hwF0_mem 1)) hm_F0 (by linarith) ht0 (by ring)
    obtain ⟨F_1, hF1_er, hsc_1, hch_1⟩ := hray_surj (wF0 1) s₀ hs₀_enter
    -- Show `{F_1} = (P.facets.erase F₀).filter (IsSignChange (wF0 1) ·)`:
    have hfilt_w1 : (P.facets.erase F₀).filter (fun F ↦ IsSignChange (wF0 1) F) = {F_1} := by
      ext F
      simp only [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hF_er, hsc⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨hF1_er, hsc_1⟩⟩
      obtain ⟨b_F, hb_F⟩ : ∃ b : Bool, rayOf (wF0 1) F hF_er hsc = b := ⟨_, rfl⟩
      have hb_eq : b_F = s₀ := by
        by_contra hne_b
        have hsF_not : (if b_F then ξ_perp else -ξ_perp) = -u_m := by
          cases b_F <;> cases s₀
          · exact (hne_b rfl).elim
          · rw [← hus₀_eq]; simp
          · rw [← hus₀_eq]; simp
          · exact (hne_b rfl).elim
        obtain ⟨x_F, hx_F, δ_F, hδ_F, hp_F⟩ := hrayOf_spec (wF0 1) F hF_er hsc
        change πProj x_F = πProj (wF0 1).1 +
          δ_F • (if rayOf (wF0 1) F hF_er hsc then ξ_perp else -ξ_perp) at hp_F
        rw [hb_F, hπ_w 1, hsF_not] at hp_F
        have hπx_P : πProj x_F ∈ P.carrier :=
          F₀.subset_carrier (hπ_props.1 x_F (F.subset_carrier hx_F)).2
        have hopen : (wF0 1).1 ∈ openSegment ℝ m_pt (πProj x_F) :=
          openSegment_of_opposite_ray hnm_pos hδ_F rfl hp_F
        have hm_eq_w1 := (wF0 1).2.2 (F₀.subset_carrier hm_F0) hπx_P hopen
        exact hm_ne_w1 hm_eq_w1
      exact hrayOf_inj (wF0 1) F F_1 hF_er hF1_er hsc hsc_1 (hb_F.trans (hb_eq.trans hch_1.symm))
    rw [hfilt_w1, Finset.card_singleton]
  -- Step 5: Double-count `IsSignChange v F` over `v : P.Vertex` and `F ∈ P.facets.erase F₀`:
  have hdouble :
      (∑ F ∈ P.facets.erase F₀,
        (Finset.univ.filter (fun v : P.Vertex ↦ IsSignChange v F)).card) =
      ∑ v : P.Vertex,
        ((P.facets.erase F₀).filter (fun F ↦ IsSignChange v F)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hlhs_eq :
      (∑ F ∈ P.facets.erase F₀,
        (Finset.univ.filter (fun v : P.Vertex ↦ IsSignChange v F)).card) =
      P.facets.card - 1 := by
    rw [Finset.sum_congr rfl fun F hF ↦ hcount_per_facet F hF,
      Finset.sum_const, Finset.card_erase_of_mem hF₀_mem, smul_eq_mul, mul_one]
  have hrhs_eq :
      (∑ v : P.Vertex,
        ((P.facets.erase F₀).filter (fun F ↦ IsSignChange v F)).card) =
      2 * (Fintype.card P.Vertex - 3) + 1 := by
    have huniv_split : (Finset.univ : Finset P.Vertex) =
        (Finset.univ \ F₀.vertices) ∪ F₀.vertices :=
      (Finset.sdiff_union_of_subset (Finset.subset_univ _)).symm
    rw [huniv_split, Finset.sum_union Finset.sdiff_disjoint]
    have hsdiff_sum :
        (∑ v ∈ Finset.univ \ F₀.vertices,
          ((P.facets.erase F₀).filter (fun F ↦ IsSignChange v F)).card) =
        2 * (Fintype.card P.Vertex - 3) := by
      have hcongr : ∀ v ∈ Finset.univ \ F₀.vertices,
          ((P.facets.erase F₀).filter (fun F ↦ IsSignChange v F)).card = 2 :=
        fun v hv ↦ hcount_interior v (Finset.mem_sdiff.mp hv).2
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        hSimp.facet_card_eq F₀, smul_eq_mul, mul_comm]
    have hF0_sum :
        (∑ v ∈ F₀.vertices,
          ((P.facets.erase F₀).filter (fun F ↦ IsSignChange v F)).card) = 1 := by
      rw [hF0_eq_w, Finset.sum_insert (by simp [hw_ne01, hw_ne02]),
        Finset.sum_pair hw_ne12, hcount_w0, hcount_w1, hcount_w2]
      norm_num
    rw [hsdiff_sum, hF0_sum]
  have hF_pos : 1 ≤ P.facets.card := Finset.card_pos.mpr ⟨F₀, hF₀_mem⟩
  have hfacets_eq : P.facets.card = 2 * Fintype.card P.Vertex - 4 := by omega
  -- Deduce `|E| = 3 |V| - 6` from `2 |E| = ∑_v deg(v) = 3 |F|`:
  have h3F_eq_deg : 3 * P.facets.card = ∑ v : P.Vertex, P.oneSkeleton.degree v := by
    simp_rw [← CanonicalMidsphere3.simplicial_incident_facets_card_eq_degree P hSimp]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hcard3 : ∀ F ∈ P.facets,
        (∑ v : P.Vertex, if v ∈ F.vertices then 1 else 0) = 3 := fun F _ ↦ by
      rw [← Finset.card_filter, Finset.filter_univ_mem, hSimp.facet_card_eq F]
    rw [Finset.sum_congr rfl hcard3, Finset.sum_const, smul_eq_mul, mul_comm]
  have h2E_eq : 2 * P.oneSkeleton.edgeFinset.card = 3 * P.facets.card := by
    rw [h3F_eq_deg, P.oneSkeleton.sum_degrees_eq_twice_card_edges]
  have hedges_eq : P.oneSkeleton.edgeFinset.card = 3 * Fintype.card P.Vertex - 6 := by omega
  exact ⟨h4_V, hfacets_eq, hedges_eq⟩

-- tier: T2
/-- **Dual-Cap Covering Lower Bound $t_{\max}(G)^2 \ge 12 / (7 N_V - 8)$
(`AlexandrovSpectralPolytopes-V7-2026.tex` L1361, L1424)**:
for every simplicial canonical midsphere realization `C : CanonicalMidsphere3 P` with
`HasEdgeSegmentTangency`:
$$t_{\max}(G)^2 \ge \frac{12}{7 N_V - 8}, \qquad
  t_{\min}(G)^2 \ge \frac{12}{(7 N_V - 8)\,\tau(G)^2}.$$ -/
theorem canonical_tmax_sq_ge {P : ConvexPolytope 3} (C : CanonicalMidsphere3 P)
    (hseg : C.HasEdgeSegmentTangency) (hSimp : IsSimplicialPolytope C.P_can) :
    let N_V := (Fintype.card P.Vertex : ℝ)
    C.P_can.facets.card = 2 * Fintype.card P.Vertex - 4 ∧
    C.P_can.oneSkeleton.edgeFinset.card = 3 * Fintype.card P.Vertex - 6 ∧
    12 / (7 * N_V - 8) ≤ C.canTangentMax ^ 2 ∧
    12 / ((7 * N_V - 8) * C.canPackingDistortion ^ 2) ≤ C.canTangentMin ^ 2 := by
  dsimp only
  have hcard_eq : Fintype.card C.P_can.Vertex = Fintype.card P.Vertex :=
    (spectralGapRW_le_two_and_iso C.P_can (by decide)).2 P (by decide) C.iso |>.2.2.1
  obtain ⟨h4_V, hF_card, hE_card⟩ := simplicial_polytope3_euler C.P_can hSimp
  set N_V := (Fintype.card P.Vertex : ℝ)
  have h4_NV : 4 ≤ N_V := by dsimp [N_V]; rw [← hcard_eq]; exact_mod_cast h4_V
  -- Cover `RoundSphere 2 0 1` by `U_pClosed v` (`N_V` caps) and `U_dClosed F` (`2 N_V - 4` caps):
  let H_scale : RoundSphere 2 (0 : Euc 3) 1 ≃ₜ RoundSphere 2 C.c C.r_mid :=
    RoundSphere.scaleHomeomorph 2 C.c C.r_mid_pos
  let U_pClosed (v : C.P_can.Vertex) : Set (RoundSphere 2 (0 : Euc 3) 1) :=
    H_scale ⁻¹' C.primalVertexClosedCap v
  let U_dClosed (F : C.P_can.Facet) : Set (RoundSphere 2 (0 : Euc 3) 1) :=
    H_scale ⁻¹' C.dualFacetClosedCap F
  have hUp_meas : ∀ v : C.P_can.Vertex,
      unitSphereProbMeasure 3 (U_pClosed v) =
        ENNReal.ofReal ((1 - (C.canVertexNormRatio v)⁻¹) / 2) := by
    intro v
    have hRv_gt1 : 1 < C.canVertexNormRatio v := C.one_lt_canVertexNormRatio v
    have hRv_pos : 0 < C.canVertexNormRatio v := zero_lt_one.trans hRv_gt1
    have hnv : ‖v.1 - C.c‖ = C.r_mid * C.canVertexNormRatio v := by
      dsimp [CanonicalMidsphere3.canVertexNormRatio]
      rw [dist_eq_norm]; field_simp [C.r_mid_pos.ne']
    have hp : 0 < ‖v.1 - C.c‖ := by rw [hnv]; exact mul_pos C.r_mid_pos hRv_pos
    let x_v : Euc 3 := ‖v.1 - C.c‖⁻¹ • (v.1 - C.c)
    have hunit_v : ‖x_v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
    have hiff : U_pClosed v = {u : RoundSphere 2 0 1 |
        (C.canVertexNormRatio v)⁻¹ ≤ ⟪x_v, u.coeEuc⟫} := by
      ext u
      simp only [U_pClosed, Set.mem_preimage, CanonicalMidsphere3.primalVertexClosedCap,
        Set.mem_ofPred_eq, H_scale, RoundSphere.scaleHomeomorph]
      change C.r_mid ^ 2 ≤
        ⟪(RoundSphere.scaleEquiv 2 C.c C.r_mid_pos u).coeEuc - C.c, v.1 - C.c⟫ ↔ _
      rw [RoundSphere.coeEuc_scaleEquiv, add_sub_cancel_left, real_inner_smul_left]
      have hlhs : C.r_mid ^ 2 = (C.r_mid * ‖v.1 - C.c‖) * (C.canVertexNormRatio v)⁻¹ := by
        rw [hnv]; field_simp [C.r_mid_pos.ne', hRv_pos.ne']
      have hrhs : C.r_mid * ⟪u.coeEuc, v.1 - C.c⟫ =
          (C.r_mid * ‖v.1 - C.c‖) * ⟪x_v, u.coeEuc⟫ := by
        dsimp [x_v]
        rw [real_inner_smul_left, real_inner_comm (v.1 - C.c) u.coeEuc]
        field_simp [hp.ne']
      rw [hlhs, hrhs]
      exact ⟨fun h ↦ le_of_mul_le_mul_left h (mul_pos C.r_mid_pos hp),
        fun h ↦ mul_le_mul_of_nonneg_left h (mul_pos C.r_mid_pos hp).le⟩
    rw [hiff]
    exact (v7_unitSphereProbMeasure_halfspace_caps hunit_v
      (inv_pos.mpr hRv_pos) (inv_lt_one_of_one_lt₀ hRv_gt1)).2
  have hUd_meas : ∀ F : C.P_can.Facet,
      unitSphereProbMeasure 3 (U_dClosed F) =
        ENNReal.ofReal ((1 - C.facetSupportRatio F) / 2) := by
    intro F
    obtain ⟨_, hs0, hs1⟩ := C.facetSupportDist_lt_r_mid hseg F
    have hiff : U_dClosed F =
        {u : RoundSphere 2 0 1 | C.facetSupportRatio F ≤ ⟪C.facetOutwardNormal F, u.coeEuc⟫} := by
      ext u
      simp only [U_dClosed, Set.mem_preimage, CanonicalMidsphere3.dualFacetClosedCap,
        Set.mem_ofPred_eq, H_scale, RoundSphere.scaleHomeomorph,
        CanonicalMidsphere3.facetSupportRatio]
      change C.facetSupportDist F ≤
        ⟪C.facetOutwardNormal F, (RoundSphere.scaleEquiv 2 C.c C.r_mid_pos u).coeEuc - C.c⟫ ↔ _
      rw [RoundSphere.coeEuc_scaleEquiv, add_sub_cancel_left, inner_smul_right,
        div_le_iff₀ C.r_mid_pos, mul_comm]
    rw [hiff]
    exact (v7_unitSphereProbMeasure_halfspace_caps (C.norm_facetOutwardNormal F) hs0 hs1).2
  have hcov : (Set.univ : Set (RoundSphere 2 0 1)) ⊆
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
    have huniv1 : unitSphereProbMeasure 3 (Set.univ : Set (RoundSphere 2 (0 : Euc 3) 1)) = 1 := by
      have : IsProbabilityMeasure (unitSphereProbMeasure 3) :=
        isProbabilityMeasure_unitSphereProbMeasure (by decide)
      exact measure_univ
    have hm1 : (1 : ℝ≥0∞) ≤
        (∑ v ∈ (Finset.univ : Finset C.P_can.Vertex), unitSphereProbMeasure 3 (U_pClosed v)) +
          ∑ F ∈ C.P_can.facets, unitSphereProbMeasure 3 (U_dClosed F) := by
      calc (1 : ℝ≥0∞) = unitSphereProbMeasure 3 Set.univ := huniv1.symm
        _ ≤ unitSphereProbMeasure 3
              ((⋃ v ∈ (Finset.univ : Finset C.P_can.Vertex), U_pClosed v) ∪
                (⋃ F ∈ C.P_can.facets, U_dClosed F)) := measure_mono hcov
        _ ≤ unitSphereProbMeasure 3 (⋃ v ∈ (Finset.univ : Finset C.P_can.Vertex), U_pClosed v) +
              unitSphereProbMeasure 3 (⋃ F ∈ C.P_can.facets, U_dClosed F) := measure_union_le _ _
        _ ≤ _ := add_le_add (measure_biUnion_finset_le _ _) (measure_biUnion_finset_le _ _)
    have hnn_p : ∀ v : C.P_can.Vertex, 0 ≤ (1 - (C.canVertexNormRatio v)⁻¹) / 2 := fun v ↦ by
      have := inv_lt_one_of_one_lt₀ (C.one_lt_canVertexNormRatio v); linarith
    have hnn_d : ∀ F : C.P_can.Facet, 0 ≤ (1 - C.facetSupportRatio F) / 2 := fun F ↦ by
      have := (C.facetSupportDist_lt_r_mid hseg F).2.2; linarith
    simp_rw [hUp_meas, hUd_meas] at hm1
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ hnn_p v),
      ← ENNReal.ofReal_sum_of_nonneg (fun F _ ↦ hnn_d F),
      ← ENNReal.ofReal_add (Finset.sum_nonneg fun v _ ↦ hnn_p v)
        (Finset.sum_nonneg fun F _ ↦ hnn_d F),
      ← ENNReal.ofReal_one] at hm1
    exact (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (Finset.sum_nonneg fun v _ ↦ hnn_p v)
        (Finset.sum_nonneg fun F _ ↦ hnn_d F))).mp hm1
  -- Primal cap bound `≤ t_max^2 / 4` and dual facet cap bound `≤ t_max^2 / 6`:
  have hp_ub : ∀ v : C.P_can.Vertex,
      (1 - (C.canVertexNormRatio v)⁻¹) / 2 ≤ C.canTangentMax ^ 2 / 4 := by
    intro v
    set R_v := C.canVertexNormRatio v
    have hRv_gt1 : 1 < R_v := C.one_lt_canVertexNormRatio v
    have hRv_pos : 0 < R_v := zero_lt_one.trans hRv_gt1
    have hrew : (1 - R_v⁻¹) / 2 = C.canTangentLen v ^ 2 / (2 * R_v * (R_v + 1)) := by
      rw [C.sq_canTangentLen v]
      field_simp [hRv_pos.ne', (by linarith : R_v + 1 ≠ 0)]; ring
    have hle_max : C.canTangentLen v ^ 2 ≤ C.canTangentMax ^ 2 :=
      pow_le_pow_left₀ (C.canTangentLen_pos v).le (C.le_canTangentMax v) 2
    calc (1 - R_v⁻¹) / 2
        = C.canTangentLen v ^ 2 / (2 * R_v * (R_v + 1)) := hrew
      _ ≤ C.canTangentLen v ^ 2 / 4 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by nlinarith)
      _ ≤ C.canTangentMax ^ 2 / 4 := div_le_div_of_nonneg_right hle_max (by norm_num)
  have hd_ub : ∀ F : C.P_can.Facet,
      (1 - C.facetSupportRatio F) / 2 ≤ C.canTangentMax ^ 2 / 6 := by
    intro F
    obtain ⟨_, hs0, hs1⟩ := C.facetSupportDist_lt_r_mid hseg F
    have hc3 := hSimp.facet_card_eq F
    rw [Finset.card_eq_three] at hc3
    obtain ⟨u, v, w, huv, huw, hvw, hF_eq⟩ := hc3
    have hu : u ∈ F.vertices := hF_eq ▸ Finset.mem_insert_self u _
    have hv : v ∈ F.vertices := hF_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self v _)
    have hw : w ∈ F.vertices :=
      hF_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self w))
    have hinr := (C.simplicial_facet_inradius_sq_eq hseg hSimp F hu hv hw huv huw hvw).1
    have h1s : 1 - C.facetSupportRatio F ≤ 1 - C.facetSupportRatio F ^ 2 := by nlinarith
    -- `1 - s_F^2 = t_u * t_v * t_w / (t_u + t_v + t_w) ≤ t_max^2 / 3` (`AM-GM` / pairwise):
    set tu := C.canTangentLen u
    set tv := C.canTangentLen v
    set tw := C.canTangentLen w
    have htu_pos := C.canTangentLen_pos u
    have htv_pos := C.canTangentLen_pos v
    have htw_pos := C.canTangentLen_pos w
    have hprod_le : tu * tv * tw / (tu + tv + tw) ≤ C.canTangentMax ^ 2 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hmu := C.le_canTangentMax u
      have hmv := C.le_canTangentMax v
      have hmw := C.le_canTangentMax w
      -- `3 * tu * tv * tw ≤ (tu + tv + tw) * t_max ^ 2` since `tu * tv ≤ t_max ^ 2`, etc.:
      have h1 : tu * tv ≤ C.canTangentMax ^ 2 := by
        rw [sq]; exact mul_le_mul hmu hmv htv_pos.le C.canTangentMax_pos.le
      have h2 : tv * tw ≤ C.canTangentMax ^ 2 := by
        rw [sq]; exact mul_le_mul hmv hmw htw_pos.le C.canTangentMax_pos.le
      have h3 : tw * tu ≤ C.canTangentMax ^ 2 := by
        rw [sq]; exact mul_le_mul hmw hmu htu_pos.le C.canTangentMax_pos.le
      nlinarith
    linarith
  have hcard_V_r : (Fintype.card C.P_can.Vertex : ℝ) = N_V := by
    dsimp [N_V]; exact_mod_cast hcard_eq
  have hcard_F_r : (C.P_can.facets.card : ℝ) = 2 * N_V - 4 := by
    dsimp [N_V]
    rw [hF_card, hcard_eq, Nat.cast_sub (by omega : 4 ≤ 2 * Fintype.card P.Vertex)]
    push_cast; ring
  have hsum_ub : 1 ≤ ((7 * N_V - 8) / 12) * C.canTangentMax ^ 2 := by
    have hs_p : ∑ v : C.P_can.Vertex, (1 - (C.canVertexNormRatio v)⁻¹) / 2 ≤
        N_V * (C.canTangentMax ^ 2 / 4) := by
      calc ∑ v : C.P_can.Vertex, (1 - (C.canVertexNormRatio v)⁻¹) / 2
          ≤ ∑ _v : C.P_can.Vertex, C.canTangentMax ^ 2 / 4 := Finset.sum_le_sum fun v _ ↦ hp_ub v
        _ = N_V * (C.canTangentMax ^ 2 / 4) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_V_r]
    have hs_d : ∑ F ∈ C.P_can.facets, (1 - C.facetSupportRatio F) / 2 ≤
        (2 * N_V - 4) * (C.canTangentMax ^ 2 / 6) := by
      calc ∑ F ∈ C.P_can.facets, (1 - C.facetSupportRatio F) / 2
          ≤ ∑ _F ∈ C.P_can.facets, C.canTangentMax ^ 2 / 6 := Finset.sum_le_sum fun F _ ↦ hd_ub F
        _ = (2 * N_V - 4) * (C.canTangentMax ^ 2 / 6) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_F_r]
    linarith
  have h7N_pos : 0 < 7 * N_V - 8 := by linarith
  have htmax_lb : 12 / (7 * N_V - 8) ≤ C.canTangentMax ^ 2 := by
    rw [div_le_iff₀ h7N_pos]; linarith
  have htmin_lb : 12 / ((7 * N_V - 8) * C.canPackingDistortion ^ 2) ≤ C.canTangentMin ^ 2 := by
    have hτ_pos := C.canPackingDistortion_pos
    have hrel : C.canTangentMin ^ 2 = C.canTangentMax ^ 2 / C.canPackingDistortion ^ 2 := by
      dsimp [CanonicalMidsphere3.canPackingDistortion]
      rw [div_pow]
      exact (div_div_cancel₀ (sq_pos_of_pos C.canTangentMax_pos).ne').symm
    rw [hrel, ← div_div]
    exact div_le_div_of_nonneg_right htmax_lb (sq_nonneg _)
  exact ⟨hcard_eq ▸ hF_card, hcard_eq ▸ hE_card, htmax_lb, htmin_lb⟩

-- tier: T2
/-- **Cauchy–Binet Local Stiffness Eigenvalue Bound, Conditioning Bound, and Sharpened
$\tau(G)^{-3}$ Random-Walk Lower Bound (`eq:canonical-tau-rw-lb`,
`AlexandrovSpectralPolytopes-V7-2026.tex` L1363–1372, L1427–1437)**:
for every simplicial canonical midsphere realization `C : CanonicalMidsphere3 P` with
`HasEdgeSegmentTangency`:
1. On every cell `c` of `T : PullingTriangulation C.P_can`,
   $S_\sigma := \mathcal{H}^2(\sigma)\sum_{r} a_r(\sigma)^{-2} \le
   \frac{\sqrt{3}}{2}(\tau + \tau^{-1}) \le \sqrt{3}\,\tau$ and the Cauchy–Binet local stiffness
   quadratic form obeys
   $\mathcal{H}^2(\sigma)\|\nabla f_\sigma\|_2^2 \le \frac{\sqrt{3}}{2}\tau \sum_{i=0}^2
   (f(c_i) - \bar{f}_c)^2 = \frac{\tau}{2\sqrt{3}}\sum_{i < j}(f(c_i) - f(c_j))^2$;
2. Global $P_1$-vs.-random-walk Dirichlet bound
   $$\mathcal{E}_{P_1}^T(f) \le \frac{2|E|\,\tau}{\sqrt{3}\,A_{\mathrm{can}}}\,
     \mathcal{E}_{\mathrm{RW}}(f);$$
3. Canonical degree-conditioning bound
   $M_{\mathrm{deg}}^{\mathrm{can}}(G) \le \frac{2\tau}{r_{\mathrm{mid}}^2\,t_{\min}^2}$ (and same
   for `(orbitAvgConductance, orbitAvgBaryWeight)`), yielding
   $$\gamma(K_{\mathrm{std}}^{\mathrm{can}}(G)) \ge
     \frac{\pi^2 r_{\mathrm{mid}}^2 t_{\min}^2}{8 D_{\mathrm{can}}^2 \tau};$$
4. Sharpened $\tau(G)^{-3}$ random-walk lower bound
   $$\gamma(K_{\mathrm{RW}}(G))
     \ge \frac{\pi^2\,r_{\mathrm{mid}}^2\,t_{\min}(G)^2}{4\,D_{\mathrm{can}}(G)^2\,\tau(G)}
     \ge \frac{3}{(7 N_V - 8)\,\tau(G)^3\,\bigl(1 + 12\,\tau(G)^2 / N_V\bigr)},$$
   hence $\Theta_{\tau_0}(N_V^{-1})$ scaling for both chains under $\tau(G) \le \tau_0$ alone! -/
-- tier: T2
private theorem canonical_simplex_stiffness_and_p1_ub {P : ConvexPolytope 3}
    (C : CanonicalMidsphere3 P) (hseg : C.HasEdgeSegmentTangency)
    (hSimp : IsSimplicialPolytope C.P_can) :
    let τ := C.canPackingDistortion
    (∀ (T : PullingTriangulation C.P_can) (c : T.Cell),
      simplexVolume (T.simplex c) *
          (∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2) ≤
        (Real.sqrt 3 / 2) * (τ + τ⁻¹) ∧
      (Real.sqrt 3 / 2) * (τ + τ⁻¹) ≤ Real.sqrt 3 * τ ∧
      ∀ f : C.P_can.Vertex → ℝ,
        let g : Fin 3 → ℝ := f ∘ T.cellVertex c
        let g_bar : ℝ := (g 0 + g 1 + g 2) / 3
        simplexVolume (T.simplex c) * ‖affineExtGrad (T.simplex c) g‖ ^ 2 ≤
          ((Real.sqrt 3 / 2) * τ) * ∑ i : Fin 3, (g i - g_bar) ^ 2 ∧
        ((Real.sqrt 3 / 2) * τ) * (∑ i : Fin 3, (g i - g_bar) ^ 2) =
          (τ / (2 * Real.sqrt 3)) *
            ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (i < ·), (g i - g j) ^ 2) ∧
    (∀ (T : PullingTriangulation C.P_can) (f : C.P_can.Vertex → ℝ),
      T.toIntrinsicDeltaComplex.dirichletEnergyP1 f ≤
        (2 * (C.P_can.oneSkeleton.edgeFinset.card : ℝ) * τ /
            (Real.sqrt 3 * (boundaryArea C.P_can).toReal)) *
          graphDirichletForm C.P_can (conductanceRW C.P_can) f) := by
  dsimp only
  set τ := C.canPackingDistortion
  have hτ_ge1 : 1 ≤ τ := C.one_le_canPackingDistortion
  have hτ_pos : 0 < τ := C.canPackingDistortion_pos
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hτ_inv_le : (Real.sqrt 3 / 2) * (τ + τ⁻¹) ≤ Real.sqrt 3 * τ := by
    have hinv1 : τ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hτ_ge1
    nlinarith
  -- Step 1: Per-cell `S_σ ≤ (√3 / 2) * (τ + τ⁻¹)` and Cauchy–Binet quadratic form bound:
  -- First get `R₀_tmp := C.canCircumradius + 1` and `δ₀_tmp := max 3 C.P_can.oneSkeleton.maxDegree`
  -- to invoke `thm_spherical_ring_lemma` for the exact `S_σ` algebraic formula:
  let δ₀_tmp : ℕ := max 3 C.P_can.oneSkeleton.maxDegree
  let R₀_tmp : ℝ := C.canCircumradius + 1
  have hring_tmp := thm_spherical_ring_lemma C hseg hSimp (le_max_left 3 _) (le_max_right 3 _)
    (by linarith [C.one_lt_canCircumradius] : 1 < R₀_tmp) (by dsimp [R₀_tmp]; linarith)
  have hcell_stiff : ∀ (T : PullingTriangulation C.P_can) (c : T.Cell),
      simplexVolume (T.simplex c) *
          (∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2) ≤
        (Real.sqrt 3 / 2) * (τ + τ⁻¹) := by
    intro T c
    have hid := (hring_tmp.2.2.1 T c).1
    rw [hid]
    set t₀ := C.canTangentLen (T.cellVertex c 0)
    set t₁ := C.canTangentLen (T.cellVertex c 1)
    set t₂ := C.canTangentLen (T.cellVertex c 2)
    have ht₀_pos := C.canTangentLen_pos (T.cellVertex c 0)
    have ht₁_pos := C.canTangentLen_pos (T.cellVertex c 1)
    have ht₂_pos := C.canTangentLen_pos (T.cellVertex c 2)
    -- Symmetric helper for sorted `0 < x ≤ y ≤ z` with `z / x ≤ τ`:
    have hsorted : ∀ {x y z : ℝ}, 0 < x → x ≤ y → y ≤ z → z ≤ τ * x →
        ((x + y) ^ 2 + (y + z) ^ 2 + (z + x) ^ 2) /
            (4 * Real.sqrt ((x + y + z) * x * y * z)) ≤
          (Real.sqrt 3 / 2) * (τ + τ⁻¹) := by
      intro x y z hx hxy hyz hzτ
      have hy : 0 < y := hx.trans_le hxy
      have hz : 0 < z := hy.trans_le hyz
      set a := (y - x) / x
      set b := (z - y) / x
      have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hxy) hx.le
      have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hyz) hx.le
      have hy_eq : y = x * (1 + a) := by dsimp [a]; field_simp [hx.ne']; ring
      have hz_eq : z = x * (1 + a + b) := by dsimp [a, b]; field_simp [hx.ne']; ring
      set r := 1 + a + b
      have hr_ge1 : 1 ≤ r := by dsimp [r]; linarith
      have hr_pos : 0 < r := zero_lt_one.trans_le hr_ge1
      have hr_le_τ : r ≤ τ := by
        have h := hzτ; rw [hz_eq, mul_comm τ x] at h
        exact le_of_mul_le_mul_left h hx
      have hpoly := v7_stiffness_poly_pos ha hb
      have hden_pos : 0 < 4 * Real.sqrt ((x + y + z) * x * y * z) :=
        mul_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity))
      have hstep_r :
          ((x + y) ^ 2 + (y + z) ^ 2 + (z + x) ^ 2) /
              (4 * Real.sqrt ((x + y + z) * x * y * z)) ≤
            (Real.sqrt 3 / 2) * (r + r⁻¹) := by
        rw [div_le_iff₀ hden_pos]
        have hsq_le :
            (((x + y) ^ 2 + (y + z) ^ 2 + (z + x) ^ 2)) ^ 2 ≤
              ((Real.sqrt 3 / 2) * (r + r⁻¹) *
                (4 * Real.sqrt ((x + y + z) * x * y * z))) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, div_pow, hsq3_sq,
            Real.sq_sqrt (by positivity : 0 ≤ (x + y + z) * x * y * z)]
          have hr_inv : (r + r⁻¹) ^ 2 = (r ^ 2 + 1) ^ 2 / r ^ 2 := by
            field_simp [hr_pos.ne']
          rw [hr_inv, hy_eq, hz_eq]
          dsimp [r]
          have h1a_pos : 0 < 1 + a + b := by linarith
          have hrhs_eq :
              3 / 2 ^ 2 * (((1 + a + b) ^ 2 + 1) ^ 2 / (1 + a + b) ^ 2) *
                  (4 ^ 2 * ((x + x * (1 + a) + x * (1 + a + b)) * x *
                    (x * (1 + a)) * (x * (1 + a + b)))) =
                x ^ 4 * (12 * (1 + (1 + a) + (1 + a + b)) * (1 + a) * (1 + a + b) *
                  ((1 + a + b) ^ 2 + 1) ^ 2 / (1 + a + b) ^ 2) := by
            field_simp [h1a_pos.ne']; ring
          have hlhs_eq :
              ((x + x * (1 + a)) ^ 2 + (x * (1 + a) + x * (1 + a + b)) ^ 2 +
                  (x * (1 + a + b) + x) ^ 2) ^ 2 =
                x ^ 4 * (((1 + (1 + a)) ^ 2 + ((1 + a) + (1 + a + b)) ^ 2 +
                  ((1 + a + b) + 1) ^ 2) ^ 2) := by
            ring
          rw [hlhs_eq, hrhs_eq]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (le_div_iff₀ (sq_pos_of_pos h1a_pos)).mpr hpoly
        exact le_of_sq_le_sq hsq_le (by positivity)
      have hmono_r : r + r⁻¹ ≤ τ + τ⁻¹ := by
        have hdiff : (τ + τ⁻¹) - (r + r⁻¹) = (τ - r) * (r * τ - 1) / (r * τ) := by
          field_simp [hr_pos.ne', hτ_pos.ne']; ring
        have hrt_ge1 : 1 ≤ r * τ := one_le_mul_of_one_le_of_one_le hr_ge1 hτ_ge1
        have hnn : 0 ≤ (τ - r) * (r * τ - 1) / (r * τ) :=
          div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
        linarith
      exact hstep_r.trans (mul_le_mul_of_nonneg_left hmono_r (by positivity))
    -- Permute `(t₀, t₁, t₂)` into sorted order:
    have hsym : ∀ x y z : ℝ,
        ((x + y) ^ 2 + (y + z) ^ 2 + (z + x) ^ 2) /
            (4 * Real.sqrt ((x + y + z) * x * y * z)) =
          ((y + x) ^ 2 + (x + z) ^ 2 + (z + y) ^ 2) /
            (4 * Real.sqrt ((y + x + z) * y * x * z)) ∧
        ((x + y) ^ 2 + (y + z) ^ 2 + (z + x) ^ 2) /
            (4 * Real.sqrt ((x + y + z) * x * y * z)) =
          ((x + z) ^ 2 + (z + y) ^ 2 + (y + x) ^ 2) /
            (4 * Real.sqrt ((x + z + y) * x * z * y)) := by
      intro x y z
      refine ⟨?_, ?_⟩
      · have h1 : (x + y) ^ 2 + (y + z) ^ 2 + (z + x) ^ 2 =
            (y + x) ^ 2 + (x + z) ^ 2 + (z + y) ^ 2 := by ring
        have h2 : (x + y + z) * x * y * z = (y + x + z) * y * x * z := by ring
        rw [h1, h2]
      · have h1 : (x + y) ^ 2 + (y + z) ^ 2 + (z + x) ^ 2 =
            (x + z) ^ 2 + (z + y) ^ 2 + (y + x) ^ 2 := by ring
        have h2 : (x + y + z) * x * y * z = (x + z + y) * x * z * y := by ring
        rw [h1, h2]
    have hbd := fun u v ↦ C.canTangentLen_le_mul_canPackingDistortion u v
    rcases le_total t₀ t₁ with h01 | h10
    · rcases le_total t₁ t₂ with h12 | h21
      · exact hsorted ht₀_pos h01 h12 (hbd _ _)
      · rcases le_total t₀ t₂ with h02 | h20
        · rw [(hsym t₀ t₁ t₂).2]; exact hsorted ht₀_pos h02 h21 (hbd _ _)
        · rw [(hsym t₀ t₁ t₂).2, (hsym t₀ t₂ t₁).1]
          exact hsorted ht₂_pos h20 h01 (hbd _ _)
    · rcases le_total t₀ t₂ with h02 | h20
      · rw [(hsym t₀ t₁ t₂).1]; exact hsorted ht₁_pos h10 h02 (hbd _ _)
      · rcases le_total t₁ t₂ with h12 | h21
        · rw [(hsym t₀ t₁ t₂).1, (hsym t₁ t₀ t₂).2]; exact hsorted ht₁_pos h12 h20 (hbd _ _)
        · rw [(hsym t₀ t₁ t₂).2, (hsym t₀ t₂ t₁).1, (hsym t₂ t₀ t₁).2]
          exact hsorted ht₂_pos h21 h10 (hbd _ _)
  -- Cauchy–Binet local quadratic form bound on each cell `c : T.Cell`:
  have hcauchy_binet_cell : ∀ (T : PullingTriangulation C.P_can) (c : T.Cell)
      (f : C.P_can.Vertex → ℝ),
      let g : Fin 3 → ℝ := f ∘ T.cellVertex c
      let g_bar : ℝ := (g 0 + g 1 + g 2) / 3
      simplexVolume (T.simplex c) * ‖affineExtGrad (T.simplex c) g‖ ^ 2 ≤
        ((Real.sqrt 3 / 2) * τ) * ∑ i : Fin 3, (g i - g_bar) ^ 2 ∧
      ((Real.sqrt 3 / 2) * τ) * (∑ i : Fin 3, (g i - g_bar) ^ 2) =
        (τ / (2 * Real.sqrt 3)) *
          ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (i < ·), (g i - g j) ^ 2 := by
    intro T c f
    dsimp only
    set σ := T.simplex c
    set g : Fin 3 → ℝ := f ∘ T.cellVertex c
    set g_bar : ℝ := (g 0 + g 1 + g 2) / 3
    let h (i : Fin 3) : ℝ := g i - g_bar
    have hh_sum : h 0 + h 1 + h 2 = 0 := by dsimp [h, g_bar]; ring
    -- Pairwise difference identity `∑_{i < j} (g i - g j)^2 = 3 * ∑_i h i^2`:
    have hpair_id :
        (∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (i < ·), (g i - g j) ^ 2) =
          3 * ∑ i : Fin 3, (g i - g_bar) ^ 2 := by
      have hf0 : Finset.univ.filter ((0 : Fin 3) < ·) = {1, 2} := by decide
      have hf1 : Finset.univ.filter ((1 : Fin 3) < ·) = {2} := by decide
      have hf2 : Finset.univ.filter ((2 : Fin 3) < ·) = ∅ := by decide
      rw [Fin.sum_univ_three, Fin.sum_univ_three, hf0, hf1, hf2,
        Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_empty]
      dsimp [g_bar]
      ring
    have hpart2 :
        ((Real.sqrt 3 / 2) * τ) * (∑ i : Fin 3, (g i - g_bar) ^ 2) =
          (τ / (2 * Real.sqrt 3)) *
            ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (i < ·), (g i - g j) ^ 2 := by
      rw [hpair_id]
      have hcoef : (Real.sqrt 3 / 2) * τ = (τ / (2 * Real.sqrt 3)) * 3 := by
        field_simp [hsq3_pos.ne']
        rw [hsq3_sq]
      rw [hcoef]; ring
    refine ⟨?_, hpart2⟩
    -- Express `2D` inner product and norm on `Euc (3 - 1) = Euc 2`:
    have hin2 : ∀ x y : Euc (3 - 1), ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := fun x y ↦ by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
    have hnorm2 : ∀ x : Euc (3 - 1), ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := fun x ↦ by
      rw [← real_inner_self_eq_norm_sq, hin2]; ring
    set V_σ := simplexVolume σ
    have hV_pos : 0 < V_σ := simplexVolume_pos σ
    set b₀ := baryGrad σ 0
    set b₁ := baryGrad σ 1
    set b₂ := baryGrad σ 2
    have hb_sum : b₀ + b₁ + b₂ = 0 := by
      simpa [Fin.sum_univ_three, b₀, b₁, b₂, add_assoc] using sum_baryGrad_eq_zero σ
    have hb₂_eq : b₂ 0 = -(b₀ 0 + b₁ 0) ∧ b₂ 1 = -(b₀ 1 + b₁ 1) := by
      have h0 := congrArg (fun q : Euc (3 - 1) ↦ q 0) hb_sum
      have h1 := congrArg (fun q : Euc (3 - 1) ↦ q 1) hb_sum
      simp only [PiLp.add_apply, PiLp.zero_apply] at h0 h1
      exact ⟨by linarith, by linarith⟩
    -- Determinant identity `4 * V_σ ^ 2 * (b₀ 0 * b₁ 1 - b₀ 1 * b₁ 0) ^ 2 = 1`:
    set va := σ.vertex 0 - σ.vertex 2
    set vb := σ.vertex 1 - σ.vertex 2
    have hb0_va : ⟪b₀, va⟫ = 1 := by
      have h := baryCoord_sub_eq_inner σ 0 (σ.vertex 0) (σ.vertex 2)
      rw [baryCoord_vertex_eq, baryCoord_vertex_ne σ (by decide)] at h
      linarith
    have hb0_vb : ⟪b₀, vb⟫ = 0 := by
      have h := baryCoord_sub_eq_inner σ 0 (σ.vertex 1) (σ.vertex 2)
      rw [baryCoord_vertex_ne σ (by decide), baryCoord_vertex_ne σ (by decide)] at h
      linarith
    have hb1_va : ⟪b₁, va⟫ = 0 := by
      have h := baryCoord_sub_eq_inner σ 1 (σ.vertex 0) (σ.vertex 2)
      rw [baryCoord_vertex_ne σ (by decide), baryCoord_vertex_ne σ (by decide)] at h
      linarith
    have hb1_vb : ⟪b₁, vb⟫ = 1 := by
      have h := baryCoord_sub_eq_inner σ 1 (σ.vertex 1) (σ.vertex 2)
      rw [baryCoord_vertex_eq, baryCoord_vertex_ne σ (by decide)] at h
      linarith
    rw [hin2] at hb0_va hb0_vb hb1_va hb1_vb
    have hdet_prod :
        (b₀ 0 * b₁ 1 - b₀ 1 * b₁ 0) * (va 0 * vb 1 - va 1 * vb 0) = 1 := by
      calc (b₀ 0 * b₁ 1 - b₀ 1 * b₁ 0) * (va 0 * vb 1 - va 1 * vb 0)
          = (b₀ 0 * va 0 + b₀ 1 * va 1) * (b₁ 0 * vb 0 + b₁ 1 * vb 1) -
              (b₀ 0 * vb 0 + b₀ 1 * vb 1) * (b₁ 0 * va 0 + b₁ 1 * va 1) := by ring
        _ = 1 := by rw [hb0_va, hb1_vb, hb0_vb, hb1_va]; ring
    have hva_vb_area : (va 0 * vb 1 - va 1 * vb 0) ^ 2 = 4 * V_σ ^ 2 := by
      have hvol_sin := triangle_simplexVolume_eq_half_sin σ
        (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
      have hsin_prod := InnerProductGeometry.sin_angle_mul_norm_mul_norm va vb
      have h2vol_sq : (2 * V_σ) ^ 2 = ‖va‖ ^ 2 * ‖vb‖ ^ 2 - ⟪va, vb⟫ ^ 2 := by
        have hrew : 2 * V_σ =
            Real.sin (InnerProductGeometry.angle va vb) * (‖va‖ * ‖vb‖) := by
          dsimp [V_σ]; rw [hvol_sin]; dsimp [triangleOppositeAngle, va, vb]; ring
        rw [hrew, hsin_prod, Real.sq_sqrt]
        · simp only [real_inner_self_eq_norm_sq, sq]
        · have hcs := abs_real_inner_le_norm va vb
          have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
          rw [sq_abs, mul_pow] at hsq
          simp only [real_inner_self_eq_norm_sq, sq] at hsq ⊢
          linarith
      calc (va 0 * vb 1 - va 1 * vb 0) ^ 2
          = (va 0 ^ 2 + va 1 ^ 2) * (vb 0 ^ 2 + vb 1 ^ 2) -
              (va 0 * vb 0 + va 1 * vb 1) ^ 2 := by ring
        _ = ‖va‖ ^ 2 * ‖vb‖ ^ 2 - ⟪va, vb⟫ ^ 2 := by rw [hnorm2 va, hnorm2 vb, hin2 va vb]
        _ = (2 * V_σ) ^ 2 := h2vol_sq.symm
        _ = 4 * V_σ ^ 2 := by ring
    have h4V_det : 4 * V_σ ^ 2 * (b₀ 0 * b₁ 1 - b₀ 1 * b₁ 0) ^ 2 = 1 := by
      calc 4 * V_σ ^ 2 * (b₀ 0 * b₁ 1 - b₀ 1 * b₁ 0) ^ 2
          = (va 0 * vb 1 - va 1 * vb 0) ^ 2 * (b₀ 0 * b₁ 1 - b₀ 1 * b₁ 0) ^ 2 := by
            rw [← hva_vb_area]
        _ = ((b₀ 0 * b₁ 1 - b₀ 1 * b₁ 0) * (va 0 * vb 1 - va 1 * vb 0)) ^ 2 := by ring
        _ = 1 := by rw [hdet_prod]; ring
    -- `2 × 2` symmetric matrix `M_σ` entries, trace `S_σ`, and determinant `3 / 4`:
    set M00 := V_σ * (b₀ 0 ^ 2 + b₁ 0 ^ 2 + b₂ 0 ^ 2)
    set M01 := V_σ * (b₀ 0 * b₀ 1 + b₁ 0 * b₁ 1 + b₂ 0 * b₂ 1)
    set M11 := V_σ * (b₀ 1 ^ 2 + b₁ 1 ^ 2 + b₂ 1 ^ 2)
    have htr_M : M00 + M11 = V_σ * ∑ r : Fin 3, (simplexAltitude σ r)⁻¹ ^ 2 := by
      have hn_r : ∀ r : Fin 3, (simplexAltitude σ r)⁻¹ ^ 2 = ‖baryGrad σ r‖ ^ 2 := fun r ↦ by
        rw [norm_baryGrad_eq_inv_simplexAltitude σ (by decide) r]
      simp_rw [hn_r, Fin.sum_univ_three]
      change M00 + M11 = V_σ * (‖b₀‖ ^ 2 + ‖b₁‖ ^ 2 + ‖b₂‖ ^ 2)
      rw [hnorm2 b₀, hnorm2 b₁, hnorm2 b₂]
      dsimp [M00, M11]
      ring
    have hdet_M : M00 * M11 - M01 ^ 2 = 3 / 4 := by
      have hcb : M00 * M11 - M01 ^ 2 =
          3 * V_σ ^ 2 * (b₀ 0 * b₁ 1 - b₀ 1 * b₁ 0) ^ 2 := by
        dsimp [M00, M01, M11]
        rw [hb₂_eq.1, hb₂_eq.2]
        ring
      rw [hcb]
      linarith
    have hS_ub : M00 + M11 ≤ (Real.sqrt 3 / 2) * (τ + τ⁻¹) := by
      rw [htr_M]; exact hcell_stiff T c
    set lam := (Real.sqrt 3 / 2) * τ
    have hlam_pos : 0 < lam := by positivity
    have hN_tr : 0 ≤ (lam - M00) + (lam - M11) := by
      have : (Real.sqrt 3 / 2) * (τ + τ⁻¹) ≤ 2 * lam := by dsimp [lam]; linarith [hτ_inv_le]
      linarith
    have hN_det : 0 ≤ (lam - M00) * (lam - M11) - M01 ^ 2 := by
      have hexp : (lam - M00) * (lam - M11) - M01 ^ 2 =
          lam ^ 2 - (M00 + M11) * lam + (M00 * M11 - M01 ^ 2) := by ring
      rw [hexp, hdet_M]
      have hle_prod : (M00 + M11) * lam ≤ ((Real.sqrt 3 / 2) * (τ + τ⁻¹)) * lam :=
        mul_le_mul_of_nonneg_right hS_ub hlam_pos.le
      have hroot : lam ^ 2 - ((Real.sqrt 3 / 2) * (τ + τ⁻¹)) * lam + 3 / 4 = 0 := by
        dsimp [lam]
        field_simp [hτ_pos.ne']
        simp only [hsq3_sq]
        ring
      linarith
    have hpsd_2x2 : ∀ {A B C_m L_m : ℝ},
        0 ≤ (L_m - A) + (L_m - C_m) →
        0 ≤ (L_m - A) * (L_m - C_m) - B ^ 2 →
        ∀ x y : ℝ, A * x ^ 2 + 2 * B * x * y + C_m * y ^ 2 ≤ L_m * (x ^ 2 + y ^ 2) := by
      intro A B C_m L_m htr_nn hdet_nn x y
      have hA_nn : 0 ≤ L_m - A := by
        by_contra hlt; push Not at hlt
        have hC_pos : 0 < L_m - C_m := by linarith
        have hneg : (L_m - A) * (L_m - C_m) < 0 := mul_neg_of_neg_of_pos hlt hC_pos
        linarith [sq_nonneg B]
      suffices hpsd : 0 ≤ (L_m - A) * x ^ 2 - 2 * B * x * y + (L_m - C_m) * y ^ 2 by linarith
      rcases hA_nn.eq_or_lt with hA0 | hA_pos
      · have hB2 : B ^ 2 ≤ 0 := by
          rw [← hA0, zero_mul, zero_sub] at hdet_nn
          linarith
        have hB0 : B = 0 := sq_eq_zero_iff.mp (le_antisymm hB2 (sq_nonneg B))
        have hC_nn : 0 ≤ L_m - C_m := by linarith
        rw [← hA0, hB0]
        simpa using mul_nonneg hC_nn (sq_nonneg y)
      · have hmul_psd : 0 ≤ (L_m - A) *
            ((L_m - A) * x ^ 2 - 2 * B * x * y + (L_m - C_m) * y ^ 2) := by
          have hid : (L_m - A) *
              ((L_m - A) * x ^ 2 - 2 * B * x * y + (L_m - C_m) * y ^ 2) =
              ((L_m - A) * x - B * y) ^ 2 +
                ((L_m - A) * (L_m - C_m) - B ^ 2) * y ^ 2 := by ring
          rw [hid]
          exact add_nonneg (sq_nonneg _) (mul_nonneg hdet_nn (sq_nonneg y))
        exact nonneg_of_mul_nonneg_right hmul_psd hA_pos
    have hM_quad : ∀ x y : ℝ, M00 * x ^ 2 + 2 * M01 * x * y + M11 * y ^ 2 ≤
        lam * (x ^ 2 + y ^ 2) :=
      hpsd_2x2 hN_tr hN_det
    -- Apply `hM_quad` to `u := affineExtGrad σ g = h 0 • b₀ + h 1 • b₁ + h 2 • b₂`:
    set u := affineExtGrad σ g
    have hu_eq : u = h 0 • b₀ + h 1 • b₁ + h 2 • b₂ := by
      dsimp [u, affineExtGrad, b₀, b₁, b₂, h]
      rw [Fin.sum_univ_three]
      calc g 0 • baryGrad σ 0 + g 1 • baryGrad σ 1 + g 2 • baryGrad σ 2
          = (g 0 - g_bar) • baryGrad σ 0 + (g 1 - g_bar) • baryGrad σ 1 +
              (g 2 - g_bar) • baryGrad σ 2 +
              g_bar • (baryGrad σ 0 + baryGrad σ 1 + baryGrad σ 2) := by module
        _ = _ := by rw [hb_sum, smul_zero, add_zero]
    have hMu_eq : V_σ * (⟪b₀, u⟫ ^ 2 + ⟪b₁, u⟫ ^ 2 + ⟪b₂, u⟫ ^ 2) =
        M00 * u 0 ^ 2 + 2 * M01 * u 0 * u 1 + M11 * u 1 ^ 2 := by
      rw [hin2 b₀ u, hin2 b₁ u, hin2 b₂ u]
      dsimp [M00, M01, M11]
      ring
    have hu4 : ‖u‖ ^ 4 ≤ (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2) *
        (⟪b₀, u⟫ ^ 2 + ⟪b₁, u⟫ ^ 2 + ⟪b₂, u⟫ ^ 2) := by
      have hu2 : ‖u‖ ^ 2 = h 0 * ⟪b₀, u⟫ + h 1 * ⟪b₁, u⟫ + h 2 * ⟪b₂, u⟫ := by
        rw [← real_inner_self_eq_norm_sq]
        conv_lhs => rw [show ⟪u, u⟫ = ⟪h 0 • b₀ + h 1 • b₁ + h 2 • b₂, u⟫ by rw [← hu_eq]]
        rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_left]
      have h4 : ‖u‖ ^ 4 = (‖u‖ ^ 2) ^ 2 := by ring
      rw [h4, hu2]
      have hlagr :
          (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2) * (⟪b₀, u⟫ ^ 2 + ⟪b₁, u⟫ ^ 2 + ⟪b₂, u⟫ ^ 2) -
            (h 0 * ⟪b₀, u⟫ + h 1 * ⟪b₁, u⟫ + h 2 * ⟪b₂, u⟫) ^ 2 =
          (h 0 * ⟪b₁, u⟫ - h 1 * ⟪b₀, u⟫) ^ 2 +
            (h 1 * ⟪b₂, u⟫ - h 2 * ⟪b₁, u⟫) ^ 2 +
            (h 2 * ⟪b₀, u⟫ - h 0 * ⟪b₂, u⟫) ^ 2 := by ring
      have hnn : 0 ≤ (h 0 * ⟪b₁, u⟫ - h 1 * ⟪b₀, u⟫) ^ 2 +
          (h 1 * ⟪b₂, u⟫ - h 2 * ⟪b₁, u⟫) ^ 2 +
          (h 2 * ⟪b₀, u⟫ - h 0 * ⟪b₂, u⟫) ^ 2 := by positivity
      exact sub_nonneg.mp (hlagr ▸ hnn)
    rcases (sq_nonneg ‖u‖).eq_or_lt with hu0 | hu_pos
    · rw [← hu0, mul_zero]
      exact mul_nonneg hlam_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    · have hmul4 : V_σ * ‖u‖ ^ 4 ≤
          (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2) * (lam * ‖u‖ ^ 2) := by
        calc V_σ * ‖u‖ ^ 4
            ≤ V_σ * ((h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2) *
                (⟪b₀, u⟫ ^ 2 + ⟪b₁, u⟫ ^ 2 + ⟪b₂, u⟫ ^ 2)) :=
              mul_le_mul_of_nonneg_left hu4 hV_pos.le
          _ = (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2) *
                (M00 * u 0 ^ 2 + 2 * M01 * u 0 * u 1 + M11 * u 1 ^ 2) := by
              rw [← hMu_eq]; ring
          _ ≤ (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2) * (lam * (u 0 ^ 2 + u 1 ^ 2)) :=
              mul_le_mul_of_nonneg_left (hM_quad (u 0) (u 1)) (by positivity)
          _ = (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2) * (lam * ‖u‖ ^ 2) := by rw [← hnorm2 u]
      have hcancel : V_σ * ‖u‖ ^ 2 ≤ lam * (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2) := by
        have h1 : (V_σ * ‖u‖ ^ 2) * ‖u‖ ^ 2 ≤ (lam * (h 0 ^ 2 + h 1 ^ 2 + h 2 ^ 2)) * ‖u‖ ^ 2 :=
          by linarith [show V_σ * ‖u‖ ^ 4 = (V_σ * ‖u‖ ^ 2) * ‖u‖ ^ 2 by ring]
        exact le_of_mul_le_mul_right h1 hu_pos
      simpa [Fin.sum_univ_three, h, add_assoc] using hcancel
  -- Step 2: Global `dirichletEnergyP1 f ≤ (2 |E| τ / (√3 A_can)) * graphDirichletForm RW f`:
  have hdir_p1_ub : ∀ (T : PullingTriangulation C.P_can) (f : C.P_can.Vertex → ℝ),
      T.toIntrinsicDeltaComplex.dirichletEnergyP1 f ≤
        (2 * (C.P_can.oneSkeleton.edgeFinset.card : ℝ) * τ /
            (Real.sqrt 3 * (boundaryArea C.P_can).toReal)) *
          graphDirichletForm C.P_can (conductanceRW C.P_can) f := by
    intro T f
    set A_can := (boundaryArea C.P_can).toReal
    have hA_pos : 0 < A_can := T.boundaryArea_toReal_pos
    have hE_pos_nat : 0 < C.P_can.oneSkeleton.edgeFinset.card :=
      oneSkeleton_edgeFinset_card_pos C.P_can (by decide)
    have h2E_pos : 0 < 2 * (C.P_can.oneSkeleton.edgeFinset.card : ℝ) := by
      have : (0 : ℝ) < (C.P_can.oneSkeleton.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hE_pos_nat
      linarith
    -- Every ordered adjacent pair `(u, v)` (`Adj u v`) occurs in `≤ 2` cells `c : T.Cell`:
    have hcell_pair_sum :
        (∑ c : T.Cell,
          ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (i < ·),
            (f (T.cellVertex c i) - f (T.cellVertex c j)) ^ 2) ≤
        ∑ u : C.P_can.Vertex, ∑ v ∈ C.P_can.oneSkeleton.neighborFinset u, (f u - f v) ^ 2 := by
      -- Symmetrize `i < j` to `(1 / 2) * ∑_{i ≠ j}`:
      have hsym_c : ∀ c : T.Cell,
          (∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (i < ·),
            (f (T.cellVertex c i) - f (T.cellVertex c j)) ^ 2) =
          (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (· ≠ i),
            (f (T.cellVertex c i) - f (T.cellVertex c j)) ^ 2 := by
        intro c
        set g : Fin 3 → ℝ := f ∘ T.cellVertex c
        have hf0 : Finset.univ.filter ((0 : Fin 3) < ·) = {1, 2} := by decide
        have hf1 : Finset.univ.filter ((1 : Fin 3) < ·) = {2} := by decide
        have hf2 : Finset.univ.filter ((2 : Fin 3) < ·) = ∅ := by decide
        have hn0 : Finset.univ.filter (· ≠ (0 : Fin 3)) = {1, 2} := by decide
        have hn1 : Finset.univ.filter (· ≠ (1 : Fin 3)) = {0, 2} := by decide
        have hn2 : Finset.univ.filter (· ≠ (2 : Fin 3)) = {0, 1} := by decide
        change (∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (i < ·), (g i - g j) ^ 2) =
          (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (· ≠ i), (g i - g j) ^ 2
        rw [Fin.sum_univ_three, Fin.sum_univ_three, hf0, hf1, hf2, hn0, hn1, hn2,
          Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_empty,
          Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
        ring
      simp_rw [hsym_c, ← Finset.mul_sum]
      -- Each `(c, i, j)` (`j ≠ i`) maps injectively to `(u, v, F) = (c_i, c_j, cellFacet c)`, and
      -- for fixed `(u, v)` (`Adj u v`), at most `2` facets contain `{u, v}`!
      have hterm_c : ∀ c : T.Cell,
          (∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (· ≠ i),
            (f (T.cellVertex c i) - f (T.cellVertex c j)) ^ 2) =
          ∑ u : C.P_can.Vertex, ∑ v ∈ C.P_can.oneSkeleton.neighborFinset u,
            (if u ∈ (T.cellFacet c).vertices ∧ v ∈ (T.cellFacet c).vertices then
              (f u - f v) ^ 2 else 0) := by
        intro c
        have himg_c : Finset.univ.image (T.cellVertex c) = (T.cellFacet c).vertices := by
          apply Finset.eq_of_subset_of_card_le
          · intro q hq
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hq
            exact T.cellVertex_mem_facet c r
          · rw [hSimp.facet_card_eq (T.cellFacet c),
              Finset.card_image_of_injective Finset.univ (T.cellVertex_injective c),
              Finset.card_univ, Fintype.card_fin]
        -- Bijection between `(i, j)` (`j ≠ i`) and `(u, v)` (`u ≠ v` in `(cellFacet c).vertices`):
        have hsub_nbr : ∀ u : C.P_can.Vertex,
            (∑ v ∈ C.P_can.oneSkeleton.neighborFinset u,
              if u ∈ (T.cellFacet c).vertices ∧ v ∈ (T.cellFacet c).vertices then
                (f u - f v) ^ 2 else 0) =
            ∑ v : C.P_can.Vertex,
              if u ∈ (T.cellFacet c).vertices ∧ v ∈ (T.cellFacet c).vertices then
                (f u - f v) ^ 2 else 0 := fun u ↦
          Finset.sum_subset (Finset.subset_univ _) fun v _ hv_not ↦ by
            have hna : ¬ C.P_can.oneSkeleton.Adj u v :=
              fun ha ↦ hv_not ((C.P_can.oneSkeleton.mem_neighborFinset u v).mpr ha)
            by_cases hmem : u ∈ (T.cellFacet c).vertices ∧ v ∈ (T.cellFacet c).vertices
            · by_cases huv : u = v
              · rw [huv, sub_self, sq, mul_zero, ite_self]
              · exact (hna (hSimp.adj_of_mem_facet hmem.1 hmem.2 huv)).elim
            · exact ite_eq_right_iff.mpr fun h ↦ (hmem h).elim
        simp_rw [hsub_nbr]
        -- Expand `u, v` restricted to `(T.cellFacet c).vertices = image (T.cellVertex c)`:
        have hrhs_im :
            (∑ u : C.P_can.Vertex, ∑ v : C.P_can.Vertex,
              if u ∈ (T.cellFacet c).vertices ∧ v ∈ (T.cellFacet c).vertices then
                (f u - f v) ^ 2 else 0) =
            ∑ u ∈ (T.cellFacet c).vertices, ∑ v ∈ (T.cellFacet c).vertices, (f u - f v) ^ 2 := by
          calc (∑ u : C.P_can.Vertex, ∑ v : C.P_can.Vertex,
                  if u ∈ (T.cellFacet c).vertices ∧ v ∈ (T.cellFacet c).vertices then
                    (f u - f v) ^ 2 else 0)
              = ∑ u : C.P_can.Vertex,
                  if u ∈ (T.cellFacet c).vertices then
                    ∑ v ∈ (T.cellFacet c).vertices, (f u - f v) ^ 2 else 0 := by
                refine Finset.sum_congr rfl fun u _ ↦ ?_
                by_cases hu : u ∈ (T.cellFacet c).vertices
                · simp only [hu, true_and, ↓reduceIte, ← Finset.sum_filter, Finset.filter_univ_mem]
                · simp [hu]
            _ = _ := by rw [← Finset.sum_filter, Finset.filter_univ_mem]
        rw [hrhs_im, ← himg_c, Finset.sum_image (fun _ _ _ _ h ↦ T.cellVertex_injective c h)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_image (fun _ _ _ _ h ↦ T.cellVertex_injective c h)]
        conv_rhs =>
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [sub_self, zero_pow (by decide : 2 ≠ 0), zero_add]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j; simp
      simp_rw [hterm_c]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; arg 2; ext u; rw [Finset.sum_comm]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv ↦ ?_
      have hadj : C.P_can.oneSkeleton.Adj u v :=
        (C.P_can.oneSkeleton.mem_neighborFinset u v).mp hv
      have hcard_le2 :
          ((Finset.univ : Finset T.Cell).filter
            (fun c ↦ u ∈ (T.cellFacet c).vertices ∧ v ∈ (T.cellFacet c).vertices)).card ≤ 2 := by
        set S_fac := C.P_can.facets.filter (fun F : C.P_can.Facet ↦ u ∈ F.vertices ∧ v ∈ F.vertices)
        have hcard_fac : S_fac.card = 2 := dim3_edge_incident_facets_card C.P_can hadj
        have hbij : ((Finset.univ : Finset T.Cell).filter
            (fun c ↦ u ∈ (T.cellFacet c).vertices ∧ v ∈ (T.cellFacet c).vertices)).card =
            S_fac.card := by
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
            obtain ⟨c, hc⟩ := Finset.card_pos.mp
              (by omega : 0 < (Finset.univ.filter (fun c : T.Cell ↦ T.cellFacet c = F)).card)
            have hcF : T.cellFacet c = F := (Finset.mem_filter.mp hc).2
            exact ⟨c, Finset.mem_filter.mpr
              ⟨Finset.mem_univ c, hcF ▸ (Finset.mem_filter.mp hF).2⟩, hcF⟩
        omega
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc_r : (((Finset.univ : Finset T.Cell).filter
          (fun c ↦ u ∈ (T.cellFacet c).vertices ∧ v ∈ (T.cellFacet c).vertices)).card : ℝ) ≤ 2 :=
        by exact_mod_cast hcard_le2
      nlinarith [sq_nonneg (f u - f v)]
    rw [T.toIntrinsicDeltaComplex.dirichletEnergyP1_eq_sum_cells f]
    have hsum_cells :
        (∑ c : T.Cell, simplexVolume (T.simplex c) *
          ‖affineExtGrad (T.simplex c) (f ∘ T.cellVertex c)‖ ^ 2) ≤
        (τ / (2 * Real.sqrt 3)) *
          ∑ u : C.P_can.Vertex, ∑ v ∈ C.P_can.oneSkeleton.neighborFinset u, (f u - f v) ^ 2 := by
      calc (∑ c : T.Cell, simplexVolume (T.simplex c) *
              ‖affineExtGrad (T.simplex c) (f ∘ T.cellVertex c)‖ ^ 2)
          ≤ ∑ c : T.Cell, (τ / (2 * Real.sqrt 3)) *
              ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (i < ·),
                (f (T.cellVertex c i) - f (T.cellVertex c j)) ^ 2 :=
            Finset.sum_le_sum fun c _ ↦ by
              have hcb := hcauchy_binet_cell T c f
              exact hcb.1.trans_eq hcb.2
        _ = (τ / (2 * Real.sqrt 3)) *
              ∑ c : T.Cell, ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (i < ·),
                (f (T.cellVertex c i) - f (T.cellVertex c j)) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hcell_pair_sum (by positivity)
    -- Substitute `∑ u, ∑_{v~u} (f u - f v)^2 = 4 * |E| * graphDirichletForm RW f`:
    have hrw_rel :
        (∑ u : C.P_can.Vertex, ∑ v ∈ C.P_can.oneSkeleton.neighborFinset u, (f u - f v) ^ 2) =
          4 * (C.P_can.oneSkeleton.edgeFinset.card : ℝ) *
            graphDirichletForm C.P_can (conductanceRW C.P_can) f := by
      have h1 := (canonical_conformal_poincare C hseg hSimp (le_max_left 3 _) (le_max_right 3 _)
        (by linarith [C.one_lt_canCircumradius] : 1 < R₀_tmp) (by dsimp [R₀_tmp]; linarith) f).1
      linarith
    rw [hrw_rel] at hsum_cells
    have hdiv := mul_le_mul_of_nonneg_left hsum_cells (inv_nonneg.mpr hA_pos.le)
    refine hdiv.trans_eq ?_
    set D_f := graphDirichletForm C.P_can (conductanceRW C.P_can) f
    set E_r := (C.P_can.oneSkeleton.edgeFinset.card : ℝ)
    calc A_can⁻¹ * ((τ / (2 * Real.sqrt 3)) * (4 * E_r * D_f))
        = (2 * E_r * τ) * (Real.sqrt 3)⁻¹ * A_can⁻¹ * D_f := by
          simp only [div_eq_mul_inv, mul_inv]; ring
      _ = (2 * E_r * τ / (Real.sqrt 3 * A_can)) * D_f := by
          simp only [div_eq_mul_inv, mul_inv]; ring
  exact ⟨fun T c ↦ ⟨hcell_stiff T c, hτ_inv_le, hcauchy_binet_cell T c⟩, hdir_p1_ub⟩

-- tier: T2
theorem canonical_simplex_stiffness_and_cauchy_binet {P : ConvexPolytope 3}
    (C : CanonicalMidsphere3 P) (hseg : C.HasEdgeSegmentTangency)
    (hSimp : IsSimplicialPolytope C.P_can) :
    let τ := C.canPackingDistortion
    let t_min := C.canTangentMin
    let D_can := boundaryDiam C.P_can
    let N_V := (Fintype.card P.Vertex : ℝ)
    (∀ (T : PullingTriangulation C.P_can) (c : T.Cell),
      simplexVolume (T.simplex c) *
          (∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2) ≤
        (Real.sqrt 3 / 2) * (τ + τ⁻¹) ∧
      (Real.sqrt 3 / 2) * (τ + τ⁻¹) ≤ Real.sqrt 3 * τ ∧
      ∀ f : C.P_can.Vertex → ℝ,
        let g : Fin 3 → ℝ := f ∘ T.cellVertex c
        let g_bar : ℝ := (g 0 + g 1 + g 2) / 3
        simplexVolume (T.simplex c) * ‖affineExtGrad (T.simplex c) g‖ ^ 2 ≤
          ((Real.sqrt 3 / 2) * τ) * ∑ i : Fin 3, (g i - g_bar) ^ 2 ∧
        ((Real.sqrt 3 / 2) * τ) * (∑ i : Fin 3, (g i - g_bar) ^ 2) =
          (τ / (2 * Real.sqrt 3)) *
            ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (i < ·), (g i - g j) ^ 2) ∧
    (∀ (T : PullingTriangulation C.P_can) (f : C.P_can.Vertex → ℝ),
      T.toIntrinsicDeltaComplex.dirichletEnergyP1 f ≤
        (2 * (C.P_can.oneSkeleton.edgeFinset.card : ℝ) * τ /
            (Real.sqrt 3 * (boundaryArea C.P_can).toReal)) *
          graphDirichletForm C.P_can (conductanceRW C.P_can) f) ∧
    (∀ T : PullingTriangulation C.P_can,
      maxConductanceDeg C.P_can T ≤ 2 * τ / (C.r_mid ^ 2 * t_min ^ 2) ∧
      maxConductanceDegOf C.P_can
        (orbitAvgConductance C.P_can T) (orbitAvgBaryWeight C.P_can T) ≤
          2 * τ / (C.r_mid ^ 2 * t_min ^ 2) ∧
      Real.pi ^ 2 * C.r_mid ^ 2 * t_min ^ 2 / (8 * D_can ^ 2 * τ) ≤
        spectralGapStd C.P_can T) ∧
    (Real.pi ^ 2 * C.r_mid ^ 2 * t_min ^ 2 / (4 * D_can ^ 2 * τ) ≤ spectralGapRW P ∧
      3 / ((7 * N_V - 8) * τ ^ 3 * (1 + 12 * τ ^ 2 / N_V)) ≤
        Real.pi ^ 2 * C.r_mid ^ 2 * t_min ^ 2 / (4 * D_can ^ 2 * τ) ∧
      3 / ((7 * N_V - 8) * τ ^ 3 * (1 + 12 * τ ^ 2 / N_V)) ≤ spectralGapRW P) ∧
    (∀ {τ₀ : ℝ}, 1 ≤ τ₀ → τ ≤ τ₀ →
      let c_rw := 3 / (7 * τ₀ ^ 3 * (1 + 3 * τ₀ ^ 2))
      let c_std := 3 / (14 * τ₀ ^ 3 * (1 + 3 * τ₀ ^ 2))
      let C_rw_hi := 8 * Real.pi * (1 + τ₀) / 3
      0 < c_rw ∧ 0 < c_std ∧ 0 < C_rw_hi ∧
      c_rw / N_V ≤ spectralGapRW P ∧
      spectralGapRW P ≤ C_rw_hi / N_V ∧
      ∀ T : PullingTriangulation C.P_can,
        c_std / N_V ≤ spectralGapStd C.P_can T) := by
  dsimp only
  set τ := C.canPackingDistortion
  set t_min := C.canTangentMin
  set t_max := C.canTangentMax
  set D_can := boundaryDiam C.P_can
  set N_V := (Fintype.card P.Vertex : ℝ)
  have hτ_ge1 : 1 ≤ τ := C.one_le_canPackingDistortion
  have hτ_pos : 0 < τ := C.canPackingDistortion_pos
  have htmin_pos : 0 < t_min := C.canTangentMin_pos
  have htmax_pos : 0 < t_max := C.canTangentMax_pos
  have hD_pos : 0 < D_can := boundaryDiam_pos C.P_can (by decide)
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hτ_inv_le : (Real.sqrt 3 / 2) * (τ + τ⁻¹) ≤ Real.sqrt 3 * τ := by
    have hinv1 : τ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hτ_ge1
    nlinarith
  obtain ⟨hstep1, hdir_p1_ub⟩ := canonical_simplex_stiffness_and_p1_ub C hseg hSimp
  have hcell_stiff : ∀ (T : PullingTriangulation C.P_can) (c : T.Cell),
      simplexVolume (T.simplex c) *
          (∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2) ≤
        (Real.sqrt 3 / 2) * (τ + τ⁻¹) := fun T c ↦ (hstep1 T c).1
  have hcauchy_binet_cell : ∀ (T : PullingTriangulation C.P_can) (c : T.Cell)
      (f : C.P_can.Vertex → ℝ),
      let g : Fin 3 → ℝ := f ∘ T.cellVertex c
      let g_bar : ℝ := (g 0 + g 1 + g 2) / 3
      simplexVolume (T.simplex c) * ‖affineExtGrad (T.simplex c) g‖ ^ 2 ≤
        ((Real.sqrt 3 / 2) * τ) * ∑ i : Fin 3, (g i - g_bar) ^ 2 ∧
      ((Real.sqrt 3 / 2) * τ) * (∑ i : Fin 3, (g i - g_bar) ^ 2) =
        (τ / (2 * Real.sqrt 3)) *
          ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (i < ·), (g i - g j) ^ 2 :=
    fun T c ↦ (hstep1 T c).2.2
  -- Step 3: `maxConductanceDeg ≤ 2 * τ / (C.r_mid^2 * t_min^2)` and `spectralGapStd` bound:
  have hcond_and_std : ∀ T : PullingTriangulation C.P_can,
      maxConductanceDeg C.P_can T ≤ 2 * τ / (C.r_mid ^ 2 * t_min ^ 2) ∧
      maxConductanceDegOf C.P_can
        (orbitAvgConductance C.P_can T) (orbitAvgBaryWeight C.P_can T) ≤
          2 * τ / (C.r_mid ^ 2 * t_min ^ 2) ∧
      Real.pi ^ 2 * C.r_mid ^ 2 * t_min ^ 2 / (8 * D_can ^ 2 * τ) ≤
        spectralGapStd C.P_can T := by
    intro T
    set A_can := (boundaryArea C.P_can).toReal
    have hA_pos : 0 < A_can := T.boundaryArea_toReal_pos
    -- Exact per-edge upper bound `A_can * routedConductance u v ≤ (2 / √3) * ...`? Even better:
    -- Let's bound `A_can * routedConductance C.P_can T u v ≤ 2 * τ / √3`?
    -- Wait: `(1/3) * S_c ≤ (1/3) * √3 * τ = τ / √3`, summed over `≤ 2` cells gives `≤ 2 * τ / √3`!!
    -- AND `T.baryWeight u ≥ (deg u) * C.r_mid^2 * t_min^2 / (√3 * A_can)`!!
    -- WAIT A SECOND!! CHECK THAT!!
    -- `∑_{v ~ u} routedConductance u v ≤ (deg u) * (2 * τ / (√3 * A_can))`,
    -- AND `T.baryWeight u ≥ (deg u) * (C.r_mid^2 * t_min^2 / (√3 * A_can))`!!
    -- DIVIDE THE TWO: `(deg u)` AND `(√3 * A_can)` CANCEL IDENTICALLY, GIVING
    -- `(∑_{v ~ u} routedConductance u v) / T.baryWeight u ≤ 2 * τ / (C.r_mid^2 * t_min^2)`!!
    -- Wait: what about `orbitAvgConductance` / `orbitAvgBaryWeight`?
    -- Look: `orbitAvgBaryWeight u = |Aut|⁻¹ ∑_g T.baryWeight (g⁻¹ u)` and
    -- `∑_{v ~ u} orbitAvgConductance u v`
    --   `= |Aut|⁻¹ ∑_g ∑_{v' ~ g⁻¹ u} routedConductance (g⁻¹ u) v'`!
    -- SINCE FOR **EVERY** `u' := g⁻¹ u`,
    --   `∑_{v' ~ u'} routedConductance u' v' ≤ (2 * τ / (C.r_mid^2 * t_min^2)) * T.baryWeight u'`,
    -- SUMMING OVER `g ∈ Aut` IMMEDIATELY GIVES THE EXACT SAME BOUND FOR `orbitAvg` TOO!!
    have hcell_vol_lb : ∀ c : T.Cell,
        Real.sqrt 3 * C.r_mid ^ 2 * t_min ^ 2 ≤ simplexVolume (T.simplex c) := by
      intro c
      rw [canonical_cell_simplexVolume_eq C hseg hSimp T c]
      have h0 := C.canTangentMin_le (T.cellVertex c 0)
      have h1 := C.canTangentMin_le (T.cellVertex c 1)
      have h2 := C.canTangentMin_le (T.cellVertex c 2)
      have hprod : 3 * t_min ^ 4 ≤
          (C.canTangentLen (T.cellVertex c 0) + C.canTangentLen (T.cellVertex c 1) +
            C.canTangentLen (T.cellVertex c 2)) *
          C.canTangentLen (T.cellVertex c 0) * C.canTangentLen (T.cellVertex c 1) *
          C.canTangentLen (T.cellVertex c 2) := by
        have hs : 3 * t_min ≤ C.canTangentLen (T.cellVertex c 0) +
            C.canTangentLen (T.cellVertex c 1) + C.canTangentLen (T.cellVertex c 2) := by linarith
        have hp12 : t_min * t_min ≤
            C.canTangentLen (T.cellVertex c 1) * C.canTangentLen (T.cellVertex c 2) :=
          mul_le_mul h1 h2 htmin_pos.le (C.canTangentLen_pos _).le
        have hp012 : t_min * (t_min * t_min) ≤
            C.canTangentLen (T.cellVertex c 0) *
              (C.canTangentLen (T.cellVertex c 1) * C.canTangentLen (T.cellVertex c 2)) :=
          mul_le_mul h0 hp12 (mul_nonneg htmin_pos.le htmin_pos.le) (C.canTangentLen_pos _).le
        calc 3 * t_min ^ 4 = (3 * t_min) * (t_min * (t_min * t_min)) := by ring
          _ ≤ _ := by
              have hm := mul_le_mul hs hp012
                (mul_nonneg htmin_pos.le (mul_nonneg htmin_pos.le htmin_pos.le))
                (add_nonneg (add_nonneg (C.canTangentLen_pos _).le (C.canTangentLen_pos _).le)
                  (C.canTangentLen_pos _).le)
              linarith
      have hsq_rt : Real.sqrt 3 * t_min ^ 2 ≤
          Real.sqrt ((C.canTangentLen (T.cellVertex c 0) +
              C.canTangentLen (T.cellVertex c 1) + C.canTangentLen (T.cellVertex c 2)) *
            C.canTangentLen (T.cellVertex c 0) * C.canTangentLen (T.cellVertex c 1) *
            C.canTangentLen (T.cellVertex c 2)) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 3 * t_min ^ 2)]
        refine Real.sqrt_le_sqrt ?_
        rw [mul_pow, hsq3_sq]
        linarith
      calc Real.sqrt 3 * C.r_mid ^ 2 * t_min ^ 2
          = C.r_mid ^ 2 * (Real.sqrt 3 * t_min ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq_rt (sq_nonneg _)
    -- Sum of `routedConductance u v` over `v ∈ neighborFinset u` via cell incidence:
    have hsum_routed_eq : ∀ u : C.P_can.Vertex,
        ∑ v ∈ C.P_can.oneSkeleton.neighborFinset u, routedConductance C.P_can T u v =
          (2 / (3 * A_can)) *
            ∑ c ∈ Finset.univ.filter (fun c : T.Cell ↦ ∃ i : Fin 3, T.cellVertex c i = u),
              simplexVolume (T.simplex c) *
                ∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2 := by
      intro u
      have hv_adj : ∀ v ∈ C.P_can.oneSkeleton.neighborFinset u, C.P_can.oneSkeleton.Adj u v :=
        fun v hv ↦ (C.P_can.oneSkeleton.mem_neighborFinset u v).mp hv
      have hrouted_uv : ∀ v ∈ C.P_can.oneSkeleton.neighborFinset u,
          routedConductance C.P_can T u v =
            ∑ c : T.Cell,
              ((Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦
                  p.1 < p.2 ∧ s(T.cellVertex c p.1, T.cellVertex c p.2) = s(u, v))).card : ℝ) *
                (simplexVolume (T.simplex c) / (3 * A_can) *
                  ∑ w : Fin 3, (simplexAltitude (T.simplex c) w)⁻¹ ^ 2) := by
        intro v hv
        have hadj := hv_adj v hv
        simp only [routedConductance, hadj, ↓reduceIte]
        have h3_cast : ((3 : ℕ) : ℝ) = 3 := by norm_num
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hp_eval : ∀ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p ↦ p.1 < p.2),
            (if s(u, v) ∈ (cellPairShortestWalk C.P_can T c p.1 p.2).edges
              then ((cellPairShortestWalk C.P_can T c p.1 p.2).length : ℝ) else 0) =
            if s(T.cellVertex c p.1, T.cellVertex c p.2) = s(u, v) then 1 else 0 := by
          intro p hp
          have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          have hadj_p : C.P_can.oneSkeleton.Adj (T.cellVertex c p.1) (T.cellVertex c p.2) :=
            hSimp.adj_of_mem_facet (T.cellVertex_mem_facet c p.1) (T.cellVertex_mem_facet c p.2)
              ((T.cellVertex_injective c).ne hlt.ne)
          obtain ⟨hlen1, hed1⟩ := liftedFacetWalk_edges_of_adj C.P_can (T.cellFacet c)
            (x := ⟨T.cellVertex c p.1, T.cellVertex_mem_facet c p.1⟩)
            (y := ⟨T.cellVertex c p.2, T.cellVertex_mem_facet c p.2⟩) hadj_p
          have hmem_s : s(u, v) ∈ (cellPairShortestWalk C.P_can T c p.1 p.2).edges ↔
              s(T.cellVertex c p.1, T.cellVertex c p.2) = s(u, v) := by
            change s(u, v) ∈ (liftedFacetWalk C.P_can (T.cellFacet c) _ _).edges ↔ _
            rw [hed1, List.mem_singleton, eq_comm]
          have hlen_val : ((cellPairShortestWalk C.P_can T c p.1 p.2).length : ℝ) = 1 := by
            change ((liftedFacetWalk C.P_can (T.cellFacet c) _ _).length : ℝ) = 1
            rw [hlen1, Nat.cast_one]
          by_cases hs_eq : s(T.cellVertex c p.1, T.cellVertex c p.2) = s(u, v)
          · simp only [hmem_s.mpr hs_eq, hs_eq, ↓reduceIte, hlen_val]
          · have hm_not : s(u, v) ∉ (cellPairShortestWalk C.P_can T c p.1 p.2).edges :=
              fun hm ↦ hs_eq (hmem_s.mp hm)
            simp only [hm_not, hs_eq, ↓reduceIte]
        rw [Finset.sum_congr rfl hp_eval, ← Finset.sum_filter, Finset.filter_filter,
          Finset.sum_const, nsmul_eq_mul, mul_one, h3_cast]
        dsimp [A_can]
        ring
      rw [Finset.sum_congr rfl hrouted_uv, Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      -- For each cell `c`, the inner `v`-sum equals `2` if `∃ i, cellVertex c i = u`, else `0`:
      have hcount_2 : ∀ c : T.Cell,
          (∑ v ∈ C.P_can.oneSkeleton.neighborFinset u,
            ((Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦
                p.1 < p.2 ∧ s(T.cellVertex c p.1, T.cellVertex c p.2) = s(u, v))).card : ℝ)) =
          if ∃ i : Fin 3, T.cellVertex c i = u then 2 else 0 := by
        intro c
        by_cases hex : ∃ i : Fin 3, T.cellVertex c i = u
        · simp only [hex, ↓reduceIte]
          obtain ⟨i₀, hi₀⟩ := hex
          -- The unordered pairs `{p.1 < p.2}` meeting `i₀` have card `2`:
          set P_inc := Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦
            p.1 < p.2 ∧ (p.1 = i₀ ∨ p.2 = i₀))
          have hP_card : P_inc.card = 2 := by fin_cases i₀ <;> decide
          -- Bijection / partition of `P_inc` across `v ∈ neighborFinset u`:
          have hpart_sum :
              (∑ v ∈ C.P_can.oneSkeleton.neighborFinset u,
                (Finset.univ.filter (fun p : Fin 3 × Fin 3 ↦
                    p.1 < p.2 ∧ s(T.cellVertex c p.1, T.cellVertex c p.2) = s(u, v))).card) =
              P_inc.card := by
            rw [← Finset.card_biUnion
              (fun v₁ _ v₂ _ hne ↦ Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ by
              have e1 := (Finset.mem_filter.mp hp₁).2.2
              have e2 := (Finset.mem_filter.mp hp₂).2.2
              rcases Sym2.eq_iff.mp (e1.symm.trans e2) with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
              · exact hne rfl
              · exact hne rfl)]
            congr 1
            ext p
            simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, P_inc]
            constructor
            · rintro ⟨v, _, hlt, hs_eq⟩
              refine ⟨hlt, ?_⟩
              rcases Sym2.eq_iff.mp hs_eq with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact Or.inl (T.cellVertex_injective c (h1.trans hi₀.symm))
              · exact Or.inr (T.cellVertex_injective c (h2.trans hi₀.symm))
            · rintro ⟨hlt, hp_or⟩
              rcases hp_or with rfl | rfl
              · have hne_v : T.cellVertex c p.1 ≠ T.cellVertex c p.2 :=
                  (T.cellVertex_injective c).ne hlt.ne
                have hadj_p : C.P_can.oneSkeleton.Adj u (T.cellVertex c p.2) := by
                  rw [← hi₀]
                  exact hSimp.adj_of_mem_facet (T.cellVertex_mem_facet c p.1)
                    (T.cellVertex_mem_facet c p.2) hne_v
                exact ⟨T.cellVertex c p.2,
                  (C.P_can.oneSkeleton.mem_neighborFinset u _).mpr hadj_p,
                  hlt, by rw [hi₀]⟩
              · have hne_v : T.cellVertex c p.2 ≠ T.cellVertex c p.1 :=
                  (T.cellVertex_injective c).ne hlt.ne'
                have hadj_p : C.P_can.oneSkeleton.Adj u (T.cellVertex c p.1) := by
                  rw [← hi₀]
                  exact hSimp.adj_of_mem_facet (T.cellVertex_mem_facet c p.2)
                    (T.cellVertex_mem_facet c p.1) hne_v
                exact ⟨T.cellVertex c p.1,
                  (C.P_can.oneSkeleton.mem_neighborFinset u _).mpr hadj_p,
                  hlt, by rw [hi₀, Sym2.eq_swap]⟩
          exact_mod_cast hpart_sum.trans hP_card
        · simp only [hex, ↓reduceIte]
          refine Finset.sum_eq_zero fun v _ ↦ ?_
          rw [Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro p _ ⟨_, hs_eq⟩
          rcases Sym2.eq_iff.mp hs_eq with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact hex ⟨p.1, h1⟩
          · exact hex ⟨p.2, h2⟩
      simp_rw [hcount_2]
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hex : ∃ i : Fin 3, T.cellVertex c i = u
      · simp only [hex, ↓reduceIte]; ring
      · simp only [hex, ↓reduceIte, zero_mul]
    have hbw_eq : ∀ u : C.P_can.Vertex,
        T.baryWeight u = (1 / (3 * A_can)) *
          ∑ c ∈ Finset.univ.filter (fun c : T.Cell ↦ ∃ i : Fin 3, T.cellVertex c i = u),
            simplexVolume (T.simplex c) := by
      intro u
      rw [T.baryWeight_eq_sum_cells u]
      have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
      rw [h3]
      congr 1
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hex : ∃ i : Fin 3, T.cellVertex c i = u
      · simp only [hex, ↓reduceIte]
        obtain ⟨i₀, hi₀⟩ := hex
        have hsing : Finset.univ.filter (fun i : Fin 3 ↦ T.cellVertex c i = u) = {i₀} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun hj ↦ T.cellVertex_injective c (hj.trans hi₀.symm), fun hj ↦ hj ▸ hi₀⟩
        rw [hsing, Finset.sum_singleton]
      · simp only [hex, ↓reduceIte]
        have hemp : Finset.univ.filter (fun i : Fin 3 ↦ T.cellVertex c i = u) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          exact fun hj ↦ hex ⟨j, hj⟩
        rw [hemp, Finset.sum_empty]
    have hdeg_le_bary : ∀ u : C.P_can.Vertex,
        ∑ v ∈ C.P_can.oneSkeleton.neighborFinset u, routedConductance C.P_can T u v ≤
          (2 * τ / (C.r_mid ^ 2 * t_min ^ 2)) * T.baryWeight u := by
      intro u
      rw [hsum_routed_eq u, hbw_eq u]
      have hcell_ratio : ∀ c : T.Cell,
          2 * (simplexVolume (T.simplex c) *
              ∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2) ≤
            (2 * τ / (C.r_mid ^ 2 * t_min ^ 2)) * simplexVolume (T.simplex c) := by
        intro c
        have hub := (hcell_stiff T c).trans hτ_inv_le
        have hlb := hcell_vol_lb c
        calc 2 * (simplexVolume (T.simplex c) *
                ∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2)
            ≤ 2 * (Real.sqrt 3 * τ) := mul_le_mul_of_nonneg_left hub (by norm_num)
          _ = (2 * τ / (C.r_mid ^ 2 * t_min ^ 2)) *
                (Real.sqrt 3 * C.r_mid ^ 2 * t_min ^ 2) := by
              field_simp [C.r_mid_pos.ne', htmin_pos.ne']
          _ ≤ (2 * τ / (C.r_mid ^ 2 * t_min ^ 2)) * simplexVolume (T.simplex c) :=
              mul_le_mul_of_nonneg_left hlb (by positivity)
      calc (2 / (3 * A_can)) *
              ∑ c ∈ Finset.univ.filter (fun c : T.Cell ↦ ∃ i : Fin 3, T.cellVertex c i = u),
                simplexVolume (T.simplex c) *
                  ∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2
          = (1 / (3 * A_can)) *
              ∑ c ∈ Finset.univ.filter (fun c : T.Cell ↦ ∃ i : Fin 3, T.cellVertex c i = u),
                2 * (simplexVolume (T.simplex c) *
                  ∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (1 / (3 * A_can)) *
              ∑ c ∈ Finset.univ.filter (fun c : T.Cell ↦ ∃ i : Fin 3, T.cellVertex c i = u),
                (2 * τ / (C.r_mid ^ 2 * t_min ^ 2)) * simplexVolume (T.simplex c) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun c _ ↦ hcell_ratio c) (by positivity)
        _ = (2 * τ / (C.r_mid ^ 2 * t_min ^ 2)) *
              ((1 / (3 * A_can)) *
                ∑ c ∈ Finset.univ.filter (fun c : T.Cell ↦ ∃ i : Fin 3, T.cellVertex c i = u),
                  simplexVolume (T.simplex c)) := by
            rw [← Finset.mul_sum]; ring
    have hM_routed : maxConductanceDeg C.P_can T ≤ 2 * τ / (C.r_mid ^ 2 * t_min ^ 2) := by
      unfold maxConductanceDeg maxConductanceDegOf
      rw [Finset.sup'_le_iff]
      intro u _
      exact (div_le_iff₀ (T.baryWeight_pos u)).mpr (hdeg_le_bary u)
    have hM_orbit : maxConductanceDegOf C.P_can
        (orbitAvgConductance C.P_can T) (orbitAvgBaryWeight C.P_can T) ≤
          2 * τ / (C.r_mid ^ 2 * t_min ^ 2) := by
      unfold maxConductanceDegOf
      rw [Finset.sup'_le_iff]
      intro u _
      refine (div_le_iff₀ (orbitAvgBaryWeight_pos C.P_can T u)).mpr ?_
      unfold orbitAvgConductance pushedConductance orbitAvgBaryWeight pushedBaryWeight
      have hcard_G_pos : 0 < (Fintype.card (PolytopeSymmetry C.P_can) : ℝ) :=
        Nat.cast_pos.mpr Fintype.card_pos
      have hswap_g :
          (∑ v ∈ C.P_can.oneSkeleton.neighborFinset u,
            (Fintype.card (PolytopeSymmetry C.P_can) : ℝ)⁻¹ *
              ∑ g : PolytopeSymmetry C.P_can,
                routedConductance C.P_can T (g.toPerm.symm u) (g.toPerm.symm v)) =
          (Fintype.card (PolytopeSymmetry C.P_can) : ℝ)⁻¹ *
            ∑ g : PolytopeSymmetry C.P_can,
              ∑ v' ∈ C.P_can.oneSkeleton.neighborFinset (g.toPerm.symm u),
                routedConductance C.P_can T (g.toPerm.symm u) v' := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        apply Finset.sum_bij (fun v _ ↦ g.toPerm.symm v)
        · intro v hv
          rw [C.P_can.oneSkeleton.mem_neighborFinset] at hv ⊢
          exact ((g⁻¹).toPerm_adj_iff u v).mpr hv
        · intro v₁ _ v₂ _ h; exact g.toPerm.symm.injective h
        · intro v' hv'
          refine ⟨g.toPerm v', ?_, g.toPerm.symm_apply_apply v'⟩
          rw [C.P_can.oneSkeleton.mem_neighborFinset] at hv' ⊢
          have hadj := (g.toPerm_adj_iff (g.toPerm.symm u) v').mpr hv'
          rwa [g.toPerm.apply_symm_apply] at hadj
        · intro _ _; rfl
      rw [hswap_g]
      calc (Fintype.card (PolytopeSymmetry C.P_can) : ℝ)⁻¹ *
              ∑ g : PolytopeSymmetry C.P_can,
                ∑ v' ∈ C.P_can.oneSkeleton.neighborFinset (g.toPerm.symm u),
                  routedConductance C.P_can T (g.toPerm.symm u) v'
          ≤ (Fintype.card (PolytopeSymmetry C.P_can) : ℝ)⁻¹ *
              ∑ g : PolytopeSymmetry C.P_can,
                (2 * τ / (C.r_mid ^ 2 * t_min ^ 2)) * T.baryWeight (g.toPerm.symm u) :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun g _ ↦ hdeg_le_bary (g.toPerm.symm u))
              (inv_nonneg.mpr hcard_G_pos.le)
        _ = (2 * τ / (C.r_mid ^ 2 * t_min ^ 2)) *
              ((Fintype.card (PolytopeSymmetry C.P_can) : ℝ)⁻¹ *
                ∑ g : PolytopeSymmetry C.P_can, T.baryWeight (g.toPerm.symm u)) := by
            rw [← Finset.mul_sum]; ring
    have hstd_lb :
        Real.pi ^ 2 * C.r_mid ^ 2 * t_min ^ 2 / (8 * D_can ^ 2 * τ) ≤
          spectralGapStd C.P_can T := by
      have hstd_pi : Real.pi ^ 2 / (4 * maxConductanceDeg C.P_can T * D_can ^ 2) ≤
          spectralGapStd C.P_can T :=
        ((thm_3d_canonical_spectral_sandwich C hseg).2.1.2.2.1 T).1
      have hM_pos := maxConductanceDeg_pos C.P_can T
      refine le_trans ?_ hstd_pi
      calc Real.pi ^ 2 * C.r_mid ^ 2 * t_min ^ 2 / (8 * D_can ^ 2 * τ)
          = Real.pi ^ 2 / (4 * (2 * τ / (C.r_mid ^ 2 * t_min ^ 2)) * D_can ^ 2) := by
            field_simp [C.r_mid_pos.ne', htmin_pos.ne', hD_pos.ne', hτ_pos.ne']
            ring
        _ ≤ Real.pi ^ 2 / (4 * maxConductanceDeg C.P_can T * D_can ^ 2) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hM_routed (by norm_num)) (sq_nonneg _))
    exact ⟨hM_routed, hM_orbit, hstd_lb⟩
  -- Step 4: Sharpened `τ^{-3}` random-walk lower bound (`eq:canonical-tau-rw-lb`, V7 L1365–1368):
  obtain ⟨T₀⟩ := exists_pullingTriangulation C.P_can (by decide)
  set A_can := (boundaryArea C.P_can).toReal
  have hA_pos : 0 < A_can := T₀.boundaryArea_toReal_pos
  have hE_pos_nat : 0 < C.P_can.oneSkeleton.edgeFinset.card :=
    oneSkeleton_edgeFinset_card_pos C.P_can (by decide)
  have h2E_pos : 0 < 2 * (C.P_can.oneSkeleton.edgeFinset.card : ℝ) := by
    have : (0 : ℝ) < (C.P_can.oneSkeleton.edgeFinset.card : ℝ) := Nat.cast_pos.mpr hE_pos_nat
    linarith
  have hrw_iso : spectralGapRW C.P_can = spectralGapRW P :=
    (spectralGapRW_le_two_and_iso C.P_can (by decide)).2 P (by decide) C.iso |>.2.2.2
  have hbary_vs_stat : ∀ v : C.P_can.Vertex,
      (2 * (C.P_can.oneSkeleton.edgeFinset.card : ℝ) * C.r_mid ^ 2 * t_min ^ 2 /
          (Real.sqrt 3 * A_can)) * stationaryRW C.P_can v ≤
        T₀.baryWeight v := by
    intro v
    set S_v := Finset.univ.filter (fun c : T₀.Cell ↦ ∃ i : Fin 3, T₀.cellVertex c i = v)
    have hcard_Sv : S_v.card = C.P_can.oneSkeleton.degree v := by
      rw [← CanonicalMidsphere3.simplicial_incident_facets_card_eq_degree C.P_can hSimp v]
      apply Finset.card_bij (fun c _ ↦ T₀.cellFacet c)
      · intro c hc
        obtain ⟨i, rfl⟩ := (Finset.mem_filter.mp hc).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, T₀.cellVertex_mem_facet c i⟩
      · intro c₁ _ c₂ _ hF
        have h1 := T₀.simplicial_card_cell_per_facet hSimp (T₀.cellFacet c₂)
        exact Finset.card_le_one.mp h1.le c₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ c₁, hF⟩)
          c₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ c₂, rfl⟩)
      · intro F hF
        obtain ⟨_, hvF⟩ := Finset.mem_filter.mp hF
        have h1 := T₀.simplicial_card_cell_per_facet hSimp F
        obtain ⟨c, hc⟩ := Finset.card_pos.mp
          (by omega : 0 < (Finset.univ.filter (fun c : T₀.Cell ↦ T₀.cellFacet c = F)).card)
        have hcF : T₀.cellFacet c = F := (Finset.mem_filter.mp hc).2
        have himg : Finset.univ.image (T₀.cellVertex c) = (T₀.cellFacet c).vertices := by
          apply Finset.eq_of_subset_of_card_le
          · intro q hq
            obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hq
            exact T₀.cellVertex_mem_facet c r
          · rw [hSimp.facet_card_eq (T₀.cellFacet c),
              Finset.card_image_of_injective Finset.univ (T₀.cellVertex_injective c),
              Finset.card_univ, Fintype.card_fin]
        have hv_img : v ∈ Finset.univ.image (T₀.cellVertex c) := by rw [himg, hcF]; exact hvF
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv_img
        exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, ⟨i, hi⟩⟩, hcF⟩
    have hbw_v : T₀.baryWeight v = (1 / (3 * A_can)) * ∑ c ∈ S_v, simplexVolume (T₀.simplex c) := by
      rw [T₀.baryWeight_eq_sum_cells v]
      have h3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
      rw [h3]; congr 1; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hex : ∃ i : Fin 3, T₀.cellVertex c i = v
      · simp only [hex, ↓reduceIte]
        obtain ⟨i₀, hi₀⟩ := hex
        have hsing : Finset.univ.filter (fun i : Fin 3 ↦ T₀.cellVertex c i = v) = {i₀} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun hj ↦ T₀.cellVertex_injective c (hj.trans hi₀.symm), fun hj ↦ hj ▸ hi₀⟩
        rw [hsing, Finset.sum_singleton]
      · simp only [hex, ↓reduceIte]
        have hemp : Finset.univ.filter (fun i : Fin 3 ↦ T₀.cellVertex c i = v) = ∅ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          exact fun hj ↦ hex ⟨j, hj⟩
        rw [hemp, Finset.sum_empty]
    have hcell_lb_c : ∀ c : T₀.Cell,
        Real.sqrt 3 * C.r_mid ^ 2 * t_min ^ 2 ≤ simplexVolume (T₀.simplex c) := by
      intro c
      rw [canonical_cell_simplexVolume_eq C hseg hSimp T₀ c]
      have h0 := C.canTangentMin_le (T₀.cellVertex c 0)
      have h1 := C.canTangentMin_le (T₀.cellVertex c 1)
      have h2 := C.canTangentMin_le (T₀.cellVertex c 2)
      have hs : 3 * t_min ≤ C.canTangentLen (T₀.cellVertex c 0) +
          C.canTangentLen (T₀.cellVertex c 1) + C.canTangentLen (T₀.cellVertex c 2) := by linarith
      have hp12 : t_min * t_min ≤
          C.canTangentLen (T₀.cellVertex c 1) * C.canTangentLen (T₀.cellVertex c 2) :=
        mul_le_mul h1 h2 htmin_pos.le (C.canTangentLen_pos _).le
      have hp012 : t_min * (t_min * t_min) ≤
          C.canTangentLen (T₀.cellVertex c 0) *
            (C.canTangentLen (T₀.cellVertex c 1) * C.canTangentLen (T₀.cellVertex c 2)) :=
        mul_le_mul h0 hp12 (mul_nonneg htmin_pos.le htmin_pos.le) (C.canTangentLen_pos _).le
      have hsq_rt : Real.sqrt 3 * t_min ^ 2 ≤
          Real.sqrt ((C.canTangentLen (T₀.cellVertex c 0) +
              C.canTangentLen (T₀.cellVertex c 1) + C.canTangentLen (T₀.cellVertex c 2)) *
            C.canTangentLen (T₀.cellVertex c 0) * C.canTangentLen (T₀.cellVertex c 1) *
            C.canTangentLen (T₀.cellVertex c 2)) := by
        rw [← Real.sqrt_sq (mul_nonneg hsq3_pos.le (sq_nonneg t_min))]
        refine Real.sqrt_le_sqrt ?_
        rw [mul_pow, hsq3_sq]
        have hm := mul_le_mul hs hp012
          (mul_nonneg htmin_pos.le (mul_nonneg htmin_pos.le htmin_pos.le))
          (add_nonneg (add_nonneg (C.canTangentLen_pos _).le (C.canTangentLen_pos _).le)
            (C.canTangentLen_pos _).le)
        linarith
      calc Real.sqrt 3 * C.r_mid ^ 2 * t_min ^ 2
          = C.r_mid ^ 2 * (Real.sqrt 3 * t_min ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsq_rt (sq_nonneg _)
    rw [hbw_v]
    unfold stationaryRW
    calc (2 * (C.P_can.oneSkeleton.edgeFinset.card : ℝ) * C.r_mid ^ 2 * t_min ^ 2 /
            (Real.sqrt 3 * A_can)) *
            ((C.P_can.oneSkeleton.degree v : ℝ) / (2 * (C.P_can.oneSkeleton.edgeFinset.card : ℝ)))
        = (1 / (3 * A_can)) *
            ((S_v.card : ℝ) * (Real.sqrt 3 * C.r_mid ^ 2 * t_min ^ 2)) := by
          rw [hcard_Sv]
          field_simp [h2E_pos.ne', hsq3_pos.ne', hA_pos.ne']
          rw [hsq3_sq]
          ring
      _ = (1 / (3 * A_can)) * ∑ _c ∈ S_v, (Real.sqrt 3 * C.r_mid ^ 2 * t_min ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun c _ ↦ hcell_lb_c c) (by positivity)
  have hrw_tau_lb1 :
      Real.pi ^ 2 * C.r_mid ^ 2 * t_min ^ 2 / (4 * D_can ^ 2 * τ) ≤ spectralGapRW P := by
    rw [← hrw_iso]
    unfold spectralGapRW
    obtain ⟨hstat_pos, hstat_sum, _, _, _, _, _⟩ :=
      simpleRandomWalk_reversible_spec C.P_can (by decide)
    refine le_csInf (graphRayleighSet_nonempty C.P_can (by decide) (conductanceRW C.P_can)
      hstat_pos hstat_sum) ?_
    rintro q ⟨f, hvar_rw_pos, rfl⟩
    -- Variance comparison `(2|E| r_mid^2 t_min^2 / (√3 A_can)) * Var_RW f ≤ baryVar f`:
    set α_rw := 2 * (C.P_can.oneSkeleton.edgeFinset.card : ℝ) * C.r_mid ^ 2 * t_min ^ 2 /
      (Real.sqrt 3 * A_can)
    have hα_pos : 0 < α_rw :=
      div_pos (mul_pos (mul_pos h2E_pos (sq_pos_of_pos C.r_mid_pos)) (sq_pos_of_pos htmin_pos))
        (mul_pos hsq3_pos hA_pos)
    have hvar_le : α_rw * discreteVar C.P_can (stationaryRW C.P_can) f ≤
        T₀.toIntrinsicDeltaComplex.baryVar f := by
      change α_rw * discreteVar C.P_can (stationaryRW C.P_can) f ≤
        discreteVar C.P_can T₀.baryWeight f
      set μ_b := discreteMean C.P_can T₀.baryWeight f
      set μ_r := discreteMean C.P_can (stationaryRW C.P_can) f
      have hmin_r : discreteVar C.P_can (stationaryRW C.P_can) f ≤
          ∑ v : C.P_can.Vertex, stationaryRW C.P_can v * (f v - μ_b) ^ 2 := by
        have hid : (∑ v : C.P_can.Vertex, stationaryRW C.P_can v * (f v - μ_b) ^ 2) -
            discreteVar C.P_can (stationaryRW C.P_can) f = (μ_r - μ_b) ^ 2 := by
          unfold discreteVar
          have h1 : ∀ v : C.P_can.Vertex,
              stationaryRW C.P_can v * (f v - μ_b) ^ 2 -
                (f v - μ_r) ^ 2 * stationaryRW C.P_can v =
              2 * (μ_r - μ_b) * (f v * stationaryRW C.P_can v) +
                (μ_b ^ 2 - μ_r ^ 2) * stationaryRW C.P_can v := fun _ ↦ by ring
          rw [← Finset.sum_sub_distrib]
          refine (Finset.sum_congr rfl fun v _ ↦ h1 v).trans ?_
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hstat_sum]
          change 2 * (μ_r - μ_b) * discreteMean C.P_can (stationaryRW C.P_can) f +
            (μ_b ^ 2 - μ_r ^ 2) * 1 = (μ_r - μ_b) ^ 2
          dsimp [μ_r]; ring
        nlinarith [sq_nonneg (μ_r - μ_b)]
      calc α_rw * discreteVar C.P_can (stationaryRW C.P_can) f
          ≤ α_rw * ∑ v : C.P_can.Vertex, stationaryRW C.P_can v * (f v - μ_b) ^ 2 :=
            mul_le_mul_of_nonneg_left hmin_r hα_pos.le
        _ = ∑ v : C.P_can.Vertex, (α_rw * stationaryRW C.P_can v) * (f v - μ_b) ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ v : C.P_can.Vertex, T₀.baryWeight v * (f v - μ_b) ^ 2 :=
            Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_right (hbary_vs_stat v) (sq_nonneg _)
        _ = discreteVar C.P_can T₀.baryWeight f := by
            unfold discreteVar; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hbary_var_pos : 0 < T₀.toIntrinsicDeltaComplex.baryVar f :=
      (mul_pos hα_pos hvar_rw_pos).trans_le hvar_le
    have hcot_lb : Real.pi ^ 2 / (4 * D_can ^ 2) ≤
        cotanSpectralGap T₀.toIntrinsicDeltaComplex :=
      ((thm_3d_canonical_spectral_sandwich C hseg).2.1.2.1 T₀.toIntrinsicDeltaComplex).2.2.1
    have hmem_cot : T₀.toIntrinsicDeltaComplex.dirichletEnergyP1 f /
        T₀.toIntrinsicDeltaComplex.baryVar f ∈
        cotanRayleighSet T₀.toIntrinsicDeltaComplex := ⟨f, hbary_var_pos, rfl⟩
    have hp1_ge : (Real.pi ^ 2 / (4 * D_can ^ 2)) * T₀.toIntrinsicDeltaComplex.baryVar f ≤
        T₀.toIntrinsicDeltaComplex.dirichletEnergyP1 f :=
      (le_div_iff₀ hbary_var_pos).mp
        (hcot_lb.trans (csInf_le (cotanRayleighSet_bddBelow T₀.toIntrinsicDeltaComplex) hmem_cot))
    have hp1_le := hdir_p1_ub T₀ f
    set β_rw := 2 * (C.P_can.oneSkeleton.edgeFinset.card : ℝ) * τ / (Real.sqrt 3 * A_can)
    have hβ_pos : 0 < β_rw :=
      div_pos (mul_pos h2E_pos hτ_pos) (mul_pos hsq3_pos hA_pos)
    have hchain : (Real.pi ^ 2 / (4 * D_can ^ 2)) *
        (α_rw * discreteVar C.P_can (stationaryRW C.P_can) f) ≤
        β_rw * graphDirichletForm C.P_can (conductanceRW C.P_can) f :=
      (mul_le_mul_of_nonneg_left hvar_le (by positivity)).trans (hp1_ge.trans hp1_le)
    rw [le_div_iff₀ hvar_rw_pos]
    refine le_of_mul_le_mul_left ?_ hβ_pos
    refine (le_of_eq ?_).trans hchain
    dsimp [α_rw, β_rw]
    field_simp [h2E_pos.ne', hsq3_pos.ne', hA_pos.ne', hD_pos.ne', hτ_pos.ne']
  -- Combine with `D_can ≤ π * r_mid * R_can`, `R_can^2 ≤ 1 + 12 τ^2 / N_V`, and
  -- `t_min^2 ≥ 12 / ((7 N_V - 8) τ^2)`:
  obtain ⟨h4_NV, _, _, _, hRcan_ub⟩ := canonical_tmin_and_circumradius_bounds C hseg
  obtain ⟨_, _, _, htmin_lb⟩ := canonical_tmax_sq_ge C hseg hSimp
  have hD_le_piR : D_can ≤ Real.pi * (C.r_mid * C.canCircumradius) :=
    (thm_3d_canonical_spectral_sandwich C hseg).1.2
  have hNV_pos : 0 < N_V := by linarith
  have h7N_pos : 0 < 7 * N_V - 8 := by linarith
  have hrw_tau_lb2 :
      3 / ((7 * N_V - 8) * τ ^ 3 * (1 + 12 * τ ^ 2 / N_V)) ≤
        Real.pi ^ 2 * C.r_mid ^ 2 * t_min ^ 2 / (4 * D_can ^ 2 * τ) := by
    have hD2_le : D_can ^ 2 ≤
        Real.pi ^ 2 * C.r_mid ^ 2 * (1 + 12 * τ ^ 2 / N_V) := by
      calc D_can ^ 2
          ≤ (Real.pi * (C.r_mid * C.canCircumradius)) ^ 2 :=
            pow_le_pow_left₀ hD_pos.le hD_le_piR 2
        _ = Real.pi ^ 2 * C.r_mid ^ 2 * C.canCircumradius ^ 2 := by ring
        _ ≤ Real.pi ^ 2 * C.r_mid ^ 2 * (1 + 12 * τ ^ 2 / N_V) :=
            mul_le_mul_of_nonneg_left hRcan_ub (by positivity)
    calc 3 / ((7 * N_V - 8) * τ ^ 3 * (1 + 12 * τ ^ 2 / N_V))
        = (12 / ((7 * N_V - 8) * τ ^ 2)) / (4 * (1 + 12 * τ ^ 2 / N_V) * τ) := by
          field_simp [h7N_pos.ne', hτ_pos.ne']
          ring
      _ ≤ t_min ^ 2 / (4 * (1 + 12 * τ ^ 2 / N_V) * τ) :=
          div_le_div_of_nonneg_right htmin_lb (by positivity)
      _ = Real.pi ^ 2 * C.r_mid ^ 2 * t_min ^ 2 /
            (4 * (Real.pi ^ 2 * C.r_mid ^ 2 * (1 + 12 * τ ^ 2 / N_V)) * τ) := by
          field_simp [Real.pi_pos.ne', C.r_mid_pos.ne', hτ_pos.ne']
      _ ≤ Real.pi ^ 2 * C.r_mid ^ 2 * t_min ^ 2 / (4 * D_can ^ 2 * τ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hD2_le (by norm_num)) hτ_pos.le)
  -- Step 5: `τ(G) ≤ τ₀`-only `Θ_{τ₀}(N_V⁻¹)` scaling:
  refine ⟨fun T c ↦ ⟨hcell_stiff T c, hτ_inv_le, fun f ↦ hcauchy_binet_cell T c f⟩,
    hdir_p1_ub, hcond_and_std,
    ⟨hrw_tau_lb1, hrw_tau_lb2, hrw_tau_lb2.trans hrw_tau_lb1⟩,
    fun {τ₀} hτ₀_ge1 hτ_le ↦ ?_⟩
  set c_rw := 3 / (7 * τ₀ ^ 3 * (1 + 3 * τ₀ ^ 2))
  set c_std := 3 / (14 * τ₀ ^ 3 * (1 + 3 * τ₀ ^ 2))
  set C_rw_hi := 8 * Real.pi * (1 + τ₀) / 3
  have hτ₀_pos : 0 < τ₀ := zero_lt_one.trans_le hτ₀_ge1
  have hcrw_pos : 0 < c_rw := by dsimp [c_rw]; positivity
  have hcstd_pos : 0 < c_std := by dsimp [c_std]; positivity
  have hChi_pos : 0 < C_rw_hi := by dsimp [C_rw_hi]; positivity
  have hden_ub : (7 * N_V - 8) * τ ^ 3 * (1 + 12 * τ ^ 2 / N_V) ≤
      (7 * τ₀ ^ 3 * (1 + 3 * τ₀ ^ 2)) * N_V := by
    have h7 : 7 * N_V - 8 ≤ 7 * N_V := by linarith
    have ht3 : τ ^ 3 ≤ τ₀ ^ 3 := pow_le_pow_left₀ hτ_pos.le hτ_le 3
    have ht2 : 12 * τ ^ 2 / N_V ≤ 3 * τ₀ ^ 2 := by
      rw [div_le_iff₀ hNV_pos]
      have hs2 : τ ^ 2 ≤ τ₀ ^ 2 := pow_le_pow_left₀ hτ_pos.le hτ_le 2
      nlinarith
    calc (7 * N_V - 8) * τ ^ 3 * (1 + 12 * τ ^ 2 / N_V)
        ≤ (7 * N_V) * τ₀ ^ 3 * (1 + 3 * τ₀ ^ 2) :=
          mul_le_mul (mul_le_mul h7 ht3 (by positivity) (by positivity))
            (by linarith) (by positivity) (by positivity)
      _ = (7 * τ₀ ^ 3 * (1 + 3 * τ₀ ^ 2)) * N_V := by ring
  have hrw_lo_NV : c_rw / N_V ≤ spectralGapRW P := by
    refine le_trans ?_ (hrw_tau_lb2.trans hrw_tau_lb1)
    have hrew : c_rw / N_V = 3 / ((7 * τ₀ ^ 3 * (1 + 3 * τ₀ ^ 2)) * N_V) := by
      dsimp [c_rw]; rw [div_div]
    rw [hrew]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ub
  have hrw_hi_NV : spectralGapRW P ≤ C_rw_hi / N_V := by
    have hst : spectralGapRW P ≤ 8 * (P.oneSkeleton.maxDegree : ℝ) / (3 * N_V) :=
      (thm_3d_canonical_spectral_sandwich C hseg).2.1.1
    have hdeg_lt := (canonical_degree_lt_of_packingDistortion C hseg).2.2.2.1.trans
      (canonical_degree_lt_of_packingDistortion C hseg).2.2.2.2
    have hdeg_le : (P.oneSkeleton.maxDegree : ℝ) ≤ Real.pi * (1 + τ₀) :=
      hdeg_lt.le.trans (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le)
    refine hst.trans ?_
    dsimp [C_rw_hi]
    rw [div_div, show 8 * Real.pi * (1 + τ₀) = 8 * (Real.pi * (1 + τ₀)) by ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hdeg_le (by norm_num)) (by positivity)
  refine ⟨hcrw_pos, hcstd_pos, hChi_pos, hrw_lo_NV, hrw_hi_NV, fun T ↦ ?_⟩
  have hstd_half : (1 / 2 : ℝ) *
      (Real.pi ^ 2 * C.r_mid ^ 2 * t_min ^ 2 / (4 * D_can ^ 2 * τ)) ≤
      spectralGapStd C.P_can T := by
    refine (le_of_eq ?_).trans (hcond_and_std T).2.2
    field_simp [hD_pos.ne', hτ_pos.ne']
    ring
  calc c_std / N_V
      = (1 / 2 : ℝ) * (c_rw / N_V) := by
          dsimp [c_std, c_rw]
          field_simp [(by positivity : 7 * τ₀ ^ 3 * (1 + 3 * τ₀ ^ 2) ≠ 0), hNV_pos.ne']
          ring
    _ ≤ (1 / 2 : ℝ) * (3 / ((7 * N_V - 8) * τ ^ 3 * (1 + 12 * τ ^ 2 / N_V))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hrew : c_rw / N_V = 3 / ((7 * τ₀ ^ 3 * (1 + 3 * τ₀ ^ 2)) * N_V) := by
          dsimp [c_rw]; rw [div_div]
        rw [hrew]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ub
    _ ≤ (1 / 2 : ℝ) * (Real.pi ^ 2 * C.r_mid ^ 2 * t_min ^ 2 / (4 * D_can ^ 2 * τ)) :=
        mul_le_mul_of_nonneg_left hrw_tau_lb2 (by norm_num)
    _ ≤ spectralGapStd C.P_can T := hstd_half

-- tier: T2
/-- **Upgraded `MainTheorem A` (`thm_3d_canonical_spectral_sandwich_v7`,
`AlexandrovSpectralPolytopes-V7-2026.tex` L1307–1373)**:
complete V7 canonical $3$D spectral sandwich bundling:
1. Universal planar-slice intrinsic diameter bound `lem_cauchy_planar_slice_diam` and strict
   positivity of `t_min`, `t_max`, `τ ≥ 1`, `μ_conf`, and `boundaryDiam C.P_can`;
2. Base V3 sandwich `thm_3d_canonical_spectral_sandwich`, Spherical Ring Lemma
   `thm_spherical_ring_lemma`, dual-cap covering `lem_dual_facet_caps_disjoint`, boundary Poincaré
   `thm_poincare_spectral_gap`, and Conformal Poincaré (`eq:canonical-conformal-poincare`);
3. Explicit $\tau(G)$-only degree, vertex-cap, circumradius, dual-cap $t_{\max}^2$, Cauchy–Binet
   stiffness, conditioning $M_{\mathrm{deg}}^{\mathrm{can}}$, and sharpened $\tau(G)^{-3}$
   random-walk lower bounds (`eq:canonical-tau-rw-lb`), yielding $\Theta_{\tau_0}(N_V^{-1})$
   scaling under $\tau(G) \le \tau_0$ alone. -/
theorem thm_3d_canonical_spectral_sandwich_v7 {P : ConvexPolytope 3}
    (C : CanonicalMidsphere3 P) (hseg : C.HasEdgeSegmentTangency) :
    let τ := C.canPackingDistortion
    let t_min := C.canTangentMin
    let t_max := C.canTangentMax
    let D_can := boundaryDiam C.P_can
    let N_V := (Fintype.card P.Vertex : ℝ)
    -- Gate L4 strict positivity & probability normalization:
    (0 < t_min ∧ 0 < t_max ∧ 1 ≤ τ ∧ 0 < D_can ∧
      (∀ v : C.P_can.Vertex, 0 < C.canConformalWeight v) ∧
      ∑ v : C.P_can.Vertex, C.canConformalWeight v = 1) ∧
    -- Part (1): Planar-slice intrinsic diameter bound (`lem_cauchy_planar_slice_diam`) & boundary
    -- Poincaré (`thm_poincare_spectral_gap`):
    (D_can ≤ Real.pi * (C.r_mid * C.canCircumradius) ∧
      Real.pi ^ 2 / D_can ^ 2 ≤ continuumSpectralGap C.P_can) ∧
    -- Part (2): Base V3 sandwich (`thm_3d_canonical_spectral_sandwich`), Spherical Ring Lemma
    -- (`thm_spherical_ring_lemma`), Dual Caps (`lem_dual_facet_caps_disjoint`), and Conformal
    -- Poincaré (`eq:canonical-conformal-poincare`):
    (spectralGapRW P ≤ 8 * (P.oneSkeleton.maxDegree : ℝ) / (3 * N_V) ∧
      Pairwise (fun u v : C.P_can.Vertex ↦
        Disjoint (C.primalVertexOpenCap u) (C.primalVertexOpenCap v)) ∧
      Pairwise (fun F₁ F₂ : C.P_can.Facet ↦
        Disjoint (C.dualFacetOpenCap F₁) (C.dualFacetOpenCap F₂)) ∧
      (IsSimplicialPolytope C.P_can → ∀ {δ₀ : ℕ} {R₀ : ℝ},
        3 ≤ δ₀ → C.P_can.oneSkeleton.maxDegree ≤ δ₀ →
        1 < R₀ → C.canCircumradius ≤ R₀ →
          0 < canonicalConformalPoincareConst δ₀ R₀ ∧
          (∀ ⦃u v : C.P_can.Vertex⦄, C.P_can.oneSkeleton.Adj u v →
            C.canTangentLen u / C.canTangentLen v ≤ sphericalRingConst δ₀ R₀) ∧
          ∀ f : C.P_can.Vertex → ℝ,
            canonicalConformalPoincareConst δ₀ R₀ *
                discreteVar C.P_can C.canConformalWeight f ≤
              (1 / 2 : ℝ) * ∑ u : C.P_can.Vertex,
                ∑ v ∈ C.P_can.oneSkeleton.neighborFinset u, (f u - f v) ^ 2)) ∧
    -- Part (3): Explicit `τ(G)`-only degree, vertex-cap, circumradius, Cauchy–Binet, and `τ^{-3}`
    -- spectral-gap bounds (`eq:canonical-tau-rw-lb`):
    (0 < Real.arcsin ((1 + τ)⁻¹) ∧
      (P.oneSkeleton.maxDegree : ℝ) < Real.pi / Real.arcsin ((1 + τ)⁻¹) ∧
      Real.pi / Real.arcsin ((1 + τ)⁻¹) < Real.pi * (1 + τ) ∧
      4 ≤ N_V ∧
      t_min ^ 2 ≤ 4 * (N_V - 1) / (N_V - 2) ^ 2 ∧
      4 * (N_V - 1) / (N_V - 2) ^ 2 ≤ 12 / N_V ∧
      C.canCircumradius ^ 2 = 1 + t_max ^ 2 ∧
      C.canCircumradius ^ 2 ≤ 1 + 12 * τ ^ 2 / N_V ∧
      (IsSimplicialPolytope C.P_can →
        12 / (7 * N_V - 8) ≤ t_max ^ 2 ∧
        (∀ T : PullingTriangulation C.P_can,
          (∀ c : T.Cell,
            simplexVolume (T.simplex c) *
                (∑ r : Fin 3, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2) ≤
              (Real.sqrt 3 / 2) * (τ + τ⁻¹) ∧
            ∀ f : C.P_can.Vertex → ℝ,
              let g : Fin 3 → ℝ := f ∘ T.cellVertex c
              let g_bar : ℝ := (g 0 + g 1 + g 2) / 3
              simplexVolume (T.simplex c) * ‖affineExtGrad (T.simplex c) g‖ ^ 2 ≤
                ((Real.sqrt 3 / 2) * τ) * ∑ i : Fin 3, (g i - g_bar) ^ 2) ∧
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
          ∀ T : PullingTriangulation C.P_can,
            c_std / N_V ≤ spectralGapStd C.P_can T)) := by
  dsimp only
  have hD_pos : 0 < boundaryDiam C.P_can := boundaryDiam_pos C.P_can (by decide)
  have hD_slice : boundaryDiam C.P_can ≤ Real.pi * (C.r_mid * C.canCircumradius) :=
    lem_cauchy_planar_slice_diam (by decide) C.P_can C.c
      (mul_pos C.r_mid_pos C.canCircumradius_pos) C.carrier_subset_closedBall_canCircumradius
  have hpoinc := (thm_poincare_spectral_gap C.P_can (le_refl 3)).1.1
  have hsand := thm_3d_canonical_spectral_sandwich C hseg
  have hdual := lem_dual_facet_caps_disjoint C hseg
  have hdeg := canonical_degree_lt_of_packingDistortion C hseg
  have htmin_b := canonical_tmin_and_circumradius_bounds C hseg
  refine ⟨⟨C.canTangentMin_pos, C.canTangentMax_pos, C.one_le_canPackingDistortion, hD_pos,
      C.canConformalWeight_pos, C.sum_canConformalWeight_eq_one⟩,
    ⟨hD_slice, hpoinc⟩,
    ⟨hsand.2.1.1, hdual.2.1, hdual.2.2.1, fun hSimp {δ₀} {R₀} hδ₀ hdeg_le hR₀ hR_le ↦
      ⟨canonicalConformalPoincareConst_pos hδ₀ hR₀,
        (thm_spherical_ring_lemma C hseg hSimp hδ₀ hdeg_le hR₀ hR_le).2.1,
        fun f ↦ (canonical_conformal_poincare C hseg hSimp hδ₀ hdeg_le hR₀ hR_le f).2⟩⟩,
    ⟨hdeg.1, hdeg.2.2.2.1, hdeg.2.2.2.2, htmin_b.1, htmin_b.2.1, htmin_b.2.2.1,
      htmin_b.2.2.2.1, htmin_b.2.2.2.2, fun hSimp ↦ ?_⟩⟩
  have htmax_b := canonical_tmax_sq_ge C hseg hSimp
  have hcb := canonical_simplex_stiffness_and_cauchy_binet C hseg hSimp
  exact ⟨htmax_b.2.2.1,
    fun T ↦ ⟨fun c ↦ ⟨(hcb.1 T c).1, fun f ↦ ((hcb.1 T c).2.2 f).1⟩,
      (hcb.2.2.1 T).1, (hcb.2.2.1 T).2.2⟩,
    hcb.2.2.2.1.1, hcb.2.2.2.1.2.1, hcb.2.2.2.1.2.2, hcb.2.2.2.2⟩

/-! ### 2. Diaconis–Stroock Canonical-Path Comparison & Exact Distortion Crossover
(`rem_diaconis_stroock_comparison`, `ALERT-1`) -/

-- tier: T2
/-- **Diaconis–Stroock Shortest-Path Comparison and Exact Distortion Crossover
(`rem_diaconis_stroock_comparison`, `AlexandrovSpectralPolytopes-V7-2026.tex` L1439–1456)**:
for any convex $3$-polytope `P : ConvexPolytope 3` (`N_V = |V(P)| ≥ 4`, `δ_max = maxDegree`,
`Δ = P.combDiam < N_V`):
1. Strict canonical-path lower bounds:
   $$\gamma(K_{\mathrm{RW}}(P)) \ge (|E|\,\Delta)^{-1} > \frac{2}{\delta_{\max}\,N_V^2},$$
   and when `P` is simplicial (`|E| = 3 N_V - 6 < 3 N_V`),
   $$(|E|\,\Delta)^{-1} > (3 N_V \Delta)^{-1} > \frac{1}{3 N_V^2};$$
2. For any canonical midsphere realization `C : CanonicalMidsphere3 P` with `HasEdgeSegmentTangency`
   and `IsSimplicialPolytope C.P_can`, the sharpened canonical lower bound
   `3 / ((7 N_V - 8) τ^3 (1 + 12 τ^2 / N_V))` strictly dominates `2 / (δ_max N_V^2)` if and only if
   $$3\,\delta_{\max}\,N_V^2 > 2\,(7 N_V - 8)\,\tau(G)^3\,\bigl(1 + 12\,\tau(G)^2 / N_V\bigr),$$
   which holds in particular whenever
   $\tau(G)^3 \le \frac{1}{64}\delta_{\max} N_V$ and
   $\tau(G)^5 \le \frac{1}{1024}\delta_{\max} N_V^2$ (the two-branch crossover
   $\tau(G) \ll \min\{(\delta_{\max} N_V)^{1/3}, (\delta_{\max} N_V^2)^{1/5}\}$). -/
theorem rem_diaconis_stroock_comparison (P : ConvexPolytope 3) :
    let N_V := (Fintype.card P.Vertex : ℝ)
    let δ_max := (P.oneSkeleton.maxDegree : ℝ)
    let E_card := (P.oneSkeleton.edgeFinset.card : ℝ)
    let Δ := (P.combDiam : ℝ)
    4 ≤ N_V ∧
    3 ≤ δ_max ∧
    Δ < N_V ∧
    2 / (δ_max * N_V ^ 2) < 1 / (E_card * Δ) ∧
    1 / (E_card * Δ) ≤ spectralGapRW P ∧
    (IsSimplicialPolytope P →
      1 / (3 * N_V ^ 2) < 1 / (3 * N_V * Δ) ∧
      1 / (3 * N_V * Δ) < 1 / (E_card * Δ)) ∧
    (∀ C : CanonicalMidsphere3 P, C.HasEdgeSegmentTangency →
      IsSimplicialPolytope C.P_can →
      let τ := C.canPackingDistortion
      (2 / (δ_max * N_V ^ 2) < 3 / ((7 * N_V - 8) * τ ^ 3 * (1 + 12 * τ ^ 2 / N_V)) ↔
        2 * (7 * N_V - 8) * τ ^ 3 * (1 + 12 * τ ^ 2 / N_V) < 3 * δ_max * N_V ^ 2) ∧
      (τ ^ 3 ≤ (1 / 64 : ℝ) * (δ_max * N_V) →
        τ ^ 5 ≤ (1 / 1024 : ℝ) * (δ_max * N_V ^ 2) →
        2 / (δ_max * N_V ^ 2) < 3 / ((7 * N_V - 8) * τ ^ 3 * (1 + 12 * τ ^ 2 / N_V)) ∧
        2 / (δ_max * N_V ^ 2) < spectralGapRW P)) := by
  dsimp only
  set N_V := (Fintype.card P.Vertex : ℝ)
  set δ_max := (P.oneSkeleton.maxDegree : ℝ)
  set E_card := (P.oneSkeleton.edgeFinset.card : ℝ)
  set Δ := (P.combDiam : ℝ)
  have h3conn := P.oneSkeleton_isThreeConnected
  have h4_NV : 4 ≤ N_V := by dsimp [N_V]; exact_mod_cast h3conn.1
  obtain ⟨v₀⟩ := P.vertex_nonempty (by decide)
  have h3_deg : 3 ≤ P.oneSkeleton.maxDegree :=
    (SimpleGraph.IsThreeConnected.three_le_degree h3conn v₀).trans
      (P.oneSkeleton.degree_le_maxDegree v₀)
  have h3_δ : (3 : ℝ) ≤ δ_max := by dsimp [δ_max]; exact_mod_cast h3_deg
  obtain ⟨hΔ_pos_nat, hΔ_add1, h2E_le_nat, hrw_ge, _⟩ :=
    spectralGapRW_ge_inv_edges_mul_combDiam P (by decide)
  have hΔ_pos : 0 < Δ := Nat.cast_pos.mpr hΔ_pos_nat
  have hΔ_lt : Δ < N_V := by
    have : Δ + 1 ≤ N_V := by dsimp [Δ, N_V]; exact_mod_cast hΔ_add1
    linarith
  have hE_pos : 0 < E_card := Nat.cast_pos.mpr (oneSkeleton_edgeFinset_card_pos P (by decide))
  have h2E_le : 2 * E_card ≤ δ_max * N_V := by
    dsimp [E_card, δ_max, N_V]; exact_mod_cast h2E_le_nat
  have hds_strict : 2 / (δ_max * N_V ^ 2) < 1 / (E_card * Δ) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 : 2 * E_card * Δ < 2 * E_card * N_V :=
      mul_lt_mul_of_pos_left hΔ_lt (by positivity)
    have h2 : (2 * E_card) * N_V ≤ (δ_max * N_V) * N_V :=
      mul_le_mul_of_nonneg_right h2E_le (by positivity)
    linarith [show (δ_max * N_V) * N_V = 1 * (δ_max * N_V ^ 2) by ring,
      show 2 * E_card * Δ = 2 * (E_card * Δ) by ring]
  refine ⟨h4_NV, h3_δ, hΔ_lt, hds_strict, hrw_ge, fun hSimpP ↦ ?_, fun C hseg hSimpC ↦ ?_⟩
  · obtain ⟨_, _, hE_eq⟩ := simplicial_polytope3_euler P hSimpP
    have hE_lt_3N : E_card < 3 * N_V := by
      have hsub : E_card = 3 * N_V - 6 := by
        dsimp [E_card, N_V]
        rw [hE_eq, Nat.cast_sub (by omega : 6 ≤ 3 * Fintype.card P.Vertex)]
        push_cast; ring
      linarith
    refine ⟨?_, ?_⟩
    · exact div_lt_div_of_pos_left zero_lt_one (by positivity)
        (by nlinarith [ (by positivity : 0 < 3 * N_V)])
    · exact div_lt_div_of_pos_left zero_lt_one (by positivity)
        (mul_lt_mul_of_pos_right hE_lt_3N hΔ_pos)
  · set τ := C.canPackingDistortion
    have hτ_ge1 : 1 ≤ τ := C.one_le_canPackingDistortion
    have hτ_pos : 0 < τ := C.canPackingDistortion_pos
    have hδ_pos : 0 < δ_max := by linarith
    have hiff := v7_diaconis_stroock_crossover_iff h4_NV hδ_pos hτ_pos
    refine ⟨hiff, fun h1 h2 ↦ ?_⟩
    have halg := v7_diaconis_stroock_sufficient_alg h4_NV h3_δ hτ_ge1 h1 h2
    have hlt_tau := hiff.mpr halg
    have htau_le_rw :=
      (canonical_simplex_stiffness_and_cauchy_binet C hseg hSimpC).2.2.2.1.2.2
    exact ⟨hlt_tau, hlt_tau.trans_le htau_le_rw⟩

/-! ### 3. Closed-Form Canonical Stacked Antiprism on the Spheroid $(x^2 + y^2)/4 + z^2 = 1$
(`canonicalStackedAntiprism`, `ALERT-7`) -/

section CanonicalStackedAntiprism

/-- Reusable $6$-vertex cylindrical antiprism slab convex-hull lemma: given two $3$-fold layers at
radii `r₀, r₁ > 0` along a center ray `x = (1 - lam) • c₀ + lam • c₁ + L_map x2d` (`0 ≤ lam ≤ 1`),
if `x2d : Euc 2` satisfies the $6$ antiprism slab inequalities at angle index `m : ℕ`, then
`x` is an explicit convex combination of the $6$ vertices of layers `0` and `1`. -/
private theorem antiprism_slab_six_mem_conv
    (m : ℕ) {r₀ r₁ lam : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (c₀ c₁ : Euc 3) (L_map : Euc 2 →ₗ[ℝ] Euc 3) (x2d : Euc 2)
    (h_dn : ∀ j : Fin 3,
      ⟪hexVec (antiprismAng m j), x2d⟫ ≤ (1 - lam) * r₀ + (lam / 2) * r₁)
    (h_up : ∀ j : Fin 3,
      -⟪hexVec (antiprismAng m j), x2d⟫ ≤ ((1 - lam) / 2) * r₀ + lam * r₁) :
    ∃ wt : Fin 3 ⊕ Fin 3 → ℝ,
      (∀ s, 0 ≤ wt s) ∧
      (∑ s, wt s = 1) ∧
      (∑ j : Fin 3, wt (Sum.inl j) • (c₀ + r₀ • L_map (hexVec (antiprismAng m j)))) +
        (∑ j : Fin 3,
          wt (Sum.inr j) • (c₁ + r₁ • L_map (hexVec (antiprismAng (m + 1) (triPrev3 j))))) =
        (1 - lam) • c₀ + lam • c₁ + L_map x2d := by
  have hin2 : ∀ u v : Euc 2, ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := fun u v ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsum3 : ∀ a : Fin 6,
      hexVec a + hexVec ⟨(a.1 + 2) % 6, by omega⟩ + hexVec ⟨(a.1 + 4) % 6, by omega⟩ = 0 :=
    fun a ↦ by fin_cases a <;> (ext r; fin_cases r <;> simp [hexVec] <;> ring)
  have hneg3 : ∀ a : Fin 6, hexVec ⟨(a.1 + 3) % 6, by omega⟩ = -hexVec a :=
    fun a ↦ by fin_cases a <;> (ext r; fin_cases r <;> simp [hexVec] <;> ring)
  have hexp2 : ∀ (a : Fin 6) (y : Euc 2),
      y = (2 / 3 : ℝ) •
        (⟪hexVec a, y⟫ • hexVec a +
          ⟪hexVec ⟨(a.1 + 2) % 6, by omega⟩, y⟫ • hexVec ⟨(a.1 + 2) % 6, by omega⟩ +
          ⟪hexVec ⟨(a.1 + 4) % 6, by omega⟩, y⟫ • hexVec ⟨(a.1 + 4) % 6, by omega⟩) :=
    fun a y ↦ by
      simp_rw [hin2]
      fin_cases a <;> (ext r; (fin_cases r <;> simp [hexVec] <;> ring_nf); rw [hs3]; ring)
  have hsh0 : antiprismAng m 1 = ⟨((antiprismAng m 0).1 + 2) % 6, by omega⟩ ∧
      antiprismAng m 2 = ⟨((antiprismAng m 0).1 + 4) % 6, by omega⟩ := by
    refine ⟨Fin.ext ?_, Fin.ext ?_⟩ <;> (dsimp [antiprismAng]; omega)
  have hprev_neg : ∀ j : Fin 3,
      hexVec (antiprismAng (m + 1) (triPrev3 j)) = -hexVec (antiprismAng m j) := fun j ↦ by
    have hsh_p : antiprismAng (m + 1) (triPrev3 j) =
        ⟨((antiprismAng m j).1 + 3) % 6, by omega⟩ := by
      have hj := j.2; refine Fin.ext ?_; dsimp [antiprismAng, triPrev3]; omega
    rw [hsh_p, hneg3]
  set A : ℝ := (1 - lam) * r₀
  set B : ℝ := lam * r₁
  let p_c (j : Fin 3) : ℝ := (2 / 3 : ℝ) * ⟪hexVec (antiprismAng m j), x2d⟫
  have hp_sum0 : p_c 0 + p_c 1 + p_c 2 = 0 := by
    dsimp [p_c]
    rw [hsh0.1, hsh0.2]
    have hs := hsum3 (antiprismAng m 0)
    have hin_s : ⟪hexVec (antiprismAng m 0) +
        hexVec ⟨((antiprismAng m 0).1 + 2) % 6, by omega⟩ +
        hexVec ⟨((antiprismAng m 0).1 + 4) % 6, by omega⟩, x2d⟫ = 0 := by
      rw [hs, inner_zero_left]
    rw [inner_add_left, inner_add_left] at hin_s
    linarith
  let δ (j : Fin 3) : ℝ := p_c j + (1 / 3 : ℝ) * (A - B)
  have hδ_hi : ∀ j : Fin 3, δ j ≤ A := fun j ↦ by
    have h := h_dn j; dsimp [δ, p_c, A, B]; linarith
  have hδ_lo : ∀ j : Fin 3, -B ≤ δ j := fun j ↦ by
    have h := h_up j; dsimp [δ, p_c, A, B]; linarith
  set S_u : ℝ := max 0 (δ 0) + max 0 (δ 1) + max 0 (δ 2)
  have hA_nn : 0 ≤ A := mul_nonneg (by linarith) hr₀.le
  have hB_nn : 0 ≤ B := mul_nonneg hlam0 hr₁.le
  have hδ_sum : δ 0 + δ 1 + δ 2 = A - B := by dsimp [δ]; linarith [hp_sum0]
  have hSu_le : S_u ≤ A := by
    dsimp [S_u]
    have h0_hi := hδ_hi 0; have h1_hi := hδ_hi 1; have h2_hi := hδ_hi 2
    have h0_lo := hδ_lo 0; have h1_lo := hδ_lo 1; have h2_lo := hδ_lo 2
    rcases max_choice 0 (δ 0) with hm0 | hm0 <;>
      rcases max_choice 0 (δ 1) with hm1 | hm1 <;>
      rcases max_choice 0 (δ 2) with hm2 | hm2 <;>
      rw [hm0, hm1, hm2] <;> linarith
  set rem : ℝ := A - S_u
  have hrem_nn : 0 ≤ rem := sub_nonneg.mpr hSu_le
  let a_w (j : Fin 3) : ℝ := max 0 (δ j) + rem / 3
  let b_w (j : Fin 3) : ℝ := max 0 (-δ j) + rem / 3
  have ha_nn : ∀ j : Fin 3, 0 ≤ a_w j := fun j ↦ add_nonneg (le_max_left 0 _) (by positivity)
  have hb_nn : ∀ j : Fin 3, 0 ≤ b_w j := fun j ↦ add_nonneg (le_max_left 0 _) (by positivity)
  have hab_diff : ∀ j : Fin 3, a_w j - b_w j = δ j := fun j ↦ by
    dsimp [a_w, b_w]
    rcases le_total 0 (δ j) with hj | hj
    · rw [max_eq_right hj, max_eq_left (by linarith)]; ring
    · rw [max_eq_left hj, max_eq_right (by linarith)]; ring
  have ha_sum : a_w 0 + a_w 1 + a_w 2 = A := by dsimp [a_w, rem, S_u]; ring
  have hb_sum : b_w 0 + b_w 1 + b_w 2 = B := by
    have h0 := hab_diff 0; have h1 := hab_diff 1; have h2 := hab_diff 2
    dsimp [δ] at h0 h1 h2
    linarith
  let wt : Fin 3 ⊕ Fin 3 → ℝ
    | Sum.inl j => a_w j / r₀
    | Sum.inr j => b_w j / r₁
  have hwt_nn : ∀ s : Fin 3 ⊕ Fin 3, 0 ≤ wt s := by
    rintro (j | j)
    · exact div_nonneg (ha_nn j) hr₀.le
    · exact div_nonneg (hb_nn j) hr₁.le
  have hwt_sum1 : ∑ s : Fin 3 ⊕ Fin 3, wt s = 1 := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three]
    dsimp [wt]
    rw [← add_div, ← add_div, ← add_div, ← add_div, ha_sum, hb_sum]
    dsimp [A, B]
    field_simp [hr₀.ne', hr₁.ne']
    ring
  have h2d_eq : (∑ j : Fin 3, (a_w j - b_w j) • hexVec (antiprismAng m j)) = x2d := by
    simp_rw [hab_diff]
    rw [Fin.sum_univ_three]
    have hs0 := hsum3 (antiprismAng m 0)
    have hex := hexp2 (antiprismAng m 0) x2d
    rw [← hsh0.1, ← hsh0.2] at hs0 hex
    dsimp [δ, p_c]
    calc ((2 / 3 : ℝ) * ⟪hexVec (antiprismAng m 0), x2d⟫ + (1 / 3 : ℝ) * (A - B)) •
            hexVec (antiprismAng m 0) +
          ((2 / 3 : ℝ) * ⟪hexVec (antiprismAng m 1), x2d⟫ + (1 / 3 : ℝ) * (A - B)) •
            hexVec (antiprismAng m 1) +
          ((2 / 3 : ℝ) * ⟪hexVec (antiprismAng m 2), x2d⟫ + (1 / 3 : ℝ) * (A - B)) •
            hexVec (antiprismAng m 2)
        = (2 / 3 : ℝ) •
            (⟪hexVec (antiprismAng m 0), x2d⟫ • hexVec (antiprismAng m 0) +
              ⟪hexVec (antiprismAng m 1), x2d⟫ • hexVec (antiprismAng m 1) +
              ⟪hexVec (antiprismAng m 2), x2d⟫ • hexVec (antiprismAng m 2)) +
          ((1 / 3 : ℝ) * (A - B)) •
            (hexVec (antiprismAng m 0) + hexVec (antiprismAng m 1) +
              hexVec (antiprismAng m 2)) := by module
      _ = x2d := by rw [← hex, hs0, smul_zero, add_zero]
  refine ⟨wt, hwt_nn, hwt_sum1, ?_⟩
  simp_rw [hprev_neg, map_neg]
  have hterm_l : ∀ j : Fin 3,
      wt (Sum.inl j) • (c₀ + r₀ • L_map (hexVec (antiprismAng m j))) =
        (a_w j / r₀) • c₀ + a_w j • L_map (hexVec (antiprismAng m j)) := fun j ↦ by
    dsimp [wt]; rw [smul_add, smul_smul, div_mul_cancel₀ _ hr₀.ne']
  have hterm_r : ∀ j : Fin 3,
      wt (Sum.inr j) • (c₁ + r₁ • -L_map (hexVec (antiprismAng m j))) =
        (b_w j / r₁) • c₁ - b_w j • L_map (hexVec (antiprismAng m j)) := fun j ↦ by
    dsimp [wt]
    rw [smul_neg, smul_add, smul_neg, smul_smul, div_mul_cancel₀ _ hr₁.ne', ← sub_eq_add_neg]
  simp_rw [hterm_l, hterm_r, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul]
  have hsum_a : ∑ j : Fin 3, a_w j / r₀ = 1 - lam := by
    rw [Fin.sum_univ_three, ← add_div, ← add_div, ha_sum]; dsimp [A]; field_simp [hr₀.ne']
  have hsum_b : ∑ j : Fin 3, b_w j / r₁ = lam := by
    rw [Fin.sum_univ_three, ← add_div, ← add_div, hb_sum]; dsimp [B]; field_simp [hr₁.ne']
  rw [hsum_a, hsum_b]
  have hL_diff :
      (∑ j : Fin 3, a_w j • L_map (hexVec (antiprismAng m j))) -
        (∑ j : Fin 3, b_w j • L_map (hexVec (antiprismAng m j))) = L_map x2d := by
    rw [← Finset.sum_sub_distrib]
    have h1 : ∀ j : Fin 3,
        a_w j • L_map (hexVec (antiprismAng m j)) -
          b_w j • L_map (hexVec (antiprismAng m j)) =
        L_map ((a_w j - b_w j) • hexVec (antiprismAng m j)) := fun j ↦ by
      rw [map_smul, sub_smul]
    simp_rw [h1, ← map_sum, h2d_eq]
  calc ((1 - lam) • c₀ + ∑ j : Fin 3, a_w j • L_map (hexVec (antiprismAng m j))) +
          (lam • c₁ - ∑ j : Fin 3, b_w j • L_map (hexVec (antiprismAng m j)))
      = (1 - lam) • c₀ + lam • c₁ +
          ((∑ j : Fin 3, a_w j • L_map (hexVec (antiprismAng m j))) -
            ∑ j : Fin 3, b_w j • L_map (hexVec (antiprismAng m j))) := by abel
    _ = (1 - lam) • c₀ + lam • c₁ + L_map x2d := by rw [hL_diff]

/-- Rapidity step $\operatorname{arccosh}(5) = 2\log(\sqrt{3} + \sqrt{2})$ of the canonical stacked
antiprism (`AlexandrovSpectralPolytopes-V7-2026.tex` L1490). -/
def canAntiprismStep : ℝ :=
  2 * Real.log (Real.sqrt 3 + Real.sqrt 2)

/-- Layer rapidity $u_\ell = (\ell - (L - 1)/2)\cdot 2\log(\sqrt{3} + \sqrt{2})$. -/
def canAntiprismU (L ℓ : ℕ) : ℝ :=
  ((ℓ : ℝ) - ((L : ℝ) - 1) / 2) * canAntiprismStep

/-- Spheroid cylindrical radius $r_\ell = 2 / \cosh u_\ell = 2\sqrt{1 - z_\ell^2}$. -/
def canAntiprismR (L ℓ : ℕ) : ℝ :=
  2 / Real.cosh (canAntiprismU L ℓ)

/-- Spheroid height $z_\ell = \tanh u_\ell$. -/
def canAntiprismZ (L ℓ : ℕ) : ℝ :=
  Real.tanh (canAntiprismU L ℓ)

/-- Canonical vertex tangent length $t_\ell = \sqrt{3} / \cosh u_\ell = \sqrt{3(1 - z_\ell^2)}$. -/
def canAntiprismT (L ℓ : ℕ) : ℝ :=
  Real.sqrt 3 / Real.cosh (canAntiprismU L ℓ)

/-- Explicit vertex coordinates of `canonicalStackedAntiprism L` on $(x^2 + y^2)/4 + z^2 = 1$. -/
def canAntiprismPos (L : ℕ) (v : AntiprismVert L) : Euc 3 :=
  WithLp.toLp 2
    ![canAntiprismR L v.1.1 * (hexVec (antiprismAng v.1.1 v.2)) 0,
      canAntiprismR L v.1.1 * (hexVec (antiprismAng v.1.1 v.2)) 1,
      canAntiprismZ L v.1.1]

/-- Outward supporting normals (`⟪normal t, pos v⟫ = 1` on `t`) for
`canonicalStackedAntiprism L`. -/
def canAntiprismNormal (L : ℕ) : AntiprismTri L → Euc 3
  | Sum.inl (ℓ, j, true) =>
      let φ := antiprismAng (ℓ.1 + 1) (triNext3 j)
      let dz := canAntiprismZ L (ℓ.1 + 1) - canAntiprismZ L ℓ.1
      let s := (canAntiprismR L ℓ.1 / 2 - canAntiprismR L (ℓ.1 + 1)) / dz
      let D := canAntiprismR L (ℓ.1 + 1) + s * canAntiprismZ L (ℓ.1 + 1)
      D⁻¹ • WithLp.toLp 2 ![(hexVec φ) 0, (hexVec φ) 1, s]
  | Sum.inl (ℓ, j, false) =>
      let φ := antiprismAng ℓ.1 j
      let dz := canAntiprismZ L (ℓ.1 + 1) - canAntiprismZ L ℓ.1
      let s := (canAntiprismR L ℓ.1 - canAntiprismR L (ℓ.1 + 1) / 2) / dz
      let D := canAntiprismR L ℓ.1 + s * canAntiprismZ L ℓ.1
      D⁻¹ • WithLp.toLp 2 ![(hexVec φ) 0, (hexVec φ) 1, s]
  | Sum.inr false => WithLp.toLp 2 ![0, 0, (canAntiprismZ L 0)⁻¹]
  | Sum.inr true => WithLp.toLp 2 ![0, 0, (canAntiprismZ L (L - 1))⁻¹]

-- tier: T1
private theorem canAntiprism_hyperbolic_props (L : ℕ) (hL : 3 ≤ L) :
    let q := (Real.sqrt 3 + Real.sqrt 2) ^ 2
    9 < q ∧
    0 < canAntiprismStep ∧
    Real.exp canAntiprismStep = q ∧
    Real.cosh canAntiprismStep = 5 ∧
    (∀ m : ℕ, 0 < canAntiprismR L m ∧ 0 < canAntiprismT L m) ∧
    (∀ m : ℕ,
      let X := Real.exp (canAntiprismU L m)
      canAntiprismR L m = 4 * X / (X ^ 2 + 1) ∧
      canAntiprismZ L m = (X ^ 2 - 1) / (X ^ 2 + 1)) ∧
    (∀ m : ℕ, Real.exp (canAntiprismU L (m + 1)) = q * Real.exp (canAntiprismU L m)) ∧
    StrictMono (canAntiprismZ L) ∧
    canAntiprismZ L 0 < 0 ∧
    0 < canAntiprismZ L (L - 1) ∧
    (∀ ℓ < L,
      canAntiprismU L (L - 1 - ℓ) = -canAntiprismU L ℓ ∧
      canAntiprismR L (L - 1 - ℓ) = canAntiprismR L ℓ ∧
      canAntiprismZ L (L - 1 - ℓ) = -canAntiprismZ L ℓ ∧
      canAntiprismT L (L - 1 - ℓ) = canAntiprismT L ℓ) := by
  dsimp only
  set s32 := Real.sqrt 3 + Real.sqrt 2
  set q := s32 ^ 2
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_gt : (17 / 10 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2_gt : (14 / 10 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14 / 10)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs32_gt3 : 3 < s32 := by dsimp [s32]; linarith
  have hs32_pos : 0 < s32 := by linarith
  have hq_gt9 : 9 < q := by
    dsimp [q]
    have h := pow_lt_pow_left₀ hs32_gt3 (by norm_num) (by decide : 2 ≠ 0)
    linarith
  have hstep_pos : 0 < canAntiprismStep := by
    dsimp [canAntiprismStep]
    exact mul_pos (by norm_num) (Real.log_pos (by linarith))
  have hexp_step : Real.exp canAntiprismStep = q := by
    dsimp [canAntiprismStep, q]
    rw [mul_comm, Real.exp_mul, Real.exp_log hs32_pos]
    exact Real.rpow_two s32
  have hq_inv : q⁻¹ = (Real.sqrt 3 - Real.sqrt 2) ^ 2 := by
    have hprod : s32 * (Real.sqrt 3 - Real.sqrt 2) = 1 := by
      dsimp [s32]
      calc (Real.sqrt 3 + Real.sqrt 2) * (Real.sqrt 3 - Real.sqrt 2)
          = Real.sqrt 3 ^ 2 - Real.sqrt 2 ^ 2 := by ring
        _ = 1 := by rw [hs3_sq, hs2_sq]; norm_num
    rw [inv_eq_of_mul_eq_one_right]
    dsimp [q]
    calc s32 ^ 2 * (Real.sqrt 3 - Real.sqrt 2) ^ 2
        = (s32 * (Real.sqrt 3 - Real.sqrt 2)) ^ 2 := by ring
      _ = 1 := by rw [hprod]; norm_num
  have hcosh_step : Real.cosh canAntiprismStep = 5 := by
    rw [Real.cosh_eq, hexp_step, Real.exp_neg, hexp_step, hq_inv]
    dsimp [q, s32]
    calc ((Real.sqrt 3 + Real.sqrt 2) ^ 2 + (Real.sqrt 3 - Real.sqrt 2) ^ 2) / 2
        = Real.sqrt 3 ^ 2 + Real.sqrt 2 ^ 2 := by ring
      _ = 5 := by rw [hs3_sq, hs2_sq]; norm_num
  have hRT_pos : ∀ m : ℕ, 0 < canAntiprismR L m ∧ 0 < canAntiprismT L m := fun m ↦ by
    have hc := Real.cosh_pos (canAntiprismU L m)
    exact ⟨div_pos (by norm_num) hc, div_pos (Real.sqrt_pos.mpr (by norm_num)) hc⟩
  have hrat_RZ : ∀ m : ℕ,
      let X := Real.exp (canAntiprismU L m)
      canAntiprismR L m = 4 * X / (X ^ 2 + 1) ∧
      canAntiprismZ L m = (X ^ 2 - 1) / (X ^ 2 + 1) := by
    intro m
    dsimp only [canAntiprismR, canAntiprismZ]
    set u := canAntiprismU L m
    set X := Real.exp u
    have hX_pos : 0 < X := Real.exp_pos u
    have hcosh_X : Real.cosh u = (X ^ 2 + 1) / (2 * X) := by
      rw [Real.cosh_eq, Real.exp_neg]
      dsimp [X]; field_simp [hX_pos.ne']
    have hsinh_X : Real.sinh u = (X ^ 2 - 1) / (2 * X) := by
      rw [Real.sinh_eq, Real.exp_neg]
      dsimp [X]; field_simp [hX_pos.ne']
    refine ⟨?_, ?_⟩
    · rw [hcosh_X]; field_simp [hX_pos.ne', (by positivity : X ^ 2 + 1 ≠ 0)]; ring
    · rw [Real.tanh_eq_sinh_div_cosh, hsinh_X, hcosh_X]
      field_simp [hX_pos.ne', (by positivity : X ^ 2 + 1 ≠ 0)]
  have hexp_succ : ∀ m : ℕ,
      Real.exp (canAntiprismU L (m + 1)) = q * Real.exp (canAntiprismU L m) := fun m ↦ by
    have hu_add : canAntiprismU L (m + 1) = canAntiprismStep + canAntiprismU L m := by
      dsimp [canAntiprismU]; push_cast; ring
    rw [hu_add, Real.exp_add, hexp_step]
  have hz_mono : StrictMono (canAntiprismZ L) := by
    refine strictMono_nat_of_lt_succ fun m ↦ ?_
    rw [(hrat_RZ m).2, (hrat_RZ (m + 1)).2, hexp_succ m]
    set X := Real.exp (canAntiprismU L m)
    have hX_pos : 0 < X := Real.exp_pos _
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hdiff : ((q * X) ^ 2 - 1) * (X ^ 2 + 1) - (X ^ 2 - 1) * ((q * X) ^ 2 + 1) =
        2 * (q ^ 2 - 1) * X ^ 2 := by ring
    have hq2_gt1 : 1 < q ^ 2 := by nlinarith
    nlinarith [sq_pos_of_pos hX_pos]
  have hz0_neg : canAntiprismZ L 0 < 0 := by
    rw [(hrat_RZ 0).2]
    set X₀ := Real.exp (canAntiprismU L 0)
    have hu0_neg : canAntiprismU L 0 < 0 := by
      dsimp [canAntiprismU]
      have hL_r : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      exact mul_neg_of_neg_of_pos (by linarith) hstep_pos
    have hX0_lt1 : X₀ < 1 := Real.exp_lt_one_iff.mpr hu0_neg
    have hX0_pos : 0 < X₀ := Real.exp_pos _
    exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  have hz_symm : ∀ ℓ < L,
      canAntiprismU L (L - 1 - ℓ) = -canAntiprismU L ℓ ∧
      canAntiprismR L (L - 1 - ℓ) = canAntiprismR L ℓ ∧
      canAntiprismZ L (L - 1 - ℓ) = -canAntiprismZ L ℓ ∧
      canAntiprismT L (L - 1 - ℓ) = canAntiprismT L ℓ := by
    intro ℓ hℓ
    have hu_neg : canAntiprismU L (L - 1 - ℓ) = -canAntiprismU L ℓ := by
      dsimp [canAntiprismU]
      rw [Nat.cast_sub (by omega : ℓ ≤ L - 1), Nat.cast_sub (by omega : 1 ≤ L)]
      push_cast; ring
    refine ⟨hu_neg, ?_, ?_, ?_⟩
    · dsimp [canAntiprismR]; rw [hu_neg, Real.cosh_neg]
    · dsimp [canAntiprismZ]; rw [hu_neg, Real.tanh_neg]
    · dsimp [canAntiprismT]; rw [hu_neg, Real.cosh_neg]
  have hzL_pos : 0 < canAntiprismZ L (L - 1) := by
    have h := (hz_symm 0 (by omega)).2.2.1
    simp only [Nat.sub_zero] at h
    linarith
  exact ⟨hq_gt9, hstep_pos, hexp_step, hcosh_step, hRT_pos, hrat_RZ, hexp_succ, hz_mono,
    hz0_neg, hzL_pos, hz_symm⟩

-- tier: T1
private theorem canAntiprism_hex_props :
    (∀ a : Fin 6, ⟪hexVec a, hexVec a⟫ = 1) ∧
    (∀ a : Fin 6, ⟪hexVec a, hexVec ⟨(a.1 + 1) % 6, by omega⟩⟫ = 1 / 2) ∧
    (∀ a : Fin 6, ⟪hexVec a, hexVec ⟨(a.1 + 5) % 6, by omega⟩⟫ = 1 / 2) ∧
    (∀ a : Fin 6, ⟪hexVec a, hexVec ⟨(a.1 + 2) % 6, by omega⟩⟫ = -1 / 2) ∧
    (∀ a : Fin 6, ⟪hexVec a, hexVec ⟨(a.1 + 4) % 6, by omega⟩⟫ = -1 / 2) ∧
    (∀ a : Fin 6, ⟪hexVec a, hexVec ⟨(a.1 + 3) % 6, by omega⟩⟫ = -1) ∧
    (∀ a : Fin 6,
      hexVec a + hexVec ⟨(a.1 + 2) % 6, by omega⟩ + hexVec ⟨(a.1 + 4) % 6, by omega⟩ = 0) ∧
    (∀ a b : Fin 6, ⟪hexVec a, hexVec b⟫ ≤ 1) ∧
    (∀ a : Fin 6,
      ((hexVec ⟨(a.1 + 2) % 6, by omega⟩ - hexVec a) 0) ^ 2 +
        ((hexVec ⟨(a.1 + 2) % 6, by omega⟩ - hexVec a) 1) ^ 2 = 3) ∧
    (∀ a : Fin 6,
      (hexVec ⟨(a.1 + 2) % 6, by omega⟩ - hexVec a) 0 *
          (hexVec ⟨(a.1 + 4) % 6, by omega⟩ - hexVec a) 1 -
        (hexVec ⟨(a.1 + 2) % 6, by omega⟩ - hexVec a) 1 *
          (hexVec ⟨(a.1 + 4) % 6, by omega⟩ - hexVec a) 0 ≠ 0) ∧
    (∀ a : Fin 6, hexVec ⟨(a.1 + 3) % 6, by omega⟩ = -hexVec a) := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hin2 : ∀ u v : Euc 2, ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := fun u v ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hself : ∀ a : Fin 6, ⟪hexVec a, hexVec a⟫ = 1 := by
    intro a; rw [hin2]; fin_cases a <;> simp [hexVec] <;> ring_nf <;> norm_num [hs3]
  have hnorm1 : ∀ a : Fin 6, ‖hexVec a‖ = 1 := fun a ↦ by
    have h1 : ‖hexVec a‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, hself a]
    exact (sq_eq_one_iff.mp h1).resolve_right (by linarith [norm_nonneg (hexVec a)])
  refine ⟨hself, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a; rw [hin2]; fin_cases a <;> simp [hexVec] <;> ring_nf <;> norm_num [hs3]
  · intro a; rw [hin2]; fin_cases a <;> simp [hexVec] <;> ring_nf <;> norm_num [hs3]
  · intro a; rw [hin2]; fin_cases a <;> simp [hexVec] <;> ring_nf <;> norm_num [hs3]
  · intro a; rw [hin2]; fin_cases a <;> simp [hexVec] <;> ring_nf <;> norm_num [hs3]
  · intro a; rw [hin2]; fin_cases a <;> simp [hexVec] <;> ring_nf <;> norm_num [hs3]
  · intro a; fin_cases a <;> (ext r; fin_cases r <;> simp [hexVec] <;> ring)
  · intro a b; exact (real_inner_le_norm _ _).trans_eq (by rw [hnorm1 a, hnorm1 b, mul_one])
  · intro a; fin_cases a <;> simp [hexVec] <;> ring_nf <;> norm_num [hs3]
  · intro a
    have hd : (hexVec ⟨(a.1 + 2) % 6, by omega⟩ - hexVec a) 0 *
          (hexVec ⟨(a.1 + 4) % 6, by omega⟩ - hexVec a) 1 -
        (hexVec ⟨(a.1 + 2) % 6, by omega⟩ - hexVec a) 1 *
          (hexVec ⟨(a.1 + 4) % 6, by omega⟩ - hexVec a) 0 =
        (3 / 2 : ℝ) * Real.sqrt 3 := by
      fin_cases a <;> simp [hexVec] <;> ring
    rw [hd]; positivity
  · intro a; fin_cases a <;> (ext r; fin_cases r <;> simp [hexVec] <;> ring)

-- tier: T2
private theorem canAntiprism_pos_inj_and_zero_conv {L : ℕ} (hL : 3 ≤ L) :
    Function.Injective (canAntiprismPos L) ∧
    (0 : Euc 3) ∈ convexHull ℝ (Set.range (canAntiprismPos L)) := by
  obtain ⟨_, _, _, _, hRT_pos, _, _, hz_mono, _, _, hz_symm⟩ :=
    canAntiprism_hyperbolic_props L hL
  have hin2 : ∀ u v : Euc 2, ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := fun u v ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hhex := canAntiprism_hex_props
  have hsh_ang : ∀ (m : ℕ) (j : Fin 3),
      antiprismAng m (triNext3 j) = ⟨((antiprismAng m j).1 + 2) % 6, by omega⟩ ∧
      antiprismAng m (triPrev3 j) = ⟨((antiprismAng m j).1 + 4) % 6, by omega⟩ := by
    intro m j; have := j.2
    refine ⟨Fin.ext ?_, Fin.ext ?_⟩ <;> (dsimp [antiprismAng, triNext3, triPrev3]; omega)
  -- 1. `pos_inj`:
  have hpos_inj : Function.Injective (canAntiprismPos L) := by
    rintro ⟨m₁, j₁⟩ ⟨m₂, j₂⟩ heq
    have hz_eq := congrArg (fun w : Euc 3 ↦ w 2) heq
    simp only [canAntiprismPos, vec3_val_two] at hz_eq
    have hm_eq : m₁ = m₂ := Fin.ext (hz_mono.injective hz_eq)
    subst hm_eq
    have h0 := congrArg (fun w : Euc 3 ↦ w 0) heq
    have h1 := congrArg (fun w : Euc 3 ↦ w 1) heq
    simp only [canAntiprismPos, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hu_eq : hexVec (antiprismAng m₁.1 j₁) = hexVec (antiprismAng m₁.1 j₂) := by
      ext r; fin_cases r
      · exact mul_left_cancel₀ (hRT_pos m₁.1).1.ne' h0
      · exact mul_left_cancel₀ (hRT_pos m₁.1).1.ne' h1
    by_contra hj_ne
    have hin_eq : ⟪hexVec (antiprismAng m₁.1 j₁), hexVec (antiprismAng m₁.1 j₂)⟫ = 1 := by
      rw [hu_eq, hhex.1]
    have hjk : j₂ = triNext3 j₁ ∨ j₂ = triPrev3 j₁ := by
      fin_cases j₁ <;> fin_cases j₂ <;>
        first | exact (hj_ne rfl).elim | exact Or.inl rfl | exact Or.inr rfl
    rcases hjk with rfl | rfl
    · rw [(hsh_ang m₁.1 j₁).1, hhex.2.2.2.1] at hin_eq; norm_num at hin_eq
    · rw [(hsh_ang m₁.1 j₁).2, hhex.2.2.2.2.1] at hin_eq; norm_num at hin_eq
  -- 2. `zero_mem_conv` (midpoint of layer `0` centroid `(0,0,z_0)` and layer `L-1` centroid
  -- `(0,0,-z_0)`):
  have hzero_conv : (0 : Euc 3) ∈ convexHull ℝ (Set.range (canAntiprismPos L)) := by
    have hlayer_c : ∀ m : Fin L,
        WithLp.toLp 2 ![0, 0, canAntiprismZ L m.1] ∈
          convexHull ℝ (Set.range (canAntiprismPos L)) := by
      intro m
      have hs0 := hhex.2.2.2.2.2.2.1 (antiprismAng m.1 0)
      rw [← (hsh_ang m.1 0).1, ← (hsh_ang m.1 0).2] at hs0
      have hn0 : triNext3 0 = 1 := by decide
      have hp0 : triPrev3 0 = 2 := by decide
      rw [hn0, hp0] at hs0
      have hx0 : (hexVec (antiprismAng m.1 0)) 0 + (hexVec (antiprismAng m.1 1)) 0 +
          (hexVec (antiprismAng m.1 2)) 0 = 0 := by
        simpa only [PiLp.add_apply, PiLp.zero_apply] using congrArg (fun u : Euc 2 ↦ u 0) hs0
      have hx1 : (hexVec (antiprismAng m.1 0)) 1 + (hexVec (antiprismAng m.1 1)) 1 +
          (hexVec (antiprismAng m.1 2)) 1 = 0 := by
        simpa only [PiLp.add_apply, PiLp.zero_apply] using congrArg (fun u : Euc 2 ↦ u 1) hs0
      have hc : (1 / 3 : ℝ) • canAntiprismPos L (m, 0) +
          (1 / 3 : ℝ) • canAntiprismPos L (m, 1) +
          (1 / 3 : ℝ) • canAntiprismPos L (m, 2) =
          WithLp.toLp 2 ![0, 0, canAntiprismZ L m.1] := by
        ext r; rcases fin3_cases r with rfl | rfl | rfl
        · change (1 / 3 : ℝ) * (canAntiprismR L m.1 * (hexVec (antiprismAng m.1 0)) 0) +
              (1 / 3 : ℝ) * (canAntiprismR L m.1 * (hexVec (antiprismAng m.1 1)) 0) +
              (1 / 3 : ℝ) * (canAntiprismR L m.1 * (hexVec (antiprismAng m.1 2)) 0) = 0
          linear_combination (1 / 3 : ℝ) * canAntiprismR L m.1 * hx0
        · change (1 / 3 : ℝ) * (canAntiprismR L m.1 * (hexVec (antiprismAng m.1 0)) 1) +
              (1 / 3 : ℝ) * (canAntiprismR L m.1 * (hexVec (antiprismAng m.1 1)) 1) +
              (1 / 3 : ℝ) * (canAntiprismR L m.1 * (hexVec (antiprismAng m.1 2)) 1) = 0
          linear_combination (1 / 3 : ℝ) * canAntiprismR L m.1 * hx1
        · change (1 / 3 : ℝ) * canAntiprismZ L m.1 + (1 / 3 : ℝ) * canAntiprismZ L m.1 +
              (1 / 3 : ℝ) * canAntiprismZ L m.1 = canAntiprismZ L m.1
          ring
      rw [← hc]
      let w : Fin 3 → ℝ := fun _ ↦ 1 / 3
      have hcm := (convex_convexHull ℝ (Set.range (canAntiprismPos L))).sum_mem
        (t := Finset.univ) (w := w) (z := fun j : Fin 3 ↦ canAntiprismPos L (m, j))
        (fun _ _ ↦ by dsimp [w]; norm_num) (by simp [w])
        (fun j _ ↦ subset_convexHull ℝ _ ⟨(m, j), rfl⟩)
      simpa [Fin.sum_univ_three, w, add_assoc] using hcm
    have hc0 := hlayer_c ⟨0, by omega⟩
    have hcL := hlayer_c ⟨L - 1, by omega⟩
    have hzL_eq : canAntiprismZ L (L - 1) = -canAntiprismZ L 0 := by
      simpa using (hz_symm 0 (by omega)).2.2.1
    have hmid : (1 / 2 : ℝ) • WithLp.toLp 2 ![0, 0, canAntiprismZ L 0] +
        (1 / 2 : ℝ) • WithLp.toLp 2 ![0, 0, canAntiprismZ L (L - 1)] = 0 := by
      rw [hzL_eq]
      ext r; fin_cases r <;> simp
    rw [← hmid]
    exact convex_convexHull ℝ _ hc0 hcL (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hpos_inj, hzero_conv⟩

-- tier: T2
private theorem canAntiprism_slab_alg {L : ℕ} (hL : 3 ≤ L) :
    let q := (Real.sqrt 3 + Real.sqrt 2) ^ 2
    (∀ ℓ : ℕ,
      let dz := canAntiprismZ L (ℓ + 1) - canAntiprismZ L ℓ
      let s_up := (canAntiprismR L ℓ / 2 - canAntiprismR L (ℓ + 1)) / dz
      let D_up := canAntiprismR L (ℓ + 1) + s_up * canAntiprismZ L (ℓ + 1)
      let s_dn := (canAntiprismR L ℓ - canAntiprismR L (ℓ + 1) / 2) / dz
      let D_dn := canAntiprismR L ℓ + s_dn * canAntiprismZ L ℓ
      let X := Real.exp (canAntiprismU L ℓ)
      0 < dz ∧
      s_up = ((q ^ 2 - 2 * q) * X ^ 2 + (1 - 2 * q)) / ((q ^ 2 - 1) * X) ∧
      D_up = (q * (q - 2) * X ^ 2 + (2 * q - 1)) / ((q ^ 2 - 1) * X) ∧
      0 < D_up ∧
      canAntiprismR L ℓ / 2 + s_up * canAntiprismZ L ℓ = D_up ∧
      s_dn = ((2 * q ^ 2 - q) * X ^ 2 + (2 - q)) / ((q ^ 2 - 1) * X) ∧
      D_dn = (q * (2 * q - 1) * X ^ 2 + (q - 2)) / ((q ^ 2 - 1) * X) ∧
      0 < D_dn ∧
      canAntiprismR L (ℓ + 1) / 2 + s_dn * canAntiprismZ L (ℓ + 1) = D_dn) ∧
    (∀ ℓ m : ℕ, m ≠ ℓ → m ≠ ℓ + 1 →
      Real.exp (canAntiprismU L m) / Real.exp (canAntiprismU L ℓ) ≤ q⁻¹ ∨
        q ^ 2 ≤ Real.exp (canAntiprismU L m) / Real.exp (canAntiprismU L ℓ)) := by
  dsimp only
  obtain ⟨hq_gt9, _, _, _, _, hrat_RZ, hexp_succ, hz_mono, _, _, _⟩ :=
    canAntiprism_hyperbolic_props L hL
  set q := (Real.sqrt 3 + Real.sqrt 2) ^ 2
  have hq_pos : 0 < q := by linarith
  have hslab_alg : ∀ ℓ : ℕ,
      let dz := canAntiprismZ L (ℓ + 1) - canAntiprismZ L ℓ
      let s_up := (canAntiprismR L ℓ / 2 - canAntiprismR L (ℓ + 1)) / dz
      let D_up := canAntiprismR L (ℓ + 1) + s_up * canAntiprismZ L (ℓ + 1)
      let s_dn := (canAntiprismR L ℓ - canAntiprismR L (ℓ + 1) / 2) / dz
      let D_dn := canAntiprismR L ℓ + s_dn * canAntiprismZ L ℓ
      let X := Real.exp (canAntiprismU L ℓ)
      0 < dz ∧
      s_up = ((q ^ 2 - 2 * q) * X ^ 2 + (1 - 2 * q)) / ((q ^ 2 - 1) * X) ∧
      D_up = (q * (q - 2) * X ^ 2 + (2 * q - 1)) / ((q ^ 2 - 1) * X) ∧
      0 < D_up ∧
      canAntiprismR L ℓ / 2 + s_up * canAntiprismZ L ℓ = D_up ∧
      s_dn = ((2 * q ^ 2 - q) * X ^ 2 + (2 - q)) / ((q ^ 2 - 1) * X) ∧
      D_dn = (q * (2 * q - 1) * X ^ 2 + (q - 2)) / ((q ^ 2 - 1) * X) ∧
      0 < D_dn ∧
      canAntiprismR L (ℓ + 1) / 2 + s_dn * canAntiprismZ L (ℓ + 1) = D_dn := by
    intro ℓ
    dsimp only
    set X := Real.exp (canAntiprismU L ℓ)
    have hX_pos : 0 < X := Real.exp_pos _
    have hq2_gt1 : 1 < q ^ 2 := by nlinarith
    have hq2_sub : 0 < q ^ 2 - 1 := by linarith
    have hr0 := (hrat_RZ ℓ).1
    have hz0 := (hrat_RZ ℓ).2
    have hr1 : canAntiprismR L (ℓ + 1) = 4 * (q * X) / ((q * X) ^ 2 + 1) := by
      rw [(hrat_RZ (ℓ + 1)).1, hexp_succ ℓ]
    have hz1 : canAntiprismZ L (ℓ + 1) = ((q * X) ^ 2 - 1) / ((q * X) ^ 2 + 1) := by
      rw [(hrat_RZ (ℓ + 1)).2, hexp_succ ℓ]
    have hdz_pos : 0 < canAntiprismZ L (ℓ + 1) - canAntiprismZ L ℓ :=
      sub_pos.mpr (hz_mono (Nat.lt_succ_self ℓ))
    have hdz_eq : canAntiprismZ L (ℓ + 1) - canAntiprismZ L ℓ =
        2 * (q ^ 2 - 1) * X ^ 2 / ((X ^ 2 + 1) * ((q * X) ^ 2 + 1)) := by
      rw [hz1, hz0]; field_simp [(by positivity : X ^ 2 + 1 ≠ 0),
        (by positivity : (q * X) ^ 2 + 1 ≠ 0)]; ring
    have hsup_eq : (canAntiprismR L ℓ / 2 - canAntiprismR L (ℓ + 1)) /
        (canAntiprismZ L (ℓ + 1) - canAntiprismZ L ℓ) =
        ((q ^ 2 - 2 * q) * X ^ 2 + (1 - 2 * q)) / ((q ^ 2 - 1) * X) := by
      rw [hr0, hr1, hdz_eq]
      field_simp [hX_pos.ne', hq2_sub.ne', (by positivity : X ^ 2 + 1 ≠ 0),
        (by positivity : (q * X) ^ 2 + 1 ≠ 0)]
      ring
    have hDup_eq : canAntiprismR L (ℓ + 1) +
        ((canAntiprismR L ℓ / 2 - canAntiprismR L (ℓ + 1)) /
          (canAntiprismZ L (ℓ + 1) - canAntiprismZ L ℓ)) * canAntiprismZ L (ℓ + 1) =
        (q * (q - 2) * X ^ 2 + (2 * q - 1)) / ((q ^ 2 - 1) * X) := by
      rw [hsup_eq, hr1, hz1]
      field_simp [hX_pos.ne', hq2_sub.ne', (by positivity : (q * X) ^ 2 + 1 ≠ 0)]
      ring
    have hDup_pos : 0 < (q * (q - 2) * X ^ 2 + (2 * q - 1)) / ((q ^ 2 - 1) * X) :=
      div_pos (by nlinarith [sq_pos_of_pos hX_pos]) (by positivity)
    have hDup_alt : canAntiprismR L ℓ / 2 +
        ((canAntiprismR L ℓ / 2 - canAntiprismR L (ℓ + 1)) /
          (canAntiprismZ L (ℓ + 1) - canAntiprismZ L ℓ)) * canAntiprismZ L ℓ =
        canAntiprismR L (ℓ + 1) +
          ((canAntiprismR L ℓ / 2 - canAntiprismR L (ℓ + 1)) /
            (canAntiprismZ L (ℓ + 1) - canAntiprismZ L ℓ)) * canAntiprismZ L (ℓ + 1) := by
      field_simp [hdz_pos.ne']; ring
    have hsdn_eq : (canAntiprismR L ℓ - canAntiprismR L (ℓ + 1) / 2) /
        (canAntiprismZ L (ℓ + 1) - canAntiprismZ L ℓ) =
        ((2 * q ^ 2 - q) * X ^ 2 + (2 - q)) / ((q ^ 2 - 1) * X) := by
      rw [hr0, hr1, hdz_eq]
      field_simp [hX_pos.ne', hq2_sub.ne', (by positivity : X ^ 2 + 1 ≠ 0),
        (by positivity : (q * X) ^ 2 + 1 ≠ 0)]
      ring
    have hDdn_eq : canAntiprismR L ℓ +
        ((canAntiprismR L ℓ - canAntiprismR L (ℓ + 1) / 2) /
          (canAntiprismZ L (ℓ + 1) - canAntiprismZ L ℓ)) * canAntiprismZ L ℓ =
        (q * (2 * q - 1) * X ^ 2 + (q - 2)) / ((q ^ 2 - 1) * X) := by
      rw [hsdn_eq, hr0, hz0]
      field_simp [hX_pos.ne', hq2_sub.ne', (by positivity : X ^ 2 + 1 ≠ 0)]
      ring
    have hDdn_pos : 0 < (q * (2 * q - 1) * X ^ 2 + (q - 2)) / ((q ^ 2 - 1) * X) :=
      div_pos (by nlinarith [sq_pos_of_pos hX_pos]) (by positivity)
    have hDdn_alt : canAntiprismR L (ℓ + 1) / 2 +
        ((canAntiprismR L ℓ - canAntiprismR L (ℓ + 1) / 2) /
          (canAntiprismZ L (ℓ + 1) - canAntiprismZ L ℓ)) * canAntiprismZ L (ℓ + 1) =
        canAntiprismR L ℓ +
          ((canAntiprismR L ℓ - canAntiprismR L (ℓ + 1) / 2) /
            (canAntiprismZ L (ℓ + 1) - canAntiprismZ L ℓ)) * canAntiprismZ L ℓ := by
      field_simp [hdz_pos.ne']; ring
    exact ⟨hdz_pos, hsup_eq, hDup_eq, hDup_eq.symm ▸ hDup_pos, hDup_alt,
      hsdn_eq, hDdn_eq, hDdn_eq.symm ▸ hDdn_pos, hDdn_alt⟩
  -- Ratio gap `X_m / X_ℓ ≤ q⁻¹ ∨ q ^ 2 ≤ X_m / X_ℓ` whenever `m ≠ ℓ` and `m ≠ ℓ + 1`:
  have hX_ratio_gap : ∀ ℓ m : ℕ, m ≠ ℓ → m ≠ ℓ + 1 →
      Real.exp (canAntiprismU L m) / Real.exp (canAntiprismU L ℓ) ≤ q⁻¹ ∨
        q ^ 2 ≤ Real.exp (canAntiprismU L m) / Real.exp (canAntiprismU L ℓ) := by
    intro ℓ m hm1 hm2
    have hpow : ∀ a d : ℕ, Real.exp (canAntiprismU L (a + d)) =
        q ^ d * Real.exp (canAntiprismU L a) := by
      intro a d
      induction d with
      | zero => simp
      | succ d ih => rw [← Nat.add_assoc, hexp_succ, ih]; ring
    rcases lt_or_gt_of_ne hm1 with hlt | hgt
    · left
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hlt)
      have heq : Real.exp (canAntiprismU L ℓ) =
          q ^ (d + 1) * Real.exp (canAntiprismU L m) := by
        have h1 : ℓ = m + (d + 1) := by omega
        rw [h1, hpow]
      rw [heq, div_le_iff₀ (mul_pos (pow_pos hq_pos _) (Real.exp_pos _))]
      have hqd_ge1 : 1 ≤ q ^ d := one_le_pow₀ (by linarith)
      have h1 : q⁻¹ * (q ^ (d + 1) * Real.exp (canAntiprismU L m)) =
          q ^ d * Real.exp (canAntiprismU L m) := by
        rw [pow_succ']; field_simp [hq_pos.ne']
      rw [h1]
      nlinarith [Real.exp_pos (canAntiprismU L m)]
    · right
      have hle2 : ℓ + 2 ≤ m := by omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle2
      have heq : Real.exp (canAntiprismU L m) =
          q ^ (d + 2) * Real.exp (canAntiprismU L ℓ) := by
        have h1 : m = ℓ + (d + 2) := by omega
        rw [h1, hpow]
      rw [heq, le_div_iff₀ (Real.exp_pos _)]
      have hqd_ge1 : 1 ≤ q ^ d := one_le_pow₀ (by linarith)
      have h1 : q ^ (d + 2) = q ^ d * q ^ 2 := by ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (sq_nonneg q) hqd_ge1)
        (Real.exp_pos _).le
  exact ⟨hslab_alg, hX_ratio_gap⟩

-- tier: T2
private theorem canAntiprism_inner_on_tri {L : ℕ} (hL : 3 ≤ L) :
    ∀ (t : AntiprismTri L) (i : Fin 3),
      ⟪canAntiprismNormal L t, canAntiprismPos L (antiprismTri L hL t i)⟫ = 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, hz0_neg, hzL_pos, _⟩ :=
    canAntiprism_hyperbolic_props L hL
  obtain ⟨hslab_alg, _⟩ := canAntiprism_slab_alg hL
  have hin2 : ∀ u v : Euc 2, ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := fun u v ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hin3 : ∀ u v : Euc 3, ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := fun u v ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
  have hhex := canAntiprism_hex_props
  have hsh_ang : ∀ (m : ℕ) (j : Fin 3),
      antiprismAng m (triNext3 j) = ⟨((antiprismAng m j).1 + 2) % 6, by omega⟩ ∧
      antiprismAng m (triPrev3 j) = ⟨((antiprismAng m j).1 + 4) % 6, by omega⟩ ∧
      antiprismAng (m + 1) j = ⟨((antiprismAng m j).1 + 5) % 6, by omega⟩ ∧
      antiprismAng (m + 1) (triNext3 j) = ⟨((antiprismAng m j).1 + 1) % 6, by omega⟩ ∧
      antiprismAng (m + 1) (triPrev3 j) = ⟨((antiprismAng m j).1 + 3) % 6, by omega⟩ := by
    intro m j; have := j.2
    refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
      (dsimp [antiprismAng, triNext3, triPrev3]; omega)
  rintro (⟨ℓ, j, b⟩ | b) i
  · obtain ⟨_, _, _, hDup_pos, hDup_alt, _, _, hDdn_pos, hDdn_alt⟩ := hslab_alg ℓ.1
    cases b
    · have hexp_v : ∀ v : AntiprismVert L,
          ⟪canAntiprismNormal L (Sum.inl (ℓ, j, false)), canAntiprismPos L v⟫ =
            (canAntiprismR L ℓ.1 +
                ((canAntiprismR L ℓ.1 - canAntiprismR L (ℓ.1 + 1) / 2) /
                  (canAntiprismZ L (ℓ.1 + 1) - canAntiprismZ L ℓ.1)) *
                canAntiprismZ L ℓ.1)⁻¹ *
              (canAntiprismR L v.1.1 *
                ⟪hexVec (antiprismAng ℓ.1 j), hexVec (antiprismAng v.1.1 v.2)⟫ +
                ((canAntiprismR L ℓ.1 - canAntiprismR L (ℓ.1 + 1) / 2) /
                  (canAntiprismZ L (ℓ.1 + 1) - canAntiprismZ L ℓ.1)) *
                  canAntiprismZ L v.1.1) := fun v ↦ by
        rw [hin3, hin2]
        simp only [canAntiprismNormal, canAntiprismPos, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, vec3_val_one, vec3_val_two]
        ring
      fin_cases i
      · rw [hexp_v]; dsimp [antiprismTri]; rw [hhex.1, mul_one, inv_mul_cancel₀ hDdn_pos.ne']
      · rw [hexp_v]; dsimp [antiprismTri]
        rw [(hsh_ang ℓ.1 j).2.2.1, hhex.2.2.1]
        rw [show canAntiprismR L (ℓ.1 + 1) * (1 / 2) = canAntiprismR L (ℓ.1 + 1) / 2 by ring,
          hDdn_alt, inv_mul_cancel₀ hDdn_pos.ne']
      · rw [hexp_v]; dsimp [antiprismTri]
        rw [(hsh_ang ℓ.1 j).2.2.2.1, hhex.2.1]
        rw [show canAntiprismR L (ℓ.1 + 1) * (1 / 2) = canAntiprismR L (ℓ.1 + 1) / 2 by ring,
          hDdn_alt, inv_mul_cancel₀ hDdn_pos.ne']
    · have hexp_v : ∀ v : AntiprismVert L,
          ⟪canAntiprismNormal L (Sum.inl (ℓ, j, true)), canAntiprismPos L v⟫ =
            (canAntiprismR L (ℓ.1 + 1) +
                ((canAntiprismR L ℓ.1 / 2 - canAntiprismR L (ℓ.1 + 1)) /
                  (canAntiprismZ L (ℓ.1 + 1) - canAntiprismZ L ℓ.1)) *
                canAntiprismZ L (ℓ.1 + 1))⁻¹ *
              (canAntiprismR L v.1.1 *
                ⟪hexVec (antiprismAng (ℓ.1 + 1) (triNext3 j)),
                  hexVec (antiprismAng v.1.1 v.2)⟫ +
                ((canAntiprismR L ℓ.1 / 2 - canAntiprismR L (ℓ.1 + 1)) /
                  (canAntiprismZ L (ℓ.1 + 1) - canAntiprismZ L ℓ.1)) *
                  canAntiprismZ L v.1.1) := fun v ↦ by
        rw [hin3, hin2]
        simp only [canAntiprismNormal, canAntiprismPos, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, vec3_val_one, vec3_val_two]
        ring
      have hdot_nx :
          ⟪hexVec (antiprismAng (ℓ.1 + 1) (triNext3 j)),
            hexVec (antiprismAng ℓ.1 (triNext3 j))⟫ = 1 / 2 := by
        rw [real_inner_comm, (hsh_ang ℓ.1 (triNext3 j)).2.2.1, hhex.2.2.1]
      fin_cases i
      · rw [hexp_v]; dsimp [antiprismTri]
        rw [real_inner_comm, (hsh_ang ℓ.1 j).2.2.2.1, hhex.2.1,
          show canAntiprismR L ℓ.1 * (1 / 2) = canAntiprismR L ℓ.1 / 2 by ring,
          hDup_alt, inv_mul_cancel₀ hDup_pos.ne']
      · rw [hexp_v]; dsimp [antiprismTri]
        rw [hdot_nx,
          show canAntiprismR L ℓ.1 * (1 / 2) = canAntiprismR L ℓ.1 / 2 by ring,
          hDup_alt, inv_mul_cancel₀ hDup_pos.ne']
      · rw [hexp_v]; dsimp [antiprismTri]; rw [hhex.1, mul_one, inv_mul_cancel₀ hDup_pos.ne']
  · cases b <;> fin_cases i <;> (
      rw [hin3]
      simp only [canAntiprismNormal, canAntiprismPos, antiprismTri,
        Matrix.cons_val_zero, vec3_val_one, vec3_val_two, zero_mul, zero_add]
      first
      | exact inv_mul_cancel₀ hz0_neg.ne
      | exact inv_mul_cancel₀ hzL_pos.ne')

-- tier: T2
private theorem canAntiprism_inner_lt_off {L : ℕ} (hL : 3 ≤ L) :
    ∀ (t : AntiprismTri L) (v : AntiprismVert L),
      (∀ i : Fin 3, antiprismTri L hL t i ≠ v) →
      ⟪canAntiprismNormal L t, canAntiprismPos L v⟫ < 1 := by
  obtain ⟨hq_gt9, _, _, _, hRT_pos, hrat_RZ, _, hz_mono, hz0_neg, hzL_pos, _⟩ :=
    canAntiprism_hyperbolic_props L hL
  obtain ⟨hslab_alg, hX_ratio_gap⟩ := canAntiprism_slab_alg hL
  set q := (Real.sqrt 3 + Real.sqrt 2) ^ 2
  have hq_gt1 : 1 < q := by linarith
  have hq2_sub_top : 0 < q ^ 2 - 1 := sub_pos.mpr (one_lt_pow₀ hq_gt1 two_ne_zero)
  have hin2 : ∀ u v : Euc 2, ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := fun u v ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hin3 : ∀ u v : Euc 3, ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := fun u v ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
  have hhex := canAntiprism_hex_props
  have hsh_ang : ∀ (m : ℕ) (j : Fin 3),
      antiprismAng m (triNext3 j) = ⟨((antiprismAng m j).1 + 2) % 6, by omega⟩ ∧
      antiprismAng m (triPrev3 j) = ⟨((antiprismAng m j).1 + 4) % 6, by omega⟩ ∧
      antiprismAng (m + 1) j = ⟨((antiprismAng m j).1 + 5) % 6, by omega⟩ ∧
      antiprismAng (m + 1) (triNext3 j) = ⟨((antiprismAng m j).1 + 1) % 6, by omega⟩ ∧
      antiprismAng (m + 1) (triPrev3 j) = ⟨((antiprismAng m j).1 + 3) % 6, by omega⟩ := by
    intro m j; have := j.2
    refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩ <;>
      (dsimp [antiprismAng, triNext3, triPrev3]; omega)
  have hinner_off : ∀ (t : AntiprismTri L) (v : AntiprismVert L),
      (∀ i : Fin 3, antiprismTri L hL t i ≠ v) →
      ⟪canAntiprismNormal L t, canAntiprismPos L v⟫ < 1 := by
    rintro (⟨ℓ, j, b⟩ | b) ⟨m, j'⟩ hoff
    · obtain ⟨_, hsup_eq, hDup_eq, hDup_pos, hDup_alt, hsdn_eq, hDdn_eq, hDdn_pos, hDdn_alt⟩ :=
        hslab_alg ℓ.1
      set X := Real.exp (canAntiprismU L ℓ.1)
      have hX_pos : 0 < X := Real.exp_pos _
      have hq2_sub : 0 < q ^ 2 - 1 := hq2_sub_top
      cases b
      · -- `false`: `(ℓ, j), (ℓ+1, j), (ℓ+1, triNext3 j)`:
        have hexp_v : ⟪canAntiprismNormal L (Sum.inl (ℓ, j, false)), canAntiprismPos L (m, j')⟫ =
            (canAntiprismR L ℓ.1 +
                ((canAntiprismR L ℓ.1 - canAntiprismR L (ℓ.1 + 1) / 2) /
                  (canAntiprismZ L (ℓ.1 + 1) - canAntiprismZ L ℓ.1)) *
                canAntiprismZ L ℓ.1)⁻¹ *
              (canAntiprismR L m.1 *
                ⟪hexVec (antiprismAng ℓ.1 j), hexVec (antiprismAng m.1 j')⟫ +
                ((canAntiprismR L ℓ.1 - canAntiprismR L (ℓ.1 + 1) / 2) /
                  (canAntiprismZ L (ℓ.1 + 1) - canAntiprismZ L ℓ.1)) *
                  canAntiprismZ L m.1) := by
          rw [hin3, hin2]
          simp only [canAntiprismNormal, canAntiprismPos, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, vec3_val_one, vec3_val_two]
          ring
        rw [hexp_v, inv_mul_lt_iff₀ hDdn_pos, mul_one]
        by_cases hm0 : m.1 = ℓ.1
        · have hm_eq : m = ⟨ℓ.1, by omega⟩ := Fin.ext hm0
          have hj_ne : j' ≠ j := fun hj ↦ hoff 0 (by simp [antiprismTri, hm_eq, hj])
          have hjk : j' = triNext3 j ∨ j' = triPrev3 j := by
            fin_cases j <;> fin_cases j' <;>
              first | exact (hj_ne rfl).elim | exact Or.inl rfl | exact Or.inr rfl
          have hc_lt : ⟪hexVec (antiprismAng ℓ.1 j), hexVec (antiprismAng m.1 j')⟫ < 1 := by
            rw [hm0]
            rcases hjk with rfl | rfl
            · rw [(hsh_ang ℓ.1 j).1, hhex.2.2.2.1]; norm_num
            · rw [(hsh_ang ℓ.1 j).2.1, hhex.2.2.2.2.1]; norm_num
          rw [hm0] at hc_lt ⊢
          have hmul_lt := mul_lt_of_lt_one_right (hRT_pos ℓ.1).1 hc_lt
          linarith
        · by_cases hm1 : m.1 = ℓ.1 + 1
          · have hm_eq : m = ⟨ℓ.1 + 1, by omega⟩ := Fin.ext hm1
            have hj1 : j' ≠ j := fun hj ↦ hoff 1 (by simp [antiprismTri, hm_eq, hj])
            have hj2 : j' ≠ triNext3 j := fun hj ↦ hoff 2 (by simp [antiprismTri, hm_eq, hj])
            have hj_prev : j' = triPrev3 j := by
              fin_cases j <;> fin_cases j' <;>
                first | exact (hj1 rfl).elim | exact (hj2 rfl).elim | rfl
            rw [hm1, hj_prev, (hsh_ang ℓ.1 j).2.2.2.2, hhex.2.2.2.2.2.1, ← hDdn_alt]
            linarith [(hRT_pos (ℓ.1 + 1)).1]
          · -- `m.1 ∉ {ℓ.1, ℓ.1 + 1}`: apply `v7_spheroid_dn_gap_pos`:
            set Y := Real.exp (canAntiprismU L m.1)
            have hY_pos : 0 < Y := Real.exp_pos _
            set k := Y / X
            have hk_pos : 0 < k := div_pos hY_pos hX_pos
            have hY_eq : Y = k * X := by dsimp [k]; field_simp [hX_pos.ne']
            have hgap := v7_spheroid_dn_gap_pos hq_gt9 hk_pos (hX_ratio_gap ℓ.1 m.1 hm0 hm1)
            have hcs := hhex.2.2.2.2.2.2.2.1 (antiprismAng ℓ.1 j) (antiprismAng m.1 j')
            have hr_le : canAntiprismR L m.1 *
                ⟪hexVec (antiprismAng ℓ.1 j), hexVec (antiprismAng m.1 j')⟫ ≤
                canAntiprismR L m.1 := mul_le_of_le_one_right (hRT_pos m.1).1.le hcs
            suffices hstr :
                canAntiprismR L m.1 +
                  ((canAntiprismR L ℓ.1 - canAntiprismR L (ℓ.1 + 1) / 2) /
                    (canAntiprismZ L (ℓ.1 + 1) - canAntiprismZ L ℓ.1)) *
                    canAntiprismZ L m.1 <
                canAntiprismR L ℓ.1 +
                  ((canAntiprismR L ℓ.1 - canAntiprismR L (ℓ.1 + 1) / 2) /
                    (canAntiprismZ L (ℓ.1 + 1) - canAntiprismZ L ℓ.1)) *
                    canAntiprismZ L ℓ.1 by linarith
            rw [hDdn_eq, hsdn_eq, (hrat_RZ m.1).1, (hrat_RZ m.1).2]
            change 4 * Y / (Y ^ 2 + 1) +
                ((2 * q ^ 2 - q) * X ^ 2 + (2 - q)) / ((q ^ 2 - 1) * X) *
                  ((Y ^ 2 - 1) / (Y ^ 2 + 1)) <
              (q * (2 * q - 1) * X ^ 2 + (q - 2)) / ((q ^ 2 - 1) * X)
            rw [hY_eq]
            have hdiff_id :
                (q * (2 * q - 1) * X ^ 2 + (q - 2)) / ((q ^ 2 - 1) * X) -
                  (4 * (k * X) / ((k * X) ^ 2 + 1) +
                    ((2 * q ^ 2 - q) * X ^ 2 + (2 - q)) / ((q ^ 2 - 1) * X) *
                      (((k * X) ^ 2 - 1) / ((k * X) ^ 2 + 1))) =
                (2 * X ^ 2 * ((k - 1) * (k * q - 2 * k - 2 * q ^ 2 + q))) /
                  ((q ^ 2 - 1) * X * ((k * X) ^ 2 + 1)) := by
              field_simp [hX_pos.ne', hq2_sub.ne', (by positivity : (k * X) ^ 2 + 1 ≠ 0)]
              ring
            have hpos_rhs : 0 < (2 * X ^ 2 * ((k - 1) * (k * q - 2 * k - 2 * q ^ 2 + q))) /
                ((q ^ 2 - 1) * X * ((k * X) ^ 2 + 1)) := by positivity
            linarith
      · -- `true`: `(ℓ, j), (ℓ, triNext3 j), (ℓ+1, triNext3 j)`:
        have hexp_v : ⟪canAntiprismNormal L (Sum.inl (ℓ, j, true)), canAntiprismPos L (m, j')⟫ =
            (canAntiprismR L (ℓ.1 + 1) +
                ((canAntiprismR L ℓ.1 / 2 - canAntiprismR L (ℓ.1 + 1)) /
                  (canAntiprismZ L (ℓ.1 + 1) - canAntiprismZ L ℓ.1)) *
                canAntiprismZ L (ℓ.1 + 1))⁻¹ *
              (canAntiprismR L m.1 *
                ⟪hexVec (antiprismAng (ℓ.1 + 1) (triNext3 j)), hexVec (antiprismAng m.1 j')⟫ +
                ((canAntiprismR L ℓ.1 / 2 - canAntiprismR L (ℓ.1 + 1)) /
                  (canAntiprismZ L (ℓ.1 + 1) - canAntiprismZ L ℓ.1)) *
                  canAntiprismZ L m.1) := by
          rw [hin3, hin2]
          simp only [canAntiprismNormal, canAntiprismPos, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, vec3_val_one, vec3_val_two]
          ring
        rw [hexp_v, inv_mul_lt_iff₀ hDup_pos, mul_one]
        by_cases hm0 : m.1 = ℓ.1
        · have hm_eq : m = ⟨ℓ.1, by omega⟩ := Fin.ext hm0
          have hj1 : j' ≠ j := fun hj ↦ hoff 0 (by simp [antiprismTri, hm_eq, hj])
          have hj2 : j' ≠ triNext3 j := fun hj ↦ hoff 1 (by simp [antiprismTri, hm_eq, hj])
          have hj_prev : j' = triPrev3 j := by
            fin_cases j <;> fin_cases j' <;>
              first | exact (hj1 rfl).elim | exact (hj2 rfl).elim | rfl
          have hrel_pr : antiprismAng ℓ.1 (triPrev3 j) =
              ⟨((antiprismAng (ℓ.1 + 1) (triNext3 j)).1 + 3) % 6, by omega⟩ := by
            have := j.2; refine Fin.ext ?_; dsimp [antiprismAng, triNext3, triPrev3]; omega
          rw [hm0, hj_prev, hrel_pr, hhex.2.2.2.2.2.1, ← hDup_alt]
          linarith [(hRT_pos ℓ.1).1]
        · by_cases hm1 : m.1 = ℓ.1 + 1
          · have hm_eq : m = ⟨ℓ.1 + 1, by omega⟩ := Fin.ext hm1
            have hj_ne : j' ≠ triNext3 j := fun hj ↦ hoff 2 (by simp [antiprismTri, hm_eq, hj])
            have hjk : j' = j ∨ j' = triPrev3 j := by
              fin_cases j <;> fin_cases j' <;>
                first | exact (hj_ne rfl).elim | exact Or.inl rfl | exact Or.inr rfl
            have hc_lt : ⟪hexVec (antiprismAng (ℓ.1 + 1) (triNext3 j)),
                hexVec (antiprismAng m.1 j')⟫ < 1 := by
              rw [hm1]
              rcases hjk with hj_eq | hj_eq
              · rw [hj_eq]
                have hr1 : antiprismAng (ℓ.1 + 1) j =
                    ⟨((antiprismAng (ℓ.1 + 1) (triNext3 j)).1 + 4) % 6, by omega⟩ := by
                  have := j.2; refine Fin.ext ?_; dsimp [antiprismAng, triNext3]; omega
                rw [hr1, hhex.2.2.2.2.1]; norm_num
              · rw [hj_eq]
                have hr2 : antiprismAng (ℓ.1 + 1) (triPrev3 j) =
                    ⟨((antiprismAng (ℓ.1 + 1) (triNext3 j)).1 + 2) % 6, by omega⟩ := by
                  have := j.2; refine Fin.ext ?_; dsimp [antiprismAng, triNext3, triPrev3]; omega
                rw [hr2, hhex.2.2.2.1]; norm_num
            rw [hm1] at hc_lt ⊢
            have hmul_lt := mul_lt_of_lt_one_right (hRT_pos (ℓ.1 + 1)).1 hc_lt
            linarith
          · -- `m.1 ∉ {ℓ.1, ℓ.1 + 1}`: apply `v7_spheroid_up_gap_pos`:
            set Y := Real.exp (canAntiprismU L m.1)
            have hY_pos : 0 < Y := Real.exp_pos _
            set k := Y / X
            have hk_pos : 0 < k := div_pos hY_pos hX_pos
            have hY_eq : Y = k * X := by dsimp [k]; field_simp [hX_pos.ne']
            have hgap := v7_spheroid_up_gap_pos hq_gt9 hk_pos (hX_ratio_gap ℓ.1 m.1 hm0 hm1)
            have hcs := hhex.2.2.2.2.2.2.2.1
              (antiprismAng (ℓ.1 + 1) (triNext3 j)) (antiprismAng m.1 j')
            have hr_le : canAntiprismR L m.1 *
                ⟪hexVec (antiprismAng (ℓ.1 + 1) (triNext3 j)), hexVec (antiprismAng m.1 j')⟫ ≤
                canAntiprismR L m.1 := mul_le_of_le_one_right (hRT_pos m.1).1.le hcs
            suffices hstr :
                canAntiprismR L m.1 +
                  ((canAntiprismR L ℓ.1 / 2 - canAntiprismR L (ℓ.1 + 1)) /
                    (canAntiprismZ L (ℓ.1 + 1) - canAntiprismZ L ℓ.1)) *
                    canAntiprismZ L m.1 <
                canAntiprismR L (ℓ.1 + 1) +
                  ((canAntiprismR L ℓ.1 / 2 - canAntiprismR L (ℓ.1 + 1)) /
                    (canAntiprismZ L (ℓ.1 + 1) - canAntiprismZ L ℓ.1)) *
                    canAntiprismZ L (ℓ.1 + 1) by linarith
            rw [hDup_eq, hsup_eq, (hrat_RZ m.1).1, (hrat_RZ m.1).2]
            change 4 * Y / (Y ^ 2 + 1) +
                ((q ^ 2 - 2 * q) * X ^ 2 + (1 - 2 * q)) / ((q ^ 2 - 1) * X) *
                  ((Y ^ 2 - 1) / (Y ^ 2 + 1)) <
              (q * (q - 2) * X ^ 2 + (2 * q - 1)) / ((q ^ 2 - 1) * X)
            rw [hY_eq]
            have hdiff_id :
                (q * (q - 2) * X ^ 2 + (2 * q - 1)) / ((q ^ 2 - 1) * X) -
                  (4 * (k * X) / ((k * X) ^ 2 + 1) +
                    ((q ^ 2 - 2 * q) * X ^ 2 + (1 - 2 * q)) / ((q ^ 2 - 1) * X) *
                      (((k * X) ^ 2 - 1) / ((k * X) ^ 2 + 1))) =
                (2 * X ^ 2 * ((k - q) * (2 * q * k - k - q + 2))) /
                  ((q ^ 2 - 1) * X * ((k * X) ^ 2 + 1)) := by
              field_simp [hX_pos.ne', hq2_sub.ne', (by positivity : (k * X) ^ 2 + 1 ≠ 0)]
              ring
            have hpos_rhs : 0 < (2 * X ^ 2 * ((k - q) * (2 * q * k - k - q + 2))) /
                ((q ^ 2 - 1) * X * ((k * X) ^ 2 + 1)) := by positivity
            linarith
    · -- End caps `Sum.inr b`:
      cases b
      · have hm_pos : 0 < m.1 := by
          by_contra hm0
          rcases fin3_cases j' with rfl | rfl | rfl
          · exact hoff 0 (Prod.ext (Fin.ext (by dsimp [antiprismTri]; omega)) rfl)
          · exact hoff 1 (Prod.ext (Fin.ext (by dsimp [antiprismTri]; omega)) rfl)
          · exact hoff 2 (Prod.ext (Fin.ext (by dsimp [antiprismTri]; omega)) rfl)
        have hgt : canAntiprismZ L 0 < canAntiprismZ L m.1 := hz_mono hm_pos
        rw [hin3]
        simp only [canAntiprismNormal, canAntiprismPos, Matrix.cons_val_zero,
          vec3_val_one, vec3_val_two, zero_mul, zero_add]
        rw [← div_eq_inv_mul, div_lt_one_of_neg hz0_neg]
        exact hgt
      · have hm_lt : m.1 < L - 1 := by
          by_contra hmL
          have hm2 := m.2
          rcases fin3_cases j' with rfl | rfl | rfl
          · exact hoff 0 (Prod.ext (Fin.ext (by dsimp [antiprismTri]; omega)) rfl)
          · exact hoff 1 (Prod.ext (Fin.ext (by dsimp [antiprismTri]; omega)) rfl)
          · exact hoff 2 (Prod.ext (Fin.ext (by dsimp [antiprismTri]; omega)) rfl)
        have hlt : canAntiprismZ L m.1 < canAntiprismZ L (L - 1) := hz_mono hm_lt
        rw [hin3]
        simp only [canAntiprismNormal, canAntiprismPos, Matrix.cons_val_zero,
          vec3_val_one, vec3_val_two, zero_mul, zero_add]
        rw [← div_eq_inv_mul, div_lt_one hzL_pos]
        exact hlt
  exact hinner_off

-- tier: T2
theorem canAntiprism_support_fields {L : ℕ} (hL : 3 ≤ L) :
    Function.Injective (canAntiprismPos L) ∧
    (0 : Euc 3) ∈ convexHull ℝ (Set.range (canAntiprismPos L)) ∧
    (∀ (t : AntiprismTri L) (i : Fin 3),
      ⟪canAntiprismNormal L t, canAntiprismPos L (antiprismTri L hL t i)⟫ = 1) ∧
    (∀ (t : AntiprismTri L) (v : AntiprismVert L),
      (∀ i : Fin 3, antiprismTri L hL t i ≠ v) →
      ⟪canAntiprismNormal L t, canAntiprismPos L v⟫ < 1) ∧
    (∀ t : AntiprismTri L,
      eucCross3
        (canAntiprismPos L (antiprismTri L hL t 1) -
          canAntiprismPos L (antiprismTri L hL t 0))
        (canAntiprismPos L (antiprismTri L hL t 2) -
          canAntiprismPos L (antiprismTri L hL t 0)) ≠ 0) ∧
    (∀ x : Euc 3,
      (∀ t : AntiprismTri L, ⟪canAntiprismNormal L t, x⟫ ≤ 1) →
      x ∈ convexHull ℝ (Set.range (canAntiprismPos L))) := by
  obtain ⟨_, _, _, _, hRT_pos, hrat_RZ, hexp_succ, hz_mono, hz0_neg, hzL_pos, _⟩ :=
    canAntiprism_hyperbolic_props L hL
  obtain ⟨hpos_inj, hzero_conv⟩ := canAntiprism_pos_inj_and_zero_conv hL
  have hinner_on := canAntiprism_inner_on_tri hL
  have hinner_off := canAntiprism_inner_lt_off hL
  have hin2 : ∀ u v : Euc 2, ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := fun u v ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hin3 : ∀ u v : Euc 3, ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := fun u v ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
  have hhex := canAntiprism_hex_props
  have hsh_ang : ∀ (m : ℕ) (j : Fin 3),
      antiprismAng m (triNext3 j) = ⟨((antiprismAng m j).1 + 2) % 6, by omega⟩ ∧
      antiprismAng m (triPrev3 j) = ⟨((antiprismAng m j).1 + 4) % 6, by omega⟩ := by
    intro m j; have := j.2
    refine ⟨Fin.ext ?_, Fin.ext ?_⟩ <;> (dsimp [antiprismAng, triNext3, triPrev3]; omega)
  have hslab_alg : ∀ ℓ : ℕ,
      0 < canAntiprismZ L (ℓ + 1) - canAntiprismZ L ℓ ∧
      0 < canAntiprismR L (ℓ + 1) +
        ((canAntiprismR L ℓ / 2 - canAntiprismR L (ℓ + 1)) /
          (canAntiprismZ L (ℓ + 1) - canAntiprismZ L ℓ)) * canAntiprismZ L (ℓ + 1) ∧
      0 < canAntiprismR L ℓ +
        ((canAntiprismR L ℓ - canAntiprismR L (ℓ + 1) / 2) /
          (canAntiprismZ L (ℓ + 1) - canAntiprismZ L ℓ)) * canAntiprismZ L ℓ := by
    intro ℓ
    have hdz_pos : 0 < canAntiprismZ L (ℓ + 1) - canAntiprismZ L ℓ :=
      sub_pos.mpr (hz_mono (Nat.lt_succ_self ℓ))
    have hd_dn : 0 < canAntiprismR L ℓ +
        ((canAntiprismR L ℓ - canAntiprismR L (ℓ + 1) / 2) /
          (canAntiprismZ L (ℓ + 1) - canAntiprismZ L ℓ)) * canAntiprismZ L ℓ := by
      have hid : canAntiprismR L ℓ +
          ((canAntiprismR L ℓ - canAntiprismR L (ℓ + 1) / 2) /
            (canAntiprismZ L (ℓ + 1) - canAntiprismZ L ℓ)) * canAntiprismZ L ℓ =
          (canAntiprismR L ℓ * canAntiprismZ L (ℓ + 1) -
            (canAntiprismR L (ℓ + 1) / 2) * canAntiprismZ L ℓ) /
          (canAntiprismZ L (ℓ + 1) - canAntiprismZ L ℓ) := by
        field_simp [hdz_pos.ne']; ring
      obtain ⟨hq_gt9, _, _, _, _, _, _, _, _, _, _⟩ := canAntiprism_hyperbolic_props L hL
      set q := (Real.sqrt 3 + Real.sqrt 2) ^ 2
      set X := Real.exp (canAntiprismU L ℓ)
      have hX_pos : 0 < X := Real.exp_pos _
      have hr0 := (hrat_RZ ℓ).1
      have hz0 := (hrat_RZ ℓ).2
      have hr1 : canAntiprismR L (ℓ + 1) = 4 * (q * X) / ((q * X) ^ 2 + 1) := by
        rw [(hrat_RZ (ℓ + 1)).1, hexp_succ ℓ]
      have hz1 : canAntiprismZ L (ℓ + 1) = ((q * X) ^ 2 - 1) / ((q * X) ^ 2 + 1) := by
        rw [(hrat_RZ (ℓ + 1)).2, hexp_succ ℓ]
      have hnum : canAntiprismR L ℓ * canAntiprismZ L (ℓ + 1) -
            (canAntiprismR L (ℓ + 1) / 2) * canAntiprismZ L ℓ =
          2 * X * (q * (2 * q - 1) * X ^ 2 + (q - 2)) /
            ((X ^ 2 + 1) * ((q * X) ^ 2 + 1)) := by
        rw [hr0, hr1, hz0, hz1]
        field_simp [(by positivity : X ^ 2 + 1 ≠ 0), (by positivity : (q * X) ^ 2 + 1 ≠ 0)]; ring
      rw [hid, hnum]
      have hnum_pos : 0 < 2 * X * (q * (2 * q - 1) * X ^ 2 + (q - 2)) :=
        mul_pos (mul_pos two_pos hX_pos) (by nlinarith [sq_pos_of_pos hX_pos])
      exact div_pos (div_pos hnum_pos (by positivity)) hdz_pos
    have hd_up : 0 < canAntiprismR L (ℓ + 1) +
        ((canAntiprismR L ℓ / 2 - canAntiprismR L (ℓ + 1)) /
          (canAntiprismZ L (ℓ + 1) - canAntiprismZ L ℓ)) * canAntiprismZ L (ℓ + 1) := by
      have hid : canAntiprismR L (ℓ + 1) +
          ((canAntiprismR L ℓ / 2 - canAntiprismR L (ℓ + 1)) /
            (canAntiprismZ L (ℓ + 1) - canAntiprismZ L ℓ)) * canAntiprismZ L (ℓ + 1) =
          ((canAntiprismR L ℓ / 2) * canAntiprismZ L (ℓ + 1) -
            canAntiprismR L (ℓ + 1) * canAntiprismZ L ℓ) /
          (canAntiprismZ L (ℓ + 1) - canAntiprismZ L ℓ) := by
        field_simp [hdz_pos.ne']; ring
      obtain ⟨hq_gt9, _, _, _, _, _, _, _, _, _, _⟩ := canAntiprism_hyperbolic_props L hL
      set q := (Real.sqrt 3 + Real.sqrt 2) ^ 2
      set X := Real.exp (canAntiprismU L ℓ)
      have hX_pos : 0 < X := Real.exp_pos _
      have hr0 := (hrat_RZ ℓ).1
      have hz0 := (hrat_RZ ℓ).2
      have hr1 : canAntiprismR L (ℓ + 1) = 4 * (q * X) / ((q * X) ^ 2 + 1) := by
        rw [(hrat_RZ (ℓ + 1)).1, hexp_succ ℓ]
      have hz1 : canAntiprismZ L (ℓ + 1) = ((q * X) ^ 2 - 1) / ((q * X) ^ 2 + 1) := by
        rw [(hrat_RZ (ℓ + 1)).2, hexp_succ ℓ]
      have hnum : (canAntiprismR L ℓ / 2) * canAntiprismZ L (ℓ + 1) -
            canAntiprismR L (ℓ + 1) * canAntiprismZ L ℓ =
          2 * X * (q * (q - 2) * X ^ 2 + (2 * q - 1)) /
            ((X ^ 2 + 1) * ((q * X) ^ 2 + 1)) := by
        rw [hr0, hr1, hz0, hz1]
        field_simp [(by positivity : X ^ 2 + 1 ≠ 0), (by positivity : (q * X) ^ 2 + 1 ≠ 0)]; ring
      rw [hid, hnum]
      have hnum_pos : 0 < 2 * X * (q * (q - 2) * X ^ 2 + (2 * q - 1)) :=
        mul_pos (mul_pos two_pos hX_pos) (by nlinarith [sq_pos_of_pos hX_pos])
      exact div_pos (div_pos hnum_pos (by positivity)) hdz_pos
    exact ⟨hdz_pos, hd_up, hd_dn⟩
  -- 5. `cross_ne_zero`:
  have hcross_ne : ∀ t : AntiprismTri L,
      eucCross3
        (canAntiprismPos L (antiprismTri L hL t 1) -
          canAntiprismPos L (antiprismTri L hL t 0))
        (canAntiprismPos L (antiprismTri L hL t 2) -
          canAntiprismPos L (antiprismTri L hL t 0)) ≠ 0 := by
    rintro (⟨ℓ, j, b⟩ | b) hc0
    · have hdz_ne : canAntiprismZ L (ℓ.1 + 1) - canAntiprismZ L ℓ.1 ≠ 0 :=
        (hslab_alg ℓ.1).1.ne'
      have hc0' : (eucCross3
          (canAntiprismPos L (antiprismTri L hL (Sum.inl (ℓ, j, b)) 1) -
            canAntiprismPos L (antiprismTri L hL (Sum.inl (ℓ, j, b)) 0))
          (canAntiprismPos L (antiprismTri L hL (Sum.inl (ℓ, j, b)) 2) -
            canAntiprismPos L (antiprismTri L hL (Sum.inl (ℓ, j, b)) 0))) 0 ^ 2 +
        (eucCross3
          (canAntiprismPos L (antiprismTri L hL (Sum.inl (ℓ, j, b)) 1) -
            canAntiprismPos L (antiprismTri L hL (Sum.inl (ℓ, j, b)) 0))
          (canAntiprismPos L (antiprismTri L hL (Sum.inl (ℓ, j, b)) 2) -
            canAntiprismPos L (antiprismTri L hL (Sum.inl (ℓ, j, b)) 0))) 1 ^ 2 = 0 := by
        rw [hc0]; simp
      cases b
      · -- `false`: `d21 := pos(2) - pos(1)` has `z`-coord `0`, `d10` has `z`-coord `dz`:
        set d10 := canAntiprismPos L (antiprismTri L hL (Sum.inl (ℓ, j, false)) 1) -
          canAntiprismPos L (antiprismTri L hL (Sum.inl (ℓ, j, false)) 0)
        set d21 := canAntiprismPos L (antiprismTri L hL (Sum.inl (ℓ, j, false)) 2) -
          canAntiprismPos L (antiprismTri L hL (Sum.inl (ℓ, j, false)) 1)
        have hd20 : canAntiprismPos L (antiprismTri L hL (Sum.inl (ℓ, j, false)) 2) -
            canAntiprismPos L (antiprismTri L hL (Sum.inl (ℓ, j, false)) 0) = d10 + d21 := by
          dsimp [d10, d21]; abel
        rw [hd20] at hc0'
        have hd21_2 : d21 2 = 0 := by simp [d21, antiprismTri, canAntiprismPos]
        have hd10_2 : d10 2 = canAntiprismZ L (ℓ.1 + 1) - canAntiprismZ L ℓ.1 := by
          simp [d10, antiprismTri, canAntiprismPos]
        have hcross_sq : (eucCross3 d10 (d10 + d21)) 0 ^ 2 +
            (eucCross3 d10 (d10 + d21)) 1 ^ 2 =
            (d21 0 ^ 2 + d21 1 ^ 2) * (d10 2) ^ 2 := by
          simp only [eucCross3, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            hd21_2, add_zero]
          ring
        rw [hcross_sq, hd10_2] at hc0'
        have hd21_pos : d21 0 ^ 2 + d21 1 ^ 2 = 3 * canAntiprismR L (ℓ.1 + 1) ^ 2 := by
          have hn3 := hhex.2.2.2.2.2.2.2.2.1 (antiprismAng (ℓ.1 + 1) j)
          rw [← (hsh_ang (ℓ.1 + 1) j).1] at hn3
          dsimp only [d21, antiprismTri, canAntiprismPos]
          simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            vec3_val_two] at hn3 ⊢
          linear_combination canAntiprismR L (ℓ.1 + 1) ^ 2 * hn3
        rw [hd21_pos] at hc0'
        have hpos : 0 < 3 * canAntiprismR L (ℓ.1 + 1) ^ 2 *
            (canAntiprismZ L (ℓ.1 + 1) - canAntiprismZ L ℓ.1) ^ 2 :=
          mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (hRT_pos _).1)) (sq_pos_of_ne_zero hdz_ne)
        linarith
      · -- `true`: `d10` has `z`-coord `0`, `d20` has `z`-coord `dz`:
        set d10 := canAntiprismPos L (antiprismTri L hL (Sum.inl (ℓ, j, true)) 1) -
          canAntiprismPos L (antiprismTri L hL (Sum.inl (ℓ, j, true)) 0)
        set d20 := canAntiprismPos L (antiprismTri L hL (Sum.inl (ℓ, j, true)) 2) -
          canAntiprismPos L (antiprismTri L hL (Sum.inl (ℓ, j, true)) 0)
        have hd10_2 : d10 2 = 0 := by simp [d10, antiprismTri, canAntiprismPos]
        have hd20_2 : d20 2 = canAntiprismZ L (ℓ.1 + 1) - canAntiprismZ L ℓ.1 := by
          simp [d20, antiprismTri, canAntiprismPos]
        have hcross_sq : (eucCross3 d10 d20) 0 ^ 2 + (eucCross3 d10 d20) 1 ^ 2 =
            (d10 0 ^ 2 + d10 1 ^ 2) * (d20 2) ^ 2 := by
          simp only [eucCross3, Matrix.cons_val_zero, Matrix.cons_val_one,
            hd10_2, zero_mul, sub_zero, zero_sub]
          ring
        rw [hcross_sq, hd20_2] at hc0'
        have hd10_pos : d10 0 ^ 2 + d10 1 ^ 2 = 3 * canAntiprismR L ℓ.1 ^ 2 := by
          have hn3 := hhex.2.2.2.2.2.2.2.2.1 (antiprismAng ℓ.1 j)
          rw [← (hsh_ang ℓ.1 j).1] at hn3
          dsimp only [d10, antiprismTri, canAntiprismPos]
          simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hn3 ⊢
          linear_combination canAntiprismR L ℓ.1 ^ 2 * hn3
        rw [hd10_pos] at hc0'
        have hpos : 0 < 3 * canAntiprismR L ℓ.1 ^ 2 *
            (canAntiprismZ L (ℓ.1 + 1) - canAntiprismZ L ℓ.1) ^ 2 :=
          mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (hRT_pos _).1)) (sq_pos_of_ne_zero hdz_ne)
        linarith
    · -- End caps:
      have hc2 := congrArg (fun w : Euc 3 ↦ w 2) hc0
      cases b
      · have hd := hhex.2.2.2.2.2.2.2.2.2.1 (antiprismAng 0 0)
        rw [← (hsh_ang 0 0).1, ← (hsh_ang 0 0).2,
          show triNext3 0 = 1 by decide, show triPrev3 0 = 2 by decide] at hd
        simp only [eucCross3, antiprismTri, canAntiprismPos, PiLp.sub_apply, PiLp.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, vec3_val_two] at hd hc2
        have hfac : canAntiprismR L 0 ^ 2 *
            ((hexVec (antiprismAng 0 1) 0 - hexVec (antiprismAng 0 0) 0) *
                (hexVec (antiprismAng 0 2) 1 - hexVec (antiprismAng 0 0) 1) -
              (hexVec (antiprismAng 0 1) 1 - hexVec (antiprismAng 0 0) 1) *
                (hexVec (antiprismAng 0 2) 0 - hexVec (antiprismAng 0 0) 0)) = 0 := by
          linear_combination hc2
        exact hd ((mul_eq_zero.mp hfac).resolve_left (sq_pos_of_pos (hRT_pos 0).1).ne')
      · have hd := hhex.2.2.2.2.2.2.2.2.2.1 (antiprismAng (L - 1) 0)
        rw [← (hsh_ang (L - 1) 0).1, ← (hsh_ang (L - 1) 0).2,
          show triNext3 0 = 1 by decide, show triPrev3 0 = 2 by decide] at hd
        simp only [eucCross3, antiprismTri, canAntiprismPos, PiLp.sub_apply, PiLp.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, vec3_val_two] at hd hc2
        have hfac : canAntiprismR L (L - 1) ^ 2 *
            ((hexVec (antiprismAng (L - 1) 1) 0 - hexVec (antiprismAng (L - 1) 0) 0) *
                (hexVec (antiprismAng (L - 1) 2) 1 - hexVec (antiprismAng (L - 1) 0) 1) -
              (hexVec (antiprismAng (L - 1) 1) 1 - hexVec (antiprismAng (L - 1) 0) 1) *
                (hexVec (antiprismAng (L - 1) 2) 0 - hexVec (antiprismAng (L - 1) 0) 0)) = 0 := by
          linear_combination hc2
        exact hd ((mul_eq_zero.mp hfac).resolve_left (sq_pos_of_pos (hRT_pos (L - 1)).1).ne')
  -- 6. `halfspace_subset_conv` via `antiprism_slab_six_mem_conv`:
  have hhalf_conv : ∀ x : Euc 3,
      (∀ t : AntiprismTri L, ⟪canAntiprismNormal L t, x⟫ ≤ 1) →
      x ∈ convexHull ℝ (Set.range (canAntiprismPos L)) := by
    intro x hx
    -- From end-cap inequalities, `canAntiprismZ L 0 ≤ x 2 ≤ canAntiprismZ L (L - 1)`:
    have hx2_lo : canAntiprismZ L 0 ≤ x 2 := by
      have h := hx (Sum.inr false)
      rw [hin3] at h
      simp only [canAntiprismNormal, Matrix.cons_val_zero, vec3_val_one, vec3_val_two,
        zero_mul, zero_add] at h
      rw [← div_eq_inv_mul] at h
      exact (div_le_one_of_neg hz0_neg).mp h
    have hx2_hi : x 2 ≤ canAntiprismZ L (L - 1) := by
      have h := hx (Sum.inr true)
      rw [hin3] at h
      simp only [canAntiprismNormal, Matrix.cons_val_zero, vec3_val_one, vec3_val_two,
        zero_mul, zero_add] at h
      rw [← div_eq_inv_mul] at h
      exact (div_le_one hzL_pos).mp h
    -- Find slab `ℓ : Fin (L - 1)` with `canAntiprismZ L ℓ.1 ≤ x 2 ≤ canAntiprismZ L (ℓ.1 + 1)`:
    have hex_slab : ∃ ℓ : Fin (L - 1),
        canAntiprismZ L ℓ.1 ≤ x 2 ∧ x 2 ≤ canAntiprismZ L (ℓ.1 + 1) := by
      have hrec : ∀ k : ℕ, (hk : 1 ≤ k) → k < L → x 2 ≤ canAntiprismZ L k →
          ∃ m < k, canAntiprismZ L m ≤ x 2 ∧ x 2 ≤ canAntiprismZ L (m + 1) := by
        intro k
        induction k with
        | zero => intro hk; omega
        | succ k ih =>
          intro hk hkL hle_k1
          by_cases hge_k : canAntiprismZ L k ≤ x 2
          · exact ⟨k, Nat.lt_succ_self k, hge_k, hle_k1⟩
          · push Not at hge_k
            have hk_ge1 : 1 ≤ k := by
              by_contra hk0
              have hk_eq0 : k = 0 := by omega
              rw [hk_eq0] at hge_k
              linarith
            obtain ⟨m, hmk, hm_lo, hm_hi⟩ := ih hk_ge1 (by omega) hge_k.le
            exact ⟨m, Nat.lt_succ_of_lt hmk, hm_lo, hm_hi⟩
      obtain ⟨m, hm_lt, hm_lo, hm_hi⟩ := hrec (L - 1) (by omega) (by omega) hx2_hi
      exact ⟨⟨m, hm_lt⟩, hm_lo, hm_hi⟩
    obtain ⟨ℓ, hℓ_lo, hℓ_hi⟩ := hex_slab
    obtain ⟨hdz_pos, hDup_pos, hDdn_pos⟩ := hslab_alg ℓ.1
    set dz := canAntiprismZ L (ℓ.1 + 1) - canAntiprismZ L ℓ.1
    set lam := (x 2 - canAntiprismZ L ℓ.1) / dz
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hℓ_lo) hdz_pos.le
    have hlam1 : lam ≤ 1 := (div_le_one hdz_pos).mpr (by dsimp [dz]; linarith)
    have hx2_eq : x 2 = (1 - lam) * canAntiprismZ L ℓ.1 + lam * canAntiprismZ L (ℓ.1 + 1) := by
      have hmul : lam * dz = x 2 - canAntiprismZ L ℓ.1 := div_mul_cancel₀ _ hdz_pos.ne'
      have hexp : (1 - lam) * canAntiprismZ L ℓ.1 + lam * canAntiprismZ L (ℓ.1 + 1) =
          canAntiprismZ L ℓ.1 + lam * dz := by dsimp only [dz]; ring
      linarith
    let x2d : Euc 2 := WithLp.toLp 2 ![x 0, x 1]
    let L_xy : Euc 2 →ₗ[ℝ] Euc 3 :=
      { toFun := fun u ↦ WithLp.toLp 2 ![u 0, u 1, 0]
        map_add' := fun u v ↦ by ext r; fin_cases r <;> simp
        map_smul' := fun c u ↦ by ext r; fin_cases r <;> simp }
    have h_dn : ∀ j : Fin 3,
        ⟪hexVec (antiprismAng ℓ.1 j), x2d⟫ ≤
          (1 - lam) * canAntiprismR L ℓ.1 + (lam / 2) * canAntiprismR L (ℓ.1 + 1) := by
      intro j
      have h := hx (Sum.inl (ℓ, j, false))
      set s_dn := (canAntiprismR L ℓ.1 - canAntiprismR L (ℓ.1 + 1) / 2) / dz
      set D_dn := canAntiprismR L ℓ.1 + s_dn * canAntiprismZ L ℓ.1
      have hexp_h : ⟪canAntiprismNormal L (Sum.inl (ℓ, j, false)), x⟫ =
          D_dn⁻¹ * (⟪hexVec (antiprismAng ℓ.1 j), x2d⟫ + s_dn * x 2) := by
        rw [hin3, hin2]
        dsimp only [canAntiprismNormal, D_dn, s_dn, dz, x2d]
        simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          vec3_val_two]
        ring
      rw [hexp_h] at h
      have hm := mul_le_mul_of_nonneg_left h hDdn_pos.le
      rw [mul_inv_cancel_left₀ hDdn_pos.ne', mul_one, hx2_eq] at hm
      have hz_lin : (1 - lam) * canAntiprismZ L ℓ.1 + lam * canAntiprismZ L (ℓ.1 + 1) =
          canAntiprismZ L ℓ.1 + lam * dz := by dsimp [dz]; ring
      have hslope : s_dn * dz = canAntiprismR L ℓ.1 - canAntiprismR L (ℓ.1 + 1) / 2 :=
        div_mul_cancel₀ _ hdz_pos.ne'
      rw [hz_lin, mul_add, ← mul_assoc, mul_comm s_dn lam, mul_assoc, hslope] at hm
      dsimp [D_dn] at hm
      linarith
    have h_up : ∀ j : Fin 3,
        -⟪hexVec (antiprismAng ℓ.1 j), x2d⟫ ≤
          ((1 - lam) / 2) * canAntiprismR L ℓ.1 + lam * canAntiprismR L (ℓ.1 + 1) := by
      intro j
      -- Use `j₁ := triNext3 j`, so `antiprismAng (ℓ.1 + 1) (triNext3 j₁) = antiprismAng ℓ.1 j + 3`:
      set j₁ := triNext3 j
      have hφ_neg : hexVec (antiprismAng (ℓ.1 + 1) (triNext3 j₁)) =
          -hexVec (antiprismAng ℓ.1 j) := by
        have h3 : antiprismAng (ℓ.1 + 1) (triNext3 j₁) =
            ⟨((antiprismAng ℓ.1 j).1 + 3) % 6, by omega⟩ := by
          have := j.2; refine Fin.ext ?_; dsimp [j₁, antiprismAng, triNext3]; omega
        rw [h3]
        exact hhex.2.2.2.2.2.2.2.2.2.2 _
      have h := hx (Sum.inl (ℓ, j₁, true))
      set s_up := (canAntiprismR L ℓ.1 / 2 - canAntiprismR L (ℓ.1 + 1)) / dz
      set D_up := canAntiprismR L (ℓ.1 + 1) + s_up * canAntiprismZ L (ℓ.1 + 1)
      have hexp_h : ⟪canAntiprismNormal L (Sum.inl (ℓ, j₁, true)), x⟫ =
          D_up⁻¹ * (-⟪hexVec (antiprismAng ℓ.1 j), x2d⟫ + s_up * x 2) := by
        rw [hin3, hin2]
        dsimp only [canAntiprismNormal, D_up, s_up, dz, x2d]
        simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
          vec3_val_two, hφ_neg, PiLp.neg_apply]
        ring
      rw [hexp_h] at h
      have hm := mul_le_mul_of_nonneg_left h hDup_pos.le
      rw [mul_inv_cancel_left₀ hDup_pos.ne', mul_one, hx2_eq] at hm
      have hz_lin : (1 - lam) * canAntiprismZ L ℓ.1 + lam * canAntiprismZ L (ℓ.1 + 1) =
          canAntiprismZ L (ℓ.1 + 1) - (1 - lam) * dz := by dsimp [dz]; ring
      have hslope : s_up * dz = canAntiprismR L ℓ.1 / 2 - canAntiprismR L (ℓ.1 + 1) :=
        div_mul_cancel₀ _ hdz_pos.ne'
      rw [hz_lin, mul_sub, ← mul_assoc, mul_comm s_up (1 - lam), mul_assoc, hslope] at hm
      dsimp [D_up] at hm
      linarith
    let c₀_z : Euc 3 := WithLp.toLp 2 ![0, 0, canAntiprismZ L ℓ.1]
    let c₁_z : Euc 3 := WithLp.toLp 2 ![0, 0, canAntiprismZ L (ℓ.1 + 1)]
    obtain ⟨wt, hwt_nn, hwt_sum1, hcomb⟩ := antiprism_slab_six_mem_conv ℓ.1
      (hRT_pos ℓ.1).1 (hRT_pos (ℓ.1 + 1)).1 hlam0 hlam1 c₀_z c₁_z L_xy x2d h_dn h_up
    let vt : Fin 3 ⊕ Fin 3 → AntiprismVert L
      | Sum.inl j => (⟨ℓ.1, by omega⟩, j)
      | Sum.inr j => (⟨ℓ.1 + 1, by omega⟩, triPrev3 j)
    have hpt_l : ∀ j : Fin 3,
        c₀_z + canAntiprismR L ℓ.1 • L_xy (hexVec (antiprismAng ℓ.1 j)) =
          canAntiprismPos L (vt (Sum.inl j)) := fun j ↦ by
      ext r; fin_cases r <;> simp [c₀_z, L_xy, canAntiprismPos, vt]
    have hpt_r : ∀ j : Fin 3,
        c₁_z + canAntiprismR L (ℓ.1 + 1) • L_xy (hexVec (antiprismAng (ℓ.1 + 1) (triPrev3 j))) =
          canAntiprismPos L (vt (Sum.inr j)) := fun j ↦ by
      ext r; fin_cases r <;> simp [c₁_z, L_xy, canAntiprismPos, vt]
    have hrhs_x : (1 - lam) • c₀_z + lam • c₁_z + L_xy x2d = x := by
      ext r; rcases fin3_cases r with rfl | rfl | rfl
      · simp [c₀_z, c₁_z, L_xy, x2d]
      · simp [c₀_z, c₁_z, L_xy, x2d]
      · change (1 - lam) * canAntiprismZ L ℓ.1 + lam * canAntiprismZ L (ℓ.1 + 1) + 0 = x 2
        linarith [hx2_eq]
    simp_rw [hpt_l, hpt_r] at hcomb
    rw [hrhs_x, ← Fintype.sum_sum_type (fun s : Fin 3 ⊕ Fin 3 ↦ wt s • canAntiprismPos L (vt s))]
      at hcomb
    rw [← hcomb]
    exact (convex_convexHull ℝ _).sum_mem (fun s _ ↦ hwt_nn s) hwt_sum1
      (fun s _ ↦ subset_convexHull ℝ _ ⟨vt s, rfl⟩)
  exact ⟨hpos_inj, hzero_conv, hinner_on, hinner_off, hcross_ne, hhalf_conv⟩

/-- `SupportTriData3` bundle for `canonicalStackedAntiprism L hL` (`3 ≤ L`), sharing the exact
combinatorial triangulation `antiprismTri L hL` with `antiprismSupportData L hL`. -/
def canAntiprismSupportData (L : ℕ) (hL : 3 ≤ L) :
    SupportTriData3 (AntiprismVert L) (AntiprismTri L) where
  vert_nonempty := ⟨(⟨0, by omega⟩, 0)⟩
  tri_nonempty := ⟨Sum.inr false⟩
  pos := canAntiprismPos L
  pos_inj := (canAntiprism_support_fields hL).1
  tri := antiprismTri L hL
  tri_inj := (antiprismSupportData L hL).tri_inj
  tri_set_inj := (antiprismSupportData L hL).tri_set_inj
  vert_surj := (antiprismSupportData L hL).vert_surj
  exists_tri_avoid := (antiprismSupportData L hL).exists_tri_avoid
  normal := canAntiprismNormal L
  zero_mem_conv := (canAntiprism_support_fields hL).2.1
  inner_on_tri := (canAntiprism_support_fields hL).2.2.1
  inner_lt_off_tri := (canAntiprism_support_fields hL).2.2.2.1
  cross_ne_zero := (canAntiprism_support_fields hL).2.2.2.2.1
  halfspace_subset_conv := (canAntiprism_support_fields hL).2.2.2.2.2
  edge_twin := (antiprismSupportData L hL).edge_twin

/-- **Closed-Form Canonical Stacked Triangular Antiprism (`canonicalStackedAntiprism`, $L \ge 3$,
`AlexandrovSpectralPolytopes-V7-2026.tex` L1478–1497 & Table 4)**:
explicit spheroid realization of $A_L$ on $(x^2 + y^2)/4 + z^2 = 1$ with unit midsphere
$S^2(0, 1)$ and centroid-balanced edge tangency points. -/
def canonicalStackedAntiprism (L : ℕ) (hL : 3 ≤ L) : ConvexPolytope 3 :=
  (canAntiprismSupportData L hL).toPolytope

-- tier: T2
private theorem canonicalStackedAntiprism_zero_weighted_sum (L : ℕ) (hL : 3 ≤ L)
    (A_adj : AntiprismVert L → AntiprismVert L → Prop) [DecidableRel A_adj]
    (hsymm_A : ∀ u v, A_adj u v ↔ A_adj v u)
    (hadj_iff : ∀ u v : AntiprismVert L,
      A_adj u v ↔
        ∃ (t : AntiprismTri L) (i k : Fin 3),
          i ≠ k ∧ antiprismTri L hL t i = u ∧ antiprismTri L hL t k = v) :
    (∑ u : AntiprismVert L,
      ∑ v ∈ (Finset.univ : Finset (AntiprismVert L)).filter (fun v ↦ A_adj u v),
        ((canAntiprismT L v.1.1 / (canAntiprismT L u.1.1 + canAntiprismT L v.1.1)) •
            canAntiprismPos L u +
          (canAntiprismT L u.1.1 / (canAntiprismT L u.1.1 + canAntiprismT L v.1.1)) •
            canAntiprismPos L v)) = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hz_symm⟩ := canAntiprism_hyperbolic_props L hL
  have htri3 : ∀ j : Fin 3,
      triNext3 (triPrev3 j) = j ∧ triPrev3 (triNext3 j) = j ∧
      triNext3 (triNext3 j) = triPrev3 j ∧ j ≠ triNext3 j := fun j ↦ by
    fin_cases j <;> decide
  have hhex_zero : ∀ a : Fin 6,
      hexVec a + hexVec ⟨(a.1 + 2) % 6, by omega⟩ + hexVec ⟨(a.1 + 4) % 6, by omega⟩ = 0 := by
    intro a; fin_cases a <;> (ext r; fin_cases r <;> simp [hexVec] <;> ring)
  -- Make `W_u` opaque via `obtain` so `whnf` never unfolds `Finset.filter`:
  obtain ⟨W_u, hWu_def⟩ : ∃ f : AntiprismVert L → ℝ, ∀ u,
      f u = ∑ v ∈ Finset.univ.filter (A_adj u),
        canAntiprismT L v.1.1 / (canAntiprismT L u.1.1 + canAntiprismT L v.1.1) :=
    ⟨_, fun _ ↦ rfl⟩
  have hdouble_W :
      (∑ u : AntiprismVert L,
        ∑ v ∈ Finset.univ.filter (A_adj u),
          ((canAntiprismT L v.1.1 / (canAntiprismT L u.1.1 + canAntiprismT L v.1.1)) •
              canAntiprismPos L u +
            (canAntiprismT L u.1.1 / (canAntiprismT L u.1.1 + canAntiprismT L v.1.1)) •
              canAntiprismPos L v)) =
      (2 : ℝ) • ∑ u : AntiprismVert L, W_u u • canAntiprismPos L u := by
    have hin_split : ∀ u : AntiprismVert L,
        (∑ v ∈ Finset.univ.filter (A_adj u),
          ((canAntiprismT L v.1.1 / (canAntiprismT L u.1.1 + canAntiprismT L v.1.1)) •
              canAntiprismPos L u +
            (canAntiprismT L u.1.1 / (canAntiprismT L u.1.1 + canAntiprismT L v.1.1)) •
              canAntiprismPos L v)) =
        W_u u • canAntiprismPos L u +
          ∑ v ∈ Finset.univ.filter (A_adj u),
            (canAntiprismT L u.1.1 / (canAntiprismT L u.1.1 + canAntiprismT L v.1.1)) •
              canAntiprismPos L v := fun u ↦ by
      rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← hWu_def u]
    simp_rw [hin_split]
    rw [Finset.sum_add_distrib]
    have hswap_second :
        (∑ u : AntiprismVert L, ∑ v ∈ Finset.univ.filter (A_adj u),
          (canAntiprismT L u.1.1 / (canAntiprismT L u.1.1 + canAntiprismT L v.1.1)) •
            canAntiprismPos L v) =
        ∑ v : AntiprismVert L, W_u v • canAntiprismPos L v := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hWu_def v, Finset.sum_smul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases h : A_adj u v
      · have h' : A_adj v u := (hsymm_A u v).mp h
        rw [ite_eq_left_iff.mpr fun hn ↦ (hn h).elim,
          ite_eq_left_iff.mpr fun hn ↦ (hn h').elim,
          add_comm (canAntiprismT L u.1.1)]
      · have h' : ¬ A_adj v u := fun hv ↦ h ((hsymm_A u v).mpr hv)
        rw [ite_eq_right_iff.mpr fun hp ↦ (h hp).elim,
          ite_eq_right_iff.mpr fun hp ↦ (h' hp).elim]
    rw [hswap_second, ← two_smul ℝ]
  rw [hdouble_W]
  let rotV : AntiprismVert L ≃ AntiprismVert L :=
    { toFun := fun p ↦ (p.1, triNext3 p.2)
      invFun := fun p ↦ (p.1, triPrev3 p.2)
      left_inv := fun p ↦ Prod.ext rfl (htri3 p.2).2.1
      right_inv := fun p ↦ Prod.ext rfl (htri3 p.2).1 }
  let rotT : AntiprismTri L → AntiprismTri L
    | Sum.inl (ℓ, j, b) => Sum.inl (ℓ, triNext3 j, b)
    | Sum.inr b => Sum.inr b
  have hrot_adj : ∀ u v : AntiprismVert L, A_adj (rotV u) (rotV v) ↔ A_adj u v := by
    have hfwd : ∀ a b : AntiprismVert L, A_adj a b → A_adj (rotV a) (rotV b) := by
      intro a b hab
      obtain ⟨t, i, k, hik, hti, htk⟩ := (hadj_iff a b).mp hab
      rw [hadj_iff]
      rcases t with ⟨ℓ, j, b_flag⟩ | b_flag
      · refine ⟨rotT (Sum.inl (ℓ, j, b_flag)), i, k, hik, ?_, ?_⟩
        · rw [← hti]; cases b_flag <;> fin_cases i <;> rfl
        · rw [← htk]; cases b_flag <;> fin_cases k <;> rfl
      · refine ⟨Sum.inr b_flag, triNext3 i, triNext3 k,
          fun h ↦ hik (by rw [← (htri3 i).2.1, h, (htri3 k).2.1]), ?_, ?_⟩
        · rw [← hti]; cases b_flag <;> fin_cases i <;>
            exact Prod.ext rfl (Fin.ext (by simp [rotV, antiprismTri, triNext3]))
        · rw [← htk]; cases b_flag <;> fin_cases k <;>
            exact Prod.ext rfl (Fin.ext (by simp [rotV, antiprismTri, triNext3]))
    intro u v
    refine ⟨fun h ↦ ?_, hfwd u v⟩
    have h2 := hfwd _ _ (hfwd _ _ h)
    have hr3 : ∀ p : AntiprismVert L, rotV (rotV (rotV p)) = p := fun p ↦ by
      refine Prod.ext rfl ?_
      change triNext3 (triNext3 (triNext3 p.2)) = p.2
      rw [(htri3 p.2).2.2.1, (htri3 p.2).1]
    rwa [hr3 u, hr3 v] at h2
  have hW_rot : ∀ u : AntiprismVert L, W_u (rotV u) = W_u u := by
    intro u
    rw [hWu_def (rotV u), hWu_def u]
    apply Finset.sum_bij (fun v _ ↦ rotV.symm v)
    · intro v hv
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      exact (hrot_adj u (rotV.symm v)).mp (by simpa using hv.2)
    · intro v₁ _ v₂ _ h; exact rotV.symm.injective h
    · intro v' hv'
      refine ⟨rotV v', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hrot_adj u v').mpr (Finset.mem_filter.mp hv').2⟩, rotV.symm_apply_apply v'⟩
    · intro _ _; rfl
  have hW_layer : ∀ (m : Fin L) (j : Fin 3), W_u (m, j) = W_u (m, 0) := by
    intro m j
    fin_cases j
    · rfl
    · exact hW_rot (m, 0)
    · calc W_u (m, 2) = W_u (rotV (m, 1)) := rfl
        _ = W_u (m, 1) := hW_rot (m, 1)
        _ = W_u (m, 0) := hW_rot (m, 0)
  let revJ (j : Fin 3) : Fin 3 := ⟨(3 - j.1) % 3, by omega⟩
  let revV (p : AntiprismVert L) : AntiprismVert L :=
    (⟨L - 1 - p.1.1, by omega⟩, revJ p.2)
  have hrevV_inv : ∀ p : AntiprismVert L, revV (revV p) = p := by
    rintro ⟨⟨m, hm⟩, j⟩
    refine Prod.ext (Fin.ext (by dsimp [revV]; omega)) ?_
    exact Fin.ext (by have := j.2; dsimp [revV, revJ]; omega)
  have hrev_adj : ∀ u v : AntiprismVert L, A_adj (revV u) (revV v) ↔ A_adj u v := by
    have hfwd : ∀ a b : AntiprismVert L, A_adj a b → A_adj (revV a) (revV b) := by
      intro a b hab
      obtain ⟨t, i, k, hik, hti, htk⟩ := (hadj_iff a b).mp hab
      rw [hadj_iff]
      subst hti; subst htk
      rcases t with ⟨ℓ, j, b_flag⟩ | b_flag
      · let ℓ' : Fin (L - 1) := ⟨L - 2 - ℓ.1, by omega⟩
        let j' : Fin 3 := ⟨(2 - j.1) % 3, by omega⟩
        have hj'_nx : triNext3 j' = revJ j :=
          Fin.ext (by have := j.2; dsimp [j', revJ, triNext3]; omega)
        have hj_nx_r : revJ (triNext3 j) = j' :=
          Fin.ext (by have := j.2; dsimp [j', revJ, triNext3]; omega)
        have hℓ0 : (⟨L - 1 - ℓ.1, by omega⟩ : Fin L) = ⟨ℓ'.1 + 1, by omega⟩ :=
          Fin.ext (by dsimp [ℓ']; omega)
        have hℓ1 : (⟨L - 1 - (ℓ.1 + 1), by omega⟩ : Fin L) = ⟨ℓ'.1, by omega⟩ :=
          Fin.ext (by dsimp [ℓ']; omega)
        cases b_flag
        · let idxF : Fin 3 → Fin 3 := ![2, 1, 0]
          have hmap : ∀ r : Fin 3,
              revV (antiprismTri L hL (Sum.inl (ℓ, j, false)) r) =
                antiprismTri L hL (Sum.inl (ℓ', j', true)) (idxF r) := by
            intro r
            fin_cases r
            · simp [revV, antiprismTri, idxF, hℓ0, hj'_nx]
            · simp [revV, antiprismTri, idxF, hℓ1, hj'_nx]
            · simp [revV, antiprismTri, idxF, hℓ1, hj_nx_r]
          refine ⟨Sum.inl (ℓ', j', true), idxF i, idxF k,
            by fin_cases i <;> fin_cases k <;> simp [idxF] at hik ⊢,
            (hmap i).symm, (hmap k).symm⟩
        · let idxT : Fin 3 → Fin 3 := ![2, 1, 0]
          have hmap : ∀ r : Fin 3,
              revV (antiprismTri L hL (Sum.inl (ℓ, j, true)) r) =
                antiprismTri L hL (Sum.inl (ℓ', j', false)) (idxT r) := by
            intro r
            fin_cases r
            · simp [revV, antiprismTri, idxT, hℓ0, hj'_nx]
            · simp [revV, antiprismTri, idxT, hℓ0, hj_nx_r]
            · simp [revV, antiprismTri, idxT, hℓ1, hj_nx_r]
          refine ⟨Sum.inl (ℓ', j', false), idxT i, idxT k,
            by fin_cases i <;> fin_cases k <;> simp [idxT] at hik ⊢,
            (hmap i).symm, (hmap k).symm⟩
      · cases b_flag
        · have hmap : ∀ r : Fin 3,
              revV (antiprismTri L hL (Sum.inr false) r) =
                antiprismTri L hL (Sum.inr true) (revJ r) := by
            intro r
            fin_cases r <;>
              exact Prod.ext rfl (Fin.ext (by dsimp [revV, revJ, antiprismTri]))
          refine ⟨Sum.inr true, revJ i, revJ k,
            by fin_cases i <;> fin_cases k <;> simp [revJ] at hik ⊢,
            (hmap i).symm, (hmap k).symm⟩
        · have hmap : ∀ r : Fin 3,
              revV (antiprismTri L hL (Sum.inr true) r) =
                antiprismTri L hL (Sum.inr false) (revJ r) := by
            intro r
            fin_cases r <;>
              exact Prod.ext (Fin.ext (by dsimp [revV, revJ, antiprismTri]; omega))
                (Fin.ext (by dsimp [revV, revJ, antiprismTri]))
          refine ⟨Sum.inr false, revJ i, revJ k,
            by fin_cases i <;> fin_cases k <;> simp [revJ] at hik ⊢,
            (hmap i).symm, (hmap k).symm⟩
    intro u v
    exact ⟨fun h ↦ by simpa [hrevV_inv] using hfwd _ _ h, hfwd u v⟩
  have hW_rev : ∀ m : Fin L, W_u (⟨L - 1 - m.1, by omega⟩, 0) = W_u (m, 0) := by
    intro m
    have hrev0 : revV (m, 0) = (⟨L - 1 - m.1, by omega⟩, 0) :=
      Prod.ext rfl (Fin.ext (by dsimp [revV, revJ]))
    rw [← hrev0, hWu_def (revV (m, 0)), hWu_def (m, 0)]
    apply Finset.sum_bij (fun v _ ↦ revV v)
    · intro v hv
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      exact (hrev_adj (m, 0) (revV v)).mp (by rw [hrevV_inv v]; exact hv.2)
    · intro v₁ _ v₂ _ h
      rw [← hrevV_inv v₁, h, hrevV_inv]
    · intro v' hv'
      refine ⟨revV v', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hrevV_inv v'⟩
      exact (hrev_adj (m, 0) v').mpr (Finset.mem_filter.mp hv').2
    · intro v _
      have ht_m := (hz_symm m.1 m.2).2.2.2
      have ht_v := (hz_symm v.1.1 v.1.2).2.2.2
      dsimp [revV]
      rw [ht_m, ht_v]
  have hlayer_sum : ∀ m : Fin L,
      (∑ j : Fin 3, W_u (m, j) • canAntiprismPos L (m, j)) =
        WithLp.toLp 2 ![0, 0, 3 * W_u (m, 0) * canAntiprismZ L m.1] := by
    intro m
    have hcongr : (∑ j : Fin 3, W_u (m, j) • canAntiprismPos L (m, j)) =
        ∑ j : Fin 3, W_u (m, 0) • canAntiprismPos L (m, j) :=
      Finset.sum_congr rfl fun j _ ↦ congrArg (· • canAntiprismPos L (m, j)) (hW_layer m j)
    rw [hcongr, ← Finset.smul_sum]
    have hs0 : hexVec (antiprismAng m.1 0) + hexVec (antiprismAng m.1 1) +
        hexVec (antiprismAng m.1 2) = 0 := by
      have hsh1 : antiprismAng m.1 1 = ⟨((antiprismAng m.1 0).1 + 2) % 6, by omega⟩ :=
        Fin.ext (by dsimp [antiprismAng]; omega)
      have hsh2 : antiprismAng m.1 2 = ⟨((antiprismAng m.1 0).1 + 4) % 6, by omega⟩ :=
        Fin.ext (by dsimp [antiprismAng]; omega)
      rw [hsh1, hsh2]
      exact hhex_zero _
    have hx0 : (hexVec (antiprismAng m.1 0)) 0 + (hexVec (antiprismAng m.1 1)) 0 +
        (hexVec (antiprismAng m.1 2)) 0 = 0 := by
      simpa only [PiLp.add_apply, PiLp.zero_apply] using congrArg (fun q : Euc 2 ↦ q 0) hs0
    have hx1 : (hexVec (antiprismAng m.1 0)) 1 + (hexVec (antiprismAng m.1 1)) 1 +
        (hexVec (antiprismAng m.1 2)) 1 = 0 := by
      simpa only [PiLp.add_apply, PiLp.zero_apply] using congrArg (fun q : Euc 2 ↦ q 1) hs0
    rw [Fin.sum_univ_three]
    ext r; rcases fin3_cases r with rfl | rfl | rfl
    · change W_u (m, 0) * (canAntiprismR L m.1 * (hexVec (antiprismAng m.1 0)) 0 +
          canAntiprismR L m.1 * (hexVec (antiprismAng m.1 1)) 0 +
          canAntiprismR L m.1 * (hexVec (antiprismAng m.1 2)) 0) = 0
      linear_combination W_u (m, 0) * canAntiprismR L m.1 * hx0
    · change W_u (m, 0) * (canAntiprismR L m.1 * (hexVec (antiprismAng m.1 0)) 1 +
          canAntiprismR L m.1 * (hexVec (antiprismAng m.1 1)) 1 +
          canAntiprismR L m.1 * (hexVec (antiprismAng m.1 2)) 1) = 0
      linear_combination W_u (m, 0) * canAntiprismR L m.1 * hx1
    · change W_u (m, 0) * (canAntiprismZ L m.1 + canAntiprismZ L m.1 +
          canAntiprismZ L m.1) = 3 * W_u (m, 0) * canAntiprismZ L m.1
      ring
  have htot_sum : (∑ u : AntiprismVert L, W_u u • canAntiprismPos L u) = 0 := by
    rw [Fintype.sum_prod_type]
    simp_rw [hlayer_sum]
    have hz_sum0 : (∑ m : Fin L, 3 * W_u (m, 0) * canAntiprismZ L m.1) = 0 := by
      have hrev_sum : (∑ m : Fin L, 3 * W_u (m, 0) * canAntiprismZ L m.1) =
          ∑ m : Fin L, -(3 * W_u (m, 0) * canAntiprismZ L m.1) := by
        apply Finset.sum_bij (fun m _ ↦ (⟨L - 1 - m.1, by omega⟩ : Fin L))
        · intro _ _; exact Finset.mem_univ _
        · intro m₁ _ m₂ _ h
          have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
        · intro m' _
          exact ⟨⟨L - 1 - m'.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
        · intro m _
          rw [hW_rev m, (hz_symm m.1 m.2).2.2.1]
          ring
      rw [Finset.sum_neg_distrib] at hrev_sum
      linarith
    have hsum_coord : ∀ r : Fin 3,
        (∑ m : Fin L, WithLp.toLp 2 ![0, 0, 3 * W_u (m, 0) * canAntiprismZ L m.1]) r =
          ∑ m : Fin L, (![0, 0, 3 * W_u (m, 0) * canAntiprismZ L m.1] r) := fun r ↦ by
      induction (Finset.univ : Finset (Fin L)) using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]
    ext r
    rw [hsum_coord r, PiLp.zero_apply]
    rcases fin3_cases r with rfl | rfl | rfl
    · simp
    · simp
    · simpa only [vec3_val_two] using hz_sum0
  rw [htot_sum, smul_zero]

-- tier: T2
/-- Edge-tangency, open-segment foot membership, and Springborn centroid balance
($\sum_{e \in E} p_e = 0$) on `canonicalStackedAntiprism L hL` (`3 ≤ L`). -/
theorem canonicalStackedAntiprism_tangency_and_balance (L : ℕ) (hL : 3 ≤ L) :
    let P_c := canonicalStackedAntiprism L hL
    (0 : Euc 3) ∈ interior P_c.carrier ∧
    IsSimplicialPolytope P_c ∧
    Fintype.card P_c.Vertex = 3 * L ∧
    Fintype.card P_c.Facet = 6 * L - 4 ∧
    Nonempty (P_c.oneSkeleton ≃g (stackedAntiprism L hL).oneSkeleton) ∧
    (∃ eV : AntiprismVert L ≃ P_c.Vertex,
      (∀ v, (eV v).1 = canAntiprismPos L v) ∧
      (∀ u v : AntiprismVert L, P_c.oneSkeleton.Adj (eV u) (eV v) →
        ‖canAntiprismPos L u‖ ^ 2 = 1 + canAntiprismT L u.1.1 ^ 2 ∧
        ‖canAntiprismPos L v‖ ^ 2 = 1 + canAntiprismT L v.1.1 ^ 2 ∧
        ⟪canAntiprismPos L u, canAntiprismPos L v⟫ =
          1 - canAntiprismT L u.1.1 * canAntiprismT L v.1.1)) ∧
    (∀ ⦃u v : P_c.Vertex⦄, P_c.oneSkeleton.Adj u v →
      edgeFoot u.1 v.1 ∈ openSegment ℝ u.1 v.1 ∧
      edgeFoot u.1 v.1 ∈ Metric.sphere (0 : Euc 3) 1 ∧
      edgeFoot u.1 v.1 ∈ affineSpan ℝ ({u.1, v.1} : Set (Euc 3)) ∧
      ⟪edgeFoot u.1 v.1, v.1 - u.1⟫ = 0) ∧
    (∑ e ∈ P_c.oneSkeleton.edgeFinset,
      Sym2.lift ⟨fun u v : P_c.Vertex ↦ edgeFoot u.1 v.1,
        fun u v ↦ (edgeFoot_props u.1 v.1).1⟩ e) = 0 := by
  dsimp only
  classical
  set P_c := canonicalStackedAntiprism L hL
  obtain ⟨h0_int, hcard_V, hcard_F, hSimp, eV_raw, _, heV_raw, _, hadj_raw⟩ :=
    (canAntiprismSupportData L hL).facets_and_skeleton
  let eV : AntiprismVert L ≃ P_c.Vertex := eV_raw
  have heV_val : ∀ v : AntiprismVert L, (eV v).1 = canAntiprismPos L v := heV_raw
  have hadj_iff : ∀ u v : AntiprismVert L,
      P_c.oneSkeleton.Adj (eV u) (eV v) ↔
        ∃ (t : AntiprismTri L) (i k : Fin 3),
          i ≠ k ∧ antiprismTri L hL t i = u ∧ antiprismTri L hL t k = v := hadj_raw
  obtain ⟨_, _, _, _, eV_std, _, _, _, hadj_std_iff⟩ :=
    (antiprismSupportData L hL).facets_and_skeleton
  obtain ⟨_, _, _, hcosh_step, hRT_pos, _, _, _, _, _, hz_symm⟩ :=
    canAntiprism_hyperbolic_props L hL
  have hcard_V_eq : Fintype.card P_c.Vertex = 3 * L := by
    change Fintype.card (canAntiprismSupportData L hL).toPolytope.Vertex = 3 * L
    rw [hcard_V, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hcard_F_eq : Fintype.card P_c.Facet = 6 * L - 4 := by
    change Fintype.card (canAntiprismSupportData L hL).toPolytope.Facet = 6 * L - 4
    rw [hcard_F, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
    omega
  -- 1-skeleton isomorphism `P_c.oneSkeleton ≃g (stackedAntiprism L hL).oneSkeleton`:
  let iso_std : P_c.oneSkeleton ≃g (stackedAntiprism L hL).oneSkeleton :=
    { toEquiv := eV.symm.trans eV_std
      map_rel_iff' := by
        intro a b
        change (antiprismSupportData L hL).toPolytope.oneSkeleton.Adj
            (eV_std (eV.symm a)) (eV_std (eV.symm b)) ↔
          P_c.oneSkeleton.Adj a b
        rw [hadj_std_iff]
        conv_rhs => rw [← eV.apply_symm_apply a, ← eV.apply_symm_apply b, hadj_iff]
        rfl }
  -- Spheroid norm & inner-product tangency identities:
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hin2 : ∀ u v : Euc 2, ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := fun u v ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hin3 : ∀ u v : Euc 3, ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := fun u v ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
  have hnorm_v : ∀ v : AntiprismVert L,
      ‖canAntiprismPos L v‖ ^ 2 = 1 + canAntiprismT L v.1.1 ^ 2 := by
    intro v
    rw [← real_inner_self_eq_norm_sq, hin3]
    have hhex1 : ⟪hexVec (antiprismAng v.1.1 v.2), hexVec (antiprismAng v.1.1 v.2)⟫ = 1 := by
      rw [hin2]
      generalize antiprismAng v.1.1 v.2 = a_idx
      fin_cases a_idx <;> simp [hexVec] <;> ring_nf <;> norm_num [hs3]
    rw [hin2] at hhex1
    simp only [canAntiprismPos, Matrix.cons_val_zero, vec3_val_one, vec3_val_two]
    have hxy : (canAntiprismR L v.1.1 * (hexVec (antiprismAng v.1.1 v.2)) 0) *
          (canAntiprismR L v.1.1 * (hexVec (antiprismAng v.1.1 v.2)) 0) +
        (canAntiprismR L v.1.1 * (hexVec (antiprismAng v.1.1 v.2)) 1) *
          (canAntiprismR L v.1.1 * (hexVec (antiprismAng v.1.1 v.2)) 1) =
        canAntiprismR L v.1.1 ^ 2 := by linear_combination canAntiprismR L v.1.1 ^ 2 * hhex1
    rw [hxy]
    dsimp [canAntiprismR, canAntiprismZ, canAntiprismT]
    set u := canAntiprismU L v.1.1
    have hc_pos := Real.cosh_pos u
    rw [Real.tanh_eq_sinh_div_cosh, div_pow, div_pow, hs3]
    have hch := Real.cosh_sq_sub_sinh_sq u
    field_simp [hc_pos.ne']
    linarith
  have htri3 : ∀ j : Fin 3,
      triNext3 (triPrev3 j) = j ∧ triPrev3 (triNext3 j) = j ∧
      triNext3 (triNext3 j) = triPrev3 j ∧ j ≠ triNext3 j := fun j ↦ by
    fin_cases j <;> decide
  have hhex_rot : ∀ a : Fin 6,
      ⟪hexVec a, hexVec ⟨(a.1 + 2) % 6, by omega⟩⟫ = -1 / 2 ∧
      ⟪hexVec a, hexVec ⟨(a.1 + 4) % 6, by omega⟩⟫ = -1 / 2 ∧
      ⟪hexVec a, hexVec ⟨(a.1 + 5) % 6, by omega⟩⟫ = 1 / 2 ∧
      ⟪hexVec a, hexVec ⟨(a.1 + 1) % 6, by omega⟩⟫ = 1 / 2 ∧
      hexVec a + hexVec ⟨(a.1 + 2) % 6, by omega⟩ + hexVec ⟨(a.1 + 4) % 6, by omega⟩ = 0 := by
    intro a
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hin2]; fin_cases a <;> simp [hexVec] <;> ring_nf <;> norm_num [hs3]
    · rw [hin2]; fin_cases a <;> simp [hexVec] <;> ring_nf <;> norm_num [hs3]
    · rw [hin2]; fin_cases a <;> simp [hexVec] <;> ring_nf <;> norm_num [hs3]
    · rw [hin2]; fin_cases a <;> simp [hexVec] <;> ring_nf <;> norm_num [hs3]
    · fin_cases a <;> (ext r; fin_cases r <;> simp [hexVec] <;> ring)
  have hinner_adj : ∀ u v : AntiprismVert L, P_c.oneSkeleton.Adj (eV u) (eV v) →
      ⟪canAntiprismPos L u, canAntiprismPos L v⟫ =
        1 - canAntiprismT L u.1.1 * canAntiprismT L v.1.1 := by
    intro u v hadj
    obtain ⟨t, i, k, hik, hti, htk⟩ := (hadj_iff u v).mp hadj
    have hdot_pos : ∀ a b : AntiprismVert L,
        ⟪canAntiprismPos L a, canAntiprismPos L b⟫ =
          canAntiprismR L a.1.1 * canAntiprismR L b.1.1 *
            ⟪hexVec (antiprismAng a.1.1 a.2), hexVec (antiprismAng b.1.1 b.2)⟫ +
          canAntiprismZ L a.1.1 * canAntiprismZ L b.1.1 := fun a b ↦ by
      rw [hin3, hin2]
      simp only [canAntiprismPos, Matrix.cons_val_zero, vec3_val_one, vec3_val_two]
      ring
    have heval_intra : ∀ m : ℕ,
        canAntiprismR L m * canAntiprismR L m * (-1 / 2 : ℝ) +
          canAntiprismZ L m * canAntiprismZ L m =
        1 - canAntiprismT L m * canAntiprismT L m := fun m ↦ by
      dsimp [canAntiprismR, canAntiprismZ, canAntiprismT]
      set um := canAntiprismU L m
      have hc := Real.cosh_pos um
      rw [Real.tanh_eq_sinh_div_cosh]
      have hch := Real.cosh_sq_sub_sinh_sq um
      have hs3_m : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      field_simp [hc.ne']
      nlinarith
    have heval_inter : ∀ m : ℕ,
        canAntiprismR L m * canAntiprismR L (m + 1) * (1 / 2 : ℝ) +
          canAntiprismZ L m * canAntiprismZ L (m + 1) =
        1 - canAntiprismT L m * canAntiprismT L (m + 1) := fun m ↦ by
      dsimp [canAntiprismR, canAntiprismZ, canAntiprismT]
      set u0 := canAntiprismU L m
      set u1 := canAntiprismU L (m + 1)
      have hc0 := Real.cosh_pos u0
      have hc1 := Real.cosh_pos u1
      have hdiff_u : u1 - u0 = canAntiprismStep := by dsimp [u0, u1, canAntiprismU]; push_cast; ring
      have hcs : Real.cosh u1 * Real.cosh u0 - Real.sinh u1 * Real.sinh u0 = 5 := by
        rw [← Real.cosh_sub, hdiff_u, hcosh_step]
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
      have hs3_m : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      field_simp [hc0.ne', hc1.ne']
      nlinarith
    have hhex_m12 : ∀ (m : ℕ) (j₁ j₂ : Fin 3), j₁ ≠ j₂ →
        ⟪hexVec (antiprismAng m j₁), hexVec (antiprismAng m j₂)⟫ = -1 / 2 := by
      intro m j₁ j₂ hj_ne
      have hjk : j₂ = triNext3 j₁ ∨ j₂ = triPrev3 j₁ := by
        fin_cases j₁ <;> fin_cases j₂ <;>
          first | exact (hj_ne rfl).elim | exact Or.inl rfl | exact Or.inr rfl
      rcases hjk with rfl | rfl
      · have hsh : antiprismAng m (triNext3 j₁) =
            ⟨((antiprismAng m j₁).1 + 2) % 6, by omega⟩ := by
          have := j₁.2; refine Fin.ext ?_; dsimp [antiprismAng, triNext3]; omega
        rw [hsh]; exact (hhex_rot _).1
      · have hsh : antiprismAng m (triPrev3 j₁) =
            ⟨((antiprismAng m j₁).1 + 4) % 6, by omega⟩ := by
          have := j₁.2; refine Fin.ext ?_; dsimp [antiprismAng, triPrev3]; omega
        rw [hsh]; exact (hhex_rot _).2.1
    have hhex_p12 : ∀ (m : ℕ) (j : Fin 3) (j' : Fin 3),
        (j' = j ∨ j' = triNext3 j) →
        ⟪hexVec (antiprismAng m j), hexVec (antiprismAng (m + 1) j')⟫ = 1 / 2 := by
      intro m j j' hor
      rcases hor with h_eq | h_eq
      · rw [h_eq]
        have hsh : antiprismAng (m + 1) j = ⟨((antiprismAng m j).1 + 5) % 6, by omega⟩ := by
          have := j.2; refine Fin.ext ?_; dsimp [antiprismAng]; omega
        rw [hsh]; exact (hhex_rot _).2.2.1
      · rw [h_eq]
        have hsh : antiprismAng (m + 1) (triNext3 j) =
            ⟨((antiprismAng m j).1 + 1) % 6, by omega⟩ := by
          have := j.2; refine Fin.ext ?_; dsimp [antiprismAng, triNext3]; omega
        rw [hsh]; exact (hhex_rot _).2.2.2.1
    subst hti; subst htk
    rcases t with ⟨ℓ, j, b⟩ | b
    · cases b <;> fin_cases i <;> fin_cases k
      -- `false`: `0 = (ℓ, j), 1 = (ℓ+1, j), 2 = (ℓ+1, triNext3 j)`:
      · exact (hik rfl).elim
      · rw [hdot_pos]; dsimp [antiprismTri]; rw [hhex_p12 ℓ.1 j j (Or.inl rfl), heval_inter]
      · rw [hdot_pos]; dsimp [antiprismTri]
        rw [hhex_p12 ℓ.1 j (triNext3 j) (Or.inr rfl), heval_inter]
      · rw [real_inner_comm, hdot_pos]; dsimp [antiprismTri]
        rw [hhex_p12 ℓ.1 j j (Or.inl rfl), heval_inter, mul_comm (canAntiprismT L ℓ.1)]
      · exact (hik rfl).elim
      · rw [hdot_pos]; dsimp [antiprismTri]
        rw [hhex_m12 (ℓ.1 + 1) j (triNext3 j) (htri3 j).2.2.2, heval_intra]
      · rw [real_inner_comm, hdot_pos]; dsimp [antiprismTri]
        rw [hhex_p12 ℓ.1 j (triNext3 j) (Or.inr rfl), heval_inter,
          mul_comm (canAntiprismT L ℓ.1)]
      · rw [hdot_pos]; dsimp [antiprismTri]
        rw [hhex_m12 (ℓ.1 + 1) (triNext3 j) j (htri3 j).2.2.2.symm, heval_intra]
      · exact (hik rfl).elim
      -- `true`: `0 = (ℓ, j), 1 = (ℓ, triNext3 j), 2 = (ℓ+1, triNext3 j)`:
      · exact (hik rfl).elim
      · rw [hdot_pos]; dsimp [antiprismTri]
        rw [hhex_m12 ℓ.1 j (triNext3 j) (htri3 j).2.2.2, heval_intra]
      · rw [hdot_pos]; dsimp [antiprismTri]
        rw [hhex_p12 ℓ.1 j (triNext3 j) (Or.inr rfl), heval_inter]
      · rw [hdot_pos]; dsimp [antiprismTri]
        rw [hhex_m12 ℓ.1 (triNext3 j) j (htri3 j).2.2.2.symm, heval_intra]
      · exact (hik rfl).elim
      · rw [hdot_pos]; dsimp [antiprismTri]
        rw [hhex_p12 ℓ.1 (triNext3 j) (triNext3 j) (Or.inl rfl), heval_inter]
      · rw [real_inner_comm, hdot_pos]; dsimp [antiprismTri]
        rw [hhex_p12 ℓ.1 j (triNext3 j) (Or.inr rfl), heval_inter,
          mul_comm (canAntiprismT L ℓ.1)]
      · rw [real_inner_comm, hdot_pos]; dsimp [antiprismTri]
        rw [hhex_p12 ℓ.1 (triNext3 j) (triNext3 j) (Or.inl rfl), heval_inter,
          mul_comm (canAntiprismT L ℓ.1)]
      · exact (hik rfl).elim
    · -- End caps:
      cases b <;> fin_cases i <;> fin_cases k <;> (
        first
        | exact (hik rfl).elim
        | (rw [hdot_pos]; dsimp [antiprismTri]
           rw [hhex_m12 _ _ _ (by decide), heval_intra]))
  -- Edge-foot properties for all adjacent `u, v : P_c.Vertex`:
  have hedge_all : ∀ ⦃u v : P_c.Vertex⦄, P_c.oneSkeleton.Adj u v →
      edgeFoot u.1 v.1 ∈ openSegment ℝ u.1 v.1 ∧
      edgeFoot u.1 v.1 ∈ Metric.sphere (0 : Euc 3) 1 ∧
      edgeFoot u.1 v.1 ∈ affineSpan ℝ ({u.1, v.1} : Set (Euc 3)) ∧
      ⟪edgeFoot u.1 v.1, v.1 - u.1⟫ = 0 := by
    intro u v hadj
    have hadj' : P_c.oneSkeleton.Adj (eV (eV.symm u)) (eV (eV.symm v)) := by
      rwa [eV.apply_symm_apply, eV.apply_symm_apply]
    have hu_eq : u.1 = canAntiprismPos L (eV.symm u) := by
      rw [← heV_val (eV.symm u), eV.apply_symm_apply]
    have hv_eq : v.1 = canAntiprismPos L (eV.symm v) := by
      rw [← heV_val (eV.symm v), eV.apply_symm_apply]
    have hfoot := edgeFoot_of_tangent_norms (u := u.1) (v := v.1) (r := 1)
      (a := canAntiprismT L (eV.symm u).1.1) (b := canAntiprismT L (eV.symm v).1.1)
      zero_lt_one (hRT_pos _).2 (hRT_pos _).2
      (by rw [hu_eq, one_pow, one_mul]; exact hnorm_v _)
      (by rw [hv_eq, one_pow, one_mul]; exact hnorm_v _)
      (by rw [hu_eq, hv_eq, one_pow, one_mul]; exact hinner_adj _ _ hadj')
    obtain ⟨_, _, hopen, hnorm1, _, _⟩ := hfoot
    have hne : u.1 ≠ v.1 := fun h ↦ hadj.ne (Subtype.ext h)
    obtain ⟨haff, horth⟩ := (edgeFoot_props u.1 v.1).2.2 hne
    exact ⟨hopen, by rw [Metric.mem_sphere, dist_zero_right, hnorm1], haff, horth⟩
  -- Springborn centroid balance `∑_{e ∈ edgeFinset} edgeFoot e = 0`:
  -- Rewrite edge sum as `(1 / 2) * ∑ u : AntiprismVert L, ∑ v ∈ neighborFinset ..., edgeFoot`:
  have hbalance : (∑ e ∈ P_c.oneSkeleton.edgeFinset,
      Sym2.lift ⟨fun u v : P_c.Vertex ↦ edgeFoot u.1 v.1,
        fun u v ↦ (edgeFoot_props u.1 v.1).1⟩ e) = 0 := by
    let F_lift : Sym2 P_c.Vertex → Euc 3 :=
      Sym2.lift ⟨fun u v : P_c.Vertex ↦ edgeFoot u.1 v.1,
        fun u v ↦ (edgeFoot_props u.1 v.1).1⟩
    -- Double-sum over oriented edges `(u, v)` (`Adj u v`):
    have h2sum : (2 : ℝ) • ∑ e ∈ P_c.oneSkeleton.edgeFinset, F_lift e =
        ∑ u : P_c.Vertex, ∑ v ∈ P_c.oneSkeleton.neighborFinset u, edgeFoot u.1 v.1 := by
      -- Partition oriented pairs `{(u, v) | Adj u v}` by fibers of `p ↦ s(p.1, p.2)`:
      let D_ed := (Finset.univ : Finset (P_c.Vertex × P_c.Vertex)).filter
        (fun p ↦ P_c.oneSkeleton.Adj p.1 p.2)
      have hrhs_D : (∑ u : P_c.Vertex, ∑ v ∈ P_c.oneSkeleton.neighborFinset u,
            edgeFoot u.1 v.1) =
          ∑ p ∈ D_ed, edgeFoot p.1.1 p.2.1 := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext v; simp [SimpleGraph.mem_neighborFinset]
      rw [hrhs_D]
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := D_ed) (t := P_c.oneSkeleton.edgeFinset) (g := fun p ↦ s(p.1, p.2))
        (f := fun p ↦ edgeFoot p.1.1 p.2.1)
        (fun p hp ↦ P_c.oneSkeleton.mem_edgeFinset.mpr
          (P_c.oneSkeleton.mem_edgeSet.mpr (Finset.mem_filter.mp hp).2))
      rw [← hfib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      induction e using Sym2.ind with
      | _ a b =>
        have hadj_ab : P_c.oneSkeleton.Adj a b :=
          P_c.oneSkeleton.mem_edgeSet.mp (P_c.oneSkeleton.mem_edgeFinset.mp he)
        have hab_ne : a ≠ b := hadj_ab.ne
        have hfib_eq : D_ed.filter (fun p ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
          ext ⟨x, y⟩
          simp only [D_ed, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ by
            rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨hadj_ab, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨hadj_ab.symm, Or.inr ⟨rfl, rfl⟩⟩⟩
        rw [hfib_eq, Finset.sum_pair (fun h ↦ hab_ne (Prod.mk.inj h).1)]
        dsimp [F_lift]
        rw [(edgeFoot_props b.1 a.1).1, two_smul]
    -- Pull `∑ u, ∑ v` back to `AntiprismVert L` and use `edgeFoot_of_tangent_norms`:
    suffices hdir0 :
        (∑ u : AntiprismVert L,
          ∑ v ∈ (Finset.univ : Finset (AntiprismVert L)).filter
              (fun v ↦ P_c.oneSkeleton.Adj (eV u) (eV v)),
            ((canAntiprismT L v.1.1 / (canAntiprismT L u.1.1 + canAntiprismT L v.1.1)) •
                canAntiprismPos L u +
              (canAntiprismT L u.1.1 / (canAntiprismT L u.1.1 + canAntiprismT L v.1.1)) •
                canAntiprismPos L v)) = 0 by
      have hpull :
          (∑ u : P_c.Vertex, ∑ v ∈ P_c.oneSkeleton.neighborFinset u, edgeFoot u.1 v.1) =
          ∑ u : AntiprismVert L,
            ∑ v ∈ (Finset.univ : Finset (AntiprismVert L)).filter
                (fun v ↦ P_c.oneSkeleton.Adj (eV u) (eV v)),
              ((canAntiprismT L v.1.1 / (canAntiprismT L u.1.1 + canAntiprismT L v.1.1)) •
                  canAntiprismPos L u +
                (canAntiprismT L u.1.1 / (canAntiprismT L u.1.1 + canAntiprismT L v.1.1)) •
                  canAntiprismPos L v) := by
        rw [← eV.sum_comp]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        apply Finset.sum_bij (fun v _ ↦ eV.symm v)
        · intro v hv
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by
            simpa using (P_c.oneSkeleton.mem_neighborFinset (eV u) v).mp hv⟩
        · intro v₁ _ v₂ _ h; exact eV.symm.injective h
        · intro v' hv'
          exact ⟨eV v', (P_c.oneSkeleton.mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hv').2,
            eV.symm_apply_apply v'⟩
        · intro v hv
          have hadj_uv : P_c.oneSkeleton.Adj (eV u) (eV (eV.symm v)) := by
            simpa using (P_c.oneSkeleton.mem_neighborFinset (eV u) v).mp hv
          have hf := edgeFoot_of_tangent_norms (u := canAntiprismPos L u)
            (v := canAntiprismPos L (eV.symm v)) (r := 1)
            (a := canAntiprismT L u.1.1) (b := canAntiprismT L (eV.symm v).1.1)
            zero_lt_one (hRT_pos _).2 (hRT_pos _).2
            (by rw [one_pow, one_mul]; exact hnorm_v u)
            (by rw [one_pow, one_mul]; exact hnorm_v (eV.symm v))
            (by rw [one_pow, one_mul]; exact hinner_adj u (eV.symm v) hadj_uv)
          have hv_val : v.1 = canAntiprismPos L (eV.symm v) := by
            rw [← heV_val (eV.symm v), eV.apply_symm_apply]
          rw [heV_val u, hv_val]
          exact hf.2.1
      rw [hpull, hdir0] at h2sum
      exact (smul_eq_zero.mp h2sum).resolve_left (by norm_num)
    exact canonicalStackedAntiprism_zero_weighted_sum L hL
      (fun u v ↦ P_c.oneSkeleton.Adj (eV u) (eV v))
      (fun u v ↦ P_c.oneSkeleton.adj_comm _ _)
      hadj_iff
  exact ⟨h0_int, hSimp, hcard_V_eq, hcard_F_eq, ⟨iso_std⟩,
    ⟨eV, heV_val, fun u v h ↦ ⟨hnorm_v u, hnorm_v v, hinner_adj u v h⟩⟩,
    hedge_all, hbalance⟩

/-- Unconditional `CanonicalMidsphere3` witness (`c = 0`, `r_mid = 1`) for
`canonicalStackedAntiprism L hL` (`3 ≤ L`). -/
def canonicalStackedAntiprism_midsphere (L : ℕ) (hL : 3 ≤ L) :
    CanonicalMidsphere3 (canonicalStackedAntiprism L hL) where
  P_can := canonicalStackedAntiprism L hL
  iso := SimpleGraph.Iso.refl
  c := 0
  c_mem_interior := (canonicalStackedAntiprism_tangency_and_balance L hL).1
  r_mid := 1
  r_mid_pos := zero_lt_one
  tangencyPoint := Sym2.lift ⟨fun u v ↦ edgeFoot u.1 v.1, fun u v ↦ (edgeFoot_props u.1 v.1).1⟩
  tangency_mem_sphere := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      exact ((canonicalStackedAntiprism_tangency_and_balance L hL).2.2.2.2.2.2.1
        ((canonicalStackedAntiprism L hL).oneSkeleton.mem_edgeSet.mp he)).2.1
  tangency_on_edge_line_orth := by
    intro u v hadj
    obtain ⟨_, _, haff, horth⟩ :=
      (canonicalStackedAntiprism_tangency_and_balance L hL).2.2.2.2.2.2.1 hadj
    exact ⟨haff, by simpa only [Sym2.lift_mk, sub_zero] using horth⟩
  centroid_balanced := by
    simpa only [sub_zero] using
      (canonicalStackedAntiprism_tangency_and_balance L hL).2.2.2.2.2.2.2

/-- Unconditional `CanonicalMidsphere3` witness (`c = 0`, `r_mid = 1`) for the paraboloid
`stackedAntiprism L hL` (`3 ≤ L`) via `canonicalStackedAntiprism L hL`. -/
def stackedAntiprism_canonicalMidsphere (L : ℕ) (hL : 3 ≤ L) :
    CanonicalMidsphere3 (stackedAntiprism L hL) where
  P_can := canonicalStackedAntiprism L hL
  iso := Classical.choice (canonicalStackedAntiprism_tangency_and_balance L hL).2.2.2.2.1
  c := 0
  c_mem_interior := (canonicalStackedAntiprism_tangency_and_balance L hL).1
  r_mid := 1
  r_mid_pos := zero_lt_one
  tangencyPoint := Sym2.lift ⟨fun u v ↦ edgeFoot u.1 v.1, fun u v ↦ (edgeFoot_props u.1 v.1).1⟩
  tangency_mem_sphere := (canonicalStackedAntiprism_midsphere L hL).tangency_mem_sphere
  tangency_on_edge_line_orth :=
    (canonicalStackedAntiprism_midsphere L hL).tangency_on_edge_line_orth
  centroid_balanced := (canonicalStackedAntiprism_midsphere L hL).centroid_balanced

-- tier: T1
theorem canonicalStackedAntiprism_hasEdgeSegmentTangency (L : ℕ) (hL : 3 ≤ L) :
    (canonicalStackedAntiprism_midsphere L hL).HasEdgeSegmentTangency ∧
    (stackedAntiprism_canonicalMidsphere L hL).HasEdgeSegmentTangency := by
  have hseg : (canonicalStackedAntiprism_midsphere L hL).HasEdgeSegmentTangency :=
    fun u v hadj ↦ openSegment_subset_segment ℝ u.1 v.1
      (((canonicalStackedAntiprism_tangency_and_balance L hL).2.2.2.2.2.2.1 hadj).1)
  exact ⟨hseg, hseg⟩

-- tier: T2
/-- **Closed-Form Certification of `canonicalStackedAntiprism L` (`ALERT-7`,
`AlexandrovSpectralPolytopes-V7-2026.tex` L1490–1497 & Table 4)**:
for all `3 ≤ L`, `C := canonicalStackedAntiprism_midsphere L hL` satisfies `HasEdgeSegmentTangency`,
`IsSimplicialPolytope C.P_can`, `Fintype.card Vertex = 3 * L`, `maxDegree = 6`, spheroid equation
`(v 0 ^ 2 + v 1 ^ 2) / 4 + v 2 ^ 2 = 1`, exact tangent lengths `t_ℓ = √3 / cosh u_ℓ`, AND BOTH
parity-dependent exact formulas:
- **Odd `L`**: `C.canCircumradius = 2` and
  `C.canPackingDistortion = Real.cosh (((L : ℝ) - 1) * Real.log (Real.sqrt 3 + Real.sqrt 2))`;
- **Even `L`**: `C.canCircumradius = Real.sqrt 2` and
  `C.canPackingDistortion = ((Real.sqrt 3 + Real.sqrt 2) ^ (L - 1) +
    (Real.sqrt 3 - Real.sqrt 2) ^ (L - 1)) / (2 * Real.sqrt 3)`. -/
theorem thm_canonical_stacked_antiprism_closed_form (L : ℕ) (hL : 3 ≤ L) :
    let P_c := canonicalStackedAntiprism L hL
    let C := canonicalStackedAntiprism_midsphere L hL
    C.HasEdgeSegmentTangency ∧
    IsSimplicialPolytope P_c ∧
    Fintype.card P_c.Vertex = 3 * L ∧
    Fintype.card P_c.Facet = 6 * L - 4 ∧
    P_c.oneSkeleton.maxDegree = 6 ∧
    (∀ v : P_c.Vertex, (v.1 0 ^ 2 + v.1 1 ^ 2) / 4 + v.1 2 ^ 2 = 1) ∧
    C.canTangentMin =
      Real.sqrt 3 / Real.cosh (((L : ℝ) - 1) * Real.log (Real.sqrt 3 + Real.sqrt 2)) ∧
    (Odd L →
      C.canCircumradius = 2 ∧
      C.canPackingDistortion =
        Real.cosh (((L : ℝ) - 1) * Real.log (Real.sqrt 3 + Real.sqrt 2))) ∧
    (Even L →
      C.canCircumradius = Real.sqrt 2 ∧
      C.canPackingDistortion =
        ((Real.sqrt 3 + Real.sqrt 2) ^ (L - 1) +
          (Real.sqrt 3 - Real.sqrt 2) ^ (L - 1)) / (2 * Real.sqrt 3)) := by
  dsimp only
  set P_c := canonicalStackedAntiprism L hL
  set C := canonicalStackedAntiprism_midsphere L hL
  obtain ⟨_, hSimp, hcardV, hcardF, ⟨iso_std⟩, ⟨eV, heV_val, _⟩, _, _⟩ :=
    canonicalStackedAntiprism_tangency_and_balance L hL
  obtain ⟨_, hstep_pos, _, _, hRT_pos, _, _, _, _, _, _⟩ :=
    canAntiprism_hyperbolic_props L hL
  have hseg := (canonicalStackedAntiprism_hasEdgeSegmentTangency L hL).1
  -- `maxDegree = 6` transferred from `stackedAntiprism L hL`:
  have hdeg6 : P_c.oneSkeleton.maxDegree = 6 := by
    have hm_iso := (spectralGapRW_le_two_and_iso P_c (by decide)).2
      (stackedAntiprism L hL) (by decide) iso_std
    rw [hm_iso.2.1]
    exact (stackedAntiprism_combinatorics L hL).2.2.2.2.2.2.1
  -- Spheroid identity `(x^2 + y^2) / 4 + z^2 = 1` and
  -- `canTangentLen (eV v) = canAntiprismT L v.1.1`:
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hspheroid : ∀ v : P_c.Vertex, (v.1 0 ^ 2 + v.1 1 ^ 2) / 4 + v.1 2 ^ 2 = 1 := by
    intro v
    set w := eV.symm v
    have hv_eq : v.1 = canAntiprismPos L w := by rw [← heV_val w, eV.apply_symm_apply]
    rw [hv_eq]
    have hhex1 : (hexVec (antiprismAng w.1.1 w.2) 0) ^ 2 +
        (hexVec (antiprismAng w.1.1 w.2) 1) ^ 2 = 1 := by
      generalize antiprismAng w.1.1 w.2 = a_idx
      fin_cases a_idx <;> simp [hexVec] <;> ring_nf <;> norm_num [hs3]
    change (((canAntiprismR L w.1.1 * (hexVec (antiprismAng w.1.1 w.2)) 0) ^ 2 +
        (canAntiprismR L w.1.1 * (hexVec (antiprismAng w.1.1 w.2)) 1) ^ 2) / 4 +
        canAntiprismZ L w.1.1 ^ 2) = 1
    have hxy : ((canAntiprismR L w.1.1 * (hexVec (antiprismAng w.1.1 w.2)) 0) ^ 2 +
        (canAntiprismR L w.1.1 * (hexVec (antiprismAng w.1.1 w.2)) 1) ^ 2) / 4 =
        canAntiprismR L w.1.1 ^ 2 / 4 := by
      linear_combination (canAntiprismR L w.1.1 ^ 2 / 4) * hhex1
    rw [hxy]
    dsimp [canAntiprismR, canAntiprismZ]
    set u := canAntiprismU L w.1.1
    have hc := Real.cosh_pos u
    rw [Real.tanh_eq_sinh_div_cosh]
    have hch := Real.cosh_sq_sub_sinh_sq u
    field_simp [hc.ne']
    linarith
  have htan_eq : ∀ w : AntiprismVert L, C.canTangentLen (eV w) = canAntiprismT L w.1.1 := by
    intro w
    -- Pick neighbor `(w.1, triNext3 w.2)`? Wait: `C.sq_canTangentLen (eV w)` gives
    -- `C.canVertexNormRatio (eV w) ^ 2 = 1 + C.canTangentLen (eV w) ^ 2`!
    have hsq_c := C.sq_canTangentLen (eV w)
    have hRv_sq : C.canVertexNormRatio (eV w) ^ 2 = ‖canAntiprismPos L w‖ ^ 2 := by
      dsimp [CanonicalMidsphere3.canVertexNormRatio, C, canonicalStackedAntiprism_midsphere]
      rw [dist_zero_right, div_one, heV_val w]
    have hnorm_w : ‖canAntiprismPos L w‖ ^ 2 = 1 + canAntiprismT L w.1.1 ^ 2 := by
      have hsp := hspheroid (eV w)
      rw [heV_val w] at hsp
      have hn3 : ‖canAntiprismPos L w‖ ^ 2 =
          (canAntiprismPos L w) 0 ^ 2 + (canAntiprismPos L w) 1 ^ 2 +
            (canAntiprismPos L w) 2 ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]; simp [sq]
      have hz_def : (canAntiprismPos L w) 2 = Real.tanh (canAntiprismU L w.1.1) := rfl
      have ht_sq : canAntiprismT L w.1.1 ^ 2 = 3 * (1 - Real.tanh (canAntiprismU L w.1.1) ^ 2) := by
        dsimp [canAntiprismT]
        set u := canAntiprismU L w.1.1
        have hc := Real.cosh_pos u
        rw [div_pow, hs3, Real.tanh_eq_sinh_div_cosh, div_pow]
        have hch := Real.cosh_sq_sub_sinh_sq u
        field_simp [hc.ne']
        linarith
      rw [hz_def] at hsp hn3
      linarith
    have hsq_eq : C.canTangentLen (eV w) ^ 2 = canAntiprismT L w.1.1 ^ 2 := by linarith
    exact (sq_eq_sq₀ (C.canTangentLen_pos _).le (hRT_pos _).2.le).mp hsq_eq
  -- Monotonicity of `Real.cosh` on `[0, ∞)`: `0 ≤ a ≤ b → cosh a ≤ cosh b`:
  have hcosh_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → Real.cosh a ≤ Real.cosh b := by
    intro a b ha hab
    rw [Real.cosh_eq, Real.cosh_eq]
    have hea : 1 ≤ Real.exp a := Real.one_le_exp ha
    have heab : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
    have hpos_a : 0 < Real.exp a := Real.exp_pos a
    have hpos_b : 0 < Real.exp b := Real.exp_pos b
    rw [Real.exp_neg, Real.exp_neg]
    have hdiff : (Real.exp b + (Real.exp b)⁻¹) - (Real.exp a + (Real.exp a)⁻¹) =
        (Real.exp b - Real.exp a) * (Real.exp a * Real.exp b - 1) /
          (Real.exp a * Real.exp b) := by
      field_simp [hpos_a.ne', hpos_b.ne']; ring
    have hab1 : 1 ≤ Real.exp a * Real.exp b := one_le_mul_of_one_le_of_one_le hea (hea.trans heab)
    have hnn : 0 ≤ (Real.exp b - Real.exp a) * (Real.exp a * Real.exp b - 1) /
        (Real.exp a * Real.exp b) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    linarith
  -- Step 1: `C.canTangentMin = √3 / cosh((L - 1) * log(√3 + √2))`:
  set U_max := ((L : ℝ) - 1) * Real.log (Real.sqrt 3 + Real.sqrt 2)
  have hu0_abs : |canAntiprismU L 0| = U_max := by
    have hu0 : canAntiprismU L 0 = -U_max := by
      dsimp [canAntiprismU, canAntiprismStep, U_max]; ring
    have hU_pos : 0 ≤ U_max := by
      have hL3 : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      have hlog_pos : 0 < Real.log (Real.sqrt 3 + Real.sqrt 2) := by
        dsimp [canAntiprismStep] at hstep_pos; linarith
      exact mul_nonneg (by linarith) hlog_pos.le
    rw [hu0, abs_neg, abs_of_nonneg hU_pos]
  have hu_le_max : ∀ m : Fin L, |canAntiprismU L m.1| ≤ U_max := by
    intro m
    have hlog_nn : 0 ≤ canAntiprismStep := hstep_pos.le
    dsimp [canAntiprismU]
    rw [abs_mul, abs_of_nonneg hlog_nn]
    have hm_lo : (0 : ℝ) ≤ (m.1 : ℝ) := Nat.cast_nonneg m.1
    have hm_hi : (m.1 : ℝ) ≤ (L : ℝ) - 1 := by
      have : m.1 + 1 ≤ L := m.2
      have hr : (m.1 : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast this
      linarith
    have habs_m : |(m.1 : ℝ) - ((L : ℝ) - 1) / 2| ≤ ((L : ℝ) - 1) / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    calc |(m.1 : ℝ) - ((L : ℝ) - 1) / 2| * canAntiprismStep
        ≤ (((L : ℝ) - 1) / 2) * canAntiprismStep :=
          mul_le_mul_of_nonneg_right habs_m hlog_nn
      _ = U_max := by dsimp [canAntiprismStep, U_max]; ring
  have ht_min_eq : C.canTangentMin = Real.sqrt 3 / Real.cosh U_max := by
    apply le_antisymm
    · have hle := C.canTangentMin_le (eV (⟨0, by omega⟩, 0))
      rw [htan_eq] at hle
      refine hle.trans_eq ?_
      dsimp [canAntiprismT]
      rw [← Real.cosh_abs, hu0_abs]
    · obtain ⟨v_m, hvm⟩ := C.exists_eq_canTangentMin
      rw [← hvm, ← eV.apply_symm_apply v_m, htan_eq]
      dsimp [canAntiprismT]
      rw [← Real.cosh_abs (canAntiprismU L (eV.symm v_m).1.1)]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg 3)
        (Real.cosh_pos _)
        (hcosh_mono (abs_nonneg _) (hu_le_max (eV.symm v_m).1))
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  -- Step 2: Odd `L` (`L = 2 k + 1`):
  have hodd_case : Odd L →
      C.canCircumradius = 2 ∧ C.canPackingDistortion = Real.cosh U_max := by
    rintro ⟨k, rfl⟩
    have hk_lt : k < 2 * k + 1 := by omega
    have huk_0 : canAntiprismU (2 * k + 1) k = 0 := by
      dsimp [canAntiprismU]; push_cast; ring
    have ht_max_eq : C.canTangentMax = Real.sqrt 3 := by
      apply le_antisymm
      · obtain ⟨v_M, hvM⟩ := C.exists_eq_canTangentMax
        rw [← hvM, ← eV.apply_symm_apply v_M, htan_eq]
        dsimp [canAntiprismT]
        have hc_ge1 : 1 ≤ Real.cosh (canAntiprismU (2 * k + 1) (eV.symm v_M).1.1) :=
          Real.one_le_cosh _
        exact div_le_self (Real.sqrt_nonneg 3) hc_ge1
      · have hge := C.le_canTangentMax (eV (⟨k, hk_lt⟩, 0))
        rw [htan_eq] at hge
        dsimp [canAntiprismT] at hge
        rwa [huk_0, Real.cosh_zero, div_one] at hge
    have hR_eq : C.canCircumradius = 2 := by
      have hsq := C.canCircumradius_sq_eq
      rw [ht_max_eq, hs3] at hsq
      exact (sq_eq_sq₀ C.canCircumradius_pos.le (by norm_num)).mp (by linarith)
    have hτ_eq : C.canPackingDistortion = Real.cosh U_max := by
      dsimp [CanonicalMidsphere3.canPackingDistortion]
      rw [ht_max_eq, ht_min_eq]
      field_simp [hsq3_pos.ne', (Real.cosh_pos U_max).ne']
    exact ⟨hR_eq, hτ_eq⟩
  -- Step 3: Even `L` (`Even L`, `L = k + k` with `2 ≤ k`):
  have heven_case : Even L →
      C.canCircumradius = Real.sqrt 2 ∧
      C.canPackingDistortion =
        ((Real.sqrt 3 + Real.sqrt 2) ^ (L - 1) +
          (Real.sqrt 3 - Real.sqrt 2) ^ (L - 1)) / (2 * Real.sqrt 3) := by
    rintro ⟨k, hk_add⟩
    have hk_ge2 : 2 ≤ k := by omega
    have hk_lt : k < L := by omega
    set log_s := Real.log (Real.sqrt 3 + Real.sqrt 2)
    have hlog_pos : 0 < log_s := by
      dsimp [canAntiprismStep] at hstep_pos; dsimp [log_s]; linarith
    have hs32_pos : 0 < Real.sqrt 3 + Real.sqrt 2 := by positivity
    have hs32_inv : (Real.sqrt 3 + Real.sqrt 2)⁻¹ = Real.sqrt 3 - Real.sqrt 2 := by
      refine inv_eq_of_mul_eq_one_right ?_
      have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (Real.sqrt 3 + Real.sqrt 2) * (Real.sqrt 3 - Real.sqrt 2)
          = Real.sqrt 3 ^ 2 - Real.sqrt 2 ^ 2 := by ring
        _ = 1 := by rw [hs3, hs2_sq]; norm_num
    have hcosh_log : Real.cosh log_s = Real.sqrt 3 := by
      rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hs32_pos, hs32_inv]
      ring
    have huk_eq : canAntiprismU L k = log_s := by
      dsimp [canAntiprismU, canAntiprismStep, log_s]
      have hL_2k : (L : ℝ) = 2 * (k : ℝ) := by rw [hk_add]; push_cast; ring
      rw [hL_2k]; ring
    have hu_ge_log : ∀ m : Fin L, log_s ≤ |canAntiprismU L m.1| := by
      intro m
      have hodd_diff : (1 : ℝ) ≤ |2 * (m.1 : ℝ) - ((L : ℝ) - 1)| := by
        have hne0 : (2 * (m.1 : ℤ) - (2 * (k : ℤ) - 1) : ℤ) ≠ 0 := by omega
        have habs_ge1 : (1 : ℝ) ≤ |((2 * (m.1 : ℤ) - (2 * (k : ℤ) - 1) : ℤ) : ℝ)| := by
          rw [← Int.cast_abs]
          exact_mod_cast Int.one_le_abs hne0
        have hint : ((2 * (m.1 : ℤ) - (2 * (k : ℤ) - 1) : ℤ) : ℝ) =
            2 * (m.1 : ℝ) - ((L : ℝ) - 1) := by
          have hL2k : (L : ℝ) = 2 * (k : ℝ) := by rw [hk_add]; push_cast; ring
          rw [hL2k]; push_cast; ring
        rwa [hint] at habs_ge1
      have hu_rew : canAntiprismU L m.1 = (2 * (m.1 : ℝ) - ((L : ℝ) - 1)) * log_s := by
        dsimp [canAntiprismU, canAntiprismStep, log_s]; ring
      rw [hu_rew, abs_mul, abs_of_pos hlog_pos]
      nlinarith
    have ht_max_eq : C.canTangentMax = 1 := by
      apply le_antisymm
      · obtain ⟨v_M, hvM⟩ := C.exists_eq_canTangentMax
        rw [← hvM, ← eV.apply_symm_apply v_M, htan_eq]
        dsimp [canAntiprismT]
        rw [← Real.cosh_abs, ← hcosh_log]
        exact (div_le_one (Real.cosh_pos _)).mpr
          (hcosh_mono hlog_pos.le (hu_ge_log (eV.symm v_M).1))
      · have hge := C.le_canTangentMax (eV (⟨k, hk_lt⟩, 0))
        rw [htan_eq] at hge
        dsimp [canAntiprismT] at hge
        rwa [huk_eq, hcosh_log, div_self hsq3_pos.ne'] at hge
    have hR_eq : C.canCircumradius = Real.sqrt 2 := by
      have hsq := C.canCircumradius_sq_eq
      rw [ht_max_eq] at hsq
      have h2 : C.canCircumradius ^ 2 = Real.sqrt 2 ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; linarith
      exact (sq_eq_sq₀ C.canCircumradius_pos.le (Real.sqrt_nonneg 2)).mp h2
    have hcosh_Umax : Real.cosh U_max =
        ((Real.sqrt 3 + Real.sqrt 2) ^ (L - 1) +
          (Real.sqrt 3 - Real.sqrt 2) ^ (L - 1)) / 2 := by
      have hU_nat : U_max = ((L - 1 : ℕ) : ℝ) * log_s := by
        dsimp [U_max, log_s]
        rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
      have hexp_pos_pow : Real.exp U_max = (Real.sqrt 3 + Real.sqrt 2) ^ (L - 1) := by
        rw [hU_nat, mul_comm, Real.exp_mul, Real.exp_log hs32_pos, Real.rpow_natCast]
      have hexp_neg_pow : Real.exp (-U_max) = (Real.sqrt 3 - Real.sqrt 2) ^ (L - 1) := by
        rw [Real.exp_neg, hexp_pos_pow, ← inv_pow, hs32_inv]
      rw [Real.cosh_eq, hexp_pos_pow, hexp_neg_pow]
    have hτ_eq : C.canPackingDistortion =
        ((Real.sqrt 3 + Real.sqrt 2) ^ (L - 1) +
          (Real.sqrt 3 - Real.sqrt 2) ^ (L - 1)) / (2 * Real.sqrt 3) := by
      dsimp [CanonicalMidsphere3.canPackingDistortion]
      rw [ht_max_eq, ht_min_eq, hcosh_Umax]
      field_simp [hsq3_pos.ne']
    exact ⟨hR_eq, hτ_eq⟩
  exact ⟨hseg, hSimp, hcardV, hcardF, hdeg6, hspheroid, ht_min_eq, hodd_case, heven_case⟩

end CanonicalStackedAntiprism


/-! ### 4. Antiprism-Tentacle Triangulations (`antiprismTentacle`,
`thm_antiprism_tentacle_fast_mixing_unbounded_tau`) -/

section AntiprismTentacles

-- tier: T1
private lemma vandermonde_quad_zero {a b c x₁ x₂ x₃ : ℝ}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃)
    (e1 : a + b * x₁ + c * x₁ ^ 2 = 0)
    (e2 : a + b * x₂ + c * x₂ ^ 2 = 0)
    (e3 : a + b * x₃ + c * x₃ ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hc_prod : c * ((x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁)) = 0 := by
    linear_combination -((x₂ - x₃) * e1 + (x₃ - x₁) * e2 + (x₁ - x₂) * e3)
  have hd_ne : (x₁ - x₂) * (x₂ - x₃) * (x₃ - x₁) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h23))
      (sub_ne_zero.mpr h13.symm)
  have hc0 : c = 0 := (mul_eq_zero.mp hc_prod).resolve_right hd_ne
  rw [hc0, zero_mul, add_zero] at e1 e2
  have hb_prod : b * (x₁ - x₂) = 0 := by linear_combination e1 - e2
  have hb0 : b = 0 := (mul_eq_zero.mp hb_prod).resolve_right (sub_ne_zero.mpr h12)
  rw [hb0, zero_mul, add_zero] at e1
  exact ⟨e1, hb0, hc0⟩

-- tier: T1
private lemma collinear_of_eucCross3_eq_zero {u v : Euc 3} (hu : u ≠ 0)
    (hc : eucCross3 u v = 0) :
    v = (⟪u, v⟫ / ‖u‖ ^ 2) • u := by
  have hin3 : ∀ a b : Euc 3, ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := fun a b ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
  have hn3 : ∀ a : Euc 3, ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := fun a ↦ by
    rw [← real_inner_self_eq_norm_sq, hin3]; ring
  have hu2_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu)
  have hc0 := congrArg (fun w : Euc 3 ↦ w 0) hc
  have hc1 := congrArg (fun w : Euc 3 ↦ w 1) hc
  have hc2 := congrArg (fun w : Euc 3 ↦ w 2) hc
  simp only [eucCross3, PiLp.zero_apply, Matrix.cons_val_zero, vec3_val_one, vec3_val_two]
    at hc0 hc1 hc2
  set d : Euc 3 := ‖u‖ ^ 2 • v - ⟪u, v⟫ • u
  have hd_norm : ‖d‖ ^ 2 = 0 := by
    rw [hn3 d]
    dsimp [d]
    rw [hin3 u v, hn3 u]
    have hlagr :
        ((u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * v 0 - (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * u 0) ^ 2 +
          ((u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * v 1 - (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * u 1) ^ 2 +
          ((u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * v 2 - (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) * u 2) ^ 2 =
        (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) *
          ((u 1 * v 2 - u 2 * v 1) ^ 2 + (u 2 * v 0 - u 0 * v 2) ^ 2 +
            (u 0 * v 1 - u 1 * v 0) ^ 2) := by
      ring
    rw [hlagr, hc0, hc1, hc2]; ring
  have hd0 : d = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hd_norm)
  have h1 : ‖u‖ ^ 2 • v = ⟪u, v⟫ • u := sub_eq_zero.mp hd0
  have hm := congrArg ((‖u‖ ^ 2)⁻¹ • ·) h1
  rwa [inv_smul_smul₀ hu2_pos.ne', smul_smul, ← div_eq_inv_mul] at hm

-- tier: T2
/-- **Closed-Triangulation Exhaustion on $3$-Polytopes**:
if `S ⊆ Q.facets` is a nonempty collection of triangular facets (`F.vertices.card = 3`, with all
$3$ vertex pairs adjacent in `Q.oneSkeleton`) such that every edge `{u, v}` of every `F ∈ S` also
lies in another facet `F' ∈ S` (`F' ≠ F`), then `S = Q.facets` and `IsSimplicialPolytope Q`. -/
theorem facets_eq_of_edge_closed_triangles (Q : ConvexPolytope 3)
    (S : Finset Q.Facet) (hS_sub : S ⊆ Q.facets) (hS_ne : S.Nonempty)
    (h3 : ∀ F ∈ S, F.vertices.card = 3 ∧
      ∀ u ∈ F.vertices, ∀ v ∈ F.vertices, u ≠ v → Q.oneSkeleton.Adj u v)
    (htwin : ∀ F ∈ S, ∀ u ∈ F.vertices, ∀ v ∈ F.vertices, u ≠ v →
      ∃ F' ∈ S, F' ≠ F ∧ u ∈ F'.vertices ∧ v ∈ F'.vertices) :
    S = Q.facets ∧ IsSimplicialPolytope Q := by
  have hS_eq : S = Q.facets := by
    by_contra hne_S
    have hsdiff_ne : (Q.facets \ S).Nonempty :=
      Finset.sdiff_nonempty.mpr fun h ↦ hne_S (Finset.Subset.antisymm hS_sub h)
    obtain ⟨F₀, hF₀_S⟩ := hS_ne
    obtain ⟨G₀, hG₀_sd⟩ := hsdiff_ne
    obtain ⟨c_int, hc_int⟩ := Q.interior_nonempty
    -- Step A: Every intersection `F.carrier ∩ G.carrier` (`F ∈ S`, `G ∈ Q.facets \ S`)
    -- lies inside `Q.vertices`:
    have hinter_verts : ∀ F ∈ S, ∀ G ∈ Q.facets \ S, ∀ x : Euc 3,
        x ∈ F.carrier → x ∈ G.carrier → x ∈ Q.vertices := by
      intro F hF G hG x hxF hxG
      have hG_not : G ∉ S := (Finset.mem_sdiff.mp hG).2
      rw [F.carrier_eq_convexHull_vertices, convexHull_eq] at hxF
      obtain ⟨ι, s_f, w, q_f, hw₀, hw₁, hq_mem, hx_cm⟩ := hxF
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw₁] at hx_cm
      obtain ⟨ℓ_G, hℓ_G⟩ := G.isExposed G.nonempty
      have hx_max : ∀ y ∈ Q.carrier, ℓ_G y ≤ ℓ_G x := (hℓ_G ▸ hxG).2
      have hpos_in_FG : ∀ i ∈ s_f, 0 < w i →
          ∃ u ∈ F.vertices, u ∈ G.vertices ∧ q_f i = u.1 := by
        intro i hi hwi
        obtain ⟨u, huF, hu_eq⟩ := hq_mem i hi
        refine ⟨u, huF, ?_, hu_eq.symm⟩
        rw [G.mem_vertices_iff, hℓ_G]
        refine ⟨u.2.1, fun y hy ↦ ?_⟩
        by_contra hlt_y
        push Not at hlt_y
        have hlt_u : ℓ_G (q_f i) < ℓ_G x := hu_eq ▸ (hlt_y.trans_le (hx_max y hy))
        have hsum_lt : (∑ j ∈ s_f, w j * ℓ_G (q_f j)) < ∑ j ∈ s_f, w j * ℓ_G x := by
          refine Finset.sum_lt_sum (fun j hj ↦ ?_) ⟨i, hi, mul_lt_mul_of_pos_left hlt_u hwi⟩
          obtain ⟨uj, _, huj_eq⟩ := hq_mem j hj
          exact mul_le_mul_of_nonneg_left (huj_eq ▸ hx_max uj.1 uj.2.1) (hw₀ j hj)
        have hsum_eq : (∑ j ∈ s_f, w j * ℓ_G (q_f j)) = ℓ_G x := by
          rw [← hx_cm, map_sum]; simp [map_smul, smul_eq_mul]
        rw [← Finset.sum_mul, hw₁, one_mul, hsum_eq] at hsum_lt
        exact lt_irrefl _ hsum_lt
      obtain ⟨i₀, hi₀, hwi₀_ne⟩ :=
        Finset.exists_ne_zero_of_sum_ne_zero (by rw [hw₁]; exact one_ne_zero)
      have hwi₀ : 0 < w i₀ := lt_of_le_of_ne (hw₀ i₀ hi₀) (Ne.symm hwi₀_ne)
      obtain ⟨u₀, hu₀F, hu₀G, hq₀_eq⟩ := hpos_in_FG i₀ hi₀ hwi₀
      have hall_eq_u₀ : ∀ j ∈ s_f, 0 < w j → q_f j = u₀.1 := by
        intro j hj hwj
        obtain ⟨uj, hujF, hujG, hqj_eq⟩ := hpos_in_FG j hj hwj
        by_cases huv : uj = u₀
        · rw [hqj_eq, huv]
        · exfalso
          have hadj : Q.oneSkeleton.Adj uj u₀ := (h3 F hF).2 uj hujF u₀ hu₀F huv
          obtain ⟨F', hF'_S, hF'_ne, hujF', hu₀F'⟩ := htwin F hF uj hujF u₀ hu₀F huv
          have hFG : F ≠ G := fun h ↦ hG_not (h ▸ hF)
          have hF'G : F' ≠ G := fun h ↦ hG_not (h ▸ hF'_S)
          set E_uv := Q.facets.filter (fun H : Q.Facet ↦ uj ∈ H.vertices ∧ u₀ ∈ H.vertices)
          have hsub3 : ({F, F', G} : Finset Q.Facet) ⊆ E_uv := by
            intro H hH
            rcases Finset.mem_insert.mp hH with rfl | h1
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hujF, hu₀F⟩
            · rcases Finset.mem_insert.mp h1 with rfl | h2
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hujF', hu₀F'⟩
              · rw [Finset.mem_singleton.mp h2]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hujG, hu₀G⟩
          have hc3 : ({F, F', G} : Finset Q.Facet).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hF'_ne.symm, hFG]),
              Finset.card_pair hF'G]
          have hc_le := Finset.card_le_card hsub3
          rw [hc3, dim3_edge_incident_facets_card Q hadj] at hc_le
          omega
      have hx_eq_u₀ : x = u₀.1 := by
        rw [← hx_cm]
        calc ∑ j ∈ s_f, w j • q_f j
            = ∑ j ∈ s_f, w j • u₀.1 := Finset.sum_congr rfl fun j hj ↦ by
                rcases (hw₀ j hj).eq_or_lt with h0 | hp
                · simp [← h0]
                · rw [hall_eq_u₀ j hj hp]
          _ = u₀.1 := by rw [← Finset.sum_smul, hw₁, one_smul]
      rw [hx_eq_u₀]
      exact u₀.2
    -- Step B: Every facet `H : Q.Facet` has at least `2` vertices, hence a point in
    -- `H.carrier \ Q.vertices`:
    have hex_nonvert : ∀ H : Q.Facet, ∃ b ∈ H.carrier, b ∉ Q.vertices := by
      intro H
      have hcard_ge2 : 2 ≤ H.vertices.card := by
        by_contra hlt2
        obtain ⟨u₀, hu₀⟩ := H.vertices_nonempty
        have hfin2 : Module.finrank ℝ (vectorSpan ℝ H.carrier) = 2 := by
          have := H.finrank_add_one; omega
        rw [H.carrier_eq_convexHull_vertices, ← direction_affineSpan, affineSpan_convexHull,
          direction_affineSpan] at hfin2
        have hsing : H.vertices = {u₀} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨hu₀, fun w hw ↦ by
            by_contra hne
            have hle := Finset.card_le_card
              (show ({u₀, w} : Finset Q.Vertex) ⊆ H.vertices by
                intro z hz
                rcases Finset.mem_insert.mp hz with rfl | h1
                · exact hu₀
                · rwa [Finset.mem_singleton.mp h1])
            rw [Finset.card_pair (Ne.symm hne)] at hle
            omega⟩
        rw [hsing, Finset.coe_singleton, Set.image_singleton, vectorSpan_singleton,
          finrank_bot] at hfin2
        omega
      obtain ⟨T2, hT2_sub, hT2_c⟩ := Finset.exists_subset_card_eq hcard_ge2
      obtain ⟨u₁, u₂, hu12, hT2_eq⟩ := Finset.card_eq_two.mp hT2_c
      have hu₁H : u₁ ∈ H.vertices := hT2_sub (by rw [hT2_eq]; simp)
      have hu₂H : u₂ ∈ H.vertices := hT2_sub (by rw [hT2_eq]; simp)
      let b : Euc 3 := (1 / 2 : ℝ) • u₁.1 + (1 / 2 : ℝ) • u₂.1
      refine ⟨b, H.convex ((H.mem_vertices_iff u₁).mp hu₁H) ((H.mem_vertices_iff u₂).mp hu₂H)
        (by norm_num) (by norm_num) (by norm_num), ?_⟩
      intro hb_ext
      have heq := hb_ext.2 u₁.2.1 u₂.2.1 ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
      have hval_eq : u₁.1 = u₂.1 := by
        dsimp [b] at heq
        have h2 := congrArg ((2 : ℝ) • ·) heq
        rw [smul_add, smul_smul, smul_smul] at h2
        norm_num at h2
        exact sub_eq_zero.mp (by
          calc u₁.1 - u₂.1 = (2 : ℝ) • u₁.1 - (u₁.1 + u₂.1) := by module
            _ = 0 := by rw [h2, sub_self])
      exact hu12 (Subtype.ext hval_eq)
    obtain ⟨b_A, hbA_F₀, hbA_nv⟩ := hex_nonvert F₀
    obtain ⟨b_B, hbB_G₀, hbB_nv⟩ := hex_nonvert G₀
    have hbA_fr : b_A ∈ frontier Q.carrier := F₀.subset_frontier hbA_F₀
    have hbB_fr : b_B ∈ frontier Q.carrier := G₀.subset_frontier hbB_G₀
    let H_rad := radialBoundaryHomeomorph Q hc_int one_pos
    set d_A := b_A - c_int
    set d_B := b_B - c_int
    have hd_fr_ne : ∀ z ∈ frontier Q.carrier, z - c_int ≠ 0 := fun z hz h0 ↦
      hz.2 ((sub_eq_zero.mp h0) ▸ hc_int)
    have hdA_ne : d_A ≠ 0 := hd_fr_ne b_A hbA_fr
    have hdB_ne : d_B ≠ 0 := hd_fr_ne b_B hbB_fr
    have hray_not_vert : ∀ {z : Euc 3} (hz_fr : z ∈ frontier Q.carrier)
        (hz_nv : z ∉ Q.vertices) (v : Q.Vertex) {μ : ℝ}, 0 < μ →
        v.1 - c_int ≠ μ • (z - c_int) := by
      intro z hz_fr hz_nv v μ hμ heq
      have hv_fr : v.1 ∈ frontier Q.carrier := Q.vertex_mem_frontier (by decide) v
      have hnz : 0 < ‖z - c_int‖ := norm_pos_iff.mpr (hd_fr_ne z hz_fr)
      have hH_eq : H_rad ⟨v.1, hv_fr⟩ = H_rad ⟨z, hz_fr⟩ := by
        apply Subtype.ext
        rw [coe_radialBoundaryHomeomorph_apply, coe_radialBoundaryHomeomorph_apply]
        dsimp [radialProj]
        rw [one_div, heq, norm_smul, Real.norm_eq_abs, abs_of_pos hμ, mul_inv, smul_smul]
        have hsc : μ⁻¹ * ‖z - c_int‖⁻¹ * μ = 1 / ‖z - c_int‖ := by
          field_simp [hμ.ne', hnz.ne']
        rw [hsc]
      have hv_eq_z : v.1 = z := congrArg Subtype.val (H_rad.injective hH_eq)
      exact hz_nv (hv_eq_z ▸ v.2)
    -- Step C: Moment-curve point `w₀ = ![1, k₀, k₀^2]` avoiding all vertex ray planes:
    set M := 4 * Fintype.card Q.Vertex + 3
    let w_mom (k : Fin M) : Euc 3 := WithLp.toLp 2 ![1, (k.1 : ℝ), (k.1 : ℝ) ^ 2]
    let Bad_par (d : Euc 3) : Finset (Fin M) :=
      Finset.univ.filter (fun k : Fin M ↦ eucCross3 d (w_mom k) = 0)
    have hBad_par_le1 : ∀ {d : Euc 3}, d ≠ 0 → (Bad_par d).card ≤ 1 := by
      intro d hd
      rw [Finset.card_le_one]
      intro k₁ hk₁ k₂ hk₂
      have hc₁ := (Finset.mem_filter.mp hk₁).2
      have hc₂ := (Finset.mem_filter.mp hk₂).2
      have h1_z := congrArg (fun w : Euc 3 ↦ w 2) hc₁
      have h1_y := congrArg (fun w : Euc 3 ↦ w 1) hc₁
      have h2_z := congrArg (fun w : Euc 3 ↦ w 2) hc₂
      simp only [eucCross3, w_mom, PiLp.zero_apply, Matrix.cons_val_zero, vec3_val_one,
        vec3_val_two] at h1_z h1_y h2_z
      have hd0_ne : d 0 ≠ 0 := by
        intro hd0
        rw [hd0, zero_mul] at h1_z h1_y
        have hd1 : d 1 = 0 := by linarith
        have hd2 : d 2 = 0 := by linarith
        exact hd (by ext r; fin_cases r <;> simp [hd0, hd1, hd2])
      have hkeq : (k₁.1 : ℝ) = (k₂.1 : ℝ) :=
        mul_left_cancel₀ hd0_ne (by linarith)
      exact Fin.ext (Nat.cast_injective hkeq)
    let Bad_copl (n : Euc 3) : Finset (Fin M) :=
      if n = 0 then ∅ else Finset.univ.filter (fun k : Fin M ↦ ⟪n, w_mom k⟫ = 0)
    have hBad_copl_le2 : ∀ n : Euc 3, (Bad_copl n).card ≤ 2 := by
      intro n
      dsimp [Bad_copl]
      split_ifs with hn0
      · simp
      · by_contra hgt2
        obtain ⟨S3, hS3_sub, hS3_c⟩ := Finset.exists_subset_card_eq (not_le.mp hgt2)
        obtain ⟨k₁, k₂, k₃, hk12, hk13, hk23, hS3_eq⟩ := Finset.card_eq_three.mp hS3_c
        have hin_k : ∀ k ∈ S3, n 0 + n 1 * (k.1 : ℝ) + n 2 * (k.1 : ℝ) ^ 2 = 0 := by
          intro k hk
          have h := (Finset.mem_filter.mp (hS3_sub hk)).2
          rw [PiLp.inner_apply, Fin.sum_univ_three] at h
          simp only [w_mom, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
            vec3_val_one, vec3_val_two] at h
          linarith
        have hv := vandermonde_quad_zero
          (fun h ↦ hk12 (Fin.ext (Nat.cast_injective h)))
          (fun h ↦ hk13 (Fin.ext (Nat.cast_injective h)))
          (fun h ↦ hk23 (Fin.ext (Nat.cast_injective h)))
          (hin_k k₁ (by rw [hS3_eq]; simp))
          (hin_k k₂ (by rw [hS3_eq]; simp))
          (hin_k k₃ (by rw [hS3_eq]; simp))
        exact hn0 (by ext r; fin_cases r <;> simp [hv.1, hv.2.1, hv.2.2])
    let Bad_all : Finset (Fin M) :=
      Bad_par d_A ∪ Bad_par d_B ∪
        Finset.univ.biUnion (fun v : Q.Vertex ↦ Bad_copl (eucCross3 d_A (v.1 - c_int))) ∪
        Finset.univ.biUnion (fun v : Q.Vertex ↦ Bad_copl (eucCross3 d_B (v.1 - c_int)))
    have hBad_lt : Bad_all.card < (Finset.univ : Finset (Fin M)).card := by
      have hcA : (Finset.univ.biUnion
          (fun v : Q.Vertex ↦ Bad_copl (eucCross3 d_A (v.1 - c_int)))).card ≤
          2 * Fintype.card Q.Vertex := by
        calc _ ≤ ∑ v : Q.Vertex, (Bad_copl (eucCross3 d_A (v.1 - c_int))).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _v : Q.Vertex, 2 := Finset.sum_le_sum fun v _ ↦ hBad_copl_le2 _
          _ = 2 * Fintype.card Q.Vertex := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      have hcB : (Finset.univ.biUnion
          (fun v : Q.Vertex ↦ Bad_copl (eucCross3 d_B (v.1 - c_int)))).card ≤
          2 * Fintype.card Q.Vertex := by
        calc _ ≤ ∑ v : Q.Vertex, (Bad_copl (eucCross3 d_B (v.1 - c_int))).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _v : Q.Vertex, 2 := Finset.sum_le_sum fun v _ ↦ hBad_copl_le2 _
          _ = 2 * Fintype.card Q.Vertex := by
              rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
      have hu1 := Finset.card_union_le
        (Bad_par d_A ∪ Bad_par d_B ∪
          Finset.univ.biUnion (fun v : Q.Vertex ↦ Bad_copl (eucCross3 d_A (v.1 - c_int))))
        (Finset.univ.biUnion (fun v : Q.Vertex ↦ Bad_copl (eucCross3 d_B (v.1 - c_int))))
      have hu2 := Finset.card_union_le (Bad_par d_A ∪ Bad_par d_B)
        (Finset.univ.biUnion (fun v : Q.Vertex ↦ Bad_copl (eucCross3 d_A (v.1 - c_int))))
      have hu3 := Finset.card_union_le (Bad_par d_A) (Bad_par d_B)
      have hpA := hBad_par_le1 hdA_ne
      have hpB := hBad_par_le1 hdB_ne
      rw [Finset.card_univ, Fintype.card_fin]
      dsimp only [Bad_all, M]
      omega
    obtain ⟨k₀, _, hk₀_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hBad_lt
    set w₀ := w_mom k₀
    have hcAw₀ : eucCross3 d_A w₀ ≠ 0 := fun h0 ↦
      hk₀_not (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, h0⟩))))
    have hcBw₀ : eucCross3 d_B w₀ ≠ 0 := fun h0 ↦
      hk₀_not (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, h0⟩))))
    have hnot_coplA : ∀ v : Q.Vertex, eucCross3 d_A (v.1 - c_int) ≠ 0 →
        ⟪eucCross3 d_A (v.1 - c_int), w₀⟫ ≠ 0 := fun v hne h0 ↦
      hk₀_not (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, by
          simp [Bad_copl, hne, w₀, h0]⟩)))
    have hnot_coplB : ∀ v : Q.Vertex, eucCross3 d_B (v.1 - c_int) ≠ 0 →
        ⟪eucCross3 d_B (v.1 - c_int), w₀⟫ ≠ 0 := fun v hne h0 ↦
      hk₀_not (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, by
          simp [Bad_copl, hne, w₀, h0]⟩))
    -- Helper on a single leg `(1 - s) • d + s • w₀` (`s ∈ [0, 1]`):
    have hleg_clean : ∀ {z : Euc 3} (hz_fr : z ∈ frontier Q.carrier) (hz_nv : z ∉ Q.vertices),
        eucCross3 (z - c_int) w₀ ≠ 0 →
        (∀ v : Q.Vertex, eucCross3 (z - c_int) (v.1 - c_int) ≠ 0 →
          ⟪eucCross3 (z - c_int) (v.1 - c_int), w₀⟫ ≠ 0) →
        ∀ s ∈ Set.Icc (0 : ℝ) 1,
          (1 - s) • (z - c_int) + s • w₀ ≠ 0 ∧
          ∀ (v : Q.Vertex) {μ : ℝ}, 0 < μ →
            (1 - s) • (z - c_int) + s • w₀ ≠ μ • (v.1 - c_int) := by
      intro z hz_fr hz_nv hc_zw hcopl s hs
      set d := z - c_int
      have hd_ne : d ≠ 0 := hd_fr_ne z hz_fr
      have hin3 : ∀ a b : Euc 3, ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := fun a b ↦ by
        rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
      refine ⟨?_, fun v μ hμ heq ↦ ?_⟩
      · intro h0
        have hcr := congrArg (eucCross3 d) h0
        have hexp : eucCross3 d ((1 - s) • d + s • w₀) = s • eucCross3 d w₀ := by
          ext r; fin_cases r <;> simp [eucCross3] <;> ring
        have hz0 : eucCross3 d 0 = 0 := by ext r; fin_cases r <;> simp [eucCross3]
        rw [hexp, hz0] at hcr
        have hs0 : s = 0 := (smul_eq_zero.mp hcr).resolve_right hc_zw
        rw [hs0, sub_zero, one_smul, zero_smul, add_zero] at h0
        exact hd_ne h0
      · rcases hs.1.eq_or_lt with rfl | hs_pos
        · simp only [sub_zero, one_smul, zero_smul, add_zero] at heq
          have hv_eq : v.1 - c_int = μ⁻¹ • (z - c_int) := by
            dsimp [d] at heq; rw [heq, inv_smul_smul₀ hμ.ne']
          exact hray_not_vert hz_fr hz_nv v (inv_pos.mpr hμ) hv_eq
        · set dv := v.1 - c_int
          by_cases hcr0 : eucCross3 d dv = 0
          · have hdv_col := collinear_of_eucCross3_eq_zero hd_ne hcr0
            rw [hdv_col, smul_smul] at heq
            have hcr := congrArg (eucCross3 d) heq
            have hexp_l : eucCross3 d ((1 - s) • d + s • w₀) = s • eucCross3 d w₀ := by
              ext r; fin_cases r <;> simp [eucCross3] <;> ring
            have hexp_r : eucCross3 d ((μ * (⟪d, dv⟫ / ‖d‖ ^ 2)) • d) = 0 := by
              ext r; fin_cases r <;> simp [eucCross3] <;> ring
            rw [hexp_l, hexp_r] at hcr
            exact hc_zw ((smul_eq_zero.mp hcr).resolve_left hs_pos.ne')
          · have hin := congrArg (fun q ↦ ⟪eucCross3 d dv, q⟫) heq
            have horth_d : ⟪eucCross3 d dv, d⟫ = 0 := by
              rw [hin3]; simp [eucCross3]; ring
            have horth_dv : ⟪eucCross3 d dv, dv⟫ = 0 := by
              rw [hin3]; simp [eucCross3]; ring
            rw [inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
              horth_d, horth_dv, mul_zero, mul_zero, zero_add] at hin
            exact hcopl v hcr0 ((mul_eq_zero.mp hin).resolve_left hs_pos.ne')
    -- Step D: Continuous broken path `[0, 1] → frontier Q.carrier` avoiding `Q.vertices`:
    let γ_raw (t : ℝ) : Euc 3 :=
      if t ≤ 1 / 2 then (1 - 2 * t) • d_A + (2 * t) • w₀
      else (2 * t - 1) • d_B + (2 - 2 * t) • w₀
    have hγ_cont : Continuous γ_raw := by
      refine Continuous.if_le
        (((continuous_const.sub (continuous_const.mul continuous_id')).smul continuous_const).add
          ((continuous_const.mul continuous_id').smul continuous_const))
        ((((continuous_const.mul continuous_id').sub continuous_const).smul continuous_const).add
          ((continuous_const.sub (continuous_const.mul continuous_id')).smul continuous_const))
        continuous_id continuous_const fun t ht ↦ ?_
      rw [ht]; norm_num
    have hγ_clean : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        γ_raw t ≠ 0 ∧
        ∀ (v : Q.Vertex) {μ : ℝ}, 0 < μ → γ_raw t ≠ μ • (v.1 - c_int) := by
      intro t ht
      dsimp only [γ_raw]
      split_ifs with hle
      · have hs : 2 * t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith⟩
        exact hleg_clean hbA_fr hbA_nv hcAw₀ hnot_coplA (2 * t) hs
      · have hs : 2 - 2 * t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith⟩
        have hrew : (2 * t - 1) • d_B + (2 - 2 * t) • w₀ =
            (1 - (2 - 2 * t)) • d_B + (2 - 2 * t) • w₀ := by
          have h1 : 2 * t - 1 = 1 - (2 - 2 * t) := by ring
          rw [h1]
        rw [hrew]
        exact hleg_clean hbB_fr hbB_nv hcBw₀ hnot_coplB (2 - 2 * t) hs
    let clamp01 (t : ℝ) : ℝ := max 0 (min 1 t)
    have hclamp_cont : Continuous clamp01 :=
      continuous_const.max (continuous_const.min continuous_id)
    have hclamp_Icc : ∀ t : ℝ, clamp01 t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦
      ⟨le_max_left 0 _, max_le (by norm_num) (min_le_left 1 t)⟩
    have hclamp_id : ∀ t ∈ Set.Icc (0 : ℝ) 1, clamp01 t = t := fun t ht ↦ by
      dsimp [clamp01]; rw [min_eq_right ht.2, max_eq_right ht.1]
    let dir_fn (t : ℝ) : Metric.sphere c_int 1 :=
      ⟨c_int + ‖γ_raw (clamp01 t)‖⁻¹ • γ_raw (clamp01 t), by
        have hne := (hγ_clean (clamp01 t) (hclamp_Icc t)).1
        rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hne)),
          inv_mul_cancel₀ (norm_pos_iff.mpr hne).ne']⟩
    have hdir_cont : Continuous dir_fn := by
      refine Continuous.subtype_mk ?_ _
      have hg : Continuous (fun t ↦ γ_raw (clamp01 t)) := hγ_cont.comp hclamp_cont
      exact continuous_const.add
        ((hg.norm.inv₀ fun t ↦ norm_ne_zero_iff.mpr
          (hγ_clean (clamp01 t) (hclamp_Icc t)).1).smul hg)
    let q_fn (t : ℝ) : Euc 3 := (H_rad.symm (dir_fn t)).1
    have hq_cont : Continuous q_fn :=
      continuous_subtype_val.comp (H_rad.symm.continuous.comp hdir_cont)
    have hq_fr : ∀ t : ℝ, q_fn t ∈ frontier Q.carrier := fun t ↦ (H_rad.symm (dir_fn t)).2
    have hq_0 : q_fn 0 = b_A := by
      have hc0 : clamp01 0 = 0 := hclamp_id 0 ⟨le_rfl, zero_le_one⟩
      have hγ0 : γ_raw (clamp01 0) = d_A := by
        rw [hc0]; dsimp [γ_raw]; simp
      have hdir_eq : dir_fn 0 = H_rad ⟨b_A, hbA_fr⟩ := by
        apply Subtype.ext
        rw [coe_radialBoundaryHomeomorph_apply]
        dsimp [dir_fn, radialProj]
        rw [hγ0, one_div]
      dsimp [q_fn]
      rw [hdir_eq, H_rad.symm_apply_apply]
    have hq_1 : q_fn 1 = b_B := by
      have hc1 : clamp01 1 = 1 := hclamp_id 1 ⟨zero_le_one, le_rfl⟩
      have hγ1 : γ_raw (clamp01 1) = d_B := by
        rw [hc1]; dsimp [γ_raw]; norm_num
      have hdir_eq : dir_fn 1 = H_rad ⟨b_B, hbB_fr⟩ := by
        apply Subtype.ext
        rw [coe_radialBoundaryHomeomorph_apply]
        dsimp [dir_fn, radialProj]
        rw [hγ1, one_div]
      dsimp [q_fn]
      rw [hdir_eq, H_rad.symm_apply_apply]
    have hq_nv : ∀ t ∈ Set.Icc (0 : ℝ) 1, q_fn t ∉ Q.vertices := by
      intro t ht hv_mem
      let v_q : Q.Vertex := ⟨q_fn t, hv_mem⟩
      have hsymm := coe_radialBoundaryHomeomorph_symm_apply Q hc_int one_pos (dir_fn t)
      set u_t := ‖γ_raw (clamp01 t)‖⁻¹ • γ_raw (clamp01 t)
      set g_t := gauge (polytopeGaugeSet Q c_int) u_t
      have hgt_pos : 0 < g_t := by
        have hut_ne : u_t ≠ 0 := smul_ne_zero
          (inv_ne_zero (norm_ne_zero_iff.mpr (hγ_clean (clamp01 t) (hclamp_Icc t)).1))
          (hγ_clean (clamp01 t) (hclamp_Icc t)).1
        exact gauge_polytopeGaugeSet_pos Q hc_int hut_ne
      have hq_sub : q_fn t - c_int = (g_t⁻¹ * ‖γ_raw (clamp01 t)‖⁻¹) • γ_raw (clamp01 t) := by
        dsimp [q_fn]
        rw [hsymm]
        dsimp [radialBoundaryInv, dir_fn, u_t, g_t]
        rw [add_sub_cancel_left, add_sub_cancel_left, smul_smul]
      have hn_pos : 0 < ‖γ_raw (clamp01 t)‖ :=
        norm_pos_iff.mpr (hγ_clean (clamp01 t) (hclamp_Icc t)).1
      have hμ_pos : 0 < g_t * ‖γ_raw t‖ := by
        rw [← hclamp_id t ht]; exact mul_pos hgt_pos hn_pos
      have hγ_eq : γ_raw t = (g_t * ‖γ_raw t‖) • (v_q.1 - c_int) := by
        have hm := congrArg ((g_t * ‖γ_raw (clamp01 t)‖) • ·) hq_sub
        rw [smul_smul, show (g_t * ‖γ_raw (clamp01 t)‖) * (g_t⁻¹ * ‖γ_raw (clamp01 t)‖⁻¹) = 1
          by field_simp [hgt_pos.ne', hn_pos.ne'], one_smul, hclamp_id t ht] at hm
        exact hm.symm
      exact (hγ_clean t ht).2 v_q hμ_pos hγ_eq
    let U_A : Set (Euc 3) := ⋃ F ∈ S, F.carrier
    let U_B : Set (Euc 3) := ⋃ G ∈ Q.facets \ S, G.carrier
    have hUA_closed : IsClosed U_A := isClosed_biUnion_finset fun F _ ↦ F.isClosed
    have hUB_closed : IsClosed U_B := isClosed_biUnion_finset fun G _ ↦ G.isClosed
    have hUAB_cover : ∀ z ∈ frontier Q.carrier, z ∈ U_A ∨ z ∈ U_B := by
      intro z hz
      rw [Q.frontier_eq_biUnion_facets] at hz
      obtain ⟨H, hH, hzH⟩ := Set.mem_iUnion₂.mp hz
      by_cases hHS : H ∈ S
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨H, hHS, hzH⟩)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨H, Finset.mem_sdiff.mpr ⟨hH, hHS⟩, hzH⟩)
    have hno_both_t : ∀ t ∈ Set.Icc (0 : ℝ) 1, ¬ (q_fn t ∈ U_A ∧ q_fn t ∈ U_B) := by
      rintro t ht ⟨hA, hB⟩
      obtain ⟨F, hF, hxF⟩ := Set.mem_iUnion₂.mp hA
      obtain ⟨G, hG, hxG⟩ := Set.mem_iUnion₂.mp hB
      exact hq_nv t ht (hinter_verts F hF G hG (q_fn t) hxF hxG)
    have h0_not_B : q_fn 0 ∉ U_B := fun hB ↦
      hno_both_t 0 ⟨le_rfl, zero_le_one⟩
        ⟨hq_0 ▸ Set.mem_iUnion₂.mpr ⟨F₀, hF₀_S, hbA_F₀⟩, hB⟩
    have h1_not_A : q_fn 1 ∉ U_A := fun hA ↦
      hno_both_t 1 ⟨zero_le_one, le_rfl⟩
        ⟨hA, hq_1 ▸ Set.mem_iUnion₂.mpr ⟨G₀, hG₀_sd, hbB_G₀⟩⟩
    obtain ⟨t_mid, _, ht_in1, ht_in2⟩ :=
      isPreconnected_Icc (a := (0 : ℝ)) (b := 1)
        (q_fn ⁻¹' U_Bᶜ) (q_fn ⁻¹' U_Aᶜ)
        (hUB_closed.isOpen_compl.preimage hq_cont)
        (hUA_closed.isOpen_compl.preimage hq_cont)
        (fun t ht ↦ by
          by_cases hA : q_fn t ∈ U_A
          · exact Or.inl fun hB ↦ hno_both_t t ht ⟨hA, hB⟩
          · exact Or.inr hA)
        ⟨0, ⟨le_rfl, zero_le_one⟩, h0_not_B⟩
        ⟨1, ⟨zero_le_one, le_rfl⟩, h1_not_A⟩
    rcases hUAB_cover (q_fn t_mid) (hq_fr t_mid) with hA | hB
    · exact ht_in2 hA
    · exact ht_in1 hB
  exact ⟨hS_eq, fun F ↦ ⟨(h3 F (hS_eq.symm ▸ Finset.mem_univ F)).1,
    (h3 F (hS_eq.symm ▸ Finset.mem_univ F)).2⟩⟩

/-- Streamlined closed-surface triangulation specification around `0 ∈ interior`:
automatically deduces `exists_tri_avoid`, full `edge_twin`, and `halfspace_subset_conv` via
`facets_eq_of_edge_closed_triangles`, lifting directly to `SupportTriData3`. -/
structure ClosedTriData3 (Vert Tri : Type) [Fintype Vert] [DecidableEq Vert]
    [Fintype Tri] [DecidableEq Tri] where
  vert_nonempty : Nonempty Vert
  tri_nonempty : Nonempty Tri
  pos : Vert → Euc 3
  pos_inj : Function.Injective pos
  tri : Tri → Fin 3 → Vert
  tri_inj : ∀ t : Tri, Function.Injective (tri t)
  tri_set_inj : ∀ {t₁ t₂ : Tri},
    (∀ i : Fin 3, ∃ j : Fin 3, tri t₂ j = tri t₁ i) → t₁ = t₂
  vert_surj : ∀ v : Vert, ∃ (t : Tri) (i : Fin 3), tri t i = v
  normal : Tri → Euc 3
  zero_mem_interior : (0 : Euc 3) ∈ interior (convexHull ℝ (Set.range pos))
  inner_on_tri : ∀ (t : Tri) (i : Fin 3), ⟪normal t, pos (tri t i)⟫ = 1
  inner_lt_off_tri : ∀ (t : Tri) (v : Vert), (∀ i : Fin 3, tri t i ≠ v) → ⟪normal t, pos v⟫ < 1
  cross_ne_zero : ∀ t : Tri,
    eucCross3 (pos (tri t 1) - pos (tri t 0)) (pos (tri t 2) - pos (tri t 0)) ≠ 0
  edge_twin_ne :
    ∀ (t : Tri) (i j : Fin 3), i ≠ j →
      ∃ (t' : Tri) (i' j' : Fin 3), t' ≠ t ∧ tri t' i' = tri t i ∧ tri t' j' = tri t j

-- tier: T2
theorem ClosedTriData3.support_props {Vert Tri : Type} [Fintype Vert] [DecidableEq Vert]
    [Fintype Tri] [DecidableEq Tri] (D : ClosedTriData3 Vert Tri) :
    (∀ {u v : Vert}, u ≠ v →
      ∃ (t : Tri) (i : Fin 3), D.tri t i = v ∧ ∀ j : Fin 3, D.tri t j ≠ u) ∧
    (∀ x : Euc 3, (∀ t : Tri, ⟪D.normal t, x⟫ ≤ 1) → x ∈ convexHull ℝ (Set.range D.pos)) ∧
    (∀ {u v : Vert}, u ≠ v →
      (∃ (t : Tri) (i j : Fin 3), i ≠ j ∧ D.tri t i = u ∧ D.tri t j = v) →
      ∃ t₁ t₂ : Tri,
        (∃ i₁ j₁ : Fin 3, D.tri t₁ i₁ = u ∧ D.tri t₁ j₁ = v) ∧
        (∃ i₂ j₂ : Fin 3, D.tri t₂ i₂ = u ∧ D.tri t₂ j₂ = v) ∧
        ∀ w : Vert, (∃ a : Fin 3, D.tri t₁ a = w) → (∃ b : Fin 3, D.tri t₂ b = w) →
          w = u ∨ w = v) := by
  have hfin3_third : ∀ (i j : Fin 3), i ≠ j → ∃ k : Fin 3, k ≠ i ∧ k ≠ j ∧
      ∀ r : Fin 3, r = i ∨ r = j ∨ r = k := by decide
  have hex_avoid : ∀ {u v : Vert}, u ≠ v →
      ∃ (t : Tri) (i : Fin 3), D.tri t i = v ∧ ∀ j : Fin 3, D.tri t j ≠ u := by
    intro u v huv
    obtain ⟨t₁, i₁, hi₁⟩ := D.vert_surj v
    by_cases hno : ∀ j : Fin 3, D.tri t₁ j ≠ u
    · exact ⟨t₁, i₁, hi₁, hno⟩
    · push Not at hno
      obtain ⟨j₁, hj₁⟩ := hno
      have hij₁ : i₁ ≠ j₁ := fun h ↦ huv (hj₁.symm.trans (congrArg (D.tri t₁) h.symm |>.trans hi₁))
      obtain ⟨k₁, hki₁, hkj₁, hcover⟩ := hfin3_third i₁ j₁ hij₁
      obtain ⟨t₂, i₂, k₂, ht₂_ne, hi₂, hk₂⟩ := D.edge_twin_ne t₁ i₁ k₁ hki₁.symm
      refine ⟨t₂, i₂, hi₂.trans hi₁, fun j₂ hj₂ ↦ ht₂_ne (D.tri_set_inj fun r ↦ ?_).symm⟩
      rcases hcover r with rfl | rfl | rfl
      · exact ⟨i₂, hi₂⟩
      · exact ⟨j₂, hj₂.trans hj₁.symm⟩
      · exact ⟨k₂, hk₂⟩
  have hedge_full : ∀ {u v : Vert}, u ≠ v →
      (∃ (t : Tri) (i j : Fin 3), i ≠ j ∧ D.tri t i = u ∧ D.tri t j = v) →
      ∃ t₁ t₂ : Tri,
        (∃ i₁ j₁ : Fin 3, D.tri t₁ i₁ = u ∧ D.tri t₁ j₁ = v) ∧
        (∃ i₂ j₂ : Fin 3, D.tri t₂ i₂ = u ∧ D.tri t₂ j₂ = v) ∧
        ∀ w : Vert, (∃ a : Fin 3, D.tri t₁ a = w) → (∃ b : Fin 3, D.tri t₂ b = w) →
          w = u ∨ w = v := by
    intro u v _ ⟨t₁, i₁, j₁, hij₁, hi₁, hj₁⟩
    obtain ⟨t₂, i₂, j₂, ht₂_ne, hi₂, hj₂⟩ := D.edge_twin_ne t₁ i₁ j₁ hij₁
    refine ⟨t₁, t₂, ⟨i₁, j₁, hi₁, hj₁⟩, ⟨i₂, j₂, hi₂.trans hi₁, hj₂.trans hj₁⟩, ?_⟩
    rintro w ⟨a, rfl⟩ ⟨b, hb⟩
    by_contra hnot
    rw [not_or] at hnot
    have hai : a ≠ i₁ := fun h ↦ hnot.1 (congrArg (D.tri t₁) h |>.trans hi₁)
    have haj : a ≠ j₁ := fun h ↦ hnot.2 (congrArg (D.tri t₁) h |>.trans hj₁)
    obtain ⟨k, hki, hkj, hcov⟩ := hfin3_third i₁ j₁ hij₁
    have hak : a = k := (hcov a).resolve_left hai |>.resolve_left haj
    refine ht₂_ne (D.tri_set_inj fun r ↦ ?_).symm
    rcases hcov r with rfl | rfl | rfl
    · exact ⟨i₂, hi₂⟩
    · exact ⟨j₂, hj₂⟩
    · exact ⟨b, hak ▸ hb⟩
  -- Build auxiliary `Q : ConvexPolytope 3` from `zero_mem_interior` for `halfspace_subset_conv`:
  have himg_eq : ((Finset.univ.image D.pos : Finset (Euc 3)) : Set (Euc 3)) = Set.range D.pos := by
    simp
  let Q : ConvexPolytope 3 :=
    { carrier := convexHull ℝ ((Finset.univ.image D.pos : Finset (Euc 3)) : Set (Euc 3))
      pts := Finset.univ.image D.pos
      carrier_eq_convexHull := rfl
      interior_nonempty := ⟨0, himg_eq.symm ▸ D.zero_mem_interior⟩ }
  have hQ_conv : Q.carrier = convexHull ℝ (Set.range D.pos) := congrArg (convexHull ℝ) himg_eq
  have h0_int : (0 : Euc 3) ∈ interior Q.carrier := hQ_conv.symm ▸ D.zero_mem_interior
  have hin_le1 : ∀ (t : Tri) (v : Vert), ⟪D.normal t, D.pos v⟫ ≤ 1 := fun t v ↦ by
    by_cases hex : ∃ i : Fin 3, D.tri t i = v
    · obtain ⟨i, rfl⟩ := hex; exact (D.inner_on_tri t i).le
    · push Not at hex; exact (D.inner_lt_off_tri t v hex).le
  have hQ_le1 : ∀ (t : Tri) (z : Euc 3), z ∈ Q.carrier → ⟪D.normal t, z⟫ ≤ 1 := by
    intro t z hz
    rw [hQ_conv] at hz
    exact convexHull_min (t := {w : Euc 3 | ⟪D.normal t, w⟫ ≤ 1})
      (fun _ hz_r ↦ by obtain ⟨v, rfl⟩ := hz_r; exact hin_le1 t v)
      (fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ by
        show ⟪D.normal t, a • x₁ + b • x₂⟫ ≤ 1
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        calc a * ⟪D.normal t, x₁⟫ + b * ⟪D.normal t, x₂⟫
            ≤ a * 1 + b * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left hx₁ ha) (mul_le_mul_of_nonneg_left hx₂ hb)
          _ = 1 := by linarith)
      hz
  -- Extreme points `Q.vertices = Set.range D.pos`:
  have hverts_eq : Q.vertices = Set.range D.pos := by
    apply Set.Subset.antisymm
    · rw [ConvexPolytope.vertices, hQ_conv]
      exact extremePoints_convexHull_subset
    · rintro _ ⟨v, rfl⟩
      change D.pos v ∈ Q.carrier.extremePoints ℝ
      refine ⟨by rw [hQ_conv]; exact subset_convexHull ℝ _ ⟨v, rfl⟩, ?_⟩
      intro x hx y hy ⟨a, b, ha, hb, hab, heq⟩
      rw [hQ_conv, convexHull_eq] at hx hy
      obtain ⟨ι₁, s₁, w₁, q₁, hw₁0, hw₁1, hq₁, rfl⟩ := hx
      obtain ⟨ι₂, s₂, w₂, q₂, hw₂0, hw₂1, hq₂, rfl⟩ := hy
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw₁1,
        Finset.centerMass_eq_of_sum_1 _ _ hw₂1] at heq
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw₁1]
      have hq₁_eq : ∀ m ∈ s₁, 0 < w₁ m → q₁ m = D.pos v := by
        intro m hm hwm
        obtain ⟨u, hu_eq⟩ := hq₁ m hm
        by_contra hne_q
        have huv : u ≠ v := fun h ↦ hne_q (hu_eq.symm.trans (congrArg D.pos h))
        obtain ⟨t, i, hti, hno_u⟩ := hex_avoid huv
        have hlt_u : ⟪D.normal t, q₁ m⟫ < 1 := hu_eq ▸ D.inner_lt_off_tri t u hno_u
        have hlt_s1 : ⟪D.normal t, ∑ r ∈ s₁, w₁ r • q₁ r⟫ < 1 := by
          rw [inner_sum]
          have hlt := Finset.sum_lt_sum
            (f := fun r ↦ ⟪D.normal t, w₁ r • q₁ r⟫) (g := fun r ↦ w₁ r * 1)
            (fun r hr ↦ by
              obtain ⟨ur, hur⟩ := hq₁ r hr
              rw [inner_smul_right, ← hur]
              exact mul_le_mul_of_nonneg_left (hin_le1 t ur) (hw₁0 r hr))
            ⟨m, hm, by rw [inner_smul_right]; exact mul_lt_mul_of_pos_left hlt_u hwm⟩
          exact hlt.trans_eq (by rw [← Finset.sum_mul, hw₁1, mul_one])
        have hle_s2 : ⟪D.normal t, ∑ r ∈ s₂, w₂ r • q₂ r⟫ ≤ 1 := by
          rw [inner_sum]
          calc ∑ r ∈ s₂, ⟪D.normal t, w₂ r • q₂ r⟫
              ≤ ∑ r ∈ s₂, w₂ r * 1 := Finset.sum_le_sum fun r hr ↦ by
                obtain ⟨ur, hur⟩ := hq₂ r hr
                rw [inner_smul_right, ← hur]
                exact mul_le_mul_of_nonneg_left (hin_le1 t ur) (hw₂0 r hr)
            _ = 1 := by rw [← Finset.sum_mul, hw₂1, mul_one]
        have hin_heq := congrArg (fun z ↦ ⟪D.normal t, z⟫) heq
        rw [inner_add_right, inner_smul_right, inner_smul_right, ← hti, D.inner_on_tri t i]
          at hin_heq
        nlinarith
      calc ∑ m ∈ s₁, w₁ m • q₁ m
          = ∑ m ∈ s₁, w₁ m • D.pos v := Finset.sum_congr rfl fun m hm ↦ by
              rcases (hw₁0 m hm).eq_or_lt with h0 | hp
              · simp [← h0]
              · rw [hq₁_eq m hm hp]
        _ = D.pos v := by rw [← Finset.sum_smul, hw₁1, one_smul]
  have hv_mem_range : ∀ u : Q.Vertex, ∃ v : Vert, D.pos v = u.1 := fun u ↦
    Set.mem_range.mp (Eq.subset hverts_eq u.2)
  have hpos_mem : ∀ v : Vert, D.pos v ∈ Q.vertices := fun v ↦ hverts_eq ▸ ⟨v, rfl⟩
  let eV : Vert ≃ Q.Vertex :=
    { toFun := fun v ↦ ⟨D.pos v, hpos_mem v⟩
      invFun := fun u ↦ Classical.choose (hv_mem_range u)
      left_inv := fun v ↦ D.pos_inj (Classical.choose_spec (hv_mem_range ⟨D.pos v, hpos_mem v⟩))
      right_inv := fun u ↦ Subtype.ext (Classical.choose_spec (hv_mem_range u)) }
  have heV_val : ∀ v : Vert, (eV v).1 = D.pos v := fun _ ↦ rfl
  -- Exposed facets `facetOfTri t : Q.Facet`:
  have hexposed_tri : ∀ t : Tri,
      IsExposed ℝ Q.carrier (convexHull ℝ (Set.range fun i : Fin 3 ↦ D.pos (D.tri t i))) ∧
      Module.finrank ℝ
        (vectorSpan ℝ (convexHull ℝ (Set.range fun i : Fin 3 ↦ D.pos (D.tri t i)))) + 1 = 3 := by
    intro t
    set S_t := Set.range fun i : Fin 3 ↦ D.pos (D.tri t i)
    let ℓ : Euc 3 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Euc 3) (D.normal t)
    have hℓ_apply : ∀ z : Euc 3, ℓ z = ⟪D.normal t, z⟫ := fun _ ↦ rfl
    have hconv_eq : convexHull ℝ S_t = {x ∈ Q.carrier | ∀ z ∈ Q.carrier, ℓ z ≤ ℓ x} := by
      apply Set.Subset.antisymm
      · refine convexHull_min ?_ ?_
        · rintro _ ⟨i, rfl⟩
          refine ⟨by rw [hQ_conv]; exact subset_convexHull ℝ _ ⟨D.tri t i, rfl⟩, fun z hz ↦ ?_⟩
          rw [hℓ_apply, hℓ_apply, D.inner_on_tri t i]
          exact hQ_le1 t z hz
        · intro x₁ hx₁ x₂ hx₂ a b ha hb hab
          refine ⟨Q.convex hx₁.1 hx₂.1 ha hb hab, fun z hz ↦ ?_⟩
          rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
          calc ℓ z = (a + b) * ℓ z := by rw [hab, one_mul]
            _ = a * ℓ z + b * ℓ z := add_mul a b (ℓ z)
            _ ≤ a * ℓ x₁ + b * ℓ x₂ :=
                add_le_add (mul_le_mul_of_nonneg_left (hx₁.2 z hz) ha)
                  (mul_le_mul_of_nonneg_left (hx₂.2 z hz) hb)
      · rintro x ⟨hxQ, hx_max⟩
        have hp0_mem : D.pos (D.tri t 0) ∈ Q.carrier := by
          rw [hQ_conv]; exact subset_convexHull ℝ _ ⟨D.tri t 0, rfl⟩
        have hx_eq1 : ⟪D.normal t, x⟫ = 1 := le_antisymm (hQ_le1 t x hxQ) (by
          have := hx_max _ hp0_mem
          rwa [hℓ_apply, hℓ_apply, D.inner_on_tri t 0] at this)
        rw [hQ_conv, convexHull_eq] at hxQ
        obtain ⟨ι, s_f, w, q_f, hw₀, hw₁, hq_mem, hx_cm⟩ := hxQ
        rw [Finset.centerMass_eq_of_sum_1 _ _ hw₁] at hx_cm
        subst hx_cm
        have hmem_St : ∀ j ∈ s_f, 0 < w j → q_f j ∈ S_t := by
          intro j hj hwj_pos
          obtain ⟨v, hv_qf⟩ := hq_mem j hj
          by_contra hv_not
          have hv_ne : ∀ i : Fin 3, D.tri t i ≠ v := fun i h ↦
            hv_not ⟨i, (congrArg D.pos h).trans hv_qf⟩
          have hlt_v : ⟪D.normal t, q_f j⟫ < 1 := hv_qf ▸ D.inner_lt_off_tri t v hv_ne
          have hlt_sum :
              (∑ m ∈ s_f, w m * ⟪D.normal t, q_f m⟫) < ∑ m ∈ s_f, w m * 1 := by
            refine Finset.sum_lt_sum (fun m hm ↦ ?_) ⟨j, hj, mul_lt_mul_of_pos_left hlt_v hwj_pos⟩
            obtain ⟨vm, hvm⟩ := hq_mem m hm
            exact mul_le_mul_of_nonneg_left (hvm ▸ hin_le1 t vm) (hw₀ m hm)
          rw [inner_sum] at hx_eq1
          simp only [inner_smul_right] at hx_eq1
          rw [← Finset.sum_mul, hw₁, mul_one] at hlt_sum
          linarith
        let q' : ι → Euc 3 := fun j ↦ if 0 < w j then q_f j else D.pos (D.tri t 0)
        have hsum_q' : (∑ j ∈ s_f, w j • q_f j) = ∑ j ∈ s_f, w j • q' j := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          dsimp only [q']
          split_ifs with hp
          · rfl
          · simp [le_antisymm (not_lt.mp hp) (hw₀ j hj)]
        rw [hsum_q']
        exact (convex_convexHull ℝ S_t).sum_mem hw₀ hw₁ fun j hj ↦ by
          dsimp only [q']; split_ifs with hp
          · exact subset_convexHull ℝ S_t (hmem_St j hj hp)
          · exact subset_convexHull ℝ S_t ⟨0, rfl⟩
    refine ⟨fun _ ↦ ⟨ℓ, hconv_eq⟩, ?_⟩
    rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
    set p0 := D.pos (D.tri t 0)
    set u1 := D.pos (D.tri t 1) - p0
    set u2 := D.pos (D.tri t 2) - p0
    have hvspan_eq : vectorSpan ℝ S_t = Submodule.span ℝ ({u1, u2} : Set (Euc 3)) := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ (⟨0, rfl⟩ : p0 ∈ S_t)]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        rcases fin3_cases i with rfl | rfl | rfl
        · simp [p0]
        · exact Submodule.subset_span (by simp [u1])
        · exact Submodule.subset_span (by simp [u2])
      · rw [Submodule.span_le]
        rintro _ (rfl | rfl)
        · exact Submodule.subset_span ⟨D.pos (D.tri t 1), ⟨1, rfl⟩, rfl⟩
        · exact Submodule.subset_span ⟨D.pos (D.tri t 2), ⟨2, rfl⟩, rfl⟩
    rw [hvspan_eq]
    have hli : LinearIndependent ℝ ![u1, u2] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      rw [Fin.sum_univ_two] at hg
      dsimp at hg
      have hc12 := D.cross_ne_zero t
      by_contra hgi
      fin_cases i
      · have hcross := congrArg (fun w ↦ eucCross3 w u2) hg
        have hc_add : eucCross3 (g 0 • u1 + g 1 • u2) u2 = g 0 • eucCross3 u1 u2 := by
          ext m; fin_cases m <;> simp [eucCross3] <;> ring
        rw [hc_add, show eucCross3 (0 : Euc 3) u2 = 0 by ext m; fin_cases m <;> simp [eucCross3]]
          at hcross
        exact hc12 ((smul_eq_zero.mp hcross).resolve_left hgi)
      · have hcross := congrArg (fun w ↦ eucCross3 u1 w) hg
        have hc_add : eucCross3 u1 (g 0 • u1 + g 1 • u2) = g 1 • eucCross3 u1 u2 := by
          ext m; fin_cases m <;> simp [eucCross3] <;> ring
        rw [hc_add, show eucCross3 u1 (0 : Euc 3) = 0 by ext m; fin_cases m <;> simp [eucCross3]]
          at hcross
        exact hc12 ((smul_eq_zero.mp hcross).resolve_left hgi)
    have hrange2 : Set.range ![u1, u2] = ({u1, u2} : Set (Euc 3)) := by
      ext w; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [← hrange2, finrank_span_eq_card hli, Fintype.card_fin]
  let facetOfTri (t : Tri) : Q.Facet :=
    { carrier := convexHull ℝ (Set.range fun i : Fin 3 ↦ D.pos (D.tri t i))
      nonempty := ⟨D.pos (D.tri t 0), subset_convexHull ℝ _ ⟨0, rfl⟩⟩
      isExposed := (hexposed_tri t).1
      finrank_add_one := (hexposed_tri t).2 }
  have hfacet_on1 : ∀ (t : Tri) (z : Euc 3), z ∈ (facetOfTri t).carrier →
      ⟪D.normal t, z⟫ = 1 := by
    intro t z hz
    exact convexHull_min (t := {w : Euc 3 | ⟪D.normal t, w⟫ = 1})
      (fun _ hz_r ↦ by obtain ⟨i, rfl⟩ := hz_r; exact D.inner_on_tri t i)
      (fun x₁ hx₁ x₂ hx₂ a b _ _ hab ↦ by
        show ⟪D.normal t, a • x₁ + b • x₂⟫ = 1
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        change a * ⟪D.normal t, x₁⟫ + b * ⟪D.normal t, x₂⟫ = 1
        rw [hx₁, hx₂]; linarith)
      hz
  have hfacet_verts : ∀ t : Tri,
      (facetOfTri t).vertices = Finset.univ.image (fun i : Fin 3 ↦ eV (D.tri t i)) := by
    intro t
    ext u
    simp only [ConvexPolytope.Facet.mem_vertices_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hu_car
      set v := eV.symm u
      have hv_eq : D.pos v = u.1 := by rw [← heV_val v, eV.apply_symm_apply]
      have hin1 : ⟪D.normal t, u.1⟫ = 1 := hfacet_on1 t u.1 hu_car
      by_contra hnot
      push Not at hnot
      have hv_ne : ∀ i : Fin 3, D.tri t i ≠ v := fun i h ↦
        hnot i (by rw [h, eV.apply_symm_apply])
      linarith [hv_eq ▸ D.inner_lt_off_tri t v hv_ne]
    · rintro ⟨i, rfl⟩; rw [heV_val]; exact subset_convexHull ℝ _ ⟨i, rfl⟩
  have hfacet_inj : Function.Injective facetOfTri := fun t₁ t₂ h ↦ by
    have hv_eq := congrArg ConvexPolytope.Facet.vertices h
    rw [hfacet_verts t₁, hfacet_verts t₂] at hv_eq
    refine D.tri_set_inj fun i ↦ ?_
    have hmem : eV (D.tri t₁ i) ∈ Finset.univ.image (fun j : Fin 3 ↦ eV (D.tri t₂ j)) := by
      rw [← hv_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    exact ⟨j, eV.injective hj⟩
  have hadj_tri : ∀ (t₀ : Tri) (i₀ j₀ : Fin 3), i₀ ≠ j₀ →
      Q.oneSkeleton.Adj (eV (D.tri t₀ i₀)) (eV (D.tri t₀ j₀)) := by
    intro t₀ i₀ j₀ hij₀
    have huv_ne : D.tri t₀ i₀ ≠ D.tri t₀ j₀ := (D.tri_inj t₀).ne hij₀
    refine ⟨eV.injective.ne huv_ne, fun _ ↦ ?_⟩
    obtain ⟨t₁, t₂, ⟨i₁, j₁, hi₁, hj₁⟩, ⟨i₂, j₂, hi₂, hj₂⟩, honly_uv⟩ :=
      hedge_full huv_ne ⟨t₀, i₀, j₀, hij₀, rfl, rfl⟩
    let w_e : Euc 3 := (1 / 2 : ℝ) • (D.normal t₁ + D.normal t₂)
    let ℓ_e : Euc 3 →L[ℝ] ℝ := InnerProductSpace.toDual ℝ (Euc 3) w_e
    have hℓ_e : ∀ z : Euc 3,
        ℓ_e z = (1 / 2 : ℝ) * (⟪D.normal t₁, z⟫ + ⟪D.normal t₂, z⟫) := fun z ↦ by
      change ⟪w_e, z⟫ = _; dsimp only [w_e]; rw [real_inner_smul_left, inner_add_left]
    have hℓ_le1 : ∀ z ∈ Q.carrier, ℓ_e z ≤ 1 := fun z hz ↦ by
      rw [hℓ_e]; linarith [hQ_le1 t₁ z hz, hQ_le1 t₂ z hz]
    have hu_l1 : ℓ_e (eV (D.tri t₀ i₀)).1 = 1 := by
      rw [hℓ_e, heV_val, ← hi₁, D.inner_on_tri t₁ i₁, hi₁, ← hi₂, D.inner_on_tri t₂ i₂]; norm_num
    have hv_l1 : ℓ_e (eV (D.tri t₀ j₀)).1 = 1 := by
      rw [hℓ_e, heV_val, ← hj₁, D.inner_on_tri t₁ j₁, hj₁, ← hj₂, D.inner_on_tri t₂ j₂]; norm_num
    refine ⟨ℓ_e, Set.Subset.antisymm ?_ ?_⟩
    · rw [← convexHull_pair]
      refine convexHull_min ?_ ?_
      · rintro _ (rfl | rfl)
        · exact ⟨(eV _).2.1, fun z hz ↦ by rw [hu_l1]; exact hℓ_le1 z hz⟩
        · exact ⟨(eV _).2.1, fun z hz ↦ by rw [hv_l1]; exact hℓ_le1 z hz⟩
      · intro x₁ hx₁ x₂ hx₂ a b ha hb hab
        refine ⟨Q.convex hx₁.1 hx₂.1 ha hb hab, fun z hz ↦ ?_⟩
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        calc ℓ_e z = (a + b) * ℓ_e z := by rw [hab, one_mul]
          _ = a * ℓ_e z + b * ℓ_e z := add_mul a b (ℓ_e z)
          _ ≤ a * ℓ_e x₁ + b * ℓ_e x₂ :=
              add_le_add (mul_le_mul_of_nonneg_left (hx₁.2 z hz) ha)
                (mul_le_mul_of_nonneg_left (hx₂.2 z hz) hb)
    · rintro x ⟨hxQ, hx_max⟩
      have heq_e : ℓ_e x = 1 := le_antisymm (hℓ_le1 x hxQ) (by
        have := hx_max _ (eV (D.tri t₀ i₀)).2.1; rwa [hu_l1] at this)
      rw [hQ_conv, convexHull_eq] at hxQ
      obtain ⟨ι, s_f, w, q_f, hw₀, hw₁, hq_mem, hx_cm⟩ := hxQ
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw₁] at hx_cm
      subst hx_cm
      have hmem_uv : ∀ m ∈ s_f, 0 < w m →
          q_f m ∈ ({(eV (D.tri t₀ i₀)).1, (eV (D.tri t₀ j₀)).1} : Set (Euc 3)) := by
        intro m hm hwm
        obtain ⟨vm, hvm_qf⟩ := hq_mem m hm
        by_contra hnot_uv
        rw [heV_val, heV_val, ← hvm_qf] at hnot_uv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot_uv
        have hlt_l : ℓ_e (q_f m) < 1 := by
          rw [← hvm_qf, hℓ_e]
          by_cases hm1 : ∃ a : Fin 3, D.tri t₁ a = vm
          · have hno2 : ∀ b : Fin 3, D.tri t₂ b ≠ vm := fun b hb ↦ by
              rcases honly_uv vm hm1 ⟨b, hb⟩ with h_eq | h_eq
              · exact hnot_uv.1 (congrArg D.pos h_eq)
              · exact hnot_uv.2 (congrArg D.pos h_eq)
            linarith [hin_le1 t₁ vm, D.inner_lt_off_tri t₂ vm hno2]
          · push Not at hm1
            linarith [D.inner_lt_off_tri t₁ vm hm1, hin_le1 t₂ vm]
        have hlt_sum : (∑ r ∈ s_f, w r * ℓ_e (q_f r)) < ∑ r ∈ s_f, w r * 1 := by
          refine Finset.sum_lt_sum (fun r hr ↦ ?_) ⟨m, hm, mul_lt_mul_of_pos_left hlt_l hwm⟩
          obtain ⟨vr, hvr⟩ := hq_mem r hr
          have hvrQ : q_f r ∈ Q.carrier := by
            rw [hQ_conv, ← hvr]; exact subset_convexHull ℝ _ ⟨vr, rfl⟩
          exact mul_le_mul_of_nonneg_left (hℓ_le1 _ hvrQ) (hw₀ r hr)
        rw [map_sum] at heq_e
        simp only [map_smul, smul_eq_mul] at heq_e
        rw [← Finset.sum_mul, hw₁, mul_one] at hlt_sum
        linarith
      rw [← convexHull_pair]
      let q' : ι → Euc 3 := fun r ↦ if 0 < w r then q_f r else (eV (D.tri t₀ i₀)).1
      have hsum_q' : (∑ r ∈ s_f, w r • q_f r) = ∑ r ∈ s_f, w r • q' r := by
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        dsimp only [q']; split_ifs with hp
        · rfl
        · simp [le_antisymm (not_lt.mp hp) (hw₀ r hr)]
      rw [hsum_q']
      exact (convex_convexHull ℝ _).sum_mem hw₀ hw₁ fun r hr ↦ by
        dsimp only [q']; split_ifs with hp
        · exact subset_convexHull ℝ _ (hmem_uv r hr hp)
        · exact subset_convexHull ℝ _ (Set.mem_insert _ _)
  -- Apply `facets_eq_of_edge_closed_triangles` to `S_tri := Finset.univ.image facetOfTri`:
  have := D.tri_nonempty
  let S_tri : Finset Q.Facet := Finset.univ.image facetOfTri
  have hS_eq : S_tri = Q.facets := by
    refine (facets_eq_of_edge_closed_triangles Q S_tri (Finset.subset_univ _)
      (Finset.univ_nonempty.image _) ?_ ?_).1
    · intro F hF
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hF
      refine ⟨?_, fun u hu v hv huv ↦ ?_⟩
      · rw [hfacet_verts t, Finset.card_image_of_injective Finset.univ
          (fun i j h ↦ D.tri_inj t (eV.injective h)), Finset.card_univ, Fintype.card_fin]
      · rw [hfacet_verts t] at hu hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
        exact hadj_tri t i j (fun hij ↦ huv (congrArg (fun k ↦ eV (D.tri t k)) hij))
    · intro F hF u hu v hv huv
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hF
      rw [hfacet_verts t] at hu hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      have hij : i ≠ j := fun h ↦ huv (congrArg (fun k ↦ eV (D.tri t k)) h)
      obtain ⟨t', i', j', ht'_ne, hi', hj'⟩ := D.edge_twin_ne t i j hij
      refine ⟨facetOfTri t', Finset.mem_image_of_mem _ (Finset.mem_univ t'),
        hfacet_inj.ne ht'_ne, ?_, ?_⟩
      · rw [hfacet_verts t', ← hi']; exact Finset.mem_image_of_mem _ (Finset.mem_univ i')
      · rw [hfacet_verts t', ← hj']; exact Finset.mem_image_of_mem _ (Finset.mem_univ j')
  -- Deduce `halfspace_subset_conv` by radial boundary hit from `0 ∈ interior Q.carrier`:
  have hhalf_conv : ∀ x : Euc 3,
      (∀ t : Tri, ⟪D.normal t, x⟫ ≤ 1) → x ∈ convexHull ℝ (Set.range D.pos) := by
    intro x hx
    rw [← hQ_conv]
    by_contra hx_not
    have h0_Q : (0 : Euc 3) ∈ Q.carrier := interior_subset h0_int
    have hx_ne0 : x ≠ 0 := fun h0 ↦ hx_not (h0 ▸ h0_Q)
    have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne0
    let H_rad := radialBoundaryHomeomorph Q h0_int one_pos
    let dir_x : Metric.sphere (0 : Euc 3) 1 :=
      ⟨0 + ‖x‖⁻¹ • x, by
        rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnx_pos), inv_mul_cancel₀ hnx_pos.ne']⟩
    let y_fr := H_rad.symm dir_x
    set y_val : Euc 3 := y_fr.1
    have hy_fr : y_val ∈ frontier Q.carrier := y_fr.2
    have hy_Q : y_val ∈ Q.carrier := Q.isClosed.frontier_subset hy_fr
    have hsymm := coe_radialBoundaryHomeomorph_symm_apply Q h0_int one_pos dir_x
    set g_x := gauge (polytopeGaugeSet Q 0) (‖x‖⁻¹ • x)
    have hgx_pos : 0 < g_x :=
      gauge_polytopeGaugeSet_pos Q h0_int (smul_ne_zero (inv_ne_zero hnx_pos.ne') hx_ne0)
    have hy_eq : y_val = (g_x⁻¹ * ‖x‖⁻¹) • x := by
      dsimp [y_val, y_fr]
      rw [hsymm]
      dsimp [radialBoundaryInv, dir_x, g_x]
      rw [zero_add, sub_zero, zero_add, smul_smul]
    set lam := g_x⁻¹ * ‖x‖⁻¹
    have hlam_pos : 0 < lam := mul_pos (inv_pos.mpr hgx_pos) (inv_pos.mpr hnx_pos)
    have hlam_lt1 : lam < 1 := by
      by_contra hge1
      push Not at hge1
      have hinv_le1 : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge1
      have hx_comb : x = (1 - lam⁻¹) • (0 : Euc 3) + lam⁻¹ • y_val := by
        rw [hy_eq, smul_zero, zero_add, smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]
      exact hx_not (hx_comb ▸ Q.convex h0_Q hy_Q (by linarith) (inv_nonneg.mpr hlam_pos.le)
        (by ring))
    rw [Q.frontier_eq_biUnion_facets, ← hS_eq] at hy_fr
    obtain ⟨F, hF_S, hy_F⟩ := Set.mem_iUnion₂.mp hy_fr
    obtain ⟨t₀, _, rfl⟩ := Finset.mem_image.mp hF_S
    have hin_y : ⟪D.normal t₀, y_val⟫ = 1 := hfacet_on1 t₀ y_val hy_F
    rw [hy_eq, inner_smul_right] at hin_y
    have hle := mul_le_mul_of_nonneg_left (hx t₀) hlam_pos.le
    linarith
  exact ⟨hex_avoid, hhalf_conv, hedge_full⟩

def ClosedTriData3.toSupportTriData3 {Vert Tri : Type} [Fintype Vert] [DecidableEq Vert]
    [Fintype Tri] [DecidableEq Tri] (D : ClosedTriData3 Vert Tri) :
    SupportTriData3 Vert Tri where
  vert_nonempty := D.vert_nonempty
  tri_nonempty := D.tri_nonempty
  pos := D.pos
  pos_inj := D.pos_inj
  tri := D.tri
  tri_inj := D.tri_inj
  tri_set_inj := D.tri_set_inj
  vert_surj := D.vert_surj
  exists_tri_avoid := D.support_props.1
  normal := D.normal
  zero_mem_conv := interior_subset D.zero_mem_interior
  inner_on_tri := D.inner_on_tri
  inner_lt_off_tri := D.inner_lt_off_tri
  cross_ne_zero := D.cross_ne_zero
  halfspace_subset_conv := D.support_props.2.1
  edge_twin := D.support_props.2.2

/-! #### 4.1 Subdivided Octahedron Base $H_n$ (`octSubPolytope`) -/

/-- Centered integer coordinate `i - n ∈ [-n, n]` for `i : Fin (2 * n + 1)`. -/
def octCoord (n : ℕ) (i : Fin (2 * n + 1)) : ℤ :=
  (i.1 : ℤ) - (n : ℤ)

/-- Vertex index type of the $n$-subdivided octahedron $H_n$: integer triples `(x, y, z)` with
`|x| + |y| + |z| = n`. -/
def OctSubVert (n : ℕ) : Type :=
  {q : Fin (2 * n + 1) × Fin (2 * n + 1) × Fin (2 * n + 1) //
    |octCoord n q.1| + |octCoord n q.2.1| + |octCoord n q.2.2| = (n : ℤ)}

instance (n : ℕ) : DecidableEq (OctSubVert n) := inferInstanceAs (DecidableEq {_q // _})
instance (n : ℕ) : Fintype (OctSubVert n) := Subtype.fintype _

def octX {n : ℕ} (q : OctSubVert n) : ℤ := octCoord n q.1.1
def octY {n : ℕ} (q : OctSubVert n) : ℤ := octCoord n q.1.2.1
def octZ {n : ℕ} (q : OctSubVert n) : ℤ := octCoord n q.1.2.2

-- tier: T1
private lemma octVert_abs_sum {n : ℕ} (q : OctSubVert n) :
    |octX q| + |octY q| + |octZ q| = (n : ℤ) := q.2

-- tier: T1
private lemma octVert_ext {n : ℕ} {q₁ q₂ : OctSubVert n}
    (hx : octX q₁ = octX q₂) (hy : octY q₁ = octY q₂) (hz : octZ q₁ = octZ q₂) :
    q₁ = q₂ := by
  dsimp [octX, octY, octZ, octCoord] at hx hy hz
  exact Subtype.ext (Prod.ext (Fin.ext (by omega))
    (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

/-- Constructor of `OctSubVert n` from integer `(x, y, z)` with `|x| + |y| + |z| = n`. -/
def mkOctVert (n : ℕ) (x y z : ℤ) (h : |x| + |y| + |z| = (n : ℤ)) : OctSubVert n :=
  have hlt_x : (x + (n : ℤ)).toNat < 2 * n + 1 := by
    have := neg_abs_le x; have := le_abs_self x
    have := abs_nonneg y; have := abs_nonneg z; omega
  have hlt_y : (y + (n : ℤ)).toNat < 2 * n + 1 := by
    have := neg_abs_le y; have := le_abs_self y
    have := abs_nonneg x; have := abs_nonneg z; omega
  have hlt_z : (z + (n : ℤ)).toNat < 2 * n + 1 := by
    have := neg_abs_le z; have := le_abs_self z
    have := abs_nonneg x; have := abs_nonneg y; omega
  ⟨(⟨(x + (n : ℤ)).toNat, hlt_x⟩, ⟨(y + (n : ℤ)).toNat, hlt_y⟩, ⟨(z + (n : ℤ)).toNat, hlt_z⟩), by
    have hx : octCoord n ⟨(x + (n : ℤ)).toNat, hlt_x⟩ = x := by
      dsimp [octCoord]
      have := neg_abs_le x; have := abs_nonneg y; have := abs_nonneg z; omega
    have hy : octCoord n ⟨(y + (n : ℤ)).toNat, hlt_y⟩ = y := by
      dsimp [octCoord]
      have := neg_abs_le y; have := abs_nonneg x; have := abs_nonneg z; omega
    have hz : octCoord n ⟨(z + (n : ℤ)).toNat, hlt_z⟩ = z := by
      dsimp [octCoord]
      have := neg_abs_le z; have := abs_nonneg x; have := abs_nonneg y; omega
    rw [hx, hy, hz]; exact h⟩

-- tier: T1
@[simp]
private lemma octXYZ_mkOctVert (n : ℕ) (x y z : ℤ) (h : |x| + |y| + |z| = (n : ℤ)) :
    octX (mkOctVert n x y z h) = x ∧
    octY (mkOctVert n x y z h) = y ∧
    octZ (mkOctVert n x y z h) = z := by
  have hx1 := neg_abs_le x; have hy1 := neg_abs_le y; have hz1 := neg_abs_le z
  have hx := abs_nonneg x; have hy := abs_nonneg y; have hz := abs_nonneg z
  refine ⟨?_, ?_, ?_⟩ <;> (dsimp [octX, octY, octZ, mkOctVert, octCoord]; omega)

def octSgn (b : Bool) : ℤ := if b then 1 else -1
def octSgnR (b : Bool) : ℝ := if b then 1 else -1

-- tier: T1
private lemma octSgn_props (b : Bool) :
    ((octSgn b : ℤ) : ℝ) = octSgnR b ∧
    |octSgn b| = 1 ∧
    octSgn b * octSgn b = 1 ∧
    octSgnR b * octSgnR b = 1 := by
  cases b <;> simp [octSgn, octSgnR]

/-- Triangle index type of the $n$-subdivided octahedron $H_n$: `8` sign octants times an `n × n`
grid pairing `n(n+1)/2` upward (`a + b < n`) and `n(n-1)/2` downward (`n ≤ a + b`) triangles. -/
abbrev OctSubTri (n : ℕ) : Type := (Bool × Bool × Bool) × (Fin n × Fin n)

/-- Radial convexity parameter $\varepsilon_n := 1 / (64 n^3)$ for `octSubPolytope n`. -/
def octEps (n : ℕ) : ℝ := 1 / (64 * (n : ℝ) ^ 3)

def octIntVec {n : ℕ} (q : OctSubVert n) : Euc 3 :=
  WithLp.toLp 2 ![(octX q : ℝ), (octY q : ℝ), (octZ q : ℝ)]

def octRho (n : ℕ) (q : OctSubVert n) : ℝ :=
  ((n : ℝ) + octEps n * ((octX q : ℝ) ^ 2 + (octY q : ℝ) ^ 2 + (octZ q : ℝ) ^ 2))⁻¹

def octPos (n : ℕ) (q : OctSubVert n) : Euc 3 :=
  octRho n q • octIntVec q

/-- Unsigned vertex coordinates `(U_x, U_y, U_z)` of the `i`-th vertex of `t : OctSubTri n`. -/
def octUnsigned (n : ℕ) (t : OctSubTri n) (i : Fin 3) : ℕ × ℕ × ℕ :=
  let a := t.2.1.1
  let b := t.2.2.1
  if a + b < n then
    let c := n - 1 - a - b
    ![(a + 1, b, c), (a, b + 1, c), (a, b, c + 1)] i
  else
    let A := n - 1 - a
    let B := n - 1 - b
    let C := a + b - n
    ![(A + 1, B + 1, C), (A + 1, B, C + 1), (A, B + 1, C + 1)] i

-- tier: T1
private lemma octUnsigned_sum {n : ℕ} (_hn : 2 ≤ n) (t : OctSubTri n) (i : Fin 3) :
    (octUnsigned n t i).1 + (octUnsigned n t i).2.1 + (octUnsigned n t i).2.2 = n := by
  have ha := t.2.1.2; have hb := t.2.2.2
  dsimp [octUnsigned]
  split_ifs with hlt <;> (fin_cases i <;> dsimp <;> omega)

/-- Triangle vertex map `octTri n hn : OctSubTri n → Fin 3 → OctSubVert n`. -/
def octTri (n : ℕ) (hn : 2 ≤ n) (t : OctSubTri n) (i : Fin 3) : OctSubVert n :=
  let u := octUnsigned n t i
  mkOctVert n
    (octSgn t.1.1 * (u.1 : ℤ))
    (octSgn t.1.2.1 * (u.2.1 : ℤ))
    (octSgn t.1.2.2 * (u.2.2 : ℤ))
    (by
      have hs := octUnsigned_sum hn t i
      rw [abs_mul, abs_mul, abs_mul, (octSgn_props t.1.1).2.1, (octSgn_props t.1.2.1).2.1,
        (octSgn_props t.1.2.2).2.1, one_mul, one_mul, one_mul,
        Int.abs_natCast, Int.abs_natCast, Int.abs_natCast]
      exact_mod_cast hs)

/-- Outward supporting normal `octNormal n t` with `⟪octNormal n t, octPos n (octTri t i)⟫ = 1`. -/
def octNormal (n : ℕ) (t : OctSubTri n) : Euc 3 :=
  let a := t.2.1.1
  let b := t.2.2.1
  let α : ℝ := if a + b < n then (a : ℝ) else ((n - 1 - a : ℕ) : ℝ) + 1
  let β : ℝ := if a + b < n then (b : ℝ) else ((n - 1 - b : ℕ) : ℝ) + 1
  let γ : ℝ := if a + b < n then ((n - 1 - a - b : ℕ) : ℝ) else ((a + b - n : ℕ) : ℝ) + 1
  let c : ℝ := (1 - (α ^ 2 + β ^ 2 + γ ^ 2)) / (n : ℝ)
  WithLp.toLp 2
    ![octSgnR t.1.1 * (1 + octEps n * (2 * α + c)),
      octSgnR t.1.2.1 * (1 + octEps n * (2 * β + c)),
      octSgnR t.1.2.2 * (1 + octEps n * (2 * γ + c))]

-- tier: T2
theorem octSub_tri_combinatorics {n : ℕ} (hn : 2 ≤ n) :
    (∀ t : OctSubTri n, Function.Injective (octTri n hn t)) ∧
    (∀ {t₁ t₂ : OctSubTri n},
      (∀ i : Fin 3, ∃ j : Fin 3, octTri n hn t₂ j = octTri n hn t₁ i) → t₁ = t₂) ∧
    (∀ v : OctSubVert n, ∃ (t : OctSubTri n) (i : Fin 3), octTri n hn t i = v) ∧
    (∀ (t : OctSubTri n) (i j : Fin 3), i ≠ j →
      ∃ (t' : OctSubTri n) (i' j' : Fin 3),
        t' ≠ t ∧ octTri n hn t' i' = octTri n hn t i ∧ octTri n hn t' j' = octTri n hn t j) := by
  have hsgn_ne0 : ∀ b : Bool, octSgn b ≠ 0 := by intro b; cases b <;> decide
  have hxyz_tri : ∀ (t : OctSubTri n) (i : Fin 3),
      octX (octTri n hn t i) = octSgn t.1.1 * ((octUnsigned n t i).1 : ℤ) ∧
      octY (octTri n hn t i) = octSgn t.1.2.1 * ((octUnsigned n t i).2.1 : ℤ) ∧
      octZ (octTri n hn t i) = octSgn t.1.2.2 * ((octUnsigned n t i).2.2 : ℤ) := by
    intro t i; dsimp [octTri]; exact octXYZ_mkOctVert n _ _ _ _
  -- 1. `tri_inj`:
  have htri_inj : ∀ t : OctSubTri n, Function.Injective (octTri n hn t) := by
    intro t i j hij
    have hx := mul_left_cancel₀ (hsgn_ne0 t.1.1)
      (((hxyz_tri t i).1.symm.trans (congrArg octX hij)).trans (hxyz_tri t j).1)
    have hy := mul_left_cancel₀ (hsgn_ne0 t.1.2.1)
      (((hxyz_tri t i).2.1.symm.trans (congrArg octY hij)).trans (hxyz_tri t j).2.1)
    have ha := t.2.1.2; have hb := t.2.2.2
    dsimp [octUnsigned] at hx hy
    split_ifs at hx hy with hlt <;>
      (fin_cases i <;> fin_cases j <;> first | rfl | (dsimp at hx hy; omega))
  -- 2. `tri_set_inj` via vertex coordinate sums:
  have htri_sum_spec : ∀ t : OctSubTri n,
      let S := Finset.univ.image (octTri n hn t)
      let sx_sum := ∑ v ∈ S, octX v
      let sy_sum := ∑ v ∈ S, octY v
      let sz_sum := ∑ v ∈ S, octZ v
      (0 < sx_sum ↔ t.1.1 = true) ∧
      (0 < sy_sum ↔ t.1.2.1 = true) ∧
      (0 < sz_sum ↔ t.1.2.2 = true) ∧
      (if t.2.1.1 + t.2.2.1 < n then
        |sx_sum| = 3 * (t.2.1.1 : ℤ) + 1 ∧ |sy_sum| = 3 * (t.2.2.1 : ℤ) + 1
      else
        |sx_sum| = 3 * ((n - 1 - t.2.1.1 : ℕ) : ℤ) + 2 ∧
        |sy_sum| = 3 * ((n - 1 - t.2.2.1 : ℕ) : ℤ) + 2) := by
    rintro ⟨⟨sx, sy, sz⟩, ⟨a, b⟩⟩
    dsimp only
    rw [Finset.sum_image (fun _ _ _ _ h ↦ htri_inj _ h),
      Finset.sum_image (fun _ _ _ _ h ↦ htri_inj _ h),
      Finset.sum_image (fun _ _ _ _ h ↦ htri_inj _ h),
      Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [hxyz_tri]
    have ha := a.2; have hb := b.2
    dsimp only [octUnsigned]
    split_ifs with hlt
    · simp only [Matrix.cons_val_zero, vec3_val_one, vec3_val_two, Nat.cast_add, Nat.cast_one]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · cases sx <;> dsimp [octSgn]
        · simp only [Bool.false_eq_true, iff_false]; omega
        · simp only [iff_true]; omega
      · cases sy <;> dsimp [octSgn]
        · simp only [Bool.false_eq_true, iff_false]; omega
        · simp only [iff_true]; omega
      · cases sz <;> dsimp [octSgn]
        · simp only [Bool.false_eq_true, iff_false]; omega
        · simp only [iff_true]; omega
      · cases sx <;> dsimp [octSgn]
        · rw [abs_of_neg (by omega)]; omega
        · rw [abs_of_pos (by omega)]; omega
      · cases sy <;> dsimp [octSgn]
        · rw [abs_of_neg (by omega)]; omega
        · rw [abs_of_pos (by omega)]; omega
    · simp only [Matrix.cons_val_zero, vec3_val_one, vec3_val_two, Nat.cast_add, Nat.cast_one]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · cases sx <;> dsimp [octSgn]
        · simp only [Bool.false_eq_true, iff_false]; omega
        · simp only [iff_true]; omega
      · cases sy <;> dsimp [octSgn]
        · simp only [Bool.false_eq_true, iff_false]; omega
        · simp only [iff_true]; omega
      · cases sz <;> dsimp [octSgn]
        · simp only [Bool.false_eq_true, iff_false]; omega
        · simp only [iff_true]; omega
      · cases sx <;> dsimp [octSgn]
        · rw [abs_of_neg (by omega)]; omega
        · rw [abs_of_pos (by omega)]; omega
      · cases sy <;> dsimp [octSgn]
        · rw [abs_of_neg (by omega)]; omega
        · rw [abs_of_pos (by omega)]; omega
  have htri_set_inj : ∀ {t₁ t₂ : OctSubTri n},
      (∀ i : Fin 3, ∃ j : Fin 3, octTri n hn t₂ j = octTri n hn t₁ i) → t₁ = t₂ := by
    intro t₁ t₂ hsub
    have hfin_eq : Finset.univ.image (octTri n hn t₁) = Finset.univ.image (octTri n hn t₂) := by
      apply Finset.eq_of_subset_of_card_le
      · intro v hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨j, hj⟩ := hsub i
        exact hj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
      · rw [Finset.card_image_of_injective Finset.univ (htri_inj t₁),
          Finset.card_image_of_injective Finset.univ (htri_inj t₂)]
    have sp1 := htri_sum_spec t₁
    have sp2 := htri_sum_spec t₂
    dsimp only at sp1 sp2
    rw [hfin_eq] at sp1
    have hsx : t₁.1.1 = t₂.1.1 := Bool.eq_iff_iff.mpr (sp1.1.symm.trans sp2.1)
    have hsy : t₁.1.2.1 = t₂.1.2.1 := Bool.eq_iff_iff.mpr (sp1.2.1.symm.trans sp2.2.1)
    have hsz : t₁.1.2.2 = t₂.1.2.2 := Bool.eq_iff_iff.mpr (sp1.2.2.1.symm.trans sp2.2.2.1)
    have h4_1 := sp1.2.2.2; have h4_2 := sp2.2.2.2
    have ha1 := t₁.2.1.2; have hb1 := t₁.2.2.2
    have ha2 := t₂.2.1.2; have hb2 := t₂.2.2.2
    have hab : t₁.2 = t₂.2 := by
      by_cases hlt1 : t₁.2.1.1 + t₁.2.2.1 < n <;> by_cases hlt2 : t₂.2.1.1 + t₂.2.2.1 < n
      · simp only [hlt1, ↓reduceIte] at h4_1
        simp only [hlt2, ↓reduceIte] at h4_2
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      · simp only [hlt1, ↓reduceIte] at h4_1
        simp only [hlt2, ↓reduceIte] at h4_2
        omega
      · simp only [hlt1, ↓reduceIte] at h4_1
        simp only [hlt2, ↓reduceIte] at h4_2
        omega
      · simp only [hlt1, ↓reduceIte] at h4_1
        simp only [hlt2, ↓reduceIte] at h4_2
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    exact Prod.ext (Prod.ext hsx (Prod.ext hsy hsz)) hab
  -- 3. `vert_surj`:
  have hvert_surj : ∀ v : OctSubVert n, ∃ (t : OctSubTri n) (i : Fin 3), octTri n hn t i = v := by
    intro v
    set sx := decide (0 ≤ octX v)
    set sy := decide (0 ≤ octY v)
    set sz := decide (0 ≤ octZ v)
    set X := (octX v).natAbs
    set Y := (octY v).natAbs
    set Z := (octZ v).natAbs
    have hsum_int := octVert_abs_sum v
    have hXYZ : X + Y + Z = n := by
      have hcast : ((X + Y + Z : ℕ) : ℤ) = (n : ℤ) := by
        simp only [Nat.cast_add, X, Y, Z, Int.natCast_natAbs]
        exact hsum_int
      exact Int.ofNat.inj hcast
    have hsgn_abs : ∀ z : ℤ, octSgn (decide (0 ≤ z)) * (z.natAbs : ℤ) = z := fun z ↦ by
      rw [Int.natCast_natAbs]
      rcases le_or_gt 0 z with h0 | h0
      · rw [decide_eq_true h0, abs_of_nonneg h0]; dsimp [octSgn]; ring
      · rw [decide_eq_false h0.not_ge, abs_of_neg h0]; dsimp [octSgn]; ring
    have hsgn_x : octSgn sx * (X : ℤ) = octX v := hsgn_abs (octX v)
    have hsgn_y : octSgn sy * (Y : ℤ) = octY v := hsgn_abs (octY v)
    have hsgn_z : octSgn sz * (Z : ℤ) = octZ v := hsgn_abs (octZ v)
    by_cases hX : 1 ≤ X
    · have hlt0 : X - 1 + Y < n := by omega
      refine ⟨((sx, sy, sz), (⟨X - 1, by omega⟩, ⟨Y, by omega⟩)), 0, octVert_ext ?_ ?_ ?_⟩
      · simp only [hxyz_tri, octUnsigned, hlt0, ↓reduceIte]; dsimp
        rw [← hsgn_x]; congr 1; omega
      · simp only [hxyz_tri, octUnsigned, hlt0, ↓reduceIte]; dsimp; exact hsgn_y
      · simp only [hxyz_tri, octUnsigned, hlt0, ↓reduceIte]; dsimp
        rw [← hsgn_z]; congr 1; omega
    · by_cases hY : 1 ≤ Y
      · have hlt1 : 0 + (Y - 1) < n := by omega
        refine ⟨((sx, sy, sz), (⟨0, by omega⟩, ⟨Y - 1, by omega⟩)), 1, octVert_ext ?_ ?_ ?_⟩
        · simp only [hxyz_tri, octUnsigned, hlt1, ↓reduceIte]; dsimp
          rw [← hsgn_x]; congr 1; omega
        · simp only [hxyz_tri, octUnsigned, hlt1, ↓reduceIte]; dsimp
          rw [← hsgn_y]; congr 1; omega
        · simp only [hxyz_tri, octUnsigned, hlt1, ↓reduceIte]; dsimp
          rw [← hsgn_z]; congr 1; omega
      · have hlt2 : 0 + 0 < n := by omega
        refine ⟨((sx, sy, sz), (⟨0, by omega⟩, ⟨0, by omega⟩)), 2, octVert_ext ?_ ?_ ?_⟩
        · simp only [hxyz_tri, octUnsigned, hlt2, ↓reduceIte]; dsimp
          rw [← hsgn_x]; congr 1; omega
        · simp only [hxyz_tri, octUnsigned, hlt2, ↓reduceIte]; dsimp
          rw [← hsgn_y]; congr 1; omega
        · simp only [hxyz_tri, octUnsigned, hlt2, ↓reduceIte]; dsimp
          rw [← hsgn_z]; congr 1; omega
  -- 4. `edge_twin_ne`: check ordered base pairs `(0,1), (1,2), (0,2)` and swap:
  have hedge_base : ∀ t : OctSubTri n,
      (∃ (t' : OctSubTri n) (i' j' : Fin 3),
        t' ≠ t ∧ octTri n hn t' i' = octTri n hn t 0 ∧ octTri n hn t' j' = octTri n hn t 1) ∧
      (∃ (t' : OctSubTri n) (i' j' : Fin 3),
        t' ≠ t ∧ octTri n hn t' i' = octTri n hn t 1 ∧ octTri n hn t' j' = octTri n hn t 2) ∧
      (∃ (t' : OctSubTri n) (i' j' : Fin 3),
        t' ≠ t ∧ octTri n hn t' i' = octTri n hn t 0 ∧ octTri n hn t' j' = octTri n hn t 2) := by
    rintro ⟨⟨sx, sy, sz⟩, ⟨a, b⟩⟩
    have ha := a.2; have hb := b.2
    by_cases hlt : a.1 + b.1 < n
    · -- Up triangle `(A, B, C) = (a.1, b.1, n - 1 - a.1 - b.1)`:
      refine ⟨?_, ?_, ?_⟩
      · by_cases hC : 1 ≤ n - 1 - a.1 - b.1
        · let t' : OctSubTri n :=
            ((sx, sy, sz), (⟨n - 1 - a.1, by omega⟩, ⟨n - 1 - b.1, by omega⟩))
          have hge' : ¬ (t'.2.1.1 + t'.2.2.1 < n) := by dsimp [t']; omega
          refine ⟨t', 1, 2, fun h ↦ hge' (by rw [h]; exact hlt),
            octVert_ext ?_ ?_ ?_, octVert_ext ?_ ?_ ?_⟩
          all_goals {
            simp only [hxyz_tri, octUnsigned, hlt, hge', ↓reduceIte, t']
            dsimp; congr 1; omega
          }
        · let t' : OctSubTri n := ((sx, sy, !sz), (a, b))
          have hne_t : t' ≠ ((sx, sy, sz), (a, b)) := by
            intro h; have h1 := congrArg (fun q ↦ q.1.2.2) h; cases sz <;> simp [t'] at h1
          refine ⟨t', 0, 1, hne_t,
            octVert_ext ?_ ?_ ?_, octVert_ext ?_ ?_ ?_⟩
          all_goals {
            simp only [hxyz_tri, octUnsigned, hlt, ↓reduceIte, t']
            first | rfl | { dsimp; rw [show n - 1 - a.1 - b.1 = 0 by omega]; simp }
          }
      · by_cases hA : 1 ≤ a.1
        · let t' : OctSubTri n :=
            ((sx, sy, sz), (⟨n - a.1, by omega⟩, ⟨n - 1 - b.1, by omega⟩))
          have hge' : ¬ (t'.2.1.1 + t'.2.2.1 < n) := by dsimp [t']; omega
          refine ⟨t', 0, 1, fun h ↦ hge' (by rw [h]; exact hlt),
            octVert_ext ?_ ?_ ?_, octVert_ext ?_ ?_ ?_⟩
          all_goals {
            simp only [hxyz_tri, octUnsigned, hlt, hge', ↓reduceIte, t']
            dsimp; congr 1; omega
          }
        · let t' : OctSubTri n := ((!sx, sy, sz), (a, b))
          have hne_t : t' ≠ ((sx, sy, sz), (a, b)) := by
            intro h; have h1 := congrArg (fun q ↦ q.1.1) h; cases sx <;> simp [t'] at h1
          refine ⟨t', 1, 2, hne_t,
            octVert_ext ?_ ?_ ?_, octVert_ext ?_ ?_ ?_⟩
          all_goals {
            simp only [hxyz_tri, octUnsigned, hlt, ↓reduceIte, t']
            first | rfl | { dsimp; rw [show a.1 = 0 by omega]; simp }
          }
      · by_cases hB : 1 ≤ b.1
        · let t' : OctSubTri n :=
            ((sx, sy, sz), (⟨n - 1 - a.1, by omega⟩, ⟨n - b.1, by omega⟩))
          have hge' : ¬ (t'.2.1.1 + t'.2.2.1 < n) := by dsimp [t']; omega
          refine ⟨t', 0, 2, fun h ↦ hge' (by rw [h]; exact hlt),
            octVert_ext ?_ ?_ ?_, octVert_ext ?_ ?_ ?_⟩
          all_goals {
            simp only [hxyz_tri, octUnsigned, hlt, hge', ↓reduceIte, t']
            dsimp; congr 1; omega
          }
        · let t' : OctSubTri n := ((sx, !sy, sz), (a, b))
          have hne_t : t' ≠ ((sx, sy, sz), (a, b)) := by
            intro h; have h1 := congrArg (fun q ↦ q.1.2.1) h; cases sy <;> simp [t'] at h1
          refine ⟨t', 0, 2, hne_t,
            octVert_ext ?_ ?_ ?_, octVert_ext ?_ ?_ ?_⟩
          all_goals {
            simp only [hxyz_tri, octUnsigned, hlt, ↓reduceIte, t']
            first | rfl | { dsimp; rw [show b.1 = 0 by omega]; simp }
          }
    · -- Down triangle `(A, B, C) = (n - 1 - a.1, n - 1 - b.1, a.1 + b.1 - n)`:
      refine ⟨?_, ?_, ?_⟩
      · let t' : OctSubTri n :=
          ((sx, sy, sz), (⟨n - a.1, by omega⟩, ⟨n - 1 - b.1, by omega⟩))
        have hlt' : t'.2.1.1 + t'.2.2.1 < n := by dsimp [t']; omega
        have hne' : t' ≠ ((sx, sy, sz), (a, b)) := fun h ↦ by
          have h2 := congrArg Prod.snd h; rw [h2] at hlt'; exact hlt hlt'
        refine ⟨t', 1, 2, hne', octVert_ext ?_ ?_ ?_, octVert_ext ?_ ?_ ?_⟩
        all_goals {
          simp only [hxyz_tri, octUnsigned, hlt, hlt', ↓reduceIte, t']
          first | rfl | (dsimp; congr 1; exact_mod_cast (by omega))
        }
      · let t' : OctSubTri n :=
          ((sx, sy, sz), (⟨n - 1 - a.1, by omega⟩, ⟨n - 1 - b.1, by omega⟩))
        have hlt' : t'.2.1.1 + t'.2.2.1 < n := by dsimp [t']; omega
        have hne' : t' ≠ ((sx, sy, sz), (a, b)) := fun h ↦ by
          have h2 := congrArg Prod.snd h; rw [h2] at hlt'; exact hlt hlt'
        refine ⟨t', 0, 1, hne', octVert_ext ?_ ?_ ?_, octVert_ext ?_ ?_ ?_⟩
        all_goals {
          simp only [hxyz_tri, octUnsigned, hlt, hlt', ↓reduceIte, t']
          first | rfl | (dsimp; congr 1; exact_mod_cast (by omega))
        }
      · let t' : OctSubTri n :=
          ((sx, sy, sz), (⟨n - 1 - a.1, by omega⟩, ⟨n - b.1, by omega⟩))
        have hlt' : t'.2.1.1 + t'.2.2.1 < n := by dsimp [t']; omega
        have hne' : t' ≠ ((sx, sy, sz), (a, b)) := fun h ↦ by
          have h2 := congrArg Prod.snd h; rw [h2] at hlt'; exact hlt hlt'
        refine ⟨t', 0, 2, hne', octVert_ext ?_ ?_ ?_, octVert_ext ?_ ?_ ?_⟩
        all_goals {
          simp only [hxyz_tri, octUnsigned, hlt, hlt', ↓reduceIte, t']
          first | rfl | (dsimp; congr 1; exact_mod_cast (by omega))
        }
  refine ⟨htri_inj, htri_set_inj, hvert_surj, fun t i j hij ↦ ?_⟩
  obtain ⟨h01, h12, h02⟩ := hedge_base t
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact h01
  · exact h02
  · obtain ⟨t', i', j', hne, h1, h2⟩ := h01; exact ⟨t', j', i', hne, h2, h1⟩
  · exact (hij rfl).elim
  · exact h12
  · obtain ⟨t', i', j', hne, h1, h2⟩ := h02; exact ⟨t', j', i', hne, h2, h1⟩
  · obtain ⟨t', i', j', hne, h1, h2⟩ := h12; exact ⟨t', j', i', hne, h2, h1⟩
  · exact (hij rfl).elim

-- tier: T2
theorem octSub_rho_and_inj {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (octPos n) ∧
    (∀ q : OctSubVert n,
      0 < octRho n q ∧ (2 * (n : ℝ))⁻¹ ≤ octRho n q ∧ octRho n q ≤ (n : ℝ)⁻¹ ∧
      ‖octPos n q‖ ≤ 1) := by
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hε_pos : 0 < octEps n := by dsimp [octEps]; positivity
  have hin3 : ∀ a b : Euc 3, ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := fun a b ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
  have hn3 : ∀ a : Euc 3, ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := fun a ↦ by
    rw [← real_inner_self_eq_norm_sq, hin3]; ring
  have hrho_bounds : ∀ q : OctSubVert n,
      0 < octRho n q ∧ (2 * (n : ℝ))⁻¹ ≤ octRho n q ∧ octRho n q ≤ (n : ℝ)⁻¹ ∧
      ‖octPos n q‖ ≤ 1 := by
    intro q
    have hsum_int := octVert_abs_sum q
    have hsum_r : |(octX q : ℝ)| + |(octY q : ℝ)| + |(octZ q : ℝ)| = (n : ℝ) := by
      have hcast : ((|octX q| + |octY q| + |octZ q| : ℤ) : ℝ) = (n : ℝ) := by
        exact_mod_cast hsum_int
      simpa only [Int.cast_add, Int.cast_abs] using hcast
    set S_q : ℝ := (octX q : ℝ) ^ 2 + (octY q : ℝ) ^ 2 + (octZ q : ℝ) ^ 2
    have hSq_nn : 0 ≤ S_q := by positivity
    have hSq_le : S_q ≤ (n : ℝ) ^ 2 := by
      have h1 : (|(octX q : ℝ)| + |(octY q : ℝ)| + |(octZ q : ℝ)|) ^ 2 - S_q =
          2 * (|(octX q : ℝ)| * |(octY q : ℝ)| + |(octY q : ℝ)| * |(octZ q : ℝ)| +
            |(octZ q : ℝ)| * |(octX q : ℝ)|) := by
        dsimp [S_q]
        rw [← sq_abs (octX q : ℝ), ← sq_abs (octY q : ℝ), ← sq_abs (octZ q : ℝ)]; ring
      rw [hsum_r] at h1
      nlinarith [abs_nonneg (octX q : ℝ), abs_nonneg (octY q : ℝ), abs_nonneg (octZ q : ℝ)]
    have hden_pos : 0 < (n : ℝ) + octEps n * S_q := by positivity
    have hden_le : (n : ℝ) + octEps n * S_q ≤ 2 * (n : ℝ) := by
      have hε_sq : octEps n * S_q ≤ octEps n * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hSq_le hε_pos.le
      have hval : octEps n * (n : ℝ) ^ 2 = 1 / (64 * (n : ℝ)) := by
        dsimp [octEps]; field_simp [hn_pos.ne']
      rw [hval] at hε_sq
      have hlt1 : 1 / (64 * (n : ℝ)) ≤ (n : ℝ) := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      linarith
    have hrho_pos : 0 < octRho n q := inv_pos.mpr hden_pos
    have hrho_lo : (2 * (n : ℝ))⁻¹ ≤ octRho n q := inv_anti₀ hden_pos hden_le
    have hrho_hi : octRho n q ≤ (n : ℝ)⁻¹ :=
      inv_anti₀ hn_pos (by linarith [mul_nonneg hε_pos.le hSq_nn])
    have hnorm_le1 : ‖octPos n q‖ ≤ 1 := by
      have hsq : ‖octPos n q‖ ^ 2 ≤ 1 := by
        rw [octPos, norm_smul, Real.norm_eq_abs, abs_of_pos hrho_pos, mul_pow, hn3 (octIntVec q)]
        dsimp [octIntVec]
        change octRho n q ^ 2 * S_q ≤ 1
        calc octRho n q ^ 2 * S_q
            ≤ ((n : ℝ)⁻¹) ^ 2 * (n : ℝ) ^ 2 :=
              mul_le_mul (pow_le_pow_left₀ hrho_pos.le hrho_hi 2) hSq_le hSq_nn (by positivity)
          _ = 1 := by field_simp [hn_pos.ne']
      nlinarith [norm_nonneg (octPos n q)]
    exact ⟨hrho_pos, hrho_lo, hrho_hi, hnorm_le1⟩
  have hpos_inj : Function.Injective (octPos n) := by
    intro q₁ q₂ heq
    have hl1 : ∀ q : OctSubVert n,
        |(octPos n q) 0| + |(octPos n q) 1| + |(octPos n q) 2| = octRho n q * (n : ℝ) := by
      intro q
      have hr_pos := (hrho_bounds q).1
      have hsum_r : |(octX q : ℝ)| + |(octY q : ℝ)| + |(octZ q : ℝ)| = (n : ℝ) := by
        simpa only [Int.cast_add, Int.cast_abs] using
          (by exact_mod_cast octVert_abs_sum q :
            ((|octX q| + |octY q| + |octZ q| : ℤ) : ℝ) = (n : ℝ))
      dsimp [octPos, octIntVec]
      simp only [abs_mul, abs_of_pos hr_pos]
      linear_combination octRho n q * hsum_r
    have hrho_eq : octRho n q₁ = octRho n q₂ :=
      mul_right_cancel₀ hn_pos.ne' ((hl1 q₁).symm.trans (by rw [heq]; exact hl1 q₂))
    have hvec_eq : octIntVec q₁ = octIntVec q₂ := by
      dsimp [octPos] at heq
      rw [hrho_eq] at heq
      exact smul_right_injective _ (hrho_bounds q₂).1.ne' heq
    have hx := congrArg (fun w : Euc 3 ↦ w 0) hvec_eq
    have hy := congrArg (fun w : Euc 3 ↦ w 1) hvec_eq
    have hz := congrArg (fun w : Euc 3 ↦ w 2) hvec_eq
    dsimp [octIntVec] at hx hy hz
    exact octVert_ext (Int.cast_injective hx) (Int.cast_injective hy) (Int.cast_injective hz)
  exact ⟨hpos_inj, hrho_bounds⟩

-- tier: T2
theorem octSub_zero_mem_interior {n : ℕ} (hn : 2 ≤ n) :
    (0 : Euc 3) ∈ interior (convexHull ℝ (Set.range (octPos n))) := by
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hε_pos : 0 < octEps n := by dsimp [octEps]; positivity
  have hn3 : ∀ a : Euc 3, ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := fun a ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  let v_xp := mkOctVert n (n : ℤ) 0 0 (by simp)
  let v_xn := mkOctVert n (-(n : ℤ)) 0 0 (by simp)
  let v_yp := mkOctVert n 0 (n : ℤ) 0 (by simp)
  let v_yn := mkOctVert n 0 (-(n : ℤ)) 0 (by simp)
  let v_zp := mkOctVert n 0 0 (n : ℤ) (by simp)
  let v_zn := mkOctVert n 0 0 (-(n : ℤ)) (by simp)
  set R_ax := ((n : ℝ) + octEps n * (n : ℝ) ^ 2)⁻¹ * (n : ℝ)
  have hR_pos : 0 < R_ax := by dsimp [R_ax]; positivity
  have hax_pos :
      octPos n v_xp = WithLp.toLp 2 ![R_ax, 0, 0] ∧
      octPos n v_xn = WithLp.toLp 2 ![-R_ax, 0, 0] ∧
      octPos n v_yp = WithLp.toLp 2 ![0, R_ax, 0] ∧
      octPos n v_yn = WithLp.toLp 2 ![0, -R_ax, 0] ∧
      octPos n v_zp = WithLp.toLp 2 ![0, 0, R_ax] ∧
      octPos n v_zn = WithLp.toLp 2 ![0, 0, -R_ax] := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (ext r; fin_cases r <;>
        simp [octPos, octRho, octIntVec, v_xp, v_xn, v_yp, v_yn, v_zp, v_zn, R_ax] <;> ring)
  set C_set := convexHull ℝ (Set.range (octPos n))
  have h0_mem : (0 : Euc 3) ∈ C_set := by
    have hmid : (0 : Euc 3) = (1 / 2 : ℝ) • octPos n v_xp + (1 / 2 : ℝ) • octPos n v_xn := by
      rw [hax_pos.1, hax_pos.2.1]; ext r; fin_cases r <;> simp <;> ring
    rw [hmid]
    exact convex_convexHull ℝ (Set.range (octPos n))
      (subset_convexHull ℝ _ ⟨v_xp, rfl⟩) (subset_convexHull ℝ _ ⟨v_xn, rfl⟩)
      (by norm_num) (by norm_num) (by norm_num)
  rw [mem_interior]
  refine ⟨Metric.ball (0 : Euc 3) (R_ax / 3), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by positivity)⟩
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hcoord_le : ∀ r : Fin 3, |x r| ≤ ‖x‖ := fun r ↦ by
    have h := hn3 x
    fin_cases r <;> (dsimp; nlinarith [norm_nonneg x, sq_abs (x 0), sq_abs (x 1), sq_abs (x 2)])
  have hl1_lt : |x 0| + |x 1| + |x 2| < R_ax := by
    linarith [hcoord_le 0, hcoord_le 1, hcoord_le 2]
  let p_x : Euc 3 := if 0 ≤ x 0 then octPos n v_xp else octPos n v_xn
  let p_y : Euc 3 := if 0 ≤ x 1 then octPos n v_yp else octPos n v_yn
  let p_z : Euc 3 := if 0 ≤ x 2 then octPos n v_zp else octPos n v_zn
  have hpx_mem : p_x ∈ C_set := by
    dsimp [p_x]; split_ifs
    · exact subset_convexHull ℝ _ ⟨v_xp, rfl⟩
    · exact subset_convexHull ℝ _ ⟨v_xn, rfl⟩
  have hpy_mem : p_y ∈ C_set := by
    dsimp [p_y]; split_ifs
    · exact subset_convexHull ℝ _ ⟨v_yp, rfl⟩
    · exact subset_convexHull ℝ _ ⟨v_yn, rfl⟩
  have hpz_mem : p_z ∈ C_set := by
    dsimp [p_z]; split_ifs
    · exact subset_convexHull ℝ _ ⟨v_zp, rfl⟩
    · exact subset_convexHull ℝ _ ⟨v_zn, rfl⟩
  let w : Fin 4 → ℝ :=
    ![|x 0| / R_ax, |x 1| / R_ax, |x 2| / R_ax,
      1 - (|x 0| + |x 1| + |x 2|) / R_ax]
  let pts4 : Fin 4 → Euc 3 := ![p_x, p_y, p_z, 0]
  have hx_comb : ∑ i : Fin 4, w i • pts4 i = x := by
    rw [Fin.sum_univ_four]
    have h0_eq : (|x 0| / R_ax) • p_x = WithLp.toLp 2 ![x 0, 0, 0] := by
      dsimp [p_x]; split_ifs with h0
      · rw [hax_pos.1, abs_of_nonneg h0]; ext r; fin_cases r <;> simp [hR_pos.ne']
      · rw [hax_pos.2.1, abs_of_neg (not_le.mp h0)]
        ext r; fin_cases r <;> simp <;> field_simp [hR_pos.ne']
    have h1_eq : (|x 1| / R_ax) • p_y = WithLp.toLp 2 ![0, x 1, 0] := by
      dsimp [p_y]; split_ifs with h1
      · rw [hax_pos.2.2.1, abs_of_nonneg h1]; ext r; fin_cases r <;> simp [hR_pos.ne']
      · rw [hax_pos.2.2.2.1, abs_of_neg (not_le.mp h1)]
        ext r; fin_cases r <;> simp <;> field_simp [hR_pos.ne']
    have h2_eq : (|x 2| / R_ax) • p_z = WithLp.toLp 2 ![0, 0, x 2] := by
      dsimp [p_z]; split_ifs with h2
      · rw [hax_pos.2.2.2.2.1, abs_of_nonneg h2]; ext r; fin_cases r <;> simp [hR_pos.ne']
      · rw [hax_pos.2.2.2.2.2, abs_of_neg (not_le.mp h2)]
        ext r; fin_cases r <;> simp <;> field_simp [hR_pos.ne']
    dsimp only [w, pts4, Matrix.cons_val_zero, vec3_val_one, vec3_val_two]
    change (|x 0| / R_ax) • p_x + (|x 1| / R_ax) • p_y + (|x 2| / R_ax) • p_z +
      (1 - (|x 0| + |x 1| + |x 2|) / R_ax) • (0 : Euc 3) = x
    rw [h0_eq, h1_eq, h2_eq, smul_zero, add_zero]
    ext r; fin_cases r <;> simp
  rw [← hx_comb]
  refine (convex_convexHull ℝ _).sum_mem ?_ ?_ ?_
  · intro i _
    fin_cases i
    · exact div_nonneg (abs_nonneg _) hR_pos.le
    · exact div_nonneg (abs_nonneg _) hR_pos.le
    · exact div_nonneg (abs_nonneg _) hR_pos.le
    · dsimp [w]; exact sub_nonneg.mpr ((div_le_one hR_pos).mpr hl1_lt.le)
  · rw [Fin.sum_univ_four]; dsimp [w]; ring
  · intro i _; fin_cases i
    · exact hpx_mem
    · exact hpy_mem
    · exact hpz_mem
    · exact h0_mem

-- tier: T2
theorem octSub_normal_master {n : ℕ} (hn : 2 ≤ n)
    (t : OctSubTri n) (v : OctSubVert n) :
    ((∀ i : Fin 3, octTri n hn t i ≠ v) →
      ⟪octNormal n t, octPos n v⟫ ≤ 1 - 1 / (64 * (n : ℝ) ^ 4)) ∧
    ((∃ i : Fin 3, octTri n hn t i = v) → ⟪octNormal n t, octPos n v⟫ = 1) := by
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hε_pos : 0 < octEps n := by dsimp [octEps]; positivity
  have hε_le : octEps n ≤ 1 / 512 := by
    dsimp [octEps]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hn2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul hn_ge2 hn2 (by norm_num) (by linarith)]
  have hin3 : ∀ a b : Euc 3, ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := fun a b ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
  have hrho_v := (octSub_rho_and_inj hn).2 v
  have ha := t.2.1.2; have hb := t.2.2.2
  have hunit_cases : ∀ (u1 u2 u3 : ℤ), u1 ^ 2 + u2 ^ 2 + u3 ^ 2 ≤ 2 →
      ((u1 + u2 + u3 = 1 →
        (u1 = 1 ∧ u2 = 0 ∧ u3 = 0) ∨ (u1 = 0 ∧ u2 = 1 ∧ u3 = 0) ∨
          (u1 = 0 ∧ u2 = 0 ∧ u3 = 1)) ∧
       (u1 + u2 + u3 = -1 →
        (u1 = 0 ∧ u2 = 0 ∧ u3 = -1) ∨ (u1 = 0 ∧ u2 = -1 ∧ u3 = 0) ∨
          (u1 = -1 ∧ u2 = 0 ∧ u3 = 0))) := by
    intro u1 u2 u3 hsq
    have habs : ∀ u : ℤ, u ^ 2 ≤ 2 → u = -1 ∨ u = 0 ∨ u = 1 := fun u hu ↦ by
      have hbd : -1 ≤ u ∧ u ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ |u| := by
          rcases le_or_gt 0 u with hp | hnu
          · rw [abs_of_nonneg hp]; omega
          · rw [abs_of_neg hnu]; omega
        have h4 : 4 ≤ u ^ 2 := by rw [← sq_abs]; nlinarith
        omega
      omega
    have c1 := habs u1 (by nlinarith [sq_nonneg u2, sq_nonneg u3])
    have c2 := habs u2 (by nlinarith [sq_nonneg u1, sq_nonneg u3])
    have c3 := habs u3 (by nlinarith [sq_nonneg u1, sq_nonneg u2])
    rcases c1 with rfl | rfl | rfl <;>
      rcases c2 with rfl | rfl | rfl <;>
      rcases c3 with rfl | rfl | rfl <;>
      (dsimp at hsq; omega)
  let α_z : ℤ := if t.2.1.1 + t.2.2.1 < n then (t.2.1.1 : ℤ) else ((n - 1 - t.2.1.1 : ℕ) : ℤ) + 1
  let β_z : ℤ := if t.2.1.1 + t.2.2.1 < n then (t.2.2.1 : ℤ) else ((n - 1 - t.2.2.1 : ℕ) : ℤ) + 1
  let γ_z : ℤ :=
    if t.2.1.1 + t.2.2.1 < n then ((n - 1 - t.2.1.1 - t.2.2.1 : ℕ) : ℤ)
    else ((t.2.1.1 + t.2.2.1 - n : ℕ) : ℤ) + 1
  let α : ℝ := (α_z : ℝ); let β : ℝ := (β_z : ℝ); let γ : ℝ := (γ_z : ℝ)
  let c : ℝ := (1 - (α ^ 2 + β ^ 2 + γ ^ 2)) / (n : ℝ)
  let X_z : ℤ := |octX v|; let Y_z : ℤ := |octY v|; let Z_z : ℤ := |octZ v|
  have hXYZ_n : X_z + Y_z + Z_z = (n : ℤ) := octVert_abs_sum v
  let dx_z : ℤ := X_z - octSgn t.1.1 * octX v
  let dy_z : ℤ := Y_z - octSgn t.1.2.1 * octY v
  let dz_z : ℤ := Z_z - octSgn t.1.2.2 * octZ v
  have hd_spec : ∀ (s : Bool) (w : ℤ),
      (|w| - octSgn s * w = 0 ∧ octSgn s * |w| = w) ∨
      (2 ≤ |w| - octSgn s * w) := by
    intro s w; cases s <;> dsimp [octSgn]
    · by_cases hw : w ≤ 0
      · left; rw [abs_of_nonpos hw]; omega
      · right; rw [abs_of_pos (not_le.mp hw)]; omega
    · by_cases hw : 0 ≤ w
      · left; rw [abs_of_nonneg hw]; omega
      · right; rw [abs_of_neg (not_le.mp hw)]; omega
  have hres_id :
      ((n : ℝ) + octEps n * ((octX v : ℝ) ^ 2 + (octY v : ℝ) ^ 2 + (octZ v : ℝ) ^ 2)) -
        ⟪octNormal n t, octIntVec v⟫ =
      (dx_z : ℝ) * (1 + octEps n * (2 * α + c)) +
        (dy_z : ℝ) * (1 + octEps n * (2 * β + c)) +
        (dz_z : ℝ) * (1 + octEps n * (2 * γ + c)) +
        octEps n * (((X_z - α_z : ℤ) : ℝ) ^ 2 + ((Y_z - β_z : ℤ) : ℝ) ^ 2 +
          ((Z_z - γ_z : ℤ) : ℝ) ^ 2 - 1) := by
    rw [hin3]
    have hα_eq :
        (if t.2.1.1 + t.2.2.1 < n then (t.2.1.1 : ℝ)
         else ((n - 1 - t.2.1.1 : ℕ) : ℝ) + 1) = α := by
      dsimp [α, α_z]; split_ifs <;> simp
    have hβ_eq :
        (if t.2.1.1 + t.2.2.1 < n then (t.2.2.1 : ℝ)
         else ((n - 1 - t.2.2.1 : ℕ) : ℝ) + 1) = β := by
      dsimp [β, β_z]; split_ifs <;> simp
    have hγ_eq :
        (if t.2.1.1 + t.2.2.1 < n then ((n - 1 - t.2.1.1 - t.2.2.1 : ℕ) : ℝ)
         else ((t.2.1.1 + t.2.2.1 - n : ℕ) : ℝ) + 1) = γ := by
      dsimp [γ, γ_z]; split_ifs <;> simp
    have hc_def : (1 - (α ^ 2 + β ^ 2 + γ ^ 2)) / (n : ℝ) = c := rfl
    dsimp only [octNormal, octIntVec]
    simp only [Matrix.cons_val_zero, vec3_val_one, vec3_val_two,
      hα_eq, hβ_eq, hγ_eq, hc_def]
    have hsx_r : octSgnR t.1.1 * (octX v : ℝ) = (X_z : ℝ) - (dx_z : ℝ) := by
      dsimp [dx_z]; push_cast; rw [(octSgn_props t.1.1).1]; ring
    have hsy_r : octSgnR t.1.2.1 * (octY v : ℝ) = (Y_z : ℝ) - (dy_z : ℝ) := by
      dsimp [dy_z]; push_cast; rw [(octSgn_props t.1.2.1).1]; ring
    have hsz_r : octSgnR t.1.2.2 * (octZ v : ℝ) = (Z_z : ℝ) - (dz_z : ℝ) := by
      dsimp [dz_z]; push_cast; rw [(octSgn_props t.1.2.2).1]; ring
    have hx2 : (octX v : ℝ) ^ 2 = (X_z : ℝ) ^ 2 := by
      dsimp [X_z]; rw [Int.cast_abs, sq_abs]
    have hy2 : (octY v : ℝ) ^ 2 = (Y_z : ℝ) ^ 2 := by
      dsimp [Y_z]; rw [Int.cast_abs, sq_abs]
    have hz2 : (octZ v : ℝ) ^ 2 = (Z_z : ℝ) ^ 2 := by
      dsimp [Z_z]; rw [Int.cast_abs, sq_abs]
    have hsum_r : (X_z : ℝ) + (Y_z : ℝ) + (Z_z : ℝ) = (n : ℝ) := by exact_mod_cast hXYZ_n
    have hsum_ne : (X_z : ℝ) + (Y_z : ℝ) + (Z_z : ℝ) ≠ 0 := by rw [hsum_r]; exact hn_pos.ne'
    have hlhs : octSgnR t.1.1 * (1 + octEps n * (2 * α + c)) * (octX v : ℝ) +
        octSgnR t.1.2.1 * (1 + octEps n * (2 * β + c)) * (octY v : ℝ) +
        octSgnR t.1.2.2 * (1 + octEps n * (2 * γ + c)) * (octZ v : ℝ) =
        ((X_z : ℝ) - (dx_z : ℝ)) * (1 + octEps n * (2 * α + c)) +
        ((Y_z : ℝ) - (dy_z : ℝ)) * (1 + octEps n * (2 * β + c)) +
        ((Z_z : ℝ) - (dz_z : ℝ)) * (1 + octEps n * (2 * γ + c)) := by
      linear_combination
        (1 + octEps n * (2 * α + c)) * hsx_r +
        (1 + octEps n * (2 * β + c)) * hsy_r +
        (1 + octEps n * (2 * γ + c)) * hsz_r
    rw [hlhs, hx2, hy2, hz2]
    dsimp only [c, α, β, γ]
    push_cast
    rw [← hsum_r]
    field_simp [hsum_ne]
    ring
  have hpos_inner : ⟪octNormal n t, octPos n v⟫ =
      1 - octRho n v * (((n : ℝ) + octEps n * ((octX v : ℝ) ^ 2 + (octY v : ℝ) ^ 2 +
        (octZ v : ℝ) ^ 2)) - ⟪octNormal n t, octIntVec v⟫) := by
    dsimp [octPos]
    rw [inner_smul_right]
    have hinv : octRho n v * ((n : ℝ) + octEps n * ((octX v : ℝ) ^ 2 + (octY v : ℝ) ^ 2 +
        (octZ v : ℝ) ^ 2)) = 1 :=
      inv_mul_cancel₀ (inv_pos.mp hrho_v.1).ne'
    rw [mul_sub, hinv]
    ring
  refine ⟨fun hoff ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · have hres_ge : 2 * octEps n ≤
        ((n : ℝ) + octEps n * ((octX v : ℝ) ^ 2 + (octY v : ℝ) ^ 2 + (octZ v : ℝ) ^ 2)) -
          ⟪octNormal n t, octIntVec v⟫ := by
      rw [hres_id]
      by_cases hd0 : dx_z = 0 ∧ dy_z = 0 ∧ dz_z = 0
      · rw [hd0.1, hd0.2.1, hd0.2.2]
        simp only [Int.cast_zero, zero_mul, zero_add]
        have hx_s : octSgn t.1.1 * X_z = octX v :=
          (hd_spec t.1.1 (octX v)).resolve_right (by dsimp [dx_z, X_z] at hd0; omega) |>.2
        have hy_s : octSgn t.1.2.1 * Y_z = octY v :=
          (hd_spec t.1.2.1 (octY v)).resolve_right (by dsimp [dy_z, Y_z] at hd0; omega) |>.2
        have hz_s : octSgn t.1.2.2 * Z_z = octZ v :=
          (hd_spec t.1.2.2 (octZ v)).resolve_right (by dsimp [dz_z, Z_z] at hd0; omega) |>.2
        have hsq_ge3 : (3 : ℤ) ≤ (X_z - α_z) ^ 2 + (Y_z - β_z) ^ 2 + (Z_z - γ_z) ^ 2 := by
          by_contra hlt3
          have hle2 : (X_z - α_z) ^ 2 + (Y_z - β_z) ^ 2 + (Z_z - γ_z) ^ 2 ≤ 2 := by omega
          by_cases hlt : t.2.1.1 + t.2.2.1 < n
          · have hs1 : (X_z - α_z) + (Y_z - β_z) + (Z_z - γ_z) = 1 := by
              dsimp [α_z, β_z, γ_z]; simp only [hlt, ↓reduceIte]; omega
            rcases (hunit_cases _ _ _ hle2).1 hs1 with
              ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
            · exact hoff 0 (octVert_ext
                (by simp only [octTri, octXYZ_mkOctVert, octUnsigned, hlt, ↓reduceIte, ← hx_s]
                    dsimp; congr 1; dsimp [α_z] at h1; simp only [hlt, ↓reduceIte] at h1; omega)
                (by simp only [octTri, octXYZ_mkOctVert, octUnsigned, hlt, ↓reduceIte, ← hy_s]
                    dsimp; congr 1; dsimp [β_z] at h2; simp only [hlt, ↓reduceIte] at h2; omega)
                (by simp only [octTri, octXYZ_mkOctVert, octUnsigned, hlt, ↓reduceIte, ← hz_s]
                    dsimp; congr 1; dsimp [γ_z] at h3; simp only [hlt, ↓reduceIte] at h3; omega))
            · exact hoff 1 (octVert_ext
                (by simp only [octTri, octXYZ_mkOctVert, octUnsigned, hlt, ↓reduceIte, ← hx_s]
                    dsimp; congr 1; dsimp [α_z] at h1; simp only [hlt, ↓reduceIte] at h1; omega)
                (by simp only [octTri, octXYZ_mkOctVert, octUnsigned, hlt, ↓reduceIte, ← hy_s]
                    dsimp; congr 1; dsimp [β_z] at h2; simp only [hlt, ↓reduceIte] at h2; omega)
                (by simp only [octTri, octXYZ_mkOctVert, octUnsigned, hlt, ↓reduceIte, ← hz_s]
                    dsimp; congr 1; dsimp [γ_z] at h3; simp only [hlt, ↓reduceIte] at h3; omega))
            · exact hoff 2 (octVert_ext
                (by simp only [octTri, octXYZ_mkOctVert, octUnsigned, hlt, ↓reduceIte, ← hx_s]
                    dsimp; congr 1; dsimp [α_z] at h1; simp only [hlt, ↓reduceIte] at h1; omega)
                (by simp only [octTri, octXYZ_mkOctVert, octUnsigned, hlt, ↓reduceIte, ← hy_s]
                    dsimp; congr 1; dsimp [β_z] at h2; simp only [hlt, ↓reduceIte] at h2; omega)
                (by simp only [octTri, octXYZ_mkOctVert, octUnsigned, hlt, ↓reduceIte, ← hz_s]
                    dsimp; congr 1; dsimp [γ_z] at h3; simp only [hlt, ↓reduceIte] at h3; omega))
          · have hs1 : (X_z - α_z) + (Y_z - β_z) + (Z_z - γ_z) = -1 := by
              dsimp [α_z, β_z, γ_z]; simp only [hlt, ↓reduceIte]; omega
            rcases (hunit_cases _ _ _ hle2).2 hs1 with
              ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
            · exact hoff 0 (octVert_ext
                (by simp only [octTri, octXYZ_mkOctVert, octUnsigned, hlt, ↓reduceIte, ← hx_s]
                    dsimp; congr 1; dsimp [α_z] at h1; simp only [hlt, ↓reduceIte] at h1; omega)
                (by simp only [octTri, octXYZ_mkOctVert, octUnsigned, hlt, ↓reduceIte, ← hy_s]
                    dsimp; congr 1; dsimp [β_z] at h2; simp only [hlt, ↓reduceIte] at h2; omega)
                (by simp only [octTri, octXYZ_mkOctVert, octUnsigned, hlt, ↓reduceIte, ← hz_s]
                    dsimp; congr 1; dsimp [γ_z] at h3; simp only [hlt, ↓reduceIte] at h3; omega))
            · exact hoff 1 (octVert_ext
                (by simp only [octTri, octXYZ_mkOctVert, octUnsigned, hlt, ↓reduceIte, ← hx_s]
                    dsimp; congr 1; dsimp [α_z] at h1; simp only [hlt, ↓reduceIte] at h1; omega)
                (by simp only [octTri, octXYZ_mkOctVert, octUnsigned, hlt, ↓reduceIte, ← hy_s]
                    dsimp; congr 1; dsimp [β_z] at h2; simp only [hlt, ↓reduceIte] at h2; omega)
                (by simp only [octTri, octXYZ_mkOctVert, octUnsigned, hlt, ↓reduceIte, ← hz_s]
                    dsimp; congr 1; dsimp [γ_z] at h3; simp only [hlt, ↓reduceIte] at h3; omega))
            · exact hoff 2 (octVert_ext
                (by simp only [octTri, octXYZ_mkOctVert, octUnsigned, hlt, ↓reduceIte, ← hx_s]
                    dsimp; congr 1; dsimp [α_z] at h1; simp only [hlt, ↓reduceIte] at h1; omega)
                (by simp only [octTri, octXYZ_mkOctVert, octUnsigned, hlt, ↓reduceIte, ← hy_s]
                    dsimp; congr 1; dsimp [β_z] at h2; simp only [hlt, ↓reduceIte] at h2; omega)
                (by simp only [octTri, octXYZ_mkOctVert, octUnsigned, hlt, ↓reduceIte, ← hz_s]
                    dsimp; congr 1; dsimp [γ_z] at h3; simp only [hlt, ↓reduceIte] at h3; omega))
        have hsq_r : (3 : ℝ) ≤
            ((X_z - α_z : ℤ) : ℝ) ^ 2 + ((Y_z - β_z : ℤ) : ℝ) ^ 2 +
              ((Z_z - γ_z : ℤ) : ℝ) ^ 2 := by
          exact_mod_cast hsq_ge3
        have hm := mul_le_mul_of_nonneg_left
          (by linarith only [hsq_r] : (2 : ℝ) ≤
            ((X_z - α_z : ℤ) : ℝ) ^ 2 + ((Y_z - β_z : ℤ) : ℝ) ^ 2 +
              ((Z_z - γ_z : ℤ) : ℝ) ^ 2 - 1)
          hε_pos.le
        linarith only [hm]
      · have hdx_nn : 0 ≤ dx_z := by
          dsimp [dx_z, X_z]; rcases hd_spec t.1.1 (octX v) with ⟨h, _⟩ | h <;> omega
        have hdy_nn : 0 ≤ dy_z := by
          dsimp [dy_z, Y_z]; rcases hd_spec t.1.2.1 (octY v) with ⟨h, _⟩ | h <;> omega
        have hdz_nn : 0 ≤ dz_z := by
          dsimp [dz_z, Z_z]; rcases hd_spec t.1.2.2 (octZ v) with ⟨h, _⟩ | h <;> omega
        have hsum_ge2 : 2 ≤ dx_z + dy_z + dz_z := by
          dsimp [dx_z, dy_z, dz_z, X_z, Y_z, Z_z] at hd0 ⊢
          rcases hd_spec t.1.1 (octX v) with ⟨hx0, _⟩ | hx2 <;>
            rcases hd_spec t.1.2.1 (octY v) with ⟨hy0, _⟩ | hy2 <;>
            rcases hd_spec t.1.2.2 (octZ v) with ⟨hz0, _⟩ | hz2
          · exact (hd0 ⟨hx0, hy0, hz0⟩).elim
          all_goals omega
        have hα_bd : 0 ≤ α ∧ α ≤ (n : ℝ) ∧ 0 ≤ β ∧ β ≤ (n : ℝ) ∧ 0 ≤ γ ∧ γ ≤ (n : ℝ) := by
          have h1 : 0 ≤ α_z ∧ α_z ≤ (n : ℤ) ∧ 0 ≤ β_z ∧ β_z ≤ (n : ℤ) ∧
              0 ≤ γ_z ∧ γ_z ≤ (n : ℤ) := by
            have := Nat.cast_nonneg (α := ℤ) t.2.1.1
            have := Nat.cast_nonneg (α := ℤ) t.2.2.1
            have := Nat.cast_nonneg (α := ℤ) (n - 1 - t.2.1.1 - t.2.2.1)
            have := Nat.cast_nonneg (α := ℤ) (n - 1 - t.2.1.1)
            have := Nat.cast_nonneg (α := ℤ) (n - 1 - t.2.2.1)
            have := Nat.cast_nonneg (α := ℤ) (t.2.1.1 + t.2.2.1 - n)
            dsimp [α_z, β_z, γ_z]; split_ifs <;> omega
          dsimp only [α, β, γ]
          exact ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2.1,
            by exact_mod_cast h1.2.2.1, by exact_mod_cast h1.2.2.2.1,
            by exact_mod_cast h1.2.2.2.2.1, by exact_mod_cast h1.2.2.2.2.2⟩
        have hc_ge : -(3 * (n : ℝ)) ≤ c := by
          dsimp [c]
          rw [le_div_iff₀ hn_pos]
          nlinarith [hα_bd.1, hα_bd.2.1, hα_bd.2.2.1, hα_bd.2.2.2.1, hα_bd.2.2.2.2.1,
            hα_bd.2.2.2.2.2]
        have hsmall : -(1 / 2 : ℝ) ≤ octEps n * (-(3 * (n : ℝ))) := by
          dsimp [octEps]
          rw [show (1 / (64 * (n : ℝ) ^ 3)) * -(3 * (n : ℝ)) =
            -(3 * (n : ℝ)) / (64 * (n : ℝ) ^ 3) by ring]
          rw [le_div_iff₀ (by positivity)]
          have hn2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
          nlinarith [mul_le_mul hn_ge2 hn2 (by norm_num) (by linarith)]
        have hcoef_half : ∀ u_c : ℝ, 0 ≤ u_c →
            (1 / 2 : ℝ) ≤ 1 + octEps n * (2 * u_c + c) := by
          intro u_c hu_c
          have hm := mul_le_mul_of_nonneg_left
            (by linarith only [hu_c, hc_ge] : -(3 * (n : ℝ)) ≤ 2 * u_c + c) hε_pos.le
          linarith only [hm, hsmall]
        have h1 := mul_le_mul_of_nonneg_left (hcoef_half α hα_bd.1)
          (by exact_mod_cast hdx_nn : (0 : ℝ) ≤ (dx_z : ℝ))
        have h2 := mul_le_mul_of_nonneg_left (hcoef_half β hα_bd.2.2.1)
          (by exact_mod_cast hdy_nn : (0 : ℝ) ≤ (dy_z : ℝ))
        have h3 := mul_le_mul_of_nonneg_left (hcoef_half γ hα_bd.2.2.2.2.1)
          (by exact_mod_cast hdz_nn : (0 : ℝ) ≤ (dz_z : ℝ))
        have hsum_r2 : (2 : ℝ) ≤ (dx_z : ℝ) + (dy_z : ℝ) + (dz_z : ℝ) := by
          exact_mod_cast hsum_ge2
        have hsq_nn : (-1 : ℝ) ≤ ((X_z - α_z : ℤ) : ℝ) ^ 2 + ((Y_z - β_z : ℤ) : ℝ) ^ 2 +
            ((Z_z - γ_z : ℤ) : ℝ) ^ 2 - 1 := by
          linarith [sq_nonneg ((X_z - α_z : ℤ) : ℝ), sq_nonneg ((Y_z - β_z : ℤ) : ℝ),
            sq_nonneg ((Z_z - γ_z : ℤ) : ℝ)]
        have htail := mul_le_mul_of_nonneg_left hsq_nn hε_pos.le
        linarith only [h1, h2, h3, hsum_r2, htail, hε_le]
    have hprod_ge : 1 / (64 * (n : ℝ) ^ 4) ≤
        octRho n v * (((n : ℝ) + octEps n * ((octX v : ℝ) ^ 2 + (octY v : ℝ) ^ 2 +
          (octZ v : ℝ) ^ 2)) - ⟪octNormal n t, octIntVec v⟫) := by
      calc 1 / (64 * (n : ℝ) ^ 4)
          = (2 * (n : ℝ))⁻¹ * (2 * octEps n) := by
            dsimp [octEps]; field_simp [hn_pos.ne']
        _ ≤ _ := mul_le_mul hrho_v.2.1 hres_ge (by positivity) hrho_v.1.le
    linarith only [hpos_inner, hprod_ge]
  · have hxyz : octX v = octSgn t.1.1 * ((octUnsigned n t i).1 : ℤ) ∧
        octY v = octSgn t.1.2.1 * ((octUnsigned n t i).2.1 : ℤ) ∧
        octZ v = octSgn t.1.2.2 * ((octUnsigned n t i).2.2 : ℤ) := by
      rw [← hi]; dsimp [octTri]; exact octXYZ_mkOctVert n _ _ _ _
    have hd_zero : dx_z = 0 ∧ dy_z = 0 ∧ dz_z = 0 := by
      dsimp [dx_z, dy_z, dz_z, X_z, Y_z, Z_z]
      rw [hxyz.1, hxyz.2.1, hxyz.2.2]
      refine ⟨?_, ?_, ?_⟩ <;>
        (rw [abs_mul, (octSgn_props _).2.1, one_mul, Int.abs_natCast, ← mul_assoc,
          (octSgn_props _).2.2.1, one_mul, sub_self])
    have hsq1 : ((X_z - α_z : ℤ) : ℝ) ^ 2 + ((Y_z - β_z : ℤ) : ℝ) ^ 2 +
        ((Z_z - γ_z : ℤ) : ℝ) ^ 2 = 1 := by
      have hsq_z : (X_z - α_z) ^ 2 + (Y_z - β_z) ^ 2 + (Z_z - γ_z) ^ 2 = 1 := by
        have hx_abs : X_z = ((octUnsigned n t i).1 : ℤ) := by
          dsimp [X_z]; rw [hxyz.1, abs_mul, (octSgn_props _).2.1, one_mul, Int.abs_natCast]
        have hy_abs : Y_z = ((octUnsigned n t i).2.1 : ℤ) := by
          dsimp [Y_z]; rw [hxyz.2.1, abs_mul, (octSgn_props _).2.1, one_mul, Int.abs_natCast]
        have hz_abs : Z_z = ((octUnsigned n t i).2.2 : ℤ) := by
          dsimp [Z_z]; rw [hxyz.2.2, abs_mul, (octSgn_props _).2.1, one_mul, Int.abs_natCast]
        rw [hx_abs, hy_abs, hz_abs]
        dsimp only [α_z, β_z, γ_z]
        by_cases hlt : t.2.1.1 + t.2.2.1 < n
        · simp only [octUnsigned, hlt, ↓reduceIte]
          fin_cases i
          · dsimp only [Matrix.cons_val_zero]
            have h1 : (((t.2.1.1 + 1 : ℕ) : ℤ) - (t.2.1.1 : ℤ)) = 1 := by omega
            rw [h1, sub_self, sub_self]; norm_num
          · dsimp only [vec3_val_one]
            have h2 : (((t.2.2.1 + 1 : ℕ) : ℤ) - (t.2.2.1 : ℤ)) = 1 := by omega
            rw [sub_self, h2, sub_self]; norm_num
          · dsimp only [vec3_val_two]
            have h3 : (((n - t.2.1.1 - t.2.2.1 : ℕ) : ℤ) -
                ((n - 1 - t.2.1.1 - t.2.2.1 : ℕ) : ℤ)) = 1 := by omega
            rw [sub_self, sub_self, h3]; norm_num
        · simp only [octUnsigned, hlt, ↓reduceIte]
          fin_cases i
          · dsimp only [Matrix.cons_val_zero]
            have h1 : ((n - t.2.1.1 : ℕ) : ℤ) - (((n - 1 - t.2.1.1 : ℕ) : ℤ) + 1) = 0 := by omega
            have h2 : ((n - t.2.2.1 : ℕ) : ℤ) - (((n - 1 - t.2.2.1 : ℕ) : ℤ) + 1) = 0 := by omega
            have h3 : ((t.2.1.1 + t.2.2.1 - n : ℕ) : ℤ) -
                (((t.2.1.1 + t.2.2.1 - n : ℕ) : ℤ) + 1) = -1 := by omega
            rw [h1, h2, h3]; norm_num
          · dsimp only [vec3_val_one]
            have h1 : ((n - t.2.1.1 : ℕ) : ℤ) - (((n - 1 - t.2.1.1 : ℕ) : ℤ) + 1) = 0 := by omega
            have h2 : ((n - 1 - t.2.2.1 : ℕ) : ℤ) -
                (((n - 1 - t.2.2.1 : ℕ) : ℤ) + 1) = -1 := by omega
            have h3 : ((t.2.1.1 + t.2.2.1 + 1 - n : ℕ) : ℤ) -
                (((t.2.1.1 + t.2.2.1 - n : ℕ) : ℤ) + 1) = 0 := by omega
            rw [h1, h2, h3]; norm_num
          · dsimp only [vec3_val_two]
            have h1 : ((n - 1 - t.2.1.1 : ℕ) : ℤ) -
                (((n - 1 - t.2.1.1 : ℕ) : ℤ) + 1) = -1 := by omega
            have h2 : ((n - t.2.2.1 : ℕ) : ℤ) - (((n - 1 - t.2.2.1 : ℕ) : ℤ) + 1) = 0 := by omega
            have h3 : ((t.2.1.1 + t.2.2.1 + 1 - n : ℕ) : ℤ) -
                (((t.2.1.1 + t.2.2.1 - n : ℕ) : ℤ) + 1) = 0 := by omega
            rw [h1, h2, h3]; norm_num
      exact_mod_cast hsq_z
    rw [hpos_inner, hres_id, hd_zero.1, hd_zero.2.1, hd_zero.2.2, hsq1]
    ring

-- tier: T2
theorem octSub_cross_ne_zero {n : ℕ} (hn : 2 ≤ n) (t : OctSubTri n) :
    eucCross3 (octPos n (octTri n hn t 1) - octPos n (octTri n hn t 0))
      (octPos n (octTri n hn t 2) - octPos n (octTri n hn t 0)) ≠ 0 := by
  intro hc0
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hin3 : ∀ a b : Euc 3, ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := fun a b ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
  have hrho := (octSub_rho_and_inj hn).2
  set v0 := octTri n hn t 0; set v1 := octTri n hn t 1; set v2 := octTri n hn t 2
  have hdet_zero : ⟪octPos n v0,
      eucCross3 (octPos n v1 - octPos n v0) (octPos n v2 - octPos n v0)⟫ = 0 := by
    rw [hc0, inner_zero_right]
  have htriple : ⟪octPos n v0,
      eucCross3 (octPos n v1 - octPos n v0) (octPos n v2 - octPos n v0)⟫ =
      octRho n v0 * octRho n v1 * octRho n v2 *
        ⟪octIntVec v0, eucCross3 (octIntVec v1) (octIntVec v2)⟫ := by
    rw [hin3, hin3]; dsimp [octPos, octIntVec, eucCross3]; ring
  rw [htriple] at hdet_zero
  have hprod_pos : 0 < octRho n v0 * octRho n v1 * octRho n v2 :=
    mul_pos (mul_pos (hrho v0).1 (hrho v1).1) (hrho v2).1
  have hint_zero : ⟪octIntVec v0, eucCross3 (octIntVec v1) (octIntVec v2)⟫ = 0 :=
    (mul_eq_zero.mp hdet_zero).resolve_left hprod_pos.ne'
  have hint_abs : |⟪octIntVec v0, eucCross3 (octIntVec v1) (octIntVec v2)⟫| = (n : ℝ) := by
    rw [hin3]
    dsimp [octIntVec, eucCross3, v0, v1, v2, octTri]
    simp only [octXYZ_mkOctVert, Int.cast_mul, Int.cast_natCast, (octSgn_props _).1]
    set s_prod := octSgnR t.1.1 * octSgnR t.1.2.1 * octSgnR t.1.2.2
    have hs_abs : |s_prod| = 1 := by
      dsimp [s_prod]; cases t.1.1 <;> cases t.1.2.1 <;> cases t.1.2.2 <;> norm_num [octSgnR]
    set u0 := octUnsigned n t 0; set u1 := octUnsigned n t 1; set u2 := octUnsigned n t 2
    have hfac :
        (octSgnR t.1.1 * (u0.1 : ℝ)) *
            (octSgnR t.1.2.1 * (u1.2.1 : ℝ) * (octSgnR t.1.2.2 * (u2.2.2 : ℝ)) -
              octSgnR t.1.2.2 * (u1.2.2 : ℝ) * (octSgnR t.1.2.1 * (u2.2.1 : ℝ))) +
          (octSgnR t.1.2.1 * (u0.2.1 : ℝ)) *
            (octSgnR t.1.2.2 * (u1.2.2 : ℝ) * (octSgnR t.1.1 * (u2.1 : ℝ)) -
              octSgnR t.1.1 * (u1.1 : ℝ) * (octSgnR t.1.2.2 * (u2.2.2 : ℝ))) +
          (octSgnR t.1.2.2 * (u0.2.2 : ℝ)) *
            (octSgnR t.1.1 * (u1.1 : ℝ) * (octSgnR t.1.2.1 * (u2.2.1 : ℝ)) -
              octSgnR t.1.2.1 * (u1.2.1 : ℝ) * (octSgnR t.1.1 * (u2.1 : ℝ))) =
        s_prod * ((u0.1 : ℝ) * ((u1.2.1 : ℝ) * (u2.2.2 : ℝ) - (u1.2.2 : ℝ) * (u2.2.1 : ℝ)) +
          (u0.2.1 : ℝ) * ((u1.2.2 : ℝ) * (u2.1 : ℝ) - (u1.1 : ℝ) * (u2.2.2 : ℝ)) +
          (u0.2.2 : ℝ) * ((u1.1 : ℝ) * (u2.2.1 : ℝ) - (u1.2.1 : ℝ) * (u2.1 : ℝ))) := by
      dsimp [s_prod]; ring
    rw [hfac, abs_mul, hs_abs, one_mul]
    have ha := t.2.1.2; have hb := t.2.2.2
    dsimp [u0, u1, u2, octUnsigned]
    split_ifs with hlt
    · dsimp
      have hsum_c : (t.2.1.1 : ℝ) + (t.2.2.1 : ℝ) +
          ((n - 1 - t.2.1.1 - t.2.2.1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        exact_mod_cast (by
          omega : t.2.1.1 + t.2.2.1 + (n - 1 - t.2.1.1 - t.2.2.1) + 1 = n)
      have hd : ((t.2.1.1 + 1 : ℕ) : ℝ) *
            (((t.2.2.1 + 1 : ℕ) : ℝ) * ((n - 1 - t.2.1.1 - t.2.2.1 + 1 : ℕ) : ℝ) -
              ((n - 1 - t.2.1.1 - t.2.2.1 : ℕ) : ℝ) * (t.2.2.1 : ℝ)) +
          (t.2.2.1 : ℝ) *
            (((n - 1 - t.2.1.1 - t.2.2.1 : ℕ) : ℝ) * (t.2.1.1 : ℝ) -
              (t.2.1.1 : ℝ) * ((n - 1 - t.2.1.1 - t.2.2.1 + 1 : ℕ) : ℝ)) +
          ((n - 1 - t.2.1.1 - t.2.2.1 : ℕ) : ℝ) *
            ((t.2.1.1 : ℝ) * (t.2.2.1 : ℝ) - ((t.2.2.1 + 1 : ℕ) : ℝ) * (t.2.1.1 : ℝ)) =
          (n : ℝ) := by
        push_cast; linear_combination hsum_c
      rw [hd, abs_of_pos hn_pos]
    · dsimp
      have hsum_c : ((n - 1 - t.2.1.1 : ℕ) : ℝ) + ((n - 1 - t.2.2.1 : ℕ) : ℝ) +
          ((t.2.1.1 + t.2.2.1 - n : ℕ) : ℝ) + 2 = (n : ℝ) := by
        exact_mod_cast (by
          omega : (n - 1 - t.2.1.1) + (n - 1 - t.2.2.1) + (t.2.1.1 + t.2.2.1 - n) + 2 = n)
      have hd : (((n - 1 - t.2.1.1 + 1 : ℕ) : ℝ) *
            (((n - 1 - t.2.2.1 : ℕ) : ℝ) * ((t.2.1.1 + t.2.2.1 - n + 1 : ℕ) : ℝ) -
              ((t.2.1.1 + t.2.2.1 - n + 1 : ℕ) : ℝ) * ((n - 1 - t.2.2.1 + 1 : ℕ) : ℝ)) +
          ((n - 1 - t.2.2.1 + 1 : ℕ) : ℝ) *
            (((t.2.1.1 + t.2.2.1 - n + 1 : ℕ) : ℝ) * ((n - 1 - t.2.1.1 : ℕ) : ℝ) -
              ((n - 1 - t.2.1.1 + 1 : ℕ) : ℝ) * ((t.2.1.1 + t.2.2.1 - n + 1 : ℕ) : ℝ)) +
          ((t.2.1.1 + t.2.2.1 - n : ℕ) : ℝ) *
            (((n - 1 - t.2.1.1 + 1 : ℕ) : ℝ) * ((n - 1 - t.2.2.1 + 1 : ℕ) : ℝ) -
              ((n - 1 - t.2.2.1 : ℕ) : ℝ) * ((n - 1 - t.2.1.1 : ℕ) : ℝ))) = -(n : ℝ) := by
        push_cast; linear_combination -hsum_c
      rw [hd, abs_neg, abs_of_pos hn_pos]
  rw [hint_zero, abs_zero] at hint_abs
  linarith

-- tier: T2
theorem octSub_geometric_props {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (octPos n) ∧
    (0 : Euc 3) ∈ interior (convexHull ℝ (Set.range (octPos n))) ∧
    (∀ q : OctSubVert n,
      (2 * (n : ℝ))⁻¹ ≤ octRho n q ∧ octRho n q ≤ (n : ℝ)⁻¹ ∧ ‖octPos n q‖ ≤ 1) ∧
    (∀ (t : OctSubTri n) (i : Fin 3), ⟪octNormal n t, octPos n (octTri n hn t i)⟫ = 1) ∧
    (∀ (t : OctSubTri n) (v : OctSubVert n),
      (∀ i : Fin 3, octTri n hn t i ≠ v) →
      ⟪octNormal n t, octPos n v⟫ ≤ 1 - 1 / (64 * (n : ℝ) ^ 4)) ∧
    (∀ t : OctSubTri n,
      eucCross3 (octPos n (octTri n hn t 1) - octPos n (octTri n hn t 0))
        (octPos n (octTri n hn t 2) - octPos n (octTri n hn t 0)) ≠ 0) :=
  ⟨(octSub_rho_and_inj hn).1,
    octSub_zero_mem_interior hn,
    fun q ↦ ⟨((octSub_rho_and_inj hn).2 q).2.1, ((octSub_rho_and_inj hn).2 q).2.2.1,
      ((octSub_rho_and_inj hn).2 q).2.2.2⟩,
    fun t i ↦ (octSub_normal_master hn t (octTri n hn t i)).2 ⟨i, rfl⟩,
    fun t v hoff ↦ (octSub_normal_master hn t v).1 hoff,
    octSub_cross_ne_zero hn⟩

def octSubClosedData (n : ℕ) (hn : 2 ≤ n) : ClosedTriData3 (OctSubVert n) (OctSubTri n) where
  vert_nonempty := ⟨mkOctVert n (n : ℤ) 0 0 (by simp)⟩
  tri_nonempty := ⟨((true, true, true), (⟨0, by omega⟩, ⟨0, by omega⟩))⟩
  pos := octPos n
  pos_inj := (octSub_geometric_props hn).1
  tri := octTri n hn
  tri_inj := (octSub_tri_combinatorics hn).1
  tri_set_inj := (octSub_tri_combinatorics hn).2.1
  vert_surj := (octSub_tri_combinatorics hn).2.2.1
  normal := octNormal n
  zero_mem_interior := (octSub_geometric_props hn).2.1
  inner_on_tri := (octSub_geometric_props hn).2.2.2.1
  inner_lt_off_tri := fun t v hoff ↦
    ((octSub_geometric_props hn).2.2.2.2.1 t v hoff).trans_lt
      (sub_lt_self 1 (div_pos one_pos
        (mul_pos (by norm_num) (pow_pos (by exact_mod_cast (by omega : 0 < n)) 4))))
  cross_ne_zero := (octSub_geometric_props hn).2.2.2.2.2
  edge_twin_ne := (octSub_tri_combinatorics hn).2.2.2

/-- Simplicial $3$-polytope realization of the $n$-subdivided octahedron $H_n$ (`2 ≤ n`),
strictly convex inside the unit ball `Metric.closedBall 0 1` with `0 ∈ interior`. -/
def octSubPolytope (n : ℕ) (hn : 2 ≤ n) : ConvexPolytope 3 :=
  (octSubClosedData n hn).toSupportTriData3.toPolytope

/-- Grid-only unsigned triangle coordinates (independent of octant signs). -/
def octUnsignedGrid (n : ℕ) (ab : Fin n × Fin n) (i : Fin 3) : ℕ × ℕ × ℕ :=
  octUnsigned n ((true, true, true), ab) i

-- tier: T2
theorem octSub_card_vert {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (OctSubVert n) = 4 * n ^ 2 + 2 := by
  obtain ⟨_, hcardV, hcardF, hSimp, _⟩ :=
    (octSubClosedData n hn).toSupportTriData3.facets_and_skeleton
  have hcardTri : Fintype.card (OctSubTri n) = 8 * n ^ 2 := by
    dsimp [OctSubTri]
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    ring
  let P0 := (octSubClosedData n hn).toSupportTriData3.toPolytope
  have heuler := (simplicial_polytope3_euler P0 hSimp).2
  have hF_univ : P0.facets.card = Fintype.card P0.Facet := Finset.card_univ
  rw [hF_univ, hcardF, hcardTri, hcardV] at heuler
  omega

-- tier: T2
theorem octSub_incTri_card {n : ℕ} (hn : 2 ≤ n) (q : OctSubVert n) :
    (Finset.univ.filter (fun t : OctSubTri n ↦ ∃ i : Fin 3, octTri n hn t i = q)).card =
      if |octX q| = (n : ℤ) ∨ |octY q| = (n : ℤ) ∨ |octZ q| = (n : ℤ) then 4 else 6 := by
  -- Factor incident triangles into octant-sign choices × grid pairs:
  set X := (octX q).natAbs
  set Y := (octY q).natAbs
  set Z := (octZ q).natAbs
  have hsum_int := octVert_abs_sum q
  have hXYZ : X + Y + Z = n := by
    have hcast : ((X + Y + Z : ℕ) : ℤ) = (n : ℤ) := by
      simp only [Nat.cast_add, X, Y, Z, Int.natCast_natAbs]
      exact hsum_int
    exact Int.ofNat.inj hcast
  let S_sgn : Finset (Bool × Bool × Bool) :=
    Finset.univ.filter fun s ↦
      octSgn s.1 * (X : ℤ) = octX q ∧
      octSgn s.2.1 * (Y : ℤ) = octY q ∧
      octSgn s.2.2 * (Z : ℤ) = octZ q
  let S_grid : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun ab ↦ ∃ i : Fin 3, octUnsignedGrid n ab i = (X, Y, Z)
  have hprod_eq :
      Finset.univ.filter (fun t : OctSubTri n ↦ ∃ i : Fin 3, octTri n hn t i = q) =
        S_sgn ×ˢ S_grid := by
    ext ⟨s, ab⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, S_sgn, S_grid]
    constructor
    · rintro ⟨i, hi⟩
      have hx := congrArg octX hi
      have hy := congrArg octY hi
      have hz := congrArg octZ hi
      dsimp [octTri] at hx hy hz
      rw [(octXYZ_mkOctVert n _ _ _ _).1] at hx
      rw [(octXYZ_mkOctVert n _ _ _ _).2.1] at hy
      rw [(octXYZ_mkOctVert n _ _ _ _).2.2] at hz
      set u := octUnsigned n (s, ab) i
      have huX : u.1 = X := by
        have habs := congrArg Int.natAbs hx
        rwa [Int.natAbs_mul, (by cases s.1 <;> decide : (octSgn s.1).natAbs = 1), one_mul,
          Int.natAbs_natCast] at habs
      have huY : u.2.1 = Y := by
        have habs := congrArg Int.natAbs hy
        rwa [Int.natAbs_mul, (by cases s.2.1 <;> decide : (octSgn s.2.1).natAbs = 1), one_mul,
          Int.natAbs_natCast] at habs
      have huZ : u.2.2 = Z := by
        have habs := congrArg Int.natAbs hz
        rwa [Int.natAbs_mul, (by cases s.2.2 <;> decide : (octSgn s.2.2).natAbs = 1), one_mul,
          Int.natAbs_natCast] at habs
      refine ⟨⟨huX ▸ hx, huY ▸ hy, huZ ▸ hz⟩, ⟨i, ?_⟩⟩
      change u = (X, Y, Z)
      exact Prod.ext huX (Prod.ext huY huZ)
    · rintro ⟨⟨hsx, hsy, hsz⟩, ⟨i, hi⟩⟩
      refine ⟨i, octVert_ext ?_ ?_ ?_⟩
      · dsimp [octTri]; rw [(octXYZ_mkOctVert n _ _ _ _).1]
        have h1 : (octUnsigned n (s, ab) i).1 = X := congrArg Prod.fst hi
        rw [h1, hsx]
      · dsimp [octTri]; rw [(octXYZ_mkOctVert n _ _ _ _).2.1]
        have h1 : (octUnsigned n (s, ab) i).2.1 = Y := congrArg (fun p ↦ p.2.1) hi
        rw [h1, hsy]
      · dsimp [octTri]; rw [(octXYZ_mkOctVert n _ _ _ _).2.2]
        have h1 : (octUnsigned n (s, ab) i).2.2 = Z := congrArg (fun p ↦ p.2.2) hi
        rw [h1, hsz]
  rw [hprod_eq, Finset.card_product]
  -- Cardinality of `S_sgn`:
  have h1d_card : ∀ (w : ℤ),
      (Finset.univ.filter (fun b : Bool ↦ octSgn b * (w.natAbs : ℤ) = w)).card =
        if w.natAbs = 0 then 2 else 1 := by
    intro w
    by_cases h0 : w.natAbs = 0
    · have hw0 : w = 0 := Int.natAbs_eq_zero.mp h0
      subst hw0; decide
    · simp only [h0, ↓reduceIte]
      rcases le_or_gt 0 w with hp | hn_w
      · have hw_pos : 0 < w := lt_of_le_of_ne hp (Ne.symm (mt Int.natAbs_eq_zero.mpr h0))
        have heq_f : Finset.univ.filter (fun b : Bool ↦ octSgn b * (w.natAbs : ℤ) = w) =
            {true} := by
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rw [Int.natCast_natAbs, abs_of_pos hw_pos]
          cases b <;> dsimp [octSgn]
          · simp only [Bool.false_eq_true, iff_false]; omega
          · simp only [one_mul, iff_true]
        rw [heq_f, Finset.card_singleton]
      · have heq_f : Finset.univ.filter (fun b : Bool ↦ octSgn b * (w.natAbs : ℤ) = w) =
            {false} := by
          ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rw [Int.natCast_natAbs, abs_of_neg hn_w]
          cases b <;> dsimp [octSgn]
          · simp only [iff_true]; omega
          · simp only [one_mul, Bool.true_eq_false, iff_false]; omega
        rw [heq_f, Finset.card_singleton]
  have hSsgn_card : S_sgn.card =
      (if X = 0 then 2 else 1) * (if Y = 0 then 2 else 1) * (if Z = 0 then 2 else 1) := by
    let Fx := Finset.univ.filter (fun b : Bool ↦ octSgn b * (X : ℤ) = octX q)
    let Fy := Finset.univ.filter (fun b : Bool ↦ octSgn b * (Y : ℤ) = octY q)
    let Fz := Finset.univ.filter (fun b : Bool ↦ octSgn b * (Z : ℤ) = octZ q)
    have hprod_s : S_sgn = Fx ×ˢ (Fy ×ˢ Fz) := by
      ext ⟨bx, by_, bz⟩
      simp [S_sgn, Fx, Fy, Fz]
    rw [hprod_s, Finset.card_product, Finset.card_product,
      h1d_card (octX q), h1d_card (octY q), h1d_card (octZ q), mul_assoc]
  rw [hSsgn_card]
  -- Equivalence between `|octX q| = n ∨ |octY q| = n ∨ |octZ q| = n` and `X = n ∨ Y = n ∨ Z = n`:
  have hax_iff : (|octX q| = (n : ℤ) ∨ |octY q| = (n : ℤ) ∨ |octZ q| = (n : ℤ)) ↔
      (X = n ∨ Y = n ∨ Z = n) := by
    simp only [← Int.natCast_natAbs, Nat.cast_inj, X, Y, Z]
  rw [if_congr hax_iff rfl rfl]
  -- Characterize `ab ∈ S_grid`:
  have hmem_grid : ∀ ab : Fin n × Fin n, ab ∈ S_grid ↔
      (ab.1.1 + ab.2.1 < n ∧
        ((ab.1.1 + 1 = X ∧ ab.2.1 = Y) ∨
         (ab.1.1 = X ∧ ab.2.1 + 1 = Y) ∨
         (ab.1.1 = X ∧ ab.2.1 = Y))) ∨
      (n ≤ ab.1.1 + ab.2.1 ∧
        ((n - ab.1.1 = X ∧ n - ab.2.1 = Y) ∨
         (n - ab.1.1 = X ∧ n - 1 - ab.2.1 = Y) ∨
         (n - 1 - ab.1.1 = X ∧ n - ab.2.1 = Y))) := by
    intro ⟨a, b⟩
    have ha := a.2; have hb := b.2
    simp only [S_grid, Finset.mem_filter, Finset.mem_univ, true_and, octUnsignedGrid, octUnsigned]
    by_cases hlt : a.1 + b.1 < n
    · simp only [hlt, ↓reduceIte, not_le.mpr hlt, false_and, or_false, true_and]
      constructor
      · rintro ⟨i, hi⟩
        fin_cases i <;> {
          dsimp at hi
          injection hi with h1 h23
          injection h23 with h2 h3
          omega
        }
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨0, Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))⟩
        · exact ⟨1, Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))⟩
        · exact ⟨2, Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))⟩
    · have hge : n ≤ a.1 + b.1 := Nat.le_of_not_lt hlt
      simp only [hlt, ↓reduceIte, hge, false_and, true_and, false_or]
      constructor
      · rintro ⟨i, hi⟩
        fin_cases i <;> {
          dsimp at hi
          injection hi with h1 h23
          injection h23 with h2 h3
          omega
        }
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨0, Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))⟩
        · exact ⟨1, Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))⟩
        · exact ⟨2, Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))⟩
  -- Generalize `S_grid, X, Y, Z` and clear `q` so `X, Y, Z : ℕ` have zero `whnf` overhead:
  generalize hSg_def : S_grid = Sg at hmem_grid ⊢
  generalize hX_def : X = x0 at hXYZ hmem_grid ⊢
  generalize hY_def : Y = y0 at hXYZ hmem_grid ⊢
  generalize hZ_def : Z = z0 at hXYZ hmem_grid ⊢
  clear hSg_def hX_def hY_def hZ_def hax_iff hSsgn_card h1d_card hprod_eq S_grid S_sgn
    X Y Z hsum_int q
  by_cases hax : x0 = n ∨ y0 = n ∨ z0 = n
  · simp only [hax, ↓reduceIte]
    rcases hax with hXn | hYn | hZn
    · have hY0 : y0 = 0 := by omega
      have hZ0 : z0 = 0 := by omega
      have hXn0 : x0 ≠ 0 := by omega
      have hSg : Sg = {(⟨n - 1, by omega⟩, ⟨0, by omega⟩)} := by
        ext ⟨a, b⟩; rw [hmem_grid, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff]
        have := a.2; have := b.2; dsimp; omega
      rw [hSg, Finset.card_singleton]; simp only [hXn0, hY0, hZ0, ↓reduceIte]
    · have hX0 : x0 = 0 := by omega
      have hZ0 : z0 = 0 := by omega
      have hYn0 : y0 ≠ 0 := by omega
      have hSg : Sg = {(⟨0, by omega⟩, ⟨n - 1, by omega⟩)} := by
        ext ⟨a, b⟩; rw [hmem_grid, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff]
        have := a.2; have := b.2; dsimp; omega
      rw [hSg, Finset.card_singleton]; simp only [hX0, hYn0, hZ0, ↓reduceIte]
    · have hX0 : x0 = 0 := by omega
      have hY0 : y0 = 0 := by omega
      have hZn0 : z0 ≠ 0 := by omega
      have hSg : Sg = {(⟨0, by omega⟩, ⟨0, by omega⟩)} := by
        ext ⟨a, b⟩; rw [hmem_grid, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff, Fin.ext_iff]
        have := a.2; have := b.2; dsimp; omega
      rw [hSg, Finset.card_singleton]; simp only [hX0, hY0, hZn0, ↓reduceIte]
  · simp only [hax, ↓reduceIte]
    have hnot_ax : x0 ≠ n ∧ y0 ≠ n ∧ z0 ≠ n := by tauto
    by_cases hX0 : x0 = 0
    · have hY1 : 1 ≤ y0 ∧ y0 < n := by omega
      have hZ1 : 1 ≤ z0 := by omega
      have hYn0 : y0 ≠ 0 := by omega
      have hZn0 : z0 ≠ 0 := by omega
      let p1 : Fin n × Fin n := (⟨0, by omega⟩, ⟨y0 - 1, by omega⟩)
      let p2 : Fin n × Fin n := (⟨0, by omega⟩, ⟨y0, by omega⟩)
      let p3 : Fin n × Fin n := (⟨n - 1, by omega⟩, ⟨n - y0, by omega⟩)
      have hSg : Sg = {p1, p2, p3} := by
        ext ⟨a, b⟩
        rw [hmem_grid]
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff,
          p1, p2, p3]
        have := a.2; have := b.2; omega
      have hcard3 : ({p1, p2, p3} : Finset (Fin n × Fin n)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff, p2, p3]; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff,
            p1, p2, p3]; omega
      rw [hSg, hcard3]; simp only [hX0, hYn0, hZn0, ↓reduceIte]
    · by_cases hY0 : y0 = 0
      · have hX1 : 1 ≤ x0 ∧ x0 < n := by omega
        have hZn0 : z0 ≠ 0 := by omega
        let p1 : Fin n × Fin n := (⟨x0 - 1, by omega⟩, ⟨0, by omega⟩)
        let p2 : Fin n × Fin n := (⟨x0, by omega⟩, ⟨0, by omega⟩)
        let p3 : Fin n × Fin n := (⟨n - x0, by omega⟩, ⟨n - 1, by omega⟩)
        have hSg : Sg = {p1, p2, p3} := by
          ext ⟨a, b⟩
          rw [hmem_grid]
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff,
            p1, p2, p3]
          have := a.2; have := b.2; omega
        have hcard3 : ({p1, p2, p3} : Finset (Fin n × Fin n)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff, p2, p3]; omega
          · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff,
              p1, p2, p3]; omega
        rw [hSg, hcard3]; simp only [hX0, hY0, hZn0, ↓reduceIte]
      · by_cases hZ0 : z0 = 0
        · have hX1 : 1 ≤ x0 ∧ x0 < n := by omega
          have hY1 : 1 ≤ y0 ∧ y0 < n := by omega
          let p1 : Fin n × Fin n := (⟨x0 - 1, by omega⟩, ⟨y0, by omega⟩)
          let p2 : Fin n × Fin n := (⟨x0, by omega⟩, ⟨y0 - 1, by omega⟩)
          let p3 : Fin n × Fin n := (⟨y0, by omega⟩, ⟨x0, by omega⟩)
          have hSg : Sg = {p1, p2, p3} := by
            ext ⟨a, b⟩
            rw [hmem_grid]
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff,
              p1, p2, p3]
            have := a.2; have := b.2; omega
          have hcard3 : ({p1, p2, p3} : Finset (Fin n × Fin n)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff, p2, p3]; omega
            · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff,
                p1, p2, p3]; omega
          rw [hSg, hcard3]; simp only [hX0, hY0, hZ0, ↓reduceIte]
        · -- Interior octant vertex (`x0 ≥ 1, y0 ≥ 1, z0 ≥ 1`): `3` Up + `3` Down = `6` triangles:
          let u1 : Fin n × Fin n := (⟨x0 - 1, by omega⟩, ⟨y0, by omega⟩)
          let u2 : Fin n × Fin n := (⟨x0, by omega⟩, ⟨y0 - 1, by omega⟩)
          let u3 : Fin n × Fin n := (⟨x0, by omega⟩, ⟨y0, by omega⟩)
          let d1 : Fin n × Fin n := (⟨n - x0, by omega⟩, ⟨n - y0, by omega⟩)
          let d2 : Fin n × Fin n := (⟨n - x0, by omega⟩, ⟨n - 1 - y0, by omega⟩)
          let d3 : Fin n × Fin n := (⟨n - 1 - x0, by omega⟩, ⟨n - y0, by omega⟩)
          let S_up : Finset (Fin n × Fin n) := {u1, u2, u3}
          let S_dn : Finset (Fin n × Fin n) := {d1, d2, d3}
          have hup_lt : ∀ p ∈ S_up, p.1.1 + p.2.1 < n := by
            intro p hp
            rcases Finset.mem_insert.mp hp with rfl | hp
            · dsimp [u1]; omega
            · rcases Finset.mem_insert.mp hp with rfl | hp
              · dsimp [u2]; omega
              · rw [Finset.mem_singleton.mp hp]; dsimp [u3]; omega
          have hdn_ge : ∀ p ∈ S_dn, n ≤ p.1.1 + p.2.1 := by
            intro p hp
            rcases Finset.mem_insert.mp hp with rfl | hp
            · dsimp [d1]; omega
            · rcases Finset.mem_insert.mp hp with rfl | hp
              · dsimp [d2]; omega
              · rw [Finset.mem_singleton.mp hp]; dsimp [d3]; omega
          have hdisj : Disjoint S_up S_dn :=
            Finset.disjoint_left.mpr fun p h1 h2 ↦ Nat.not_le_of_gt (hup_lt p h1) (hdn_ge p h2)
          have hSg : Sg = S_up ∪ S_dn := by
            ext ⟨a, b⟩
            rw [Finset.mem_union, hmem_grid]
            have ha := a.2; have hb := b.2
            by_cases hlt : a.1 + b.1 < n
            · have hnot_dn : (a, b) ∉ S_dn := fun hm ↦ Nat.not_le_of_gt hlt (hdn_ge _ hm)
              simp only [hlt, not_le.mpr hlt, true_and, false_and, or_false, hnot_dn]
              dsimp only [S_up, u1, u2, u3]
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
              omega
            · have hge : n ≤ a.1 + b.1 := Nat.le_of_not_lt hlt
              have hnot_up : (a, b) ∉ S_up := fun hm ↦ hlt (hup_lt _ hm)
              simp only [hlt, hge, false_and, true_and, false_or, hnot_up]
              dsimp only [S_dn, d1, d2, d3]
              simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
              omega
          have hc_up : S_up.card = 3 := by
            dsimp [S_up]
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff, u2, u3]; omega
            · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff,
                u1, u2, u3]; omega
          have hc_dn : S_dn.card = 3 := by
            dsimp [S_dn]
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp only [Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff, d2, d3]; omega
            · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff,
                d1, d2, d3]; omega
          rw [hSg, Finset.card_union_of_disjoint hdisj, hc_up, hc_dn]
          simp only [hX0, hY0, hZ0, ↓reduceIte]

-- tier: T2
theorem octSub_card_and_incTri {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (OctSubVert n) = 4 * n ^ 2 + 2 ∧
    (∀ q : OctSubVert n,
      (Finset.univ.filter (fun t : OctSubTri n ↦ ∃ i : Fin 3, octTri n hn t i = q)).card =
        if |octX q| = (n : ℤ) ∨ |octY q| = (n : ℤ) ∨ |octZ q| = (n : ℤ) then 4 else 6) :=
  ⟨octSub_card_vert hn, octSub_incTri_card hn⟩

/-! #### 4.2 Antiprism-Tentacle Polytope `antiprismTentacle` (`H_{n, s}`) -/

/-- Distinguished facet index `t₀` of `octSubPolytope n` into which the $s$-layer antiprism
tentacle is spliced: vertices `u₀ = (n, 0, 0)`, `u₁ = (n - 1, 1, 0)`, `u₂ = (n - 1, 0, 1)`. -/
def octSpliceTri (n : ℕ) (hn : 2 ≤ n) : OctSubTri n :=
  ((true, true, true), (⟨n - 1, by omega⟩, ⟨0, by omega⟩))

def octBaseVert (n : ℕ) (hn : 2 ≤ n) (j : Fin 3) : OctSubVert n :=
  octTri n hn (octSpliceTri n hn) j

/-- Vertex index type of $H_{n, s}$ (`|V| = 4 n^2 + 2 + 3 s`). -/
abbrev TentacleVert (n s : ℕ) : Type := OctSubVert n ⊕ (Fin s × Fin 3)

/-- Unmodified base triangles of $H_n$ (`8 n^2 - 1` triangles). -/
def TentacleBaseTri (n : ℕ) (hn : 2 ≤ n) : Type :=
  {t : OctSubTri n // t ≠ octSpliceTri n hn}

instance (n : ℕ) (hn : 2 ≤ n) : DecidableEq (TentacleBaseTri n hn) :=
  inferInstanceAs (DecidableEq {_t // _})
instance (n : ℕ) (hn : 2 ≤ n) : Fintype (TentacleBaseTri n hn) := Subtype.fintype _

/-- Side and tip-cap triangles of the $s$-layer tentacle (`6 s + 1` triangles, obtained from
`AntiprismTri (s + 1)` by omitting the bottom cap `Sum.inr false`). -/
def TentacleSubTri (s : ℕ) : Type :=
  {t : AntiprismTri (s + 1) // t ≠ Sum.inr false}

instance (s : ℕ) : DecidableEq (TentacleSubTri s) :=
  inferInstanceAs (DecidableEq {_t // _})
instance (s : ℕ) : Fintype (TentacleSubTri s) := Subtype.fintype _

/-- Triangle index type of $H_{n, s}$ (`8 n^2 + 6 s` triangles). -/
abbrev TentacleTri (n s : ℕ) (hn : 2 ≤ n) : Type :=
  TentacleBaseTri n hn ⊕ TentacleSubTri s

/-- Embedding of `AntiprismVert (s + 1)` into `TentacleVert n s`, gluing layer `0` onto
`octBaseVert n hn` and layers `1..s` onto `Sum.inr (Fin s × Fin 3)`. -/
def tentacleEmbedVert (n s : ℕ) (hn : 2 ≤ n) (v : AntiprismVert (s + 1)) : TentacleVert n s :=
  if h0 : v.1.1 = 0 then Sum.inl (octBaseVert n hn v.2)
  else Sum.inr (⟨v.1.1 - 1, by have := v.1.2; omega⟩, v.2)

/-- Tentacle outward perturbation height scale $\eta_n := 1 / (65536\,n^6)$. -/
def tentacleEta (n : ℕ) : ℝ := 1 / (65536 * (n : ℝ) ^ 6)

/-- Centroid $b_0 := \frac{1}{3}(p_0 + p_1 + p_2)$ of the splice facet of `octSubPolytope n`. -/
def tentacleCentroid (n : ℕ) (hn : 2 ≤ n) : Euc 3 :=
  (1 / 3 : ℝ) •
    (octPos n (octBaseVert n hn 0) + octPos n (octBaseVert n hn 1) +
      octPos n (octBaseVert n hn 2))

/-- Scalar triple product $\Delta_{\det} := \langle p_0, p_1 \times p_2 \rangle > 0$ of the three
splice vertices. -/
def tentacleDet (n : ℕ) (hn : 2 ≤ n) : ℝ :=
  ⟪octPos n (octBaseVert n hn 0),
    eucCross3 (octPos n (octBaseVert n hn 1)) (octPos n (octBaseVert n hn 2))⟫

/-- Dual basis `w_k^*` (`k : Fin 3`) satisfying `⟪w_k^*, p_j⟫ = δ_{kj}`. -/
def tentacleDual (n : ℕ) (hn : 2 ≤ n) (k : Fin 3) : Euc 3 :=
  let p0 := octPos n (octBaseVert n hn 0)
  let p1 := octPos n (octBaseVert n hn 1)
  let p2 := octPos n (octBaseVert n hn 2)
  (tentacleDet n hn)⁻¹ •
    (![eucCross3 p1 p2, eucCross3 p2 p0, eucCross3 p0 p1] k)

/-- Primal 2D-to-slice linear map sending `hexVec (antiprismAng 0 j)` to `p_j - b_0`. -/
def tentacleLp (n : ℕ) (hn : 2 ≤ n) (u : Euc 2) : Euc 3 :=
  let p0 := octPos n (octBaseVert n hn 0)
  let p1 := octPos n (octBaseVert n hn 1)
  let p2 := octPos n (octBaseVert n hn 2)
  ((2 / 3 : ℝ) * u 0) • (p0 - (1 / 2 : ℝ) • (p1 + p2)) +
    (u 1 / Real.sqrt 3) • (p1 - p2)

/-- Biorthogonal dual 2D-to-slice map satisfying `⟪tentacleLpDual v, tentacleLp u⟫ = ⟪v, u⟫`
and `⟪tentacleLpDual v, b_0⟫ = 0`. -/
def tentacleLpDual (n : ℕ) (hn : 2 ≤ n) (v : Euc 2) : Euc 3 :=
  let w0 := tentacleDual n hn 0
  let w1 := tentacleDual n hn 1
  let w2 := tentacleDual n hn 2
  v 0 • (w0 - (1 / 2 : ℝ) • (w1 + w2)) +
    ((Real.sqrt 3 / 2) * v 1) • (w1 - w2)

/-- Invertible affine splice map `Φ : Euc 3 → Euc 3` mapping `antiprismPos (s + 1) (0, j)` to
`octPos n (octBaseVert n hn j)`. -/
def tentaclePhi (n : ℕ) (hn : 2 ≤ n) (X : Euc 3) : Euc 3 :=
  (1 + tentacleEta n * (X 2 + 1 / 2)) • tentacleCentroid n hn +
    tentacleLp n hn (WithLp.toLp 2 ![X 0, X 1])

/-- Dual normal pushforward `Φ^* : Euc 3 → Euc 3` satisfying
`⟪tentaclePhiDual ν, tentaclePhi X⟫ - 1 = (1 + ν_2 (1/η + 1/2))⁻¹ * (⟪ν, X⟫ - 1)`. -/
def tentaclePhiDual (n : ℕ) (hn : 2 ≤ n) (ν : Euc 3) : Euc 3 :=
  let η := tentacleEta n
  let Λ := 1 + ν 2 * (η⁻¹ + 1 / 2)
  Λ⁻¹ • ((ν 2 / η) • octNormal n (octSpliceTri n hn) +
    tentacleLpDual n hn (WithLp.toLp 2 ![ν 0, ν 1]))

/-- Vertex coordinates of `antiprismTentacle n s`. -/
def tentaclePos (n s : ℕ) (hn : 2 ≤ n) : TentacleVert n s → Euc 3
  | Sum.inl q => octPos n q
  | Sum.inr (r, j) => tentaclePhi n hn (antiprismPos (s + 1) (⟨r.1 + 1, by omega⟩, j))

/-- Triangle vertex map of `antiprismTentacle n s`. -/
def tentacleTri (n s : ℕ) (hs : 2 ≤ s) (hn : 2 ≤ n) :
    TentacleTri n s hn → Fin 3 → TentacleVert n s
  | Sum.inl ⟨t, _⟩, i => Sum.inl (octTri n hn t i)
  | Sum.inr ⟨t, _⟩, i =>
      tentacleEmbedVert n s hn (antiprismTri (s + 1) (by omega) t i)

/-- Outward supporting normals of `antiprismTentacle n s`. -/
def tentacleNormal (n s : ℕ) (hn : 2 ≤ n) : TentacleTri n s hn → Euc 3
  | Sum.inl ⟨t, _⟩ => octNormal n t
  | Sum.inr ⟨t, _⟩ => tentaclePhiDual n hn (antiprismNormal (s + 1) t)

-- tier: T2
theorem tentacle_biorthogonal_props {n : ℕ} (hn : 2 ≤ n) :
    let N0 := octNormal n (octSpliceTri n hn)
    let b0 := tentacleCentroid n hn
    1 / (8 * (n : ℝ) ^ 2) ≤ tentacleDet n hn ∧
    (∀ k j : Fin 3,
      ⟪tentacleDual n hn k, octPos n (octBaseVert n hn j)⟫ = if k = j then 1 else 0) ∧
    (∀ k : Fin 3, ‖tentacleDual n hn k‖ ≤ 32 * (n : ℝ) ^ 2) ∧
    ⟪N0, b0⟫ = 1 ∧
    (∀ u : Euc 2, ⟪N0, tentacleLp n hn u⟫ = 0) ∧
    (∀ v : Euc 2, ⟪tentacleLpDual n hn v, b0⟫ = 0) ∧
    (∀ v u : Euc 2, ⟪tentacleLpDual n hn v, tentacleLp n hn u⟫ = v 0 * u 0 + v 1 * u 1) ∧
    (∀ j : Fin 3,
      tentaclePhi n hn (antiprismPos 1 (⟨0, by omega⟩, j)) = octPos n (octBaseVert n hn j)) ∧
    (∀ ν X : Euc 3,
      let η := tentacleEta n
      let Λ := 1 + ν 2 * (η⁻¹ + 1 / 2)
      0 < Λ → ⟪tentaclePhiDual n hn ν, tentaclePhi n hn X⟫ - 1 = Λ⁻¹ * (⟪ν, X⟫ - 1)) := by
  intro N0 b0
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hη_pos : 0 < tentacleEta n := by dsimp [tentacleEta]; positivity
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hin3 : ∀ a b : Euc 3, ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := fun a b ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]
  have hn3 : ∀ a : Euc 3, ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := fun a ↦ by
    rw [← real_inner_self_eq_norm_sq, hin3]; ring
  set u0 := octBaseVert n hn 0
  set u1 := octBaseVert n hn 1
  set u2 := octBaseVert n hn 2
  set p0 := octPos n u0; set p1 := octPos n u1; set p2 := octPos n u2
  have hrho := (octSub_rho_and_inj hn).2
  -- 1. `1 / (8 * n ^ 2) ≤ tentacleDet n hn`:
  have hu_int : octIntVec u0 = WithLp.toLp 2 ![(n : ℝ), 0, 0] ∧
      octIntVec u1 = WithLp.toLp 2 ![(n : ℝ) - 1, 1, 0] ∧
      octIntVec u2 = WithLp.toLp 2 ![(n : ℝ) - 1, 0, 1] := by
    have hlt : n - 1 + 0 < n := by omega
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have h : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast (by omega : n - 1 + 1 = n)
      push_cast at h; linarith
    have hu_xyz : ∀ j : Fin 3,
        octX (octBaseVert n hn j) = ((octUnsigned n (octSpliceTri n hn) j).1 : ℤ) ∧
        octY (octBaseVert n hn j) = ((octUnsigned n (octSpliceTri n hn) j).2.1 : ℤ) ∧
        octZ (octBaseVert n hn j) = ((octUnsigned n (octSpliceTri n hn) j).2.2 : ℤ) := by
      intro j
      dsimp [octBaseVert, octTri]
      obtain ⟨hx, hy, hz⟩ := octXYZ_mkOctVert n _ _ _ _
      simp only [octSgn, one_mul] at hx hy hz
      exact ⟨hx, hy, hz⟩
    refine ⟨?_, ?_, ?_⟩
    · ext r; fin_cases r <;> {
        dsimp [octIntVec, u0]
        simp only [(hu_xyz 0).1, (hu_xyz 0).2.1, (hu_xyz 0).2.2,
          octSpliceTri, octUnsigned, hlt, ↓reduceIte]
        dsimp; push_cast; simp [hn1]
      }
    · ext r; fin_cases r <;> {
        dsimp [octIntVec, u1]
        simp only [(hu_xyz 1).1, (hu_xyz 1).2.1, (hu_xyz 1).2.2,
          octSpliceTri, octUnsigned, hlt, ↓reduceIte]
        dsimp; push_cast; simp [hn1]
      }
    · ext r; fin_cases r <;> {
        dsimp [octIntVec, u2]
        simp only [(hu_xyz 2).1, (hu_xyz 2).2.1, (hu_xyz 2).2.2,
          octSpliceTri, octUnsigned, hlt, ↓reduceIte]
        dsimp; push_cast; simp [hn1]
      }
  have hdet_eq : tentacleDet n hn = octRho n u0 * octRho n u1 * octRho n u2 * (n : ℝ) := by
    dsimp [tentacleDet]
    change ⟪octPos n u0, eucCross3 (octPos n u1) (octPos n u2)⟫ = _
    dsimp [octPos]
    rw [hu_int.1, hu_int.2.1, hu_int.2.2, hin3]
    dsimp [eucCross3]
    ring
  have hdet_lo : 1 / (8 * (n : ℝ) ^ 2) ≤ tentacleDet n hn := by
    rw [hdet_eq]
    have h3 : (2 * (n : ℝ))⁻¹ ^ 3 ≤ octRho n u0 * octRho n u1 * octRho n u2 := by
      calc (2 * (n : ℝ))⁻¹ ^ 3
          = (2 * (n : ℝ))⁻¹ * (2 * (n : ℝ))⁻¹ * (2 * (n : ℝ))⁻¹ := by ring
        _ ≤ _ := mul_le_mul
            (mul_le_mul (hrho u0).2.1 (hrho u1).2.1 (by positivity) (hrho u0).1.le)
            (hrho u2).2.1 (by positivity) (mul_pos (hrho u0).1 (hrho u1).1).le
    calc 1 / (8 * (n : ℝ) ^ 2)
        = (2 * (n : ℝ))⁻¹ ^ 3 * (n : ℝ) := by field_simp [hn_pos.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 hn_pos.le
  have hdet_pos : 0 < tentacleDet n hn := lt_of_lt_of_le (by positivity) hdet_lo
  -- 2. `⟪tentacleDual n hn k, p_j⟫ = δ_{kj}`:
  have hdual_in : ∀ k j : Fin 3,
      ⟪tentacleDual n hn k, octPos n (octBaseVert n hn j)⟫ = if k = j then 1 else 0 := by
    intro k j
    have h120 : ⟪eucCross3 p1 p2, p0⟫ = tentacleDet n hn := by
      rw [real_inner_comm]; rfl
    have h201 : ⟪eucCross3 p2 p0, p1⟫ = tentacleDet n hn := by
      dsimp [tentacleDet]; change ⟪eucCross3 p2 p0, p1⟫ = ⟪p0, eucCross3 p1 p2⟫
      rw [hin3, hin3]; dsimp [eucCross3]; ring
    have h012 : ⟪eucCross3 p0 p1, p2⟫ = tentacleDet n hn := by
      dsimp [tentacleDet]; change ⟪eucCross3 p0 p1, p2⟫ = ⟪p0, eucCross3 p1 p2⟫
      rw [hin3, hin3]; dsimp [eucCross3]; ring
    have horth1 : ∀ a b : Euc 3, ⟪eucCross3 a b, a⟫ = 0 := fun a b ↦ by
      rw [hin3]; dsimp [eucCross3]; ring
    have horth2 : ∀ a b : Euc 3, ⟪eucCross3 a b, b⟫ = 0 := fun a b ↦ by
      rw [hin3]; dsimp [eucCross3]; ring
    dsimp only [tentacleDual]
    rw [real_inner_smul_left]
    fin_cases k <;> fin_cases j <;>
      simp [p0, p1, p2, u0, u1, u2, h120, h201, h012, horth1, horth2, hdet_pos.ne']
  -- 3. `‖tentacleDual n hn k‖ ≤ 32 * n ^ 2`:
  have hcross_le4 : ∀ a b : Euc 3, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 → ‖eucCross3 a b‖ ≤ 4 := by
    intro a b ha1 hb1
    have hca : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 ≤ 1 := by
      rw [← hn3 a]; nlinarith [norm_nonneg a]
    have hcb : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 ≤ 1 := by
      rw [← hn3 b]; nlinarith [norm_nonneg b]
    have hlag : ‖eucCross3 a b‖ ^ 2 ≤
        (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) := by
      rw [hn3]; dsimp [eucCross3]
      have hid : (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) -
          ((a 1 * b 2 - a 2 * b 1) ^ 2 + (a 2 * b 0 - a 0 * b 2) ^ 2 +
            (a 0 * b 1 - a 1 * b 0) ^ 2) =
          (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) ^ 2 := by ring
      nlinarith [sq_nonneg (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)]
    have hle1 : ‖eucCross3 a b‖ ^ 2 ≤ 1 :=
      hlag.trans ((mul_le_mul hca hcb (by positivity) zero_le_one).trans_eq (one_mul 1))
    nlinarith [norm_nonneg (eucCross3 a b)]
  have hdual_norm : ∀ k : Fin 3, ‖tentacleDual n hn k‖ ≤ 32 * (n : ℝ) ^ 2 := by
    intro k
    have hinv_hi : (tentacleDet n hn)⁻¹ ≤ 8 * (n : ℝ) ^ 2 := by
      have h := inv_anti₀ (by positivity) hdet_lo
      rwa [one_div, inv_inv] at h
    dsimp [tentacleDual]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hdet_pos)]
    have hc4 : ‖(![eucCross3 p1 p2, eucCross3 p2 p0, eucCross3 p0 p1] k)‖ ≤ 4 := by
      fin_cases k
      · exact hcross_le4 _ _ (hrho u1).2.2.2 (hrho u2).2.2.2
      · exact hcross_le4 _ _ (hrho u2).2.2.2 (hrho u0).2.2.2
      · exact hcross_le4 _ _ (hrho u0).2.2.2 (hrho u1).2.2.2
    calc (tentacleDet n hn)⁻¹ * ‖![eucCross3 p1 p2, eucCross3 p2 p0, eucCross3 p0 p1] k‖
        ≤ (8 * (n : ℝ) ^ 2) * 4 :=
          mul_le_mul hinv_hi hc4 (norm_nonneg _) (by positivity)
      _ = 32 * (n : ℝ) ^ 2 := by ring
  -- 4 & 5. `⟪N0, b0⟫ = 1` and `⟪N0, tentacleLp u⟫ = 0`:
  have hN0_pj : ∀ j : Fin 3, ⟪N0, octPos n (octBaseVert n hn j)⟫ = 1 :=
    fun j ↦ (octSub_geometric_props hn).2.2.2.1 (octSpliceTri n hn) j
  have hN0_b0 : ⟪N0, b0⟫ = 1 := by
    dsimp [b0, tentacleCentroid]
    rw [inner_smul_right, inner_add_right, inner_add_right, hN0_pj 0, hN0_pj 1, hN0_pj 2]
    norm_num
  have hN0_Lp : ∀ u : Euc 2, ⟪N0, tentacleLp n hn u⟫ = 0 := fun u ↦ by
    dsimp [tentacleLp]
    simp only [inner_add_right, inner_smul_right, inner_sub_right,
      hN0_pj 0, hN0_pj 1, hN0_pj 2]
    ring
  -- 6 & 7. `⟪tentacleLpDual v, b0⟫ = 0` and `⟪tentacleLpDual v, tentacleLp u⟫ = ⟪v, u⟫`:
  have h00 : ⟪tentacleDual n hn 0, octPos n (octBaseVert n hn 0)⟫ = 1 := hdual_in 0 0
  have h01 : ⟪tentacleDual n hn 0, octPos n (octBaseVert n hn 1)⟫ = 0 := hdual_in 0 1
  have h02 : ⟪tentacleDual n hn 0, octPos n (octBaseVert n hn 2)⟫ = 0 := hdual_in 0 2
  have h10 : ⟪tentacleDual n hn 1, octPos n (octBaseVert n hn 0)⟫ = 0 := hdual_in 1 0
  have h11 : ⟪tentacleDual n hn 1, octPos n (octBaseVert n hn 1)⟫ = 1 := hdual_in 1 1
  have h12 : ⟪tentacleDual n hn 1, octPos n (octBaseVert n hn 2)⟫ = 0 := hdual_in 1 2
  have h20 : ⟪tentacleDual n hn 2, octPos n (octBaseVert n hn 0)⟫ = 0 := hdual_in 2 0
  have h21 : ⟪tentacleDual n hn 2, octPos n (octBaseVert n hn 1)⟫ = 0 := hdual_in 2 1
  have h22 : ⟪tentacleDual n hn 2, octPos n (octBaseVert n hn 2)⟫ = 1 := hdual_in 2 2
  have hLpd_b0 : ∀ v : Euc 2, ⟪tentacleLpDual n hn v, b0⟫ = 0 := fun v ↦ by
    dsimp [tentacleLpDual, b0, tentacleCentroid]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left,
      inner_smul_right, inner_add_right, h00, h01, h02, h10, h11, h12, h20, h21, h22]
    ring
  have hLpd_Lp : ∀ v u : Euc 2,
      ⟪tentacleLpDual n hn v, tentacleLp n hn u⟫ = v 0 * u 0 + v 1 * u 1 := fun v u ↦ by
    dsimp [tentacleLpDual, tentacleLp]
    simp only [inner_add_left, inner_sub_left, real_inner_smul_left,
      inner_add_right, inner_sub_right, inner_smul_right,
      h00, h01, h02, h10, h11, h12, h20, h21, h22]
    field_simp [hs3_ne]
    ring
  -- 8. Base splice matching `tentaclePhi (antiprismPos _ (0, j)) = p_j`:
  have hphi_base : ∀ j : Fin 3,
      tentaclePhi n hn (antiprismPos 1 (⟨0, by omega⟩, j)) = octPos n (octBaseVert n hn j) := by
    intro j
    dsimp [tentaclePhi, tentacleCentroid, tentacleLp, antiprismPos, antiprismR, antiprismZ,
      antiprismAng]
    fin_cases j <;> {
      ext r
      fin_cases r <;> {
        dsimp [hexVec]
        field_simp [hs3_ne]
        try ring
      }
    }
  -- 9. Exact affine-dual identity:
  have hphi_dual : ∀ ν X : Euc 3,
      let η := tentacleEta n
      let Λ := 1 + ν 2 * (η⁻¹ + 1 / 2)
      0 < Λ → ⟪tentaclePhiDual n hn ν, tentaclePhi n hn X⟫ - 1 = Λ⁻¹ * (⟪ν, X⟫ - 1) := by
    intro ν X η Λ hΛ_pos
    have hN0_b0' : ⟪octNormal n (octSpliceTri n hn), tentacleCentroid n hn⟫ = 1 := hN0_b0
    have hN0_Lp' : ∀ u : Euc 2, ⟪octNormal n (octSpliceTri n hn), tentacleLp n hn u⟫ = 0 := hN0_Lp
    have hLpd_b0' : ∀ v : Euc 2, ⟪tentacleLpDual n hn v, tentacleCentroid n hn⟫ = 0 := hLpd_b0
    have hin_num :
        ⟪(ν 2 / η) • octNormal n (octSpliceTri n hn) +
          tentacleLpDual n hn (WithLp.toLp 2 ![ν 0, ν 1]),
          tentaclePhi n hn X⟫ = (⟪ν, X⟫ - 1) + Λ := by
      dsimp only [tentaclePhi]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left,
        inner_smul_right, hN0_b0', hN0_Lp', hLpd_b0', hLpd_Lp, hin3 ν X]
      dsimp only [η, Λ, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [hη_pos.ne']
      ring
    dsimp only [tentaclePhiDual]
    change ⟪Λ⁻¹ • ((ν 2 / η) • octNormal n (octSpliceTri n hn) +
      tentacleLpDual n hn (WithLp.toLp 2 ![ν 0, ν 1])), tentaclePhi n hn X⟫ - 1 = _
    rw [real_inner_smul_left, hin_num, mul_add, inv_mul_cancel₀ hΛ_pos.ne']
    ring
  exact ⟨hdet_lo, hdual_in, hdual_norm, hN0_b0, hN0_Lp, hLpd_b0, hLpd_Lp, hphi_base, hphi_dual⟩

-- tier: T2
theorem tentacle_combinatorial_props {n s : ℕ} (hs : 2 ≤ s) (hn : 2 ≤ n) :
    let hL : 3 ≤ s + 1 := by omega
    Function.Injective (tentacleEmbedVert n s hn) ∧
    (∀ v : AntiprismVert (s + 1),
      tentaclePos n s hn (tentacleEmbedVert n s hn v) =
        tentaclePhi n hn (antiprismPos (s + 1) v)) ∧
    (∀ t : TentacleTri n s hn, Function.Injective (tentacleTri n s hs hn t)) ∧
    (∀ {t₁ t₂ : TentacleTri n s hn},
      (∀ i : Fin 3, ∃ j : Fin 3, tentacleTri n s hs hn t₂ j = tentacleTri n s hs hn t₁ i) →
        t₁ = t₂) ∧
    (∀ v : TentacleVert n s, ∃ (t : TentacleTri n s hn) (i : Fin 3),
      tentacleTri n s hs hn t i = v) ∧
    (∀ (t : TentacleTri n s hn) (i j : Fin 3), i ≠ j →
      ∃ (t' : TentacleTri n s hn) (i' j' : Fin 3),
        t' ≠ t ∧ tentacleTri n s hs hn t' i' = tentacleTri n s hs hn t i ∧
          tentacleTri n s hs hn t' j' = tentacleTri n s hs hn t j) := by
  have hL : 3 ≤ s + 1 := by omega
  set D_oct := octSub_tri_combinatorics hn
  set D_ap := antiprismSupportData (s + 1) hL
  have hbase_inj : Function.Injective (octBaseVert n hn) := D_oct.1 (octSpliceTri n hn)
  -- 1. `tentacleEmbedVert` injective:
  have hemb_inj : Function.Injective (tentacleEmbedVert n s hn) := by
    rintro ⟨m₁, j₁⟩ ⟨m₂, j₂⟩ heq
    by_cases hm1 : m₁.1 = 0 <;> by_cases hm2 : m₂.1 = 0 <;>
      simp only [tentacleEmbedVert, hm1, hm2, ↓reduceDIte] at heq
    · exact Prod.ext (Fin.ext (hm1.trans hm2.symm)) (hbase_inj (Sum.inl.inj heq))
    · cases heq
    · cases heq
    · have hinj := Sum.inr.inj heq
      have h1 : m₁.1 - 1 = m₂.1 - 1 := congrArg Fin.val (Prod.mk.inj hinj).1
      have hj : j₁ = j₂ := (Prod.mk.inj hinj).2
      have hm : m₁ = m₂ := Fin.ext (by omega)
      exact Prod.ext hm hj
  -- 2. `tentaclePos (tentacleEmbedVert v) = tentaclePhi (antiprismPos (s + 1) v)`:
  have hpos_emb : ∀ v : AntiprismVert (s + 1),
      tentaclePos n s hn (tentacleEmbedVert n s hn v) =
        tentaclePhi n hn (antiprismPos (s + 1) v) := by
    rintro ⟨m, j⟩
    dsimp [tentacleEmbedVert]
    split_ifs with hm0
    · dsimp [tentaclePos]
      have hap_eq : antiprismPos (s + 1) (m, j) = antiprismPos 1 (⟨0, by omega⟩, j) := by
        ext r; fin_cases r <;> simp [antiprismPos, hm0]
      rw [hap_eq]
      exact ((tentacle_biorthogonal_props hn).2.2.2.2.2.2.2.1 j).symm
    · dsimp [tentaclePos]
      congr 2
      exact Prod.ext (Fin.ext (by dsimp; omega)) rfl
  -- 3. `tri_inj`:
  have htri_inj : ∀ t : TentacleTri n s hn, Function.Injective (tentacleTri n s hs hn t) := by
    rintro (⟨t, _⟩ | ⟨t, _⟩) i₁ i₂ heq
    · exact D_oct.1 t (Sum.inl.inj heq)
    · exact D_ap.tri_inj t (hemb_inj heq)
  -- Helper: a triangle in `AntiprismTri (s + 1)` with all vertices at layer `0` is `Sum.inr false`:
  have hlayer0_is_bot : ∀ t : AntiprismTri (s + 1),
      (∀ i : Fin 3, (antiprismTri (s + 1) hL t i).1.1 = 0) → t = Sum.inr false := by
    intro t hall0
    refine D_ap.tri_set_inj (t₁ := t) (t₂ := Sum.inr false) fun i ↦ ?_
    have hi0 := hall0 i
    rcases hv : antiprismTri (s + 1) hL t i with ⟨vm, vj⟩
    rw [hv] at hi0
    dsimp at hi0
    refine ⟨vj, ?_⟩
    change antiprismTri (s + 1) hL (Sum.inr false) vj = antiprismTri (s + 1) hL t i
    rw [hv]
    fin_cases vj <;> exact Prod.ext (Fin.ext (by dsimp [antiprismTri]; omega)) rfl
  -- 4. `tri_set_inj`:
  have htri_set_inj : ∀ {t₁ t₂ : TentacleTri n s hn},
      (∀ i : Fin 3, ∃ j : Fin 3, tentacleTri n s hs hn t₂ j = tentacleTri n s hs hn t₁ i) →
        t₁ = t₂ := by
    rintro (⟨t₁, ht₁⟩ | ⟨t₁, ht₁⟩) (⟨t₂, ht₂⟩ | ⟨t₂, ht₂⟩) hsub
    · congr 1; apply Subtype.ext
      exact D_oct.2.1 fun i ↦ let ⟨j, hj⟩ := hsub i; ⟨j, Sum.inl.inj hj⟩
    · exfalso
      have hsym : ∀ j : Fin 3, ∃ i : Fin 3,
          tentacleTri n s hs hn (Sum.inr ⟨t₂, ht₂⟩) j =
            tentacleTri n s hs hn (Sum.inl ⟨t₁, ht₁⟩) i := by
        let f : Fin 3 → Fin 3 := fun i ↦ Classical.choose (hsub i)
        have hf_eq : ∀ i : Fin 3,
            tentacleTri n s hs hn (Sum.inr ⟨t₂, ht₂⟩) (f i) =
              tentacleTri n s hs hn (Sum.inl ⟨t₁, ht₁⟩) i :=
          fun i ↦ Classical.choose_spec (hsub i)
        have hf_inj : Function.Injective f := fun a b h ↦
          htri_inj (Sum.inl ⟨t₁, ht₁⟩) ((hf_eq a).symm.trans ((congrArg _ h).trans (hf_eq b)))
        intro j
        obtain ⟨i, rfl⟩ := Finite.surjective_of_injective hf_inj j
        exact ⟨i, hf_eq i⟩
      refine ht₂ (hlayer0_is_bot t₂ fun j ↦ ?_)
      obtain ⟨i, hi⟩ := hsym j
      by_cases h0 : (antiprismTri (s + 1) hL t₂ j).1.1 = 0
      · exact h0
      · simp only [tentacleTri, tentacleEmbedVert, h0, ↓reduceDIte] at hi
        cases hi
    · exfalso
      refine ht₁ (hlayer0_is_bot t₁ fun i ↦ ?_)
      obtain ⟨j, hj⟩ := hsub i
      by_cases h0 : (antiprismTri (s + 1) hL t₁ i).1.1 = 0
      · exact h0
      · simp only [tentacleTri, tentacleEmbedVert, h0, ↓reduceDIte] at hj
        cases hj
    · congr 1; apply Subtype.ext
      exact D_ap.tri_set_inj fun i ↦ let ⟨j, hj⟩ := hsub i; ⟨j, hemb_inj hj⟩
  -- 5. `vert_surj`:
  have hvert_surj : ∀ v : TentacleVert n s,
      ∃ (t : TentacleTri n s hn) (i : Fin 3), tentacleTri n s hs hn t i = v := by
    rintro (q | ⟨r, j⟩)
    · obtain ⟨t, i, hti⟩ := D_oct.2.2.1 q
      by_cases ht_sp : t = octSpliceTri n hn
      · subst ht_sp
        have h1 : tentacleEmbedVert n s hn (⟨0, by omega⟩, i) = Sum.inl q := by
          dsimp [tentacleEmbedVert, octBaseVert]; exact congrArg Sum.inl hti
        refine ⟨Sum.inr ⟨Sum.inl (⟨0, by omega⟩, i, false), Sum.inl_ne_inr⟩, 0, ?_⟩
        dsimp [tentacleTri, antiprismTri]; exact h1
      · exact ⟨Sum.inl ⟨t, ht_sp⟩, i, congrArg Sum.inl hti⟩
    · obtain ⟨t, i, hti⟩ := D_ap.vert_surj (⟨r.1 + 1, by omega⟩, j)
      change antiprismTri (s + 1) hL t i = (⟨r.1 + 1, by omega⟩, j) at hti
      have ht_ne : t ≠ Sum.inr false := by
        intro hbot; subst hbot
        have hv := congrArg (fun p : AntiprismVert (s + 1) ↦ p.1.1) hti
        fin_cases i <;> { dsimp [antiprismTri] at hv; omega }
      refine ⟨Sum.inr ⟨t, ht_ne⟩, i, ?_⟩
      dsimp [tentacleTri]
      change tentacleEmbedVert n s hn (antiprismTri (s + 1) hL t i) = Sum.inr (r, j)
      rw [hti]; rfl
  -- Helper: two triangles in `AntiprismTri (s + 1)` returned by `D_ap.edge_twin` are distinct:
  have hap_twin_ne : ∀ {u v : AntiprismVert (s + 1)} (huv : u ≠ v)
      (t₀ : AntiprismTri (s + 1)) (i₀ j₀ : Fin 3),
      i₀ ≠ j₀ → antiprismTri (s + 1) hL t₀ i₀ = u → antiprismTri (s + 1) hL t₀ j₀ = v →
      ∃ (t' : AntiprismTri (s + 1)) (i' j' : Fin 3),
        t' ≠ t₀ ∧ antiprismTri (s + 1) hL t' i' = u ∧ antiprismTri (s + 1) hL t' j' = v := by
    intro u v huv t₀ i₀ j₀ hij₀ hu hv
    obtain ⟨t₁, t₂, ⟨i₁, j₁, hu₁, hv₁⟩, ⟨i₂, j₂, hu₂, hv₂⟩, honly⟩ :=
      D_ap.edge_twin huv ⟨t₀, i₀, j₀, hij₀, hu, hv⟩
    have ht12_ne : t₁ ≠ t₂ := by
      intro heq; subst heq
      have hsub : Finset.univ.image (antiprismTri (s + 1) hL t₁) ⊆ {u, v} := by
        intro w hw
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw
        have hmem := honly _ ⟨a, rfl⟩ ⟨a, rfl⟩
        dsimp [D_ap, antiprismSupportData] at hmem
        rcases hmem with h | h <;> simp only [Finset.mem_insert, Finset.mem_singleton, h,
          true_or, or_true]
      have htri1_inj : Function.Injective (antiprismTri (s + 1) hL t₁) := D_ap.tri_inj t₁
      have hc3 : (Finset.univ.image (antiprismTri (s + 1) hL t₁)).card = 3 := by
        rw [Finset.card_image_of_injective Finset.univ htri1_inj,
          Finset.card_univ, Fintype.card_fin]
      have hc2 := (Finset.card_le_card hsub).trans (Finset.card_pair huv).le
      omega
    by_cases ht10 : t₁ = t₀
    · exact ⟨t₂, i₂, j₂, ht10 ▸ ht12_ne.symm, hu₂, hv₂⟩
    · exact ⟨t₁, i₁, j₁, ht10, hu₁, hv₁⟩
  -- 6. `edge_twin_ne`:
  have hedge_twin : ∀ (t : TentacleTri n s hn) (i j : Fin 3), i ≠ j →
      ∃ (t' : TentacleTri n s hn) (i' j' : Fin 3),
        t' ≠ t ∧ tentacleTri n s hs hn t' i' = tentacleTri n s hs hn t i ∧
          tentacleTri n s hs hn t' j' = tentacleTri n s hs hn t j := by
    rintro (⟨t, ht⟩ | ⟨t, ht⟩) i j hij
    · obtain ⟨t_b, ib, jb, htb_ne, hib, hjb⟩ := D_oct.2.2.2 t i j hij
      by_cases htb_sp : t_b = octSpliceTri n hn
      · subst htb_sp
        have hij_b : ib ≠ jb := fun h ↦
          (D_oct.1 t).ne hij (hib.symm.trans ((congrArg _ h).trans hjb))
        set u_ap : AntiprismVert (s + 1) := (⟨0, by omega⟩, ib)
        set v_ap : AntiprismVert (s + 1) := (⟨0, by omega⟩, jb)
        have huv_ap : u_ap ≠ v_ap := fun h ↦ hij_b (congrArg Prod.snd h)
        have hib_ap : antiprismTri (s + 1) hL (Sum.inr false) ib = u_ap := by
          fin_cases ib <;> rfl
        have hjb_ap : antiprismTri (s + 1) hL (Sum.inr false) jb = v_ap := by
          fin_cases jb <;> rfl
        obtain ⟨t_ap, ia, ja, htap_ne, hia, hja⟩ :=
          hap_twin_ne huv_ap (Sum.inr false) ib jb hij_b hib_ap hjb_ap
        refine ⟨Sum.inr ⟨t_ap, htap_ne⟩, ia, ja, by simp, ?_, ?_⟩
        · dsimp [tentacleTri]; rw [hia]; dsimp [tentacleEmbedVert, u_ap, octBaseVert]
          exact congrArg Sum.inl hib
        · dsimp [tentacleTri]; rw [hja]; dsimp [tentacleEmbedVert, v_ap, octBaseVert]
          exact congrArg Sum.inl hjb
      · exact ⟨Sum.inl ⟨t_b, htb_sp⟩, ib, jb,
          fun h ↦ htb_ne (Subtype.ext_iff.mp (Sum.inl.inj h)),
          congrArg Sum.inl hib, congrArg Sum.inl hjb⟩
    · set u_ap := antiprismTri (s + 1) hL t i
      set v_ap := antiprismTri (s + 1) hL t j
      have huv_ap : u_ap ≠ v_ap := (D_ap.tri_inj t).ne hij
      obtain ⟨t_ap, ia, ja, htap_ne, hia, hja⟩ := hap_twin_ne huv_ap t i j hij rfl rfl
      by_cases htap_bot : t_ap = Sum.inr false
      · subst htap_bot
        have hia_0 : u_ap = (⟨0, by omega⟩, ia) := by
          rw [← hia]; fin_cases ia <;> rfl
        have hja_0 : v_ap = (⟨0, by omega⟩, ja) := by
          rw [← hja]; fin_cases ja <;> rfl
        have hij_a : ia ≠ ja := fun h ↦ huv_ap (hia_0.trans (h ▸ hja_0.symm))
        obtain ⟨t_b, ib, jb, htb_ne, hib, hjb⟩ :=
          D_oct.2.2.2 (octSpliceTri n hn) ia ja hij_a
        refine ⟨Sum.inl ⟨t_b, htb_ne⟩, ib, jb, by simp, ?_, ?_⟩
        · dsimp [tentacleTri]; rw [hib]
          change Sum.inl (octBaseVert n hn ia) = tentacleEmbedVert n s hn u_ap
          rw [hia_0]; rfl
        · dsimp [tentacleTri]; rw [hjb]
          change Sum.inl (octBaseVert n hn ja) = tentacleEmbedVert n s hn v_ap
          rw [hja_0]; rfl
      · exact ⟨Sum.inr ⟨t_ap, htap_bot⟩, ia, ja,
          fun h ↦ htap_ne (Subtype.ext_iff.mp (Sum.inr.inj h)),
          congrArg (tentacleEmbedVert n s hn) hia,
          congrArg (tentacleEmbedVert n s hn) hja⟩
  exact ⟨hemb_inj, hpos_emb, htri_inj, htri_set_inj, hvert_surj, hedge_twin⟩

-- tier: T2
theorem tentacle_geometric_props {n s : ℕ} (hs : 2 ≤ s) (hn : 2 ≤ n) :
    Function.Injective (tentaclePos n s hn) ∧
    (0 : Euc 3) ∈ interior (convexHull ℝ (Set.range (tentaclePos n s hn))) ∧
    (∀ (t : TentacleTri n s hn) (i : Fin 3),
      ⟪tentacleNormal n s hn t, tentaclePos n s hn (tentacleTri n s hs hn t i)⟫ = 1) ∧
    (∀ (t : TentacleTri n s hn) (v : TentacleVert n s),
      (∀ i : Fin 3, tentacleTri n s hs hn t i ≠ v) →
      ⟪tentacleNormal n s hn t, tentaclePos n s hn v⟫ < 1) ∧
    (∀ t : TentacleTri n s hn,
      eucCross3
        (tentaclePos n s hn (tentacleTri n s hs hn t 1) -
          tentaclePos n s hn (tentacleTri n s hs hn t 0))
        (tentaclePos n s hn (tentacleTri n s hs hn t 2) -
          tentaclePos n s hn (tentacleTri n s hs hn t 0)) ≠ 0) := by
  have hL : 3 ≤ s + 1 := by omega
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hη_pos : 0 < tentacleEta n := by dsimp [tentacleEta]; positivity
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  obtain ⟨_, _, hdual_norm, hN0_b0, hN0_Lp, hLpd_b0, hLpd_Lp, _, hphi_dual⟩ :=
    tentacle_biorthogonal_props hn
  obtain ⟨hemb_inj, hpos_emb, _, _, _, _⟩ := tentacle_combinatorial_props hs hn
  set D_ap := antiprismSupportData (s + 1) hL
  set N0 := octNormal n (octSpliceTri n hn)
  -- Helper: `tentaclePhi` is globally injective via linear left-inverse:
  let A_lin (X : Euc 3) : Euc 3 :=
    (tentacleEta n * X 2) • tentacleCentroid n hn +
      tentacleLp n hn (WithLp.toLp 2 ![X 0, X 1])
  have hphi_sub : ∀ X Y : Euc 3,
      tentaclePhi n hn X - tentaclePhi n hn Y = A_lin (X - Y) := by
    intro X Y
    dsimp [tentaclePhi, A_lin, tentacleLp]
    ext r; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hAlin_zero : ∀ U : Euc 3, A_lin U = 0 → U = 0 := by
    intro U h0
    have hz : U 2 = 0 := by
      have hin := congrArg (fun q ↦ ⟪N0, q⟫) h0
      dsimp [A_lin] at hin
      rw [inner_zero_right, inner_add_right, inner_smul_right, hN0_b0, hN0_Lp,
        mul_one, add_zero] at hin
      exact (mul_eq_zero.mp hin).resolve_left hη_pos.ne'
    have hx : U 0 = 0 := by
      have hin := congrArg (fun q ↦ ⟪tentacleLpDual n hn (WithLp.toLp 2 ![1, 0]), q⟫) h0
      dsimp [A_lin] at hin
      rw [inner_zero_right, inner_add_right, inner_smul_right, hLpd_b0, hLpd_Lp] at hin
      dsimp at hin; linarith
    have hy : U 1 = 0 := by
      have hin := congrArg (fun q ↦ ⟪tentacleLpDual n hn (WithLp.toLp 2 ![0, 1]), q⟫) h0
      dsimp [A_lin] at hin
      rw [inner_zero_right, inner_add_right, inner_smul_right, hLpd_b0, hLpd_Lp] at hin
      dsimp at hin; linarith
    ext r; fin_cases r <;> simp [hx, hy, hz]
  -- Helper: `r_m ≤ 1 / 4` and `antiprismZ m > -1 / 2` for `1 ≤ m`:
  have hr_le_quarter : ∀ m : ℕ, 1 ≤ m → antiprismR m ≤ 1 / 4 ∧ 0 < antiprismR m := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    refine ⟨?_, by dsimp [antiprismR]; positivity⟩
    dsimp [antiprismR]
    rw [pow_add, pow_one]
    have hk1 : (1 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  -- 1. `pos_inj`:
  have hpos_inj : Function.Injective (tentaclePos n s hn) := by
    rintro (q₁ | ⟨r₁, j₁⟩) (q₂ | ⟨r₂, j₂⟩) heq
    · exact congrArg Sum.inl ((octSub_geometric_props hn).1 heq)
    · exfalso
      have hin1 : ⟪N0, octPos n q₁⟫ ≤ 1 := by
        by_cases hex : ∃ i : Fin 3, octTri n hn (octSpliceTri n hn) i = q₁
        · exact ((octSub_normal_master hn _ q₁).2 hex).le
        · push Not at hex
          exact ((octSub_normal_master hn _ q₁).1 hex).trans (by
            have : 0 < 1 / (64 * (n : ℝ) ^ 4) := by positivity
            linarith)
      have hin2 : 1 < ⟪N0, tentaclePos n s hn (Sum.inr (r₂, j₂))⟫ := by
        dsimp [tentaclePos, tentaclePhi]
        rw [inner_add_right, inner_smul_right, hN0_b0, hN0_Lp, mul_one, add_zero]
        obtain ⟨hr_hi, hr_lo⟩ := hr_le_quarter (r₂.1 + 1) (by omega)
        dsimp [antiprismPos, antiprismZ]
        have hpos_z : 0 < (1 / 2 - antiprismR (r₂.1 + 1) ^ 2) + 1 / 2 := by
          nlinarith only [hr_hi, hr_lo]
        nlinarith only [hη_pos, hpos_z]
      change octPos n q₁ = tentaclePos n s hn (Sum.inr (r₂, j₂)) at heq
      rw [heq] at hin1; linarith only [hin1, hin2]
    · exfalso
      have hin2 : ⟪N0, octPos n q₂⟫ ≤ 1 := by
        by_cases hex : ∃ i : Fin 3, octTri n hn (octSpliceTri n hn) i = q₂
        · exact ((octSub_normal_master hn _ q₂).2 hex).le
        · push Not at hex
          exact ((octSub_normal_master hn _ q₂).1 hex).trans (by
            have : 0 < 1 / (64 * (n : ℝ) ^ 4) := by positivity
            linarith)
      have hin1 : 1 < ⟪N0, tentaclePos n s hn (Sum.inr (r₁, j₁))⟫ := by
        dsimp [tentaclePos, tentaclePhi]
        rw [inner_add_right, inner_smul_right, hN0_b0, hN0_Lp, mul_one, add_zero]
        obtain ⟨hr_hi, hr_lo⟩ := hr_le_quarter (r₁.1 + 1) (by omega)
        dsimp [antiprismPos, antiprismZ]
        have hpos_z : 0 < (1 / 2 - antiprismR (r₁.1 + 1) ^ 2) + 1 / 2 := by
          nlinarith only [hr_hi, hr_lo]
        nlinarith only [hη_pos, hpos_z]
      change tentaclePos n s hn (Sum.inr (r₁, j₁)) = octPos n q₂ at heq
      rw [← heq] at hin2; linarith only [hin1, hin2]
    · dsimp [tentaclePos] at heq
      have hp_eq := sub_eq_zero.mp (hAlin_zero _ ((hphi_sub _ _).symm.trans (sub_eq_zero.mpr heq)))
      have hv_eq := D_ap.pos_inj hp_eq
      have hr_eq : r₁ = r₂ := Fin.ext (by
        have h := congrArg (fun p : AntiprismVert (s + 1) ↦ p.1.1) hv_eq; dsimp at h; omega)
      have hj_eq : j₁ = j₂ := congrArg (Prod.snd : AntiprismVert (s + 1) → Fin 3) hv_eq
      exact congrArg Sum.inr (Prod.ext hr_eq hj_eq)
  -- 2. `0 ∈ interior`:
  have h0_int : (0 : Euc 3) ∈ interior (convexHull ℝ (Set.range (tentaclePos n s hn))) := by
    have hsub : Set.range (octPos n) ⊆ Set.range (tentaclePos n s hn) := by
      rintro _ ⟨q, rfl⟩; exact ⟨Sum.inl q, rfl⟩
    exact interior_mono (convexHull_mono hsub) (octSub_zero_mem_interior hn)
  -- Helper: bounds on `antiprismNormal (s + 1) t` for `t ≠ Sum.inr false`:
  have hhex_le1 : ∀ φ : Fin 6, |(hexVec φ) 0| ≤ 1 ∧ |(hexVec φ) 1| ≤ 1 ∧
      (1 / 3 : ℝ) * |(hexVec φ) 0| + (1 / Real.sqrt 3) * |(hexVec φ) 1| ≤ 2 / 3 := by
    intro φ
    have hs3_le : (3 / 2 : ℝ) ≤ Real.sqrt 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hinv_s3 : 1 / Real.sqrt 3 ≤ 2 / 3 := by
      rw [div_le_div_iff₀ hs3_pos (by norm_num)]; linarith
    fin_cases φ <;> dsimp [hexVec]
    · norm_num
    · refine ⟨by norm_num, ?_, ?_⟩
      · rw [abs_of_pos (by positivity)]; nlinarith [Real.sqrt_le_sqrt (by norm_num : (3 : ℝ) ≤ 4)]
      · rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
        have : (1 / Real.sqrt 3) * (Real.sqrt 3 / 2) = 1 / 2 := by field_simp [hs3_pos.ne']
        linarith
    · refine ⟨by norm_num, ?_, ?_⟩
      · rw [abs_of_pos (by positivity)]; nlinarith [Real.sqrt_le_sqrt (by norm_num : (3 : ℝ) ≤ 4)]
      · rw [abs_of_neg (by norm_num), abs_of_pos (by positivity)]
        have : (1 / Real.sqrt 3) * (Real.sqrt 3 / 2) = 1 / 2 := by field_simp [hs3_pos.ne']
        linarith
    · norm_num
    · refine ⟨by norm_num, ?_, ?_⟩
      · rw [abs_of_neg (by linarith)]; nlinarith [Real.sqrt_le_sqrt (by norm_num : (3 : ℝ) ≤ 4)]
      · rw [abs_of_neg (by norm_num), abs_of_neg (by linarith)]
        have : (1 / Real.sqrt 3) * (Real.sqrt 3 / 2) = 1 / 2 := by field_simp [hs3_pos.ne']
        linarith
    · refine ⟨by norm_num, ?_, ?_⟩
      · rw [abs_of_neg (by linarith)]; nlinarith [Real.sqrt_le_sqrt (by norm_num : (3 : ℝ) ≤ 4)]
      · rw [abs_of_pos (by norm_num), abs_of_neg (by linarith)]
        have : (1 / Real.sqrt 3) * (Real.sqrt 3 / 2) = 1 / 2 := by field_simp [hs3_pos.ne']
        linarith
  have hap_norm_spec : ∀ t : TentacleSubTri s,
      let ν := antiprismNormal (s + 1) t.1
      1 / 2 ≤ ν 2 ∧ |ν 0| + |ν 1| ≤ 8 * ν 2 := by
    rintro ⟨(⟨ℓ, j, b⟩ | b), ht_ne⟩
    · have hr0_pos : 0 < antiprismR ℓ.1 := by dsimp [antiprismR]; positivity
      have hr0_le1 : antiprismR ℓ.1 ≤ 1 := by
        dsimp [antiprismR]; exact pow_le_one₀ (by norm_num) (by norm_num)
      have hr1_eq : antiprismR (ℓ.1 + 1) = (1 / 4 : ℝ) * antiprismR ℓ.1 := by
        dsimp [antiprismR]; rw [pow_succ]; ring
      cases b
      · -- `T_dn(ℓ, j)`:
        dsimp only [antiprismNormal]
        set s_dn := 14 / (15 * antiprismR ℓ.1)
        set D_dn := antiprismR ℓ.1 + s_dn * antiprismZ ℓ.1
        have hs_ge : 14 / 15 ≤ s_dn := by
          dsimp [s_dn]; rw [le_div_iff₀ (by positivity)]; linarith
        have hD_pos : 0 < D_dn := by
          dsimp [D_dn, s_dn, antiprismZ]; field_simp [hr0_pos.ne']; nlinarith
        have hD_le : D_dn ≤ 2 * s_dn := by
          have hz_le : antiprismZ ℓ.1 ≤ 1 / 2 := by
            dsimp [antiprismZ]; linarith [sq_nonneg (antiprismR ℓ.1)]
          have h1 : s_dn * antiprismZ ℓ.1 ≤ s_dn * (1 / 2) :=
            mul_le_mul_of_nonneg_left hz_le (by linarith)
          linarith
        simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, vec3_val_one, vec3_val_two]
        refine ⟨?_, ?_⟩
        · rw [← div_eq_inv_mul, le_div_iff₀ hD_pos]; linarith
        · rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hD_pos)]
          obtain ⟨hh0, hh1, _⟩ := hhex_le1 (antiprismAng ℓ.1 j)
          have hsum2 : D_dn⁻¹ * |(hexVec (antiprismAng ℓ.1 j)) 0| +
              D_dn⁻¹ * |(hexVec (antiprismAng ℓ.1 j)) 1| ≤ 2 * D_dn⁻¹ := by
            nlinarith [inv_pos.mpr hD_pos]
          have h8 : 2 ≤ 8 * s_dn := by linarith
          nlinarith [inv_pos.mpr hD_pos]
      · -- `T_up(ℓ, j)`:
        dsimp only [antiprismNormal]
        set s_up := 4 / (15 * antiprismR ℓ.1)
        set D_up := antiprismR (ℓ.1 + 1) + s_up * antiprismZ (ℓ.1 + 1)
        have hs_ge : 4 / 15 ≤ s_up := by
          dsimp [s_up]; rw [le_div_iff₀ (by positivity)]; linarith
        have hz1_pos : 0 < antiprismZ (ℓ.1 + 1) := by
          dsimp [antiprismZ]; rw [hr1_eq]; nlinarith
        have hz1_le : antiprismZ (ℓ.1 + 1) ≤ 1 / 2 := by
          dsimp [antiprismZ]; linarith [sq_nonneg (antiprismR (ℓ.1 + 1))]
        have hs_pos : 0 < s_up := by linarith
        have hD_pos : 0 < D_up :=
          add_pos (by rw [hr1_eq]; positivity) (mul_pos hs_pos hz1_pos)
        have hD_le : D_up ≤ 2 * s_up := by
          have hr1_le : antiprismR (ℓ.1 + 1) ≤ (15 / 16 : ℝ) * s_up := by
            rw [hr1_eq]
            have hrew : (15 / 16 : ℝ) * s_up = 1 / (4 * antiprismR ℓ.1) := by
              dsimp [s_up]; field_simp [hr0_pos.ne']; ring
            rw [hrew, le_div_iff₀ (by positivity)]
            nlinarith
          have h1 : s_up * antiprismZ (ℓ.1 + 1) ≤ s_up * (1 / 2) :=
            mul_le_mul_of_nonneg_left hz1_le hs_pos.le
          dsimp [D_up]; linarith
        simp only [PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, vec3_val_one, vec3_val_two]
        refine ⟨?_, ?_⟩
        · rw [← div_eq_inv_mul, le_div_iff₀ hD_pos]; linarith
        · rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hD_pos)]
          obtain ⟨hh0, hh1, _⟩ := hhex_le1 (antiprismAng (ℓ.1 + 1) (triNext3 j))
          have hsum2 : D_up⁻¹ * |(hexVec (antiprismAng (ℓ.1 + 1) (triNext3 j))) 0| +
              D_up⁻¹ * |(hexVec (antiprismAng (ℓ.1 + 1) (triNext3 j))) 1| ≤ 2 * D_up⁻¹ := by
            nlinarith [inv_pos.mpr hD_pos]
          have h8 : 2 ≤ 8 * s_up := by linarith
          nlinarith [inv_pos.mpr hD_pos]
    · -- End cap `b = true` (`b = false` excluded by `ht_ne`):
      cases b
      · exact (ht_ne rfl).elim
      · dsimp only [antiprismNormal]
        simp only [Matrix.cons_val_zero, vec3_val_one, vec3_val_two, abs_zero, add_zero]
        obtain ⟨hr_hi, hr_lo⟩ := hr_le_quarter s (by omega)
        have hzs_pos : 0 < antiprismZ ((s + 1) - 1) := by
          change 0 < antiprismZ s; dsimp [antiprismZ]; nlinarith
        have hzs_le : antiprismZ ((s + 1) - 1) ≤ 1 / 2 := by
          change antiprismZ s ≤ 1 / 2; dsimp [antiprismZ]; nlinarith
        have hge2 : 2 ≤ (antiprismZ ((s + 1) - 1))⁻¹ := by
          have h := inv_anti₀ hzs_pos hzs_le; norm_num at h; exact h
        exact ⟨by linarith, by linarith⟩
  -- 3. `inner_on_tri`:
  have hin_on : ∀ (t : TentacleTri n s hn) (i : Fin 3),
      ⟪tentacleNormal n s hn t, tentaclePos n s hn (tentacleTri n s hs hn t i)⟫ = 1 := by
    rintro (⟨t, _⟩ | ⟨t, ht⟩) i
    · exact (octSub_geometric_props hn).2.2.2.1 t i
    · dsimp only [tentacleNormal, tentacleTri]
      rw [hpos_emb]
      obtain ⟨hν2, _⟩ := hap_norm_spec ⟨t, ht⟩
      have hΛ_pos : 0 < 1 + (antiprismNormal (s + 1) t) 2 * ((tentacleEta n)⁻¹ + 1 / 2) := by
        have hpos_inv : 0 < (tentacleEta n)⁻¹ + 1 / 2 := by positivity
        nlinarith only [hν2, hpos_inv]
      have hdiff := hphi_dual (antiprismNormal (s + 1) t)
        (antiprismPos (s + 1) (antiprismTri (s + 1) hL t i)) hΛ_pos
      have hon_ap : ⟪antiprismNormal (s + 1) t,
          antiprismPos (s + 1) (antiprismTri (s + 1) hL t i)⟫ = 1 := D_ap.inner_on_tri t i
      rw [hon_ap, sub_self, mul_zero] at hdiff
      linarith only [hdiff]
  -- 4. `inner_lt_off_tri`:
  have hin_off : ∀ (t : TentacleTri n s hn) (v : TentacleVert n s),
      (∀ i : Fin 3, tentacleTri n s hs hn t i ≠ v) →
      ⟪tentacleNormal n s hn t, tentaclePos n s hn v⟫ < 1 := by
    rintro (⟨t, ht⟩ | ⟨t, ht⟩) (q | ⟨r, j⟩) hoff
    · -- Base triangle vs base vertex:
      have hne_q : ∀ i : Fin 3, octTri n hn t i ≠ q :=
        fun i h ↦ hoff i (congrArg Sum.inl h)
      exact ((octSub_geometric_props hn).2.2.2.2.1 t q hne_q).trans_lt
        (sub_lt_self 1 (by positivity))
    · -- Base triangle `t ≠ octSpliceTri` vs tentacle vertex `(r, j)` (`m = r.1 + 1 ≥ 1`):
      dsimp [tentacleNormal, tentaclePos, tentaclePhi]
      set m := r.1 + 1
      set φ := antiprismAng m j
      obtain ⟨hr_hi, hr_lo⟩ := hr_le_quarter m (by omega)
      obtain ⟨_, _, hcomb_le⟩ := hhex_le1 φ
      set hx0 := (hexVec φ) 0; set hx1 := (hexVec φ) 1
      let α0 : ℝ := 1 / 3 + (2 / 3) * antiprismR m * hx0
      let α1 : ℝ := 1 / 3 - (1 / 3) * antiprismR m * hx0 + (1 / Real.sqrt 3) * antiprismR m * hx1
      let α2 : ℝ := 1 / 3 - (1 / 3) * antiprismR m * hx0 - (1 / Real.sqrt 3) * antiprismR m * hx1
      have hα_sum : α0 + α1 + α2 = 1 := by dsimp [α0, α1, α2]; ring
      have hα0_ge : 1 / 6 ≤ α0 := by
        have h1 : |(2 / 3) * antiprismR m * hx0| ≤ 1 / 6 := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_pos hr_lo]
          nlinarith [(hhex_le1 φ).1]
        dsimp [α0]; linarith only [h1, neg_abs_le ((2 / 3) * antiprismR m * hx0)]
      have hα12_bd : |(1 / 3) * antiprismR m * hx0| +
          |(1 / Real.sqrt 3) * antiprismR m * hx1| ≤ 1 / 6 := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3),
          abs_of_pos (div_pos one_pos hs3_pos), abs_of_pos hr_lo]
        have hfac : (1 / 3) * antiprismR m * |hx0| + (1 / Real.sqrt 3) * antiprismR m * |hx1| =
            antiprismR m * ((1 / 3) * |hx0| + (1 / Real.sqrt 3) * |hx1|) := by ring
        rw [hfac]
        calc antiprismR m * ((1 / 3) * |hx0| + (1 / Real.sqrt 3) * |hx1|)
            ≤ (1 / 4) * (2 / 3) := mul_le_mul hr_hi hcomb_le (by positivity) (by norm_num)
          _ = 1 / 6 := by norm_num
      have hα1_ge : 1 / 6 ≤ α1 := by
        dsimp [α1]
        linarith only [hα12_bd, le_abs_self ((1 / 3) * antiprismR m * hx0),
          neg_abs_le ((1 / Real.sqrt 3) * antiprismR m * hx1)]
      have hα2_ge : 1 / 6 ≤ α2 := by
        dsimp [α2]
        linarith only [hα12_bd, le_abs_self ((1 / 3) * antiprismR m * hx0),
          le_abs_self ((1 / Real.sqrt 3) * antiprismR m * hx1)]
      have hslice_eq : tentacleCentroid n hn +
          tentacleLp n hn (WithLp.toLp 2 ![antiprismR m * hx0, antiprismR m * hx1]) =
          α0 • octPos n (octBaseVert n hn 0) + α1 • octPos n (octBaseVert n hn 1) +
            α2 • octPos n (octBaseVert n hn 2) := by
        dsimp [tentacleCentroid, tentacleLp, α0, α1, α2]
        ext k; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hs3_pos.ne']; ring
      -- Not all 3 splice vertices lie on `t` (`t ≠ octSpliceTri n hn`):
      have hex_off : ∃ j_s : Fin 3, ∀ i : Fin 3, octTri n hn t i ≠ octBaseVert n hn j_s := by
        by_contra hall_in; push Not at hall_in
        exact ht (((octSub_tri_combinatorics hn).2.1 hall_in).symm)
      obtain ⟨j_s, hj_s⟩ := hex_off
      have hin_le1 : ∀ k : Fin 3, ⟪octNormal n t, octPos n (octBaseVert n hn k)⟫ ≤ 1 := by
        intro k
        by_cases hk : ∃ i : Fin 3, octTri n hn t i = octBaseVert n hn k
        · exact ((octSub_normal_master hn t _).2 hk).le
        · push Not at hk
          exact ((octSub_normal_master hn t _).1 hk).trans (by
            have hgp : 0 < 1 / (64 * (n : ℝ) ^ 4) := by positivity
            linarith only [hgp])
      have hin_js : ⟪octNormal n t, octPos n (octBaseVert n hn j_s)⟫ ≤
          1 - 1 / (64 * (n : ℝ) ^ 4) :=
        (octSub_normal_master hn t _).1 hj_s
      have hin_slice : ⟪octNormal n t, tentacleCentroid n hn +
          tentacleLp n hn (WithLp.toLp 2 ![antiprismR m * hx0, antiprismR m * hx1])⟫ ≤
          1 - 1 / (384 * (n : ℝ) ^ 4) := by
        rw [hslice_eq, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
          inner_smul_right]
        have hgap_pos : 0 < 1 / (64 * (n : ℝ) ^ 4) := by positivity
        fin_cases j_s
        · dsimp at hin_js
          have h0 := mul_le_mul_of_nonneg_left hin_js (by linarith only [hα0_ge] : 0 ≤ α0)
          have h1 := mul_le_mul_of_nonneg_left (hin_le1 1) (by linarith only [hα1_ge] : 0 ≤ α1)
          have h2 := mul_le_mul_of_nonneg_left (hin_le1 2) (by linarith only [hα2_ge] : 0 ≤ α2)
          have hsub : 1 / (384 * (n : ℝ) ^ 4) ≤ α0 * (1 / (64 * (n : ℝ) ^ 4)) := by
            have hm := mul_le_mul_of_nonneg_right hα0_ge hgap_pos.le
            have hrw : (1 / 6 : ℝ) * (1 / (64 * (n : ℝ) ^ 4)) =
              1 / (384 * (n : ℝ) ^ 4) := by ring
            linarith only [hm, hrw]
          linarith only [h0, h1, h2, hsub, hα_sum]
        · dsimp at hin_js
          have h0 := mul_le_mul_of_nonneg_left (hin_le1 0) (by linarith only [hα0_ge] : 0 ≤ α0)
          have h1 := mul_le_mul_of_nonneg_left hin_js (by linarith only [hα1_ge] : 0 ≤ α1)
          have h2 := mul_le_mul_of_nonneg_left (hin_le1 2) (by linarith only [hα2_ge] : 0 ≤ α2)
          have hsub : 1 / (384 * (n : ℝ) ^ 4) ≤ α1 * (1 / (64 * (n : ℝ) ^ 4)) := by
            have hm := mul_le_mul_of_nonneg_right hα1_ge hgap_pos.le
            have hrw : (1 / 6 : ℝ) * (1 / (64 * (n : ℝ) ^ 4)) =
              1 / (384 * (n : ℝ) ^ 4) := by ring
            linarith only [hm, hrw]
          linarith only [h0, h1, h2, hsub, hα_sum]
        · dsimp at hin_js
          have h0 := mul_le_mul_of_nonneg_left (hin_le1 0) (by linarith only [hα0_ge] : 0 ≤ α0)
          have h1 := mul_le_mul_of_nonneg_left (hin_le1 1) (by linarith only [hα1_ge] : 0 ≤ α1)
          have h2 := mul_le_mul_of_nonneg_left hin_js (by linarith only [hα2_ge] : 0 ≤ α2)
          have hsub : 1 / (384 * (n : ℝ) ^ 4) ≤ α2 * (1 / (64 * (n : ℝ) ^ 4)) := by
            have hm := mul_le_mul_of_nonneg_right hα2_ge hgap_pos.le
            have hrw : (1 / 6 : ℝ) * (1 / (64 * (n : ℝ) ^ 4)) =
              1 / (384 * (n : ℝ) ^ 4) := by ring
            linarith only [hm, hrw]
          linarith only [h0, h1, h2, hsub, hα_sum]
      have hin_b0 : ⟪octNormal n t, tentacleCentroid n hn⟫ ≤ 1 := by
        dsimp [tentacleCentroid]
        rw [inner_smul_right, inner_add_right, inner_add_right]
        have h0 := hin_le1 0; have h1 := hin_le1 1; have h2 := hin_le1 2
        linarith only [h0, h1, h2]
      have hdecomp : (1 + tentacleEta n * (antiprismZ m + 1 / 2)) • tentacleCentroid n hn +
          tentacleLp n hn (WithLp.toLp 2 ![antiprismR m * hx0, antiprismR m * hx1]) =
          (tentacleCentroid n hn +
            tentacleLp n hn (WithLp.toLp 2 ![antiprismR m * hx0, antiprismR m * hx1])) +
          (tentacleEta n * (antiprismZ m + 1 / 2)) • tentacleCentroid n hn := by
        module
      dsimp only [antiprismPos, Matrix.cons_val_zero, vec3_val_one, vec3_val_two]
      change ⟪octNormal n t,
        (1 + tentacleEta n * (antiprismZ m + 1 / 2)) • tentacleCentroid n hn +
          tentacleLp n hn (WithLp.toLp 2 ![antiprismR m * hx0, antiprismR m * hx1])⟫ < 1
      rw [hdecomp, inner_add_right, inner_smul_right]
      have hz_01 : 0 ≤ antiprismZ m + 1 / 2 ∧ antiprismZ m + 1 / 2 ≤ 1 := by
        dsimp [antiprismZ]; constructor <;> nlinarith only [hr_hi, hr_lo]
      have hη_term : (tentacleEta n * (antiprismZ m + 1 / 2)) *
          ⟪octNormal n t, tentacleCentroid n hn⟫ ≤ tentacleEta n := by
        have h1 := mul_le_mul_of_nonneg_left hin_b0 (mul_nonneg hη_pos.le hz_01.1)
        have h2 := mul_le_mul_of_nonneg_left hz_01.2 hη_pos.le
        linarith only [h1, h2]
      have hη_lt : tentacleEta n < 1 / (384 * (n : ℝ) ^ 4) := by
        dsimp [tentacleEta]
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have hn4_pos : 0 < (n : ℝ) ^ 4 := by positivity
        have hn2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn_ge2]
        have hpow := mul_le_mul_of_nonneg_left hn2_ge1 hn4_pos.le
        have hpow_eq : (n : ℝ) ^ 4 * (n : ℝ) ^ 2 = (n : ℝ) ^ 6 := by ring
        linarith only [hn4_pos, hpow, hpow_eq]
      linarith only [hin_slice, hη_term, hη_lt]
    · -- Tentacle triangle `t` vs base vertex `q`:
      by_cases hq_sp : ∃ j₀ : Fin 3, octBaseVert n hn j₀ = q
      · -- `q = octBaseVert n hn j₀` lies in `Set.range tentacleEmbedVert`:
        obtain ⟨j₀, rfl⟩ := hq_sp
        have hemb0 : tentacleEmbedVert n s hn (⟨0, by omega⟩, j₀) =
            Sum.inl (octBaseVert n hn j₀) := rfl
        rw [← hemb0, hpos_emb]
        obtain ⟨hν2, _⟩ := hap_norm_spec ⟨t, ht⟩
        have hΛ_pos : 0 < 1 + (antiprismNormal (s + 1) t) 2 * ((tentacleEta n)⁻¹ + 1 / 2) := by
          have hpos_inv : 0 < (tentacleEta n)⁻¹ + 1 / 2 := by positivity
          nlinarith only [hν2, hpos_inv]
        have hoff_ap : ∀ i : Fin 3, antiprismTri (s + 1) hL t i ≠ (⟨0, by omega⟩, j₀) :=
          fun i h ↦ hoff i (by dsimp only [tentacleTri]; rw [h]; exact hemb0)
        have hdiff := hphi_dual (antiprismNormal (s + 1) t)
          (antiprismPos (s + 1) (⟨0, by omega⟩, j₀)) hΛ_pos
        have hlt_ap :
            ⟪antiprismNormal (s + 1) t, antiprismPos (s + 1) (⟨0, by omega⟩, j₀)⟫ < 1 :=
          D_ap.inner_lt_off_tri t (⟨0, by omega⟩, j₀) hoff_ap
        have hneg : (1 + (antiprismNormal (s + 1) t) 2 * ((tentacleEta n)⁻¹ + 1 / 2))⁻¹ *
            (⟪antiprismNormal (s + 1) t, antiprismPos (s + 1) (⟨0, by omega⟩, j₀)⟫ - 1) < 0 :=
          mul_neg_of_pos_of_neg (inv_pos.mpr hΛ_pos) (sub_neg.mpr hlt_ap)
        dsimp only [tentacleNormal]; linarith only [hdiff, hneg]
      · -- `q ∉ {u_0, u_1, u_2}`: use `⟪N0, octPos n q⟫ ≤ 1 - 1 / (64 n^4)` and `ν_2 ≥ 1/2`:
        push Not at hq_sp
        have hin_N0 :
            ⟪octNormal n (octSpliceTri n hn), octPos n q⟫ ≤ 1 - 1 / (64 * (n : ℝ) ^ 4) :=
          (octSub_normal_master hn (octSpliceTri n hn) q).1 hq_sp
        have hq_n1 : ‖octPos n q‖ ≤ 1 := ((octSub_rho_and_inj hn).2 q).2.2.2
        let ν := antiprismNormal (s + 1) t
        obtain ⟨hν2, hν01⟩ := hap_norm_spec ⟨t, ht⟩
        let η := tentacleEta n
        let Λ := 1 + ν 2 * (η⁻¹ + 1 / 2)
        have hΛ_pos : 0 < Λ := by
          have hpos_inv : 0 < η⁻¹ + 1 / 2 := by positivity
          dsimp [Λ]; nlinarith only [hν2, hpos_inv]
        -- Bound `‖tentacleLpDual ![ν 0, ν 1]‖ ≤ (|ν 0| + |ν 1|) * (64 * n^2)`:
        have hLpd_norm : ‖tentacleLpDual n hn (WithLp.toLp 2 ![ν 0, ν 1])‖ ≤
            (|ν 0| + |ν 1|) * (64 * (n : ℝ) ^ 2) := by
          dsimp [tentacleLpDual]
          let b_a := tentacleDual n hn 0 -
            (1 / 2 : ℝ) • (tentacleDual n hn 1 + tentacleDual n hn 2)
          let b_b := tentacleDual n hn 1 - tentacleDual n hn 2
          have hba : ‖b_a‖ ≤ 64 * (n : ℝ) ^ 2 := by
            calc ‖b_a‖
                ≤ ‖tentacleDual n hn 0‖ +
                    ‖(1 / 2 : ℝ) • (tentacleDual n hn 1 + tentacleDual n hn 2)‖ :=
                  norm_sub_le _ _
              _ ≤ 32 * (n : ℝ) ^ 2 +
                    (1 / 2) * (‖tentacleDual n hn 1‖ + ‖tentacleDual n hn 2‖) := by
                  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
                  have h0 := hdual_norm 0
                  have h12 := norm_add_le (tentacleDual n hn 1) (tentacleDual n hn 2)
                  linarith only [h0, h12]
              _ ≤ 64 * (n : ℝ) ^ 2 := by
                  have h1 := hdual_norm 1; have h2 := hdual_norm 2
                  linarith only [h1, h2]
          have hbb : (Real.sqrt 3 / 2) * ‖b_b‖ ≤ 64 * (n : ℝ) ^ 2 := by
            have hs3_2 : Real.sqrt 3 / 2 ≤ 1 := by
              have hs3_le : Real.sqrt 3 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
              have hs4 : Real.sqrt 4 = 2 := by norm_num
              linarith only [hs3_le, hs4]
            have h1 : ‖b_b‖ ≤ 64 * (n : ℝ) ^ 2 :=
              (norm_sub_le _ _).trans (by
                have hd1 := hdual_norm 1; have hd2 := hdual_norm 2
                linarith only [hd1, hd2])
            have hnn := norm_nonneg b_b
            nlinarith only [hs3_2, h1, hnn]
          calc ‖(WithLp.toLp 2 ![ν 0, ν 1] : Euc 2) 0 • b_a +
                  ((Real.sqrt 3 / 2) * (WithLp.toLp 2 ![ν 0, ν 1] : Euc 2) 1) • b_b‖
              ≤ |ν 0| * ‖b_a‖ + |ν 1| * ((Real.sqrt 3 / 2) * ‖b_b‖) := by
                refine (norm_add_le _ _).trans ?_
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
                  abs_of_pos (by positivity)]
                dsimp; ring_nf; rfl
            _ ≤ |ν 0| * (64 * (n : ℝ) ^ 2) + |ν 1| * (64 * (n : ℝ) ^ 2) :=
                add_le_add (mul_le_mul_of_nonneg_left hba (abs_nonneg _))
                  (mul_le_mul_of_nonneg_left hbb (abs_nonneg _))
            _ = (|ν 0| + |ν 1|) * (64 * (n : ℝ) ^ 2) := by ring
        have hin_Lpd : ⟪tentacleLpDual n hn (WithLp.toLp 2 ![ν 0, ν 1]), octPos n q⟫ ≤
            512 * (n : ℝ) ^ 2 * ν 2 := by
          have hn2_nn : 0 ≤ 64 * (n : ℝ) ^ 2 := by positivity
          calc ⟪tentacleLpDual n hn (WithLp.toLp 2 ![ν 0, ν 1]), octPos n q⟫
              ≤ ‖tentacleLpDual n hn (WithLp.toLp 2 ![ν 0, ν 1])‖ * ‖octPos n q‖ :=
                real_inner_le_norm _ _
            _ ≤ ((|ν 0| + |ν 1|) * (64 * (n : ℝ) ^ 2)) * 1 :=
                mul_le_mul hLpd_norm hq_n1 (norm_nonneg _) (by positivity)
            _ ≤ (8 * ν 2) * (64 * (n : ℝ) ^ 2) := by nlinarith only [hν01, hn2_nn]
            _ = 512 * (n : ℝ) ^ 2 * ν 2 := by ring
        dsimp only [tentacleNormal, tentaclePos, tentaclePhiDual]
        rw [real_inner_smul_left, inner_add_left, real_inner_smul_left]
        rw [← div_eq_inv_mul, div_lt_one hΛ_pos]
        have hν2_pos : 0 < ν 2 := by linarith only [hν2]
        have h1 : (ν 2 / η) * ⟪octNormal n (octSpliceTri n hn), octPos n q⟫ ≤
            (ν 2 / η) * (1 - 1 / (64 * (n : ℝ) ^ 4)) :=
          mul_le_mul_of_nonneg_left hin_N0 (div_pos hν2_pos hη_pos).le
        have hcmp : 512 * (n : ℝ) ^ 2 * ν 2 < (ν 2 / η) * (1 / (64 * (n : ℝ) ^ 4)) := by
          dsimp [η, tentacleEta]
          have hrew : (ν 2 / (1 / (65536 * (n : ℝ) ^ 6))) * (1 / (64 * (n : ℝ) ^ 4)) =
              1024 * (n : ℝ) ^ 2 * ν 2 := by field_simp [hn_pos.ne']; ring
          have hn2_pos : 0 < (n : ℝ) ^ 2 := by positivity
          rw [hrew]; nlinarith only [hν2_pos, hn2_pos]
        have hΛ_ge : ν 2 / η < Λ := by
          dsimp [Λ]; rw [div_eq_mul_inv]; nlinarith only [hν2_pos]
        linarith only [hin_Lpd, h1, hcmp, hΛ_ge]
    · -- Tentacle triangle `t` vs tentacle vertex `(r, j)`:
      have hemb_r : tentacleEmbedVert n s hn (⟨r.1 + 1, by omega⟩, j) = Sum.inr (r, j) := rfl
      rw [← hemb_r, hpos_emb]
      obtain ⟨hν2, _⟩ := hap_norm_spec ⟨t, ht⟩
      have hΛ_pos : 0 < 1 + (antiprismNormal (s + 1) t) 2 * ((tentacleEta n)⁻¹ + 1 / 2) := by
        have hpos_inv : 0 < (tentacleEta n)⁻¹ + 1 / 2 := by positivity
        nlinarith only [hν2, hpos_inv]
      have hoff_ap : ∀ i : Fin 3, antiprismTri (s + 1) hL t i ≠ (⟨r.1 + 1, by omega⟩, j) :=
        fun i h ↦ hoff i (by dsimp only [tentacleTri]; rw [h]; exact hemb_r)
      have hdiff := hphi_dual (antiprismNormal (s + 1) t)
        (antiprismPos (s + 1) (⟨r.1 + 1, by omega⟩, j)) hΛ_pos
      have hlt_ap :
          ⟪antiprismNormal (s + 1) t, antiprismPos (s + 1) (⟨r.1 + 1, by omega⟩, j)⟫ < 1 :=
        D_ap.inner_lt_off_tri t (⟨r.1 + 1, by omega⟩, j) hoff_ap
      have hneg : (1 + (antiprismNormal (s + 1) t) 2 * ((tentacleEta n)⁻¹ + 1 / 2))⁻¹ *
          (⟪antiprismNormal (s + 1) t, antiprismPos (s + 1) (⟨r.1 + 1, by omega⟩, j)⟫ - 1) < 0 :=
        mul_neg_of_pos_of_neg (inv_pos.mpr hΛ_pos) (sub_neg.mpr hlt_ap)
      dsimp only [tentacleNormal]; linarith only [hdiff, hneg]
  -- 5. `cross_ne_zero`:
  have hAlin_add : ∀ U V : Euc 3, A_lin (U + V) = A_lin U + A_lin V := fun U V ↦ by
    dsimp [A_lin, tentacleLp]
    ext r; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hAlin_smul : ∀ (c : ℝ) (U : Euc 3), A_lin (c • U) = c • A_lin U := fun c U ↦ by
    dsimp [A_lin, tentacleLp]
    ext r; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hcross_ne : ∀ t : TentacleTri n s hn,
      eucCross3
        (tentaclePos n s hn (tentacleTri n s hs hn t 1) -
          tentaclePos n s hn (tentacleTri n s hs hn t 0))
        (tentaclePos n s hn (tentacleTri n s hs hn t 2) -
          tentaclePos n s hn (tentacleTri n s hs hn t 0)) ≠ 0 := by
    rintro (⟨t, _⟩ | ⟨t, _⟩)
    · exact octSub_cross_ne_zero hn t
    · intro hc0
      dsimp only [tentacleTri] at hc0
      rw [hpos_emb, hpos_emb, hpos_emb, hphi_sub, hphi_sub] at hc0
      set U := antiprismPos (s + 1) (antiprismTri (s + 1) hL t 1) -
        antiprismPos (s + 1) (antiprismTri (s + 1) hL t 0)
      set V := antiprismPos (s + 1) (antiprismTri (s + 1) hL t 2) -
        antiprismPos (s + 1) (antiprismTri (s + 1) hL t 0)
      have hU_ne : A_lin U ≠ 0 := fun hU0 ↦ by
        have h0 := sub_eq_zero.mp (hAlin_zero U hU0)
        exact (D_ap.tri_inj t).ne (by decide : (1 : Fin 3) ≠ 0) (D_ap.pos_inj h0)
      have hcol := collinear_of_eucCross3_eq_zero hU_ne hc0
      set c := ⟪A_lin U, A_lin V⟫ / ‖A_lin U‖ ^ 2
      have hlin0 : A_lin (V + (-c) • U) = 0 := by
        rw [hAlin_add, hAlin_smul, hcol, neg_smul, add_neg_cancel]
      have hVU : V = c • U := by
        have h0 := hAlin_zero _ hlin0
        calc V = (V + (-c) • U) + c • U := by module
          _ = c • U := by rw [h0, zero_add]
      have hcUV : eucCross3 U V = 0 := by
        rw [hVU]; ext r; fin_cases r <;> simp [eucCross3] <;> ring
      exact D_ap.cross_ne_zero t hcUV
  exact ⟨hpos_inj, h0_int, hin_on, hin_off, hcross_ne⟩

def tentacleClosedData (n s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ n) :
    ClosedTriData3 (TentacleVert n s) (TentacleTri n s (by omega)) where
  vert_nonempty := ⟨Sum.inl (mkOctVert n (n : ℤ) 0 0 (by simp))⟩
  tri_nonempty := ⟨Sum.inr ⟨Sum.inr true, by simp⟩⟩
  pos := tentaclePos n s (by omega)
  pos_inj := (tentacle_geometric_props hs (by omega)).1
  tri := tentacleTri n s hs (by omega)
  tri_inj := (tentacle_combinatorial_props hs (by omega)).2.2.1
  tri_set_inj := (tentacle_combinatorial_props hs (by omega)).2.2.2.1
  vert_surj := (tentacle_combinatorial_props hs (by omega)).2.2.2.2.1
  normal := tentacleNormal n s (by omega)
  zero_mem_interior := (tentacle_geometric_props hs (by omega)).2.1
  inner_on_tri := (tentacle_geometric_props hs (by omega)).2.2.1
  inner_lt_off_tri := (tentacle_geometric_props hs (by omega)).2.2.2.1
  cross_ne_zero := (tentacle_geometric_props hs (by omega)).2.2.2.2
  edge_twin_ne := (tentacle_combinatorial_props hs (by omega)).2.2.2.2.2

/-- **Antiprism-Tentacle Simplicial $3$-Polytope $H_{n, s}$ (`antiprismTentacle`,
`AlexandrovSpectralPolytopes-V7-2026.tex` Ex 1 Part 3, L1504–1536)**:
planar $3$-connected simplicial $3$-polytope splicing $s$ nested triangular antiprism layers into
one facet of the $n$-subdivided octahedron $H_n$ (`2 ≤ s ≤ n`), with
$|V(H_{n,s})| = 4 n^2 + 2 + 3 s$, $|E(H_{n,s})| = 12 n^2 + 9 s$, and
$\delta_{\max}(H_{n,s}) = 8$. -/
def antiprismTentacle (n s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ n) : ConvexPolytope 3 :=
  (tentacleClosedData n s hs hsn).toSupportTriData3.toPolytope

open scoped Classical in
-- tier: T2
theorem antiprismTentacle_subTri_inc {s : ℕ} (hs : 2 ≤ s) (m : Fin (s + 1)) (j : Fin 3) :
    (Finset.univ.filter (fun t : TentacleSubTri s ↦
      ∃ i : Fin 3, antiprismTri (s + 1) (by omega) t.1 i = (m, j))).card =
      if m.1 = 0 then 3 else if m.1 = s then 4 else 6 := by
  have hL : 3 ≤ s + 1 := by omega
  have hex3 : ∀ P : Fin 3 → Prop, (∃ i : Fin 3, P i) ↔ P 0 ∨ P 1 ∨ P 2 := fun P ↦ by
    constructor
    · rintro ⟨i, hi⟩
      rcases fin3_cases i with rfl | rfl | rfl
      · exact Or.inl hi
      · exact Or.inr (Or.inl hi)
      · exact Or.inr (Or.inr hi)
    · rintro (h | h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
  have hmem_sub : ∀ t : TentacleSubTri s,
      (∃ i : Fin 3, antiprismTri (s + 1) hL t.1 i = (m, j)) ↔
      match t.1 with
      | Sum.inl (ℓ, k, false) =>
          (ℓ.1 = m.1 ∧ k = j) ∨ (ℓ.1 + 1 = m.1 ∧ (k = j ∨ triNext3 k = j))
      | Sum.inl (ℓ, k, true) =>
          (ℓ.1 = m.1 ∧ (k = j ∨ triNext3 k = j)) ∨ (ℓ.1 + 1 = m.1 ∧ triNext3 k = j)
      | Sum.inr false => False
      | Sum.inr true => m.1 = s := by
    rintro ⟨(⟨ℓ, k, b⟩ | b), ht_ne⟩
    · cases b
      · rw [hex3]; dsimp only [antiprismTri, Matrix.cons_val_zero, vec3_val_one, vec3_val_two]
        simp only [Prod.mk.injEq, Fin.ext_iff]
        tauto
      · rw [hex3]; dsimp only [antiprismTri, Matrix.cons_val_zero, vec3_val_one, vec3_val_two]
        simp only [Prod.mk.injEq, Fin.ext_iff]
        tauto
    · cases b
      · exact (ht_ne rfl).elim
      · rw [hex3]; dsimp only [antiprismTri, Matrix.cons_val_zero, vec3_val_one, vec3_val_two]
        simp only [Prod.mk.injEq, Fin.ext_iff]
        have hs1 : (s + 1) - 1 = s := by omega
        rw [hs1]
        fin_cases j <;> dsimp <;> omega
  have hprev_iff : ∀ k : Fin 3, triNext3 k = j ↔ k = triPrev3 j := by
    intro k; fin_cases k <;> fin_cases j <;> decide
  have hj_ne_prev : j ≠ triPrev3 j := by fin_cases j <;> decide
  have hj_val_ne : j.1 ≠ (triPrev3 j).1 := Fin.val_ne_of_ne hj_ne_prev
  by_cases hm0 : m.1 = 0
  · simp only [hm0, ↓reduceIte]
    let t1 : TentacleSubTri s := ⟨Sum.inl (⟨0, by omega⟩, j, false), Sum.inl_ne_inr⟩
    let t2 : TentacleSubTri s := ⟨Sum.inl (⟨0, by omega⟩, j, true), Sum.inl_ne_inr⟩
    let t3 : TentacleSubTri s := ⟨Sum.inl (⟨0, by omega⟩, triPrev3 j, true), Sum.inl_ne_inr⟩
    have heq_s : Finset.univ.filter (fun t : TentacleSubTri s ↦
        ∃ i : Fin 3, antiprismTri (s + 1) hL t.1 i = (m, j)) = {t1, t2, t3} := by
      ext ⟨t_v, ht_v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_sub ⟨t_v, ht_v⟩,
        Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, t1, t2, t3]
      rcases t_v with ⟨ℓ, k, b⟩ | b
      · cases b
        · simp only [hm0, hprev_iff, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff, reduceCtorEq,
            and_false, or_false]
          omega
        · simp only [hm0, hprev_iff, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff, and_true,
            false_or]
          have := ℓ.2
          constructor
          · rintro (⟨h0, hkj | hkp⟩ | ⟨h1, _⟩)
            · exact Or.inl ⟨h0, hkj⟩
            · exact Or.inr ⟨h0, hkp⟩
            · omega
          · rintro (⟨h0, rfl⟩ | ⟨h0, rfl⟩)
            · exact Or.inl ⟨h0, Or.inl rfl⟩
            · exact Or.inl ⟨h0, Or.inr rfl⟩
      · cases b
        · exact (ht_v rfl).elim
        · simp only [hm0, reduceCtorEq, or_self]
          omega
    rw [heq_s, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · intro hm_mem
      have h1 := Subtype.mk.inj (Finset.mem_singleton.mp hm_mem)
      exact hj_ne_prev (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj h1)).2).1
    · intro hm_mem
      rcases Finset.mem_insert.mp hm_mem with h1 | h2
      · exact Bool.false_ne_true (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj (Subtype.mk.inj h1))).2).2
      · exact Bool.false_ne_true (Prod.mk.inj (Prod.mk.inj
          (Sum.inl.inj (Subtype.mk.inj (Finset.mem_singleton.mp h2)))).2).2
  · by_cases hms : m.1 = s
    · simp only [hm0, hms, ↓reduceIte]
      let t1 : TentacleSubTri s := ⟨Sum.inl (⟨s - 1, by omega⟩, j, false), Sum.inl_ne_inr⟩
      let t2 : TentacleSubTri s := ⟨Sum.inl (⟨s - 1, by omega⟩, triPrev3 j, false), Sum.inl_ne_inr⟩
      let t3 : TentacleSubTri s := ⟨Sum.inl (⟨s - 1, by omega⟩, triPrev3 j, true), Sum.inl_ne_inr⟩
      let t4 : TentacleSubTri s := ⟨Sum.inr true, by simp⟩
      have heq_s : Finset.univ.filter (fun t : TentacleSubTri s ↦
          ∃ i : Fin 3, antiprismTri (s + 1) hL t.1 i = (m, j)) = {t1, t2, t3, t4} := by
        ext ⟨t_v, ht_v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_sub ⟨t_v, ht_v⟩,
          Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, t1, t2, t3, t4]
        rcases t_v with ⟨ℓ, k, b⟩ | b
        · have hℓ_lt := ℓ.2
          cases b
          · simp only [hms, hprev_iff, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff, reduceCtorEq,
              and_true, and_false, or_false]
            constructor
            · rintro (⟨h1, _⟩ | ⟨h1, hkj | hkp⟩)
              · omega
              · exact Or.inl ⟨by omega, hkj⟩
              · exact Or.inr ⟨by omega, hkp⟩
            · rintro (⟨h1, rfl⟩ | ⟨h1, rfl⟩)
              · exact Or.inr ⟨by omega, Or.inl rfl⟩
              · exact Or.inr ⟨by omega, Or.inr rfl⟩
          · simp only [hms, hprev_iff, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff, reduceCtorEq,
              and_false, and_true, false_or, or_false]
            constructor
            · rintro (⟨h1, _⟩ | ⟨h1, hkp⟩)
              · omega
              · exact ⟨by omega, hkp⟩
            · rintro ⟨h1, rfl⟩
              exact Or.inr ⟨by omega, rfl⟩
        · cases b
          · exact (ht_v rfl).elim
          · simp only [hms, reduceCtorEq, false_or, true_iff]
      rw [heq_s, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · intro hm_mem
        exact Sum.inl_ne_inr (Subtype.mk.inj (Finset.mem_singleton.mp hm_mem))
      · intro hm_mem
        rcases Finset.mem_insert.mp hm_mem with h1 | h2
        · exact Bool.false_ne_true (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj (Subtype.mk.inj h1))).2).2
        · exact Sum.inl_ne_inr (Subtype.mk.inj (Finset.mem_singleton.mp h2))
      · intro hm_mem
        rcases Finset.mem_insert.mp hm_mem with h1 | hm_mem
        · exact hj_ne_prev (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj (Subtype.mk.inj h1))).2).1
        · rcases Finset.mem_insert.mp hm_mem with h2 | h3
          · exact Bool.false_ne_true
              (Prod.mk.inj (Prod.mk.inj (Sum.inl.inj (Subtype.mk.inj h2))).2).2
          · exact Sum.inl_ne_inr (Subtype.mk.inj (Finset.mem_singleton.mp h3))
    · simp only [hm0, hms, ↓reduceIte]
      have hm_lt : m.1 < s := by have := m.2; omega
      let t1 : TentacleSubTri s := ⟨Sum.inl (⟨m.1, hm_lt⟩, j, false), Sum.inl_ne_inr⟩
      let t2 : TentacleSubTri s := ⟨Sum.inl (⟨m.1, hm_lt⟩, j, true), Sum.inl_ne_inr⟩
      let t3 : TentacleSubTri s := ⟨Sum.inl (⟨m.1, hm_lt⟩, triPrev3 j, true), Sum.inl_ne_inr⟩
      let t4 : TentacleSubTri s := ⟨Sum.inl (⟨m.1 - 1, by omega⟩, j, false), Sum.inl_ne_inr⟩
      let t5 : TentacleSubTri s :=
        ⟨Sum.inl (⟨m.1 - 1, by omega⟩, triPrev3 j, false), Sum.inl_ne_inr⟩
      let t6 : TentacleSubTri s :=
        ⟨Sum.inl (⟨m.1 - 1, by omega⟩, triPrev3 j, true), Sum.inl_ne_inr⟩
      have heq_s : Finset.univ.filter (fun t : TentacleSubTri s ↦
          ∃ i : Fin 3, antiprismTri (s + 1) hL t.1 i = (m, j)) = {t1, t2, t3, t4, t5, t6} := by
        ext ⟨t_v, ht_v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem_sub ⟨t_v, ht_v⟩,
          Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, t1, t2, t3, t4, t5, t6]
        rcases t_v with ⟨ℓ, k, b⟩ | b
        · have hℓ_lt := ℓ.2
          cases b
          · simp only [hprev_iff, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff, reduceCtorEq,
              and_true, and_false, or_false]
            constructor
            · rintro (⟨h1, rfl⟩ | ⟨h1, rfl | rfl⟩)
              · exact Or.inl ⟨h1, rfl⟩
              · exact Or.inr (Or.inl ⟨by omega, rfl⟩)
              · exact Or.inr (Or.inr ⟨by omega, rfl⟩)
            · rintro (⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩)
              · exact Or.inl ⟨h1, rfl⟩
              · exact Or.inr ⟨by omega, Or.inl rfl⟩
              · exact Or.inr ⟨by omega, Or.inr rfl⟩
          · simp only [hprev_iff, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff, reduceCtorEq,
              and_true, and_false, false_or, or_false]
            constructor
            · rintro (⟨h1, rfl | rfl⟩ | ⟨h1, rfl⟩)
              · exact Or.inl ⟨h1, rfl⟩
              · exact Or.inr (Or.inl ⟨h1, rfl⟩)
              · exact Or.inr (Or.inr ⟨by omega, rfl⟩)
            · rintro (⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩)
              · exact Or.inl ⟨h1, Or.inl rfl⟩
              · exact Or.inl ⟨h1, Or.inr rfl⟩
              · exact Or.inr ⟨by omega, rfl⟩
        · cases b
          · exact (ht_v rfl).elim
          · simp only [hms, reduceCtorEq, or_self]
      rw [heq_s]
      repeat rw [Finset.card_insert_of_notMem]
      · rw [Finset.card_singleton]
      all_goals
        dsimp only [t1, t2, t3, t4, t5, t6]
        simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, Sum.inl.injEq,
          Prod.mk.injEq, Fin.ext_iff]
        omega

open scoped Classical in
-- tier: T2
theorem antiprismTentacle_card_and_maxDegree (n s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ n) :
    let hn : 2 ≤ n := by omega
    let H := antiprismTentacle n s hs hsn
    IsSimplicialPolytope H ∧
    Fintype.card H.Vertex = 4 * n ^ 2 + 2 + 3 * s ∧
    Fintype.card H.Facet = 8 * n ^ 2 + 6 * s ∧
    H.oneSkeleton.edgeFinset.card = 12 * n ^ 2 + 9 * s ∧
    H.oneSkeleton.maxDegree = 8 ∧
    ∃ (eV : TentacleVert n s ≃ H.Vertex),
      (∀ v : TentacleVert n s, (eV v).1 = tentaclePos n s hn v) ∧
      (∀ u v : TentacleVert n s, H.oneSkeleton.Adj (eV u) (eV v) ↔
        ∃ (t : TentacleTri n s hn) (i j : Fin 3),
          i ≠ j ∧ tentacleTri n s hs hn t i = u ∧ tentacleTri n s hs hn t j = v) ∧
      (∀ q : OctSubVert n,
        H.oneSkeleton.degree (eV (Sum.inl q)) =
          if (∃ j : Fin 3, octBaseVert n hn j = q) then
            (if q = octBaseVert n hn 0 then 6 else 8)
          else
            (if |octX q| = (n : ℤ) ∨ |octY q| = (n : ℤ) ∨ |octZ q| = (n : ℤ) then 4 else 6)) ∧
      (∀ p : Fin s × Fin 3,
        H.oneSkeleton.degree (eV (Sum.inr p)) = if p.1.1 = s - 1 then 4 else 6) := by
  dsimp only
  unfold antiprismTentacle
  have hn : 2 ≤ n := by omega
  have hL : 3 ≤ s + 1 := by omega
  set H := (tentacleClosedData n s hs hsn).toSupportTriData3.toPolytope
  obtain ⟨_, hcardV, hcardF, hSimp, eV, eF, heV_val, heF_verts, hadj_iff⟩ :=
    (tentacleClosedData n s hs hsn).toSupportTriData3.facets_and_skeleton
  obtain ⟨hoct_V, hoct_inc⟩ := octSub_card_and_incTri hn
  obtain ⟨hemb_inj, _, htri_inj, _, _, _⟩ := tentacle_combinatorial_props hs hn
  -- 1. Vertex, facet, and edge counts:
  have hV_eq : Fintype.card H.Vertex = 4 * n ^ 2 + 2 + 3 * s := by
    rw [hcardV, Fintype.card_sum, hoct_V, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    ring
  have hF_eq : Fintype.card H.Facet = 8 * n ^ 2 + 6 * s := by
    have heul := (simplicial_polytope3_euler H hSimp).2
    have hF_univ : H.facets.card = Fintype.card H.Facet := Finset.card_univ
    rw [hF_univ, hV_eq] at heul; omega
  have hE_eq : H.oneSkeleton.edgeFinset.card = 12 * n ^ 2 + 9 * s := by
    have heul := (simplicial_polytope3_euler H hSimp).1
    rw [hV_eq] at heul; omega
  -- 2. Degree of `eV w` equals incident-triangle count in `TentacleTri n s hn`:
  have hdeg_eq_inc : ∀ w : TentacleVert n s,
      H.oneSkeleton.degree (eV w) =
        (Finset.univ.filter (fun t : TentacleTri n s hn ↦
          ∃ i : Fin 3, tentacleTri n s hs hn t i = w)).card := by
    intro w
    rw [← CanonicalMidsphere3.simplicial_incident_facets_card_eq_degree H hSimp (eV w)]
    symm
    refine Finset.card_bij (fun t _ ↦ eF t) ?_ (fun _ _ _ _ h ↦ eF.injective h) ?_
    · intro t ht
      obtain ⟨i, rfl⟩ := (Finset.mem_filter.mp ht).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change eV ((tentacleClosedData n s hs hsn).toSupportTriData3.tri t i) ∈ (eF t).vertices
      rw [heF_verts t]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · intro F hF
      obtain ⟨_, hwF⟩ := Finset.mem_filter.mp hF
      set t := eF.symm F
      have hFt : eF t = F := eF.apply_symm_apply F
      rw [← hFt, heF_verts t] at hwF
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hwF
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ⟨i, eV.injective hi⟩⟩, hFt⟩
  have hap_inc := fun (m : Fin (s + 1)) (j : Fin 3) ↦ antiprismTentacle_subTri_inc hs m j
  -- 4. Split `TentacleTri = TentacleBaseTri ⊕ TentacleSubTri` for every vertex:
  have hsplit_inc : ∀ w : TentacleVert n s,
      (Finset.univ.filter (fun t : TentacleTri n s hn ↦
        ∃ i : Fin 3, tentacleTri n s hs hn t i = w)).card =
      (Finset.univ.filter (fun t : TentacleBaseTri n hn ↦
        ∃ i : Fin 3, Sum.inl (octTri n hn t.1 i) = w)).card +
      (Finset.univ.filter (fun t : TentacleSubTri s ↦
        ∃ i : Fin 3, tentacleEmbedVert n s hn (antiprismTri (s + 1) hL t.1 i) = w)).card := by
    intro w
    let F_l := Finset.univ.filter (fun t : TentacleBaseTri n hn ↦
      ∃ i : Fin 3, Sum.inl (octTri n hn t.1 i) = w)
    let F_r := Finset.univ.filter (fun t : TentacleSubTri s ↦
      ∃ i : Fin 3, tentacleEmbedVert n s hn (antiprismTri (s + 1) hL t.1 i) = w)
    have hu_eq : Finset.univ.filter (fun t : TentacleTri n s hn ↦
        ∃ i : Fin 3, tentacleTri n s hs hn t i = w) =
        F_l.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ F_r.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (tl | tr)
      · constructor
        · intro h
          exact Finset.mem_union_left _ (Finset.mem_map.mpr
            ⟨tl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩, rfl⟩)
        · intro h
          rcases Finset.mem_union.mp h with hl | hr
          · obtain ⟨tl', htl', heq⟩ := Finset.mem_map.mp hl
            cases heq
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp htl').2⟩
          · obtain ⟨_, _, heq⟩ := Finset.mem_map.mp hr
            cases heq
      · constructor
        · intro h
          exact Finset.mem_union_right _ (Finset.mem_map.mpr
            ⟨tr, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp h).2⟩, rfl⟩)
        · intro h
          rcases Finset.mem_union.mp h with hl | hr
          · obtain ⟨_, _, heq⟩ := Finset.mem_map.mp hl
            cases heq
          · obtain ⟨tr', htr', heq⟩ := Finset.mem_map.mp hr
            cases heq
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp htr').2⟩
    have hdisj : Disjoint (F_l.map ⟨Sum.inl, Sum.inl_injective⟩)
        (F_r.map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx1
      obtain ⟨_, _, h⟩ := Finset.mem_map.mp hx2
      cases h
    rw [hu_eq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  -- Evaluate degree on `Sum.inl q` and `Sum.inr p`:
  have hdeg_oct : ∀ q : OctSubVert n,
      H.oneSkeleton.degree (eV (Sum.inl q)) =
        if (∃ j : Fin 3, octBaseVert n hn j = q) then
          (if q = octBaseVert n hn 0 then 6 else 8)
        else
          (if |octX q| = (n : ℤ) ∨ |octY q| = (n : ℤ) ∨ |octZ q| = (n : ℤ) then 4 else 6) := by
    intro q
    rw [hdeg_eq_inc, hsplit_inc]
    -- Base part: `octSub_card_and_incTri` minus `1` if `q` is on `octSpliceTri`:
    have hbase_card :
        (Finset.univ.filter (fun t : TentacleBaseTri n hn ↦
          ∃ i : Fin 3, Sum.inl (octTri n hn t.1 i) = (Sum.inl q : TentacleVert n s))).card =
        (Finset.univ.filter (fun t : OctSubTri n ↦ ∃ i : Fin 3, octTri n hn t i = q)).card -
          (if ∃ j : Fin 3, octBaseVert n hn j = q then 1 else 0) := by
      set S_all := Finset.univ.filter (fun t : OctSubTri n ↦ ∃ i : Fin 3, octTri n hn t i = q)
      have hbij : (Finset.univ.filter (fun t : TentacleBaseTri n hn ↦
          ∃ i : Fin 3, Sum.inl (octTri n hn t.1 i) = (Sum.inl q : TentacleVert n s))).card =
          (S_all.erase (octSpliceTri n hn)).card := by
        refine Finset.card_bij (fun t _ ↦ t.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
        · intro t ht
          obtain ⟨i, hi⟩ := (Finset.mem_filter.mp ht).2
          exact Finset.mem_erase.mpr ⟨t.2,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, Sum.inl.inj hi⟩⟩⟩
        · intro t ht
          obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp ht
          obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hmem).2
          exact ⟨⟨t, hne⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, congrArg Sum.inl hi⟩⟩, rfl⟩
      rw [hbij]
      by_cases hsp : ∃ j : Fin 3, octBaseVert n hn j = q
      · simp only [hsp, ↓reduceIte]
        exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp⟩)
      · simp only [hsp, ↓reduceIte, Nat.sub_zero]
        have hnot : octSpliceTri n hn ∉ S_all := fun hm ↦ hsp (Finset.mem_filter.mp hm).2
        rw [Finset.erase_eq_of_notMem hnot]
    rw [hbase_card, hoct_inc q]
    by_cases hsp : ∃ j : Fin 3, octBaseVert n hn j = q
    · simp only [hsp, ↓reduceIte]
      obtain ⟨j₀, hj₀⟩ := hsp
      have hemb_j₀ : tentacleEmbedVert n s hn (⟨0, by omega⟩, j₀) = Sum.inl q := by
        dsimp [tentacleEmbedVert]; exact congrArg Sum.inl hj₀
      have hsub_eq : (Finset.univ.filter (fun t : TentacleSubTri s ↦
          ∃ i : Fin 3, tentacleEmbedVert n s hn (antiprismTri (s + 1) hL t.1 i) = Sum.inl q)) =
          Finset.univ.filter (fun t : TentacleSubTri s ↦
            ∃ i : Fin 3, antiprismTri (s + 1) hL t.1 i = (⟨0, by omega⟩, j₀)) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hemb_inj (hi.trans hemb_j₀.symm)⟩,
          fun ⟨i, hi⟩ ↦ ⟨i, (congrArg _ hi).trans hemb_j₀⟩⟩
      rw [hsub_eq, hap_inc ⟨0, by omega⟩ j₀]
      simp only [↓reduceIte]
      subst hj₀
      have h0n : 0 < n := by omega
      rcases fin3_cases j₀ with rfl | rfl | rfl
      · simp only [↓reduceIte]
        have hx : |octX (octBaseVert n hn 0)| = (n : ℤ) := by
          change |octX (mkOctVert n _ _ _ _)| = (n : ℤ)
          rw [(octXYZ_mkOctVert n _ _ _ _).1]
          dsimp [octSpliceTri, octUnsigned, octSgn]
          simp only [h0n, ↓reduceIte, one_mul]
          exact_mod_cast (by omega : n - 1 + 1 = n)
        simp only [hx, true_or, ↓reduceIte]
      · have hne0 : octBaseVert n hn 1 ≠ octBaseVert n hn 0 :=
          ((octSub_tri_combinatorics hn).1 (octSpliceTri n hn)).ne (by decide)
        simp only [hne0, ↓reduceIte]
        have hxyz : octX (octBaseVert n hn 1) = ((n - 1 : ℕ) : ℤ) ∧
            octY (octBaseVert n hn 1) = 1 ∧ octZ (octBaseVert n hn 1) = 0 := by
          refine ⟨((octXYZ_mkOctVert n _ _ _ _).1).trans ?_,
            ((octXYZ_mkOctVert n _ _ _ _).2.1).trans ?_,
            ((octXYZ_mkOctVert n _ _ _ _).2.2).trans ?_⟩ <;> {
            dsimp [octSpliceTri, octUnsigned, octSgn]
            simp only [h0n, ↓reduceIte, one_mul, mul_zero]
          }
        have hnot_ax : ¬ (|octX (octBaseVert n hn 1)| = (n : ℤ) ∨
            |octY (octBaseVert n hn 1)| = (n : ℤ) ∨
            |octZ (octBaseVert n hn 1)| = (n : ℤ)) := by
          rw [hxyz.1, hxyz.2.1, hxyz.2.2, Int.abs_natCast]; norm_num; omega
        simp only [hnot_ax, ↓reduceIte]
      · have hne0 : octBaseVert n hn 2 ≠ octBaseVert n hn 0 :=
          ((octSub_tri_combinatorics hn).1 (octSpliceTri n hn)).ne (by decide)
        simp only [hne0, ↓reduceIte]
        have hxyz : octX (octBaseVert n hn 2) = ((n - 1 : ℕ) : ℤ) ∧
            octY (octBaseVert n hn 2) = 0 ∧ octZ (octBaseVert n hn 2) = 1 := by
          refine ⟨((octXYZ_mkOctVert n _ _ _ _).1).trans ?_,
            ((octXYZ_mkOctVert n _ _ _ _).2.1).trans ?_,
            ((octXYZ_mkOctVert n _ _ _ _).2.2).trans ?_⟩ <;> {
            dsimp [octSpliceTri, octUnsigned, octSgn]
            simp only [h0n, ↓reduceIte, one_mul, mul_zero]
          }
        have hnot_ax : ¬ (|octX (octBaseVert n hn 2)| = (n : ℤ) ∨
            |octY (octBaseVert n hn 2)| = (n : ℤ) ∨
            |octZ (octBaseVert n hn 2)| = (n : ℤ)) := by
          rw [hxyz.1, hxyz.2.1, hxyz.2.2, Int.abs_natCast]; norm_num; omega
        simp only [hnot_ax, ↓reduceIte]
    · simp only [hsp, ↓reduceIte, Nat.sub_zero]
      have hemp : Finset.univ.filter (fun t : TentacleSubTri s ↦
          ∃ i : Fin 3, tentacleEmbedVert n s hn (antiprismTri (s + 1) hL t.1 i) = Sum.inl q) =
          ∅ := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_exists]
        intro i hi
        by_cases h0 : (antiprismTri (s + 1) hL t.1 i).1.1 = 0 <;>
          simp only [tentacleEmbedVert, h0, ↓reduceDIte] at hi
        · exact hsp ⟨_, Sum.inl.inj hi⟩
        · cases hi
      rw [hemp, Finset.card_empty, add_zero]
  have hdeg_tent : ∀ p : Fin s × Fin 3,
      H.oneSkeleton.degree (eV (Sum.inr p)) = if p.1.1 = s - 1 then 4 else 6 := by
    rintro ⟨r, j⟩
    rw [hdeg_eq_inc, hsplit_inc]
    have hemp_b : Finset.univ.filter (fun t : TentacleBaseTri n hn ↦
        ∃ i : Fin 3, Sum.inl (octTri n hn t.1 i) = (Sum.inr (r, j) : TentacleVert n s)) = ∅ := by
      ext t; simp
    have hemb_rj : tentacleEmbedVert n s hn (⟨r.1 + 1, by omega⟩, j) = Sum.inr (r, j) := rfl
    have hsub_eq : (Finset.univ.filter (fun t : TentacleSubTri s ↦
        ∃ i : Fin 3,
          tentacleEmbedVert n s hn (antiprismTri (s + 1) hL t.1 i) = Sum.inr (r, j))) =
        Finset.univ.filter (fun t : TentacleSubTri s ↦
          ∃ i : Fin 3, antiprismTri (s + 1) hL t.1 i = (⟨r.1 + 1, by omega⟩, j)) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hemb_inj (hi.trans hemb_rj.symm)⟩,
        fun ⟨i, hi⟩ ↦ ⟨i, (congrArg _ hi).trans hemb_rj⟩⟩
    rw [hemp_b, Finset.card_empty, zero_add, hsub_eq, hap_inc ⟨r.1 + 1, by omega⟩ j]
    have := r.2
    dsimp; split_ifs <;> omega
  -- 5. `H.oneSkeleton.maxDegree = 8`:
  have hmax_deg : H.oneSkeleton.maxDegree = 8 := by
    apply le_antisymm
    · obtain ⟨v, hv⟩ := H.oneSkeleton.exists_maximal_degree_vertex
      rw [hv, ← eV.apply_symm_apply v]
      rcases eV.symm v with q | p
      · rw [hdeg_oct q]; split_ifs <;> omega
      · rw [hdeg_tent p]; split_ifs <;> omega
    · have hu1_deg : H.oneSkeleton.degree (eV (Sum.inl (octBaseVert n hn 1))) = 8 := by
        rw [hdeg_oct]
        have hex1 : ∃ j : Fin 3, octBaseVert n hn j = octBaseVert n hn 1 := ⟨1, rfl⟩
        have hne0 : octBaseVert n hn 1 ≠ octBaseVert n hn 0 :=
          ((octSub_tri_combinatorics hn).1 (octSpliceTri n hn)).ne (by decide)
        simp only [hex1, hne0, ↓reduceIte]
      rw [← hu1_deg]
      exact H.oneSkeleton.degree_le_maxDegree _
  exact ⟨hSimp, hV_eq, hF_eq, hE_eq, hmax_deg, eV, heV_val, hadj_iff, hdeg_oct, hdeg_tent⟩

end AntiprismTentacles

end RoughRicciPolytopes

end
