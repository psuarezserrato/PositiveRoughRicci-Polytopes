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

public import RoughRicciPolytopes.Spectral.TheoremA
public import RoughRicciPolytopes.BoundaryRoughCD.IcosahedronAndNets
import RoughRicciPolytopes.Midsphere3.SphericalRingLemma

/-!
# Unconditional Bobenko–Springborn Intrinsic Delaunay Existence, DCG Lem. 3 & Prop. 4, and $I_0$

This strictly additive leaf module closes Audit §4.3, Audit §4.5, DCG Lemma 3, and DCG Proposition 4
without modifying any existing V1–V7 module:

1. **Unconditional Bobenko–Springborn Existence (`exists_intrinsicDelaunay3`, Audit §4.3)**:
   Proves unconditionally for every full-dimensional convex $3$-polytope `P : ConvexPolytope 3` that
   `Nonempty (IntrinsicDelaunay3 P)` holds by finite Lawson edge flipping from
   `canonicalPullingTriangulation P (le_refl 3)` using the piecewise-quadratic circumdisk power
   function $q_{\mathcal{T}}$, the strictly decreasing potential
   $\Phi(\mathcal{T}) = \sum_\sigma \frac{\mathcal{H}^2(\sigma)}{12}(\ell_1^2 + \ell_2^2 +
   \ell_3^2)$,
   uniform edge-length bound $L(e) \le 2 L_{\max}(\mathcal{T}_0)$, and finiteness of saddle-free
   vertex-to-vertex geodesic lengths $\le B$ on $\partial P$.
2. **DCG Lemma 3 (`lem_triangle_fem_identities_dcg`)**:
   Exact $d = 3$ Euclidean triangle barycentric moments, mass-lumping identity, Pinkall–Polthier
   cotangent stiffness identity, and altitude-trace cotangent identity.
3. **DCG Proposition 4 (`prop_surface_spectral_transfer_dcg`)**:
   Unconditional $d = 3$ polyhedral surface spectral transfer carrying
   `Nonempty (IntrinsicDelaunay3 P)` unconditionally.
4. **Audit §4.5 (`icosahedronI0_cotan_and_routed_gap`)**:
   Exact spectral gaps $\lambda_1^{\mathrm{cot}}(I_0) = 2$ and
   $\lambda_1(G(I_0), c, m_{\mathrm{bar}}) = 4$ on the regular unit-circumradius icosahedron
   `geodesicIcosahedron 0`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology AffineSubspace
open scoped Classical ENNReal NNReal BigOperators RealInnerProductSpace Function

namespace RoughRicciPolytopes

/-! ### 1. Algebraic `T0` Helpers and Planar Orientation / Lawson-Flip Geometry -/

-- tier: T0
theorem bs_det2_sq_add_dot_sq (u0 u1 v0 v1 : ℝ) :
    (u0 * v1 - u1 * v0) ^ 2 + (u0 * v0 + u1 * v1) ^ 2 =
      (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) := by
  ring

-- tier: T0
theorem bs_det2_angle_add_id (u0 u1 v0 v1 w0 w1 : ℝ) :
    (u0 * w1 - u1 * w0) * (v0 ^ 2 + v1 ^ 2) =
      (u0 * v1 - u1 * v0) * (v0 * w0 + v1 * w1) +
        (u0 * v0 + u1 * v1) * (v0 * w1 - v1 * w0) := by
  ring

-- tier: T0
theorem bs_quad_area_conservation (a0 a1 b0 b1 c0 c1 d0 d1 : ℝ) :
    ((d0 - a0) * (b1 - a1) - (d1 - a1) * (b0 - a0)) +
      ((b0 - c0) * (d1 - c1) - (b1 - c1) * (d0 - c0)) =
    ((c0 - a0) * (b1 - a1) - (c1 - a1) * (b0 - a0)) +
      ((a0 - c0) * (d1 - c1) - (a1 - c1) * (d0 - c0)) := by
  ring

-- tier: T0
theorem bs_lawson_power_identity (a0 a1 b0 b1 c0 c1 d0 d1 : ℝ) :
    ((b0 - c0) * (d1 - c1) - (b1 - c1) * (d0 - c0)) * (a0 ^ 2 + a1 ^ 2) +
      ((d0 - a0) * (b1 - a1) - (d1 - a1) * (b0 - a0)) * (c0 ^ 2 + c1 ^ 2) -
      ((a0 - c0) * (d1 - c1) - (a1 - c1) * (d0 - c0)) * (b0 ^ 2 + b1 ^ 2) -
      ((c0 - a0) * (b1 - a1) - (c1 - a1) * (b0 - a0)) * (d0 ^ 2 + d1 ^ 2) =
    -(((a0 - b0) * (c1 - b1) - (a1 - b1) * (c0 - b0)) *
        ((c0 - d0) * (a0 - d0) + (c1 - d1) * (a1 - d1)) +
      ((a0 - b0) * (c0 - b0) + (a1 - b1) * (c1 - b1)) *
        ((c0 - d0) * (a1 - d1) - (c1 - d1) * (a0 - d0))) := by
  ring

-- tier: T0
theorem bs_lawson_phi_decrease_identity (a0 a1 b0 b1 c0 c1 d0 d1 : ℝ) :
    (((c0 - a0) * (b1 - a1) - (c1 - a1) * (b0 - a0)) / 24) *
        (((a0 - b0) ^ 2 + (a1 - b1) ^ 2) + ((b0 - c0) ^ 2 + (b1 - c1) ^ 2) +
          ((c0 - a0) ^ 2 + (c1 - a1) ^ 2)) +
      (((a0 - c0) * (d1 - c1) - (a1 - c1) * (d0 - c0)) / 24) *
        (((a0 - d0) ^ 2 + (a1 - d1) ^ 2) + ((d0 - c0) ^ 2 + (d1 - c1) ^ 2) +
          ((c0 - a0) ^ 2 + (c1 - a1) ^ 2)) -
      ((((d0 - a0) * (b1 - a1) - (d1 - a1) * (b0 - a0)) / 24) *
        (((a0 - d0) ^ 2 + (a1 - d1) ^ 2) + ((d0 - b0) ^ 2 + (d1 - b1) ^ 2) +
          ((b0 - a0) ^ 2 + (b1 - a1) ^ 2)) +
      (((b0 - c0) * (d1 - c1) - (b1 - c1) * (d0 - c0)) / 24) *
        (((c0 - b0) ^ 2 + (c1 - b1) ^ 2) + ((b0 - d0) ^ 2 + (b1 - d1) ^ 2) +
          ((d0 - c0) ^ 2 + (d1 - c1) ^ 2))) =
    -(1 / 6 : ℝ) *
      (((a0 - b0) * (c1 - b1) - (a1 - b1) * (c0 - b0)) *
          ((c0 - d0) * (a0 - d0) + (c1 - d1) * (a1 - d1)) +
        ((a0 - b0) * (c0 - b0) + (a1 - b1) * (c1 - b1)) *
          ((c0 - d0) * (a1 - d1) - (c1 - d1) * (a0 - d0))) := by
  ring

-- tier: T0
theorem bs_bary_power_identity (w0 w1 w2 a0 a1 b0 b1 c0 c1 : ℝ) (hsum : w0 + w1 + w2 = 1) :
    ((w0 * a0 + w1 * b0 + w2 * c0) ^ 2 + (w0 * a1 + w1 * b1 + w2 * c1) ^ 2) -
      (w0 * (a0 ^ 2 + a1 ^ 2) + w1 * (b0 ^ 2 + b1 ^ 2) + w2 * (c0 ^ 2 + c1 ^ 2)) =
    -(w0 * w1 * ((a0 - b0) ^ 2 + (a1 - b1) ^ 2) +
      w0 * w2 * ((a0 - c0) ^ 2 + (a1 - c1) ^ 2) +
      w1 * w2 * ((b0 - c0) ^ 2 + (b1 - c1) ^ 2)) := by
  have hw2 : w2 = 1 - w0 - w1 := by linarith
  rw [hw2]
  ring

-- tier: T0
theorem bs_bary_pair_sum_le_third {w0 w1 w2 : ℝ} (hsum : w0 + w1 + w2 = 1) :
    w0 * w1 + w0 * w2 + w1 * w2 ≤ 1 / 3 := by
  nlinarith [sq_nonneg (w0 - w1), sq_nonneg (w1 - w2), sq_nonneg (w2 - w0)]

-- tier: T0
theorem bs_ico0_spectral_const (s5 : ℝ) (hs5 : s5 ^ 2 = 5) :
    (12 / (15 * (2 * (5 - s5) / 5))) * (5 - s5) = 2 := by
  have hne : 5 - s5 ≠ 0 := by nlinarith
  field_simp [hne]
  ring

section PlanarGeometry

/-- 2D signed determinant $\det(u, v) = u_0 v_1 - u_1 v_0$ on `Euc 2`. -/
private def det2 (u v : Euc 2) : ℝ := u 0 * v 1 - u 1 * v 0

/-- 90-degree counterclockwise rotation on `Euc 2`. -/
private def rot90 (v : Euc 2) : Euc 2 := WithLp.toLp 2 ![-v 1, v 0]

/-- Cyclic successor `0 ↦ 1 ↦ 2 ↦ 0` on `Fin 3`. -/
private def next3 : Fin 3 → Fin 3
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 0

/-- Cyclic predecessor `0 ↦ 2 ↦ 1 ↦ 0` on `Fin 3`. -/
private def prev3 : Fin 3 → Fin 3
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1

private theorem forall_fin_three {P : Fin 3 → Prop} :
    (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private theorem exists_fin_three {P : Fin 3 → Prop} :
    (∃ i : Fin 3, P i) ↔ P 0 ∨ P 1 ∨ P 2 :=
  ⟨fun ⟨i, hi⟩ ↦ by
      fin_cases i <;> [exact Or.inl hi; exact Or.inr (Or.inl hi); exact Or.inr (Or.inr hi)],
   fun h ↦ by rcases h with h0 | h1 | h2; exact ⟨0, h0⟩; exact ⟨1, h1⟩; exact ⟨2, h2⟩⟩

-- tier: T0
private theorem fin3_trichotomy (k₀ k : Fin 3) :
    k = k₀ ∨ k = next3 k₀ ∨ k = prev3 k₀ := by
  fin_cases k₀ <;> fin_cases k <;> decide

-- tier: T0
private theorem next3_ne_self (k : Fin 3) : next3 k ≠ k := by fin_cases k <;> decide
-- tier: T0
private theorem prev3_ne_self (k : Fin 3) : prev3 k ≠ k := by fin_cases k <;> decide
-- tier: T0
private theorem next3_ne_prev3 (k : Fin 3) : next3 k ≠ prev3 k := by fin_cases k <;> decide
private theorem next3_next3 (k : Fin 3) : next3 (next3 k) = prev3 k := by fin_cases k <;> rfl
private theorem prev3_prev3 (k : Fin 3) : prev3 (prev3 k) = next3 k := by fin_cases k <;> rfl
private theorem next3_prev3 (k : Fin 3) : next3 (prev3 k) = k := by fin_cases k <;> rfl
private theorem prev3_next3 (k : Fin 3) : prev3 (next3 k) = k := by fin_cases k <;> rfl
-- tier: T0
private theorem fin3_cases_or (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> decide

-- tier: T0
private theorem fin3_univ_eq_triple (a b c : Fin 3) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    (Finset.univ : Finset (Fin 3)) = {a, b, c} := by
  revert a b c; decide

private theorem baryCoord_eq_of_affineCombination (σ : EuclideanSimplex 3)
    {w : Fin 3 → ℝ} {x : Euc 2} (hsum : ∑ i : Fin 3, w i = 1)
    (hcomb : ∑ i : Fin 3, w i • σ.vertex i = x) (i : Fin 3) :
    w i = baryCoord σ i x := by
  rw [← hcomb]; exact (baryCoord_combination σ hsum i).symm

-- tier: T1
private theorem sum_baryCoord_side (σ : EuclideanSimplex 3) (k : Fin 3) (x : Euc 2) :
    baryCoord σ (next3 k) x + baryCoord σ (prev3 k) x + baryCoord σ k x = 1 := by
  have hs := sum_baryCoord_eq_one σ x
  rw [Fin.sum_univ_three] at hs
  match k with
  | 0 => dsimp [next3, prev3]; linarith
  | 1 => dsimp [next3, prev3]; linarith
  | 2 => dsimp [next3, prev3]; linarith

private theorem comb_baryCoord_side (σ : EuclideanSimplex 3) (k : Fin 3) (x : Euc 2) :
    x = baryCoord σ (next3 k) x • σ.vertex (next3 k) +
      baryCoord σ (prev3 k) x • σ.vertex (prev3 k) +
      baryCoord σ k x • σ.vertex k := by
  have hs := sum_baryCoord_smul_vertex σ x
  rw [Fin.sum_univ_three] at hs
  match k with
  | 0 =>
    change x = baryCoord σ 1 x • σ.vertex 1 + baryCoord σ 2 x • σ.vertex 2 +
      baryCoord σ 0 x • σ.vertex 0
    conv_lhs => rw [← hs]
    abel
  | 1 =>
    change x = baryCoord σ 2 x • σ.vertex 2 + baryCoord σ 0 x • σ.vertex 0 +
      baryCoord σ 1 x • σ.vertex 1
    conv_lhs => rw [← hs]
    abel
  | 2 =>
    change x = baryCoord σ 0 x • σ.vertex 0 + baryCoord σ 1 x • σ.vertex 1 +
      baryCoord σ 2 x • σ.vertex 2
    conv_lhs => rw [← hs]

private theorem sub_vertex_next3_eq (σ : EuclideanSimplex 3) (k : Fin 3) (x : Euc 2) :
    x - σ.vertex (next3 k) =
      baryCoord σ (prev3 k) x • (σ.vertex (prev3 k) - σ.vertex (next3 k)) +
      baryCoord σ k x • (σ.vertex k - σ.vertex (next3 k)) := by
  have h1 : (1 : ℝ) • σ.vertex (next3 k) =
      (baryCoord σ (next3 k) x + baryCoord σ (prev3 k) x + baryCoord σ k x) •
        σ.vertex (next3 k) := by
    rw [sum_baryCoord_side σ k x]
  conv_lhs => rw [comb_baryCoord_side σ k x]; rhs; rw [← one_smul ℝ (σ.vertex (next3 k)), h1]
  module

private theorem sub_vertex_prev3_eq (σ : EuclideanSimplex 3) (k : Fin 3) (x : Euc 2) :
    x - σ.vertex (prev3 k) =
      baryCoord σ (next3 k) x • (σ.vertex (next3 k) - σ.vertex (prev3 k)) +
      baryCoord σ k x • (σ.vertex k - σ.vertex (prev3 k)) := by
  have h1 : (1 : ℝ) • σ.vertex (prev3 k) =
      (baryCoord σ (next3 k) x + baryCoord σ (prev3 k) x + baryCoord σ k x) •
        σ.vertex (prev3 k) := by
    rw [sum_baryCoord_side σ k x]
  conv_lhs => rw [comb_baryCoord_side σ k x]; rhs; rw [← one_smul ℝ (σ.vertex (prev3 k)), h1]
  module

private theorem norm_sq_euc2 (u : Euc 2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs]

private theorem inner_euc2 (u v : Euc 2) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private theorem det2_sq_add_inner_sq (u v : Euc 2) :
    det2 u v ^ 2 + ⟪u, v⟫ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [det2, inner_euc2, norm_sq_euc2, norm_sq_euc2]
  exact bs_det2_sq_add_dot_sq (u 0) (u 1) (v 0) (v 1)

-- tier: T1
private theorem norm_rot90 (v : Euc 2) : ‖rot90 v‖ = ‖v‖ := by
  have hsq : ‖rot90 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_euc2, norm_sq_euc2]
    simp [rot90]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

-- tier: T1
private theorem inner_self_rot90 (v : Euc 2) : ⟪v, rot90 v⟫ = 0 := by
  rw [inner_euc2]; simp [rot90]; ring

-- tier: T1
private theorem det2_self_rot90 (v : Euc 2) : det2 v (rot90 v) = ‖v‖ ^ 2 := by
  rw [det2, norm_sq_euc2]; simp [rot90]; ring

private theorem euc2_decomp_onb {u : Euc 2} (hu : ‖u‖ = 1) (x : Euc 2) :
    x = ⟪x, u⟫ • u + ⟪x, rot90 u⟫ • rot90 u := by
  have hu2 : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
    rw [← norm_sq_euc2, hu, one_pow]
  ext i
  match i with
  | 0 =>
    simp only [inner_euc2, rot90, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -x.ofLp 0 * hu2
  | 1 =>
    simp only [inner_euc2, rot90, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -x.ofLp 1 * hu2

/-- Orientation-preserving Euclidean isometry of `Euc 2` mapping `a₁ ↦ a₂` and `b₁ ↦ b₂`
whenever `‖b₁ - a₁‖ = ‖b₂ - a₂‖` and `a₁ ≠ b₁`. -/
private def segIso (a₁ b₁ a₂ b₂ x : Euc 2) : Euc 2 :=
  let u₁ : Euc 2 := ‖b₁ - a₁‖⁻¹ • (b₁ - a₁)
  let u₂ : Euc 2 := ‖b₂ - a₂‖⁻¹ • (b₂ - a₂)
  a₂ + ⟪x - a₁, u₁⟫ • u₂ + ⟪x - a₁, rot90 u₁⟫ • rot90 u₂

private theorem segIso_apply_left {a₁ b₁ a₂ b₂ : Euc 2} :
    segIso a₁ b₁ a₂ b₂ a₁ = a₂ := by
  simp [segIso]

private theorem segIso_apply_right {a₁ b₁ a₂ b₂ : Euc 2}
    (hne : a₁ ≠ b₁) (hlen : ‖b₁ - a₁‖ = ‖b₂ - a₂‖) :
    segIso a₁ b₁ a₂ b₂ b₁ = b₂ := by
  have hpos1 : 0 < ‖b₁ - a₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hpos2 : 0 < ‖b₂ - a₂‖ := hlen ▸ hpos1
  dsimp only [segIso]
  have h1 : ⟪b₁ - a₁, ‖b₁ - a₁‖⁻¹ • (b₁ - a₁)⟫ = ‖b₁ - a₁‖ := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hpos1.ne']
  have h2 : ⟪b₁ - a₁, rot90 (‖b₁ - a₁‖⁻¹ • (b₁ - a₁))⟫ = 0 := by
    rw [inner_euc2]; simp [rot90]; ring
  rw [h1, h2, zero_smul, add_zero, hlen, smul_smul, mul_inv_cancel₀ hpos2.ne', one_smul,
    add_sub_cancel]

private theorem segIso_affine {a₁ b₁ a₂ b₂ : Euc 2} (t : ℝ) (x y : Euc 2) :
    segIso a₁ b₁ a₂ b₂ ((1 - t) • x + t • y) =
      (1 - t) • segIso a₁ b₁ a₂ b₂ x + t • segIso a₁ b₁ a₂ b₂ y := by
  dsimp only [segIso]
  have hsub : ((1 - t) • x + t • y) - a₁ = (1 - t) • (x - a₁) + t • (y - a₁) := by module
  rw [hsub, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left]
  module

private theorem segIso_affine_sum (a₁ b₁ a₂ b₂ : Euc 2) (w : Fin 3 → ℝ) (v : Fin 3 → Euc 2)
    (hsum : ∑ i : Fin 3, w i = 1) :
    segIso a₁ b₁ a₂ b₂ (∑ i : Fin 3, w i • v i) = ∑ i : Fin 3, w i • segIso a₁ b₁ a₂ b₂ (v i) := by
  dsimp only [segIso]
  set u₁ : Euc 2 := ‖b₁ - a₁‖⁻¹ • (b₁ - a₁)
  set u₂ : Euc 2 := ‖b₂ - a₂‖⁻¹ • (b₂ - a₂)
  have hsub : (∑ i : Fin 3, w i • v i) - a₁ = ∑ i : Fin 3, w i • (v i - a₁) := by
    conv_lhs => rhs; rw [show a₁ = (∑ i : Fin 3, w i) • a₁ by rw [hsum, one_smul]]
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_sub]
  have hrhs :
      ∑ i : Fin 3, w i • (a₂ + ⟪v i - a₁, u₁⟫ • u₂ + ⟪v i - a₁, rot90 u₁⟫ • rot90 u₂) =
      a₂ + (∑ i : Fin 3, w i * ⟪v i - a₁, u₁⟫) • u₂ +
      (∑ i : Fin 3, w i * ⟪v i - a₁, rot90 u₁⟫) • rot90 u₂ := by
    simp_rw [smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul, hsum, one_smul]
  rw [hsub, sum_inner, sum_inner, hrhs]
  simp_rw [real_inner_smul_left]

private theorem segIso_swap_endpoints {a₁ b₁ a₂ b₂ : Euc 2}
    (hne : a₁ ≠ b₁) (hlen : ‖b₁ - a₁‖ = ‖b₂ - a₂‖) (y : Euc 2) :
    segIso b₁ a₁ b₂ a₂ y = segIso a₁ b₁ a₂ b₂ y := by
  have hp1 : 0 < ‖b₁ - a₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hp2 : 0 < ‖b₂ - a₂‖ := hlen ▸ hp1
  have hrot : ∀ v : Euc 2, rot90 (-v) = -rot90 v := fun v ↦ by
    ext i; fin_cases i <;> simp [rot90]
  dsimp only [segIso]
  rw [show a₁ - b₁ = -(b₁ - a₁) by abel, show a₂ - b₂ = -(b₂ - a₂) by abel,
    norm_neg, norm_neg, smul_neg, smul_neg, hrot, hrot, inner_neg_right, inner_neg_right,
    neg_smul, neg_smul, smul_neg, smul_neg, neg_neg, neg_neg]
  have hba : y - b₁ = (y - a₁) - (b₁ - a₁) := by abel
  have hd1 : ⟪b₁ - a₁, ‖b₁ - a₁‖⁻¹ • (b₁ - a₁)⟫ = ‖b₁ - a₁‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hp1.ne']
  have hd2 : ⟪b₁ - a₁, rot90 (‖b₁ - a₁‖⁻¹ • (b₁ - a₁))⟫ = 0 := by
    rw [inner_euc2]; simp [rot90]; ring
  have hi1 : ⟪y - b₁, ‖b₁ - a₁‖⁻¹ • (b₁ - a₁)⟫ =
      ⟪y - a₁, ‖b₁ - a₁‖⁻¹ • (b₁ - a₁)⟫ - ‖b₁ - a₁‖ := by
    rw [hba, inner_sub_left, hd1]
  have hi2 : ⟪y - b₁, rot90 (‖b₁ - a₁‖⁻¹ • (b₁ - a₁))⟫ =
      ⟪y - a₁, rot90 (‖b₁ - a₁‖⁻¹ • (b₁ - a₁))⟫ := by
    rw [hba, inner_sub_left, hd2, sub_zero]
  have hcan : ‖b₂ - a₂‖ • (‖b₂ - a₂‖⁻¹ • (b₂ - a₂)) = b₂ - a₂ := by
    rw [smul_smul, mul_inv_cancel₀ hp2.ne', one_smul]
  rw [hi1, hi2, sub_smul, hlen, hcan]
  abel

private theorem norm_segIso_sub {a₁ b₁ a₂ b₂ : Euc 2}
    (hne : a₁ ≠ b₁) (hlen : ‖b₁ - a₁‖ = ‖b₂ - a₂‖) (x y : Euc 2) :
    ‖segIso a₁ b₁ a₂ b₂ x - segIso a₁ b₁ a₂ b₂ y‖ = ‖x - y‖ := by
  have hpos1 : 0 < ‖b₁ - a₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hpos2 : 0 < ‖b₂ - a₂‖ := hlen ▸ hpos1
  set u₁ : Euc 2 := ‖b₁ - a₁‖⁻¹ • (b₁ - a₁)
  set u₂ : Euc 2 := ‖b₂ - a₂‖⁻¹ • (b₂ - a₂)
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos1), inv_mul_cancel₀ hpos1.ne']
  have hu₂ : ‖u₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos2), inv_mul_cancel₀ hpos2.ne']
  have hdiff : segIso a₁ b₁ a₂ b₂ x - segIso a₁ b₁ a₂ b₂ y =
      ⟪x - y, u₁⟫ • u₂ + ⟪x - y, rot90 u₁⟫ • rot90 u₂ := by
    change (a₂ + ⟪x - a₁, u₁⟫ • u₂ + ⟪x - a₁, rot90 u₁⟫ • rot90 u₂) -
      (a₂ + ⟪y - a₁, u₁⟫ • u₂ + ⟪y - a₁, rot90 u₁⟫ • rot90 u₂) = _
    have hxy : (x - a₁) - (y - a₁) = x - y := by abel
    have h1 : ⟪x - a₁, u₁⟫ - ⟪y - a₁, u₁⟫ = ⟪x - y, u₁⟫ := by rw [← inner_sub_left, hxy]
    have h2 : ⟪x - a₁, rot90 u₁⟫ - ⟪y - a₁, rot90 u₁⟫ = ⟪x - y, rot90 u₁⟫ := by
      rw [← inner_sub_left, hxy]
    rw [← h1, ← h2]; module
  have horth_sq : ∀ (a b : ℝ) (v : Euc 2), ‖v‖ = 1 → ‖a • v + b • rot90 v‖ ^ 2 = a ^ 2 + b ^ 2 := by
    intro a b v hv
    rw [norm_add_sq_real, norm_smul, norm_smul, hv, norm_rot90, hv, real_inner_smul_left,
      real_inner_smul_right, inner_self_rot90]
    simp only [Real.norm_eq_abs, mul_one, mul_zero, add_zero, sq_abs]
  have hsq : ‖segIso a₁ b₁ a₂ b₂ x - segIso a₁ b₁ a₂ b₂ y‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [hdiff, horth_sq _ _ u₂ hu₂]
    conv_rhs => rw [euc2_decomp_onb hu₁ (x - y)]
    rw [horth_sq _ _ u₁ hu₁]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private theorem segIso_symm_apply {a₁ b₁ a₂ b₂ : Euc 2}
    (hne : a₁ ≠ b₁) (hlen : ‖b₁ - a₁‖ = ‖b₂ - a₂‖) (x : Euc 2) :
    segIso a₂ b₂ a₁ b₁ (segIso a₁ b₁ a₂ b₂ x) = x := by
  have hpos1 : 0 < ‖b₁ - a₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hpos2 : 0 < ‖b₂ - a₂‖ := hlen ▸ hpos1
  set u₁ : Euc 2 := ‖b₁ - a₁‖⁻¹ • (b₁ - a₁)
  set u₂ : Euc 2 := ‖b₂ - a₂‖⁻¹ • (b₂ - a₂)
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos1), inv_mul_cancel₀ hpos1.ne']
  have hu₂ : ‖u₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos2), inv_mul_cancel₀ hpos2.ne']
  have hproj : ∀ (a b : ℝ) (v : Euc 2), ‖v‖ = 1 →
      ⟪a • v + b • rot90 v, v⟫ = a ∧ ⟪a • v + b • rot90 v, rot90 v⟫ = b := by
    intro a b v hv
    have hn : ⟪v, v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
    have hnr : ⟪rot90 v, rot90 v⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_rot90, hv, one_pow]
    have ho : ⟪rot90 v, v⟫ = 0 := by rw [real_inner_comm]; exact inner_self_rot90 v
    constructor
    · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hn, ho]; ring
    · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_self_rot90, hnr]; ring
  change a₁ + ⟪(a₂ + ⟪x - a₁, u₁⟫ • u₂ + ⟪x - a₁, rot90 u₁⟫ • rot90 u₂) - a₂, u₂⟫ • u₁ +
      ⟪(a₂ + ⟪x - a₁, u₁⟫ • u₂ + ⟪x - a₁, rot90 u₁⟫ • rot90 u₂) - a₂, rot90 u₂⟫ • rot90 u₁ = x
  have hsub : (a₂ + ⟪x - a₁, u₁⟫ • u₂ + ⟪x - a₁, rot90 u₁⟫ • rot90 u₂) - a₂ =
      ⟪x - a₁, u₁⟫ • u₂ + ⟪x - a₁, rot90 u₁⟫ • rot90 u₂ := by abel
  obtain ⟨hc1, hc2⟩ := hproj ⟪x - a₁, u₁⟫ ⟪x - a₁, rot90 u₁⟫ u₂ hu₂
  rw [hsub, hc1, hc2, add_assoc, ← euc2_decomp_onb hu₁ (x - a₁), add_sub_cancel]

private theorem segIso_self {a b : Euc 2} (hne : a ≠ b) (x : Euc 2) :
    segIso a b a b x = x := by
  have hpos : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  set u : Euc 2 := ‖b - a‖⁻¹ • (b - a)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  change a + ⟪x - a, u⟫ • u + ⟪x - a, rot90 u⟫ • rot90 u = x
  rw [add_assoc, ← euc2_decomp_onb hu (x - a), add_sub_cancel]

private theorem det2_segIso {a₁ b₁ a₂ b₂ : Euc 2}
    (hne : a₁ ≠ b₁) (hlen : ‖b₁ - a₁‖ = ‖b₂ - a₂‖) (x y z : Euc 2) :
    det2 (segIso a₁ b₁ a₂ b₂ x - segIso a₁ b₁ a₂ b₂ y)
      (segIso a₁ b₁ a₂ b₂ z - segIso a₁ b₁ a₂ b₂ y) = det2 (x - y) (z - y) := by
  have hpos1 : 0 < ‖b₁ - a₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hpos2 : 0 < ‖b₂ - a₂‖ := hlen ▸ hpos1
  set u₁ : Euc 2 := ‖b₁ - a₁‖⁻¹ • (b₁ - a₁)
  set u₂ : Euc 2 := ‖b₂ - a₂‖⁻¹ • (b₂ - a₂)
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos1), inv_mul_cancel₀ hpos1.ne']
  have hu₂ : ‖u₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos2), inv_mul_cancel₀ hpos2.ne']
  have hdiff : ∀ p q : Euc 2, segIso a₁ b₁ a₂ b₂ p - segIso a₁ b₁ a₂ b₂ q =
      ⟪p - q, u₁⟫ • u₂ + ⟪p - q, rot90 u₁⟫ • rot90 u₂ := fun p q ↦ by
    change (a₂ + ⟪p - a₁, u₁⟫ • u₂ + ⟪p - a₁, rot90 u₁⟫ • rot90 u₂) -
      (a₂ + ⟪q - a₁, u₁⟫ • u₂ + ⟪q - a₁, rot90 u₁⟫ • rot90 u₂) = _
    have hpq : (p - a₁) - (q - a₁) = p - q := by abel
    have h1 : ⟪p - a₁, u₁⟫ - ⟪q - a₁, u₁⟫ = ⟪p - q, u₁⟫ := by rw [← inner_sub_left, hpq]
    have h2 : ⟪p - a₁, rot90 u₁⟫ - ⟪q - a₁, rot90 u₁⟫ = ⟪p - q, rot90 u₁⟫ := by
      rw [← inner_sub_left, hpq]
    rw [← h1, ← h2]; module
  rw [hdiff x y, hdiff z y]
  have hu₁_sq : u₁ 0 ^ 2 + u₁ 1 ^ 2 = 1 := by rw [← norm_sq_euc2, hu₁, one_pow]
  have hu₂_sq : u₂ 0 ^ 2 + u₂ 1 ^ 2 = 1 := by rw [← norm_sq_euc2, hu₂, one_pow]
  have hfact : det2 (⟪x - y, u₁⟫ • u₂ + ⟪x - y, rot90 u₁⟫ • rot90 u₂)
      (⟪z - y, u₁⟫ • u₂ + ⟪z - y, rot90 u₁⟫ • rot90 u₂) =
      (u₁ 0 ^ 2 + u₁ 1 ^ 2) * (u₂ 0 ^ 2 + u₂ 1 ^ 2) * det2 (x - y) (z - y) := by
    simp only [det2, inner_euc2, rot90, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hfact, hu₁_sq, hu₂_sq]; ring

private theorem sin_angle_mul_norm_eq_det2 {u v : Euc 2} (hpos : 0 < det2 u v) :
    Real.sin (InnerProductGeometry.angle u v) * (‖u‖ * ‖v‖) = det2 u v := by
  have hsq : (Real.sin (InnerProductGeometry.angle u v) * (‖u‖ * ‖v‖)) ^ 2 = det2 u v ^ 2 := by
    rw [InnerProductGeometry.sin_angle_mul_norm_mul_norm, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,
      Real.sq_sqrt (by nlinarith [det2_sq_add_inner_sq u v, sq_nonneg (det2 u v)])]
    linarith [det2_sq_add_inner_sq u v]
  have hnn : 0 ≤ Real.sin (InnerProductGeometry.angle u v) * (‖u‖ * ‖v‖) :=
    mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg u v)
      (InnerProductGeometry.angle_le_pi u v)) (mul_nonneg (norm_nonneg u) (norm_nonneg v))
  exact (sq_eq_sq₀ hnn hpos.le).mp hsq

/-- Circumdisk power function $q_\sigma(x) = -\sum_{i < j} \beta_i(x)\beta_j(x)\|v_i - v_j\|_2^2$
on a Euclidean triangle `σ : EuclideanSimplex 3`. -/
private def triPower (σ : EuclideanSimplex 3) (x : Euc 2) : ℝ :=
  -(baryCoord σ 0 x * baryCoord σ 1 x * ‖σ.vertex 0 - σ.vertex 1‖ ^ 2 +
    baryCoord σ 0 x * baryCoord σ 2 x * ‖σ.vertex 0 - σ.vertex 2‖ ^ 2 +
    baryCoord σ 1 x * baryCoord σ 2 x * ‖σ.vertex 1 - σ.vertex 2‖ ^ 2)

/-- Potential functional contribution $\frac{\mathcal{H}^2(\sigma)}{12}(\ell_{01}^2 + \ell_{02}^2 +
\ell_{12}^2)$ of a Euclidean triangle `σ : EuclideanSimplex 3`. -/
private def triPhi (σ : EuclideanSimplex 3) : ℝ :=
  (simplexVolume σ / 12) *
    (‖σ.vertex 0 - σ.vertex 1‖ ^ 2 + ‖σ.vertex 0 - σ.vertex 2‖ ^ 2 +
      ‖σ.vertex 1 - σ.vertex 2‖ ^ 2)

private theorem triPower_eq_norm_sq_sub_aff (σ : EuclideanSimplex 3) (x : Euc 2) :
    triPower σ x = ‖x‖ ^ 2 -
      (baryCoord σ 0 x * ‖σ.vertex 0‖ ^ 2 +
        baryCoord σ 1 x * ‖σ.vertex 1‖ ^ 2 +
        baryCoord σ 2 x * ‖σ.vertex 2‖ ^ 2) := by
  have hx : x = baryCoord σ 0 x • σ.vertex 0 + baryCoord σ 1 x • σ.vertex 1 +
      baryCoord σ 2 x • σ.vertex 2 := by
    have h := (sum_baryCoord_smul_vertex σ x).symm
    rw [Fin.sum_univ_three] at h
    exact h
  have hsum : baryCoord σ 0 x + baryCoord σ 1 x + baryCoord σ 2 x = 1 := by
    have h := sum_baryCoord_eq_one σ x
    rw [Fin.sum_univ_three] at h
    exact h
  have hx0 : x 0 = baryCoord σ 0 x * σ.vertex 0 0 + baryCoord σ 1 x * σ.vertex 1 0 +
      baryCoord σ 2 x * σ.vertex 2 0 := by
    have := congrArg (fun v : Euc 2 ↦ v 0) hx; simpa using this
  have hx1 : x 1 = baryCoord σ 0 x * σ.vertex 0 1 + baryCoord σ 1 x * σ.vertex 1 1 +
      baryCoord σ 2 x * σ.vertex 2 1 := by
    have := congrArg (fun v : Euc 2 ↦ v 1) hx; simpa using this
  unfold triPower
  have hid := (bs_bary_power_identity (baryCoord σ 0 x) (baryCoord σ 1 x) (baryCoord σ 2 x)
    (σ.vertex 0 0) (σ.vertex 0 1) (σ.vertex 1 0) (σ.vertex 1 1)
    (σ.vertex 2 0) (σ.vertex 2 1) hsum).symm
  simpa [norm_sq_euc2, hx0, hx1] using hid

private theorem triPower_side (σ : EuclideanSimplex 3) (k : Fin 3) (t : ℝ) :
    triPower σ ((1 - t) • σ.vertex (next3 k) + t • σ.vertex (prev3 k)) =
      -(t * (1 - t) * ‖σ.vertex (prev3 k) - σ.vertex (next3 k)‖ ^ 2) := by
  set x := (1 - t) • σ.vertex (next3 k) + t • σ.vertex (prev3 k)
  let w : Fin 3 → ℝ := fun i ↦ if i = next3 k then 1 - t else if i = prev3 k then t else 0
  have hw1 : ∑ i : Fin 3, w i = 1 := by
    fin_cases k <;> simp [w, next3, prev3, Fin.sum_univ_three]
  have hcomb : ∑ i : Fin 3, w i • σ.vertex i = x := by
    fin_cases k
    · simp [w, x, next3, prev3, Fin.sum_univ_three]
    · simp [w, x, next3, prev3, Fin.sum_univ_three]; abel
    · simp [w, x, next3, prev3, Fin.sum_univ_three]
  have hb : ∀ i : Fin 3, baryCoord σ i x = w i := fun i ↦ by
    rw [← hcomb]; exact baryCoord_combination σ hw1 i
  fin_cases k <;>
    simp only [triPower, next3, prev3, hb, w, Fin.isValue, ↓reduceIte,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
      mul_zero, add_zero, zero_add, zero_mul, norm_sub_rev] <;>
    ring

private theorem neg_triPower_le_maxSimplexEdge_sq (σ : EuclideanSimplex 3)
    {x : Euc 2} (hx : x ∈ σ.carrier) :
    -triPower σ x ≤ maxSimplexEdge σ ^ 2 := by
  have hw0 := (mem_carrier_iff_baryCoord_nonneg σ x).mp hx
  have hsum : baryCoord σ 0 x + baryCoord σ 1 x + baryCoord σ 2 x = 1 := by
    have h := sum_baryCoord_eq_one σ x
    rw [Fin.sum_univ_three] at h; exact h
  have hle : ∀ i j : Fin 3, ‖σ.vertex i - σ.vertex j‖ ^ 2 ≤ maxSimplexEdge σ ^ 2 := fun i j ↦
    pow_le_pow_left₀ (norm_nonneg _) (norm_vertex_sub_le_maxSimplexEdge σ i j) 2
  have hpair := bs_bary_pair_sum_le_third hsum
  unfold triPower
  rw [neg_neg]
  have h01 := mul_le_mul_of_nonneg_left (hle 0 1) (mul_nonneg (hw0 0) (hw0 1))
  have h02 := mul_le_mul_of_nonneg_left (hle 0 2) (mul_nonneg (hw0 0) (hw0 2))
  have h12 := mul_le_mul_of_nonneg_left (hle 1 2) (mul_nonneg (hw0 1) (hw0 2))
  nlinarith [sq_nonneg (maxSimplexEdge σ)]

-- tier: T1
private theorem simplexVolume_eq_half_det2 (σ : EuclideanSimplex 3)
    (hpos : 0 < det2 (σ.vertex 1 - σ.vertex 0) (σ.vertex 2 - σ.vertex 0)) :
    simplexVolume σ = (1 / 2 : ℝ) * det2 (σ.vertex 1 - σ.vertex 0) (σ.vertex 2 - σ.vertex 0) := by
  have hvol := triangle_simplexVolume_eq_half_sin σ
    (by decide : (1 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 0)
  rw [hvol]
  have hsin := sin_angle_mul_norm_eq_det2 hpos
  unfold triangleOppositeAngle
  nlinarith

/-- Build a positively oriented `EuclideanSimplex 3` from 3 planar vertices with `det2 > 0`. -/
private def mkPosSimplex (v0 v1 v2 : Euc 2) (hpos : 0 < det2 (v1 - v0) (v2 - v0)) :
    EuclideanSimplex 3 where
  one_le_dim := by decide
  vertex := ![v0, v1, v2]
  affineIndependent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)]
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hsum : g ⟨1, by decide⟩ • (v1 - v0) + g ⟨2, by decide⟩ • (v2 - v0) = 0 := by
      have h1 : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
          {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
      rw [h1, Finset.sum_pair (by decide)] at hg
      simpa [vsub_eq_sub] using hg
    have h0 := congrArg (fun z : Euc 2 ↦ z 0) hsum
    have h1 := congrArg (fun z : Euc 2 ↦ z 1) hsum
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
      smul_eq_mul] at h0 h1
    have hdet : det2 (v1 - v0) (v2 - v0) ≠ 0 := hpos.ne'
    dsimp only [det2, PiLp.sub_apply] at hdet
    have hg1 : g ⟨1, by decide⟩ = 0 := by
      have hm : g ⟨1, by decide⟩ * ((v1.ofLp 0 - v0.ofLp 0) * (v2.ofLp 1 - v0.ofLp 1) -
          (v1.ofLp 1 - v0.ofLp 1) * (v2.ofLp 0 - v0.ofLp 0)) = 0 := by
        linear_combination (v2.ofLp 1 - v0.ofLp 1) * h0 - (v2.ofLp 0 - v0.ofLp 0) * h1
      exact (mul_eq_zero.mp hm).resolve_right hdet
    have hg2 : g ⟨2, by decide⟩ = 0 := by
      have hm : g ⟨2, by decide⟩ * ((v1.ofLp 0 - v0.ofLp 0) * (v2.ofLp 1 - v0.ofLp 1) -
          (v1.ofLp 1 - v0.ofLp 1) * (v2.ofLp 0 - v0.ofLp 0)) = 0 := by
        linear_combination (v1.ofLp 0 - v0.ofLp 0) * h1 - (v1.ofLp 1 - v0.ofLp 1) * h0
      exact (mul_eq_zero.mp hm).resolve_right hdet
    rcases i with ⟨j, hj⟩
    fin_cases j
    · exact absurd rfl hj
    · exact hg1
    · exact hg2

private theorem baryCoord_mkPosSimplex (u v w : Euc 2) (hp : 0 < det2 (v - u) (w - u)) (x : Euc 2) :
    let σ := mkPosSimplex u v w hp
    baryCoord σ 0 x = det2 (w - v) (x - v) / det2 (v - u) (w - u) ∧
    baryCoord σ 1 x = det2 (u - w) (x - w) / det2 (v - u) (w - u) ∧
    baryCoord σ 2 x = det2 (v - u) (x - u) / det2 (v - u) (w - u) := by
  set σ := mkPosSimplex u v w hp
  have hΔ : (v.ofLp 0 - u.ofLp 0) * (w.ofLp 1 - u.ofLp 1) -
      (v.ofLp 1 - u.ofLp 1) * (w.ofLp 0 - u.ofLp 0) ≠ 0 := by
    simpa [det2] using hp.ne'
  set Δ := det2 (v - u) (w - u)
  set c0 := det2 (w - v) (x - v) / Δ
  set c1 := det2 (u - w) (x - w) / Δ
  set c2 := det2 (v - u) (x - u) / Δ
  have hsum : c0 + c1 + c2 = 1 := by
    simp only [c0, c1, c2, Δ, det2, PiLp.sub_apply]
    field_simp [hΔ]; ring
  have hx_eq : c0 • u + c1 • v + c2 • w = x := by
    ext i
    match i with
    | 0 =>
      simp only [c0, c1, c2, Δ, det2, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hΔ]; ring
    | 1 =>
      simp only [c0, c1, c2, Δ, det2, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hΔ]; ring
  have hcomb : ∑ i : Fin 3, (![c0, c1, c2] i) • σ.vertex i = x := by
    simpa [σ, mkPosSimplex, Fin.sum_univ_three, add_assoc] using hx_eq
  have hsum' : ∑ i : Fin 3, ![c0, c1, c2] i = 1 := by
    simpa [Fin.sum_univ_three, add_assoc] using hsum
  have huniq := baryCoord_eq_of_affineCombination σ hsum' hcomb
  exact ⟨(huniq 0).symm, (huniq 1).symm, (huniq 2).symm⟩

private theorem quad_carrier_eq_four_halfplanes {A B C D : Euc 2}
    (h1 : 0 < det2 (C - A) (B - A)) (h2 : 0 < det2 (A - C) (D - C))
    (hA : 0 < det2 (D - A) (B - A)) (hC : 0 < det2 (B - C) (D - C)) (x : Euc 2) :
    (x ∈ (mkPosSimplex A C B h1).carrier ∪ (mkPosSimplex C A D h2).carrier ↔
      0 ≤ det2 (D - A) (x - A) ∧ 0 ≤ det2 (C - D) (x - D) ∧
      0 ≤ det2 (B - C) (x - C) ∧ 0 ≤ det2 (A - B) (x - B)) ∧
    (x ∈ (mkPosSimplex A D B hA).carrier ∪ (mkPosSimplex C B D hC).carrier ↔
      0 ≤ det2 (D - A) (x - A) ∧ 0 ≤ det2 (C - D) (x - D) ∧
      0 ≤ det2 (B - C) (x - C) ∧ 0 ≤ det2 (A - B) (x - B)) := by
  have hσ1 : x ∈ (mkPosSimplex A C B h1).carrier ↔
      0 ≤ det2 (B - C) (x - C) ∧ 0 ≤ det2 (A - B) (x - B) ∧ 0 ≤ det2 (C - A) (x - A) := by
    rw [mem_carrier_iff_baryCoord_nonneg, forall_fin_three]
    obtain ⟨b0, b1, b2⟩ := baryCoord_mkPosSimplex A C B h1 x
    rw [b0, b1, b2, div_nonneg_iff, div_nonneg_iff, div_nonneg_iff]
    simp only [h1.le, h1.not_ge, and_true, and_false, or_false]
  have hσ2 : x ∈ (mkPosSimplex C A D h2).carrier ↔
      0 ≤ det2 (D - A) (x - A) ∧ 0 ≤ det2 (C - D) (x - D) ∧ 0 ≤ det2 (A - C) (x - C) := by
    rw [mem_carrier_iff_baryCoord_nonneg, forall_fin_three]
    obtain ⟨b0, b1, b2⟩ := baryCoord_mkPosSimplex C A D h2 x
    rw [b0, b1, b2, div_nonneg_iff, div_nonneg_iff, div_nonneg_iff]
    simp only [h2.le, h2.not_ge, and_true, and_false, or_false]
  have hσ1' : x ∈ (mkPosSimplex A D B hA).carrier ↔
      0 ≤ det2 (B - D) (x - D) ∧ 0 ≤ det2 (A - B) (x - B) ∧ 0 ≤ det2 (D - A) (x - A) := by
    rw [mem_carrier_iff_baryCoord_nonneg, forall_fin_three]
    obtain ⟨b0, b1, b2⟩ := baryCoord_mkPosSimplex A D B hA x
    rw [b0, b1, b2, div_nonneg_iff, div_nonneg_iff, div_nonneg_iff]
    simp only [hA.le, hA.not_ge, and_true, and_false, or_false]
  have hσ2' : x ∈ (mkPosSimplex C B D hC).carrier ↔
      0 ≤ det2 (D - B) (x - B) ∧ 0 ≤ det2 (C - D) (x - D) ∧ 0 ≤ det2 (B - C) (x - C) := by
    rw [mem_carrier_iff_baryCoord_nonneg, forall_fin_three]
    obtain ⟨b0, b1, b2⟩ := baryCoord_mkPosSimplex C B D hC x
    rw [b0, b1, b2, div_nonneg_iff, div_nonneg_iff, div_nonneg_iff]
    simp only [hC.le, hC.not_ge, and_true, and_false, or_false]
  have hAC_opp : det2 (A - C) (x - C) = -det2 (C - A) (x - A) := by simp [det2]; ring
  have hBD_opp : det2 (D - B) (x - B) = -det2 (B - D) (x - D) := by simp [det2]; ring
  have htri_id1 : det2 (D - A) (x - A) * det2 (C - A) (B - A) =
      det2 (D - A) (B - A) * det2 (C - A) (x - A) +
        det2 (A - C) (D - C) * det2 (A - B) (x - B) := by simp [det2]; ring
  have htri_id2 : det2 (C - D) (x - D) * det2 (C - A) (B - A) =
      det2 (B - C) (D - C) * det2 (C - A) (x - A) +
        det2 (A - C) (D - C) * det2 (B - C) (x - C) := by simp [det2]; ring
  have htri_id3 : det2 (B - C) (x - C) * det2 (A - C) (D - C) =
      det2 (B - C) (D - C) * det2 (A - C) (x - C) +
        det2 (C - A) (B - A) * det2 (C - D) (x - D) := by simp [det2]; ring
  have htri_id4 : det2 (A - B) (x - B) * det2 (A - C) (D - C) =
      det2 (D - A) (B - A) * det2 (A - C) (x - C) +
        det2 (C - A) (B - A) * det2 (D - A) (x - A) := by simp [det2]; ring
  have htri_id5 : det2 (C - D) (x - D) * det2 (D - A) (B - A) =
      det2 (A - C) (D - C) * det2 (B - D) (x - D) +
        det2 (B - C) (D - C) * det2 (D - A) (x - A) := by simp [det2]; ring
  have htri_id6 : det2 (B - C) (x - C) * det2 (D - A) (B - A) =
      det2 (C - A) (B - A) * det2 (B - D) (x - D) +
        det2 (B - C) (D - C) * det2 (A - B) (x - B) := by simp [det2]; ring
  have htri_id7 : det2 (D - A) (x - A) * det2 (B - C) (D - C) =
      det2 (A - C) (D - C) * det2 (D - B) (x - B) +
        det2 (D - A) (B - A) * det2 (C - D) (x - D) := by simp [det2]; ring
  have htri_id8 : det2 (A - B) (x - B) * det2 (B - C) (D - C) =
      det2 (C - A) (B - A) * det2 (D - B) (x - B) +
        det2 (D - A) (B - A) * det2 (B - C) (x - C) := by simp [det2]; ring
  constructor
  · rw [Set.mem_union, hσ1, hσ2]
    constructor
    · rintro (⟨hbc, hab, hac⟩ | ⟨hda, hcd, hca⟩)
      · exact ⟨by nlinarith [htri_id1, h1, h2, hA], by nlinarith [htri_id2, h1, h2, hC], hbc, hab⟩
      · exact ⟨hda, hcd, by nlinarith [htri_id3, h1, h2, hC], by nlinarith [htri_id4, h1, h2, hA]⟩
    · rintro ⟨hda, hcd, hbc, hab⟩
      rcases le_total 0 (det2 (C - A) (x - A)) with hle | hge
      · exact Or.inl ⟨hbc, hab, hle⟩
      · exact Or.inr ⟨hda, hcd, by linarith⟩
  · rw [Set.mem_union, hσ1', hσ2']
    constructor
    · rintro (⟨hbd, hab, hda⟩ | ⟨hdb, hcd, hbc⟩)
      · exact ⟨hda, by nlinarith [htri_id5, h2, hA, hC], by nlinarith [htri_id6, h1, hA, hC], hab⟩
      · exact ⟨by nlinarith [htri_id7, h2, hA, hC], hcd, hbc, by nlinarith [htri_id8, h1, hA, hC]⟩
    · rintro ⟨hda, hcd, hbc, hab⟩
      rcases le_total 0 (det2 (B - D) (x - D)) with hle | hge
      · exact Or.inl ⟨hle, hab, hda⟩
      · exact Or.inr ⟨by linarith, hcd, hbc⟩

private theorem quad_power_le_and_phi_lt {A B C D : Euc 2}
    (h1 : 0 < det2 (C - A) (B - A)) (h2 : 0 < det2 (A - C) (D - C))
    (hA : 0 < det2 (D - A) (B - A)) (hC : 0 < det2 (B - C) (D - C))
    (hPin_neg : det2 (A - B) (C - B) * ⟪C - D, A - D⟫ +
      ⟪A - B, C - B⟫ * det2 (C - D) (A - D) < 0) :
    let σ1 := mkPosSimplex A C B h1
    let σ2 := mkPosSimplex C A D h2
    let σ1' := mkPosSimplex A D B hA
    let σ2' := mkPosSimplex C B D hC
    σ1.carrier ∪ σ2.carrier = σ1'.carrier ∪ σ2'.carrier ∧
    (∀ x ∈ σ1.carrier ∪ σ2.carrier,
      (if x ∈ σ1.carrier then triPower σ1 x else triPower σ2 x) ≤
      (if x ∈ σ1'.carrier then triPower σ1' x else triPower σ2' x)) ∧
    triPhi σ1' + triPhi σ2' < triPhi σ1 + triPhi σ2 := by
  dsimp only
  set σ1 := mkPosSimplex A C B h1
  set σ2 := mkPosSimplex C A D h2
  set σ1' := mkPosSimplex A D B hA
  set σ2' := mkPosSimplex C B D hC
  set Pin := det2 (A - B) (C - B) * ⟪C - D, A - D⟫ +
    ⟪A - B, C - B⟫ * det2 (C - D) (A - D)
  have hcar_eq : σ1.carrier ∪ σ2.carrier = σ1'.carrier ∪ σ2'.carrier := by
    ext x; rw [(quad_carrier_eq_four_halfplanes h1 h2 hA hC x).1,
      (quad_carrier_eq_four_halfplanes h1 h2 hA hC x).2]
  have hpow_le : ∀ x ∈ σ1.carrier ∪ σ2.carrier,
      (if x ∈ σ1.carrier then triPower σ1 x else triPower σ2 x) ≤
      (if x ∈ σ1'.carrier then triPower σ1' x else triPower σ2' x) := by
    intro x hx
    have hq4 := (quad_carrier_eq_four_halfplanes h1 h2 hA hC x).1.mp hx
    have h1_eq : ∀ (u v w : Euc 2) (hp : 0 < det2 (v - u) (w - u)),
        det2 (v - u) (w - u) * (‖x‖ ^ 2 - triPower (mkPosSimplex u v w hp) x) =
          det2 (w - v) (x - v) * ‖u‖ ^ 2 + det2 (u - w) (x - w) * ‖v‖ ^ 2 +
            det2 (v - u) (x - u) * ‖w‖ ^ 2 := by
      intro u v w hp
      rw [triPower_eq_norm_sq_sub_aff, sub_sub_cancel]
      obtain ⟨b0, b1, b2⟩ := baryCoord_mkPosSimplex u v w hp x
      rw [b0, b1, b2]
      simp only [mkPosSimplex, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      field_simp [hp.ne']
    have hpow_id :
        det2 (B - C) (D - C) * ‖A‖ ^ 2 + det2 (D - A) (B - A) * ‖C‖ ^ 2 -
          det2 (A - C) (D - C) * ‖B‖ ^ 2 - det2 (C - A) (B - A) * ‖D‖ ^ 2 = -Pin := by
      simp only [Pin, det2, inner_euc2, norm_sq_euc2, PiLp.sub_apply]
      exact bs_lawson_power_identity (A 0) (A 1) (B 0) (B 1) (C 0) (C 1) (D 0) (D 1)
    have hdiff_11 :
        det2 (D - A) (B - A) * (det2 (B - C) (x - C) * ‖A‖ ^ 2 + det2 (A - B) (x - B) * ‖C‖ ^ 2 +
            det2 (C - A) (x - A) * ‖B‖ ^ 2) -
        det2 (C - A) (B - A) * (det2 (B - D) (x - D) * ‖A‖ ^ 2 + det2 (A - B) (x - B) * ‖D‖ ^ 2 +
            det2 (D - A) (x - A) * ‖B‖ ^ 2) =
        (-Pin) * det2 (A - B) (x - B) := by
      have h1a : det2 (D - A) (B - A) * det2 (B - C) (x - C) -
          det2 (C - A) (B - A) * det2 (B - D) (x - D) =
          det2 (B - C) (D - C) * det2 (A - B) (x - B) := by simp [det2]; ring
      have h1b : det2 (D - A) (B - A) * det2 (C - A) (x - A) -
          det2 (C - A) (B - A) * det2 (D - A) (x - A) =
          -det2 (A - C) (D - C) * det2 (A - B) (x - B) := by simp [det2]; ring
      linear_combination ‖A‖ ^ 2 * h1a + ‖B‖ ^ 2 * h1b + det2 (A - B) (x - B) * hpow_id
    have hdiff_12 :
        det2 (B - C) (D - C) * (det2 (B - C) (x - C) * ‖A‖ ^ 2 + det2 (A - B) (x - B) * ‖C‖ ^ 2 +
            det2 (C - A) (x - A) * ‖B‖ ^ 2) -
        det2 (C - A) (B - A) * (det2 (D - B) (x - B) * ‖C‖ ^ 2 + det2 (C - D) (x - D) * ‖B‖ ^ 2 +
            det2 (B - C) (x - C) * ‖D‖ ^ 2) =
        (-Pin) * det2 (B - C) (x - C) := by
      have h2a : det2 (B - C) (D - C) * det2 (A - B) (x - B) -
          det2 (C - A) (B - A) * det2 (D - B) (x - B) =
          det2 (D - A) (B - A) * det2 (B - C) (x - C) := by simp [det2]; ring
      have h2b : det2 (B - C) (D - C) * det2 (C - A) (x - A) -
          det2 (C - A) (B - A) * det2 (C - D) (x - D) =
          -det2 (A - C) (D - C) * det2 (B - C) (x - C) := by simp [det2]; ring
      linear_combination ‖C‖ ^ 2 * h2a + ‖B‖ ^ 2 * h2b + det2 (B - C) (x - C) * hpow_id
    have hdiff_21 :
        det2 (D - A) (B - A) * (det2 (D - A) (x - A) * ‖C‖ ^ 2 + det2 (C - D) (x - D) * ‖A‖ ^ 2 +
            det2 (A - C) (x - C) * ‖D‖ ^ 2) -
        det2 (A - C) (D - C) * (det2 (B - D) (x - D) * ‖A‖ ^ 2 + det2 (A - B) (x - B) * ‖D‖ ^ 2 +
            det2 (D - A) (x - A) * ‖B‖ ^ 2) =
        (-Pin) * det2 (D - A) (x - A) := by
      have h3a : det2 (D - A) (B - A) * det2 (C - D) (x - D) -
          det2 (A - C) (D - C) * det2 (B - D) (x - D) =
          det2 (B - C) (D - C) * det2 (D - A) (x - A) := by simp [det2]; ring
      have h3b : det2 (D - A) (B - A) * det2 (A - C) (x - C) -
          det2 (A - C) (D - C) * det2 (A - B) (x - B) =
          -det2 (C - A) (B - A) * det2 (D - A) (x - A) := by simp [det2]; ring
      linear_combination ‖A‖ ^ 2 * h3a + ‖D‖ ^ 2 * h3b + det2 (D - A) (x - A) * hpow_id
    have hdiff_22 :
        det2 (B - C) (D - C) * (det2 (D - A) (x - A) * ‖C‖ ^ 2 + det2 (C - D) (x - D) * ‖A‖ ^ 2 +
            det2 (A - C) (x - C) * ‖D‖ ^ 2) -
        det2 (A - C) (D - C) * (det2 (D - B) (x - B) * ‖C‖ ^ 2 + det2 (C - D) (x - D) * ‖B‖ ^ 2 +
            det2 (B - C) (x - C) * ‖D‖ ^ 2) =
        (-Pin) * det2 (C - D) (x - D) := by
      have h4a : det2 (B - C) (D - C) * det2 (D - A) (x - A) -
          det2 (A - C) (D - C) * det2 (D - B) (x - B) =
          det2 (D - A) (B - A) * det2 (C - D) (x - D) := by simp [det2]; ring
      have h4b : det2 (B - C) (D - C) * det2 (A - C) (x - C) -
          det2 (A - C) (D - C) * det2 (B - C) (x - C) =
          -det2 (C - A) (B - A) * det2 (C - D) (x - D) := by simp [det2]; ring
      linear_combination ‖C‖ ^ 2 * h4a + ‖D‖ ^ 2 * h4b + det2 (C - D) (x - D) * hpow_id
    split_ifs with h1m h1'm h2'm
    · have ha := h1_eq A C B h1
      have hb := h1_eq A D B hA
      have hnn : 0 ≤ (-Pin) * det2 (A - B) (x - B) := mul_nonneg (by linarith) hq4.2.2.2
      have hprod : 0 ≤ det2 (C - A) (B - A) * det2 (D - A) (B - A) *
          (triPower σ1' x - triPower σ1 x) := by
        have heq : det2 (C - A) (B - A) * det2 (D - A) (B - A) *
            (triPower σ1' x - triPower σ1 x) = (-Pin) * det2 (A - B) (x - B) := by
          linear_combination det2 (D - A) (B - A) * ha - det2 (C - A) (B - A) * hb + hdiff_11
        linarith
      linarith [nonneg_of_mul_nonneg_right hprod (mul_pos h1 hA)]
    · have ha := h1_eq A C B h1
      have hb := h1_eq C B D hC
      have hnn : 0 ≤ (-Pin) * det2 (B - C) (x - C) := mul_nonneg (by linarith) hq4.2.2.1
      have hprod : 0 ≤ det2 (C - A) (B - A) * det2 (B - C) (D - C) *
          (triPower σ2' x - triPower σ1 x) := by
        have heq : det2 (C - A) (B - A) * det2 (B - C) (D - C) *
            (triPower σ2' x - triPower σ1 x) = (-Pin) * det2 (B - C) (x - C) := by
          linear_combination det2 (B - C) (D - C) * ha - det2 (C - A) (B - A) * hb + hdiff_12
        linarith
      linarith [nonneg_of_mul_nonneg_right hprod (mul_pos h1 hC)]
    · have ha := h1_eq C A D h2
      have hb := h1_eq A D B hA
      have hnn : 0 ≤ (-Pin) * det2 (D - A) (x - A) := mul_nonneg (by linarith) hq4.1
      have hprod : 0 ≤ det2 (A - C) (D - C) * det2 (D - A) (B - A) *
          (triPower σ1' x - triPower σ2 x) := by
        have heq : det2 (A - C) (D - C) * det2 (D - A) (B - A) *
            (triPower σ1' x - triPower σ2 x) = (-Pin) * det2 (D - A) (x - A) := by
          linear_combination det2 (D - A) (B - A) * ha - det2 (A - C) (D - C) * hb + hdiff_21
        linarith
      linarith [nonneg_of_mul_nonneg_right hprod (mul_pos h2 hA)]
    · have ha := h1_eq C A D h2
      have hb := h1_eq C B D hC
      have hnn : 0 ≤ (-Pin) * det2 (C - D) (x - D) := mul_nonneg (by linarith) hq4.2.1
      have hprod : 0 ≤ det2 (A - C) (D - C) * det2 (B - C) (D - C) *
          (triPower σ2' x - triPower σ2 x) := by
        have heq : det2 (A - C) (D - C) * det2 (B - C) (D - C) *
            (triPower σ2' x - triPower σ2 x) = (-Pin) * det2 (C - D) (x - D) := by
          linear_combination det2 (B - C) (D - C) * ha - det2 (A - C) (D - C) * hb + hdiff_22
        linarith
      linarith [nonneg_of_mul_nonneg_right hprod (mul_pos h2 hC)]
  have hphi_lt : triPhi σ1' + triPhi σ2' < triPhi σ1 + triPhi σ2 := by
    unfold triPhi
    rw [simplexVolume_eq_half_det2 σ1 h1, simplexVolume_eq_half_det2 σ2 h2,
      simplexVolume_eq_half_det2 σ1' hA, simplexVolume_eq_half_det2 σ2' hC]
    have hdiff :
        ((1 / 2 : ℝ) * det2 (C - A) (B - A) / 12) *
            (‖A - C‖ ^ 2 + ‖A - B‖ ^ 2 + ‖C - B‖ ^ 2) +
          ((1 / 2 : ℝ) * det2 (A - C) (D - C) / 12) *
            (‖C - A‖ ^ 2 + ‖C - D‖ ^ 2 + ‖A - D‖ ^ 2) -
        (((1 / 2 : ℝ) * det2 (D - A) (B - A) / 12) *
            (‖A - D‖ ^ 2 + ‖A - B‖ ^ 2 + ‖D - B‖ ^ 2) +
          ((1 / 2 : ℝ) * det2 (B - C) (D - C) / 12) *
            (‖C - B‖ ^ 2 + ‖C - D‖ ^ 2 + ‖B - D‖ ^ 2)) = -(1 / 6 : ℝ) * Pin := by
      simp only [Pin, det2, inner_euc2, norm_sq_euc2, PiLp.sub_apply]
      have hid := bs_lawson_phi_decrease_identity (A 0) (A 1) (B 0) (B 1) (C 0) (C 1) (D 0) (D 1)
      linarith
    simp only [σ1, σ2, σ1', σ2', mkPosSimplex, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    linarith
  exact ⟨hcar_eq, hpow_le, hphi_lt⟩

/-- **Planar Lawson Flip Geometry Theorem**:
given two positively oriented planar triangles `(A, C, B)` and `(C, A, D)` glued along `AC` whose
opposite angles satisfy `∠ABC + ∠ADC > π`:
1. The incircle polynomial `P_in(A, B, C, D) < 0`.
2. Both flipped triangles `(A, D, B)` and `(C, B, D)` are strictly positively oriented
   (`0 < Δ_A`, `0 < Δ_C`).
3. The closed quad `carrier(ABC) ∪ carrier(CDA)` equals `carrier(ADB) ∪ carrier(CBD)`.
4. Every point `x` in the quad satisfies `q_old(x) ≤ q_new(x)` (strict on the open diagonal `(A,
C)`).
5. The potential strictly decreases: `triPhi (ADB) + triPhi (CBD) < triPhi (ABC) + triPhi (CDA)`. -/
private theorem planar_lawson_flip_props {A B C D : Euc 2}
    (h1 : 0 < det2 (C - A) (B - A))
    (h2 : 0 < det2 (A - C) (D - C))
    (hgt : Real.pi < InnerProductGeometry.angle (A - B) (C - B) +
      InnerProductGeometry.angle (A - D) (C - D)) :
    let dA := det2 (D - A) (B - A)
    let dC := det2 (B - C) (D - C)
    0 < dA ∧ 0 < dC ∧
      (∀ (hA : 0 < dA) (hC : 0 < dC),
        let σ1 := mkPosSimplex A C B h1
        let σ2 := mkPosSimplex C A D h2
        let σ1' := mkPosSimplex A D B hA
        let σ2' := mkPosSimplex C B D hC
        σ1.carrier ∪ σ2.carrier = σ1'.carrier ∪ σ2'.carrier ∧
        (∀ x ∈ σ1.carrier ∪ σ2.carrier,
          (if x ∈ σ1.carrier then triPower σ1 x else triPower σ2 x) ≤
          (if x ∈ σ1'.carrier then triPower σ1' x else triPower σ2' x)) ∧
        triPhi σ1' + triPhi σ2' < triPhi σ1 + triPhi σ2) := by
  -- 1. Prove `P_in < 0` from `∠B + ∠D > π`.
  have h1' : 0 < det2 (A - B) (C - B) := by
    have : det2 (A - B) (C - B) = det2 (C - A) (B - A) := by
      simp [det2]; ring
    linarith
  have h2' : 0 < det2 (C - D) (A - D) := by
    have : det2 (C - D) (A - D) = det2 (A - C) (D - C) := by
      simp [det2]; ring
    linarith
  have hAB : 0 < ‖A - B‖ := norm_pos_iff.mpr fun h ↦ by
    rw [h] at h1'; simp [det2] at h1'
  have hCB : 0 < ‖C - B‖ := norm_pos_iff.mpr fun h ↦ by
    rw [h] at h1'; simp [det2] at h1'
  have hAD : 0 < ‖A - D‖ := norm_pos_iff.mpr fun h ↦ by
    rw [h] at h2'; simp [det2] at h2'
  have hCD : 0 < ‖C - D‖ := norm_pos_iff.mpr fun h ↦ by
    rw [h] at h2'; simp [det2] at h2'
  set α := InnerProductGeometry.angle (A - B) (C - B)
  set β := InnerProductGeometry.angle (A - D) (C - D)
  have hβ_comm : β = InnerProductGeometry.angle (C - D) (A - D) :=
    InnerProductGeometry.angle_comm _ _
  have hα_lt : α < Real.pi := by
    have hsin : 0 < Real.sin α := by
      have := sin_angle_mul_norm_eq_det2 h1'
      nlinarith [mul_pos hAB hCB]
    exact lt_of_le_of_ne (InnerProductGeometry.angle_le_pi _ _) fun heq ↦ by
      rw [heq, Real.sin_pi] at hsin; exact lt_irrefl 0 hsin
  have hβ_lt : β < Real.pi := by
    have hsin : 0 < Real.sin β := by
      rw [hβ_comm]
      have := sin_angle_mul_norm_eq_det2 h2'
      nlinarith [mul_pos hCD hAD]
    exact lt_of_le_of_ne (InnerProductGeometry.angle_le_pi _ _) fun heq ↦ by
      rw [heq, Real.sin_pi] at hsin; exact lt_irrefl 0 hsin
  have hsin_neg : Real.sin (α + β) < 0 := by
    have h1_lt : 0 < α + β - Real.pi := by linarith
    have h2_lt : α + β - Real.pi < Real.pi := by linarith
    have hs := Real.sin_pos_of_pos_of_lt_pi h1_lt h2_lt
    rw [Real.sin_sub_pi] at hs
    linarith
  set Pin := det2 (A - B) (C - B) * ⟪C - D, A - D⟫ +
    ⟪A - B, C - B⟫ * det2 (C - D) (A - D)
  have hPin_neg : Pin < 0 := by
    have hsinα := sin_angle_mul_norm_eq_det2 h1'
    have hsinβ := sin_angle_mul_norm_eq_det2 h2'
    rw [← hβ_comm] at hsinβ
    have hcosα := InnerProductGeometry.cos_angle_mul_norm_mul_norm (A - B) (C - B)
    have hcosβ := InnerProductGeometry.cos_angle_mul_norm_mul_norm (C - D) (A - D)
    rw [← hβ_comm] at hcosβ
    have hprod : Real.sin (α + β) * (‖A - B‖ * ‖C - B‖ * (‖C - D‖ * ‖A - D‖)) = Pin := by
      rw [Real.sin_add]
      calc (Real.sin α * Real.cos β + Real.cos α * Real.sin β) *
              (‖A - B‖ * ‖C - B‖ * (‖C - D‖ * ‖A - D‖))
          = (Real.sin α * (‖A - B‖ * ‖C - B‖)) * (Real.cos β * (‖C - D‖ * ‖A - D‖)) +
            (Real.cos α * (‖A - B‖ * ‖C - B‖)) * (Real.sin β * (‖C - D‖ * ‖A - D‖)) := by ring
        _ = Pin := by rw [hsinα, hcosβ, hcosα, hsinβ]
    have hnorm_pos : 0 < ‖A - B‖ * ‖C - B‖ * (‖C - D‖ * ‖A - D‖) := by positivity
    nlinarith
  -- 2. Prove `0 < dA` and `0 < dC` via triangle angle sums + `bs_det2_angle_add_id`.
  have hAC : 0 < ‖C - A‖ := norm_pos_iff.mpr fun h ↦ by
    rw [h] at h1; simp [det2] at h1
  have htri1 : InnerProductGeometry.angle (B - A) (C - A) +
      InnerProductGeometry.angle (B - C) (A - C) + α = Real.pi := by
    have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi A
      (show B ≠ C from fun heq ↦ by subst heq; simp [det2] at h1')
    rw [EuclideanGeometry.angle, EuclideanGeometry.angle, EuclideanGeometry.angle,
      vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, vsub_eq_sub] at h
    rw [InnerProductGeometry.angle_comm (C - B) (A - B),
      InnerProductGeometry.angle_comm (A - C) (B - C)] at h
    change InnerProductGeometry.angle (B - A) (C - A) +
      InnerProductGeometry.angle (B - C) (A - C) +
      InnerProductGeometry.angle (A - B) (C - B) = Real.pi
    linarith
  have htri2 : InnerProductGeometry.angle (D - A) (C - A) +
      InnerProductGeometry.angle (D - C) (A - C) + β = Real.pi := by
    have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi A
      (show D ≠ C from fun heq ↦ by subst heq; simp [det2] at h2')
    rw [EuclideanGeometry.angle, EuclideanGeometry.angle, EuclideanGeometry.angle,
      vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, vsub_eq_sub, vsub_eq_sub] at h
    rw [InnerProductGeometry.angle_comm (C - D) (A - D),
      InnerProductGeometry.angle_comm (A - C) (D - C)] at h
    change InnerProductGeometry.angle (D - A) (C - A) +
      InnerProductGeometry.angle (D - C) (A - C) +
      InnerProductGeometry.angle (A - D) (C - D) = Real.pi
    linarith
  have hA_ang_lt : InnerProductGeometry.angle (D - A) (C - A) +
      InnerProductGeometry.angle (C - A) (B - A) < Real.pi := by
    have hnn1 := InnerProductGeometry.angle_nonneg (B - C) (A - C)
    have hnn2 := InnerProductGeometry.angle_nonneg (D - C) (A - C)
    rw [InnerProductGeometry.angle_comm (C - A) (B - A)]
    linarith
  have hC_ang_lt : InnerProductGeometry.angle (B - C) (A - C) +
      InnerProductGeometry.angle (A - C) (D - C) < Real.pi := by
    have hnn1 := InnerProductGeometry.angle_nonneg (B - A) (C - A)
    have hnn2 := InnerProductGeometry.angle_nonneg (D - A) (C - A)
    rw [InnerProductGeometry.angle_comm (A - C) (D - C)]
    linarith
  have hdA_pos : 0 < det2 (D - A) (B - A) := by
    have hDA_CA : 0 < det2 (D - A) (C - A) := by
      have : det2 (D - A) (C - A) = det2 (A - C) (D - C) := by simp [det2]; ring
      linarith
    have hDA : 0 < ‖D - A‖ := norm_pos_iff.mpr fun h ↦ by
      rw [h] at hDA_CA; simp [det2] at hDA_CA
    have hBA : 0 < ‖B - A‖ := norm_pos_iff.mpr fun h ↦ by
      rw [h] at h1; simp [det2] at h1
    set θ1 := InnerProductGeometry.angle (D - A) (C - A)
    set θ2 := InnerProductGeometry.angle (C - A) (B - A)
    have hsin1 : Real.sin θ1 * (‖D - A‖ * ‖C - A‖) = det2 (D - A) (C - A) :=
      sin_angle_mul_norm_eq_det2 hDA_CA
    have hsin2 : Real.sin θ2 * (‖C - A‖ * ‖B - A‖) = det2 (C - A) (B - A) :=
      sin_angle_mul_norm_eq_det2 h1
    have hcos1 : Real.cos θ1 * (‖D - A‖ * ‖C - A‖) = ⟪D - A, C - A⟫ :=
      InnerProductGeometry.cos_angle_mul_norm_mul_norm (D - A) (C - A)
    have hcos2 : Real.cos θ2 * (‖C - A‖ * ‖B - A‖) = ⟪C - A, B - A⟫ :=
      InnerProductGeometry.cos_angle_mul_norm_mul_norm (C - A) (B - A)
    have hθ1_pos : 0 < θ1 := lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _) fun h0 ↦ by
      rw [← h0, Real.sin_zero, zero_mul] at hsin1; linarith
    have hθ2_pos : 0 < θ2 := lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _) fun h0 ↦ by
      rw [← h0, Real.sin_zero, zero_mul] at hsin2; linarith
    have hsin_sum : 0 < Real.sin (θ1 + θ2) :=
      Real.sin_pos_of_pos_of_lt_pi (add_pos hθ1_pos hθ2_pos) hA_ang_lt
    have hid : det2 (D - A) (B - A) * ‖C - A‖ ^ 2 =
        det2 (D - A) (C - A) * ⟪C - A, B - A⟫ + ⟪D - A, C - A⟫ * det2 (C - A) (B - A) := by
      simp only [det2, inner_euc2, norm_sq_euc2]
      exact bs_det2_angle_add_id _ _ _ _ _ _
    have hrhs_pos : 0 < det2 (D - A) (C - A) * ⟪C - A, B - A⟫ +
        ⟪D - A, C - A⟫ * det2 (C - A) (B - A) := by
      have heq : Real.sin (θ1 + θ2) * (‖D - A‖ * ‖C - A‖ * (‖C - A‖ * ‖B - A‖)) =
          det2 (D - A) (C - A) * ⟪C - A, B - A⟫ + ⟪D - A, C - A⟫ * det2 (C - A) (B - A) := by
        rw [Real.sin_add]
        calc (Real.sin θ1 * Real.cos θ2 + Real.cos θ1 * Real.sin θ2) *
                (‖D - A‖ * ‖C - A‖ * (‖C - A‖ * ‖B - A‖))
            = (Real.sin θ1 * (‖D - A‖ * ‖C - A‖)) * (Real.cos θ2 * (‖C - A‖ * ‖B - A‖)) +
              (Real.cos θ1 * (‖D - A‖ * ‖C - A‖)) * (Real.sin θ2 * (‖C - A‖ * ‖B - A‖)) := by ring
          _ = det2 (D - A) (C - A) * ⟪C - A, B - A⟫ + ⟪D - A, C - A⟫ * det2 (C - A) (B - A) := by
              rw [hsin1, hcos2, hcos1, hsin2]
      rw [← heq]; positivity
    exact (mul_pos_iff_of_pos_right (sq_pos_of_pos hAC)).mp (hid ▸ hrhs_pos)
  have hdC_pos : 0 < det2 (B - C) (D - C) := by
    have hBC_AC : 0 < det2 (B - C) (A - C) := by
      have : det2 (B - C) (A - C) = det2 (C - A) (B - A) := by simp [det2]; ring
      linarith
    have hBC : 0 < ‖B - C‖ := norm_pos_iff.mpr fun h ↦ by
      rw [h] at hBC_AC; simp [det2] at hBC_AC
    have hDC : 0 < ‖D - C‖ := norm_pos_iff.mpr fun h ↦ by
      rw [h] at h2; simp [det2] at h2
    have hAC' : 0 < ‖A - C‖ := by rwa [norm_sub_rev]
    set θ1 := InnerProductGeometry.angle (B - C) (A - C)
    set θ2 := InnerProductGeometry.angle (A - C) (D - C)
    have hsin1 : Real.sin θ1 * (‖B - C‖ * ‖A - C‖) = det2 (B - C) (A - C) :=
      sin_angle_mul_norm_eq_det2 hBC_AC
    have hsin2 : Real.sin θ2 * (‖A - C‖ * ‖D - C‖) = det2 (A - C) (D - C) :=
      sin_angle_mul_norm_eq_det2 h2
    have hcos1 : Real.cos θ1 * (‖B - C‖ * ‖A - C‖) = ⟪B - C, A - C⟫ :=
      InnerProductGeometry.cos_angle_mul_norm_mul_norm (B - C) (A - C)
    have hcos2 : Real.cos θ2 * (‖A - C‖ * ‖D - C‖) = ⟪A - C, D - C⟫ :=
      InnerProductGeometry.cos_angle_mul_norm_mul_norm (A - C) (D - C)
    have hθ1_pos : 0 < θ1 := lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _) fun h0 ↦ by
      rw [← h0, Real.sin_zero, zero_mul] at hsin1; linarith
    have hθ2_pos : 0 < θ2 := lt_of_le_of_ne (InnerProductGeometry.angle_nonneg _ _) fun h0 ↦ by
      rw [← h0, Real.sin_zero, zero_mul] at hsin2; linarith
    have hsin_sum : 0 < Real.sin (θ1 + θ2) :=
      Real.sin_pos_of_pos_of_lt_pi (add_pos hθ1_pos hθ2_pos) hC_ang_lt
    have hid : det2 (B - C) (D - C) * ‖A - C‖ ^ 2 =
        det2 (B - C) (A - C) * ⟪A - C, D - C⟫ + ⟪B - C, A - C⟫ * det2 (A - C) (D - C) := by
      simp only [det2, inner_euc2, norm_sq_euc2]
      exact bs_det2_angle_add_id _ _ _ _ _ _
    have hrhs_pos : 0 < det2 (B - C) (A - C) * ⟪A - C, D - C⟫ +
        ⟪B - C, A - C⟫ * det2 (A - C) (D - C) := by
      have heq : Real.sin (θ1 + θ2) * (‖B - C‖ * ‖A - C‖ * (‖A - C‖ * ‖D - C‖)) =
          det2 (B - C) (A - C) * ⟪A - C, D - C⟫ + ⟪B - C, A - C⟫ * det2 (A - C) (D - C) := by
        rw [Real.sin_add]
        calc (Real.sin θ1 * Real.cos θ2 + Real.cos θ1 * Real.sin θ2) *
                (‖B - C‖ * ‖A - C‖ * (‖A - C‖ * ‖D - C‖))
            = (Real.sin θ1 * (‖B - C‖ * ‖A - C‖)) * (Real.cos θ2 * (‖A - C‖ * ‖D - C‖)) +
              (Real.cos θ1 * (‖B - C‖ * ‖A - C‖)) * (Real.sin θ2 * (‖A - C‖ * ‖D - C‖)) := by ring
          _ = det2 (B - C) (A - C) * ⟪A - C, D - C⟫ + ⟪B - C, A - C⟫ * det2 (A - C) (D - C) := by
              rw [hsin1, hcos2, hcos1, hsin2]
      rw [← heq]; positivity
    exact (mul_pos_iff_of_pos_right (sq_pos_of_pos hAC')).mp (hid ▸ hrhs_pos)
  exact ⟨hdA_pos, hdC_pos, fun hA hC ↦ quad_power_le_and_phi_lt h1 h2 hA hC hPin_neg⟩

end PlanarGeometry

/-! ### 2. Flat Cone-Surface Triangulations `FlatTri3 P` and Initial Pulling Triangulation -/

section FlatTri3Section

/-- Orientation-preserving unfolding `Euc 2 → Euc 2` gluing side `s' = twin s` onto side `s` of
positively oriented triangles `σ₁, σ₂` in `Euc 2`, matching `v₂ (prev3 k₂) ↦ v₁ (next3 k₁)` and
`v₂ (next3 k₂) ↦ v₁ (prev3 k₁)`. -/
private def sideUnfoldIso (σ₁ σ₂ : EuclideanSimplex 3) (k₁ k₂ : Fin 3) (x : Euc 2) : Euc 2 :=
  segIso (σ₂.vertex (prev3 k₂)) (σ₂.vertex (next3 k₂))
    (σ₁.vertex (next3 k₁)) (σ₁.vertex (prev3 k₁)) x

/-- Unfolded two-triangle characteristic map `Euc 2 → BoundaryPoint P` on
`σ₁.carrier ∪ sideUnfoldIso σ₁ σ₂ k₁ k₂ '' σ₂.carrier`. -/
private def sideUnfoldChart {P : ConvexPolytope 3}
    (σ₁ σ₂ : EuclideanSimplex 3) (k₁ k₂ : Fin 3)
    (ι₁ ι₂ : Euc 2 → BoundaryPoint P) (x : Euc 2) : BoundaryPoint P :=
  if x ∈ σ₁.carrier then ι₁ x
  else ι₂ (sideUnfoldIso σ₂ σ₁ k₂ k₁ x)

private theorem sideUnfoldChart_eq_first {P : ConvexPolytope 3}
    {σ₁ σ₂ : EuclideanSimplex 3} {k₁ k₂ : Fin 3}
    {ι₁ ι₂ : Euc 2 → BoundaryPoint P} {x : Euc 2} (hx : x ∈ σ₁.carrier) :
    sideUnfoldChart σ₁ σ₂ k₁ k₂ ι₁ ι₂ x = ι₁ x := by
  simp only [sideUnfoldChart, hx, ↓reduceIte]

/-- Stronger flat-cone triangulation structure on `∂P` (`P : ConvexPolytope 3`) whose invariants are
preserved under every intrinsic Lawson edge flip, even in the presence of parallel multi-edges,
self-loops, and self-glued quadrilaterals. -/
private structure FlatTri3 (P : ConvexPolytope 3) where
  Cell : Type
  instFintypeCell : Fintype Cell
  instDecidableEqCell : DecidableEq Cell
  cell_nonempty : Nonempty Cell
  simplex : Cell → EuclideanSimplex 3
  pos_orient : ∀ c : Cell,
    0 < det2 ((simplex c).vertex 1 - (simplex c).vertex 0)
      ((simplex c).vertex 2 - (simplex c).vertex 0)
  cellVertex : Cell → Fin 3 → P.Vertex
  vertex_surjective : ∀ v : P.Vertex, ∃ (c : Cell) (i : Fin 3), cellVertex c i = v
  chart : Cell → Euc 2 → BoundaryPoint P
  lip1_chart : ∀ c : Cell, LipschitzOnWith 1 (chart c) (simplex c).carrier
  chart_vertex : ∀ (c : Cell) (i : Fin 3),
    chart c ((simplex c).vertex i) = vertexBoundaryPoint P (by decide) (cellVertex c i)
  chart_preimage_vertex : ∀ (c : Cell) (x : Euc 2) (v : P.Vertex),
    x ∈ (simplex c).carrier →
    chart c x = vertexBoundaryPoint P (by decide) v →
    ∃ i : Fin 3, x = (simplex c).vertex i
  injOn_openCell : ∀ c : Cell, Set.InjOn (chart c) (simplex c).openCarrier
  openCell_pairwiseDisjoint : Pairwise fun c₁ c₂ : Cell ↦
    Disjoint (chart c₁ '' (simplex c₁).openCarrier) (chart c₂ '' (simplex c₂).openCarrier)
  closedCell_cover : (⋃ c : Cell, chart c '' (simplex c).carrier) = Set.univ
  baryWeight_consistent :
    ∀ {c₁ c₂ : Cell} {x₁ x₂ : Euc 2},
      x₁ ∈ (simplex c₁).carrier → x₂ ∈ (simplex c₂).carrier →
      chart c₁ x₁ = chart c₂ x₂ →
      ∀ v : P.Vertex,
        (∑ i ∈ Finset.univ.filter (fun i ↦ cellVertex c₁ i = v),
          baryCoord (simplex c₁) i x₁) =
        (∑ j ∈ Finset.univ.filter (fun j ↦ cellVertex c₂ j = v),
          baryCoord (simplex c₂) j x₂)
  chart_localIsometry_open :
    ∀ (c : Cell), ∀ x₀ ∈ (simplex c).openCarrier,
      ∃ r : ℝ, 0 < r ∧ Metric.ball x₀ r ⊆ (simplex c).openCarrier ∧
        (∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
          dist (chart c x) (chart c y) = dist x y) ∧
        Metric.ball (chart c x₀) r ⊆ chart c '' Metric.ball x₀ r
  chart_radial_vertex :
    ∀ (c : Cell) (i : Fin 3),
      ∃ r : ℝ, 0 < r ∧
        ∀ x ∈ (simplex c).carrier,
          ‖x - (simplex c).vertex i‖ < r →
          dist (chart c x) (chart c ((simplex c).vertex i)) = ‖x - (simplex c).vertex i‖
  twin : Cell × Fin 3 → Cell × Fin 3
  twin_involutive : Function.Involutive twin
  twin_ne_self : ∀ s : Cell × Fin 3, twin s ≠ s
  twin_rev_endpoints : ∀ s : Cell × Fin 3,
    cellVertex s.1 (next3 s.2) = cellVertex (twin s).1 (prev3 (twin s).2) ∧
    cellVertex s.1 (prev3 s.2) = cellVertex (twin s).1 (next3 (twin s).2)
  twin_side_length : ∀ s : Cell × Fin 3,
    ‖(simplex s.1).vertex (prev3 s.2) - (simplex s.1).vertex (next3 s.2)‖ =
      ‖(simplex (twin s).1).vertex (prev3 (twin s).2) -
        (simplex (twin s).1).vertex (next3 (twin s).2)‖
  twin_side_glue : ∀ (s : Cell × Fin 3) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
    chart s.1 ((1 - t) • (simplex s.1).vertex (next3 s.2) +
        t • (simplex s.1).vertex (prev3 s.2)) =
      chart (twin s).1 ((1 - t) • (simplex (twin s).1).vertex (prev3 (twin s).2) +
        t • (simplex (twin s).1).vertex (next3 (twin s).2))
  chart_localIsometry_side :
    ∀ (s : Cell × Fin 3) (t₀ : ℝ), t₀ ∈ Set.Ioo (0 : ℝ) 1 →
      let σ₁ := simplex s.1
      let σ₂ := simplex (twin s).1
      let x₀ := (1 - t₀) • σ₁.vertex (next3 s.2) + t₀ • σ₁.vertex (prev3 s.2)
      let φ := sideUnfoldIso σ₁ σ₂ s.2 (twin s).2
      let U := sideUnfoldChart σ₁ σ₂ s.2 (twin s).2 (chart s.1) (chart (twin s).1)
      ∃ r : ℝ, 0 < r ∧
        Metric.ball x₀ r ⊆ σ₁.openCarrier ∪ φ '' σ₂.openCarrier ∪
          openSegment ℝ (σ₁.vertex (next3 s.2)) (σ₁.vertex (prev3 s.2)) ∧
        (∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, dist (U x) (U y) = dist x y) ∧
        Metric.ball (U x₀) r ⊆ U '' Metric.ball x₀ r

attribute [instance] FlatTri3.instFintypeCell FlatTri3.instDecidableEqCell FlatTri3.cell_nonempty

namespace FlatTri3

variable {P : ConvexPolytope 3}

/-- Global Bobenko–Springborn potential $\Phi(\mathcal{T}) = \sum_\sigma \mathrm{triPhi}(\sigma)$.
-/
private def phi (T : FlatTri3 P) : ℝ :=
  ∑ c : T.Cell, triPhi (T.simplex c)

/-- Side-opposite angle $\theta_k \in (0, \pi)$ for a side `s = (c, k)` of `T : FlatTri3 P`. -/
private def oppAngle (T : FlatTri3 P) (s : T.Cell × Fin 3) : ℝ :=
  InnerProductGeometry.angle
    ((T.simplex s.1).vertex (next3 s.2) - (T.simplex s.1).vertex s.2)
    ((T.simplex s.1).vertex (prev3 s.2) - (T.simplex s.1).vertex s.2)

/-- Positive orientation `det2 (v_{prev3 k} - v_{next3 k}) (v_k - v_{next3 k}) > 0` for every
side `k : Fin 3`. -/
private theorem pos_orient_side (T : FlatTri3 P) (c : T.Cell) (k : Fin 3) :
    0 < det2 ((T.simplex c).vertex (prev3 k) - (T.simplex c).vertex (next3 k))
      ((T.simplex c).vertex k - (T.simplex c).vertex (next3 k)) := by
  have h := T.pos_orient c
  fin_cases k
  · have : det2 ((T.simplex c).vertex 2 - (T.simplex c).vertex 1)
        ((T.simplex c).vertex 0 - (T.simplex c).vertex 1) =
        det2 ((T.simplex c).vertex 1 - (T.simplex c).vertex 0)
          ((T.simplex c).vertex 2 - (T.simplex c).vertex 0) := by simp [det2]; ring
    simpa [next3, prev3, this] using h
  · have : det2 ((T.simplex c).vertex 0 - (T.simplex c).vertex 2)
        ((T.simplex c).vertex 1 - (T.simplex c).vertex 2) =
        det2 ((T.simplex c).vertex 1 - (T.simplex c).vertex 0)
          ((T.simplex c).vertex 2 - (T.simplex c).vertex 0) := by simp [det2]; ring
    simpa [next3, prev3, this] using h
  · simpa [next3, prev3] using h

/-- `sideUnfoldIso` maps `σ₂` to the opposite side of the shared edge `next3 k₁ → prev3 k₁`,
with `det2 (A - C) (D - C) = det2 (v₂(prev3 k₂) - v₂(next3 k₂)) (v₂ k₂ - v₂(next3 k₂)) > 0`. -/
private theorem sideUnfoldIso_props (T : FlatTri3 P) (s : T.Cell × Fin 3) :
    let σ₁ := T.simplex s.1
    let σ₂ := T.simplex (T.twin s).1
    let k₁ := s.2
    let k₂ := (T.twin s).2
    let φ := sideUnfoldIso σ₁ σ₂ k₁ k₂
    let φ_inv := sideUnfoldIso σ₂ σ₁ k₂ k₁
    (∀ x, φ_inv (φ x) = x) ∧
    (∀ x, φ (φ_inv x) = x) ∧
    (∀ x y, ‖φ x - φ y‖ = ‖x - y‖) ∧
    (∀ x y, ‖φ_inv x - φ_inv y‖ = ‖x - y‖) ∧
    φ (σ₂.vertex (prev3 k₂)) = σ₁.vertex (next3 k₁) ∧
    φ (σ₂.vertex (next3 k₂)) = σ₁.vertex (prev3 k₁) ∧
    0 < det2 (σ₁.vertex (next3 k₁) - σ₁.vertex (prev3 k₁))
      (φ (σ₂.vertex k₂) - σ₁.vertex (prev3 k₁)) ∧
    (∀ x ∈ σ₁.carrier, ∀ y ∈ σ₂.carrier,
      x = φ y → ∃ t ∈ Set.Icc (0 : ℝ) 1,
        x = (1 - t) • σ₁.vertex (next3 k₁) + t • σ₁.vertex (prev3 k₁) ∧
        y = (1 - t) • σ₂.vertex (prev3 k₂) + t • σ₂.vertex (next3 k₂)) := by
  dsimp only
  rcases s with ⟨c₁, k₁⟩
  rcases htw : T.twin (c₁, k₁) with ⟨c₂, k₂⟩
  set σ₁ := T.simplex c₁
  set σ₂ := T.simplex c₂
  have hne₁ : next3 k₁ ≠ prev3 k₁ := by fin_cases k₁ <;> decide
  have hne₂ : prev3 k₂ ≠ next3 k₂ := by fin_cases k₂ <;> decide
  have hv₁ : σ₁.vertex (next3 k₁) ≠ σ₁.vertex (prev3 k₁) := σ₁.vertex_injective.ne hne₁
  have hv₂ : σ₂.vertex (prev3 k₂) ≠ σ₂.vertex (next3 k₂) := σ₂.vertex_injective.ne hne₂
  have hlen : ‖σ₂.vertex (next3 k₂) - σ₂.vertex (prev3 k₂)‖ =
      ‖σ₁.vertex (prev3 k₁) - σ₁.vertex (next3 k₁)‖ := by
    have htw_len := T.twin_side_length (c₁, k₁)
    rw [htw] at htw_len
    rw [norm_sub_rev (σ₂.vertex (next3 k₂)), ← htw_len]
  have h1 : ∀ x, sideUnfoldIso σ₂ σ₁ k₂ k₁ (sideUnfoldIso σ₁ σ₂ k₁ k₂ x) = x := fun x ↦ by
    unfold sideUnfoldIso
    rw [segIso_swap_endpoints hv₁ hlen.symm]
    exact segIso_symm_apply hv₂ hlen x
  have h2 : ∀ x, sideUnfoldIso σ₁ σ₂ k₁ k₂ (sideUnfoldIso σ₂ σ₁ k₂ k₁ x) = x := fun x ↦ by
    unfold sideUnfoldIso
    rw [segIso_swap_endpoints hv₁ hlen.symm]
    exact segIso_symm_apply hv₁ hlen.symm x
  have hn1 : ∀ x y, ‖sideUnfoldIso σ₁ σ₂ k₁ k₂ x - sideUnfoldIso σ₁ σ₂ k₁ k₂ y‖ = ‖x - y‖ :=
    norm_segIso_sub hv₂ hlen
  have hn2 : ∀ x y, ‖sideUnfoldIso σ₂ σ₁ k₂ k₁ x - sideUnfoldIso σ₂ σ₁ k₂ k₁ y‖ = ‖x - y‖ :=
    norm_segIso_sub hv₁.symm (by rw [norm_sub_rev, norm_sub_rev (σ₂.vertex _)]; exact hlen.symm)
  have hleft : sideUnfoldIso σ₁ σ₂ k₁ k₂ (σ₂.vertex (prev3 k₂)) = σ₁.vertex (next3 k₁) :=
    segIso_apply_left
  have hright : sideUnfoldIso σ₁ σ₂ k₁ k₂ (σ₂.vertex (next3 k₂)) = σ₁.vertex (prev3 k₁) :=
    segIso_apply_right hv₂ hlen
  have hdet : 0 < det2 (σ₁.vertex (next3 k₁) - σ₁.vertex (prev3 k₁))
      (sideUnfoldIso σ₁ σ₂ k₁ k₂ (σ₂.vertex k₂) - σ₁.vertex (prev3 k₁)) := by
    rw [← hleft, ← hright]
    unfold sideUnfoldIso
    rw [det2_segIso hv₂ hlen]
    exact T.pos_orient_side c₂ k₂
  refine ⟨h1, h2, hn1, hn2, hleft, hright, hdet, ?_⟩
  intro x hx y hy hxy
  have hb₁ := (mem_carrier_iff_baryCoord_nonneg σ₁ x).mp hx
  have hb₂ := (mem_carrier_iff_baryCoord_nonneg σ₂ y).mp hy
  have hsum₁ : baryCoord σ₁ (next3 k₁) x + baryCoord σ₁ (prev3 k₁) x + baryCoord σ₁ k₁ x = 1 :=
    sum_baryCoord_side σ₁ k₁ x
  have hsum₂ : baryCoord σ₂ (prev3 k₂) y + baryCoord σ₂ (next3 k₂) y + baryCoord σ₂ k₂ y = 1 := by
    linarith [sum_baryCoord_side σ₂ k₂ y]
  have hx_comb : x = baryCoord σ₁ (next3 k₁) x • σ₁.vertex (next3 k₁) +
      baryCoord σ₁ (prev3 k₁) x • σ₁.vertex (prev3 k₁) + baryCoord σ₁ k₁ x • σ₁.vertex k₁ :=
    comb_baryCoord_side σ₁ k₁ x
  have hy_comb : y = baryCoord σ₂ (prev3 k₂) y • σ₂.vertex (prev3 k₂) +
      baryCoord σ₂ (next3 k₂) y • σ₂.vertex (next3 k₂) + baryCoord σ₂ k₂ y • σ₂.vertex k₂ := by
    conv_lhs => rw [comb_baryCoord_side σ₂ k₂ y]
    abel
  have hdet_x : det2 (σ₁.vertex (prev3 k₁) - σ₁.vertex (next3 k₁))
      (x - σ₁.vertex (next3 k₁)) =
      baryCoord σ₁ k₁ x * det2 (σ₁.vertex (prev3 k₁) - σ₁.vertex (next3 k₁))
        (σ₁.vertex k₁ - σ₁.vertex (next3 k₁)) := by
    have hsub : x - σ₁.vertex (next3 k₁) =
        baryCoord σ₁ (prev3 k₁) x • (σ₁.vertex (prev3 k₁) - σ₁.vertex (next3 k₁)) +
        baryCoord σ₁ k₁ x • (σ₁.vertex k₁ - σ₁.vertex (next3 k₁)) := by
      have h1a : σ₁.vertex (next3 k₁) =
          (baryCoord σ₁ (next3 k₁) x + baryCoord σ₁ (prev3 k₁) x + baryCoord σ₁ k₁ x) •
            σ₁.vertex (next3 k₁) := by rw [hsum₁, one_smul]
      conv_lhs => rw [hx_comb]; rhs; rw [h1a]
      module
    rw [hsub]; simp [det2]; ring
  have hdet_y : det2 (σ₁.vertex (prev3 k₁) - σ₁.vertex (next3 k₁))
      (x - σ₁.vertex (next3 k₁)) =
      -baryCoord σ₂ k₂ y * det2 (σ₁.vertex (next3 k₁) - σ₁.vertex (prev3 k₁))
        (sideUnfoldIso σ₁ σ₂ k₁ k₂ (σ₂.vertex k₂) - σ₁.vertex (prev3 k₁)) := by
    have hdet_phi : det2 (σ₁.vertex (prev3 k₁) - σ₁.vertex (next3 k₁))
        (x - σ₁.vertex (next3 k₁)) =
        det2 (σ₂.vertex (next3 k₂) - σ₂.vertex (prev3 k₂))
          (y - σ₂.vertex (prev3 k₂)) := by
      rw [hxy, ← hleft, ← hright]
      exact det2_segIso hv₂ hlen _ _ _
    have hdet_rhs : det2 (σ₁.vertex (next3 k₁) - σ₁.vertex (prev3 k₁))
        (sideUnfoldIso σ₁ σ₂ k₁ k₂ (σ₂.vertex k₂) - σ₁.vertex (prev3 k₁)) =
        det2 (σ₂.vertex (prev3 k₂) - σ₂.vertex (next3 k₂))
          (σ₂.vertex k₂ - σ₂.vertex (next3 k₂)) := by
      rw [← hleft, ← hright]
      exact det2_segIso hv₂ hlen _ _ _
    rw [hdet_phi, hdet_rhs]
    have hsub : y - σ₂.vertex (prev3 k₂) =
        baryCoord σ₂ (next3 k₂) y • (σ₂.vertex (next3 k₂) - σ₂.vertex (prev3 k₂)) +
        baryCoord σ₂ k₂ y • (σ₂.vertex k₂ - σ₂.vertex (prev3 k₂)) := by
      have h1a : σ₂.vertex (prev3 k₂) =
          (baryCoord σ₂ (prev3 k₂) y + baryCoord σ₂ (next3 k₂) y + baryCoord σ₂ k₂ y) •
            σ₂.vertex (prev3 k₂) := by rw [hsum₂, one_smul]
      conv_lhs => rw [hy_comb]; rhs; rw [h1a]
      module
    rw [hsub]; simp [det2]; ring
  have hd1 := T.pos_orient_side c₁ k₁
  have hbk₁ : baryCoord σ₁ k₁ x = 0 := by nlinarith [hb₁ k₁, hb₂ k₂]
  have hbk₂ : baryCoord σ₂ k₂ y = 0 := by nlinarith [hb₁ k₁, hb₂ k₂]
  set t := baryCoord σ₁ (prev3 k₁) x
  have ht0 : 0 ≤ t := hb₁ (prev3 k₁)
  have ht1 : t ≤ 1 := by linarith [hb₁ (next3 k₁)]
  have hx_seg : x = (1 - t) • σ₁.vertex (next3 k₁) + t • σ₁.vertex (prev3 k₁) := by
    rw [hx_comb, hbk₁, zero_smul, add_zero]
    have h1mt : baryCoord σ₁ (next3 k₁) x = 1 - t := by linarith
    rw [h1mt]
  have hφ_seg : sideUnfoldIso σ₁ σ₂ k₁ k₂
      ((1 - t) • σ₂.vertex (prev3 k₂) + t • σ₂.vertex (next3 k₂)) = x := by
    unfold sideUnfoldIso
    rw [segIso_affine, segIso_apply_left, segIso_apply_right hv₂ hlen, ← hx_seg]
  have hy_seg : y = (1 - t) • σ₂.vertex (prev3 k₂) + t • σ₂.vertex (next3 k₂) := by
    have := h1 y
    rw [← hxy, ← hφ_seg, h1] at this
    exact this.symm
  exact ⟨t, ⟨ht0, ht1⟩, hx_seg, hy_seg⟩

/-- On `σ₁.carrier ∩ φ '' σ₂.carrier`, `chart s.1 x = chart (twin s).1 (φ⁻¹ x)`. -/
-- tier: T1
private theorem sideUnfoldChart_eq_second (T : FlatTri3 P) (s : T.Cell × Fin 3)
    {y : Euc 2} (hy : y ∈ (T.simplex (T.twin s).1).carrier) :
    sideUnfoldChart (T.simplex s.1) (T.simplex (T.twin s).1) s.2 (T.twin s).2
      (T.chart s.1) (T.chart (T.twin s).1)
      (sideUnfoldIso (T.simplex s.1) (T.simplex (T.twin s).1) s.2 (T.twin s).2 y) =
      T.chart (T.twin s).1 y := by
  have hp := T.sideUnfoldIso_props s
  dsimp only [sideUnfoldChart]
  split_ifs with hx
  · obtain ⟨t, ht, hxt, hyt⟩ := hp.2.2.2.2.2.2.2 _ hx y hy rfl
    rw [hxt, hyt, T.twin_side_glue s t ht]
  · rw [hp.1 y]

/-- Conversion `FlatTri3 P → IntrinsicDeltaComplex P`. -/
private def toIntrinsicDeltaComplex (T : FlatTri3 P) : IntrinsicDeltaComplex P where
  three_le_dim := le_refl 3
  Cell := T.Cell
  instFintypeCell := T.instFintypeCell
  instDecidableEqCell := T.instDecidableEqCell
  cell_nonempty := T.cell_nonempty
  simplex := T.simplex
  cellVertex := T.cellVertex
  vertex_surjective := T.vertex_surjective
  chart := T.chart
  continuousOn_chart c := (T.lip1_chart c).continuousOn
  chart_vertex := T.chart_vertex
  isOpen_openCell c := by
    rw [Metric.isOpen_iff]
    rintro _ ⟨x₀, hx₀, rfl⟩
    obtain ⟨r, hr, hball, _, hsurj⟩ := T.chart_localIsometry_open c x₀ hx₀
    exact ⟨r, hr, hsurj.trans (Set.image_mono hball)⟩
  injOn_openCell := T.injOn_openCell
  openCell_pairwiseDisjoint := T.openCell_pairwiseDisjoint
  closedCell_cover := T.closedCell_cover
  skeleton_null := by
    have hvol_euc : (μHE[3 - 1] : Measure (Euc (3 - 1))) = volume := by
      have h := InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := Euc (3 - 1))
      rwa [finrank_euclideanSpace_fin] at h
    have hsub : (Set.univ \ ⋃ c : T.Cell, T.chart c '' (T.simplex c).openCarrier) ⊆
        ⋃ c : T.Cell, T.chart c '' ((T.simplex c).carrier \ (T.simplex c).openCarrier) := by
      rintro p ⟨_, hp_not⟩
      have hp_cov : p ∈ ⋃ c : T.Cell, T.chart c '' (T.simplex c).carrier := by
        rw [T.closedCell_cover]; exact Set.mem_univ p
      obtain ⟨c, y, hy, rfl⟩ := Set.mem_iUnion.mp hp_cov
      exact Set.mem_iUnion.mpr ⟨c, y, ⟨hy, fun ho ↦ hp_not (Set.mem_iUnion.mpr ⟨c, y, ho, rfl⟩)⟩,
        rfl⟩
    refine nonpos_iff_eq_zero.mp ((measure_mono hsub).trans ((measure_iUnion_le _).trans ?_))
    have h0 : ∀ c : T.Cell,
        boundaryHausdorffMeasure P
          (T.chart c '' ((T.simplex c).carrier \ (T.simplex c).openCarrier)) = 0 := fun c ↦ by
      set B := (T.simplex c).carrier \ (T.simplex c).openCarrier
      have hlip : LipschitzOnWith 1 (T.chart c) B := (T.lip1_chart c).mono Set.sdiff_subset
      have hle := hlip.euclideanHausdorffMeasure_image_le (3 - 1)
      have hle' : boundaryHausdorffMeasure P (T.chart c '' B) ≤ (volume : Measure (Euc 2)) B := by
        simpa [boundaryHausdorffMeasure, hvol_euc] using hle
      exact nonpos_iff_eq_zero.mp (hle'.trans_eq (T.simplex c).volume_carrier_sdiff_openCarrier)
    simp [h0]
  baryWeight_consistent := T.baryWeight_consistent
  chart_localIsometry_open := T.chart_localIsometry_open
  local_radial_subisometry p := by
    -- Split into 3 exhaustive cases for `p = T.chart c₀ x₀`: vertex, open cell, or open side!
    have hp_cov : p ∈ ⋃ c : T.Cell, T.chart c '' (T.simplex c).carrier := by
      rw [T.closedCell_cover]; exact Set.mem_univ p
    obtain ⟨c₀, x₀, hx₀, rfl⟩ := Set.mem_iUnion.mp hp_cov
    by_cases hv : ∃ v : P.Vertex, T.chart c₀ x₀ = vertexBoundaryPoint P (by decide) v
    · -- Case 1: `p = vertexBoundaryPoint v` (handles self-loops & parallel edges cleanly!).
      obtain ⟨v, hpv⟩ := hv
      set P_v : Finset (T.Cell × Fin 3) :=
        Finset.univ.filter fun ci : T.Cell × Fin 3 ↦ T.cellVertex ci.1 ci.2 = v
      have hPv_ne : P_v.Nonempty := by
        obtain ⟨c, i, hci⟩ := T.vertex_surjective v
        exact ⟨(c, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩⟩
      let r_of : T.Cell × Fin 3 → ℝ := fun ci ↦ (T.chart_radial_vertex ci.1 ci.2).choose
      have hr_pos : ∀ ci, 0 < r_of ci := fun ci ↦ (T.chart_radial_vertex ci.1 ci.2).choose_spec.1
      have hr_iso : ∀ ci x, x ∈ (T.simplex ci.1).carrier →
          ‖x - (T.simplex ci.1).vertex ci.2‖ < r_of ci →
          dist (T.chart ci.1 x) (T.chart ci.1 ((T.simplex ci.1).vertex ci.2)) =
            ‖x - (T.simplex ci.1).vertex ci.2‖ :=
        fun ci ↦ (T.chart_radial_vertex ci.1 ci.2).choose_spec.2
      set r_min : ℝ := P_v.inf' hPv_ne r_of
      have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff _).mpr fun ci _ ↦ hr_pos ci
      let K_c : T.Cell → Set (Euc 2) := fun c ↦
        (T.simplex c).carrier ∩
          ⋂ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ T.cellVertex c i = v),
            {x : Euc 2 | r_min / 2 ≤ ‖x - (T.simplex c).vertex i‖}
      have hK_closed : ∀ c : T.Cell, IsClosed (T.chart c '' K_c c) := fun c ↦ by
        have hcomp : IsCompact (K_c c) := by
          refine (T.simplex c).isCompact_carrier.inter_right ?_
          refine isClosed_biInter fun i _ ↦ isClosed_le continuous_const
            ((continuous_id.sub continuous_const).norm)
        exact (hcomp.image_of_continuousOn
          ((T.lip1_chart c).continuousOn.mono Set.inter_subset_left)).isClosed
      let K_all : Set (BoundaryPoint P) := ⋃ c : T.Cell, T.chart c '' K_c c
      have hK_all_closed : IsClosed K_all := isClosed_iUnion_of_finite hK_closed
      have hp_not : T.chart c₀ x₀ ∉ K_all := by
        rw [Set.mem_iUnion]; push Not
        rintro c ⟨x, ⟨hx_car, hx_far⟩, hcx⟩
        obtain ⟨i, rfl⟩ := T.chart_preimage_vertex c x v hx_car (hcx.trans hpv)
        have hvi : T.cellVertex c i = v :=
          vertexBoundaryPoint_injective P
            (by decide) ((T.chart_vertex c i).symm.trans (hcx.trans hpv))
        have hfar := Set.mem_iInter₂.mp hx_far i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩)
        simp only [Set.mem_ofPred_eq, sub_self, norm_zero] at hfar
        linarith
      obtain ⟨r_p, hr_p, hball⟩ := Metric.isOpen_iff.mp hK_all_closed.isOpen_compl _ hp_not
      refine ⟨r_p, hr_p, fun z hz ↦ ?_⟩
      have hz_cov : z ∈ ⋃ c : T.Cell, T.chart c '' (T.simplex c).carrier := by
        rw [T.closedCell_cover]; exact Set.mem_univ z
      obtain ⟨c, x_z, hx_z, rfl⟩ := Set.mem_iUnion.mp hz_cov
      have hx_not_K : x_z ∉ K_c c := fun hxK ↦
        hball hz (Set.mem_iUnion.mpr ⟨c, x_z, hxK, rfl⟩)
      have hex_i : ∃ i : Fin 3, T.cellVertex c i = v ∧
          ‖x_z - (T.simplex c).vertex i‖ < r_min / 2 := by
        by_contra hno; push Not at hno
        refine hx_not_K ⟨hx_z, Set.mem_iInter₂.mpr fun i hi ↦ ?_⟩
        exact hno i (Finset.mem_filter.mp hi).2
      obtain ⟨i, hvi, hlt⟩ := hex_i
      have hci_mem : (c, i) ∈ P_v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩
      have hr_lt : ‖x_z - (T.simplex c).vertex i‖ < r_of (c, i) :=
        hlt.trans_le (by linarith [Finset.inf'_le r_of hci_mem])
      have hchart_i : T.chart c ((T.simplex c).vertex i) = T.chart c₀ x₀ := by
        rw [T.chart_vertex, hvi, ← hpv]
      refine ⟨c, (T.simplex c).vertex i, x_z, (T.simplex c).vertex_mem_carrier i, hx_z,
        hchart_i, rfl, ?_⟩
      rw [← hr_iso (c, i) x_z hx_z hr_lt, hchart_i, dist_comm]
    · by_cases hop : x₀ ∈ (T.simplex c₀).openCarrier
      · -- Case 2: `x₀ ∈ σ₀.openCarrier`.
        obtain ⟨r, hr, hball_op, hiso, hsurj⟩ := T.chart_localIsometry_open c₀ x₀ hop
        refine ⟨r, hr, fun z hz ↦ ?_⟩
        obtain ⟨x_z, hx_z_ball, rfl⟩ := hsurj hz
        refine ⟨c₀, x₀, x_z, (T.simplex c₀).openCarrier_subset_carrier hop,
          (T.simplex c₀).openCarrier_subset_carrier (hball_op hx_z_ball), rfl, rfl, ?_⟩
        rw [hiso x₀ (Metric.mem_ball_self hr) x_z hx_z_ball, dist_eq_norm, norm_sub_rev]
      · -- Case 3: `x₀` lies on an open side `k` of `c₀`!
        have hb := (mem_carrier_iff_baryCoord_nonneg (T.simplex c₀) x₀).mp hx₀
        have hex0 : ∃ k : Fin 3, baryCoord (T.simplex c₀) k x₀ = 0 := by
          by_contra hno; push Not at hno
          exact hop ((mem_openCarrier_iff_baryCoord_pos _ _).mpr fun k ↦
            lt_of_le_of_ne (hb k) (Ne.symm (hno k)))
        obtain ⟨k, hk0⟩ := hex0
        have hsum : baryCoord (T.simplex c₀) (next3 k) x₀ +
            baryCoord (T.simplex c₀) (prev3 k) x₀ + baryCoord (T.simplex c₀) k x₀ = 1 :=
          sum_baryCoord_side (T.simplex c₀) k x₀
        set t₀ := baryCoord (T.simplex c₀) (prev3 k) x₀
        have hx₀_eq : x₀ = (1 - t₀) • (T.simplex c₀).vertex (next3 k) +
            t₀ • (T.simplex c₀).vertex (prev3 k) := by
          have h1m : baryCoord (T.simplex c₀) (next3 k) x₀ = 1 - t₀ := by linarith
          rw [comb_baryCoord_side (T.simplex c₀) k x₀, hk0, zero_smul, add_zero, h1m]
        have ht₀_Ioo : t₀ ∈ Set.Ioo (0 : ℝ) 1 := by
          refine ⟨lt_of_le_of_ne (hb (prev3 k)) fun h0 ↦ ?_,
            lt_of_le_of_ne (by linarith [hb (next3 k)]) fun h1 ↦ ?_⟩
          · refine hv ⟨T.cellVertex c₀ (next3 k), ?_⟩
            rw [hx₀_eq, ← h0, sub_zero, one_smul, zero_smul, add_zero, T.chart_vertex]
          · refine hv ⟨T.cellVertex c₀ (prev3 k), ?_⟩
            rw [hx₀_eq, h1, sub_self, zero_smul, one_smul, zero_add, T.chart_vertex]
        obtain ⟨r, hr, hball_sub, hiso, hsurj⟩ := T.chart_localIsometry_side (c₀, k) t₀ ht₀_Ioo
        set s : T.Cell × Fin 3 := (c₀, k)
        set σ₁ := T.simplex s.1
        set σ₂ := T.simplex (T.twin s).1
        set φ := sideUnfoldIso σ₁ σ₂ s.2 (T.twin s).2
        set U := sideUnfoldChart σ₁ σ₂ s.2 (T.twin s).2 (T.chart s.1) (T.chart (T.twin s).1)
        have hUx₀ : U x₀ = T.chart c₀ x₀ := by
          simp only [U, sideUnfoldChart, σ₁, s, hx₀, ↓reduceIte]
        rw [← hx₀_eq] at hball_sub hiso hsurj
        rw [hUx₀] at hsurj
        refine ⟨r, hr, fun z hz ↦ ?_⟩
        obtain ⟨y, hy_ball, rfl⟩ := hsurj hz
        have hy_in := hball_sub hy_ball
        have hdist_eq : dist (T.chart c₀ x₀) (U y) = ‖y - x₀‖ := by
          rw [← hUx₀, hiso x₀ (Metric.mem_ball_self hr) y hy_ball, dist_eq_norm, norm_sub_rev]
        rcases hy_in with (hy1 | ⟨y2, hy2, rfl⟩) | hy_seg
        · have hy1_c : y ∈ σ₁.carrier := σ₁.openCarrier_subset_carrier hy1
          have hUy : U y = T.chart c₀ y := by
            simp only [U, sideUnfoldChart, σ₁, s, hy1_c, ↓reduceIte]
          refine ⟨c₀, x₀, y, hx₀, hy1_c, rfl, hUy.symm, ?_⟩
          rw [hdist_eq]
        · have hy2_c : y2 ∈ σ₂.carrier := σ₂.openCarrier_subset_carrier hy2
          have hUy : U (φ y2) = T.chart (T.twin s).1 y2 := T.sideUnfoldChart_eq_second s hy2_c
          set x₂ : Euc 2 := (1 - t₀) • σ₂.vertex (prev3 (T.twin s).2) +
            t₀ • σ₂.vertex (next3 (T.twin s).2)
          have hx₂_c : x₂ ∈ σ₂.carrier :=
            σ₂.convex_carrier (σ₂.vertex_mem_carrier _) (σ₂.vertex_mem_carrier _)
              (sub_nonneg.mpr ht₀_Ioo.2.le) ht₀_Ioo.1.le (sub_add_cancel 1 t₀)
          have hφx₂ : φ x₂ = x₀ := by
            have hp := T.sideUnfoldIso_props s
            have h1 : φ (σ₂.vertex (prev3 (T.twin s).2)) = σ₁.vertex (next3 k) := hp.2.2.2.2.1
            have h2 : φ (σ₂.vertex (next3 (T.twin s).2)) = σ₁.vertex (prev3 k) := hp.2.2.2.2.2.1
            have haff : φ x₂ = (1 - t₀) • φ (σ₂.vertex (prev3 (T.twin s).2)) +
                t₀ • φ (σ₂.vertex (next3 (T.twin s).2)) := by
              dsimp only [φ, sideUnfoldIso, x₂]; exact segIso_affine t₀ _ _
            rw [haff, h1, h2, ← hx₀_eq]
          have hchart_x₂ : T.chart (T.twin s).1 x₂ = T.chart c₀ x₀ := by
            rw [hx₀_eq, T.twin_side_glue s t₀ ⟨ht₀_Ioo.1.le, ht₀_Ioo.2.le⟩]
          refine ⟨(T.twin s).1, x₂, y2, hx₂_c, hy2_c, hchart_x₂, hUy.symm, ?_⟩
          have hp := T.sideUnfoldIso_props s
          rw [hdist_eq, ← hφx₂, hp.2.2.1 y2 x₂]
        · have hy_c : y ∈ σ₁.carrier :=
            (openSegment_subset_segment ℝ _ _ hy_seg) |>
              σ₁.convex_carrier.segment_subset (σ₁.vertex_mem_carrier _) (σ₁.vertex_mem_carrier _)
          have hUy : U y = T.chart c₀ y := by
            simp only [U, sideUnfoldChart, σ₁, s, hy_c, ↓reduceIte]
          refine ⟨c₀, x₀, y, hx₀, hy_c, rfl, hUy.symm, ?_⟩
          rw [hdist_eq]

/-- Conversion `FlatTri3 P → IntrinsicDelaunay3 P` once every edge satisfies `α + β ≤ π`. -/
private def toIntrinsicDelaunay3 (T : FlatTri3 P)
    (hDel : ∀ s : T.Cell × Fin 3, T.oppAngle s + T.oppAngle (T.twin s) ≤ Real.pi) :
    IntrinsicDelaunay3 P where
  toIntrinsicDeltaComplex := T.toIntrinsicDeltaComplex
  twin := T.twin
  twin_involutive := T.twin_involutive
  twin_ne_self := T.twin_ne_self
  twin_endpoints s := by
    rcases s with ⟨c₁, k₁⟩
    obtain ⟨h1, h2⟩ := T.twin_rev_endpoints (c₁, k₁)
    rcases htw : T.twin (c₁, k₁) with ⟨c₂, k₂⟩
    dsimp only at h1 h2 ⊢
    rw [htw] at h1 h2
    change (T.cellVertex c₁ (triangleSideIdx1 k₁) = T.cellVertex (T.twin (c₁, k₁)).1
          (triangleSideIdx1 (T.twin (c₁, k₁)).2) ∧
        T.cellVertex c₁ (triangleSideIdx2 k₁) = T.cellVertex (T.twin (c₁, k₁)).1
          (triangleSideIdx2 (T.twin (c₁, k₁)).2)) ∨
      (T.cellVertex c₁ (triangleSideIdx1 k₁) = T.cellVertex (T.twin (c₁, k₁)).1
          (triangleSideIdx2 (T.twin (c₁, k₁)).2) ∧
        T.cellVertex c₁ (triangleSideIdx2 k₁) = T.cellVertex (T.twin (c₁, k₁)).1
          (triangleSideIdx1 (T.twin (c₁, k₁)).2))
    rw [htw]
    fin_cases k₁ <;> fin_cases k₂ <;>
      simp only [next3, prev3, triangleSideIdx1, triangleSideIdx2, Fin.isValue] at h1 h2 ⊢ <;>
      tauto
  delaunay_angle_sum_le_pi s := by
    have hang : ∀ s' : T.Cell × Fin 3,
        sideOppositeAngle T.toIntrinsicDeltaComplex s' = T.oppAngle s' := fun ⟨c, k⟩ ↦ by
      unfold sideOppositeAngle triangleOppositeAngle oppAngle
      fin_cases k
      · rfl
      · exact InnerProductGeometry.angle_comm _ _
      · rfl
    rw [hang s, hang (T.twin s)]
    exact hDel s

end FlatTri3

/-! #### 2b. Outward-Oriented Initial Pulling Triangulation `initFlatTri3 P` -/

section InitFlatTri3

-- tier: T1
private theorem inner_euc3 (u v : Euc 3) :
    ⟪u, v⟫ = u.ofLp 0 * v.ofLp 0 + u.ofLp 1 * v.ofLp 1 + u.ofLp 2 * v.ofLp 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

-- tier: T1
private theorem norm_sq_euc3 (u : Euc 3) :
    ‖u‖ ^ 2 = (u.ofLp 0) ^ 2 + (u.ofLp 1) ^ 2 + (u.ofLp 2) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_euc3]
  ring

-- tier: T1
private theorem cross3_norm_sq (u v : Euc 3) :
    ‖cross3 u v‖ ^ 2 + ⟪u, v⟫ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_sq_euc3, norm_sq_euc3, norm_sq_euc3, inner_euc3]
  simp only [cross3, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

-- tier: T1
private theorem cross3_triple (u v w : Euc 3) :
    cross3 (cross3 u v) w = ⟪u, w⟫ • v - ⟪v, w⟫ • u := by
  ext i
  rw [inner_euc3, inner_euc3]
  fin_cases i <;> simp [cross3] <;> ring

-- tier: T1
private theorem cross3_skew (e x y : Euc 3) :
    ⟪cross3 e x, y⟫ = -⟪x, cross3 e y⟫ := by
  rw [inner_euc3, inner_euc3]
  simp only [cross3, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

-- tier: T1
private theorem cross3_add_left (u₁ u₂ v : Euc 3) :
    cross3 (u₁ + u₂) v = cross3 u₁ v + cross3 u₂ v := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

-- tier: T1
private theorem cross3_add_right (u v₁ v₂ : Euc 3) :
    cross3 u (v₁ + v₂) = cross3 u v₁ + cross3 u v₂ := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

-- tier: T1
private theorem cross3_smul_left (a : ℝ) (u v : Euc 3) :
    cross3 (a • u) v = a • cross3 u v := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

-- tier: T1
private theorem cross3_smul_right (a : ℝ) (u v : Euc 3) :
    cross3 u (a • v) = a • cross3 u v := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

-- tier: T1
private theorem cross3_self (u : Euc 3) : cross3 u u = 0 := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

private theorem cross3_eq_of_orthonormal {e₀ e₁ n : Euc 3}
    (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (hn : ‖n‖ = 1)
    (h01 : ⟪e₀, e₁⟫ = 0) (h0n : ⟪e₀, n⟫ = 0) (h1n : ⟪e₁, n⟫ = 0) :
    (⟪cross3 e₀ e₁, n⟫ = 1 ∨ ⟪cross3 e₀ e₁, n⟫ = -1) ∧
      cross3 e₀ e₁ = ⟪cross3 e₀ e₁, n⟫ • n := by
  have hc_norm : ‖cross3 e₀ e₁‖ ^ 2 = 1 := by
    have h := cross3_norm_sq e₀ e₁
    rw [he₀, he₁, h01] at h; linarith
  have htr : cross3 (cross3 e₀ e₁) n = 0 := by
    rw [cross3_triple, h0n, h1n, zero_smul, zero_smul, sub_self]
  have hsq : ⟪cross3 e₀ e₁, n⟫ ^ 2 = 1 := by
    have h := cross3_norm_sq (cross3 e₀ e₁) n
    rw [htr, norm_zero, zero_pow two_ne_zero, zero_add, hc_norm, hn] at h
    linarith
  have hsgn : ⟪cross3 e₀ e₁, n⟫ = 1 ∨ ⟪cross3 e₀ e₁, n⟫ = -1 := by
    rcases sq_eq_one_iff.mp hsq with h1 | h2
    · exact Or.inl h1
    · exact Or.inr h2
  have hdiff : ‖cross3 e₀ e₁ - ⟪cross3 e₀ e₁, n⟫ • n‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hc_norm, norm_smul, Real.norm_eq_abs, hn, mul_one,
      real_inner_smul_right, sq_abs, ← sq, hsq]
    ring
  have heq : cross3 e₀ e₁ = ⟪cross3 e₀ e₁, n⟫ • n := by
    have h0 : ‖cross3 e₀ e₁ - ⟪cross3 e₀ e₁, n⟫ • n‖ = 0 := by
      nlinarith [norm_nonneg (cross3 e₀ e₁ - ⟪cross3 e₀ e₁, n⟫ • n)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  exact ⟨hsgn, heq⟩

private def facetOutNormal (P : ConvexPolytope 3) (F : P.Facet) : Euc 3 :=
  (F.exists_unit_normal (boundaryCenter_mem_interior P)).choose

private def facetOutOffset (P : ConvexPolytope 3) (F : P.Facet) : ℝ :=
  (F.exists_unit_normal (boundaryCenter_mem_interior P)).choose_spec.choose

private theorem facetOutNormal_props (P : ConvexPolytope 3) (F : P.Facet) :
    ‖facetOutNormal P F‖ = 1 ∧
    0 < facetOutOffset P F ∧
    (∀ y ∈ F.carrier, ⟪facetOutNormal P F, y - boundaryCenter P⟫ = facetOutOffset P F) ∧
    (∀ y ∈ P.carrier, ⟪facetOutNormal P F, y - boundaryCenter P⟫ ≤ facetOutOffset P F) :=
  (F.exists_unit_normal (boundaryCenter_mem_interior P)).choose_spec.choose_spec

private theorem facetOutNormal_orth_dir (P : ConvexPolytope 3) (F : P.Facet)
    {v : Euc 3} (hv : v ∈ (facetAffineSpan P F).direction) :
    ⟪facetOutNormal P F, v⟫ = 0 := by
  have hp := facetOutNormal_props P F
  rw [facetAffineSpan, direction_affineSpan] at hv
  have hsub : vectorSpan ℝ F.carrier ≤ (Submodule.span ℝ ({facetOutNormal P F} : Set (Euc 3)))ᗮ :=
      by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal]
    intro z hz
    rw [Submodule.mem_span_singleton] at hz
    obtain ⟨a, rfl⟩ := hz
    rw [real_inner_smul_left]
    have hxy : x -ᵥ y = (x - boundaryCenter P) - (y - boundaryCenter P) := by
      simp [vsub_eq_sub]
    change a * ⟪facetOutNormal P F, x -ᵥ y⟫ = 0
    rw [hxy, inner_sub_right, hp.2.2.1 x hx, hp.2.2.1 y hy, sub_self, mul_zero]
  have horth := hsub hv
  rw [Submodule.mem_orthogonal] at horth
  exact horth (facetOutNormal P F) (Submodule.subset_span (Set.mem_singleton _))

private theorem mem_facet_iff_outNormal_eq (P : ConvexPolytope 3) (F : P.Facet) {y : Euc 3}
    (hyP : y ∈ P.carrier) :
    y ∈ F.carrier ↔ ⟪facetOutNormal P F, y - boundaryCenter P⟫ = facetOutOffset P F := by
  have hp := facetOutNormal_props P F
  constructor
  · exact hp.2.2.1 y
  · intro heq
    have hdir : (facetAffineSpan P F).direction =
        (Submodule.span ℝ ({facetOutNormal P F} : Set (Euc 3)))ᗮ := by
      apply Submodule.eq_of_le_of_finrank_eq
      · intro v hv
        rw [Submodule.mem_orthogonal]
        intro z hz
        rw [Submodule.mem_span_singleton] at hz
        obtain ⟨a, rfl⟩ := hz
        rw [real_inner_smul_left, facetOutNormal_orth_dir P F hv, mul_zero]
      · have hdimF : Module.finrank ℝ (facetAffineSpan P F).direction = 2 := by
          rw [facetAffineSpan, direction_affineSpan]
          have := F.finrank_add_one; omega
        have hdimN : Module.finrank ℝ (Submodule.span ℝ ({facetOutNormal P F} : Set (Euc 3))) = 1 :=
          finrank_span_singleton (by intro h0; rw [h0, norm_zero] at hp; linarith)
        have hsum := Submodule.finrank_add_finrank_orthogonal
          (Submodule.span ℝ ({facetOutNormal P F} : Set (Euc 3)))
        rw [finrank_euclideanSpace_fin] at hsum
        omega
    have hy_aff : y ∈ facetAffineSpan P F := by
      obtain ⟨z₀, hz₀⟩ := F.nonempty
      have hz₀_aff : z₀ ∈ facetAffineSpan P F := subset_affineSpan ℝ F.carrier hz₀
      have hvsub : y -ᵥ z₀ ∈ (facetAffineSpan P F).direction := by
        rw [hdir, Submodule.mem_orthogonal]
        intro z hz
        rw [Submodule.mem_span_singleton] at hz
        obtain ⟨a, rfl⟩ := hz
        rw [real_inner_smul_left]
        have hsub : y -ᵥ z₀ = (y - boundaryCenter P) - (z₀ - boundaryCenter P) := by
          simp [vsub_eq_sub]
        rw [hsub, inner_sub_right, heq, hp.2.2.1 z₀ hz₀, sub_self, mul_zero]
      have hadd := AffineSubspace.vadd_mem_of_mem_direction hvsub hz₀_aff
      simpa [vsub_vadd] using hadd
    have hinter := (ExposedFace.ofFacet P F).inter_affineSpan_eq_self
    rw [ExposedFace.ofFacet_carrier, ← facetAffineSpan] at hinter
    exact hinter ▸ ⟨hyP, hy_aff⟩

private theorem mem_carrier_iff_forall_facets (P : ConvexPolytope 3) (y : Euc 3) :
    y ∈ P.carrier ↔ ∀ F : P.Facet,
      ⟪facetOutNormal P F, y - boundaryCenter P⟫ ≤ facetOutOffset P F := by
  refine ⟨fun hy F ↦ (facetOutNormal_props P F).2.2.2 y hy, fun hall ↦ ?_⟩
  by_contra hyP
  set c := boundaryCenter P
  have hc : c ∈ interior P.carrier := boundaryCenter_mem_interior P
  have hyc : y ≠ c := fun h ↦ hyP (h ▸ interior_subset hc)
  have hg_pos : 0 < gauge (polytopeGaugeSet P c) (y - c) :=
    gauge_polytopeGaugeSet_pos P hc (sub_ne_zero.mpr hyc)
  have hg_gt : 1 < gauge (polytopeGaugeSet P c) (y - c) := by
    by_contra hle; push Not at hle
    have hconv : Convex ℝ (polytopeGaugeSet P c) := P.convex.translate_preimage_right c
    have hnhds : polytopeGaugeSet P c ∈ 𝓝 (0 : Euc 3) :=
      (continuous_const_add c).continuousAt.preimage_mem_nhds
        (by simpa using mem_interior_iff_mem_nhds.mp hc)
    have hmem : y - c ∈ closure (polytopeGaugeSet P c) :=
      (gauge_le_one_iff_mem_closure hconv hnhds).mp hle
    have hclosed : IsClosed (polytopeGaugeSet P c) := P.isClosed.preimage (continuous_const_add c)
    rw [hclosed.closure_eq] at hmem
    have hy_in : c + (y - c) ∈ P.carrier := hmem
    rw [add_sub_cancel] at hy_in
    exact hyP hy_in
  let z : Euc 3 := radialBoundaryInv P c y
  have hz_fr : z ∈ frontier P.carrier := radialBoundaryInv_mem_frontier P hc hyc
  rw [P.frontier_eq_biUnion_facets] at hz_fr
  obtain ⟨F, _, hzF⟩ := Set.mem_iUnion₂.mp hz_fr
  have hp := facetOutNormal_props P F
  have h_eq : ⟪facetOutNormal P F, z - c⟫ = facetOutOffset P F := hp.2.2.1 z hzF
  have hzc : z - c = (gauge (polytopeGaugeSet P c) (y - c))⁻¹ • (y - c) := by
    dsimp only [z, radialBoundaryInv]; abel
  rw [hzc, real_inner_smul_right] at h_eq
  have h_le := hall F
  have hmul : facetOutOffset P F * gauge (polytopeGaugeSet P c) (y - c) =
      ⟪facetOutNormal P F, y - c⟫ := by
    rw [← h_eq]; field_simp [hg_pos.ne']
  nlinarith [hp.2.1]

private theorem affineSubspace_eq_of_direction_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {s₁ s₂ : AffineSubspace ℝ V} (hdir : s₁.direction = s₂.direction)
    (hne : ∃ x, x ∈ s₁ ∧ x ∈ s₂) : s₁ = s₂ := by
  obtain ⟨x₀, hx₁, hx₂⟩ := hne
  apply le_antisymm
  · intro q hq
    have hsub : q -ᵥ x₀ ∈ s₂.direction := hdir ▸ AffineSubspace.vsub_mem_direction hq hx₁
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hsub hx₂
  · intro q hq
    have hsub : q -ᵥ x₀ ∈ s₁.direction := hdir.symm ▸ AffineSubspace.vsub_mem_direction hq hx₂
    simpa [vsub_vadd] using AffineSubspace.vadd_mem_of_mem_direction hsub hx₁

private theorem distinct_facets_inter_eq_segment (P : ConvexPolytope 3) {F G : P.Facet}
    {u v : P.Vertex} (hFG : F ≠ G) (huv : u ≠ v)
    (huF : u.1 ∈ F.carrier) (hvF : v.1 ∈ F.carrier)
    (huG : u.1 ∈ G.carrier) (hvG : v.1 ∈ G.carrier) :
    F.carrier ∩ G.carrier = segment ℝ u.1 v.1 := by
  have hpF := facetOutNormal_props P F
  have hpG := facetOutNormal_props P G
  have hnF_ne_nG : facetOutNormal P F ≠ facetOutNormal P G := by
    intro hne
    have hoff : facetOutOffset P F = facetOutOffset P G := by
      rw [← hpF.2.2.1 u.1 huF, ← hpG.2.2.1 u.1 huG, hne]
    have hcar : F.carrier = G.carrier := by
      ext z; constructor
      · intro hz
        exact (mem_facet_iff_outNormal_eq P G (F.subset_carrier hz)).mpr
          (by rw [← hne, ← hoff]; exact hpF.2.2.1 z hz)
      · intro hz
        exact (mem_facet_iff_outNormal_eq P F (G.subset_carrier hz)).mpr
          (by rw [hne, hoff]; exact hpG.2.2.1 z hz)
    exact hFG (ConvexPolytope.Facet.ext hcar)
  have hli : LinearIndependent ℝ ![facetOutNormal P F, facetOutNormal P G] := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
    by_contra hnot; push Not at hnot
    have hg1_ne : g 1 ≠ 0 := by
      intro hg1; rw [hg1, zero_smul, add_zero] at hg
      have hg0 : g 0 = 0 := (smul_eq_zero.mp hg).resolve_right
        (by intro h0; rw [h0, norm_zero] at hpF; linarith)
      obtain ⟨i, hi⟩ := hnot; fin_cases i <;> [exact hi hg0; exact hi hg1]
    have hpar : facetOutNormal P G = (-(g 0 / g 1)) • facetOutNormal P F := by
      have h1 : g 1 • facetOutNormal P G = (-g 0) • facetOutNormal P F := by
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hg
      have := congrArg ((g 1)⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hg1_ne, one_smul, smul_smul] at this
      simpa [div_eq_mul_inv, mul_comm, neg_mul] using this
    have hnorm : |-(g 0 / g 1)| = 1 := by
      have := congrArg norm hpar
      rw [hpG.1, norm_smul, Real.norm_eq_abs, hpF.1, mul_one] at this; exact this.symm
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hnorm with h1 | hm1
    · rw [h1, one_smul] at hpar; exact hnF_ne_nG hpar.symm
    · rw [hm1, neg_one_smul] at hpar
      have hneg := hpG.2.2.1 u.1 huG
      rw [hpar, inner_neg_left, hpF.2.2.1 u.1 huF] at hneg
      linarith [hpF.2.1, hpG.2.1]
  have hdir_le : (Submodule.span ℝ ({facetOutNormal P F, facetOutNormal P G} : Set (Euc 3)))ᗮ ≤
      ℝ ∙ (v.1 - u.1) := by
    have hvu_mem : v.1 - u.1 ∈
        (Submodule.span ℝ ({facetOutNormal P F, facetOutNormal P G} : Set (Euc 3)))ᗮ := by
      rw [Submodule.mem_orthogonal]; intro w hw
      have hle_sp : Submodule.span ℝ ({facetOutNormal P F, facetOutNormal P G} : Set (Euc 3)) ≤
          (Submodule.span ℝ ({v.1 - u.1} : Set (Euc 3)))ᗮ := by
        rw [Submodule.span_le]; rintro q (rfl | rfl)
        · rw [SetLike.mem_coe, Submodule.mem_orthogonal]; intro r hr
          rw [Submodule.mem_span_singleton] at hr; obtain ⟨α, rfl⟩ := hr
          rw [real_inner_smul_left, real_inner_comm,
            show v.1 - u.1 = (v.1 - boundaryCenter P) - (u.1 - boundaryCenter P) by abel,
            inner_sub_right, hpF.2.2.1 v.1 hvF, hpF.2.2.1 u.1 huF, sub_self, mul_zero]
        · rw [SetLike.mem_coe, Submodule.mem_orthogonal]; intro r hr
          rw [Submodule.mem_span_singleton] at hr; obtain ⟨α, rfl⟩ := hr
          rw [real_inner_smul_left, real_inner_comm,
            show v.1 - u.1 = (v.1 - boundaryCenter P) - (u.1 - boundaryCenter P) by abel,
            inner_sub_right, hpG.2.2.1 v.1 hvG, hpG.2.2.1 u.1 huG, sub_self, mul_zero]
      have horth := hle_sp hw; rw [Submodule.mem_orthogonal] at horth
      exact (real_inner_comm _ _).trans
        (horth (v.1 - u.1) (Submodule.subset_span (Set.mem_singleton _)))
    have hspan_le : ℝ ∙ (v.1 - u.1) ≤
        (Submodule.span ℝ ({facetOutNormal P F, facetOutNormal P G} : Set (Euc 3)))ᗮ :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvu_mem)
    refine (Submodule.eq_of_le_of_finrank_eq hspan_le ?_).symm.le
    have hdim1 : Module.finrank ℝ (ℝ ∙ (v.1 - u.1)) = 1 :=
      finrank_span_singleton (sub_ne_zero.mpr (Subtype.val_injective.ne huv.symm))
    have hdim2 : Module.finrank ℝ
        (Submodule.span ℝ ({facetOutNormal P F, facetOutNormal P G} : Set (Euc 3))) = 2 := by
      have hr : Set.range ![facetOutNormal P F, facetOutNormal P G] =
          {facetOutNormal P F, facetOutNormal P G} := by
        ext x; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff,
          Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, eq_comm]
      rw [← hr, finrank_span_eq_card hli, Fintype.card_fin]
    have hsum := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℝ ({facetOutNormal P F, facetOutNormal P G} : Set (Euc 3)))
    rw [finrank_euclideanSpace_fin] at hsum; omega
  refine Set.Subset.antisymm ?_ (Set.subset_inter
    (F.convex.segment_subset huF hvF) (G.convex.segment_subset huG hvG))
  intro z ⟨hzF, hzG⟩
  have hzu_mem : z - u.1 ∈
      (Submodule.span ℝ ({facetOutNormal P F, facetOutNormal P G} : Set (Euc 3)))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro w hw
    have hle_sp : Submodule.span ℝ ({facetOutNormal P F, facetOutNormal P G} : Set (Euc 3)) ≤
        (Submodule.span ℝ ({z - u.1} : Set (Euc 3)))ᗮ := by
      rw [Submodule.span_le]; rintro q (rfl | rfl)
      · rw [SetLike.mem_coe, Submodule.mem_orthogonal]; intro r hr
        rw [Submodule.mem_span_singleton] at hr; obtain ⟨α, rfl⟩ := hr
        rw [real_inner_smul_left, real_inner_comm,
          show z - u.1 = (z - boundaryCenter P) - (u.1 - boundaryCenter P) by abel,
          inner_sub_right, hpF.2.2.1 z hzF, hpF.2.2.1 u.1 huF, sub_self, mul_zero]
      · rw [SetLike.mem_coe, Submodule.mem_orthogonal]; intro r hr
        rw [Submodule.mem_span_singleton] at hr; obtain ⟨α, rfl⟩ := hr
        rw [real_inner_smul_left, real_inner_comm,
          show z - u.1 = (z - boundaryCenter P) - (u.1 - boundaryCenter P) by abel,
          inner_sub_right, hpG.2.2.1 z hzG, hpG.2.2.1 u.1 huG, sub_self, mul_zero]
    have horth := hle_sp hw; rw [Submodule.mem_orthogonal] at horth
    exact (real_inner_comm _ _).trans
      (horth (z - u.1) (Submodule.subset_span (Set.mem_singleton _)))
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hdir_le hzu_mem)
  have hz_eq : z = (1 - t) • u.1 + t • v.1 := by
    have : z = u.1 + t • (v.1 - u.1) := by rw [ht]; abel
    rw [this]; module
  have hzP : (1 - t) • u.1 + t • v.1 ∈ P.carrier := hz_eq ▸ F.subset_carrier hzF
  have ht0 : 0 ≤ t := by
    by_contra hlt; push Not at hlt
    have hu_open : u.1 ∈ openSegment ℝ ((1 - t) • u.1 + t • v.1) v.1 := by
      refine ⟨1 / (1 - t), (-t) / (1 - t), div_pos zero_lt_one (by linarith),
        div_pos (by linarith) (by linarith), ?_, ?_⟩
      · field_simp [show (1 - t : ℝ) ≠ 0 by linarith]; ring
      · have hne : (1 - t : ℝ) ≠ 0 := by linarith
        rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul,
          show 1 / (1 - t) * (1 - t) = 1 by field_simp [hne],
          show 1 / (1 - t) * t + (-t) / (1 - t) = 0 by field_simp [hne]; ring,
          one_smul, zero_smul, add_zero]
    exact huv (Subtype.ext (u.2.2 v.2.1 hzP
      (openSegment_symm ℝ ((1 - t) • u.1 + t • v.1) v.1 ▸ hu_open)).symm)
  have ht1 : t ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hv_open : v.1 ∈ openSegment ℝ u.1 ((1 - t) • u.1 + t • v.1) := by
      refine ⟨(t - 1) / t, 1 / t, div_pos (by linarith) (by linarith),
        div_pos zero_lt_one (by linarith), ?_, ?_⟩
      · field_simp [show (t : ℝ) ≠ 0 by linarith]; ring
      · have hne : (t : ℝ) ≠ 0 := by linarith
        rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul,
          show (t - 1) / t + 1 / t * (1 - t) = 0 by field_simp [hne]; ring,
          show 1 / t * t = 1 by field_simp [hne], zero_smul, one_smul, zero_add]
    exact huv (Subtype.ext (v.2.2 u.2.1 hzP hv_open))
  exact ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, hz_eq.symm⟩

private theorem distinct_facets_shared_vertices_adj (P : ConvexPolytope 3) {F G : P.Facet}
    {u v : P.Vertex} (hFG : F ≠ G) (huv : u ≠ v)
    (huF : u.1 ∈ F.carrier) (hvF : v.1 ∈ F.carrier)
    (huG : u.1 ∈ G.carrier) (hvG : v.1 ∈ G.carrier) :
    P.oneSkeleton.Adj u v := by
  have hFG_eq := distinct_facets_inter_eq_segment P hFG huv huF hvF huG hvG
  have hpF := facetOutNormal_props P F
  have hpG := facetOutNormal_props P G
  refine ⟨huv, fun _ ↦ ?_⟩
  refine ⟨InnerProductSpace.toDual ℝ (Euc 3) (facetOutNormal P F + facetOutNormal P G), ?_⟩
  rw [← hFG_eq]; ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
  have hsub : ∀ x, ⟪facetOutNormal P F + facetOutNormal P G, x⟫ =
      ⟪facetOutNormal P F, x - boundaryCenter P⟫ +
      ⟪facetOutNormal P G, x - boundaryCenter P⟫ +
      ⟪facetOutNormal P F + facetOutNormal P G, boundaryCenter P⟫ := fun x ↦ by
    rw [inner_add_left, inner_sub_right, inner_sub_right, inner_add_left]; ring
  constructor
  · rintro ⟨hzF, hzG⟩
    refine ⟨F.subset_carrier hzF, fun w hw ↦ ?_⟩
    change ⟪facetOutNormal P F + facetOutNormal P G, w⟫ ≤
      ⟪facetOutNormal P F + facetOutNormal P G, z⟫
    rw [hsub w, hsub z, hpF.2.2.1 z hzF, hpG.2.2.1 z hzG]
    linarith [hpF.2.2.2 w hw, hpG.2.2.2 w hw]
  · rintro ⟨hzP, hmax⟩
    have hge := hmax u.1 u.2.1
    change ⟪facetOutNormal P F + facetOutNormal P G, u.1⟫ ≤
      ⟪facetOutNormal P F + facetOutNormal P G, z⟫ at hge
    rw [hsub u.1, hsub z, hpF.2.2.1 u.1 huF, hpG.2.2.1 u.1 huG] at hge
    exact ⟨(mem_facet_iff_outNormal_eq P F hzP).mpr
      (by linarith [hpF.2.2.2 z hzP, hpG.2.2.2 z hzP]),
      (mem_facet_iff_outNormal_eq P G hzP).mpr (by linarith [hpF.2.2.2 z hzP, hpG.2.2.2 z hzP])⟩

/-- Reflection `y ↦ (y₀, s * y₁)` on `Euc 2` used to align every facet chart with the outward
normal of `∂P`. -/
private def orientEuc2 (s : ℝ) (x : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![x.ofLp 0, s * x.ofLp 1]

private theorem orientEuc2_involutive {s : ℝ} (hs : s ^ 2 = 1) (x : Euc 2) :
    orientEuc2 s (orientEuc2 s x) = x := by
  ext i; fin_cases i
  · simp [orientEuc2]
  · simp [orientEuc2]; rw [← mul_assoc, ← sq, hs, one_mul]

-- tier: T1
private theorem orientEuc2_add (s : ℝ) (x y : Euc 2) :
    orientEuc2 s (x + y) = orientEuc2 s x + orientEuc2 s y := by
  ext i; fin_cases i
  · simp [orientEuc2]
  · simp [orientEuc2]; ring

-- tier: T1
private theorem orientEuc2_sub (s : ℝ) (x y : Euc 2) :
    orientEuc2 s (x - y) = orientEuc2 s x - orientEuc2 s y := by
  ext i; fin_cases i
  · simp [orientEuc2]
  · simp [orientEuc2]; ring

-- tier: T1
private theorem orientEuc2_smul (s a : ℝ) (x : Euc 2) :
    orientEuc2 s (a • x) = a • orientEuc2 s x := by
  ext i; fin_cases i
  · simp [orientEuc2]
  · simp [orientEuc2]; ring

private theorem orientEuc2_sum {ι : Type*} (s : ℝ) (t : Finset ι) (f : ι → Euc 2) :
    orientEuc2 s (∑ i ∈ t, f i) = ∑ i ∈ t, orientEuc2 s (f i) := by
  induction t using Finset.cons_induction with
  | empty => ext i; fin_cases i <;> simp [orientEuc2]
  | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, orientEuc2_add, ih]

-- tier: T1
private theorem norm_orientEuc2 {s : ℝ} (hs : s ^ 2 = 1) (x : Euc 2) :
    ‖orientEuc2 s x‖ = ‖x‖ := by
  have hsq : ‖orientEuc2 s x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_euc2, norm_sq_euc2]
    simp only [orientEuc2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : (s * x.ofLp 1) ^ 2 = s ^ 2 * x.ofLp 1 ^ 2 := by ring
    rw [h1, hs, one_mul]
  nlinarith [norm_nonneg (orientEuc2 s x), norm_nonneg x]

-- tier: T1
private theorem det2_orientEuc2 (s : ℝ) (u v : Euc 2) :
    det2 (orientEuc2 s u) (orientEuc2 s v) = s * det2 u v := by
  simp only [det2, orientEuc2, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private def euc2Std (j : Fin 2) : Euc 2 :=
  WithLp.toLp 2 (if j = 0 then ![1, 0] else ![0, 1])

private def facetBasisVec (P : ConvexPolytope 3) (F : P.Facet) (j : Fin 2) : Euc 3 :=
  ((facetCoordIso P (by decide) F).symm (euc2Std j) : Euc 3)

private def facetSign (P : ConvexPolytope 3) (F : P.Facet) : ℝ :=
  if 0 < ⟪cross3 (facetBasisVec P F 0) (facetBasisVec P F 1), facetOutNormal P F⟫ then 1 else -1

private theorem facetSign_sq (P : ConvexPolytope 3) (F : P.Facet) :
    (facetSign P F) ^ 2 = 1 := by
  unfold facetSign; split_ifs <;> norm_num

private theorem facetBasisVec_orthonormal_cross (P : ConvexPolytope 3) (F : P.Facet) :
    facetSign P F • cross3 (facetBasisVec P F 0) (facetBasisVec P F 1) = facetOutNormal P F := by
  set e₀ := facetBasisVec P F 0
  set e₁ := facetBasisVec P F 1
  set n := facetOutNormal P F
  have hsingle_norm : ∀ j : Fin 2, ‖euc2Std j‖ = 1 := fun j ↦ by
    have hsq : ‖euc2Std j‖ ^ 2 = 1 ^ 2 := by
      rw [norm_sq_euc2]; fin_cases j <;> simp [euc2Std]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have he₀ : ‖e₀‖ = 1 := by
    dsimp [e₀, facetBasisVec]
    rw [Submodule.norm_coe, LinearIsometryEquiv.norm_map, hsingle_norm]
  have he₁ : ‖e₁‖ = 1 := by
    dsimp [e₁, facetBasisVec]
    rw [Submodule.norm_coe, LinearIsometryEquiv.norm_map, hsingle_norm]
  have h01 : ⟪e₀, e₁⟫ = 0 := by
    dsimp [e₀, e₁, facetBasisVec]
    change ⟪(facetCoordIso P (by decide) F).symm (euc2Std 0),
      (facetCoordIso P (by decide) F).symm (euc2Std 1)⟫ = 0
    rw [LinearIsometryEquiv.inner_map_map, inner_euc2]
    simp [euc2Std]
  have h0n : ⟪e₀, n⟫ = 0 := by
    rw [real_inner_comm]
    exact facetOutNormal_orth_dir P F ((facetCoordIso P (by decide) F).symm _).2
  have h1n : ⟪e₁, n⟫ = 0 := by
    rw [real_inner_comm]
    exact facetOutNormal_orth_dir P F ((facetCoordIso P (by decide) F).symm _).2
  obtain ⟨hsgn, heq⟩ := cross3_eq_of_orthonormal he₀ he₁ (facetOutNormal_props P F).1 h01 h0n h1n
  rcases hsgn with h1 | hm1
  · have h1' : ⟪cross3 (facetBasisVec P F 0) (facetBasisVec P F 1), facetOutNormal P F⟫ = 1 := h1
    have hs : facetSign P F = 1 := by unfold facetSign; rw [h1']; norm_num
    rw [hs, one_smul, heq, h1, one_smul]
  · have hm1' : ⟪cross3 (facetBasisVec P F 0) (facetBasisVec P F 1), facetOutNormal P F⟫ = -1 := hm1
    have hs : facetSign P F = -1 := by unfold facetSign; rw [hm1']; norm_num
    rw [hs, heq, hm1, smul_smul, show (-1 : ℝ) * -1 = 1 by norm_num, one_smul]

private def ofacetToModel (P : ConvexPolytope 3) (F : P.Facet) (z : Euc 3) : Euc 2 :=
  orientEuc2 (facetSign P F) (facetToModel P (by decide) F z)

private def omodelToFacet (P : ConvexPolytope 3) (F : P.Facet) (y : Euc 2) : Euc 3 :=
  modelToFacet P (by decide) F (orientEuc2 (facetSign P F) y)

private theorem omodelToFacet_ofacetToModel (P : ConvexPolytope 3) (F : P.Facet) {z : Euc 3}
    (hz : z ∈ facetAffineSpan P F) :
    omodelToFacet P F (ofacetToModel P F z) = z := by
  dsimp only [omodelToFacet, ofacetToModel]
  rw [orientEuc2_involutive (facetSign_sq P F)]
  exact modelToFacet_facetToModel P (by decide) F hz

private theorem ofacetToModel_omodelToFacet (P : ConvexPolytope 3) (F : P.Facet) (y : Euc 2) :
    ofacetToModel P F (omodelToFacet P F y) = y := by
  dsimp only [ofacetToModel, omodelToFacet]
  have hmem : modelToFacet P (by decide) F (orientEuc2 (facetSign P F) y) -ᵥ
      (facetBasepoint P F : Euc 3) ∈ (facetAffineSpan P F).direction := by
    change (((facetCoordIso P (by decide) F).symm _ : Euc 3) + _) - _ ∈ _
    rw [add_sub_cancel_right]
    exact ((facetCoordIso P (by decide) F).symm _).2
  have hftm : facetToModel P (by decide) F
      (modelToFacet P (by decide) F (orientEuc2 (facetSign P F) y)) =
      orientEuc2 (facetSign P F) y := by
    dsimp only [facetToModel]
    rw [dite_eq_left hmem]
    have hsub : (⟨modelToFacet P (by decide) F (orientEuc2 (facetSign P F) y) -ᵥ
        (facetBasepoint P F : Euc 3), hmem⟩ : (facetAffineSpan P F).direction) =
        (facetCoordIso P (by decide) F).symm (orientEuc2 (facetSign P F) y) := by
      apply Subtype.ext
      change (((facetCoordIso P (by decide) F).symm _ : Euc 3) + _) - _ = _
      exact add_sub_cancel_right _ _
    rw [hsub, (facetCoordIso P (by decide) F).apply_symm_apply]
  rw [hftm, orientEuc2_involutive (facetSign_sq P F)]

private theorem norm_omodelToFacet_sub (P : ConvexPolytope 3) (F : P.Facet) (y₁ y₂ : Euc 2) :
    ‖omodelToFacet P F y₁ - omodelToFacet P F y₂‖ = ‖y₁ - y₂‖ := by
  dsimp only [omodelToFacet, modelToFacet]
  rw [add_sub_add_right_eq_sub, ← Submodule.coe_sub, Submodule.norm_coe, ← map_sub,
    LinearIsometryEquiv.norm_map, ← orientEuc2_sub, norm_orientEuc2 (facetSign_sq P F)]

private theorem omodelToFacet_sub_eq_lin (P : ConvexPolytope 3) (F : P.Facet) (y₁ y₂ : Euc 2) :
    omodelToFacet P F y₁ - omodelToFacet P F y₂ =
      (y₁.ofLp 0 - y₂.ofLp 0) • facetBasisVec P F 0 +
        (facetSign P F * (y₁.ofLp 1 - y₂.ofLp 1)) • facetBasisVec P F 1 := by
  set u := orientEuc2 (facetSign P F) (y₁ - y₂)
  have hu_exp : u = (u.ofLp 0) • euc2Std 0 + (u.ofLp 1) • euc2Std 1 := by
    ext i; fin_cases i <;> simp [euc2Std]
  have h1 : omodelToFacet P F y₁ - omodelToFacet P F y₂ =
      ((facetCoordIso P (by decide) F).symm u : Euc 3) := by
    dsimp only [omodelToFacet, modelToFacet, u]
    rw [add_sub_add_right_eq_sub, ← Submodule.coe_sub, ← map_sub, ← orientEuc2_sub]
  rw [h1, hu_exp, map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower,
    Submodule.coe_smul_of_tower]
  dsimp only [u, orientEuc2, facetBasisVec]
  simp [PiLp.sub_apply]

private theorem cross3_omodelToFacet_sub (P : ConvexPolytope 3) (F : P.Facet) (y₀ y₁ y₂ : Euc 2) :
    cross3 (omodelToFacet P F y₁ - omodelToFacet P F y₀)
        (omodelToFacet P F y₂ - omodelToFacet P F y₀) =
      det2 (y₁ - y₀) (y₂ - y₀) • facetOutNormal P F := by
  rw [omodelToFacet_sub_eq_lin, omodelToFacet_sub_eq_lin]
  set a0 := y₁.ofLp 0 - y₀.ofLp 0
  set a1 := y₁.ofLp 1 - y₀.ofLp 1
  set b0 := y₂.ofLp 0 - y₀.ofLp 0
  set b1 := y₂.ofLp 1 - y₀.ofLp 1
  set s := facetSign P F
  set e₀ := facetBasisVec P F 0
  set e₁ := facetBasisVec P F 1
  have hanti : cross3 e₁ e₀ = -cross3 e₀ e₁ := by
    ext i; fin_cases i <;> simp [cross3] <;> ring
  rw [cross3_add_left, cross3_add_right, cross3_add_right,
    cross3_smul_left, cross3_smul_right, cross3_smul_left, cross3_smul_right,
    cross3_smul_left, cross3_smul_right, cross3_smul_left, cross3_smul_right,
    cross3_self, cross3_self, smul_zero, smul_zero, smul_zero, smul_zero, zero_add, add_zero,
    hanti, smul_neg, smul_neg, ← facetBasisVec_orthonormal_cross P F, smul_smul, smul_smul,
    smul_smul, ← sub_eq_add_neg, ← sub_smul]
  congr 1
  simp only [det2, PiLp.sub_apply, a0, a1, b0, b1, s]
  ring

private def initPerm (P : ConvexPolytope 3) (c : PullingCellType P) : Equiv.Perm (Fin 3) :=
  let σ := pullingCellSimplex P (le_refl 3) c
  let s := facetSign P c.1.1
  if 0 < det2 (orientEuc2 s (σ.vertex 1) - orientEuc2 s (σ.vertex 0))
      (orientEuc2 s (σ.vertex 2) - orientEuc2 s (σ.vertex 0))
  then 1
  else Equiv.swap 1 2

private def initSimplex (P : ConvexPolytope 3) (c : PullingCellType P) : EuclideanSimplex 3 where
  one_le_dim := by decide
  vertex i := orientEuc2 (facetSign P c.1.1)
    ((pullingCellSimplex P (le_refl 3) c).vertex (initPerm P c i))
  affineIndependent := by
    set σ := pullingCellSimplex P (le_refl 3) c
    set s := facetSign P c.1.1
    have hind1 : AffineIndependent ℝ (σ.vertex ∘ initPerm P c) :=
      σ.affineIndependent.comp_embedding (initPerm P c).toEmbedding
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3), Fintype.linearIndependent_iff]
    intro g hg
    have hg0 : ∑ i : {x : Fin 3 // x ≠ 0},
        g i • (σ.vertex (initPerm P c i.1) -ᵥ σ.vertex (initPerm P c 0)) = 0 := by
      have h1 : orientEuc2 s (∑ i : {x : Fin 3 // x ≠ 0},
          g i • (σ.vertex (initPerm P c i.1) -ᵥ σ.vertex (initPerm P c 0))) = 0 := by
        rw [orientEuc2_sum]
        have hcongr : ∀ i : {x : Fin 3 // x ≠ 0},
            orientEuc2 s (g i • (σ.vertex (initPerm P c i.1) -ᵥ σ.vertex (initPerm P c 0))) =
            g i • (orientEuc2 s (σ.vertex (initPerm P c i.1)) -ᵥ
              orientEuc2 s (σ.vertex (initPerm P c 0))) := fun i ↦ by
          rw [vsub_eq_sub, vsub_eq_sub, orientEuc2_smul, orientEuc2_sub]
        simp_rw [hcongr]
        exact hg
      have h2 := congrArg (orientEuc2 s) h1
      rw [orientEuc2_involutive (facetSign_sq P c.1.1)] at h2
      have h0 : orientEuc2 s 0 = 0 := by ext j; fin_cases j <;> simp [orientEuc2]
      exact h2.trans h0
    exact (Fintype.linearIndependent_iff.mp
      ((affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)).mp hind1)) g hg0

private def initVertex (P : ConvexPolytope 3) (c : PullingCellType P) (i : Fin 3) : P.Vertex :=
  pullingCellVertex P (by decide) c (initPerm P c i)

private def initChart (P : ConvexPolytope 3) (c : PullingCellType P) (y : Euc 2) :
    BoundaryPoint P :=
  pullingCellChart P (le_refl 3) c (orientEuc2 (facetSign P c.1.1) y)

private theorem initSimplex_vertex_eq (P : ConvexPolytope 3) (c : PullingCellType P) (i : Fin 3) :
    (initSimplex P c).vertex i = ofacetToModel P c.1.1 (initVertex P c i).1 := rfl

private theorem omodelToFacet_initSimplex_vertex (P : ConvexPolytope 3) (c : PullingCellType P)
    (i : Fin 3) :
    omodelToFacet P c.1.1 ((initSimplex P c).vertex i) = (initVertex P c i).1 := by
  dsimp only [initSimplex, omodelToFacet, initVertex]
  rw [orientEuc2_involutive (facetSign_sq P c.1.1)]
  exact modelToFacet_pullingCellSimplex_vertex P (le_refl 3) c (initPerm P c i)

private theorem initBaryCoord_eq (P : ConvexPolytope 3) (c : PullingCellType P) (i : Fin 3)
    (y : Euc 2) :
    baryCoord (initSimplex P c) i y =
      baryCoord (pullingCellSimplex P (le_refl 3) c) (initPerm P c i)
        (orientEuc2 (facetSign P c.1.1) y) := by
  set σ := pullingCellSimplex P (le_refl 3) c
  set s := facetSign P c.1.1
  set π := initPerm P c
  let w : Fin 3 → ℝ := fun j ↦ baryCoord σ (π j) (orientEuc2 s y)
  have hw1 : ∑ j : Fin 3, w j = 1 :=
    (Equiv.sum_comp π (fun k ↦ baryCoord σ k (orientEuc2 s y))).trans
      (sum_baryCoord_eq_one σ (orientEuc2 s y))
  have hy_eq : y = ∑ j : Fin 3, w j • (initSimplex P c).vertex j := by
    have h1 := sum_baryCoord_smul_vertex σ (orientEuc2 s y)
    have h2 : ∑ j : Fin 3, w j • σ.vertex (π j) = orientEuc2 s y :=
      (Equiv.sum_comp π (fun k ↦ baryCoord σ k (orientEuc2 s y) • σ.vertex k)).trans h1
    have h3 := congrArg (orientEuc2 s) h2
    rw [orientEuc2_involutive (facetSign_sq P c.1.1), orientEuc2_sum] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact orientEuc2_smul s (w j) (σ.vertex (π j))
  conv_lhs => rw [hy_eq]
  exact baryCoord_combination (initSimplex P c) hw1 i

private theorem initSimplex_mem_carrier_iff (P : ConvexPolytope 3) (c : PullingCellType P)
    (y : Euc 2) :
    y ∈ (initSimplex P c).carrier ↔
      orientEuc2 (facetSign P c.1.1) y ∈ (pullingCellSimplex P (le_refl 3) c).carrier := by
  rw [mem_carrier_iff_baryCoord_nonneg, mem_carrier_iff_baryCoord_nonneg]
  simp_rw [initBaryCoord_eq]
  exact ⟨fun h j ↦ by simpa using h ((initPerm P c).symm j), fun h i ↦ h _⟩

private theorem initSimplex_mem_openCarrier_iff (P : ConvexPolytope 3) (c : PullingCellType P)
    (y : Euc 2) :
    y ∈ (initSimplex P c).openCarrier ↔
      orientEuc2 (facetSign P c.1.1) y ∈ (pullingCellSimplex P (le_refl 3) c).openCarrier := by
  rw [mem_openCarrier_iff_baryCoord_pos, mem_openCarrier_iff_baryCoord_pos]
  simp_rw [initBaryCoord_eq]
  exact ⟨fun h j ↦ by simpa using h ((initPerm P c).symm j), fun h i ↦ h _⟩

private theorem initPosOrient (P : ConvexPolytope 3) (c : PullingCellType P) :
    0 < det2 ((initSimplex P c).vertex 1 - (initSimplex P c).vertex 0)
      ((initSimplex P c).vertex 2 - (initSimplex P c).vertex 0) := by
  set σ := pullingCellSimplex P (le_refl 3) c
  set s := facetSign P c.1.1
  have hne0 : det2 (orientEuc2 s (σ.vertex 1) - orientEuc2 s (σ.vertex 0))
      (orientEuc2 s (σ.vertex 2) - orientEuc2 s (σ.vertex 0)) ≠ 0 := by
    rw [← orientEuc2_sub, ← orientEuc2_sub, det2_orientEuc2]
    have hdet_ne : det2 (σ.vertex 1 - σ.vertex 0) (σ.vertex 2 - σ.vertex 0) ≠ 0 := by
      intro h0
      have hli := Fintype.linearIndependent_iff.mp
        ((affineIndependent_iff_linearIndependent_vsub ℝ σ.vertex
          (0 : Fin 3)).mp σ.affineIndependent)
      set u := σ.vertex 1 - σ.vertex 0
      set w := σ.vertex 2 - σ.vertex 0
      have hfin2 : ∀ g : {x : Fin 3 // x ≠ 0} → ℝ,
          ∑ i : {x : Fin 3 // x ≠ 0}, g i • (σ.vertex i.1 -ᵥ σ.vertex 0) =
            g ⟨1, by decide⟩ • u + g ⟨2, by decide⟩ • w := fun g ↦ by
        have h1 : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
            {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
        rw [h1, Finset.sum_pair (by decide)]
        rfl
      by_cases hu0 : u.ofLp 0 = 0
      · by_cases hu1 : u.ofLp 1 = 0
        · have hu_zero : u = 0 := by ext i; fin_cases i <;> assumption
          exact σ.vertex_injective.ne (by decide : (1 : Fin 3) ≠ 0) (sub_eq_zero.mp hu_zero)
        · let g : {x : Fin 3 // x ≠ 0} → ℝ := fun i ↦ if i.1 = 1 then -w.ofLp 1 else u.ofLp 1
          have hg0 : g ⟨1, by decide⟩ • u + g ⟨2, by decide⟩ • w = 0 := by
            ext i; fin_cases i
            · simp [g]; simp [det2] at h0; linarith
            · simp [g]; ring
          have := hli g (by rw [hfin2]; exact hg0) ⟨2, by decide⟩
          simp [g] at this; exact hu1 this
      · let g : {x : Fin 3 // x ≠ 0} → ℝ := fun i ↦ if i.1 = 1 then -w.ofLp 0 else u.ofLp 0
        have hg0 : g ⟨1, by decide⟩ • u + g ⟨2, by decide⟩ • w = 0 := by
          ext i; fin_cases i
          · simp [g]; ring
          · simp [g]; simp [det2] at h0; linarith
        have := hli g (by rw [hfin2]; exact hg0) ⟨2, by decide⟩
        simp [g] at this; exact hu0 this
    have hs_ne : s ≠ 0 := by
      intro h0
      have hsq : s ^ 2 = 1 := facetSign_sq P c.1.1
      rw [h0] at hsq; norm_num at hsq
    exact mul_ne_zero hs_ne hdet_ne
  dsimp only [initSimplex, initPerm]
  split_ifs with hpos
  · simpa using hpos
  · have hlt : det2 (orientEuc2 s (σ.vertex 1) - orientEuc2 s (σ.vertex 0))
        (orientEuc2 s (σ.vertex 2) - orientEuc2 s (σ.vertex 0)) < 0 :=
      lt_of_le_of_ne (not_lt.mp hpos) hne0
    have hsw0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
    have hsw1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
    have hsw2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide
    rw [hsw0, hsw1, hsw2]
    have hswap : det2 (orientEuc2 s (σ.vertex 2) - orientEuc2 s (σ.vertex 0))
        (orientEuc2 s (σ.vertex 1) - orientEuc2 s (σ.vertex 0)) =
        -det2 (orientEuc2 s (σ.vertex 1) - orientEuc2 s (σ.vertex 0))
          (orientEuc2 s (σ.vertex 2) - orientEuc2 s (σ.vertex 0)) := by
      simp [det2]; ring
    rw [hswap]; linarith

private theorem initPosOrient_side (P : ConvexPolytope 3) (c : PullingCellType P) (k : Fin 3) :
    0 < det2 ((initSimplex P c).vertex (prev3 k) - (initSimplex P c).vertex (next3 k))
      ((initSimplex P c).vertex k - (initSimplex P c).vertex (next3 k)) := by
  have h := initPosOrient P c
  fin_cases k
  · have : det2 ((initSimplex P c).vertex 2 - (initSimplex P c).vertex 1)
        ((initSimplex P c).vertex 0 - (initSimplex P c).vertex 1) =
        det2 ((initSimplex P c).vertex 1 - (initSimplex P c).vertex 0)
          ((initSimplex P c).vertex 2 - (initSimplex P c).vertex 0) := by simp [det2]; ring
    simpa [next3, prev3, this] using h
  · have : det2 ((initSimplex P c).vertex 0 - (initSimplex P c).vertex 2)
        ((initSimplex P c).vertex 1 - (initSimplex P c).vertex 2) =
        det2 ((initSimplex P c).vertex 1 - (initSimplex P c).vertex 0)
          ((initSimplex P c).vertex 2 - (initSimplex P c).vertex 0) := by simp [det2]; ring
    simpa [next3, prev3, this] using h
  · simpa [next3, prev3] using h

private theorem initVertex_injective (P : ConvexPolytope 3) (c : PullingCellType P) :
    Function.Injective (initVertex P c) := fun i j hij ↦ by
  have h1 : (initSimplex P c).vertex i = (initSimplex P c).vertex j := by
    rw [initSimplex_vertex_eq, initSimplex_vertex_eq, hij]
  exact (initSimplex P c).vertex_injective h1

private theorem mem_facet_of_open_comb {P : ConvexPolytope 3} {F : P.Facet} {a b : Euc 3}
    (ha : a ∈ P.carrier) (hb : b ∈ P.carrier) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hm : (1 - t) • a + t • b ∈ F.carrier) :
    a ∈ F.carrier ∧ b ∈ F.carrier := by
  have hp := facetOutNormal_props P F
  have hle_a := hp.2.2.2 a ha
  have hle_b := hp.2.2.2 b hb
  have heq_m := hp.2.2.1 _ hm
  have hsub : (1 - t) • a + t • b - boundaryCenter P =
      (1 - t) • (a - boundaryCenter P) + t • (b - boundaryCenter P) := by module
  rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right] at heq_m
  have h1m : 0 < 1 - t := sub_pos.mpr ht1
  have ha_eq : ⟪facetOutNormal P F, a - boundaryCenter P⟫ = facetOutOffset P F := by nlinarith
  have hb_eq : ⟪facetOutNormal P F, b - boundaryCenter P⟫ = facetOutOffset P F := by nlinarith
  exact ⟨(mem_facet_iff_outNormal_eq P F ha).mpr ha_eq,
    (mem_facet_iff_outNormal_eq P F hb).mpr hb_eq⟩

private theorem initChart_val_of_mem_carrier (P : ConvexPolytope 3) (c : PullingCellType P)
    {y : Euc 2} (hy : y ∈ (initSimplex P c).carrier) :
    (initChart P c y).val = omodelToFacet P c.1.1 y ∧ (initChart P c y).val ∈ c.1.1.carrier := by
  have hy' : orientEuc2 (facetSign P c.1.1) y ∈ (pullingCellSimplex P (le_refl 3) c).carrier :=
    (initSimplex_mem_carrier_iff P c y).mp hy
  exact pullingCellChart_val_of_model_mem_facet P (le_refl 3) c
    (modelToFacet_mem_facet_of_mem_carrier P (le_refl 3) c hy')

private theorem initChart_val_of_omodel_mem_facet (P : ConvexPolytope 3) (c : PullingCellType P)
    {y : Euc 2} (hy : omodelToFacet P c.1.1 y ∈ c.1.1.carrier) :
    (initChart P c y).val = omodelToFacet P c.1.1 y ∧ (initChart P c y).val ∈ c.1.1.carrier :=
  pullingCellChart_val_of_model_mem_facet P (le_refl 3) c hy

private theorem dist_initChart_eq_norm (P : ConvexPolytope 3) (c : PullingCellType P)
    {y₁ y₂ : Euc 2}
    (hy₁ : omodelToFacet P c.1.1 y₁ ∈ c.1.1.carrier)
    (hy₂ : omodelToFacet P c.1.1 y₂ ∈ c.1.1.carrier) :
    dist (initChart P c y₁) (initChart P c y₂) = ‖y₁ - y₂‖ := by
  rw [initChart, initChart,
    dist_pullingCellChart_eq_norm_of_model_mem_facet P (le_refl 3) c hy₁ hy₂,
    ← orientEuc2_sub, norm_orientEuc2 (facetSign_sq P c.1.1)]

private theorem initBaryWeight_consistent (P : ConvexPolytope 3)
    {c₁ c₂ : PullingCellType P} {x₁ x₂ : Euc 2}
    (hx₁ : x₁ ∈ (initSimplex P c₁).carrier) (hx₂ : x₂ ∈ (initSimplex P c₂).carrier)
    (hchart : initChart P c₁ x₁ = initChart P c₂ x₂) (v : P.Vertex) :
    (∑ i ∈ Finset.univ.filter (fun i ↦ initVertex P c₁ i = v),
      baryCoord (initSimplex P c₁) i x₁) =
    (∑ j ∈ Finset.univ.filter (fun j ↦ initVertex P c₂ j = v),
      baryCoord (initSimplex P c₂) j x₂) := by
  have hx₁' := (initSimplex_mem_carrier_iff P c₁ x₁).mp hx₁
  have hx₂' := (initSimplex_mem_carrier_iff P c₂ x₂).mp hx₂
  have hcon := pullingBaryWeight_consistent P (le_refl 3) hx₁' hx₂' hchart v
  have hrew : ∀ (c : PullingCellType P) (x : Euc 2),
      (∑ i ∈ Finset.univ.filter (fun i ↦ initVertex P c i = v),
        baryCoord (initSimplex P c) i x) =
      ∑ k ∈ Finset.univ.filter (fun k ↦ pullingCellVertex P (by decide) c k = v),
        baryCoord (pullingCellSimplex P (le_refl 3) c) k
          (orientEuc2 (facetSign P c.1.1) x) := fun c x ↦ by
    rw [Finset.sum_filter, Finset.sum_filter]
    simp_rw [initVertex, initBaryCoord_eq]
    exact Equiv.sum_comp (initPerm P c) (fun k ↦
      if pullingCellVertex P (by decide) c k = v then
        baryCoord (pullingCellSimplex P (le_refl 3) c) k (orientEuc2 (facetSign P c.1.1) x)
      else 0)
  rw [hrew c₁ x₁, hrew c₂ x₂]
  exact hcon

/-- If two oriented pulling cells in the same facet share a directed side `(u → v)`, they coincide.
-/
private theorem initSide_same_facet_same_dir_eq (P : ConvexPolytope 3)
    {c₁ c₂ : PullingCellType P} {k₁ k₂ : Fin 3}
    (hF : c₁.1.1 = c₂.1.1)
    (h1 : initVertex P c₁ (next3 k₁) = initVertex P c₂ (next3 k₂))
    (h2 : initVertex P c₁ (prev3 k₁) = initVertex P c₂ (prev3 k₂)) :
    c₁ = c₂ ∧ k₁ = k₂ := by
  set F := c₁.1.1
  set σ₁ := initSimplex P c₁
  set σ₂ := initSimplex P c₂
  set a : Euc 2 := σ₁.vertex (next3 k₁)
  set b : Euc 2 := σ₁.vertex (prev3 k₁)
  have ha₂ : σ₂.vertex (next3 k₂) = a := by
    dsimp only [a, σ₁, σ₂]; rw [initSimplex_vertex_eq, initSimplex_vertex_eq, ← hF, h1]
  have hb₂ : σ₂.vertex (prev3 k₂) = b := by
    dsimp only [b, σ₁, σ₂]; rw [initSimplex_vertex_eq, initSimplex_vertex_eq, ← hF, h2]
  have hab : a ≠ b := σ₁.vertex_injective.ne (by fin_cases k₁ <;> decide)
  set q : Euc 2 := (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b
  set ν : Euc 2 := rot90 (b - a)
  have hν_det : 0 < det2 (b - a) ν := by
    have hnorm : 0 < ‖b - a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm))
    rw [norm_sq_euc2] at hnorm
    have heq : det2 (b - a) ν = ((b - a).ofLp 0) ^ 2 + ((b - a).ofLp 1) ^ 2 := by
      simp [det2, ν, rot90]; ring
    linarith
  -- For each `r ∈ {1, 2}`, `q + ε • ν ∈ σ_r.openCarrier` for all sufficiently small `ε > 0`.
  have hopen_eps : ∀ (c : PullingCellType P) (k : Fin 3),
      (initSimplex P c).vertex (next3 k) = a → (initSimplex P c).vertex (prev3 k) = b →
      ∃ δ > 0, ∀ ε : ℝ, 0 < ε → ε < δ → q + ε • ν ∈ (initSimplex P c).openCarrier := by
    intro c k ha_c hb_c
    set σ := initSimplex P c
    have hd_pos : 0 < det2 (b - a) (σ.vertex k - a) := by
      rw [← ha_c, ← hb_c]; exact initPosOrient_side P c k
    have hcont_n : Continuous fun ε : ℝ ↦ baryCoord σ (next3 k) (q + ε • ν) :=
      (continuous_baryCoord σ (next3 k)).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have hcont_p : Continuous fun ε : ℝ ↦ baryCoord σ (prev3 k) (q + ε • ν) :=
      (continuous_baryCoord σ (prev3 k)).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have hbn0 : baryCoord σ (next3 k) q = 1 / 2 := by
      change σ.vertex (next3 k) = a at ha_c
      change σ.vertex (prev3 k) = b at hb_c
      have hcomb : q = ∑ i : Fin 3,
          (if i = next3 k then (1 / 2 : ℝ) else if i = prev3 k then 1 / 2 else 0) • σ.vertex i := by
        rw [Fin.sum_univ_three]
        fin_cases k
        · simp only [next3, prev3, Fin.isValue] at ha_c hb_c ⊢; simp [q, ha_c, hb_c]
        · simp only [next3, prev3, Fin.isValue] at ha_c hb_c ⊢; simp [q, ha_c, hb_c]; abel
        · simp only [next3, prev3, Fin.isValue] at ha_c hb_c ⊢; simp [q, ha_c, hb_c]
      have hw : ∑ i : Fin 3,
          (if i = next3 k then (1 / 2 : ℝ) else if i = prev3 k then 1 / 2 else 0) = 1 := by
        rw [Fin.sum_univ_three]
        fin_cases k <;> simp [next3, prev3] <;> norm_num
      conv_lhs => rw [hcomb]
      rw [baryCoord_combination σ hw (next3 k)]
      simp
    have hbp0 : baryCoord σ (prev3 k) q = 1 / 2 := by
      change σ.vertex (next3 k) = a at ha_c
      change σ.vertex (prev3 k) = b at hb_c
      have hne_np : prev3 k ≠ next3 k := by fin_cases k <;> decide
      have hcomb : q = ∑ i : Fin 3,
          (if i = next3 k then (1 / 2 : ℝ) else if i = prev3 k then 1 / 2 else 0) • σ.vertex i := by
        rw [Fin.sum_univ_three]
        fin_cases k
        · simp only [next3, prev3, Fin.isValue] at ha_c hb_c ⊢; simp [q, ha_c, hb_c]
        · simp only [next3, prev3, Fin.isValue] at ha_c hb_c ⊢; simp [q, ha_c, hb_c]; abel
        · simp only [next3, prev3, Fin.isValue] at ha_c hb_c ⊢; simp [q, ha_c, hb_c]
      have hw : ∑ i : Fin 3,
          (if i = next3 k then (1 / 2 : ℝ) else if i = prev3 k then 1 / 2 else 0) = 1 := by
        rw [Fin.sum_univ_three]
        fin_cases k <;> simp [next3, prev3] <;> norm_num
      conv_lhs => rw [hcomb]
      rw [baryCoord_combination σ hw (prev3 k)]
      simp [hne_np]
    have hopen_n : IsOpen {ε : ℝ | 0 < baryCoord σ (next3 k) (q + ε • ν)} :=
      isOpen_lt continuous_const hcont_n
    have hopen_p : IsOpen {ε : ℝ | 0 < baryCoord σ (prev3 k) (q + ε • ν)} :=
      isOpen_lt continuous_const hcont_p
    obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.isOpen_iff.mp hopen_n 0 (by simp [hbn0])
    obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.isOpen_iff.mp hopen_p 0 (by simp [hbp0])
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ε hε0 hεlt ↦ ?_⟩
    rw [mem_openCarrier_iff_baryCoord_pos]
    have hε_in1 : 0 < baryCoord σ (next3 k) (q + ε • ν) :=
      hB₁ (by rw [Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_pos hε0]; exact lt_of_lt_of_le hεlt (min_le_left _ _))
    have hε_in2 : 0 < baryCoord σ (prev3 k) (q + ε • ν) :=
      hB₂ (by rw [Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_pos hε0]; exact lt_of_lt_of_le hεlt (min_le_right _ _))
    have hε_k : 0 < baryCoord σ k (q + ε • ν) := by
      set x := q + ε • ν
      have hx_sub : x - a = baryCoord σ (prev3 k) x • (b - a) +
          baryCoord σ k x • (σ.vertex k - a) := by
        change σ.vertex (next3 k) = a at ha_c
        change σ.vertex (prev3 k) = b at hb_c
        have h1 : a = (baryCoord σ (next3 k) x + baryCoord σ (prev3 k) x + baryCoord σ k x) • a :=
            by
          rw [sum_baryCoord_side σ k x, one_smul]
        have hx_c : x = baryCoord σ (next3 k) x • a + baryCoord σ (prev3 k) x • b +
            baryCoord σ k x • σ.vertex k := by
          rw [← ha_c, ← hb_c]; exact comb_baryCoord_side σ k x
        conv_lhs => rw [hx_c]; rhs; rw [h1]
        module
      have hdet1 : det2 (b - a) (x - a) = baryCoord σ k x * det2 (b - a) (σ.vertex k - a) := by
        rw [hx_sub]; simp [det2]; ring
      have hdet2 : det2 (b - a) (x - a) = ε * det2 (b - a) ν := by
        have hxa : x - a = (1 / 2 : ℝ) • (b - a) + ε • ν := by dsimp [x, q]; module
        rw [hxa]; simp [det2]; ring
      have hpos_prod : 0 < baryCoord σ k x * det2 (b - a) (σ.vertex k - a) := by
        rw [← hdet1, hdet2]; exact mul_pos hε0 hν_det
      nlinarith
    intro i
    have hi : i = k ∨ i = next3 k ∨ i = prev3 k := by fin_cases k <;> fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl
    · exact hε_k
    · exact hε_in1
    · exact hε_in2
  obtain ⟨δ₁, hδ₁, h1op⟩ := hopen_eps c₁ k₁ rfl rfl
  obtain ⟨δ₂, hδ₂, h2op⟩ := hopen_eps c₂ k₂ ha₂ hb₂
  set ε := min δ₁ δ₂ / 2
  have hε0 : 0 < ε := half_pos (lt_min hδ₁ hδ₂)
  have hε_lt : ε < min δ₁ δ₂ := half_lt_self (lt_min hδ₁ hδ₂)
  have hx1 : q + ε • ν ∈ σ₁.openCarrier := h1op ε hε0 (hε_lt.trans_le (min_le_left δ₁ δ₂))
  have hx2 : q + ε • ν ∈ σ₂.openCarrier := h2op ε hε0 (hε_lt.trans_le (min_le_right δ₁ δ₂))
  have hchart_eq : initChart P c₁ (q + ε • ν) = initChart P c₂ (q + ε • ν) := by
    have hv1 := (initChart_val_of_mem_carrier P c₁ (σ₁.openCarrier_subset_carrier hx1)).1
    have hv2 := (initChart_val_of_mem_carrier P c₂ (σ₂.openCarrier_subset_carrier hx2)).1
    apply BoundaryPoint.val_injective
    have hF' : c₁.1.1 = c₂.1.1 := hF
    rw [hv1, hv2, hF']
  have hc_eq : c₁ = c₂ := by
    by_contra hne
    have hdisj := pullingOpenCell_pairwiseDisjoint P (le_refl 3) hne
    exact Set.disjoint_left.mp hdisj
      ⟨orientEuc2 (facetSign P c₁.1.1) (q + ε • ν),
        (initSimplex_mem_openCarrier_iff P c₁ _).mp hx1, rfl⟩
      ⟨orientEuc2 (facetSign P c₂.1.1) (q + ε • ν),
        (initSimplex_mem_openCarrier_iff P c₂ _).mp hx2, hchart_eq.symm⟩
  subst hc_eq
  have hn_eq : next3 k₁ = next3 k₂ := initVertex_injective P c₁ h1
  have hk_eq : k₁ = k₂ := by fin_cases k₁ <;> fin_cases k₂ <;> simp_all [next3]
  exact ⟨rfl, hk_eq⟩

/-- Every side `s = (c, k)` of the outward-oriented pulling triangulation has a **unique** partner
side `s' ≠ s` sharing the same unordered vertex pair, and `s'` has reversed orientation. -/
private theorem initSide_existsUnique_partner (P : ConvexPolytope 3)
    (s : PullingCellType P × Fin 3) :
    ∃! s' : PullingCellType P × Fin 3,
      s' ≠ s ∧
      initVertex P s'.1 (next3 s'.2) = initVertex P s.1 (prev3 s.2) ∧
      initVertex P s'.1 (prev3 s'.2) = initVertex P s.1 (next3 s.2) := by
  rcases s with ⟨c, k⟩
  set F := c.1.1
  set u := initVertex P c (next3 k)
  set v := initVertex P c (prev3 k)
  have huv : u ≠ v := (initVertex_injective P c).ne (by fin_cases k <;> decide)
  set q : Euc 2 := (1 / 2 : ℝ) • (initSimplex P c).vertex (next3 k) +
    (1 / 2 : ℝ) • (initSimplex P c).vertex (prev3 k)
  have hq_car : q ∈ (initSimplex P c).carrier :=
    (initSimplex P c).convex_carrier ((initSimplex P c).vertex_mem_carrier _)
      ((initSimplex P c).vertex_mem_carrier _) (by norm_num) (by norm_num) (by norm_num)
  set m : Euc 3 := (1 / 2 : ℝ) • u.1 + (1 / 2 : ℝ) • v.1
  set m_pt : BoundaryPoint P := initChart P c q
  have hm_val : m_pt.val = m := by
    have hv := (initChart_val_of_mem_carrier P c hq_car).1
    have haff : omodelToFacet P F q = (1 / 2 : ℝ) • u.1 + (1 / 2 : ℝ) • v.1 := by
      have h1 : omodelToFacet P F q =
          (1 / 2 : ℝ) • omodelToFacet P F ((initSimplex P c).vertex (next3 k)) +
          (1 / 2 : ℝ) • omodelToFacet P F ((initSimplex P c).vertex (prev3 k)) := by
        dsimp only [q, omodelToFacet]
        rw [orientEuc2_add, orientEuc2_smul, orientEuc2_smul]
        dsimp only [modelToFacet]
        rw [map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower,
          Submodule.coe_smul_of_tower]
        module
      rw [h1, omodelToFacet_initSimplex_vertex, omodelToFacet_initSimplex_vertex]
    exact hv.trans haff
  -- Midpoint membership characterizes all cells sharing edge `{u, v}`:
  have hmid_mem : ∀ c' : PullingCellType P,
      m_pt ∈ initChart P c' '' (initSimplex P c').carrier →
      ∃ k' : Fin 3,
        (initVertex P c' (next3 k') = u ∧ initVertex P c' (prev3 k') = v) ∨
        (initVertex P c' (next3 k') = v ∧ initVertex P c' (prev3 k') = u) := by
    rintro c' ⟨x', hx', hcx'⟩
    have hq_bary : ∀ w : P.Vertex,
        (∑ i ∈ Finset.univ.filter (fun i ↦ initVertex P c i = w),
          baryCoord (initSimplex P c) i q) =
        (if w = u then (1 / 2 : ℝ) else 0) + (if w = v then 1 / 2 else 0) := fun w ↦ by
      have hcomb : q = ∑ i : Fin 3,
          (if i = next3 k then (1 / 2 : ℝ) else if i = prev3 k then 1 / 2 else 0) •
            (initSimplex P c).vertex i := by
        fin_cases k
        · simp [q, next3, prev3, Fin.sum_univ_three]
        · simp [q, next3, prev3, Fin.sum_univ_three]; abel
        · simp [q, next3, prev3, Fin.sum_univ_three]
      have hw1 : ∑ i : Fin 3,
          (if i = next3 k then (1 / 2 : ℝ) else if i = prev3 k then 1 / 2 else 0) = 1 := by
        fin_cases k <;> simp [next3, prev3, Fin.sum_univ_three] <;> norm_num
      have hb : ∀ i : Fin 3, baryCoord (initSimplex P c) i q =
          (if i = next3 k then (1 / 2 : ℝ) else if i = prev3 k then 1 / 2 else 0) := fun i ↦ by
        conv_lhs => rw [hcomb]
        exact baryCoord_combination (initSimplex P c) hw1 i
      rw [Finset.sum_filter]
      simp_rw [hb]
      have h1u : (Finset.univ : Finset (Fin 3)) = {next3 k, prev3 k, k} :=
        fin3_univ_eq_triple (next3 k) (prev3 k) k (next3_ne_prev3 k)
          (next3_ne_self k).symm (prev3_ne_self k).symm
      rw [h1u,
        Finset.sum_insert (by simp [next3_ne_prev3 k, next3_ne_self k]),
        Finset.sum_insert (by simp [prev3_ne_self k]),
        Finset.sum_singleton]
      simp only [↓reduceIte, (next3_ne_prev3 k).symm, (next3_ne_self k).symm,
        (prev3_ne_self k).symm, ite_self, add_zero]
      change (if u = w then (1 / 2 : ℝ) else 0) + (if v = w then 1 / 2 else 0) =
        (if w = u then 1 / 2 else 0) + (if w = v then 1 / 2 else 0)
      by_cases hwu : w = u <;> by_cases hwv : w = v <;> simp [hwu, hwv, eq_comm]
    have hu_pos : 0 < ∑ j ∈ Finset.univ.filter (fun j ↦ initVertex P c' j = u),
        baryCoord (initSimplex P c') j x' := by
      rw [← initBaryWeight_consistent P hq_car hx' hcx'.symm u, hq_bary u]
      simp [huv]
    have hv_pos : 0 < ∑ j ∈ Finset.univ.filter (fun j ↦ initVertex P c' j = v),
        baryCoord (initSimplex P c') j x' := by
      rw [← initBaryWeight_consistent P hq_car hx' hcx'.symm v, hq_bary v]
      simp [huv.symm]
    have hex_u : ∃ iu : Fin 3, initVertex P c' iu = u := by
      by_contra hno; push Not at hno
      have hemp : Finset.univ.filter (fun j ↦ initVertex P c' j = u) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j _ ↦ hno j
      rw [hemp, Finset.sum_empty] at hu_pos; linarith
    have hex_v : ∃ iv : Fin 3, initVertex P c' iv = v := by
      by_contra hno; push Not at hno
      have hemp : Finset.univ.filter (fun j ↦ initVertex P c' j = v) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun j _ ↦ hno j
      rw [hemp, Finset.sum_empty] at hv_pos; linarith
    obtain ⟨iu, hiu⟩ := hex_u
    obtain ⟨iv, hiv⟩ := hex_v
    have hiuv : iu ≠ iv := fun h ↦ huv (hiu.symm.trans ((congrArg _ h).trans hiv))
    fin_cases iu <;> fin_cases iv
    · exact (hiuv rfl).elim
    · exact ⟨2, Or.inl ⟨by simpa [next3] using hiu, by simpa [prev3] using hiv⟩⟩
    · exact ⟨1, Or.inr ⟨by simpa [next3] using hiv, by simpa [prev3] using hiu⟩⟩
    · exact ⟨2, Or.inr ⟨by simpa [next3] using hiv, by simpa [prev3] using hiu⟩⟩
    · exact (hiuv rfl).elim
    · exact ⟨0, Or.inl ⟨by simpa [next3] using hiu, by simpa [prev3] using hiv⟩⟩
    · exact ⟨1, Or.inl ⟨by simpa [next3] using hiu, by simpa [prev3] using hiv⟩⟩
    · exact ⟨0, Or.inr ⟨by simpa [next3] using hiv, by simpa [prev3] using hiu⟩⟩
    · exact (hiuv rfl).elim
  -- Split on whether `m` belongs to another facet `G ≠ F`:
  by_cases hother : ∃ G : P.Facet, G ≠ F ∧ m ∈ G.carrier
  · -- Case B: `m ∈ G.carrier` for some `G ≠ F` (`{u, v}` is a 1-skeleton edge!).
    obtain ⟨G, hGF, hmG⟩ := hother
    have huF : u.1 ∈ F.carrier := (pullingCell_basic P (by decide) c).1 (initPerm P c (next3 k))
    have hvF : v.1 ∈ F.carrier := (pullingCell_basic P (by decide) c).1 (initPerm P c (prev3 k))
    obtain ⟨huG, hvG⟩ := mem_facet_of_open_comb u.2.1 v.2.1 (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num) (show (1 - (1 / 2 : ℝ)) • u.1 + (1 / 2 : ℝ) • v.1 ∈ G.carrier by
        rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]; exact hmG)
    -- Prove `F.carrier ∩ G.carrier = segment ℝ u.1 v.1` and `P.oneSkeleton.Adj u v`:
    have hFG_eq : F.carrier ∩ G.carrier = segment ℝ u.1 v.1 :=
      distinct_facets_inter_eq_segment P hGF.symm huv huF hvF huG hvG
    have hadj : P.oneSkeleton.Adj u v :=
      distinct_facets_shared_vertices_adj P hGF.symm huv huF hvF huG hvG
    -- Only facets `F` and `G` contain `m` (by `dim3_edge_incident_facets_card`):
    have honly_FG : ∀ H : P.Facet, m ∈ H.carrier → H = F ∨ H = G := by
      intro H hmH
      obtain ⟨huH, hvH⟩ := mem_facet_of_open_comb u.2.1 v.2.1 (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num) (show (1 - (1 / 2 : ℝ)) • u.1 + (1 / 2 : ℝ) • v.1 ∈ H.carrier by
          rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num]; exact hmH)
      set S_uv := P.facets.filter (fun H' : P.Facet ↦ u ∈ H'.vertices ∧ v ∈ H'.vertices)
      have hcard : S_uv.card = 2 := dim3_edge_incident_facets_card P hadj
      have hF_in : F ∈ S_uv := Finset.mem_filter.mpr ⟨Finset.mem_univ F,
        (F.mem_vertices_iff u).mpr huF, (F.mem_vertices_iff v).mpr hvF⟩
      have hG_in : G ∈ S_uv := Finset.mem_filter.mpr ⟨Finset.mem_univ G,
        (G.mem_vertices_iff u).mpr huG, (G.mem_vertices_iff v).mpr hvG⟩
      have hH_in : H ∈ S_uv := Finset.mem_filter.mpr ⟨Finset.mem_univ H,
        (H.mem_vertices_iff u).mpr huH, (H.mem_vertices_iff v).mpr hvH⟩
      have hpair_sub : ({F, G} : Finset P.Facet) ⊆ S_uv := by
        intro X hX; rcases Finset.mem_insert.mp hX with rfl | hX
        · exact hF_in
        · rw [Finset.mem_singleton.mp hX]; exact hG_in
      have hpair_card : ({F, G} : Finset P.Facet).card = 2 := Finset.card_pair hGF.symm
      have heq_set : ({F, G} : Finset P.Facet) = S_uv :=
        Finset.eq_of_subset_of_card_le hpair_sub (by omega)
      have hH_pair : H ∈ ({F, G} : Finset P.Facet) := heq_set ▸ hH_in
      simpa using hH_pair
    -- Existence of a cell `c₂` in `G` containing `m_pt`:
    have hex_zG : ∃ zG ∈ G.carrier, zG ∉ F.carrier := by
      by_contra hall; push Not at hall
      have hsub : G.carrier ⊆ F.carrier := hall
      have hcar : F.carrier ∩ G.carrier = G.carrier := Set.inter_eq_right.mpr hsub
      rw [hFG_eq] at hcar
      have hdim_seg : Module.finrank ℝ (vectorSpan ℝ (segment ℝ u.1 v.1)) ≤ 1 := by
        have hsub_s : vectorSpan ℝ (segment ℝ u.1 v.1) ≤ ℝ ∙ (v.1 - u.1) := by
          rw [← convexHull_pair, ← direction_affineSpan, affineSpan_convexHull,
            direction_affineSpan, vectorSpan_eq_span_vsub_set_left_ne ℝ (Set.mem_insert u.1 {v.1}),
            Submodule.span_le]
          rintro _ ⟨w, hw, rfl⟩
          have hwv : w = v.1 :=
              Set.mem_singleton_iff.mp ((Set.mem_insert_iff.mp hw.1).resolve_left hw.2)
          rw [hwv]; show u.1 - v.1 ∈ ℝ ∙ (v.1 - u.1)
          rw [show u.1 - v.1 = -(v.1 - u.1) by abel]
          exact Submodule.neg_mem _ (Submodule.subset_span (Set.mem_singleton _))
        exact (Submodule.finrank_mono hsub_s).trans
          (finrank_span_singleton (sub_ne_zero.mpr (Subtype.val_injective.ne huv.symm))).le
      have hdimG := G.finrank_add_one
      rw [← hcar] at hdimG
      omega
    obtain ⟨zG, hzG_G, hzG_notF⟩ := hex_zG
    have hex_c2 : ∃ c₂ : PullingCellType P, c₂.1.1 = G ∧
        m_pt ∈ initChart P c₂ '' (initSimplex P c₂).carrier := by
      let W : Set (BoundaryPoint P) :=
        (⋃ H ∈ (P.facets.erase F).erase G, facetSet P H)ᶜ
      have hW_open : IsOpen W :=
        (Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun H _ ↦
          isClosed_facetSet P H).isOpen_compl
      have hm_W : m_pt ∈ W := by
        simp only [W, Set.mem_compl_iff, Set.mem_iUnion, facetSet, Set.mem_ofPred_eq, not_exists]
        intro H hH hmH
        rw [hm_val] at hmH
        rcases honly_FG H hmH with rfl | rfl
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hH).2).1 rfl
        · exact (Finset.mem_erase.mp hH).1 rfl
      obtain ⟨rW, hrW, hballW⟩ := Metric.isOpen_iff.mp hW_open m_pt hm_W
      let yn : ℕ → Euc 3 := fun n ↦
        (1 - 1 / ((n : ℝ) + 2)) • m + (1 / ((n : ℝ) + 2)) • zG
      have hyn_G : ∀ n, yn n ∈ G.carrier := fun n ↦
        G.convex hmG hzG_G (sub_nonneg.mpr (by
          have : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          exact div_le_one_of_le₀
            (by linarith) (by positivity))) (by positivity) (sub_add_cancel _ _)
      have hyn_notF : ∀ n, yn n ∉ F.carrier := fun n hF_in ↦ by
        have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
        have h2 : 1 / ((n : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
        exact hzG_notF (mem_facet_of_open_comb (F.subset_carrier (F.convex huF hvF (by norm_num)
          (by norm_num) (by norm_num))) (G.subset_carrier hzG_G) h1 h2 hF_in).2
      let p_n : ℕ → BoundaryPoint P := fun n ↦ ⟨yn n, G.subset_frontier (hyn_G n)⟩
      have hp_dist : ∀ n, dist (p_n n) m_pt = (1 / ((n : ℝ) + 2)) * ‖zG - m‖ := fun n ↦ by
        rw [facet_segment_boundaryDist_eq_norm P (by decide) G (hyn_G n) (hm_val ▸ hmG), hm_val]
        have hsub : yn n - m = (1 / ((n : ℝ) + 2)) • (zG - m) := by dsimp [yn]; module
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (‖zG - m‖ / rW)
      have hcov : ∀ n : ℕ, ∃ c' : PullingCellType P,
          p_n (n + N₀) ∈ initChart P c' '' (initSimplex P c').carrier := fun n ↦ by
        have hmem : p_n (n + N₀) ∈ ⋃ c' : PullingCellType P,
            pullingCellChart P (le_refl 3) c' '' (pullingCellSimplex P (le_refl 3) c').carrier := by
          rw [pullingClosedCell_cover P (le_refl 3)]; exact Set.mem_univ _
        obtain ⟨c', y', hy', hcy'⟩ := Set.mem_iUnion.mp hmem
        refine ⟨c', orientEuc2 (facetSign P c'.1.1) y', ?_, ?_⟩
        · rw [initSimplex_mem_carrier_iff, orientEuc2_involutive (facetSign_sq P c'.1.1)]; exact hy'
        · dsimp only [initChart]; rw [orientEuc2_involutive (facetSign_sq P c'.1.1)]; exact hcy'
      choose cn hcn using hcov
      obtain ⟨c₂, hinf⟩ := Finite.exists_infinite_fiber cn
      have hinf' : (cn ⁻¹' {c₂}).Infinite := Set.infinite_coe_iff.mp hinf
      have hcn_G : ∀ n, (cn n).1.1 = G := fun n ↦ by
        obtain ⟨y', hy', hcy'⟩ := hcn n
        have hval := (initChart_val_of_mem_carrier P (cn n) hy').2
        rw [hcy'] at hval
        have hlt : dist (p_n (n + N₀)) m_pt < rW := by
          rw [hp_dist]
          have hpos : (0 : ℝ) < (↑(n + N₀) : ℝ) + 2 := by positivity
          have hgt : ‖zG - m‖ / rW < (↑(n + N₀) : ℝ) + 2 := by
            push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
          rw [one_div, inv_mul_lt_iff₀ hpos]
          have := (div_lt_iff₀ hrW).mp hgt
          linarith
        have hp_W : p_n (n + N₀) ∈ W := hballW (Metric.mem_ball.mpr hlt)
        by_contra hneG
        by_cases hneF : (cn n).1.1 = F
        · rw [hneF] at hval; exact hyn_notF (n + N₀) hval
        · exact hp_W (Set.mem_iUnion₂.mpr ⟨(cn n).1.1,
            Finset.mem_erase.mpr ⟨hneG, Finset.mem_erase.mpr ⟨hneF, Finset.mem_univ _⟩⟩, hval⟩)
      have hne_fib : (cn ⁻¹' {c₂}).Nonempty := hinf'.nonempty
      obtain ⟨n₀, hn₀⟩ := hne_fib
      have hc₂_G : c₂.1.1 = G :=
          (congrArg (fun x : PullingCellType P ↦ x.1.1) hn₀).symm.trans (hcn_G n₀)
      have hclosed : IsClosed (initChart P c₂ '' (initSimplex P c₂).carrier) := by
        have hlip : LipschitzOnWith 1 (initChart P c₂) (initSimplex P c₂).carrier := by
          refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
          rw [NNReal.coe_one, one_mul, dist_eq_norm]
          have h1 := (initChart_val_of_mem_carrier P c₂ hx₁)
          have h2 := (initChart_val_of_mem_carrier P c₂ hx₂)
          rw [dist_initChart_eq_norm P c₂ (h1.1 ▸ h1.2) (h2.1 ▸ h2.2)]
        exact
          ((initSimplex P c₂).isCompact_carrier.image_of_continuousOn hlip.continuousOn).isClosed
      have hm_in : m_pt ∈ initChart P c₂ '' (initSimplex P c₂).carrier := by
        rw [← hclosed.closure_eq, Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨N₁, hN₁⟩ := exists_nat_gt (‖zG - m‖ / ε)
        have hinf_gt : ∃ n ∈ cn ⁻¹' {c₂}, N₁ ≤ n := by
          by_contra hbd; push Not at hbd
          have hsub : cn ⁻¹' {c₂} ⊆ Set.Iio N₁ := fun n hn ↦ hbd n hn
          exact hinf' ((Set.finite_Iio N₁).subset hsub)
        obtain ⟨n, hn_eq, hn_ge⟩ := hinf_gt
        refine ⟨p_n (n + N₀), ?_, ?_⟩
        · have hmem := hcn n; rwa [show cn n = c₂ from hn_eq] at hmem
        · rw [dist_comm, hp_dist]
          have hpos : (0 : ℝ) < (↑(n + N₀) : ℝ) + 2 := by positivity
          have hgt : ‖zG - m‖ / ε < (↑(n + N₀) : ℝ) + 2 := by
            have : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_ge
            push_cast; linarith [Nat.cast_nonneg (α := ℝ) N₀]
          rw [one_div, inv_mul_lt_iff₀ hpos]
          have := (div_lt_iff₀ hε).mp hgt
          linarith
      exact ⟨c₂, hc₂_G, hm_in⟩
    -- Prove that EVERY side `(c', k')` in `F` sharing `{u, v}` has SAME direction as `(c, k)`,
    -- and EVERY side `(c', k')` in `G` sharing `{u, v}` has REVERSED direction (`cross3_skew`!):
    have hdir_sign : ∀ (c' : PullingCellType P) (k' : Fin 3),
        let n₁ := facetOutNormal P c'.1.1
        let n₂ := facetOutNormal P (if c'.1.1 = F then G else F)
        c'.1.1 = F ∨ c'.1.1 = G →
        ((initVertex P c' (next3 k') = u ∧ initVertex P c' (prev3 k') = v) ∨
         (initVertex P c' (next3 k') = v ∧ initVertex P c' (prev3 k') = u)) →
        (c'.1.1 = F → initVertex P c' (next3 k') = u ∧ initVertex P c' (prev3 k') = v) ∧
        (c'.1.1 = G → initVertex P c' (next3 k') = v ∧ initVertex P c' (prev3 k') = u) := by
      -- First prove the 3D cross-orientation lemma for any cell `c'` in `F` or `G` with side `uv`:
      have hcross_sign : ∀ (c' : PullingCellType P) (k' : Fin 3) (H₁ H₂ : P.Facet),
          c'.1.1 = H₁ → H₁ ≠ H₂ →
          u.1 ∈ H₁.carrier → v.1 ∈ H₁.carrier → u.1 ∈ H₂.carrier → v.1 ∈ H₂.carrier →
          H₁.carrier ∩ H₂.carrier = segment ℝ u.1 v.1 →
          let a' := initVertex P c' (next3 k')
          let b' := initVertex P c' (prev3 k')
          let w' := initVertex P c' k'
          ((a' = u ∧ b' = v) ∨ (a' = v ∧ b' = u)) →
          0 < ⟪cross3 (b'.1 - a'.1) (facetOutNormal P H₁), facetOutNormal P H₂⟫ := by
        intro c' k' H₁ H₂ hcH₁ hneH hu1 hv1 hu2 hv2 hinter a' b' w' hpair
        have hpos := initPosOrient_side P c' k'
        have hcr := cross3_omodelToFacet_sub P c'.1.1
          ((initSimplex P c').vertex (next3 k'))
          ((initSimplex P c').vertex (prev3 k'))
          ((initSimplex P c').vertex k')
        rw [omodelToFacet_initSimplex_vertex, omodelToFacet_initSimplex_vertex,
          omodelToFacet_initSimplex_vertex, hcH₁] at hcr
        set d_e : Euc 3 := b'.1 - a'.1
        set d_w : Euc 3 := w'.1 - a'.1
        set Dpos : ℝ := det2 ((initSimplex P c').vertex (prev3 k') -
            (initSimplex P c').vertex (next3 k'))
          ((initSimplex P c').vertex k' - (initSimplex P c').vertex (next3 k'))
        have hcr' : cross3 d_e d_w = Dpos • facetOutNormal P H₁ := hcr
        -- Use `cross3 d_e (cross3 d_e d_w) = ⟪d_e, d_w⟫ • d_e - ‖d_e‖² • d_w`:
        have htr : cross3 d_e (cross3 d_e d_w) = ⟪d_e, d_w⟫ • d_e - ‖d_e‖ ^ 2 • d_w := by
          have h1 := cross3_triple d_e d_w d_e
          have h2 : cross3 d_e (cross3 d_e d_w) = -cross3 (cross3 d_e d_w) d_e := by
            ext i; fin_cases i <;> simp [cross3] <;> ring
          rw [h2, h1, real_inner_self_eq_norm_sq, real_inner_comm d_w d_e]
          abel
        have hcr2 : Dpos • cross3 d_e (facetOutNormal P H₁) =
            ⟪d_e, d_w⟫ • d_e - ‖d_e‖ ^ 2 • d_w := by
          rw [← cross3_smul_right, ← hcr', htr]
        have hn2_de : ⟪d_e, facetOutNormal P H₂⟫ = 0 := by
          have hp2 := facetOutNormal_props P H₂
          have ha2 : a'.1 ∈ H₂.carrier := by
            rcases hpair with ⟨ha, _⟩ | ⟨ha, _⟩
            · rw [ha]; exact hu2
            · rw [ha]; exact hv2
          have hb2 : b'.1 ∈ H₂.carrier := by
            rcases hpair with ⟨_, hb⟩ | ⟨_, hb⟩
            · rw [hb]; exact hv2
            · rw [hb]; exact hu2
          have hsub : d_e = (b'.1 - boundaryCenter P) - (a'.1 - boundaryCenter P) := by
            dsimp [d_e]; abel
          rw [real_inner_comm, hsub, inner_sub_right, hp2.2.2.1 b'.1 hb2, hp2.2.2.1 a'.1 ha2,
            sub_self]
        have hn2_dw : ⟪d_w, facetOutNormal P H₂⟫ < 0 := by
          have hp2 := facetOutNormal_props P H₂
          have ha2 : a'.1 ∈ H₂.carrier := by
            rcases hpair with ⟨ha, _⟩ | ⟨ha, _⟩
            · rw [ha]; exact hu2
            · rw [ha]; exact hv2
          have hw1 : w'.1 ∈ H₁.carrier := by
            rw [← hcH₁]; exact (pullingCell_basic P (by decide) c').1 (initPerm P c' k')
          have hw_not2 : w'.1 ∉ H₂.carrier := by
            intro hw2
            have hw_seg : w'.1 ∈ segment ℝ u.1 v.1 := hinter ▸ ⟨hw1, hw2⟩
            obtain ⟨α, β, _, _, hsum, hw_eq⟩ := hw_seg
            have hcol : cross3 d_e d_w = 0 := by
              have hsub : d_w = (if a' = u then β else α) • d_e := by
                rcases hpair with ⟨ha_u, hb_v⟩ | ⟨ha_v, hb_u⟩
                · simp only [ha_u, ↓reduceIte]; dsimp [d_w, d_e]; rw [ha_u, hb_v, ← hw_eq]
                  have : α = 1 - β := by linarith
                  rw [this]; module
                · have hne : a' ≠ u := by rw [ha_v]; exact huv.symm
                  simp only [hne, ↓reduceIte]; dsimp [d_w, d_e]; rw [ha_v, hb_u, ← hw_eq]
                  have : β = 1 - α := by linarith
                  rw [this]; module
              rw [hsub, cross3_smul_right, cross3_self, smul_zero]
            rw [hcol] at hcr'
            have h0 : Dpos = 0 := by
              have := congrArg norm hcr'.symm
              rw [norm_zero, norm_smul, Real.norm_eq_abs, (facetOutNormal_props P H₁).1,
                mul_one] at this
              exact abs_eq_zero.mp this
            linarith
          have hle := hp2.2.2.2 w'.1 w'.2.1
          have hlt : ⟪facetOutNormal P H₂, w'.1 - boundaryCenter P⟫ < facetOutOffset P H₂ :=
            lt_of_le_of_ne hle fun heq ↦ hw_not2 ((mem_facet_iff_outNormal_eq P H₂ w'.2.1).mpr heq)
          have hsub : d_w = (w'.1 - boundaryCenter P) - (a'.1 - boundaryCenter P) := by
            dsimp [d_w]; abel
          rw [real_inner_comm, hsub, inner_sub_right, hp2.2.2.1 a'.1 ha2]; linarith
        have hdot := congrArg (fun x : Euc 3 ↦ ⟪x, facetOutNormal P H₂⟫) hcr2
        rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
          hn2_de, mul_zero, zero_sub] at hdot
        have hde_pos : 0 < ‖d_e‖ ^ 2 := by
          refine sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.val_injective.ne ?_)))
          exact (initVertex_injective P c').ne (by fin_cases k' <;> decide)
        nlinarith
      -- Apply `hcross_sign` to `(c, k)` (in `F`) and to `(c', k')`!
      have hc_sign : 0 < ⟪cross3 (v.1 - u.1) (facetOutNormal P F), facetOutNormal P G⟫ :=
        hcross_sign c k F G rfl hGF.symm huF hvF huG hvG hFG_eq (Or.inl ⟨rfl, rfl⟩)
      intro c' k' _ _ hFG' hpair'
      constructor
      · intro hcF
        rcases hpair' with hsame | hrev
        · exact hsame
        · exfalso
          have h1 := hcross_sign c' k' F G hcF hGF.symm huF hvF huG hvG hFG_eq (Or.inr hrev)
          rw [hrev.1, hrev.2] at h1
          have hneg : cross3 (u.1 - v.1) (facetOutNormal P F) =
              -cross3 (v.1 - u.1) (facetOutNormal P F) := by
            rw [show u.1 - v.1 = (-1 : ℝ) • (v.1 - u.1) by module, cross3_smul_left, neg_one_smul]
          rw [hneg, inner_neg_left] at h1
          linarith
      · intro hcG
        rcases hpair' with hsame | hrev
        · exfalso
          have h1 := hcross_sign c' k' G F hcG hGF huG hvG huF hvF (Set.inter_comm _ _ ▸ hFG_eq)
            (Or.inl hsame)
          rw [hsame.1, hsame.2] at h1
          have hsk : ⟪cross3 (v.1 - u.1) (facetOutNormal P G), facetOutNormal P F⟫ =
              -⟪cross3 (v.1 - u.1) (facetOutNormal P F), facetOutNormal P G⟫ := by
            rw [cross3_skew, real_inner_comm]
          rw [hsk] at h1
          linarith
        · exact hrev
    obtain ⟨c₂, hc₂_G, hm_c₂⟩ := hex_c2
    obtain ⟨k₂, hk₂_pair⟩ := hmid_mem c₂ hm_c₂
    have hk₂_rev := (hdir_sign c₂ k₂ (Or.inr hc₂_G) hk₂_pair).2 hc₂_G
    have hne_s : (c₂, k₂) ≠ (c, k) := fun heq ↦
      hGF (hc₂_G.symm.trans (congrArg (fun p : PullingCellType P × Fin 3 ↦ p.1.1.1) heq))
    refine ⟨(c₂, k₂), ⟨hne_s, hk₂_rev.1, hk₂_rev.2⟩, ?_⟩
    rintro ⟨c', k'⟩ ⟨hne', h1', h2'⟩
    have hm_in' : m_pt ∈ initChart P c' '' (initSimplex P c').carrier := by
      set q' : Euc 2 := (1 / 2 : ℝ) • (initSimplex P c').vertex (next3 k') +
        (1 / 2 : ℝ) • (initSimplex P c').vertex (prev3 k')
      have hq'_car : q' ∈ (initSimplex P c').carrier :=
        (initSimplex P c').convex_carrier ((initSimplex P c').vertex_mem_carrier _)
          ((initSimplex P c').vertex_mem_carrier _) (by norm_num) (by norm_num) (by norm_num)
      refine ⟨q', hq'_car, BoundaryPoint.val_injective ?_⟩
      rw [(initChart_val_of_mem_carrier P c' hq'_car).1, hm_val]
      have haff : omodelToFacet P c'.1.1 q' =
          (1 / 2 : ℝ) • (initVertex P c' (next3 k')).1 +
          (1 / 2 : ℝ) • (initVertex P c' (prev3 k')).1 := by
        dsimp only [q', omodelToFacet]
        rw [orientEuc2_add, orientEuc2_smul, orientEuc2_smul]
        have hlin : modelToFacet P (by decide) c'.1.1
            ((1 / 2 : ℝ) • orientEuc2 (facetSign P c'.1.1) ((initSimplex P c').vertex (next3 k')) +
             (1 / 2 : ℝ) • orientEuc2 (facetSign P c'.1.1) ((initSimplex P c').vertex (prev3 k'))) =
            (1 / 2 : ℝ) • omodelToFacet P c'.1.1 ((initSimplex P c').vertex (next3 k')) +
            (1 / 2 : ℝ) • omodelToFacet P c'.1.1 ((initSimplex P c').vertex (prev3 k')) := by
          dsimp only [omodelToFacet, modelToFacet]
          rw [map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower,
            Submodule.coe_smul_of_tower]
          module
        rw [hlin, omodelToFacet_initSimplex_vertex, omodelToFacet_initSimplex_vertex]
      rw [haff, h1', h2']; dsimp [m]; abel
    have hm_c'F : m ∈ c'.1.1.carrier := by
      obtain ⟨y', hy', hcy'⟩ := hm_in'
      rw [← hm_val, ← hcy']
      exact (initChart_val_of_mem_carrier P c' hy').2
    rcases honly_FG c'.1.1 hm_c'F with hc'F | hc'G
    · exfalso
      have hsame := (hdir_sign c' k' (Or.inl hc'F) (Or.inr ⟨h1', h2'⟩)).1 hc'F
      exact huv (hsame.1.symm.trans h1')
    · obtain ⟨hc_eq, hk_eq⟩ := initSide_same_facet_same_dir_eq P (hc'G.trans hc₂_G.symm)
        (h1'.trans hk₂_rev.1.symm) (h2'.trans hk₂_rev.2.symm)
      exact Prod.ext hc_eq hk_eq
  · -- Case A: `m` belongs to NO facet other than `F` (interior facet diagonal!).
    push Not at hother
    set a : Euc 2 := (initSimplex P c).vertex (next3 k)
    set b : Euc 2 := (initSimplex P c).vertex (prev3 k)
    have hab : a ≠ b := (initSimplex P c).vertex_injective.ne (by fin_cases k <;> decide)
    set ν : Euc 2 := rot90 (b - a)
    have hν_det : 0 < det2 (b - a) ν := by
      have hnorm : 0 < ‖b - a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm))
      rw [norm_sq_euc2] at hnorm
      have heq : det2 (b - a) ν = ((b - a).ofLp 0) ^ 2 + ((b - a).ofLp 1) ^ 2 := by
        simp [det2, ν, rot90]; ring
      linarith
    -- Every point sufficiently close to `q` in `ofacetToModel P F` lies in `F.carrier`!
    have hball_F : ∃ δ > 0, ∀ y ∈ Metric.ball q δ,
        omodelToFacet P F y ∈ F.carrier ∧ ∀ G : P.Facet, omodelToFacet P F y ∈ G.carrier → G = F :=
          by
      have hgap : ∀ G ∈ P.facets.erase F,
          0 < facetOutOffset P G - ⟪facetOutNormal P G, m - boundaryCenter P⟫ := by
        intro G hG
        have hGF : G ≠ F := (Finset.mem_erase.mp hG).1
        have hmP : m ∈ P.carrier :=
            F.subset_carrier (hm_val ▸ (initChart_val_of_mem_carrier P c hq_car).2)
        have hle := (facetOutNormal_props P G).2.2.2 m hmP
        have hne : ⟪facetOutNormal P G, m - boundaryCenter P⟫ ≠ facetOutOffset P G :=
          fun heq ↦ hother G hGF ((mem_facet_iff_outNormal_eq P G hmP).mpr heq)
        linarith [lt_of_le_of_ne hle hne]
      have hex_δ : ∃ δ > 0, ∀ G ∈ P.facets.erase F,
          δ ≤ facetOutOffset P G - ⟪facetOutNormal P G, m - boundaryCenter P⟫ := by
        by_cases hemp : (P.facets.erase F).Nonempty
        · refine ⟨(P.facets.erase F).inf' hemp (fun G ↦
              facetOutOffset P G - ⟪facetOutNormal P G, m - boundaryCenter P⟫),
            (Finset.lt_inf'_iff _).mpr hgap, fun G hG ↦ Finset.inf'_le _ hG⟩
        · refine ⟨1, zero_lt_one, fun G hG ↦ (hemp ⟨G, hG⟩).elim⟩
      obtain ⟨δ, hδ, hδ_le⟩ := hex_δ
      refine ⟨δ, hδ, fun y hy ↦ ?_⟩
      have hdist : ‖omodelToFacet P F y - m‖ < δ := by
        have hmq : omodelToFacet P F q = m :=
            (initChart_val_of_mem_carrier P c hq_car).1.symm.trans hm_val
        rw [← hmq, norm_omodelToFacet_sub]
        exact Metric.mem_ball.mp hy
      have hy_aff : omodelToFacet P F y ∈ facetAffineSpan P F := by
        dsimp only [omodelToFacet, modelToFacet]
        have hbase := (facetBasepoint P F).2
        have hmem := ((facetCoordIso P (by decide) F).symm (orientEuc2 (facetSign P F) y)).2
        have := AffineSubspace.vadd_mem_of_mem_direction hmem hbase
        simpa [vadd_eq_add] using this
      have hy_eqF : ⟪facetOutNormal P F,
          omodelToFacet P F y - boundaryCenter P⟫ = facetOutOffset P F := by
        have hmq : omodelToFacet P F q = m :=
            (initChart_val_of_mem_carrier P c hq_car).1.symm.trans hm_val
        have hsub : omodelToFacet P F y - boundaryCenter P =
            (omodelToFacet P F y - omodelToFacet P F q) + (m - boundaryCenter P) := by
          rw [hmq]; abel
        have hvdir : omodelToFacet P F y - omodelToFacet P F q ∈ (facetAffineSpan P F).direction :=
            by
          have hq_aff : omodelToFacet P F q ∈ facetAffineSpan P F :=
            subset_affineSpan ℝ F.carrier
              (hmq ▸ hm_val ▸ (initChart_val_of_mem_carrier P c hq_car).2)
          simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hy_aff hq_aff
        rw [hsub, inner_add_right, facetOutNormal_orth_dir P F hvdir, zero_add]
        exact (facetOutNormal_props P F).2.2.1 m
          (hm_val ▸ (initChart_val_of_mem_carrier P c hq_car).2)
      have hy_ltG : ∀ G : P.Facet, G ≠ F →
          ⟪facetOutNormal P G, omodelToFacet P F y - boundaryCenter P⟫ < facetOutOffset P G := by
        intro G hGF
        have hsub : omodelToFacet P F y - boundaryCenter P =
            (omodelToFacet P F y - m) + (m - boundaryCenter P) := by abel
        rw [hsub, inner_add_right]
        have hcs : ⟪facetOutNormal P G, omodelToFacet P F y - m⟫ ≤ ‖omodelToFacet P F y - m‖ := by
          have := abs_real_inner_le_norm (facetOutNormal P G) (omodelToFacet P F y - m)
          rw [(facetOutNormal_props P G).1, one_mul] at this
          exact (le_abs_self _).trans this
        linarith [hδ_le G (Finset.mem_erase.mpr ⟨hGF, Finset.mem_univ G⟩)]
      have hyP : omodelToFacet P F y ∈ P.carrier := by
        rw [mem_carrier_iff_forall_facets]
        intro G
        by_cases hGF : G = F
        · rw [hGF, hy_eqF]
        · exact (hy_ltG G hGF).le
      exact ⟨(mem_facet_iff_outNormal_eq P F hyP).mpr hy_eqF, fun G hyG ↦ by
        by_contra hGF
        linarith [hy_ltG G hGF, (facetOutNormal_props P G).2.2.1 _ hyG]⟩
    obtain ⟨δ, hδ, hball⟩ := hball_F
    -- Sample `y_n = q - ε_n • ν` in the opposite half-plane inside `F`:
    let yn : ℕ → Euc 2 := fun n ↦ q - (δ / (2 * ((n : ℝ) + 1) * (‖ν‖ + 1))) • ν
    have hyn_ball : ∀ n, yn n ∈ Metric.ball q δ := fun n ↦ by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : yn n - q = -(δ / (2 * ((n : ℝ) + 1) * (‖ν‖ + 1))) • ν := by dsimp [yn]; module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      have h1 : ‖ν‖ / (‖ν‖ + 1) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [norm_nonneg ν]
      have h2 : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      calc δ / (2 * ((n : ℝ) + 1) * (‖ν‖ + 1)) * ‖ν‖
          = δ * (1 / (2 * ((n : ℝ) + 1))) * (‖ν‖ / (‖ν‖ + 1)) := by
            field_simp [show (‖ν‖ + 1 : ℝ) ≠ 0 by positivity,
              show ((n : ℝ) + 1) ≠ 0 by positivity]
        _ ≤ δ * (1 / 2) * 1 := mul_le_mul (mul_le_mul_of_nonneg_left h2 hδ.le) h1.le
          (by positivity) (by positivity)
        _ < δ := by linarith
    have hcov : ∀ n, ∃ c' : PullingCellType P,
        initChart P c (yn n) ∈ initChart P c' '' (initSimplex P c').carrier := fun n ↦ by
      have hmem : initChart P c (yn n) ∈ ⋃ c' : PullingCellType P,
          pullingCellChart P (le_refl 3) c' '' (pullingCellSimplex P (le_refl 3) c').carrier := by
        rw [pullingClosedCell_cover P (le_refl 3)]; exact Set.mem_univ _
      obtain ⟨c', y', hy', hcy'⟩ := Set.mem_iUnion.mp hmem
      refine ⟨c', orientEuc2 (facetSign P c'.1.1) y', ?_, ?_⟩
      · rw [initSimplex_mem_carrier_iff, orientEuc2_involutive (facetSign_sq P c'.1.1)]; exact hy'
      · dsimp only [initChart]; rw [orientEuc2_involutive (facetSign_sq P c'.1.1)]; exact hcy'
    choose cn hcn using hcov
    obtain ⟨c₂, hinf⟩ := Finite.exists_infinite_fiber cn
    have hinf' : (cn ⁻¹' {c₂}).Infinite := Set.infinite_coe_iff.mp hinf
    have hcn_F : ∀ n, (cn n).1.1 = F := fun n ↦ by
      obtain ⟨y', hy', hcy'⟩ := hcn n
      have hval1 := (initChart_val_of_omodel_mem_facet P c (hball _ (hyn_ball n)).1).1
      have hval2 := (initChart_val_of_mem_carrier P (cn n) hy').2
      rw [hcy', hval1] at hval2
      exact (hball _ (hyn_ball n)).2 (cn n).1.1 hval2
    obtain ⟨n₀, hn₀⟩ := hinf'.nonempty
    have hc₂_F : c₂.1.1 = F :=
        (congrArg (fun x : PullingCellType P ↦ x.1.1) hn₀).symm.trans (hcn_F n₀)
    have hyn_in_c₂ : ∀ n ∈ cn ⁻¹' {c₂}, yn n ∈ (initSimplex P c₂).carrier := by
      intro n hn
      obtain ⟨y', hy', hcy'⟩ := hcn n
      have hcn_eq : cn n = c₂ := hn
      rw [hcn_eq] at hy' hcy'
      have hval1 := (initChart_val_of_omodel_mem_facet P c (hball _ (hyn_ball n)).1).1
      have hval2 := (initChart_val_of_mem_carrier P c₂ hy').1
      have hv2 : omodelToFacet P F y' = (initChart P c₂ y').val := by
        rw [← hc₂_F]; exact hval2.symm
      have heq_m : omodelToFacet P F y' = omodelToFacet P F (yn n) := by
        rw [hv2, hcy', hval1]
      have hy'_eq : y' = yn n := by
        have := congrArg (ofacetToModel P F) heq_m
        rwa [ofacetToModel_omodelToFacet, ofacetToModel_omodelToFacet] at this
      exact hy'_eq ▸ hy'
    have hq_in_c₂ : q ∈ (initSimplex P c₂).carrier := by
      rw [← (initSimplex P c₂).isCompact_carrier.isClosed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (δ / ε)
      have hinf_gt : ∃ n ∈ cn ⁻¹' {c₂}, N₁ ≤ n := by
        by_contra hbd; push Not at hbd
        exact hinf' ((Set.finite_Iio N₁).subset fun n hn ↦ hbd n hn)
      obtain ⟨n, hn, hn_ge⟩ := hinf_gt
      refine ⟨yn n, hyn_in_c₂ n hn, ?_⟩
      rw [dist_eq_norm]
      have hsub : q - yn n = (δ / (2 * ((n : ℝ) + 1) * (‖ν‖ + 1))) • ν := by dsimp [yn]; module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have h1 : ‖ν‖ / (‖ν‖ + 1) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [norm_nonneg ν]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hgt : δ / ε < (n : ℝ) + 1 := by
        have : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn_ge
        linarith
      calc δ / (2 * ((n : ℝ) + 1) * (‖ν‖ + 1)) * ‖ν‖
          = (δ / (2 * ((n : ℝ) + 1))) * (‖ν‖ / (‖ν‖ + 1)) := by
            field_simp [show (‖ν‖ + 1 : ℝ) ≠ 0 by positivity,
              show ((n : ℝ) + 1) ≠ 0 by positivity]
        _ ≤ (δ / (2 * ((n : ℝ) + 1))) * 1 := mul_le_mul_of_nonneg_left h1.le (by positivity)
        _ < δ / ((n : ℝ) + 1) := by
            rw [mul_one, div_lt_div_iff₀ (by positivity) hpos]; nlinarith
        _ < ε := (div_lt_iff₀ hpos).mpr (by have := (div_lt_iff₀ hε).mp hgt; linarith)
    have hm_in_c₂ : m_pt ∈ initChart P c₂ '' (initSimplex P c₂).carrier := by
      refine ⟨q, hq_in_c₂, BoundaryPoint.val_injective ?_⟩
      rw [(initChart_val_of_mem_carrier P c₂ hq_in_c₂).1, hc₂_F,
        (initChart_val_of_mem_carrier P c hq_car).1]
    obtain ⟨k₂, hk₂_pair⟩ := hmid_mem c₂ hm_in_c₂
    have hk₂_rev : initVertex P c₂ (next3 k₂) = v ∧ initVertex P c₂ (prev3 k₂) = u := by
      rcases hk₂_pair with hsame | hrev
      · exfalso
        have ha₂ : (initSimplex P c₂).vertex (next3 k₂) = a := by
          rw [initSimplex_vertex_eq, hc₂_F, hsame.1]; rfl
        have hb₂ : (initSimplex P c₂).vertex (prev3 k₂) = b := by
          rw [initSimplex_vertex_eq, hc₂_F, hsame.2]; rfl
        have hy_car := hyn_in_c₂ n₀ hn₀
        have hb_nn := (mem_carrier_iff_baryCoord_nonneg (initSimplex P c₂) (yn n₀)).mp hy_car k₂
        have hdet_pos := initPosOrient_side P c₂ k₂
        rw [ha₂, hb₂] at hdet_pos
        -- `det2 (b - a) (yn n₀ - a) = baryCoord k₂ (yn n₀) * det2 (b - a) (v₂ k₂ - a) ≥ 0`:
        have hdet_ge : 0 ≤ det2 (b - a) (yn n₀ - a) := by
          have hx_c : yn n₀ = baryCoord (initSimplex P c₂) (next3 k₂) (yn n₀) • a +
              baryCoord (initSimplex P c₂) (prev3 k₂) (yn n₀) • b +
              baryCoord (initSimplex P c₂) k₂ (yn n₀) • (initSimplex P c₂).vertex k₂ := by
            rw [← ha₂, ← hb₂]; exact comb_baryCoord_side (initSimplex P c₂) k₂ (yn n₀)
          have h1 : (1 : ℝ) • a = (baryCoord (initSimplex P c₂) (next3 k₂) (yn n₀) +
              baryCoord (initSimplex P c₂) (prev3 k₂) (yn n₀) +
              baryCoord (initSimplex P c₂) k₂ (yn n₀)) • a := by
            rw [sum_baryCoord_side (initSimplex P c₂) k₂ (yn n₀)]
          have hsub : yn n₀ - a = baryCoord (initSimplex P c₂) (prev3 k₂) (yn n₀) • (b - a) +
              baryCoord (initSimplex P c₂) k₂ (yn n₀) • ((initSimplex P c₂).vertex k₂ - a) := by
            conv_lhs => rw [hx_c]; rhs; rw [← one_smul ℝ a, h1]
            module
          rw [hsub]
          have : det2 (b - a) (baryCoord (initSimplex P c₂) (prev3 k₂) (yn n₀) • (b - a) +
              baryCoord (initSimplex P c₂) k₂ (yn n₀) • ((initSimplex P c₂).vertex k₂ - a)) =
              baryCoord (initSimplex P c₂) k₂ (yn n₀) *
                det2 (b - a) ((initSimplex P c₂).vertex k₂ - a) := by
            simp [det2]; ring
          rw [this]
          exact mul_nonneg hb_nn hdet_pos.le
        have hdet_lt : det2 (b - a) (yn n₀ - a) < 0 := by
          have hsub : yn n₀ - a = (1 / 2 : ℝ) • (b - a) -
              (δ / (2 * ((n₀ : ℝ) + 1) * (‖ν‖ + 1))) • ν := by dsimp [yn, q]; module
          rw [hsub]
          have : det2 (b - a) ((1 / 2 : ℝ) • (b - a) -
              (δ / (2 * ((n₀ : ℝ) + 1) * (‖ν‖ + 1))) • ν) =
              -(δ / (2 * ((n₀ : ℝ) + 1) * (‖ν‖ + 1))) * det2 (b - a) ν := by
            simp [det2]; ring
          rw [this]
          have hpos_e : 0 < δ / (2 * ((n₀ : ℝ) + 1) * (‖ν‖ + 1)) := by positivity
          nlinarith
        linarith
      · exact hrev
    have hne_s : (c₂, k₂) ≠ (c, k) := fun heq ↦ by
      have h1 : initVertex P c₂ (next3 k₂) = u := by
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
      exact huv (h1.symm.trans hk₂_rev.1)
    refine ⟨(c₂, k₂), ⟨hne_s, hk₂_rev.1, hk₂_rev.2⟩, ?_⟩
    rintro ⟨c', k'⟩ ⟨hne', h1', h2'⟩
    have hm_c'F : m ∈ c'.1.1.carrier := by
      have hu' : u.1 ∈ c'.1.1.carrier := by
        rw [← h2']; exact (pullingCell_basic P (by decide) c').1 (initPerm P c' (prev3 k'))
      have hv' : v.1 ∈ c'.1.1.carrier := by
        rw [← h1']; exact (pullingCell_basic P (by decide) c').1 (initPerm P c' (next3 k'))
      exact c'.1.1.convex hu' hv' (by norm_num) (by norm_num) (by norm_num)
    have hc'F : c'.1.1 = F := by
      by_contra hneF
      exact hother c'.1.1 hneF hm_c'F
    obtain ⟨hc_eq, hk_eq⟩ := initSide_same_facet_same_dir_eq P (hc'F.trans hc₂_F.symm)
      (h1'.trans hk₂_rev.1.symm) (h2'.trans hk₂_rev.2.symm)
    exact Prod.ext hc_eq hk_eq

private def initTwin (P : ConvexPolytope 3) (s : PullingCellType P × Fin 3) :
    PullingCellType P × Fin 3 :=
  (initSide_existsUnique_partner P s).choose

private theorem initTwin_spec (P : ConvexPolytope 3) (s : PullingCellType P × Fin 3) :
    initTwin P s ≠ s ∧
    initVertex P (initTwin P s).1 (next3 (initTwin P s).2) = initVertex P s.1 (prev3 s.2) ∧
    initVertex P (initTwin P s).1 (prev3 (initTwin P s).2) = initVertex P s.1 (next3 s.2) :=
  (initSide_existsUnique_partner P s).choose_spec.1

private theorem initTwin_involutive (P : ConvexPolytope 3) :
    Function.Involutive (initTwin P) := fun s ↦ by
  have h1 := initTwin_spec P s
  exact ((initSide_existsUnique_partner P (initTwin P s)).choose_spec.2 s
    ⟨h1.1.symm, h1.2.2.symm, h1.2.1.symm⟩).symm

/-- No pulling cell `c` in facet `c.1.1` can have all three of its vertices inside a distinct facet
`H ≠ c.1.1`. -/
private theorem initCell_not_subset_other_facet (P : ConvexPolytope 3)
    (c : PullingCellType P) (H : P.Facet) (hHF : H ≠ c.1.1)
    (hall : ∀ i : Fin 3, (initVertex P c i).1 ∈ H.carrier) : False := by
  set F := c.1.1
  have hleF : affineSpan ℝ (Set.range fun i : Fin 3 ↦ (initVertex P c i).1) ≤
      facetAffineSpan P F := affineSpan_le.mpr (by
    rintro _ ⟨i, rfl⟩
    exact subset_affineSpan ℝ _ ((pullingCell_basic P (by decide) c).1 (initPerm P c i)))
  have hind : AffineIndependent ℝ (fun i : Fin 3 ↦ (initVertex P c i).1) :=
    (pullingCell_basic P (by decide) c).2.2.2.comp_embedding (initPerm P c).toEmbedding
  have hdim_span : Module.finrank ℝ
      (affineSpan ℝ (Set.range fun i : Fin 3 ↦ (initVertex P c i).1)).direction = 2 := by
    rw [direction_affineSpan, hind.finrank_vectorSpan (Fintype.card_fin 3)]
  have hdimF : Module.finrank ℝ (facetAffineSpan P F).direction = 2 := by
    rw [facetAffineSpan, direction_affineSpan]; have := F.finrank_add_one; omega
  have hdimH : Module.finrank ℝ (facetAffineSpan P H).direction = 2 := by
    rw [facetAffineSpan, direction_affineSpan]; have := H.finrank_add_one; omega
  have haff_eq : affineSpan ℝ (Set.range fun i : Fin 3 ↦ (initVertex P c i).1) =
      facetAffineSpan P F :=
    affineSubspace_eq_of_direction_eq
      (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hleF)
        (hdim_span.trans hdimF.symm))
      ⟨(initVertex P c 0).1, subset_affineSpan ℝ _ ⟨0, rfl⟩,
        subset_affineSpan ℝ _ ((pullingCell_basic P (by decide) c).1 (initPerm P c 0))⟩
  have hsubH : affineSpan ℝ (Set.range fun i : Fin 3 ↦ (initVertex P c i).1) ≤
      facetAffineSpan P H := affineSpan_le.mpr (by
    rintro _ ⟨i, rfl⟩; exact subset_affineSpan ℝ _ (hall i))
  have haffFH : facetAffineSpan P F = facetAffineSpan P H :=
    affineSubspace_eq_of_direction_eq
      (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le (haff_eq ▸ hsubH))
        (hdimF.trans hdimH.symm))
      ⟨(initVertex P c 0).1,
        subset_affineSpan ℝ _ ((pullingCell_basic P (by decide) c).1 (initPerm P c 0)),
        subset_affineSpan ℝ _ (hall 0)⟩
  have h1 := (ExposedFace.ofFacet P F).inter_affineSpan_eq_self
  have h2 := (ExposedFace.ofFacet P H).inter_affineSpan_eq_self
  rw [ExposedFace.ofFacet_carrier, ← facetAffineSpan] at h1 h2
  exact hHF (ConvexPolytope.Facet.ext (by rw [← h2, ← haffFH, h1]))

/-- Open-neighborhood containment `Metric.ball x₀ r₁ ⊆ σ₁° ∪ φ '' σ₂° ∪ openSegment a b` around an
interior point `x₀` of the shared side of `initSimplex P c₁` and its twin `c₂`. -/
private theorem initChart_localIsometry_side_open_ball (P : ConvexPolytope 3)
    (c₁ c₂ : PullingCellType P) (k₁ k₂ : Fin 3)
    (htw : initTwin P (c₁, k₁) = (c₂, k₂))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1) :
    let σ₁ := initSimplex P c₁
    let σ₂ := initSimplex P c₂
    let a := σ₁.vertex (next3 k₁)
    let b := σ₁.vertex (prev3 k₁)
    let x₀ := (1 - t₀) • a + t₀ • b
    let φ := sideUnfoldIso σ₁ σ₂ k₁ k₂
    ∃ r₁ > 0, Metric.ball x₀ r₁ ⊆
      σ₁.openCarrier ∪ φ '' σ₂.openCarrier ∪ openSegment ℝ a b := by
  dsimp only
  set F₁ := c₁.1.1; set F₂ := c₂.1.1
  set σ₁ := initSimplex P c₁; set σ₂ := initSimplex P c₂
  set a := σ₁.vertex (next3 k₁); set b := σ₁.vertex (prev3 k₁)
  set x₀ := (1 - t₀) • a + t₀ • b
  set φ := sideUnfoldIso σ₁ σ₂ k₁ k₂
  set φ_inv := sideUnfoldIso σ₂ σ₁ k₂ k₁
  have hsp := initTwin_spec P (c₁, k₁)
  rw [htw] at hsp
  have hab : a ≠ b := σ₁.vertex_injective.ne (by fin_cases k₁ <;> decide)
  have hne₂ : prev3 k₂ ≠ next3 k₂ := by fin_cases k₂ <;> decide
  have hv₂ : σ₂.vertex (prev3 k₂) ≠ σ₂.vertex (next3 k₂) := σ₂.vertex_injective.ne hne₂
  have hlen : ‖σ₂.vertex (next3 k₂) - σ₂.vertex (prev3 k₂)‖ = ‖b - a‖ := by
    have h1 : ‖σ₂.vertex (next3 k₂) - σ₂.vertex (prev3 k₂)‖ =
        ‖(initVertex P c₁ (prev3 k₁)).1 - (initVertex P c₁ (next3 k₁)).1‖ := by
      rw [← norm_omodelToFacet_sub P F₂, omodelToFacet_initSimplex_vertex,
        omodelToFacet_initSimplex_vertex, hsp.2.1, hsp.2.2]
    have h2 : ‖b - a‖ =
        ‖(initVertex P c₁ (prev3 k₁)).1 - (initVertex P c₁ (next3 k₁)).1‖ := by
      rw [← norm_omodelToFacet_sub P F₁, omodelToFacet_initSimplex_vertex,
        omodelToFacet_initSimplex_vertex]
    exact h1.trans h2.symm
  have hφ_inv : ∀ y, φ_inv (φ y) = y := fun y ↦ by
    dsimp only [φ, φ_inv, sideUnfoldIso]
    rw [segIso_swap_endpoints hab hlen.symm]
    exact segIso_symm_apply hv₂ hlen y
  have hφ_left : φ (σ₂.vertex (prev3 k₂)) = a := segIso_apply_left
  have hφ_right : φ (σ₂.vertex (next3 k₂)) = b := segIso_apply_right hv₂ hlen
  have hdet1 : 0 < det2 (b - a) (σ₁.vertex k₁ - a) := initPosOrient_side P c₁ k₁
  have hdet2 : 0 < det2 (a - b) (φ (σ₂.vertex k₂) - b) := by
    rw [← hφ_left, ← hφ_right]; dsimp only [φ, sideUnfoldIso]
    rw [det2_segIso hv₂ hlen]; exact initPosOrient_side P c₂ k₂
  let σ₂' : EuclideanSimplex 3 := mkPosSimplex b a (φ (σ₂.vertex k₂)) hdet2
  have hφ_img_open : φ '' σ₂.openCarrier = σ₂'.openCarrier := by
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩
      rw [mem_openCarrier_iff_baryCoord_pos] at hy ⊢
      have hsum := sum_baryCoord_eq_one σ₂ y
      have hy_c := (sum_baryCoord_smul_vertex σ₂ y).symm
      have hφ_y : φ y = baryCoord σ₂ (next3 k₂) y • b + baryCoord σ₂ (prev3 k₂) y • a +
          baryCoord σ₂ k₂ y • φ (σ₂.vertex k₂) := by
        have h1 : φ y = ∑ i : Fin 3, baryCoord σ₂ i y • φ (σ₂.vertex i) := by
          conv_lhs => rw [hy_c]
          dsimp only [φ, sideUnfoldIso]
          exact segIso_affine_sum _ _ _ _ _ _ hsum
        rw [h1, Fin.sum_univ_three]
        match k₂ with
        | 0 => dsimp [next3, prev3] at hφ_left hφ_right ⊢; rw [hφ_left, hφ_right]; abel
        | 1 => dsimp [next3, prev3] at hφ_left hφ_right ⊢; rw [hφ_left, hφ_right]; abel
        | 2 => dsimp [next3, prev3] at hφ_left hφ_right ⊢; rw [hφ_left, hφ_right]
      let w : Fin 3 → ℝ :=
        ![baryCoord σ₂ (next3 k₂) y, baryCoord σ₂ (prev3 k₂) y, baryCoord σ₂ k₂ y]
      have hw1 : ∑ i : Fin 3, w i = 1 := by
        simp only [w, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        linarith [sum_baryCoord_side σ₂ k₂ y]
      have hcomb : φ y = ∑ i : Fin 3, w i • σ₂'.vertex i := by
        rw [hφ_y]
        simp [w, σ₂', mkPosSimplex, Fin.sum_univ_three]
      intro i
      rw [hcomb, baryCoord_combination σ₂' hw1 i]
      fin_cases i <;> simp [w, hy]
    · intro hz
      rw [mem_openCarrier_iff_baryCoord_pos] at hz
      refine ⟨φ_inv z, ?_, ?_⟩
      · have hsum := sum_baryCoord_eq_one σ₂' z
        have hz_c := (sum_baryCoord_smul_vertex σ₂' z).symm
        have hinv_z : φ_inv z = baryCoord σ₂' 0 z • σ₂.vertex (next3 k₂) +
            baryCoord σ₂' 1 z • σ₂.vertex (prev3 k₂) +
            baryCoord σ₂' 2 z • σ₂.vertex k₂ := by
          have hinv_left : φ_inv a = σ₂.vertex (prev3 k₂) := by rw [← hφ_left, hφ_inv]
          have hinv_right : φ_inv b = σ₂.vertex (next3 k₂) := by rw [← hφ_right, hφ_inv]
          have hinv_k : φ_inv (φ (σ₂.vertex k₂)) = σ₂.vertex k₂ := hφ_inv _
          have h1 : φ_inv z = ∑ i : Fin 3, baryCoord σ₂' i z • φ_inv (σ₂'.vertex i) := by
            conv_lhs => rw [hz_c]
            dsimp only [φ_inv, sideUnfoldIso]
            exact segIso_affine_sum _ _ _ _ _ _ hsum
          rw [h1, Fin.sum_univ_three]
          simp only [σ₂', mkPosSimplex, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            hinv_left, hinv_right, hinv_k]
        let w : Fin 3 → ℝ := fun i ↦
          if i = next3 k₂ then baryCoord σ₂' 0 z
          else if i = prev3 k₂ then baryCoord σ₂' 1 z else baryCoord σ₂' 2 z
        have hw1 : ∑ i : Fin 3, w i = 1 := by
          rw [Fin.sum_univ_three] at hsum ⊢
          fin_cases k₂ <;> simp [w, next3, prev3] <;> linarith
        have hcomb : φ_inv z = ∑ i : Fin 3, w i • σ₂.vertex i := by
          rw [hinv_z, Fin.sum_univ_three]
          fin_cases k₂ <;> simp [w, next3, prev3] <;> abel
        rw [mem_openCarrier_iff_baryCoord_pos]
        intro i
        rw [hcomb, baryCoord_combination σ₂ hw1 i]
        dsimp only [w]; split_ifs <;> exact hz _
      · dsimp only [φ, φ_inv, sideUnfoldIso]
        rw [segIso_swap_endpoints hab hlen.symm]
        exact segIso_symm_apply hab hlen.symm z
  have hpos1 : 0 < baryCoord σ₁ (next3 k₁) x₀ ∧ 0 < baryCoord σ₁ (prev3 k₁) x₀ := by
    let w : Fin 3 → ℝ := fun i ↦ if i = next3 k₁ then 1 - t₀ else if i = prev3 k₁ then t₀ else 0
    have hw1 : ∑ i : Fin 3, w i = 1 := by
      fin_cases k₁ <;> simp [w, next3, prev3, Fin.sum_univ_three]
    have hcomb : x₀ = ∑ i : Fin 3, w i • σ₁.vertex i := by
      fin_cases k₁
      · simp [x₀, a, b, w, next3, prev3, Fin.sum_univ_three]
      · simp [x₀, a, b, w, next3, prev3, Fin.sum_univ_three]; abel
      · simp [x₀, a, b, w, next3, prev3, Fin.sum_univ_three]
    have hn : baryCoord σ₁ (next3 k₁) x₀ = 1 - t₀ := by
      rw [hcomb, baryCoord_combination σ₁ hw1]; simp [w]
    have hp : baryCoord σ₁ (prev3 k₁) x₀ = t₀ := by
      have hne : prev3 k₁ ≠ next3 k₁ := by fin_cases k₁ <;> decide
      rw [hcomb, baryCoord_combination σ₁ hw1]; simp [w, hne]
    exact ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩
  have hpos2 : 0 < baryCoord σ₂' 0 x₀ ∧ 0 < baryCoord σ₂' 1 x₀ := by
    let w : Fin 3 → ℝ := ![t₀, 1 - t₀, 0]
    have hw1 : ∑ i : Fin 3, w i = 1 := by simp [w, Fin.sum_univ_three]
    have hcomb : x₀ = ∑ i : Fin 3, w i • σ₂'.vertex i := by
      simp [x₀, w, σ₂', mkPosSimplex, Fin.sum_univ_three]; abel
    have h0 : baryCoord σ₂' 0 x₀ = t₀ := by rw [hcomb, baryCoord_combination σ₂' hw1]; rfl
    have h1 : baryCoord σ₂' 1 x₀ = 1 - t₀ := by rw [hcomb, baryCoord_combination σ₂' hw1]; rfl
    exact ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have hop : IsOpen {x : Euc 2 | 0 < baryCoord σ₁ (next3 k₁) x ∧ 0 < baryCoord σ₁ (prev3 k₁) x ∧
      0 < baryCoord σ₂' 0 x ∧ 0 < baryCoord σ₂' 1 x} :=
    (isOpen_lt continuous_const (continuous_baryCoord σ₁ (next3 k₁))).inter
      ((isOpen_lt continuous_const (continuous_baryCoord σ₁ (prev3 k₁))).inter
        ((isOpen_lt continuous_const (continuous_baryCoord σ₂' 0)).inter
          (isOpen_lt continuous_const (continuous_baryCoord σ₂' 1))))
  obtain ⟨r₁, hr₁, hB₁⟩ := Metric.isOpen_iff.mp hop x₀ ⟨hpos1.1, hpos1.2, hpos2.1, hpos2.2⟩
  refine ⟨r₁, hr₁, fun x hx ↦ ?_⟩
  obtain ⟨h1n, h1p, h20, h21⟩ := hB₁ hx
  have hdet_eq1 : det2 (b - a) (x - a) = baryCoord σ₁ k₁ x * det2 (b - a) (σ₁.vertex k₁ - a) := by
    rw [show x - a = baryCoord σ₁ (prev3 k₁) x • (b - a) +
        baryCoord σ₁ k₁ x • (σ₁.vertex k₁ - a) from sub_vertex_next3_eq σ₁ k₁ x]
    simp [det2]; ring
  have hdet_eq2 : det2 (a - b) (x - b) =
      baryCoord σ₂' 2 x * det2 (a - b) (φ (σ₂.vertex k₂) - b) := by
    have hsub : x - b = baryCoord σ₂' 1 x • (a - b) +
        baryCoord σ₂' 2 x • (φ (σ₂.vertex k₂) - b) := by
      have hs := (sum_baryCoord_smul_vertex σ₂' x).symm
      have hsum := sum_baryCoord_eq_one σ₂' x
      have h1 : (1 : ℝ) • b = (baryCoord σ₂' 0 x + baryCoord σ₂' 1 x + baryCoord σ₂' 2 x) • b := by
        rw [Fin.sum_univ_three] at hsum; rw [hsum]
      conv_lhs => rw [hs, Fin.sum_univ_three]; rhs; rw [← one_smul ℝ b, h1]
      simp only [σ₂', mkPosSimplex, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      module
    rw [hsub]; simp [det2]; ring
  have hdet_neg : det2 (a - b) (x - b) = -det2 (b - a) (x - a) := by simp [det2]; ring
  rcases lt_trichotomy 0 (det2 (b - a) (x - a)) with hgt | heq | hlt
  · left; left
    rw [mem_openCarrier_iff_baryCoord_pos]
    intro i
    rcases fin3_trichotomy k₁ i with rfl | rfl | rfl
    · nlinarith [hdet1, hdet_eq1, hgt]
    · exact h1n
    · exact h1p
  · right
    have hbk0 : baryCoord σ₁ k₁ x = 0 := by nlinarith [hdet1, hdet_eq1, heq]
    have hsum' : baryCoord σ₁ (next3 k₁) x + baryCoord σ₁ (prev3 k₁) x = 1 := by
      linarith [sum_baryCoord_side σ₁ k₁ x]
    refine ⟨baryCoord σ₁ (next3 k₁) x, baryCoord σ₁ (prev3 k₁) x, h1n, h1p, hsum', ?_⟩
    conv_rhs => rw [comb_baryCoord_side σ₁ k₁ x]
    rw [hbk0, zero_smul, add_zero]
  · left; right
    rw [hφ_img_open, mem_openCarrier_iff_baryCoord_pos]
    intro i
    match i with
    | 0 => exact h20
    | 1 => exact h21
    | 2 => nlinarith [hdet2, hdet_eq2, hdet_neg, hlt]

/-- Any facet `H` containing an interior point `(1 - t₀) u + t₀ v` of the shared side of twin
pulling cells `(c₁, k₁)` and `(c₂, k₂)` must equal `c₁.1.1` or `c₂.1.1`. -/
private theorem initChart_localIsometry_side_avoid_other_facets (P : ConvexPolytope 3)
    (c₁ c₂ : PullingCellType P) (k₁ k₂ : Fin 3)
    (htw : initTwin P (c₁, k₁) = (c₂, k₂))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1) (H : P.Facet)
    (hH : (1 - t₀) • (initVertex P c₁ (next3 k₁)).1 + t₀ • (initVertex P c₁ (prev3 k₁)).1 ∈
      H.carrier) :
    H = c₁.1.1 ∨ H = c₂.1.1 := by
  set F₁ := c₁.1.1; set F₂ := c₂.1.1
  set σ₁ := initSimplex P c₁; set σ₂ := initSimplex P c₂
  set a := σ₁.vertex (next3 k₁); set b := σ₁.vertex (prev3 k₁)
  set u := initVertex P c₁ (next3 k₁); set v := initVertex P c₁ (prev3 k₁)
  have hsp := initTwin_spec P (c₁, k₁)
  rw [htw] at hsp
  dsimp only at hsp
  have huv : u ≠ v := (initVertex_injective P c₁).ne (by fin_cases k₁ <;> decide)
  have hab : a ≠ b := σ₁.vertex_injective.ne (by fin_cases k₁ <;> decide)
  obtain ⟨huH, hvH⟩ := mem_facet_of_open_comb u.2.1 v.2.1 ht₀.1 ht₀.2 hH
  by_cases hF12 : F₁ = F₂
  · left
    by_contra hHF
    have hpH := facetOutNormal_props P H
    have hneg : ∀ c' : PullingCellType P, c'.1.1 = F₁ → ∀ k' : Fin 3,
        ((initVertex P c' (next3 k') = u ∧ initVertex P c' (prev3 k') = v) ∨
         (initVertex P c' (next3 k') = v ∧ initVertex P c' (prev3 k') = u)) →
        ⟪facetOutNormal P H, (initVertex P c' k').1 - u.1⟫ < 0 := by
      intro c' hc' k' hpr
      set w' := initVertex P c' k'
      have hw'_notH : w'.1 ∉ H.carrier := fun hw'H ↦
        initCell_not_subset_other_facet P c' H (hc'.symm ▸ hHF) (fun i ↦ by
          rcases fin3_trichotomy k' i with rfl | rfl | rfl
          · exact hw'H
          · rcases hpr with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact h1.symm ▸ huH; exact h1.symm ▸ hvH]
          · rcases hpr with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact h2.symm ▸ hvH; exact h2.symm ▸ huH])
      have hlt : ⟪facetOutNormal P H, w'.1 - boundaryCenter P⟫ < facetOutOffset P H :=
        lt_of_le_of_ne (hpH.2.2.2 w'.1 w'.2.1)
          fun heq ↦ hw'_notH ((mem_facet_iff_outNormal_eq P H w'.2.1).mpr heq)
      have hsub : w'.1 - u.1 = (w'.1 - boundaryCenter P) - (u.1 - boundaryCenter P) := by abel
      rw [hsub, inner_sub_right, hpH.2.2.1 u.1 huH]; linarith
    have hn1 := hneg c₁ rfl k₁ (Or.inl ⟨rfl, rfl⟩)
    have hn2 := hneg c₂ hF12.symm k₂ (Or.inr ⟨hsp.2.1, hsp.2.2⟩)
    have hd1 : 0 < det2 (b - a) (σ₁.vertex k₁ - a) := initPosOrient_side P c₁ k₁
    have hd2 : det2 (b - a) (σ₂.vertex k₂ - a) < 0 := by
      have hF12' : c₁.1.1 = c₂.1.1 := hF12
      have ha₂ : σ₂.vertex (prev3 k₂) = a := by
        rw [initSimplex_vertex_eq, ← hF12', hsp.2.2]; rfl
      have hb₂ : σ₂.vertex (next3 k₂) = b := by
        rw [initSimplex_vertex_eq, ← hF12', hsp.2.1]; rfl
      have hpos2 := initPosOrient_side P c₂ k₂
      rw [ha₂, hb₂] at hpos2
      have hsw : det2 (b - a) (σ₂.vertex k₂ - a) = -det2 (a - b) (σ₂.vertex k₂ - b) := by
        simp [det2]; ring
      linarith
    set α := -det2 (b - a) (σ₂.vertex k₂ - a)
    set β := det2 (b - a) (σ₁.vertex k₁ - a)
    have hα : 0 < α := by linarith
    have hβ : 0 < β := hd1
    have hcol2 : det2 (b - a) (α • (σ₁.vertex k₁ - a) + β • (σ₂.vertex k₂ - a)) = 0 := by
      simp [det2, α, β]; ring
    have hpar : ∃ t : ℝ, α • (σ₁.vertex k₁ - a) + β • (σ₂.vertex k₂ - a) = t • (b - a) := by
      set z := α • (σ₁.vertex k₁ - a) + β • (σ₂.vertex k₂ - a)
      set d := b - a
      have hd_sq : d.ofLp 0 ^ 2 + d.ofLp 1 ^ 2 ≠ 0 := by
        have hba0 : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm))
        rw [norm_sq_euc2] at hba0; exact hba0.ne'
      refine ⟨(z.ofLp 0 * d.ofLp 0 + z.ofLp 1 * d.ofLp 1) / (d.ofLp 0 ^ 2 + d.ofLp 1 ^ 2), ?_⟩
      have hdet_z : d.ofLp 0 * z.ofLp 1 - d.ofLp 1 * z.ofLp 0 = 0 := hcol2
      ext i; match i with
      | 0 =>
        simp only [PiLp.smul_apply, smul_eq_mul]
        field_simp [hd_sq]; linear_combination -d.ofLp 1 * hdet_z
      | 1 =>
        simp only [PiLp.smul_apply, smul_eq_mul]
        field_simp [hd_sq]; linear_combination d.ofLp 0 * hdet_z
    obtain ⟨t, ht⟩ := hpar
    have h3d : α • ((initVertex P c₁ k₁).1 - u.1) + β • ((initVertex P c₂ k₂).1 - u.1) =
        t • (v.1 - u.1) := by
      have hlin : ∀ p₁ p₂ : Euc 2, omodelToFacet P F₁ p₁ - omodelToFacet P F₁ p₂ =
          ((facetCoordIso P (by decide) F₁).symm
            (orientEuc2 (facetSign P F₁) (p₁ - p₂)) : Euc 3) := fun p₁ p₂ ↦ by
        dsimp only [omodelToFacet, modelToFacet]
        rw [add_sub_add_right_eq_sub, ← Submodule.coe_sub, ← map_sub, ← orientEuc2_sub]
      have ha_v : omodelToFacet P F₁ a = u.1 := omodelToFacet_initSimplex_vertex P c₁ (next3 k₁)
      have hb_v : omodelToFacet P F₁ b = v.1 := omodelToFacet_initSimplex_vertex P c₁ (prev3 k₁)
      have hw1_v : omodelToFacet P F₁ (σ₁.vertex k₁) = (initVertex P c₁ k₁).1 :=
        omodelToFacet_initSimplex_vertex P c₁ k₁
      have hw2_v : omodelToFacet P F₁ (σ₂.vertex k₂) = (initVertex P c₂ k₂).1 := by
        rw [hF12]; exact omodelToFacet_initSimplex_vertex P c₂ k₂
      rw [← hw1_v, ← hw2_v, ← ha_v, ← hb_v, hlin, hlin, hlin,
        ← Submodule.coe_smul_of_tower, ← Submodule.coe_smul_of_tower, ← Submodule.coe_add,
        ← Submodule.coe_smul_of_tower, ← map_smul, ← map_smul, ← map_add, ← map_smul,
        ← orientEuc2_smul, ← orientEuc2_smul, ← orientEuc2_add, ← orientEuc2_smul, ht]
    have hdot := congrArg (fun x : Euc 3 ↦ ⟪facetOutNormal P H, x⟫) h3d
    have hvu0 : ⟪facetOutNormal P H, v.1 - u.1⟫ = 0 := by
      have hsub : v.1 - u.1 = (v.1 - boundaryCenter P) - (u.1 - boundaryCenter P) := by abel
      rw [hsub, inner_sub_right, hpH.2.2.1 v.1 hvH, hpH.2.2.1 u.1 huH, sub_self]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      hvu0, mul_zero] at hdot
    nlinarith [hα, hβ, hn1, hn2, hdot]
  · have hu1 : u.1 ∈ F₁.carrier :=
      (pullingCell_basic P (by decide) c₁).1 (initPerm P c₁ (next3 k₁))
    have hv1 : v.1 ∈ F₁.carrier :=
      (pullingCell_basic P (by decide) c₁).1 (initPerm P c₁ (prev3 k₁))
    have hu2 : u.1 ∈ F₂.carrier :=
      (show initVertex P c₂ (prev3 k₂) = u from hsp.2.2) ▸
        (pullingCell_basic P (by decide) c₂).1 (initPerm P c₂ (prev3 k₂))
    have hv2 : v.1 ∈ F₂.carrier :=
      (show initVertex P c₂ (next3 k₂) = v from hsp.2.1) ▸
        (pullingCell_basic P (by decide) c₂).1 (initPerm P c₂ (next3 k₂))
    have hadj : P.oneSkeleton.Adj u v :=
      distinct_facets_shared_vertices_adj P hF12 huv hu1 hv1 hu2 hv2
    set S_uv := P.facets.filter (fun H' : P.Facet ↦ u ∈ H'.vertices ∧ v ∈ H'.vertices)
    have hpair_sub : ({F₁, F₂} : Finset P.Facet) ⊆ S_uv := by
      intro X hX; rcases Finset.mem_insert.mp hX with rfl | hX
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (F₁.mem_vertices_iff u).mpr hu1,
          (F₁.mem_vertices_iff v).mpr hv1⟩
      · rw [Finset.mem_singleton.mp hX]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (F₂.mem_vertices_iff u).mpr hu2,
          (F₂.mem_vertices_iff v).mpr hv2⟩
    have heq_set : ({F₁, F₂} : Finset P.Facet) = S_uv :=
      Finset.eq_of_subset_of_card_le hpair_sub
        (by rw [Finset.card_pair hF12, dim3_edge_incident_facets_card P hadj])
    have hH_in : H ∈ ({F₁, F₂} : Finset P.Facet) := heq_set ▸
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.mem_vertices_iff u).mpr huH,
        (H.mem_vertices_iff v).mpr hvH⟩
    simpa using hH_in

/-- Side-interior local isometry of the unfolded chart `U` on `initFlatTri3 P`. -/
private theorem initChart_localIsometry_side (P : ConvexPolytope 3)
    (s : PullingCellType P × Fin 3) (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1) :
    let σ₁ := initSimplex P s.1
    let σ₂ := initSimplex P (initTwin P s).1
    let x₀ := (1 - t₀) • σ₁.vertex (next3 s.2) + t₀ • σ₁.vertex (prev3 s.2)
    let φ := sideUnfoldIso σ₁ σ₂ s.2 (initTwin P s).2
    let U := sideUnfoldChart σ₁ σ₂ s.2 (initTwin P s).2
      (initChart P s.1) (initChart P (initTwin P s).1)
    ∃ r : ℝ, 0 < r ∧
      Metric.ball x₀ r ⊆ σ₁.openCarrier ∪ φ '' σ₂.openCarrier ∪
        openSegment ℝ (σ₁.vertex (next3 s.2)) (σ₁.vertex (prev3 s.2)) ∧
      (∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, dist (U x) (U y) = dist x y) ∧
      Metric.ball (U x₀) r ⊆ U '' Metric.ball x₀ r := by
  rcases s with ⟨c₁, k₁⟩
  rcases htw : initTwin P (c₁, k₁) with ⟨c₂, k₂⟩
  dsimp only
  set F₁ := c₁.1.1; set F₂ := c₂.1.1
  set σ₁ := initSimplex P c₁; set σ₂ := initSimplex P c₂
  set a := σ₁.vertex (next3 k₁); set b := σ₁.vertex (prev3 k₁)
  set x₀ := (1 - t₀) • a + t₀ • b
  set φ := sideUnfoldIso σ₁ σ₂ k₁ k₂
  set φ_inv := sideUnfoldIso σ₂ σ₁ k₂ k₁
  set U := sideUnfoldChart σ₁ σ₂ k₁ k₂ (initChart P c₁) (initChart P c₂)
  have hsp := initTwin_spec P (c₁, k₁)
  rw [htw] at hsp
  dsimp only at hsp
  set u := initVertex P c₁ (next3 k₁); set v := initVertex P c₁ (prev3 k₁)
  have hU_on1 : ∀ {z : Euc 2}, z ∈ σ₁.carrier → U z = initChart P c₁ z := fun hz ↦
    sideUnfoldChart_eq_first hz
  have huv : u ≠ v := (initVertex_injective P c₁).ne (by fin_cases k₁ <;> decide)
  have hab : a ≠ b := σ₁.vertex_injective.ne (by fin_cases k₁ <;> decide)
  have hne₂ : prev3 k₂ ≠ next3 k₂ := by fin_cases k₂ <;> decide
  have hv₂ : σ₂.vertex (prev3 k₂) ≠ σ₂.vertex (next3 k₂) := σ₂.vertex_injective.ne hne₂
  have hlen : ‖σ₂.vertex (next3 k₂) - σ₂.vertex (prev3 k₂)‖ = ‖b - a‖ := by
    have h1 : ‖σ₂.vertex (next3 k₂) - σ₂.vertex (prev3 k₂)‖ = ‖v.1 - u.1‖ := by
      rw [← norm_omodelToFacet_sub P F₂, omodelToFacet_initSimplex_vertex,
        omodelToFacet_initSimplex_vertex, hsp.2.1, hsp.2.2]
    have h2 : ‖b - a‖ = ‖v.1 - u.1‖ := by
      rw [← norm_omodelToFacet_sub P F₁, omodelToFacet_initSimplex_vertex,
        omodelToFacet_initSimplex_vertex]
    exact h1.trans h2.symm
  have hφ_inv : ∀ y, φ_inv (φ y) = y := fun y ↦ by
    dsimp only [φ, φ_inv, sideUnfoldIso]
    rw [segIso_swap_endpoints hab hlen.symm]
    exact segIso_symm_apply hv₂ hlen y
  have hφ_norm : ∀ y₁ y₂, ‖φ y₁ - φ y₂‖ = ‖y₁ - y₂‖ := norm_segIso_sub hv₂ hlen
  have hφ_left : φ (σ₂.vertex (prev3 k₂)) = a := segIso_apply_left
  have hφ_right : φ (σ₂.vertex (next3 k₂)) = b := segIso_apply_right hv₂ hlen
  have hx₀_car : x₀ ∈ σ₁.carrier :=
    σ₁.convex_carrier (σ₁.vertex_mem_carrier _) (σ₁.vertex_mem_carrier _)
      (sub_nonneg.mpr ht₀.2.le) ht₀.1.le (sub_add_cancel 1 t₀)
  have hUx₀ : U x₀ = initChart P c₁ x₀ := sideUnfoldChart_eq_first hx₀_car
  have hball_Q := initChart_localIsometry_side_open_ball P c₁ c₂ k₁ k₂ htw ht₀
  let W : Set (BoundaryPoint P) := (⋃ H ∈ (P.facets.erase F₁).erase F₂, facetSet P H)ᶜ
  have hW_open : IsOpen W :=
    (Set.Finite.isClosed_biUnion (Finset.finite_toSet _) fun H _ ↦
      isClosed_facetSet P H).isOpen_compl
  have hx₀_val : (U x₀).val = (1 - t₀) • u.1 + t₀ • v.1 := by
    rw [hUx₀, (initChart_val_of_mem_carrier P c₁ hx₀_car).1]
    dsimp only [x₀, omodelToFacet]
    rw [orientEuc2_add, orientEuc2_smul, orientEuc2_smul]
    have hlin : modelToFacet P (by decide) F₁
        ((1 - t₀) • orientEuc2 (facetSign P F₁) a + t₀ • orientEuc2 (facetSign P F₁) b) =
        (1 - t₀) • omodelToFacet P F₁ a + t₀ • omodelToFacet P F₁ b := by
      dsimp only [omodelToFacet, modelToFacet]
      rw [map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower,
        Submodule.coe_smul_of_tower]; module
    rw [hlin, omodelToFacet_initSimplex_vertex, omodelToFacet_initSimplex_vertex]
  have hp₀_W : U x₀ ∈ W := by
    simp only [W, Set.mem_compl_iff, Set.mem_iUnion, facetSet, Set.mem_ofPred_eq, not_exists]
    intro H hH hmem
    rw [hx₀_val] at hmem
    rcases initChart_localIsometry_side_avoid_other_facets P c₁ c₂ k₁ k₂ htw ht₀ H hmem with
      rfl | rfl
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hH).2).1 rfl
    · exact (Finset.mem_erase.mp hH).1 rfl
  obtain ⟨rW, hrW, hballW⟩ := Metric.isOpen_iff.mp hW_open (U x₀) hp₀_W
  obtain ⟨r₁, hr₁, hballQ⟩ := hball_Q
  set r : ℝ := min r₁ (rW / 3)
  have hr : 0 < r := lt_min hr₁ (by positivity)
  have hball_sub : Metric.ball x₀ r ⊆ σ₁.openCarrier ∪ φ '' σ₂.openCarrier ∪ openSegment ℝ a b :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hballQ
  have hdet_pos1 : ∀ z, det2 (b - a) (z - a) =
      baryCoord σ₁ k₁ z * det2 (b - a) (σ₁.vertex k₁ - a) := fun z ↦ by
    rw [show z - a = baryCoord σ₁ (prev3 k₁) z • (b - a) +
        baryCoord σ₁ k₁ z • (σ₁.vertex k₁ - a) from sub_vertex_next3_eq σ₁ k₁ z]
    simp [det2]; ring
  have hdet_pos2 : ∀ w, det2 (b - a) (φ w - a) =
      -baryCoord σ₂ k₂ w * det2 (σ₂.vertex (prev3 k₂) - σ₂.vertex (next3 k₂))
        (σ₂.vertex k₂ - σ₂.vertex (next3 k₂)) := fun w ↦ by
    rw [← hφ_left, ← hφ_right]; dsimp only [φ, sideUnfoldIso]
    rw [det2_segIso hv₂ hlen, sub_vertex_prev3_eq σ₂ k₂ w]
    simp [det2]; ring
  have hU_on2 : ∀ y ∈ σ₂.carrier, U (φ y) = initChart P c₂ y := fun y hy ↦ by
    change (if φ y ∈ σ₁.carrier then initChart P c₁ (φ y) else initChart P c₂ (φ_inv (φ y))) = _
    split_ifs with h1
    · have hdet1 : 0 ≤ det2 (b - a) (φ y - a) := by
        rw [hdet_pos1]
        exact mul_nonneg ((mem_carrier_iff_baryCoord_nonneg σ₁ (φ y)).mp h1 k₁)
          (initPosOrient_side P c₁ k₁).le
      have hdet2 : det2 (b - a) (φ y - a) ≤ 0 := by
        rw [hdet_pos2]
        nlinarith [(mem_carrier_iff_baryCoord_nonneg σ₂ y).mp hy k₂, initPosOrient_side P c₂ k₂]
      have hbk1 : baryCoord σ₁ k₁ (φ y) = 0 := by
        have heq0 : det2 (b - a) (φ y - a) = 0 := le_antisymm hdet2 hdet1
        rw [hdet_pos1] at heq0
        nlinarith [initPosOrient_side P c₁ k₁]
      set t := baryCoord σ₁ (prev3 k₁) (φ y)
      have hφy_eq : φ y = (1 - t) • a + t • b := by
        have h1m : baryCoord σ₁ (next3 k₁) (φ y) = 1 - t := by
          linarith [sum_baryCoord_side σ₁ k₁ (φ y)]
        rw [comb_baryCoord_side σ₁ k₁ (φ y), hbk1, zero_smul, add_zero, h1m]
      have hy_eq : y = (1 - t) • σ₂.vertex (prev3 k₂) + t • σ₂.vertex (next3 k₂) := by
        have h1' : φ ((1 - t) • σ₂.vertex (prev3 k₂) + t • σ₂.vertex (next3 k₂)) = φ y := by
          change segIso _ _ _ _ _ = φ y
          rw [segIso_affine, segIso_apply_left, segIso_apply_right hv₂ hlen, hφy_eq]
        have := congrArg φ_inv h1'
        rw [hφ_inv, hφ_inv] at this
        exact this.symm
      apply BoundaryPoint.val_injective
      rw [(initChart_val_of_mem_carrier P c₁ h1).1, (initChart_val_of_mem_carrier P c₂ hy).1,
        hφy_eq, hy_eq]
      have haff : ∀ (c' : PullingCellType P) (i j : Fin 3),
          omodelToFacet P c'.1.1 ((1 - t) • (initSimplex P c').vertex i +
            t • (initSimplex P c').vertex j) =
            (1 - t) • (initVertex P c' i).1 + t • (initVertex P c' j).1 := fun c' i j ↦ by
        have h' : omodelToFacet P c'.1.1
            ((1 - t) • (initSimplex P c').vertex i + t • (initSimplex P c').vertex j) =
            (1 - t) • omodelToFacet P c'.1.1 ((initSimplex P c').vertex i) +
            t • omodelToFacet P c'.1.1 ((initSimplex P c').vertex j) := by
          dsimp only [omodelToFacet]; rw [orientEuc2_add, orientEuc2_smul, orientEuc2_smul]
          dsimp only [modelToFacet]
          rw [map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower,
            Submodule.coe_smul_of_tower]; module
        rw [h', omodelToFacet_initSimplex_vertex, omodelToFacet_initSimplex_vertex]
      rw [haff c₁ (next3 k₁) (prev3 k₁), haff c₂ (prev3 k₂) (next3 k₂), hsp.2.1, hsp.2.2]
    · rw [hφ_inv]
  have hmem_car : ∀ z ∈ Metric.ball x₀ r, z ∈ σ₁.carrier ∨ ∃ w ∈ σ₂.carrier, z = φ w :=
    fun z hz ↦ by
      rcases hball_sub hz with (h1 | ⟨w, hw, rfl⟩) | hseg
      · exact Or.inl (σ₁.openCarrier_subset_carrier h1)
      · exact Or.inr ⟨w, σ₂.openCarrier_subset_carrier hw, rfl⟩
      · exact Or.inl ((openSegment_subset_segment ℝ a b hseg) |>
          σ₁.convex_carrier.segment_subset (σ₁.vertex_mem_carrier _) (σ₁.vertex_mem_carrier _))
  have hcross_le : ∀ {p : Euc 2}, p ∈ Metric.ball x₀ r → p ∈ σ₁.carrier →
      ∀ {wq : Euc 2}, φ wq ∈ Metric.ball x₀ r → wq ∈ σ₂.carrier →
      dist (U p) (U (φ wq)) ≤ ‖p - φ wq‖ := by
    intro p hp hp1 wq hq hwq
    have hdp : 0 ≤ det2 (b - a) (p - a) := by
      rw [hdet_pos1]
      exact mul_nonneg ((mem_carrier_iff_baryCoord_nonneg σ₁ p).mp hp1 k₁)
        (initPosOrient_side P c₁ k₁).le
    have hdq : det2 (b - a) (φ wq - a) ≤ 0 := by
      rw [hdet_pos2]
      nlinarith [(mem_carrier_iff_baryCoord_nonneg σ₂ wq).mp hwq k₂, initPosOrient_side P c₂ k₂]
    set da := det2 (b - a) (p - a)
    set db := -det2 (b - a) (φ wq - a)
    by_cases hsum0 : da + db = 0
    · have hdb0 : db = 0 := by linarith
      have hφq_in1 : φ wq ∈ σ₁.carrier := by
        rcases hball_sub hq with (h1 | ⟨w', hw', hw'eq⟩) | hseg
        · exact σ₁.openCarrier_subset_carrier h1
        · exfalso
          have hw'q : w' = wq := by
            have := congrArg φ_inv hw'eq; rwa [hφ_inv, hφ_inv] at this
          subst hw'q
          have hb := (mem_openCarrier_iff_baryCoord_pos σ₂ w').mp hw' k₂
          have hpos := initPosOrient_side P c₂ k₂
          have := hdet_pos2 w'; nlinarith
        · exact (openSegment_subset_segment ℝ a b hseg) |>
            σ₁.convex_carrier.segment_subset (σ₁.vertex_mem_carrier _) (σ₁.vertex_mem_carrier _)
      rw [hU_on1 hp1, hU_on1 hφq_in1]
      have h1 := initChart_val_of_mem_carrier P c₁ hp1
      have h2 := initChart_val_of_mem_carrier P c₁ hφq_in1
      exact (dist_initChart_eq_norm P c₁ (h1.1 ▸ h1.2) (h2.1 ▸ h2.2)).le
    · have hsum_pos : 0 < da + db := lt_of_le_of_ne (by linarith) (Ne.symm hsum0)
      set θ := da / (da + db)
      have hθ0 : 0 ≤ θ := div_nonneg hdp hsum_pos.le
      have hθ1 : θ ≤ 1 := (div_le_one hsum_pos).mpr (by linarith)
      set z : Euc 2 := (1 - θ) • p + θ • φ wq
      have hz_ball : z ∈ Metric.ball x₀ r :=
        (convex_ball x₀ r) hp hq (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)
      have hz_det0 : det2 (b - a) (z - a) = 0 := by
        have h1 : z - a = (1 - θ) • (p - a) + θ • (φ wq - a) := by dsimp [z]; module
        rw [h1]
        have : det2 (b - a) ((1 - θ) • (p - a) + θ • (φ wq - a)) =
            (1 - θ) * da - θ * db := by simp [det2, da, db]; ring
        rw [this]; dsimp [θ]; field_simp [hsum_pos.ne']; ring
      have hz_seg : z ∈ segment ℝ a b := by
        rcases hball_sub hz_ball with (hz1 | ⟨wz, hwz, hzeq⟩) | hseg
        · exfalso
          have hb := (mem_openCarrier_iff_baryCoord_pos σ₁ z).mp hz1 k₁
          have hpos := initPosOrient_side P c₁ k₁
          rw [hdet_pos1] at hz_det0; nlinarith
        · exfalso
          have hb := (mem_openCarrier_iff_baryCoord_pos σ₂ wz).mp hwz k₂
          have hpos := initPosOrient_side P c₂ k₂
          rw [← hzeq, hdet_pos2] at hz_det0; nlinarith
        · exact openSegment_subset_segment ℝ a b hseg
      obtain ⟨αz, βz, hαz, hβz, hsz, hzeq⟩ := hz_seg
      have hz1 : z ∈ σ₁.carrier :=
        σ₁.convex_carrier (σ₁.vertex_mem_carrier _) (σ₁.vertex_mem_carrier _) hαz hβz hsz |>
          (hzeq ▸ ·)
      set wz : Euc 2 := αz • σ₂.vertex (prev3 k₂) + βz • σ₂.vertex (next3 k₂)
      have hwz_car : wz ∈ σ₂.carrier :=
        σ₂.convex_carrier (σ₂.vertex_mem_carrier _) (σ₂.vertex_mem_carrier _) hαz hβz hsz
      have hφwz : φ wz = z := by
        have h1' : αz = 1 - βz := by linarith
        rw [← hzeq, h1']; dsimp only [φ, sideUnfoldIso, wz]; rw [h1']
        rw [segIso_affine, segIso_apply_left, segIso_apply_right hv₂ hlen]
      have hd1 : dist (U p) (U z) = ‖p - z‖ := by
        rw [hU_on1 hp1, hU_on1 hz1]
        have h1 := initChart_val_of_mem_carrier P c₁ hp1
        have h2 := initChart_val_of_mem_carrier P c₁ hz1
        exact dist_initChart_eq_norm P c₁ (h1.1 ▸ h1.2) (h2.1 ▸ h2.2)
      have hd2 : dist (U z) (U (φ wq)) = ‖z - φ wq‖ := by
        rw [← hφwz, hU_on2 wz hwz_car, hU_on2 wq hwq]
        have h1 := initChart_val_of_mem_carrier P c₂ hwz_car
        have h2 := initChart_val_of_mem_carrier P c₂ hwq
        rw [dist_initChart_eq_norm P c₂ (h1.1 ▸ h1.2) (h2.1 ▸ h2.2), ← hφ_norm wz wq]
      have hcol : ‖p - z‖ + ‖z - φ wq‖ = ‖p - φ wq‖ := by
        have h1 : p - z = θ • (p - φ wq) := by dsimp [z]; module
        have h2 : z - φ wq = (1 - θ) • (p - φ wq) := by dsimp [z]; module
        rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hθ0, abs_of_nonneg (sub_nonneg.mpr hθ1)]; ring
      exact (dist_triangle _ _ _).trans_eq (by rw [hd1, hd2, hcol])
  have hU_le : ∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, dist (U x) (U y) ≤ ‖x - y‖ := by
    intro x hx y hy
    rcases hmem_car x hx with hx1 | ⟨wx, hwx, rfl⟩ <;>
    rcases hmem_car y hy with hy1 | ⟨wy, hwy, rfl⟩
    · rw [hU_on1 hx1, hU_on1 hy1]
      have h1 := initChart_val_of_mem_carrier P c₁ hx1
      have h2 := initChart_val_of_mem_carrier P c₁ hy1
      exact (dist_initChart_eq_norm P c₁ (h1.1 ▸ h1.2) (h2.1 ▸ h2.2)).le
    · exact hcross_le hx hx1 hy hwy
    · rw [dist_comm, norm_sub_rev]; exact hcross_le hy hy1 hx hwx
    · rw [hU_on2 wx hwx, hU_on2 wy hwy, hφ_norm]
      have h1 := initChart_val_of_mem_carrier P c₂ hwx
      have h2 := initChart_val_of_mem_carrier P c₂ hwy
      exact (dist_initChart_eq_norm P c₂ (h1.1 ▸ h1.2) (h2.1 ▸ h2.2)).le
  have hcross_ge : ∀ {p : Euc 2}, p ∈ Metric.ball x₀ r → p ∈ σ₁.carrier →
      ∀ {wq : Euc 2}, φ wq ∈ Metric.ball x₀ r → wq ∈ σ₂.carrier →
      ‖p - φ wq‖ ≤ dist (U p) (U (φ wq)) := by
    intro p hp hp1 wq hq hwq
    by_cases hF12 : F₁ = F₂
    · have hF12' : c₁.1.1 = c₂.1.1 := hF12
      have hφ_id : ∀ w, φ w = w := fun w ↦ by
        have ha₂ : σ₂.vertex (prev3 k₂) = a := by rw [initSimplex_vertex_eq, ← hF12', hsp.2.2]; rfl
        have hb₂ : σ₂.vertex (next3 k₂) = b := by rw [initSimplex_vertex_eq, ← hF12', hsp.2.1]; rfl
        dsimp only [φ, sideUnfoldIso]; rw [ha₂, hb₂]; exact segIso_self hab w
      have hv1 := initChart_val_of_mem_carrier P c₁ hp1
      have hv2 := initChart_val_of_mem_carrier P c₂ hwq
      rw [hU_on1 hp1, hU_on2 wq hwq, hφ_id wq,
        facet_segment_boundaryDist_eq_norm P (by decide) F₁ hv1.2 (hF12 ▸ hv2.2),
        hv1.1, hv2.1, ← hF12', norm_omodelToFacet_sub]
    · have : TauCeti.IsGeodesicSpace (BoundaryPoint P) :=
        BoundaryPoint.isGeodesicSpace P (by decide)
      obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment (U p) (U (φ wq))
      have hγ_W : ∀ τ ∈ Set.Icc (0 : ℝ) 1, γ τ ∈ W := fun τ hτ ↦ by
        refine hballW (Metric.mem_ball.mpr ?_)
        have h1 : dist (γ τ) (U p) ≤ dist (U p) (U (φ wq)) := by
          rw [dist_comm, hγ.dist_source_apply hτ]
          exact mul_le_of_le_one_left dist_nonneg hτ.2
        have h2 : dist (U p) (U (φ wq)) ≤ dist (U p) (U x₀) + dist (U x₀) (U (φ wq)) :=
          dist_triangle _ _ _
        have h3 : dist (U p) (U x₀) < r :=
          (hU_le p hp x₀ (Metric.mem_ball_self hr)).trans_lt (Metric.mem_ball.mp hp)
        have h4 : dist (U x₀) (U (φ wq)) < r :=
          (hU_le x₀ (Metric.mem_ball_self hr) (φ wq) hq).trans_lt
            (by rw [norm_sub_rev]; exact Metric.mem_ball.mp hq)
        have h5 : dist (γ τ) (U x₀) ≤ dist (γ τ) (U p) + dist (U p) (U x₀) :=
          dist_triangle _ _ _
        linarith [min_le_right r₁ (rW / 3)]
      have hγ_cov : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          (γ τ).val ∈ F₁.carrier ∨ (γ τ).val ∈ F₂.carrier := by
        intro τ hτ
        obtain ⟨H, hH, hγH⟩ :=
          Set.mem_iUnion₂.mp (biUnion_facetSet_eq_univ P ▸ Set.mem_univ (γ τ))
        by_cases h1 : H = F₁
        · exact Or.inl (h1 ▸ hγH)
        · by_cases h2 : H = F₂
          · exact Or.inr (h2 ▸ hγH)
          · exact (hγ_W τ hτ (Set.mem_iUnion₂.mpr ⟨H,
              Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hH⟩⟩, hγH⟩)).elim
      have hγ_cont : ContinuousOn (fun τ ↦ (γ τ).val) (Set.Icc 0 1) :=
        (BoundaryPoint.lipschitzWith_one_val P).continuous.continuousOn.comp
          hγ.lipschitzOnWith.continuousOn (Set.mapsTo_univ _ _)
      have hex_hit : ∃ τ ∈ Set.Icc (0 : ℝ) 1,
          (γ τ).val ∈ F₁.carrier ∧ (γ τ).val ∈ F₂.carrier := by
        by_contra hno; push Not at hno
        let A := (fun τ ↦ (γ τ).val) ⁻¹' F₁.carrier
        let B := (fun τ ↦ (γ τ).val) ⁻¹' F₂.carrier
        have hA_cl : IsClosed (Set.Icc (0 : ℝ) 1 ∩ A) :=
          hγ_cont.preimage_isClosed_of_isClosed isClosed_Icc F₁.isClosed
        have hB_cl : IsClosed (Set.Icc (0 : ℝ) 1 ∩ B) :=
          hγ_cont.preimage_isClosed_of_isClosed isClosed_Icc F₂.isClosed
        have hdisj : Set.Icc (0 : ℝ) 1 ∩
            ((Set.Icc (0 : ℝ) 1 ∩ A) ∩ (Set.Icc (0 : ℝ) 1 ∩ B)) = ∅ := by
          ext τ
          refine ⟨fun ⟨hτ, ⟨_, h1⟩, ⟨_, h2⟩⟩ ↦ hno τ hτ h1 h2, fun h ↦ h.elim⟩
        have hsub : Set.Icc (0 : ℝ) 1 ⊆
            (Set.Icc (0 : ℝ) 1 ∩ A) ∪ (Set.Icc (0 : ℝ) 1 ∩ B) := by
          intro τ hτ; rcases hγ_cov τ hτ with h1 | h2
          · exact Or.inl ⟨hτ, h1⟩
          · exact Or.inr ⟨hτ, h2⟩
        have h0A : (0 : ℝ) ∈ A := by
          change (γ 0).val ∈ F₁.carrier
          rw [hγ.source, hU_on1 hp1]
          exact (initChart_val_of_mem_carrier P c₁ hp1).2
        have h1B : (1 : ℝ) ∈ B := by
          change (γ 1).val ∈ F₂.carrier
          rw [hγ.target, hU_on2 wq hwq]
          exact (initChart_val_of_mem_carrier P c₂ hwq).2
        have hconn := isPreconnected_iff_subset_of_disjoint_closed.mp
          (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)) _ _ hA_cl hB_cl hsub hdisj
        rcases hconn with hsubA | hsubB
        · exact hno 1 (Set.right_mem_Icc.mpr zero_le_one)
            (hsubA (Set.right_mem_Icc.mpr zero_le_one)).2 h1B
        · exact hno 0 (Set.left_mem_Icc.mpr zero_le_one)
            h0A (hsubB (Set.left_mem_Icc.mpr zero_le_one)).2
      obtain ⟨τ, hτ, hγ1, hγ2⟩ := hex_hit
      have hz_seg : (γ τ).val ∈ segment ℝ u.1 v.1 := by
        have hu1 : u.1 ∈ F₁.carrier :=
          (pullingCell_basic P (by decide) c₁).1 (initPerm P c₁ (next3 k₁))
        have hv1 : v.1 ∈ F₁.carrier :=
          (pullingCell_basic P (by decide) c₁).1 (initPerm P c₁ (prev3 k₁))
        have hu2 : u.1 ∈ F₂.carrier :=
          hsp.2.2 ▸ (pullingCell_basic P (by decide) c₂).1 (initPerm P c₂ (prev3 k₂))
        have hv2 : v.1 ∈ F₂.carrier :=
          hsp.2.1 ▸ (pullingCell_basic P (by decide) c₂).1 (initPerm P c₂ (next3 k₂))
        exact (distinct_facets_inter_eq_segment P hF12 huv hu1 hv1 hu2 hv2) ▸ ⟨hγ1, hγ2⟩
      obtain ⟨αz, βz, hαz, hβz, hsz, hzeq⟩ := hz_seg
      set z : Euc 2 := αz • a + βz • b
      set wz : Euc 2 := αz • σ₂.vertex (prev3 k₂) + βz • σ₂.vertex (next3 k₂)
      have hφwz : φ wz = z := by
        have h1' : αz = 1 - βz := by linarith
        dsimp only [φ, sideUnfoldIso, wz, z]; rw [h1']
        rw [segIso_affine, segIso_apply_left, segIso_apply_right hv₂ hlen]
      have hmod1 : omodelToFacet P F₁ z = (γ τ).val := by
        have h1' : αz = 1 - βz := by linarith
        rw [← hzeq, h1']; dsimp only [z, omodelToFacet]; rw [h1']
        rw [orientEuc2_add, orientEuc2_smul, orientEuc2_smul]
        have hlin : modelToFacet P (by decide) F₁
            ((1 - βz) • orientEuc2 (facetSign P F₁) a + βz • orientEuc2 (facetSign P F₁) b) =
            (1 - βz) • omodelToFacet P F₁ a + βz • omodelToFacet P F₁ b := by
          dsimp only [omodelToFacet, modelToFacet]
          rw [map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower,
            Submodule.coe_smul_of_tower]; module
        rw [hlin, omodelToFacet_initSimplex_vertex, omodelToFacet_initSimplex_vertex]
      have hmod2 : omodelToFacet P F₂ wz = (γ τ).val := by
        have h1' : αz = 1 - βz := by linarith
        rw [← hzeq, h1']; dsimp only [wz, omodelToFacet]; rw [h1']
        rw [orientEuc2_add, orientEuc2_smul, orientEuc2_smul]
        have hlin : modelToFacet P (by decide) F₂
            ((1 - βz) • orientEuc2 (facetSign P F₂) (σ₂.vertex (prev3 k₂)) +
             βz • orientEuc2 (facetSign P F₂) (σ₂.vertex (next3 k₂))) =
            (1 - βz) • omodelToFacet P F₂ (σ₂.vertex (prev3 k₂)) +
            βz • omodelToFacet P F₂ (σ₂.vertex (next3 k₂)) := by
          dsimp only [omodelToFacet, modelToFacet]
          rw [map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower,
            Submodule.coe_smul_of_tower]; module
        rw [hlin, omodelToFacet_initSimplex_vertex, omodelToFacet_initSimplex_vertex,
          hsp.2.1, hsp.2.2]
      have hd_split : dist (U p) (U (φ wq)) = dist (U p) (γ τ) + dist (γ τ) (U (φ wq)) := by
        rw [hγ.dist_source_apply hτ, hγ.dist_apply_target hτ]; ring
      have hv1 := initChart_val_of_mem_carrier P c₁ hp1
      have hv2 := initChart_val_of_mem_carrier P c₂ hwq
      have hd1 : dist (U p) (γ τ) = ‖p - z‖ := by
        rw [hU_on1 hp1,
          facet_segment_boundaryDist_eq_norm P (by decide) F₁ hv1.2 hγ1, hv1.1, ← hmod1,
          norm_omodelToFacet_sub]
      have hd2 : dist (γ τ) (U (φ wq)) = ‖z - φ wq‖ := by
        rw [hU_on2 wq hwq, facet_segment_boundaryDist_eq_norm P (by decide) F₂ hγ2 hv2.2,
          hv2.1, ← hmod2, norm_omodelToFacet_sub, ← hφ_norm wz wq, hφwz]
      rw [hd_split, hd1, hd2]
      exact norm_sub_le_norm_sub_add_norm_sub p z (φ wq)
  refine ⟨r, hr, hball_sub, fun x hx y hy ↦ ?_, fun p hp ↦ ?_⟩
  · rw [dist_eq_norm]
    refine le_antisymm (hU_le x hx y hy) ?_
    rcases hmem_car x hx with hx1 | ⟨wx, hwx, rfl⟩ <;>
    rcases hmem_car y hy with hy1 | ⟨wy, hwy, rfl⟩
    · rw [hU_on1 hx1, hU_on1 hy1]
      have h1 := initChart_val_of_mem_carrier P c₁ hx1
      have h2 := initChart_val_of_mem_carrier P c₁ hy1
      exact (dist_initChart_eq_norm P c₁ (h1.1 ▸ h1.2) (h2.1 ▸ h2.2)).ge
    · exact hcross_ge hx hx1 hy hwy
    · rw [dist_comm, norm_sub_rev]; exact hcross_ge hy hy1 hx hwx
    · rw [hU_on2 wx hwx, hU_on2 wy hwy, hφ_norm]
      have h1 := initChart_val_of_mem_carrier P c₂ hwx
      have h2 := initChart_val_of_mem_carrier P c₂ hwy
      exact (dist_initChart_eq_norm P c₂ (h1.1 ▸ h1.2) (h2.1 ▸ h2.2)).ge
  · have hp_W : p ∈ W :=
      hballW (Metric.ball_subset_ball (by linarith [min_le_right r₁ (rW / 3)]) hp)
    have hp_F12 : p.val ∈ F₁.carrier ∨ p.val ∈ F₂.carrier := by
      obtain ⟨H, hH, hpH⟩ := Set.mem_iUnion₂.mp (biUnion_facetSet_eq_univ P ▸ Set.mem_univ p)
      by_cases h1 : H = F₁
      · exact Or.inl (h1 ▸ hpH)
      · by_cases h2 : H = F₂
        · exact Or.inr (h2 ▸ hpH)
        · exact (hp_W (Set.mem_iUnion₂.mpr ⟨H,
            Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hH⟩⟩, hpH⟩)).elim
    rcases hp_F12 with hp1 | hp2
    · let y : Euc 2 := ofacetToModel P F₁ p.val
      have hmod : omodelToFacet P F₁ y = p.val :=
        omodelToFacet_ofacetToModel P F₁ (subset_affineSpan ℝ F₁.carrier hp1)
      have hchart : initChart P c₁ y = p :=
        BoundaryPoint.val_injective
          ((initChart_val_of_omodel_mem_facet P c₁ (hmod.symm ▸ hp1)).1.trans hmod)
      have hy_ball : y ∈ Metric.ball x₀ r := by
        rw [Metric.mem_ball, dist_eq_norm,
          ← dist_initChart_eq_norm P c₁ (hmod.symm ▸ hp1)
            ((initChart_val_of_mem_carrier P c₁ hx₀_car).1 ▸
              (initChart_val_of_mem_carrier P c₁ hx₀_car).2),
          hchart, ← hUx₀]
        exact Metric.mem_ball.mp hp
      rcases hball_sub hy_ball with (hy1 | ⟨w, hw, hyeq⟩) | hseg
      · exact ⟨y, hy_ball,
          (hU_on1 (σ₁.openCarrier_subset_carrier hy1)).trans hchart⟩
      · by_cases hF12 : F₁ = F₂
        · have hF12' : c₁.1.1 = c₂.1.1 := hF12
          have hφ_id : ∀ z, φ z = z := fun z ↦ by
            have ha₂ : σ₂.vertex (prev3 k₂) = a := by
              rw [initSimplex_vertex_eq, ← hF12', hsp.2.2]; rfl
            have hb₂ : σ₂.vertex (next3 k₂) = b := by
              rw [initSimplex_vertex_eq, ← hF12', hsp.2.1]; rfl
            dsimp only [φ, sideUnfoldIso]; rw [ha₂, hb₂]; exact segIso_self hab z
          have hw_eq : w = y := (hφ_id w).symm.trans hyeq
          refine ⟨y, hy_ball, ?_⟩
          rw [← hyeq, hU_on2 w (σ₂.openCarrier_subset_carrier hw)]
          apply BoundaryPoint.val_injective
          rw [(initChart_val_of_mem_carrier P c₂ (σ₂.openCarrier_subset_carrier hw)).1,
            ← hF12', hw_eq, hmod]
        · exfalso
          have hw_det : det2 (b - a) (y - a) < 0 := by
            rw [← hyeq, hdet_pos2]
            nlinarith [(mem_openCarrier_iff_baryCoord_pos σ₂ w).mp hw k₂,
              initPosOrient_side P c₂ k₂]
          have hu2 : u.1 ∈ F₂.carrier :=
            hsp.2.2 ▸ (pullingCell_basic P (by decide) c₂).1 (initPerm P c₂ (prev3 k₂))
          have hv2' : v.1 ∈ F₂.carrier :=
            hsp.2.1 ▸ (pullingCell_basic P (by decide) c₂).1 (initPerm P c₂ (next3 k₂))
          have hp2' := facetOutNormal_props P F₂
          have hp2_le : ⟪facetOutNormal P F₂, p.val - u.1⟫ ≤ 0 := by
            rw [show p.val - u.1 = (p.val - boundaryCenter P) - (u.1 - boundaryCenter P) by abel,
              inner_sub_right, hp2'.2.2.1 u.1 hu2]
            linarith [hp2'.2.2.2 p.val (F₁.subset_carrier hp1)]
          have hvu2 : ⟪facetOutNormal P F₂, v.1 - u.1⟫ = 0 := by
            rw [show v.1 - u.1 = (v.1 - boundaryCenter P) - (u.1 - boundaryCenter P) by abel,
              inner_sub_right, hp2'.2.2.1 v.1 hv2', hp2'.2.2.1 u.1 hu2, sub_self]
          have hw1_not2 : (initVertex P c₁ k₁).1 ∉ F₂.carrier := fun hw2 ↦
            initCell_not_subset_other_facet P c₁ F₂ (Ne.symm hF12) (fun i ↦ by
              rcases fin3_trichotomy k₁ i with rfl | rfl | rfl
              · exact hw2
              · exact hu2
              · exact hv2')
          have hw1_lt : ⟪facetOutNormal P F₂, (initVertex P c₁ k₁).1 - u.1⟫ < 0 := by
            have hlt := lt_of_le_of_ne (hp2'.2.2.2 _ (initVertex P c₁ k₁).2.1)
              fun heq ↦
                hw1_not2 ((mem_facet_iff_outNormal_eq P F₂ (initVertex P c₁ k₁).2.1).mpr heq)
            rw [show (initVertex P c₁ k₁).1 - u.1 =
                ((initVertex P c₁ k₁).1 - boundaryCenter P) - (u.1 - boundaryCenter P) by abel,
              inner_sub_right, hp2'.2.2.1 u.1 hu2]
            linarith
          have hbk : baryCoord σ₁ k₁ y < 0 := by
            rw [hdet_pos1] at hw_det; nlinarith [initPosOrient_side P c₁ k₁]
          have h3d : p.val - u.1 = baryCoord σ₁ (prev3 k₁) y • (v.1 - u.1) +
              baryCoord σ₁ k₁ y • ((initVertex P c₁ k₁).1 - u.1) := by
            have hsub2 := sub_vertex_next3_eq σ₁ k₁ y
            have hlin : ∀ p₁ p₂ : Euc 2, omodelToFacet P F₁ p₁ - omodelToFacet P F₁ p₂ =
                ((facetCoordIso P (by decide) F₁).symm
                  (orientEuc2 (facetSign P F₁) (p₁ - p₂)) : Euc 3) := fun p₁ p₂ ↦ by
              dsimp only [omodelToFacet, modelToFacet]
              rw [add_sub_add_right_eq_sub, ← Submodule.coe_sub, ← map_sub, ← orientEuc2_sub]
            rw [← hmod, ← omodelToFacet_initSimplex_vertex P c₁ (next3 k₁),
              ← omodelToFacet_initSimplex_vertex P c₁ (prev3 k₁),
              ← omodelToFacet_initSimplex_vertex P c₁ k₁, hlin, hlin, hlin,
              ← Submodule.coe_smul_of_tower, ← Submodule.coe_smul_of_tower, ← Submodule.coe_add,
              ← map_smul, ← map_smul, ← map_add, ← orientEuc2_smul, ← orientEuc2_smul,
              ← orientEuc2_add, hsub2]
          have hdot := congrArg (fun q : Euc 3 ↦ ⟪facetOutNormal P F₂, q⟫) h3d
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hvu2, mul_zero,
            zero_add] at hdot
          nlinarith [hp2_le, hw1_lt, hbk, hdot]
      · have hy1 : y ∈ σ₁.carrier := (openSegment_subset_segment ℝ a b hseg) |>
          σ₁.convex_carrier.segment_subset (σ₁.vertex_mem_carrier _) (σ₁.vertex_mem_carrier _)
        exact ⟨y, hy_ball, (hU_on1 hy1).trans hchart⟩
    · let w : Euc 2 := ofacetToModel P F₂ p.val
      have hmod : omodelToFacet P F₂ w = p.val :=
        omodelToFacet_ofacetToModel P F₂ (subset_affineSpan ℝ F₂.carrier hp2)
      have hchart : initChart P c₂ w = p :=
        BoundaryPoint.val_injective
          ((initChart_val_of_omodel_mem_facet P c₂ (hmod.symm ▸ hp2)).1.trans hmod)
      set w₀ : Euc 2 := (1 - t₀) • σ₂.vertex (prev3 k₂) + t₀ • σ₂.vertex (next3 k₂)
      have hw₀_car : w₀ ∈ σ₂.carrier :=
        σ₂.convex_carrier (σ₂.vertex_mem_carrier _) (σ₂.vertex_mem_carrier _)
          (sub_nonneg.mpr ht₀.2.le) ht₀.1.le (sub_add_cancel 1 t₀)
      have hφw₀ : φ w₀ = x₀ := by
        dsimp only [φ, sideUnfoldIso, w₀, x₀]
        rw [segIso_affine, segIso_apply_left, segIso_apply_right hv₂ hlen]
      have hchart_w₀ : initChart P c₂ w₀ = U x₀ := by rw [← hφw₀, hU_on2 w₀ hw₀_car]
      have hφw_ball : φ w ∈ Metric.ball x₀ r := by
        rw [Metric.mem_ball, dist_eq_norm, ← hφw₀, hφ_norm,
          ← dist_initChart_eq_norm P c₂ (hmod.symm ▸ hp2)
            ((initChart_val_of_mem_carrier P c₂ hw₀_car).1 ▸
              (initChart_val_of_mem_carrier P c₂ hw₀_car).2),
          hchart, hchart_w₀]
        exact Metric.mem_ball.mp hp
      rcases hball_sub hφw_ball with (h1 | ⟨w', hw', hweq⟩) | hseg
      · by_cases hF12 : F₁ = F₂
        · have hF12' : c₁.1.1 = c₂.1.1 := hF12
          have hφ_id : ∀ z, φ z = z := fun z ↦ by
            have ha₂ : σ₂.vertex (prev3 k₂) = a := by
              rw [initSimplex_vertex_eq, ← hF12', hsp.2.2]; rfl
            have hb₂ : σ₂.vertex (next3 k₂) = b := by
              rw [initSimplex_vertex_eq, ← hF12', hsp.2.1]; rfl
            dsimp only [φ, sideUnfoldIso]; rw [ha₂, hb₂]; exact segIso_self hab z
          refine ⟨φ w, hφw_ball, ?_⟩
          rw [hU_on1 (σ₁.openCarrier_subset_carrier h1), hφ_id w]
          apply BoundaryPoint.val_injective
          rw [(initChart_val_of_mem_carrier P c₁
            (σ₁.openCarrier_subset_carrier (hφ_id w ▸ h1))).1, hF12', hmod]
        · exfalso
          have hw_det : 0 < det2 (b - a) (φ w - a) := by
            rw [hdet_pos1]
            exact mul_pos ((mem_openCarrier_iff_baryCoord_pos σ₁ (φ w)).mp h1 k₁)
              (initPosOrient_side P c₁ k₁)
          have hbk2 : baryCoord σ₂ k₂ w < 0 := by
            rw [hdet_pos2] at hw_det; nlinarith [initPosOrient_side P c₂ k₂]
          have hu1 : u.1 ∈ F₁.carrier :=
            (pullingCell_basic P (by decide) c₁).1 (initPerm P c₁ (next3 k₁))
          have hv1' : v.1 ∈ F₁.carrier :=
            (pullingCell_basic P (by decide) c₁).1 (initPerm P c₁ (prev3 k₁))
          have hp1' := facetOutNormal_props P F₁
          have hp1_le : ⟪facetOutNormal P F₁, p.val - u.1⟫ ≤ 0 := by
            rw [show p.val - u.1 = (p.val - boundaryCenter P) - (u.1 - boundaryCenter P) by abel,
              inner_sub_right, hp1'.2.2.1 u.1 hu1]
            linarith [hp1'.2.2.2 p.val (F₂.subset_carrier hp2)]
          have hvu1 : ⟪facetOutNormal P F₁, v.1 - u.1⟫ = 0 := by
            rw [show v.1 - u.1 = (v.1 - boundaryCenter P) - (u.1 - boundaryCenter P) by abel,
              inner_sub_right, hp1'.2.2.1 v.1 hv1', hp1'.2.2.1 u.1 hu1, sub_self]
          have hw2_not1 : (initVertex P c₂ k₂).1 ∉ F₁.carrier := fun hw1 ↦
            initCell_not_subset_other_facet P c₂ F₁ hF12 (fun i ↦ by
              rcases fin3_trichotomy k₂ i with rfl | rfl | rfl
              · exact hw1
              · exact hsp.2.1 ▸ hv1'
              · exact hsp.2.2 ▸ hu1)
          have hw2_lt : ⟪facetOutNormal P F₁, (initVertex P c₂ k₂).1 - u.1⟫ < 0 := by
            have hlt := lt_of_le_of_ne (hp1'.2.2.2 _ (initVertex P c₂ k₂).2.1)
              fun heq ↦
                hw2_not1 ((mem_facet_iff_outNormal_eq P F₁ (initVertex P c₂ k₂).2.1).mpr heq)
            rw [show (initVertex P c₂ k₂).1 - u.1 =
                ((initVertex P c₂ k₂).1 - boundaryCenter P) - (u.1 - boundaryCenter P) by abel,
              inner_sub_right, hp1'.2.2.1 u.1 hu1]
            linarith
          have h3d : p.val - u.1 = baryCoord σ₂ (next3 k₂) w • (v.1 - u.1) +
              baryCoord σ₂ k₂ w • ((initVertex P c₂ k₂).1 - u.1) := by
            have hsub2 := sub_vertex_prev3_eq σ₂ k₂ w
            have hlin : ∀ p₁ p₂ : Euc 2, omodelToFacet P F₂ p₁ - omodelToFacet P F₂ p₂ =
                ((facetCoordIso P (by decide) F₂).symm
                  (orientEuc2 (facetSign P F₂) (p₁ - p₂)) : Euc 3) := fun p₁ p₂ ↦ by
              dsimp only [omodelToFacet, modelToFacet]
              rw [add_sub_add_right_eq_sub, ← Submodule.coe_sub, ← map_sub, ← orientEuc2_sub]
            have hprev : omodelToFacet P F₂ (σ₂.vertex (prev3 k₂)) = u.1 := by
              rw [omodelToFacet_initSimplex_vertex, hsp.2.2]
            have hnext : omodelToFacet P F₂ (σ₂.vertex (next3 k₂)) = v.1 := by
              rw [omodelToFacet_initSimplex_vertex, hsp.2.1]
            rw [← hmod, ← hprev, ← hnext, ← omodelToFacet_initSimplex_vertex P c₂ k₂,
              hlin, hlin, hlin,
              ← Submodule.coe_smul_of_tower, ← Submodule.coe_smul_of_tower, ← Submodule.coe_add,
              ← map_smul, ← map_smul, ← map_add, ← orientEuc2_smul, ← orientEuc2_smul,
              ← orientEuc2_add, hsub2]
          have hdot := congrArg (fun q : Euc 3 ↦ ⟪facetOutNormal P F₁, q⟫) h3d
          rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hvu1, mul_zero,
            zero_add] at hdot
          nlinarith [hp1_le, hw2_lt, hbk2, hdot]
      · have hw'_eq : w' = w := by have := congrArg φ_inv hweq; rwa [hφ_inv, hφ_inv] at this
        rw [hw'_eq] at hw'
        exact ⟨φ w, hφw_ball, (hU_on2 w (σ₂.openCarrier_subset_carrier hw')).trans hchart⟩
      · obtain ⟨αz, βz, hαz, hβz, hsz, hzeq⟩ := openSegment_subset_segment ℝ a b hseg
        have hw_car : w ∈ σ₂.carrier := by
          have h1' : αz = 1 - βz := by linarith
          have hφ_seg : φ (αz • σ₂.vertex (prev3 k₂) + βz • σ₂.vertex (next3 k₂)) = φ w := by
            rw [← hzeq, h1']; dsimp only [φ, sideUnfoldIso]
            rw [segIso_affine, segIso_apply_left, segIso_apply_right hv₂ hlen]
          have hw_eq : w = αz • σ₂.vertex (prev3 k₂) + βz • σ₂.vertex (next3 k₂) := by
            have := congrArg φ_inv hφ_seg; rw [hφ_inv, hφ_inv] at this; exact this.symm
          rw [hw_eq]
          exact σ₂.convex_carrier (σ₂.vertex_mem_carrier _) (σ₂.vertex_mem_carrier _) hαz hβz hsz
        exact ⟨φ w, hφw_ball, (hU_on2 w hw_car).trans hchart⟩

/-- Unconditional outward-oriented initial pulling triangulation `initFlatTri3 P : FlatTri3 P`. -/
private def initFlatTri3 (P : ConvexPolytope 3) : FlatTri3 P where
  Cell := PullingCellType P
  instFintypeCell := inferInstance
  instDecidableEqCell := inferInstance
  cell_nonempty := pullingCellType_nonempty P (le_refl 3)
  simplex := initSimplex P
  pos_orient := initPosOrient P
  cellVertex := initVertex P
  vertex_surjective v := by
    obtain ⟨c, i, hci⟩ := (canonicalPullingTriangulation P (le_refl 3)).vertex_surjective v
    exact ⟨c, (initPerm P c).symm i, by
      dsimp only [initVertex]; rw [Equiv.apply_symm_apply]; exact hci⟩
  chart := initChart P
  lip1_chart c := by
    refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm]
    have h1 := initChart_val_of_mem_carrier P c hx₁
    have h2 := initChart_val_of_mem_carrier P c hx₂
    exact dist_initChart_eq_norm P c (h1.1 ▸ h1.2) (h2.1 ▸ h2.2) |>.le
  chart_vertex c i := by
    apply BoundaryPoint.val_injective
    have hv := (initChart_val_of_mem_carrier P c ((initSimplex P c).vertex_mem_carrier i)).1
    rw [hv, omodelToFacet_initSimplex_vertex]; rfl
  chart_preimage_vertex c x v hx hcx := by
    have hv_val : v.1 = ∑ i : Fin 3, baryCoord (initSimplex P c) i x • (initVertex P c i).1 := by
      have h1 := (initChart_val_of_mem_carrier P c hx).1
      rw [hcx] at h1
      change v.1 = omodelToFacet P c.1.1 x at h1
      rw [h1]
      dsimp only [omodelToFacet]
      rw [modelToFacet_eq_baryComb P (le_refl 3) c]
      symm
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans
        (Equiv.sum_comp (initPerm P c) (fun k ↦
          baryCoord (pullingCellSimplex P (le_refl 3) c) k (orientEuc2 (facetSign P c.1.1) x) •
            (pullingCellVertex P (by decide) c k).1))
      rw [initBaryCoord_eq]; rfl
    have hb_nn := (mem_carrier_iff_baryCoord_nonneg (initSimplex P c) x).mp hx
    have hb_sum := sum_baryCoord_eq_one (initSimplex P c) x
    have hpos_eq : ∀ i : Fin 3, 0 < baryCoord (initSimplex P c) i x → initVertex P c i = v := by
      intro i hi
      by_cases h1 : baryCoord (initSimplex P c) i x = 1
      · have h0 : ∀ j : Fin 3, j ≠ i → baryCoord (initSimplex P c) j x = 0 := fun j hj ↦ by
          have hs : baryCoord (initSimplex P c) i x + baryCoord (initSimplex P c) j x ≤ 1 := by
            rw [← hb_sum]
            have : ({i, j} : Finset (Fin 3)) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset_of_nonneg this (fun r _ _ ↦ hb_nn r)
            rwa [Finset.sum_pair hj.symm] at hle
          linarith [hb_nn j]
        have heq : v.1 = (initVertex P c i).1 := by
          rw [hv_val, Finset.sum_eq_single i (fun j _ hj ↦ by rw [h0 j hj, zero_smul])
            (fun h ↦ (h (Finset.mem_univ i)).elim), h1, one_smul]
        exact Subtype.ext heq.symm
      · have hlt1 : baryCoord (initSimplex P c) i x < 1 :=
          lt_of_le_of_ne (by
            have : baryCoord (initSimplex P c) i x ≤ ∑ j : Fin 3, baryCoord (initSimplex P c) j x :=
              Finset.single_le_sum (fun j _ ↦ hb_nn j) (Finset.mem_univ i)
            linarith) h1
        set w_i := baryCoord (initSimplex P c) i x
        set rest : Euc 3 := (1 - w_i)⁻¹ •
          ∑ j ∈ Finset.univ.erase i, baryCoord (initSimplex P c) j x • (initVertex P c j).1
        have hrest_sum : ∑ j ∈ Finset.univ.erase i, baryCoord (initSimplex P c) j x = 1 - w_i := by
          have := Finset.add_sum_erase Finset.univ (fun j ↦ baryCoord (initSimplex P c) j x)
            (Finset.mem_univ i)
          linarith
        have hrest_P : rest ∈ P.carrier := by
          have hcm := P.convex.centerMass_mem (t := Finset.univ.erase i)
            (w := fun j ↦ baryCoord (initSimplex P c) j x)
            (z := fun j ↦ (initVertex P c j).1) (fun j _ ↦ hb_nn j)
            (by rw [hrest_sum]; linarith) (fun j _ ↦ (initVertex P c j).2.1)
          simpa [Finset.centerMass, hrest_sum, rest] using hcm
        have hv_open : v.1 ∈ openSegment ℝ (initVertex P c i).1 rest := by
          refine ⟨w_i, 1 - w_i, hi, sub_pos.mpr hlt1, add_sub_cancel _ _, ?_⟩
          dsimp only [rest, w_i]
          rw [smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr hlt1.ne'), one_smul, hv_val,
            Finset.add_sum_erase Finset.univ
              (fun j ↦ baryCoord (initSimplex P c) j x • (initVertex P c j).1) (Finset.mem_univ i)]
        have heq := v.2.2 (initVertex P c i).2.1 hrest_P hv_open
        exact Subtype.ext heq
    have hex_pos : ∃ i : Fin 3, 0 < baryCoord (initSimplex P c) i x := by
      by_contra hno; push Not at hno
      have h0 : ∑ i : Fin 3, baryCoord (initSimplex P c) i x ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ hno i
      linarith
    obtain ⟨i, hi⟩ := hex_pos
    have h0_other : ∀ j : Fin 3, j ≠ i → baryCoord (initSimplex P c) j x = 0 := fun j hj ↦ by
      by_contra hne0
      have hj_pos : 0 < baryCoord (initSimplex P c) j x := lt_of_le_of_ne (hb_nn j) (Ne.symm hne0)
      exact hj (initVertex_injective P c ((hpos_eq j hj_pos).trans (hpos_eq i hi).symm))
    have hi_one : baryCoord (initSimplex P c) i x = 1 := by
      have h1 := hb_sum
      rw [Finset.sum_eq_single i (fun j _ hj ↦ h0_other j hj)
        (fun h ↦ (h (Finset.mem_univ i)).elim)] at h1
      exact h1
    refine ⟨i, ?_⟩
    rw [← sum_baryCoord_smul_vertex (initSimplex P c) x,
      Finset.sum_eq_single i (fun j _ hj ↦ by rw [h0_other j hj, zero_smul])
        (fun h ↦ (h (Finset.mem_univ i)).elim), hi_one, one_smul]
  injOn_openCell c x₁ hx₁ x₂ hx₂ hch := by
    have h1 := initChart_val_of_mem_carrier P c ((initSimplex P c).openCarrier_subset_carrier hx₁)
    have h2 := initChart_val_of_mem_carrier P c ((initSimplex P c).openCarrier_subset_carrier hx₂)
    have heq := dist_initChart_eq_norm P c (h1.1 ▸ h1.2) (h2.1 ▸ h2.2)
    rw [hch, dist_self] at heq
    exact sub_eq_zero.mp (norm_eq_zero.mp heq.symm)
  openCell_pairwiseDisjoint := by
    intro c₁ c₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hch⟩
    exact Set.disjoint_left.mp (pullingOpenCell_pairwiseDisjoint P (le_refl 3) hne)
      ⟨orientEuc2 (facetSign P c₁.1.1) x₁, (initSimplex_mem_openCarrier_iff P c₁ x₁).mp hx₁, rfl⟩
      ⟨orientEuc2 (facetSign P c₂.1.1) x₂, (initSimplex_mem_openCarrier_iff P c₂ x₂).mp hx₂, hch⟩
  closedCell_cover := by
    apply Set.eq_univ_of_forall fun p ↦ ?_
    have hp : p ∈ ⋃ c : PullingCellType P,
        pullingCellChart P (le_refl 3) c '' (pullingCellSimplex P (le_refl 3) c).carrier := by
      rw [pullingClosedCell_cover P (le_refl 3)]; exact Set.mem_univ p
    obtain ⟨c, y, hy, rfl⟩ := Set.mem_iUnion.mp hp
    refine Set.mem_iUnion.mpr ⟨c, orientEuc2 (facetSign P c.1.1) y, ?_, ?_⟩
    · rw [initSimplex_mem_carrier_iff, orientEuc2_involutive (facetSign_sq P c.1.1)]; exact hy
    · dsimp only [initChart]; rw [orientEuc2_involutive (facetSign_sq P c.1.1)]
  baryWeight_consistent hx₁ hx₂ hch v := initBaryWeight_consistent P hx₁ hx₂ hch v
  chart_localIsometry_open c x₀ hx₀ := by
    have hx₀' := (initSimplex_mem_openCarrier_iff P c x₀).mp hx₀
    obtain ⟨r, hr, hball, hiso, hsurj⟩ := pullingCellChart_localIsometry_open P (le_refl 3) c hx₀'
    refine ⟨r, hr, ?_, ?_, ?_⟩
    · intro x hx
      rw [initSimplex_mem_openCarrier_iff]
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm, ← orientEuc2_sub, norm_orientEuc2 (facetSign_sq P c.1.1)]
      exact Metric.mem_ball.mp hx
    · intro x hx y hy
      have hx' : orientEuc2 (facetSign P c.1.1) x ∈ Metric.ball
          (orientEuc2 (facetSign P c.1.1) x₀) r := by
        rw [Metric.mem_ball, dist_eq_norm, ← orientEuc2_sub, norm_orientEuc2 (facetSign_sq P c.1.1)]
        exact Metric.mem_ball.mp hx
      have hy' : orientEuc2 (facetSign P c.1.1) y ∈ Metric.ball
          (orientEuc2 (facetSign P c.1.1) x₀) r := by
        rw [Metric.mem_ball, dist_eq_norm, ← orientEuc2_sub, norm_orientEuc2 (facetSign_sq P c.1.1)]
        exact Metric.mem_ball.mp hy
      rw [initChart, initChart, hiso _ hx' _ hy', dist_eq_norm, dist_eq_norm, ← orientEuc2_sub,
        norm_orientEuc2 (facetSign_sq P c.1.1)]
    · intro p hp
      obtain ⟨y', hy'_ball, hpy'⟩ := hsurj hp
      refine ⟨orientEuc2 (facetSign P c.1.1) y', ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm,
          ← norm_orientEuc2 (facetSign_sq P c.1.1) (orientEuc2 (facetSign P c.1.1) y' - x₀),
          orientEuc2_sub, orientEuc2_involutive (facetSign_sq P c.1.1)]
        exact Metric.mem_ball.mp hy'_ball
      · dsimp only [initChart]; rw [orientEuc2_involutive (facetSign_sq P c.1.1)]; exact hpy'
  chart_radial_vertex c i := by
    refine ⟨1, zero_lt_one, fun x hx _ ↦ ?_⟩
    have h1 := initChart_val_of_mem_carrier P c hx
    have h2 := initChart_val_of_mem_carrier P c ((initSimplex P c).vertex_mem_carrier i)
    exact dist_initChart_eq_norm P c (h1.1 ▸ h1.2) (h2.1 ▸ h2.2)
  twin := initTwin P
  twin_involutive := initTwin_involutive P
  twin_ne_self s := (initTwin_spec P s).1
  twin_rev_endpoints s := ⟨(initTwin_spec P s).2.2.symm, (initTwin_spec P s).2.1.symm⟩
  twin_side_length s := by
    have hs := initTwin_spec P s
    have hlen : ∀ (c : PullingCellType P) (k : Fin 3),
        ‖(initSimplex P c).vertex (prev3 k) - (initSimplex P c).vertex (next3 k)‖ =
        ‖(initVertex P c (prev3 k)).1 - (initVertex P c (next3 k)).1‖ := fun c k ↦ by
      rw [← norm_omodelToFacet_sub P c.1.1, omodelToFacet_initSimplex_vertex,
        omodelToFacet_initSimplex_vertex]
    rw [hlen, hlen, hs.2.1, hs.2.2, norm_sub_rev]
  twin_side_glue s t ht := by
    have hs := initTwin_spec P s
    set c₁ := s.1; set k₁ := s.2
    set c₂ := (initTwin P s).1; set k₂ := (initTwin P s).2
    set x₁ :=
        (1 - t) • (initSimplex P c₁).vertex (next3 k₁) + t • (initSimplex P c₁).vertex (prev3 k₁)
    set x₂ :=
        (1 - t) • (initSimplex P c₂).vertex (prev3 k₂) + t • (initSimplex P c₂).vertex (next3 k₂)
    have hx₁ : x₁ ∈ (initSimplex P c₁).carrier :=
      (initSimplex P c₁).convex_carrier ((initSimplex P c₁).vertex_mem_carrier _)
        ((initSimplex P c₁).vertex_mem_carrier _) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hx₂ : x₂ ∈ (initSimplex P c₂).carrier :=
      (initSimplex P c₂).convex_carrier ((initSimplex P c₂).vertex_mem_carrier _)
        ((initSimplex P c₂).vertex_mem_carrier _) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have haff : ∀ (c : PullingCellType P) (i j : Fin 3),
        omodelToFacet P c.1.1
          ((1 - t) • (initSimplex P c).vertex i + t • (initSimplex P c).vertex j) =
          (1 - t) • (initVertex P c i).1 + t • (initVertex P c j).1 := fun c i j ↦ by
      have h1 : omodelToFacet P c.1.1
          ((1 - t) • (initSimplex P c).vertex i + t • (initSimplex P c).vertex j) =
          (1 - t) • omodelToFacet P c.1.1 ((initSimplex P c).vertex i) +
          t • omodelToFacet P c.1.1 ((initSimplex P c).vertex j) := by
        dsimp only [omodelToFacet]
        rw [orientEuc2_add, orientEuc2_smul, orientEuc2_smul]
        dsimp only [modelToFacet]
        rw [map_add, map_smul, map_smul, Submodule.coe_add, Submodule.coe_smul_of_tower,
          Submodule.coe_smul_of_tower]
        module
      rw [h1, omodelToFacet_initSimplex_vertex, omodelToFacet_initSimplex_vertex]
    apply BoundaryPoint.val_injective
    rw [(initChart_val_of_mem_carrier P c₁ hx₁).1, (initChart_val_of_mem_carrier P c₂ hx₂).1,
      haff c₁ (next3 k₁) (prev3 k₁), haff c₂ (prev3 k₂) (next3 k₂), hs.2.1, hs.2.2]
  chart_localIsometry_side := initChart_localIsometry_side P

end InitFlatTri3

/-! ### 3. Intrinsic Lawson Edge Flips on `FlatTri3 P` -/

section LawsonFlip

variable {P : ConvexPolytope 3}

/-- Exact `det2` formula for the `k`-th barycentric coordinate across side `k` of a 2D simplex. -/
-- tier: T1
private theorem det2_side_eq_baryCoord_mul (σ : EuclideanSimplex 3) (k : Fin 3) (x : Euc 2) :
    det2 (σ.vertex (prev3 k) - σ.vertex (next3 k)) (x - σ.vertex (next3 k)) =
      baryCoord σ k x *
        det2 (σ.vertex (prev3 k) - σ.vertex (next3 k)) (σ.vertex k - σ.vertex (next3 k)) := by
  rw [sub_vertex_next3_eq σ k x]
  simp [det2]; ring

/-- Any orientation-preserving isometry of `Euc 2` is uniquely determined by its values on two
distinct points (`f x = segIso p q (f p) (f q) x`). -/
private theorem eq_segIso_of_isometry_det2 {f : Euc 2 → Euc 2}
    (hiso : ∀ x y, ‖f x - f y‖ = ‖x - y‖)
    (hdet : ∀ a b c, det2 (f b - f a) (f c - f a) = det2 (b - a) (c - a))
    {p q : Euc 2} (hpq : p ≠ q) (x : Euc 2) :
    f x = segIso p q (f p) (f q) x := by
  have hlen : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq.symm)
  have hlen' : ‖f q - f p‖ = ‖q - p‖ := hiso q p
  have hdot : ⟪f x - f p, f q - f p⟫ = ⟪x - p, q - p⟫ := by
    have h1 := norm_sub_sq_real (f x - f p) (f q - f p)
    have h2 := norm_sub_sq_real (x - p) (q - p)
    have hsub1 : (f x - f p) - (f q - f p) = f x - f q := by abel
    have hsub2 : (x - p) - (q - p) = x - q := by abel
    rw [hsub1, hiso x q, hiso x p, hiso q p] at h1
    rw [hsub2] at h2
    linarith
  have hdet_x : det2 (f q - f p) (f x - f p) = det2 (q - p) (x - p) := hdet p q x
  set e₁ : Euc 2 := ‖q - p‖⁻¹ • (q - p)
  set e₁' : Euc 2 := ‖f q - f p‖⁻¹ • (f q - f p)
  have he₁'_norm : ‖e₁'‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, hlen', inv_mul_cancel₀ hlen.ne']
  have hc1 : ⟪f x - f p, e₁'⟫ = ⟪x - p, e₁⟫ := by
    dsimp only [e₁, e₁']; rw [real_inner_smul_right, real_inner_smul_right, hlen', hdot]
  have hc2 : ⟪f x - f p, rot90 e₁'⟫ = ⟪x - p, rot90 e₁⟫ := by
    have hrot_det : ∀ u v : Euc 2, ⟪v, rot90 u⟫ = det2 u v := fun u v ↦ by
      rw [inner_euc2]; simp [rot90, det2]; ring
    rw [hrot_det, hrot_det]
    dsimp only [e₁, e₁']
    have hsm : ∀ (a : ℝ) (u v : Euc 2), det2 (a • u) v = a * det2 u v := fun a u v ↦ by
      simp [det2]; ring
    rw [hsm, hsm, hlen', hdet_x]
  dsimp only [segIso]
  rw [← hc1, ← hc2, add_assoc, ← euc2_decomp_onb he₁'_norm (f x - f p), add_sub_cancel]

/-- Every non-Delaunay edge `α + β > π` in a `FlatTri3 P` separates two **distinct** cells. -/
private theorem FlatTri3.flip_cells_ne (T : FlatTri3 P) (s : T.Cell × Fin 3)
    (hnd : Real.pi < T.oppAngle s + T.oppAngle (T.twin s)) :
    s.1 ≠ (T.twin s).1 := by
  intro heq
  rcases s with ⟨c, k₁⟩
  rcases htw : T.twin (c, k₁) with ⟨c₂, k₂⟩
  rw [htw] at heq
  dsimp only at heq
  subst c₂
  have hk_ne : k₁ ≠ k₂ := fun h ↦ T.twin_ne_self (c, k₁) (by rw [htw, h])
  set σ := T.simplex c
  have hsum_pi : T.oppAngle (c, 0) + T.oppAngle (c, 1) + T.oppAngle (c, 2) = Real.pi := by
    have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (σ.vertex 0)
      (σ.vertex_injective.ne (by decide : (1 : Fin 3) ≠ 2))
    have h0 : T.oppAngle (c, 0) =
        InnerProductGeometry.angle (σ.vertex 1 - σ.vertex 0) (σ.vertex 2 - σ.vertex 0) := rfl
    have h1 : T.oppAngle (c, 1) =
        InnerProductGeometry.angle (σ.vertex 2 - σ.vertex 1) (σ.vertex 0 - σ.vertex 1) := rfl
    have h2 : T.oppAngle (c, 2) =
        InnerProductGeometry.angle (σ.vertex 0 - σ.vertex 2) (σ.vertex 1 - σ.vertex 2) := rfl
    have h0' : EuclideanGeometry.angle (σ.vertex 1) (σ.vertex 0) (σ.vertex 2) =
        T.oppAngle (c, 0) := by
      rw [h0, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
    have h1' : EuclideanGeometry.angle (σ.vertex 2) (σ.vertex 1) (σ.vertex 0) =
        T.oppAngle (c, 1) := by
      rw [h1, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
    have h2' : EuclideanGeometry.angle (σ.vertex 0) (σ.vertex 2) (σ.vertex 1) =
        T.oppAngle (c, 2) := by
      rw [h2, EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
    linarith
  have hnn : ∀ k : Fin 3, 0 ≤ T.oppAngle (c, k) := fun k ↦ InnerProductGeometry.angle_nonneg _ _
  rw [htw] at hnd
  fin_cases k₁ <;> fin_cases k₂ <;> simp_all <;> linarith [hnn 0, hnn 1, hnn 2]

/-- Side bijection `ρ : Equiv.Perm (T.Cell × Fin 3)` mapping old sides of `T` to new sides of
`T.flip s hnd`, fixing all sides outside `{c₁, c₂}` and preserving outer-edge geometry. -/
private def flipSidePerm (T : FlatTri3 P) (s : T.Cell × Fin 3) (hne : s.1 ≠ (T.twin s).1) :
    Equiv.Perm (T.Cell × Fin 3) :=
  let c₁ := s.1
  let k₁ := s.2
  let c₂ := (T.twin s).1
  let k₂ := (T.twin s).2
  { toFun := fun p ↦
      if p.1 = c₁ then
        if p.2 = k₁ then (c₁, 0)
        else if p.2 = prev3 k₁ then (c₁, 1)
        else (c₂, 2)
      else if p.1 = c₂ then
        if p.2 = k₂ then (c₂, 0)
        else if p.2 = next3 k₂ then (c₁, 2)
        else (c₂, 1)
      else p
    invFun := fun p ↦
      if p.1 = c₁ then
        if p.2 = 0 then (c₁, k₁)
        else if p.2 = 1 then (c₁, prev3 k₁)
        else (c₂, next3 k₂)
      else if p.1 = c₂ then
        if p.2 = 0 then (c₂, k₂)
        else if p.2 = 1 then (c₂, prev3 k₂)
        else (c₁, next3 k₁)
      else p
    left_inv := fun ⟨c, k⟩ ↦ by
      have hne' : c₁ ≠ c₂ := hne
      by_cases h1 : c = c₁
      · subst h1
        rcases fin3_trichotomy k₁ k with rfl | rfl | rfl
        · simp
        · simp [next3_ne_self, next3_ne_prev3, hne'.symm]
        · simp [prev3_ne_self]
      · by_cases h2 : c = c₂
        · subst h2
          rcases fin3_trichotomy k₂ k with rfl | rfl | rfl
          · simp [h1]
          · simp [h1, next3_ne_self]
          · simp [h1, prev3_ne_self, (next3_ne_prev3 k₂).symm]
        · simp [h1, h2]
    right_inv := fun ⟨c, k⟩ ↦ by
      have hne' : c₁ ≠ c₂ := hne
      by_cases h1 : c = c₁
      · subst h1
        fin_cases k
        · simp
        · simp [prev3_ne_self]
        · simp [hne'.symm, next3_ne_self]
      · by_cases h2 : c = c₂
        · subst h2
          fin_cases k
          · simp [h1]
          · simp [h1, prev3_ne_self, (next3_ne_prev3 k₂).symm]
          · simp [h1, next3_ne_self, next3_ne_prev3]
        · simp [h1, h2] }

/-- First four core invariants of the unfolded two-triangle quadrilateral `Q = σ₁ ∪ φ(σ₂)`:
strict convexity of `ABCD`, 1-Lipschitz continuity of `U`, local isometry on `Q°`, and vertex
avoidance on `Q°`. -/
private theorem FlatTri3.unfoldChart_quad_lip_iso (T : FlatTri3 P) (s : T.Cell × Fin 3)
    (hnd : Real.pi < T.oppAngle s + T.oppAngle (T.twin s)) :
    let c₁ := s.1
    let k₁ := s.2
    let c₂ := (T.twin s).1
    let k₂ := (T.twin s).2
    let σ₁ := T.simplex c₁
    let σ₂ := T.simplex c₂
    let φ := sideUnfoldIso σ₁ σ₂ k₁ k₂
    let U := sideUnfoldChart σ₁ σ₂ k₁ k₂ (T.chart c₁) (T.chart c₂)
    let A := σ₁.vertex (next3 k₁)
    let C := σ₁.vertex (prev3 k₁)
    let B := σ₁.vertex k₁
    let D := φ (σ₂.vertex k₂)
    let Q := σ₁.carrier ∪ φ '' σ₂.carrier
    let Q_open := σ₁.openCarrier ∪ φ '' σ₂.openCarrier ∪ openSegment ℝ A C
    (0 < det2 (D - A) (B - A) ∧ 0 < det2 (B - C) (D - C)) ∧
    LipschitzOnWith 1 U Q ∧
    (∀ x₀ ∈ Q_open, ∃ r > 0, Metric.ball x₀ r ⊆ Q_open ∧
      (∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, dist (U x) (U y) = dist x y) ∧
      Metric.ball (U x₀) r ⊆ U '' Metric.ball x₀ r) ∧
    (∀ x ∈ Q_open, ∀ v : P.Vertex, U x ≠ vertexBoundaryPoint P (by decide) v) := by
  rcases s with ⟨c₁, k₁⟩
  rcases htw : T.twin (c₁, k₁) with ⟨c₂, k₂⟩
  dsimp only
  set σ₁ := T.simplex c₁; set σ₂ := T.simplex c₂
  set φ := sideUnfoldIso σ₁ σ₂ k₁ k₂
  set φ_inv := sideUnfoldIso σ₂ σ₁ k₂ k₁
  set U := sideUnfoldChart σ₁ σ₂ k₁ k₂ (T.chart c₁) (T.chart c₂)
  have hU_on1 : ∀ {z : Euc 2}, z ∈ σ₁.carrier → U z = T.chart c₁ z := fun hz ↦
    sideUnfoldChart_eq_first hz
  set A := σ₁.vertex (next3 k₁); set C := σ₁.vertex (prev3 k₁)
  set B := σ₁.vertex k₁; set D := φ (σ₂.vertex k₂)
  set Q := σ₁.carrier ∪ φ '' σ₂.carrier
  set Q_open := σ₁.openCarrier ∪ φ '' σ₂.openCarrier ∪ openSegment ℝ A C
  have hp := T.sideUnfoldIso_props (c₁, k₁)
  rw [htw] at hp
  dsimp only at hp
  have hφ_inv_l : ∀ y, φ_inv (φ y) = y := hp.1
  have hφ_inv_r : ∀ x, φ (φ_inv x) = x := hp.2.1
  have hφ_norm : ∀ y₁ y₂, ‖φ y₁ - φ y₂‖ = ‖y₁ - y₂‖ := hp.2.2.1
  have hφ_inv_norm : ∀ x₁ x₂, ‖φ_inv x₁ - φ_inv x₂‖ = ‖x₁ - x₂‖ := hp.2.2.2.1
  have hA_eq : φ (σ₂.vertex (prev3 k₂)) = A := hp.2.2.2.2.1
  have hC_eq : φ (σ₂.vertex (next3 k₂)) = C := hp.2.2.2.2.2.1
  have hU_on2 : ∀ {w}, w ∈ σ₂.carrier → U (φ w) = T.chart c₂ w := fun hw ↦ by
    have := T.sideUnfoldChart_eq_second (c₁, k₁) (by rwa [htw])
    rwa [htw] at this
  have hlen_tw : ‖C - A‖ = ‖σ₂.vertex (prev3 k₂) - σ₂.vertex (next3 k₂)‖ := by
    have := T.twin_side_length (c₁, k₁)
    rwa [htw] at this
  have hd1 : 0 < det2 (C - A) (B - A) := T.pos_orient_side c₁ k₁
  have hd2 : 0 < det2 (A - C) (D - C) := hp.2.2.2.2.2.2.1
  have hang1 : InnerProductGeometry.angle (A - B) (C - B) = T.oppAngle (c₁, k₁) := rfl
  have hang2 : InnerProductGeometry.angle (C - D) (A - D) = T.oppAngle (c₂, k₂) := by
    have hsub1 : C - D = φ (σ₂.vertex (next3 k₂)) - φ (σ₂.vertex k₂) := by rw [hC_eq]
    have hsub2 : A - D = φ (σ₂.vertex (prev3 k₂)) - φ (σ₂.vertex k₂) := by rw [hA_eq]
    rw [hsub1, hsub2]
    dsimp only [FlatTri3.oppAngle]
    have hinner : ⟪φ (σ₂.vertex (next3 k₂)) - φ (σ₂.vertex k₂),
        φ (σ₂.vertex (prev3 k₂)) - φ (σ₂.vertex k₂)⟫ =
        ⟪σ₂.vertex (next3 k₂) - σ₂.vertex k₂, σ₂.vertex (prev3 k₂) - σ₂.vertex k₂⟫ := by
      have h1 := norm_sub_sq_real (φ (σ₂.vertex (next3 k₂)) - φ (σ₂.vertex k₂))
        (φ (σ₂.vertex (prev3 k₂)) - φ (σ₂.vertex k₂))
      have h2 := norm_sub_sq_real (σ₂.vertex (next3 k₂) - σ₂.vertex k₂)
        (σ₂.vertex (prev3 k₂) - σ₂.vertex k₂)
      have hs1 : (φ (σ₂.vertex (next3 k₂)) - φ (σ₂.vertex k₂)) -
          (φ (σ₂.vertex (prev3 k₂)) - φ (σ₂.vertex k₂)) =
          φ (σ₂.vertex (next3 k₂)) - φ (σ₂.vertex (prev3 k₂)) := by abel
      have hs2 : (σ₂.vertex (next3 k₂) - σ₂.vertex k₂) -
          (σ₂.vertex (prev3 k₂) - σ₂.vertex k₂) =
          σ₂.vertex (next3 k₂) - σ₂.vertex (prev3 k₂) := by abel
      rw [hs1, hφ_norm, hφ_norm, hφ_norm] at h1
      rw [hs2] at h2
      linarith
    rw [InnerProductGeometry.angle, InnerProductGeometry.angle, hinner, hφ_norm, hφ_norm]
  have hpl := planar_lawson_flip_props hd1 hd2
    (by rw [hang1, InnerProductGeometry.angle_comm (A - D), hang2, ← htw]; exact hnd)
  have hA_pos : 0 < det2 (D - A) (B - A) := hpl.1
  have hC_pos : 0 < det2 (B - C) (D - C) := hpl.2.1
  have hQ_eq_mk : Q = (mkPosSimplex A C B hd1).carrier ∪ (mkPosSimplex C A D hd2).carrier := by
    have h1 : σ₁.carrier = (mkPosSimplex A C B hd1).carrier := by
      change convexHull ℝ (Set.range σ₁.vertex) =
        convexHull ℝ (Set.range (mkPosSimplex A C B hd1).vertex)
      congr 1; ext y; simp only [Set.mem_range, exists_fin_three, mkPosSimplex,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rcases fin3_cases_or k₁ with hk₁ | hk₁ | hk₁ <;>
        simp only [A, C, B, hk₁, next3, prev3] <;> tauto
    have h2 : φ '' σ₂.carrier = (mkPosSimplex C A D hd2).carrier := by
      have hhv : Set.range (mkPosSimplex C A D hd2).vertex = φ '' Set.range σ₂.vertex := by
        ext y; simp only [Set.mem_range, Set.mem_image, mkPosSimplex, exists_fin_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rcases fin3_cases_or k₂ with hk₂ | hk₂ | hk₂ <;>
          [simp only [← hC_eq, ← hA_eq, D, hk₂, next3, prev3];
           simp only [← hC_eq, ← hA_eq, D, hk₂, next3, prev3];
           simp only [← hC_eq, ← hA_eq, D, hk₂, next3, prev3]] <;>
          constructor
        · rintro (rfl | rfl | rfl)
          · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
          · exact ⟨_, Or.inr (Or.inr rfl), rfl⟩
          · exact ⟨_, Or.inl rfl, rfl⟩
        · rintro ⟨_, (rfl | rfl | rfl), rfl⟩ <;> tauto
        · rintro (rfl | rfl | rfl)
          · exact ⟨_, Or.inr (Or.inr rfl), rfl⟩
          · exact ⟨_, Or.inl rfl, rfl⟩
          · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
        · rintro ⟨_, (rfl | rfl | rfl), rfl⟩ <;> tauto
        · rintro (rfl | rfl | rfl)
          · exact ⟨_, Or.inl rfl, rfl⟩
          · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
          · exact ⟨_, Or.inr (Or.inr rfl), rfl⟩
        · rintro ⟨_, (rfl | rfl | rfl), rfl⟩ <;> tauto
      have haff : ∀ w : Fin 3 → ℝ, ∑ i, w i = 1 →
          φ (∑ i, w i • σ₂.vertex i) = ∑ i, w i • φ (σ₂.vertex i) := fun w hw ↦
        segIso_affine_sum _ _ _ _ _ _ hw
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        rw [mem_carrier_iff_baryCoord_nonneg] at hx
        change φ x ∈ convexHull ℝ (Set.range (mkPosSimplex C A D hd2).vertex)
        rw [hhv, ← sum_baryCoord_smul_vertex σ₂ x, haff _ (sum_baryCoord_eq_one σ₂ x)]
        refine (convex_convexHull ℝ _).centerMass_mem (t := Finset.univ)
          (w := fun i ↦ baryCoord σ₂ i x) (z := fun i ↦ φ (σ₂.vertex i))
          (fun i _ ↦ hx i) (by rw [sum_baryCoord_eq_one]; norm_num)
          (fun i _ ↦ subset_convexHull ℝ _ (Set.mem_image_of_mem φ (Set.mem_range_self i))) |>
          fun hcm ↦ by
            rwa [Finset.centerMass_eq_of_sum_1 _ _ (sum_baryCoord_eq_one σ₂ x)] at hcm
      · intro hy
        rw [mem_carrier_iff_baryCoord_nonneg] at hy
        set σ2m := mkPosSimplex C A D hd2
        let x : Euc 2 := baryCoord σ2m 0 y • σ₂.vertex (next3 k₂) +
          baryCoord σ2m 1 y • σ₂.vertex (prev3 k₂) + baryCoord σ2m 2 y • σ₂.vertex k₂
        have hx_car : x ∈ σ₂.carrier := by
          let w : Fin 3 → ℝ := fun i ↦
            if i = next3 k₂ then baryCoord σ2m 0 y
            else if i = prev3 k₂ then baryCoord σ2m 1 y else baryCoord σ2m 2 y
          have hw1 : ∑ i, w i = 1 := by
            have hs := sum_baryCoord_eq_one σ2m y
            rw [Fin.sum_univ_three] at hs ⊢
            rcases fin3_cases_or k₂ with hk₂ | hk₂ | hk₂ <;>
              simp [w, hk₂, next3, prev3] <;> linarith
          have hx_c : x = ∑ i, w i • σ₂.vertex i := by
            rw [Fin.sum_univ_three]
            rcases fin3_cases_or k₂ with hk₂ | hk₂ | hk₂ <;>
              simp [x, w, hk₂, next3, prev3] <;> abel
          rw [mem_carrier_iff_baryCoord_nonneg]
          intro i; rw [hx_c, baryCoord_combination σ₂ hw1 i]
          dsimp only [w]; split_ifs <;> exact hy _
        refine ⟨x, hx_car, ?_⟩
        have hsum := sum_baryCoord_eq_one σ2m y
        have h1' : φ x = baryCoord σ2m 0 y • C + baryCoord σ2m 1 y • A + baryCoord σ2m 2 y • D := by
          let w : Fin 3 → ℝ := ![baryCoord σ2m 0 y, baryCoord σ2m 1 y, baryCoord σ2m 2 y]
          let pts : Fin 3 → Euc 2 := ![σ₂.vertex (next3 k₂), σ₂.vertex (prev3 k₂), σ₂.vertex k₂]
          have hw1 : ∑ i, w i = 1 := by
            simp only [w, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]
            rw [Fin.sum_univ_three] at hsum; exact hsum
          have hx_s : x = ∑ i, w i • pts i := by
            simp only [x, w, pts, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]
          rw [hx_s]
          change segIso _ _ _ _ _ = _
          rw [segIso_affine_sum _ _ _ _ _ _ hw1]
          simp only [w, pts, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          change _ • φ (σ₂.vertex (next3 k₂)) + _ • φ (σ₂.vertex (prev3 k₂)) +
            _ • φ (σ₂.vertex k₂) = _
          rw [hC_eq, hA_eq]
        rw [h1']
        have hsm := sum_baryCoord_smul_vertex σ2m y
        rw [Fin.sum_univ_three] at hsm
        simpa [σ2m, mkPosSimplex] using hsm
    dsimp only [Q]; rw [h1, h2]
  have hQ_conv : Convex ℝ Q := by
    rw [hQ_eq_mk]
    intro x hx y hy a b ha hb hab
    rw [(quad_carrier_eq_four_halfplanes hd1 hd2 hA_pos hC_pos _).1] at hx hy ⊢
    have hlin : ∀ u v : Euc 2, det2 (v - u) ((a • x + b • y) - u) =
        a * det2 (v - u) (x - u) + b * det2 (v - u) (y - u) := fun u v ↦ by
      have : (a • x + b • y) - u = a • (x - u) + b • (y - u) := by
        have h1 : u = (a + b) • u := by rw [hab, one_smul]
        conv_lhs => rhs; rw [h1]
        module
      rw [this]; simp [det2]; ring
    refine ⟨by rw [hlin]; exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      by rw [hlin]; exact add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1),
      by rw [hlin]; exact add_nonneg (mul_nonneg ha hx.2.2.1) (mul_nonneg hb hy.2.2.1),
      by rw [hlin]; exact add_nonneg (mul_nonneg ha hx.2.2.2) (mul_nonneg hb hy.2.2.2)⟩
  have hφ_aff : ∀ t : ℝ, φ ((1 - t) • σ₂.vertex (prev3 k₂) + t • σ₂.vertex (next3 k₂)) =
      (1 - t) • A + t • C := fun t ↦ by
    change segIso _ _ _ _ _ = _
    rw [segIso_affine]
    change (1 - t) • φ (σ₂.vertex (prev3 k₂)) + t • φ (σ₂.vertex (next3 k₂)) = _
    rw [hA_eq, hC_eq]
  -- 2. `LipschitzOnWith 1 U Q`:
  have hU_lip : LipschitzOnWith 1 U Q := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm]
    have hside_lip : ∀ {p q : Euc 2}, p ∈ σ₁.carrier → q ∈ φ '' σ₂.carrier →
        dist (U p) (U q) ≤ ‖p - q‖ := by
      rintro p q hp1 ⟨wq, hwq, rfl⟩
      have hdp : 0 ≤ det2 (C - A) (p - A) := by
        rw [det2_side_eq_baryCoord_mul σ₁ k₁ p]
        exact mul_nonneg ((mem_carrier_iff_baryCoord_nonneg σ₁ p).mp hp1 k₁) hd1.le
      have hne₂ : prev3 k₂ ≠ next3 k₂ := (next3_ne_prev3 k₂).symm
      have hlen₂ : ‖σ₂.vertex (next3 k₂) - σ₂.vertex (prev3 k₂)‖ = ‖C - A‖ := by
        rw [norm_sub_rev (σ₂.vertex _), ← hlen_tw]
      have hdet_w : ∀ w, det2 (A - C) (φ w - C) =
          baryCoord σ₂ k₂ w * det2 (σ₂.vertex (prev3 k₂) - σ₂.vertex (next3 k₂))
            (σ₂.vertex k₂ - σ₂.vertex (next3 k₂)) := fun w ↦ by
        rw [← hA_eq, ← hC_eq]
        dsimp only [φ, sideUnfoldIso]
        rw [det2_segIso (σ₂.vertex_injective.ne hne₂) hlen₂, det2_side_eq_baryCoord_mul σ₂ k₂ w]
      have hdq : det2 (C - A) (φ wq - A) ≤ 0 := by
        have h1 : det2 (A - C) (φ wq - C) = -det2 (C - A) (φ wq - A) := by simp [det2]; ring
        have h2 : 0 ≤ det2 (A - C) (φ wq - C) := by
          rw [hdet_w]
          exact mul_nonneg ((mem_carrier_iff_baryCoord_nonneg σ₂ wq).mp hwq k₂)
            (T.pos_orient_side c₂ k₂).le
        linarith
      set a := det2 (C - A) (p - A)
      set b := -det2 (C - A) (φ wq - A)
      by_cases hab0 : a + b = 0
      · have hq1 : φ wq ∈ σ₁.carrier := by
          have hb0 : b = 0 := by linarith
          have hdet0 : det2 (A - C) (φ wq - C) = 0 := by
            have : det2 (A - C) (φ wq - C) = b := by dsimp [b]; simp [det2]; ring
            linarith
          have hbk2 : baryCoord σ₂ k₂ wq = 0 := by
            rw [hdet_w] at hdet0
            exact (mul_eq_zero.mp hdet0).resolve_right (T.pos_orient_side c₂ k₂).ne'
          set t := baryCoord σ₂ (next3 k₂) wq
          have hb2 := (mem_carrier_iff_baryCoord_nonneg σ₂ wq).mp hwq
          have ht_Icc : t ∈ Set.Icc (0 : ℝ) 1 := by
            have := sum_baryCoord_side σ₂ k₂ wq
            exact ⟨hb2 (next3 k₂), by linarith [hb2 (prev3 k₂)]⟩
          have hwq_eq : wq = (1 - t) • σ₂.vertex (prev3 k₂) + t • σ₂.vertex (next3 k₂) := by
            have h1m : baryCoord σ₂ (prev3 k₂) wq = 1 - t := by
              linarith [sum_baryCoord_side σ₂ k₂ wq]
            conv_lhs => rw [comb_baryCoord_side σ₂ k₂ wq]
            rw [hbk2, zero_smul, add_zero, h1m]; abel
          have hφq : φ wq = (1 - t) • A + t • C := by rw [hwq_eq, hφ_aff]
          rw [hφq]
          exact σ₁.convex_carrier (σ₁.vertex_mem_carrier _) (σ₁.vertex_mem_carrier _)
            (sub_nonneg.mpr ht_Icc.2) ht_Icc.1 (sub_add_cancel 1 t)
        rw [hU_on1 hp1, hU_on1 hq1]
        simpa [dist_eq_norm] using (T.lip1_chart c₁).dist_le_mul p hp1 (φ wq) hq1
      · have hab_pos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hab0)
        set θ := a / (a + b)
        have hθ0 : 0 ≤ θ := div_nonneg hdp hab_pos.le
        have hθ1 : θ ≤ 1 := (div_le_one hab_pos).mpr (by linarith)
        set z : Euc 2 := (1 - θ) • p + θ • φ wq
        have hz_Q : z ∈ Q :=
          hQ_conv (Or.inl hp1) (Or.inr ⟨wq, hwq, rfl⟩) (sub_nonneg.mpr hθ1) hθ0 (sub_add_cancel 1 θ)
        have hz_det0 : det2 (C - A) (z - A) = 0 := by
          have hsub : z - A = (1 - θ) • (p - A) + θ • (φ wq - A) := by dsimp [z]; module
          rw [hsub]
          have : det2 (C - A) ((1 - θ) • (p - A) + θ • (φ wq - A)) = (1 - θ) * a - θ * b := by
            simp [det2, a, b]; ring
          rw [this]; dsimp [θ]; field_simp [hab_pos.ne']; ring
        have hz_seg : ∃ t ∈ Set.Icc (0 : ℝ) 1, z = (1 - t) • A + t • C := by
          rcases hz_Q with hz1 | ⟨wz, hwz, hzeq⟩
          · have hbk1 : baryCoord σ₁ k₁ z = 0 := by
              rw [det2_side_eq_baryCoord_mul σ₁ k₁ z] at hz_det0; nlinarith [hd1]
            set t := baryCoord σ₁ (prev3 k₁) z
            have hb1 := (mem_carrier_iff_baryCoord_nonneg σ₁ z).mp hz1
            have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
              have := sum_baryCoord_side σ₁ k₁ z
              exact ⟨hb1 (prev3 k₁), by linarith [hb1 (next3 k₁)]⟩
            refine ⟨t, ht, ?_⟩
            have h1m : baryCoord σ₁ (next3 k₁) z = 1 - t := by
              linarith [sum_baryCoord_side σ₁ k₁ z]
            rw [comb_baryCoord_side σ₁ k₁ z, hbk1, zero_smul, add_zero, h1m]
          · rw [← hzeq] at hz_det0 ⊢
            have hbk2 : baryCoord σ₂ k₂ wz = 0 := by
              have hdet0' : det2 (A - C) (φ wz - C) = 0 := by
                have : det2 (A - C) (φ wz - C) = -det2 (C - A) (φ wz - A) := by simp [det2]; ring
                linarith
              rw [hdet_w] at hdet0'; nlinarith [T.pos_orient_side c₂ k₂]
            set t := baryCoord σ₂ (next3 k₂) wz
            have hb2 := (mem_carrier_iff_baryCoord_nonneg σ₂ wz).mp hwz
            have ht : t ∈ Set.Icc (0 : ℝ) 1 := by
              have := sum_baryCoord_side σ₂ k₂ wz
              exact ⟨hb2 (next3 k₂), by linarith [hb2 (prev3 k₂)]⟩
            refine ⟨t, ht, ?_⟩
            have h1m : baryCoord σ₂ (prev3 k₂) wz = 1 - t := by
              linarith [sum_baryCoord_side σ₂ k₂ wz]
            have hwz_eq : wz = (1 - t) • σ₂.vertex (prev3 k₂) + t • σ₂.vertex (next3 k₂) := by
              conv_lhs => rw [comb_baryCoord_side σ₂ k₂ wz]
              rw [hbk2, zero_smul, add_zero, h1m]; abel
            rw [hwz_eq, hφ_aff]
        obtain ⟨tz, htz, hz_eq⟩ := hz_seg
        have hz1 : z ∈ σ₁.carrier := hz_eq ▸ σ₁.convex_carrier (σ₁.vertex_mem_carrier _)
          (σ₁.vertex_mem_carrier _) (sub_nonneg.mpr htz.2) htz.1 (sub_add_cancel 1 tz)
        set wz : Euc 2 := (1 - tz) • σ₂.vertex (prev3 k₂) + tz • σ₂.vertex (next3 k₂)
        have hwz_car : wz ∈ σ₂.carrier := σ₂.convex_carrier (σ₂.vertex_mem_carrier _)
          (σ₂.vertex_mem_carrier _) (sub_nonneg.mpr htz.2) htz.1 (sub_add_cancel 1 tz)
        have hφwz : φ wz = z := by rw [hz_eq]; exact hφ_aff tz
        have hd1' : dist (U p) (U z) ≤ ‖p - z‖ := by
          rw [hU_on1 hp1, hU_on1 hz1]
          simpa [dist_eq_norm] using (T.lip1_chart c₁).dist_le_mul p hp1 z hz1
        have hd2' : dist (U z) (U (φ wq)) ≤ ‖z - φ wq‖ := by
          rw [← hφwz, hU_on2 hwz_car, hU_on2 hwq, hφ_norm wz wq]
          simpa [dist_eq_norm] using (T.lip1_chart c₂).dist_le_mul wz hwz_car wq hwq
        have hcol : ‖p - z‖ + ‖z - φ wq‖ = ‖p - φ wq‖ := by
          have h1 : p - z = θ • (p - φ wq) := by dsimp [z]; module
          have h2 : z - φ wq = (1 - θ) • (p - φ wq) := by dsimp [z]; module
          rw [h1, h2, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hθ0, abs_of_nonneg (sub_nonneg.mpr hθ1)]; ring
        exact (dist_triangle _ _ _).trans ((add_le_add hd1' hd2').trans_eq hcol)
    rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
    · rw [hU_on1 hx1, hU_on1 hy1]
      simpa [dist_eq_norm] using (T.lip1_chart c₁).dist_le_mul x hx1 y hy1
    · exact hside_lip hx1 hy2
    · rw [dist_comm, norm_sub_rev]; exact hside_lip hy1 hx2
    · rcases hx2 with ⟨wx, hwx, rfl⟩; rcases hy2 with ⟨wy, hwy, rfl⟩
      rw [hU_on2 hwx, hU_on2 hwy, hφ_norm wx wy]
      simpa [dist_eq_norm] using (T.lip1_chart c₂).dist_le_mul wx hwx wy hwy
  -- 3. Local isometry of `U` on every `x₀ ∈ Q_open`:
  have hU_iso_open : ∀ x₀ ∈ Q_open, ∃ r > 0, Metric.ball x₀ r ⊆ Q_open ∧
      (∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, dist (U x) (U y) = dist x y) ∧
      Metric.ball (U x₀) r ⊆ U '' Metric.ball x₀ r := by
    rintro x₀ ((hx1 | ⟨w₀, hw₀, rfl⟩) | hseg)
    · obtain ⟨r, hr, hball, hiso, hsurj⟩ := T.chart_localIsometry_open c₁ x₀ hx1
      refine ⟨r, hr, fun x hx ↦ Or.inl (Or.inl (hball hx)), fun x hx y hy ↦ ?_, fun p hp ↦ ?_⟩
      · rw [hU_on1 (σ₁.openCarrier_subset_carrier (hball hx)),
          hU_on1 (σ₁.openCarrier_subset_carrier (hball hy))]
        exact hiso x hx y hy
      · rw [hU_on1 (σ₁.openCarrier_subset_carrier hx1)] at hp
        obtain ⟨x, hx, rfl⟩ := hsurj hp
        exact ⟨x, hx, hU_on1 (σ₁.openCarrier_subset_carrier (hball hx))⟩
    · obtain ⟨r, hr, hball, hiso, hsurj⟩ := T.chart_localIsometry_open c₂ w₀ hw₀
      refine ⟨r, hr, fun x hx ↦ Or.inl (Or.inr ⟨φ_inv x, hball ?_, hφ_inv_r x⟩),
        fun x hx y hy ↦ ?_, fun p hp_b ↦ ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, ← hφ_inv_l w₀, hφ_inv_norm]
        exact Metric.mem_ball.mp hx
      · have hx2 : φ_inv x ∈ σ₂.openCarrier := hball (by
          rw [Metric.mem_ball, dist_eq_norm, ← hφ_inv_l w₀, hφ_inv_norm]
          exact Metric.mem_ball.mp hx)
        have hy2 : φ_inv y ∈ σ₂.openCarrier := hball (by
          rw [Metric.mem_ball, dist_eq_norm, ← hφ_inv_l w₀, hφ_inv_norm]
          exact Metric.mem_ball.mp hy)
        rw [← hφ_inv_r x, ← hφ_inv_r y,
          hU_on2 (σ₂.openCarrier_subset_carrier hx2),
          hU_on2 (σ₂.openCarrier_subset_carrier hy2),
          hiso _ (by
              rw [Metric.mem_ball, dist_eq_norm, ← hφ_inv_l w₀, hφ_inv_norm]
              exact Metric.mem_ball.mp hx)
            _ (by rw [Metric.mem_ball, dist_eq_norm, ← hφ_inv_l w₀,
              hφ_inv_norm]; exact Metric.mem_ball.mp hy),
          dist_eq_norm, dist_eq_norm, hφ_norm]
      · rw [hU_on2 (σ₂.openCarrier_subset_carrier hw₀)] at hp_b
        obtain ⟨w, hw, rfl⟩ := hsurj hp_b
        refine ⟨φ w, ?_, hU_on2 (σ₂.openCarrier_subset_carrier (hball hw))⟩
        rw [Metric.mem_ball, dist_eq_norm, hφ_norm]; exact Metric.mem_ball.mp hw
    · obtain ⟨a', b', ha', hb', hab', hx₀_eq⟩ := hseg
      have ha'_eq : a' = 1 - b' := by linarith
      have hx₀_t : x₀ = (1 - b') • A + b' • C := by rw [← hx₀_eq, ha'_eq]
      have hside := T.chart_localIsometry_side (c₁, k₁) b' ⟨hb', by linarith⟩
      rw [htw] at hside
      obtain ⟨r, hr, hball, hiso, hsurj⟩ := hside
      rw [← hx₀_t] at hball hiso hsurj
      exact ⟨r, hr, hball, hiso, hsurj⟩
  -- 4. No vertex in `Q_open`:
  have hno_vert : ∀ x ∈ Q_open, ∀ v : P.Vertex, U x ≠ vertexBoundaryPoint P (by decide) v := by
    rintro x ((hx1 | ⟨w, hw, rfl⟩) | hseg) v hv
    · rw [hU_on1 (σ₁.openCarrier_subset_carrier hx1)] at hv
      obtain ⟨i, rfl⟩ := T.chart_preimage_vertex c₁ x v (σ₁.openCarrier_subset_carrier hx1) hv
      have hpos := (mem_openCarrier_iff_baryCoord_pos σ₁ (σ₁.vertex i)).mp hx1 (next3 i)
      rw [baryCoord_vertex_ne σ₁ (next3_ne_self i)] at hpos; linarith
    · rw [hU_on2 (σ₂.openCarrier_subset_carrier hw)] at hv
      obtain ⟨i, rfl⟩ := T.chart_preimage_vertex c₂ w v (σ₂.openCarrier_subset_carrier hw) hv
      have hpos := (mem_openCarrier_iff_baryCoord_pos σ₂ (σ₂.vertex i)).mp hw (next3 i)
      rw [baryCoord_vertex_ne σ₂ (next3_ne_self i)] at hpos; linarith
    · obtain ⟨a', b', ha', hb', hab', rfl⟩ := hseg
      have hx_car : a' • A + b' • C ∈ σ₁.carrier :=
        σ₁.convex_carrier (σ₁.vertex_mem_carrier _) (σ₁.vertex_mem_carrier _) ha'.le hb'.le hab'
      rw [hU_on1 hx_car] at hv
      obtain ⟨i, hi⟩ := T.chart_preimage_vertex c₁ _ v hx_car hv
      let w : Fin 3 → ℝ := fun j ↦ if j = next3 k₁ then a' else if j = prev3 k₁ then b' else 0
      have hw1 : ∑ j, w j = 1 := by
        fin_cases k₁ <;> simp [w, next3, prev3, Fin.sum_univ_three] <;> linarith
      have hcomb : a' • A + b' • C = ∑ j, w j • σ₁.vertex j := by
        fin_cases k₁
        · simp [w, A, C, next3, prev3, Fin.sum_univ_three]
        · simp [w, A, C, next3, prev3, Fin.sum_univ_three]; abel
        · simp [w, A, C, next3, prev3, Fin.sum_univ_three]
      have hbi : baryCoord σ₁ i (a' • A + b' • C) = w i := by
        rw [hcomb, baryCoord_combination σ₁ hw1 i]
      rw [hi, baryCoord_vertex_eq] at hbi
      have hlt : w i < 1 := by dsimp [w]; split_ifs <;> linarith
      linarith
  exact ⟨⟨hA_pos, hC_pos⟩, hU_lip, hU_iso_open, hno_vert⟩

/-- Core topological invariants of the unfolded two-triangle quadrilateral `Q = σ₁ ∪ φ(σ₂)`:
1-Lipschitz continuity, local isometry on `Q°`, disjointness of `Q°` from all vertices and other
closed cells, and injectivity of `U` on `Q° × Q` (even under arbitrary outer-edge self-gluings). -/
private theorem FlatTri3.unfoldChart_quad_props (T : FlatTri3 P) (s : T.Cell × Fin 3)
    (hnd : Real.pi < T.oppAngle s + T.oppAngle (T.twin s)) :
    let c₁ := s.1
    let k₁ := s.2
    let c₂ := (T.twin s).1
    let k₂ := (T.twin s).2
    let σ₁ := T.simplex c₁
    let σ₂ := T.simplex c₂
    let φ := sideUnfoldIso σ₁ σ₂ k₁ k₂
    let U := sideUnfoldChart σ₁ σ₂ k₁ k₂ (T.chart c₁) (T.chart c₂)
    let A := σ₁.vertex (next3 k₁)
    let C := σ₁.vertex (prev3 k₁)
    let B := σ₁.vertex k₁
    let D := φ (σ₂.vertex k₂)
    let Q := σ₁.carrier ∪ φ '' σ₂.carrier
    let Q_open := σ₁.openCarrier ∪ φ '' σ₂.openCarrier ∪ openSegment ℝ A C
    (0 < det2 (D - A) (B - A) ∧ 0 < det2 (B - C) (D - C)) ∧
    LipschitzOnWith 1 U Q ∧
    (∀ x₀ ∈ Q_open, ∃ r > 0, Metric.ball x₀ r ⊆ Q_open ∧
      (∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r, dist (U x) (U y) = dist x y) ∧
      Metric.ball (U x₀) r ⊆ U '' Metric.ball x₀ r) ∧
    (∀ x ∈ Q_open, ∀ v : P.Vertex, U x ≠ vertexBoundaryPoint P (by decide) v) ∧
    (∀ x ∈ Q_open, ∀ c' : T.Cell, c' ≠ c₁ → c' ≠ c₂ →
      ∀ y ∈ (T.simplex c').carrier, U x ≠ T.chart c' y) ∧
    (∀ x ∈ Q_open, ∀ y ∈ Q, U x = U y → x = y) := by
  rcases s with ⟨c₁, k₁⟩
  rcases htw : T.twin (c₁, k₁) with ⟨c₂, k₂⟩
  dsimp only
  set σ₁ := T.simplex c₁; set σ₂ := T.simplex c₂
  set φ := sideUnfoldIso σ₁ σ₂ k₁ k₂
  set φ_inv := sideUnfoldIso σ₂ σ₁ k₂ k₁
  set U := sideUnfoldChart σ₁ σ₂ k₁ k₂ (T.chart c₁) (T.chart c₂)
  have hU_on1 : ∀ {z : Euc 2}, z ∈ σ₁.carrier → U z = T.chart c₁ z := fun hz ↦
    sideUnfoldChart_eq_first hz
  set A := σ₁.vertex (next3 k₁); set C := σ₁.vertex (prev3 k₁)
  set B := σ₁.vertex k₁; set D := φ (σ₂.vertex k₂)
  set Q := σ₁.carrier ∪ φ '' σ₂.carrier
  set Q_open := σ₁.openCarrier ∪ φ '' σ₂.openCarrier ∪ openSegment ℝ A C
  have hne_c : c₁ ≠ c₂ := by
    have := T.flip_cells_ne (c₁, k₁) hnd
    rwa [htw] at this
  have hp := T.sideUnfoldIso_props (c₁, k₁)
  rw [htw] at hp
  dsimp only at hp
  have hφ_inv_l : ∀ y, φ_inv (φ y) = y := hp.1
  have hφ_inv_r : ∀ x, φ (φ_inv x) = x := hp.2.1
  have hφ_norm : ∀ y₁ y₂, ‖φ y₁ - φ y₂‖ = ‖y₁ - y₂‖ := hp.2.2.1
  have hφ_inv_norm : ∀ x₁ x₂, ‖φ_inv x₁ - φ_inv x₂‖ = ‖x₁ - x₂‖ := hp.2.2.2.1
  have hU_on2 : ∀ {w}, w ∈ σ₂.carrier → U (φ w) = T.chart c₂ w := fun hw ↦ by
    have := T.sideUnfoldChart_eq_second (c₁, k₁) (by rwa [htw])
    rwa [htw] at this
  have hbase := T.unfoldChart_quad_lip_iso (c₁, k₁) hnd
  rw [htw] at hbase
  dsimp only at hbase
  obtain ⟨⟨hA_pos, hC_pos⟩, hU_lip, hU_iso_open, hno_vert⟩ := hbase
  -- Helper: any point `y ∈ σ.carrier` is approximated arbitrarily closely by points in
  -- `σ.openCarrier`:
  have hopen_dense : ∀ (σ : EuclideanSimplex 3) (y : Euc 2), y ∈ σ.carrier →
      ∀ δ > 0, ∃ y' ∈ σ.openCarrier, ‖y' - y‖ < δ := by
    intro σ y hy δ hδ
    set g : Euc 2 := (1 / 3 : ℝ) • σ.vertex 0 + (1 / 3 : ℝ) • σ.vertex 1 + (1 / 3 : ℝ) • σ.vertex 2
    have hg : g ∈ σ.openCarrier := by
      rw [mem_openCarrier_iff_baryCoord_pos]; intro i
      have hw : ∑ j : Fin 3, (1 / 3 : ℝ) = 1 := by rw [Fin.sum_univ_three]; norm_num
      have hgc : g = ∑ j : Fin 3, (1 / 3 : ℝ) • σ.vertex j := by simp [g, Fin.sum_univ_three]
      rw [hgc, baryCoord_combination σ hw i]; norm_num
    set ε := min (1 / 2) (δ / (2 * (‖g - y‖ + 1)))
    have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨(1 - ε) • y + ε • g, ?_, ?_⟩
    · rw [mem_openCarrier_iff_baryCoord_pos]; intro i
      have hsum := sum_baryCoord_eq_one σ y
      have hsum_g := sum_baryCoord_eq_one σ g
      let w : Fin 3 → ℝ := fun j ↦ (1 - ε) * baryCoord σ j y + ε * baryCoord σ j g
      have hw1 : ∑ j, w j = 1 := by
        simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hsum_g]; ring
      have hcomb : (1 - ε) • y + ε • g = ∑ j, w j • σ.vertex j := by
        conv_lhs => rw [← sum_baryCoord_smul_vertex σ y, ← sum_baryCoord_smul_vertex σ g]
        rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [w]; module
      rw [hcomb, baryCoord_combination σ hw1 i]
      have hby := (mem_carrier_iff_baryCoord_nonneg σ y).mp hy i
      have hbg := (mem_openCarrier_iff_baryCoord_pos σ g).mp hg i
      dsimp only [w]; nlinarith
    · have hsub : (1 - ε) • y + ε • g - y = ε • (g - y) := by module
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hε0]
      have hle1 : ε ≤ δ / (2 * (‖g - y‖ + 1)) := min_le_right _ _
      have h2 : ‖g - y‖ / (‖g - y‖ + 1) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [norm_nonneg (g - y)]
      calc ε * ‖g - y‖ ≤ (δ / (2 * (‖g - y‖ + 1))) * ‖g - y‖ :=
            mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
        _ = (δ / 2) * (‖g - y‖ / (‖g - y‖ + 1)) := by
            have hpos : (‖g - y‖ + 1 : ℝ) ≠ 0 := by positivity
            field_simp [hpos]
        _ ≤ (δ / 2) * 1 := mul_le_mul_of_nonneg_left h2.le (by positivity)
        _ < δ := by linarith
  have hQopen_dense : ∀ z ∈ Q_open, ∀ δ > 0,
      ∃ x' ∈ σ₁.openCarrier ∪ φ '' σ₂.openCarrier, ‖x' - z‖ < δ := by
    intro z hz δ hδ
    rcases hz with (h1 | h2) | hseg
    · exact ⟨z, Or.inl h1, by simpa using hδ⟩
    · exact ⟨z, Or.inr h2, by simpa using hδ⟩
    · have hz1 : z ∈ σ₁.carrier := (openSegment_subset_segment ℝ A C hseg) |>
        σ₁.convex_carrier.segment_subset (σ₁.vertex_mem_carrier _) (σ₁.vertex_mem_carrier _)
      obtain ⟨x', hx', hlt⟩ := hopen_dense σ₁ z hz1 δ hδ
      exact ⟨x', Or.inl hx', hlt⟩
  -- 5. Disjointness of `U '' Q_open` from every other closed cell `c' ∉ {c₁, c₂}`:
  have hdisj_other : ∀ x ∈ Q_open, ∀ c' : T.Cell, c' ≠ c₁ → c' ≠ c₂ →
      ∀ y ∈ (T.simplex c').carrier, U x ≠ T.chart c' y := by
    intro x hx c' hc'1 hc'2 y hy hxy
    obtain ⟨rx, hrx, hballx, _, hsurjx⟩ := hU_iso_open x hx
    obtain ⟨y', hy', hy'_lt⟩ := hopen_dense (T.simplex c') y hy (rx / 2) (half_pos hrx)
    have hUy'_dist : dist (T.chart c' y') (U x) < rx / 2 := by
      rw [hxy]
      have h1 :=
          (T.lip1_chart c').dist_le_mul y' ((T.simplex c').openCarrier_subset_carrier hy') y hy
      simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h1
      exact h1.trans_lt hy'_lt
    obtain ⟨ry, hry, hbally, _, hsurjy⟩ := T.chart_localIsometry_open c' y' hy'
    set δ := min ry (rx / 2)
    have hδ : 0 < δ := lt_min hry (half_pos hrx)
    obtain ⟨z, hz_ball, hUz⟩ := hsurjx (Metric.mem_ball.mpr (hUy'_dist.trans (by linarith)))
    have hz_open : z ∈ Q_open := hballx hz_ball
    set ε := min (rx - ‖z - x‖) δ
    have hε : 0 < ε := lt_min (sub_pos.mpr (Metric.mem_ball.mp hz_ball)) hδ
    obtain ⟨x', hx'_op, hx'_lt⟩ := hQopen_dense z hz_open ε hε
    have hx'_Q : x' ∈ Q := by
      rcases hx'_op with h1 | ⟨w', hw', rfl⟩
      · exact Or.inl (σ₁.openCarrier_subset_carrier h1)
      · exact Or.inr ⟨w', σ₂.openCarrier_subset_carrier hw', rfl⟩
    have hz_Q : z ∈ Q := by
      rcases hz_open with (h1 | ⟨w, hw, rfl⟩) | hseg
      · exact Or.inl (σ₁.openCarrier_subset_carrier h1)
      · exact Or.inr ⟨w, σ₂.openCarrier_subset_carrier hw, rfl⟩
      · exact Or.inl ((openSegment_subset_segment ℝ A C hseg) |>
          σ₁.convex_carrier.segment_subset (σ₁.vertex_mem_carrier _) (σ₁.vertex_mem_carrier _))
    have hUx'_in : U x' ∈ Metric.ball (T.chart c' y') ry := by
      rw [Metric.mem_ball, ← hUz]
      have h1 := hU_lip.dist_le_mul x' hx'_Q z hz_Q
      have h2 : dist (U x') (U z) < δ := by
        simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h1
        exact h1.trans_lt (hx'_lt.trans_le (min_le_right _ _))
      exact h2.trans_le (min_le_left _ _)
    obtain ⟨y'', hy''_ball, hy''_eq⟩ := hsurjy hUx'_in
    have hy''_op : y'' ∈ (T.simplex c').openCarrier := hbally hy''_ball
    rcases hx'_op with h1 | ⟨w', hw', rfl⟩
    · have hUx' : U x' = T.chart c₁ x' :=
        hU_on1 (σ₁.openCarrier_subset_carrier h1)
      exact Set.disjoint_left.mp (T.openCell_pairwiseDisjoint hc'1.symm)
        ⟨x', h1, rfl⟩ ⟨y'', hy''_op, hy''_eq.trans hUx'⟩
    · have hUx' : U (φ w') = T.chart c₂ w' := hU_on2 (σ₂.openCarrier_subset_carrier hw')
      exact Set.disjoint_left.mp (T.openCell_pairwiseDisjoint hc'2.symm)
        ⟨w', hw', rfl⟩ ⟨y'', hy''_op, hy''_eq.trans hUx'⟩
  -- 6. Injectivity of `U` on `Q_open × Q`:
  have hinj : ∀ x ∈ Q_open, ∀ y ∈ Q, U x = U y → x = y := by
    intro x hx y hy hxy
    by_contra hne
    have hdxy : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    obtain ⟨r₀, hr₀, hB₀, hiso₀, hS₀⟩ := hU_iso_open x hx
    set r := min r₀ (‖x - y‖ / 3)
    have hr : 0 < r := lt_min hr₀ (by positivity)
    have hBr : Metric.ball x r ⊆ Q_open := (Metric.ball_subset_ball (min_le_left _ _)).trans hB₀
    have hSr : Metric.ball (U x) r ⊆ U '' Metric.ball x r := fun p hp ↦ by
      obtain ⟨z, hz0, rfl⟩ := hS₀ (Metric.ball_subset_ball (min_le_left _ _) hp)
      refine ⟨z, ?_, rfl⟩
      rw [Metric.mem_ball, ← hiso₀ z hz0 x (Metric.mem_ball_self hr₀)]
      exact Metric.mem_ball.mp hp
    have hex_y' : ∃ y' ∈ σ₁.openCarrier ∪ φ '' σ₂.openCarrier, ‖y' - y‖ < r / 2 := by
      rcases hy with hy1 | ⟨wy, hwy, rfl⟩
      · obtain ⟨y', hy', hlt⟩ := hopen_dense σ₁ y hy1 (r / 2) (half_pos hr)
        exact ⟨y', Or.inl hy', hlt⟩
      · obtain ⟨wy', hwy', hlt⟩ := hopen_dense σ₂ wy hwy (r / 2) (half_pos hr)
        exact ⟨φ wy', Or.inr ⟨wy', hwy', rfl⟩, by rw [hφ_norm]; exact hlt⟩
    obtain ⟨y', hy'_op, hy'_lt⟩ := hex_y'
    have hy'_Q : y' ∈ Q := by
      rcases hy'_op with h1 | ⟨w', hw', rfl⟩
      · exact Or.inl (σ₁.openCarrier_subset_carrier h1)
      · exact Or.inr ⟨w', σ₂.openCarrier_subset_carrier hw', rfl⟩
    have hUy'_dist : dist (U y') (U x) < r / 2 := by
      rw [hxy]
      have h1 := hU_lip.dist_le_mul y' hy'_Q y hy
      simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h1
      exact h1.trans_lt hy'_lt
    obtain ⟨z, hz_ball, hUz⟩ := hSr (Metric.mem_ball.mpr (hUy'_dist.trans (by linarith)))
    have hz_open : z ∈ Q_open := hBr hz_ball
    have hex_ry : ∃ ry > 0,
        Metric.ball y' ry ⊆ (σ₁.openCarrier ∪ φ '' σ₂.openCarrier) ∩ Metric.ball y r ∧
        Metric.ball (U y') ry ⊆ U '' Metric.ball y' ry := by
      rcases hy'_op with hy1 | ⟨wy', hwy', rfl⟩
      · obtain ⟨ry₀, hry₀, hBy₀, hisoy₀, hSy₀⟩ := T.chart_localIsometry_open c₁ y' hy1
        set ry := min ry₀ (r / 2)
        have hry : 0 < ry := lt_min hry₀ (half_pos hr)
        refine ⟨ry, hry, fun w hw ↦
          ⟨Or.inl (hBy₀ (Metric.ball_subset_ball (min_le_left _ _) hw)), ?_⟩,
          fun p hp ↦ ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm]
          have hw' : ‖w - y'‖ < ry := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
          calc ‖w - y‖ = ‖(w - y') + (y' - y)‖ := by abel_nf
            _ ≤ ‖w - y'‖ + ‖y' - y‖ := norm_add_le _ _
            _ < ry + r / 2 := by linarith
            _ ≤ r := by linarith [min_le_right ry₀ (r / 2)]
        · rw [hU_on1 (σ₁.openCarrier_subset_carrier hy1)] at hp
          obtain ⟨w, hw0, rfl⟩ := hSy₀ (Metric.ball_subset_ball (min_le_left _ _) hp)
          refine ⟨w, ?_, hU_on1 (σ₁.openCarrier_subset_carrier (hBy₀ hw0))⟩
          rw [Metric.mem_ball, ← hisoy₀ w hw0 y' (Metric.mem_ball_self hry₀)]
          exact Metric.mem_ball.mp hp
      · obtain ⟨ry₀, hry₀, hBy₀, hisoy₀, hSy₀⟩ := T.chart_localIsometry_open c₂ wy' hwy'
        set ry := min ry₀ (r / 2)
        have hry : 0 < ry := lt_min hry₀ (half_pos hr)
        refine ⟨ry, hry, fun w hw ↦ ⟨Or.inr ⟨φ_inv w, hBy₀ ?_, hφ_inv_r w⟩, ?_⟩, fun p hp ↦ ?_⟩
        · rw [Metric.mem_ball, dist_eq_norm, ← hφ_inv_l wy', hφ_inv_norm]
          exact (Metric.mem_ball.mp hw).trans_le (min_le_left _ _)
        · rw [Metric.mem_ball, dist_eq_norm]
          have hw' : ‖w - φ wy'‖ < ry := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
          calc ‖w - y‖ = ‖(w - φ wy') + (φ wy' - y)‖ := by abel_nf
            _ ≤ ‖w - φ wy'‖ + ‖φ wy' - y‖ := norm_add_le _ _
            _ < ry + r / 2 := by linarith
            _ ≤ r := by linarith [min_le_right ry₀ (r / 2)]
        · rw [hU_on2 (σ₂.openCarrier_subset_carrier hwy')] at hp
          obtain ⟨w, hw0, rfl⟩ := hSy₀ (Metric.ball_subset_ball (min_le_left _ _) hp)
          refine ⟨φ w, ?_, hU_on2 (σ₂.openCarrier_subset_carrier (hBy₀ hw0))⟩
          rw [Metric.mem_ball, dist_eq_norm, hφ_norm, ← dist_eq_norm,
            ← hisoy₀ w hw0 wy' (Metric.mem_ball_self hry₀)]
          exact Metric.mem_ball.mp hp
    obtain ⟨ry, hry, hBy, hSy⟩ := hex_ry
    set ε := min (r - ‖z - x‖) ry
    have hε : 0 < ε := lt_min (sub_pos.mpr (Metric.mem_ball.mp hz_ball)) hry
    obtain ⟨x', hx'_op, hx'_lt⟩ := hQopen_dense z hz_open ε hε
    have hx'_ball : x' ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖x' - x‖ = ‖(x' - z) + (z - x)‖ := by abel_nf
        _ ≤ ‖x' - z‖ + ‖z - x‖ := norm_add_le _ _
        _ < ε + ‖z - x‖ := by linarith
        _ ≤ r := by linarith [min_le_left (r - ‖z - x‖) ry]
    have hx'_Q : x' ∈ Q := by
      rcases hx'_op with h1 | ⟨w', hw', rfl⟩
      · exact Or.inl (σ₁.openCarrier_subset_carrier h1)
      · exact Or.inr ⟨w', σ₂.openCarrier_subset_carrier hw', rfl⟩
    have hz_Q : z ∈ Q := by
      rcases hz_open with (h1 | ⟨w, hw, rfl⟩) | hseg
      · exact Or.inl (σ₁.openCarrier_subset_carrier h1)
      · exact Or.inr ⟨w, σ₂.openCarrier_subset_carrier hw, rfl⟩
      · exact Or.inl ((openSegment_subset_segment ℝ A C hseg) |>
          σ₁.convex_carrier.segment_subset (σ₁.vertex_mem_carrier _) (σ₁.vertex_mem_carrier _))
    have hUx'_in : U x' ∈ Metric.ball (U y') ry := by
      rw [Metric.mem_ball, ← hUz]
      have h1 := hU_lip.dist_le_mul x' hx'_Q z hz_Q
      simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h1
      exact h1.trans_lt (hx'_lt.trans_le (min_le_right _ _))
    obtain ⟨y'', hy''_ball, hy''_eq⟩ := hSy hUx'_in
    have hy''_op := (hBy hy''_ball).1
    have hy''_yr := (hBy hy''_ball).2
    have hx'_ne_y'' : x' ≠ y'' := by
      intro heq; subst heq
      have h1 : ‖x - y‖ ≤ ‖x' - x‖ + ‖x' - y‖ := by
        rw [norm_sub_rev x' x]; exact norm_sub_le_norm_sub_add_norm_sub x x' y
      have h2 : ‖x' - x‖ < r := Metric.mem_ball.mp hx'_ball
      have h3 : ‖x' - y‖ < r := Metric.mem_ball.mp hy''_yr
      linarith [min_le_right r₀ (‖x - y‖ / 3)]
    rcases hx'_op with hx1 | ⟨wx', hwx', rfl⟩ <;> rcases hy''_op with hy1 | ⟨wy'', hwy'', rfl⟩
    · rw [hU_on1 (σ₁.openCarrier_subset_carrier hx1),
        hU_on1 (σ₁.openCarrier_subset_carrier hy1)] at hy''_eq
      exact hx'_ne_y'' (T.injOn_openCell c₁ hy1 hx1 hy''_eq).symm
    · rw [hU_on1 (σ₁.openCarrier_subset_carrier hx1),
        hU_on2 (σ₂.openCarrier_subset_carrier hwy'')] at hy''_eq
      exact Set.disjoint_left.mp (T.openCell_pairwiseDisjoint hne_c)
        ⟨x', hx1, rfl⟩ ⟨wy'', hwy'', hy''_eq⟩
    · rw [hU_on2 (σ₂.openCarrier_subset_carrier hwx'),
        hU_on1 (σ₁.openCarrier_subset_carrier hy1)] at hy''_eq
      exact Set.disjoint_left.mp (T.openCell_pairwiseDisjoint hne_c.symm)
        ⟨wx', hwx', rfl⟩ ⟨y'', hy1, hy''_eq⟩
    · rw [hU_on2 (σ₂.openCarrier_subset_carrier hwx'),
        hU_on2 (σ₂.openCarrier_subset_carrier hwy'')] at hy''_eq
      have hw_eq := T.injOn_openCell c₂ hwy'' hwx' hy''_eq
      exact hx'_ne_y'' (congrArg φ hw_eq.symm)
  exact ⟨⟨hA_pos, hC_pos⟩, hU_lip, hU_iso_open, hno_vert, hdisj_other, hinj⟩

/-- Planar open-quad equality `Q°_old = Q°_new` and closed-quad equality `Q_old = Q_new` for a
strictly convex Lawson flip quadrilateral `ABCD`. -/
private theorem quad_open_and_closed_eq {A B C D : Euc 2}
    (h1 : 0 < det2 (C - A) (B - A)) (h2 : 0 < det2 (A - C) (D - C))
    (hA : 0 < det2 (D - A) (B - A)) (hC : 0 < det2 (B - C) (D - C)) :
    let σ1 := mkPosSimplex A C B h1
    let σ2 := mkPosSimplex C A D h2
    let σ1' := mkPosSimplex A D B hA
    let σ2' := mkPosSimplex C B D hC
    (σ1.carrier ∪ σ2.carrier = σ1'.carrier ∪ σ2'.carrier) ∧
    (σ1.openCarrier ∪ σ2.openCarrier ∪ openSegment ℝ A C =
      σ1'.openCarrier ∪ σ2'.openCarrier ∪ openSegment ℝ B D) := by
  dsimp only
  set σ1 := mkPosSimplex A C B h1
  set σ2 := mkPosSimplex C A D h2
  set σ1' := mkPosSimplex A D B hA
  set σ2' := mkPosSimplex C B D hC
  have hclosed_eq : σ1.carrier ∪ σ2.carrier = σ1'.carrier ∪ σ2'.carrier := by
    ext x
    rw [(quad_carrier_eq_four_halfplanes h1 h2 hA hC x).1,
      (quad_carrier_eq_four_halfplanes h1 h2 hA hC x).2]
  have hmem_tri_open : ∀ (u v w : Euc 2) (hp : 0 < det2 (v - u) (w - u)) (x : Euc 2),
      x ∈ (mkPosSimplex u v w hp).openCarrier ↔
        0 < det2 (w - v) (x - v) ∧ 0 < det2 (u - w) (x - w) ∧ 0 < det2 (v - u) (x - u) := by
    intro u v w hp x
    obtain ⟨b0, b1, b2⟩ := baryCoord_mkPosSimplex u v w hp x
    rw [mem_openCarrier_iff_baryCoord_pos, forall_fin_three, b0, b1, b2,
      div_pos_iff_of_pos_right hp, div_pos_iff_of_pos_right hp, div_pos_iff_of_pos_right hp]
  have hseg_eq : ∀ (u v w1 : Euc 2) (hp1 : 0 < det2 (v - u) (w1 - u)) (x : Euc 2),
      x ∈ openSegment ℝ u v ↔
        det2 (v - u) (x - u) = 0 ∧
        0 < det2 (w1 - v) (x - v) ∧ 0 < det2 (u - w1) (x - w1) := by
    intro u v w1 hp1 x
    obtain ⟨b0, b1, b2⟩ := baryCoord_mkPosSimplex u v w1 hp1 x
    constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      let ww : Fin 3 → ℝ := ![a, b, 0]
      have hww : ∑ i, ww i = 1 := by simp [ww, Fin.sum_univ_three, hab]
      have hcomb : a • u + b • v = ∑ i, ww i • (mkPosSimplex u v w1 hp1).vertex i := by
        simp [ww, mkPosSimplex, Fin.sum_univ_three]
      have hb0 : baryCoord (mkPosSimplex u v w1 hp1) 0 (a • u + b • v) = a := by
        rw [hcomb, baryCoord_combination _ hww]; rfl
      have hb1 : baryCoord (mkPosSimplex u v w1 hp1) 1 (a • u + b • v) = b := by
        rw [hcomb, baryCoord_combination _ hww]; rfl
      have hb2 : baryCoord (mkPosSimplex u v w1 hp1) 2 (a • u + b • v) = 0 := by
        rw [hcomb, baryCoord_combination _ hww]; rfl
      rw [hb0] at b0; rw [hb1] at b1; rw [hb2] at b2
      refine ⟨?_, ?_, ?_⟩
      · exact (div_eq_zero_iff.mp b2.symm).resolve_right hp1.ne'
      · exact (div_pos_iff_of_pos_right hp1).mp (b0 ▸ ha)
      · exact (div_pos_iff_of_pos_right hp1).mp (b1 ▸ hb)
    · rintro ⟨heq0, d0, d1⟩
      have hb2 : baryCoord (mkPosSimplex u v w1 hp1) 2 x = 0 := by rw [b2, heq0, zero_div]
      have hb0 : 0 < baryCoord (mkPosSimplex u v w1 hp1) 0 x := by rw [b0]; exact div_pos d0 hp1
      have hb1 : 0 < baryCoord (mkPosSimplex u v w1 hp1) 1 x := by rw [b1]; exact div_pos d1 hp1
      have hsum := sum_baryCoord_eq_one (mkPosSimplex u v w1 hp1) x
      rw [Fin.sum_univ_three, hb2, add_zero] at hsum
      have hs := sum_baryCoord_smul_vertex (mkPosSimplex u v w1 hp1) x
      rw [Fin.sum_univ_three, hb2, zero_smul, add_zero] at hs
      exact ⟨_, _, hb0, hb1, hsum, hs⟩
  have hQ_open : ∀ x : Euc 2,
      (x ∈ σ1.openCarrier ∪ σ2.openCarrier ∪ openSegment ℝ A C ↔
        0 < det2 (D - A) (x - A) ∧ 0 < det2 (C - D) (x - D) ∧
        0 < det2 (B - C) (x - C) ∧ 0 < det2 (A - B) (x - B)) ∧
      (x ∈ σ1'.openCarrier ∪ σ2'.openCarrier ∪ openSegment ℝ B D ↔
        0 < det2 (D - A) (x - A) ∧ 0 < det2 (C - D) (x - D) ∧
        0 < det2 (B - C) (x - C) ∧ 0 < det2 (A - B) (x - B)) := by
    intro x
    have hAC_opp : det2 (A - C) (x - C) = -det2 (C - A) (x - A) := by simp [det2]; ring
    have hBD_opp : det2 (D - B) (x - B) = -det2 (B - D) (x - D) := by simp [det2]; ring
    have id1 : det2 (D - A) (x - A) * det2 (C - A) (B - A) =
        det2 (D - A) (B - A) * det2 (C - A) (x - A) +
          det2 (A - C) (D - C) * det2 (A - B) (x - B) := by simp [det2]; ring
    have id2 : det2 (C - D) (x - D) * det2 (C - A) (B - A) =
        det2 (B - C) (D - C) * det2 (C - A) (x - A) +
          det2 (A - C) (D - C) * det2 (B - C) (x - C) := by simp [det2]; ring
    have id3 : det2 (B - C) (x - C) * det2 (A - C) (D - C) =
        det2 (B - C) (D - C) * det2 (A - C) (x - C) +
          det2 (C - A) (B - A) * det2 (C - D) (x - D) := by simp [det2]; ring
    have id4 : det2 (A - B) (x - B) * det2 (A - C) (D - C) =
        det2 (D - A) (B - A) * det2 (A - C) (x - C) +
          det2 (C - A) (B - A) * det2 (D - A) (x - A) := by simp [det2]; ring
    have id5 : det2 (C - D) (x - D) * det2 (D - A) (B - A) =
        det2 (A - C) (D - C) * det2 (B - D) (x - D) +
          det2 (B - C) (D - C) * det2 (D - A) (x - A) := by simp [det2]; ring
    have id6 : det2 (B - C) (x - C) * det2 (D - A) (B - A) =
        det2 (C - A) (B - A) * det2 (B - D) (x - D) +
          det2 (B - C) (D - C) * det2 (A - B) (x - B) := by simp [det2]; ring
    have id7 : det2 (D - A) (x - A) * det2 (B - C) (D - C) =
        det2 (A - C) (D - C) * det2 (D - B) (x - B) +
          det2 (D - A) (B - A) * det2 (C - D) (x - D) := by simp [det2]; ring
    have id8 : det2 (A - B) (x - B) * det2 (B - C) (D - C) =
        det2 (C - A) (B - A) * det2 (D - B) (x - B) +
          det2 (D - A) (B - A) * det2 (B - C) (x - C) := by simp [det2]; ring
    have hm1 := hmem_tri_open A C B h1 x; have hm2 := hmem_tri_open C A D h2 x
    have hm1' := hmem_tri_open A D B hA x; have hm2' := hmem_tri_open C B D hC x
    have hsAC := hseg_eq A C B h1 x
    have hD_pos : 0 < det2 (B - D) (A - D) := by
      have : det2 (B - D) (A - D) = det2 (D - A) (B - A) := by simp [det2]; ring
      linarith
    have hsBD : x ∈ openSegment ℝ B D ↔
        det2 (B - D) (x - D) = 0 ∧
        0 < det2 (A - B) (x - B) ∧ 0 < det2 (D - A) (x - A) := by
      rw [openSegment_symm ℝ B D]
      exact hseg_eq D B A hD_pos x
    constructor
    · dsimp only [σ1, σ2]
      simp only [Set.mem_union, hm1, hm2, hsAC]
      constructor
      · rintro ((⟨hbc, hab, hac⟩ | ⟨hda, hcd, hca⟩) | ⟨heq0, hbc, hab⟩)
        · exact ⟨pos_of_mul_pos_left (id1.symm ▸ add_pos (mul_pos hA hac) (mul_pos h2 hab)) h1.le,
            pos_of_mul_pos_left (id2.symm ▸ add_pos (mul_pos hC hac) (mul_pos h2 hbc)) h1.le,
            hbc, hab⟩
        · exact ⟨hda, hcd,
            pos_of_mul_pos_left (id3.symm ▸ add_pos (mul_pos hC hca) (mul_pos h1 hcd)) h2.le,
            pos_of_mul_pos_left (id4.symm ▸ add_pos (mul_pos hA hca) (mul_pos h1 hda)) h2.le⟩
        · exact ⟨pos_of_mul_pos_left
            (by rw [id1, heq0, mul_zero, zero_add]; exact mul_pos h2 hab) h1.le,
            pos_of_mul_pos_left (by rw [id2, heq0, mul_zero, zero_add]; exact mul_pos h2 hbc) h1.le,
            hbc, hab⟩
      · rintro ⟨hda, hcd, hbc, hab⟩
        rcases lt_trichotomy 0 (det2 (C - A) (x - A)) with hlt | heq | hgt
        · exact Or.inl (Or.inl ⟨hbc, hab, hlt⟩)
        · exact Or.inr ⟨heq.symm, hbc, hab⟩
        · exact Or.inl (Or.inr ⟨hda, hcd, by linarith⟩)
    · dsimp only [σ1', σ2']
      simp only [Set.mem_union, hm1', hm2', hsBD]
      constructor
      · rintro ((⟨hbd, hab, hda⟩ | ⟨hdb, hcd, hbc⟩) | ⟨hbd0, hab, hda⟩)
        · exact ⟨hda,
            pos_of_mul_pos_left (id5.symm ▸ add_pos (mul_pos h2 hbd) (mul_pos hC hda)) hA.le,
            pos_of_mul_pos_left (id6.symm ▸ add_pos (mul_pos h1 hbd) (mul_pos hC hab)) hA.le,
            hab⟩
        · exact ⟨pos_of_mul_pos_left (id7.symm ▸ add_pos (mul_pos h2 hdb) (mul_pos hA hcd)) hC.le,
            hcd, hbc,
            pos_of_mul_pos_left (id8.symm ▸ add_pos (mul_pos h1 hdb) (mul_pos hA hbc)) hC.le⟩
        · exact ⟨hda,
            pos_of_mul_pos_left (by rw [id5, hbd0, mul_zero, zero_add]; exact mul_pos hC hda) hA.le,
            pos_of_mul_pos_left (by rw [id6, hbd0, mul_zero, zero_add]; exact mul_pos hC hab) hA.le,
            hab⟩
      · rintro ⟨hda, hcd, hbc, hab⟩
        rcases lt_trichotomy 0 (det2 (B - D) (x - D)) with hlt | heq | hgt
        · exact Or.inl (Or.inl ⟨hlt, hab, hda⟩)
        · exact Or.inr ⟨heq.symm, hab, hda⟩
        · exact Or.inl (Or.inr ⟨by linarith, hcd, hbc⟩)
  exact ⟨hclosed_eq, by ext x; rw [(hQ_open x).1, (hQ_open x).2]⟩

/-- Reindexing a positively oriented triangle `σ` cyclically around side `k` preserves carrier,
open carrier, `triPower`, and `triPhi`. -/
private theorem simplex_cyclic_eq (σ : EuclideanSimplex 3) (k : Fin 3)
    (hp : 0 < det2 (σ.vertex (prev3 k) - σ.vertex (next3 k))
      (σ.vertex k - σ.vertex (next3 k))) :
    let τ := mkPosSimplex (σ.vertex (next3 k)) (σ.vertex (prev3 k)) (σ.vertex k) hp
    τ.carrier = σ.carrier ∧ τ.openCarrier = σ.openCarrier ∧
    (∀ x : Euc 2,
      baryCoord τ 0 x = baryCoord σ (next3 k) x ∧
      baryCoord τ 1 x = baryCoord σ (prev3 k) x ∧
      baryCoord τ 2 x = baryCoord σ k x) ∧
    (∀ x : Euc 2, triPower τ x = triPower σ x) ∧
    triPhi τ = triPhi σ := by
  dsimp only
  set τ := mkPosSimplex (σ.vertex (next3 k)) (σ.vertex (prev3 k)) (σ.vertex k) hp
  have hbary : ∀ x : Euc 2,
      baryCoord τ 0 x = baryCoord σ (next3 k) x ∧
      baryCoord τ 1 x = baryCoord σ (prev3 k) x ∧
      baryCoord τ 2 x = baryCoord σ k x := fun x ↦ by
    set w : Fin 3 → ℝ := ![baryCoord σ (next3 k) x, baryCoord σ (prev3 k) x, baryCoord σ k x]
    have hsum : ∑ i : Fin 3, w i = 1 := by
      simp only [w, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact sum_baryCoord_side σ k x
    have hcomb : ∑ i : Fin 3, w i • τ.vertex i = x := by
      simp only [w, τ, mkPosSimplex, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      exact (comb_baryCoord_side σ k x).symm
    have huniq := baryCoord_eq_of_affineCombination τ hsum hcomb
    exact ⟨(huniq 0).symm, (huniq 1).symm, (huniq 2).symm⟩
  have hcar : τ.carrier = σ.carrier := by
    ext x
    rw [mem_carrier_iff_baryCoord_nonneg, mem_carrier_iff_baryCoord_nonneg,
      forall_fin_three, forall_fin_three]
    obtain ⟨h0, h1, h2⟩ := hbary x
    rw [h0, h1, h2]
    fin_cases k <;> simp [next3, prev3] <;> tauto
  have hop : τ.openCarrier = σ.openCarrier := by
    ext x
    rw [mem_openCarrier_iff_baryCoord_pos, mem_openCarrier_iff_baryCoord_pos,
      forall_fin_three, forall_fin_three]
    obtain ⟨h0, h1, h2⟩ := hbary x
    rw [h0, h1, h2]
    fin_cases k <;> simp [next3, prev3] <;> tauto
  have hpow : ∀ x : Euc 2, triPower τ x = triPower σ x := fun x ↦ by
    rw [triPower_eq_norm_sq_sub_aff, triPower_eq_norm_sq_sub_aff]
    obtain ⟨h0, h1, h2⟩ := hbary x
    rw [h0, h1, h2]
    simp only [τ, mkPosSimplex, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rcases fin3_cases_or k with rfl | rfl | rfl <;> simp only [next3, prev3] <;> ring
  have hphi : triPhi τ = triPhi σ := by
    unfold triPhi
    have hdet_eq : det2 (σ.vertex (prev3 k) - σ.vertex (next3 k))
        (σ.vertex k - σ.vertex (next3 k)) =
        det2 (σ.vertex 1 - σ.vertex 0) (σ.vertex 2 - σ.vertex 0) := by
      rcases fin3_cases_or k with rfl | rfl | rfl <;> simp [next3, prev3, det2] <;> ring
    have hp_orig : 0 < det2 (σ.vertex 1 - σ.vertex 0) (σ.vertex 2 - σ.vertex 0) := by linarith
    have hvol : simplexVolume τ = simplexVolume σ := by
      rw [simplexVolume_eq_half_det2 τ hp, simplexVolume_eq_half_det2 σ hp_orig]
      simp only [τ, mkPosSimplex, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hdet_eq]
    rw [hvol]
    rcases fin3_cases_or k with rfl | rfl | rfl
    · simp only [τ, mkPosSimplex, next3, prev3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [norm_sub_rev (σ.vertex 1) (σ.vertex 0), norm_sub_rev (σ.vertex 2) (σ.vertex 0)]; ring
    · simp only [τ, mkPosSimplex, next3, prev3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      rw [norm_sub_rev (σ.vertex 2) (σ.vertex 0), norm_sub_rev (σ.vertex 2) (σ.vertex 1)]; ring
    · simp only [τ, mkPosSimplex, next3, prev3, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
  exact ⟨hcar, hop, hbary, hpow, hphi⟩

/-- Unfolding `σ₂` via `φ = sideUnfoldIso σ₁ σ₂ k₁ k₂` onto `mkPosSimplex C A D h2` preserves
carrier, open carrier, barycentric coordinates, `triPower`, and `triPhi`. -/
private theorem image_sideUnfoldIso_simplex (T : FlatTri3 P) (s : T.Cell × Fin 3) :
    let σ₁ := T.simplex s.1
    let σ₂ := T.simplex (T.twin s).1
    let k₁ := s.2
    let k₂ := (T.twin s).2
    let φ := sideUnfoldIso σ₁ σ₂ k₁ k₂
    let A := σ₁.vertex (next3 k₁)
    let C := σ₁.vertex (prev3 k₁)
    let D := φ (σ₂.vertex k₂)
    let h2 : 0 < det2 (A - C) (D - C) := (T.sideUnfoldIso_props s).2.2.2.2.2.2.1
    let τ := mkPosSimplex C A D h2
    τ.carrier = φ '' σ₂.carrier ∧ τ.openCarrier = φ '' σ₂.openCarrier ∧
    (∀ y : Euc 2,
      baryCoord τ 0 (φ y) = baryCoord σ₂ (next3 k₂) y ∧
      baryCoord τ 1 (φ y) = baryCoord σ₂ (prev3 k₂) y ∧
      baryCoord τ 2 (φ y) = baryCoord σ₂ k₂ y) ∧
    (∀ y : Euc 2, triPower τ (φ y) = triPower σ₂ y) ∧
    triPhi τ = triPhi σ₂ := by
  dsimp only
  set c₁ := s.1; set k₁ := s.2
  set c₂ := (T.twin s).1; set k₂ := (T.twin s).2
  set σ₁ := T.simplex c₁; set σ₂ := T.simplex c₂
  set φ := sideUnfoldIso σ₁ σ₂ k₁ k₂
  set φ_inv := sideUnfoldIso σ₂ σ₁ k₂ k₁
  set A := σ₁.vertex (next3 k₁); set C := σ₁.vertex (prev3 k₁); set D := φ (σ₂.vertex k₂)
  have hp := T.sideUnfoldIso_props s
  dsimp only at hp
  have hφ_inv_r : ∀ x, φ (φ_inv x) = x := hp.2.1
  have hφ_norm : ∀ y₁ y₂, ‖φ y₁ - φ y₂‖ = ‖y₁ - y₂‖ := hp.2.2.1
  have hA_eq : φ (σ₂.vertex (prev3 k₂)) = A := hp.2.2.2.2.1
  have hC_eq : φ (σ₂.vertex (next3 k₂)) = C := hp.2.2.2.2.2.1
  have h2 : 0 < det2 (A - C) (D - C) := hp.2.2.2.2.2.2.1
  set τ := mkPosSimplex C A D h2
  have hφ_aff3 : ∀ (a b c : ℝ) (u v w : Euc 2), a + b + c = 1 →
      φ (a • u + b • v + c • w) = a • φ u + b • φ v + c • φ w := by
    intro a b c u v w hsum
    let ww : Fin 3 → ℝ := ![a, b, c]
    let pts : Fin 3 → Euc 2 := ![u, v, w]
    have hww : ∑ i, ww i = 1 := by simpa [ww, Fin.sum_univ_three, add_assoc] using hsum
    have h1 : a • u + b • v + c • w = ∑ i, ww i • pts i := by
      simp [ww, pts, Fin.sum_univ_three]
    rw [h1]
    dsimp only [φ, sideUnfoldIso]
    rw [segIso_affine_sum _ _ _ _ _ _ hww]
    simp [ww, pts, Fin.sum_univ_three]
  have hbary : ∀ y : Euc 2,
      baryCoord τ 0 (φ y) = baryCoord σ₂ (next3 k₂) y ∧
      baryCoord τ 1 (φ y) = baryCoord σ₂ (prev3 k₂) y ∧
      baryCoord τ 2 (φ y) = baryCoord σ₂ k₂ y := fun y ↦ by
    set w : Fin 3 → ℝ := ![baryCoord σ₂ (next3 k₂) y, baryCoord σ₂ (prev3 k₂) y, baryCoord σ₂ k₂ y]
    have hsum : ∑ i : Fin 3, w i = 1 := by
      simp only [w, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact sum_baryCoord_side σ₂ k₂ y
    have hy_eq : w 0 • σ₂.vertex (next3 k₂) + w 1 • σ₂.vertex (prev3 k₂) +
        w 2 • σ₂.vertex k₂ = y := by
      simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exact (comb_baryCoord_side σ₂ k₂ y).symm
    have hcomb : ∑ i : Fin 3, w i • τ.vertex i = φ y := by
      have hsum' : w 0 + w 1 + w 2 = 1 := by
        simpa [Fin.sum_univ_three, add_assoc] using hsum
      have hφy := hφ_aff3 (w 0) (w 1) (w 2) (σ₂.vertex (next3 k₂))
        (σ₂.vertex (prev3 k₂)) (σ₂.vertex k₂) hsum'
      rw [hy_eq, hC_eq, hA_eq] at hφy
      simpa [τ, mkPosSimplex, Fin.sum_univ_three, add_assoc] using hφy.symm
    have huniq := baryCoord_eq_of_affineCombination τ hsum hcomb
    exact ⟨(huniq 0).symm, (huniq 1).symm, (huniq 2).symm⟩
  have hcar : τ.carrier = φ '' σ₂.carrier := by
    ext x
    constructor
    · intro hx
      refine ⟨φ_inv x, ?_, hφ_inv_r x⟩
      rw [mem_carrier_iff_baryCoord_nonneg, forall_fin_three]
      have hx' := (mem_carrier_iff_baryCoord_nonneg τ x).mp hx
      obtain ⟨h0, h1, h2⟩ := hbary (φ_inv x)
      rw [hφ_inv_r x] at h0 h1 h2
      have b0 := hx' 0; have b1 := hx' 1; have b2 := hx' 2
      rw [h0] at b0; rw [h1] at b1; rw [h2] at b2
      rcases fin3_cases_or k₂ with hk | hk | hk <;>
        (rw [hk] at b0 b1 b2
         simp only [next3, prev3] at b0 b1 b2
         exact ⟨by assumption, by assumption, by assumption⟩)
    · rintro ⟨y, hy, rfl⟩
      rw [mem_carrier_iff_baryCoord_nonneg, forall_fin_three]
      have hy' := (mem_carrier_iff_baryCoord_nonneg σ₂ y).mp hy
      obtain ⟨h0, h1, h2⟩ := hbary y
      rw [h0, h1, h2]
      exact ⟨hy' _, hy' _, hy' _⟩
  have hop : τ.openCarrier = φ '' σ₂.openCarrier := by
    ext x
    constructor
    · intro hx
      refine ⟨φ_inv x, ?_, hφ_inv_r x⟩
      rw [mem_openCarrier_iff_baryCoord_pos, forall_fin_three]
      have hx' := (mem_openCarrier_iff_baryCoord_pos τ x).mp hx
      obtain ⟨h0, h1, h2⟩ := hbary (φ_inv x)
      rw [hφ_inv_r x] at h0 h1 h2
      have b0 := hx' 0; have b1 := hx' 1; have b2 := hx' 2
      rw [h0] at b0; rw [h1] at b1; rw [h2] at b2
      rcases fin3_cases_or k₂ with hk | hk | hk <;>
        (rw [hk] at b0 b1 b2
         simp only [next3, prev3] at b0 b1 b2
         exact ⟨by assumption, by assumption, by assumption⟩)
    · rintro ⟨y, hy, rfl⟩
      rw [mem_openCarrier_iff_baryCoord_pos, forall_fin_three]
      have hy' := (mem_openCarrier_iff_baryCoord_pos σ₂ y).mp hy
      obtain ⟨h0, h1, h2⟩ := hbary y
      rw [h0, h1, h2]
      exact ⟨hy' _, hy' _, hy' _⟩
  have hpow : ∀ y : Euc 2, triPower τ (φ y) = triPower σ₂ y := fun y ↦ by
    unfold triPower
    obtain ⟨h0, h1, h2⟩ := hbary y
    rw [h0, h1, h2]
    simp only [τ, mkPosSimplex, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hn01 : ‖C - A‖ = ‖σ₂.vertex (next3 k₂) - σ₂.vertex (prev3 k₂)‖ := by
      rw [← hC_eq, ← hA_eq, hφ_norm]
    have hn02 : ‖C - D‖ = ‖σ₂.vertex (next3 k₂) - σ₂.vertex k₂‖ := by
      rw [← hC_eq, hφ_norm]
    have hn12 : ‖A - D‖ = ‖σ₂.vertex (prev3 k₂) - σ₂.vertex k₂‖ := by
      rw [← hA_eq, hφ_norm]
    rw [hn01, hn02, hn12]
    rcases fin3_cases_or k₂ with hk | hk | hk
    · rw [hk]; simp only [next3, prev3]
      rw [norm_sub_rev (σ₂.vertex 2) (σ₂.vertex 0),
        norm_sub_rev (σ₂.vertex 1) (σ₂.vertex 0)]; ring
    · rw [hk]; simp only [next3, prev3]
      rw [norm_sub_rev (σ₂.vertex 2) (σ₂.vertex 0), norm_sub_rev (σ₂.vertex 2) (σ₂.vertex 1)]; ring
    · rw [hk]; simp only [next3, prev3]
  have hphi : triPhi τ = triPhi σ₂ := by
    unfold triPhi
    have hdet_eq : det2 (A - C) (D - C) =
        det2 (σ₂.vertex 1 - σ₂.vertex 0) (σ₂.vertex 2 - σ₂.vertex 0) := by
      have hne₂ : prev3 k₂ ≠ next3 k₂ := (next3_ne_prev3 k₂).symm
      have hv₂ : σ₂.vertex (prev3 k₂) ≠ σ₂.vertex (next3 k₂) := σ₂.vertex_injective.ne hne₂
      have hlen : ‖σ₂.vertex (next3 k₂) - σ₂.vertex (prev3 k₂)‖ = ‖C - A‖ := by
        rw [norm_sub_rev (σ₂.vertex (next3 k₂)), ← T.twin_side_length s]
      have hd : det2 (A - C) (D - C) =
          det2 (σ₂.vertex (prev3 k₂) - σ₂.vertex (next3 k₂))
            (σ₂.vertex k₂ - σ₂.vertex (next3 k₂)) := by
        rw [← hA_eq, ← hC_eq]
        exact det2_segIso hv₂ hlen _ _ _
      rw [hd]
      rcases fin3_cases_or k₂ with hk | hk | hk <;> simp [hk, next3, prev3, det2] <;> ring
    have hvol : simplexVolume τ = simplexVolume σ₂ := by
      rw [simplexVolume_eq_half_det2 τ h2, simplexVolume_eq_half_det2 σ₂ (T.pos_orient c₂)]
      simp only [τ, mkPosSimplex, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hdet_eq]
    rw [hvol]
    have hn01 : ‖C - A‖ = ‖σ₂.vertex (next3 k₂) - σ₂.vertex (prev3 k₂)‖ := by
      rw [← hC_eq, ← hA_eq, hφ_norm]
    have hn02 : ‖C - D‖ = ‖σ₂.vertex (next3 k₂) - σ₂.vertex k₂‖ := by
      rw [← hC_eq, hφ_norm]
    have hn12 : ‖A - D‖ = ‖σ₂.vertex (prev3 k₂) - σ₂.vertex k₂‖ := by
      rw [← hA_eq, hφ_norm]
    simp only [τ, mkPosSimplex, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hn01, hn02, hn12]
    rcases fin3_cases_or k₂ with hk | hk | hk
    · rw [hk]; simp only [next3, prev3]
      rw [norm_sub_rev (σ₂.vertex 2) (σ₂.vertex 0),
        norm_sub_rev (σ₂.vertex 1) (σ₂.vertex 0)]; ring
    · rw [hk]; simp only [next3, prev3]
      rw [norm_sub_rev (σ₂.vertex 2) (σ₂.vertex 0), norm_sub_rev (σ₂.vertex 2) (σ₂.vertex 1)]; ring
    · rw [hk]; simp only [next3, prev3]
  exact ⟨hcar, hop, hbary, hpow, hphi⟩

/-- Any outer point `x ∈ (σ'_d).carrier \ Q_open` of a Lawson-flipped triangle reduces to an old
cell-point `(d_old, x_old)` with identical chart image AND identical vertex barycentric sums. -/
private theorem flip_outer_reduces_to_old (T : FlatTri3 P) (s : T.Cell × Fin 3)
    (_hnd : Real.pi < T.oppAngle s + T.oppAngle (T.twin s))
    (hA : 0 < det2 (sideUnfoldIso (T.simplex s.1) (T.simplex (T.twin s).1) s.2 (T.twin s).2
        ((T.simplex (T.twin s).1).vertex (T.twin s).2) - (T.simplex s.1).vertex (next3 s.2))
      ((T.simplex s.1).vertex s.2 - (T.simplex s.1).vertex (next3 s.2)))
    (hC : 0 < det2 ((T.simplex s.1).vertex s.2 - (T.simplex s.1).vertex (prev3 s.2))
      (sideUnfoldIso (T.simplex s.1) (T.simplex (T.twin s).1) s.2 (T.twin s).2
        ((T.simplex (T.twin s).1).vertex (T.twin s).2) - (T.simplex s.1).vertex (prev3 s.2)))
    {isFirst : Bool} {x : Euc 2} :
    let c₁ := s.1; let k₁ := s.2
    let c₂ := (T.twin s).1; let k₂ := (T.twin s).2
    let σ₁ := T.simplex c₁; let σ₂ := T.simplex c₂
    let φ := sideUnfoldIso σ₁ σ₂ k₁ k₂
    let U := sideUnfoldChart σ₁ σ₂ k₁ k₂ (T.chart c₁) (T.chart c₂)
    let A := σ₁.vertex (next3 k₁); let C := σ₁.vertex (prev3 k₁)
    let B := σ₁.vertex k₁; let D := φ (σ₂.vertex k₂)
    let σ_new := if isFirst then mkPosSimplex A D B hA else mkPosSimplex C B D hC
    let cv_new : Fin 3 → P.Vertex :=
      if isFirst then ![T.cellVertex c₁ (next3 k₁), T.cellVertex c₂ k₂, T.cellVertex c₁ k₁]
      else ![T.cellVertex c₁ (prev3 k₁), T.cellVertex c₁ k₁, T.cellVertex c₂ k₂]
    let Q_open := σ₁.openCarrier ∪ φ '' σ₂.openCarrier ∪ openSegment ℝ A C
    x ∈ σ_new.carrier → x ∉ Q_open →
    ∃ (c_old : T.Cell) (x_old : Euc 2),
      x_old ∈ (T.simplex c_old).carrier ∧
      U x = T.chart c_old x_old ∧
      (∀ v : P.Vertex,
        (∑ i ∈ Finset.univ.filter (fun i ↦ cv_new i = v), baryCoord σ_new i x) =
        (∑ j ∈ Finset.univ.filter (fun j ↦ T.cellVertex c_old j = v),
          baryCoord (T.simplex c_old) j x_old)) := by
  dsimp only
  set c₁ := s.1; set k₁ := s.2
  set c₂ := (T.twin s).1; set k₂ := (T.twin s).2
  set σ₁ := T.simplex c₁; set σ₂ := T.simplex c₂
  set φ := sideUnfoldIso σ₁ σ₂ k₁ k₂
  set φ_inv := sideUnfoldIso σ₂ σ₁ k₂ k₁
  set U := sideUnfoldChart σ₁ σ₂ k₁ k₂ (T.chart c₁) (T.chart c₂)
  set A := σ₁.vertex (next3 k₁); set C := σ₁.vertex (prev3 k₁)
  set B := σ₁.vertex k₁; set D := φ (σ₂.vertex k₂)
  have h1 : 0 < det2 (C - A) (B - A) := T.pos_orient_side c₁ k₁
  have hp := T.sideUnfoldIso_props s
  have hφA : φ (σ₂.vertex (prev3 k₂)) = A := hp.2.2.2.2.1
  have hφC : φ (σ₂.vertex (next3 k₂)) = C := hp.2.2.2.2.2.1
  have h2 : 0 < det2 (A - C) (D - C) := hp.2.2.2.2.2.2.1
  have hcyc := simplex_cyclic_eq σ₁ k₁ h1
  have himg := image_sideUnfoldIso_simplex T s
  have hq := quad_open_and_closed_eq h1 h2 hA hC
  have hQ_eq : (σ₁.openCarrier ∪ φ '' σ₂.openCarrier ∪ openSegment ℝ A C) =
      (mkPosSimplex A D B hA).openCarrier ∪ (mkPosSimplex C B D hC).openCarrier ∪
        openSegment ℝ B D := by
    rw [← hcyc.2.1, ← himg.2.1, hq.2]
  have hsum_filter : ∀ {α : Type} [DecidableEq α] (f1 f2 : Fin 3 → α) (w1 w2 : Fin 3 → ℝ)
      (a b : Fin 3) (ha : a ≠ b) (c : Fin 3) (hc1 : c ≠ a) (hc2 : c ≠ b)
      (a' b' : Fin 3) (ha' : a' ≠ b') (c' : Fin 3) (hc1' : c' ≠ a') (hc2' : c' ≠ b'),
      f1 a = f2 a' → f1 b = f2 b' → w1 a = w2 a' → w1 b = w2 b' → w1 c = 0 → w2 c' = 0 →
      ∀ v : α,
        (∑ i ∈ Finset.univ.filter (fun i ↦ f1 i = v), w1 i) =
        (∑ j ∈ Finset.univ.filter (fun j ↦ f2 j = v), w2 j) := by
    intro α _ f1 f2 w1 w2 a b ha c hc1 hc2 a' b' ha' c' hc1' hc2' hf1 hf2 hw1 hw2 hwc hwc' v
    have h1u : (Finset.univ : Finset (Fin 3)) = {a, b, c} := fin3_univ_eq_triple a b c ha hc1 hc2
    have h2u : (Finset.univ : Finset (Fin 3)) = {a', b', c'} :=
      fin3_univ_eq_triple a' b' c' ha' hc1' hc2'
    rw [Finset.sum_filter, Finset.sum_filter]
    conv_lhs => rw [h1u]
    conv_rhs => rw [h2u]
    have ha_not : a ∉ ({b, c} : Finset (Fin 3)) := by simp [ha, hc1.symm]
    have hb_not : b ∉ ({c} : Finset (Fin 3)) := by simp [hc2.symm]
    have ha'_not : a' ∉ ({b', c'} : Finset (Fin 3)) := by simp [ha', hc1'.symm]
    have hb'_not : b' ∉ ({c'} : Finset (Fin 3)) := by simp [hc2'.symm]
    rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not, Finset.sum_singleton,
      Finset.sum_insert ha'_not, Finset.sum_insert hb'_not, Finset.sum_singleton]
    simp only [hf1, hf2, hw1, hw2, hwc, hwc', ite_self, add_zero]
  intro hx hx_not
  rw [hQ_eq] at hx_not
  cases isFirst with
  | true =>
    simp only [ite_true] at hx ⊢
    set σ1' := mkPosSimplex A D B hA
    have hb := (mem_carrier_iff_baryCoord_nonneg σ1' x).mp hx
    have hsum := sum_baryCoord_eq_one σ1' x
    have hcomb := sum_baryCoord_smul_vertex σ1' x
    rw [Fin.sum_univ_three] at hsum hcomb
    have hv0 : σ1'.vertex 0 = A := rfl
    have hv1 : σ1'.vertex 1 = D := rfl
    have hv2 : σ1'.vertex 2 = B := rfl
    rw [hv0, hv1, hv2] at hcomb
    have hzero : baryCoord σ1' 1 x = 0 ∨ baryCoord σ1' 2 x = 0 := by
      by_contra hno; push Not at hno
      have hp1 : 0 < baryCoord σ1' 1 x := lt_of_le_of_ne (hb 1) (Ne.symm hno.1)
      have hp2 : 0 < baryCoord σ1' 2 x := lt_of_le_of_ne (hb 2) (Ne.symm hno.2)
      rcases eq_or_lt_of_le (hb 0) with h0 | h0
      · refine hx_not (Or.inr ⟨baryCoord σ1' 2 x, baryCoord σ1' 1 x, hp2, hp1, by linarith, ?_⟩)
        conv_rhs => rw [← hcomb]
        rw [← h0, zero_smul, zero_add, add_comm]
      · refine hx_not (Or.inl (Or.inl ((mem_openCarrier_iff_baryCoord_pos σ1' x).mpr ?_)))
        intro i; fin_cases i <;> assumption
    rcases hzero with hb1 | hb2
    · -- `x` lies on `A–B` (`σ₁` side `(next3 k₁, k₁)`!)
      have hx_eq : baryCoord σ1' 0 x • A + baryCoord σ1' 2 x • B = x := by
        conv_rhs => rw [← hcomb]
        rw [hb1, zero_smul, add_zero]
      have h02 : baryCoord σ1' 0 x + baryCoord σ1' 2 x = 1 := by linarith
      have hx_c1 : x ∈ σ₁.carrier := by
        rw [← hx_eq]
        exact σ₁.convex_carrier (σ₁.vertex_mem_carrier _) (σ₁.vertex_mem_carrier _)
          (hb 0) (hb 2) h02
      have hUx : U x = T.chart c₁ x := sideUnfoldChart_eq_first hx_c1
      -- Compute `baryCoord σ₁` of `x`:
      have h10 : baryCoord (mkPosSimplex A C B h1) 0 x = baryCoord σ1' 0 x ∧
          baryCoord (mkPosSimplex A C B h1) 1 x = 0 ∧
          baryCoord (mkPosSimplex A C B h1) 2 x = baryCoord σ1' 2 x := by
        set w : Fin 3 → ℝ := ![baryCoord σ1' 0 x, 0, baryCoord σ1' 2 x]
        have hw1 : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_three, h02]
        have hw2 : ∑ i, w i • (mkPosSimplex A C B h1).vertex i = x := by
          simpa [w, mkPosSimplex, Fin.sum_univ_three] using hx_eq
        have hu := baryCoord_eq_of_affineCombination (mkPosSimplex A C B h1) hw1 hw2
        exact ⟨(hu 0).symm, (hu 1).symm, (hu 2).symm⟩
      obtain ⟨hc0, hc1, hc2⟩ := hcyc.2.2.1 x
      refine ⟨c₁, x, hx_c1, hUx, fun v ↦ ?_⟩
      refine hsum_filter _ _ _ _ 0 2 (by decide) 1 (by decide) (by decide)
        (next3 k₁) k₁ (next3_ne_self k₁) (prev3 k₁)
        (next3_ne_prev3 k₁).symm (prev3_ne_self k₁)
        rfl rfl (by linarith) (by linarith) hb1 (by linarith) v
    · -- `x` lies on `A–D` (`φ '' σ₂` side `(prev3 k₂, k₂)`!)
      have hx_eq : baryCoord σ1' 0 x • A + baryCoord σ1' 1 x • D = x := by
        conv_rhs => rw [← hcomb]
        rw [hb2, zero_smul, add_zero]
      have h01 : baryCoord σ1' 0 x + baryCoord σ1' 1 x = 1 := by linarith
      set y := baryCoord σ1' 0 x • σ₂.vertex (prev3 k₂) + baryCoord σ1' 1 x • σ₂.vertex k₂
      have hy_c2 : y ∈ σ₂.carrier :=
        σ₂.convex_carrier (σ₂.vertex_mem_carrier _) (σ₂.vertex_mem_carrier _)
          (hb 0) (hb 1) h01
      have hφy : φ y = x := by
        have h1m : baryCoord σ1' 0 x = 1 - baryCoord σ1' 1 x := by linarith
        dsimp only [y, φ, sideUnfoldIso]
        rw [h1m, segIso_affine]
        change (1 - baryCoord σ1' 1 x) • φ (σ₂.vertex (prev3 k₂)) +
          baryCoord σ1' 1 x • D = x
        rw [hφA, ← h1m, hx_eq]
      have hUx : U x = T.chart c₂ y := by
        rw [← hφy]; exact T.sideUnfoldChart_eq_second s hy_c2
      have h20 : baryCoord (mkPosSimplex C A D h2) 0 x = 0 ∧
          baryCoord (mkPosSimplex C A D h2) 1 x = baryCoord σ1' 0 x ∧
          baryCoord (mkPosSimplex C A D h2) 2 x = baryCoord σ1' 1 x := by
        set w : Fin 3 → ℝ := ![0, baryCoord σ1' 0 x, baryCoord σ1' 1 x]
        have hw1 : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_three, h01]
        have hw2 : ∑ i, w i • (mkPosSimplex C A D h2).vertex i = x := by
          simpa [w, mkPosSimplex, Fin.sum_univ_three] using hx_eq
        have hu := baryCoord_eq_of_affineCombination (mkPosSimplex C A D h2) hw1 hw2
        exact ⟨(hu 0).symm, (hu 1).symm, (hu 2).symm⟩
      obtain ⟨hc0, hc1, hc2⟩ := himg.2.2.1 y
      change baryCoord (mkPosSimplex C A D h2) 0 (φ y) = baryCoord σ₂ (next3 k₂) y at hc0
      change baryCoord (mkPosSimplex C A D h2) 1 (φ y) = baryCoord σ₂ (prev3 k₂) y at hc1
      change baryCoord (mkPosSimplex C A D h2) 2 (φ y) = baryCoord σ₂ k₂ y at hc2
      rw [hφy] at hc0 hc1 hc2
      have htw := (T.twin_rev_endpoints s).1
      refine ⟨c₂, y, hy_c2, hUx, fun v ↦ ?_⟩
      refine hsum_filter _ _ _ _ 0 1 (by decide) 2 (by decide) (by decide)
        (prev3 k₂) k₂ (prev3_ne_self k₂) (next3 k₂)
        (next3_ne_prev3 k₂) (next3_ne_self k₂)
        htw rfl (by linarith) (by linarith) hb2 (by linarith) v
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hx ⊢
    set σ2' := mkPosSimplex C B D hC
    have hb := (mem_carrier_iff_baryCoord_nonneg σ2' x).mp hx
    have hsum := sum_baryCoord_eq_one σ2' x
    have hcomb := sum_baryCoord_smul_vertex σ2' x
    rw [Fin.sum_univ_three] at hsum hcomb
    have hv0 : σ2'.vertex 0 = C := rfl
    have hv1 : σ2'.vertex 1 = B := rfl
    have hv2 : σ2'.vertex 2 = D := rfl
    rw [hv0, hv1, hv2] at hcomb
    have hzero : baryCoord σ2' 1 x = 0 ∨ baryCoord σ2' 2 x = 0 := by
      by_contra hno; push Not at hno
      have hp1 : 0 < baryCoord σ2' 1 x := lt_of_le_of_ne (hb 1) (Ne.symm hno.1)
      have hp2 : 0 < baryCoord σ2' 2 x := lt_of_le_of_ne (hb 2) (Ne.symm hno.2)
      rcases eq_or_lt_of_le (hb 0) with h0 | h0
      · refine hx_not (Or.inr ⟨baryCoord σ2' 1 x, baryCoord σ2' 2 x, hp1, hp2, by linarith, ?_⟩)
        conv_rhs => rw [← hcomb]
        rw [← h0, zero_smul, zero_add]
      · refine hx_not (Or.inl (Or.inr ((mem_openCarrier_iff_baryCoord_pos σ2' x).mpr ?_)))
        intro i; fin_cases i <;> assumption
    rcases hzero with hb1 | hb2
    · -- `x` lies on `C–D` (`φ '' σ₂` side `(next3 k₂, k₂)`!)
      have hx_eq : baryCoord σ2' 0 x • C + baryCoord σ2' 2 x • D = x := by
        conv_rhs => rw [← hcomb]
        rw [hb1, zero_smul, add_zero]
      have h02 : baryCoord σ2' 0 x + baryCoord σ2' 2 x = 1 := by linarith
      set y := baryCoord σ2' 0 x • σ₂.vertex (next3 k₂) + baryCoord σ2' 2 x • σ₂.vertex k₂
      have hy_c2 : y ∈ σ₂.carrier :=
        σ₂.convex_carrier (σ₂.vertex_mem_carrier _) (σ₂.vertex_mem_carrier _)
          (hb 0) (hb 2) h02
      have hφy : φ y = x := by
        have h1m : baryCoord σ2' 0 x = 1 - baryCoord σ2' 2 x := by linarith
        dsimp only [y, φ, sideUnfoldIso]
        rw [h1m, segIso_affine]
        change (1 - baryCoord σ2' 2 x) • φ (σ₂.vertex (next3 k₂)) +
          baryCoord σ2' 2 x • D = x
        rw [hφC, ← h1m, hx_eq]
      have hUx : U x = T.chart c₂ y := by
        rw [← hφy]; exact T.sideUnfoldChart_eq_second s hy_c2
      have h20 : baryCoord (mkPosSimplex C A D h2) 0 x = baryCoord σ2' 0 x ∧
          baryCoord (mkPosSimplex C A D h2) 1 x = 0 ∧
          baryCoord (mkPosSimplex C A D h2) 2 x = baryCoord σ2' 2 x := by
        set w : Fin 3 → ℝ := ![baryCoord σ2' 0 x, 0, baryCoord σ2' 2 x]
        have hw1 : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_three, h02]
        have hw2 : ∑ i, w i • (mkPosSimplex C A D h2).vertex i = x := by
          simpa [w, mkPosSimplex, Fin.sum_univ_three] using hx_eq
        have hu := baryCoord_eq_of_affineCombination (mkPosSimplex C A D h2) hw1 hw2
        exact ⟨(hu 0).symm, (hu 1).symm, (hu 2).symm⟩
      obtain ⟨hc0, hc1, hc2⟩ := himg.2.2.1 y
      change baryCoord (mkPosSimplex C A D h2) 0 (φ y) = baryCoord σ₂ (next3 k₂) y at hc0
      change baryCoord (mkPosSimplex C A D h2) 1 (φ y) = baryCoord σ₂ (prev3 k₂) y at hc1
      change baryCoord (mkPosSimplex C A D h2) 2 (φ y) = baryCoord σ₂ k₂ y at hc2
      rw [hφy] at hc0 hc1 hc2
      have htw := (T.twin_rev_endpoints s).2
      refine ⟨c₂, y, hy_c2, hUx, fun v ↦ ?_⟩
      refine hsum_filter _ _ _ _ 0 2 (by decide) 1 (by decide) (by decide)
        (next3 k₂) k₂ (next3_ne_self k₂) (prev3 k₂)
        (next3_ne_prev3 k₂).symm (prev3_ne_self k₂)
        htw rfl (by linarith) (by linarith) hb1 (by linarith) v
    · -- `x` lies on `C–B` (`σ₁` side `(prev3 k₁, k₁)`!)
      have hx_eq : baryCoord σ2' 0 x • C + baryCoord σ2' 1 x • B = x := by
        conv_rhs => rw [← hcomb]
        rw [hb2, zero_smul, add_zero]
      have h01 : baryCoord σ2' 0 x + baryCoord σ2' 1 x = 1 := by linarith
      have hx_c1 : x ∈ σ₁.carrier := by
        rw [← hx_eq]
        exact σ₁.convex_carrier (σ₁.vertex_mem_carrier _) (σ₁.vertex_mem_carrier _)
          (hb 0) (hb 1) h01
      have hUx : U x = T.chart c₁ x := sideUnfoldChart_eq_first hx_c1
      have h10 : baryCoord (mkPosSimplex A C B h1) 0 x = 0 ∧
          baryCoord (mkPosSimplex A C B h1) 1 x = baryCoord σ2' 0 x ∧
          baryCoord (mkPosSimplex A C B h1) 2 x = baryCoord σ2' 1 x := by
        set w : Fin 3 → ℝ := ![0, baryCoord σ2' 0 x, baryCoord σ2' 1 x]
        have hw1 : ∑ i, w i = 1 := by simp [w, Fin.sum_univ_three, h01]
        have hw2 : ∑ i, w i • (mkPosSimplex A C B h1).vertex i = x := by
          simpa [w, mkPosSimplex, Fin.sum_univ_three] using hx_eq
        have hu := baryCoord_eq_of_affineCombination (mkPosSimplex A C B h1) hw1 hw2
        exact ⟨(hu 0).symm, (hu 1).symm, (hu 2).symm⟩
      obtain ⟨hc0, hc1, hc2⟩ := hcyc.2.2.1 x
      refine ⟨c₁, x, hx_c1, hUx, fun v ↦ ?_⟩
      refine hsum_filter _ _ _ _ 0 1 (by decide) 2 (by decide) (by decide)
        (prev3 k₁) k₁ (prev3_ne_self k₁) (next3 k₁)
        (next3_ne_prev3 k₁) (next3_ne_self k₁)
        rfl rfl (by linarith) (by linarith) hb2 (by linarith) v

/-- Unified local half-plane agreement on a ball around an open outer side point of a flipped
triangulation: expresses new-simplex membership and chart values via the cell-frame isometry `ψ`. -/
private theorem flip_side_local_agree (T : FlatTri3 P) (s : T.Cell × Fin 3)
    (hnd : Real.pi < T.oppAngle s + T.oppAngle (T.twin s))
    (hA : 0 < det2 (sideUnfoldIso (T.simplex s.1) (T.simplex (T.twin s).1) s.2 (T.twin s).2
        ((T.simplex (T.twin s).1).vertex (T.twin s).2) - (T.simplex s.1).vertex (next3 s.2))
      ((T.simplex s.1).vertex s.2 - (T.simplex s.1).vertex (next3 s.2)))
    (hC : 0 < det2 ((T.simplex s.1).vertex s.2 - (T.simplex s.1).vertex (prev3 s.2))
      (sideUnfoldIso (T.simplex s.1) (T.simplex (T.twin s).1) s.2 (T.twin s).2
        ((T.simplex (T.twin s).1).vertex (T.twin s).2) - (T.simplex s.1).vertex (prev3 s.2))) :
    let c₁ := s.1; let k₁ := s.2
    let c₂ := (T.twin s).1; let k₂ := (T.twin s).2
    let hne : c₁ ≠ c₂ := T.flip_cells_ne s hnd
    let σ₁ := T.simplex c₁; let σ₂ := T.simplex c₂
    let φ := sideUnfoldIso σ₁ σ₂ k₁ k₂
    let φ_inv := sideUnfoldIso σ₂ σ₁ k₂ k₁
    let U := sideUnfoldChart σ₁ σ₂ k₁ k₂ (T.chart c₁) (T.chart c₂)
    let A := σ₁.vertex (next3 k₁); let C := σ₁.vertex (prev3 k₁)
    let B := σ₁.vertex k₁; let D := φ (σ₂.vertex k₂)
    let σ' : T.Cell → EuclideanSimplex 3 := fun c ↦
      if c = c₁ then mkPosSimplex A D B hA
      else if c = c₂ then mkPosSimplex C B D hC
      else T.simplex c
    let chart' : T.Cell → Euc 2 → BoundaryPoint P := fun c ↦
      if c = c₁ ∨ c = c₂ then U else T.chart c
    let ρ := flipSidePerm T s hne
    let ψ : T.Cell × Fin 3 → Euc 2 → Euc 2 := fun z ↦
      if z = (c₁, 2) ∨ z = (c₂, 1) then φ_inv else id
    ∀ (z : T.Cell × Fin 3), z ≠ (c₁, 0) → z ≠ (c₂, 0) →
      (∀ x y, ‖ψ z x - ψ z y‖ = ‖x - y‖) ∧
      (∀ a b c, det2 (ψ z b - ψ z a) (ψ z c - ψ z a) = det2 (b - a) (c - a)) ∧
      ψ z ((σ' z.1).vertex (next3 z.2)) = (T.simplex (ρ.symm z).1).vertex (next3 (ρ.symm z).2) ∧
      ψ z ((σ' z.1).vertex (prev3 z.2)) = (T.simplex (ρ.symm z).1).vertex (prev3 (ρ.symm z).2) ∧
      (∀ t₀ ∈ Set.Ioo (0 : ℝ) 1,
        let x₀ := (1 - t₀) • (σ' z.1).vertex (next3 z.2) + t₀ • (σ' z.1).vertex (prev3 z.2)
        ∃ r > 0, ∀ x ∈ Metric.ball x₀ r,
          (x ∈ (σ' z.1).openCarrier ↔ ψ z x ∈ (T.simplex (ρ.symm z).1).openCarrier) ∧
          (x ∈ (σ' z.1).carrier ↔ ψ z x ∈ (T.simplex (ρ.symm z).1).carrier) ∧
          (x ∈ (σ' z.1).carrier → chart' z.1 x = T.chart (ρ.symm z).1 (ψ z x))) := by
  dsimp only
  set c₁ := s.1; set k₁ := s.2
  set c₂ := (T.twin s).1; set k₂ := (T.twin s).2
  have hne : c₁ ≠ c₂ := T.flip_cells_ne s hnd
  set σ₁ := T.simplex c₁; set σ₂ := T.simplex c₂
  set φ := sideUnfoldIso σ₁ σ₂ k₁ k₂; set φ_inv := sideUnfoldIso σ₂ σ₁ k₂ k₁
  set U := sideUnfoldChart σ₁ σ₂ k₁ k₂ (T.chart c₁) (T.chart c₂)
  set A := σ₁.vertex (next3 k₁); set C := σ₁.vertex (prev3 k₁)
  set B := σ₁.vertex k₁; set D := φ (σ₂.vertex k₂)
  have h1 : 0 < det2 (C - A) (B - A) := T.pos_orient_side c₁ k₁
  have hp := T.sideUnfoldIso_props s
  have hφA : φ (σ₂.vertex (prev3 k₂)) = A := hp.2.2.2.2.1
  have hφC : φ (σ₂.vertex (next3 k₂)) = C := hp.2.2.2.2.2.1
  have h2 : 0 < det2 (A - C) (D - C) := hp.2.2.2.2.2.2.1
  have hcyc := simplex_cyclic_eq σ₁ k₁ h1
  have himg := image_sideUnfoldIso_simplex T s
  have hdet_φ_inv : ∀ a b c : Euc 2,
      det2 (φ_inv b - φ_inv a) (φ_inv c - φ_inv a) = det2 (b - a) (c - a) := by
    intro a b c
    have hne₁ : prev3 k₁ ≠ next3 k₁ := (next3_ne_prev3 k₁).symm
    have hv₁ : σ₁.vertex (prev3 k₁) ≠ σ₁.vertex (next3 k₁) := σ₁.vertex_injective.ne hne₁
    have hlen : ‖σ₁.vertex (next3 k₁) - σ₁.vertex (prev3 k₁)‖ =
        ‖σ₂.vertex (prev3 k₂) - σ₂.vertex (next3 k₂)‖ := by
      rw [norm_sub_rev (σ₁.vertex (next3 k₁)), T.twin_side_length s]
    exact det2_segIso hv₁ hlen b a c
  have hφ_inv_φ : ∀ x : Euc 2, φ_inv (φ x) = x := hp.1
  have hφ_φ_inv : ∀ x : Euc 2, φ (φ_inv x) = x := hp.2.1
  have hlocal_side_agree :
      ∀ (u v w1 w2 : Euc 2) (hp1 : 0 < det2 (v - u) (w1 - u)) (hp2 : 0 < det2 (v - u) (w2 - u))
        (t₀ : ℝ), t₀ ∈ Set.Ioo (0 : ℝ) 1 →
        let x₀ := (1 - t₀) • u + t₀ • v
        ∃ r > 0, ∀ x ∈ Metric.ball x₀ r,
          (x ∈ (mkPosSimplex u v w1 hp1).openCarrier ↔
            x ∈ (mkPosSimplex u v w2 hp2).openCarrier) ∧
          (x ∈ (mkPosSimplex u v w1 hp1).carrier ↔
            x ∈ (mkPosSimplex u v w2 hp2).carrier) := by
    intro u v w1 w2 hp1 hp2 t₀ ht₀
    set x₀ := (1 - t₀) • u + t₀ • v
    set τ1 := mkPosSimplex u v w1 hp1
    set τ2 := mkPosSimplex u v w2 hp2
    have hx0_b : ∀ (τ : EuclideanSimplex 3),
        τ.vertex 0 = u → τ.vertex 1 = v →
        baryCoord τ 0 x₀ = 1 - t₀ ∧ baryCoord τ 1 x₀ = t₀ ∧ baryCoord τ 2 x₀ = 0 := by
      intro τ h0 h1'
      set ww : Fin 3 → ℝ := ![1 - t₀, t₀, 0]
      have hs1 : ∑ i, ww i = 1 := by simp [ww, Fin.sum_univ_three]
      have hs2 : ∑ i, ww i • τ.vertex i = x₀ := by
        simp [ww, Fin.sum_univ_three, h0, h1', x₀]
      have hu := baryCoord_eq_of_affineCombination τ hs1 hs2
      exact ⟨(hu 0).symm, (hu 1).symm, (hu 2).symm⟩
    have hopen : IsOpen {x : Euc 2 | 0 < baryCoord τ1 0 x ∧ 0 < baryCoord τ1 1 x ∧
        0 < baryCoord τ2 0 x ∧ 0 < baryCoord τ2 1 x} :=
      (isOpen_lt continuous_const (continuous_baryCoord τ1 0)).inter
        ((isOpen_lt continuous_const (continuous_baryCoord τ1 1)).inter
          ((isOpen_lt continuous_const (continuous_baryCoord τ2 0)).inter
            (isOpen_lt continuous_const (continuous_baryCoord τ2 1))))
    have hx0_in : x₀ ∈ {x : Euc 2 | 0 < baryCoord τ1 0 x ∧ 0 < baryCoord τ1 1 x ∧
        0 < baryCoord τ2 0 x ∧ 0 < baryCoord τ2 1 x} := by
      have b1 := hx0_b τ1 rfl rfl
      have b2 := hx0_b τ2 rfl rfl
      exact ⟨by linarith [ht₀.2], by linarith [ht₀.1], by linarith [ht₀.2], by linarith [ht₀.1]⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x₀ hx0_in
    refine ⟨r, hr, fun x hx ↦ ?_⟩
    obtain ⟨p10, p11, p20, p21⟩ := hball hx
    obtain ⟨_, _, b12⟩ := baryCoord_mkPosSimplex u v w1 hp1 x
    obtain ⟨_, _, b22⟩ := baryCoord_mkPosSimplex u v w2 hp2 x
    constructor
    · rw [mem_openCarrier_iff_baryCoord_pos, mem_openCarrier_iff_baryCoord_pos,
        forall_fin_three, forall_fin_three]
      dsimp only [τ1, τ2]
      rw [b12, b22, div_pos_iff_of_pos_right hp1, div_pos_iff_of_pos_right hp2]
      exact ⟨fun ⟨_, _, h⟩ ↦ ⟨p20, p21, h⟩, fun ⟨_, _, h⟩ ↦ ⟨p10, p11, h⟩⟩
    · rw [mem_carrier_iff_baryCoord_nonneg, mem_carrier_iff_baryCoord_nonneg,
        forall_fin_three, forall_fin_three]
      dsimp only [τ1, τ2]
      rw [b12, b22, div_nonneg_iff, div_nonneg_iff]
      refine ⟨fun ⟨_, _, h⟩ ↦ ⟨p20.le, p21.le, ?_⟩, fun ⟨_, _, h⟩ ↦ ⟨p10.le, p11.le, ?_⟩⟩
      · rcases h with ⟨hd, _⟩ | ⟨_, hneg⟩
        · exact Or.inl ⟨hd, hp2.le⟩
        · linarith
      · rcases h with ⟨hd, _⟩ | ⟨_, hneg⟩
        · exact Or.inl ⟨hd, hp1.le⟩
        · linarith
  intro ⟨c, j⟩ hz1 hz2
  by_cases hc1 : c = s.1
  · subst hc1
    have hj0 : j ≠ 0 := fun h ↦ hz1 (by rw [h])
    match j with
    | 0 => exact absurd rfl hj0
    | 1 =>
      have hρ : (flipSidePerm T s hne).symm (s.1, 1) = (s.1, prev3 k₁) := by
        simp [flipSidePerm, k₁]
      have hψ :
          (if (s.1, (1 : Fin 3)) = (c₁, 2) ∨ (s.1, (1 : Fin 3)) = (c₂, 1) then φ_inv else id) =
          id := by simp [c₁, c₂, hne]
      rw [hρ, hψ]
      have hnext : next3 (prev3 k₁) = k₁ := next3_prev3 k₁
      have hprev : prev3 (prev3 k₁) = next3 k₁ := prev3_prev3 k₁
      refine ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, ?_, ?_, fun t₀ ht₀ ↦ ?_⟩
      · simp only [ite_true, id_eq]; rw [hnext]; rfl
      · simp only [ite_true, id_eq]; rw [hprev]; rfl
      · have hp1 : 0 < det2 (A - B) (D - B) := by
          have : det2 (A - B) (D - B) = det2 (D - A) (B - A) := by simp [det2]; ring
          linarith
        have hp2 : 0 < det2 (A - B) (C - B) := by
          have : det2 (A - B) (C - B) = det2 (C - A) (B - A) := by simp [det2]; ring
          linarith
        obtain ⟨r, hr, hloc⟩ := hlocal_side_agree B A D C hp1 hp2 t₀ ht₀
        have heq1 := simplex_cyclic_eq (mkPosSimplex A D B hA) 1 (by
          simp only [mkPosSimplex, next3, prev3, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]; exact hp1)
        have heq2 := simplex_cyclic_eq σ₁ (prev3 k₁) (by
          rw [hnext, hprev]; exact hp2)
        refine ⟨r, hr, fun x hx ↦ ?_⟩
        simp only [ite_true, id_eq] at hx ⊢
        obtain ⟨hop, hcar⟩ := hloc x (by simpa [next3, prev3, mkPosSimplex, B, A] using hx)
        have hcar1 : (mkPosSimplex B A D hp1).carrier = (mkPosSimplex A D B hA).carrier := heq1.1
        have hop1 : (mkPosSimplex B A D hp1).openCarrier = (mkPosSimplex A D B hA).openCarrier :=
          heq1.2.1
        have hcar2 : (mkPosSimplex B A C hp2).carrier = σ₁.carrier := by
          simpa [hnext, hprev, A, B, C] using heq2.1
        have hop2 : (mkPosSimplex B A C hp2).openCarrier = σ₁.openCarrier := by
          simpa [hnext, hprev, A, B, C] using heq2.2.1
        change (x ∈ (mkPosSimplex A D B hA).openCarrier ↔ x ∈ σ₁.openCarrier) ∧
          (x ∈ (mkPosSimplex A D B hA).carrier ↔ x ∈ σ₁.carrier) ∧
          (x ∈ (mkPosSimplex A D B hA).carrier → U x = T.chart c₁ x)
        rw [← hcar1, ← hop1, ← hcar2, ← hop2]
        exact ⟨hop, hcar, fun hx' ↦ sideUnfoldChart_eq_first (hcar2 ▸ hcar.mp hx')⟩
    | 2 =>
      have hρ : (flipSidePerm T s hne).symm (s.1, 2) = (c₂, next3 k₂) := by
        simp [flipSidePerm, c₂, k₂]
      have hψ :
          (if (s.1, (2 : Fin 3)) = (c₁, 2) ∨ (s.1, (2 : Fin 3)) = (c₂, 1) then φ_inv else id) =
          φ_inv := by simp [c₁]
      rw [hρ, hψ]
      have hnext : next3 (next3 k₂) = prev3 k₂ := next3_next3 k₂
      have hprev : prev3 (next3 k₂) = k₂ := prev3_next3 k₂
      refine ⟨hp.2.2.2.1, hdet_φ_inv, ?_, ?_, fun t₀ ht₀ ↦ ?_⟩
      · simp only [ite_true]; rw [hnext]
        change φ_inv A = σ₂.vertex (prev3 k₂)
        rw [← hφA, hφ_inv_φ]
      · simp only [ite_true]; rw [hprev]
        change φ_inv D = σ₂.vertex k₂
        exact hφ_inv_φ _
      · have hp2 : 0 < det2 (D - A) (C - A) := by
          have : det2 (D - A) (C - A) = det2 (A - C) (D - C) := by simp [det2]; ring
          linarith
        obtain ⟨r, hr, hloc⟩ := hlocal_side_agree A D B C hA hp2 t₀ ht₀
        have heq2 := simplex_cyclic_eq (mkPosSimplex C A D h2) 0 (by
          simp only [mkPosSimplex, next3, prev3, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]; exact hp2)
        refine ⟨r, hr, fun x hx ↦ ?_⟩
        simp only [ite_true] at hx ⊢
        obtain ⟨hop, hcar⟩ := hloc x (by simpa [next3, prev3, mkPosSimplex, A, D] using hx)
        have hcar2 : (mkPosSimplex A D C hp2).carrier = φ '' σ₂.carrier := by
          have h1' : (mkPosSimplex A D C hp2).carrier = (mkPosSimplex C A D h2).carrier := by
            simpa [mkPosSimplex, next3, prev3] using heq2.1
          rw [h1', himg.1]
        have hop2 : (mkPosSimplex A D C hp2).openCarrier = φ '' σ₂.openCarrier := by
          have h1' : (mkPosSimplex A D C hp2).openCarrier = (mkPosSimplex C A D h2).openCarrier :=
              by
            simpa [mkPosSimplex, next3, prev3] using heq2.2.1
          rw [h1', himg.2.1]
        have hmem_c : φ_inv x ∈ σ₂.carrier ↔ x ∈ φ '' σ₂.carrier :=
          ⟨fun h ↦ ⟨φ_inv x, h, hφ_φ_inv x⟩, fun ⟨y, hy, hxy⟩ ↦ by rw [← hxy, hφ_inv_φ]; exact hy⟩
        have hmem_o : φ_inv x ∈ σ₂.openCarrier ↔ x ∈ φ '' σ₂.openCarrier :=
          ⟨fun h ↦ ⟨φ_inv x, h, hφ_φ_inv x⟩, fun ⟨y, hy, hxy⟩ ↦ by rw [← hxy, hφ_inv_φ]; exact hy⟩
        change (x ∈ (mkPosSimplex A D B hA).openCarrier ↔ φ_inv x ∈ σ₂.openCarrier) ∧
          (x ∈ (mkPosSimplex A D B hA).carrier ↔ φ_inv x ∈ σ₂.carrier) ∧
          (x ∈ (mkPosSimplex A D B hA).carrier → U x = T.chart c₂ (φ_inv x))
        rw [hmem_o, hmem_c, ← hop2, ← hcar2]
        refine ⟨hop, hcar, fun hx' ↦ ?_⟩
        have hy : φ_inv x ∈ σ₂.carrier := hmem_c.mpr (hcar2 ▸ hcar.mp hx')
        have hsec : U (φ (φ_inv x)) = T.chart c₂ (φ_inv x) := T.sideUnfoldChart_eq_second s hy
        rwa [hφ_φ_inv x] at hsec
  · by_cases hc2 : c = (T.twin s).1
    · subst hc2
      have hj0 : j ≠ 0 := fun h ↦ hz2 (by rw [h])
      match j with
      | 0 => exact absurd rfl hj0
      | 1 =>
        have hρ : (flipSidePerm T s hne).symm ((T.twin s).1, 1) = ((T.twin s).1, prev3 k₂) := by
          simp [flipSidePerm, k₂, hc1]
        have hψ : (if ((T.twin s).1, (1 : Fin 3)) = (c₁, 2) ∨ ((T.twin s).1, (1 : Fin 3)) = (c₂, 1)
            then φ_inv else id) = φ_inv := by simp [c₂]
        rw [hρ, hψ]
        have hnext : next3 (prev3 k₂) = k₂ := next3_prev3 k₂
        have hprev : prev3 (prev3 k₂) = next3 k₂ := prev3_prev3 k₂
        refine ⟨hp.2.2.2.1, hdet_φ_inv, ?_, ?_, fun t₀ ht₀ ↦ ?_⟩
        · simp only [hc1, ite_false, ite_true]; rw [hnext]
          change φ_inv D = σ₂.vertex k₂
          exact hφ_inv_φ _
        · simp only [hc1, ite_false, ite_true]; rw [hprev]
          change φ_inv C = σ₂.vertex (next3 k₂)
          rw [← hφC, hφ_inv_φ]
        · have hp1 : 0 < det2 (C - D) (B - D) := by
            have : det2 (C - D) (B - D) = det2 (B - C) (D - C) := by simp [det2]; ring
            linarith
          have hp2 : 0 < det2 (C - D) (A - D) := by
            have : det2 (C - D) (A - D) = det2 (A - C) (D - C) := by simp [det2]; ring
            linarith
          obtain ⟨r, hr, hloc⟩ := hlocal_side_agree D C B A hp1 hp2 t₀ ht₀
          have heq1 := simplex_cyclic_eq (mkPosSimplex C B D hC) 1 (by
            simp only [mkPosSimplex, next3, prev3, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]; exact hp1)
          have heq2 := simplex_cyclic_eq (mkPosSimplex C A D h2) 1 (by
            simp only [mkPosSimplex, next3, prev3, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]; exact hp2)
          refine ⟨r, hr, fun x hx ↦ ?_⟩
          simp only [hc1, ite_false, ite_true, or_true] at hx ⊢
          obtain ⟨hop, hcar⟩ := hloc x
            (by simpa [next3, prev3, mkPosSimplex, D, C] using hx)
          have hcar1 : (mkPosSimplex D C B hp1).carrier = (mkPosSimplex C B D hC).carrier := by
            simpa [mkPosSimplex, next3, prev3] using heq1.1
          have hop1 : (mkPosSimplex D C B hp1).openCarrier = (mkPosSimplex C B D hC).openCarrier :=
              by
            simpa [mkPosSimplex, next3, prev3] using heq1.2.1
          have hcar2 : (mkPosSimplex D C A hp2).carrier = φ '' σ₂.carrier := by
            have h1' : (mkPosSimplex D C A hp2).carrier = (mkPosSimplex C A D h2).carrier := by
              simpa [mkPosSimplex, next3, prev3] using heq2.1
            rw [h1', himg.1]
          have hop2 : (mkPosSimplex D C A hp2).openCarrier = φ '' σ₂.openCarrier := by
            have h1' : (mkPosSimplex D C A hp2).openCarrier =
                (mkPosSimplex C A D h2).openCarrier := by
              simpa [mkPosSimplex, next3, prev3] using heq2.2.1
            rw [h1', himg.2.1]
          have hmem_c : φ_inv x ∈ σ₂.carrier ↔ x ∈ φ '' σ₂.carrier :=
            ⟨fun h ↦ ⟨φ_inv x, h, hφ_φ_inv x⟩, fun ⟨y, hy, hxy⟩ ↦ by rw [← hxy, hφ_inv_φ]; exact hy⟩
          have hmem_o : φ_inv x ∈ σ₂.openCarrier ↔ x ∈ φ '' σ₂.openCarrier :=
            ⟨fun h ↦ ⟨φ_inv x, h, hφ_φ_inv x⟩, fun ⟨y, hy, hxy⟩ ↦ by rw [← hxy, hφ_inv_φ]; exact hy⟩
          change (x ∈ (mkPosSimplex C B D hC).openCarrier ↔ φ_inv x ∈ σ₂.openCarrier) ∧
            (x ∈ (mkPosSimplex C B D hC).carrier ↔ φ_inv x ∈ σ₂.carrier) ∧
            (x ∈ (mkPosSimplex C B D hC).carrier → U x = T.chart c₂ (φ_inv x))
          rw [hmem_o, hmem_c, ← hop1, ← hcar1, ← hop2, ← hcar2]
          refine ⟨hop, hcar, fun hx' ↦ ?_⟩
          have hy : φ_inv x ∈ σ₂.carrier := hmem_c.mpr (hcar2 ▸ hcar.mp hx')
          have hsec : U (φ (φ_inv x)) = T.chart c₂ (φ_inv x) := T.sideUnfoldChart_eq_second s hy
          rwa [hφ_φ_inv x] at hsec
      | 2 =>
        have hρ : (flipSidePerm T s hne).symm ((T.twin s).1, 2) = (s.1, next3 k₁) := by
          simp [flipSidePerm, k₁, hc1]
        have hψ : (if ((T.twin s).1, (2 : Fin 3)) = (c₁, 2) ∨ ((T.twin s).1, (2 : Fin 3)) = (c₂, 1)
            then φ_inv else id) = id := by simp [c₁, c₂, hc1]
        rw [hρ, hψ]
        have hnext : next3 (next3 k₁) = prev3 k₁ := next3_next3 k₁
        have hprev : prev3 (next3 k₁) = k₁ := prev3_next3 k₁
        refine ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, ?_, ?_, fun t₀ ht₀ ↦ ?_⟩
        · simp only [hc1, ite_false, ite_true, id_eq]; rw [hnext]; rfl
        · simp only [hc1, ite_false, ite_true, id_eq]; rw [hprev]; rfl
        · have hp2 : 0 < det2 (B - C) (A - C) := by
            have : det2 (B - C) (A - C) = det2 (C - A) (B - A) := by simp [det2]; ring
            linarith
          obtain ⟨r, hr, hloc⟩ := hlocal_side_agree C B D A hC hp2 t₀ ht₀
          have heq2 := simplex_cyclic_eq σ₁ (next3 k₁) (by
            rw [hnext, hprev]; exact hp2)
          refine ⟨r, hr, fun x hx ↦ ?_⟩
          simp only [hc1, ite_false, ite_true, or_true, id_eq] at hx ⊢
          obtain ⟨hop, hcar⟩ := hloc x
            (by simpa [next3, prev3, mkPosSimplex, C, B] using hx)
          have hcar2 : (mkPosSimplex C B A hp2).carrier = σ₁.carrier := by
            simpa [hnext, hprev, A, B, C] using heq2.1
          have hop2 : (mkPosSimplex C B A hp2).openCarrier = σ₁.openCarrier := by
            simpa [hnext, hprev, A, B, C] using heq2.2.1
          change (x ∈ (mkPosSimplex C B D hC).openCarrier ↔ x ∈ σ₁.openCarrier) ∧
            (x ∈ (mkPosSimplex C B D hC).carrier ↔ x ∈ σ₁.carrier) ∧
            (x ∈ (mkPosSimplex C B D hC).carrier → U x = T.chart c₁ x)
          rw [← hcar2, ← hop2]
          exact ⟨hop, hcar, fun hx' ↦ sideUnfoldChart_eq_first (hcar2 ▸ hcar.mp hx')⟩
    · have hρ : (flipSidePerm T s hne).symm (c, j) = (c, j) := by
        simp [flipSidePerm, hc1, hc2]
      have hψ : (if (c, j) = (c₁, 2) ∨ (c, j) = (c₂, 1) then φ_inv else id) = id := by
        simp [c₁, c₂, hc1, hc2]
      rw [hρ, hψ]
      refine ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl, by simp [hc1, hc2], by simp [hc1, hc2],
        fun _ _ ↦ ⟨1, one_pos, fun _ _ ↦ by simp [hc1, hc2]⟩⟩

/-- Local side isometry of the flipped triangulation `T.flip s hnd`, extracted as a standalone
theorem to keep `FlatTri3.flip` compact and well within the default heartbeat budget. -/
private theorem flip_chart_localIsometry_side (T : FlatTri3 P) (s : T.Cell × Fin 3)
    (hnd : Real.pi < T.oppAngle s + T.oppAngle (T.twin s)) :
    let c₁ := s.1; let k₁ := s.2
    let c₂ := (T.twin s).1; let k₂ := (T.twin s).2
    let hne : c₁ ≠ c₂ := T.flip_cells_ne s hnd
    let σ₁ := T.simplex c₁; let σ₂ := T.simplex c₂
    let φ := sideUnfoldIso σ₁ σ₂ k₁ k₂
    let U := sideUnfoldChart σ₁ σ₂ k₁ k₂ (T.chart c₁) (T.chart c₂)
    let A := σ₁.vertex (next3 k₁); let C := σ₁.vertex (prev3 k₁)
    let B := σ₁.vertex k₁; let D := φ (σ₂.vertex k₂)
    let hqp := T.unfoldChart_quad_props s hnd
    let σ' : T.Cell → EuclideanSimplex 3 := fun c ↦
      if c = c₁ then mkPosSimplex A D B hqp.1.1
      else if c = c₂ then mkPosSimplex C B D hqp.1.2
      else T.simplex c
    let chart' : T.Cell → Euc 2 → BoundaryPoint P := fun c ↦
      if c = c₁ ∨ c = c₂ then U else T.chart c
    let ρ := flipSidePerm T s hne
    let twin' : T.Cell × Fin 3 → T.Cell × Fin 3 := fun z ↦ ρ (T.twin (ρ.symm z))
    ∀ (z : T.Cell × Fin 3) (t₀ : ℝ), t₀ ∈ Set.Ioo (0 : ℝ) 1 →
      let w := twin' z
      let x₀ := (1 - t₀) • (σ' z.1).vertex (next3 z.2) + t₀ • (σ' z.1).vertex (prev3 z.2)
      ∃ r > 0,
        Metric.ball x₀ r ⊆ (σ' z.1).openCarrier ∪
          sideUnfoldIso (σ' z.1) (σ' w.1) z.2 w.2 '' (σ' w.1).openCarrier ∪
          openSegment ℝ ((σ' z.1).vertex (next3 z.2)) ((σ' z.1).vertex (prev3 z.2)) ∧
        (∀ x ∈ Metric.ball x₀ r, ∀ y ∈ Metric.ball x₀ r,
          dist (sideUnfoldChart (σ' z.1) (σ' w.1) z.2 w.2 (chart' z.1) (chart' w.1) x)
               (sideUnfoldChart (σ' z.1) (σ' w.1) z.2 w.2 (chart' z.1) (chart' w.1) y) =
            dist x y) ∧
        Metric.ball (sideUnfoldChart (σ' z.1) (σ' w.1) z.2 w.2 (chart' z.1) (chart' w.1) x₀) r ⊆
          sideUnfoldChart (σ' z.1) (σ' w.1) z.2 w.2 (chart' z.1)
            (chart' w.1) '' Metric.ball x₀ r := by
  dsimp only
  let c₁ := s.1
  let k₁ := s.2
  let c₂ := (T.twin s).1
  let k₂ := (T.twin s).2
  let hne : c₁ ≠ c₂ := T.flip_cells_ne s hnd
  let σ₁ := T.simplex c₁
  let σ₂ := T.simplex c₂
  let φ := sideUnfoldIso σ₁ σ₂ k₁ k₂
  let φ_inv := sideUnfoldIso σ₂ σ₁ k₂ k₁
  let U := sideUnfoldChart σ₁ σ₂ k₁ k₂ (T.chart c₁) (T.chart c₂)
  let A := σ₁.vertex (next3 k₁)
  let C := σ₁.vertex (prev3 k₁)
  let B := σ₁.vertex k₁
  let D := φ (σ₂.vertex k₂)
  let hqp := T.unfoldChart_quad_props s hnd
  let hA : 0 < det2 (D - A) (B - A) := hqp.1.1
  let hC : 0 < det2 (B - C) (D - C) := hqp.1.2
  let σ₁' := mkPosSimplex A D B hA
  let σ₂' := mkPosSimplex C B D hC
  let σ' : T.Cell → EuclideanSimplex 3 := fun c ↦
    if c = c₁ then σ₁' else if c = c₂ then σ₂' else T.simplex c
  let chart' : T.Cell → Euc 2 → BoundaryPoint P := fun c ↦
    if c = c₁ ∨ c = c₂ then U else T.chart c
  let ρ := flipSidePerm T s hne
  let twin' : T.Cell × Fin 3 → T.Cell × Fin 3 := fun z ↦ ρ (T.twin (ρ.symm z))
  have h1 : 0 < det2 (C - A) (B - A) := T.pos_orient_side c₁ k₁
  have hp := T.sideUnfoldIso_props s
  have h2 : 0 < det2 (A - C) (D - C) := hp.2.2.2.2.2.2.1
  have hcyc := simplex_cyclic_eq σ₁ k₁ h1
  have himg := image_sideUnfoldIso_simplex T s
  have hq := quad_open_and_closed_eq h1 h2 hA hC
  have hQ_op : σ₁'.openCarrier ∪ σ₂'.openCarrier ∪ openSegment ℝ B D =
      σ₁.openCarrier ∪ φ '' σ₂.openCarrier ∪ openSegment ℝ A C := by
    rw [← hq.2, hcyc.2.1, himg.2.1]
  have htw_inv : ∀ z, twin' (twin' z) = z := fun z ↦ by
    dsimp only [twin']; rw [Equiv.symm_apply_apply, T.twin_involutive, Equiv.apply_symm_apply]
  have htw_c1 : twin' (c₁, 0) = (c₂, 0) := by
    dsimp only [twin', ρ, flipSidePerm]; simp [c₁, c₂, hne.symm]
  have htw_c2 : twin' (c₂, 0) = (c₁, 0) := by
    have h1 := T.twin_involutive s
    dsimp only [twin', ρ, flipSidePerm]; simp [c₁, c₂, hne.symm, h1]
  let ψ_of : T.Cell × Fin 3 → Euc 2 → Euc 2 := fun z ↦
    if z = (c₁, 2) ∨ z = (c₂, 1) then φ_inv else id
  have hagree : ∀ (z : T.Cell × Fin 3), z ≠ (c₁, 0) → z ≠ (c₂, 0) →
      (∀ x y : Euc 2, ‖ψ_of z x - ψ_of z y‖ = ‖x - y‖) ∧
      (∀ a b c : Euc 2, det2 (ψ_of z b - ψ_of z a) (ψ_of z c - ψ_of z a) = det2 (b - a) (c - a)) ∧
      ψ_of z ((σ' z.1).vertex (next3 z.2)) = (T.simplex (ρ.symm z).1).vertex (next3 (ρ.symm z).2) ∧
      ψ_of z ((σ' z.1).vertex (prev3 z.2)) = (T.simplex (ρ.symm z).1).vertex (prev3 (ρ.symm z).2) ∧
      (∀ t₀ ∈ Set.Ioo (0 : ℝ) 1,
        let x₀ := (1 - t₀) • (σ' z.1).vertex (next3 z.2) + t₀ • (σ' z.1).vertex (prev3 z.2)
        ∃ r > 0, ∀ x ∈ Metric.ball x₀ r,
          (x ∈ (σ' z.1).openCarrier ↔ ψ_of z x ∈ (T.simplex (ρ.symm z).1).openCarrier) ∧
          (x ∈ (σ' z.1).carrier ↔ ψ_of z x ∈ (T.simplex (ρ.symm z).1).carrier) ∧
          (x ∈ (σ' z.1).carrier → chart' z.1 x = T.chart (ρ.symm z).1 (ψ_of z x))) :=
    flip_side_local_agree T s hnd hA hC
  intro z t₀ ht₀
  change ∃ r > 0,
    Metric.ball ((1 - t₀) • (σ' z.1).vertex (next3 z.2) + t₀ • (σ' z.1).vertex (prev3 z.2)) r ⊆
      (σ' z.1).openCarrier ∪
        sideUnfoldIso (σ' z.1) (σ' (twin' z).1) z.2 (twin' z).2 '' (σ' (twin' z).1).openCarrier ∪
        openSegment ℝ ((σ' z.1).vertex (next3 z.2)) ((σ' z.1).vertex (prev3 z.2)) ∧
    (∀ x ∈ Metric.ball
      ((1 - t₀) • (σ' z.1).vertex (next3 z.2) + t₀ • (σ' z.1).vertex (prev3 z.2)) r,
      ∀ y ∈ Metric.ball
        ((1 - t₀) • (σ' z.1).vertex (next3 z.2) + t₀ • (σ' z.1).vertex (prev3 z.2)) r,
        dist
          (sideUnfoldChart (σ' z.1) (σ' (twin' z).1) z.2 (twin' z).2 (chart' z.1)
          (chart' (twin' z).1) x)
             (sideUnfoldChart (σ' z.1) (σ' (twin' z).1) z.2 (twin' z).2 (chart' z.1)
               (chart' (twin' z).1) y) =
          dist x y) ∧
    Metric.ball
      (sideUnfoldChart (σ' z.1) (σ' (twin' z).1) z.2 (twin' z).2 (chart' z.1) (chart' (twin' z).1)
      ((1 - t₀) • (σ' z.1).vertex (next3 z.2) + t₀ • (σ' z.1).vertex (prev3 z.2))) r ⊆
      sideUnfoldChart (σ' z.1) (σ' (twin' z).1) z.2 (twin' z).2 (chart' z.1) (chart' (twin' z).1) ''
        Metric.ball ((1 - t₀) • (σ' z.1).vertex (next3 z.2) + t₀ • (σ' z.1).vertex (prev3 z.2)) r
  by_cases hz1 : z = (c₁, 0)
  · subst hz1
    rw [htw_c1]
    simp only [σ', chart', true_or, ite_true, hne.symm, ite_false, or_true]
    have hφ_id : ∀ y : Euc 2, sideUnfoldIso σ₁' σ₂' 0 0 y = y := fun y ↦ by
      have hne' : D ≠ B := σ₁'.vertex_injective.ne (by decide : (1 : Fin 3) ≠ 2)
      change segIso D B D B y = y
      exact segIso_self hne' y
    have hφ_inv_id : ∀ y : Euc 2, sideUnfoldIso σ₂' σ₁' 0 0 y = y := fun y ↦ by
      have hne' : B ≠ D := σ₁'.vertex_injective.ne (by decide : (2 : Fin 3) ≠ 1)
      change segIso B D B D y = y
      exact segIso_self hne' y
    have hU_eq : ∀ x, sideUnfoldChart σ₁' σ₂' 0 0 U U x = U x := fun x ↦ by
      dsimp only [sideUnfoldChart]; split_ifs <;> simp [hφ_inv_id]
    set x₀ := (1 - t₀) • σ₁'.vertex (next3 0) + t₀ • σ₁'.vertex (prev3 0)
    have hx₀_seg : x₀ ∈ openSegment ℝ B D :=
      ⟨t₀, 1 - t₀, ht₀.1, sub_pos.mpr ht₀.2, by ring, by
        dsimp only [x₀, σ₁', mkPosSimplex, next3, prev3, Matrix.cons_val_one, Matrix.cons_val]
        abel⟩
    obtain ⟨r, hr, hball, hiso, hsurj⟩ := hqp.2.2.1 x₀ (hQ_op ▸ Or.inr hx₀_seg)
    refine ⟨r, hr, ?_, fun x hx y hy ↦ by rw [hU_eq, hU_eq]; exact hiso x hx y hy,
      fun p hp ↦ by
        rw [hU_eq] at hp
        obtain ⟨y, hy, rfl⟩ := hsurj hp
        exact ⟨y, hy, hU_eq y⟩⟩
    have hset : σ₁'.openCarrier ∪ sideUnfoldIso σ₁' σ₂' 0 0 '' σ₂'.openCarrier ∪
        openSegment ℝ (σ₁'.vertex (next3 0)) (σ₁'.vertex (prev3 0)) =
        σ₁'.openCarrier ∪ σ₂'.openCarrier ∪ openSegment ℝ B D := by
      have him : sideUnfoldIso σ₁' σ₂' 0 0 '' σ₂'.openCarrier = σ₂'.openCarrier := by
        ext x; simp [hφ_id]
      have hv1 : σ₁'.vertex (next3 0) = D := rfl
      have hv2 : σ₁'.vertex (prev3 0) = B := rfl
      rw [him, hv1, hv2, openSegment_symm ℝ D B]
    rw [hset, hQ_op]; exact hball
  · by_cases hz2 : z = (c₂, 0)
    · subst hz2
      rw [htw_c2]
      simp only [σ', chart', true_or, ite_true, hne.symm, ite_false, or_true]
      have hφ_id : ∀ y : Euc 2, sideUnfoldIso σ₂' σ₁' 0 0 y = y := fun y ↦ by
        have hne' : B ≠ D := σ₁'.vertex_injective.ne (by decide : (2 : Fin 3) ≠ 1)
        change segIso B D B D y = y
        exact segIso_self hne' y
      have hφ_inv_id : ∀ y : Euc 2, sideUnfoldIso σ₁' σ₂' 0 0 y = y := fun y ↦ by
        have hne' : D ≠ B := σ₁'.vertex_injective.ne (by decide : (1 : Fin 3) ≠ 2)
        change segIso D B D B y = y
        exact segIso_self hne' y
      have hU_eq : ∀ x, sideUnfoldChart σ₂' σ₁' 0 0 U U x = U x := fun x ↦ by
        dsimp only [sideUnfoldChart]; split_ifs <;> simp [hφ_inv_id]
      set x₀ := (1 - t₀) • σ₂'.vertex (next3 0) + t₀ • σ₂'.vertex (prev3 0)
      have hx₀_seg : x₀ ∈ openSegment ℝ B D :=
        ⟨1 - t₀, t₀, sub_pos.mpr ht₀.2, ht₀.1, by ring, by
          simp [x₀, σ₂', mkPosSimplex, next3, prev3]⟩
      obtain ⟨r, hr, hball, hiso, hsurj⟩ := hqp.2.2.1 x₀ (hQ_op ▸ Or.inr hx₀_seg)
      refine ⟨r, hr, ?_, fun x hx y hy ↦ by rw [hU_eq, hU_eq]; exact hiso x hx y hy,
        fun p hp ↦ by
          rw [hU_eq] at hp
          obtain ⟨y, hy, rfl⟩ := hsurj hp
          exact ⟨y, hy, hU_eq y⟩⟩
      have hset : σ₂'.openCarrier ∪ sideUnfoldIso σ₂' σ₁' 0 0 '' σ₁'.openCarrier ∪
          openSegment ℝ (σ₂'.vertex (next3 0)) (σ₂'.vertex (prev3 0)) =
          σ₁'.openCarrier ∪ σ₂'.openCarrier ∪ openSegment ℝ B D := by
        have him : sideUnfoldIso σ₂' σ₁' 0 0 '' σ₁'.openCarrier = σ₁'.openCarrier := by
          ext x; simp [hφ_id]
        have hv1 : σ₂'.vertex (next3 0) = B := rfl
        have hv2 : σ₂'.vertex (prev3 0) = D := rfl
        rw [him, Set.union_comm σ₂'.openCarrier σ₁'.openCarrier, hv1, hv2]
      rw [hset, hQ_op]; exact hball
    · set w := twin' z
      have hw1 : w ≠ (c₁, 0) := fun h ↦ by
        have h2 := congrArg twin' h; rw [htw_inv, htw_c1] at h2; exact hz2 h2
      have hw2 : w ≠ (c₂, 0) := fun h ↦ by
        have h2 := congrArg twin' h; rw [htw_inv, htw_c2] at h2; exact hz1 h2
      set z_old := ρ.symm z
      have hw_old : ρ.symm w = T.twin z_old := Equiv.symm_apply_apply ρ _
      let ψ_z_inv : Euc 2 → Euc 2 := if z = (c₁, 2) ∨ z = (c₂, 1) then φ else id
      let ψ_w_inv : Euc 2 → Euc 2 := if w = (c₁, 2) ∨ w = (c₂, 1) then φ else id
      have hφ_lr' : ∀ x, φ (φ_inv x) = x := hp.2.1
      have hφ_rl' : ∀ x, φ_inv (φ x) = x := hp.1
      have hψz_lr : ∀ x, ψ_z_inv (ψ_of z x) = x := fun x ↦ by
        dsimp only [ψ_z_inv, ψ_of]; split_ifs <;> simp [hφ_lr']
      have hψz_rl : ∀ x, ψ_of z (ψ_z_inv x) = x := fun x ↦ by
        dsimp only [ψ_z_inv, ψ_of]; split_ifs <;> simp [hφ_rl']
      have hψw_lr : ∀ x, ψ_w_inv (ψ_of w x) = x := fun x ↦ by
        dsimp only [ψ_w_inv, ψ_of]; split_ifs <;> simp [hφ_lr']
      have hψw_rl : ∀ x, ψ_of w (ψ_w_inv x) = x := fun x ↦ by
        dsimp only [ψ_w_inv, ψ_of]; split_ifs <;> simp [hφ_rl']
      obtain ⟨hiz, hdz, hzn, hzp, hloc_z⟩ := hagree z hz1 hz2
      obtain ⟨hiw, hdw, hwn, hwp, hloc_w⟩ := hagree w hw1 hw2
      rw [hw_old] at hwn hwp hloc_w
      set φ_new := sideUnfoldIso (σ' z.1) (σ' w.1) z.2 w.2
      set φ_new_inv := sideUnfoldIso (σ' w.1) (σ' z.1) w.2 z.2
      set φ_old := sideUnfoldIso (T.simplex z_old.1) (T.simplex (T.twin z_old).1)
        z_old.2 (T.twin z_old).2
      set φ_old_inv := sideUnfoldIso (T.simplex (T.twin z_old).1) (T.simplex z_old.1)
        (T.twin z_old).2 z_old.2
      have hne_w : (σ' w.1).vertex (prev3 w.2) ≠ (σ' w.1).vertex (next3 w.2) :=
        (σ' w.1).vertex_injective.ne (next3_ne_prev3 w.2).symm
      have hne_z : (σ' z.1).vertex (prev3 z.2) ≠ (σ' z.1).vertex (next3 z.2) :=
        (σ' z.1).vertex_injective.ne (next3_ne_prev3 z.2).symm
      have hpop := T.sideUnfoldIso_props z_old
      have hpop_l : ∀ x, φ_old_inv (φ_old x) = x := hpop.1
      have hpop_r : ∀ x, φ_old (φ_old_inv x) = x := hpop.2.1
      have hpop_i : ∀ x y, ‖φ_old x - φ_old y‖ = ‖x - y‖ := hpop.2.2.1
      have hpop_ii : ∀ x y, ‖φ_old_inv x - φ_old_inv y‖ = ‖x - y‖ := hpop.2.2.2.1
      have hpop_n : φ_old ((T.simplex (T.twin z_old).1).vertex (prev3 (T.twin z_old).2)) =
          (T.simplex z_old.1).vertex (next3 z_old.2) := hpop.2.2.2.2.1
      have hpop_p : φ_old ((T.simplex (T.twin z_old).1).vertex (next3 (T.twin z_old).2)) =
          (T.simplex z_old.1).vertex (prev3 z_old.2) := hpop.2.2.2.2.2.1
      have hconj : ∀ y : Euc 2, ψ_of z (φ_new y) = φ_old (ψ_of w y) := fun y ↦ by
        have hf : ∀ u v, ‖ψ_z_inv (φ_old (ψ_of w u)) - ψ_z_inv (φ_old (ψ_of w v))‖ = ‖u - v‖ := by
          intro u v
          have hiz' : ∀ a b, ‖ψ_z_inv a - ψ_z_inv b‖ = ‖a - b‖ := fun a b ↦ by
            rw [← hiz (ψ_z_inv a) (ψ_z_inv b), hψz_rl, hψz_rl]
          rw [hiz', hpop_i, hiw]
        have hfd : ∀ a b c, det2 (ψ_z_inv (φ_old (ψ_of w b)) - ψ_z_inv (φ_old (ψ_of w a)))
            (ψ_z_inv (φ_old (ψ_of w c)) - ψ_z_inv (φ_old (ψ_of w a))) = det2 (b - a) (c - a) := by
          intro a b c
          have hdz' : ∀ u v r, det2 (ψ_z_inv v - ψ_z_inv u) (ψ_z_inv r - ψ_z_inv u) =
              det2 (v - u) (r - u) := fun u v r ↦ by
            rw [← hdz (ψ_z_inv u) (ψ_z_inv v) (ψ_z_inv r), hψz_rl, hψz_rl, hψz_rl]
          have hne_wo : (T.simplex (T.twin z_old).1).vertex (prev3 (T.twin z_old).2) ≠
              (T.simplex (T.twin z_old).1).vertex (next3 (T.twin z_old).2) :=
            (T.simplex (T.twin z_old).1).vertex_injective.ne (next3_ne_prev3 _).symm
          have hlo : ‖(T.simplex (T.twin z_old).1).vertex (next3 (T.twin z_old).2) -
              (T.simplex (T.twin z_old).1).vertex (prev3 (T.twin z_old).2)‖ =
              ‖(T.simplex z_old.1).vertex (prev3 z_old.2) -
                (T.simplex z_old.1).vertex (next3 z_old.2)‖ := by
            rw [norm_sub_rev ((T.simplex _).vertex (next3 _)), ← T.twin_side_length z_old]
          rw [hdz']
          dsimp only [φ_old, sideUnfoldIso]
          rw [det2_segIso hne_wo hlo (ψ_of w b) (ψ_of w a) (ψ_of w c), hdw]
        have hleft : ψ_z_inv (φ_old (ψ_of w ((σ' w.1).vertex (prev3 w.2)))) =
            (σ' z.1).vertex (next3 z.2) := by
          rw [hwp, hpop_n, ← hzn, hψz_lr]
        have hright : ψ_z_inv (φ_old (ψ_of w ((σ' w.1).vertex (next3 w.2)))) =
            (σ' z.1).vertex (prev3 z.2) := by
          rw [hwn, hpop_p, ← hzp, hψz_lr]
        have heq : ψ_z_inv (φ_old (ψ_of w y)) = φ_new y := by
          have h := eq_segIso_of_isometry_det2 hf hfd hne_w y
          rwa [hleft, hright] at h
        calc ψ_of z (φ_new y)
            = ψ_of z (ψ_z_inv (φ_old (ψ_of w y))) := congrArg (ψ_of z) heq.symm
          _ = φ_old (ψ_of w y) := hψz_rl _
      have hconj_inv : ∀ x : Euc 2, ψ_of w (φ_new_inv x) = φ_old_inv (ψ_of z x) := fun x ↦ by
        have hne_wo : (T.simplex z_old.1).vertex (prev3 z_old.2) ≠
            (T.simplex z_old.1).vertex (next3 z_old.2) :=
          (T.simplex z_old.1).vertex_injective.ne (next3_ne_prev3 z_old.2).symm
        have hlo : ‖(T.simplex z_old.1).vertex (next3 z_old.2) -
            (T.simplex z_old.1).vertex (prev3 z_old.2)‖ =
            ‖(T.simplex (T.twin z_old).1).vertex (prev3 (T.twin z_old).2) -
              (T.simplex (T.twin z_old).1).vertex (next3 (T.twin z_old).2)‖ := by
          rw [norm_sub_rev, T.twin_side_length z_old]
        have hf : ∀ u v, ‖ψ_w_inv (φ_old_inv (ψ_of z u)) - ψ_w_inv (φ_old_inv (ψ_of z v))‖ =
            ‖u - v‖ := by
          intro u v
          have hiw' : ∀ a b, ‖ψ_w_inv a - ψ_w_inv b‖ = ‖a - b‖ := fun a b ↦ by
            rw [← hiw (ψ_w_inv a) (ψ_w_inv b), hψw_rl, hψw_rl]
          rw [hiw', hpop_ii, hiz]
        have hfd : ∀ a b c, det2 (ψ_w_inv (φ_old_inv (ψ_of z b)) - ψ_w_inv (φ_old_inv (ψ_of z a)))
            (ψ_w_inv (φ_old_inv (ψ_of z c)) - ψ_w_inv (φ_old_inv (ψ_of z a))) =
              det2 (b - a) (c - a) := by
          intro a b c
          have hdw' : ∀ u v r, det2 (ψ_w_inv v - ψ_w_inv u) (ψ_w_inv r - ψ_w_inv u) =
              det2 (v - u) (r - u) := fun u v r ↦ by
            rw [← hdw (ψ_w_inv u) (ψ_w_inv v) (ψ_w_inv r), hψw_rl, hψw_rl, hψw_rl]
          rw [hdw']
          dsimp only [φ_old_inv, sideUnfoldIso]
          rw [det2_segIso hne_wo hlo (ψ_of z b) (ψ_of z a) (ψ_of z c), hdz]
        have hleft : ψ_w_inv (φ_old_inv (ψ_of z ((σ' z.1).vertex (prev3 z.2)))) =
            (σ' w.1).vertex (next3 w.2) := by
          rw [hzp, ← hpop_p, hpop_l, ← hwn, hψw_lr]
        have hright : ψ_w_inv (φ_old_inv (ψ_of z ((σ' z.1).vertex (next3 z.2)))) =
            (σ' w.1).vertex (prev3 w.2) := by
          rw [hzn, ← hpop_n, hpop_l, ← hwp, hψw_lr]
        have heq : ψ_w_inv (φ_old_inv (ψ_of z x)) = φ_new_inv x := by
          have h := eq_segIso_of_isometry_det2 hf hfd hne_z x
          rwa [hleft, hright] at h
        calc ψ_of w (φ_new_inv x)
            = ψ_of w (ψ_w_inv (φ_old_inv (ψ_of z x))) := congrArg (ψ_of w) heq.symm
          _ = φ_old_inv (ψ_of z x) := hψw_rl _
      have hφ_lr : ∀ x, φ_new (φ_new_inv x) = x := fun x ↦ by
        have := hconj (φ_new_inv x)
        rw [hconj_inv, hpop_r] at this
        have := congrArg ψ_z_inv this
        rwa [hψz_lr, hψz_lr] at this
      set x₀ := (1 - t₀) • (σ' z.1).vertex (next3 z.2) + t₀ • (σ' z.1).vertex (prev3 z.2)
      set x₀_old := (1 - t₀) • (T.simplex z_old.1).vertex (next3 z_old.2) +
        t₀ • (T.simplex z_old.1).vertex (prev3 z_old.2)
      have hψz_x₀ : ψ_of z x₀ = x₀_old := by
        dsimp only [ψ_of, x₀, x₀_old] at hzn hzp ⊢
        split_ifs with hz_sp
        · simp only [hz_sp, ↓reduceIte] at hzn hzp
          dsimp only [φ_inv, sideUnfoldIso] at hzn hzp ⊢
          rw [segIso_affine, hzn, hzp]
        · simp only [hz_sp, ↓reduceIte, id_eq] at hzn hzp ⊢
          rw [← hzn, ← hzp]
      have ht₀' : 1 - t₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht₀.2, by linarith [ht₀.1]⟩
      set U_new := sideUnfoldChart (σ' z.1) (σ' w.1) z.2 w.2 (chart' z.1) (chart' w.1)
      set U_old := sideUnfoldChart (T.simplex z_old.1) (T.simplex (T.twin z_old).1)
        z_old.2 (T.twin z_old).2 (T.chart z_old.1) (T.chart (T.twin z_old).1)
      obtain ⟨r_old, hr_old, hball_old, hiso_old, hsurj_old⟩ :=
        T.chart_localIsometry_side z_old t₀ ht₀
      change Metric.ball x₀_old r_old ⊆ (T.simplex z_old.1).openCarrier ∪
        φ_old '' (T.simplex (T.twin z_old).1).openCarrier ∪
        openSegment ℝ ((T.simplex z_old.1).vertex (next3 z_old.2))
          ((T.simplex z_old.1).vertex (prev3 z_old.2)) at hball_old
      change ∀ x ∈ Metric.ball x₀_old r_old, ∀ y ∈ Metric.ball x₀_old r_old,
        dist (U_old x) (U_old y) = dist x y at hiso_old
      change Metric.ball (U_old x₀_old) r_old ⊆ U_old '' Metric.ball x₀_old r_old at hsurj_old
      obtain ⟨r1, hr1, hloc1⟩ := hloc_z t₀ ht₀
      obtain ⟨r2, hr2, hloc2⟩ := hloc_w (1 - t₀) ht₀'
      set y₀ := (1 - (1 - t₀)) • (σ' w.1).vertex (next3 w.2) +
        (1 - t₀) • (σ' w.1).vertex (prev3 w.2)
      have hφ_y₀ : φ_new_inv x₀ = y₀ := by
        have h1 : ψ_of w (φ_new_inv x₀) = ψ_of w y₀ := by
          rw [hconj_inv, hψz_x₀]
          have hy₀_aff : ψ_of w y₀ = (1 - (1 - t₀)) •
              (T.simplex (T.twin z_old).1).vertex (next3 (T.twin z_old).2) +
              (1 - t₀) • (T.simplex (T.twin z_old).1).vertex (prev3 (T.twin z_old).2) := by
            dsimp only [ψ_of, y₀] at hwn hwp ⊢
            split_ifs with hw_sp
            · simp only [hw_sp, ↓reduceIte] at hwn hwp
              dsimp only [φ_inv, sideUnfoldIso] at hwn hwp ⊢
              rw [segIso_affine, hwn, hwp]
            · simp only [hw_sp, ↓reduceIte, id_eq] at hwn hwp ⊢
              rw [← hwn, ← hwp]
          rw [hy₀_aff, sub_sub_cancel, ← hpop_l (t₀ • _ + (1 - t₀) • _)]
          have hφ_aff : φ_old
              ((1 - t₀) • (T.simplex (T.twin z_old).1).vertex (prev3 (T.twin z_old).2) +
              t₀ • (T.simplex (T.twin z_old).1).vertex (next3 (T.twin z_old).2)) = x₀_old := by
            dsimp only [φ_old, sideUnfoldIso, x₀_old]
            rw [segIso_affine]
            change (1 - t₀) • φ_old ((T.simplex (T.twin z_old).1).vertex (prev3 (T.twin z_old).2)) +
              t₀ • φ_old ((T.simplex (T.twin z_old).1).vertex (next3 (T.twin z_old).2)) = _
            rw [hpop_n, hpop_p]
          rw [add_comm (t₀ • _), hφ_aff]
        have := congrArg ψ_w_inv h1
        rwa [hψw_lr, hψw_lr] at this
      have hnorm_φinv : ∀ a b, ‖φ_new_inv a - φ_new_inv b‖ = ‖a - b‖ := fun a b ↦ by
        rw [← hiw, hconj_inv, hconj_inv, hpop_ii, hiz]
      set r := min r_old (min r1 r2)
      have hr : 0 < r := lt_min hr_old (lt_min hr1 hr2)
      have hball_to_old : ∀ x ∈ Metric.ball x₀ r, ψ_of z x ∈ Metric.ball x₀_old r_old := by
        intro x hx
        rw [Metric.mem_ball, dist_eq_norm, ← hψz_x₀, hiz]
        exact (Metric.mem_ball.mp hx).trans_le (min_le_left _ _)
      have hball_to_y₀ : ∀ x ∈ Metric.ball x₀ r, φ_new_inv x ∈ Metric.ball y₀ r2 := by
        intro x hx
        rw [Metric.mem_ball, dist_eq_norm, ← hφ_y₀, hnorm_φinv]
        exact (Metric.mem_ball.mp hx).trans_le ((min_le_right _ _).trans (min_le_right _ _))
      have hU_match : ∀ x ∈ Metric.ball x₀ r, U_new x = U_old (ψ_of z x) := by
        intro x hx
        have hx1 : x ∈ Metric.ball x₀ r1 :=
          Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx
        have h1 := hloc1 x hx1
        have h2 := hloc2 (φ_new_inv x) (hball_to_y₀ x hx)
        dsimp only [U_new, U_old, sideUnfoldChart]
        by_cases hmem : x ∈ (σ' z.1).carrier
        · have hmem' : ψ_of z x ∈ (T.simplex z_old.1).carrier := h1.2.1.mp hmem
          simp only [hmem, hmem', ↓reduceIte]
          exact h1.2.2 hmem
        · have hnmem' : ψ_of z x ∉ (T.simplex z_old.1).carrier := fun hm ↦ hmem (h1.2.1.mpr hm)
          simp only [hmem, hnmem', ↓reduceIte]
          change chart' w.1 (φ_new_inv x) = T.chart (T.twin z_old).1 (φ_old_inv (ψ_of z x))
          rw [← hconj_inv]
          have hx_old_in := hball_old (hball_to_old x hx)
          have hφ_in : φ_old_inv (ψ_of z x) ∈ (T.simplex (T.twin z_old).1).carrier := by
            rcases hx_old_in with (ho1 | ⟨y2, hy2, hyeq⟩) | hseg
            · exact absurd ((T.simplex z_old.1).openCarrier_subset_carrier ho1) hnmem'
            · rw [← hyeq, hpop_l]
              exact (T.simplex (T.twin z_old).1).openCarrier_subset_carrier hy2
            · exact absurd ((T.simplex z_old.1).convex_carrier.segment_subset
                ((T.simplex z_old.1).vertex_mem_carrier _)
                ((T.simplex z_old.1).vertex_mem_carrier _)
                (openSegment_subset_segment ℝ _ _ hseg)) hnmem'
          rw [← hconj_inv] at hφ_in
          exact h2.2.2 (h2.2.1.mpr hφ_in)
      refine ⟨r, hr, ?_, ?_, ?_⟩
      · intro x hx
        change x ∈ Metric.ball x₀ r at hx
        have hx1 : x ∈ Metric.ball x₀ r1 :=
          Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hx
        have h1 := hloc1 x hx1
        have h2 := hloc2 (φ_new_inv x) (hball_to_y₀ x hx)
        rcases hball_old (hball_to_old x hx) with (ho1 | ⟨y2, hy2, hyeq⟩) | hseg
        · exact Or.inl (Or.inl (h1.1.mpr ho1))
        · refine Or.inl (Or.inr ⟨φ_new_inv x, ?_, hφ_lr x⟩)
          refine h2.1.mpr ?_
          rw [hconj_inv, ← hyeq, hpop_l]; exact hy2
        · refine Or.inr ?_
          rcases hseg with ⟨a, b, ha, hb, hab, heq⟩
          refine ⟨a, b, ha, hb, hab, ?_⟩
          have hψ_seg : ψ_of z (a • (σ' z.1).vertex (next3 z.2) +
              b • (σ' z.1).vertex (prev3 z.2)) = ψ_of z x := by
            rw [← heq]
            have ha_eq : a = 1 - b := by linarith
            dsimp only [ψ_of] at hzn hzp ⊢
            split_ifs with hz_sp
            · simp only [hz_sp, ↓reduceIte] at hzn hzp
              dsimp only [φ_inv, sideUnfoldIso] at hzn hzp ⊢
              rw [ha_eq, segIso_affine, ← ha_eq, hzn, hzp]
            · simp only [hz_sp, ↓reduceIte, id_eq] at hzn hzp ⊢
              rw [← hzn, ← hzp]
          have := congrArg ψ_z_inv hψ_seg
          rwa [hψz_lr, hψz_lr] at this
      · intro x hx y hy
        change x ∈ Metric.ball x₀ r at hx
        change y ∈ Metric.ball x₀ r at hy
        rw [hU_match x hx, hU_match y hy,
          hiso_old (ψ_of z x) (hball_to_old x hx) (ψ_of z y) (hball_to_old y hy),
          dist_eq_norm, dist_eq_norm, hiz]
      · intro p hp
        change p ∈ Metric.ball (U_new x₀) r at hp
        have hUx0 : U_new x₀ = U_old x₀_old := by
          rw [hU_match x₀ (Metric.mem_ball_self hr), hψz_x₀]
        rw [hUx0] at hp
        obtain ⟨y_old, hy_old, rfl⟩ :=
          hsurj_old (Metric.ball_subset_ball (min_le_left _ _) hp)
        have hy_r : ψ_z_inv y_old ∈ Metric.ball x₀ r := by
          rw [Metric.mem_ball, dist_eq_norm, ← hiz, hψz_rl, hψz_x₀, ← dist_eq_norm,
            ← hiso_old y_old hy_old x₀_old (Metric.mem_ball_self hr_old)]
          exact hp
        exact ⟨ψ_z_inv y_old, hy_r, by rw [hU_match _ hy_r, hψz_rl]⟩

/-- Execute a single intrinsic Lawson edge flip across a non-Delaunay side `s` of `T : FlatTri3 P`,
producing a new `FlatTri3 P` with the exact same `Cell` type and all flat-cone invariants intact. -/
private def FlatTri3.flip (T : FlatTri3 P) (s : T.Cell × Fin 3)
    (hnd : Real.pi < T.oppAngle s + T.oppAngle (T.twin s)) : FlatTri3 P :=
  let c₁ := s.1
  let k₁ := s.2
  let c₂ := (T.twin s).1
  let k₂ := (T.twin s).2
  let hne : c₁ ≠ c₂ := T.flip_cells_ne s hnd
  let σ₁ := T.simplex c₁
  let σ₂ := T.simplex c₂
  let φ := sideUnfoldIso σ₁ σ₂ k₁ k₂
  let φ_inv := sideUnfoldIso σ₂ σ₁ k₂ k₁
  let U := sideUnfoldChart σ₁ σ₂ k₁ k₂ (T.chart c₁) (T.chart c₂)
  let A := σ₁.vertex (next3 k₁)
  let C := σ₁.vertex (prev3 k₁)
  let B := σ₁.vertex k₁
  let D := φ (σ₂.vertex k₂)
  let hqp := T.unfoldChart_quad_props s hnd
  let hA : 0 < det2 (D - A) (B - A) := hqp.1.1
  let hC : 0 < det2 (B - C) (D - C) := hqp.1.2
  let σ₁' := mkPosSimplex A D B hA
  let σ₂' := mkPosSimplex C B D hC
  let σ' : T.Cell → EuclideanSimplex 3 := fun c ↦
    if c = c₁ then σ₁' else if c = c₂ then σ₂' else T.simplex c
  let cv' : T.Cell → Fin 3 → P.Vertex := fun c ↦
    if c = c₁ then ![T.cellVertex c₁ (next3 k₁), T.cellVertex c₂ k₂, T.cellVertex c₁ k₁]
    else if c = c₂ then ![T.cellVertex c₁ (prev3 k₁), T.cellVertex c₁ k₁, T.cellVertex c₂ k₂]
    else T.cellVertex c
  let chart' : T.Cell → Euc 2 → BoundaryPoint P := fun c ↦
    if c = c₁ ∨ c = c₂ then U else T.chart c
  let ρ := flipSidePerm T s hne
  let twin' : T.Cell × Fin 3 → T.Cell × Fin 3 := fun z ↦
    ρ (T.twin (ρ.symm z))
  have htw_inv : ∀ z, twin' (twin' z) = z := fun z ↦ by
    dsimp only [twin']; rw [Equiv.symm_apply_apply, T.twin_involutive, Equiv.apply_symm_apply]
  have htw_c1 : twin' (c₁, 0) = (c₂, 0) := by
    dsimp only [twin', ρ, flipSidePerm]; simp [c₁, c₂, hne.symm]
  have htw_c2 : twin' (c₂, 0) = (c₁, 0) := by
    have h1 := T.twin_involutive s
    dsimp only [twin', ρ, flipSidePerm]; simp [c₁, c₂, hne.symm, h1]
  have h1 : 0 < det2 (C - A) (B - A) := T.pos_orient_side c₁ k₁
  have hp := T.sideUnfoldIso_props s
  have hφA : φ (σ₂.vertex (prev3 k₂)) = A := hp.2.2.2.2.1
  have hφC : φ (σ₂.vertex (next3 k₂)) = C := hp.2.2.2.2.2.1
  have h2 : 0 < det2 (A - C) (D - C) := hp.2.2.2.2.2.2.1
  have hcyc := simplex_cyclic_eq σ₁ k₁ h1
  have himg := image_sideUnfoldIso_simplex T s
  have hq := quad_open_and_closed_eq h1 h2 hA hC
  have hQ_car : σ₁'.carrier ∪ σ₂'.carrier = σ₁.carrier ∪ φ '' σ₂.carrier := by
    rw [← hq.1, hcyc.1, himg.1]
  have hQ_op : σ₁'.openCarrier ∪ σ₂'.openCarrier ∪ openSegment ℝ B D =
      σ₁.openCarrier ∪ φ '' σ₂.openCarrier ∪ openSegment ℝ A C := by
    rw [← hq.2, hcyc.2.1, himg.2.1]
  have hU_A : U A = vertexBoundaryPoint P (by decide) (T.cellVertex c₁ (next3 k₁)) :=
    (sideUnfoldChart_eq_first (σ₁.vertex_mem_carrier _)).trans (T.chart_vertex _ _)
  have hU_C : U C = vertexBoundaryPoint P (by decide) (T.cellVertex c₁ (prev3 k₁)) :=
    (sideUnfoldChart_eq_first (σ₁.vertex_mem_carrier _)).trans (T.chart_vertex _ _)
  have hU_B : U B = vertexBoundaryPoint P (by decide) (T.cellVertex c₁ k₁) :=
    (sideUnfoldChart_eq_first (σ₁.vertex_mem_carrier _)).trans (T.chart_vertex _ _)
  have hU_D : U D = vertexBoundaryPoint P (by decide) (T.cellVertex c₂ k₂) := by
    dsimp only [U, D, φ]
    rw [T.sideUnfoldChart_eq_second s (σ₂.vertex_mem_carrier _), T.chart_vertex]
  let ψ_of : T.Cell × Fin 3 → Euc 2 → Euc 2 := fun z ↦
    if z = (c₁, 2) ∨ z = (c₂, 1) then φ_inv else id
  have hagree : ∀ (z : T.Cell × Fin 3), z ≠ (c₁, 0) → z ≠ (c₂, 0) →
      (∀ x y : Euc 2, ‖ψ_of z x - ψ_of z y‖ = ‖x - y‖) ∧
      (∀ a b c : Euc 2, det2 (ψ_of z b - ψ_of z a) (ψ_of z c - ψ_of z a) = det2 (b - a) (c - a)) ∧
      ψ_of z ((σ' z.1).vertex (next3 z.2)) = (T.simplex (ρ.symm z).1).vertex (next3 (ρ.symm z).2) ∧
      ψ_of z ((σ' z.1).vertex (prev3 z.2)) = (T.simplex (ρ.symm z).1).vertex (prev3 (ρ.symm z).2) ∧
      (∀ t₀ ∈ Set.Ioo (0 : ℝ) 1,
        let x₀ := (1 - t₀) • (σ' z.1).vertex (next3 z.2) + t₀ • (σ' z.1).vertex (prev3 z.2)
        ∃ r > 0, ∀ x ∈ Metric.ball x₀ r,
          (x ∈ (σ' z.1).openCarrier ↔ ψ_of z x ∈ (T.simplex (ρ.symm z).1).openCarrier) ∧
          (x ∈ (σ' z.1).carrier ↔ ψ_of z x ∈ (T.simplex (ρ.symm z).1).carrier) ∧
          (x ∈ (σ' z.1).carrier → chart' z.1 x = T.chart (ρ.symm z).1 (ψ_of z x))) :=
    flip_side_local_agree T s hnd hA hC
  { Cell := T.Cell
    instFintypeCell := T.instFintypeCell
    instDecidableEqCell := T.instDecidableEqCell
    cell_nonempty := T.cell_nonempty
    simplex := σ'
    pos_orient := fun c ↦ by
      dsimp only [σ']
      split_ifs with hc1 hc2
      · simpa [σ₁', mkPosSimplex] using hA
      · simpa [σ₂', mkPosSimplex] using hC
      · exact T.pos_orient c
    cellVertex := cv'
    vertex_surjective := fun v ↦ by
      obtain ⟨c, i, hci⟩ := T.vertex_surjective v
      by_cases hc1 : c = c₁
      · subst hc1
        rcases fin3_trichotomy k₁ i with rfl | rfl | rfl
        · exact ⟨c₁, 2, by simp [cv', hci]⟩
        · exact ⟨c₁, 0, by simp [cv', hci]⟩
        · exact ⟨c₂, 0, by simp [cv', hne.symm, hci]⟩
      · by_cases hc2 : c = c₂
        · subst hc2
          rcases fin3_trichotomy k₂ i with rfl | rfl | rfl
          · exact ⟨c₁, 1, by simp [cv', hci]⟩
          · exact ⟨c₂, 0, by
              simp only [cv', hne.symm, ite_false, ite_true, Matrix.cons_val_zero]
              exact (T.twin_rev_endpoints s).2.trans hci⟩
          · exact ⟨c₁, 0, by
              simp only [cv', ite_true, Matrix.cons_val_zero]
              exact (T.twin_rev_endpoints s).1.trans hci⟩
        · exact ⟨c, i, by simp [cv', hc1, hc2, hci]⟩
    chart := chart'
    lip1_chart := fun c ↦ by
      dsimp only [chart', σ']
      by_cases hc1 : c = c₁
      · subst hc1; simp only [true_or, ite_true]
        exact hqp.2.1.mono (hQ_car ▸ Set.subset_union_left)
      · by_cases hc2 : c = c₂
        · subst hc2; simp only [hc1, false_or, ite_false, ite_true]
          exact hqp.2.1.mono (hQ_car ▸ Set.subset_union_right)
        · simp only [hc1, hc2, or_self, ite_false]
          exact T.lip1_chart c
    chart_vertex := fun c i ↦ by
      dsimp only [chart', σ', cv']
      by_cases hc1 : c = c₁
      · subst hc1; simp only [true_or, ite_true]
        fin_cases i
        · exact hU_A
        · exact hU_D
        · exact hU_B
      · by_cases hc2 : c = c₂
        · subst hc2; simp only [hc1, false_or, ite_false, ite_true]
          fin_cases i
          · exact hU_C
          · exact hU_B
          · exact hU_D
        · simp only [hc1, hc2, or_self, ite_false]
          exact T.chart_vertex c i
    chart_preimage_vertex := fun c x v hx hcv ↦ by
      by_cases hc1 : c = c₁
      · subst hc1
        simp only [σ', chart', true_or, ite_true] at hx hcv ⊢
        have hx_not : x ∉ σ₁.openCarrier ∪ φ '' σ₂.openCarrier ∪ openSegment ℝ A C :=
          fun hmem ↦ hqp.2.2.2.1 x hmem v hcv
        have hb := (mem_carrier_iff_baryCoord_nonneg σ₁' x).mp hx
        have hcomb := sum_baryCoord_smul_vertex σ₁' x
        have hsum1 := sum_baryCoord_eq_one σ₁' x
        rw [Fin.sum_univ_three] at hcomb hsum1
        have hv0 : σ₁'.vertex 0 = A := rfl
        have hv1 : σ₁'.vertex 1 = D := rfl
        have hv2 : σ₁'.vertex 2 = B := rfl
        rw [hv0, hv1, hv2] at hcomb
        have hzero : baryCoord σ₁' 1 x = 0 ∨ baryCoord σ₁' 2 x = 0 := by
          by_contra hno; push Not at hno
          have hp1 : 0 < baryCoord σ₁' 1 x := lt_of_le_of_ne (hb 1) (Ne.symm hno.1)
          have hp2 : 0 < baryCoord σ₁' 2 x := lt_of_le_of_ne (hb 2) (Ne.symm hno.2)
          rcases eq_or_lt_of_le (hb 0) with h0 | h0
          · refine hx_not
              (hQ_op ▸ Or.inr ⟨baryCoord σ₁' 2 x, baryCoord σ₁' 1 x, hp2, hp1, by linarith, ?_⟩)
            conv_rhs => rw [← hcomb]
            rw [← h0, zero_smul, zero_add, add_comm]
          · refine hx_not
              (hQ_op ▸ Or.inl (Or.inl ((mem_openCarrier_iff_baryCoord_pos σ₁' x).mpr ?_)))
            intro i; fin_cases i <;> assumption
        rcases hzero with hb1 | hb2
        · have hx_c1 : x ∈ σ₁.carrier := by
            have hx_eq : baryCoord σ₁' 0 x • A + baryCoord σ₁' 2 x • B = x := by
              conv_rhs => rw [← hcomb]
              rw [hb1, zero_smul, add_zero]
            rw [← hx_eq]
            exact σ₁.convex_carrier (σ₁.vertex_mem_carrier _) (σ₁.vertex_mem_carrier _)
              (hb 0) (hb 2) (by linarith)
          have hUx1 : T.chart c₁ x = vertexBoundaryPoint P (by decide) v :=
            (sideUnfoldChart_eq_first hx_c1).symm.trans hcv
          obtain ⟨i, rfl⟩ := T.chart_preimage_vertex c₁ x v hx_c1 hUx1
          rcases fin3_trichotomy k₁ i with rfl | rfl | rfl
          · exact ⟨2, rfl⟩
          · exact ⟨0, rfl⟩
          · exfalso
            have hdet0 : det2 (B - A) (C - A) = 0 := by
              change baryCoord σ₁' 0 C • A + baryCoord σ₁' 1 C • D + baryCoord σ₁' 2 C • B =
                C at hcomb
              have hx_eq : baryCoord σ₁' 0 C • A + baryCoord σ₁' 2 C • B = C := by
                conv_rhs => rw [← hcomb]
                rw [hb1, zero_smul, add_zero]
              have hsub : C - A = baryCoord σ₁' 2 C • (B - A) := by
                conv_lhs => lhs; rw [← hx_eq]
                have h1a : A = (baryCoord σ₁' 0 C + baryCoord σ₁' 2 C) • A := by
                  rw [show baryCoord σ₁' 0 C + baryCoord σ₁' 2 C = 1 by linarith, one_smul]
                conv_lhs => rhs; rw [h1a]
                module
              rw [hsub]; simp [det2]; ring
            have : det2 (B - A) (C - A) = -det2 (C - A) (B - A) := by simp [det2]; ring
            linarith
        · set y := baryCoord σ₁' 0 x • σ₂.vertex (prev3 k₂) + baryCoord σ₁' 1 x • σ₂.vertex k₂
          have hy_c2 : y ∈ σ₂.carrier :=
            σ₂.convex_carrier (σ₂.vertex_mem_carrier _) (σ₂.vertex_mem_carrier _)
              (hb 0) (hb 1) (by linarith)
          have hφy : φ y = x := by
            have hx_eq : baryCoord σ₁' 0 x • A + baryCoord σ₁' 1 x • D = x := by
              conv_rhs => rw [← hcomb]
              rw [hb2, zero_smul, add_zero]
            have h1m : baryCoord σ₁' 0 x = 1 - baryCoord σ₁' 1 x := by linarith
            dsimp only [y, φ, sideUnfoldIso]
            rw [h1m, segIso_affine]
            change (1 - baryCoord σ₁' 1 x) • φ (σ₂.vertex (prev3 k₂)) +
              baryCoord σ₁' 1 x • D = x
            rw [hφA, ← h1m, hx_eq]
          have hUy2 : T.chart c₂ y = vertexBoundaryPoint P (by decide) v := by
            have hsec : U (φ y) = T.chart c₂ y := T.sideUnfoldChart_eq_second s hy_c2
            rw [← hsec, hφy]; exact hcv
          obtain ⟨i, hyi⟩ := T.chart_preimage_vertex c₂ y v hy_c2 hUy2
          rcases fin3_trichotomy k₂ i with rfl | rfl | rfl
          · exact ⟨1, by rw [← hφy, hyi]; rfl⟩
          · exfalso
            have hdet0 : det2 (D - A) (φ y - A) = 0 := by
              have hx_eq : baryCoord σ₁' 0 x • A + baryCoord σ₁' 1 x • D = φ y := by
                rw [hφy]; conv_rhs => rw [← hcomb]; rw [hb2, zero_smul, add_zero]
              have hsub : φ y - A = baryCoord σ₁' 1 x • (D - A) := by
                conv_lhs => lhs; rw [← hx_eq]
                have h1a : A = (baryCoord σ₁' 0 x + baryCoord σ₁' 1 x) • A := by
                  rw [show baryCoord σ₁' 0 x + baryCoord σ₁' 1 x = 1 by linarith, one_smul]
                conv_lhs => rhs; rw [h1a]
                module
              rw [hsub]; simp [det2]; ring
            rw [hyi, hφC] at hdet0
            have : det2 (D - A) (C - A) = det2 (A - C) (D - C) := by simp [det2]; ring
            linarith
          · exact ⟨0, by rw [← hφy, hyi]; exact hφA⟩
      · by_cases hc2 : c = c₂
        · subst hc2
          simp only [σ', chart', hc1, false_or, ite_false, ite_true] at hx hcv ⊢
          have hx_not : x ∉ σ₁.openCarrier ∪ φ '' σ₂.openCarrier ∪ openSegment ℝ A C :=
            fun hmem ↦ hqp.2.2.2.1 x hmem v hcv
          have hb := (mem_carrier_iff_baryCoord_nonneg σ₂' x).mp hx
          have hcomb := sum_baryCoord_smul_vertex σ₂' x
          have hsum1 := sum_baryCoord_eq_one σ₂' x
          rw [Fin.sum_univ_three] at hcomb hsum1
          have hv0 : σ₂'.vertex 0 = C := rfl
          have hv1 : σ₂'.vertex 1 = B := rfl
          have hv2 : σ₂'.vertex 2 = D := rfl
          rw [hv0, hv1, hv2] at hcomb
          have hzero : baryCoord σ₂' 1 x = 0 ∨ baryCoord σ₂' 2 x = 0 := by
            by_contra hno; push Not at hno
            have hp1 : 0 < baryCoord σ₂' 1 x := lt_of_le_of_ne (hb 1) (Ne.symm hno.1)
            have hp2 : 0 < baryCoord σ₂' 2 x := lt_of_le_of_ne (hb 2) (Ne.symm hno.2)
            rcases eq_or_lt_of_le (hb 0) with h0 | h0
            · refine hx_not
                (hQ_op ▸ Or.inr ⟨baryCoord σ₂' 1 x, baryCoord σ₂' 2 x, hp1, hp2, by linarith, ?_⟩)
              conv_rhs => rw [← hcomb]
              rw [← h0, zero_smul, zero_add]
            · refine hx_not
                (hQ_op ▸ Or.inl (Or.inr ((mem_openCarrier_iff_baryCoord_pos σ₂' x).mpr ?_)))
              intro i; fin_cases i <;> assumption
          rcases hzero with hb1 | hb2
          · set y := baryCoord σ₂' 0 x • σ₂.vertex (next3 k₂) + baryCoord σ₂' 2 x • σ₂.vertex k₂
            have hy_c2 : y ∈ σ₂.carrier :=
              σ₂.convex_carrier (σ₂.vertex_mem_carrier _) (σ₂.vertex_mem_carrier _)
                (hb 0) (hb 2) (by linarith)
            have hφy : φ y = x := by
              have hx_eq : baryCoord σ₂' 0 x • C + baryCoord σ₂' 2 x • D = x := by
                conv_rhs => rw [← hcomb]
                rw [hb1, zero_smul, add_zero]
              have h1m : baryCoord σ₂' 0 x = 1 - baryCoord σ₂' 2 x := by linarith
              dsimp only [y, φ, sideUnfoldIso]
              rw [h1m, segIso_affine]
              change (1 - baryCoord σ₂' 2 x) • φ (σ₂.vertex (next3 k₂)) +
                baryCoord σ₂' 2 x • D = x
              rw [hφC, ← h1m, hx_eq]
            have hUy2 : T.chart c₂ y = vertexBoundaryPoint P (by decide) v := by
              have hsec : U (φ y) = T.chart c₂ y := T.sideUnfoldChart_eq_second s hy_c2
              rw [← hsec, hφy]; exact hcv
            obtain ⟨i, hyi⟩ := T.chart_preimage_vertex c₂ y v hy_c2 hUy2
            rcases fin3_trichotomy k₂ i with rfl | rfl | rfl
            · exact ⟨2, by rw [← hφy, hyi]; rfl⟩
            · exact ⟨0, by rw [← hφy, hyi]; exact hφC⟩
            · exfalso
              have hdet0 : det2 (D - C) (φ y - C) = 0 := by
                have hx_eq : baryCoord σ₂' 0 x • C + baryCoord σ₂' 2 x • D = φ y := by
                  rw [hφy]; conv_rhs => rw [← hcomb]; rw [hb1, zero_smul, add_zero]
                have hsub : φ y - C = baryCoord σ₂' 2 x • (D - C) := by
                  conv_lhs => lhs; rw [← hx_eq]
                  have h1c : C = (baryCoord σ₂' 0 x + baryCoord σ₂' 2 x) • C := by
                    rw [show baryCoord σ₂' 0 x + baryCoord σ₂' 2 x = 1 by linarith, one_smul]
                  conv_lhs => rhs; rw [h1c]
                  module
                rw [hsub]; simp [det2]; ring
              rw [hyi, hφA] at hdet0
              have : det2 (D - C) (A - C) = -det2 (A - C) (D - C) := by simp [det2]; ring
              linarith
          · have hx_c1 : x ∈ σ₁.carrier := by
              have hx_eq : baryCoord σ₂' 0 x • C + baryCoord σ₂' 1 x • B = x := by
                conv_rhs => rw [← hcomb]
                rw [hb2, zero_smul, add_zero]
              rw [← hx_eq]
              exact σ₁.convex_carrier (σ₁.vertex_mem_carrier _) (σ₁.vertex_mem_carrier _)
                (hb 0) (hb 1) (by linarith)
            have hUx1 : T.chart c₁ x = vertexBoundaryPoint P (by decide) v :=
              (sideUnfoldChart_eq_first hx_c1).symm.trans hcv
            obtain ⟨i, rfl⟩ := T.chart_preimage_vertex c₁ x v hx_c1 hUx1
            rcases fin3_trichotomy k₁ i with rfl | rfl | rfl
            · exact ⟨1, rfl⟩
            · exfalso
              have hdet0 : det2 (B - C) (A - C) = 0 := by
                change baryCoord σ₂' 0 A • C + baryCoord σ₂' 1 A • B + baryCoord σ₂' 2 A • D =
                  A at hcomb
                have hx_eq : baryCoord σ₂' 0 A • C + baryCoord σ₂' 1 A • B = A := by
                  conv_rhs => rw [← hcomb]
                  rw [hb2, zero_smul, add_zero]
                have hsub : A - C = baryCoord σ₂' 1 A • (B - C) := by
                  conv_lhs => lhs; rw [← hx_eq]
                  have h1c : C = (baryCoord σ₂' 0 A + baryCoord σ₂' 1 A) • C := by
                    rw [show baryCoord σ₂' 0 A + baryCoord σ₂' 1 A = 1 by linarith, one_smul]
                  conv_lhs => rhs; rw [h1c]
                  module
                rw [hsub]; simp [det2]; ring
              have : det2 (B - C) (A - C) = det2 (C - A) (B - A) := by simp [det2]; ring
              linarith
            · exact ⟨0, rfl⟩
        · simp only [σ', chart', hc1, hc2, or_self, ite_false] at hx hcv ⊢
          exact T.chart_preimage_vertex c x v hx hcv
    injOn_openCell := fun c x hx y hy hxy ↦ by
      by_cases hc1 : c = c₁
      · subst hc1
        simp only [σ', chart', true_or, ite_true] at hx hy hxy
        exact hqp.2.2.2.2.2 x (hQ_op ▸ Or.inl (Or.inl hx)) y
          (hQ_car ▸ Or.inl (σ₁'.openCarrier_subset_carrier hy)) hxy
      · by_cases hc2 : c = c₂
        · subst hc2
          simp only [σ', chart', hc1, false_or, ite_false, ite_true] at hx hy hxy
          exact hqp.2.2.2.2.2 x (hQ_op ▸ Or.inl (Or.inr hx)) y
            (hQ_car ▸ Or.inr (σ₂'.openCarrier_subset_carrier hy)) hxy
        · simp only [σ', chart', hc1, hc2, or_self, ite_false] at hx hy hxy
          exact T.injOn_openCell c hx hy hxy
    openCell_pairwiseDisjoint := fun d₁ d₂ hd ↦ by
      dsimp only
      rw [Set.disjoint_left]
      rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
      by_cases h1c : d₁ = c₁ ∨ d₁ = c₂
      · have hx1_op : x₁ ∈ σ₁.openCarrier ∪ φ '' σ₂.openCarrier ∪ openSegment ℝ A C := by
          rw [← hQ_op]
          rcases h1c with rfl | rfl
          · simp only [σ', ite_true] at hx₁; exact Or.inl (Or.inl hx₁)
          · simp only [σ', hne.symm, ite_false, ite_true] at hx₁; exact Or.inl (Or.inr hx₁)
        have hch1 : chart' d₁ x₁ = U x₁ := by simp only [chart', h1c, ↓reduceIte]
        rw [hch1] at hEq
        by_cases h2c : d₂ = c₁ ∨ d₂ = c₂
        · have hch2 : chart' d₂ x₂ = U x₂ := by simp only [chart', h2c, ↓reduceIte]
          rw [hch2] at hEq
          have hx2_Q : x₂ ∈ σ₁.carrier ∪ φ '' σ₂.carrier := by
            rw [← hQ_car]
            rcases h2c with rfl | rfl
            · simp only [σ', ite_true] at hx₂; exact Or.inl (σ₁'.openCarrier_subset_carrier hx₂)
            · simp only [σ', hne.symm, ite_false, ite_true] at hx₂
              exact Or.inr (σ₂'.openCarrier_subset_carrier hx₂)
          have hxeq : x₁ = x₂ := hqp.2.2.2.2.2 x₁ hx1_op x₂ hx2_Q hEq.symm
          subst hxeq
          rcases h1c with rfl | rfl <;> rcases h2c with rfl | rfl
          · exact hd rfl
          · simp only [σ', ite_true, hne.symm, ite_false] at hx₁ hx₂
            have hd1 := det2_side_eq_baryCoord_mul σ₁' 0 x₁
            have hd2 := det2_side_eq_baryCoord_mul σ₂' 0 x₁
            change det2 (B - D) (x₁ - D) = baryCoord σ₁' 0 x₁ * det2 (B - D) (A - D) at hd1
            change det2 (D - B) (x₁ - B) = baryCoord σ₂' 0 x₁ * det2 (D - B) (C - B) at hd2
            have hb1 := (mem_openCarrier_iff_baryCoord_pos σ₁' x₁).mp hx₁ 0
            have hb2 := (mem_openCarrier_iff_baryCoord_pos σ₂' x₁).mp hx₂ 0
            have h1s : det2 (B - D) (A - D) = det2 (D - A) (B - A) := by simp [det2]; ring
            have h2s : det2 (D - B) (C - B) = det2 (B - C) (D - C) := by simp [det2]; ring
            have hop : det2 (D - B) (x₁ - B) = -det2 (B - D) (x₁ - D) := by simp [det2]; ring
            nlinarith
          · simp only [σ', ite_true, hne.symm, ite_false] at hx₁ hx₂
            have hd1 := det2_side_eq_baryCoord_mul σ₁' 0 x₁
            have hd2 := det2_side_eq_baryCoord_mul σ₂' 0 x₁
            change det2 (B - D) (x₁ - D) = baryCoord σ₁' 0 x₁ * det2 (B - D) (A - D) at hd1
            change det2 (D - B) (x₁ - B) = baryCoord σ₂' 0 x₁ * det2 (D - B) (C - B) at hd2
            have hb1 := (mem_openCarrier_iff_baryCoord_pos σ₁' x₁).mp hx₂ 0
            have hb2 := (mem_openCarrier_iff_baryCoord_pos σ₂' x₁).mp hx₁ 0
            have h1s : det2 (B - D) (A - D) = det2 (D - A) (B - A) := by simp [det2]; ring
            have h2s : det2 (D - B) (C - B) = det2 (B - C) (D - C) := by simp [det2]; ring
            have hop : det2 (D - B) (x₁ - B) = -det2 (B - D) (x₁ - D) := by simp [det2]; ring
            nlinarith
          · exact hd rfl
        · push Not at h2c
          simp only [σ', chart', h2c.1, h2c.2, or_self, ite_false] at hx₂ hEq
          exact hqp.2.2.2.2.1 x₁ hx1_op d₂ h2c.1 h2c.2 x₂
            ((T.simplex d₂).openCarrier_subset_carrier hx₂) hEq.symm
      · push Not at h1c
        simp only [σ', chart', h1c.1, h1c.2, or_self, ite_false] at hx₁ hEq
        by_cases h2c : d₂ = c₁ ∨ d₂ = c₂
        · have hx2_op : x₂ ∈ σ₁.openCarrier ∪ φ '' σ₂.openCarrier ∪ openSegment ℝ A C := by
            rw [← hQ_op]
            rcases h2c with rfl | rfl
            · simp only [σ', ite_true] at hx₂; exact Or.inl (Or.inl hx₂)
            · simp only [σ', hne.symm, ite_false, ite_true] at hx₂; exact Or.inl (Or.inr hx₂)
          simp only [h2c, ↓reduceIte] at hEq
          exact hqp.2.2.2.2.1 x₂ hx2_op d₁ h1c.1 h1c.2 x₁
            ((T.simplex d₁).openCarrier_subset_carrier hx₁) hEq
        · push Not at h2c
          simp only [σ', h2c.1, h2c.2, or_self, ite_false] at hx₂ hEq
          exact Set.disjoint_left.mp (T.openCell_pairwiseDisjoint hd)
            ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    closedCell_cover := by
      ext p; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      have hp_cov : p ∈ ⋃ c : T.Cell, T.chart c '' (T.simplex c).carrier := by
        rw [T.closedCell_cover]; exact Set.mem_univ p
      obtain ⟨c, x, hx, rfl⟩ := Set.mem_iUnion.mp hp_cov
      by_cases hc1 : c = c₁
      · subst hc1
        have hxQ : x ∈ σ₁'.carrier ∪ σ₂'.carrier := hQ_car.symm ▸ Or.inl hx
        have hUx : U x = T.chart c₁ x := sideUnfoldChart_eq_first hx
        rcases hxQ with hx1 | hx2
        · exact ⟨c₁, x, by simp [σ', hx1], by simp [chart', hUx]⟩
        · exact ⟨c₂, x, by simp [σ', hne.symm, hx2], by simp [chart', hUx]⟩
      · by_cases hc2 : c = c₂
        · subst hc2
          have hxQ : φ x ∈ σ₁'.carrier ∪ σ₂'.carrier := hQ_car.symm ▸ Or.inr ⟨x, hx, rfl⟩
          have hUx : U (φ x) = T.chart c₂ x := T.sideUnfoldChart_eq_second s hx
          rcases hxQ with hx1 | hx2
          · exact ⟨c₁, φ x, by simp [σ', hx1], by simp [chart', hUx]⟩
          · exact ⟨c₂, φ x, by simp [σ', hne.symm, hx2], by simp [chart', hUx]⟩
        · exact ⟨c, x, by simp [σ', hc1, hc2, hx], by simp [chart', hc1, hc2]⟩
    baryWeight_consistent := fun {d₁ d₂ x₁ x₂} hx₁ hx₂ hEq v ↦ by
      -- Either one of `(d₁, x₁)` / `(d₂, x₂)` lies in `Q_open` (forcing `x₁ = x₂` and
      -- `d₁, d₂ ∈ {c₁, c₂}`), or BOTH reduce to old `(c_old, x_old)` via
      -- `flip_outer_reduces_to_old`!
      set Q_op := σ₁.openCarrier ∪ φ '' σ₂.openCarrier ∪ openSegment ℝ A C
      have hdiag_eq : ∀ x : Euc 2, x ∈ σ₁'.carrier → x ∈ σ₂'.carrier →
          (∑ i ∈ Finset.univ.filter (fun i ↦ cv' c₁ i = v), baryCoord σ₁' i x) =
          (∑ j ∈ Finset.univ.filter (fun j ↦ cv' c₂ j = v), baryCoord σ₂' j x) := by
        intro x h1m h2m
        have hb1 := (mem_carrier_iff_baryCoord_nonneg σ₁' x).mp h1m
        have hb2 := (mem_carrier_iff_baryCoord_nonneg σ₂' x).mp h2m
        have hd1 := det2_side_eq_baryCoord_mul σ₁' 0 x
        have hd2 := det2_side_eq_baryCoord_mul σ₂' 0 x
        change det2 (B - D) (x - D) = baryCoord σ₁' 0 x * det2 (B - D) (A - D) at hd1
        change det2 (D - B) (x - B) = baryCoord σ₂' 0 x * det2 (D - B) (C - B) at hd2
        have h1s : det2 (B - D) (A - D) = det2 (D - A) (B - A) := by simp [det2]; ring
        have h2s : det2 (D - B) (C - B) = det2 (B - C) (D - C) := by simp [det2]; ring
        have hop : det2 (D - B) (x - B) = -det2 (B - D) (x - D) := by simp [det2]; ring
        have hb10 : baryCoord σ₁' 0 x = 0 := by nlinarith [hb1 0, hb2 0]
        have hb20 : baryCoord σ₂' 0 x = 0 := by nlinarith [hb1 0, hb2 0]
        have hcomb1 := sum_baryCoord_smul_vertex σ₁' x
        have hcomb2 := sum_baryCoord_smul_vertex σ₂' x
        have hsum1 := sum_baryCoord_eq_one σ₁' x
        have hsum2 := sum_baryCoord_eq_one σ₂' x
        rw [Fin.sum_univ_three, hb10, zero_smul, zero_add] at hcomb1
        rw [Fin.sum_univ_three, hb20, zero_smul, zero_add] at hcomb2
        rw [Fin.sum_univ_three, hb10, zero_add] at hsum1
        rw [Fin.sum_univ_three, hb20, zero_add] at hsum2
        have hv1_1 : σ₁'.vertex 1 = D := rfl
        have hv1_2 : σ₁'.vertex 2 = B := rfl
        have hv2_1 : σ₂'.vertex 1 = B := rfl
        have hv2_2 : σ₂'.vertex 2 = D := rfl
        rw [hv1_1, hv1_2] at hcomb1
        rw [hv2_1, hv2_2] at hcomb2
        have hBD_ne : B ≠ D := σ₁'.vertex_injective.ne (by decide : (2 : Fin 3) ≠ 1)
        have hdiff : (baryCoord σ₁' 2 x - baryCoord σ₂' 1 x) • (B - D) = 0 := by
          have h12 : baryCoord σ₁' 1 x - baryCoord σ₂' 2 x =
              -(baryCoord σ₁' 2 x - baryCoord σ₂' 1 x) := by linarith
          calc (baryCoord σ₁' 2 x - baryCoord σ₂' 1 x) • (B - D)
              = (baryCoord σ₁' 1 x • D + baryCoord σ₁' 2 x • B) -
                (baryCoord σ₂' 1 x • B + baryCoord σ₂' 2 x • D) := by
                  have : baryCoord σ₁' 1 x - baryCoord σ₂' 2 x =
                      -(baryCoord σ₁' 2 x - baryCoord σ₂' 1 x) := h12
                  rw [show (baryCoord σ₁' 1 x • D + baryCoord σ₁' 2 x • B) -
                      (baryCoord σ₂' 1 x • B + baryCoord σ₂' 2 x • D) =
                      (baryCoord σ₁' 2 x - baryCoord σ₂' 1 x) • B +
                      (baryCoord σ₁' 1 x - baryCoord σ₂' 2 x) • D by module, this]
                  module
            _ = x - x := by rw [hcomb1, hcomb2]
            _ = 0 := sub_self x
        have hbw2 : baryCoord σ₁' 2 x = baryCoord σ₂' 1 x :=
          sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hBD_ne))
        have hbw1 : baryCoord σ₁' 1 x = baryCoord σ₂' 2 x := by linarith
        rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [cv', ite_true, hne.symm, ite_false, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, hb10, hb20, ite_self, zero_add, hbw1, hbw2]
        ring
      by_cases h1in : (d₁ = c₁ ∨ d₁ = c₂) ∧ x₁ ∈ Q_op
      · have hch1 : chart' d₁ x₁ = U x₁ := by simp only [chart', h1in.1, ↓reduceIte]
        rw [hch1] at hEq
        have h2c : d₂ = c₁ ∨ d₂ = c₂ := by
          by_contra hno; push Not at hno
          simp only [σ', chart', hno.1, hno.2, or_self, ite_false] at hx₂ hEq
          exact hqp.2.2.2.2.1 x₁ h1in.2 d₂ hno.1 hno.2 x₂ hx₂ hEq
        have hch2 : chart' d₂ x₂ = U x₂ := by simp only [chart', h2c, ↓reduceIte]
        rw [hch2] at hEq
        have hx2Q : x₂ ∈ σ₁.carrier ∪ φ '' σ₂.carrier := by
          rw [← hQ_car]
          rcases h2c with rfl | rfl
          · simp only [σ', ite_true] at hx₂; exact Or.inl hx₂
          · simp only [σ', hne.symm, ite_false, ite_true] at hx₂; exact Or.inr hx₂
        have hxeq : x₁ = x₂ := hqp.2.2.2.2.2 x₁ h1in.2 x₂ hx2Q hEq
        subst hxeq
        rcases h1in.1 with rfl | rfl <;> rcases h2c with rfl | rfl
        · rfl
        · simp only [σ', ite_true, hne.symm, ite_false] at hx₁ hx₂ ⊢
          exact hdiag_eq x₁ hx₁ hx₂
        · simp only [σ', ite_true, hne.symm, ite_false] at hx₁ hx₂ ⊢
          exact (hdiag_eq x₁ hx₂ hx₁).symm
        · rfl
      · by_cases h2in : (d₂ = c₁ ∨ d₂ = c₂) ∧ x₂ ∈ Q_op
        · have hch2 : chart' d₂ x₂ = U x₂ := by simp only [chart', h2in.1, ↓reduceIte]
          rw [hch2] at hEq
          have h1c : d₁ = c₁ ∨ d₁ = c₂ := by
            by_contra hno; push Not at hno
            simp only [σ', chart', hno.1, hno.2, or_self, ite_false] at hx₁ hEq
            exact hqp.2.2.2.2.1 x₂ h2in.2 d₁ hno.1 hno.2 x₁ hx₁ hEq.symm
          have hch1 : chart' d₁ x₁ = U x₁ := by simp only [chart', h1c, ↓reduceIte]
          rw [hch1] at hEq
          have hx1Q : x₁ ∈ σ₁.carrier ∪ φ '' σ₂.carrier := by
            rw [← hQ_car]
            rcases h1c with rfl | rfl
            · simp only [σ', ite_true] at hx₁; exact Or.inl hx₁
            · simp only [σ', hne.symm, ite_false, ite_true] at hx₁; exact Or.inr hx₁
          have hxeq : x₂ = x₁ := hqp.2.2.2.2.2 x₂ h2in.2 x₁ hx1Q hEq.symm
          exact absurd ⟨h1c, hxeq ▸ h2in.2⟩ h1in
        · -- Both reduce to old cell-points!
          have hred : ∀ (d : T.Cell) (x : Euc 2), x ∈ (σ' d).carrier →
              ¬((d = c₁ ∨ d = c₂) ∧ x ∈ Q_op) →
              ∃ (c_old : T.Cell) (x_old : Euc 2), x_old ∈ (T.simplex c_old).carrier ∧
                chart' d x = T.chart c_old x_old ∧
                (∑ i ∈ Finset.univ.filter (fun i ↦ cv' d i = v), baryCoord (σ' d) i x) =
                (∑ j ∈ Finset.univ.filter (fun j ↦ T.cellVertex c_old j = v),
                  baryCoord (T.simplex c_old) j x_old) := by
            intro d x hx hnot
            by_cases hd1 : d = c₁
            · subst hd1
              simp only [σ', chart', cv', true_or, ite_true] at hx ⊢
              obtain ⟨co, xo, hxo, hch, hsum⟩ :=
                flip_outer_reduces_to_old T s hnd hA hC (isFirst := true) hx
                  (fun hm ↦ hnot ⟨Or.inl rfl, hm⟩)
              exact ⟨co, xo, hxo, hch, hsum v⟩
            · by_cases hd2 : d = c₂
              · subst hd2
                simp only [σ', chart', cv', hd1, false_or, ite_false, ite_true] at hx ⊢
                obtain ⟨co, xo, hxo, hch, hsum⟩ :=
                  flip_outer_reduces_to_old T s hnd hA hC (isFirst := false) hx
                    (fun hm ↦ hnot ⟨Or.inr rfl, hm⟩)
                exact ⟨co, xo, hxo, hch, hsum v⟩
              · simp only [σ', chart', cv', hd1, hd2, or_self, ite_false] at hx ⊢
                exact ⟨d, x, hx, rfl, rfl⟩
          obtain ⟨co1, xo1, hxo1, hch1, hs1⟩ := hred d₁ x₁ hx₁ h1in
          obtain ⟨co2, xo2, hxo2, hch2, hs2⟩ := hred d₂ x₂ hx₂ h2in
          rw [hs1, hs2]
          exact T.baryWeight_consistent hxo1 hxo2 (hch1.symm.trans (hEq.trans hch2)) v
    chart_localIsometry_open := fun c x₀ hx₀ ↦ by
      by_cases hc1 : c = c₁
      · subst hc1
        simp only [σ', chart', true_or, ite_true] at hx₀ ⊢
        obtain ⟨r1, hr1, hball1⟩ := Metric.isOpen_iff.mp σ₁'.isOpen_openCarrier x₀ hx₀
        obtain ⟨r2, hr2, _, hiso, hsurj⟩ :=
          hqp.2.2.1 x₀ (hQ_op ▸ Or.inl (Or.inl hx₀))
        set r := min r1 r2
        refine ⟨r, lt_min hr1 hr2, (Metric.ball_subset_ball (min_le_left _ _)).trans hball1,
          fun x hx y hy ↦ hiso x (Metric.ball_subset_ball (min_le_right _ _) hx)
            y (Metric.ball_subset_ball (min_le_right _ _) hy), fun z hz ↦ ?_⟩
        obtain ⟨y, hy, rfl⟩ := hsurj (Metric.ball_subset_ball (min_le_right _ _) hz)
        refine ⟨y, ?_, rfl⟩
        rw [Metric.mem_ball, ← hiso y hy x₀ (Metric.mem_ball_self hr2)]
        exact hz
      · by_cases hc2 : c = c₂
        · subst hc2
          simp only [σ', chart', hc1, false_or, ite_false, ite_true] at hx₀ ⊢
          obtain ⟨r1, hr1, hball1⟩ := Metric.isOpen_iff.mp σ₂'.isOpen_openCarrier x₀ hx₀
          obtain ⟨r2, hr2, _, hiso, hsurj⟩ :=
            hqp.2.2.1 x₀ (hQ_op ▸ Or.inl (Or.inr hx₀))
          set r := min r1 r2
          refine ⟨r, lt_min hr1 hr2, (Metric.ball_subset_ball (min_le_left _ _)).trans hball1,
            fun x hx y hy ↦ hiso x (Metric.ball_subset_ball (min_le_right _ _) hx)
              y (Metric.ball_subset_ball (min_le_right _ _) hy), fun z hz ↦ ?_⟩
          obtain ⟨y, hy, rfl⟩ := hsurj (Metric.ball_subset_ball (min_le_right _ _) hz)
          refine ⟨y, ?_, rfl⟩
          rw [Metric.mem_ball, ← hiso y hy x₀ (Metric.mem_ball_self hr2)]
          exact hz
        · simp only [σ', chart', hc1, hc2, or_self, ite_false] at hx₀ ⊢
          exact T.chart_localIsometry_open c x₀ hx₀
    chart_radial_vertex := fun c i ↦ by
      -- Helper for radial isometry at each of `A, B, C, D` on `Q`!
      have hrad_A : ∃ r > 0, ∀ x ∈ σ₁.carrier ∪ φ '' σ₂.carrier,
          ‖x - A‖ < r → dist (U x) (U A) = ‖x - A‖ := by
        obtain ⟨r1, hr1, h1r⟩ := T.chart_radial_vertex c₁ (next3 k₁)
        obtain ⟨r2, hr2, h2r⟩ := T.chart_radial_vertex c₂ (prev3 k₂)
        refine ⟨min r1 r2, lt_min hr1 hr2, fun x hx hlt ↦ ?_⟩
        rcases hx with hx1 | ⟨y, hy2, rfl⟩
        · have hUx : U x = T.chart c₁ x := sideUnfoldChart_eq_first hx1
          have hUA : U A = T.chart c₁ A := sideUnfoldChart_eq_first (σ₁.vertex_mem_carrier _)
          rw [hUx, hUA]; exact h1r x hx1 (hlt.trans_le (min_le_left _ _))
        · have hUy : U (φ y) = T.chart c₂ y := T.sideUnfoldChart_eq_second s hy2
          have hUA : U A = T.chart c₂ (σ₂.vertex (prev3 k₂)) := by
            rw [← hφA]; exact T.sideUnfoldChart_eq_second s (σ₂.vertex_mem_carrier _)
          have hny : ‖y - σ₂.vertex (prev3 k₂)‖ = ‖φ y - A‖ := by
            rw [← hφA]; exact (hp.2.2.1 y (σ₂.vertex (prev3 k₂))).symm
          rw [hUy, hUA, ← hny]
          exact h2r y hy2 (hny.symm ▸ hlt.trans_le (min_le_right _ _))
      have hrad_C : ∃ r > 0, ∀ x ∈ σ₁.carrier ∪ φ '' σ₂.carrier,
          ‖x - C‖ < r → dist (U x) (U C) = ‖x - C‖ := by
        obtain ⟨r1, hr1, h1r⟩ := T.chart_radial_vertex c₁ (prev3 k₁)
        obtain ⟨r2, hr2, h2r⟩ := T.chart_radial_vertex c₂ (next3 k₂)
        refine ⟨min r1 r2, lt_min hr1 hr2, fun x hx hlt ↦ ?_⟩
        rcases hx with hx1 | ⟨y, hy2, rfl⟩
        · have hUx : U x = T.chart c₁ x := sideUnfoldChart_eq_first hx1
          have hUC : U C = T.chart c₁ C := sideUnfoldChart_eq_first (σ₁.vertex_mem_carrier _)
          rw [hUx, hUC]; exact h1r x hx1 (hlt.trans_le (min_le_left _ _))
        · have hUy : U (φ y) = T.chart c₂ y := T.sideUnfoldChart_eq_second s hy2
          have hUC : U C = T.chart c₂ (σ₂.vertex (next3 k₂)) := by
            rw [← hφC]; exact T.sideUnfoldChart_eq_second s (σ₂.vertex_mem_carrier _)
          have hny : ‖y - σ₂.vertex (next3 k₂)‖ = ‖φ y - C‖ := by
            rw [← hφC]; exact (hp.2.2.1 y (σ₂.vertex (next3 k₂))).symm
          rw [hUy, hUC, ← hny]
          exact h2r y hy2 (hny.symm ▸ hlt.trans_le (min_le_right _ _))
      have hrad_B : ∃ r > 0, ∀ x ∈ σ₁.carrier ∪ φ '' σ₂.carrier,
          ‖x - B‖ < r → dist (U x) (U B) = ‖x - B‖ := by
        obtain ⟨r1, hr1, h1r⟩ := T.chart_radial_vertex c₁ k₁
        have hopen : IsOpen {x : Euc 2 | 0 < det2 (C - A) (x - A)} :=
          isOpen_lt continuous_const
            ((continuous_const.mul ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
              (continuous_id.sub continuous_const))).sub
             (continuous_const.mul ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
              (continuous_id.sub continuous_const))))
        obtain ⟨r2, hr2, hball2⟩ := Metric.isOpen_iff.mp hopen B h1
        refine ⟨min r1 r2, lt_min hr1 hr2, fun x hx hlt ↦ ?_⟩
        have hdet_pos : 0 < det2 (C - A) (x - A) :=
          hball2 (by rw [Metric.mem_ball, dist_eq_norm]; exact hlt.trans_le (min_le_right _ _))
        have hx1 : x ∈ σ₁.carrier := by
          rcases hx with hx1 | ⟨y, hy2, rfl⟩
          · exact hx1
          · exfalso
            have hd := det2_side_eq_baryCoord_mul (mkPosSimplex C A D h2) 2 (φ y)
            change det2 (A - C) (φ y - C) =
              baryCoord (mkPosSimplex C A D h2) 2 (φ y) * det2 (A - C) (D - C) at hd
            have hbc : 0 ≤ baryCoord (mkPosSimplex C A D h2) 2 (φ y) :=
              (mem_carrier_iff_baryCoord_nonneg _ _).mp (himg.1 ▸ ⟨y, hy2, rfl⟩) 2
            have hop : det2 (A - C) (φ y - C) = -det2 (C - A) (φ y - A) := by simp [det2]; ring
            nlinarith
        have hUx : U x = T.chart c₁ x := sideUnfoldChart_eq_first hx1
        have hUB : U B = T.chart c₁ B := sideUnfoldChart_eq_first (σ₁.vertex_mem_carrier _)
        rw [hUx, hUB]; exact h1r x hx1 (hlt.trans_le (min_le_left _ _))
      have hrad_D : ∃ r > 0, ∀ x ∈ σ₁.carrier ∪ φ '' σ₂.carrier,
          ‖x - D‖ < r → dist (U x) (U D) = ‖x - D‖ := by
        obtain ⟨r1, hr1, h1r⟩ := T.chart_radial_vertex c₂ k₂
        have hopen : IsOpen {x : Euc 2 | 0 < det2 (A - C) (x - C)} :=
          isOpen_lt continuous_const
            ((continuous_const.mul ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
              (continuous_id.sub continuous_const))).sub
             (continuous_const.mul ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp
              (continuous_id.sub continuous_const))))
        obtain ⟨r2, hr2, hball2⟩ := Metric.isOpen_iff.mp hopen D h2
        refine ⟨min r1 r2, lt_min hr1 hr2, fun x hx hlt ↦ ?_⟩
        have hdet_pos : 0 < det2 (A - C) (x - C) :=
          hball2 (by rw [Metric.mem_ball, dist_eq_norm]; exact hlt.trans_le (min_le_right _ _))
        have hx2 : x ∈ φ '' σ₂.carrier := by
          rcases hx with hx1 | hx2
          · exfalso
            have hd := det2_side_eq_baryCoord_mul (mkPosSimplex A C B h1) 2 x
            change det2 (C - A) (x - A) =
              baryCoord (mkPosSimplex A C B h1) 2 x * det2 (C - A) (B - A) at hd
            have hbc : 0 ≤ baryCoord (mkPosSimplex A C B h1) 2 x :=
              (mem_carrier_iff_baryCoord_nonneg _ _).mp (hcyc.1 ▸ hx1) 2
            have hop : det2 (A - C) (x - C) = -det2 (C - A) (x - A) := by simp [det2]; ring
            nlinarith
          · exact hx2
        obtain ⟨y, hy2, rfl⟩ := hx2
        have hUy : U (φ y) = T.chart c₂ y := T.sideUnfoldChart_eq_second s hy2
        have hUD : U D = T.chart c₂ (σ₂.vertex k₂) :=
          T.sideUnfoldChart_eq_second s (σ₂.vertex_mem_carrier _)
        have hny : ‖y - σ₂.vertex k₂‖ = ‖φ y - D‖ := (hp.2.2.1 y (σ₂.vertex k₂)).symm
        rw [hUy, hUD, ← hny]
        exact h1r y hy2 (hny.symm ▸ hlt.trans_le (min_le_left _ _))
      by_cases hc1 : c = c₁
      · subst hc1
        simp only [σ', chart', true_or, ite_true]
        fin_cases i
        · obtain ⟨r, hr, hrad⟩ := hrad_A
          exact ⟨r, hr, fun x hx ↦ hrad x (hQ_car ▸ Or.inl hx)⟩
        · obtain ⟨r, hr, hrad⟩ := hrad_D
          exact ⟨r, hr, fun x hx ↦ hrad x (hQ_car ▸ Or.inl hx)⟩
        · obtain ⟨r, hr, hrad⟩ := hrad_B
          exact ⟨r, hr, fun x hx ↦ hrad x (hQ_car ▸ Or.inl hx)⟩
      · by_cases hc2 : c = c₂
        · subst hc2
          simp only [σ', chart', hc1, false_or, ite_false, ite_true]
          fin_cases i
          · obtain ⟨r, hr, hrad⟩ := hrad_C
            exact ⟨r, hr, fun x hx ↦ hrad x (hQ_car ▸ Or.inr hx)⟩
          · obtain ⟨r, hr, hrad⟩ := hrad_B
            exact ⟨r, hr, fun x hx ↦ hrad x (hQ_car ▸ Or.inr hx)⟩
          · obtain ⟨r, hr, hrad⟩ := hrad_D
            exact ⟨r, hr, fun x hx ↦ hrad x (hQ_car ▸ Or.inr hx)⟩
        · simp only [σ', chart', hc1, hc2, or_self, ite_false]
          exact T.chart_radial_vertex c i
    twin := twin'
    twin_involutive := fun z ↦ by
      dsimp only [twin']
      rw [Equiv.symm_apply_apply, T.twin_involutive, Equiv.apply_symm_apply]
    twin_ne_self := fun z h ↦ by
      dsimp only [twin'] at h
      have := congrArg ρ.symm h
      rw [Equiv.symm_apply_apply] at this
      exact T.twin_ne_self (ρ.symm z) this
    twin_rev_endpoints := fun z ↦ by
      -- Helper: `cv'` at endpoints of `z ≠ (c₁, 0), (c₂, 0)` equals `T.cellVertex` at `ρ.symm z`!
      have hcv_out : ∀ w : T.Cell × Fin 3, w ≠ (c₁, 0) → w ≠ (c₂, 0) →
          cv' w.1 (next3 w.2) = T.cellVertex (ρ.symm w).1 (next3 (ρ.symm w).2) ∧
          cv' w.1 (prev3 w.2) = T.cellVertex (ρ.symm w).1 (prev3 (ρ.symm w).2) := by
        intro ⟨c, j⟩ hw1 hw2
        by_cases hc1 : c = c₁
        · subst hc1
          match j with
          | 0 => exact absurd rfl hw1
          | 1 =>
            have hρ : ρ.symm (c₁, 1) = (c₁, prev3 k₁) := by simp [ρ, flipSidePerm, c₁, k₁]
            rw [hρ]; dsimp only [cv']
            simp only [ite_true, next3_prev3, prev3_prev3]
            exact ⟨rfl, rfl⟩
          | 2 =>
            have hρ : ρ.symm (c₁, 2) = (c₂, next3 k₂) := by simp [ρ, flipSidePerm, c₁, c₂, k₂]
            rw [hρ]; dsimp only [cv']
            simp only [ite_true, next3_next3, prev3_next3]
            exact ⟨(T.twin_rev_endpoints s).1, rfl⟩
        · by_cases hc2 : c = c₂
          · subst hc2
            match j with
            | 0 => exact absurd rfl hw2
            | 1 =>
              have hρ : ρ.symm (c₂, 1) = (c₂, prev3 k₂) := by
                simp [ρ, flipSidePerm, c₁, c₂, k₂, hne.symm]
              rw [hρ]; dsimp only [cv']
              simp only [hne.symm, ite_false, ite_true, next3_prev3, prev3_prev3]
              exact ⟨rfl, (T.twin_rev_endpoints s).2⟩
            | 2 =>
              have hρ : ρ.symm (c₂, 2) = (c₁, next3 k₁) := by
                simp [ρ, flipSidePerm, c₁, c₂, k₁, hne.symm]
              rw [hρ]; dsimp only [cv']
              simp only [hne.symm, ite_false, ite_true, next3_next3, prev3_next3]
              exact ⟨rfl, rfl⟩
          · simp [ρ, flipSidePerm, cv', c₁, c₂, hc1, hc2]
      by_cases hz1 : z = (c₁, 0)
      · subst hz1; rw [htw_c1]; simp [cv', hne.symm, next3, prev3]
      · by_cases hz2 : z = (c₂, 0)
        · subst hz2; rw [htw_c2]; simp [cv', hne.symm, next3, prev3]
        · have htw1 : twin' z ≠ (c₁, 0) := fun h ↦ by
            have h2 := congrArg twin' h; rw [htw_inv, htw_c1] at h2; exact hz2 h2
          have htw2 : twin' z ≠ (c₂, 0) := fun h ↦ by
            have h2 := congrArg twin' h; rw [htw_inv, htw_c2] at h2; exact hz1 h2
          obtain ⟨ha1, ha2⟩ := hcv_out z hz1 hz2
          obtain ⟨hb1, hb2⟩ := hcv_out (twin' z) htw1 htw2
          have hrtw : ρ.symm (twin' z) = T.twin (ρ.symm z) := Equiv.symm_apply_apply ρ _
          rw [hrtw] at hb1 hb2
          obtain ⟨ht1, ht2⟩ := T.twin_rev_endpoints (ρ.symm z)
          exact ⟨ha1.trans (ht1.trans hb2.symm), ha2.trans (ht2.trans hb1.symm)⟩
    twin_side_length := fun z ↦ by
      by_cases hz1 : z = (c₁, 0)
      · subst hz1; rw [htw_c1]
        simp only [σ', σ₁', σ₂', mkPosSimplex, hne.symm, ite_false, ite_true, next3, prev3,
          Matrix.cons_val_one, Matrix.cons_val]
        exact norm_sub_rev _ _
      · by_cases hz2 : z = (c₂, 0)
        · subst hz2; rw [htw_c2]
          simp only [σ', σ₁', σ₂', mkPosSimplex, hne.symm, ite_false, ite_true, next3, prev3,
            Matrix.cons_val_one, Matrix.cons_val]
          exact norm_sub_rev _ _
        · have htw1 : twin' z ≠ (c₁, 0) := fun h ↦ by
            have h2 := congrArg twin' h; rw [htw_inv, htw_c1] at h2; exact hz2 h2
          have htw2 : twin' z ≠ (c₂, 0) := fun h ↦ by
            have h2 := congrArg twin' h; rw [htw_inv, htw_c2] at h2; exact hz1 h2
          obtain ⟨hiso1, _, hn1, hp1, _⟩ := hagree z hz1 hz2
          obtain ⟨hiso2, _, hn2, hp2, _⟩ := hagree (twin' z) htw1 htw2
          have hrtw : ρ.symm (twin' z) = T.twin (ρ.symm z) := Equiv.symm_apply_apply ρ _
          rw [hrtw] at hn2 hp2
          rw [← hiso1 ((σ' z.1).vertex (prev3 z.2)) ((σ' z.1).vertex (next3 z.2)),
            ← hiso2 ((σ' (twin' z).1).vertex (prev3 (twin' z).2))
              ((σ' (twin' z).1).vertex (next3 (twin' z).2)),
            hn1, hp1, hn2, hp2]
          exact T.twin_side_length (ρ.symm z)
    twin_side_glue := fun z t ht ↦ by
      by_cases hz1 : z = (c₁, 0)
      · subst hz1; rw [htw_c1]
        simp [σ', σ₁', σ₂', chart', mkPosSimplex, hne.symm, next3, prev3]
      · by_cases hz2 : z = (c₂, 0)
        · subst hz2; rw [htw_c2]
          simp [σ', σ₁', σ₂', chart', mkPosSimplex, hne.symm, next3, prev3]
        · have htw1 : twin' z ≠ (c₁, 0) := fun h ↦ by
            have h2 := congrArg twin' h; rw [htw_inv, htw_c1] at h2; exact hz2 h2
          have htw2 : twin' z ≠ (c₂, 0) := fun h ↦ by
            have h2 := congrArg twin' h; rw [htw_inv, htw_c2] at h2; exact hz1 h2
          have hseg_eq : ∀ (w : T.Cell × Fin 3) (hw1 : w ≠ (c₁, 0)) (hw2 : w ≠ (c₂, 0))
              (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1),
              chart' w.1 ((1 - u) • (σ' w.1).vertex (next3 w.2) +
                u • (σ' w.1).vertex (prev3 w.2)) =
              T.chart (ρ.symm w).1 ((1 - u) • (T.simplex (ρ.symm w).1).vertex (next3 (ρ.symm w).2) +
                u • (T.simplex (ρ.symm w).1).vertex (prev3 (ρ.symm w).2)) := by
            intro ⟨c, j⟩ hw1 hw2 u hu
            obtain ⟨_, _, hwn, hwp, hloc⟩ := hagree (c, j) hw1 hw2
            rcases eq_or_lt_of_le hu.1 with rfl | hu0
            · simp only [sub_zero, one_smul, zero_smul, add_zero]
              by_cases hw_c1 : c = c₁
              · subst hw_c1
                match j with
                | 0 => exact absurd rfl hw1
                | 1 =>
                  have hρ : ρ.symm (c₁, 1) = (c₁, prev3 k₁) := by simp [ρ, flipSidePerm, c₁, k₁]
                  have hv : (σ' c₁).vertex (next3 1) = B := by
                    simp [σ', σ₁', mkPosSimplex, next3]
                  have hch : chart' c₁ B = U B := by simp [chart']
                  rw [hρ, hv, hch]
                  change U B = T.chart c₁ (σ₁.vertex (next3 (prev3 k₁)))
                  rw [next3_prev3, hU_B, T.chart_vertex]
                | 2 =>
                  have hρ : ρ.symm (c₁, 2) = (c₂, next3 k₂) := by simp [ρ, flipSidePerm, c₁, c₂, k₂]
                  have hv : (σ' c₁).vertex (next3 2) = A := by
                    simp [σ', σ₁', mkPosSimplex, next3]
                  have hch : chart' c₁ A = U A := by simp [chart']
                  rw [hρ, hv, hch]
                  change U A = T.chart c₂ (σ₂.vertex (next3 (next3 k₂)))
                  rw [next3_next3, hU_A, T.chart_vertex]
                  exact congrArg (vertexBoundaryPoint P (by decide)) (T.twin_rev_endpoints s).1
              · by_cases hw_c2 : c = c₂
                · subst hw_c2
                  match j with
                  | 0 => exact absurd rfl hw2
                  | 1 =>
                    have hρ : ρ.symm (c₂, 1) = (c₂, prev3 k₂) := by
                      simp [ρ, flipSidePerm, c₁, c₂, k₂, hne.symm]
                    have hv : (σ' c₂).vertex (next3 1) = D := by
                      simp [σ', σ₂', mkPosSimplex, hne.symm, next3]
                    have hch : chart' c₂ D = U D := by simp [chart']
                    rw [hρ, hv, hch]
                    change U D = T.chart c₂ (σ₂.vertex (next3 (prev3 k₂)))
                    rw [next3_prev3, hU_D, T.chart_vertex]
                  | 2 =>
                    have hρ : ρ.symm (c₂, 2) = (c₁, next3 k₁) := by
                      simp [ρ, flipSidePerm, c₁, c₂, k₁, hne.symm]
                    have hv : (σ' c₂).vertex (next3 2) = C := by
                      simp [σ', σ₂', mkPosSimplex, hne.symm, next3]
                    have hch : chart' c₂ C = U C := by simp [chart']
                    rw [hρ, hv, hch]
                    change U C = T.chart c₁ (σ₁.vertex (next3 (next3 k₁)))
                    rw [next3_next3, hU_C, T.chart_vertex]
                · simp [ρ, flipSidePerm, σ', chart', c₁, c₂, hw_c1, hw_c2]
            · rcases eq_or_lt_of_le hu.2 with rfl | hu1
              · simp only [sub_self, zero_smul, one_smul, zero_add]
                by_cases hw_c1 : c = c₁
                · subst hw_c1
                  match j with
                  | 0 => exact absurd rfl hw1
                  | 1 =>
                    have hρ : ρ.symm (c₁, 1) = (c₁, prev3 k₁) := by simp [ρ, flipSidePerm, c₁, k₁]
                    have hv : (σ' c₁).vertex (prev3 1) = A := by
                      simp [σ', σ₁', mkPosSimplex, prev3]
                    have hch : chart' c₁ A = U A := by simp [chart']
                    rw [hρ, hv, hch]
                    change U A = T.chart c₁ (σ₁.vertex (prev3 (prev3 k₁)))
                    rw [prev3_prev3, hU_A, T.chart_vertex]
                  | 2 =>
                    have hρ : ρ.symm (c₁, 2) = (c₂, next3 k₂) := by
                      simp [ρ, flipSidePerm, c₁, c₂, k₂]
                    have hv : (σ' c₁).vertex (prev3 2) = D := by
                      simp [σ', σ₁', mkPosSimplex, prev3]
                    have hch : chart' c₁ D = U D := by simp [chart']
                    rw [hρ, hv, hch]
                    change U D = T.chart c₂ (σ₂.vertex (prev3 (next3 k₂)))
                    rw [prev3_next3, hU_D, T.chart_vertex]
                · by_cases hw_c2 : c = c₂
                  · subst hw_c2
                    match j with
                    | 0 => exact absurd rfl hw2
                    | 1 =>
                      have hρ : ρ.symm (c₂, 1) = (c₂, prev3 k₂) := by
                        simp [ρ, flipSidePerm, c₁, c₂, k₂, hne.symm]
                      have hv : (σ' c₂).vertex (prev3 1) = C := by
                        simp [σ', σ₂', mkPosSimplex, hne.symm, prev3]
                      have hch : chart' c₂ C = U C := by simp [chart']
                      rw [hρ, hv, hch]
                      change U C = T.chart c₂ (σ₂.vertex (prev3 (prev3 k₂)))
                      rw [prev3_prev3, hU_C, T.chart_vertex]
                      exact congrArg (vertexBoundaryPoint P (by decide)) (T.twin_rev_endpoints s).2
                    | 2 =>
                      have hρ : ρ.symm (c₂, 2) = (c₁, next3 k₁) := by
                        simp [ρ, flipSidePerm, c₁, c₂, k₁, hne.symm]
                      have hv : (σ' c₂).vertex (prev3 2) = B := by
                        simp [σ', σ₂', mkPosSimplex, hne.symm, prev3]
                      have hch : chart' c₂ B = U B := by simp [chart']
                      rw [hρ, hv, hch]
                      change U B = T.chart c₁ (σ₁.vertex (prev3 (next3 k₁)))
                      rw [prev3_next3, hU_B, T.chart_vertex]
                  · simp [ρ, flipSidePerm, σ', chart', c₁, c₂, hw_c1, hw_c2]
              · obtain ⟨r, hr, hball⟩ := hloc u ⟨hu0, hu1⟩
                set x₀ := (1 - u) • (σ' c).vertex (next3 j) + u • (σ' c).vertex (prev3 j)
                have hx₀_car : x₀ ∈ (σ' c).carrier :=
                  (σ' c).convex_carrier ((σ' c).vertex_mem_carrier _)
                    ((σ' c).vertex_mem_carrier _) (sub_nonneg.mpr hu.2) hu.1 (sub_add_cancel 1 u)
                have heq := (hball x₀ (Metric.mem_ball_self hr)).2.2 hx₀_car
                have hψ_aff : ψ_of (c, j) x₀ =
                    (1 - u) • (T.simplex (ρ.symm (c, j)).1).vertex (next3 (ρ.symm (c, j)).2) +
                      u • (T.simplex (ρ.symm (c, j)).1).vertex (prev3 (ρ.symm (c, j)).2) := by
                  dsimp only [ψ_of] at hwn hwp ⊢
                  split_ifs with hw
                  · simp only [hw, ↓reduceIte] at hwn hwp
                    dsimp only [x₀, φ_inv, sideUnfoldIso] at hwn hwp ⊢
                    rw [segIso_affine, hwn, hwp]
                  · simp only [hw, ↓reduceIte, id_eq] at hwn hwp ⊢
                    rw [← hwn, ← hwp]
                rw [heq, hψ_aff]
          have h1 := hseg_eq z hz1 hz2 t ht
          have h2 := hseg_eq (twin' z) htw1 htw2 (1 - t)
            ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
          have hrtw : ρ.symm (twin' z) = T.twin (ρ.symm z) := Equiv.symm_apply_apply ρ _
          rw [hrtw] at h2
          simp only [sub_sub_cancel] at h2
          rw [add_comm ((1 - t) • (σ' (twin' z).1).vertex (prev3 (twin' z).2)), h1, h2]
          have := T.twin_side_glue (ρ.symm z) t ht
          rw [add_comm (t • (T.simplex (T.twin (ρ.symm z)).1).vertex (next3 (T.twin (ρ.symm z)).2))]
          exact this
    chart_localIsometry_side := flip_chart_localIsometry_side T s hnd }

/-- Key properties of `T.flip s hnd`: strict potential decrease `Φ(T') < Φ(T)` and preservation of
the pointwise lower bound `-M₀ ≤ triPower` across all cells. -/
private theorem FlatTri3.flip_props (T : FlatTri3 P) (s : T.Cell × Fin 3)
    (hnd : Real.pi < T.oppAngle s + T.oppAngle (T.twin s)) :
    let T' := T.flip s hnd
    T'.phi < T.phi ∧
    ∀ M₀ : ℝ,
      (∀ (c : T.Cell) (x : Euc 2), x ∈ (T.simplex c).carrier → -M₀ ≤ triPower (T.simplex c) x) →
      (∀ (c : T'.Cell) (x : Euc 2), x ∈ (T'.simplex c).carrier →
        -M₀ ≤ triPower (T'.simplex c) x) := by
  dsimp only
  set T' := T.flip s hnd
  set c₁ := s.1; set k₁ := s.2
  set c₂ := (T.twin s).1; set k₂ := (T.twin s).2
  have hne : c₁ ≠ c₂ := T.flip_cells_ne s hnd
  set σ₁ := T.simplex c₁; set σ₂ := T.simplex c₂
  set φ := sideUnfoldIso σ₁ σ₂ k₁ k₂
  set A := σ₁.vertex (next3 k₁); set C := σ₁.vertex (prev3 k₁)
  set B := σ₁.vertex k₁; set D := φ (σ₂.vertex k₂)
  have h1 : 0 < det2 (C - A) (B - A) := T.pos_orient_side c₁ k₁
  have hp := T.sideUnfoldIso_props s
  have h2 : 0 < det2 (A - C) (D - C) := hp.2.2.2.2.2.2.1
  have hα : InnerProductGeometry.angle (A - B) (C - B) = T.oppAngle s := rfl
  have hβ : InnerProductGeometry.angle (C - D) (A - D) = T.oppAngle (T.twin s) := by
    have hnorm : ∀ u v : Euc 2, ‖φ u - φ v‖ = ‖u - v‖ := hp.2.2.1
    have hCA : C = φ (σ₂.vertex (next3 k₂)) := hp.2.2.2.2.2.1.symm
    have hAA : A = φ (σ₂.vertex (prev3 k₂)) := hp.2.2.2.2.1.symm
    dsimp only [FlatTri3.oppAngle]
    rw [InnerProductGeometry.angle, InnerProductGeometry.angle]
    congr 1
    have hin : ⟪C - D, A - D⟫ =
        ⟪σ₂.vertex (next3 k₂) - σ₂.vertex k₂, σ₂.vertex (prev3 k₂) - σ₂.vertex k₂⟫ := by
      have hp1 := norm_sub_sq_real (C - D) (A - D)
      have hp2 := norm_sub_sq_real (σ₂.vertex (next3 k₂) - σ₂.vertex k₂)
        (σ₂.vertex (prev3 k₂) - σ₂.vertex k₂)
      have hsub1 : (C - D) - (A - D) = C - A := by abel
      have hsub2 : (σ₂.vertex (next3 k₂) - σ₂.vertex k₂) -
          (σ₂.vertex (prev3 k₂) - σ₂.vertex k₂) =
          σ₂.vertex (next3 k₂) - σ₂.vertex (prev3 k₂) := by abel
      rw [hsub1] at hp1; rw [hsub2] at hp2
      have n1 : ‖C - D‖ = ‖σ₂.vertex (next3 k₂) - σ₂.vertex k₂‖ := by rw [hCA]; exact hnorm _ _
      have n2 : ‖A - D‖ = ‖σ₂.vertex (prev3 k₂) - σ₂.vertex k₂‖ := by rw [hAA]; exact hnorm _ _
      have n3 : ‖C - A‖ = ‖σ₂.vertex (next3 k₂) - σ₂.vertex (prev3 k₂)‖ := by
        rw [hCA, hAA]; exact hnorm _ _
      rw [n1, n2, n3] at hp1
      linarith
    have n1 : ‖C - D‖ = ‖σ₂.vertex (next3 k₂) - σ₂.vertex k₂‖ := by rw [hCA]; exact hnorm _ _
    have n2 : ‖A - D‖ = ‖σ₂.vertex (prev3 k₂) - σ₂.vertex k₂‖ := by rw [hAA]; exact hnorm _ _
    rw [hin, n1, n2]
  have hpi : Real.pi < InnerProductGeometry.angle (A - B) (C - B) +
      InnerProductGeometry.angle (A - D) (C - D) := by
    rw [hα, InnerProductGeometry.angle_comm (A - D), hβ]; exact hnd
  obtain ⟨hA, hC, hfl⟩ := planar_lawson_flip_props h1 h2 hpi
  obtain ⟨hcar_eq, hpow_le, hphi_lt⟩ := hfl hA hC
  have hcyc := simplex_cyclic_eq σ₁ k₁ h1
  have himg := image_sideUnfoldIso_simplex T s
  set σ₁' := mkPosSimplex A D B hA
  set σ₂' := mkPosSimplex C B D hC
  have hT'_simp : ∀ c : T.Cell, T'.simplex c =
      if c = c₁ then σ₁' else if c = c₂ then σ₂' else T.simplex c := fun _ ↦ rfl
  constructor
  · -- Strict `phi` decrease
    unfold phi
    have hsplit : ∀ f : T.Cell → ℝ,
        ∑ c : T.Cell, f c = f c₁ + f c₂ +
          ∑ c ∈ Finset.univ.erase c₂ |>.erase c₁, f c := fun f ↦ by
      have hc1_mem : c₁ ∈ Finset.univ.erase c₂ :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_univ c₁⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ c₂),
        ← Finset.add_sum_erase _ _ hc1_mem]
      ring
    change ∑ c : T.Cell, triPhi (T'.simplex c) < ∑ c : T.Cell, triPhi (T.simplex c)
    rw [hsplit (fun c ↦ triPhi (T'.simplex c)), hsplit (fun c ↦ triPhi (T.simplex c))]
    have hrest : ∑ c ∈ (Finset.univ.erase c₂).erase c₁, triPhi (T'.simplex c) =
        ∑ c ∈ (Finset.univ.erase c₂).erase c₁, triPhi (T.simplex c) := by
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hc1 : c ≠ c₁ := (Finset.mem_erase.mp hc).1
      have hc2 : c ≠ c₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
      simp [hT'_simp, hc1, hc2]
    rw [hrest]
    simp only [hT'_simp, ite_true, hne.symm, ite_false]
    rw [← hcyc.2.2.2.2, ← himg.2.2.2.2]
    linarith
  · -- Pointwise `-M₀ ≤ triPower` preservation
    intro M₀ hM
    change ∀ c : T.Cell, ∀ x ∈ (T'.simplex c).carrier, -M₀ ≤ triPower (T'.simplex c) x
    intro c x hx
    rw [hT'_simp c] at hx ⊢
    by_cases hc1 : c = c₁
    · subst hc1
      simp only [ite_true] at hx ⊢
      have hx_old : x ∈ (mkPosSimplex A C B h1).carrier ∪ (mkPosSimplex C A D h2).carrier :=
        hcar_eq.symm ▸ Or.inl hx
      have hle := hpow_le x hx_old
      simp only [hx, ↓reduceIte] at hle
      split_ifs at hle with hx1
      · have := hM c₁ x (hcyc.1 ▸ hx1)
        rw [← hcyc.2.2.2.1 x] at this
        linarith
      · have hx2 : x ∈ (mkPosSimplex C A D h2).carrier := hx_old.resolve_left hx1
        obtain ⟨y, hy, rfl⟩ := himg.1 ▸ hx2
        have := hM c₂ y hy
        rw [← himg.2.2.2.1 y] at this
        linarith
    · by_cases hc2 : c = c₂
      · subst hc2
        simp only [hne.symm, ↓reduceIte] at hx ⊢
        have hx_old : x ∈ (mkPosSimplex A C B h1).carrier ∪ (mkPosSimplex C A D h2).carrier :=
          hcar_eq.symm ▸ Or.inr hx
        have hle := hpow_le x hx_old
        have hval : (if x ∈ σ₁'.carrier then triPower σ₁' x else triPower σ₂' x) =
            triPower σ₂' x := by
          split_ifs with hx1'
          · -- `x ∈ σ₁'.carrier ∩ σ₂'.carrier`: lies on diagonal `B–D`, so both `triPower` match!
            have hb1 := (mem_carrier_iff_baryCoord_nonneg σ₁' x).mp hx1'
            have hb2 := (mem_carrier_iff_baryCoord_nonneg σ₂' x).mp hx
            have hd1 := det2_side_eq_baryCoord_mul σ₁' 0 x
            have hd2 := det2_side_eq_baryCoord_mul σ₂' 0 x
            change det2 (B - D) (x - D) = baryCoord σ₁' 0 x * det2 (B - D) (A - D) at hd1
            change det2 (D - B) (x - B) = baryCoord σ₂' 0 x * det2 (D - B) (C - B) at hd2
            have h1s : det2 (B - D) (A - D) = det2 (D - A) (B - A) := by simp [det2]; ring
            have h2s : det2 (D - B) (C - B) = det2 (B - C) (D - C) := by simp [det2]; ring
            have hop : det2 (D - B) (x - B) = -det2 (B - D) (x - D) := by simp [det2]; ring
            have hb10 : baryCoord σ₁' 0 x = 0 := by nlinarith [hb1 0, hb2 0]
            have hb20 : baryCoord σ₂' 0 x = 0 := by nlinarith [hb1 0, hb2 0]
            have hcomb1 := sum_baryCoord_smul_vertex σ₁' x
            have hcomb2 := sum_baryCoord_smul_vertex σ₂' x
            have hsum1 := sum_baryCoord_eq_one σ₁' x
            have hsum2 := sum_baryCoord_eq_one σ₂' x
            rw [Fin.sum_univ_three, hb10, zero_smul, zero_add] at hcomb1
            rw [Fin.sum_univ_three, hb20, zero_smul, zero_add] at hcomb2
            rw [Fin.sum_univ_three, hb10, zero_add] at hsum1
            rw [Fin.sum_univ_three, hb20, zero_add] at hsum2
            change baryCoord σ₁' 1 x • D + baryCoord σ₁' 2 x • B = x at hcomb1
            change baryCoord σ₂' 1 x • B + baryCoord σ₂' 2 x • D = x at hcomb2
            have hBD_ne : B ≠ D := σ₁'.vertex_injective.ne (by decide : (2 : Fin 3) ≠ 1)
            have hdiff : (baryCoord σ₁' 2 x - baryCoord σ₂' 1 x) • (B - D) = 0 := by
              have h12 : baryCoord σ₁' 1 x - baryCoord σ₂' 2 x =
                  -(baryCoord σ₁' 2 x - baryCoord σ₂' 1 x) := by linarith
              calc (baryCoord σ₁' 2 x - baryCoord σ₂' 1 x) • (B - D)
                  = (baryCoord σ₁' 1 x • D + baryCoord σ₁' 2 x • B) -
                    (baryCoord σ₂' 1 x • B + baryCoord σ₂' 2 x • D) := by
                      rw [show (baryCoord σ₁' 1 x • D + baryCoord σ₁' 2 x • B) -
                          (baryCoord σ₂' 1 x • B + baryCoord σ₂' 2 x • D) =
                          (baryCoord σ₁' 2 x - baryCoord σ₂' 1 x) • B +
                          (baryCoord σ₁' 1 x - baryCoord σ₂' 2 x) • D by module, h12]
                      module
                _ = x - x := by rw [hcomb1, hcomb2]
                _ = 0 := sub_self x
            have hbw2 : baryCoord σ₁' 2 x = baryCoord σ₂' 1 x :=
              sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hBD_ne))
            have hbw1 : baryCoord σ₁' 1 x = baryCoord σ₂' 2 x := by linarith
            rw [triPower_eq_norm_sq_sub_aff, triPower_eq_norm_sq_sub_aff,
              hb10, hb20, hbw1, hbw2]
            simp only [σ₁', σ₂', mkPosSimplex, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val]
            ring
          · rfl
        rw [hval] at hle
        split_ifs at hle with hx1
        · have := hM c₁ x (hcyc.1 ▸ hx1)
          rw [← hcyc.2.2.2.1 x] at this
          linarith
        · have hx2 : x ∈ (mkPosSimplex C A D h2).carrier := hx_old.resolve_left hx1
          obtain ⟨y, hy, rfl⟩ := himg.1 ▸ hx2
          have := hM c₂ y hy
          rw [← himg.2.2.2.1 y] at this
          linarith
      · simp only [hc1, hc2, ↓reduceIte] at hx ⊢
        exact hM c x hx

end LawsonFlip

/-! ### 4. Finite Saddle-Free Geodesics and Unconditional Existence (`exists_intrinsicDelaunay3`) -/

section FiniteTermination

variable {P : ConvexPolytope 3}

/-- A saddle-free intrinsic geodesic of length `L > 0` on `∂P` joining vertices `u` and `v`,
locally isometric on `(0, L)`, avoiding all vertices on `(0, L)`, and radially isometric near
both endpoints `0` and `L`. -/
private structure IsSaddleFreeGeodesic (P : ConvexPolytope 3) (u v : P.Vertex) (L : ℝ)
    (γ : ℝ → BoundaryPoint P) : Prop where
  length_pos : 0 < L
  start_eq : γ 0 = vertexBoundaryPoint P (by decide) u
  end_eq : γ L = vertexBoundaryPoint P (by decide) v
  continuousOn : ContinuousOn γ (Set.Icc 0 L)
  no_vertex : ∀ t ∈ Set.Ioo 0 L, ∀ w : P.Vertex, γ t ≠ vertexBoundaryPoint P (by decide) w
  local_iso : ∀ t ∈ Set.Ioo 0 L,
    ∃ r > 0, Set.Ioo (t - r) (t + r) ⊆ Set.Ioo 0 L ∧
      ∀ a ∈ Set.Ioo (t - r) (t + r), ∀ b ∈ Set.Ioo (t - r) (t + r),
        dist (γ a) (γ b) = |a - b|
  radial_start : ∃ r₀ > 0, ∀ t ∈ Set.Icc 0 L, t < r₀ → dist (γ t) (γ 0) = t
  radial_end : ∃ r₁ > 0, ∀ t ∈ Set.Icc 0 L, L - t < r₁ → dist (γ t) (γ L) = L - t

/-- Every side `s` of any `T : FlatTri3 P` is a saddle-free intrinsic geodesic of length
`‖v_{prev} - v_{next}‖`. -/
private theorem FlatTri3.side_isSaddleFreeGeodesic (T : FlatTri3 P) (s : T.Cell × Fin 3) :
    let σ := T.simplex s.1
    let u := T.cellVertex s.1 (next3 s.2)
    let v := T.cellVertex s.1 (prev3 s.2)
    let L := ‖σ.vertex (prev3 s.2) - σ.vertex (next3 s.2)‖
    ∃ γ : ℝ → BoundaryPoint P, IsSaddleFreeGeodesic P u v L γ := by
  dsimp only
  set σ := T.simplex s.1
  set A := σ.vertex (next3 s.2)
  set C := σ.vertex (prev3 s.2)
  set L := ‖C - A‖
  have hne : next3 s.2 ≠ prev3 s.2 := next3_ne_prev3 s.2
  have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr (σ.vertex_injective.ne hne).symm)
  let x : ℝ → Euc 2 := fun t ↦ (1 - t / L) • A + (t / L) • C
  let γ : ℝ → BoundaryPoint P := fun t ↦ T.chart s.1 (x t)
  have hx_car : ∀ t ∈ Set.Icc 0 L, x t ∈ σ.carrier := fun t ht ↦
    σ.convex_carrier (σ.vertex_mem_carrier _) (σ.vertex_mem_carrier _)
      (sub_nonneg.mpr ((div_le_one hL).mpr ht.2)) (div_nonneg ht.1 hL.le)
      (sub_add_cancel 1 (t / L))
  have hx_sub : ∀ a b : ℝ, x a - x b = ((a - b) / L) • (C - A) := fun a b ↦ by
    dsimp only [x]; rw [sub_div]; module
  have hx_norm : ∀ a b : ℝ, ‖x a - x b‖ = |a - b| := fun a b ↦ by
    rw [hx_sub, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hL,
      div_mul_cancel₀ _ hL.ne']
  refine ⟨γ, ⟨hL, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · dsimp only [γ, x]; simp only [zero_div, sub_zero, one_smul, zero_smul, add_zero]
    exact T.chart_vertex s.1 (next3 s.2)
  · dsimp only [γ, x]; rw [div_self hL.ne']; simp only [sub_self, zero_smul, one_smul, zero_add]
    exact T.chart_vertex s.1 (prev3 s.2)
  · refine (T.lip1_chart s.1).continuousOn.comp ?_ (fun t ht ↦ hx_car t ht)
    dsimp only [x]; fun_prop
  · intro t ht w htw
    obtain ⟨i, hxi⟩ := T.chart_preimage_vertex s.1 (x t) w (hx_car t ⟨ht.1.le, ht.2.le⟩) htw
    have hx_ne_A : x t ≠ A := by
      intro h; have := hx_norm t 0
      rw [show x 0 = A by simp [x], h, sub_self, norm_zero, sub_zero, abs_of_pos ht.1] at this
      linarith [ht.1]
    have hx_ne_C : x t ≠ C := by
      intro h; have := hx_norm t L
      rw [show x L = C by simp [x, hL.ne'], h, sub_self, norm_zero,
        abs_of_neg (sub_neg.mpr ht.2)] at this
      linarith [ht.2]
    rcases fin3_trichotomy s.2 i with rfl | rfl | rfl
    · have hdet0 : det2 (C - A) (x t - A) = 0 := by
        have : x t - A = (t / L) • (C - A) := by simpa [x] using hx_sub t 0
        rw [this]; simp [det2]; ring
      rw [hxi] at hdet0
      linarith [T.pos_orient_side s.1 s.2]
    · exact hx_ne_A hxi
    · exact hx_ne_C hxi
  · intro t ht
    have ht_Ioo : t / L ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos ht.1 hL, (div_lt_one hL).mpr ht.2⟩
    obtain ⟨r₁, hr₁, _, hiso, _⟩ := T.chart_localIsometry_side s (t / L) ht_Ioo
    set r := min r₁ (min t (L - t))
    have hr : 0 < r := lt_min hr₁ (lt_min ht.1 (sub_pos.mpr ht.2))
    refine ⟨r, hr, fun u hu ↦ ⟨?_, ?_⟩, fun a ha b hb ↦ ?_⟩
    · linarith [hu.1, min_le_right r₁ (min t (L - t)), min_le_left t (L - t)]
    · linarith [hu.2, min_le_right r₁ (min t (L - t)), min_le_right t (L - t)]
    have ha_Icc : a ∈ Set.Icc 0 L :=
      ⟨by linarith [ha.1, min_le_right r₁ (min t (L - t)), min_le_left t (L - t)],
       by linarith [ha.2, min_le_right r₁ (min t (L - t)), min_le_right t (L - t)]⟩
    have hb_Icc : b ∈ Set.Icc 0 L :=
      ⟨by linarith [hb.1, min_le_right r₁ (min t (L - t)), min_le_left t (L - t)],
       by linarith [hb.2, min_le_right r₁ (min t (L - t)), min_le_right t (L - t)]⟩
    have ha_ball : x a ∈ Metric.ball (x t) r₁ := by
      rw [Metric.mem_ball, dist_eq_norm, hx_norm]
      exact (abs_sub_lt_iff.mpr ⟨by linarith [ha.2], by linarith [ha.1]⟩).trans_le (min_le_left _ _)
    have hb_ball : x b ∈ Metric.ball (x t) r₁ := by
      rw [Metric.mem_ball, dist_eq_norm, hx_norm]
      exact (abs_sub_lt_iff.mpr ⟨by linarith [hb.2], by linarith [hb.1]⟩).trans_le (min_le_left _ _)
    have hUa : sideUnfoldChart σ (T.simplex (T.twin s).1) s.2 (T.twin s).2
        (T.chart s.1) (T.chart (T.twin s).1) (x a) = γ a :=
      sideUnfoldChart_eq_first (hx_car a ha_Icc)
    have hUb : sideUnfoldChart σ (T.simplex (T.twin s).1) s.2 (T.twin s).2
        (T.chart s.1) (T.chart (T.twin s).1) (x b) = γ b :=
      sideUnfoldChart_eq_first (hx_car b hb_Icc)
    rw [← hUa, ← hUb, hiso (x a) ha_ball (x b) hb_ball, dist_eq_norm, hx_norm]
  · obtain ⟨r₀, hr₀, hrad⟩ := T.chart_radial_vertex s.1 (next3 s.2)
    refine ⟨r₀, hr₀, fun t ht hlt ↦ ?_⟩
    have hn : ‖x t - A‖ = t := by
      have := hx_norm t 0; simp only [x, zero_div, sub_zero, one_smul, zero_smul, add_zero] at this
      rw [abs_of_nonneg ht.1] at this; exact this
    have h0 : γ 0 = T.chart s.1 A := by dsimp only [γ, x]; simp
    conv_rhs => rw [← hn]
    rw [h0]; exact hrad (x t) (hx_car t ht) (by rwa [hn])
  · obtain ⟨r₁, hr₁, hrad⟩ := T.chart_radial_vertex s.1 (prev3 s.2)
    refine ⟨r₁, hr₁, fun t ht hlt ↦ ?_⟩
    have hn : ‖x t - C‖ = L - t := by
      have := hx_norm t L
      simp only [x, div_self hL.ne', sub_self, zero_smul, one_smul, zero_add] at this
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub] at this; exact this
    have hL' : γ L = T.chart s.1 C := by dsimp only [γ, x]; rw [div_self hL.ne']; simp
    conv_rhs => rw [← hn]
    rw [hL']; exact hrad (x t) (hx_car t ht) (by rwa [hn])

/-- If `-M₀ ≤ triPower (T.simplex c) x` everywhere (`0 ≤ M₀`), then every side length of `T` is
at most `2 * √M₀`. -/
private theorem FlatTri3.side_length_le_two_sqrt (T : FlatTri3 P) {M₀ : ℝ} (hM₀ : 0 ≤ M₀)
    (hpow : ∀ (c : T.Cell) (x : Euc 2), x ∈ (T.simplex c).carrier →
      -M₀ ≤ triPower (T.simplex c) x) (s : T.Cell × Fin 3) :
    ‖(T.simplex s.1).vertex (prev3 s.2) - (T.simplex s.1).vertex (next3 s.2)‖ ≤
      2 * Real.sqrt M₀ := by
  set σ := T.simplex s.1
  set A := σ.vertex (next3 s.2)
  set C := σ.vertex (prev3 s.2)
  set m := (1 - (1 / 2 : ℝ)) • A + (1 / 2 : ℝ) • C
  have hm_car : m ∈ σ.carrier :=
    σ.convex_carrier (σ.vertex_mem_carrier _) (σ.vertex_mem_carrier _)
      (by norm_num) (by norm_num) (by norm_num)
  have hmp := hpow s.1 m hm_car
  have htp : triPower σ m = -(1 / 4 : ℝ) * ‖C - A‖ ^ 2 := by
    have := triPower_side σ s.2 (1 / 2 : ℝ)
    change triPower σ m = -((1 / 2 : ℝ) * (1 - 1 / 2) * ‖C - A‖ ^ 2) at this
    linarith
  rw [htp] at hmp
  have hsq : ‖C - A‖ ^ 2 ≤ (2 * Real.sqrt M₀) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hM₀]; linarith
  nlinarith [norm_nonneg (C - A), Real.sqrt_nonneg M₀]

/-- Elementary planar distance bound: if `angle (p - w) (q - w) ≥ α_min` with `0 < α_min ≤ π/2`,
then `‖p - q‖ ≥ ‖p - w‖ * sin α_min` (uniformly for all obtuse and acute angles `< π`). -/
private theorem dist_ge_mul_sin_angle {w p q : Euc 2} {α : ℝ} (hα0 : 0 < α) (hαh : α ≤ Real.pi / 2)
    (hang : α ≤ InnerProductGeometry.angle (p - w) (q - w)) :
    ‖p - w‖ * Real.sin α ≤ ‖p - q‖ := by
  by_cases hp : p - w = 0
  · simp [hp]
  by_cases hq : q - w = 0
  · have hq' : q = w := sub_eq_zero.mp hq
    rw [hq']
    have hsin : Real.sin α ≤ 1 := Real.sin_le_one α
    nlinarith [norm_nonneg (p - w)]
  have hp_pos : 0 < ‖p - w‖ := norm_pos_iff.mpr hp
  have hq_pos : 0 < ‖q - w‖ := norm_pos_iff.mpr hq
  by_cases hob : ⟪p - w, q - w⟫ ≤ 0
  · have hsq : ‖p - w‖ ^ 2 ≤ ‖p - q‖ ^ 2 := by
      have hsub : p - q = (p - w) - (q - w) := by abel
      rw [hsub, norm_sub_sq_real (p - w) (q - w)]
      nlinarith [sq_nonneg ‖q - w‖]
    have hle : ‖p - w‖ ≤ ‖p - q‖ := by nlinarith [norm_nonneg (p - w), norm_nonneg (p - q)]
    have hsin : Real.sin α ≤ 1 := Real.sin_le_one α
    nlinarith [norm_nonneg (p - w)]
  · push Not at hob
    set θ := InnerProductGeometry.angle (p - w) (q - w)
    have hcos_pos : 0 < Real.cos θ := by
      rw [InnerProductGeometry.cos_angle]
      exact div_pos hob (mul_pos hp_pos hq_pos)
    have hθ_lt : θ < Real.pi / 2 := by
      by_contra hge; push Not at hge
      have hle : Real.cos θ ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le hge
          (by linarith [InnerProductGeometry.angle_le_pi (p - w) (q - w), Real.pi_pos])
      linarith
    have hsin_le : Real.sin α ≤ Real.sin θ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθ_lt.le hang
    have hsq_id : ‖p - q‖ ^ 2 * ‖q - w‖ ^ 2 =
        (‖q - w‖ ^ 2 - ⟪p - w, q - w⟫) ^ 2 +
          (‖p - w‖ ^ 2 * ‖q - w‖ ^ 2 - ⟪p - w, q - w⟫ ^ 2) := by
      have hsub : p - q = (p - w) - (q - w) := by abel
      rw [hsub, norm_sub_sq_real (p - w) (q - w)]; ring
    have hsin_sq : ‖p - w‖ ^ 2 * ‖q - w‖ ^ 2 - ⟪p - w, q - w⟫ ^ 2 =
        (‖p - w‖ * ‖q - w‖ * Real.sin θ) ^ 2 := by
      have hc : ⟪p - w, q - w⟫ = ‖p - w‖ * ‖q - w‖ * Real.cos θ := by
        rw [InnerProductGeometry.cos_angle]; field_simp [hp_pos.ne', hq_pos.ne']
      rw [hc]
      have hs := Real.sin_sq_add_cos_sq θ
      nlinarith
    have hsq_ge : (‖p - w‖ * Real.sin θ * ‖q - w‖) ^ 2 ≤ (‖p - q‖ * ‖q - w‖) ^ 2 := by
      nlinarith [sq_nonneg (‖q - w‖ ^ 2 - ⟪p - w, q - w⟫)]
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi
      (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _)
    have hmul : ‖p - w‖ * Real.sin θ * ‖q - w‖ ≤ ‖p - q‖ * ‖q - w‖ := by
      nlinarith [mul_nonneg (mul_nonneg hp_pos.le hsin_nn) hq_pos.le,
        mul_nonneg (norm_nonneg (p - q)) hq_pos.le]
    have h1 : ‖p - w‖ * Real.sin θ ≤ ‖p - q‖ := le_of_mul_le_mul_right hmul hq_pos
    nlinarith [hp_pos]

/-- Telescoping `arctan` formula for angles from a point `w` to points along a straight line
`t ↦ q₀ + t • d` (`‖d‖ = 1`) not passing through `w` (`h = ⟪q₀ - w, e₂⟫ > 0`). -/
private theorem angle_line_eq_arctan_sub {w q₀ d e₂ : Euc 2}
    (hd : ‖d‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : ⟪d, e₂⟫ = 0)
    (hh : 0 < ⟪q₀ - w, e₂⟫) {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    let h := ⟪q₀ - w, e₂⟫
    let x := fun t : ℝ ↦ ⟪q₀ - w, d⟫ + t
    InnerProductGeometry.angle (q₀ + t₁ • d - w) (q₀ + t₂ • d - w) =
      Real.arctan (x t₂ / h) - Real.arctan (x t₁ / h) := by
  dsimp only
  set h := ⟪q₀ - w, e₂⟫
  set x0 := ⟪q₀ - w, d⟫
  have hdec : ∀ v : Euc 2, v = ⟪v, d⟫ • d + ⟪v, e₂⟫ • e₂ := fun v ↦ by
    have hdet : det2 d e₂ ^ 2 = 1 := by
      have h1 : ‖d‖ ^ 2 * ‖e₂‖ ^ 2 = ⟪d, e₂⟫ ^ 2 + det2 d e₂ ^ 2 := by
        simp only [norm_sq_euc2, inner_euc2, det2]; ring
      rw [hd, he₂, horth] at h1; linarith
    have hne0 : det2 d e₂ ≠ 0 := by intro h0; rw [h0] at hdet; norm_num at hdet
    have hdiff_d : ⟪v - (⟪v, d⟫ • d + ⟪v, e₂⟫ • e₂), d⟫ = 0 := by
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hd, real_inner_comm d e₂, horth]; ring
    have hdiff_e : ⟪v - (⟪v, d⟫ • d + ⟪v, e₂⟫ • e₂), e₂⟫ = 0 := by
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, he₂, horth]; ring
    set z := v - (⟪v, d⟫ • d + ⟪v, e₂⟫ • e₂)
    have hz0 : z = 0 := by
      ext i
      change ⟪z, d⟫ = 0 at hdiff_d
      change ⟪z, e₂⟫ = 0 at hdiff_e
      rw [inner_euc2] at hdiff_d hdiff_e
      have h0 : z 0 * det2 d e₂ = 0 := by
        dsimp only [det2]; linear_combination e₂ 1 * hdiff_d - d 1 * hdiff_e
      have h1 : z 1 * det2 d e₂ = 0 := by
        dsimp only [det2]; linear_combination -e₂ 0 * hdiff_d + d 0 * hdiff_e
      fin_cases i
      · exact (mul_eq_zero.mp h0).resolve_right hne0
      · exact (mul_eq_zero.mp h1).resolve_right hne0
    exact sub_eq_zero.mp hz0
  have hq_dec : ∀ t : ℝ, q₀ + t • d - w = (x0 + t) • d + h • e₂ := fun t ↦ by
    have h1 := hdec (q₀ + t • d - w)
    have hd1 : ⟪q₀ + t • d - w, d⟫ = x0 + t := by
      have : q₀ + t • d - w = (q₀ - w) + t • d := by abel
      rw [this, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hd]; ring
    have he1 : ⟪q₀ + t • d - w, e₂⟫ = h := by
      have : q₀ + t • d - w = (q₀ - w) + t • d := by abel
      rw [this, inner_add_left, real_inner_smul_left, horth]; ring
    rw [hd1, he1] at h1; exact h1
  have hnorm_q : ∀ t : ℝ, ‖q₀ + t • d - w‖ = h * Real.sqrt (1 + ((x0 + t) / h) ^ 2) := fun t ↦ by
    have hsq : ‖q₀ + t • d - w‖ ^ 2 = (x0 + t) ^ 2 + h ^ 2 := by
      rw [hq_dec t, norm_add_sq_real, norm_smul, norm_smul, hd, he₂,
        real_inner_smul_left, real_inner_smul_right, horth]
      simp [sq_abs]
    have hrhs_sq : (h * Real.sqrt (1 + ((x0 + t) / h) ^ 2)) ^ 2 = (x0 + t) ^ 2 + h ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hh.ne']; ring
    have hrhs_nn : 0 ≤ h * Real.sqrt (1 + ((x0 + t) / h) ^ 2) := by positivity
    nlinarith [norm_nonneg (q₀ + t • d - w)]
  have hin : ⟪q₀ + t₁ • d - w, q₀ + t₂ • d - w⟫ = (x0 + t₁) * (x0 + t₂) + h ^ 2 := by
    rw [hq_dec t₁, hq_dec t₂, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hd, he₂,
      real_inner_comm d e₂, horth]
    ring
  set a := (x0 + t₂) / h
  set b := (x0 + t₁) / h
  have hba : b < a := div_lt_div_of_pos_right (by linarith) hh
  have hdiff_nn : 0 ≤ Real.arctan a - Real.arctan b :=
    sub_nonneg.mpr (Real.arctan_strictMono hba).le
  have hdiff_le : Real.arctan a - Real.arctan b ≤ Real.pi := by
    linarith [Real.arctan_lt_pi_div_two a, Real.neg_pi_div_two_lt_arctan b]
  have hcos_eq : ⟪q₀ + t₁ • d - w, q₀ + t₂ • d - w⟫ /
      (‖q₀ + t₁ • d - w‖ * ‖q₀ + t₂ • d - w‖) = Real.cos (Real.arctan a - Real.arctan b) := by
    rw [Real.cos_sub, Real.cos_arctan, Real.cos_arctan, Real.sin_arctan, Real.sin_arctan,
      hin, hnorm_q t₁, hnorm_q t₂]
    have hs1 : 0 < Real.sqrt (1 + a ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hs2 : 0 < Real.sqrt (1 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
    dsimp only [a, b]
    field_simp [hh.ne', hs1.ne', hs2.ne']
    ring
  rw [InnerProductGeometry.angle, hcos_eq, Real.arccos_cos hdiff_nn hdiff_le]

/-- Affine linearity of `baryCoord` along any line `(1 - t) • x + t • y`. -/
private theorem baryCoord_lineMap (σ : EuclideanSimplex 3) (x y : Euc 2) (t : ℝ) (j : Fin 3) :
    baryCoord σ j ((1 - t) • x + t • y) = (1 - t) * baryCoord σ j x + t * baryCoord σ j y := by
  let w : Fin 3 → ℝ := fun i ↦ (1 - t) * baryCoord σ i x + t * baryCoord σ i y
  have hw1 : ∑ i : Fin 3, w i = 1 := by
    simp only [w, Finset.sum_add_distrib, ← Finset.mul_sum, sum_baryCoord_eq_one]; ring
  have hcomb : (1 - t) • x + t • y = ∑ i : Fin 3, w i • σ.vertex i := by
    conv_lhs => rw [← sum_baryCoord_smul_vertex σ x, ← sum_baryCoord_smul_vertex σ y]
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [w]; module
  rw [hcomb, baryCoord_combination σ hw1 j]

/-- Exact closed-form exit time and side for a straight unit-speed ray `t ↦ p + t • d` starting at
`p ∈ σ.carrier` and entering `σ.openCarrier`. -/
private theorem simplex_ray_exit (σ : EuclideanSimplex 3) {p d : Euc 2}
    (hp : p ∈ σ.carrier) (hd : ‖d‖ = 1)
    (henter : ∃ ε > 0, ∀ τ ∈ Set.Ioo (0 : ℝ) ε, p + τ • d ∈ σ.openCarrier) :
    ∃ τ_exit : ℝ, 0 < τ_exit ∧
      (∀ τ ∈ Set.Ioo 0 τ_exit, p + τ • d ∈ σ.openCarrier) ∧
      p + τ_exit • d ∈ σ.carrier ∧
      (∃ k : Fin 3, baryCoord σ k (p + τ_exit • d) = 0 ∧
        ∀ τ > τ_exit, baryCoord σ k (p + τ • d) < 0) := by
  -- Affine formula `baryCoord σ j (p + τ • d) = b j + τ * v j` where `v j = baryCoord σ j (p + d) -
  -- b j`!
  let b : Fin 3 → ℝ := fun j ↦ baryCoord σ j p
  let v : Fin 3 → ℝ := fun j ↦ baryCoord σ j (p + d) - b j
  have haff : ∀ (j : Fin 3) (τ : ℝ), baryCoord σ j (p + τ • d) = b j + τ * v j := fun j τ ↦ by
    have hline : p + τ • d = (1 - τ) • p + τ • (p + d) := by module
    rw [hline, baryCoord_lineMap]
    dsimp only [b, v]; ring
  have hsum_v : ∑ j : Fin 3, v j = 0 := by
    have h1 := sum_baryCoord_eq_one σ (p + d)
    have h2 := sum_baryCoord_eq_one σ p
    dsimp only [v, b]; rw [Finset.sum_sub_distrib, h1, h2, sub_self]
  have hv_ne0 : ∃ j : Fin 3, v j ≠ 0 := by
    by_contra hno; push Not at hno
    have heq : p + d = p := by
      have h1 := (sum_baryCoord_smul_vertex σ (p + d)).symm
      have h2 := (sum_baryCoord_smul_vertex σ p).symm
      conv_lhs => rw [h1]
      conv_rhs => rw [h2]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : baryCoord σ j (p + d) = baryCoord σ j p := sub_eq_zero.mp (hno j)
      rw [hj]
    have hd0 : d = 0 := by
      have := congrArg (· - p) heq; simpa using this
    rw [hd0, norm_zero] at hd; norm_num at hd
  have hneg_ex : ∃ j : Fin 3, v j < 0 := by
    by_contra hno; push Not at hno
    obtain ⟨j₀, hj₀⟩ := hv_ne0
    have hpos : 0 < v j₀ := lt_of_le_of_ne (hno j₀) (Ne.symm hj₀)
    have hgt : 0 < ∑ j : Fin 3, v j :=
      Finset.sum_pos' (fun j _ ↦ hno j) ⟨j₀, Finset.mem_univ _, hpos⟩
    linarith
  set S_neg : Finset (Fin 3) := Finset.univ.filter fun j ↦ v j < 0
  have hS_ne : S_neg.Nonempty := by
    obtain ⟨j, hj⟩ := hneg_ex
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  set τ_exit := S_neg.inf' hS_ne (fun j ↦ -b j / v j)
  obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_inf' hS_ne (fun j ↦ -b j / v j)
  have hτ_eq : τ_exit = -b k / v k := hk_eq
  have hvk : v k < 0 := (Finset.mem_filter.mp hk_mem).2
  obtain ⟨ε, hε, hent⟩ := henter
  have hb_pos_neg : ∀ j ∈ S_neg, 0 < b j := by
    intro j hj
    have hvj : v j < 0 := (Finset.mem_filter.mp hj).2
    have h1 :=
        (mem_openCarrier_iff_baryCoord_pos σ _).mp (hent (ε / 2) ⟨by linarith, by linarith⟩) j
    rw [haff] at h1
    nlinarith
  have hτ_pos : 0 < τ_exit := by
    rw [hτ_eq]; exact div_pos_of_neg_of_neg (neg_neg_of_pos (hb_pos_neg k hk_mem)) hvk
  refine ⟨τ_exit, hτ_pos, ?_, ?_, k, ?_, ?_⟩
  · intro τ hτ
    rw [mem_openCarrier_iff_baryCoord_pos]
    intro j
    rw [haff]
    by_cases hvj : v j < 0
    · have hj_mem : j ∈ S_neg := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩
      have hle : τ_exit ≤ -b j / v j := Finset.inf'_le _ hj_mem
      have hlt : τ < -b j / v j := hτ.2.trans_le hle
      have hmul : -b j < τ * v j := (lt_div_iff_of_neg hvj).mp hlt
      linarith
    · push Not at hvj
      have h1 := (mem_openCarrier_iff_baryCoord_pos σ _).mp
        (hent (min (ε / 2) τ) ⟨lt_min
          (by linarith) hτ.1, (min_le_left _ _).trans_lt (by linarith)⟩) j
      rw [haff] at h1
      nlinarith [min_le_right (ε / 2) τ]
  · rw [mem_carrier_iff_baryCoord_nonneg]
    intro j
    rw [haff]
    by_cases hvj : v j < 0
    · have hj_mem : j ∈ S_neg := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj⟩
      have hle : τ_exit ≤ -b j / v j := Finset.inf'_le _ hj_mem
      have hmul : -b j ≤ τ_exit * v j := (le_div_iff_of_neg hvj).mp hle
      linarith
    · push Not at hvj
      have hbj : 0 ≤ b j := (mem_carrier_iff_baryCoord_nonneg σ p).mp hp j
      nlinarith
  · rw [haff, hτ_eq]; field_simp [hvk.ne]; ring
  · intro τ hτ
    rw [haff]
    have h0 : b k + τ_exit * v k = 0 := by rw [hτ_eq]; field_simp [hvk.ne]; ring
    nlinarith

/-- A local unit-speed isometric curve `x : (a, b) → Euc 2` (`∀ s t` nearby, `‖x s - x t‖ = |s -
t|`)
is globally affine `x t = x t₀ + (t - t₀) • d` (`‖d‖ = 1`) on the whole interval `(a, b)`. -/
private theorem local_unit_speed_is_line {a b : ℝ} (hab : a < b) {x : ℝ → Euc 2}
    (hloc : ∀ t ∈ Set.Ioo a b, ∃ r > 0, Set.Ioo (t - r) (t + r) ⊆ Set.Ioo a b ∧
      ∀ s₁ ∈ Set.Ioo (t - r) (t + r), ∀ s₂ ∈ Set.Ioo (t - r) (t + r),
        ‖x s₁ - x s₂‖ = |s₁ - s₂|) :
    ∃ (p d : Euc 2), ‖d‖ = 1 ∧ ∀ t ∈ Set.Ioo a b, x t = p + t • d := by
  -- Helper: on any interval where `‖x s₁ - x s₂‖ = |s₁ - s₂|` holds for ALL pairs, `x` is a line!
  have hseg_line : ∀ {u v : ℝ} (huv : u < v),
      (∀ s₁ ∈ Set.Ioo u v, ∀ s₂ ∈ Set.Ioo u v, ‖x s₁ - x s₂‖ = |s₁ - s₂|) →
      ∃ d : Euc 2, ‖d‖ = 1 ∧ ∀ s₁ ∈ Set.Ioo u v, ∀ s₂ ∈ Set.Ioo u v,
        x s₂ - x s₁ = (s₂ - s₁) • d := by
    intro u v huv hiso
    set m₁ := (2 * u + v) / 3
    set m₂ := (u + 2 * v) / 3
    have hm1 : m₁ ∈ Set.Ioo u v := ⟨by dsimp only [m₁]; linarith, by dsimp only [m₁]; linarith⟩
    have hm2 : m₂ ∈ Set.Ioo u v := ⟨by dsimp only [m₂]; linarith, by dsimp only [m₂]; linarith⟩
    have hm12 : 0 < m₂ - m₁ := by dsimp only [m₁, m₂]; linarith
    set d := (m₂ - m₁)⁻¹ • (x m₂ - x m₁)
    have hd : ‖d‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm12.le), hiso m₂ hm2 m₁ hm1,
        abs_of_pos hm12, inv_mul_cancel₀ hm12.ne']
    have hpt : ∀ s ∈ Set.Ioo u v, x s - x m₁ = (s - m₁) • d := fun s hs ↦ by
      have h1 : ‖x s - x m₁‖ = |s - m₁| := hiso s hs m₁ hm1
      have h2 : ‖x s - x m₂‖ = |s - m₂| := hiso s hs m₂ hm2
      have hsub : x s - x m₂ = (x s - x m₁) - (m₂ - m₁) • d := by
        dsimp only [d]; rw [smul_smul, mul_inv_cancel₀ hm12.ne', one_smul]; abel
      have hsq2 : ‖x s - x m₂‖ ^ 2 = (s - m₂) ^ 2 := by rw [h2, sq_abs]
      have hsq1 : ‖x s - x m₁‖ ^ 2 = (s - m₁) ^ 2 := by rw [h1, sq_abs]
      rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hm12.le, hd, mul_one,
        inner_smul_right, hsq1] at hsq2
      have hin : ⟪x s - x m₁, d⟫ = s - m₁ := by nlinarith
      have hdiff_sq : ‖(x s - x m₁) - (s - m₁) • d‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hsq1, norm_smul, hd, mul_one, Real.norm_eq_abs, sq_abs,
          inner_smul_right, hin]
        ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
    exact ⟨d, hd, fun s₁ hs₁ s₂ hs₂ ↦ by
      have := congrArg₂ (· - ·) (hpt s₂ hs₂) (hpt s₁ hs₁)
      simp only [sub_sub_sub_cancel_right] at this
      rw [this, ← sub_smul, sub_sub_sub_cancel_right]⟩
  -- Pick basepoint `t₀ = (a + b) / 2` and show by connectedness `x t = p + t • d` on all `(a, b)`!
  set t₀ := (a + b) / 2
  have ht₀ : t₀ ∈ Set.Ioo a b := ⟨by dsimp only [t₀]; linarith, by dsimp only [t₀]; linarith⟩
  obtain ⟨r₀, hr₀, hsub₀, hiso₀⟩ := hloc t₀ ht₀
  obtain ⟨d, hd, hline₀⟩ := hseg_line (by linarith : t₀ - r₀ < t₀ + r₀) hiso₀
  set p := x t₀ - t₀ • d
  let S : Set ℝ := {t ∈ Set.Ioo a b | ∃ ε > 0, Set.Ioo (t - ε) (t + ε) ⊆ Set.Ioo a b ∧
    ∀ s ∈ Set.Ioo (t - ε) (t + ε), x s = p + s • d}
  have hS_ne : t₀ ∈ S := ⟨ht₀, r₀, hr₀, hsub₀, fun s hs ↦ by
    have h := hline₀ t₀ ⟨by linarith, by linarith⟩ s hs
    have : x s = x t₀ + (s - t₀) • d := by rw [← h]; abel
    rw [this]; dsimp only [p]; module⟩
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    rintro t ⟨ht, ε, hε, hsub, heq⟩
    refine ⟨ε / 2, by linarith, fun s hs ↦ ?_⟩
    have hst : |s - t| < ε / 2 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
    have hs_in : Set.Ioo (s - ε / 2) (s + ε / 2) ⊆ Set.Ioo (t - ε) (t + ε) := fun w hw ↦
      ⟨by linarith [(abs_lt.mp hst).1, hw.1], by linarith [(abs_lt.mp hst).2, hw.2]⟩
    exact ⟨hsub (hs_in ⟨by linarith, by linarith⟩), ε / 2, by linarith, hs_in.trans hsub,
      fun w hw ↦ heq w (hs_in hw)⟩
  -- Complement in `Ioo a b` is also open (because any `t ∈ Ioo a b` is locally affine `x s = p' + s
  -- • d'`;
  -- if `S` touches its neighborhood, then `d' = d` and `p' = p`, so `t ∈ S`!).
  have hSc_open : IsOpen (Set.Ioo a b \ S) := by
    rw [Metric.isOpen_iff]
    rintro t ⟨ht, htS⟩
    obtain ⟨r, hr, hsub, hiso⟩ := hloc t ht
    obtain ⟨d', hd', hline⟩ := hseg_line (by linarith : t - r < t + r) hiso
    refine ⟨r, hr, fun s hs ↦ ⟨hsub (by
      have hst := abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hs)
      exact ⟨by linarith, by linarith⟩), fun hsS ↦ htS ?_⟩⟩
    obtain ⟨_, ε, hε, _, heq⟩ := hsS
    have hst := abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hs)
    -- `Ioo (t - r) (t + r) ∩ Ioo (s - ε) (s + ε)` is nonempty open, so `d' = d` and `x t = p + t •
    -- d`!
    set δ := min (ε / 2) (min ((t + r - s) / 2) ((s - (t - r)) / 2))
    have hδ : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hs0 : s ∈ Set.Ioo (t - r) (t + r) := ⟨by linarith, by linarith⟩
    have hs1 : s + δ ∈ Set.Ioo (t - r) (t + r) := ⟨by linarith, by
      linarith [min_le_right (ε / 2) (min ((t + r - s) / 2) ((s - (t - r)) / 2)),
        min_le_left ((t + r - s) / 2) ((s - (t - r)) / 2)]⟩
    have hs0' : s ∈ Set.Ioo (s - ε) (s + ε) := ⟨by linarith, by linarith⟩
    have hs1' : s + δ ∈ Set.Ioo (s - ε) (s + ε) := ⟨by linarith, by
      linarith [min_le_left (ε / 2) (min ((t + r - s) / 2) ((s - (t - r)) / 2))]⟩
    have hdd : δ • d' = δ • d := by
      have h1 := hline s hs0 (s + δ) hs1
      rw [heq (s + δ) hs1', heq s hs0'] at h1
      have h2 : (p + (s + δ) • d) - (p + s • d) = δ • d := by module
      have h3 : (s + δ - s) • d' = δ • d' := by simp
      rw [h2, h3] at h1; exact h1.symm
    have hd_eq : d' = d := smul_right_injective (Euc 2) hδ.ne' hdd
    refine ⟨ht, r, hr, hsub, fun w hw ↦ ?_⟩
    have h1 := hline s hs0 w hw
    rw [heq s hs0', hd_eq] at h1
    have : x w = (p + s • d) + (w - s) • d := by rw [← h1]; abel
    rw [this]; module
  have hS_eq : S = Set.Ioo a b := by
    have hconn := isPreconnected_Ioo (a := a) (b := b)
    have hcov : Set.Ioo a b ⊆ S ∪ (Set.Ioo a b \ S) := fun t ht ↦
      by_cases (fun h : t ∈ S ↦ Or.inl h) (fun h ↦ Or.inr ⟨ht, h⟩)
    have hdisj : Set.Ioo a b ∩ (S ∩ (Set.Ioo a b \ S)) = ∅ := by ext t; simp
    by_contra hne
    have hne_c : (Set.Ioo a b ∩ (Set.Ioo a b \ S)).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      apply hne; ext t
      constructor
      · exact fun h ↦ h.1
      · intro ht; by_contra htS
        exact Set.eq_empty_iff_forall_notMem.mp hempty t ⟨ht, ht, htS⟩
    have hne_s : (Set.Ioo a b ∩ S).Nonempty := ⟨t₀, ht₀, hS_ne⟩
    have := hconn S (Set.Ioo a b \ S) hS_open hSc_open hcov hne_s hne_c
    rw [hdisj] at this; exact this.ne_empty rfl
  refine ⟨p, d, hd, fun t ht ↦ ?_⟩
  have htS : t ∈ S := hS_eq ▸ ht
  obtain ⟨_, ε, hε, _, heq⟩ := htS
  exact heq t ⟨by linarith, by linarith⟩

/-- Helper for `geodesic_exit_initial`: if a saddle-free geodesic `γ` lands in an open cell `c₀`
near corner `i₀` (with `T₀.cellVertex c₀ i₀ = u`) within the radial isometry radius, then `γ`
exits `γ 0` along a straight unit-speed ray inside `c₀.openCarrier` on `(0, t₁)`. -/
private theorem geodesic_exit_initial_open (T₀ : FlatTri3 P) {u v : P.Vertex} {L : ℝ}
    {γ : ℝ → BoundaryPoint P} (hγ : IsSaddleFreeGeodesic P u v L γ)
    {r_rad r_i0 : ℝ} (hrad : ∀ t ∈ Set.Icc 0 L, t < r_rad → dist (γ t) (γ 0) = t)
    {c₀ : T₀.Cell} {i₀ : Fin 3} (hi₀_u : T₀.cellVertex c₀ i₀ = u)
    (hr_iso : ∀ x ∈ (T₀.simplex c₀).carrier, ‖x - (T₀.simplex c₀).vertex i₀‖ < r_i0 →
      dist (T₀.chart c₀ x) (T₀.chart c₀ ((T₀.simplex c₀).vertex i₀)) =
        ‖x - (T₀.simplex c₀).vertex i₀‖)
    {t₁ : ℝ} (ht₁_pos : 0 < t₁) (ht₁_L : t₁ < L) (ht₁_rad : t₁ < r_rad)
    {x₁ : Euc 2} (hx₁ : x₁ ∈ (T₀.simplex c₀).openCarrier) (hγ₁ : γ t₁ = T₀.chart c₀ x₁)
    (hx₁_near : ‖x₁ - (T₀.simplex c₀).vertex i₀‖ < r_i0 / 2) :
    ∃ (d₀ : Euc 2) (ε : ℝ),
      ‖d₀‖ = 1 ∧ 0 < ε ∧ ε < L ∧
      ∀ t ∈ Set.Ioo 0 ε,
        (T₀.simplex c₀).vertex i₀ + t • d₀ ∈ (T₀.simplex c₀).openCarrier ∧
        γ t = T₀.chart c₀ ((T₀.simplex c₀).vertex i₀ + t • d₀) := by
  obtain ⟨r_op, hr_op, hball_op, hiso_op, hsurj_op⟩ := T₀.chart_localIsometry_open c₀ x₁ hx₁
  obtain ⟨r_loc, hr_loc, _, hloc_iso⟩ := hγ.local_iso t₁ ⟨ht₁_pos, ht₁_L⟩
  set ρ := min (min r_op r_loc) (min (r_i0 / 2 - ‖x₁ - (T₀.simplex c₀).vertex i₀‖)
    (min (r_rad - t₁) (min t₁ (L - t₁))))
  have hρ : 0 < ρ := lt_min (lt_min hr_op hr_loc) (lt_min (by linarith)
    (lt_min (by linarith) (lt_min ht₁_pos (by linarith))))
  have hρ_op : ρ ≤ r_op := (min_le_left _ _).trans (min_le_left _ _)
  have hρ_loc : ρ ≤ r_loc := (min_le_left _ _).trans (min_le_right _ _)
  have hρ_rad : ρ ≤ r_rad - t₁ :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hρ_t1 : ρ ≤ t₁ :=
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_left _ _)
  have hρ_Lt1 : ρ ≤ L - t₁ :=
      (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)
  have hlift : ∀ t ∈ Set.Ioo (t₁ - ρ) (t₁ + ρ),
      ∃ y ∈ Metric.ball x₁ r_op, T₀.chart c₀ y = γ t := fun t ht ↦ by
    have hdist : dist (γ t) (T₀.chart c₀ x₁) < r_op := by
      rw [← hγ₁, hloc_iso t ⟨by linarith [ht.1], by linarith [ht.2]⟩ t₁ ⟨by linarith, by linarith⟩]
      exact (abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩).trans_le hρ_op
    exact hsurj_op hdist
  let y : ℝ → Euc 2 := fun t ↦ if h : t ∈ Set.Ioo (t₁ - ρ) (t₁ + ρ) then (hlift t h).choose else x₁
  have hy_ball : ∀ t ∈ Set.Ioo (t₁ - ρ) (t₁ + ρ), y t ∈ Metric.ball x₁ r_op := fun t ht ↦ by
    simp only [y, ht, ↓reduceDIte]; exact (hlift t ht).choose_spec.1
  have hy_ch : ∀ t ∈ Set.Ioo (t₁ - ρ) (t₁ + ρ), T₀.chart c₀ (y t) = γ t := fun t ht ↦ by
    simp only [y, ht, ↓reduceDIte]; exact (hlift t ht).choose_spec.2
  have hy_t₁ : y t₁ = x₁ := by
    have ht1m : t₁ ∈ Set.Ioo (t₁ - ρ) (t₁ + ρ) := ⟨by linarith, by linarith⟩
    exact T₀.injOn_openCell c₀ (hball_op (hy_ball t₁ ht1m)) hx₁ ((hy_ch t₁ ht1m).trans hγ₁)
  have hy_iso : ∀ s₁ ∈ Set.Ioo (t₁ - ρ) (t₁ + ρ), ∀ s₂ ∈ Set.Ioo (t₁ - ρ) (t₁ + ρ),
      ‖y s₁ - y s₂‖ = |s₁ - s₂| := fun s₁ hs₁ s₂ hs₂ ↦ by
    rw [← dist_eq_norm, ← hiso_op (y s₁) (hy_ball s₁ hs₁) (y s₂) (hy_ball s₂ hs₂),
      hy_ch s₁ hs₁, hy_ch s₂ hs₂]
    exact hloc_iso s₁ ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
      s₂ ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
  obtain ⟨p₀, d₀, hd₀, hy_line⟩ := local_unit_speed_is_line (by linarith : t₁ - ρ < t₁ + ρ)
    (fun t ht ↦ ⟨min (t - (t₁ - ρ)) ((t₁ + ρ) - t), lt_min
      (by linarith [ht.1]) (by linarith [ht.2]),
      fun s hs ↦ ⟨by linarith [hs.1, min_le_left (t - (t₁ - ρ)) ((t₁ + ρ) - t)],
        by linarith [hs.2, min_le_right (t - (t₁ - ρ)) ((t₁ + ρ) - t)]⟩,
      fun s₁ hs₁ s₂ hs₂ ↦ hy_iso s₁
        ⟨by linarith [hs₁.1, min_le_left (t - (t₁ - ρ)) ((t₁ + ρ) - t)],
         by linarith [hs₁.2, min_le_right (t - (t₁ - ρ)) ((t₁ + ρ) - t)]⟩
        s₂
        ⟨by linarith [hs₂.1, min_le_left (t - (t₁ - ρ)) ((t₁ + ρ) - t)],
         by linarith [hs₂.2, min_le_right (t - (t₁ - ρ)) ((t₁ + ρ) - t)]⟩⟩)
  have hnorm_rad : ∀ t ∈ Set.Ioo (t₁ - ρ) (t₁ + ρ),
      ‖y t - (T₀.simplex c₀).vertex i₀‖ = t := fun t ht ↦ by
    have hyt_dist : ‖y t - x₁‖ < ρ := by
      rw [← hy_t₁, hy_iso t ht t₁ ⟨by linarith, by linarith⟩]
      exact abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hlt_r : ‖y t - (T₀.simplex c₀).vertex i₀‖ < r_i0 := by
      have htri' : ‖y t - (T₀.simplex c₀).vertex i₀‖ ≤
          ‖y t - x₁‖ + ‖x₁ - (T₀.simplex c₀).vertex i₀‖ := by
        rw [show y t - (T₀.simplex c₀).vertex i₀ =
          (y t - x₁) + (x₁ - (T₀.simplex c₀).vertex i₀) by abel]
        exact norm_add_le _ _
      have hρ_b : ρ ≤ r_i0 / 2 - ‖x₁ - (T₀.simplex c₀).vertex i₀‖ :=
        (min_le_right _ _).trans (min_le_left _ _)
      linarith [norm_nonneg (x₁ - (T₀.simplex c₀).vertex i₀)]
    have hch_i0 : T₀.chart c₀ ((T₀.simplex c₀).vertex i₀) = γ 0 := by
      rw [T₀.chart_vertex, hi₀_u, hγ.start_eq]
    rw [← hr_iso (y t) ((T₀.simplex c₀).openCarrier_subset_carrier (hball_op (hy_ball t ht)))
      hlt_r, hy_ch t ht, hch_i0]
    exact hrad t ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by linarith [ht.2])
  set t₂ := t₁ + ρ / 2
  have ht1_in : t₁ ∈ Set.Ioo (t₁ - ρ) (t₁ + ρ) := ⟨by linarith, by linarith⟩
  have ht2_in : t₂ ∈ Set.Ioo (t₁ - ρ) (t₁ + ρ) :=
      ⟨by dsimp only [t₂]; linarith, by dsimp only [t₂]; linarith⟩
  have hn1 : ‖x₁ - (T₀.simplex c₀).vertex i₀‖ = t₁ := by rw [← hy_t₁]; exact hnorm_rad t₁ ht1_in
  have hn2 : ‖(x₁ - (T₀.simplex c₀).vertex i₀) + (ρ / 2) • d₀‖ = t₁ + ρ / 2 := by
    have hsub : y t₂ - (T₀.simplex c₀).vertex i₀ =
        (x₁ - (T₀.simplex c₀).vertex i₀) + (ρ / 2) • d₀ := by
      rw [hy_line t₂ ht2_in, ← hy_t₁, hy_line t₁ ht1_in]; dsimp only [t₂]; module
    rw [← hsub]; exact hnorm_rad t₂ ht2_in
  have hin : ⟪x₁ - (T₀.simplex c₀).vertex i₀, d₀⟫ = t₁ := by
    have hsq := congrArg (· ^ 2) hn2
    rw [norm_add_sq_real, hn1, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ ρ / 2),
      hd₀, mul_one, real_inner_smul_right] at hsq
    nlinarith
  have hx₁_ray : x₁ = (T₀.simplex c₀).vertex i₀ + t₁ • d₀ := by
    have hsq : ‖(x₁ - (T₀.simplex c₀).vertex i₀) - t₁ • d₀‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hn1, norm_smul, Real.norm_of_nonneg ht₁_pos.le, hd₀, mul_one,
        real_inner_smul_right, hin]
      ring
    have hz := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
    rw [← hz]; abel
  have hp₀_eq : p₀ = (T₀.simplex c₀).vertex i₀ := by
    have := hy_line t₁ ht1_in
    rw [hy_t₁, hx₁_ray] at this
    exact add_right_cancel this.symm
  have hray_open : ∀ t ∈ Set.Ioo 0 t₁,
      (T₀.simplex c₀).vertex i₀ + t • d₀ ∈ (T₀.simplex c₀).openCarrier := fun t ht ↦ by
    have hcomb : (T₀.simplex c₀).vertex i₀ + t • d₀ =
        (1 - t / t₁) • (T₀.simplex c₀).vertex i₀ + (t / t₁) • x₁ := by
      rw [hx₁_ray, smul_add, smul_smul, div_mul_cancel₀ _ ht₁_pos.ne']; module
    rw [hcomb, mem_openCarrier_iff_baryCoord_pos]
    intro j
    rw [baryCoord_lineMap]
    have hbj_x : 0 < baryCoord (T₀.simplex c₀) j x₁ :=
      (mem_openCarrier_iff_baryCoord_pos _ _).mp hx₁ j
    have hbj_v : 0 ≤ baryCoord (T₀.simplex c₀) j ((T₀.simplex c₀).vertex i₀) := by
      rw [baryCoord_vertex]; split_ifs <;> norm_num
    have ht_pos : 0 < t / t₁ := div_pos ht.1 ht₁_pos
    have h1m_pos : 0 < 1 - t / t₁ := sub_pos.mpr ((div_lt_one ht₁_pos).mpr ht.2)
    nlinarith
  let Aset : Set ℝ := {t ∈ Set.Ioo 0 t₁ | ∃ δ > 0, Set.Ioo (t - δ) (t + δ) ⊆ Set.Ioo 0 t₁ ∧
    ∀ s ∈ Set.Ioo (t - δ) (t + δ), γ s = T₀.chart c₀ ((T₀.simplex c₀).vertex i₀ + s • d₀)}
  have hA_open : IsOpen Aset := by
    rw [Metric.isOpen_iff]
    rintro t ⟨ht, δ, hδ, hsub, heq⟩
    refine ⟨δ / 2, by linarith, fun s hs ↦ ?_⟩
    have hst := abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hs)
    have hsub' : Set.Ioo (s - δ / 2) (s + δ / 2) ⊆ Set.Ioo (t - δ) (t + δ) := fun w hw ↦
      ⟨by linarith [hw.1], by linarith [hw.2]⟩
    exact ⟨hsub (hsub' ⟨by linarith, by linarith⟩), δ / 2, by linarith, hsub'.trans hsub,
      fun w hw ↦ heq w (hsub' hw)⟩
  have hA_ne : t₁ - ρ / 2 ∈ Aset := by
    have ht_in : t₁ - ρ / 2 ∈ Set.Ioo 0 t₁ := ⟨by linarith, by linarith⟩
    refine ⟨ht_in, ρ / 4, by linarith, fun s hs ↦ ⟨by linarith [ht_in.1, hs.1],
        by linarith [hs.2]⟩, fun s hs ↦ ?_⟩
    have hs_in : s ∈ Set.Ioo (t₁ - ρ) (t₁ + ρ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [← hy_ch s hs_in, hy_line s hs_in, hp₀_eq]
  have hAc_open : IsOpen (Set.Ioo 0 t₁ \ Aset) := by
    rw [Metric.isOpen_iff]
    rintro t ⟨ht, htA⟩
    by_cases hmatch : γ t = T₀.chart c₀ ((T₀.simplex c₀).vertex i₀ + t • d₀)
    · exfalso; apply htA
      set q := (T₀.simplex c₀).vertex i₀ + t • d₀
      have hq_op : q ∈ (T₀.simplex c₀).openCarrier := hray_open t ht
      obtain ⟨rq, hrq, hball_q, hiso_q, hsurj_q⟩ := T₀.chart_localIsometry_open c₀ q hq_op
      obtain ⟨rl, hrl, _, hiso_l⟩ := hγ.local_iso t ⟨ht.1, ht.2.trans ht₁_L⟩
      set δ := min (min rq rl) (min (r_i0 / 2 - t) (min t (t₁ - t)))
      have hδ : 0 < δ := lt_min (lt_min hrq hrl) (lt_min (by
        have : t < ‖x₁ - (T₀.simplex c₀).vertex i₀‖ := hn1.symm ▸ ht.2; linarith)
        (lt_min ht.1 (sub_pos.mpr ht.2)))
      have hδ_rq : δ ≤ rq := (min_le_left _ _).trans (min_le_left _ _)
      have hδ_rl : δ ≤ rl := (min_le_left _ _).trans (min_le_right _ _)
      have hδ_t : δ ≤ t := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
      have hδ_t1 : δ ≤ t₁ - t :=
          ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
      have hlift_q : ∀ s ∈ Set.Ioo (t - δ) (t + δ),
          ∃ z ∈ Metric.ball q rq, T₀.chart c₀ z = γ s := fun s hs ↦ by
        refine hsurj_q ?_
        rw [Metric.mem_ball, ← hmatch, hiso_l s ⟨by linarith [hs.1], by linarith [hs.2]⟩
          t ⟨by linarith, by linarith⟩]
        exact (abs_sub_lt_iff.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩).trans_le hδ_rq
      let z : ℝ → Euc 2 :=
          fun s ↦ if h : s ∈ Set.Ioo (t - δ) (t + δ) then (hlift_q s h).choose else q
      have hz_ball : ∀ s ∈ Set.Ioo (t - δ) (t + δ), z s ∈ Metric.ball q rq := fun s hs ↦ by
        simp only [z, hs, ↓reduceDIte]; exact (hlift_q s hs).choose_spec.1
      have hz_ch : ∀ s ∈ Set.Ioo (t - δ) (t + δ), T₀.chart c₀ (z s) = γ s := fun s hs ↦ by
        simp only [z, hs, ↓reduceDIte]; exact (hlift_q s hs).choose_spec.2
      have hz_t : z t = q := T₀.injOn_openCell c₀ (hball_q (hz_ball t ⟨by linarith, by linarith⟩))
        hq_op ((hz_ch t ⟨by linarith, by linarith⟩).trans hmatch)
      have hz_iso : ∀ s₁ ∈ Set.Ioo (t - δ) (t + δ), ∀ s₂ ∈ Set.Ioo (t - δ) (t + δ),
          ‖z s₁ - z s₂‖ = |s₁ - s₂| := fun s₁ hs₁ s₂ hs₂ ↦ by
        rw [← dist_eq_norm, ← hiso_q (z s₁) (hz_ball s₁ hs₁) (z s₂) (hz_ball s₂ hs₂),
          hz_ch s₁ hs₁, hz_ch s₂ hs₂]
        exact hiso_l s₁ ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
          s₂ ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
      obtain ⟨p', d', hd', hz_line⟩ := local_unit_speed_is_line (by linarith : t - δ < t + δ)
        (fun s hs ↦ ⟨min (s - (t - δ)) ((t + δ) - s), lt_min
          (by linarith [hs.1]) (by linarith [hs.2]),
          fun w hw ↦ ⟨by linarith [hw.1, min_le_left (s - (t - δ)) ((t + δ) - s)],
            by linarith [hw.2, min_le_right (s - (t - δ)) ((t + δ) - s)]⟩,
          fun s₁ hs₁ s₂ hs₂ ↦ hz_iso s₁
            ⟨by linarith [hs₁.1, min_le_left (s - (t - δ)) ((t + δ) - s)],
             by linarith [hs₁.2, min_le_right (s - (t - δ)) ((t + δ) - s)]⟩
            s₂
            ⟨by linarith [hs₂.1, min_le_left (s - (t - δ)) ((t + δ) - s)],
             by linarith [hs₂.2, min_le_right (s - (t - δ)) ((t + δ) - s)]⟩⟩)
      have hn_s : ∀ s ∈ Set.Ioo (t - δ) (t + δ), ‖z s - (T₀.simplex c₀).vertex i₀‖ = s :=
          fun s hs ↦ by
        have hzt : ‖z s - q‖ < δ := by
          rw [← hz_t, hz_iso s hs t ⟨by linarith, by linarith⟩]
          exact abs_sub_lt_iff.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have hlt_r : ‖z s - (T₀.simplex c₀).vertex i₀‖ < r_i0 := by
          have htri : ‖z s - (T₀.simplex c₀).vertex i₀‖ ≤
              ‖z s - q‖ + ‖q - (T₀.simplex c₀).vertex i₀‖ := by
            rw [show z s - (T₀.simplex c₀).vertex i₀ =
              (z s - q) + (q - (T₀.simplex c₀).vertex i₀) by abel]
            exact norm_add_le _ _
          have hnq : ‖q - (T₀.simplex c₀).vertex i₀‖ = t := by
            dsimp only [q]
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le, hd₀, mul_one]
          have hδb : δ ≤ r_i0 / 2 - t := (min_le_right _ _).trans (min_le_left _ _)
          linarith [norm_nonneg (x₁ - (T₀.simplex c₀).vertex i₀)]
        have hch_i0 : T₀.chart c₀ ((T₀.simplex c₀).vertex i₀) = γ 0 := by
          rw [T₀.chart_vertex, hi₀_u, hγ.start_eq]
        rw [← hr_iso (z s) ((T₀.simplex c₀).openCarrier_subset_carrier (hball_q (hz_ball s hs)))
          hlt_r, hz_ch s hs, hch_i0]
        have hs_in : s ∈ Set.Ioo 0 t₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact hrad s ⟨hs_in.1.le, hs_in.2.le.trans ht₁_L.le⟩ (hs_in.2.trans ht₁_rad)
      have ht_in' : t ∈ Set.Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
      have ht2_in' : t + δ / 2 ∈ Set.Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
      have hnq : ‖q - (T₀.simplex c₀).vertex i₀‖ = t := by
        dsimp only [q]
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le, hd₀, mul_one]
      have hn2' : ‖(q - (T₀.simplex c₀).vertex i₀) + (δ / 2) • d'‖ = t + δ / 2 := by
        have hsub : z (t + δ / 2) - (T₀.simplex c₀).vertex i₀ =
            (q - (T₀.simplex c₀).vertex i₀) + (δ / 2) • d' := by
          rw [hz_line (t + δ / 2) ht2_in', ← hz_t, hz_line t ht_in']; module
        rw [← hsub]; exact hn_s (t + δ / 2) ht2_in'
      have hin' : ⟪q - (T₀.simplex c₀).vertex i₀, d'⟫ = t := by
        have hsq := congrArg (· ^ 2) hn2'
        rw [norm_add_sq_real, hnq, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ δ / 2),
          hd', mul_one, real_inner_smul_right] at hsq
        nlinarith
      have hq_ray : q - (T₀.simplex c₀).vertex i₀ = t • d' := by
        have hsq : ‖(q - (T₀.simplex c₀).vertex i₀) - t • d'‖ ^ 2 = 0 := by
          rw [norm_sub_sq_real, hnq, norm_smul, Real.norm_of_nonneg ht.1.le, hd', mul_one,
            real_inner_smul_right, hin']
          ring
        exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
      have hd'_eq : d' = d₀ := by
        have : t • d' = t • d₀ := by
          rw [← hq_ray]; dsimp only [q]; rw [add_sub_cancel_left]
        exact smul_right_injective (Euc 2) ht.1.ne' this
      have hp'_eq : p' = (T₀.simplex c₀).vertex i₀ := by
        have := hz_line t ht_in'
        rw [hz_t, hd'_eq] at this
        exact add_right_cancel this.symm
      refine ⟨ht, δ, hδ, fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩, fun s hs ↦ ?_⟩
      rw [← hz_ch s hs, hz_line s hs, hp'_eq, hd'_eq]
    · have hcont1 : ContinuousOn γ (Set.Ioo 0 t₁) :=
        hγ.continuousOn.mono fun s hs ↦ ⟨hs.1.le, hs.2.le.trans ht₁_L.le⟩
      have hcont2 : ContinuousOn (fun s ↦ T₀.chart c₀ ((T₀.simplex c₀).vertex i₀ + s • d₀))
          (Set.Ioo 0 t₁) :=
        (T₀.lip1_chart c₀).continuousOn.comp (by fun_prop)
          (fun s hs ↦ (T₀.simplex c₀).openCarrier_subset_carrier (hray_open s hs))
      have hpos_d : 0 < dist (γ t) (T₀.chart c₀ ((T₀.simplex c₀).vertex i₀ + t • d₀)) :=
        dist_pos.mpr hmatch
      have hcont_d : ContinuousAt (fun s ↦ dist (γ s)
          (T₀.chart c₀ ((T₀.simplex c₀).vertex i₀ + s • d₀))) t :=
        (hcont1.continuousAt (isOpen_Ioo.mem_nhds ht)).dist
          (hcont2.continuousAt (isOpen_Ioo.mem_nhds ht))
      obtain ⟨δ, hδ, hball_δ⟩ := Metric.isOpen_iff.mp isOpen_Ioi
        (dist (γ t) (T₀.chart c₀ ((T₀.simplex c₀).vertex i₀ + t • d₀))) hpos_d
      obtain ⟨δ', hδ', hδ'_map⟩ := Metric.continuousAt_iff.mp hcont_d δ hδ
      set δ0 := min δ' (min t (t₁ - t))
      refine ⟨δ0, lt_min hδ' (lt_min ht.1 (sub_pos.mpr ht.2)), fun s hs ↦ ?_⟩
      have hst := abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hs)
      have hs_in : s ∈ Set.Ioo 0 t₁ :=
        ⟨by linarith [hst.1, min_le_right δ' (min t (t₁ - t)), min_le_left t (t₁ - t)],
         by linarith [hst.2, min_le_right δ' (min t (t₁ - t)), min_le_right t (t₁ - t)]⟩
      refine ⟨hs_in, fun hsA ↦ ?_⟩
      have hne_s : 0 < dist (γ s) (T₀.chart c₀ ((T₀.simplex c₀).vertex i₀ + s • d₀)) :=
        hball_δ (hδ'_map (by
          rw [Real.dist_eq]; exact (abs_lt.mpr hst).trans_le (min_le_left _ _)))
      obtain ⟨_, εs, hεs, _, heqs⟩ := hsA
      rw [heqs s ⟨by linarith, by linarith⟩, dist_self] at hne_s
      exact lt_irrefl 0 hne_s
  have hA_eq : Aset = Set.Ioo 0 t₁ := by
    have hconn := isPreconnected_Ioo (a := (0 : ℝ)) (b := t₁)
    have hcov : Set.Ioo 0 t₁ ⊆ Aset ∪ (Set.Ioo 0 t₁ \ Aset) := fun t ht ↦
      by_cases (fun h : t ∈ Aset ↦ Or.inl h) (fun h ↦ Or.inr ⟨ht, h⟩)
    by_contra hne
    have hne_c : (Set.Ioo 0 t₁ ∩ (Set.Ioo 0 t₁ \ Aset)).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
      apply hne; ext t
      exact ⟨fun h ↦ h.1, fun ht ↦ by_contra fun htA ↦
        Set.eq_empty_iff_forall_notMem.mp hempty t ⟨ht, ht, htA⟩⟩
    have := hconn Aset (Set.Ioo 0 t₁ \ Aset) hA_open hAc_open hcov
      ⟨t₁ - ρ / 2, hA_ne.1, hA_ne⟩ hne_c
    have hdisj : Set.Ioo 0 t₁ ∩ (Aset ∩ (Set.Ioo 0 t₁ \ Aset)) = ∅ := by ext t; simp
    rw [hdisj] at this; exact this.ne_empty rfl
  refine ⟨d₀, t₁, hd₀, ht₁_pos, ht₁_L, fun t ht ↦ ⟨hray_open t ht, ?_⟩⟩
  obtain ⟨_, δ, hδ, _, heq⟩ := (hA_eq ▸ ht : t ∈ Aset)
  exact heq t ⟨by linarith, by linarith⟩

/-- If a saddle-free geodesic `γ` runs locally along an open side `(c₁, k)` of `T₀` with unit
direction `sg • e` (`sg = ±1`), then it must traverse the entire side from endpoint to endpoint,
forcing `L = ‖v_{prev3 k} - v_{next3 k}‖`. -/
private theorem geodesic_along_side_length (T₀ : FlatTri3 P) {u v : P.Vertex} {L : ℝ}
    {γ : ℝ → BoundaryPoint P} (hγ : IsSaddleFreeGeodesic P u v L γ)
    (c₁ : T₀.Cell) (k : Fin 3) {t₁ τ₁ sg : ℝ}
    (ht₁_pos : 0 < t₁) (ht₁_L : t₁ < L) (hτ₁_Ioo : τ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hsg : sg = 1 ∨ sg = -1)
    (hlocal :
      let σ₁ := T₀.simplex c₁
      let A := σ₁.vertex (next3 k)
      let C := σ₁.vertex (prev3 k)
      let L_s := ‖C - A‖
      let x₁ := (1 - τ₁) • A + τ₁ • C
      let d₀ := sg • (L_s⁻¹ • (C - A))
      ∃ δ > 0, Set.Ioo (t₁ - δ) (t₁ + δ) ⊆ Set.Ioo 0 L ∧
        ∀ w ∈ Set.Ioo (t₁ - δ) (t₁ + δ),
          τ₁ * L_s + sg * (w - t₁) ∈ Set.Ioo 0 L_s ∧
          γ w = T₀.chart c₁ (x₁ + (w - t₁) • d₀)) :
    L = ‖(T₀.simplex c₁).vertex (prev3 k) - (T₀.simplex c₁).vertex (next3 k)‖ := by
  set s : T₀.Cell × Fin 3 := (c₁, k)
  set σ₁ := T₀.simplex c₁
  set σ₂ := T₀.simplex (T₀.twin s).1
  set U := sideUnfoldChart σ₁ σ₂ k (T₀.twin s).2 (T₀.chart c₁) (T₀.chart (T₀.twin s).1)
  set A := σ₁.vertex (next3 k)
  set C := σ₁.vertex (prev3 k)
  set L_s := ‖C - A‖
  have hne_k : next3 k ≠ prev3 k := next3_ne_prev3 k
  have hLs : 0 < L_s := norm_pos_iff.mpr (sub_ne_zero.mpr (σ₁.vertex_injective.ne hne_k).symm)
  set e := L_s⁻¹ • (C - A)
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLs.le), inv_mul_cancel₀ hLs.ne']
  set x₁ := (1 - τ₁) • A + τ₁ • C
  set d₀ := sg • e
  have hd₀ : ‖d₀‖ = 1 := by
    dsimp only [d₀]; rw [norm_smul, he_norm, mul_one]
    rcases hsg with rfl | rfl <;> norm_num
  set α₁ := τ₁ * L_s
  have hα₁ : α₁ ∈ Set.Ioo 0 L_s := ⟨mul_pos hτ₁_Ioo.1 hLs, by nlinarith [hτ₁_Ioo.2]⟩
  let α : ℝ → ℝ := fun t ↦ α₁ + sg * (t - t₁)
  let z : ℝ → Euc 2 := fun t ↦ x₁ + (t - t₁) • d₀
  have hz_seg : ∀ t : ℝ, z t = (1 - α t / L_s) • A + (α t / L_s) • C := fun t ↦ by
    dsimp only [z, x₁, d₀, α, α₁, e]
    rw [smul_smul, smul_smul, add_div, mul_div_cancel_right₀ _ hLs.ne',
      sub_add_eq_sub_sub, sub_smul, add_smul, smul_sub,
      show sg * (t - t₁) / L_s = (t - t₁) * (sg * L_s⁻¹) by ring]
    module
  have hz_car : ∀ t : ℝ, α t ∈ Set.Icc 0 L_s → z t ∈ σ₁.carrier := fun t ht ↦ by
    rw [hz_seg t]
    exact σ₁.convex_carrier (σ₁.vertex_mem_carrier _) (σ₁.vertex_mem_carrier _)
      (sub_nonneg.mpr ((div_le_one hLs).mpr ht.2)) (div_nonneg ht.1 hLs.le)
      (sub_add_cancel 1 (α t / L_s))
  set a := max 0 (if sg = 1 then t₁ - α₁ else t₁ + α₁ - L_s)
  set b := min L (if sg = 1 then t₁ + (L_s - α₁) else t₁ + α₁)
  have ha_lt : a < t₁ := max_lt ht₁_pos (by
    rcases hsg with rfl | rfl
    · simp only [↓reduceIte]; linarith [hα₁.1]
    · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]; linarith [hα₁.2])
  have ht₁_lt_b : t₁ < b := lt_min ht₁_L (by
    rcases hsg with rfl | rfl
    · simp only [↓reduceIte]; linarith [hα₁.2]
    · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]; linarith [hα₁.1])
  have hα_Ioo : ∀ t ∈ Set.Ioo a b, α t ∈ Set.Ioo 0 L_s := fun t ht ↦ by
    have ha' : (if sg = 1 then t₁ - α₁ else t₁ + α₁ - L_s) < t :=
      lt_of_le_of_lt (le_max_right _ _) ht.1
    have hb' : t < (if sg = 1 then t₁ + (L_s - α₁) else t₁ + α₁) :=
      lt_of_lt_of_le ht.2 (min_le_right _ _)
    rcases hsg with rfl | rfl <;>
      simp only [↓reduceIte, show (-1 : ℝ) ≠ 1 by norm_num] at ha' hb' <;>
      dsimp only [α] <;> constructor <;> linarith
  have hIoo_sub : Set.Ioo a b ⊆ Set.Ioo 0 L := fun t ht ↦
    ⟨lt_of_le_of_lt (le_max_left _ _) ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩
  obtain ⟨δ₀, hδ₀, _, hloc_eq⟩ := hlocal
  set δ_m := min δ₀ (min (t₁ - a) (b - t₁))
  have hδ_m : 0 < δ_m := lt_min hδ₀ (lt_min (sub_pos.mpr ha_lt) (sub_pos.mpr ht₁_lt_b))
  have hδ_m_0 : δ_m ≤ δ₀ := min_le_left _ _
  have hδ_m_a : δ_m ≤ t₁ - a := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_m_b : δ_m ≤ b - t₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hM_loc : ∀ w ∈ Set.Ioo (t₁ - δ_m) (t₁ + δ_m), γ w = T₀.chart c₁ (z w) := fun w hw ↦
    (hloc_eq w ⟨by linarith [hw.1], by linarith [hw.2]⟩).2
  have hagree_right : ∀ w ∈ Set.Ico t₁ b, γ w = T₀.chart c₁ (z w) := by
    set Rset := {r ∈ Set.Icc t₁ b | ∀ w ∈ Set.Ico t₁ r, γ w = T₀.chart c₁ (z w)}
    have ht1_R : t₁ ∈ Rset := ⟨⟨le_rfl, ht₁_lt_b.le⟩, fun w hw ↦ by linarith [hw.1, hw.2]⟩
    have hR_ne : Rset.Nonempty := ⟨t₁, ht1_R⟩
    have hR_bdd : BddAbove Rset := ⟨b, fun r hr ↦ hr.1.2⟩
    set tR := sSup Rset
    have htR_le : tR ≤ b := csSup_le hR_ne (fun r hr ↦ hr.1.2)
    have hR_all : ∀ w ∈ Set.Ico t₁ tR, γ w = T₀.chart c₁ (z w) := fun w hw ↦ by
      obtain ⟨r, hr, hwr⟩ := exists_lt_of_lt_csSup hR_ne hw.2
      exact hr.2 w ⟨hw.1, hwr⟩
    have hR_t₁ : t₁ < tR := by
      have hmem : t₁ + δ_m / 2 ∈ Rset :=
        ⟨⟨by linarith, by linarith⟩, fun w hw ↦ hM_loc w ⟨by linarith [hw.1], by linarith [hw.2]⟩⟩
      exact lt_of_lt_of_le (by linarith) (le_csSup hR_bdd hmem)
    have htR_eq_b : tR = b := by
      by_contra hne_b
      have htR_lt : tR < b := lt_of_le_of_ne htR_le hne_b
      have htR_ab : tR ∈ Set.Ioo a b := ⟨ha_lt.trans hR_t₁, htR_lt⟩
      have hα_tR := hα_Ioo tR htR_ab
      have hτR : α tR / L_s ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos hα_tR.1 hLs, (div_lt_one hLs).mpr hα_tR.2⟩
      have hγ_tR : γ tR = T₀.chart c₁ (z tR) := by
        have h1 : Filter.Tendsto γ (𝓝[<] tR) (𝓝 (γ tR)) :=
          (hγ.continuousOn.continuousAt (Filter.mem_of_superset
            (isOpen_Ioo.mem_nhds (hIoo_sub htR_ab)) Set.Ioo_subset_Icc_self)).continuousWithinAt
        have h2 : Filter.Tendsto (fun w ↦ T₀.chart c₁ (z w)) (𝓝[<] tR)
            (𝓝 (T₀.chart c₁ (z tR))) := by
          have hcont_z : ContinuousOn (fun w ↦ T₀.chart c₁ (z w)) (Set.Ioo a b) :=
            (T₀.lip1_chart c₁).continuousOn.comp (by fun_prop)
              (fun w hw ↦ hz_car w ⟨(hα_Ioo w hw).1.le, (hα_Ioo w hw).2.le⟩)
          exact (hcont_z.continuousAt (isOpen_Ioo.mem_nhds htR_ab)).continuousWithinAt
        have hev : γ =ᶠ[𝓝[<] tR] fun w ↦ T₀.chart c₁ (z w) :=
          Filter.eventually_of_mem (Ioo_mem_nhdsLT hR_t₁) fun w hw ↦ hR_all w ⟨hw.1.le, hw.2⟩
        exact tendsto_nhds_unique (h1.congr' hev) h2
      obtain ⟨rsR, hrsR, _, hisoR, hsurjR⟩ := T₀.chart_localIsometry_side s (α tR / L_s) hτR
      change ∀ x ∈ Metric.ball ((1 - α tR / L_s) • A + (α tR / L_s) • C) rsR,
        ∀ y ∈ Metric.ball ((1 - α tR / L_s) • A + (α tR / L_s) • C) rsR,
          dist (U x) (U y) = dist x y at hisoR
      change Metric.ball (U ((1 - α tR / L_s) • A + (α tR / L_s) • C)) rsR ⊆
        U '' Metric.ball ((1 - α tR / L_s) • A + (α tR / L_s) • C) rsR at hsurjR
      rw [← hz_seg tR] at hisoR hsurjR
      obtain ⟨rlR, hrlR, _, hiso_lR⟩ := hγ.local_iso tR (hIoo_sub htR_ab)
      set δR := min (min rsR rlR) (min (tR - t₁) (b - tR))
      have hδR : 0 < δR :=
          lt_min (lt_min hrsR hrlR) (lt_min (sub_pos.mpr hR_t₁) (sub_pos.mpr htR_lt))
      have hδR_rs : δR ≤ rsR := (min_le_left _ _).trans (min_le_left _ _)
      have hδR_rl : δR ≤ rlR := (min_le_left _ _).trans (min_le_right _ _)
      have hδR_t1 : δR ≤ tR - t₁ := (min_le_right _ _).trans (min_le_left _ _)
      have hδR_b : δR ≤ b - tR := (min_le_right _ _).trans (min_le_right _ _)
      have hUzR : U (z tR) = γ tR :=
        (sideUnfoldChart_eq_first (hz_car tR ⟨hα_tR.1.le, hα_tR.2.le⟩)).trans hγ_tR.symm
      have hliftR : ∀ w ∈ Set.Ioo (tR - δR) (tR + δR),
          ∃ yw ∈ Metric.ball (z tR) rsR, U yw = γ w := fun w hw ↦ by
        refine hsurjR ?_
        rw [Metric.mem_ball, hUzR, hiso_lR w ⟨by linarith [hw.1], by linarith [hw.2]⟩
          tR ⟨by linarith, by linarith⟩]
        exact (abs_sub_lt_iff.mpr ⟨by linarith [hw.2], by linarith [hw.1]⟩).trans_le hδR_rs
      let yR : ℝ → Euc 2 := fun w ↦
        if h : w ∈ Set.Ioo (tR - δR) (tR + δR) then (hliftR w h).choose else z tR
      have hyR_ball : ∀ w ∈ Set.Ioo (tR - δR) (tR + δR), yR w ∈ Metric.ball (z tR) rsR :=
        fun w hw ↦ by simp only [yR, hw, ↓reduceDIte]; exact (hliftR w hw).choose_spec.1
      have hyR_U : ∀ w ∈ Set.Ioo (tR - δR) (tR + δR), U (yR w) = γ w :=
        fun w hw ↦ by simp only [yR, hw, ↓reduceDIte]; exact (hliftR w hw).choose_spec.2
      have hyR_iso : ∀ s₁ ∈ Set.Ioo (tR - δR) (tR + δR), ∀ s₂ ∈ Set.Ioo (tR - δR) (tR + δR),
          ‖yR s₁ - yR s₂‖ = |s₁ - s₂| := fun s₁ hs₁ s₂ hs₂ ↦ by
        rw [← dist_eq_norm, ← hisoR (yR s₁) (hyR_ball s₁ hs₁) (yR s₂) (hyR_ball s₂ hs₂),
          hyR_U s₁ hs₁, hyR_U s₂ hs₂]
        exact hiso_lR s₁ ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
          s₂ ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
      obtain ⟨pR, dR, _, hyR_line⟩ := local_unit_speed_is_line (by linarith : tR - δR < tR + δR)
        (fun w hw ↦ ⟨min (w - (tR - δR)) ((tR + δR) - w),
          lt_min (by linarith [hw.1]) (by linarith [hw.2]),
          fun r hr ↦ ⟨by linarith [hr.1, min_le_left (w - (tR - δR)) ((tR + δR) - w)],
            by linarith [hr.2, min_le_right (w - (tR - δR)) ((tR + δR) - w)]⟩,
          fun s₁ hs₁ s₂ hs₂ ↦ hyR_iso s₁
            ⟨by linarith [hs₁.1, min_le_left (w - (tR - δR)) ((tR + δR) - w)],
             by linarith [hs₁.2, min_le_right (w - (tR - δR)) ((tR + δR) - w)]⟩
            s₂
            ⟨by linarith [hs₂.1, min_le_left (w - (tR - δR)) ((tR + δR) - w)],
             by linarith [hs₂.2, min_le_right (w - (tR - δR)) ((tR + δR) - w)]⟩⟩)
      have hyR_left : ∀ w ∈ Set.Ioo (tR - δR) tR, yR w = z w := fun w hw ↦ by
        have hw_in : w ∈ Set.Ioo (tR - δR) (tR + δR) := ⟨hw.1, by linarith [hw.2]⟩
        have hw_ab : w ∈ Set.Ioo a b := ⟨by linarith [hw.1, ha_lt], hw.2.trans htR_lt⟩
        have hzw_ball : z w ∈ Metric.ball (z tR) rsR := by
          rw [Metric.mem_ball, dist_eq_norm, show z w - z tR = (w - tR) • d₀ by
            dsimp only [z]; module, norm_smul, hd₀, mul_one, Real.norm_eq_abs,
            abs_of_neg (sub_neg.mpr hw.2)]
          linarith [hw.1]
        have hUzw : U (z w) = γ w := by
          have hαw := hα_Ioo w hw_ab
          exact (sideUnfoldChart_eq_first (hz_car w ⟨hαw.1.le, hαw.2.le⟩)).trans
            (hR_all w ⟨by linarith [hw.1], hw.2⟩).symm
        exact dist_eq_zero.mp (by
          rw [← hisoR (yR w) (hyR_ball w hw_in) (z w) hzw_ball, hyR_U w hw_in, hUzw, dist_self])
      have h1 := hyR_left (tR - δR / 2) ⟨by linarith, by linarith⟩
      have h2 := hyR_left (tR - δR / 4) ⟨by linarith, by linarith⟩
      rw [hyR_line (tR - δR / 2) ⟨by linarith, by linarith⟩] at h1
      rw [hyR_line (tR - δR / 4) ⟨by linarith, by linarith⟩] at h2
      have hdR_eq : dR = d₀ := by
        have hsub := congrArg₂ (· - ·) h2 h1
        have hl : (pR + (tR - δR / 4) • dR) - (pR + (tR - δR / 2) • dR) = (δR / 4) • dR := by
          module
        have hr : z (tR - δR / 4) - z (tR - δR / 2) = (δR / 4) • d₀ := by
          dsimp only [z]; module
        rw [hl, hr] at hsub
        exact smul_right_injective (Euc 2) (by linarith : (δR / 4 : ℝ) ≠ 0) hsub
      have hyR_all : ∀ w ∈ Set.Ioo (tR - δR) (tR + δR), yR w = z w := fun w hw ↦ by
        rw [hyR_line w hw, hdR_eq]
        have hsub2 : z w - z (tR - δR / 2) = (w - (tR - δR / 2)) • d₀ := by
          dsimp only [z]; module
        have : pR + (tR - δR / 2) • d₀ = z (tR - δR / 2) := by rwa [hdR_eq] at h1
        calc pR + w • d₀ = (pR + (tR - δR / 2) • d₀) + (w - (tR - δR / 2)) • d₀ := by module
          _ = z (tR - δR / 2) + (z w - z (tR - δR / 2)) := by rw [this, ← hsub2]
          _ = z w := by abel
      have hmem_ext : tR + δR / 2 ∈ Rset := by
        refine ⟨⟨by linarith, by linarith⟩, fun w hw ↦ ?_⟩
        by_cases hlt : w < tR
        · exact hR_all w ⟨hw.1, hlt⟩
        · have hw_in : w ∈ Set.Ioo (tR - δR) (tR + δR) := ⟨by linarith, by linarith [hw.2]⟩
          have hw_ab : w ∈ Set.Ioo a b := ⟨ha_lt.trans_le hw.1, by linarith [hw.2]⟩
          rw [← hyR_U w hw_in, hyR_all w hw_in]
          have hαw := hα_Ioo w hw_ab
          exact sideUnfoldChart_eq_first (hz_car w ⟨hαw.1.le, hαw.2.le⟩)
      have := le_csSup hR_bdd hmem_ext
      linarith
    rw [htR_eq_b] at hR_all
    exact hR_all
  have hagree_left : ∀ w ∈ Set.Ioc a t₁, γ w = T₀.chart c₁ (z w) := by
    set Lset := {l ∈ Set.Icc a t₁ | ∀ w ∈ Set.Ioc l t₁, γ w = T₀.chart c₁ (z w)}
    have ht1_L : t₁ ∈ Lset := ⟨⟨ha_lt.le, le_rfl⟩, fun w hw ↦ by linarith [hw.1, hw.2]⟩
    have hL_ne : Lset.Nonempty := ⟨t₁, ht1_L⟩
    have hL_bdd : BddBelow Lset := ⟨a, fun l hl ↦ hl.1.1⟩
    set tL := sInf Lset
    have htL_ge : a ≤ tL := le_csInf hL_ne (fun l hl ↦ hl.1.1)
    have hL_all : ∀ w ∈ Set.Ioc tL t₁, γ w = T₀.chart c₁ (z w) := fun w hw ↦ by
      obtain ⟨l, hl, hlw⟩ := exists_lt_of_csInf_lt hL_ne hw.1
      exact hl.2 w ⟨hlw, hw.2⟩
    have hL_t₁ : tL < t₁ := by
      have hmem : t₁ - δ_m / 2 ∈ Lset :=
        ⟨⟨by linarith, by linarith⟩, fun w hw ↦ hM_loc w ⟨by linarith [hw.1], by linarith [hw.2]⟩⟩
      exact lt_of_le_of_lt (csInf_le hL_bdd hmem) (by linarith)
    have htL_eq_a : tL = a := by
      by_contra hne_a
      have htL_gt : a < tL := lt_of_le_of_ne htL_ge (Ne.symm hne_a)
      have htL_ab : tL ∈ Set.Ioo a b := ⟨htL_gt, hL_t₁.trans ht₁_lt_b⟩
      have hα_tL := hα_Ioo tL htL_ab
      have hτL : α tL / L_s ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨div_pos hα_tL.1 hLs, (div_lt_one hLs).mpr hα_tL.2⟩
      have hγ_tL : γ tL = T₀.chart c₁ (z tL) := by
        have h1 : Filter.Tendsto γ (𝓝[>] tL) (𝓝 (γ tL)) :=
          (hγ.continuousOn.continuousAt (Filter.mem_of_superset
            (isOpen_Ioo.mem_nhds (hIoo_sub htL_ab)) Set.Ioo_subset_Icc_self)).continuousWithinAt
        have h2 : Filter.Tendsto (fun w ↦ T₀.chart c₁ (z w)) (𝓝[>] tL)
            (𝓝 (T₀.chart c₁ (z tL))) := by
          have hcont_z : ContinuousOn (fun w ↦ T₀.chart c₁ (z w)) (Set.Ioo a b) :=
            (T₀.lip1_chart c₁).continuousOn.comp (by fun_prop)
              (fun w hw ↦ hz_car w ⟨(hα_Ioo w hw).1.le, (hα_Ioo w hw).2.le⟩)
          exact (hcont_z.continuousAt (isOpen_Ioo.mem_nhds htL_ab)).continuousWithinAt
        have hev : γ =ᶠ[𝓝[>] tL] fun w ↦ T₀.chart c₁ (z w) :=
          Filter.eventually_of_mem (Ioo_mem_nhdsGT hL_t₁) fun w hw ↦ hL_all w ⟨hw.1, hw.2.le⟩
        exact tendsto_nhds_unique (h1.congr' hev) h2
      obtain ⟨rsL, hrsL, _, hisoL, hsurjL⟩ := T₀.chart_localIsometry_side s (α tL / L_s) hτL
      change ∀ x ∈ Metric.ball ((1 - α tL / L_s) • A + (α tL / L_s) • C) rsL,
        ∀ y ∈ Metric.ball ((1 - α tL / L_s) • A + (α tL / L_s) • C) rsL,
          dist (U x) (U y) = dist x y at hisoL
      change Metric.ball (U ((1 - α tL / L_s) • A + (α tL / L_s) • C)) rsL ⊆
        U '' Metric.ball ((1 - α tL / L_s) • A + (α tL / L_s) • C) rsL at hsurjL
      rw [← hz_seg tL] at hisoL hsurjL
      obtain ⟨rlL, hrlL, _, hiso_lL⟩ := hγ.local_iso tL (hIoo_sub htL_ab)
      set δL := min (min rsL rlL) (min (t₁ - tL) (tL - a))
      have hδL : 0 < δL :=
          lt_min (lt_min hrsL hrlL) (lt_min (sub_pos.mpr hL_t₁) (sub_pos.mpr htL_gt))
      have hδL_rs : δL ≤ rsL := (min_le_left _ _).trans (min_le_left _ _)
      have hδL_rl : δL ≤ rlL := (min_le_left _ _).trans (min_le_right _ _)
      have hδL_t1 : δL ≤ t₁ - tL := (min_le_right _ _).trans (min_le_left _ _)
      have hδL_a : δL ≤ tL - a := (min_le_right _ _).trans (min_le_right _ _)
      have hUzL : U (z tL) = γ tL :=
        (sideUnfoldChart_eq_first (hz_car tL ⟨hα_tL.1.le, hα_tL.2.le⟩)).trans hγ_tL.symm
      have hliftL : ∀ w ∈ Set.Ioo (tL - δL) (tL + δL),
          ∃ yw ∈ Metric.ball (z tL) rsL, U yw = γ w := fun w hw ↦ by
        refine hsurjL ?_
        rw [Metric.mem_ball, hUzL, hiso_lL w ⟨by linarith [hw.1], by linarith [hw.2]⟩
          tL ⟨by linarith, by linarith⟩]
        exact (abs_sub_lt_iff.mpr ⟨by linarith [hw.2], by linarith [hw.1]⟩).trans_le hδL_rs
      let yL : ℝ → Euc 2 := fun w ↦
        if h : w ∈ Set.Ioo (tL - δL) (tL + δL) then (hliftL w h).choose else z tL
      have hyL_ball : ∀ w ∈ Set.Ioo (tL - δL) (tL + δL), yL w ∈ Metric.ball (z tL) rsL :=
        fun w hw ↦ by simp only [yL, hw, ↓reduceDIte]; exact (hliftL w hw).choose_spec.1
      have hyL_U : ∀ w ∈ Set.Ioo (tL - δL) (tL + δL), U (yL w) = γ w :=
        fun w hw ↦ by simp only [yL, hw, ↓reduceDIte]; exact (hliftL w hw).choose_spec.2
      have hyL_iso : ∀ s₁ ∈ Set.Ioo (tL - δL) (tL + δL), ∀ s₂ ∈ Set.Ioo (tL - δL) (tL + δL),
          ‖yL s₁ - yL s₂‖ = |s₁ - s₂| := fun s₁ hs₁ s₂ hs₂ ↦ by
        rw [← dist_eq_norm, ← hisoL (yL s₁) (hyL_ball s₁ hs₁) (yL s₂) (hyL_ball s₂ hs₂),
          hyL_U s₁ hs₁, hyL_U s₂ hs₂]
        exact hiso_lL s₁ ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
          s₂ ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
      obtain ⟨pL, dL, _, hyL_line⟩ := local_unit_speed_is_line (by linarith : tL - δL < tL + δL)
        (fun w hw ↦ ⟨min (w - (tL - δL)) ((tL + δL) - w),
          lt_min (by linarith [hw.1]) (by linarith [hw.2]),
          fun r hr ↦ ⟨by linarith [hr.1, min_le_left (w - (tL - δL)) ((tL + δL) - w)],
            by linarith [hr.2, min_le_right (w - (tL - δL)) ((tL + δL) - w)]⟩,
          fun s₁ hs₁ s₂ hs₂ ↦ hyL_iso s₁
            ⟨by linarith [hs₁.1, min_le_left (w - (tL - δL)) ((tL + δL) - w)],
             by linarith [hs₁.2, min_le_right (w - (tL - δL)) ((tL + δL) - w)]⟩
            s₂
            ⟨by linarith [hs₂.1, min_le_left (w - (tL - δL)) ((tL + δL) - w)],
             by linarith [hs₂.2, min_le_right (w - (tL - δL)) ((tL + δL) - w)]⟩⟩)
      have hyL_right : ∀ w ∈ Set.Ioo tL (tL + δL), yL w = z w := fun w hw ↦ by
        have hw_in : w ∈ Set.Ioo (tL - δL) (tL + δL) := ⟨by linarith [hw.1], hw.2⟩
        have hw_ab : w ∈ Set.Ioo a b := ⟨htL_gt.trans hw.1, by linarith [hw.2, ht₁_lt_b]⟩
        have hzw_ball : z w ∈ Metric.ball (z tL) rsL := by
          rw [Metric.mem_ball, dist_eq_norm, show z w - z tL = (w - tL) • d₀ by
            dsimp only [z]; module, norm_smul, hd₀, mul_one, Real.norm_eq_abs,
            abs_of_pos (sub_pos.mpr hw.1)]
          linarith [hw.2]
        have hUzw : U (z w) = γ w := by
          have hαw := hα_Ioo w hw_ab
          exact (sideUnfoldChart_eq_first (hz_car w ⟨hαw.1.le, hαw.2.le⟩)).trans
            (hL_all w ⟨hw.1, by linarith [hw.2]⟩).symm
        exact dist_eq_zero.mp (by
          rw [← hisoL (yL w) (hyL_ball w hw_in) (z w) hzw_ball, hyL_U w hw_in, hUzw, dist_self])
      have h1 := hyL_right (tL + δL / 4) ⟨by linarith, by linarith⟩
      have h2 := hyL_right (tL + δL / 2) ⟨by linarith, by linarith⟩
      rw [hyL_line (tL + δL / 4) ⟨by linarith, by linarith⟩] at h1
      rw [hyL_line (tL + δL / 2) ⟨by linarith, by linarith⟩] at h2
      have hdL_eq : dL = d₀ := by
        have hsub := congrArg₂ (· - ·) h2 h1
        have hl : (pL + (tL + δL / 2) • dL) - (pL + (tL + δL / 4) • dL) = (δL / 4) • dL := by
          module
        have hr : z (tL + δL / 2) - z (tL + δL / 4) = (δL / 4) • d₀ := by
          dsimp only [z]; module
        rw [hl, hr] at hsub
        exact smul_right_injective (Euc 2) (by linarith : (δL / 4 : ℝ) ≠ 0) hsub
      have hyL_all : ∀ w ∈ Set.Ioo (tL - δL) (tL + δL), yL w = z w := fun w hw ↦ by
        rw [hyL_line w hw, hdL_eq]
        have hsub2 : z w - z (tL + δL / 4) = (w - (tL + δL / 4)) • d₀ := by
          dsimp only [z]; module
        have : pL + (tL + δL / 4) • d₀ = z (tL + δL / 4) := by rwa [hdL_eq] at h1
        calc pL + w • d₀ = (pL + (tL + δL / 4) • d₀) + (w - (tL + δL / 4)) • d₀ := by module
          _ = z (tL + δL / 4) + (z w - z (tL + δL / 4)) := by rw [this, ← hsub2]
          _ = z w := by abel
      have hmem_ext : tL - δL / 2 ∈ Lset := by
        refine ⟨⟨by linarith, by linarith⟩, fun w hw ↦ ?_⟩
        by_cases hgt : tL < w
        · exact hL_all w ⟨hgt, hw.2⟩
        · have hw_in : w ∈ Set.Ioo (tL - δL) (tL + δL) := ⟨by linarith [hw.1], by linarith⟩
          have hw_ab : w ∈ Set.Ioo a b := ⟨by linarith [hw.1], hw.2.trans_lt ht₁_lt_b⟩
          rw [← hyL_U w hw_in, hyL_all w hw_in]
          have hαw := hα_Ioo w hw_ab
          exact sideUnfoldChart_eq_first (hz_car w ⟨hαw.1.le, hαw.2.le⟩)
      have := csInf_le hL_bdd hmem_ext
      linarith
    rw [htL_eq_a] at hL_all
    exact hL_all
  have hα_a : α a ∈ Set.Icc 0 L_s := by
    have ha' : (if sg = 1 then t₁ - α₁ else t₁ + α₁ - L_s) ≤ a := le_max_right _ _
    rcases hsg with rfl | rfl <;>
      simp only [ite_true, show (-1 : ℝ) ≠ 1 by norm_num, ite_false] at ha' <;>
      dsimp only [α] <;> constructor <;> linarith [hα₁.1, hα₁.2, ha_lt]
  have hα_b : α b ∈ Set.Icc 0 L_s := by
    have hb' : b ≤ (if sg = 1 then t₁ + (L_s - α₁) else t₁ + α₁) := min_le_right _ _
    rcases hsg with rfl | rfl <;>
      simp only [ite_true, show (-1 : ℝ) ≠ 1 by norm_num, ite_false] at hb' <;>
      dsimp only [α] <;> constructor <;> linarith [hα₁.1, hα₁.2, ht₁_lt_b]
  have hγ_a : γ a = T₀.chart c₁ (z a) := by
    have : (𝓝[Set.Ioo a t₁] a).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo ha_lt.ne]; exact Set.left_mem_Icc.mpr ha_lt.le)
    have h1 : Filter.Tendsto γ (𝓝[Set.Ioo a t₁] a) (𝓝 (γ a)) :=
      (hγ.continuousOn.continuousWithinAt ⟨le_max_left 0 _, ha_lt.le.trans ht₁_L.le⟩).mono_left
        (nhdsWithin_mono a fun w hw ↦ ⟨(le_max_left 0 _).trans hw.1.le, hw.2.le.trans ht₁_L.le⟩)
    have h2 : Filter.Tendsto (fun w ↦ T₀.chart c₁ (z w)) (𝓝[Set.Ioo a t₁] a)
        (𝓝 (T₀.chart c₁ (z a))) := by
      have hcont_z : ContinuousOn (fun w ↦ T₀.chart c₁ (z w)) (Set.Icc a t₁) :=
        (T₀.lip1_chart c₁).continuousOn.comp (by fun_prop) fun w hw ↦
          hz_car w (by
            rcases hsg with rfl | rfl <;>
              dsimp only [α] at hα_a ⊢ <;> constructor <;>
              linarith [hw.1, hw.2, hα_a.1, hα_a.2, hα₁.1, hα₁.2])
      exact (hcont_z.continuousWithinAt ⟨le_rfl, ha_lt.le⟩).mono_left
        (nhdsWithin_mono a Set.Ioo_subset_Icc_self)
    have hev : γ =ᶠ[𝓝[Set.Ioo a t₁] a] fun w ↦ T₀.chart c₁ (z w) :=
      eventually_nhdsWithin_of_forall fun w hw ↦ hagree_left w ⟨hw.1, hw.2.le⟩
    exact tendsto_nhds_unique (h1.congr' hev) h2
  have hγ_b : γ b = T₀.chart c₁ (z b) := by
    have : (𝓝[Set.Ioo t₁ b] b).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo ht₁_lt_b.ne]; exact Set.right_mem_Icc.mpr ht₁_lt_b.le)
    have h1 : Filter.Tendsto γ (𝓝[Set.Ioo t₁ b] b) (𝓝 (γ b)) :=
      (hγ.continuousOn.continuousWithinAt ⟨ht₁_pos.le.trans ht₁_lt_b.le, min_le_left L _⟩).mono_left
        (nhdsWithin_mono b fun w hw ↦ ⟨ht₁_pos.le.trans hw.1.le, hw.2.le.trans (min_le_left L _)⟩)
    have h2 : Filter.Tendsto (fun w ↦ T₀.chart c₁ (z w)) (𝓝[Set.Ioo t₁ b] b)
        (𝓝 (T₀.chart c₁ (z b))) := by
      have hcont_z : ContinuousOn (fun w ↦ T₀.chart c₁ (z w)) (Set.Icc t₁ b) :=
        (T₀.lip1_chart c₁).continuousOn.comp (by fun_prop) fun w hw ↦
          hz_car w (by
            rcases hsg with rfl | rfl <;>
              dsimp only [α] at hα_b ⊢ <;> constructor <;>
              linarith [hw.1, hw.2, hα_b.1, hα_b.2, hα₁.1, hα₁.2])
      exact (hcont_z.continuousWithinAt ⟨ht₁_lt_b.le, le_rfl⟩).mono_left
        (nhdsWithin_mono b Set.Ioo_subset_Icc_self)
    have hev : γ =ᶠ[𝓝[Set.Ioo t₁ b] b] fun w ↦ T₀.chart c₁ (z w) :=
      eventually_nhdsWithin_of_forall fun w hw ↦ hagree_right w ⟨hw.1.le, hw.2⟩
    exact tendsto_nhds_unique (h1.congr' hev) h2
  have ha_eq_0 : a = 0 := by
    by_contra hne0
    have ha_pos : 0 < a := lt_of_le_of_ne (le_max_left 0 _) (Ne.symm hne0)
    have ha_r : a = if sg = 1 then t₁ - α₁ else t₁ + α₁ - L_s := by
      dsimp only [a] at ha_pos ⊢
      exact (max_eq_right_iff.mpr (by
        by_contra hlt; push Not at hlt
        have : max 0 (if sg = 1 then t₁ - α₁ else t₁ + α₁ - L_s) = 0 := max_eq_left hlt.le
        linarith))
    rcases hsg with rfl | rfl
    · simp only [↓reduceIte] at ha_r
      have hza : z a = A := by rw [hz_seg a]; dsimp only [α]; rw [ha_r]; simp
      exact hγ.no_vertex a ⟨ha_pos, ha_lt.trans ht₁_L⟩ (T₀.cellVertex c₁ (next3 k))
        (by rw [hγ_a, hza]; exact T₀.chart_vertex c₁ (next3 k))
    · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at ha_r
      have hza : z a = C := by
        rw [hz_seg a]; dsimp only [α]; rw [ha_r]
        have : α₁ + -1 * (t₁ + α₁ - L_s - t₁) = L_s := by ring
        rw [this, div_self hLs.ne']; simp
      exact hγ.no_vertex a ⟨ha_pos, ha_lt.trans ht₁_L⟩ (T₀.cellVertex c₁ (prev3 k))
        (by rw [hγ_a, hza]; exact T₀.chart_vertex c₁ (prev3 k))
  have hb_eq_L : b = L := by
    by_contra hneL
    have hb_lt : b < L := lt_of_le_of_ne (min_le_left L _) hneL
    have hb_r : b = if sg = 1 then t₁ + (L_s - α₁) else t₁ + α₁ := by
      dsimp only [b] at hb_lt ⊢
      exact min_eq_right (by
        by_contra hlt; push Not at hlt
        have : min L (if sg = 1 then t₁ + (L_s - α₁) else t₁ + α₁) = L := min_eq_left hlt.le
        linarith)
    rcases hsg with rfl | rfl
    · simp only [↓reduceIte] at hb_r
      have hzb : z b = C := by
        rw [hz_seg b]; dsimp only [α]; rw [hb_r]
        have : α₁ + 1 * (t₁ + (L_s - α₁) - t₁) = L_s := by ring
        rw [this, div_self hLs.ne']; simp
      exact hγ.no_vertex b ⟨ht₁_pos.trans ht₁_lt_b, hb_lt⟩ (T₀.cellVertex c₁ (prev3 k))
        (by rw [hγ_b, hzb]; exact T₀.chart_vertex c₁ (prev3 k))
    · simp only [show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte] at hb_r
      have hzb : z b = A := by
        rw [hz_seg b]; dsimp only [α]; rw [hb_r]
        have : α₁ + -1 * (t₁ + α₁ - t₁) = 0 := by ring
        rw [this, zero_div]; simp
      exact hγ.no_vertex b ⟨ht₁_pos.trans ht₁_lt_b, hb_lt⟩ (T₀.cellVertex c₁ (next3 k))
        (by rw [hγ_b, hzb]; exact T₀.chart_vertex c₁ (next3 k))
  have hz_vert_end : ∀ t : ℝ, α t ∈ Set.Icc 0 L_s →
      (∃ i : Fin 3, z t = σ₁.vertex i) → α t = 0 ∨ α t = L_s := by
    intro t _ ⟨i, hzi⟩
    by_cases hi1 : i = next3 k
    · left
      have h0 : (α t / L_s) • (C - A) = 0 := by
        have h1 : z t - A = (α t / L_s) • (C - A) := by rw [hz_seg t]; module
        rw [hzi, hi1] at h1
        dsimp only [A] at h1; rw [sub_self] at h1; exact h1.symm
      have hdiv : α t / L_s = 0 :=
        (smul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr (σ₁.vertex_injective.ne hne_k).symm)
      exact (div_eq_zero_iff.mp hdiv).resolve_right hLs.ne'
    · by_cases hi2 : i = prev3 k
      · right
        have h0 : (1 - α t / L_s) • (A - C) = 0 := by
          have h1 : z t - C = (1 - α t / L_s) • (A - C) := by rw [hz_seg t]; module
          rw [hzi, hi2] at h1
          dsimp only [C] at h1; rw [sub_self] at h1; exact h1.symm
        have hdiv : 1 - α t / L_s = 0 :=
          (smul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr (σ₁.vertex_injective.ne hne_k))
        have : α t / L_s = 1 := by linarith
        exact (div_eq_one_iff_eq hLs.ne').mp this
      · exfalso
        have hi3 : i = k := by
          rcases fin3_trichotomy k i with rfl | rfl | rfl
          · rfl
          · exact absurd rfl hi1
          · exact absurd rfl hi2
        have hdet0 : det2 (C - A) (z t - A) = 0 := by
          have h1 : z t - A = (α t / L_s) • (C - A) := by rw [hz_seg t]; module
          rw [h1]; simp [det2]; ring
        rw [hzi, hi3] at hdet0
        dsimp only [A, C, σ₁] at hdet0
        linarith [T₀.pos_orient_side c₁ k]
  rw [ha_eq_0] at hγ_a hα_a
  rw [hb_eq_L] at hγ_b hα_b
  have h0v := hz_vert_end 0 hα_a (T₀.chart_preimage_vertex c₁ (z 0) u (hz_car 0 hα_a)
    (hγ_a.symm.trans hγ.start_eq))
  have hLv := hz_vert_end L hα_b (T₀.chart_preimage_vertex c₁ (z L) v (hz_car L hα_b)
    (hγ_b.symm.trans hγ.end_eq))
  rcases hsg with rfl | rfl
  · have h0' : α 0 = 0 := h0v.resolve_right (by dsimp only [α]; linarith only [hα₁.2, ht₁_pos])
    have hL' : α L = L_s := hLv.resolve_left (by dsimp only [α]; linarith only [hα₁.1, ht₁_L])
    dsimp only [α] at h0' hL'; linarith only [h0', hL']
  · have h0' : α 0 = L_s := h0v.resolve_left (by dsimp only [α]; linarith only [hα₁.1, ht₁_pos])
    have hL' : α L = 0 := hLv.resolve_right (by dsimp only [α]; linarith only [hα₁.2, ht₁_L])
    dsimp only [α] at h0' hL'; linarith only [h0', hL']

/-- Any saddle-free geodesic `γ` on `∂P` either has length equal to a side length of `T₀` or
exits `γ 0` along a straight unit-speed ray inside some open cell `c₀` of `T₀` starting from a
corner `i₀` of `c₀` (`t ∈ (0, t₁]`). -/
private theorem geodesic_exit_initial (T₀ : FlatTri3 P) {u v : P.Vertex} {L : ℝ}
    {γ : ℝ → BoundaryPoint P} (hγ : IsSaddleFreeGeodesic P u v L γ) :
    (∃ s : T₀.Cell × Fin 3,
      L = ‖(T₀.simplex s.1).vertex (prev3 s.2) - (T₀.simplex s.1).vertex (next3 s.2)‖) ∨
    (∃ (c₀ : T₀.Cell) (i₀ : Fin 3) (d₀ : Euc 2) (ε : ℝ),
      ‖d₀‖ = 1 ∧ 0 < ε ∧ ε < L ∧
      ∀ t ∈ Set.Ioo 0 ε,
        (T₀.simplex c₀).vertex i₀ + t • d₀ ∈ (T₀.simplex c₀).openCarrier ∧
        γ t = T₀.chart c₀ ((T₀.simplex c₀).vertex i₀ + t • d₀)) := by
  -- Step 1: get radial neighborhood around `u` in `T₀` (same construction as Case 1 of
  -- `local_radial_subisometry`).
  obtain ⟨r_rad, hr_rad, hrad⟩ := hγ.radial_start
  set P_u : Finset (T₀.Cell × Fin 3) :=
    Finset.univ.filter fun ci : T₀.Cell × Fin 3 ↦ T₀.cellVertex ci.1 ci.2 = u
  have hPu_ne : P_u.Nonempty := by
    obtain ⟨c, i, hci⟩ := T₀.vertex_surjective u
    exact ⟨(c, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩⟩
  let r_of : T₀.Cell × Fin 3 → ℝ := fun ci ↦ (T₀.chart_radial_vertex ci.1 ci.2).choose
  have hr_pos : ∀ ci, 0 < r_of ci := fun ci ↦ (T₀.chart_radial_vertex ci.1 ci.2).choose_spec.1
  have hr_iso : ∀ ci x, x ∈ (T₀.simplex ci.1).carrier →
      ‖x - (T₀.simplex ci.1).vertex ci.2‖ < r_of ci →
      dist (T₀.chart ci.1 x) (T₀.chart ci.1 ((T₀.simplex ci.1).vertex ci.2)) =
        ‖x - (T₀.simplex ci.1).vertex ci.2‖ :=
    fun ci ↦ (T₀.chart_radial_vertex ci.1 ci.2).choose_spec.2
  set r_min : ℝ := P_u.inf' hPu_ne r_of
  have hr_min_pos : 0 < r_min := (Finset.lt_inf'_iff _).mpr fun ci _ ↦ hr_pos ci
  let K_c : T₀.Cell → Set (Euc 2) := fun c ↦
    (T₀.simplex c).carrier ∩
      ⋂ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ T₀.cellVertex c i = u),
        {x : Euc 2 | r_min / 2 ≤ ‖x - (T₀.simplex c).vertex i‖}
  have hK_closed : IsClosed (⋃ c : T₀.Cell, T₀.chart c '' K_c c) := by
    refine isClosed_iUnion_of_finite fun c ↦ ?_
    have hcomp : IsCompact (K_c c) :=
      (T₀.simplex c).isCompact_carrier.inter_right (isClosed_biInter fun i _ ↦
        isClosed_le continuous_const ((continuous_id.sub continuous_const).norm))
    exact (hcomp.image_of_continuousOn
      ((T₀.lip1_chart c).continuousOn.mono Set.inter_subset_left)).isClosed
  have hu_not : γ 0 ∉ ⋃ c : T₀.Cell, T₀.chart c '' K_c c := by
    rw [Set.mem_iUnion]; push Not
    rintro c ⟨x, ⟨hx_car, hx_far⟩, hcx⟩
    obtain ⟨i, rfl⟩ := T₀.chart_preimage_vertex c x u hx_car (hcx.trans hγ.start_eq)
    have hvi : T₀.cellVertex c i = u :=
      vertexBoundaryPoint_injective P (by decide)
        ((T₀.chart_vertex c i).symm.trans (hcx.trans hγ.start_eq))
    have hfar := Set.mem_iInter₂.mp hx_far i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hvi⟩)
    simp only [Set.mem_ofPred_eq, sub_self, norm_zero] at hfar
    linarith
  obtain ⟨r_u, hr_u, hball_u⟩ := Metric.isOpen_iff.mp hK_closed.isOpen_compl _ hu_not
  -- Helper: if ANY `t₁ ∈ (0, min L (min r_rad r_u))` lands in an open cell `c₀`, Cauchy–Schwarz
  -- forces the straight line in `c₀` to be the ray `v_{i₀} + t • d₀` on ALL `(0, t₁]`!
  have hopen_to_ray : ∀ t₁ ∈ Set.Ioo 0 (min L (min r_rad r_u)),
      ∀ (c₀ : T₀.Cell) (x₁ : Euc 2), x₁ ∈ (T₀.simplex c₀).openCarrier →
      γ t₁ = T₀.chart c₀ x₁ →
      ∃ (i₀ : Fin 3) (d₀ : Euc 2) (ε : ℝ),
        ‖d₀‖ = 1 ∧ 0 < ε ∧ ε < L ∧
        ∀ t ∈ Set.Ioo 0 ε,
          (T₀.simplex c₀).vertex i₀ + t • d₀ ∈ (T₀.simplex c₀).openCarrier ∧
          γ t = T₀.chart c₀ ((T₀.simplex c₀).vertex i₀ + t • d₀) := by
    intro t₁ ht₁ c₀ x₁ hx₁ hγ₁
    have ht₁_L : t₁ < L := ht₁.2.trans_le (min_le_left _ _)
    have ht₁_rad : t₁ < r_rad := ht₁.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have ht₁_u : t₁ < r_u := ht₁.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hdist_u : dist (γ t₁) (γ 0) = t₁ := hrad t₁ ⟨ht₁.1.le, ht₁_L.le⟩ ht₁_rad
    have hx₁_not_K : x₁ ∉ K_c c₀ := fun hxK ↦
      hball_u (by rw [Metric.mem_ball, hdist_u]; exact ht₁_u)
        (Set.mem_iUnion.mpr ⟨c₀, x₁, hxK, hγ₁.symm⟩)
    have hex_i : ∃ i₀ : Fin 3, T₀.cellVertex c₀ i₀ = u ∧
        ‖x₁ - (T₀.simplex c₀).vertex i₀‖ < r_min / 2 := by
      by_contra hno; push Not at hno
      exact hx₁_not_K ⟨(T₀.simplex c₀).openCarrier_subset_carrier hx₁,
        Set.mem_iInter₂.mpr fun i hi ↦ hno i (Finset.mem_filter.mp hi).2⟩
    obtain ⟨i₀, hi₀_u, hx₁_near⟩ := hex_i
    have hci₀_mem : (c₀, i₀) ∈ P_u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_u⟩
    have hr_ci₀ : r_min ≤ r_of (c₀, i₀) := Finset.inf'_le r_of hci₀_mem
    obtain ⟨d₀, ε, hd₀, hε, hεL, hray⟩ := geodesic_exit_initial_open T₀ hγ hrad hi₀_u
      (hr_iso (c₀, i₀)) ht₁.1 ht₁_L ht₁_rad hx₁ hγ₁ (by linarith)
    exact ⟨i₀, d₀, ε, hd₀, hε, hεL, hray⟩
  -- Step 2: pick a sample time `t₁ ∈ (0, min L (min r_rad r_u))` and locate `γ t₁` in `T₀`!
  set t₁ := min L (min r_rad r_u) / 2
  have ht₁_pos : 0 < t₁ := half_pos (lt_min hγ.length_pos (lt_min hr_rad hr_u))
  have ht₁_lt : t₁ < min L (min r_rad r_u) := by
    dsimp only [t₁]; linarith [lt_min hγ.length_pos (lt_min hr_rad hr_u)]
  have ht₁_L : t₁ < L := ht₁_lt.trans_le (min_le_left _ _)
  have hcov : γ t₁ ∈ ⋃ c : T₀.Cell, T₀.chart c '' (T₀.simplex c).carrier := by
    rw [T₀.closedCell_cover]; exact Set.mem_univ _
  obtain ⟨c₁, x₁, hx₁_car, hγ₁⟩ := Set.mem_iUnion.mp hcov
  by_cases hx₁_op : x₁ ∈ (T₀.simplex c₁).openCarrier
  · obtain ⟨i₀, d₀, ε, hd₀, hε, hεL, hray⟩ :=
      hopen_to_ray t₁ ⟨ht₁_pos, ht₁_lt⟩ c₁ x₁ hx₁_op hγ₁.symm
    exact Or.inr ⟨c₁, i₀, d₀, ε, hd₀, hε, hεL, hray⟩
  · -- `γ t₁` lies on an open side `s = (c₁, k)` of `T₀`!
    have hb := (mem_carrier_iff_baryCoord_nonneg (T₀.simplex c₁) x₁).mp hx₁_car
    have hex0 : ∃ k : Fin 3, baryCoord (T₀.simplex c₁) k x₁ = 0 := by
      by_contra hno; push Not at hno
      exact hx₁_op ((mem_openCarrier_iff_baryCoord_pos _ _).mpr fun k ↦
        lt_of_le_of_ne (hb k) (Ne.symm (hno k)))
    obtain ⟨k, hk0⟩ := hex0
    have hsum : baryCoord (T₀.simplex c₁) (next3 k) x₁ +
        baryCoord (T₀.simplex c₁) (prev3 k) x₁ + baryCoord (T₀.simplex c₁) k x₁ = 1 := by
      have hs := sum_baryCoord_eq_one (T₀.simplex c₁) x₁
      rw [Fin.sum_univ_three] at hs
      rcases fin3_cases_or k with rfl | rfl | rfl <;> simp only [next3, prev3] <;> linarith
    set τ₁ := baryCoord (T₀.simplex c₁) (prev3 k) x₁
    have hτ₁_def : τ₁ = baryCoord (T₀.simplex c₁) (prev3 k) x₁ := rfl
    have hx₁_eq : x₁ = (1 - τ₁) • (T₀.simplex c₁).vertex (next3 k) +
        τ₁ • (T₀.simplex c₁).vertex (prev3 k) := by
      have hs := (sum_baryCoord_smul_vertex (T₀.simplex c₁) x₁).symm
      have h1m : baryCoord (T₀.simplex c₁) (next3 k) x₁ = 1 - τ₁ := by linarith
      rw [Fin.sum_univ_three] at hs
      rcases fin3_cases_or k with rfl | rfl | rfl
      · simp only [next3, prev3] at h1m hk0 hτ₁_def ⊢
        rw [hs, hk0, zero_smul, zero_add, h1m, ← hτ₁_def]
      · simp only [next3, prev3] at h1m hk0 hτ₁_def ⊢
        rw [hs, hk0, zero_smul, add_zero, h1m, ← hτ₁_def, add_comm]
      · simp only [next3, prev3] at h1m hk0 hτ₁_def ⊢
        rw [hs, hk0, zero_smul, add_zero, h1m, ← hτ₁_def]
    have hτ₁_Ioo : τ₁ ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne (hb (prev3 k)) fun h0 ↦ ?_,
        lt_of_le_of_ne (by linarith [hb (next3 k)]) fun h1 ↦ ?_⟩
      · refine hγ.no_vertex t₁ ⟨ht₁_pos, ht₁_L⟩ (T₀.cellVertex c₁ (next3 k)) ?_
        rw [← hγ₁, hx₁_eq, ← h0, sub_zero, one_smul, zero_smul, add_zero, T₀.chart_vertex]
      · refine hγ.no_vertex t₁ ⟨ht₁_pos, ht₁_L⟩ (T₀.cellVertex c₁ (prev3 k)) ?_
        rw [← hγ₁, hx₁_eq, h1, sub_self, zero_smul, one_smul, zero_add, T₀.chart_vertex]
    set s : T₀.Cell × Fin 3 := (c₁, k)
    set σ₁ := T₀.simplex c₁; set σ₂ := T₀.simplex (T₀.twin s).1
    set φ := sideUnfoldIso σ₁ σ₂ k (T₀.twin s).2
    set U := sideUnfoldChart σ₁ σ₂ k (T₀.twin s).2 (T₀.chart c₁) (T₀.chart (T₀.twin s).1)
    obtain ⟨rs, hrs, hball_s, hiso_s, hsurj_s⟩ := T₀.chart_localIsometry_side s τ₁ hτ₁_Ioo
    change Metric.ball ((1 - τ₁) • σ₁.vertex (next3 k) + τ₁ • σ₁.vertex (prev3 k)) rs ⊆ _ at hball_s
    change ∀ x ∈ Metric.ball ((1 - τ₁) • σ₁.vertex (next3 k) + τ₁ • σ₁.vertex (prev3 k)) rs,
      ∀ y ∈ Metric.ball ((1 - τ₁) • σ₁.vertex (next3 k) + τ₁ • σ₁.vertex (prev3 k)) rs,
        dist (U x) (U y) = dist x y at hiso_s
    change Metric.ball (U ((1 - τ₁) • σ₁.vertex (next3 k) + τ₁ • σ₁.vertex (prev3 k))) rs ⊆
      U '' Metric.ball ((1 - τ₁) • σ₁.vertex (next3 k) + τ₁ • σ₁.vertex (prev3 k)) rs at hsurj_s
    rw [← hx₁_eq] at hball_s hiso_s hsurj_s
    obtain ⟨rl, hrl, _, hiso_l⟩ := hγ.local_iso t₁ ⟨ht₁_pos, ht₁_L⟩
    set ρ := min (min rs rl) (min t₁ (min L (min r_rad r_u) - t₁))
    have hρ : 0 < ρ := lt_min (lt_min hrs hrl) (lt_min ht₁_pos (sub_pos.mpr ht₁_lt))
    have hρ_rs : ρ ≤ rs := (min_le_left _ _).trans (min_le_left _ _)
    have hρ_rl : ρ ≤ rl := (min_le_left _ _).trans (min_le_right _ _)
    have hρ_rem : ρ ≤ min L (min r_rad r_u) - t₁ := (min_le_right _ _).trans (min_le_right _ _)
    have hUx₁ : U x₁ = γ t₁ := (sideUnfoldChart_eq_first hx₁_car).trans hγ₁
    have hlift : ∀ t ∈ Set.Ioo (t₁ - ρ) (t₁ + ρ), ∃ y ∈ Metric.ball x₁ rs, U y = γ t :=
        fun t ht ↦ by
      refine hsurj_s ?_
      rw [Metric.mem_ball, hUx₁, hiso_l t ⟨by linarith [ht.1], by linarith [ht.2]⟩
        t₁ ⟨by linarith, by linarith⟩]
      exact (abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩).trans_le hρ_rs
    let y : ℝ → Euc 2 :=
        fun t ↦ if h : t ∈ Set.Ioo (t₁ - ρ) (t₁ + ρ) then (hlift t h).choose else x₁
    have hy_ball : ∀ t ∈ Set.Ioo (t₁ - ρ) (t₁ + ρ), y t ∈ Metric.ball x₁ rs := fun t ht ↦ by
      simp only [y, ht, ↓reduceDIte]; exact (hlift t ht).choose_spec.1
    have hy_U : ∀ t ∈ Set.Ioo (t₁ - ρ) (t₁ + ρ), U (y t) = γ t := fun t ht ↦ by
      simp only [y, ht, ↓reduceDIte]; exact (hlift t ht).choose_spec.2
    have hy_t₁ : y t₁ = x₁ := by
      have ht1m : t₁ ∈ Set.Ioo (t₁ - ρ) (t₁ + ρ) := ⟨by linarith, by linarith⟩
      have h0 : dist (y t₁) x₁ = 0 := by
        rw [← hiso_s (y t₁) (hy_ball t₁ ht1m) x₁ (Metric.mem_ball_self hrs), hy_U t₁ ht1m, hUx₁,
          dist_self]
      exact dist_eq_zero.mp h0
    have hy_iso : ∀ s₁ ∈ Set.Ioo (t₁ - ρ) (t₁ + ρ), ∀ s₂ ∈ Set.Ioo (t₁ - ρ) (t₁ + ρ),
        ‖y s₁ - y s₂‖ = |s₁ - s₂| := fun s₁ hs₁ s₂ hs₂ ↦ by
      rw [← dist_eq_norm, ← hiso_s (y s₁) (hy_ball s₁ hs₁) (y s₂) (hy_ball s₂ hs₂),
        hy_U s₁ hs₁, hy_U s₂ hs₂]
      exact hiso_l s₁ ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
        s₂ ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
    obtain ⟨p₀, d₀, hd₀, hy_line⟩ := local_unit_speed_is_line (by linarith : t₁ - ρ < t₁ + ρ)
      (fun t ht ↦ ⟨min (t - (t₁ - ρ)) ((t₁ + ρ) - t), lt_min
        (by linarith [ht.1]) (by linarith [ht.2]),
        fun w hw ↦ ⟨by linarith [hw.1, min_le_left (t - (t₁ - ρ)) ((t₁ + ρ) - t)],
          by linarith [hw.2, min_le_right (t - (t₁ - ρ)) ((t₁ + ρ) - t)]⟩,
        fun s₁ hs₁ s₂ hs₂ ↦ hy_iso s₁
          ⟨by linarith [hs₁.1, min_le_left (t - (t₁ - ρ)) ((t₁ + ρ) - t)],
           by linarith [hs₁.2, min_le_right (t - (t₁ - ρ)) ((t₁ + ρ) - t)]⟩
          s₂
          ⟨by linarith [hs₂.1, min_le_left (t - (t₁ - ρ)) ((t₁ + ρ) - t)],
           by linarith [hs₂.2, min_le_right (t - (t₁ - ρ)) ((t₁ + ρ) - t)]⟩⟩)
    set t₂ := t₁ + ρ / 2
    have ht2_in : t₂ ∈ Set.Ioo (t₁ - ρ) (t₁ + ρ) :=
        ⟨by dsimp only [t₂]; linarith, by dsimp only [t₂]; linarith⟩
    have ht2_small : t₂ ∈ Set.Ioo 0 (min L (min r_rad r_u)) :=
      ⟨by dsimp only [t₂]; linarith, by dsimp only [t₂]; linarith⟩
    rcases hball_s (hy_ball t₂ ht2_in) with (hy2_op1 | ⟨w2, hw2_op, hφw2⟩) | hy2_seg
    · -- `y t₂ ∈ σ₁.openCarrier` → invoke `hopen_to_ray` at `t₂`!
      have hU2 : U (y t₂) = T₀.chart c₁ (y t₂) :=
        sideUnfoldChart_eq_first (σ₁.openCarrier_subset_carrier hy2_op1)
      obtain ⟨i₀, d', ε, hd', hε, hεL, hray⟩ :=
        hopen_to_ray t₂ ht2_small c₁ (y t₂) hy2_op1 ((hy_U t₂ ht2_in).symm.trans hU2)
      exact Or.inr ⟨c₁, i₀, d', ε, hd', hε, hεL, hray⟩
    · -- `y t₂ = φ w2` with `w2 ∈ σ₂.openCarrier` → invoke `hopen_to_ray` at `t₂`!
      have hU2 : U (y t₂) = T₀.chart (T₀.twin s).1 w2 := by
        rw [← hφw2]; exact T₀.sideUnfoldChart_eq_second s (σ₂.openCarrier_subset_carrier hw2_op)
      obtain ⟨i₀, d', ε, hd', hε, hεL, hray⟩ :=
        hopen_to_ray t₂ ht2_small (T₀.twin s).1 w2 hw2_op ((hy_U t₂ ht2_in).symm.trans hU2)
      exact Or.inr ⟨(T₀.twin s).1, i₀, d', ε, hd', hε, hεL, hray⟩
    · -- Both `x₁` and `y t₂` lie on `openSegment (σ₁.vertex (next3 k)) (σ₁.vertex (prev3 k))`!
      -- So `γ` runs ALONG side `s` from one endpoint to the other, giving `L = ‖C - A‖`!
      left; refine ⟨s, ?_⟩
      set A := σ₁.vertex (next3 k); set C := σ₁.vertex (prev3 k)
      set L_s := ‖C - A‖
      have hne_k : next3 k ≠ prev3 k := next3_ne_prev3 k
      have hLs : 0 < L_s := norm_pos_iff.mpr (sub_ne_zero.mpr (σ₁.vertex_injective.ne hne_k).symm)
      set e := L_s⁻¹ • (C - A)
      have he_norm : ‖e‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hLs.le), inv_mul_cancel₀ hLs.ne']
      obtain ⟨a2, b2, ha2, hb2, hab2, hy2_eq⟩ := hy2_seg
      have hsub_seg : y t₂ - x₁ = ((b2 - τ₁) * L_s) • e := by
        have ha2' : a2 = 1 - b2 := by linarith
        rw [← hy2_eq, ha2', hx₁_eq]; dsimp only [e]
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hLs.ne', mul_one]; module
      have hsub_line : y t₂ - x₁ = (ρ / 2) • d₀ := by
        rw [hy_line t₂ ht2_in, ← hy_t₁, hy_line t₁ ⟨by linarith, by linarith⟩]
        dsimp only [t₂]; module
      -- So `d₀ = σ_sign • e` with `σ_sign = ±1`!
      have habs_eq : |(b2 - τ₁) * L_s| = ρ / 2 := by
        have h1 : ‖((b2 - τ₁) * L_s) • e‖ = ‖(ρ / 2) • d₀‖ :=
          congrArg (‖·‖) (hsub_seg.symm.trans hsub_line)
        rw [norm_smul ((b2 - τ₁) * L_s) e, norm_smul (ρ / 2) d₀, he_norm, hd₀, mul_one, mul_one,
          Real.norm_eq_abs, Real.norm_of_nonneg (by linarith only [hρ] : 0 ≤ ρ / 2)] at h1
        exact h1
      -- Define the straight line `z(t) := x₁ + (t - t₁) • d₀` along `A–C`!
      -- Let `sg : ℝ := if 0 < b2 - τ₁ then 1 else -1`, so `d₀ = sg • e`!
      have hd₀_par : d₀ = e ∨ d₀ = -e := by
        rcases le_or_gt 0 ((b2 - τ₁) * L_s) with hnn | hneg
        · left
          rw [abs_of_nonneg hnn] at habs_eq
          rw [habs_eq] at hsub_seg
          exact (smul_right_injective (Euc 2) (by linarith : (ρ / 2 : ℝ) ≠ 0)
            (hsub_line.symm.trans hsub_seg))
        · right
          rw [abs_of_neg hneg] at habs_eq
          have h1 : (b2 - τ₁) * L_s = -(ρ / 2) := by linarith
          rw [h1, neg_smul, ← smul_neg] at hsub_seg
          exact (smul_right_injective (Euc 2) (by linarith : (ρ / 2 : ℝ) ≠ 0)
            (hsub_line.symm.trans hsub_seg))
      -- Parameterize `seg_pt α := (1 - α / L_s) • A + (α / L_s) • C` (`α ∈ [0, L_s]`).
      -- For `d₀ = e` (resp. `-e`), `γ t = T₀.chart c₁ (seg_pt (α₁ ± (t - t₁)))` on the whole
      -- maximal
      -- interval `(a*, b*) ⊆ (0, L)` where `α₁ ± (t - t₁) ∈ (0, L_s)`!
      -- Since `γ` hits NO vertices on `(0, L)` and DOES hit vertices at `0` and `L`, the endpoints
      -- `0` and `L` MUST hit `{0, L_s}`, forcing `L = L_s`!!
      set α₁ := τ₁ * L_s
      have hα₁ : α₁ ∈ Set.Ioo 0 L_s := ⟨mul_pos hτ₁_Ioo.1 hLs, by nlinarith [hτ₁_Ioo.2]⟩
      have hseg_eq_x : ∀ sg : ℝ, (sg = 1 ∨ sg = -1) → d₀ = sg • e →
          ∀ t : ℝ, x₁ + (t - t₁) • d₀ =
            (1 - (α₁ + sg * (t - t₁)) / L_s) • A + ((α₁ + sg * (t - t₁)) / L_s) • C := by
        intro sg _ hdg t
        rw [hdg, hx₁_eq]; dsimp only [α₁, e]
        rw [smul_smul, smul_smul, add_div, mul_div_cancel_right₀ _ hLs.ne',
          sub_add_eq_sub_sub, sub_smul, add_smul, smul_sub,
          show sg * (t - t₁) / L_s = (t - t₁) * (sg * L_s⁻¹) by ring]
        module
      have hside_force : ∀ sg : ℝ, (sg = 1 ∨ sg = -1) → d₀ = sg • e → L = L_s := by
        intro sg hsg hdg
        refine geodesic_along_side_length T₀ hγ c₁ k ht₁_pos ht₁_L hτ₁_Ioo hsg ?_
        dsimp only
        set δ := min (ρ / 2) (min (min t₁ (L - t₁)) (min α₁ (L_s - α₁)))
        have hδ : 0 < δ := lt_min (by linarith)
          (lt_min (lt_min ht₁_pos (sub_pos.mpr ht₁_L)) (lt_min hα₁.1 (sub_pos.mpr hα₁.2)))
        have hδ_ρ : δ ≤ ρ / 2 := min_le_left _ _
        have hδ_t1 : δ ≤ t₁ := ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
        have hδ_Lt1 : δ ≤ L - t₁ :=
            ((min_le_right _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
        have hδ_α1 : δ ≤ α₁ := ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
        have hδ_Lα1 : δ ≤ L_s - α₁ :=
            ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
        refine ⟨δ, hδ, fun w hw ↦ ⟨by linarith [hw.1], by linarith [hw.2]⟩, fun w hw ↦ ?_⟩
        have hαw : α₁ + sg * (w - t₁) ∈ Set.Ioo 0 L_s := by
          rcases hsg with rfl | rfl <;> constructor <;> linarith [hw.1, hw.2]
        have hw_ρ : w ∈ Set.Ioo (t₁ - ρ) (t₁ + ρ) := ⟨by linarith [hw.1], by linarith [hw.2]⟩
        have hyw : y w = x₁ + (w - t₁) • d₀ := by
          rw [hy_line w hw_ρ, ← hy_t₁, hy_line t₁ ⟨by linarith, by linarith⟩]; module
        have hcar : x₁ + (w - t₁) • d₀ ∈ σ₁.carrier := by
          rw [hseg_eq_x sg hsg hdg w]
          exact σ₁.convex_carrier (σ₁.vertex_mem_carrier _) (σ₁.vertex_mem_carrier _)
            (sub_nonneg.mpr ((div_le_one hLs).mpr hαw.2.le)) (div_nonneg hαw.1.le hLs.le)
            (sub_add_cancel 1 _)
        refine ⟨hαw, ?_⟩
        rw [← hx₁_eq, ← hdg]
        exact (hy_U w hw_ρ).symm.trans (by rw [hyw]; exact sideUnfoldChart_eq_first hcar)
      rcases hd₀_par with h1 | h2
      · exact hside_force 1 (Or.inl rfl) (by simpa using h1)
      · exact hside_force (-1) (Or.inr rfl) (by simpa using h2)

/-- One forward march step across a triangle `c` of `T₀`: starting from `p ∈ (T₀.simplex c).carrier`
moving into `(T₀.simplex c).openCarrier` along unit direction `d`, either the geodesic hits a
vertex `i_end` of `c` at `t = L`, or exits across an open side `k_exit` into `T₀.twin (c, k_exit)`.
-/
private theorem geodesic_march_step (T₀ : FlatTri3 P) {u v : P.Vertex} {L : ℝ}
    {γ : ℝ → BoundaryPoint P} (hγ : IsSaddleFreeGeodesic P u v L γ)
    {c : T₀.Cell} {t_a : ℝ} {p d : Euc 2}
    (hta0 : 0 ≤ t_a) (htaL : t_a < L) (hp : p ∈ (T₀.simplex c).carrier) (hd : ‖d‖ = 1)
    (henter : ∃ ε > 0, t_a + ε ≤ L ∧ ∀ τ ∈ Set.Ioo (0 : ℝ) ε,
      p + τ • d ∈ (T₀.simplex c).openCarrier ∧ γ (t_a + τ) = T₀.chart c (p + τ • d)) :
    ∃ (τ_exit : ℝ) (k_exit : Fin 3),
      0 < τ_exit ∧ t_a + τ_exit ≤ L ∧
      (∀ τ ∈ Set.Ioo 0 τ_exit, p + τ • d ∈ (T₀.simplex c).openCarrier ∧
        γ (t_a + τ) = T₀.chart c (p + τ • d)) ∧
      p + τ_exit • d ∈ (T₀.simplex c).carrier ∧
      γ (t_a + τ_exit) = T₀.chart c (p + τ_exit • d) ∧
      baryCoord (T₀.simplex c) k_exit (p + τ_exit • d) = 0 ∧
      (∀ τ > τ_exit, baryCoord (T₀.simplex c) k_exit (p + τ • d) < 0) ∧
      ((t_a + τ_exit = L ∧ ∃ i_end : Fin 3, p + τ_exit • d = (T₀.simplex c).vertex i_end) ∨
       (t_a + τ_exit < L ∧
         let s := (c, k_exit)
         let c' := (T₀.twin s).1
         let k' := (T₀.twin s).2
         let φ := sideUnfoldIso (T₀.simplex c) (T₀.simplex c') k_exit k'
         let φ_inv := sideUnfoldIso (T₀.simplex c') (T₀.simplex c) k' k_exit
         let p' := φ_inv (p + τ_exit • d)
         let d' := φ_inv (p + τ_exit • d + d) - p'
         p + τ_exit • d ∈ openSegment ℝ ((T₀.simplex c).vertex (next3 k_exit))
           ((T₀.simplex c).vertex (prev3 k_exit)) ∧
         p' ∈ openSegment ℝ ((T₀.simplex c').vertex (next3 k'))
           ((T₀.simplex c').vertex (prev3 k')) ∧
         ‖d'‖ = 1 ∧
         (∀ τ : ℝ, φ (p' + τ • d') = p + (τ_exit + τ) • d) ∧
         (∃ ε' > 0, (t_a + τ_exit) + ε' ≤ L ∧ ∀ τ ∈ Set.Ioo (0 : ℝ) ε',
           p' + τ • d' ∈ (T₀.simplex c').openCarrier ∧
           γ ((t_a + τ_exit) + τ) = T₀.chart c' (p' + τ • d')))) := by
  set σ := T₀.simplex c
  obtain ⟨ε₀, hε₀, hε₀L, hent₀⟩ := henter
  obtain ⟨τ_exit, hτ_pos, hτ_op, hτ_car, k_exit, hk_zero, hk_neg⟩ :=
    simplex_ray_exit σ hp hd ⟨ε₀, hε₀, fun τ hτ ↦ (hent₀ τ hτ).1⟩
  -- Step 1: match `γ (t_a + τ) = T₀.chart c (p + τ • d)` on ALL `τ ∈ (0, min τ_exit (L - t_a))`!
  set τ_lim := min τ_exit (L - t_a)
  have hτ_lim_pos : 0 < τ_lim := lt_min hτ_pos (sub_pos.mpr htaL)
  have hmatch : ∀ τ ∈ Set.Ioo 0 τ_lim, γ (t_a + τ) = T₀.chart c (p + τ • d) := by
    set Rset := {r ∈ Set.Icc 0 τ_lim | ∀ τ ∈ Set.Ioo 0 r, γ (t_a + τ) = T₀.chart c (p + τ • d)}
    have hmem0 : min ε₀ τ_lim ∈ Rset :=
      ⟨⟨le_min hε₀.le hτ_lim_pos.le, min_le_right _ _⟩,
       fun τ hτ ↦ (hent₀ τ ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩).2⟩
    have hR_ne : Rset.Nonempty := ⟨_, hmem0⟩
    have hR_bdd : BddAbove Rset := ⟨τ_lim, fun r hr ↦ hr.1.2⟩
    set r_star := sSup Rset
    have hr_pos : 0 < r_star :=
      lt_of_lt_of_le (lt_min hε₀ hτ_lim_pos) (le_csSup hR_bdd hmem0)
    have hr_le : r_star ≤ τ_lim := csSup_le hR_ne (fun r hr ↦ hr.1.2)
    have hr_all : ∀ τ ∈ Set.Ioo 0 r_star, γ (t_a + τ) = T₀.chart c (p + τ • d) := fun τ hτ ↦ by
      obtain ⟨r, hr, hτr⟩ := exists_lt_of_lt_csSup hR_ne hτ.2
      exact hr.2 τ ⟨hτ.1, hτr⟩
    have hr_eq : r_star = τ_lim := by
      by_contra hne
      have hr_lt : r_star < τ_lim := lt_of_le_of_ne hr_le hne
      have hr_τ : r_star < τ_exit := hr_lt.trans_le (min_le_left _ _)
      have hr_L : t_a + r_star < L := by linarith [hr_lt.trans_le (min_le_right _ _)]
      set q := p + r_star • d
      have hq_op : q ∈ σ.openCarrier := hτ_op r_star ⟨hr_pos, hr_τ⟩
      -- By continuity from the left, `γ (t_a + r_star) = T₀.chart c q`!
      have hγ_r : γ (t_a + r_star) = T₀.chart c q := by
        have : (𝓝[Set.Ioo 0 r_star] r_star).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp
            (by rw [closure_Ioo hr_pos.ne]; exact Set.right_mem_Icc.mpr hr_pos.le)
        have h1 : Filter.Tendsto (fun τ ↦ γ (t_a + τ)) (𝓝[Set.Ioo 0 r_star] r_star)
            (𝓝 (γ (t_a + r_star))) := by
          have hc := hγ.continuousOn.continuousAt (Filter.mem_of_superset
            (isOpen_Ioo.mem_nhds ⟨(by linarith : 0 < t_a + r_star), hr_L⟩) Set.Ioo_subset_Icc_self)
          exact (hc.comp (continuous_const.add continuous_id).continuousAt).continuousWithinAt
        have h2 : Filter.Tendsto (fun τ ↦ T₀.chart c (p + τ • d)) (𝓝[Set.Ioo 0 r_star] r_star)
            (𝓝 (T₀.chart c q)) := by
          have hc : ContinuousAt (fun τ ↦ T₀.chart c (p + τ • d)) r_star :=
            ContinuousAt.comp (f := fun τ : ℝ ↦ p + τ • d) (g := T₀.chart c)
              ((T₀.lip1_chart c).continuousOn.continuousAt (Filter.mem_of_superset
                (σ.isOpen_openCarrier.mem_nhds hq_op) σ.openCarrier_subset_carrier))
              (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
          exact hc.continuousWithinAt
        exact tendsto_nhds_unique (h1.congr' (eventually_nhdsWithin_of_forall hr_all)) h2
      -- Lift `γ` in `T₀.chart_localIsometry_open c q hq_op` to extend past `r_star`!
      obtain ⟨ro, hro, hball_o, hiso_o, hsurj_o⟩ := T₀.chart_localIsometry_open c q hq_op
      obtain ⟨rl, hrl, _, hiso_l⟩ := hγ.local_iso (t_a + r_star) ⟨by linarith, hr_L⟩
      set δ := min (min ro rl) (min r_star (τ_lim - r_star))
      have hδ : 0 < δ := lt_min (lt_min hro hrl) (lt_min hr_pos (sub_pos.mpr hr_lt))
      have hδ_ro : δ ≤ ro := (min_le_left _ _).trans (min_le_left _ _)
      have hδ_rl : δ ≤ rl := (min_le_left _ _).trans (min_le_right _ _)
      have hδ_rs : δ ≤ r_star := (min_le_right _ _).trans (min_le_left _ _)
      have hδ_rem : δ ≤ τ_lim - r_star := (min_le_right _ _).trans (min_le_right _ _)
      have hlift : ∀ τ ∈ Set.Ioo (r_star - δ) (r_star + δ),
          ∃ y ∈ Metric.ball q ro, T₀.chart c y = γ (t_a + τ) := fun τ hτ ↦ by
        refine hsurj_o ?_
        rw [Metric.mem_ball, ← hγ_r, hiso_l (t_a + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
          (t_a + r_star) ⟨by linarith, by linarith⟩]
        have : (t_a + τ) - (t_a + r_star) = τ - r_star := by ring
        rw [this]
        exact (abs_sub_lt_iff.mpr ⟨by linarith [hτ.2], by linarith [hτ.1]⟩).trans_le hδ_ro
      let y : ℝ → Euc 2 :=
          fun τ ↦ if h : τ ∈ Set.Ioo (r_star - δ) (r_star + δ) then (hlift τ h).choose else q
      have hy_ball : ∀ τ ∈ Set.Ioo (r_star - δ) (r_star + δ), y τ ∈ Metric.ball q ro :=
          fun τ hτ ↦ by
        simp only [y, hτ, ↓reduceDIte]; exact (hlift τ hτ).choose_spec.1
      have hy_ch : ∀ τ ∈ Set.Ioo (r_star - δ) (r_star + δ), T₀.chart c (y τ) = γ (t_a + τ) :=
          fun τ hτ ↦ by
        simp only [y, hτ, ↓reduceDIte]; exact (hlift τ hτ).choose_spec.2
      have hy_iso : ∀ s₁ ∈ Set.Ioo (r_star - δ) (r_star + δ),
          ∀ s₂ ∈ Set.Ioo (r_star - δ) (r_star + δ),
          ‖y s₁ - y s₂‖ = |s₁ - s₂| := fun s₁ hs₁ s₂ hs₂ ↦ by
        rw [← dist_eq_norm, ← hiso_o (y s₁) (hy_ball s₁ hs₁) (y s₂) (hy_ball s₂ hs₂),
          hy_ch s₁ hs₁, hy_ch s₂ hs₂, hiso_l (t_a + s₁) ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
            (t_a + s₂) ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩]
        congr 1; ring
      obtain ⟨p', d', _, hy_line⟩ := local_unit_speed_is_line
        (by linarith : r_star - δ < r_star + δ)
        (fun w hw ↦ ⟨min (w - (r_star - δ)) ((r_star + δ) - w),
          lt_min (by linarith [hw.1]) (by linarith [hw.2]),
          fun z hz ↦ ⟨by linarith [hz.1, min_le_left (w - (r_star - δ)) ((r_star + δ) - w)],
            by linarith [hz.2, min_le_right (w - (r_star - δ)) ((r_star + δ) - w)]⟩,
          fun s₁ hs₁ s₂ hs₂ ↦ hy_iso s₁
            ⟨by linarith [hs₁.1, min_le_left (w - (r_star - δ)) ((r_star + δ) - w)],
             by linarith [hs₁.2, min_le_right (w - (r_star - δ)) ((r_star + δ) - w)]⟩
            s₂
            ⟨by linarith [hs₂.1, min_le_left (w - (r_star - δ)) ((r_star + δ) - w)],
             by linarith [hs₂.2, min_le_right (w - (r_star - δ)) ((r_star + δ) - w)]⟩⟩)
      have hy_left : ∀ τ ∈ Set.Ioo (r_star - δ) r_star, y τ = p + τ • d := fun τ hτ ↦ by
        have hτ_in : τ ∈ Set.Ioo (r_star - δ) (r_star + δ) := ⟨hτ.1, by linarith [hτ.2]⟩
        have hτ_0 : τ ∈ Set.Ioo 0 r_star := ⟨by linarith [hτ.1], hτ.2⟩
        exact T₀.injOn_openCell c (hball_o (hy_ball τ hτ_in))
          (hτ_op τ ⟨hτ_0.1, hτ_0.2.trans hr_τ⟩) ((hy_ch τ hτ_in).trans (hr_all τ hτ_0))
      have h1 := hy_left (r_star - δ / 2) ⟨by linarith, by linarith⟩
      have h2 := hy_left (r_star - δ / 4) ⟨by linarith, by linarith⟩
      rw [hy_line (r_star - δ / 2) ⟨by linarith, by linarith⟩] at h1
      rw [hy_line (r_star - δ / 4) ⟨by linarith, by linarith⟩] at h2
      have hd'_eq : d' = d := by
        have hsub := congrArg₂ (· - ·) h2 h1
        have hl : (p' + (r_star - δ / 4) • d') - (p' + (r_star - δ / 2) • d') = (δ / 4) • d' := by
          module
        have hr : (p + (r_star - δ / 4) • d) - (p + (r_star - δ / 2) • d) = (δ / 4) • d := by module
        rw [hl, hr] at hsub
        exact smul_right_injective (Euc 2) (by linarith : (δ / 4 : ℝ) ≠ 0) hsub
      have hp'_eq : p' = p := by
        rw [hd'_eq] at h1; exact add_right_cancel h1
      have hmem_ext : r_star + δ / 2 ∈ Rset := by
        refine ⟨⟨by linarith, by linarith⟩, fun τ hτ ↦ ?_⟩
        by_cases hlt : τ < r_star
        · exact hr_all τ ⟨hτ.1, hlt⟩
        · have hτ_in : τ ∈ Set.Ioo (r_star - δ) (r_star + δ) := ⟨by linarith, by linarith [hτ.2]⟩
          rw [← hy_ch τ hτ_in, hy_line τ hτ_in, hp'_eq, hd'_eq]
      have := le_csSup hR_bdd hmem_ext
      linarith
    rw [hr_eq] at hr_all
    exact hr_all
  -- Step 2: prove `t_a + τ_exit ≤ L` (otherwise `γ L` would land inside `σ.openCarrier`!).
  have htb_le : t_a + τ_exit ≤ L := by
    by_contra hgt; push Not at hgt
    have hlim_eq : τ_lim = L - t_a := min_eq_right (by linarith)
    have hL_in : L - t_a ∈ Set.Ioo 0 τ_exit := ⟨sub_pos.mpr htaL, by linarith⟩
    have hqL_op : p + (L - t_a) • d ∈ σ.openCarrier := hτ_op (L - t_a) hL_in
    have hγL : γ L = T₀.chart c (p + (L - t_a) • d) := by
      have : (𝓝[Set.Ioo 0 (L - t_a)] (L - t_a)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by
          rw [closure_Ioo (sub_pos.mpr htaL).ne]
          exact Set.right_mem_Icc.mpr (sub_pos.mpr htaL).le)
      have h1 : Filter.Tendsto (fun τ ↦ γ (t_a + τ)) (𝓝[Set.Ioo 0 (L - t_a)] (L - t_a))
          (𝓝 (γ L)) := by
        have hmemL : t_a + (L - t_a) ∈ Set.Icc 0 L := ⟨by linarith, by linarith⟩
        have hcomp : Filter.Tendsto (fun τ ↦ γ (t_a + τ)) (𝓝[Set.Ioo 0 (L - t_a)] (L - t_a))
            (𝓝 (γ (t_a + (L - t_a)))) :=
          (hγ.continuousOn.continuousWithinAt hmemL).comp
            (s := Set.Ioo 0 (L - t_a)) (f := fun τ : ℝ ↦ t_a + τ)
            (continuous_const.add continuous_id).continuousWithinAt
            (fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
        rwa [add_sub_cancel] at hcomp
      have h2 : Filter.Tendsto (fun τ ↦ T₀.chart c (p + τ • d))
          (𝓝[Set.Ioo 0 (L - t_a)] (L - t_a)) (𝓝 (T₀.chart c (p + (L - t_a) • d))) := by
        have hc : ContinuousAt (fun τ ↦ T₀.chart c (p + τ • d)) (L - t_a) :=
          ContinuousAt.comp (f := fun τ : ℝ ↦ p + τ • d) (g := T₀.chart c)
            ((T₀.lip1_chart c).continuousOn.continuousAt (Filter.mem_of_superset
              (σ.isOpen_openCarrier.mem_nhds hqL_op) σ.openCarrier_subset_carrier))
            (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
        exact hc.continuousWithinAt
      exact tendsto_nhds_unique
        (h1.congr' (eventually_nhdsWithin_of_forall fun τ hτ ↦ hmatch τ (hlim_eq ▸ hτ))) h2
    obtain ⟨i, hi⟩ := T₀.chart_preimage_vertex c _ v (σ.openCarrier_subset_carrier hqL_op)
      (hγL.symm.trans hγ.end_eq)
    have hpos_j := (mem_openCarrier_iff_baryCoord_pos σ _).mp hqL_op (next3 i)
    rw [hi, baryCoord_vertex] at hpos_j
    have hne : next3 i ≠ i := next3_ne_self i
    simp [hne] at hpos_j
  have hlim_eq : τ_lim = τ_exit := min_eq_left (by linarith)
  rw [hlim_eq] at hmatch
  have hγ_exit : γ (t_a + τ_exit) = T₀.chart c (p + τ_exit • d) := by
    have : (𝓝[Set.Ioo 0 τ_exit] τ_exit).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo hτ_pos.ne]; exact Set.right_mem_Icc.mpr hτ_pos.le)
    have h1 : Filter.Tendsto (fun τ ↦ γ (t_a + τ)) (𝓝[Set.Ioo 0 τ_exit] τ_exit)
        (𝓝 (γ (t_a + τ_exit))) := by
      refine (hγ.continuousOn.continuousWithinAt ⟨by linarith, htb_le⟩).comp
        (f := fun τ ↦ t_a + τ) (continuous_const.add continuous_id).continuousWithinAt ?_
      intro τ hτ; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have h2 : Filter.Tendsto (fun τ ↦ T₀.chart c (p + τ • d)) (𝓝[Set.Ioo 0 τ_exit] τ_exit)
        (𝓝 (T₀.chart c (p + τ_exit • d))) := by
      refine ((T₀.lip1_chart c).continuousOn.continuousWithinAt hτ_car).comp
        (f := fun τ ↦ p + τ • d) (by fun_prop) ?_
      intro τ hτ; exact σ.openCarrier_subset_carrier (hτ_op τ hτ)
    exact tendsto_nhds_unique (h1.congr' (eventually_nhdsWithin_of_forall hmatch)) h2
  refine ⟨τ_exit, k_exit, hτ_pos, htb_le, fun τ hτ ↦ ⟨hτ_op τ hτ, hmatch τ hτ⟩,
    hτ_car, hγ_exit, hk_zero, hk_neg, ?_⟩
  rcases eq_or_lt_of_le htb_le with hL_eq | hL_lt
  · left
    refine ⟨hL_eq, T₀.chart_preimage_vertex c _ v hτ_car ?_⟩
    rw [← hγ_exit, hL_eq, hγ.end_eq]
  · right
    set q := p + τ_exit • d
    have hb := (mem_carrier_iff_baryCoord_nonneg σ q).mp hτ_car
    have hsum := sum_baryCoord_eq_one σ q
    have hcomb := sum_baryCoord_smul_vertex σ q
    set s₀ := baryCoord σ (prev3 k_exit) q
    have hs₀_def : s₀ = baryCoord σ (prev3 k_exit) q := rfl
    have h1m : baryCoord σ (next3 k_exit) q = 1 - s₀ := by
      rw [Fin.sum_univ_three] at hsum
      rcases fin3_cases_or k_exit with rfl | rfl | rfl <;>
        simp only [next3, prev3] at hk_zero hs₀_def ⊢ <;> linarith
    have hq_eq : q = (1 - s₀) • σ.vertex (next3 k_exit) + s₀ • σ.vertex (prev3 k_exit) := by
      rw [Fin.sum_univ_three] at hcomb
      rcases fin3_cases_or k_exit with rfl | rfl | rfl
      · simp only [next3, prev3] at h1m hk_zero hs₀_def ⊢
        rw [← hcomb, hk_zero, zero_smul, zero_add, h1m, ← hs₀_def]
      · simp only [next3, prev3] at h1m hk_zero hs₀_def ⊢
        rw [← hcomb, hk_zero, zero_smul, add_zero, h1m, ← hs₀_def, add_comm]
      · simp only [next3, prev3] at h1m hk_zero hs₀_def ⊢
        rw [← hcomb, hk_zero, zero_smul, add_zero, h1m, ← hs₀_def]
    have hs₀_Ioo : s₀ ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne (hb (prev3 k_exit)) fun h0 ↦ ?_,
        lt_of_le_of_ne (by linarith [hb (next3 k_exit)]) fun h1 ↦ ?_⟩
      · refine hγ.no_vertex (t_a + τ_exit) ⟨by linarith, hL_lt⟩ (T₀.cellVertex c (next3 k_exit)) ?_
        rw [hγ_exit, hq_eq, ← h0, sub_zero, one_smul, zero_smul, add_zero, T₀.chart_vertex]
      · refine hγ.no_vertex (t_a + τ_exit) ⟨by linarith, hL_lt⟩ (T₀.cellVertex c (prev3 k_exit)) ?_
        rw [hγ_exit, hq_eq, h1, sub_self, zero_smul, one_smul, zero_add, T₀.chart_vertex]
    have hq_seg : q ∈ openSegment ℝ (σ.vertex (next3 k_exit)) (σ.vertex (prev3 k_exit)) :=
      ⟨1 - s₀, s₀, sub_pos.mpr hs₀_Ioo.2, hs₀_Ioo.1, sub_add_cancel 1 s₀, hq_eq.symm⟩
    set s : T₀.Cell × Fin 3 := (c, k_exit)
    set c' := (T₀.twin s).1; set k' := (T₀.twin s).2
    set σ' := T₀.simplex c'
    set φ := sideUnfoldIso σ σ' k_exit k'
    set φ_inv := sideUnfoldIso σ' σ k' k_exit
    set U := sideUnfoldChart σ σ' k_exit k' (T₀.chart c) (T₀.chart c')
    have hsp := T₀.sideUnfoldIso_props s
    have hsp_l : ∀ x, φ_inv (φ x) = x := hsp.1
    have hsp_r : ∀ x, φ (φ_inv x) = x := hsp.2.1
    have hsp_n : φ (σ'.vertex (prev3 k')) = σ.vertex (next3 k_exit) := hsp.2.2.2.2.1
    have hsp_p : φ (σ'.vertex (next3 k')) = σ.vertex (prev3 k_exit) := hsp.2.2.2.2.2.1
    set p' := φ_inv q
    set d' := φ_inv (q + d) - p'
    have hp'_eq : p' = (1 - s₀) • σ'.vertex (prev3 k') + s₀ • σ'.vertex (next3 k') := by
      have h1 : φ ((1 - s₀) • σ'.vertex (prev3 k') + s₀ • σ'.vertex (next3 k')) = q := by
        dsimp only [φ, sideUnfoldIso]
        rw [segIso_affine]
        change (1 - s₀) • φ (σ'.vertex (prev3 k')) + s₀ • φ (σ'.vertex (next3 k')) = q
        rw [hsp_n, hsp_p, ← hq_eq]
      have := congrArg φ_inv h1
      rw [hsp_l] at this; exact this.symm
    have hp'_seg : p' ∈ openSegment ℝ (σ'.vertex (next3 k')) (σ'.vertex (prev3 k')) :=
      ⟨s₀, 1 - s₀, hs₀_Ioo.1, sub_pos.mpr hs₀_Ioo.2, by ring, by rw [hp'_eq, add_comm]⟩
    have hd'_norm : ‖d'‖ = 1 := by
      dsimp only [d', p']; rw [hsp.2.2.2.1, add_sub_cancel_left, hd]
    have hφ_line : ∀ τ : ℝ, φ (p' + τ • d') = p + (τ_exit + τ) • d := fun τ ↦ by
      have hlin : p' + τ • d' = (1 - τ) • p' + τ • φ_inv (q + d) := by dsimp only [d']; module
      rw [hlin]
      dsimp only [φ, sideUnfoldIso]
      rw [segIso_affine]
      change (1 - τ) • φ (φ_inv q) + τ • φ (φ_inv (q + d)) = p + (τ_exit + τ) • d
      rw [hsp_r q, hsp_r (q + d)]
      dsimp only [q]; module
    -- Lift `γ` in `T₀.chart_localIsometry_side s s₀ hs₀_Ioo` to cross into `σ'.openCarrier`!
    obtain ⟨rs, hrs, hball_s, hiso_s, hsurj_s⟩ := T₀.chart_localIsometry_side s s₀ hs₀_Ioo
    change Metric.ball ((1 - s₀) • σ.vertex (next3 k_exit) + s₀ • σ.vertex (prev3 k_exit)) rs ⊆
      σ.openCarrier ∪ φ '' σ'.openCarrier ∪
      openSegment ℝ (σ.vertex (next3 k_exit)) (σ.vertex (prev3 k_exit)) at hball_s
    change ∀ x ∈ Metric.ball ((1 - s₀) • σ.vertex (next3 k_exit) + s₀ • σ.vertex (prev3 k_exit)) rs,
      ∀ y ∈ Metric.ball ((1 - s₀) • σ.vertex (next3 k_exit) + s₀ • σ.vertex (prev3 k_exit)) rs,
        dist (U x) (U y) = dist x y at hiso_s
    change Metric.ball (U ((1 - s₀) • σ.vertex (next3 k_exit) + s₀ • σ.vertex (prev3 k_exit))) rs ⊆
      U '' Metric.ball
        ((1 - s₀) • σ.vertex (next3 k_exit) + s₀ • σ.vertex (prev3 k_exit)) rs at hsurj_s
    rw [← hq_eq] at hball_s hiso_s hsurj_s
    obtain ⟨rl, hrl, _, hiso_l⟩ := hγ.local_iso (t_a + τ_exit) ⟨by linarith, hL_lt⟩
    set δ := min (min rs rl) (min τ_exit (L - (t_a + τ_exit)))
    have hδ : 0 < δ := lt_min (lt_min hrs hrl) (lt_min hτ_pos (sub_pos.mpr hL_lt))
    have hδ_rs : δ ≤ rs := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_rl : δ ≤ rl := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_τ : δ ≤ τ_exit := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_rem : δ ≤ L - (t_a + τ_exit) := (min_le_right _ _).trans (min_le_right _ _)
    have hUq : U q = γ (t_a + τ_exit) := (sideUnfoldChart_eq_first hτ_car).trans hγ_exit.symm
    have hlift : ∀ τ ∈ Set.Ioo (-δ) δ, ∃ y ∈ Metric.ball q rs, U y = γ ((t_a + τ_exit) + τ) :=
      fun τ hτ ↦ by
        refine hsurj_s ?_
        rw [Metric.mem_ball, hUq, hiso_l ((t_a + τ_exit) + τ)
          ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ (t_a + τ_exit) ⟨by linarith, by linarith⟩]
        simp only [add_sub_cancel_left]
        exact (abs_lt.mpr hτ).trans_le hδ_rs
    let y : ℝ → Euc 2 := fun τ ↦ if h : τ ∈ Set.Ioo (-δ) δ then (hlift τ h).choose else q
    have hy_ball : ∀ τ ∈ Set.Ioo (-δ) δ, y τ ∈ Metric.ball q rs := fun τ hτ ↦ by
      simp only [y, hτ, ↓reduceDIte]; exact (hlift τ hτ).choose_spec.1
    have hy_U : ∀ τ ∈ Set.Ioo (-δ) δ, U (y τ) = γ ((t_a + τ_exit) + τ) := fun τ hτ ↦ by
      simp only [y, hτ, ↓reduceDIte]; exact (hlift τ hτ).choose_spec.2
    have hy_iso : ∀ s₁ ∈ Set.Ioo (-δ) δ, ∀ s₂ ∈ Set.Ioo (-δ) δ, ‖y s₁ - y s₂‖ = |s₁ - s₂| :=
      fun s₁ hs₁ s₂ hs₂ ↦ by
        rw [← dist_eq_norm, ← hiso_s (y s₁) (hy_ball s₁ hs₁) (y s₂) (hy_ball s₂ hs₂),
          hy_U s₁ hs₁, hy_U s₂ hs₂, hiso_l ((t_a + τ_exit) + s₁)
            ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
            ((t_a + τ_exit) + s₂) ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩]
        congr 1; ring
    obtain ⟨p_l, d_l, _, hy_line⟩ := local_unit_speed_is_line (by linarith : -δ < δ)
      (fun w hw ↦ ⟨min (w - (-δ)) (δ - w), lt_min (by linarith [hw.1]) (by linarith [hw.2]),
        fun z hz ↦ ⟨by linarith [hz.1, min_le_left (w - (-δ)) (δ - w)],
          by linarith [hz.2, min_le_right (w - (-δ)) (δ - w)]⟩,
        fun s₁ hs₁ s₂ hs₂ ↦ hy_iso s₁
          ⟨by linarith [hs₁.1, min_le_left (w - (-δ)) (δ - w)],
           by linarith [hs₁.2, min_le_right (w - (-δ)) (δ - w)]⟩
          s₂
          ⟨by linarith [hs₂.1, min_le_left (w - (-δ)) (δ - w)],
           by linarith [hs₂.2, min_le_right (w - (-δ)) (δ - w)]⟩⟩)
    have hy_left : ∀ τ ∈ Set.Ioo (-δ) 0, y τ = q + τ • d := fun τ hτ ↦ by
      have hτ_in : τ ∈ Set.Ioo (-δ) δ := ⟨hτ.1, by linarith [hτ.2]⟩
      have hτ_e : τ_exit + τ ∈ Set.Ioo 0 τ_exit := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      have hqτ_ball : q + τ • d ∈ Metric.ball q rs := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hd, mul_one,
          Real.norm_eq_abs, abs_of_neg hτ.2]
        linarith [hτ.1]
      have hUqτ : U (q + τ • d) = γ ((t_a + τ_exit) + τ) := by
        have hcar : q + τ • d ∈ σ.carrier := by
          have : q + τ • d = p + (τ_exit + τ) • d := by dsimp only [q]; module
          rw [this]; exact σ.openCarrier_subset_carrier (hτ_op _ hτ_e)
        dsimp only [U]
        rw [sideUnfoldChart_eq_first hcar]
        have : q + τ • d = p + (τ_exit + τ) • d := by dsimp only [q]; module
        rw [this, show (t_a + τ_exit) + τ = t_a + (τ_exit + τ) by ring]
        exact (hmatch _ hτ_e).symm
      exact dist_eq_zero.mp (by
        rw [← hiso_s (y τ) (hy_ball τ hτ_in) (q + τ • d) hqτ_ball, hy_U τ hτ_in, hUqτ, dist_self])
    have h1 := hy_left (-δ / 2) ⟨by linarith, by linarith⟩
    have h2 := hy_left (-δ / 4) ⟨by linarith, by linarith⟩
    rw [hy_line (-δ / 2) ⟨by linarith, by linarith⟩] at h1
    rw [hy_line (-δ / 4) ⟨by linarith, by linarith⟩] at h2
    have hdl_eq : d_l = d := by
      have hsub := congrArg₂ (· - ·) h2 h1
      have hl : (p_l + (-δ / 4) • d_l) - (p_l + (-δ / 2) • d_l) = (δ / 4) • d_l := by module
      have hr : (q + (-δ / 4) • d) - (q + (-δ / 2) • d) = (δ / 4) • d := by module
      rw [hl, hr] at hsub
      exact smul_right_injective (Euc 2) (by linarith : (δ / 4 : ℝ) ≠ 0) hsub
    have hpl_eq : p_l = q := by rw [hdl_eq] at h1; exact add_right_cancel h1
    refine ⟨hL_lt, hq_seg, hp'_seg, hd'_norm, hφ_line, δ, hδ, by linarith, fun τ hτ ↦ ?_⟩
    have hτ_in : τ ∈ Set.Ioo (-δ) δ := ⟨by linarith [hτ.1], hτ.2⟩
    have hyτ : y τ = p + (τ_exit + τ) • d := by
      rw [hy_line τ hτ_in, hpl_eq, hdl_eq]; dsimp only [q]; module
    have hneg : baryCoord σ k_exit (y τ) < 0 := by
      rw [hyτ]; exact hk_neg (τ_exit + τ) (by linarith [hτ.1])
    have hy_in := hball_s (hy_ball τ hτ_in)
    have hnot1 : y τ ∉ σ.openCarrier := fun h ↦
      not_lt_of_ge ((mem_openCarrier_iff_baryCoord_pos σ _).mp h k_exit).le hneg
    have hnot_seg : y τ ∉ openSegment ℝ (σ.vertex (next3 k_exit)) (σ.vertex (prev3 k_exit)) :=
        fun h ↦ by
      have hc : y τ ∈ σ.carrier :=
        σ.convex_carrier.segment_subset (σ.vertex_mem_carrier _) (σ.vertex_mem_carrier _)
          (openSegment_subset_segment ℝ _ _ h)
      exact not_lt_of_ge ((mem_carrier_iff_baryCoord_nonneg σ _).mp hc k_exit) hneg
    have hy_in2 : y τ ∈ φ '' σ'.openCarrier := by
      rcases hy_in with (h1 | h2) | h3
      · exact absurd h1 hnot1
      · exact h2
      · exact absurd h3 hnot_seg
    obtain ⟨w, hw_op, hφw⟩ := hy_in2
    have hw_eq : w = p' + τ • d' := by
      have h1 : φ w = φ (p' + τ • d') := by rw [hφw, hyτ, hφ_line τ]
      have := congrArg φ_inv h1
      rwa [hsp_l, hsp_l] at this
    rw [hw_eq] at hw_op hφw
    refine ⟨hw_op, ?_⟩
    rw [← hy_U τ hτ_in, ← hφw]
    exact T₀.sideUnfoldChart_eq_second s (σ'.openCarrier_subset_carrier hw_op)

/-- Deterministic unfolding of a cell and rigid motion along a finite list of exit sides in `T₀`. -/
private def unfoldFrom (T₀ : FlatTri3 P) :
    T₀.Cell → (Euc 2 → Euc 2) → List (Fin 3) → T₀.Cell × (Euc 2 → Euc 2)
  | c, ψ, [] => (c, ψ)
  | c, ψ, k :: ks =>
    let s' := T₀.twin (c, k)
    unfoldFrom T₀ s'.1 (ψ ∘ sideUnfoldIso (T₀.simplex c) (T₀.simplex s'.1) k s'.2) ks

/-- `unfoldFrom` satisfies the snoc rule `unfoldFrom c ψ (ks ++ [k])`. -/
private theorem unfoldFrom_append_singleton (T₀ : FlatTri3 P) (c : T₀.Cell) (ψ : Euc 2 → Euc 2)
    (ks : List (Fin 3)) (k : Fin 3) :
    unfoldFrom T₀ c ψ (ks ++ [k]) =
      let res := unfoldFrom T₀ c ψ ks
      let s' := T₀.twin (res.1, k)
      (s'.1, res.2 ∘ sideUnfoldIso (T₀.simplex res.1) (T₀.simplex s'.1) k s'.2) := by
  induction ks generalizing c ψ with
  | nil => rfl
  | cons k0 ks ih =>
    simp only [List.cons_append, unfoldFrom]
    exact ih _ _

/-- Combinatorial hinge index properties on `Fin 3`. -/
-- tier: T0
private theorem fin3_hinge_props (ki ke : Fin 3) (hne : ki ≠ ke) :
    let h := if ke = next3 ki then prev3 ki else next3 ki
    h ≠ ki ∧ h ≠ ke ∧
    ((next3 ki = h ∧ prev3 ki = ke) ∨ (next3 ki = ke ∧ prev3 ki = h)) ∧
    ((next3 ke = h ∧ prev3 ke = ki) ∨ (next3 ke = ki ∧ prev3 ke = h)) ∧
    ((next3 h = ki ∧ prev3 h = ke) ∨ (next3 h = ke ∧ prev3 h = ki)) := by
  revert ki ke; decide

/-- Every global isometry of `Euc 2` preserves affine combinations `a • x + b • y` (`a + b = 1`). -/
private theorem isometry_affine_euc2 {ψ : Euc 2 → Euc 2}
    (hiso : ∀ x y, ‖ψ x - ψ y‖ = ‖x - y‖) {a b : ℝ} (hab : a + b = 1) (x y : Euc 2) :
    ψ (a • x + b • y) = a • ψ x + b • ψ y := by
  have hsq : ‖ψ (a • x + b • y) - (a • ψ x + b • ψ y)‖ ^ 2 = 0 := by
    have h1 : ψ (a • x + b • y) - (a • ψ x + b • ψ y) =
        a • (ψ (a • x + b • y) - ψ x) + b • (ψ (a • x + b • y) - ψ y) := by
      conv_lhs =>
        lhs
        rw [show ψ (a • x + b • y) = (a + b) • ψ (a • x + b • y) by rw [hab, one_smul]]
      module
    have hnorm_a : ‖ψ (a • x + b • y) - ψ x‖ = |b| * ‖y - x‖ := by
      rw [hiso, show (a • x + b • y) - x = b • (y - x) by
        conv_lhs => rhs; rw [show x = (a + b) • x by rw [hab, one_smul]]
        module, norm_smul, Real.norm_eq_abs]
    have hnorm_b : ‖ψ (a • x + b • y) - ψ y‖ = |a| * ‖y - x‖ := by
      rw [hiso, show (a • x + b • y) - y = (-a) • (y - x) by
        conv_lhs => rhs; rw [show y = (a + b) • y by rw [hab, one_smul]]
        module, norm_smul, Real.norm_eq_abs, abs_neg]
    have hnorm_xy : ‖ψ x - ψ y‖ = ‖y - x‖ := by rw [hiso, norm_sub_rev]
    have hin : 2 * ⟪ψ (a • x + b • y) - ψ x, ψ (a • x + b • y) - ψ y⟫ =
        ‖ψ (a • x + b • y) - ψ x‖ ^ 2 + ‖ψ (a • x + b • y) - ψ y‖ ^ 2 - ‖ψ x - ψ y‖ ^ 2 := by
      have := norm_sub_sq_real (ψ (a • x + b • y) - ψ x) (ψ (a • x + b • y) - ψ y)
      have hsub : (ψ (a • x + b • y) - ψ x) - (ψ (a • x + b • y) - ψ y) = ψ y - ψ x := by abel
      rw [hsub, norm_sub_rev] at this; linarith
    rw [h1, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      real_inner_smul_left, real_inner_smul_right, hnorm_a, hnorm_b, mul_pow, mul_pow, mul_pow,
      mul_pow, sq_abs, sq_abs]
    rw [hnorm_a, hnorm_b, hnorm_xy, mul_pow, mul_pow, sq_abs, sq_abs] at hin
    have hinner : ⟪ψ (a • x + b • y) - ψ x, ψ (a • x + b • y) - ψ y⟫ =
        ((b ^ 2 + a ^ 2 - 1) / 2) * ‖y - x‖ ^ 2 := by linarith
    rw [hinner]
    have hab2 : b ^ 2 + a ^ 2 - 1 = -2 * a * b := by nlinarith
    rw [hab2]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- If a unit-speed line `t ↦ p₀ + t • d₀` in `Euc 2` visits `K + 1` strictly increasing times
`t 0 < t 1 < ... < t K` around a fixed point `W`, with `p₀ + t 0 • d₀ ≠ W`, `p₀ + t 1 • d₀ ≠ W`,
`0 < angle (p₀ + t 0 • d₀ - W) (p₀ + t 1 • d₀ - W) < π`, and each consecutive angle `≥ α_min`,
then `K * α_min < π`. -/
private theorem line_sum_angles_lt_pi {p₀ d₀ W : Euc 2} (hd₀ : ‖d₀‖ = 1)
    {K : ℕ} (hK : 0 < K) {α_min : ℝ} (t : ℕ → ℝ)
    (ht_mono : ∀ j < K, t j < t (j + 1))
    (hang_ge : ∀ j < K, α_min ≤
      InnerProductGeometry.angle (p₀ + t j • d₀ - W) (p₀ + t (j + 1) • d₀ - W))
    (hne0 : p₀ + t 0 • d₀ ≠ W) (hne1 : p₀ + t 1 • d₀ ≠ W)
    (hang0_Ioo : InnerProductGeometry.angle (p₀ + t 0 • d₀ - W) (p₀ + t 1 • d₀ - W) ∈
      Set.Ioo 0 Real.pi) :
    (K : ℝ) * α_min < Real.pi := by
  have hrot_norm : ‖rot90 d₀‖ = 1 := by
    have : ‖rot90 d₀‖ ^ 2 = ‖d₀‖ ^ 2 := by simp [norm_sq_euc2, rot90]; ring
    rw [hd₀] at this; nlinarith [norm_nonneg (rot90 d₀)]
  have hrot_orth : ⟪d₀, rot90 d₀⟫ = 0 := by rw [inner_euc2]; simp [rot90]; ring
  have hne_perp : ⟪p₀ - W, rot90 d₀⟫ ≠ 0 := by
    intro h0
    have hpar : ∀ s : ℝ, ⟪p₀ + s • d₀ - W, rot90 d₀⟫ = 0 := fun s ↦ by
      have : p₀ + s • d₀ - W = (p₀ - W) + s • d₀ := by abel
      rw [this, inner_add_left, real_inner_smul_left, h0, hrot_orth]; ring
    have hcol : ∀ s : ℝ, p₀ + s • d₀ - W = ⟪p₀ + s • d₀ - W, d₀⟫ • d₀ := fun s ↦ by
      set z := (p₀ + s • d₀ - W) - ⟪p₀ + s • d₀ - W, d₀⟫ • d₀
      have hz1 : ⟪z, d₀⟫ = 0 := by
        rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hd₀]; ring
      have hz2 : ⟪z, rot90 d₀⟫ = 0 := by
        rw [inner_sub_left, real_inner_smul_left, hpar s, hrot_orth]; ring
      have hz0 : z = 0 := by
        rw [inner_euc2] at hz1 hz2
        simp only [rot90, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hz2
        have hsq1 : d₀ 0 ^ 2 + d₀ 1 ^ 2 = 1 := by
          have := norm_sq_euc2 d₀; rw [hd₀] at this; linarith
        have h0' : z 0 * (d₀ 0 ^ 2 + d₀ 1 ^ 2) = 0 := by linear_combination d₀ 0 * hz1 - d₀ 1 * hz2
        have h1' : z 1 * (d₀ 0 ^ 2 + d₀ 1 ^ 2) = 0 := by linear_combination d₀ 1 * hz1 + d₀ 0 * hz2
        have hz00 : z 0 = 0 := by nlinarith
        have hz01 : z 1 = 0 := by nlinarith
        ext i; fin_cases i
        · simp [hz00]
        · simp [hz01]
      exact sub_eq_zero.mp hz0
    have hs0 : ⟪p₀ + t 0 • d₀ - W, d₀⟫ ≠ 0 := fun hc ↦
      hne0 (sub_eq_zero.mp (by rw [hcol (t 0), hc, zero_smul]))
    have hs1 : ⟪p₀ + t 1 • d₀ - W, d₀⟫ ≠ 0 := fun hc ↦
      hne1 (sub_eq_zero.mp (by rw [hcol (t 1), hc, zero_smul]))
    have hd_ne : d₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hd₀; norm_num at hd₀
    rw [hcol (t 0), hcol (t 1)] at hang0_Ioo
    rcases lt_or_gt_of_ne hs0 with h0n | h0p <;> rcases lt_or_gt_of_ne hs1 with h1n | h1p
    · rw [InnerProductGeometry.angle_smul_left_of_neg _ _ h0n,
        InnerProductGeometry.angle_smul_right_of_neg _ _ h1n,
        InnerProductGeometry.angle_neg_neg,
        InnerProductGeometry.angle_self hd_ne] at hang0_Ioo
      linarith [hang0_Ioo.1]
    · rw [InnerProductGeometry.angle_smul_left_of_neg _ _ h0n,
        InnerProductGeometry.angle_smul_right_of_pos _ _ h1p,
        InnerProductGeometry.angle_neg_left,
        InnerProductGeometry.angle_self hd_ne] at hang0_Ioo
      linarith [hang0_Ioo.2]
    · rw [InnerProductGeometry.angle_smul_left_of_pos _ _ h0p,
        InnerProductGeometry.angle_smul_right_of_neg _ _ h1n,
        InnerProductGeometry.angle_neg_right,
        InnerProductGeometry.angle_self hd_ne] at hang0_Ioo
      linarith [hang0_Ioo.2]
    · rw [InnerProductGeometry.angle_smul_left_of_pos _ _ h0p,
        InnerProductGeometry.angle_smul_right_of_pos _ _ h1p,
        InnerProductGeometry.angle_self hd_ne] at hang0_Ioo
      linarith [hang0_Ioo.1]
  set e₂ : Euc 2 := if 0 < ⟪p₀ - W, rot90 d₀⟫ then rot90 d₀ else -rot90 d₀
  have he₂_norm : ‖e₂‖ = 1 := by dsimp only [e₂]; split_ifs <;> simp [hrot_norm]
  have he₂_orth : ⟪d₀, e₂⟫ = 0 := by dsimp only [e₂]; split_ifs <;> simp [hrot_orth]
  have hh_pos : 0 < ⟪p₀ - W, e₂⟫ := by
    dsimp only [e₂]; split_ifs with hp
    · exact hp
    · rw [inner_neg_right]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hp) hne_perp)
  let φ_ang : ℕ → ℝ := fun k ↦ Real.arctan ((⟪p₀ - W, d₀⟫ + t k) / ⟪p₀ - W, e₂⟫)
  have hstep : ∀ j < K, α_min ≤ φ_ang (j + 1) - φ_ang j := fun j hj ↦ by
    have harc := angle_line_eq_arctan_sub hd₀ he₂_norm he₂_orth hh_pos (ht_mono j hj)
    have h1 := hang_ge j hj
    rwa [harc] at h1
  have htel : ∑ j ∈ Finset.range K, (φ_ang (j + 1) - φ_ang j) = φ_ang K - φ_ang 0 :=
    Finset.sum_range_sub φ_ang K
  have hle : ∑ _j ∈ Finset.range K, α_min ≤ ∑ j ∈ Finset.range K, (φ_ang (j + 1) - φ_ang j) :=
    Finset.sum_le_sum fun j hj ↦ hstep j (Finset.mem_range.mp hj)
  rw [htel, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  have hφK_lt : φ_ang K < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hφ0_gt : -(Real.pi / 2) < φ_ang 0 := Real.neg_pi_div_two_lt_arctan _
  have _ := hK
  linarith

/-- **Finiteness of Bounded Saddle-Free Geodesic Lengths on `∂P` (`P : ConvexPolytope 3`)**:
for every `B : ℝ`, the set of lengths `L ≤ B` of saddle-free intrinsic geodesics joining pairs
of vertices of `P` is finite. -/
private theorem finite_saddleFreeGeodesic_lengths (T₀ : FlatTri3 P) (B : ℝ) :
    Set.Finite {L : ℝ | L ≤ B ∧ ∃ (u v : P.Vertex) (γ : ℝ → BoundaryPoint P),
      IsSaddleFreeGeodesic P u v L γ} := by
  -- Positive geometric constants of the fixed finite triangulation `T₀`:
  have hS_ne : (Finset.univ : Finset (T₀.Cell × Fin 3)).Nonempty := by
    obtain ⟨c⟩ := T₀.cell_nonempty; exact ⟨(c, 0), Finset.mem_univ _⟩
  set α_min : ℝ := (Finset.univ : Finset (T₀.Cell × Fin 3)).inf' hS_ne (fun s ↦ T₀.oppAngle s)
  set ℓ_min : ℝ := (Finset.univ : Finset (T₀.Cell × Fin 3)).inf' hS_ne
    (fun s ↦ ‖(T₀.simplex s.1).vertex (prev3 s.2) - (T₀.simplex s.1).vertex (next3 s.2)‖)
  have hα_pos : 0 < α_min := (Finset.lt_inf'_iff _).mpr fun ⟨c, k⟩ _ ↦ by
    have h := sideOppositeAngle_mem_Ioo T₀.toIntrinsicDeltaComplex (c, k)
    have heq : sideOppositeAngle T₀.toIntrinsicDeltaComplex (c, k) = T₀.oppAngle (c, k) := by
      unfold sideOppositeAngle triangleOppositeAngle FlatTri3.oppAngle
      fin_cases k
      · rfl
      · exact InnerProductGeometry.angle_comm _ _
      · rfl
    exact heq ▸ h.1
  have hα_le_half : α_min ≤ Real.pi / 2 := by
    obtain ⟨c⟩ := T₀.cell_nonempty
    have hsum : T₀.oppAngle (c, 0) + T₀.oppAngle (c, 1) + T₀.oppAngle (c, 2) = Real.pi := by
      set σ := T₀.simplex c
      have h := EuclideanGeometry.angle_add_angle_add_angle_eq_pi (σ.vertex 0)
        (σ.vertex_injective.ne (by decide : (1 : Fin 3) ≠ 2))
      have h0 : EuclideanGeometry.angle (σ.vertex 1) (σ.vertex 0) (σ.vertex 2) =
          T₀.oppAngle (c, 0) := by
        rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]; rfl
      have h1 : EuclideanGeometry.angle (σ.vertex 2) (σ.vertex 1) (σ.vertex 0) =
          T₀.oppAngle (c, 1) := by
        rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]; rfl
      have h2 : EuclideanGeometry.angle (σ.vertex 0) (σ.vertex 2) (σ.vertex 1) =
          T₀.oppAngle (c, 2) := by
        rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]; rfl
      have hc0 : EuclideanGeometry.angle (σ.vertex 2) (σ.vertex 0) (σ.vertex 1) =
          EuclideanGeometry.angle (σ.vertex 1) (σ.vertex 0) (σ.vertex 2) :=
        EuclideanGeometry.angle_comm _ _ _
      have hc1 : EuclideanGeometry.angle (σ.vertex 0) (σ.vertex 1) (σ.vertex 2) =
          EuclideanGeometry.angle (σ.vertex 2) (σ.vertex 1) (σ.vertex 0) :=
        EuclideanGeometry.angle_comm _ _ _
      have hc2 : EuclideanGeometry.angle (σ.vertex 1) (σ.vertex 2) (σ.vertex 0) =
          EuclideanGeometry.angle (σ.vertex 0) (σ.vertex 2) (σ.vertex 1) :=
        EuclideanGeometry.angle_comm _ _ _
      linarith
    have h0 : α_min ≤ T₀.oppAngle (c, 0) := Finset.inf'_le _ (Finset.mem_univ _)
    have h1 : α_min ≤ T₀.oppAngle (c, 1) := Finset.inf'_le _ (Finset.mem_univ _)
    have h2 : α_min ≤ T₀.oppAngle (c, 2) := Finset.inf'_le _ (Finset.mem_univ _)
    linarith [Real.pi_pos]
  have hℓ_pos : 0 < ℓ_min := (Finset.lt_inf'_iff _).mpr fun ⟨c, k⟩ _ ↦
    norm_pos_iff.mpr (sub_ne_zero.mpr ((T₀.simplex c).vertex_injective.ne (next3_ne_prev3 k)).symm)
  set δ : ℝ := (ℓ_min / 2) * Real.sin α_min
  have hδ_pos : 0 < δ := mul_pos (by linarith)
    (Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos]))
  set K : ℕ := Nat.floor (Real.pi / α_min) + 2
  have hK_gt : Real.pi < (K : ℝ) * α_min := by
    have hfl : Real.pi / α_min < (Nat.floor (Real.pi / α_min) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hK_eq : (K : ℝ) = (Nat.floor (Real.pi / α_min) : ℝ) + 2 := by
      dsimp only [K]; push_cast; ring
    have h1 : Real.pi < ((Nat.floor (Real.pi / α_min) : ℝ) + 1) * α_min :=
      (div_lt_iff₀ hα_pos).mp hfl
    nlinarith
  set M_max : ℕ := 1 + (Nat.floor (max B 0 / δ) + 1) * K
  -- Build the finite superset of ALL candidate lengths:
  -- (a) single-side lengths of `T₀`, plus
  -- (b) developed vertex-to-vertex lengths for all `(c₀, i₀, i_end, ks)` with `ks.length < M_max`!
  let S_edge : Set ℝ := Set.range fun s : T₀.Cell × Fin 3 ↦
    ‖(T₀.simplex s.1).vertex (prev3 s.2) - (T₀.simplex s.1).vertex (next3 s.2)‖
  let S_path : Set ℝ := ⋃ m : Fin M_max, Set.range
    (fun tup : T₀.Cell × Fin 3 × Fin 3 × (Fin m.1 → Fin 3) ↦
      let res := unfoldFrom T₀ tup.1 id (List.ofFn tup.2.2.2)
      ‖res.2 ((T₀.simplex res.1).vertex tup.2.2.1) - (T₀.simplex tup.1).vertex tup.2.1‖)
  have hfin : (S_edge ∪ S_path).Finite :=
    (Set.finite_range _).union (Set.finite_iUnion fun _ ↦ Set.finite_range _)
  refine hfin.subset ?_
  rintro L ⟨hLB, u, v, γ, hγ⟩
  rcases geodesic_exit_initial T₀ hγ with ⟨s, rfl⟩ | ⟨c₀, i₀, d₀, ε₀, hd₀, hε₀, hε₀L, hray₀⟩
  · exact Or.inl ⟨s, rfl⟩
  · right
    -- Construct the deterministic unfolding march as an `Option` sequence `st : ℕ → Option State`!
    let q : ℝ → Euc 2 := fun t ↦ (T₀.simplex c₀).vertex i₀ + t • d₀
    -- State at step `n` (before exiting triangle `c`):
    let Inv (n : ℕ) (c : T₀.Cell) (t_a : ℝ) (p d : Euc 2) (ψ : Euc 2 → Euc 2)
        (ks : List (Fin 3)) (entry : Option (Fin 3)) : Prop :=
      0 ≤ t_a ∧ t_a < L ∧ p ∈ (T₀.simplex c).carrier ∧ ‖d‖ = 1 ∧
      ks.length = n ∧ unfoldFrom T₀ c₀ id ks = (c, ψ) ∧
      (∀ x y, ‖ψ x - ψ y‖ = ‖x - y‖) ∧
      (∀ τ : ℝ, ψ (p + τ • d) = q (t_a + τ)) ∧
      (match entry with
       | none => n = 0
       | some k_in => p ∈ openSegment ℝ ((T₀.simplex c).vertex (next3 k_in))
           ((T₀.simplex c).vertex (prev3 k_in))) ∧
      (0 < n → entry.isSome) ∧
      (∃ ε > 0, t_a + ε ≤ L ∧ ∀ τ ∈ Set.Ioo (0 : ℝ) ε,
        p + τ • d ∈ (T₀.simplex c).openCarrier ∧ γ (t_a + τ) = T₀.chart c (p + τ • d))
    let State (n : ℕ) :=
      { tuple : T₀.Cell × ℝ × Euc 2 × Euc 2 × (Euc 2 → Euc 2) × List (Fin 3) × Option (Fin 3) //
        Inv n tuple.1 tuple.2.1 tuple.2.2.1 tuple.2.2.2.1 tuple.2.2.2.2.1 tuple.2.2.2.2.2.1
          tuple.2.2.2.2.2.2 }
    -- Helper: extract either terminal `L ∈ S_path` (if `n < M_max`) or `State (n + 1)` with step
    -- metadata!
    have hstep : ∀ {n : ℕ} (S : State n),
        (∃ i_end : Fin 3, L = ‖S.1.2.2.2.2.1 ((T₀.simplex S.1.1).vertex i_end) -
          (T₀.simplex c₀).vertex i₀‖) ∨
        (∃ (S' : State (n + 1)) (k_exit : Fin 3),
          S.1.2.1 < S'.1.2.1 ∧
          S'.1.2.2.2.2.2.1 = S.1.2.2.2.2.2.1 ++ [k_exit] ∧
          S'.1.2.2.2.2.2.2 = some (T₀.twin (S.1.1, k_exit)).2 ∧
          S.1.2.2.1 + (S'.1.2.1 - S.1.2.1) • S.1.2.2.2.1 ∈
            openSegment ℝ ((T₀.simplex S.1.1).vertex (next3 k_exit))
              ((T₀.simplex S.1.1).vertex (prev3 k_exit)) ∧
          (∀ k_in : Fin 3, S.1.2.2.2.2.2.2 = some k_in → k_exit ≠ k_in) ∧
          (S'.1.2.2.2.2.1 = S.1.2.2.2.2.1 ∘ sideUnfoldIso (T₀.simplex S.1.1)
            (T₀.simplex S'.1.1) k_exit (T₀.twin (S.1.1, k_exit)).2)) := by
      intro n ⟨⟨c, t_a, p, d, ψ, ks, entry⟩, hta0, htaL, hp, hd, hlen, hunf, hψ_iso, hψ_line,
        hentry, hpos_ent, hent⟩
      obtain ⟨τ_exit, k_exit, hτ_pos, htb_le, _, _, _, hk_zero, hk_neg, hcases⟩ :=
        geodesic_march_step T₀ hγ hta0 htaL hp hd hent
      rcases hcases with ⟨hL_eq, i_end, hi_end⟩ | ⟨hL_lt, hq_seg, hp'_seg, hd'_norm, hφ_line, hent'⟩
      · left
        refine ⟨i_end, ?_⟩
        have h1 := hψ_line τ_exit
        rw [hi_end, hL_eq] at h1
        have h2 : q L - (T₀.simplex c₀).vertex i₀ = L • d₀ := by dsimp only [q]; abel
        rw [h1, h2, norm_smul, Real.norm_of_nonneg hγ.length_pos.le, hd₀, mul_one]
      · right
        set s : T₀.Cell × Fin 3 := (c, k_exit)
        set c' := (T₀.twin s).1; set k' := (T₀.twin s).2
        set φ := sideUnfoldIso (T₀.simplex c) (T₀.simplex c') k_exit k'
        set φ_inv := sideUnfoldIso (T₀.simplex c') (T₀.simplex c) k' k_exit
        set p' := φ_inv (p + τ_exit • d)
        set d' := φ_inv (p + τ_exit • d + d) - p'
        have hsp := T₀.sideUnfoldIso_props s
        have hp'_car : p' ∈ (T₀.simplex c').carrier :=
          (T₀.simplex c').convex_carrier.segment_subset ((T₀.simplex c').vertex_mem_carrier _)
            ((T₀.simplex c').vertex_mem_carrier _) (openSegment_subset_segment ℝ _ _ hp'_seg)
        have hφ_iso : ∀ x y, ‖φ x - φ y‖ = ‖x - y‖ := hsp.2.2.1
        have hψ'_iso : ∀ x y, ‖(ψ ∘ φ) x - (ψ ∘ φ) y‖ = ‖x - y‖ := fun x y ↦ by
          simp only [Function.comp_apply, hψ_iso, hφ_iso]
        have hψ'_line : ∀ τ : ℝ, (ψ ∘ φ) (p' + τ • d') = q ((t_a + τ_exit) + τ) := fun τ ↦ by
          simp only [Function.comp_apply]; rw [hφ_line τ, add_assoc]; exact hψ_line (τ_exit + τ)
        have hunf' : unfoldFrom T₀ c₀ id (ks ++ [k_exit]) = (c', ψ ∘ φ) := by
          rw [unfoldFrom_append_singleton, hunf]
        have hk_ne : ∀ k_in : Fin 3, entry = some k_in → k_exit ≠ k_in := by
          intro k_in hkin heq
          subst heq
          rw [hkin] at hentry
          have hbk_p : baryCoord (T₀.simplex c) k_exit p = 0 := by
            rcases hentry with ⟨a1, b1, _, _, hab1, heq1⟩
            let w : Fin 3 → ℝ := fun j ↦
              if j = next3 k_exit then a1 else if j = prev3 k_exit then b1 else 0
            have hws : ∑ j : Fin 3, w j = 1 := by
              rw [Fin.sum_univ_three]
              rcases fin3_cases_or k_exit with rfl | rfl | rfl <;>
                simp [w, next3, prev3] <;> linarith [hab1]
            have hwc : ∑ j : Fin 3, w j • (T₀.simplex c).vertex j = p := by
              rw [Fin.sum_univ_three]
              rcases fin3_cases_or k_exit with rfl | rfl | rfl
              · simp [w, next3, prev3] at heq1 ⊢; exact heq1
              · simp [w, next3, prev3] at heq1 ⊢; rw [add_comm, heq1]
              · simp [w, next3, prev3] at heq1 ⊢; exact heq1
            rw [← baryCoord_eq_of_affineCombination (T₀.simplex c) hws hwc k_exit]
            rcases fin3_cases_or k_exit with rfl | rfl | rfl <;> simp [w, next3, prev3]
          obtain ⟨ε, hε, _, hent_ε⟩ := hent
          have hpos_m : 0 < baryCoord (T₀.simplex c) k_exit (p + min (ε / 2) (τ_exit / 2) • d) :=
            (mem_openCarrier_iff_baryCoord_pos _ _).mp
              (hent_ε _ ⟨lt_min (by linarith) (by linarith),
                (min_le_left _ _).trans_lt (by linarith)⟩).1 k_exit
          set τm := min (ε / 2) (τ_exit / 2)
          have hτm_pos : 0 < τm := lt_min (by linarith) (by linarith)
          have hτm_lt : τm < τ_exit := (min_le_right _ _).trans_lt (by linarith)
          have haff := baryCoord_lineMap (T₀.simplex c) p (p + τ_exit • d) (τm / τ_exit) k_exit
          have hcomb : (1 - τm / τ_exit) • p + (τm / τ_exit) • (p + τ_exit • d) = p + τm • d := by
            rw [smul_add, smul_smul, div_mul_cancel₀ _ hτ_pos.ne']; module
          rw [hcomb, hbk_p, hk_zero] at haff
          linarith
        refine ⟨⟨⟨c', t_a + τ_exit, p', d', ψ ∘ φ, ks ++ [k_exit], some k'⟩,
          by linarith, hL_lt, hp'_car, hd'_norm, by simp [hlen], hunf', hψ'_iso, hψ'_line,
          hp'_seg, fun _ ↦ rfl, hent'⟩, k_exit, by linarith, rfl, rfl, ?_, hk_ne, rfl⟩
        simpa [add_sub_cancel_left] using hq_seg
    -- Wait: notice `S.1.2.2.2.1` above was `p`, let's verify tuple slot indices cleanly!
    -- Even better: define a clean `private structure` or iterate `Option` cleanly via `by_contra`!
    -- If `L ∉ S_path`, then EVERY `n < M_max` MUST take the `Or.inr` branch (never terminates)!
    -- So we construct an infinite (up to `M_max`) chain `st : Fin (M_max + 1) → State` and derive
    -- `t_{M_max} ≥ (⌊max B 0 / δ⌋ + 1) * δ > B ≥ L > t_{M_max}` — CONTRADICTION!!
    by_contra hnot_in
    have hno_term : ∀ (n : ℕ) (hn : n < M_max) (S : State n),
        ∃ (S' : State (n + 1)) (k_exit : Fin 3),
          S.1.2.1 < S'.1.2.1 ∧
          S'.1.2.2.2.2.2.1 = S.1.2.2.2.2.2.1 ++ [k_exit] ∧
          S'.1.2.2.2.2.2.2 = some (T₀.twin (S.1.1, k_exit)).2 ∧
          S.1.2.2.1 + (S'.1.2.1 - S.1.2.1) • S.1.2.2.2.1 ∈
            openSegment ℝ ((T₀.simplex S.1.1).vertex (next3 k_exit))
              ((T₀.simplex S.1.1).vertex (prev3 k_exit)) ∧
          (∀ k_in : Fin 3, S.1.2.2.2.2.2.2 = some k_in → k_exit ≠ k_in) ∧
          (S'.1.2.2.2.2.1 = S.1.2.2.2.2.1 ∘ sideUnfoldIso (T₀.simplex S.1.1)
            (T₀.simplex S'.1.1) k_exit (T₀.twin (S.1.1, k_exit)).2) := by
      intro n hn S
      rcases hstep S with ⟨i_end, hL_end⟩ | hnext
      · exfalso; apply hnot_in
        refine Set.mem_iUnion.mpr ⟨⟨n, hn⟩, ⟨c₀, i₀, i_end, fun j ↦ S.1.2.2.2.2.2.1.get
            ⟨j.1, S.2.2.2.2.2.1.symm ▸ j.2⟩⟩, ?_⟩
        have hlist : List.ofFn (fun j : Fin n ↦ S.1.2.2.2.2.2.1.get
            ⟨j.1, S.2.2.2.2.2.1.symm ▸ j.2⟩) = S.1.2.2.2.2.2.1 := by
          apply List.ext_getElem
          · simp [S.2.2.2.2.2.1]
          · intro i hi1 hi2; simp
        dsimp only
        rw [hlist, S.2.2.2.2.2.2.1]
        exact hL_end.symm
      · exact hnext
    -- Build the initial state `S0 : State 0`:
    let S0 : State 0 := ⟨⟨c₀, 0, (T₀.simplex c₀).vertex i₀, d₀, id, [], none⟩,
      le_rfl, hγ.length_pos, (T₀.simplex c₀).vertex_mem_carrier i₀, hd₀, rfl, rfl,
      fun _ _ ↦ rfl, fun τ ↦ by simp [q], rfl, fun h ↦ absurd h (lt_irrefl 0),
      ⟨ε₀, hε₀, by linarith, fun τ hτ ↦ by simpa using hray₀ τ hτ⟩⟩
    -- Build the chain `chain : (n : ℕ) → n ≤ M_max → State n` abstractly (opaque to `isDefEq`)!
    obtain ⟨chain, exitOf, hchain_step⟩ :
        ∃ (chain : (n : ℕ) → n ≤ M_max → State n)
          (exitOf : (n : ℕ) → n < M_max → Fin 3),
          ∀ (n : ℕ) (hn : n < M_max),
            let S := chain n hn.le
            let S' := chain (n + 1) hn
            let k_exit := exitOf n hn
            S.1.2.1 < S'.1.2.1 ∧
            S'.1.2.2.2.2.2.1 = S.1.2.2.2.2.2.1 ++ [k_exit] ∧
            S'.1.2.2.2.2.2.2 = some (T₀.twin (S.1.1, k_exit)).2 ∧
            S.1.2.2.1 + (S'.1.2.1 - S.1.2.1) • S.1.2.2.2.1 ∈
              openSegment ℝ ((T₀.simplex S.1.1).vertex (next3 k_exit))
                ((T₀.simplex S.1.1).vertex (prev3 k_exit)) ∧
            (∀ k_in : Fin 3, S.1.2.2.2.2.2.2 = some k_in → k_exit ≠ k_in) ∧
            (S'.1.2.2.2.2.1 = S.1.2.2.2.2.1 ∘ sideUnfoldIso (T₀.simplex S.1.1)
              (T₀.simplex S'.1.1) k_exit (T₀.twin (S.1.1, k_exit)).2) := by
      let ch : (n : ℕ) → n ≤ M_max → State n :=
        Nat.rec (fun _ ↦ S0) (fun n ih hn ↦
          (hno_term n (Nat.lt_of_succ_le hn) (ih (Nat.le_of_succ_le hn))).choose)
      let ex : (n : ℕ) → n < M_max → Fin 3 := fun n hn ↦
        (hno_term n hn (ch n hn.le)).choose_spec.choose
      exact ⟨ch, ex, fun n hn ↦ (hno_term n hn (ch n hn.le)).choose_spec.choose_spec⟩
    have hchain_mono : ∀ {a b : ℕ} (ha : a ≤ b) (hb : b ≤ M_max),
        (chain a (ha.trans hb)).1.2.1 ≤ (chain b hb).1.2.1 := by
      intro a b ha hb
      induction b with
      | zero =>
        have : a = 0 := Nat.eq_zero_of_le_zero ha; subst this; exact le_rfl
      | succ b ih =>
        rcases Nat.eq_or_lt_of_le ha with rfl | hlt
        · exact le_rfl
        · exact (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le hb)).trans
            (hchain_step b hb).1.le
    -- Core `K`-step progress lemma: for every `n ≥ 1` with `n + K ≤ M_max`,
    -- `(chain (n + K) _).t - (chain n _).t ≥ δ`!
    have hK_progress : ∀ (n : ℕ) (hn1 : 1 ≤ n) (hnK : n + K ≤ M_max),
        δ ≤ (chain (n + K) hnK).1.2.1 -
          (chain n (Nat.le_trans (Nat.le_add_right n K) hnK)).1.2.1 := by
      intro n hn1 hnK
      -- Extract `k_in r`, `k_exit r`, hinge vertex `h_r`, and developed vertices `W_r, U_r, V_r`
      -- for each `r ∈ [n, n + K - 1]`!
      have hentry_some : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hrM : r ≤ M_max),
          ∃ k_in : Fin 3, (chain r hrM).1.2.2.2.2.2.2 = some k_in := fun r hr1 hrM ↦
        Option.isSome_iff_exists.mp ((chain r hrM).2.2.2.2.2.2.2.2.2.2.1 hr1)
      let kIn : (r : ℕ) → 1 ≤ r → r ≤ M_max → Fin 3 := fun r hr1 hrM ↦
        (hentry_some r hr1 hrM).choose
      have hkIn_eq : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hrM : r ≤ M_max),
          (chain r hrM).1.2.2.2.2.2.2 = some (kIn r hr1 hrM) := fun r hr1 hrM ↦
        (hentry_some r hr1 hrM).choose_spec
      -- Hinge index `h_r ≠ k_in, k_exit`:
      let hinge : (r : ℕ) → 1 ≤ r → r < M_max → Fin 3 := fun r hr1 hrM ↦
        let ki := kIn r hr1 hrM.le
        let ke := exitOf r hrM
        if ke = next3 ki then prev3 ki else next3 ki
      have hhinge_props : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hrM : r < M_max),
          let S := chain r hrM.le
          let S' := chain (r + 1) hrM
          let ki := kIn r hr1 hrM.le
          let ke := exitOf r hrM
          let h := hinge r hr1 hrM
          let W := S.1.2.2.2.2.1 ((T₀.simplex S.1.1).vertex h)
          let U := S.1.2.2.2.2.1 ((T₀.simplex S.1.1).vertex ki)
          let V := S.1.2.2.2.2.1 ((T₀.simplex S.1.1).vertex ke)
          h ≠ ki ∧ h ≠ ke ∧ ki ≠ ke ∧
          q S.1.2.1 ∈ openSegment ℝ W V ∧
          q S'.1.2.1 ∈ openSegment ℝ W U ∧
          InnerProductGeometry.angle (q S.1.2.1 - W) (q S'.1.2.1 - W) = T₀.oppAngle (S.1.1, h) ∧
          α_min ≤ T₀.oppAngle (S.1.1, h) ∧
          ℓ_min ≤ ‖U - W‖ ∧
          (∀ (h1' : 1 ≤ r + 1) (hM' : r + 1 < M_max),
            let W' := S'.1.2.2.2.2.1 ((T₀.simplex S'.1.1).vertex (hinge (r + 1) h1' hM'))
            W' = W ∨ W' = U) := by
        intro r hr1 hrM
        dsimp only
        set S := chain r hrM.le; set S' := chain (r + 1) hrM
        set ki := kIn r hr1 hrM.le; set ke := exitOf r hrM; set h := hinge r hr1 hrM
        set σ := T₀.simplex S.1.1; set ψ := S.1.2.2.2.2.1
        set W := ψ (σ.vertex h); set U := ψ (σ.vertex ki); set V := ψ (σ.vertex ke)
        have hst := hchain_step r hrM
        have hki_ne_ke : ki ≠ ke := (hst.2.2.2.2.1 ki (hkIn_eq r hr1 hrM.le)).symm
        obtain ⟨hh_ne_ki, hh_ne_ke, hpair_in, hpair_ex, hpair_h⟩ :=
          fin3_hinge_props ki ke hki_ne_ke
        change h ≠ ki at hh_ne_ki
        change h ≠ ke at hh_ne_ke
        change (next3 ki = h ∧ prev3 ki = ke) ∨ (next3 ki = ke ∧ prev3 ki = h) at hpair_in
        change (next3 ke = h ∧ prev3 ke = ki) ∨ (next3 ke = ki ∧ prev3 ke = h) at hpair_ex
        change (next3 h = ki ∧ prev3 h = ke) ∨ (next3 h = ke ∧ prev3 h = ki) at hpair_h
        have hψ_aff : ∀ (a b : ℝ) (x y : Euc 2), a + b = 1 →
            ψ (a • x + b • y) = a • ψ x + b • ψ y := fun _ _ x y hab ↦
          isometry_affine_euc2 S.2.2.2.2.2.2.2.1 hab x y
        have hq_in : q S.1.2.1 ∈ openSegment ℝ W V := by
          have hp_in := S.2.2.2.2.2.2.2.2.2.1
          rw [hkIn_eq r hr1 hrM.le] at hp_in
          change S.1.2.2.1 ∈ openSegment ℝ (σ.vertex (next3 ki)) (σ.vertex (prev3 ki)) at hp_in
          have h0 : q S.1.2.1 = ψ S.1.2.2.1 := by
            have := S.2.2.2.2.2.2.2.2.1 0; simpa using this.symm
          rw [h0]
          have hseg_eq : openSegment ℝ (σ.vertex (next3 ki)) (σ.vertex (prev3 ki)) =
              openSegment ℝ (σ.vertex h) (σ.vertex ke) := by
            rcases hpair_in with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]
            · rw [h1, h2, openSegment_symm]
          rw [hseg_eq] at hp_in
          rcases hp_in with ⟨a, b, ha, hb, hab, heq⟩
          exact ⟨a, b, ha, hb, hab, by rw [← heq, hψ_aff a b _ _ hab]⟩
        have hq_ex : q S'.1.2.1 ∈ openSegment ℝ W U := by
          have h1 : q S'.1.2.1 = ψ (S.1.2.2.1 + (S'.1.2.1 - S.1.2.1) • S.1.2.2.2.1) := by
            have := S.2.2.2.2.2.2.2.2.1 (S'.1.2.1 - S.1.2.1)
            simpa [add_sub_cancel] using this.symm
          rw [h1]
          have hp_ex := hst.2.2.2.1
          change S.1.2.2.1 + (S'.1.2.1 - S.1.2.1) • S.1.2.2.2.1 ∈
            openSegment ℝ (σ.vertex (next3 ke)) (σ.vertex (prev3 ke)) at hp_ex
          have hseg_eq : openSegment ℝ (σ.vertex (next3 ke)) (σ.vertex (prev3 ke)) =
              openSegment ℝ (σ.vertex h) (σ.vertex ki) := by
            rcases hpair_ex with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]
            · rw [h1, h2, openSegment_symm]
          rw [hseg_eq] at hp_ex
          rcases hp_ex with ⟨a, b, ha, hb, hab, heq⟩
          exact ⟨a, b, ha, hb, hab, by rw [← heq, hψ_aff a b _ _ hab]⟩
        have hang_eq : InnerProductGeometry.angle (q S.1.2.1 - W) (q S'.1.2.1 - W) =
            T₀.oppAngle (S.1.1, h) := by
          rcases hq_in with ⟨a1, b1, ha1, hb1, hab1, heq1⟩
          rcases hq_ex with ⟨a2, b2, ha2, hb2, hab2, heq2⟩
          have hs1 : q S.1.2.1 - W = b1 • (V - W) := by
            have h1 : q S.1.2.1 - W = (a1 • W + b1 • V) - (a1 + b1) • W := by
              rw [heq1, hab1, one_smul]
            rw [h1]; module
          have hs2 : q S'.1.2.1 - W = b2 • (U - W) := by
            have h1 : q S'.1.2.1 - W = (a2 • W + b2 • U) - (a2 + b2) • W := by
              rw [heq2, hab2, one_smul]
            rw [h1]; module
          rw [hs1, hs2, InnerProductGeometry.angle_smul_left_of_pos _ _ hb1,
            InnerProductGeometry.angle_smul_right_of_pos _ _ hb2]
          have hiso := S.2.2.2.2.2.2.2.1
          have hin : ⟪V - W, U - W⟫ = ⟪σ.vertex ke - σ.vertex h, σ.vertex ki - σ.vertex h⟫ := by
            have h1 := norm_sub_sq_real (V - W) (U - W)
            have h2 := norm_sub_sq_real (σ.vertex ke - σ.vertex h) (σ.vertex ki - σ.vertex h)
            have hsub1 : (V - W) - (U - W) = V - U := by abel
            have hsub2 : (σ.vertex ke - σ.vertex h) - (σ.vertex ki - σ.vertex h) =
                σ.vertex ke - σ.vertex ki := by abel
            rw [hsub1] at h1; rw [hsub2] at h2
            have n1 : ‖V - W‖ = ‖σ.vertex ke - σ.vertex h‖ := hiso _ _
            have n2 : ‖U - W‖ = ‖σ.vertex ki - σ.vertex h‖ := hiso _ _
            have n3 : ‖V - U‖ = ‖σ.vertex ke - σ.vertex ki‖ := hiso _ _
            rw [n1, n2, n3] at h1
            linarith
          have hang_iso : InnerProductGeometry.angle (V - W) (U - W) =
              InnerProductGeometry.angle (σ.vertex ke - σ.vertex h) (σ.vertex ki - σ.vertex h) := by
            rw [InnerProductGeometry.angle, InnerProductGeometry.angle, hin,
              hiso (σ.vertex ke) (σ.vertex h), hiso (σ.vertex ki) (σ.vertex h)]
          rw [hang_iso]
          unfold FlatTri3.oppAngle
          rcases hpair_h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2, InnerProductGeometry.angle_comm]
          · rw [h1, h2]
        have hα_le : α_min ≤ T₀.oppAngle (S.1.1, h) := Finset.inf'_le _ (Finset.mem_univ _)
        have hℓ_le : ℓ_min ≤ ‖U - W‖ := by
          rw [S.2.2.2.2.2.2.2.1]
          have h1 : ‖σ.vertex ki - σ.vertex h‖ =
              ‖σ.vertex (prev3 ke) - σ.vertex (next3 ke)‖ := by
            rcases hpair_ex with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]
            · rw [h1, h2, norm_sub_rev]
          rw [h1]; exact Finset.inf'_le _ (Finset.mem_univ (S.1.1, ke))
        refine ⟨hh_ne_ki, hh_ne_ke, hki_ne_ke, hq_in, hq_ex, hang_eq, hα_le, hℓ_le, fun h1' hM' ↦
          ?_⟩
        -- `W'` is one of the two endpoints of the entry side of `S'`, which unfolds onto `{W, U}`!
        have hki' : kIn (r + 1) h1' hM'.le = (T₀.twin (S.1.1, ke)).2 := by
          have := (hkIn_eq (r + 1) h1' hM'.le).symm.trans hst.2.2.1
          exact Option.some.inj this
        have hc' : S'.1.1 = (T₀.twin (S.1.1, ke)).1 := by
          have hu1 := S'.2.2.2.2.2.2.1
          rw [hst.2.1, unfoldFrom_append_singleton, S.2.2.2.2.2.2.1] at hu1
          exact (Prod.mk.inj hu1).1.symm
        have hψ'_eq : S'.1.2.2.2.2.1 =
            ψ ∘ sideUnfoldIso σ (T₀.simplex S'.1.1) ke (kIn (r + 1) h1' hM'.le) := by
          rw [hki']; exact hst.2.2.2.2.2
        have hsp := T₀.sideUnfoldIso_props (S.1.1, ke)
        have hor : hinge (r + 1) h1' hM' = prev3 (kIn (r + 1) h1' hM'.le) ∨
            hinge (r + 1) h1' hM' = next3 (kIn (r + 1) h1' hM'.le) := by
          dsimp only [hinge]; split_ifs <;> simp
        have hφ_p : sideUnfoldIso σ (T₀.simplex S'.1.1) ke (kIn (r + 1) h1' hM'.le)
            ((T₀.simplex S'.1.1).vertex (prev3 (kIn (r + 1) h1' hM'.le))) = σ.vertex (next3 ke) :=
              by
          simpa [hki', hc'] using hsp.2.2.2.2.1
        have hφ_n : sideUnfoldIso σ (T₀.simplex S'.1.1) ke (kIn (r + 1) h1' hM'.le)
            ((T₀.simplex S'.1.1).vertex (next3 (kIn (r + 1) h1' hM'.le))) = σ.vertex (prev3 ke) :=
              by
          simpa [hki', hc'] using hsp.2.2.2.2.2.1
        have hvert_eq : (σ.vertex (next3 ke) = σ.vertex h ∨ σ.vertex (next3 ke) = σ.vertex ki) ∧
            (σ.vertex (prev3 ke) = σ.vertex h ∨ σ.vertex (prev3 ke) = σ.vertex ki) := by
          rcases hpair_ex with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
        rcases hor with heq | heq
        · rw [hψ'_eq, Function.comp_apply, heq, hφ_p]
          rcases hvert_eq.1 with h1 | h2
          · exact Or.inl (congrArg ψ h1)
          · exact Or.inr (congrArg ψ h2)
        · rw [hψ'_eq, Function.comp_apply, heq, hφ_n]
          rcases hvert_eq.2 with h1 | h2
          · exact Or.inl (congrArg ψ h1)
          · exact Or.inr (congrArg ψ h2)
      -- Split into Case A (`∃ r ∈ [n, n + K - 2], W_{r+1} ≠ W_r`) vs Case B (all `W_r` equal)!
      let Wof : Fin K → Euc 2 := fun j ↦
        have h1 : 1 ≤ n + j.1 := by omega
        have hM : n + j.1 < M_max := by omega
        (chain (n + j.1) hM.le).1.2.2.2.2.1
          ((T₀.simplex (chain (n + j.1) hM.le).1.1).vertex (hinge (n + j.1) h1 hM))
      by_cases hchg : ∃ j : Fin (K - 1), Wof ⟨j.1 + 1, by omega⟩ ≠ Wof ⟨j.1, by omega⟩
      · obtain ⟨j, hj_ne⟩ := hchg
        set r := n + j.1
        have hr1 : 1 ≤ r := by omega
        have hrM : r < M_max := by omega
        have hr1' : 1 ≤ r + 1 := by omega
        have hrM' : r + 1 < M_max := by omega
        have hp_r := hhinge_props r hr1 hrM
        have hp_r1 := hhinge_props (r + 1) hr1' hrM'
        set W := Wof ⟨j.1, by omega⟩
        set W' := Wof ⟨j.1 + 1, by omega⟩
        set U :=
            (chain r hrM.le).1.2.2.2.2.1
            ((T₀.simplex (chain r hrM.le).1.1).vertex (kIn r hr1 hrM.le))
        have hW'_eq_U : W' = U := (hp_r.2.2.2.2.2.2.2.2 hr1' hrM').resolve_left hj_ne
        set t_r := (chain r hrM.le).1.2.1
        set t_r1 := (chain (r + 1) hrM).1.2.1
        set t_r2 := (chain (r + 2) hrM').1.2.1
        have ht_r1_seg : q t_r1 ∈ openSegment ℝ W W' := hW'_eq_U ▸ hp_r.2.2.2.2.1
        have hsum_d : ‖q t_r1 - W‖ + ‖q t_r1 - W'‖ = ‖W' - W‖ := by
          rcases ht_r1_seg with ⟨a, b, ha, hb, hab, heq⟩
          have h1 : q t_r1 - W = b • (W' - W) := by
            have h1' : q t_r1 - W = (a • W + b • W') - (a + b) • W := by rw [heq, hab, one_smul]
            rw [h1']; module
          have h2 : q t_r1 - W' = (-a) • (W' - W) := by
            have h2' : q t_r1 - W' = (a • W + b • W') - (a + b) • W' := by rw [heq, hab, one_smul]
            rw [h2']; module
          rw [h1, h2, norm_smul, norm_smul, Real.norm_of_nonneg hb.le, Real.norm_eq_abs,
            abs_neg, abs_of_pos ha]
          nlinarith only [hab, norm_nonneg (W' - W)]
        have hW_dist : ℓ_min ≤ ‖W' - W‖ := hW'_eq_U ▸ hp_r.2.2.2.2.2.2.2.1
        have hnorm_q : ∀ a b : ℝ, a ≤ b → ‖q b - q a‖ = b - a := fun a b hab ↦ by
          dsimp only [q]
          rw [show ((T₀.simplex c₀).vertex i₀ + b • d₀) - ((T₀.simplex c₀).vertex i₀ + a • d₀) =
            (b - a) • d₀ by module, norm_smul, hd₀, mul_one,
              Real.norm_of_nonneg (sub_nonneg.mpr hab)]
        have hge_one : δ ≤ t_r1 - t_r ∨ δ ≤ t_r2 - t_r1 := by
          rcases le_total ‖q t_r1 - W'‖ ‖q t_r1 - W‖ with hle | hge
          · left
            have hhalf : ℓ_min / 2 ≤ ‖q t_r1 - W‖ := by linarith only [hle, hsum_d, hW_dist]
            have h_ang0 : InnerProductGeometry.angle (q t_r - W) (q t_r1 - W) =
                T₀.oppAngle ((chain r hrM.le).1.1, hinge r hr1 hrM) := hp_r.2.2.2.2.2.1
            have hang : α_min ≤ InnerProductGeometry.angle (q t_r1 - W) (q t_r - W) := by
              rw [InnerProductGeometry.angle_comm, h_ang0]; exact hp_r.2.2.2.2.2.2.1
            have hd1 := dist_ge_mul_sin_angle hα_pos hα_le_half hang
            rw [hnorm_q t_r t_r1 (hchain_step r hrM).1.le] at hd1
            have hsin_nn : 0 ≤ Real.sin α_min :=
              Real.sin_nonneg_of_nonneg_of_le_pi hα_pos.le
                (by linarith only [hα_le_half, Real.pi_pos])
            dsimp only [δ]; nlinarith only [hhalf, hd1, hsin_nn]
          · right
            have hhalf : ℓ_min / 2 ≤ ‖q t_r1 - W'‖ := by linarith only [hge, hsum_d, hW_dist]
            have h_ang1 : InnerProductGeometry.angle (q t_r1 - W') (q t_r2 - W') =
                T₀.oppAngle ((chain (r + 1) hrM'.le).1.1, hinge (r + 1) hr1' hrM') :=
                  hp_r1.2.2.2.2.2.1
            have hang : α_min ≤ InnerProductGeometry.angle (q t_r1 - W') (q t_r2 - W') := by
              rw [h_ang1]; exact hp_r1.2.2.2.2.2.2.1
            have hd2 := dist_ge_mul_sin_angle hα_pos hα_le_half hang
            rw [norm_sub_rev (q t_r1) (q t_r2),
              hnorm_q t_r1 t_r2 (hchain_step (r + 1) hrM').1.le] at hd2
            have hsin_nn : 0 ≤ Real.sin α_min :=
              Real.sin_nonneg_of_nonneg_of_le_pi hα_pos.le
                (by linarith only [hα_le_half, Real.pi_pos])
            dsimp only [δ]; nlinarith only [hhalf, hd2, hsin_nn]
        have hK_ge2 : 2 ≤ K := by dsimp only [K]; omega
        have hr_def : r = n + j.1 := rfl
        have hm1 : (chain n (Nat.le_trans (Nat.le_add_right n K) hnK)).1.2.1 ≤ t_r :=
          hchain_mono (a := n) (b := r) (by omega) hrM.le
        have hm2 : t_r1 ≤ t_r2 := (hchain_step (r + 1) hrM').1.le
        have hm3 : t_r2 ≤ (chain (n + K) hnK).1.2.1 :=
          hchain_mono (a := r + 2) (b := n + K) (by omega) hnK
        have hm0 : t_r ≤ t_r1 := (hchain_step r hrM).1.le
        rcases hge_one with h1 | h2
        · linarith only [hm0, hm1, hm2, hm3, h1]
        · linarith only [hm0, hm1, hm2, hm3, h2]
      · -- Case B: ALL `Wof j` equal `W := Wof 0`! Contradiction via `line_sum_angles_lt_pi`!
        exfalso
        push Not at hchg
        have hK_ge2 : 2 ≤ K := by dsimp only [K]; omega
        have hW_const : ∀ (j : ℕ) (hj : j < K), Wof ⟨j, hj⟩ = Wof ⟨0, by omega⟩ := by
          intro j
          induction j with
          | zero => intro _; rfl
          | succ j ih => intro hj; exact (hchg ⟨j, by omega⟩).trans (ih (by omega))
        set W := Wof ⟨0, by omega⟩
        let tSeq : ℕ → ℝ := fun k ↦ if hk : n + k ≤ M_max then (chain (n + k) hk).1.2.1 else 0
        have htSeq_eq : ∀ (k : ℕ) (hk : n + k ≤ M_max), tSeq k = (chain (n + k) hk).1.2.1 :=
          fun k hk ↦ by simp only [tSeq, hk, ↓reduceDIte]
        have hq0_def : ∀ t : ℝ, (T₀.simplex c₀).vertex i₀ + t • d₀ = q t := fun _ ↦ rfl
        have hlt_K : (K : ℝ) * α_min < Real.pi := by
          refine line_sum_angles_lt_pi (p₀ := (T₀.simplex c₀).vertex i₀) (W := W)
            hd₀ (by omega : 0 < K) tSeq ?_ ?_ ?_ ?_ ?_
          · intro j hj
            have hjM : n + j < M_max := by omega
            rw [htSeq_eq j hjM.le, htSeq_eq (j + 1) (by omega)]
            exact (hchain_step (n + j) hjM).1
          · intro j hj
            have hj1 : 1 ≤ n + j := by omega
            have hjM : n + j < M_max := by omega
            have hpj := hhinge_props (n + j) hj1 hjM
            have hWj : Wof ⟨j, hj⟩ = W := hW_const j hj
            rw [hq0_def, hq0_def, htSeq_eq j hjM.le, htSeq_eq (j + 1) (by omega), ← hWj]
            have h_ang : InnerProductGeometry.angle (q (chain (n + j) hjM.le).1.2.1 - Wof ⟨j, hj⟩)
                (q (chain (n + (j + 1)) (by omega)).1.2.1 - Wof ⟨j, hj⟩) =
                T₀.oppAngle ((chain (n + j) hjM.le).1.1, hinge (n + j) hj1 hjM) :=
              hpj.2.2.2.2.2.1
            rw [h_ang]; exact hpj.2.2.2.2.2.2.1
          · intro h0
            have hnM : n < M_max := by omega
            have hp0 := hhinge_props n hn1 hnM
            have hW_n : W = (chain n hnM.le).1.2.2.2.2.1
                ((T₀.simplex (chain n hnM.le).1.1).vertex (hinge n hn1 hnM)) := rfl
            rw [hq0_def, htSeq_eq 0 (by omega)] at h0
            change q (chain n hnM.le).1.2.1 = W at h0
            rcases hp0.2.2.2.1 with ⟨a, b, _, hb, hab, heq⟩
            rw [← hW_n] at heq
            have hsub : b • ((chain n hnM.le).1.2.2.2.2.1 ((T₀.simplex (chain n hnM.le).1.1).vertex
                (exitOf n hnM)) - W) = 0 := by
              have h1 : q (chain n hnM.le).1.2.1 - W =
                  (a • W + b • (chain n hnM.le).1.2.2.2.2.1
                    ((T₀.simplex (chain n hnM.le).1.1).vertex (exitOf n hnM))) - (a + b) • W := by
                rw [heq, hab, one_smul]
              have h2 : q (chain n hnM.le).1.2.1 - W =
                  b • ((chain n hnM.le).1.2.2.2.2.1
                    ((T₀.simplex (chain n hnM.le).1.1).vertex (exitOf n hnM)) - W) := by
                rw [h1]; module
              rw [h0, sub_self] at h2; exact h2.symm
            have hv0 := (smul_eq_zero.mp hsub).resolve_left hb.ne'
            have hnorm0 : ‖(T₀.simplex (chain n hnM.le).1.1).vertex (exitOf n hnM) -
                (T₀.simplex (chain n hnM.le).1.1).vertex (hinge n hn1 hnM)‖ = 0 := by
              rw [← (chain n hnM.le).2.2.2.2.2.2.2.1, ← hW_n, hv0, norm_zero]
            exact hp0.2.1
              ((T₀.simplex _).vertex_injective (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm)
          · intro h1
            have hnM : n < M_max := by omega
            have hp0 := hhinge_props n hn1 hnM
            have hW_n : W = (chain n hnM.le).1.2.2.2.2.1
                ((T₀.simplex (chain n hnM.le).1.1).vertex (hinge n hn1 hnM)) := rfl
            rw [hq0_def, htSeq_eq 1 (by omega)] at h1
            rcases hp0.2.2.2.2.1 with ⟨a, b, _, hb, hab, heq⟩
            rw [← hW_n] at heq
            have hsub : b • ((chain n hnM.le).1.2.2.2.2.1 ((T₀.simplex (chain n hnM.le).1.1).vertex
                (kIn n hn1 hnM.le)) - W) = 0 := by
              have h1' : q (chain (n + 1) hnM).1.2.1 - W =
                  (a • W + b • (chain n hnM.le).1.2.2.2.2.1
                    ((T₀.simplex (chain n hnM.le).1.1).vertex (kIn n hn1 hnM.le))) - (a + b) • W :=
                      by
                rw [heq, hab, one_smul]
              have h2 : q (chain (n + 1) hnM).1.2.1 - W =
                  b • ((chain n hnM.le).1.2.2.2.2.1
                    ((T₀.simplex (chain n hnM.le).1.1).vertex (kIn n hn1 hnM.le)) - W) := by
                rw [h1']; module
              rw [h1, sub_self] at h2; exact h2.symm
            have hv0 := (smul_eq_zero.mp hsub).resolve_left hb.ne'
            have hnorm0 : ‖(T₀.simplex (chain n hnM.le).1.1).vertex (kIn n hn1 hnM.le) -
                (T₀.simplex (chain n hnM.le).1.1).vertex (hinge n hn1 hnM)‖ = 0 := by
              rw [← (chain n hnM.le).2.2.2.2.2.2.2.1, ← hW_n, hv0, norm_zero]
            exact hp0.1
              ((T₀.simplex _).vertex_injective (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm)
          · have hnM : n < M_max := by omega
            have hp0 := hhinge_props n hn1 hnM
            rw [hq0_def, hq0_def, htSeq_eq 0 (by omega), htSeq_eq 1 (by omega)]
            have h_ang : InnerProductGeometry.angle (q (chain (n + 0) (by omega)).1.2.1 - W)
                (q (chain (n + 1) hnM).1.2.1 - W) =
                T₀.oppAngle ((chain n hnM.le).1.1, hinge n hn1 hnM) := hp0.2.2.2.2.2.1
            rw [h_ang]
            have hIoo := sideOppositeAngle_mem_Ioo T₀.toIntrinsicDeltaComplex
              ((chain n hnM.le).1.1, hinge n hn1 hnM)
            set idx := hinge n hn1 hnM
            have heq_ang : sideOppositeAngle T₀.toIntrinsicDeltaComplex
                ((chain n hnM.le).1.1, idx) =
                T₀.oppAngle ((chain n hnM.le).1.1, idx) := by
              unfold sideOppositeAngle triangleOppositeAngle FlatTri3.oppAngle
              rcases fin3_cases_or idx with hidx | hidx | hidx
              · rw [hidx]; rfl
              · rw [hidx]; exact InnerProductGeometry.angle_comm _ _
              · rw [hidx]; rfl
            exact heq_ang ▸ hIoo
        linarith only [hK_gt, hlt_K]
    -- Induction on `m ≤ ⌊max B 0 / δ⌋ + 1`: `tAt (1 + m * K) ≥ m * δ`!
    let tAt : ℕ → ℝ := fun r ↦ if h : r ≤ M_max then (chain r h).1.2.1 else 0
    have htAt_eq : ∀ (r : ℕ) (hr : r ≤ M_max), tAt r = (chain r hr).1.2.1 :=
      fun r hr ↦ by simp only [tAt, hr, ↓reduceDIte]
    have hm_bound : ∀ (m : ℕ), 1 + m * K ≤ M_max → (m : ℝ) * δ ≤ tAt (1 + m * K) := by
      intro m
      induction m with
      | zero =>
        intro hm; simp only [Nat.cast_zero, zero_mul, add_zero]
        have hm1 : 1 ≤ M_max := by omega
        rw [htAt_eq 1 hm1]; exact (chain 1 hm1).2.1
      | succ m ih =>
        intro hm
        have hm' : 1 + m * K ≤ M_max := by
          have : 1 + m * K ≤ 1 + (m + 1) * K := by nlinarith
          exact this.trans hm
        have heq_idx : 1 + m * K + K = 1 + (m + 1) * K := by ring
        have hstep_m := hK_progress (1 + m * K) (by omega) (heq_idx.symm ▸ hm)
        rw [← htAt_eq (1 + m * K + K) (heq_idx.symm ▸ hm), ← htAt_eq (1 + m * K) hm',
          heq_idx] at hstep_m
        have hprev := ih hm'
        push_cast; linarith only [hprev, hstep_m]
    have hfinal := hm_bound (Nat.floor (max B 0 / δ) + 1) le_rfl
    rw [htAt_eq M_max le_rfl] at hfinal
    have hlt_L : (chain M_max le_rfl).1.2.1 < L := (chain M_max le_rfl).2.2.1
    have hfl_gt : max B 0 / δ < (Nat.floor (max B 0 / δ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hB_lt : max B 0 < ((Nat.floor (max B 0 / δ) + 1 : ℕ) : ℝ) * δ := by
      have := (div_lt_iff₀ hδ_pos).mp hfl_gt
      push_cast; linarith only [this]
    linarith only [hfinal, hlt_L, hB_lt, hLB, le_max_left B 0]

/-- Heron-formula expression for `triPhi σ` purely as a function of its three side lengths
`(a, b, c)`. -/
private def heronPhi (a b c : ℝ) : ℝ :=
  ((1 / 4 : ℝ) * Real.sqrt (4 * a ^ 2 * b ^ 2 - (a ^ 2 + b ^ 2 - c ^ 2) ^ 2) / 12) *
    (a ^ 2 + b ^ 2 + c ^ 2)

/-- Every positively oriented triangle `σ : EuclideanSimplex 3` satisfies
`triPhi σ = heronPhi ‖v₀ - v₁‖ ‖v₀ - v₂‖ ‖v₁ - v₂‖`. -/
private theorem triPhi_eq_heronPhi (σ : EuclideanSimplex 3)
    (hp : 0 < det2 (σ.vertex 1 - σ.vertex 0) (σ.vertex 2 - σ.vertex 0)) :
    triPhi σ = heronPhi ‖σ.vertex 0 - σ.vertex 1‖ ‖σ.vertex 0 - σ.vertex 2‖
      ‖σ.vertex 1 - σ.vertex 2‖ := by
  unfold triPhi heronPhi
  rw [simplexVolume_eq_half_det2 σ hp]
  set u := σ.vertex 1 - σ.vertex 0
  set v := σ.vertex 2 - σ.vertex 0
  have ha : ‖σ.vertex 0 - σ.vertex 1‖ = ‖u‖ := norm_sub_rev _ _
  have hb : ‖σ.vertex 0 - σ.vertex 2‖ = ‖v‖ := norm_sub_rev _ _
  have hc : ‖σ.vertex 1 - σ.vertex 2‖ = ‖u - v‖ := by
    rw [show u - v = σ.vertex 1 - σ.vertex 2 by dsimp only [u, v]; abel]
  rw [ha, hb, hc]
  have hid : 4 * ‖u‖ ^ 2 * ‖v‖ ^ 2 - (‖u‖ ^ 2 + ‖v‖ ^ 2 - ‖u - v‖ ^ 2) ^ 2 =
      (2 * det2 u v) ^ 2 := by
    have huv : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * ⟪u, v⟫ := by
      rw [norm_sub_sq_real]; ring
    rw [huv]
    have hu : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := norm_sq_euc2 u
    have hv : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := norm_sq_euc2 v
    have hiu : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := inner_euc2 u v
    rw [hu, hv, hiu]; dsimp only [det2]; ring
  rw [hid, Real.sqrt_sq (by linarith)]
  ring

/-- **Unconditional Bobenko–Springborn Existence Theorem (`exists_intrinsicDelaunay3`)**:
Every $3$-dimensional convex polytope `P : ConvexPolytope 3` admits an intrinsic Delaunay
triangulation `IntrinsicDelaunay3 P` (every edge satisfies opposite-angle sum $\le \pi$),
proved unconditionally via intrinsic Lawson edge flips on `initFlatTri3 P`, strict decrease of
the Bobenko–Springborn potential $\Phi(\mathcal{T})$, pointwise monotonicity of the power
function $q_{\mathcal{T}}$, and finiteness of bounded saddle-free geodesics on $\partial P$. -/
theorem exists_intrinsicDelaunay3 (P : ConvexPolytope 3) : Nonempty (IntrinsicDelaunay3 P) := by
  let T₀ : FlatTri3 P := initFlatTri3 P
  -- Uniform lower bound `-M₀ ≤ triPower (T₀.simplex c) x` across all initial cells:
  let M₀ : ℝ := ∑ c : T₀.Cell, ∑ i : Fin 3, ∑ j : Fin 3,
    ‖(T₀.simplex c).vertex i - (T₀.simplex c).vertex j‖ ^ 2
  have hM₀_nn : 0 ≤ M₀ := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hpow₀ : ∀ (c : T₀.Cell) (x : Euc 2), x ∈ (T₀.simplex c).carrier →
      -M₀ ≤ triPower (T₀.simplex c) x := by
    intro c x hx
    set σ := T₀.simplex c
    have hb := (mem_carrier_iff_baryCoord_nonneg σ x).mp hx
    have hsum1 := sum_baryCoord_eq_one σ x
    have htp : -triPower σ x ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖σ.vertex i - σ.vertex j‖ ^ 2 := by
      unfold triPower; rw [neg_neg]
      rw [Fin.sum_univ_three] at hsum1
      have h0 : baryCoord σ 0 x ≤ 1 := by linarith [hb 1, hb 2]
      have h1 : baryCoord σ 1 x ≤ 1 := by linarith [hb 0, hb 2]
      have h2 : baryCoord σ 2 x ≤ 1 := by linarith [hb 0, hb 1]
      have h01 : baryCoord σ 0 x * baryCoord σ 1 x ≤ 1 := by nlinarith [hb 0, hb 1]
      have h02 : baryCoord σ 0 x * baryCoord σ 2 x ≤ 1 := by nlinarith [hb 0, hb 2]
      have h12 : baryCoord σ 1 x * baryCoord σ 2 x ≤ 1 := by nlinarith [hb 1, hb 2]
      simp only [Fin.sum_univ_three]
      nlinarith [sq_nonneg ‖σ.vertex 0 - σ.vertex 0‖, sq_nonneg ‖σ.vertex 0 - σ.vertex 1‖,
        sq_nonneg ‖σ.vertex 0 - σ.vertex 2‖, sq_nonneg ‖σ.vertex 1 - σ.vertex 0‖,
        sq_nonneg ‖σ.vertex 1 - σ.vertex 1‖, sq_nonneg ‖σ.vertex 1 - σ.vertex 2‖,
        sq_nonneg ‖σ.vertex 2 - σ.vertex 0‖, sq_nonneg ‖σ.vertex 2 - σ.vertex 1‖,
        sq_nonneg ‖σ.vertex 2 - σ.vertex 2‖]
    have hc_le : ∑ i : Fin 3, ∑ j : Fin 3, ‖σ.vertex i - σ.vertex j‖ ^ 2 ≤ M₀ :=
      Finset.single_le_sum (f := fun c' : T₀.Cell ↦
        ∑ i : Fin 3, ∑ j : Fin 3, ‖(T₀.simplex c').vertex i - (T₀.simplex c').vertex j‖ ^ 2)
        (fun c' _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_univ c)
    linarith
  -- Construct the finite set `Pset : Finset ℝ` of ALL achievable potentials `T.phi`!
  set B : ℝ := 2 * Real.sqrt M₀
  have hL_fin := finite_saddleFreeGeodesic_lengths T₀ B
  let Lset : Finset ℝ := hL_fin.toFinset
  let Tset : Finset ℝ := ((Lset ×ˢ Lset) ×ˢ Lset).image (fun ⟨⟨a, b⟩, c⟩ ↦ heronPhi a b c)
  set N₀ : ℕ := Fintype.card T₀.Cell
  let Pset : Finset ℝ := (Finset.univ : Finset (Fin N₀ → Tset)).image
    (fun f ↦ ∑ i : Fin N₀, (f i : ℝ))
  have hphi_mem : ∀ (T : FlatTri3 P), Fintype.card T.Cell = N₀ →
      (∀ (c : T.Cell) (x : Euc 2), x ∈ (T.simplex c).carrier →
        -M₀ ≤ triPower (T.simplex c) x) →
      T.phi ∈ Pset := by
    intro T hcard hpow
    have htri_mem : ∀ c : T.Cell, triPhi (T.simplex c) ∈ Tset := fun c ↦ by
      rw [triPhi_eq_heronPhi (T.simplex c) (T.pos_orient c)]
      have hlen_mem : ∀ k : Fin 3,
          ‖(T.simplex c).vertex (prev3 k) - (T.simplex c).vertex (next3 k)‖ ∈ Lset := fun k ↦ by
        rw [Set.Finite.mem_toFinset]
        obtain ⟨γ, hγ⟩ := T.side_isSaddleFreeGeodesic (c, k)
        exact ⟨T.side_length_le_two_sqrt hM₀_nn hpow (c, k), _, _, γ, hγ⟩
      have h01 : ‖(T.simplex c).vertex 0 - (T.simplex c).vertex 1‖ ∈ Lset := by
        rw [norm_sub_rev]; simpa [next3, prev3] using hlen_mem 2
      have h02 : ‖(T.simplex c).vertex 0 - (T.simplex c).vertex 2‖ ∈ Lset := by
        simpa [next3, prev3] using hlen_mem 1
      have h12 : ‖(T.simplex c).vertex 1 - (T.simplex c).vertex 2‖ ∈ Lset := by
        rw [norm_sub_rev]; simpa [next3, prev3] using hlen_mem 0
      exact Finset.mem_image.mpr ⟨⟨⟨_, _⟩, _⟩,
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h01, h02⟩, h12⟩, rfl⟩
    let e : Fin N₀ ≃ T.Cell := (Fintype.equivFinOfCardEq hcard).symm
    refine Finset.mem_image.mpr ⟨fun i ↦ ⟨triPhi (T.simplex (e i)), htri_mem (e i)⟩,
      Finset.mem_univ _, ?_⟩
    unfold FlatTri3.phi
    exact Equiv.sum_comp e (fun c ↦ triPhi (T.simplex c))
  -- Strong induction on `(Pset.filter (· < T.phi)).card` terminates at a Delaunay `FlatTri3 P`!
  have hterm : ∀ (n : ℕ) (T : FlatTri3 P),
      Fintype.card T.Cell = N₀ →
      (∀ (c : T.Cell) (x : Euc 2), x ∈ (T.simplex c).carrier →
        -M₀ ≤ triPower (T.simplex c) x) →
      (Pset.filter (· < T.phi)).card ≤ n →
      Nonempty (IntrinsicDelaunay3 P) := by
    intro n
    induction n with
    | zero =>
      intro T hcard hpow h0
      by_cases hDel : ∀ s : T.Cell × Fin 3, T.oppAngle s + T.oppAngle (T.twin s) ≤ Real.pi
      · exact ⟨T.toIntrinsicDelaunay3 hDel⟩
      · exfalso
        push Not at hDel
        obtain ⟨s, hnd⟩ := hDel
        set T' := T.flip s hnd
        obtain ⟨hphi_lt, hpow'⟩ := T.flip_props s hnd
        have hmem' : T'.phi ∈ Pset.filter (· < T.phi) :=
          Finset.mem_filter.mpr ⟨hphi_mem T' hcard (hpow' M₀ hpow), hphi_lt⟩
        have hpos : 0 < (Pset.filter (· < T.phi)).card := Finset.card_pos.mpr ⟨_, hmem'⟩
        omega
    | succ n ih =>
      intro T hcard hpow hle
      by_cases hDel : ∀ s : T.Cell × Fin 3, T.oppAngle s + T.oppAngle (T.twin s) ≤ Real.pi
      · exact ⟨T.toIntrinsicDelaunay3 hDel⟩
      · push Not at hDel
        obtain ⟨s, hnd⟩ := hDel
        set T' := T.flip s hnd
        obtain ⟨hphi_lt, hpow'⟩ := T.flip_props s hnd
        have hss : Pset.filter (· < T'.phi) ⊂ Pset.filter (· < T.phi) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun x hx ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2.trans hphi_lt⟩, fun heq ↦ ?_⟩
          have hmem' : T'.phi ∈ Pset.filter (· < T.phi) :=
            Finset.mem_filter.mpr ⟨hphi_mem T' hcard (hpow' M₀ hpow), hphi_lt⟩
          rw [← heq] at hmem'
          exact lt_irrefl _ (Finset.mem_filter.mp hmem').2
        have hcard_lt : (Pset.filter (· < T'.phi)).card < (Pset.filter (· < T.phi)).card :=
          Finset.card_lt_card hss
        exact ih T' hcard (hpow' M₀ hpow) (Nat.le_of_lt_succ (hcard_lt.trans_le hle))
  exact hterm (Pset.filter (· < T₀.phi)).card T₀ rfl hpow₀ le_rfl

end FiniteTermination

end FlatTri3Section

/-! ### 5. DCG Lemma 3 (`lem_triangle_fem_identities_dcg`) & DCG Proposition 4
(`prop_surface_spectral_transfer_dcg`) -/

section DCGLemma3Prop4

/-- **DCG Lemma 3 (`lem:triangle-fem-identities`)**: exact $d = 3$ Euclidean triangle FEM mass,
mass-lumping deficit, Pinkall–Polthier cotangent stiffness, and altitude-gradient identities on
any non-degenerate triangle `σ : EuclideanSimplex 3` and vertex vector `g : Fin 3 → ℝ`. -/
theorem lem_triangle_fem_identities_dcg (σ : EuclideanSimplex 3) (g : Fin 3 → ℝ) :
    (∀ i : Fin 3, ∫ x in σ.carrier, baryCoord σ i x ∂volume = simplexVolume σ / 3) ∧
    (∀ i j : Fin 3,
      ∫ x in σ.carrier, baryCoord σ i x * baryCoord σ j x ∂volume =
        ((1 + if i = j then (1 : ℝ) else 0) / 12) * simplexVolume σ) ∧
    (∫ x in σ.carrier, affineExt σ g x ∂volume =
      (simplexVolume σ / 3) * ∑ i : Fin 3, g i) ∧
    (∫ x in σ.carrier, (affineExt σ g x) ^ 2 ∂volume =
      (simplexVolume σ / 12) * ((∑ i : Fin 3, (g i) ^ 2) + (∑ i : Fin 3, g i) ^ 2)) ∧
    ((1 / 3 : ℝ) * ∑ i : Fin 3, (g i) ^ 2 -
        (1 / 12 : ℝ) * ((∑ i : Fin 3, (g i) ^ 2) + (∑ i : Fin 3, g i) ^ 2) =
      (1 / 12 : ℝ) * ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (i < ·), (g i - g j) ^ 2) ∧
    (∀ i : Fin 3, 0 < simplexAltitude σ i ∧ ‖baryGrad σ i‖ = (simplexAltitude σ i)⁻¹) ∧
    (∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k →
      -(simplexVolume σ * ⟪baryGrad σ i, baryGrad σ j⟫) =
        (1 / 2 : ℝ) * Real.cot (triangleOppositeAngle σ i j k)) ∧
    (simplexVolume σ * (∑ r : Fin 3, (simplexAltitude σ r)⁻¹ ^ 2) =
      Real.cot (triangleOppositeAngle σ 1 2 0) +
        Real.cot (triangleOppositeAngle σ 0 2 1) +
        Real.cot (triangleOppositeAngle σ 0 1 2)) ∧
    (‖affineExtGrad σ g‖ ^ 2 =
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (i < ·),
        (-⟪baryGrad σ i, baryGrad σ j⟫) * (g i - g j) ^ 2) ∧
    (‖affineExtGrad σ g‖ ^ 2 ≤
      (∑ i : Fin 3, (simplexAltitude σ i)⁻¹ ^ 2) *
        ((1 / 3 : ℝ) * ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (i < ·), (g i - g j) ^ 2)) ∧
    (IsRegularSimplex σ →
      ‖affineExtGrad σ g‖ ^ 2 =
        (1 / 6 : ℝ) * (∑ i : Fin 3, (simplexAltitude σ i)⁻¹ ^ 2) *
          ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (i < ·), (g i - g j) ^ 2) := by
  have hfem := lem_simplex_fem_mass_grad (by decide : 2 ≤ 3) σ g
  norm_num at hfem
  refine ⟨hfem.1, hfem.2.1, hfem.2.2.1, hfem.2.2.2.1, hfem.2.2.2.2.2.1,
    hfem.2.2.2.2.2.2.1,
    fun hij hik hjk ↦ triangle_neg_area_inner_baryGrad_eq_half_cot σ hij hik hjk,
    triangle_area_sum_inv_altitude_sq_eq_sum_cot σ,
    by simpa only [Finset.sum_neg_distrib, neg_mul] using hfem.2.2.2.2.2.2.2.1,
    by simpa only [inv_pow] using hfem.2.2.2.2.2.2.2.2.1,
    fun hreg ↦ by simpa only [inv_pow] using hfem.2.2.2.2.2.2.2.2.2 hreg⟩

/-- **DCG Proposition 4 (`prop:surface-spectral-transfer`)**: complete surface-to-graph spectral
transfer on any convex $3$-polytope `P : ConvexPolytope 3`, bundling:
1. Continuum Poincaré (`thm_boundary_poincare_pi_sq`) & conforming $P_1$ Rayleigh–Ritz bounds;
2. Mass-lumping estimate, cotangent spectral gap lower bounds, AND **unconditional** Bobenko–
   Springborn existence `Nonempty (IntrinsicDelaunay3 P)` with non-negative edge weights;
3. Pulling-triangulation strictly positive routed $1$-skeleton conductances, conditioning bounds,
   and simplicial simplification `routingLoad P T = 1`. -/
theorem prop_surface_spectral_transfer_dcg (P : ConvexPolytope 3) :
    -- Part (1): Continuum & conforming P1 Rayleigh–Ritz bounds
    (Real.pi ^ 2 / (boundaryDiam P) ^ 2 ≤ continuumSpectralGap P ∧
      ∀ T : IntrinsicDeltaComplex P,
        continuumSpectralGap P ≤ p1SpectralGap T ∧
        Real.pi ^ 2 / (boundaryDiam P) ^ 2 ≤ p1SpectralGap T) ∧
    -- Part (2): Mass-lumping, cotangent lower bounds, AND unconditional `IntrinsicDelaunay3 P`
    ((∀ (T : IntrinsicDeltaComplex P) (f : P.Vertex → ℝ),
        T.baryMean f = 0 →
        0 ≤ T.baryVar f - T.massForm f ∧
        T.baryVar f - T.massForm f ≤ (1 / 4 : ℝ) * T.maxEdgeLen ^ 2 * T.dirichletEnergyP1 f) ∧
      (∀ T : IntrinsicDeltaComplex P,
        cotanSpectralGap T ≤ p1SpectralGap T ∧
        max (continuumSpectralGap P / 4)
          (continuumSpectralGap P /
            (1 + (1 / 4 : ℝ) * T.maxEdgeLen ^ 2 * continuumSpectralGap P)) ≤
          cotanSpectralGap T ∧
        max (Real.pi ^ 2 / (4 * (boundaryDiam P) ^ 2))
          (Real.pi ^ 2 /
            ((boundaryDiam P) ^ 2 + (1 / 4 : ℝ) * Real.pi ^ 2 * T.maxEdgeLen ^ 2)) ≤
          cotanSpectralGap T) ∧
      (∃ D : IntrinsicDelaunay3 P,
        (∀ s : D.Cell × Fin 3, 0 ≤ D.delaunayEdgeWeight s) ∧
        (∀ u v : P.Vertex, 0 ≤ D.cotanWeight u v)) ∧
      (∀ D : IntrinsicDelaunay3 P,
        (∀ s : D.Cell × Fin 3, 0 ≤ D.delaunayEdgeWeight s) ∧
        (∀ u v : P.Vertex, 0 ≤ D.cotanWeight u v))) ∧
    -- Part (3): Pulling triangulation, positive routed conductances, & simplicial simplification
    ((∃ T : PullingTriangulation P,
        (∀ a b : P.Vertex, P.oneSkeleton.Adj a b → 0 < routedConductance P T a b) ∧
        (Real.pi ^ 2 / (24 * routingLoad P T)) *
            (minSimplexAltitude T.toIntrinsicDeltaComplex / boundaryDiam P) ^ 2 ≤
          spectralGapStd P T) ∧
      ∀ T : PullingTriangulation P,
        (∀ a b : P.Vertex, P.oneSkeleton.Adj a b → 0 < routedConductance P T a b) ∧
        cotanSpectralGap T.toIntrinsicDeltaComplex ≤
          graphSpectralGap P (routedConductance P T) T.baryWeight ∧
        Real.pi ^ 2 / (4 * (boundaryDiam P) ^ 2) ≤
          graphSpectralGap P (routedConductance P T) T.baryWeight ∧
        1 ≤ routingLoad P T ∧
        maxConductanceDeg P T ≤
          6 * routingLoad P T / (minSimplexAltitude T.toIntrinsicDeltaComplex) ^ 2 ∧
        Real.pi ^ 2 / (4 * maxConductanceDeg P T * (boundaryDiam P) ^ 2) ≤
          spectralGapStd P T ∧
        (Real.pi ^ 2 / (24 * routingLoad P T)) *
            (minSimplexAltitude T.toIntrinsicDeltaComplex / boundaryDiam P) ^ 2 ≤
          spectralGapStd P T ∧
        (IsSimplicialPolytope P →
          routingLoad P T = 1 ∧
          maxConductanceDeg P T ≤ 6 / (minSimplexAltitude T.toIntrinsicDeltaComplex) ^ 2 ∧
          (Real.pi ^ 2 / 24) *
              (minSimplexAltitude T.toIntrinsicDeltaComplex / boundaryDiam P) ^ 2 ≤
            spectralGapStd P T)) := by
  have hmain := thm_poincare_spectral_gap P (le_refl 3)
  obtain ⟨D₀⟩ := exists_intrinsicDelaunay3 P
  have h3a : (3 : ℝ) + 1 = 4 := by norm_num
  have h3b : ((3 : ℝ) - 1) / (2 * 4) = 1 / 4 := by norm_num
  have h3c : (3 : ℝ) * ((3 : ℝ) ^ 2 - 1) = 24 := by norm_num
  have h3d : (3 : ℝ) * ((3 : ℝ) - 1) = 6 := by norm_num
  simp only [Nat.cast_ofNat, h3a, h3b, h3c, h3d] at hmain
  refine ⟨hmain.1, ⟨hmain.2.1.1, fun T ↦ ⟨(hmain.2.1.2.1 T).1, (hmain.2.1.2.1 T).2.1,
    (hmain.2.1.2.1 T).2.2.1⟩,
    ⟨D₀, hmain.2.1.2.2 P D₀⟩, fun D ↦ hmain.2.1.2.2 P D⟩, hmain.2.2.1⟩

end DCGLemma3Prop4

/-! ### 6. Audit §4.5: Exact Cotangent and Routed Spectral Gaps of the Regular Icosahedron `I_0` -/

section IcosahedronI0Gaps

/-- Fast explicit adjacency table on `Fin 12` for the base regular icosahedron `I_0`
(kernel-verified against `rawIcoTri0` in `icosahedronI0_cotan_and_routed_gap`). -/
private def icoAdj0 (u v : Fin 12) : Bool :=
  match u.1 with
  | 0 => v.1 == 1 || v.1 == 4 || v.1 == 5 || v.1 == 8 || v.1 == 9
  | 1 => v.1 == 0 || v.1 == 6 || v.1 == 7 || v.1 == 8 || v.1 == 9
  | 2 => v.1 == 3 || v.1 == 4 || v.1 == 5 || v.1 == 10 || v.1 == 11
  | 3 => v.1 == 2 || v.1 == 6 || v.1 == 7 || v.1 == 10 || v.1 == 11
  | 4 => v.1 == 0 || v.1 == 2 || v.1 == 5 || v.1 == 8 || v.1 == 10
  | 5 => v.1 == 0 || v.1 == 2 || v.1 == 4 || v.1 == 9 || v.1 == 11
  | 6 => v.1 == 1 || v.1 == 3 || v.1 == 7 || v.1 == 8 || v.1 == 10
  | 7 => v.1 == 1 || v.1 == 3 || v.1 == 6 || v.1 == 9 || v.1 == 11
  | 8 => v.1 == 0 || v.1 == 1 || v.1 == 4 || v.1 == 6 || v.1 == 10
  | 9 => v.1 == 0 || v.1 == 1 || v.1 == 5 || v.1 == 7 || v.1 == 11
  | 10 => v.1 == 2 || v.1 == 3 || v.1 == 4 || v.1 == 6 || v.1 == 8
  | _ => v.1 == 2 || v.1 == 3 || v.1 == 5 || v.1 == 7 || v.1 == 9

/-- Antipodal involution on `Fin 12` for `rawIcoVert0` (`0↔3, 1↔2, 4↔7, 5↔6, 8↔11, 9↔10`). -/
private def icoAntip0 (u : Fin 12) : Fin 12 :=
  ⟨(u.1 / 4) * 4 + (3 - u.1 % 4), by omega⟩

/-- Adjacency operator of the icosahedron graph `I_0` on `Fin 12 → ℝ`. -/
private def icoAdjOp0 (g : Fin 12 → ℝ) (u : Fin 12) : ℝ :=
  ∑ v : Fin 12, if icoAdj0 u v then g v else 0

/-- Exact spectral bound for the icosahedron adjacency operator: every zero-mean `g : Fin 12 → ℝ`
satisfies `⟨g, A g⟩ ≤ √5 ‖g‖²` (proved via antipodal even/odd splitting: `A = -I` on even
zero-mean functions and `A² = 5I` on odd functions). -/
private theorem icoAdj0_spectral_bound (g : Fin 12 → ℝ) (hsum0 : ∑ u : Fin 12, g u = 0) :
    ∑ u : Fin 12, g u * icoAdjOp0 g u ≤ Real.sqrt 5 * ∑ u : Fin 12, (g u) ^ 2 := by
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hantip_inv : ∀ u : Fin 12, icoAntip0 (icoAntip0 u) = u := by decide
  have hantip_ne : ∀ u : Fin 12, icoAntip0 u ≠ u := by decide
  have hdiag_false : ∀ u : Fin 12, icoAdj0 u u = false := by decide
  have hantip_false : ∀ u : Fin 12, icoAdj0 u (icoAntip0 u) = false := by decide
  have hpart_even : ∀ u v : Fin 12, v ≠ u → v ≠ icoAntip0 u →
      icoAdj0 u v ≠ icoAdj0 u (icoAntip0 v) := by decide
  have hwalk2_odd : ∀ u w : Fin 12,
      ((Finset.univ.filter fun v : Fin 12 ↦ icoAdj0 u v && icoAdj0 v w).card : ℤ) -
      ((Finset.univ.filter fun v : Fin 12 ↦ icoAdj0 u v && icoAdj0 v (icoAntip0 w)).card : ℤ) =
      if w = u then 5 else if w = icoAntip0 u then -5 else 0 := by decide
  let ge : Fin 12 → ℝ := fun u ↦ (g u + g (icoAntip0 u)) / 2
  let go : Fin 12 → ℝ := fun u ↦ (g u - g (icoAntip0 u)) / 2
  have hge_sym : ∀ u, ge (icoAntip0 u) = ge u := fun u ↦ by dsimp only [ge]; rw [hantip_inv]; ring
  have hgo_anti : ∀ u, go (icoAntip0 u) = -go u := fun u ↦ by dsimp only [go]; rw [hantip_inv]; ring
  have hsum_antip : ∀ h : Fin 12 → ℝ, ∑ u : Fin 12, h (icoAntip0 u) = ∑ u : Fin 12, h u := fun h ↦
    Equiv.sum_comp ⟨icoAntip0, icoAntip0, hantip_inv, hantip_inv⟩ h
  have hge_sum0 : ∑ u : Fin 12, ge u = 0 := by
    dsimp only [ge]
    simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div, hsum_antip g, hsum0]; ring
  have hA_even : ∀ u : Fin 12, icoAdjOp0 ge u = -ge u := fun u ↦ by
    have h2 : 2 * icoAdjOp0 ge u = ∑ v : Fin 12,
        if v ≠ u ∧ v ≠ icoAntip0 u then ge v else 0 := by
      have ha1 : icoAdjOp0 ge u = ∑ v : Fin 12, if icoAdj0 u (icoAntip0 v) then ge v else 0 := by
        dsimp only [icoAdjOp0]
        rw [← hsum_antip (fun v ↦ if icoAdj0 u v then ge v else 0)]
        refine Finset.sum_congr rfl fun v _ ↦ by rw [hge_sym v]
      have hsum2 : 2 * icoAdjOp0 ge u = ∑ v : Fin 12,
          ((if icoAdj0 u v then ge v else 0) + (if icoAdj0 u (icoAntip0 v) then ge v else 0)) := by
        rw [two_mul, Finset.sum_add_distrib, ← ha1]; rfl
      rw [hsum2]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv1 : v = u
      · subst hv1
        simp [hdiag_false v, hantip_false v]
      · by_cases hv2 : v = icoAntip0 u
        · subst hv2
          simp [hantip_false u, hantip_inv u, hdiag_false u]
        · have hne := hpart_even u v hv1 hv2
          have hrhs : (if v ≠ u ∧ v ≠ icoAntip0 u then ge v else 0) = ge v := by simp [hv1, hv2]
          rw [hrhs]
          cases h1 : icoAdj0 u v <;> cases h2 : icoAdj0 u (icoAntip0 v) <;> simp_all
    have hrest : ∑ v : Fin 12, (if v ≠ u ∧ v ≠ icoAntip0 u then ge v else 0) =
        (∑ v : Fin 12, ge v) - ge u - ge (icoAntip0 u) := by
      have hspl : ∑ v : Fin 12, ge v =
          (∑ v : Fin 12, if v ≠ u ∧ v ≠ icoAntip0 u then ge v else 0) +
            ge u + ge (icoAntip0 u) := by
        have hmem2 : icoAntip0 u ∈ Finset.univ.erase u :=
          Finset.mem_erase.mpr ⟨hantip_ne u, Finset.mem_univ _⟩
        have hsub : Finset.univ.filter (fun v : Fin 12 ↦ v ≠ u ∧ v ≠ icoAntip0 u) =
            (Finset.univ.erase u).erase (icoAntip0 u) := by
          ext v; simp [and_comm]
        rw [← Finset.sum_filter, hsub, add_assoc, add_comm (ge u) (ge (icoAntip0 u)), ← add_assoc,
          Finset.sum_erase_add _ _ hmem2, Finset.sum_erase_add _ _ (Finset.mem_univ u)]
      linarith
    rw [hrest, hge_sum0, hge_sym u] at h2; linarith
  have hA2_odd : ∀ u : Fin 12, icoAdjOp0 (icoAdjOp0 go) u = 5 * go u := fun u ↦ by
    have hexp : icoAdjOp0 (icoAdjOp0 go) u =
        ∑ w : Fin 12, ((Finset.univ.filter fun v : Fin 12 ↦ icoAdj0 u v && icoAdj0 v w).card : ℝ) *
          go w := by
      dsimp only [icoAdjOp0]
      have h1 : ∀ v : Fin 12,
          (if icoAdj0 u v then ∑ w : Fin 12, if icoAdj0 v w then go w else 0 else 0) =
          ∑ w : Fin 12, if icoAdj0 u v && icoAdj0 v w then go w else 0 := fun v ↦ by
        cases h : icoAdj0 u v <;> simp
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have h2 : 2 * icoAdjOp0 (icoAdjOp0 go) u =
        ∑ w : Fin 12,
          (((Finset.univ.filter fun v : Fin 12 ↦ icoAdj0 u v && icoAdj0 v w).card : ℝ) -
           ((Finset.univ.filter fun v : Fin 12 ↦
             icoAdj0 u v && icoAdj0 v (icoAntip0 w)).card : ℝ)) *
            go w := by
      have ha : icoAdjOp0 (icoAdjOp0 go) u =
          ∑ w : Fin 12,
            -((Finset.univ.filter fun v : Fin 12 ↦
              icoAdj0 u v && icoAdj0 v (icoAntip0 w)).card : ℝ) *
              go w := by
        rw [hexp, ← hsum_antip]
        refine Finset.sum_congr rfl fun w _ ↦ by rw [hgo_anti w]; ring
      rw [two_mul, congrArg₂ (· + ·) hexp ha, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ by ring
    have h3 : ∑ w : Fin 12,
          (((Finset.univ.filter fun v : Fin 12 ↦ icoAdj0 u v && icoAdj0 v w).card : ℝ) -
           ((Finset.univ.filter fun v : Fin 12 ↦
             icoAdj0 u v && icoAdj0 v (icoAntip0 w)).card : ℝ)) *
            go w = 10 * go u := by
      have hcast : ∀ w : Fin 12,
          (((Finset.univ.filter fun v : Fin 12 ↦ icoAdj0 u v && icoAdj0 v w).card : ℝ) -
           ((Finset.univ.filter fun v : Fin 12 ↦
             icoAdj0 u v && icoAdj0 v (icoAntip0 w)).card : ℝ)) =
          if w = u then 5 else if w = icoAntip0 u then -5 else 0 := fun w ↦ by
        have hz := hwalk2_odd u w
        have hr : ((((Finset.univ.filter fun v : Fin 12 ↦ icoAdj0 u v && icoAdj0 v w).card : ℤ) -
            ((Finset.univ.filter fun v : Fin 12 ↦
              icoAdj0 u v && icoAdj0 v (icoAntip0 w)).card : ℤ) : ℤ) : ℝ) =
            ((if w = u then (5 : ℤ) else if w = icoAntip0 u then -5 else 0 : ℤ) : ℝ) :=
          congrArg (Int.cast : ℤ → ℝ) hz
        push_cast at hr
        split_ifs at hr ⊢ <;> linarith
      simp_rw [hcast]
      rw [← Finset.sum_subset (Finset.subset_univ ({u, icoAntip0 u} : Finset (Fin 12)))]
      · simp [hantip_ne u, (hantip_ne u).symm, hgo_anti u]; ring
      · intro w _ hw
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        simp [hw.1, hw.2]
    linarith
  have hA_symm : ∀ a b : Fin 12 →
      ℝ, ∑ u : Fin 12, a u * icoAdjOp0 b u = ∑ u : Fin 12, b u * icoAdjOp0 a u := by
    intro a b
    dsimp only [icoAdjOp0]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsym : ∀ u v : Fin 12, icoAdj0 u v = icoAdj0 v u := by decide
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hsym u v]; split_ifs <;> ring
  have hodd_norm : ∑ u : Fin 12, (icoAdjOp0 go u) ^ 2 = 5 * ∑ u : Fin 12, (go u) ^ 2 := by
    have h1 : ∑ u : Fin 12, (icoAdjOp0 go u) ^ 2 = ∑ u : Fin 12, icoAdjOp0 go u * icoAdjOp0 go u :=
        by
      refine Finset.sum_congr rfl fun u _ ↦ sq _
    rw [h1, hA_symm (icoAdjOp0 go) go]
    simp_rw [hA2_odd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  have hodd_cs : ∑ u : Fin 12, go u * icoAdjOp0 go u ≤ Real.sqrt 5 * ∑ u : Fin 12, (go u) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 12)) go (icoAdjOp0 go)
    rw [hodd_norm] at hcs
    have hsq : (∑ u : Fin 12, go u * icoAdjOp0 go u) ^ 2 ≤
        (Real.sqrt 5 * ∑ u : Fin 12, (go u) ^ 2) ^ 2 := by
      rw [mul_pow, hsq5_sq]; linarith
    have hnn : 0 ≤ Real.sqrt 5 * ∑ u : Fin 12, (go u) ^ 2 :=
      mul_nonneg hsq5_pos.le (Finset.sum_nonneg fun u _ ↦ sq_nonneg (go u))
    nlinarith [hsq, hnn]
  have horth_sq : ∑ u : Fin 12, (g u) ^ 2 =
      (∑ u : Fin 12, (ge u) ^ 2) + ∑ u : Fin 12, (go u) ^ 2 := by
    have h0 : ∑ u : Fin 12, ge u * go u = 0 := by
      have h1 : ∑ u : Fin 12, ge u * go u = ∑ u : Fin 12, -(ge u * go u) := by
        rw [← hsum_antip (fun u ↦ ge u * go u)]
        refine Finset.sum_congr rfl fun u _ ↦ by rw [hge_sym u, hgo_anti u]; ring
      rw [Finset.sum_neg_distrib] at h1; linarith
    have hexp : ∀ u : Fin 12, (g u) ^ 2 = (ge u) ^ 2 + (go u) ^ 2 + 2 * (ge u * go u) := fun u ↦ by
      dsimp only [ge, go]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, h0]; ring
  have hA_orth : ∑ u : Fin 12, g u * icoAdjOp0 g u =
      (∑ u : Fin 12, ge u * icoAdjOp0 ge u) + ∑ u : Fin 12, go u * icoAdjOp0 go u := by
    have hA_add : ∀ u, icoAdjOp0 g u = icoAdjOp0 ge u + icoAdjOp0 go u := fun u ↦ by
      dsimp only [icoAdjOp0]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ by
        split_ifs
        · dsimp only [ge, go]; ring
        · ring
    have hcross : ∑ u : Fin 12, go u * icoAdjOp0 ge u = 0 := by
      simp_rw [hA_even]
      have h0 : ∑ u : Fin 12, ge u * go u = 0 := by
        have h1 : ∑ u : Fin 12, ge u * go u = ∑ u : Fin 12, -(ge u * go u) := by
          rw [← hsum_antip (fun u ↦ ge u * go u)]
          refine Finset.sum_congr rfl fun u _ ↦ by rw [hge_sym u, hgo_anti u]; ring
        rw [Finset.sum_neg_distrib] at h1; linarith
      have : ∑ u : Fin 12, go u * -ge u = -(∑ u : Fin 12, ge u * go u) := by
        rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun u _ ↦ by ring
      rw [this, h0, neg_zero]
    have hcross2 : ∑ u : Fin 12, ge u * icoAdjOp0 go u = 0 := by
      rw [hA_symm ge go, hcross]
    have hexp : ∀ u, g u * icoAdjOp0 g u =
        ge u * icoAdjOp0 ge u + go u * icoAdjOp0 go u + ge u * icoAdjOp0 go u +
          go u * icoAdjOp0 ge u := fun u ↦ by
      rw [hA_add u]; have : g u = ge u + go u := by dsimp only [ge, go]; ring
      rw [this]; ring
    simp_rw [hexp, Finset.sum_add_distrib, hcross, hcross2]; ring
  have heven_val : ∑ u : Fin 12, ge u * icoAdjOp0 ge u = -(∑ u : Fin 12, (ge u) ^ 2) := by
    simp_rw [hA_even, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hA_orth, heven_val, horth_sq]
  nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin 12))) fun u _ ↦ sq_nonneg (ge u),
    hsq5_pos]

/-- Coordinate test function `g0 u = zphiEval (rawIcoVert0 u 0)` is a zero-mean nonzero
`√5`-eigenvector of `icoAdjOp0`. -/
private theorem icoAdj0_eigenvector_x0 :
    let g0 : Fin 12 → ℝ := fun u ↦ zphiEval (rawIcoVert0 u 0)
    (∑ u : Fin 12, g0 u = 0) ∧ (0 < ∑ u : Fin 12, (g0 u) ^ 2) ∧
    (∀ u : Fin 12, icoAdjOp0 g0 u = Real.sqrt 5 * g0 u) := by
  dsimp only
  let g0 : Fin 12 → ℝ := fun u ↦ zphiEval (rawIcoVert0 u 0)
  have hsq5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hantip_inv : ∀ u : Fin 12, icoAntip0 (icoAntip0 u) = u := by decide
  have hadd : ∀ x y : ZPhi, zphiEval (zphiAdd x y) = zphiEval x + zphiEval y := fun x y ↦ by
    dsimp [zphiEval, zphiAdd]; push_cast; ring
  have hmul : ∀ x y : ZPhi, zphiEval (zphiMul x y) = zphiEval x * zphiEval y := fun x y ↦ by
    dsimp [zphiEval, zphiMul]; push_cast; ring_nf; rw [hsq5_sq]; ring
  have hg0_sum : ∑ u : Fin 12, g0 u = 0 := by
    have h1 : ∀ u : Fin 12, g0 (icoAntip0 u) = -g0 u := fun u ↦ by
      have hzp : ∀ w : Fin 12, zphiAdd (rawIcoVert0 (icoAntip0 w) 0) (rawIcoVert0 w 0) = (0, 0) :=
          by
        decide
      have := congrArg zphiEval (hzp u)
      rw [hadd] at this; dsimp only [g0, zphiEval] at this ⊢; linarith
    have h2 : ∑ u : Fin 12, g0 u = ∑ u : Fin 12, -(g0 u) := by
      rw [← Equiv.sum_comp ⟨icoAntip0, icoAntip0, hantip_inv, hantip_inv⟩ g0]
      exact Finset.sum_congr rfl fun u _ ↦ h1 u
    rw [Finset.sum_neg_distrib] at h2; linarith
  have hg0_sq_pos : 0 < ∑ u : Fin 12, (g0 u) ^ 2 := by
    have h4 : (g0 4) ^ 2 = 1 := by dsimp [g0, rawIcoVert0, zphiEval]; norm_num
    exact lt_of_lt_of_le (by linarith : (0 : ℝ) < (g0 4) ^ 2)
      (Finset.single_le_sum (fun u _ ↦ sq_nonneg (g0 u)) (Finset.mem_univ 4))
  have heig_zphi : ∀ u : Fin 12,
      (List.finRange 12).foldl
        (fun acc v ↦ if icoAdj0 u v then zphiAdd acc (rawIcoVert0 v 0) else acc) (0, 0) =
      zphiMul (-1, 2) (rawIcoVert0 u 0) := by decide
  have hfold_eq : ∀ (u : Fin 12) (l : List (Fin 12)) (acc : ZPhi),
      zphiEval (l.foldl (fun a v ↦ if icoAdj0 u v then zphiAdd a (rawIcoVert0 v 0) else a) acc) =
      zphiEval acc + (l.map fun v ↦ if icoAdj0 u v then g0 v else 0).sum := by
    intro u l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      split_ifs
      · rw [hadd]; dsimp only [g0]; ring
      · ring
  have hA_g0 : ∀ u : Fin 12, icoAdjOp0 g0 u = Real.sqrt 5 * g0 u := fun u ↦ by
    have h1 := congrArg zphiEval (heig_zphi u)
    rw [hfold_eq u (List.finRange 12) (0, 0), hmul] at h1
    have hsum_l : ((List.finRange 12).map fun v ↦ if icoAdj0 u v then g0 v else 0).sum =
        icoAdjOp0 g0 u := by
      dsimp only [icoAdjOp0]
      rw [← Fin.sum_univ_def]
    have h00 : zphiEval (0, 0) = 0 := by dsimp [zphiEval]; ring
    have hm12 : zphiEval (-1, 2) = Real.sqrt 5 := by dsimp [zphiEval]; ring
    rw [hsum_l, h00, zero_add, hm12] at h1
    exact h1
  exact ⟨hg0_sum, hg0_sq_pos, hA_g0⟩

/-- Permutation invariance of the symmetric triangle squared-difference sum on `Fin 3`. -/
private theorem fin3_perm_sq_diff_sum (σ : Equiv.Perm (Fin 3)) (w : Fin 3 → ℝ) :
    (w (σ 0) - w (σ 1)) ^ 2 + (w (σ 0) - w (σ 2)) ^ 2 + (w (σ 1) - w (σ 2)) ^ 2 =
    (w 0 - w 1) ^ 2 + (w 0 - w 2) ^ 2 + (w 1 - w 2) ^ 2 := by
  have h1 : ∑ i : Fin 3, w (σ i) = ∑ i : Fin 3, w i := Equiv.sum_comp σ w
  have h2 : ∑ i : Fin 3, (w (σ i)) ^ 2 = ∑ i : Fin 3, (w i) ^ 2 :=
    Equiv.sum_comp σ (fun i ↦ (w i) ^ 2)
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at h1 h2
  calc (w (σ 0) - w (σ 1)) ^ 2 + (w (σ 0) - w (σ 2)) ^ 2 + (w (σ 1) - w (σ 2)) ^ 2
      = 3 * (w (σ 0) ^ 2 + w (σ 1) ^ 2 + w (σ 2) ^ 2) - (w (σ 0) + w (σ 1) + w (σ 2)) ^ 2 := by
          ring
    _ = 3 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) - (w 0 + w 1 + w 2) ^ 2 := by rw [h1, h2]
    _ = (w 0 - w 1) ^ 2 + (w 0 - w 2) ^ 2 + (w 1 - w 2) ^ 2 := by ring

/-- Combinatorial double-counting identity on the $20$ triangles of `I_0`: summing the three
squared edge differences over all $20$ triangles equals `2 (5 ‖g‖² - ⟨g, A g⟩)`. -/
private theorem icoTri0_sum_sq_diff_eq (g : Fin 12 → ℝ) :
    ∑ t : Fin 20,
      ((g (rawIcoTri0 t 0) - g (rawIcoTri0 t 1)) ^ 2 +
       (g (rawIcoTri0 t 0) - g (rawIcoTri0 t 2)) ^ 2 +
       (g (rawIcoTri0 t 1) - g (rawIcoTri0 t 2)) ^ 2) =
    2 * (5 * (∑ u : Fin 12, (g u) ^ 2) - ∑ u : Fin 12, g u * icoAdjOp0 g u) := by
  have htri_inj : ∀ (t : Fin 20) (i j : Fin 3), rawIcoTri0 t i = rawIcoTri0 t j → i = j := by decide
  have hcomb_eq : ∑ t : Fin 20,
        ((g (rawIcoTri0 t 0) - g (rawIcoTri0 t 1)) ^ 2 +
         (g (rawIcoTri0 t 0) - g (rawIcoTri0 t 2)) ^ 2 +
         (g (rawIcoTri0 t 1) - g (rawIcoTri0 t 2)) ^ 2) =
      ∑ u : Fin 12, ∑ v : Fin 12, if icoAdj0 u v then (g u - g v) ^ 2 else 0 := by
    have hcnt : ∀ u v : Fin 12,
        (Finset.univ.filter fun t : Fin 20 ↦
          (rawIcoTri0 t 0 = u ∧ rawIcoTri0 t 1 = v) ∨ (rawIcoTri0 t 1 = u ∧ rawIcoTri0 t 0 = v) ∨
          (rawIcoTri0 t 0 = u ∧ rawIcoTri0 t 2 = v) ∨ (rawIcoTri0 t 2 = u ∧ rawIcoTri0 t 0 = v) ∨
          (rawIcoTri0 t 1 = u ∧
            rawIcoTri0 t 2 = v) ∨ (rawIcoTri0 t 2 = u ∧ rawIcoTri0 t 1 = v)).card =
        if icoAdj0 u v then 2 else 0 := by decide
    have hlhs : ∑ t : Fin 20,
          ((g (rawIcoTri0 t 0) - g (rawIcoTri0 t 1)) ^ 2 +
           (g (rawIcoTri0 t 0) - g (rawIcoTri0 t 2)) ^ 2 +
           (g (rawIcoTri0 t 1) - g (rawIcoTri0 t 2)) ^ 2) =
        (1 / 2 : ℝ) * ∑ t : Fin 20, ∑ u : Fin 12, ∑ v : Fin 12,
          if ((rawIcoTri0 t 0 = u ∧ rawIcoTri0 t 1 = v) ∨
            (rawIcoTri0 t 1 = u ∧ rawIcoTri0 t 0 = v) ∨
              (rawIcoTri0 t 0 = u ∧
                rawIcoTri0 t 2 = v) ∨ (rawIcoTri0 t 2 = u ∧ rawIcoTri0 t 0 = v) ∨
              (rawIcoTri0 t 1 = u ∧ rawIcoTri0 t 2 = v) ∨ (rawIcoTri0 t 2 = u ∧ rawIcoTri0 t 1 = v))
          then (g u - g v) ^ 2 else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have h01 : rawIcoTri0 t 0 ≠ rawIcoTri0 t 1 := fun h ↦ by
        have := htri_inj t 0 1 h; exact absurd this (by decide)
      have h02 : rawIcoTri0 t 0 ≠ rawIcoTri0 t 2 := fun h ↦ by
        have := htri_inj t 0 2 h; exact absurd this (by decide)
      have h12 : rawIcoTri0 t 1 ≠ rawIcoTri0 t 2 := fun h ↦ by
        have := htri_inj t 1 2 h; exact absurd this (by decide)
      set a := rawIcoTri0 t 0; set b := rawIcoTri0 t 1; set c := rawIcoTri0 t 2
      have hinner : ∑ u : Fin 12, ∑ v : Fin 12,
            (if (a = u ∧ b = v) ∨ (b = u ∧ a = v) ∨ (a = u ∧ c = v) ∨ (c = u ∧ a = v) ∨
                (b = u ∧ c = v) ∨ (c = u ∧ b = v) then (g u - g v) ^ 2 else 0) =
          2 * ((g a - g b) ^ 2 + (g a - g c) ^ 2 + (g b - g c) ^ 2) := by
        have hu_s : ∀ u : Fin 12,
            (∑ v : Fin 12, if (a = u ∧ b = v) ∨ (b = u ∧ a = v) ∨ (a = u ∧ c = v) ∨
                (c = u ∧ a = v) ∨ (b = u ∧ c = v) ∨ (c = u ∧ b = v)
              then (g u - g v) ^ 2 else 0) =
            if u = a then (g a - g b) ^ 2 + (g a - g c) ^ 2
            else if u = b then (g b - g a) ^ 2 + (g b - g c) ^ 2
            else if u = c then (g c - g a) ^ 2 + (g c - g b) ^ 2
            else 0 := fun u ↦ by
          by_cases hua : u = a
          · subst hua; simp only [ite_true]
            rw [← Finset.sum_subset (Finset.subset_univ ({b, c} : Finset (Fin 12)))]
            · simp [h12]
            · intro v _ hv
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
              simp [h01.symm, h02.symm, Ne.symm hv.1, Ne.symm hv.2]
          · by_cases hub : u = b
            · subst hub; simp only [hua, ite_false, ite_true]
              rw [← Finset.sum_subset (Finset.subset_univ ({a, c} : Finset (Fin 12)))]
              · simp [h02]
              · intro v _ hv
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
                simp [h01, h12.symm, Ne.symm hv.1, Ne.symm hv.2]
            · by_cases huc : u = c
              · subst huc; simp only [hua, hub, ite_false, ite_true]
                rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin 12)))]
                · simp [h01]
                · intro v _ hv
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
                  simp [h02, h12, Ne.symm hv.1, Ne.symm hv.2]
              · simp only [hua, hub, huc, ite_false]
                refine Finset.sum_eq_zero fun v _ ↦ ?_
                simp [Ne.symm hua, Ne.symm hub, Ne.symm huc]
        simp_rw [hu_s]
        have hfin' : ∑ u : Fin 12, (if u = a then (g a - g b) ^ 2 + (g a - g c) ^ 2
            else if u = b then (g b - g a) ^ 2 + (g b - g c) ^ 2
            else if u = c then (g c - g a) ^ 2 + (g c - g b) ^ 2 else 0) =
            2 * ((g a - g b) ^ 2 + (g a - g c) ^ 2 + (g b - g c) ^ 2) := by
          rw [← Finset.sum_subset (Finset.subset_univ ({a, b, c} : Finset (Fin 12)))]
          · simp [h01, h02, h12, h01.symm, h02.symm, h12.symm]; ring
          · intro u _ hu
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
            simp [hu.1, hu.2.1, hu.2.2]
        exact hfin'
      rw [hinner]; ring
    rw [hlhs, Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 20)))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, hcnt u v, nsmul_eq_mul]
    split_ifs <;> (push_cast; ring)
  rw [hcomb_eq]
  have hdeg5 : ∀ u : Fin 12, (Finset.univ.filter fun v : Fin 12 ↦ icoAdj0 u v).card = 5 := by decide
  have hsym : ∀ u v : Fin 12, icoAdj0 u v = icoAdj0 v u := by decide
  have h1 : ∀ u : Fin 12, ∑ v : Fin 12, (if icoAdj0 u v then (g u - g v) ^ 2 else 0) =
      5 * (g u) ^ 2 - 2 * g u * icoAdjOp0 g u +
        ∑ v : Fin 12, (if icoAdj0 u v then (g v) ^ 2 else 0) := fun u ↦ by
    have ha : ∀ v : Fin 12, (if icoAdj0 u v then (g u - g v) ^ 2 else 0) =
        (if icoAdj0 u v then (g u) ^ 2 else 0) -
        2 * g u * (if icoAdj0 u v then g v else 0) +
        (if icoAdj0 u v then (g v) ^ 2 else 0) := fun v ↦ by split_ifs <;> ring
    simp_rw [ha, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h5 : ∑ v : Fin 12, (if icoAdj0 u v then (g u) ^ 2 else 0) = 5 * (g u) ^ 2 := by
      rw [← Finset.sum_filter, Finset.sum_const, hdeg5 u, nsmul_eq_mul]; push_cast; rfl
    rw [h5]; rfl
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hswap : ∑ u : Fin 12, ∑ v : Fin 12, (if icoAdj0 u v then (g v) ^ 2 else 0) =
      5 * ∑ v : Fin 12, (g v) ^ 2 := by
    rw [Finset.sum_comm]
    have h5 : ∀ v : Fin 12, ∑ u : Fin 12, (if icoAdj0 u v then (g v) ^ 2 else 0) =
        5 * (g v) ^ 2 := fun v ↦ by
      simp_rw [hsym _ v]
      rw [← Finset.sum_filter, Finset.sum_const, hdeg5 v, nsmul_eq_mul]; push_cast; rfl
    simp_rw [h5, ← Finset.mul_sum]
  have hmid : ∑ u : Fin 12, 2 * g u * icoAdjOp0 g u = 2 * ∑ u : Fin 12, g u * icoAdjOp0 g u := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hswap, hmid]; ring

-- tier: T0
theorem bs_ico0_energy_ratio (s : ℝ) (hs : s ^ 2 = 5) (hsp : 0 < s) :
    (1 / (15 * (2 - 2 / s))) * (5 - s) = 1 / 6 := by
  have hne : 2 - 2 / s ≠ 0 := by nlinarith [div_mul_cancel₀ (2 : ℝ) hsp.ne']
  have hs1 : s - 1 ≠ 0 := by nlinarith
  field_simp [hsp.ne', hne, hs1]
  nlinarith

/-- **Audit §4.5 (`icosahedronI0_cotan_and_routed_gap`)**: on the regular unit-circumradius
icosahedron `I_0 = geodesicIcosahedron 0` equipped with its canonical pulling triangulation `T`,
the lumped-mass cotangent eigenvalue and routed $1$-skeleton spectral gap satisfy the exact values
`λ_1^{cot}(I_0) = 2` and `λ_1(G(I_0), c, m_bar) = 4`. -/
theorem icosahedronI0_cotan_and_routed_gap :
    let P := geodesicIcosahedron 0
    let T := canonicalPullingTriangulation P (le_refl 3)
    cotanSpectralGap T.toIntrinsicDeltaComplex = 2 ∧
    graphSpectralGap P (routedConductance P T) T.baryWeight = 4 := by
  dsimp only
  set P := geodesicIcosahedron 0
  set T := canonicalPullingTriangulation P (le_refl 3)
  have hstruct := geodesicIcosahedron_structure 0
  have hico := icoPos0_verified_props
  have hSimp : IsSimplicialPolytope P := hstruct.2.2.2.2.2.2.2.2.2.1
  have hV_range : P.vertices = Set.range icoPos0 := hstruct.2.2.2.1
  obtain ⟨eF, heF⟩ := hstruct.2.2.2.2.2.2.1
  -- Build explicit vertex equivalence `eV : Fin 12 ≃ P.Vertex` with `(eV u).1 = icoPos0 u`:
  have hmemV : ∀ u : Fin 12, icoPos0 u ∈ P.vertices := fun u ↦ hV_range ▸ ⟨u, rfl⟩
  let toV : Fin 12 → P.Vertex := fun u ↦ ⟨icoPos0 u, hmemV u⟩
  have htoV_inj : Function.Injective toV := fun a b h ↦ hico.2.1 (congrArg Subtype.val h)
  have htoV_surj : Function.Surjective toV := fun ⟨x, hx⟩ ↦ by
    obtain ⟨u, rfl⟩ := hV_range ▸ hx; exact ⟨u, rfl⟩
  let eV : Fin 12 ≃ P.Vertex := Equiv.ofBijective toV ⟨htoV_inj, htoV_surj⟩
  have heV_val : ∀ u : Fin 12, (eV u).1 = icoPos0 u := fun _ ↦ rfl
  -- Bijection `eC : Fin 20 ≃ T.Cell` via `T.simplicial_card_cell_per_facet hSimp`:
  have hexC : ∀ t : Fin 20, ∃! c : T.Cell, T.cellFacet c = eF t := fun t ↦ by
    have hcard := T.simplicial_card_cell_per_facet hSimp (eF t)
    obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hcard
    have hc_mem : c ∈ Finset.univ.filter (fun c'' : T.Cell ↦ T.cellFacet c'' = eF t) := by
      rw [hc_eq]; exact Finset.mem_singleton_self c
    refine ⟨c, (Finset.mem_filter.mp hc_mem).2, fun c' hc' ↦ ?_⟩
    have hm : c' ∈ Finset.univ.filter (fun c'' : T.Cell ↦ T.cellFacet c'' = eF t) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩
    rw [hc_eq] at hm; exact Finset.mem_singleton.mp hm
  let toC : Fin 20 → T.Cell := fun t ↦ (hexC t).choose
  have htoC_fac : ∀ t : Fin 20, T.cellFacet (toC t) = eF t := fun t ↦ (hexC t).choose_spec.1
  have htoC_bij : Function.Bijective toC := by
    refine ⟨fun a b h ↦ eF.injective (by rw [← htoC_fac a, ← htoC_fac b, h]), fun c ↦ ?_⟩
    refine ⟨eF.symm (T.cellFacet c), ?_⟩
    exact ((hexC (eF.symm (T.cellFacet c))).choose_spec.2 c (by simp)).symm
  let eC : Fin 20 ≃ T.Cell := Equiv.ofBijective toC htoC_bij
  -- Each cell `eC t` has the exact same vertex set `{eV (rawIcoTri0 t 0), eV (rawIcoTri0 t 1), eV
  -- (rawIcoTri0 t 2)}`:
  have hcell_verts : ∀ t : Fin 20,
      Finset.univ.image (T.cellVertex (eC t)) =
        Finset.univ.image (fun i : Fin 3 ↦ eV (rawIcoTri0 t i)) := by
    intro t
    have hsub : Finset.univ.image (T.cellVertex (eC t)) ⊆ (eF t).vertices := by
      rintro _ hm; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
      rw [← htoC_fac t]; exact T.cellVertex_mem_facet (eC t) i
    have hcard1 : (Finset.univ.image (T.cellVertex (eC t))).card = 3 := by
      rw [Finset.card_image_of_injective _ (T.cellVertex_injective (eC t)),
        Finset.card_univ, Fintype.card_fin]
    have hcardF : (eF t).vertices.card = 3 := hSimp.facet_card_eq (eF t)
    have heq1 : Finset.univ.image (T.cellVertex (eC t)) = (eF t).vertices :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have heq2 : Finset.univ.image (fun i : Fin 3 ↦ eV (rawIcoTri0 t i)) = (eF t).vertices := by
      ext v
      have hset : (Subtype.val : P.Vertex → Euc 3) '' ((eF t).vertices : Set P.Vertex) =
          Set.range (fun i : Fin 3 ↦ icoPos0 (rawIcoTri0 t i)) := (heF t).2
      constructor
      · intro hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
        have hm : (eV (rawIcoTri0 t i)).1 ∈
            (Subtype.val : P.Vertex → Euc 3) '' ((eF t).vertices : Set P.Vertex) := by
          rw [hset]; exact ⟨i, rfl⟩
        obtain ⟨w, hw, hvw⟩ := hm
        have : w = eV (rawIcoTri0 t i) := Subtype.ext hvw
        exact this ▸ hw
      · intro hv
        have hm : v.1 ∈ Set.range (fun i : Fin 3 ↦ icoPos0 (rawIcoTri0 t i)) := by
          rw [← hset]; exact ⟨v, hv, rfl⟩
        obtain ⟨i, hi⟩ := hm
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Subtype.ext hi⟩
    rw [heq1, heq2]
  -- Exact equilateral edge length `ℓ = √(2 - 2 / √5)` on every cell of `T`:
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq5_gt2 : 2 < Real.sqrt 5 := by nlinarith [hsq5_pos, hsq5_sq]
  have hℓ2_pos : 0 < 2 - 2 / Real.sqrt 5 := by
    have : 2 / Real.sqrt 5 < 1 := (div_lt_one hsq5_pos).mpr hsq5_gt2
    linarith
  set ℓ : ℝ := Real.sqrt (2 - 2 / Real.sqrt 5)
  have hℓ_pos : 0 < ℓ := Real.sqrt_pos.mpr hℓ2_pos
  have hℓ_sq : ℓ ^ 2 = 2 - 2 / Real.sqrt 5 := Real.sq_sqrt hℓ2_pos.le
  -- Every pair of distinct vertices of cell `eC t` has distance `ℓ` in `Euc 3` AND in `T.simplex
  -- (eC t)`!
  have hcell_edge_len : ∀ (c : T.Cell) (i j : Fin 3), i ≠ j →
      ‖(T.simplex c).vertex i - (T.simplex c).vertex j‖ = ℓ := by
    intro c i j hij
    obtain ⟨t, rfl⟩ := eC.surjective c
    -- First compute `‖(T.cellVertex (eC t) i).1 - (T.cellVertex (eC t) j).1‖ = ℓ`:
    have hi_mem : T.cellVertex (eC t) i ∈ Finset.univ.image
        (fun r : Fin 3 ↦ eV (rawIcoTri0 t r)) := by
      rw [← hcell_verts t]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hj_mem : T.cellVertex (eC t) j ∈ Finset.univ.image
        (fun r : Fin 3 ↦ eV (rawIcoTri0 t r)) := by
      rw [← hcell_verts t]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    obtain ⟨ri, _, hri⟩ := Finset.mem_image.mp hi_mem
    obtain ⟨rj, _, hrj⟩ := Finset.mem_image.mp hj_mem
    have hrij : ri ≠ rj := fun heq ↦ hij (T.cellVertex_injective (eC t) (by rw [← hri, ← hrj, heq]))
    have hnorm3 : ‖(T.cellVertex (eC t) i).1 - (T.cellVertex (eC t) j).1‖ = ℓ := by
      rw [← hri, ← hrj, heV_val, heV_val]
      have hsq : ‖icoPos0 (rawIcoTri0 t ri) - icoPos0 (rawIcoTri0 t rj)‖ ^ 2 = ℓ ^ 2 := by
        rw [norm_sub_sq_real, hico.1, hico.1, hico.2.2.2.1 t ri rj hrij, hℓ_sq, inv_eq_one_div]
        ring
      exact (sq_eq_sq₀ (norm_nonneg _) hℓ_pos.le).mp hsq
    -- Now use `dist_pullingCellChart_eq_norm_of_model_mem_facet` (`T =
    -- canonicalPullingTriangulation`)!
    have hvi_f : modelToFacet P (by decide : 2 ≤ 3) (eC t).1.1 ((T.simplex (eC t)).vertex i) ∈
        (eC t).1.1.carrier :=
      modelToFacet_mem_facet_of_mem_carrier P (le_refl 3) (eC t)
        ((T.simplex (eC t)).vertex_mem_carrier i)
    have hvj_f : modelToFacet P (by decide : 2 ≤ 3) (eC t).1.1 ((T.simplex (eC t)).vertex j) ∈
        (eC t).1.1.carrier :=
      modelToFacet_mem_facet_of_mem_carrier P (le_refl 3) (eC t)
        ((T.simplex (eC t)).vertex_mem_carrier j)
    have hdi := pullingCellChart_val_of_model_mem_facet P (le_refl 3) (eC t) hvi_f
    have hdj := pullingCellChart_val_of_model_mem_facet P (le_refl 3) (eC t) hvj_f
    have hchi : (pullingCellChart P (le_refl 3) (eC t) ((T.simplex (eC t)).vertex i)).val =
        (T.cellVertex (eC t) i).1 := by
      have := T.toIntrinsicDeltaComplex.chart_vertex (eC t) i
      exact congrArg (fun p : BoundaryPoint P ↦ p.1) this
    have hchj : (pullingCellChart P (le_refl 3) (eC t) ((T.simplex (eC t)).vertex j)).val =
        (T.cellVertex (eC t) j).1 := by
      have := T.toIntrinsicDeltaComplex.chart_vertex (eC t) j
      exact congrArg (fun p : BoundaryPoint P ↦ p.1) this
    have hnorm_m2f : ∀ y₁ y₂ : Euc 2,
        ‖modelToFacet P (by decide : 2 ≤ 3) (eC t).1.1 y₁ -
          modelToFacet P (by decide : 2 ≤ 3) (eC t).1.1 y₂‖ = ‖y₁ - y₂‖ := fun y₁ y₂ ↦ by
      dsimp only [modelToFacet]
      rw [add_sub_add_right_eq_sub, ← Submodule.coe_sub, Submodule.norm_coe,
        ← map_sub, LinearIsometryEquiv.norm_map]
    rw [← hnorm_m2f, ← hdi.1, ← hdj.1, hchi, hchj]
    exact hnorm3
  have hReg : ∀ c : T.Cell, IsRegularSimplex (T.simplex c) := fun c ↦
    ⟨ℓ, hℓ_pos, fun i j hij ↦ hcell_edge_len c i j hij⟩
  -- Every triangle has area `(√3 / 4) * ℓ^2` and opposite angles `π / 3`:
  have hsq3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcell_ang : ∀ (c : T.Cell) (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k →
      triangleOppositeAngle (T.simplex c) i j k = Real.pi / 3 := by
    intro c i j k hij hik hjk
    set σ := T.simplex c
    have hcos : Real.cos (triangleOppositeAngle σ i j k) = 1 / 2 := by
      unfold triangleOppositeAngle
      rw [InnerProductGeometry.cos_angle]
      have hn1 : ‖σ.vertex i - σ.vertex k‖ = ℓ := hcell_edge_len c i k hik
      have hn2 : ‖σ.vertex j - σ.vertex k‖ = ℓ := hcell_edge_len c j k hjk
      have hn3 : ‖(σ.vertex i - σ.vertex k) - (σ.vertex j - σ.vertex k)‖ = ℓ := by
        rw [show (σ.vertex i - σ.vertex k) - (σ.vertex j - σ.vertex k) =
          σ.vertex i - σ.vertex j by abel]
        exact hcell_edge_len c i j hij
      have hsq := norm_sub_sq_real (σ.vertex i - σ.vertex k) (σ.vertex j - σ.vertex k)
      rw [hn1, hn2, hn3] at hsq
      have hin : ⟪σ.vertex i - σ.vertex k, σ.vertex j - σ.vertex k⟫ = ℓ ^ 2 / 2 := by linarith
      rw [hin, hn1, hn2]; field_simp [hℓ_pos.ne']
    have hIoo := triangleOppositeAngle_mem_Ioo σ hij hik hjk
    exact Real.injOn_cos ⟨hIoo.1.le, hIoo.2.le⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩
      (by rw [hcos, Real.cos_pi_div_three])
  have hcell_vol : ∀ c : T.Cell, simplexVolume (T.simplex c) = (Real.sqrt 3 / 4) * ℓ ^ 2 :=
      fun c ↦ by
    rw [triangle_simplexVolume_eq_half_sin (T.simplex c) (by decide : (0 : Fin 3) ≠ 1)
      (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2),
      hcell_edge_len c 0 2 (by decide), hcell_edge_len c 1 2 (by decide),
      hcell_ang c 0 1 2 (by decide) (by decide) (by decide), Real.sin_pi_div_three]
    ring
  have harea : (boundaryArea P).toReal = 5 * Real.sqrt 3 * ℓ ^ 2 := by
    rw [T.toIntrinsicDeltaComplex.boundaryArea_toReal_eq_sum_simplexVolume]
    simp_rw [hcell_vol, Finset.sum_const, Finset.card_univ]
    have hcardC : Fintype.card T.Cell = 20 := by
      rw [← Fintype.card_congr eC, Fintype.card_fin]
    rw [hcardC, nsmul_eq_mul]; push_cast; ring
  -- Uniform barycentric weight `T.baryWeight (eV u) = 1 / 12`:
  have hdeg5_tri : ∀ u : Fin 12,
      (Finset.univ.filter fun t : Fin 20 ↦ ∃ i : Fin 3, rawIcoTri0 t i = u).card = 5 := by decide
  have hbary_unif : ∀ u : Fin 12, T.baryWeight (eV u) = 1 / 12 := fun u ↦ by
    rw [T.toIntrinsicDeltaComplex.baryWeight_eq_sum_cells (eV u), harea]
    have hsum_c : ∑ c : T.Cell,
          ∑ _i ∈ Finset.univ.filter (fun i : Fin 3 ↦ T.cellVertex c i = eV u),
            simplexVolume (T.simplex c) =
        5 * ((Real.sqrt 3 / 4) * ℓ ^ 2) := by
      rw [← Equiv.sum_comp eC]
      have hterm : ∀ t : Fin 20,
          (∑ _i ∈ Finset.univ.filter (fun i : Fin 3 ↦ T.cellVertex (eC t) i = eV u),
            simplexVolume (T.simplex (eC t))) =
          if ∃ i : Fin 3, rawIcoTri0 t i = u then (Real.sqrt 3 / 4) * ℓ ^ 2 else 0 := fun t ↦ by
        simp_rw [hcell_vol]
        rw [Finset.sum_const, nsmul_eq_mul]
        have hmem_iff : (∃ i : Fin 3, T.cellVertex (eC t) i = eV u) ↔
            (∃ i : Fin 3, rawIcoTri0 t i = u) := by
          have h1 := congrArg (eV u ∈ ·) (hcell_verts t)
          simp only [Finset.mem_image, Finset.mem_univ, true_and,
            EmbeddingLike.apply_eq_iff_eq] at h1
          exact h1.to_iff
        by_cases hex : ∃ i : Fin 3, rawIcoTri0 t i = u
        · simp only [hex, ↓reduceIte]
          obtain ⟨i₀, hi₀⟩ := hmem_iff.mpr hex
          have hsing : Finset.univ.filter (fun i : Fin 3 ↦ T.cellVertex (eC t) i = eV u) = {i₀} :=
              by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h ↦ T.cellVertex_injective (eC t) (h.trans hi₀.symm), fun h ↦ h ▸ hi₀⟩
          rw [hsing, Finset.card_singleton]; norm_num
        · simp only [hex, ↓reduceIte]
          have hemp : Finset.univ.filter (fun i : Fin 3 ↦ T.cellVertex (eC t) i = eV u) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
              iff_false]
            intro h; exact hex (hmem_iff.mp ⟨i, h⟩)
          rw [hemp, Finset.card_empty]; norm_num
      simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, hdeg5_tri u, nsmul_eq_mul]
      norm_num
    rw [hsum_c]; field_simp [hsq3_pos.ne', hℓ_pos.ne']; ring
  -- Exact Dirichlet energy formula in terms of `g = f ∘ eV`:
  have hE_eq : ∀ f : P.Vertex → ℝ,
      T.toIntrinsicDeltaComplex.dirichletEnergyP1 f =
        (1 / (15 * ℓ ^ 2)) *
          (5 * (∑ u : Fin 12, (f (eV u)) ^ 2) - ∑ u : Fin 12, f (eV u) * icoAdjOp0 (f ∘ eV) u) := by
    intro f
    set g : Fin 12 → ℝ := f ∘ eV
    rw [T.toIntrinsicDeltaComplex.dirichletEnergyP1_eq_sum_cells f, harea, ← Equiv.sum_comp eC]
    have hcell_E : ∀ t : Fin 20,
        simplexVolume (T.simplex (eC t)) *
          ‖affineExtGrad (T.simplex (eC t)) (f ∘ T.cellVertex (eC t))‖ ^ 2 =
        (1 / (2 * Real.sqrt 3)) *
          ((g (rawIcoTri0 t 0) - g (rawIcoTri0 t 1)) ^ 2 +
           (g (rawIcoTri0 t 0) - g (rawIcoTri0 t 2)) ^ 2 +
           (g (rawIcoTri0 t 1) - g (rawIcoTri0 t 2)) ^ 2) := fun t ↦ by
      have hst :=
          (lem_triangle_fem_identities_dcg (T.simplex (eC t))
          (f ∘ T.cellVertex (eC t))).2.2.2.2.2.2.2.2.1
      rw [hst, Finset.mul_sum]
      have hpair : ∀ (i j : Fin 3), i < j →
          simplexVolume (T.simplex (eC t)) *
            (-⟪baryGrad (T.simplex (eC t)) i, baryGrad (T.simplex (eC t)) j⟫) =
          1 / (2 * Real.sqrt 3) := fun i j hij ↦ by
        have hk : ∃ k : Fin 3, i ≠ k ∧ j ≠ k :=
          (by decide : ∀ a b : Fin 3, a < b → ∃ k : Fin 3, a ≠ k ∧ b ≠ k) i j hij
        obtain ⟨k, hik, hjk⟩ := hk
        have hc := triangle_neg_area_inner_baryGrad_eq_half_cot (T.simplex (eC t)) hij.ne hik hjk
        rw [hcell_ang (eC t) i j k hij.ne hik hjk, Real.cot_eq_cos_div_sin,
          Real.cos_pi_div_three, Real.sin_pi_div_three] at hc
        have h1 : (1 / 2 : ℝ) * ((1 / 2 : ℝ) / (Real.sqrt 3 / 2)) = 1 / (2 * Real.sqrt 3) := by
          field_simp [hsq3_pos.ne']
        linarith
      have hsum_3 : ∑ i : Fin 3,
          simplexVolume (T.simplex (eC t)) *
            ∑ j ∈ Finset.univ.filter (i < ·),
              (-⟪baryGrad (T.simplex (eC t)) i, baryGrad (T.simplex (eC t)) j⟫) *
                (f (T.cellVertex (eC t) i) - f (T.cellVertex (eC t) j)) ^ 2 =
          (1 / (2 * Real.sqrt 3)) *
            ((f (T.cellVertex (eC t) 0) - f (T.cellVertex (eC t) 1)) ^ 2 +
             (f (T.cellVertex (eC t) 0) - f (T.cellVertex (eC t) 2)) ^ 2 +
             (f (T.cellVertex (eC t) 1) - f (T.cellVertex (eC t) 2)) ^ 2) := by
        rw [Fin.sum_univ_three]
        have h0 : Finset.univ.filter ((0 : Fin 3) < ·) = {1, 2} := by decide
        have h1 : Finset.univ.filter ((1 : Fin 3) < ·) = {2} := by decide
        have h2 : Finset.univ.filter ((2 : Fin 3) < ·) = ∅ := by decide
        rw [h0, h1, h2]
        simp only [Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
          Finset.sum_singleton, Finset.sum_empty, mul_add, mul_zero, add_zero, ← mul_assoc]
        rw [hpair 0 1 (by decide), hpair 0 2 (by decide), hpair 1 2 (by decide)]
      dsimp only [Function.comp_apply]
      rw [hsum_3]
      congr 1
      have hbi : ∃ σ : Equiv.Perm (Fin 3), ∀ i : Fin 3,
          T.cellVertex (eC t) i = eV (rawIcoTri0 t (σ i)) := by
        have h1 : ∀ i : Fin 3, ∃ j : Fin 3, T.cellVertex (eC t) i = eV (rawIcoTri0 t j) :=
            fun i ↦ by
          have hm : T.cellVertex (eC t) i ∈ Finset.univ.image
              (fun r : Fin 3 ↦ eV (rawIcoTri0 t r)) := by
            rw [← hcell_verts t]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm; exact ⟨j, hj.symm⟩
        let σf : Fin 3 → Fin 3 := fun i ↦ (h1 i).choose
        have hσf : ∀ i, T.cellVertex (eC t) i = eV (rawIcoTri0 t (σf i)) :=
            fun i ↦ (h1 i).choose_spec
        have hinj : Function.Injective σf := fun a b hab ↦
          T.cellVertex_injective (eC t) (by rw [hσf a, hσf b, hab])
        exact ⟨Equiv.ofBijective σf (Finite.injective_iff_bijective.mp hinj), hσf⟩
      obtain ⟨σ, hσ⟩ := hbi
      rw [hσ 0, hσ 1, hσ 2]
      exact fin3_perm_sq_diff_sum σ (fun i ↦ g (rawIcoTri0 t i))
    simp_rw [hcell_E, ← Finset.mul_sum]
    rw [icoTri0_sum_sq_diff_eq g]
    have hcoeff : (5 * Real.sqrt 3 * ℓ ^ 2)⁻¹ * (1 / (2 * Real.sqrt 3)) * 2 = 1 / (15 * ℓ ^ 2) := by
      field_simp [hsq3_pos.ne', hℓ_pos.ne']
      nlinarith [hsq3_sq]
    have hmul_assoc : (5 * Real.sqrt 3 * ℓ ^ 2)⁻¹ * ((1 / (2 * Real.sqrt 3)) *
        (2 * (5 * ∑ u : Fin 12, g u ^ 2 - ∑ u : Fin 12, g u * icoAdjOp0 g u))) =
        ((5 * Real.sqrt 3 * ℓ ^ 2)⁻¹ * (1 / (2 * Real.sqrt 3)) * 2) *
          (5 * ∑ u : Fin 12, g u ^ 2 - ∑ u : Fin 12, g u * icoAdjOp0 g u) := by ring
    rw [hmul_assoc, hcoeff]
    rfl
  -- Deduce `cotanSpectralGap T.toIntrinsicDeltaComplex = 2`:
  have hcot_eq : cotanSpectralGap T.toIntrinsicDeltaComplex = 2 := by
    apply le_antisymm
    · let g0 : Fin 12 → ℝ := fun u ↦ zphiEval (rawIcoVert0 u 0)
      let f0 : P.Vertex → ℝ := fun v ↦ g0 (eV.symm v)
      obtain ⟨hg0_sum, hg0_sq_pos, hA_g0⟩ := icoAdj0_eigenvector_x0
      change ∑ u : Fin 12, g0 u = 0 at hg0_sum
      change 0 < ∑ u : Fin 12, (g0 u) ^ 2 at hg0_sq_pos
      change ∀ u : Fin 12, icoAdjOp0 g0 u = Real.sqrt 5 * g0 u at hA_g0
      have hmean0 : T.toIntrinsicDeltaComplex.baryMean f0 = 0 := by
        unfold IntrinsicDeltaComplex.baryMean
        rw [← Equiv.sum_comp eV]
        simp_rw [f0, Equiv.symm_apply_apply, hbary_unif, ← Finset.sum_mul, hg0_sum, zero_mul]
      have hvar0 : T.toIntrinsicDeltaComplex.baryVar f0 = (1 / 12 : ℝ) * ∑ u : Fin 12,
          (g0 u) ^ 2 := by
        rw [baryVar_eq_sum_sq_of_baryMean_eq_zero T.toIntrinsicDeltaComplex hmean0,
          ← Equiv.sum_comp eV]
        simp_rw [f0, Equiv.symm_apply_apply, hbary_unif, ← Finset.sum_mul]; ring
      have hvar0_pos : 0 < T.toIntrinsicDeltaComplex.baryVar f0 := by rw [hvar0]; positivity
      have hE0 : T.toIntrinsicDeltaComplex.dirichletEnergyP1 f0 =
          (1 / 6 : ℝ) * ∑ u : Fin 12, (g0 u) ^ 2 := by
        rw [hE_eq f0]
        have hf0_e : f0 ∘ eV = g0 := funext fun u ↦ by simp [f0]
        simp_rw [hf0_e, hA_g0]
        have h1 : ∑ u : Fin 12, g0 u * (Real.sqrt 5 * g0 u) =
            Real.sqrt 5 * ∑ u : Fin 12, (g0 u) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ by ring
        have h2 : ∑ u : Fin 12, f0 (eV u) ^ 2 = ∑ u : Fin 12, (g0 u) ^ 2 := by
          refine Finset.sum_congr rfl fun u _ ↦ by simp [f0]
        have h3 : ∑ u : Fin 12, f0 (eV u) * (Real.sqrt 5 * g0 u) =
            Real.sqrt 5 * ∑ u : Fin 12, (g0 u) ^ 2 := by
          rw [← h1]; refine Finset.sum_congr rfl fun u _ ↦ by simp [f0]
        rw [h2, h3, hℓ_sq]
        have hconst := bs_ico0_energy_ratio (Real.sqrt 5) hsq5_sq hsq5_pos
        calc (1 / (15 * (2 - 2 / Real.sqrt 5))) *
              (5 * ∑ u : Fin 12, g0 u ^ 2 - Real.sqrt 5 * ∑ u : Fin 12, g0 u ^ 2)
            = ((1 / (15 * (2 - 2 / Real.sqrt 5))) * (5 - Real.sqrt 5)) *
                ∑ u : Fin 12, g0 u ^ 2 := by ring
          _ = (1 / 6 : ℝ) * ∑ u : Fin 12, g0 u ^ 2 := by rw [hconst]
      have hmem2 : (2 : ℝ) ∈ cotanRayleighSet T.toIntrinsicDeltaComplex := by
        refine ⟨f0, hvar0_pos, ?_⟩
        have hne : ∑ u : Fin 12, (g0 u) ^ 2 ≠ 0 := hg0_sq_pos.ne'
        rw [hE0, hvar0]
        field_simp [hne]
        ring
      exact csInf_le (cotanRayleighSet_bddBelow T.toIntrinsicDeltaComplex) hmem2
    · refine le_csInf (cotanRayleighSet_nonempty T.toIntrinsicDeltaComplex) ?_
      rintro q ⟨f, hf_var, rfl⟩
      set f' : P.Vertex → ℝ := fun v ↦ f v - T.toIntrinsicDeltaComplex.baryMean f
      have hmean' : T.toIntrinsicDeltaComplex.baryMean f' = 0 :=
        T.toIntrinsicDeltaComplex.baryMean_sub_baryMean f
      have hE' : T.toIntrinsicDeltaComplex.dirichletEnergyP1 f' =
          T.toIntrinsicDeltaComplex.dirichletEnergyP1 f :=
        T.toIntrinsicDeltaComplex.dirichletEnergyP1_sub_const f _
      have hV' : T.toIntrinsicDeltaComplex.baryVar f' = T.toIntrinsicDeltaComplex.baryVar f :=
        T.toIntrinsicDeltaComplex.baryVar_sub_const f _
      rw [← hV'] at hf_var ⊢
      rw [← hE']
      set g : Fin 12 → ℝ := f' ∘ eV
      have hg_sum0 : ∑ u : Fin 12, g u = 0 := by
        have hm := hmean'
        unfold IntrinsicDeltaComplex.baryMean at hm
        rw [← Equiv.sum_comp eV] at hm
        simp_rw [hbary_unif, ← Finset.sum_mul] at hm
        exact (mul_eq_zero.mp hm).resolve_right (by norm_num)
      have hV_eq : T.toIntrinsicDeltaComplex.baryVar f' = (1 / 12 : ℝ) * ∑ u : Fin 12, (g u) ^ 2 :=
          by
        rw [baryVar_eq_sum_sq_of_baryMean_eq_zero T.toIntrinsicDeltaComplex hmean',
          ← Equiv.sum_comp eV]
        simp_rw [hbary_unif, ← Finset.sum_mul]
        dsimp only [g, Function.comp_apply]
        ring
      have hE_ge : (1 / 6 : ℝ) * ∑ u : Fin 12, (g u) ^ 2 ≤
          T.toIntrinsicDeltaComplex.dirichletEnergyP1 f' := by
        rw [hE_eq f', hℓ_sq]
        have hAb := icoAdj0_spectral_bound g hg_sum0
        have hconst := bs_ico0_energy_ratio (Real.sqrt 5) hsq5_sq hsq5_pos
        have hpos_c : 0 ≤ 1 / (15 * (2 - 2 / Real.sqrt 5)) := by positivity
        calc (1 / 6 : ℝ) * ∑ u : Fin 12, g u ^ 2
            = (1 / (15 * (2 - 2 / Real.sqrt 5))) * ((5 - Real.sqrt 5) * ∑ u : Fin 12, g u ^ 2) := by
                rw [← mul_assoc, hconst]
          _ ≤ (1 / (15 * (2 - 2 / Real.sqrt 5))) *
                (5 * ∑ u : Fin 12, g u ^ 2 - ∑ u : Fin 12, g u * icoAdjOp0 g u) := by
                refine mul_le_mul_of_nonneg_left ?_ hpos_c
                linarith
      rw [le_div_iff₀ hf_var, hV_eq]
      linarith
  have hrouted := (equilateral_dim3_routedConductance_and_gap P hSimp T hReg).2
  exact ⟨hcot_eq, by rw [hrouted, hcot_eq]; norm_num⟩

end IcosahedronI0Gaps

end RoughRicciPolytopes

end
