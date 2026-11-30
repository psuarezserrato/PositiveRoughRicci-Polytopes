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
public import RoughRicciPolytopes.Doubling.TheoremC
public import RoughRicciPolytopes.Spectral.HypercubeSpectralLoss
public import RoughRicciPolytopes.BoundaryRoughCD.TheoremD
public import RoughRicciPolytopes.Midsphere3.SphericalRingLemma
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Explicit Analytical Polytope Families: $T_d$, $\beta_d$, $C_d(n)$, $\mathrm{KM}_d(\varepsilon)$

For every dimension $d \ge 3$, this module formalizes the four explicit convex polytope families of
`AlexandrovSpectralPolytopes-2026.tex` §5.1 (L2257–2309) and §5.3 (L2452–2521):

1. **Unit-Edge Regular $d$-Simplex (`regularSimplex d hd`, $T_d$)**:
   $N_V = d + 1$, $\Delta = 1$, `IsSimplicialPolytope`, exact Voronoi covering radius
   $R_{\partial T_d} = \sqrt{(d - 1)/(2d)}$, exact $D_V(T_d) = 1$, exact $\varsigma_{\partial P} =
   1$, exact intrinsic boundary diameter $D_{\partial T_d} = \max\{1, (d + 1)/\sqrt{2d(d - 1)}\}$,
   and exact spectral/Markov quantities $m_{\mathrm{bar}} = 1/(d + 1)$,
   $c_{uv} = 2(d - 1)^2/(d(d + 1))$, $M_{\mathrm{deg}}(T_d) = 2(d - 1)^2$,
   $\lambda_1 = 2(d + 1)(d - 1)^2/d$, and $\gamma(K_{\mathrm{std}}) = \gamma(K_{\mathrm{RW}}) =
   (d + 1)/d$.
2. **Regular $d$-Cross-Polytope (`crossPolytope d hd`,
   $\beta_d = \operatorname{conv}(\{\pm e_i\})$)**:
   $N_V = 2d$, $2^d$ facets, $\Delta = 2$, `IsSimplicialPolytope`, edge length $\sqrt{2}$, exact
   $R_{\partial \beta_d} = \sqrt{(d - 1)/d}$, exact $D_{\partial \beta_d} = D_V(\beta_d) =
   2\sqrt{d/(d - 1)}$, and exact $m_{\mathrm{bar}} = 1/(2d)$, $c_{uv} = (d - 1)/(4d)$,
   $M_{\mathrm{deg}}(\beta_d) = \lambda_1 = (d - 1)^2$, and $\gamma(K_{\mathrm{std}}) =
   \gamma(K_{\mathrm{RW}}) = 1$.
3. **Moment-Curve Cyclic Polytope (`cyclicPolytope d n hd hn`, $C_d(n)$ for $4 \le d$,
   $d + 1 \le n$)**:
   Vandermonde full-dimensionality, $n$ extreme vertices, and quartic polynomial separation proving
   $2$-neighborliness (`Adj u v` for all $u \neq v$, hence $\Delta(C_d(n)) = 1$).
4. **Klee–Minty Cube (`kleeMintyCube d ε hd hε0 hε1`, $\mathrm{KM}_d(\varepsilon)$ for
   $0 < \varepsilon < 1/2$)**:
   full-dimensional convex $d$-polytope with $2^d$ vertices, $2d$ facets, and $1$-skeleton graph
   isomorphism `kleeMintyGraphIso` to `unitHypercube d hd` ($\Delta = d$).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter AffineSubspace Matrix
open scoped Classical ENNReal NNReal BigOperators Topology RealInnerProductSpace

namespace RoughRicciPolytopes

theorem mem_interior_iff_exists_ball {X : Type*} [PseudoMetricSpace X]
    {s : Set X} {x : X} :
    x ∈ interior s ↔ ∃ ε > 0, Metric.ball x ε ⊆ s :=
  mem_interior_iff_mem_nhds.trans Metric.mem_nhds_iff

theorem sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hid : (∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2) =
      2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have h1 : ∀ i : ι, (∑ j ∈ s, (f i - f j) ^ 2) =
        (s.card : ℝ) * (f i) ^ 2 - (2 * ∑ j ∈ s, f j) * f i + ∑ j ∈ s, (f j) ^ 2 := fun i ↦ by
      have h2 : ∀ j : ι, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 :=
        fun _ ↦ by ring
      simp_rw [h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
      ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

/-! ### 0. Pre-Verified `T0` Algebraic & Benchmark Helper Lemmas -/

-- tier: T0
theorem klee_minty_eps_gap_pos {eps : ℝ} (heps : eps < 1 / 2) :
    0 < 1 - 2 * eps := by
  field_simp
  linarith

-- tier: T0
theorem v3_cross_cspec_d3 : (4 : ℝ) * (4 * 3 / (3 - 1)) = 24 := by
  norm_num

-- tier: T0
theorem v3_cross_cspec_d4 : (9 : ℝ) * (4 * 4 / (4 - 1)) = 48 := by
  norm_num

-- tier: T0
theorem v3_cross_gap_std_one {m : ℝ} (hm : m ≠ 0) : m / m = 1 := by
  field_simp

-- tier: T0
theorem v3_cross_lambda1_d3 : ((3 : ℝ) - 1) ^ 2 = 4 := by
  norm_num

-- tier: T0
theorem v3_cross_lambda1_d4 : ((4 : ℝ) - 1) ^ 2 = 9 := by
  norm_num

-- tier: T0
theorem v3_cross_mdeg_d3 : ((3 : ℝ) - 1) ^ 2 = 4 := by
  norm_num

-- tier: T0
theorem v3_cross_mdeg_d4 : ((4 : ℝ) - 1) ^ 2 = 9 := by
  norm_num

-- tier: T0
theorem v3_cross_v_count (d : ℕ) : 2 * d = d + d := by
  omega

-- tier: T0
theorem v3_cross_v_count_d3 : 2 * 3 = 6 := by
  norm_num

-- tier: T0
theorem v3_cross_v_count_d4 : 2 * 4 = 8 := by
  rfl

-- tier: T0
theorem v3_simplex_cspec_d3 : ((4 : ℝ) / 3) * (8 : ℝ) = 32 / 3 := by
  norm_num

-- tier: T0
theorem v3_simplex_cspec_d4 : ((5 : ℝ) / 4) * (1 : ℝ) ^ 2 = 5 / 4 := by
  norm_num

-- tier: T0
theorem v3_simplex_cspec_d5 : ((6 : ℝ) / 5) * (32 : ℝ) = 192 / 5 := by
  norm_num

-- tier: T0
theorem v3_simplex_gap_std_d5 : (6 : ℝ) / 5 = 1 + 1 / 5 := by
  field_simp
  norm_num

-- tier: T0
theorem v3_simplex_lambda1_d3 :
    ((2 : ℝ) * (3 - 1) ^ 2) * ((3 + 1) / 3) = 32 / 3 := by
  norm_num

-- tier: T0
theorem v3_simplex_lambda1_d4 :
    ((2 : ℝ) * (4 - 1) ^ 2) * ((4 + 1) / 4) = 45 / 2 := by
  norm_num

-- tier: T0
theorem v3_simplex_mdeg_d3 : (2 : ℝ) * (3 - 1) ^ 2 = 8 := by
  norm_num

-- tier: T0
theorem v3_simplex_mdeg_d3_exact : 2 * ((3 : ℝ) - 1) ^ 2 = 8 := by
  norm_num

-- tier: T0
theorem v3_simplex_mdeg_d4 : (2 : ℝ) * (4 - 1) ^ 2 = 18 := by
  norm_num

-- tier: T0
theorem v3_simplex_mdeg_d4_exact : 2 * ((4 : ℝ) - 1) ^ 2 = 18 := by
  norm_num

-- tier: T0
theorem v3_simplex_mdeg_d5 : (2 : ℝ) * (5 - 1) ^ 2 = 32 := by
  norm_num

-- tier: T0
theorem v3_simplex_v_count_d3 : 3 + 1 = 4 := by
  norm_num

-- tier: T0
theorem v3_simplex_v_count_d4 : 4 + 1 = 5 := by
  norm_num

-- tier: T0
theorem v3_simplex_v_count_d5 : 5 + 1 = 6 := by
  norm_num

/-! ### 0b. Isometric Congruence of Simplices & Equilateral Simplicial Pulling Engine -/

/-- Any two Euclidean $(d - 1)$-simplices (`2 ≤ d`) with identical pairwise vertex distances have
equal $(d - 1)$-dimensional Lebesgue volume `simplexVolume`. -/
theorem simplexVolume_eq_of_dist_eq {d : ℕ} (hd : 2 ≤ d)
    (σ₁ σ₂ : EuclideanSimplex d)
    (hdist : ∀ i j : Fin d, ‖σ₁.vertex i - σ₁.vertex j‖ = ‖σ₂.vertex i - σ₂.vertex j‖) :
    simplexVolume σ₁ = simplexVolume σ₂ := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let b₁ := σ₁.affineBasis.basisOf i₀
  let b₂ := σ₂.affineBasis.basisOf i₀
  have hb₁_apply : ∀ j : {j : Fin d // j ≠ i₀}, b₁ j = σ₁.vertex j.1 - σ₁.vertex i₀ := fun j ↦ by
    rw [AffineBasis.basisOf_apply, σ₁.affineBasis_apply, σ₁.affineBasis_apply, vsub_eq_sub]
  have hb₂_apply : ∀ j : {j : Fin d // j ≠ i₀}, b₂ j = σ₂.vertex j.1 - σ₂.vertex i₀ := fun j ↦ by
    rw [AffineBasis.basisOf_apply, σ₂.affineBasis_apply, σ₂.affineBasis_apply, vsub_eq_sub]
  have hgram : ∀ j m : {j : Fin d // j ≠ i₀}, ⟪b₁ j, b₁ m⟫ = ⟪b₂ j, b₂ m⟫ := by
    intro j m
    have hdiff₁ : b₁ j - b₁ m = σ₁.vertex j.1 - σ₁.vertex m.1 := by
      rw [hb₁_apply, hb₁_apply]; abel
    have hdiff₂ : b₂ j - b₂ m = σ₂.vertex j.1 - σ₂.vertex m.1 := by
      rw [hb₂_apply, hb₂_apply]; abel
    have hn1 : ‖b₁ j‖ ^ 2 = ‖b₂ j‖ ^ 2 := by rw [hb₁_apply, hb₂_apply, hdist]
    have hn2 : ‖b₁ m‖ ^ 2 = ‖b₂ m‖ ^ 2 := by rw [hb₁_apply, hb₂_apply, hdist]
    have hn12 : ‖b₁ j - b₁ m‖ ^ 2 = ‖b₂ j - b₂ m‖ ^ 2 := by rw [hdiff₁, hdiff₂, hdist]
    linarith [norm_sub_sq_real (b₁ j) (b₁ m), norm_sub_sq_real (b₂ j) (b₂ m)]
  let L : Euc (d - 1) ≃ₗ[ℝ] Euc (d - 1) := b₁.equiv b₂ (Equiv.refl _)
  have hL_basis : ∀ j : {j : Fin d // j ≠ i₀}, L (b₁ j) = b₂ j := fun j ↦ by
    simp [L]
  have hL_norm : ∀ v : Euc (d - 1), ‖L v‖ = ‖v‖ := by
    intro v
    suffices hsq : ⟪L v, L v⟫ = ⟪v, v⟫ by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hsq
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    conv_lhs => rw [← b₁.sum_repr v, map_sum, sum_inner]
    conv_rhs => rw [← b₁.sum_repr v, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, map_smul, real_inner_smul_left, inner_smul_right, real_inner_smul_left,
      inner_smul_right, hL_basis, hL_basis, hgram]
  let U_iso : Euc (d - 1) ≃ₗᵢ[ℝ] Euc (d - 1) :=
    { L with norm_map' := hL_norm }
  let f_aff : Euc (d - 1) →ᵃ[ℝ] Euc (d - 1) :=
    U_iso.toLinearEquiv.toLinearMap.toAffineMap -
      AffineMap.const ℝ _ (U_iso (σ₁.vertex i₀)) +
      AffineMap.const ℝ _ (σ₂.vertex i₀)
  have hf_aff : ∀ x : Euc (d - 1), f_aff x = σ₂.vertex i₀ + U_iso (x - σ₁.vertex i₀) := fun x ↦ by
    change (U_iso x - U_iso (σ₁.vertex i₀)) + σ₂.vertex i₀ =
      σ₂.vertex i₀ + U_iso (x - σ₁.vertex i₀)
    rw [← map_sub, add_comm]
  have hφ_vert : ∀ i : Fin d, f_aff (σ₁.vertex i) = σ₂.vertex i := by
    intro i
    rw [hf_aff]
    by_cases hi : i = i₀
    · subst hi; simp
    · have hsub : σ₁.vertex i - σ₁.vertex i₀ = b₁ ⟨i, hi⟩ := (hb₁_apply ⟨i, hi⟩).symm
      rw [hsub]
      change σ₂.vertex i₀ + L (b₁ ⟨i, hi⟩) = σ₂.vertex i
      rw [hL_basis ⟨i, hi⟩, hb₂_apply]
      abel
  have hφ_carrier : f_aff '' σ₁.carrier = σ₂.carrier := by
    unfold EuclideanSimplex.carrier
    rw [f_aff.image_convexHull, ← Set.range_comp]
    have hcomp : f_aff ∘ σ₁.vertex = σ₂.vertex := funext hφ_vert
    rw [hcomp]
  have hbij : Function.Bijective (f_aff : Euc (d - 1) → Euc (d - 1)) := by
    have heq_fn : (f_aff : Euc (d - 1) → Euc (d - 1)) =
        (Equiv.addLeft (σ₂.vertex i₀)) ∘ U_iso ∘ (Equiv.subRight (σ₁.vertex i₀)) :=
      funext hf_aff
    rw [heq_fn]
    exact (Equiv.addLeft _).bijective.comp (U_iso.bijective.comp (Equiv.subRight _).bijective)
  have hpre : (f_aff : Euc (d - 1) → Euc (d - 1)) ⁻¹' σ₂.carrier = σ₁.carrier := by
    rw [← hφ_carrier]
    exact Set.preimage_image_eq σ₁.carrier hbij.injective
  have hmp_tot : MeasurePreserving (f_aff : Euc (d - 1) → Euc (d - 1)) volume volume := by
    have heq_fn : (f_aff : Euc (d - 1) → Euc (d - 1)) =
        (fun z ↦ σ₂.vertex i₀ + z) ∘ U_iso ∘ (fun x ↦ x - σ₁.vertex i₀) :=
      funext hf_aff
    rw [heq_fn]
    exact (measurePreserving_add_left volume (σ₂.vertex i₀)).comp
      (U_iso.measurePreserving.comp (measurePreserving_sub_right volume (σ₁.vertex i₀)))
  unfold simplexVolume
  rw [← hpre, hmp_tot.measure_preimage σ₂.isClosed_carrier.measurableSet.nullMeasurableSet]

/-- Inverse-squared altitude sum on any regular $(d - 1)$-simplex (`2 ≤ d`) of side length `ℓ > 0`:
$\sum_{r=0}^{d-1} a_r(\sigma)^{-2} = 2(d - 1) / \ell^2$. -/
theorem regular_simplex_sum_inv_altitude_sq {d : ℕ} (hd : 2 ≤ d) (σ : EuclideanSimplex d)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hdist : ∀ i j : Fin d, i ≠ j → ‖σ.vertex i - σ.vertex j‖ = ℓ) :
    ∑ r : Fin d, (simplexAltitude σ r)⁻¹ ^ 2 = 2 * ((d : ℝ) - 1) / ℓ ^ 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  let c : Euc (d - 1) := ((d : ℝ)⁻¹) • ∑ m : Fin d, σ.vertex m
  let u : Fin d → Euc (d - 1) := fun m ↦ σ.vertex m - c
  have hsum_u : ∑ m : Fin d, u m = 0 := by
    simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, c, smul_smul, mul_inv_cancel₀ hd_pos.ne', one_smul, sub_self]
  have hu_diff : ∀ m n : Fin d, u m - u n = σ.vertex m - σ.vertex n := fun m n ↦ by
    simp only [u]; abel
  have hrow_sum : ∀ i : Fin d, ∑ m : Fin d, ‖u i - u m‖ ^ 2 = ((d : ℝ) - 1) * ℓ ^ 2 := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sub_self, norm_zero, sq, mul_zero,
      zero_add]
    have hconst : ∀ m ∈ Finset.univ.erase i, ‖u i - u m‖ ^ 2 = ℓ ^ 2 := fun m hm ↦ by
      rw [hu_diff, hdist i m (Finset.mem_erase.mp hm).1.symm]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hrow_expand : ∀ i : Fin d,
      ∑ m : Fin d, ‖u i - u m‖ ^ 2 = (d : ℝ) * ‖u i‖ ^ 2 + ∑ m : Fin d, ‖u m‖ ^ 2 := by
    intro i
    calc ∑ m : Fin d, ‖u i - u m‖ ^ 2
        = ∑ m : Fin d, ((‖u i‖ ^ 2 - 2 * ⟪u i, u m⟫) + ‖u m‖ ^ 2) :=
          Finset.sum_congr rfl fun m _ ↦ by rw [norm_sub_sq_real]
      _ = (∑ m : Fin d, (‖u i‖ ^ 2 - 2 * ⟪u i, u m⟫)) + ∑ m : Fin d, ‖u m‖ ^ 2 :=
          Finset.sum_add_distrib
      _ = (d : ℝ) * ‖u i‖ ^ 2 - 2 * ⟪u i, ∑ m : Fin d, u m⟫ + ∑ m : Fin d, ‖u m‖ ^ 2 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum]
      _ = (d : ℝ) * ‖u i‖ ^ 2 + ∑ m : Fin d, ‖u m‖ ^ 2 := by
          rw [hsum_u, inner_zero_right, mul_zero, sub_zero]
  have htot_u : ∑ m : Fin d, ‖u m‖ ^ 2 = (((d : ℝ) - 1) / 2) * ℓ ^ 2 := by
    have hsum2 : ∑ i : Fin d, ∑ m : Fin d, ‖u i - u m‖ ^ 2 =
        (d : ℝ) * (((d : ℝ) - 1) * ℓ ^ 2) := by
      simp_rw [hrow_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_r : ∑ i : Fin d, ∑ m : Fin d, ‖u i - u m‖ ^ 2 =
        2 * (d : ℝ) * ∑ m : Fin d, ‖u m‖ ^ 2 := by
      simp_rw [hrow_expand, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    nlinarith [hd_pos]
  have hu_norm_sq : ∀ i : Fin d, ‖u i‖ ^ 2 = (((d : ℝ) - 1) / (2 * (d : ℝ))) * ℓ ^ 2 := by
    intro i
    have h1 := (hrow_expand i).symm.trans (hrow_sum i)
    rw [htot_u] at h1
    field_simp [hd_pos.ne'] at h1 ⊢
    nlinarith [hd_pos]
  have hu_inner : ∀ i j : Fin d, i ≠ j → ⟪u i, u j⟫ = -(ℓ ^ 2) / (2 * (d : ℝ)) := by
    intro i j hij
    have hns := norm_sub_sq_real (u i) (u j)
    rw [hu_diff, hdist i j hij, hu_norm_sq i, hu_norm_sq j] at hns
    field_simp [hd_pos.ne'] at hns ⊢
    linarith
  have hbaryGrad_eq : ∀ i : Fin d, baryGrad σ i = (2 / ℓ ^ 2) • u i := by
    intro i
    let b_i := σ.affineBasis.basisOf i
    apply ext_inner_right ℝ
    intro z
    rw [← b_i.sum_repr z, inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_right, inner_smul_right]
    congr 1
    have hbj : b_i j = σ.vertex j.1 - σ.vertex i := by
      rw [AffineBasis.basisOf_apply, σ.affineBasis_apply, σ.affineBasis_apply, vsub_eq_sub]
    rw [hbj]
    have hlhs : ⟪baryGrad σ i, σ.vertex j.1 - σ.vertex i⟫ = -1 := by
      rw [← baryCoord_sub_eq_inner σ i (σ.vertex j.1) (σ.vertex i),
        baryCoord_vertex_ne σ j.2.symm, baryCoord_vertex_eq]
      ring
    have hrhs : ⟪(2 / ℓ ^ 2) • u i, σ.vertex j.1 - σ.vertex i⟫ = -1 := by
      rw [← hu_diff j.1 i, real_inner_smul_left, inner_sub_right,
        hu_inner i j.1 j.2.symm, real_inner_self_eq_norm_sq, hu_norm_sq i]
      field_simp [hℓ.ne', hd_pos.ne']
      ring
    rw [hlhs, hrhs]
  have heach : ∀ r : Fin d, (simplexAltitude σ r)⁻¹ ^ 2 =
      2 * ((d : ℝ) - 1) / ((d : ℝ) * ℓ ^ 2) := by
    intro r
    rw [← norm_baryGrad_eq_inv_simplexAltitude σ hd r, hbaryGrad_eq r, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, hu_norm_sq r]
    field_simp [hℓ.ne', hd_pos.ne']
  simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hd_pos.ne', hℓ.ne']

/-- Exact `baryWeight` and `routedConductance` formulas on any simplicial $d$-polytope (`3 ≤ d`)
whose facets are all regular $(d - 1)$-simplices of side length `ℓ > 0`, with constant vertex-facet
incidence `k_V` and edge-facet incidence `k_E`. -/
theorem equilateral_simplicial_pulling_weights {d : ℕ} (P : ConvexPolytope d) (hd : 3 ≤ d)
    (hSimp : IsSimplicialPolytope P) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hEdge : ∀ (F : P.Facet), ∀ u ∈ F.vertices, ∀ v ∈ F.vertices, u ≠ v → ‖u.1 - v.1‖ = ℓ)
    {k_V k_E : ℕ}
    (hIncV : ∀ u : P.Vertex, (P.facets.filter (fun F ↦ u ∈ F.vertices)).card = k_V)
    (hIncE : ∀ ⦃u v : P.Vertex⦄, P.oneSkeleton.Adj u v →
      (P.facets.filter (fun F ↦ u ∈ F.vertices ∧ v ∈ F.vertices)).card = k_E)
    (T : PullingTriangulation P) :
    (∀ u : P.Vertex, T.baryWeight u = (k_V : ℝ) / ((d : ℝ) * (P.facets.card : ℝ))) ∧
    (∀ u v : P.Vertex,
      routedConductance P T u v =
        if P.oneSkeleton.Adj u v then
          (k_E : ℝ) * (2 * ((d : ℝ) - 1)) / ((d : ℝ) * (P.facets.card : ℝ) * ℓ ^ 2)
        else 0) := by
  have hd2 : 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  -- Bijection `cellFacetEquiv : T.Cell ≃ ↥P.facets` from `simplicial_card_cell_per_facet`:
  have hcell_mem_facets : ∀ c : T.Cell, T.cellFacet c ∈ P.facets :=
    fun c ↦ Finset.mem_univ (T.cellFacet c)
  have hbij_facet : Function.Bijective (fun c : T.Cell ↦
      (⟨T.cellFacet c, hcell_mem_facets c⟩ : ↥P.facets)) := by
    refine ⟨fun c₁ c₂ h ↦ ?_, fun ⟨F, _⟩ ↦ ?_⟩
    · have hF : T.cellFacet c₁ = T.cellFacet c₂ := congrArg Subtype.val h
      have hc1 := T.simplicial_card_cell_per_facet hSimp (T.cellFacet c₁)
      obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hc1
      have hm₁ : c₁ ∈ ({c₀} : Finset T.Cell) := hc₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hm₂ : c₂ ∈ ({c₀} : Finset T.Cell) :=
        hc₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hF.symm⟩
      rw [Finset.mem_singleton.mp hm₁, Finset.mem_singleton.mp hm₂]
    · obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp (T.simplicial_card_cell_per_facet hSimp F)
      have hm : c₀ ∈ Finset.univ.filter (fun c : T.Cell ↦ T.cellFacet c = F) :=
        hc₀ ▸ Finset.mem_singleton_self c₀
      exact ⟨c₀, Subtype.ext (Finset.mem_filter.mp hm).2⟩
  let cellEquivFacet : T.Cell ≃ ↥P.facets := Equiv.ofBijective _ hbij_facet
  have hcard_cell : Fintype.card T.Cell = P.facets.card := by
    rw [Fintype.card_congr cellEquivFacet, Fintype.card_coe]
  have hF_pos : (0 : ℝ) < P.facets.card := by
    rw [← hcard_cell]
    exact Nat.cast_pos.mpr Fintype.card_pos
  -- Surjectivity of `T.cellVertex c` onto `(T.cellFacet c).vertices`:
  have hcell_verts_eq : ∀ c : T.Cell,
      Finset.univ.image (T.cellVertex c) = (T.cellFacet c).vertices := by
    intro c
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro v hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact T.cellVertex_mem_facet c i
    · rw [Finset.card_image_of_injective _ (T.cellVertex_injective c), Finset.card_univ,
        Fintype.card_fin, (hSimp (T.cellFacet c)).1]
  -- Every cell has pairwise vertex distance `ℓ`:
  have hcell_dist : ∀ (c : T.Cell) (i j : Fin d), i ≠ j →
      ‖(T.simplex c).vertex i - (T.simplex c).vertex j‖ = ℓ := by
    intro c i j hij
    rw [pullingCell_vertex_dist_eq P T c i j]
    exact hEdge (T.cellFacet c) _ (T.cellVertex_mem_facet c i) _ (T.cellVertex_mem_facet c j)
      ((T.cellVertex_injective c).ne hij)
  let c₀ : T.Cell := T.cell_nonempty.some
  set V₀ : ℝ := simplexVolume (T.simplex c₀)
  have hV₀_pos : 0 < V₀ := simplexVolume_pos (T.simplex c₀)
  have hvol_const : ∀ c : T.Cell, simplexVolume (T.simplex c) = V₀ := by
    intro c
    refine simplexVolume_eq_of_dist_eq hd2 (T.simplex c) (T.simplex c₀) fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · rw [hcell_dist c i j hij, hcell_dist c₀ i j hij]
  have harea_eq : (boundaryArea P).toReal = (P.facets.card : ℝ) * V₀ := by
    rw [T.boundaryArea_toReal_eq_sum_simplexVolume]
    simp_rw [hvol_const, Finset.sum_const, Finset.card_univ, hcard_cell, nsmul_eq_mul]
  have halt_const : ∀ c : T.Cell,
      ∑ r : Fin d, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2 = 2 * ((d : ℝ) - 1) / ℓ ^ 2 :=
    fun c ↦ regular_simplex_sum_inv_altitude_sq hd2 (T.simplex c) hℓ (hcell_dist c)
  refine ⟨fun u ↦ ?_, fun u v ↦ ?_⟩
  · -- Part 1: `baryWeight u`
    rw [T.baryWeight_eq_sum_cells u, harea_eq]
    have hterm_c : ∀ c : T.Cell,
        (∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ T.cellVertex c i = u),
          simplexVolume (T.simplex c)) =
        if u ∈ (T.cellFacet c).vertices then V₀ else 0 := by
      intro c
      simp_rw [hvol_const c]
      by_cases hu : u ∈ (T.cellFacet c).vertices
      · rw [ite_eq_left hu]
        have hu_img : u ∈ Finset.univ.image (T.cellVertex c) := (hcell_verts_eq c).symm ▸ hu
        obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hu_img
        have hsing : Finset.univ.filter (fun i : Fin d ↦ T.cellVertex c i = T.cellVertex c i₀) =
            {i₀} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h ↦ T.cellVertex_injective c h, fun h ↦ h ▸ rfl⟩
        rw [hsing, Finset.sum_singleton]
      · rw [ite_eq_right hu]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        exfalso
        exact hu ((Finset.mem_filter.mp hi).2 ▸ T.cellVertex_mem_facet c i)
    simp_rw [hterm_c]
    have hcf_eq : ∀ c : T.Cell, T.cellFacet c = (cellEquivFacet c).1 := fun _ ↦ rfl
    have hsum_V : (∑ c : T.Cell, if u ∈ (T.cellFacet c).vertices then V₀ else 0) =
        (k_V : ℝ) * V₀ := by
      simp_rw [hcf_eq]
      rw [cellEquivFacet.sum_comp (fun F : ↥P.facets ↦ if u ∈ F.1.vertices then V₀ else 0)]
      rw [Finset.sum_coe_sort P.facets (fun F ↦ if u ∈ F.vertices then V₀ else 0),
        ← Finset.sum_filter, Finset.sum_const, hIncV u, nsmul_eq_mul]
    rw [hsum_V]
    set FC : ℝ := (P.facets.card : ℝ)
    have hFC_pos : 0 < FC := hF_pos
    field_simp [hd_pos.ne', hFC_pos.ne', hV₀_pos.ne']
  · -- Part 2: `routedConductance P T u v`
    by_cases hadj : P.oneSkeleton.Adj u v
    · unfold routedConductance
      rw [ite_eq_left hadj, ite_eq_left hadj]
      have hcell_edge : ∀ c : T.Cell,
          (simplexVolume (T.simplex c) / ((d : ℝ) * (boundaryArea P).toReal)) *
            (∑ r : Fin d, (simplexAltitude (T.simplex c) r)⁻¹ ^ 2) *
            (∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
              if s(u, v) ∈ (cellPairShortestWalk P T c p.1 p.2).edges then
                ((cellPairShortestWalk P T c p.1 p.2).length : ℝ)
              else 0) =
          if u ∈ (T.cellFacet c).vertices ∧ v ∈ (T.cellFacet c).vertices then
            (2 * ((d : ℝ) - 1)) / ((d : ℝ) * (P.facets.card : ℝ) * ℓ ^ 2)
          else 0 := by
        intro c
        rw [hvol_const c, harea_eq, halt_const c]
        have hpair_eval : ∀ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
            (if s(u, v) ∈ (cellPairShortestWalk P T c p.1 p.2).edges then
              ((cellPairShortestWalk P T c p.1 p.2).length : ℝ)
            else 0) =
            if (T.cellVertex c p.1 = u ∧ T.cellVertex c p.2 = v) ∨
               (T.cellVertex c p.1 = v ∧ T.cellVertex c p.2 = u) then 1 else 0 := by
          intro p hp
          have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          have hne_p : T.cellVertex c p.1 ≠ T.cellVertex c p.2 :=
            (T.cellVertex_injective c).ne hlt.ne
          have hadj_p : P.oneSkeleton.Adj (T.cellVertex c p.1) (T.cellVertex c p.2) :=
            hSimp.adj_of_mem_facet (T.cellVertex_mem_facet c p.1)
              (T.cellVertex_mem_facet c p.2) hne_p
          obtain ⟨hlen1, hed1⟩ := liftedFacetWalk_edges_of_adj P (T.cellFacet c)
            (x := ⟨T.cellVertex c p.1, T.cellVertex_mem_facet c p.1⟩)
            (y := ⟨T.cellVertex c p.2, T.cellVertex_mem_facet c p.2⟩) hadj_p
          have hmem_walk : s(u, v) ∈ (cellPairShortestWalk P T c p.1 p.2).edges ↔
              (T.cellVertex c p.1 = u ∧ T.cellVertex c p.2 = v) ∨
              (T.cellVertex c p.1 = v ∧ T.cellVertex c p.2 = u) := by
            change s(u, v) ∈ (liftedFacetWalk P (T.cellFacet c) _ _).edges ↔ _
            rw [hed1, List.mem_singleton, Sym2.eq_iff]
            exact ⟨fun h ↦ h.imp (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩)
                (fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩),
              fun h ↦ h.imp (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩)
                (fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩)⟩
          have hlen_eq : (cellPairShortestWalk P T c p.1 p.2).length = 1 := hlen1
          by_cases hcond : (T.cellVertex c p.1 = u ∧ T.cellVertex c p.2 = v) ∨
              (T.cellVertex c p.1 = v ∧ T.cellVertex c p.2 = u)
          · rw [ite_eq_left (hmem_walk.mpr hcond), ite_eq_left hcond, hlen_eq, Nat.cast_one]
          · rw [ite_eq_right (fun hm ↦ hcond (hmem_walk.mp hm)), ite_eq_right hcond]
        rw [Finset.sum_congr rfl hpair_eval]
        by_cases hboth : u ∈ (T.cellFacet c).vertices ∧ v ∈ (T.cellFacet c).vertices
        · rw [ite_eq_left hboth]
          obtain ⟨i_u, _, hi_u⟩ := Finset.mem_image.mp ((hcell_verts_eq c).symm ▸ hboth.1)
          obtain ⟨i_v, _, hi_v⟩ := Finset.mem_image.mp ((hcell_verts_eq c).symm ▸ hboth.2)
          have hne_iv : i_u ≠ i_v := fun h ↦ hadj.ne (hi_u ▸ hi_v ▸ congrArg (T.cellVertex c) h)
          let p₀ : Fin d × Fin d := if i_u < i_v then (i_u, i_v) else (i_v, i_u)
          have hsum_one :
              (∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
                if (T.cellVertex c p.1 = u ∧ T.cellVertex c p.2 = v) ∨
                   (T.cellVertex c p.1 = v ∧ T.cellVertex c p.2 = u) then (1 : ℝ) else 0) = 1 := by
            rw [← Finset.sum_filter, Finset.sum_const]
            suffices hsing :
                ((Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2)).filter
                  (fun p ↦ (T.cellVertex c p.1 = u ∧ T.cellVertex c p.2 = v) ∨
                    (T.cellVertex c p.1 = v ∧ T.cellVertex c p.2 = u)) = {p₀} by
              rw [hsing, Finset.card_singleton, one_smul]
            ext ⟨a, b⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            rcases lt_trichotomy i_u i_v with hlt_uv | heq | hgt_uv
            · dsimp only [p₀]; rw [ite_eq_left hlt_uv, Prod.mk.injEq]
              constructor
              · rintro ⟨hab, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
                · exact ⟨T.cellVertex_injective c (ha.trans hi_u.symm),
                    T.cellVertex_injective c (hb.trans hi_v.symm)⟩
                · have ha' := T.cellVertex_injective c (ha.trans hi_v.symm)
                  have hb' := T.cellVertex_injective c (hb.trans hi_u.symm)
                  omega
              · rintro ⟨rfl, rfl⟩
                exact ⟨hlt_uv, Or.inl ⟨hi_u, hi_v⟩⟩
            · exact absurd heq hne_iv
            · dsimp only [p₀]; rw [ite_eq_right (not_lt.mpr hgt_uv.le), Prod.mk.injEq]
              constructor
              · rintro ⟨hab, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
                · have ha' := T.cellVertex_injective c (ha.trans hi_u.symm)
                  have hb' := T.cellVertex_injective c (hb.trans hi_v.symm)
                  omega
                · exact ⟨T.cellVertex_injective c (ha.trans hi_v.symm),
                    T.cellVertex_injective c (hb.trans hi_u.symm)⟩
              · rintro ⟨rfl, rfl⟩
                exact ⟨hgt_uv, Or.inr ⟨hi_v, hi_u⟩⟩
          rw [hsum_one, mul_one]
          set FC : ℝ := (P.facets.card : ℝ)
          have hFC_pos : 0 < FC := hF_pos
          field_simp [hd_pos.ne', hFC_pos.ne', hV₀_pos.ne', hℓ.ne']
        · rw [ite_eq_right hboth]
          have hsum_zero :
              (∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun p ↦ p.1 < p.2),
                if (T.cellVertex c p.1 = u ∧ T.cellVertex c p.2 = v) ∨
                   (T.cellVertex c p.1 = v ∧ T.cellVertex c p.2 = u) then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun p _ ↦ ?_
            rw [ite_eq_right]
            rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
            · exact hboth ⟨ha ▸ T.cellVertex_mem_facet c p.1, hb ▸ T.cellVertex_mem_facet c p.2⟩
            · exact hboth ⟨hb ▸ T.cellVertex_mem_facet c p.2, ha ▸ T.cellVertex_mem_facet c p.1⟩
          rw [hsum_zero, mul_zero]
      let gF : P.Facet → ℝ := fun F ↦
        if u ∈ F.vertices ∧ v ∈ F.vertices then
          (2 * ((d : ℝ) - 1)) / ((d : ℝ) * (P.facets.card : ℝ) * ℓ ^ 2)
        else 0
      have hcell_gF : ∀ c : T.Cell,
          (if u ∈ (T.cellFacet c).vertices ∧ v ∈ (T.cellFacet c).vertices then
            (2 * ((d : ℝ) - 1)) / ((d : ℝ) * (P.facets.card : ℝ) * ℓ ^ 2)
          else 0) = gF (cellEquivFacet c).1 := fun _ ↦ rfl
      simp_rw [hcell_edge, hcell_gF]
      rw [cellEquivFacet.sum_comp (fun F : ↥P.facets ↦ gF F.1),
        Finset.sum_coe_sort P.facets gF]
      dsimp only [gF]
      rw [← Finset.sum_filter, Finset.sum_const, hIncE hadj, nsmul_eq_mul]
      exact (mul_div_assoc _ _ _).symm
    · rw [routedConductance_of_not_adj P T hadj, ite_eq_right hadj]

/-! ### 1. Regular $d$-Simplex `regularSimplex d hd` ($T_d$, L2257–2265) -/

section RegularSimplex

/-- Shift scalar $s_d := \frac{1 - 1/\sqrt{d + 1}}{\sqrt{2}\,d}$ centering the unit-edge regular
$d$-simplex at the origin in `Euc d`. -/
def regSimplexShift (d : ℕ) : ℝ :=
  (1 - (Real.sqrt ((d : ℝ) + 1))⁻¹) / (Real.sqrt 2 * (d : ℝ))

/-- Explicit origin-centered unit-edge regular $d$-simplex vertices `Fin (d + 1) → Euc d`:
- for `k : Fin d`, `(1/√2) e_k - s_d 1`;
- for `Fin.last d`, `-(1/√(2(d + 1))) 1`. -/
def regSimplexVert (d : ℕ) (i : Fin (d + 1)) : Euc d :=
  if i.val < d then
    WithLp.toLp 2 fun j : Fin d ↦
      (if j.val = i.val then (Real.sqrt 2)⁻¹ else 0) - regSimplexShift d
  else
    WithLp.toLp 2 fun _ : Fin d ↦ -(Real.sqrt (2 * ((d : ℝ) + 1)))⁻¹

theorem regSimplexVert_castSucc {d : ℕ} (k : Fin d) (j : Fin d) :
    regSimplexVert d k.castSucc j =
      (if j = k then (Real.sqrt 2)⁻¹ else 0) - regSimplexShift d := by
  unfold regSimplexVert
  rw [ite_eq_left (by simp)]
  have hj : (j.val = k.val) ↔ (j = k) := ⟨Fin.ext, congrArg Fin.val⟩
  change (if j.val = k.val then (Real.sqrt 2)⁻¹ else 0) - regSimplexShift d = _
  simp only [hj]

theorem regSimplexVert_last {d : ℕ} (j : Fin d) :
    regSimplexVert d (Fin.last d) j = -(Real.sqrt (2 * ((d : ℝ) + 1)))⁻¹ := by
  unfold regSimplexVert
  simp

/-- Exact centroid identity $\sum_{i=0}^d v_i = 0$ for `regSimplexVert d` (`1 ≤ d`). -/
theorem sum_regSimplexVert_eq_zero {d : ℕ} (hd : 1 ≤ d) :
    ∑ i : Fin (d + 1), regSimplexVert d i = 0 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hs_d1 : Real.sqrt ((d : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hd1_pos).ne'
  ext j
  change (∑ i : Fin (d + 1), regSimplexVert d i) j = 0
  have hsum_eval : (∑ i : Fin (d + 1), regSimplexVert d i) j =
      ∑ i : Fin (d + 1), regSimplexVert d i j := by simp
  rw [hsum_eval, Fin.sum_univ_castSucc]
  simp_rw [regSimplexVert_castSucc]
  have hlast : regSimplexVert d (Fin.last d) j = -(Real.sqrt (2 * ((d : ℝ) + 1)))⁻¹ :=
    regSimplexVert_last j
  rw [hlast, Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold regSimplexShift
  rw [Real.sqrt_mul two_pos.le]
  field_simp [hd_pos.ne', hs2, hs_d1]
  ring

/-- Exact Gram matrix of `regSimplexVert d` (`1 ≤ d`):
$\langle v_i, v_j \rangle = \frac{d}{2(d + 1)}$ if $i = j$, and $-\frac{1}{2(d + 1)}$ if $i \neq j$.
-/
theorem inner_regSimplexVert {d : ℕ} (hd : 1 ≤ d) (i j : Fin (d + 1)) :
    ⟪regSimplexVert d i, regSimplexVert d j⟫ =
      if i = j then (d : ℝ) / (2 * ((d : ℝ) + 1)) else -1 / (2 * ((d : ℝ) + 1)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hs_d1 : Real.sqrt ((d : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hd1_pos).ne'
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have hsq_d1 : Real.sqrt ((d : ℝ) + 1) ^ 2 = (d : ℝ) + 1 := Real.sq_sqrt hd1_pos.le
  have hshift_quad :
      (d : ℝ) * (regSimplexShift d) ^ 2 - 2 * regSimplexShift d * (Real.sqrt 2)⁻¹ =
        -1 / (2 * ((d : ℝ) + 1)) := by
    unfold regSimplexShift
    set s2 := Real.sqrt 2
    set sd1 := Real.sqrt ((d : ℝ) + 1)
    have hpoly : (d : ℝ) * ((1 - sd1⁻¹) / (s2 * (d : ℝ))) ^ 2 -
        2 * ((1 - sd1⁻¹) / (s2 * (d : ℝ))) * s2⁻¹ =
        (1 - sd1 ^ 2) / (s2 ^ 2 * sd1 ^ 2 * (d : ℝ)) := by
      field_simp [hd_pos.ne', hs2, hs_d1]; ring
    rw [hpoly, hsq2, hsq_d1]
    field_simp [hd1_pos.ne']; ring
  have hcross_last : ∀ k : Fin d,
      ⟪regSimplexVert d k.castSucc, regSimplexVert d (Fin.last d)⟫ =
        -1 / (2 * ((d : ℝ) + 1)) := by
    intro k
    rw [PiLp.inner_apply]
    have hpt : ∀ m : Fin d,
        ⟪regSimplexVert d k.castSucc m, regSimplexVert d (Fin.last d) m⟫ =
          (-(Real.sqrt (2 * ((d : ℝ) + 1)))⁻¹) *
            ((if m = k then (Real.sqrt 2)⁻¹ else 0) - regSimplexShift d) := fun m ↦ by
      rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
        regSimplexVert_last, regSimplexVert_castSucc]
    simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    unfold regSimplexShift
    rw [Real.sqrt_mul two_pos.le]
    set s2 := Real.sqrt 2
    set sd1 := Real.sqrt ((d : ℝ) + 1)
    have h1 : (-(s2 * sd1)⁻¹) * (s2⁻¹ - (d : ℝ) * ((1 - sd1⁻¹) / (s2 * (d : ℝ)))) =
        -(1 / (s2 ^ 2 * sd1 ^ 2)) := by
      field_simp [hd_pos.ne', hs2, hs_d1]; ring
    rw [h1, hsq2, hsq_d1]; ring
  refine Fin.lastCases ?_ (fun k₁ ↦ ?_) i
  · refine Fin.lastCases ?_ (fun k₂ ↦ ?_) j
    · rw [ite_eq_left rfl, PiLp.inner_apply]
      have hpt : ∀ m : Fin d,
          ⟪regSimplexVert d (Fin.last d) m, regSimplexVert d (Fin.last d) m⟫ =
            ((Real.sqrt (2 * ((d : ℝ) + 1)))⁻¹) ^ 2 := fun m ↦ by
        rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
          regSimplexVert_last]
        ring
      simp_rw [hpt]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
        Real.sq_sqrt (by positivity)]
      ring
    · rw [ite_eq_right (Fin.castSucc_ne_last k₂).symm, real_inner_comm]
      exact hcross_last k₂
  · refine Fin.lastCases ?_ (fun k₂ ↦ ?_) j
    · rw [ite_eq_right (Fin.castSucc_ne_last k₁)]
      exact hcross_last k₁
    · have heq_iff : (k₁.castSucc = k₂.castSucc) ↔ (k₁ = k₂) :=
        ⟨Fin.castSucc_inj.mp, congrArg Fin.castSucc⟩
      simp only [heq_iff]
      rw [PiLp.inner_apply]
      set inv_s2 := (Real.sqrt 2)⁻¹
      have hexp : ∀ m : Fin d,
          ⟪regSimplexVert d k₁.castSucc m, regSimplexVert d k₂.castSucc m⟫ =
          (if m = k₂ then (if m = k₁ then inv_s2 ^ 2 else 0) else 0) -
            regSimplexShift d * (if m = k₂ then inv_s2 else 0) -
            regSimplexShift d * (if m = k₁ then inv_s2 else 0) +
            (regSimplexShift d) ^ 2 := by
        intro m
        rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
          regSimplexVert_castSucc, regSimplexVert_castSucc]
        change ((if m = k₂ then inv_s2 else 0) - regSimplexShift d) *
          ((if m = k₁ then inv_s2 else 0) - regSimplexShift d) = _
        split_ifs <;> ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hinv2 : inv_s2 ^ 2 = 1 / 2 := by
        dsimp only [inv_s2]; rw [inv_pow, hsq2]; ring
      by_cases hk : k₁ = k₂
      · subst hk
        simp only [↓reduceIte, hinv2]
        linarith [hshift_quad, show (1 / 2 : ℝ) + (-1 / (2 * ((d : ℝ) + 1))) =
          (d : ℝ) / (2 * ((d : ℝ) + 1)) by field_simp [hd1_pos.ne']; ring]
      · have hk' : k₂ ≠ k₁ := Ne.symm hk
        simp only [hk, hk', ↓reduceIte]
        linarith [hshift_quad]

/-- Unit Euclidean edge lengths $\|v_i - v_j\|_2 = 1$ for all $i \neq j$ (`1 ≤ d`). -/
theorem norm_regSimplexVert_sub {d : ℕ} (hd : 1 ≤ d) {i j : Fin (d + 1)} (hne : i ≠ j) :
    ‖regSimplexVert d i - regSimplexVert d j‖ = 1 := by
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hsq : ‖regSimplexVert d i - regSimplexVert d j‖ ^ 2 = 1 := by
    rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_regSimplexVert hd i i, inner_regSimplexVert hd j j, inner_regSimplexVert hd i j,
      ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hne]
    field_simp [hd1_pos.ne']
    ring
  nlinarith [norm_nonneg (regSimplexVert d i - regSimplexVert d j)]

/-- Ambient affine barycentric coordinate functional
$\lambda_i(x) := \frac{1}{d + 1} + 2\langle v_i, x \rangle$ on `Euc d`. -/
def regBary (d : ℕ) (i : Fin (d + 1)) (x : Euc d) : ℝ :=
  1 / ((d : ℝ) + 1) + 2 * ⟪regSimplexVert d i, x⟫

-- tier: T1
theorem sum_regBary_eq_one {d : ℕ} (hd : 1 ≤ d) (x : Euc d) :
    ∑ i : Fin (d + 1), regBary d i x = 1 := by
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  unfold regBary
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, ← sum_inner, sum_regSimplexVert_eq_zero hd, inner_zero_left]
  push_cast
  field_simp [hd1_pos.ne']; ring

-- tier: T1
theorem regBary_vert {d : ℕ} (hd : 1 ≤ d) (i j : Fin (d + 1)) :
    regBary d i (regSimplexVert d j) = if i = j then 1 else 0 := by
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  unfold regBary
  rw [inner_regSimplexVert hd i j]
  by_cases hij : i = j
  · rw [ite_eq_left hij, ite_eq_left hij]; field_simp [hd1_pos.ne']; ring
  · rw [ite_eq_right hij, ite_eq_right hij]; field_simp [hd1_pos.ne']; ring

theorem regSimplexVert_ortho_trivial {d : ℕ} (hd : 1 ≤ d) {z : Euc d}
    (hz : ∀ i : Fin (d + 1), ⟪regSimplexVert d i, z⟫ = 0) : z = 0 := by
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hs_prod_pos : 0 < Real.sqrt (2 * ((d : ℝ) + 1)) := Real.sqrt_pos.mpr (by positivity)
  have hlast := hz (Fin.last d)
  rw [PiLp.inner_apply] at hlast
  simp_rw [RCLike.inner_apply, RCLike.conj_to_real, regSimplexVert_last, ← Finset.sum_mul] at hlast
  have hsum_z : ∑ m : Fin d, z m = 0 := by
    rcases mul_eq_zero.mp hlast with hsum | hneg
    · exact hsum
    · exfalso; exact (neg_ne_zero.mpr (inv_ne_zero hs_prod_pos.ne')) hneg
  ext k
  rw [PiLp.zero_apply]
  have hk := hz k.castSucc
  rw [PiLp.inner_apply] at hk
  simp_rw [RCLike.inner_apply, RCLike.conj_to_real, regSimplexVert_castSucc, mul_sub] at hk
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_z, zero_mul, sub_zero] at hk
  have hite : (∑ m : Fin d, z m * if m = k then (Real.sqrt 2)⁻¹ else 0) =
      z k * (Real.sqrt 2)⁻¹ := by
    simp_rw [mul_ite, mul_zero, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  rw [hite] at hk
  exact (mul_eq_zero.mp hk).resolve_right (inv_ne_zero hs2_pos.ne')

/-- Reconstruction identity $\sum_{i=0}^d \lambda_i(x)\,v_i = x$ for every $x \in \mathbb{R}^d$. -/
theorem sum_regBary_smul_eq {d : ℕ} (hd : 1 ≤ d) (x : Euc d) :
    ∑ i : Fin (d + 1), regBary d i x • regSimplexVert d i = x := by
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  suffices h0 : (∑ i : Fin (d + 1), regBary d i x • regSimplexVert d i) - x = 0 by
    exact sub_eq_zero.mp h0
  refine regSimplexVert_ortho_trivial hd fun m ↦ ?_
  rw [inner_sub_right, inner_sum]
  have hsum_m : (∑ i : Fin (d + 1), ⟪regSimplexVert d m, regBary d i x • regSimplexVert d i⟫) =
      ⟪regSimplexVert d m, x⟫ := by
    simp_rw [inner_smul_right, inner_regSimplexVert hd m, regBary]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), ite_eq_left rfl]
    have hrest : (∑ i ∈ Finset.univ.erase m,
        (1 / ((d : ℝ) + 1) + 2 * ⟪regSimplexVert d i, x⟫) *
          (if m = i then (d : ℝ) / (2 * ((d : ℝ) + 1)) else -1 / (2 * ((d : ℝ) + 1)))) =
        (-1 / (2 * ((d : ℝ) + 1))) *
          ((d : ℝ) / ((d : ℝ) + 1) - 2 * ⟪regSimplexVert d m, x⟫) := by
      have hcongr : ∀ i ∈ Finset.univ.erase m,
          (1 / ((d : ℝ) + 1) + 2 * ⟪regSimplexVert d i, x⟫) *
            (if m = i then (d : ℝ) / (2 * ((d : ℝ) + 1)) else -1 / (2 * ((d : ℝ) + 1))) =
          (-1 / (2 * ((d : ℝ) + 1))) * (1 / ((d : ℝ) + 1) + 2 * ⟪regSimplexVert d i, x⟫) := by
        intro i hi
        rw [ite_eq_right (Finset.mem_erase.mp hi).1.symm, mul_comm]
      rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ,
        Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, ← Finset.mul_sum]
      have hsum_er : (∑ i ∈ Finset.univ.erase m, ⟪regSimplexVert d i, x⟫) =
          -⟪regSimplexVert d m, x⟫ := by
        have htot : ∑ i : Fin (d + 1), ⟪regSimplexVert d i, x⟫ = 0 := by
          rw [← sum_inner, sum_regSimplexVert_eq_zero hd, inner_zero_left]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)] at htot
        linarith
      rw [hsum_er]
      field_simp [hd1_pos.ne']
      ring
    rw [hrest]
    field_simp [hd1_pos.ne']
    ring
  rw [hsum_m, sub_self]

theorem regBary_combination {d : ℕ} (hd : 1 ≤ d) {w : Fin (d + 1) → ℝ}
    (hw1 : ∑ j : Fin (d + 1), w j = 1) (i : Fin (d + 1)) :
    regBary d i (∑ j : Fin (d + 1), w j • regSimplexVert d j) = w i := by
  have hlin : regBary d i (∑ j : Fin (d + 1), w j • regSimplexVert d j) =
      ∑ j : Fin (d + 1), w j * regBary d i (regSimplexVert d j) := by
    unfold regBary
    rw [inner_sum, Finset.mul_sum]
    simp_rw [inner_smul_right, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlin]
  simp_rw [regBary_vert hd i, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    ite_eq_left (Finset.mem_univ _)]

theorem affineIndependent_regSimplexVert {d : ℕ} (hd : 1 ≤ d) :
    AffineIndependent ℝ (regSimplexVert d) := by
  rw [affineIndependent_iff]
  intro s w hw0 hcomb i hi
  have hsum_all : ∑ j ∈ s, w j • regSimplexVert d j = 0 := hcomb
  -- Add `regSimplexVert d 0` with weight `1` to evaluate `regBary`:
  let w' : Fin (d + 1) → ℝ := fun j ↦ (if j = 0 then 1 else 0) + (if j ∈ s then w j else 0)
  have hw'1 : ∑ j : Fin (d + 1), w' j = 1 := by
    simp only [w', Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
      ← Finset.sum_filter, Finset.filter_univ_mem, hw0, add_zero]
  have hcomb' : ∑ j : Fin (d + 1), w' j • regSimplexVert d j = regSimplexVert d 0 := by
    simp only [w', add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), ← Finset.sum_filter,
      Finset.filter_univ_mem, hsum_all, add_zero]
  have hval := regBary_combination hd hw'1 i
  rw [hcomb', regBary_vert hd i 0] at hval
  dsimp only [w'] at hval
  rw [ite_eq_left hi] at hval
  by_cases hi0 : i = 0
  · subst hi0; simp at hval; linarith
  · simp [hi0] at hval; linarith

theorem mem_convexHull_regSimplexVert_iff {d : ℕ} (hd : 1 ≤ d) (x : Euc d) :
    x ∈ convexHull ℝ (Set.range (regSimplexVert d)) ↔
      ∀ i : Fin (d + 1), 0 ≤ regBary d i x := by
  constructor
  · intro hx i
    rw [convexHull_eq] at hx
    obtain ⟨ι, t, w, p, hw₀, hw₁, hp, hx_cm⟩ := hx
    have hsum : ∑ m ∈ t, w m • p m = x := by
      rwa [Finset.centerMass_eq_of_sum_1 _ _ hw₁] at hx_cm
    rw [← hsum]
    unfold regBary
    have h1 : 1 / ((d : ℝ) + 1) + 2 * ⟪regSimplexVert d i, ∑ m ∈ t, w m • p m⟫ =
        ∑ m ∈ t, w m * regBary d i (p m) := by
      unfold regBary
      rw [inner_sum, Finset.mul_sum]
      simp_rw [inner_smul_right, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw₁, one_mul]
      congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1]
    refine Finset.sum_nonneg fun m hm ↦ mul_nonneg (hw₀ m hm) ?_
    obtain ⟨j, hj_eq⟩ := hp m hm; rw [← hj_eq]
    rw [regBary_vert hd i j]
    split_ifs <;> norm_num
  · intro hnn
    rw [← sum_regBary_smul_eq hd x]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hnn i) (sum_regBary_eq_one hd x)
      fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩

theorem zero_mem_interior_regSimplexHull {d : ℕ} (hd1 : 1 ≤ d) :
    (0 : Euc d) ∈ interior (convexHull ℝ (Set.range (regSimplexVert d))) := by
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hinv_pos : (0 : ℝ) < 1 / ((d : ℝ) + 1) := one_div_pos.mpr hd1_pos
  refine mem_interior_iff_exists_ball.mpr
    ⟨(1 / 4 : ℝ) * (1 / ((d : ℝ) + 1)), by positivity, fun x hx ↦ ?_⟩
  rw [mem_convexHull_regSimplexVert_iff hd1]
  intro i
  unfold regBary
  have hnorm_vi : ‖regSimplexVert d i‖ ≤ 1 := by
    have hsq : ‖regSimplexVert d i‖ ^ 2 ≤ 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_regSimplexVert hd1 i i, ite_eq_left rfl,
        div_le_one (by positivity)]
      linarith
    nlinarith [norm_nonneg (regSimplexVert d i)]
  have hx_lt : ‖x‖ < (1 / 4 : ℝ) * (1 / ((d : ℝ) + 1)) := by simpa [Metric.mem_ball] using hx
  have hin : |⟪regSimplexVert d i, x⟫| ≤ (1 / 4 : ℝ) * (1 / ((d : ℝ) + 1)) :=
    (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul hnorm_vi hx_lt.le (norm_nonneg x) zero_le_one).trans_eq (one_mul _))
  linarith [(abs_le.mp hin).1, hinv_pos]

/-- **Regular Unit-Edge $d$-Simplex (`regularSimplex d hd`, $T_d \subset \mathbb{R}^d$)** for
`3 ≤ d` (`AlexandrovSpectralPolytopes-2026.tex` L2257–2265). -/
def regularSimplex (d : ℕ) (hd : 3 ≤ d) : ConvexPolytope d where
  carrier := convexHull ℝ (Set.range (regSimplexVert d))
  pts := Finset.univ.image (regSimplexVert d)
  carrier_eq_convexHull := by simp
  interior_nonempty := ⟨0, zero_mem_interior_regSimplexHull (by omega)⟩

/-- Every non-empty proper vertex subset `S ⊂ Fin (d + 1)` exposes
`convexHull ℝ (regSimplexVert '' S)`
as an exposed face of `regularSimplex d hd`. -/
theorem isExposed_regularSimplex_subface {d : ℕ} (hd : 3 ≤ d) (S : Finset (Fin (d + 1)))
    (hS_ne : S.Nonempty) :
    IsExposed ℝ (regularSimplex d hd).carrier
      (convexHull ℝ ((regSimplexVert d) '' (S : Set (Fin (d + 1))))) := by
  have hd1 : 1 ≤ d := by omega
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  let u_sep : Euc d := ∑ i ∈ Finset.univ \ S, (-2 : ℝ) • regSimplexVert d i
  let ℓ : Euc d →L[ℝ] ℝ := innerSL ℝ u_sep
  refine fun _ ↦ ⟨ℓ, ?_⟩
  have hℓ_eq : ∀ z : Euc d,
      ℓ z = (((Finset.univ \ S).card : ℝ) / ((d : ℝ) + 1)) -
        ∑ i ∈ Finset.univ \ S, regBary d i z := by
    intro z
    change ⟪u_sep, z⟫ = _
    dsimp only [u_sep]
    rw [sum_inner]
    have hterm : ∀ i : Fin (d + 1),
        ⟪(-2 : ℝ) • regSimplexVert d i, z⟫ = 1 / ((d : ℝ) + 1) - regBary d i z := fun i ↦ by
      unfold regBary; rw [real_inner_smul_left]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  obtain ⟨i₀, hi₀⟩ := hS_ne
  have hi₀_mem : regSimplexVert d i₀ ∈ (regularSimplex d hd).carrier :=
    subset_convexHull ℝ _ ⟨i₀, rfl⟩
  have hℓ_i₀ : ℓ (regSimplexVert d i₀) = ((Finset.univ \ S).card : ℝ) / ((d : ℝ) + 1) := by
    rw [hℓ_eq]
    have h0 : ∑ i ∈ Finset.univ \ S, regBary d i (regSimplexVert d i₀) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [regBary_vert hd1 i i₀,
          ite_eq_right (fun (h : i = i₀) ↦ (Finset.mem_sdiff.mp hi).2 (h.symm ▸ hi₀))]
    linarith
  ext x
  constructor
  · intro hx
    have hx_P : x ∈ (regularSimplex d hd).carrier :=
      convexHull_mono (Set.image_subset_range _ _) hx
    have hzero_out : ∀ i ∈ Finset.univ \ S, regBary d i x = 0 := by
      intro i hi
      rw [convexHull_eq] at hx
      obtain ⟨ι, t, w, p, _, hw₁, hp, hx_cm⟩ := hx
      have hsum : ∑ m ∈ t, w m • p m = x := by
        rwa [Finset.centerMass_eq_of_sum_1 _ _ hw₁] at hx_cm
      rw [← hsum]
      have h1 : regBary d i (∑ m ∈ t, w m • p m) = ∑ m ∈ t, w m * regBary d i (p m) := by
        unfold regBary
        rw [inner_sum, Finset.mul_sum]
        simp_rw [inner_smul_right, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw₁, one_mul]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      obtain ⟨j, hjS, hj_eq⟩ := hp m hm; rw [← hj_eq]
      rw [regBary_vert hd1 i j,
        ite_eq_right (fun (h : i = j) ↦
          (Finset.mem_sdiff.mp hi).2 (h.symm ▸ Finset.mem_coe.mp hjS)), mul_zero]
    have hℓ_x : ℓ x = ((Finset.univ \ S).card : ℝ) / ((d : ℝ) + 1) := by
      rw [hℓ_eq, Finset.sum_eq_zero hzero_out, sub_zero]
    refine ⟨hx_P, fun y hy ↦ ?_⟩
    have hy_nn := (mem_convexHull_regSimplexVert_iff hd1 y).mp hy
    rw [hℓ_x, hℓ_eq]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ \ S) ↦ hy_nn i]
  · rintro ⟨hx_P, hmax⟩
    have hx_nn := (mem_convexHull_regSimplexVert_iff hd1 x).mp hx_P
    have hle := hmax (regSimplexVert d i₀) hi₀_mem
    rw [hℓ_i₀, hℓ_eq] at hle
    have hsum0 : ∑ i ∈ Finset.univ \ S, regBary d i x = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun i _ ↦ hx_nn i)
    have hall0 : ∀ i ∈ Finset.univ \ S, regBary d i x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hx_nn i).mp hsum0
    have hsum_S : ∑ i ∈ S, regBary d i x = 1 := by
      have htot := sum_regBary_eq_one hd1 x
      rw [← Finset.sum_subset (Finset.subset_univ S)] at htot
      · exact htot
      · intro i _ hiS; exact hall0 i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩)
    have hrec_S : ∑ i ∈ S, regBary d i x • regSimplexVert d i = x := by
      conv_rhs => rw [← sum_regBary_smul_eq hd1 x]
      refine Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦ ?_
      rw [hall0 i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩), zero_smul]
    rw [← hrec_S]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hx_nn i) hsum_S
      fun i hiS ↦ subset_convexHull ℝ _ ⟨i, Finset.mem_coe.mpr hiS, rfl⟩

/-- Canonical bijection `Fin (d + 1) ≃ (regularSimplex d hd).Vertex`. -/
def regSimplexVertexEquiv (d : ℕ) (hd : 3 ≤ d) :
    Fin (d + 1) ≃ (regularSimplex d hd).Vertex := by
  have hd1 : 1 ≤ d := by omega
  have hmem : ∀ i : Fin (d + 1), regSimplexVert d i ∈ (regularSimplex d hd).vertices := by
    intro i
    have hexp := isExposed_regularSimplex_subface hd {i} (Finset.singleton_nonempty i)
    simp only [Finset.coe_singleton, Set.image_singleton, convexHull_singleton] at hexp
    exact hexp.isExtreme.mem_extremePoints
  refine Equiv.ofBijective (fun i ↦ ⟨regSimplexVert d i, hmem i⟩) ⟨fun i j h ↦ ?_, fun v ↦ ?_⟩
  · exact (affineIndependent_regSimplexVert hd1).injective (congrArg Subtype.val h)
  · have hv_sub : v.1 ∈ Set.range (regSimplexVert d) :=
      extremePoints_convexHull_subset v.2
    obtain ⟨i, hi⟩ := hv_sub
    exact ⟨i, Subtype.ext hi⟩

@[simp]
theorem coe_regSimplexVertexEquiv {d : ℕ} (hd : 3 ≤ d) (i : Fin (d + 1)) :
    (regSimplexVertexEquiv d hd i).1 = regSimplexVert d i := rfl

theorem regularSimplex_card_vertex (d : ℕ) (hd : 3 ≤ d) :
    Fintype.card (regularSimplex d hd).Vertex = d + 1 := by
  rw [← Fintype.card_congr (regSimplexVertexEquiv d hd), Fintype.card_fin]

/-- Complete $1$-skeleton adjacency on `regularSimplex d hd`: `Adj u v ↔ u ≠ v`. -/
theorem regularSimplex_adj_iff {d : ℕ} (hd : 3 ≤ d)
    (u v : (regularSimplex d hd).Vertex) :
    (regularSimplex d hd).oneSkeleton.Adj u v ↔ u ≠ v := by
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
  let i := (regSimplexVertexEquiv d hd).symm u
  let j := (regSimplexVertexEquiv d hd).symm v
  have hu : u.1 = regSimplexVert d i :=
    congrArg Subtype.val ((regSimplexVertexEquiv d hd).apply_symm_apply u).symm
  have hv : v.1 = regSimplexVert d j :=
    congrArg Subtype.val ((regSimplexVertexEquiv d hd).apply_symm_apply v).symm
  have hexp := isExposed_regularSimplex_subface hd {i, j} ⟨i, Finset.mem_insert_self i {j}⟩
  have himg : (regSimplexVert d) '' (({i, j} : Finset (Fin (d + 1))) : Set (Fin (d + 1))) =
      {u.1, v.1} := by
    simp [hu, hv]
  rwa [himg, convexHull_pair] at hexp

theorem regularSimplex_combDiam (d : ℕ) (hd : 3 ≤ d) :
    (regularSimplex d hd).combDiam = 1 := by
  set P := regularSimplex d hd
  have hediam : P.oneSkeleton.ediam ≠ ⊤ :=
    SimpleGraph.connected_iff_ediam_ne_top.mp P.oneSkeleton_connected
  unfold ConvexPolytope.combDiam
  refine le_antisymm ?_ ?_
  · obtain ⟨u, v, huv_diam⟩ := P.oneSkeleton.exists_dist_eq_diam
    rw [← huv_diam]
    by_cases huv : u = v
    · subst huv; simp
    · exact (P.oneSkeleton.dist_eq_one_iff_adj.mpr
        ((regularSimplex_adj_iff hd u v).mpr huv)).le
  · let u := regSimplexVertexEquiv d hd ⟨0, by omega⟩
    let v := regSimplexVertexEquiv d hd ⟨1, by omega⟩
    have huv : u ≠ v := (regSimplexVertexEquiv d hd).injective.ne (Fin.ne_of_val_ne Nat.zero_ne_one)
    have hd1 : P.oneSkeleton.dist u v = 1 :=
      P.oneSkeleton.dist_eq_one_iff_adj.mpr ((regularSimplex_adj_iff hd u v).mpr huv)
    rw [← hd1]
    exact SimpleGraph.dist_le_diam hediam

theorem regularSimplex_edgeLengths (d : ℕ) (hd : 3 ≤ d) :
    minEdgeLength (regularSimplex d hd) = 1 ∧ maxEdgeLength (regularSimplex d hd) = 1 := by
  have hd1 : 1 ≤ d := by omega
  have hall : ∀ ⦃u v : (regularSimplex d hd).Vertex⦄,
      (regularSimplex d hd).oneSkeleton.Adj u v → ‖u.1 - v.1‖ = 1 := by
    intro u v hadj
    let i := (regSimplexVertexEquiv d hd).symm u
    let j := (regSimplexVertexEquiv d hd).symm v
    have hij : i ≠ j := fun h ↦ hadj.1 ((regSimplexVertexEquiv d hd).symm.injective h)
    have hu : u.1 = regSimplexVert d i :=
      congrArg Subtype.val ((regSimplexVertexEquiv d hd).apply_symm_apply u).symm
    have hv : v.1 = regSimplexVert d j :=
      congrArg Subtype.val ((regSimplexVertexEquiv d hd).apply_symm_apply v).symm
    rw [hu, hv]
    exact norm_regSimplexVert_sub hd1 hij
  obtain ⟨⟨u₀, v₀⟩, hp₀⟩ := polytopeDirectedEdges_nonempty (regularSimplex d hd) hd1
  have hadj₀ := (mem_polytopeDirectedEdges_iff _ _).mp hp₀
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact (minEdgeLength_le_edge _ hadj₀).trans_eq (hall hadj₀)
  · have hne := polytopeDirectedEdges_nonempty (regularSimplex d hd) hd1
    rw [minEdgeLength, dite_eq_left hne]
    exact Finset.le_inf' _ _ fun p hp ↦ (hall ((mem_polytopeDirectedEdges_iff _ p).mp hp)).ge
  · have hne := polytopeDirectedEdges_nonempty (regularSimplex d hd) hd1
    rw [maxEdgeLength, dite_eq_left hne]
    exact Finset.sup'_le _ _ fun p hp ↦ (hall ((mem_polytopeDirectedEdges_iff _ p).mp hp)).le
  · exact (hall hadj₀).symm.trans_le (edge_le_maxEdgeLength _ hadj₀)

/-- Explicit $i$-th facet $F_i = \operatorname{conv}\{v_j : j \neq i\}$ of `regularSimplex d hd`. -/
def regSimplexFacet (d : ℕ) (hd : 3 ≤ d) (i : Fin (d + 1)) : (regularSimplex d hd).Facet := by
  have hd1 : 1 ≤ d := by omega
  let S : Finset (Fin (d + 1)) := Finset.univ.erase i
  let j₀ : Fin (d + 1) := if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hj₀ : j₀ ∈ S := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ j₀⟩
    dsimp only [j₀]
    by_cases hi0 : i = ⟨0, by omega⟩
    · rw [ite_eq_left hi0, hi0]; exact Fin.ne_of_val_ne Nat.one_ne_zero
    · rw [ite_eq_right hi0]; exact Ne.symm hi0
  let C_set : Set (Euc d) := convexHull ℝ ((regSimplexVert d) '' (S : Set (Fin (d + 1))))
  refine
    { carrier := C_set
      nonempty := ⟨regSimplexVert d j₀, subset_convexHull ℝ _ ⟨j₀, Finset.mem_coe.mpr hj₀, rfl⟩⟩
      isExposed := isExposed_regularSimplex_subface hd S ⟨j₀, hj₀⟩
      finrank_add_one := ?_ }
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  let f_sub : ↥S → Euc d := fun m ↦ regSimplexVert d m.1
  have himg_eq : (regSimplexVert d) '' (S : Set (Fin (d + 1))) = Set.range f_sub := by
    ext z; simp [f_sub]
  rw [himg_eq]
  have haff_sub : AffineIndependent ℝ f_sub :=
    (affineIndependent_regSimplexVert hd1).comp_embedding (Function.Embedding.subtype _)
  let m₀ : ↥S := ⟨j₀, hj₀⟩
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ f_sub m₀).mp haff_sub
  have hdir : vectorSpan ℝ (Set.range f_sub) =
      Submodule.span ℝ (Set.range fun m : {m : ↥S // m ≠ m₀} ↦ f_sub m.1 -ᵥ f_sub m₀) := by
    rw [vectorSpan_range_eq_span_range_vsub_right_ne ℝ f_sub m₀]
  rw [hdir, finrank_span_eq_card hli]
  have hcard_S : Fintype.card ↥S = d := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, Nat.add_sub_cancel]
  rw [Fintype.card_subtype, Finset.filter_ne',
    Finset.card_erase_of_mem (Finset.mem_univ m₀), Finset.card_univ, hcard_S]
  omega

theorem mem_regSimplexFacet_iff {d : ℕ} (hd : 3 ≤ d) (i : Fin (d + 1)) (x : Euc d) :
    x ∈ (regSimplexFacet d hd i).carrier ↔
      x ∈ (regularSimplex d hd).carrier ∧ regBary d i x = 0 := by
  have hd1 : 1 ≤ d := by omega
  let S : Finset (Fin (d + 1)) := Finset.univ.erase i
  unfold regSimplexFacet
  dsimp only
  constructor
  · intro hx
    refine ⟨convexHull_mono (Set.image_subset_range _ _) hx, ?_⟩
    rw [convexHull_eq] at hx
    obtain ⟨ι, t, w, p, _, hw₁, hp, hx_cm⟩ := hx
    have hsum : ∑ m ∈ t, w m • p m = x := by
      rwa [Finset.centerMass_eq_of_sum_1 _ _ hw₁] at hx_cm
    rw [← hsum]
    have h1 : regBary d i (∑ m ∈ t, w m • p m) = ∑ m ∈ t, w m * regBary d i (p m) := by
      unfold regBary
      rw [inner_sum, Finset.mul_sum]
      simp_rw [inner_smul_right, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw₁, one_mul]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    obtain ⟨j, hjS, hj_eq⟩ := hp m hm; rw [← hj_eq]
    rw [regBary_vert hd1 i j,
      ite_eq_right (Finset.mem_erase.mp (Finset.mem_coe.mp hjS)).1.symm, mul_zero]
  · rintro ⟨hxP, hi0⟩
    have hx_nn := (mem_convexHull_regSimplexVert_iff hd1 x).mp hxP
    have hsum_S : ∑ j ∈ S, regBary d j x = 1 := by
      have htot := sum_regBary_eq_one hd1 x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi0, zero_add] at htot
      exact htot
    have hrec_S : ∑ j ∈ S, regBary d j x • regSimplexVert d j = x := by
      conv_rhs => rw [← sum_regBary_smul_eq hd1 x]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi0, zero_smul, zero_add]
    rw [← hrec_S]
    exact (convex_convexHull ℝ _).sum_mem (fun j _ ↦ hx_nn j) hsum_S
      fun j hjS ↦ subset_convexHull ℝ _ ⟨j, Finset.mem_coe.mpr hjS, rfl⟩

/-- Canonical bijection `Fin (d + 1) ≃ (regularSimplex d hd).Facet`. -/
def regSimplexFacetEquiv (d : ℕ) (hd : 3 ≤ d) :
    Fin (d + 1) ≃ (regularSimplex d hd).Facet := by
  have hd1 : 1 ≤ d := by omega
  refine Equiv.ofBijective (regSimplexFacet d hd) ⟨fun i₁ i₂ h ↦ ?_, fun F ↦ ?_⟩
  · by_contra hne
    have hmem : regSimplexVert d i₂ ∈ (regSimplexFacet d hd i₁).carrier := by
      rw [mem_regSimplexFacet_iff]
      exact ⟨subset_convexHull ℝ _ ⟨i₂, rfl⟩,
        by rw [regBary_vert hd1 i₁ i₂, ite_eq_right hne]⟩
    rw [h, mem_regSimplexFacet_iff, regBary_vert hd1 i₂ i₂, ite_eq_left rfl] at hmem
    exact one_ne_zero hmem.2
  · -- `F.vertices` is a proper subset of `Vertex` (`F.carrier ⊆ frontier`, whereas full set has
    -- centroid `0 ∈ interior`):
    let S_F : Finset (Fin (d + 1)) :=
      Finset.univ.filter fun j ↦ regSimplexVertexEquiv d hd j ∈ F.vertices
    have hnot_all : ∃ i : Fin (d + 1), regSimplexVertexEquiv d hd i ∉ F.vertices := by
      by_contra hall
      push Not at hall
      have h0_mem : (0 : Euc d) ∈ F.carrier := by
        have h1 : ∑ j : Fin (d + 1), (1 / ((d : ℝ) + 1)) • regSimplexVert d j = 0 := by
          rw [← Finset.smul_sum, sum_regSimplexVert_eq_zero hd1, smul_zero]
        rw [← h1]
        refine F.convex.sum_mem (fun _ _ ↦ by positivity) ?_ fun j _ ↦
          (F.mem_vertices_iff _).mp (hall j)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
        push_cast
        exact mul_one_div_cancel hd1_pos.ne'
      have h0_int : (0 : Euc d) ∈ interior (regularSimplex d hd).carrier :=
        zero_mem_interior_regSimplexHull hd1
      exact Set.disjoint_left.mp F.disjoint_interior h0_mem h0_int
    obtain ⟨i, hi_not⟩ := hnot_all
    refine ⟨i, ConvexPolytope.Facet.ext ?_⟩
    have hsub : F.carrier ⊆ (regSimplexFacet d hd i).carrier := by
      rw [F.carrier_eq_convexHull_vertices]
      refine convexHull_min ?_ (regSimplexFacet d hd i).convex
      rintro _ ⟨v, hvF, rfl⟩
      let j := (regSimplexVertexEquiv d hd).symm v
      have hj_eq : regSimplexVertexEquiv d hd j = v :=
        (regSimplexVertexEquiv d hd).apply_symm_apply v
      have hji : j ≠ i := fun h ↦ hi_not (h ▸ hj_eq ▸ hvF)
      have hv_val : v.1 = regSimplexVert d j := congrArg Subtype.val hj_eq.symm
      rw [hv_val, mem_regSimplexFacet_iff]
      exact ⟨subset_convexHull ℝ _ ⟨j, rfl⟩, by rw [regBary_vert hd1 i j, ite_eq_right hji.symm]⟩
    -- Since both `F` and `regSimplexFacet d hd i` are `(d - 1)`-facets, `F.carrier ⊆ F_i.carrier`
    -- forces `affineSpan F = affineSpan F_i`, hence `F.carrier = F_i.carrier`:
    have haff_le : affineSpan ℝ F.carrier ≤ affineSpan ℝ (regSimplexFacet d hd i).carrier :=
      affineSpan_mono ℝ hsub
    have hdir_eq : (affineSpan ℝ F.carrier).direction =
        (affineSpan ℝ (regSimplexFacet d hd i).carrier).direction := by
      refine Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le haff_le) ?_
      rw [direction_affineSpan, direction_affineSpan]
      have h1 := F.finrank_add_one
      have h2 := (regSimplexFacet d hd i).finrank_add_one
      omega
    obtain ⟨p₀, hp₀⟩ := F.nonempty
    have haff_eq : affineSpan ℝ F.carrier = affineSpan ℝ (regSimplexFacet d hd i).carrier :=
      AffineSubspace.ext_of_direction_eq hdir_eq
        ⟨p₀, subset_affineSpan ℝ _ hp₀, subset_affineSpan ℝ _ (hsub hp₀)⟩
    -- Use `ExposedFace.ofFacet` intersection with `affineSpan`:
    apply Subset.antisymm (Subset.trans ?_ (Subset.refl _)) hsub
    intro x hx
    have hx_aff : x ∈ affineSpan ℝ F.carrier := haff_eq ▸ subset_affineSpan ℝ _ hx
    obtain ⟨ℓ, hℓ⟩ := F.isExposed F.nonempty
    have hp₀_mem : p₀ ∈ {z ∈ (regularSimplex d hd).carrier |
      ∀ w ∈ (regularSimplex d hd).carrier, ℓ w ≤ ℓ z} := hℓ ▸ hp₀
    have hon : Set.EqOn ℓ.toLinearMap.toAffineMap (AffineMap.const ℝ _ (ℓ p₀)) F.carrier :=
      fun y hy ↦ by
        have hy_m : y ∈ {z ∈ (regularSimplex d hd).carrier |
          ∀ w ∈ (regularSimplex d hd).carrier, ℓ w ≤ ℓ z} := hℓ ▸ hy
        exact le_antisymm (hp₀_mem.2 y hy_m.1) (hy_m.2 p₀ hp₀_mem.1)
    have hℓ_x : ℓ x = ℓ p₀ := AffineMap.eqOn_affineSpan hon hx_aff
    rw [hℓ]
    exact ⟨(regSimplexFacet d hd i).subset_carrier hx,
      fun w hw ↦ (hp₀_mem.2 w hw).trans_eq hℓ_x.symm⟩

theorem regularSimplex_card_facets (d : ℕ) (hd : 3 ≤ d) :
    (regularSimplex d hd).facets.card = d + 1 := by
  rw [← Fintype.card_coe]
  let e : Fin (d + 1) ≃ ↥(regularSimplex d hd).facets :=
    (regSimplexFacetEquiv d hd).trans
      { toFun := fun F ↦ ⟨F, Finset.mem_univ F⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_congr e, Fintype.card_fin]

theorem regSimplexFacet_vertices {d : ℕ} (hd : 3 ≤ d) (i : Fin (d + 1)) :
    (regSimplexFacet d hd i).vertices =
      (Finset.univ.erase i).image (regSimplexVertexEquiv d hd) := by
  have hd1 : 1 ≤ d := by omega
  ext v
  rw [(regSimplexFacet d hd i).mem_vertices_iff, mem_regSimplexFacet_iff]
  let j := (regSimplexVertexEquiv d hd).symm v
  have hv_eq : regSimplexVertexEquiv d hd j = v :=
    (regSimplexVertexEquiv d hd).apply_symm_apply v
  have hv_val : v.1 = regSimplexVert d j := congrArg Subtype.val hv_eq.symm
  rw [hv_val, regBary_vert hd1 i j]
  constructor
  · rintro ⟨_, h0⟩
    have hij : i ≠ j := fun h ↦ one_ne_zero (ite_eq_left h ▸ h0)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩, hv_eq⟩
  · intro hm
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hm
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    have hj_k : j = k := (regSimplexVertexEquiv d hd).symm_apply_apply k
    rw [hj_k, ite_eq_right hki.symm]
    exact ⟨subset_convexHull ℝ _ ⟨k, rfl⟩, rfl⟩

/-- `regularSimplex d hd` is a simplicial polytope (`IsSimplicialPolytope`). -/
theorem regularSimplex_isSimplicial (d : ℕ) (hd : 3 ≤ d) :
    IsSimplicialPolytope (regularSimplex d hd) := by
  intro F
  let i := (regSimplexFacetEquiv d hd).symm F
  have hF : F = regSimplexFacet d hd i :=
    ((regSimplexFacetEquiv d hd).apply_symm_apply F).symm
  refine ⟨?_, fun u _ v _ hne ↦ (regularSimplex_adj_iff hd u v).mpr hne⟩
  rw [hF, regSimplexFacet_vertices,
    Finset.card_image_of_injective _ (regSimplexVertexEquiv d hd).injective,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel]

/-- Exact boundary Voronoi covering radius
$R_{\partial T_d}(T_d) = \sqrt{\frac{d - 1}{2 d}}$ (`L2259`). -/
theorem regularSimplex_boundaryVoronoiRadius (d : ℕ) (hd : 3 ≤ d) :
    boundaryVoronoiRadius (regularSimplex d hd) (by omega) =
      Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ))) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  refine le_antisymm ?_ ?_
  · -- Upper bound from `lem_jung_voronoi_radius_simplicial` with `maxEdgeLength = 1`:
    have hj := (lem_jung_voronoi_radius_simplicial (regularSimplex d hd) hd2
      (regularSimplex_isSimplicial d hd)).1
    rwa [(regularSimplex_edgeLengths d hd).2, mul_one] at hj
  · -- Lower bound at the facet centroid `c₀ = -(1/d) • regSimplexVert d 0 ∈ ∂T_d`:
    let c₀_val : Euc d := (-(1 / (d : ℝ))) • regSimplexVert d 0
    have hc₀_F : c₀_val ∈ (regSimplexFacet d hd 0).carrier := by
      rw [mem_regSimplexFacet_iff]
      have hrec : c₀_val = ∑ j ∈ Finset.univ.erase (0 : Fin (d + 1)),
          (1 / (d : ℝ)) • regSimplexVert d j := by
        have htot := sum_regSimplexVert_eq_zero hd1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (d + 1)))] at htot
        have hsum_er : ∑ j ∈ Finset.univ.erase (0 : Fin (d + 1)), regSimplexVert d j =
            -regSimplexVert d 0 := eq_neg_of_add_eq_zero_right htot
        rw [← Finset.smul_sum, hsum_er]
        dsimp only [c₀_val]; module
      refine ⟨?_, ?_⟩
      · rw [hrec]
        refine (regularSimplex d hd).convex.sum_mem (fun _ _ ↦ by positivity) ?_
          fun j _ ↦ subset_convexHull ℝ _ ⟨j, rfl⟩
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, mul_one_div_cancel hd_pos.ne']
      · dsimp only [c₀_val, regBary]
        rw [inner_smul_right, inner_regSimplexVert hd1 0 0, ite_eq_left rfl]
        field_simp [hd_pos.ne', hd1_pos.ne']
        ring
    let c₀_bp : BoundaryPoint (regularSimplex d hd) :=
      ⟨c₀_val, (regSimplexFacet d hd 0).subset_frontier hc₀_F⟩
    -- Show every vertex `v` has Euclidean (hence intrinsic) distance `≥ √((d-1)/(2d))` to `c₀`:
    have hv_dist_ge : ∀ v : (regularSimplex d hd).Vertex,
        Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ))) ≤
          dist (vertexBoundaryPoint (regularSimplex d hd) hd1 v) c₀_bp := by
      intro v
      refine le_trans ?_ (BoundaryPoint.dist_le_boundaryDist _ _)
      let j := (regSimplexVertexEquiv d hd).symm v
      have hv_val : (vertexBoundaryPoint (regularSimplex d hd) hd1 v).val = regSimplexVert d j :=
        congrArg Subtype.val ((regSimplexVertexEquiv d hd).apply_symm_apply v).symm
      rw [hv_val]
      change Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ))) ≤ ‖regSimplexVert d j - c₀_val‖
      refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
      rw [norm_sub_sq_real]
      dsimp only [c₀_val]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right,
        ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        inner_regSimplexVert hd1 j j, inner_regSimplexVert hd1 0 0,
        inner_regSimplexVert hd1 j 0, ite_eq_left rfl, ite_eq_left rfl]
      by_cases hj0 : j = 0
      · rw [ite_eq_left hj0]
        have h_ineq : ((d : ℝ) - 1) / (2 * (d : ℝ)) ≤ (((d : ℝ) + 1) / (2 * (d : ℝ))) := by
          rw [div_le_div_iff_of_pos_right (by positivity)]; linarith
        refine h_ineq.trans ?_
        have hrhs : (d : ℝ) / (2 * ((d : ℝ) + 1)) -
            2 * (-(1 / (d : ℝ)) * ((d : ℝ) / (2 * ((d : ℝ) + 1)))) +
            (-(1 / (d : ℝ))) ^ 2 * ((d : ℝ) / (2 * ((d : ℝ) + 1))) =
            ((d : ℝ) + 1) / (2 * (d : ℝ)) := by
          field_simp [hd_pos.ne', hd1_pos.ne']; ring
        linarith
      · rw [ite_eq_right hj0]
        have hrhs : (d : ℝ) / (2 * ((d : ℝ) + 1)) -
            2 * (-(1 / (d : ℝ)) * (-1 / (2 * ((d : ℝ) + 1)))) +
            (-(1 / (d : ℝ))) ^ 2 * ((d : ℝ) / (2 * ((d : ℝ) + 1))) =
            ((d : ℝ) - 1) / (2 * (d : ℝ)) := by
          field_simp [hd_pos.ne', hd1_pos.ne']; ring
        linarith
    have hcov : c₀_bp ∈ ⋃ v : (regularSimplex d hd).Vertex,
        vertexVoronoiCell (regularSimplex d hd) hd1 v := by
      rw [iUnion_vertexVoronoiCell (regularSimplex d hd) hd1]
      exact Set.mem_univ c₀_bp
    obtain ⟨v₀, hv₀_cell⟩ := Set.mem_iUnion.mp hcov
    exact (hv_dist_ge v₀).trans
      (dist_le_radius_of_mem_vertexVoronoiCell (regularSimplex d hd) hd1 hv₀_cell)

/-- Exact vertex boundary diameter $D_V(T_d) = 1$ and stretch factor $\varsigma_{\partial T_d} = 1$
(`L2260`). -/
theorem regularSimplex_vertexBoundaryDiam_and_stretch (d : ℕ) (hd : 3 ≤ d) :
    vertexBoundaryDiam (regularSimplex d hd) (by omega) = 1 ∧
      boundaryStretchFactor (regularSimplex d hd) = 1 := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hdist_uv : ∀ {u v : (regularSimplex d hd).Vertex}, u ≠ v →
      dist (vertexBoundaryPoint (regularSimplex d hd) hd1 u)
        (vertexBoundaryPoint (regularSimplex d hd) hd1 v) = 1 := by
    intro u v huv
    have hadj := (regularSimplex_adj_iff hd u v).mpr huv
    rw [edge_intrinsicDist_eq_norm (regularSimplex d hd) hd2 hadj]
    let i := (regSimplexVertexEquiv d hd).symm u
    let j := (regSimplexVertexEquiv d hd).symm v
    have hij : i ≠ j := fun h ↦ huv ((regSimplexVertexEquiv d hd).symm.injective h)
    have hu : u.1 = regSimplexVert d i :=
      congrArg Subtype.val ((regSimplexVertexEquiv d hd).apply_symm_apply u).symm
    have hv : v.1 = regSimplexVert d j :=
      congrArg Subtype.val ((regSimplexVertexEquiv d hd).apply_symm_apply v).symm
    rw [hu, hv]
    exact norm_regSimplexVert_sub hd1 hij
  have hDV : vertexBoundaryDiam (regularSimplex d hd) hd1 = 1 := by
    unfold vertexBoundaryDiam
    refine le_antisymm ?_ ?_
    · refine Metric.diam_le_of_forall_dist_le zero_le_one ?_
      rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
      by_cases huv : u = v
      · subst huv; simp
      · exact (hdist_uv huv).le
    · let u := regSimplexVertexEquiv d hd ⟨0, by omega⟩
      let v := regSimplexVertexEquiv d hd ⟨1, by omega⟩
      have huv : u ≠ v :=
        (regSimplexVertexEquiv d hd).injective.ne (Fin.ne_of_val_ne Nat.zero_ne_one)
      rw [← hdist_uv huv]
      exact Metric.dist_le_diam_of_mem
        (BoundedSpace.bounded_univ.subset (Set.subset_univ _)) ⟨u, rfl⟩ ⟨v, rfl⟩
  refine ⟨hDV, le_antisymm ?_ (one_le_boundaryStretchFactor (regularSimplex d hd) hd2)⟩
  let P := regularSimplex d hd
  let pairs : Finset (P.Vertex × P.Vertex) := Finset.univ.filter (fun p ↦ p.1 ≠ p.2)
  let u₀ := regSimplexVertexEquiv d hd ⟨0, by omega⟩
  let v₀ := regSimplexVertexEquiv d hd ⟨1, by omega⟩
  have huv₀ : u₀ ≠ v₀ :=
    (regSimplexVertexEquiv d hd).injective.ne (Fin.ne_of_val_ne Nat.zero_ne_one)
  have hne : pairs.Nonempty := ⟨(u₀, v₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv₀⟩⟩
  rw [boundaryStretchFactor, dite_eq_left hd2, dite_eq_left hne]
  refine Finset.sup'_le hne _ fun ⟨u, v⟩ hp ↦ ?_
  have huv : u ≠ v := (Finset.mem_filter.mp hp).2
  have hadj := (regularSimplex_adj_iff hd u v).mpr huv
  have hpath_le : euclideanSkeletonPathDist P u v ≤ 1 := by
    refine (euclideanSkeletonPathDist_le_walk P hadj.toWalk).trans ?_
    simp only [euclideanWalkLen]; rw [add_zero]
    rw [← edge_intrinsicDist_eq_norm P hd2 hadj, hdist_uv huv]
  rw [hdist_uv huv, div_one]
  exact hpath_le

/-- Universal curve-connectivity lower bound on `dist x y` in `BoundaryPoint P` (`2 ≤ d`): if
`S₀, S₁ ⊆ Euc d` are closed, cover `frontier P.carrier`, contain `x.val` and `y.val` respectively,
and satisfy `B ≤ ‖z - x.val‖ + ‖y.val - z‖` on `frontier P.carrier ∩ S₀ ∩ S₁`, then `B ≤ dist x y`.
-/
theorem boundaryDist_ge_of_closed_cover {d : ℕ} (P : ConvexPolytope d) (hd : 2 ≤ d)
    {x y : BoundaryPoint P} {S₀ S₁ : Set (Euc d)} (hS₀ : IsClosed S₀) (hS₁ : IsClosed S₁)
    (hcov : frontier P.carrier ⊆ S₀ ∪ S₁) (hx : x.val ∈ S₀) (hy : y.val ∈ S₁)
    {B : ℝ} (hB_nn : 0 ≤ B)
    (hbound : ∀ z ∈ frontier P.carrier, z ∈ S₀ → z ∈ S₁ → B ≤ ‖z - x.val‖ + ‖y.val - z‖) :
    B ≤ dist x y := by
  have hed : edist x y =
      ⨅ (δ : ℝ → ↥(frontier P.carrier)) (_ : TauCeti.IsCurveJoining δ x.toFrontier
        y.toFrontier), eVariationOn δ (Set.Icc 0 1) := by
    rw [BoundaryPoint.boundaryEDist_eq_intrinsicEDist hd,
      TauCeti.intrinsicEDist_eq_iInf_isCurveJoining]
  suffices h_le_edist : ENNReal.ofReal B ≤ edist x y by
    have hreal := ENNReal.toReal_mono (edist_ne_top x y) h_le_edist
    rwa [ENNReal.toReal_ofReal hB_nn, ← dist_edist] at hreal
  rw [hed]
  refine le_iInf₂ fun δ hδ ↦ ?_
  have hδ_cont : ContinuousOn (fun t ↦ (δ t).1) (Set.Icc 0 1) :=
    continuous_subtype_val.comp_continuousOn hδ.continuousOn
  let T₀ : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ {t : ℝ | (δ t).1 ∈ S₀}
  let T₁ : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ {t : ℝ | (δ t).1 ∈ S₁}
  have hT₀_closed : IsClosed T₀ :=
    ContinuousOn.preimage_isClosed_of_isClosed hδ_cont isClosed_Icc hS₀
  have hT₁_closed : IsClosed T₁ :=
    ContinuousOn.preimage_isClosed_of_isClosed hδ_cont isClosed_Icc hS₁
  have hcov_Icc : Set.Icc (0 : ℝ) 1 ⊆ T₀ ∪ T₁ := fun t ht ↦ by
    rcases hcov (δ t).2 with h0 | h1
    · exact Or.inl ⟨ht, h0⟩
    · exact Or.inr ⟨ht, h1⟩
  have h0_mem : (0 : ℝ) ∈ T₀ := by
    refine ⟨left_mem_Icc.mpr zero_le_one, ?_⟩
    have hsrc : (δ 0).1 = x.val := congrArg Subtype.val hδ.source
    exact Set.mem_ofPred.mpr (hsrc.symm ▸ hx)
  have h1_mem : (1 : ℝ) ∈ T₁ := by
    refine ⟨right_mem_Icc.mpr zero_le_one, ?_⟩
    have hdst : (δ 1).1 = y.val := congrArg Subtype.val hδ.target
    exact Set.mem_ofPred.mpr (hdst.symm ▸ hy)
  obtain ⟨t₀, ht₀_Icc, ⟨_, hz₀⟩, ⟨_, hz₁⟩⟩ :=
    isPreconnected_closed_iff.mp (isPreconnected_Icc (a := (0 : ℝ)) (b := 1))
      T₀ T₁ hT₀_closed hT₁_closed hcov_Icc
      ⟨0, left_mem_Icc.mpr zero_le_one, h0_mem⟩ ⟨1, right_mem_Icc.mpr zero_le_one, h1_mem⟩
  have hsrc : (δ 0).1 = x.val := congrArg Subtype.val hδ.source
  have hdst : (δ 1).1 = y.val := congrArg Subtype.val hδ.target
  have hsum_norm : B ≤ ‖(δ t₀).1 - (δ 0).1‖ + ‖(δ 1).1 - (δ t₀).1‖ := by
    rw [hsrc, hdst]
    exact hbound (δ t₀).1 (δ t₀).2 hz₀ hz₁
  calc ENNReal.ofReal B
      ≤ ENNReal.ofReal (‖(δ t₀).1 - (δ 0).1‖ + ‖(δ 1).1 - (δ t₀).1‖) :=
        ENNReal.ofReal_le_ofReal hsum_norm
    _ = ENNReal.ofReal (dist (δ t₀) (δ 0)) + ENNReal.ofReal (dist (δ 1) (δ t₀)) := by
        rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), Subtype.dist_eq, Subtype.dist_eq,
          dist_eq_norm, dist_eq_norm]
    _ = edist (δ t₀) (δ 0) + edist (δ 1) (δ t₀) := by rw [edist_dist, edist_dist]
    _ ≤ eVariationOn δ (Set.Icc 0 t₀) + eVariationOn δ (Set.Icc t₀ 1) :=
        add_le_add
          (eVariationOn.edist_le δ (right_mem_Icc.mpr ht₀_Icc.1) (left_mem_Icc.mpr ht₀_Icc.1))
          (eVariationOn.edist_le δ (right_mem_Icc.mpr ht₀_Icc.2) (left_mem_Icc.mpr ht₀_Icc.2))
    _ = eVariationOn δ (Set.Icc 0 1) := by
        simpa using eVariationOn.Icc_add_Icc δ (s := Set.univ) ht₀_Icc.1 ht₀_Icc.2 (mem_univ _)

/-- Zero-sum barycentric norm identity on `regularSimplex`: whenever $\sum_i \delta_i = 0$,
$\|\sum_i \delta_i v_i\|_2^2 = \frac{1}{2} \sum_i \delta_i^2$. -/
theorem norm_sq_sum_regSimplexVert_of_sum_zero {d : ℕ} (hd : 1 ≤ d)
    {δ : Fin (d + 1) → ℝ} (hδ : ∑ i : Fin (d + 1), δ i = 0) :
    ‖∑ i : Fin (d + 1), δ i • regSimplexVert d i‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin (d + 1), (δ i) ^ 2 := by
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  have hrow : ∀ i : Fin (d + 1),
      ⟪δ i • regSimplexVert d i, ∑ j : Fin (d + 1), δ j • regSimplexVert d j⟫ =
        (1 / 2 : ℝ) * (δ i) ^ 2 -
          (1 / (2 * ((d : ℝ) + 1))) * δ i * (∑ j : Fin (d + 1), δ j) := by
    intro i
    rw [inner_sum]
    have hterm : ∀ j : Fin (d + 1),
        ⟪δ i • regSimplexVert d i, δ j • regSimplexVert d j⟫ =
          (if i = j then (1 / 2 : ℝ) * (δ i) ^ 2 else 0) -
            (1 / (2 * ((d : ℝ) + 1))) * δ i * δ j := by
      intro j
      rw [real_inner_smul_left, inner_smul_right, inner_regSimplexVert hd i j]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; field_simp [hd1_pos.ne']; ring
      · simp only [hij, ↓reduceIte]; field_simp [hd1_pos.ne']; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _),
      ← Finset.mul_sum]
  simp_rw [hrow, hδ, mul_zero, sub_zero, ← Finset.mul_sum]

private theorem simplex_diam_alg_p_add_q_le_one {d p q S : ℝ}
    (hd : 3 ≤ d) (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (hS : S ≤ (1 - p) ^ 2 + (1 - q) ^ 2) :
    (d - 1) * (p ^ 2 + q ^ 2) + 2 * (d + 1) * p * q + (d - 1) * S ≤ 2 * (d - 1) := by
  have hd1 : 0 ≤ d - 1 := by linarith
  have hd3 : 0 ≤ d - 3 := by linarith
  have hpq0 : 0 ≤ p + q := by linarith
  have hpq1 : 0 ≤ 1 - p - q := by linarith
  have h1 : (d - 1) * S ≤ (d - 1) * ((1 - p) ^ 2 + (1 - q) ^ 2) :=
    mul_le_mul_of_nonneg_left hS hd1
  have hid : 2 * (d - 1) -
      ((d - 1) * (p ^ 2 + q ^ 2) + 2 * (d + 1) * p * q +
        (d - 1) * ((1 - p) ^ 2 + (1 - q) ^ 2)) =
      2 * (d - 1) * (p + q) * (1 - p - q) + 2 * (d - 3) * p * q := by ring
  have hnn1 : 0 ≤ 2 * (d - 1) * (p + q) * (1 - p - q) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hd1) hpq0) hpq1
  have hnn2 : 0 ≤ 2 * (d - 3) * p * q :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hd3) hp) hq
  linarith

private theorem simplex_diam_alg_d3_A {ak bk U V : ℝ}
    (hak : 0 ≤ ak) (hbk : 0 ≤ bk) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hp : 0 ≤ 1 - U - ak) (hq : 0 ≤ 1 - V - bk)
    (hT : 0 ≤ U + V - (ak + bk)) (hhp : 0 ≤ (ak + bk) - (1 - U - ak)) :
    let p := 1 - U - ak
    let q := 1 - V - bk
    let D := ak - bk
    p ^ 2 + q ^ 2 + 4 * p * q + D ^ 2 + (U - V) ^ 2 ≤ 8 / 3 := by
  intro p q D
  set T := U + V - (ak + bk)
  set hp' := (ak + bk) - p
  have hid : (8 / 3 : ℝ) - (p ^ 2 + q ^ 2 + 4 * p * q + D ^ 2 + (U - V) ^ 2) =
      (2 / 3) * bk + (2 / 3) * V + 4 * (ak * bk) + ak * T + 2 * (bk * V) + bk * p +
        (1 / 3) * (bk * q) + 2 * (U * V) + (4 / 3) * (V * q) + p * T + p * hp' +
        (2 / 3) * (q * T) + (7 / 3) * (q * hp') := by
    dsimp only [p, q, D, T, hp']; ring
  have hnn : (0 : ℝ) ≤ (2 / 3) * bk + (2 / 3) * V + 4 * (ak * bk) + ak * T + 2 * (bk * V) +
      bk * p + (1 / 3) * (bk * q) + 2 * (U * V) + (4 / 3) * (V * q) + p * T + p * hp' +
      (2 / 3) * (q * T) + (7 / 3) * (q * hp') := by positivity
  linarith

private theorem simplex_diam_alg_d3_B {ak bk U V : ℝ}
    (hak : 0 ≤ ak) (hbk : 0 ≤ bk) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hp : 0 ≤ 1 - U - ak) (hq : 0 ≤ 1 - V - bk)
    (hT : 0 ≤ U + V - (ak + bk))
    (hhp : 0 ≤ (1 - U - ak) - (ak + bk)) (hhq : 0 ≤ (1 - V - bk) - (ak + bk)) :
    let p := 1 - U - ak
    let q := 1 - V - bk
    let m := ak + bk
    let D := ak - bk
    (3 / 2 : ℝ) * ((p + ak / 2) ^ 2 + (q + bk / 2) ^ 2 + (U - V) ^ 2 +
        D * (q - p - D) + D ^ 2 / 4) ≤ (2 - (3 / 2) * m) ^ 2 := by
  intro p q m D
  set T := U + V - m
  set hp' := p - m
  set hq' := q - m
  have hid : (2 - (3 / 2) * m) ^ 2 -
      (3 / 2 : ℝ) * ((p + ak / 2) ^ 2 + (q + bk / 2) ^ 2 + (U - V) ^ 2 +
        D * (q - p - D) + D ^ 2 / 4) =
      (1 / 4) * (ak * bk) + ak * V + (1 / 2) * (ak * T) + (1 / 2) * (ak * hp') + bk * U +
        (1 / 2) * (bk * T) + (1 / 2) * (bk * hq') + 4 * (U * V) + 2 * (U * hp') +
        2 * (V * hq') + p * T + q * T + hp' * hq' := by
    dsimp only [p, q, m, D, T, hp', hq']; ring
  have hnn : (0 : ℝ) ≤ (1 / 4) * (ak * bk) + ak * V + (1 / 2) * (ak * T) +
      (1 / 2) * (ak * hp') + bk * U + (1 / 2) * (bk * T) + (1 / 2) * (bk * hq') +
      4 * (U * V) + 2 * (U * hp') + 2 * (V * hq') + p * T + q * T + hp' * hq' := by positivity
  linarith

private theorem simplex_diam_alg_d4_A {ak bk r1 r2 s1 s2 : ℝ}
    (hak : 0 ≤ ak) (hbk : 0 ≤ bk) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2)
    (hp : 0 ≤ 1 - ak - r1 - r2) (hq : 0 ≤ 1 - bk - s1 - s2)
    (hh1 : 0 ≤ r1 + s1 - (ak + bk)) (hh2 : 0 ≤ r2 + s2 - (ak + bk))
    (hhp : 0 ≤ (ak + bk) - (1 - ak - r1 - r2)) :
    let p := 1 - ak - r1 - r2
    let q := 1 - bk - s1 - s2
    let D := ak - bk
    p ^ 2 + q ^ 2 + (10 / 3 : ℝ) * p * q + D ^ 2 + (r1 - s1) ^ 2 + (r2 - s2) ^ 2 ≤ 25 / 12 := by
  intro p q D
  set h1 := r1 + s1 - (ak + bk)
  set h2 := r2 + s2 - (ak + bk)
  set hp' := (ak + bk) - p
  have hid : (25 / 12 : ℝ) -
      (p ^ 2 + q ^ 2 + (10 / 3 : ℝ) * p * q + D ^ 2 + (r1 - s1) ^ 2 + (r2 - s2) ^ 2) =
      (7 / 18) * bk + (4 / 9) * hp' + (71 / 12) * ak * bk + (11 / 12) * ak * s1 * q +
        (11 / 12) * ak * s2 * q + (11 / 36) * ak * q * h1 + (11 / 36) * ak * q * h2 +
        (1 / 36) * ak * h1 + (25 / 36) * ak * h2 + (11 / 6) * bk * r1 * r2 +
        (47 / 24) * bk * p + (1 / 36) * bk * q * q + (2 / 3) * bk * h2 +
        (11 / 6) * r1 * r2 * s1 + (11 / 6) * r1 * r2 * s2 + (25 / 12) * r1 * s1 +
        (11 / 12) * r1 * s1 * q + (11 / 12) * r1 * q * h2 + (1 / 12) * r1 * h2 +
        (25 / 12) * r2 * s2 + (11 / 12) * r2 * s2 * q + (11 / 12) * r2 * q * h1 +
        (1 / 12) * r2 * h1 + 2 * s1 * s2 + (5 / 72) * s1 * p + (11 / 9) * s1 * p * q +
        (13 / 12) * s1 * q + (5 / 72) * s2 * p + (11 / 9) * s2 * p * q + (13 / 12) * s2 * q +
        (11 / 72) * p * q * h1 + (11 / 72) * p * q * h2 + (109 / 72) * p * h1 +
        (61 / 72) * p * h2 + (83 / 72) * p * hp' + (1 / 12) * q * q * h1 +
        (1 / 12) * q * q * h2 + (25 / 96) * q * q * hp' + (11 / 288) * q * h1 * hp' +
        (11 / 288) * q * h2 * hp' + (217 / 144) * q * hp' + (11 / 96) * q * hp' * hp' +
        (2 / 3) * h1 * hp' + (1 / 3) * ak * (1 - q) ^ 2 + (55 / 72) * p * (1 - q) ^ 2 +
        (1 / 12) * q * (1 - q) ^ 2 := by
    dsimp only [p, q, D, h1, h2, hp']; ring
  have hnn : (0 : ℝ) ≤ (25 / 12 : ℝ) -
      (p ^ 2 + q ^ 2 + (10 / 3 : ℝ) * p * q + D ^ 2 + (r1 - s1) ^ 2 + (r2 - s2) ^ 2) := by
    rw [hid]; positivity
  linarith

private theorem simplex_diam_alg_d4_B {ak bk r1 r2 s1 s2 : ℝ}
    (hak : 0 ≤ ak) (hbk : 0 ≤ bk) (hr1 : 0 ≤ r1) (hr2 : 0 ≤ r2) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2)
    (hp : 0 ≤ 1 - ak - r1 - r2) (hq : 0 ≤ 1 - bk - s1 - s2)
    (hh1 : 0 ≤ r1 + s1 - (ak + bk)) (hh2 : 0 ≤ r2 + s2 - (ak + bk))
    (hhp : 0 ≤ (1 - ak - r1 - r2) - (ak + bk)) (hhq : 0 ≤ (1 - bk - s1 - s2) - (ak + bk)) :
    let p := 1 - ak - r1 - r2
    let q := 1 - bk - s1 - s2
    let m := ak + bk
    let D := ak - bk
    let S := (r1 - s1) ^ 2 + (r2 - s2) ^ 2
    12 * ((p + ak / 3) ^ 2 + (q + bk / 3) ^ 2 + S +
        (2 / 3 : ℝ) * D * (q - p - D) + (2 / 9 : ℝ) * D ^ 2) ≤ (5 - 4 * m) ^ 2 := by
  intro p q m D S
  set h1 := r1 + s1 - m
  set h2 := r2 + s2 - m
  set hp' := p - m
  set hq' := q - m
  have hid : (5 - 4 * m) ^ 2 -
      12 * ((p + ak / 3) ^ 2 + (q + bk / 3) ^ 2 + S +
        (2 / 3 : ℝ) * D * (q - p - D) + (2 / 9 : ℝ) * D ^ 2) =
      (74059 / 4035) * ak * bk + (87931 / 9684) * ak * s1 +
        (277978 / 12105) * ak * s1 * s2 + (50577 / 10760) * ak * s1 * q +
        (87931 / 9684) * ak * s2 + (474329 / 96840) * ak * s2 * q +
        (92 / 12105) * ak * p * h1 + (127489 / 32280) * ak * q * h1 +
        (374371 / 96840) * ak * q * h2 + (21581 / 10760) * ak * h1 +
        (9533 / 10760) * ak * h2 + (112057 / 38736) * ak * hp' +
        (282371 / 193680) * ak * hp' * hq' + (439057 / 48420) * bk * r1 +
        (278576 / 12105) * bk * r1 * r2 + (455791 / 96840) * bk * r1 * p +
        (439057 / 48420) * bk * r2 + (158309 / 32280) * bk * r2 * p +
        (760357 / 193680) * bk * p * h1 + (16537 / 4304) * bk * p * h2 +
        (621 / 21520) * bk * q * h1 + (4117 / 193680) * bk * q * h2 +
        (194827 / 96840) * bk * h1 + (17279 / 19368) * bk * h2 +
        (281773 / 193680) * bk * hp' * hq' + (186961 / 64560) * bk * hq' +
        (256979 / 774720) * r1 * r1 * hp' + (277472 / 12105) * r1 * r2 * s1 +
        (278576 / 12105) * r1 * r2 * s2 + (23 / 12105) * r1 * r2 * h1 +
        (23 / 12105) * r1 * r2 * h2 + (290099 / 387360) * r1 * r2 * hp' +
        25 * r1 * s1 + (276874 / 12105) * r1 * s1 * s2 + (277633 / 24210) * r1 * s1 * p +
        (18469 / 1614) * r1 * s1 * q + (368 / 4035) * r1 * s1 * h2 +
        (18653 / 1614) * r1 * q * h2 + (1322 / 1345) * r1 * h2 +
        (60007 / 4842) * r1 * hp' + (292307 / 774720) * r2 * r2 * hp' +
        (277978 / 12105) * r2 * s1 * s2 + 25 * r2 * s2 + (31257 / 2690) * r2 * s2 * p +
        (56143 / 4842) * r2 * s2 * q + (30843 / 2690) * r2 * q * h1 +
        (296723 / 24210) * r2 * hp' + (260797 / 774720) * s1 * s1 * hq' +
        (23 / 2421) * s1 * s2 * h1 + (23 / 2421) * s1 * s2 * h2 +
        (57017 / 77472) * s1 * s2 * hq' + (31073 / 2690) * s1 * p * h2 + s1 * h2 +
        (60007 / 4842) * s1 * hq' + (59225 / 154944) * s2 * s2 * hq' +
        (92483 / 8070) * s2 * p * h1 + (23 / 1345) * s2 * h1 +
        (296723 / 24210) * s2 * hq' + (91517 / 145260) * p * p * h1 +
        (97037 / 145260) * p * p * h2 + (6378659 / 581040) * p * q * h1 +
        (1289863 / 116208) * p * q * h2 + (746 / 4035) * p * h1 + (374 / 2421) * p * h2 +
        (368897 / 581040) * q * q * h1 + (390977 / 581040) * q * q * h2 +
        (241 / 1345) * q * h1 + (1801 / 12105) * q * h2 + hp' * hq' +
        (92 / 4035) * hp' * (r1 - s1 - D) ^ 2 + (92 / 12105) * hq' * (r1 - s1 - D) ^ 2 +
        (184 / 12105) * hp' * (r2 - s2 - D) ^ 2 + (4163 / 12105) * ak * (p + 3 * ak - 1) ^ 2 +
        (640343 / 2324160) * hp' * (p + 3 * ak - 1) ^ 2 +
        (20723 / 116208) * hq' * (p + 3 * ak - 1) ^ 2 +
        (4163 / 12105) * bk * (q + 3 * bk - 1) ^ 2 +
        (4715 / 29052) * hp' * (q + 3 * bk - 1) ^ 2 +
        (675533 / 2324160) * hq' * (q + 3 * bk - 1) ^ 2 := by
    dsimp only [p, q, m, D, S, h1, h2, hp', hq']; ring
  have hnn : (0 : ℝ) ≤ (5 - 4 * m) ^ 2 -
      12 * ((p + ak / 3) ^ 2 + (q + bk / 3) ^ 2 + S +
        (2 / 3 : ℝ) * D * (q - p - D) + (2 / 9 : ℝ) * D ^ 2) := by
    rw [hid]; positivity
  linarith

private theorem simplex_diam_alg_d5_A {ak bk p q S : ℝ}
    (hak : 0 ≤ ak) (hbk : 0 ≤ bk) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hU : 0 ≤ 1 - p - ak) (hV : 0 ≤ 1 - q - bk) (hhpq : 0 ≤ p + q - 1)
    (hT : 0 ≤ 2 - p - q - 4 * (ak + bk)) (hhp : 0 ≤ (ak + bk) - p)
    (hS : S ≤ min (1 - p - ak) (2 - p - q - 3 * (ak + bk)) * (1 - p - ak) +
      min (1 - q - bk) (2 - p - q - 3 * (ak + bk)) * (1 - q - bk)) :
    4 * (p ^ 2 + q ^ 2) + 12 * p * q + 4 * ((ak - bk) ^ 2 + S) ≤ 8 := by
  set U := 1 - p - ak
  set V := 1 - q - bk
  set m := ak + bk
  set D := ak - bk
  set T := 2 - p - q - 4 * m
  set Mc := T + m
  set hpq := p + q - 1
  set hp' := m - p
  have hMc_eq : Mc = 2 - p - q - 3 * m := by dsimp [Mc, T]; ring
  have hMc_nn : 0 ≤ Mc := by dsimp [Mc]; positivity
  rw [← hMc_eq] at hS
  rcases le_total U Mc with hU_le | hMc_U <;> rcases le_total V Mc with hV_le | hMc_V
  · rw [min_eq_left hU_le, min_eq_left hV_le] at hS
    set hU' := Mc - U; set hV' := Mc - V
    have hU'_nn : 0 ≤ hU' := sub_nonneg.mpr hU_le
    have hV'_nn : 0 ≤ hV' := sub_nonneg.mpr hV_le
    have hid : 8 - (4 * (p ^ 2 + q ^ 2) + 12 * p * q + 4 * (D ^ 2 + (U ^ 2 + V ^ 2))) =
        (21400 / 14841) * V + (614368 / 44523) * ak * bk + (33928 / 44523) * ak * hV' +
          (202592 / 44523) * bk * q + (32036 / 14841) * bk * V + (1252 / 44523) * bk * hU' +
          (131846 / 44523) * q * V + (285092 / 44523) * q * hp' + (7570 / 44523) * q * hU' +
          (107632 / 14841) * U * V + (186568 / 44523) * hpq * T + (233216 / 44523) * hpq * hp' +
          (21200 / 14841) * T * hp' + (14456 / 44523) * bk * q * q +
          (1280 / 44523) * bk * q * Mc + (15968 / 44523) * q * q * hp' +
          (4544 / 14841) * q * q * hU' + (200 / 44523) * bk * q * q * q +
          (712 / 44523) * bk * q * q * U + (1256 / 44523) * bk * q * q * Mc +
          (712 / 44523) * q * q * U * V + (632 / 14841) * q * q * V * Mc +
          (3560 / 14841) * (1 - q) ^ 2 * hpq + (256 / 44523) * (1 - q) ^ 2 * ak * bk +
          (152 / 14841) * (1 - q) ^ 2 * p * p + (40 / 44523) * (1 - q) ^ 2 * hpq * T +
          (1856 / 44523) * (1 - q) ^ 2 * hpq * Mc + (352 / 14841) * (1 - q) ^ 2 * T * hp' +
          (128 / 44523) * (1 - q) ^ 2 * hU' * hV' + (128 / 14841) * (1 - q) ^ 2 * hV' * hV' := by
      dsimp only [U, V, m, D, T, Mc, hpq, hp', hU', hV']; ring
    have hnn : (0 : ℝ) ≤ 8 -
        (4 * (p ^ 2 + q ^ 2) + 12 * p * q + 4 * (D ^ 2 + (U ^ 2 + V ^ 2))) := by
      rw [hid]; positivity
    linarith
  · rw [min_eq_left hU_le, min_eq_right hMc_V] at hS
    set hU' := Mc - U; set hV' := V - Mc
    have hU'_nn : 0 ≤ hU' := sub_nonneg.mpr hU_le
    have hV'_nn : 0 ≤ hV' := sub_nonneg.mpr hMc_V
    have hid : 8 - (4 * (p ^ 2 + q ^ 2) + 12 * p * q + 4 * (D ^ 2 + (U ^ 2 + Mc * V))) =
        (49 / 10) * V + (69 / 5) * ak * bk + (43 / 10) * bk * q + (49 / 10) * bk * V +
          (1 / 10) * bk * hU' + (3 / 2) * p * hp' + (23 / 10) * q * V + (77 / 10) * q * hp' +
          (6 / 5) * U * V + (24 / 5) * hpq * T + (23 / 10) * hpq * hp' + (3 / 5) * T * hp' +
          (14 / 5) * hp' * hU' + (1 / 2) * bk * q * q + (1 / 2) * q * q * hp' +
          (2 / 5) * q * q * hU' + (2 / 5) * (1 - q) ^ 2 * hpq + (1 / 10) * (1 - q) ^ 2 * hV' := by
      dsimp only [U, V, m, D, T, Mc, hpq, hp', hU', hV']; ring
    have hnn : (0 : ℝ) ≤ 8 -
        (4 * (p ^ 2 + q ^ 2) + 12 * p * q + 4 * (D ^ 2 + (U ^ 2 + Mc * V))) := by
      rw [hid]; positivity
    linarith
  · rw [min_eq_right hMc_U, min_eq_left hV_le] at hS
    set hU' := U - Mc; set hV' := Mc - V
    have hU'_nn : 0 ≤ hU' := sub_nonneg.mpr hMc_U
    have hV'_nn : 0 ≤ hV' := sub_nonneg.mpr hV_le
    have hid : 8 - (4 * (p ^ 2 + q ^ 2) + 12 * p * q + 4 * (D ^ 2 + (Mc * U + V ^ 2))) =
        (32 / 9) * bk + (28 / 9) * V + (4 / 3) * hU' + (136 / 9) * ak * bk +
          (32 / 9) * ak * hV' + (8 / 3) * bk * q + (4 / 3) * p * Mc + (20 / 9) * p * hp' +
          (40 / 9) * q * V + 8 * q * hp' + (4 / 3) * U * V + (8 / 3) * hpq * T +
          (16 / 9) * hpq * hp' + (8 / 9) * Mc * hU' := by
      dsimp only [U, V, m, D, T, Mc, hpq, hp', hU', hV']; ring
    have hnn : (0 : ℝ) ≤ 8 -
        (4 * (p ^ 2 + q ^ 2) + 12 * p * q + 4 * (D ^ 2 + (Mc * U + V ^ 2))) := by
      rw [hid]; positivity
    linarith
  · rw [min_eq_right hMc_U, min_eq_right hMc_V] at hS
    set hU' := U - Mc; set hV' := V - Mc
    have hU'_nn : 0 ≤ hU' := sub_nonneg.mpr hMc_U
    have hV'_nn : 0 ≤ hV' := sub_nonneg.mpr hMc_V
    have hid : 8 - (4 * (p ^ 2 + q ^ 2) + 12 * p * q + 4 * (D ^ 2 + (Mc * U + Mc * V))) =
        (67 / 89 : ℝ) + (269 / 89) * bk + (1079 / 267) * V + (1208 / 89) * ak * bk +
          (363 / 89) * bk * q + (104 / 267) * bk * hV' + (736 / 267) * p * hp' +
          (460 / 267) * p * hV' + (119 / 89) * q * V + (155 / 267) * q * Mc +
          (2245 / 267) * q * hp' + (544 / 267) * V * hU' + (360 / 89) * hpq * T +
          (424 / 267) * hpq * hp' + (4 / 3) * T * hV' := by
      dsimp only [U, V, m, D, T, Mc, hpq, hp', hU', hV']; ring
    have hnn : (0 : ℝ) ≤ 8 -
        (4 * (p ^ 2 + q ^ 2) + 12 * p * q + 4 * (D ^ 2 + (Mc * U + Mc * V))) := by
      rw [hid]; positivity
    linarith

private theorem simplex_diam_alg_d6plus_A {k ak bk p q S : ℝ}
    (hk : 0 ≤ k) (hak : 0 ≤ ak) (hbk : 0 ≤ bk) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hU : 0 ≤ 1 - p - ak) (hV : 0 ≤ 1 - q - bk)
    (hT : 0 ≤ 2 - p - q - (5 + k) * (ak + bk)) (hhp : 0 ≤ (ak + bk) - p)
    (hS : S ≤ (1 - p - ak) ^ 2 + (1 - q - bk) ^ 2) :
    (5 + k) * (p ^ 2 + q ^ 2) + 2 * (7 + k) * p * q + (5 + k) * ((ak - bk) ^ 2 + S) ≤
      2 * (5 + k) := by
  set U := 1 - p - ak
  set V := 1 - q - bk
  set T := 2 - p - q - (5 + k) * (ak + bk)
  set hp' := (ak + bk) - p
  have hd1_nn : 0 ≤ 5 + k := by linarith
  have h1 : (5 + k) * S ≤ (5 + k) * (U ^ 2 + V ^ 2) := mul_le_mul_of_nonneg_left hS hd1_nn
  have hid : 2 * (5 + k) -
      ((5 + k) * (p ^ 2 + q ^ 2) + 2 * (7 + k) * p * q +
        (5 + k) * ((ak - bk) ^ 2 + (U ^ 2 + V ^ 2))) =
      21 * ak * bk + ak * V + (9 / 2) * ak * T + (25 / 2) * ak * hp' + (5 / 4) * ak * k +
        (9 / 2) * bk * q + 10 * bk * V + (3 / 2) * p * U + (17 / 2) * p * V +
        (17 / 2) * p * hp' + 10 * q * V + (11 / 2) * q * hp' + (19 / 4) * ak * bk * k +
        (5 / 2) * ak * hp' * k + (5 / 4) * bk * q * k + (5 / 4) * bk * V * k +
        (3 / 4) * p * U * k + 2 * p * V * k + (5 / 4) * p * hp' * k + 2 * q * V * k +
        (3 / 4) * q * hp' * k + (3 / 4) * V * hp' * k := by
    dsimp only [U, V, T, hp']; ring
  have hnn : (0 : ℝ) ≤ 2 * (5 + k) -
      ((5 + k) * (p ^ 2 + q ^ 2) + 2 * (7 + k) * p * q +
        (5 + k) * ((ak - bk) ^ 2 + (U ^ 2 + V ^ 2))) := by
    rw [hid]; positivity
  linarith

private theorem simplex_diam_alg_d5plus_B_one_side {k ak bk p q : ℝ}
    (hk : 0 ≤ k) (hak : 0 ≤ ak) (hbk : 0 ≤ bk) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hU : 0 ≤ 1 - p - ak) (hV : 0 ≤ 1 - q - bk) (hhpq : 0 ≤ p + q - 1)
    (hT : 0 ≤ 2 - p - q - (4 + k) * (ak + bk))
    (hhp : 0 ≤ p - (ak + bk)) (hhq : 0 ≤ q - (ak + bk))
    (hMc_U : 2 - p - q - (3 + k) * (ak + bk) ≤ 1 - p - ak)
    (hV_Mc : 1 - q - bk ≤ 2 - p - q - (3 + k) * (ak + bk)) :
    let d1 := 4 + k
    let m := ak + bk
    let D := ak - bk
    let U := 1 - p - ak
    let V := 1 - q - bk
    let Mc := 2 - p - q - (3 + k) * m
    (d1 * p + ak) ^ 2 + (d1 * q + bk) ^ 2 + d1 ^ 2 * (Mc * U + V ^ 2) +
      2 * d1 * D * (q - p - D) + (d1 - 1) * D ^ 2 ≤
      2 * (d1 - (71 / 100 : ℝ) * d1 * m - (1 / 3 : ℝ) * m) ^ 2 := by
  intro d1 m D U V Mc
  set T := 2 - p - q - d1 * m
  set hpq := p + q - 1
  set hp' := p - m
  set hq' := q - m
  set hU' := U - Mc
  set hV' := Mc - V
  have hMc_eq : Mc = T + m := by dsimp [Mc, T, d1]; ring
  have hMc_nn : 0 ≤ Mc := hMc_eq ▸ add_nonneg hT (add_nonneg hak hbk)
  have hU'_nn : 0 ≤ hU' := sub_nonneg.mpr hMc_U
  have hV'_nn : 0 ≤ hV' := sub_nonneg.mpr hV_Mc
  have hid : 2 * (d1 - (71 / 100 : ℝ) * d1 * m - (1 / 3 : ℝ) * m) ^ 2 -
      ((d1 * p + ak) ^ 2 + (d1 * q + bk) ^ 2 + d1 ^ 2 * (Mc * U + V ^ 2) +
        2 * d1 * D * (q - p - D) + (d1 - 1) * D ^ 2) =
      15 * ak * hp' + (14029 / 13125) * ak * T + 15 * bk * q + (433 / 225) * bk * U +
        (1152973 / 2551500) * bk * k + (2717 / 180) * p * U + (8399 / 78750) * p * T +
        (2683 / 300) * p * hV' + (588176 / 39375) * q * V + (8298 / 4375) * U * V +
        (77657 / 39375) * U * hU' + (716623 / 78750) * V * hq' +
        (9618493 / 25515000) * V * k + (309313 / 39375) * hpq * T +
        (8399 / 78750) * Mc * hU' + (111519557 / 25515000) * hU' * k +
        (38882339 / 12757500) * ak * bk * k + (28500421 / 4252500) * ak * hp' * k +
        (1990663 / 455625) * ak * hV' * k + (5695457 / 911250) * bk * q * k +
        (298820371 / 25515000) * p * U * k + (100924231 / 25515000) * p * Mc * k +
        (85460573 / 6378750) * q * V * k + (28734991 / 8505000) * U * hU' * k +
        (80767 / 35000) * V * hq' * k + (30661 / 2126250) * hpq * T * k +
        (4063733 / 12757500) * hpq * Mc * k + (36179 / 945000) * hU' * hU' * k +
        (3599287 / 2551500) * ak * bk * k * k + (228611 / 2835000) * ak * p * k * k +
        (2730533 / 12757500) * ak * hp' * k * k + (1503713 / 5103000) * ak * k * k * k +
        (1503713 / 5103000) * bk * hq' * k * k + (1503713 / 5103000) * bk * k * k * k +
        (5002291 / 3645000) * p * U * k * k + (4247699 / 12757500) * p * T * k * k +
        (1898287 / 1701000) * q * V * k * k + (3599287 / 5103000) * U * hU' * k * k +
        (1503713 / 2551500) * V * hq' * k * k + (1503713 / 5103000) * V * hV' * k * k +
        (1503713 / 5103000) * hpq * T * k * k + (4247699 / 12757500) * hp' * hU' * k * k := by
    dsimp only [d1, m, D, U, V, Mc, T, hpq, hp', hq', hU', hV']; ring
  have hnn : (0 : ℝ) ≤ 2 * (d1 - (71 / 100 : ℝ) * d1 * m - (1 / 3 : ℝ) * m) ^ 2 -
      ((d1 * p + ak) ^ 2 + (d1 * q + bk) ^ 2 + d1 ^ 2 * (Mc * U + V ^ 2) +
        2 * d1 * D * (q - p - D) + (d1 - 1) * D ^ 2) := by
    rw [hid]; positivity
  linarith

private theorem simplex_diam_alg_d5plus_B {k ak bk p q S : ℝ}
    (hk : 0 ≤ k) (hak : 0 ≤ ak) (hbk : 0 ≤ bk) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hU : 0 ≤ 1 - p - ak) (hV : 0 ≤ 1 - q - bk) (hhpq : 0 ≤ p + q - 1)
    (hT : 0 ≤ 2 - p - q - (4 + k) * (ak + bk))
    (hhp : 0 ≤ p - (ak + bk)) (hhq : 0 ≤ q - (ak + bk))
    (hS : S ≤ min (1 - p - ak) (2 - p - q - (3 + k) * (ak + bk)) * (1 - p - ak) +
      min (1 - q - bk) (2 - p - q - (3 + k) * (ak + bk)) * (1 - q - bk)) :
    let d1 := 4 + k
    let m := ak + bk
    let D := ak - bk
    (d1 * p + ak) ^ 2 + (d1 * q + bk) ^ 2 + d1 ^ 2 * S +
      2 * d1 * D * (q - p - D) + (d1 - 1) * D ^ 2 ≤
      2 * (d1 - (71 / 100 : ℝ) * d1 * m - (1 / 3 : ℝ) * m) ^ 2 := by
  intro d1 m D
  set U := 1 - p - ak
  set V := 1 - q - bk
  set T := 2 - p - q - d1 * m
  set Mc := 2 - p - q - (3 + k) * m
  set hpq := p + q - 1
  have hMc_eq : Mc = T + m := by dsimp [Mc, T, d1]; ring
  have hMc_nn : 0 ≤ Mc := hMc_eq ▸ add_nonneg hT (add_nonneg hak hbk)
  have hd1_sq : 0 ≤ d1 ^ 2 := sq_nonneg d1
  rcases le_total U Mc with hU_le | hMc_U <;> rcases le_total V Mc with hV_le | hMc_V
  · rw [min_eq_left hU_le, min_eq_left hV_le] at hS
    have hS' : d1 ^ 2 * S ≤ d1 ^ 2 * (U ^ 2 + V ^ 2) :=
      mul_le_mul_of_nonneg_left (by simpa [sq] using hS) hd1_sq
    set hU' := Mc - U; set hV' := Mc - V
    have hU'_nn : 0 ≤ hU' := sub_nonneg.mpr hU_le
    have hV'_nn : 0 ≤ hV' := sub_nonneg.mpr hV_le
    have hid : 2 * (d1 - (71 / 100 : ℝ) * d1 * m - (1 / 3 : ℝ) * m) ^ 2 -
        ((d1 * p + ak) ^ 2 + (d1 * q + bk) ^ 2 + d1 ^ 2 * (U ^ 2 + V ^ 2) +
          2 * d1 * D * (q - p - D) + (d1 - 1) * D ^ 2) =
        (780902 / 118125) * ak * bk + (1381424 / 118125) * ak * p +
          (1381424 / 118125) * bk * q + (441514 / 23625) * p * U +
          (1136006 / 118125) * p * hV' + (441514 / 23625) * q * V +
          (1136006 / 118125) * q * hU' + (436424 / 118125) * U * hpq +
          (47506 / 13125) * U * hU' + (436424 / 118125) * V * hpq +
          (47506 / 13125) * V * hV' + (3548 / 23625) * hU' * hV' +
          (82031 / 11250) * ak * bk * k + (484 / 75) * ak * p * k +
          (40931 / 22500) * ak * q * k + (1561327 / 945000) * ak * U * k +
          (429097 / 472500) * ak * hpq * k + (398771 / 945000) * ak * k * hV' +
          (40931 / 22500) * bk * p * k + (442 / 75) * bk * q * k +
          (1561327 / 945000) * bk * V * k + (693697 / 472500) * bk * hpq * k +
          (398771 / 945000) * bk * k * hU' + 16 * p * U * k + (386 / 25) * q * V * k +
          (7 / 25) * U * k * hU' + (14 / 25) * V * hpq * k + (7 / 25) * V * k * hV' +
          2 * ak * bk * k * k + (7 / 25) * ak * k * k * k + (7 / 25) * ak * k * k * hU' +
          (7 / 25) * bk * k * k * k + (7 / 25) * bk * k * k * hV' +
          (43 / 25) * p * U * k * k + (43 / 25) * q * V * k * k +
          (7 / 25) * U * k * k * hU' + (7 / 25) * V * k * k * hV' +
          (7 / 25) * hpq * T * k * k := by
      dsimp only [d1, m, D, U, V, Mc, T, hpq, hU', hV']; ring
    have hnn : (0 : ℝ) ≤ 2 * (d1 - (71 / 100 : ℝ) * d1 * m - (1 / 3 : ℝ) * m) ^ 2 -
        ((d1 * p + ak) ^ 2 + (d1 * q + bk) ^ 2 + d1 ^ 2 * (U ^ 2 + V ^ 2) +
          2 * d1 * D * (q - p - D) + (d1 - 1) * D ^ 2) := by
      rw [hid]; positivity
    linarith
  · -- Symmetric `(U ≤ Mc, Mc ≤ V)` deduced by swapping `(ak, p)` and `(bk, q)`:
    rw [min_eq_left hU_le, min_eq_right hMc_V] at hS
    have hS' : d1 ^ 2 * S ≤ d1 ^ 2 * (Mc * V + U ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [show U * U = U ^ 2 by ring]) hd1_sq
    have hsym := simplex_diam_alg_d5plus_B_one_side hk hbk hak hq hp hV hU
      (by linarith : 0 ≤ q + p - 1) (by linarith : 0 ≤ 2 - q - p - (4 + k) * (bk + ak))
      (by linarith : 0 ≤ q - (bk + ak)) (by linarith : 0 ≤ p - (bk + ak))
      (by linarith : 2 - q - p - (3 + k) * (bk + ak) ≤ 1 - q - bk)
      (by linarith : 1 - p - ak ≤ 2 - q - p - (3 + k) * (bk + ak))
    dsimp only at hsym
    have heq_lhs :
        (d1 * q + bk) ^ 2 + (d1 * p + ak) ^ 2 +
          d1 ^ 2 * ((2 - q - p - (3 + k) * (bk + ak)) * V + U ^ 2) +
          2 * d1 * (bk - ak) * (p - q - (bk - ak)) + (d1 - 1) * (bk - ak) ^ 2 =
        (d1 * p + ak) ^ 2 + (d1 * q + bk) ^ 2 + d1 ^ 2 * (Mc * V + U ^ 2) +
          2 * d1 * D * (q - p - D) + (d1 - 1) * D ^ 2 := by
      dsimp only [d1, m, D, U, V, Mc]; ring
    have heq_rhs :
        2 * (d1 - (71 / 100 : ℝ) * d1 * (bk + ak) - (1 / 3 : ℝ) * (bk + ak)) ^ 2 =
        2 * (d1 - (71 / 100 : ℝ) * d1 * m - (1 / 3 : ℝ) * m) ^ 2 := by
      dsimp only [m]; ring
    linarith
  · rw [min_eq_right hMc_U, min_eq_left hV_le] at hS
    have hS' : d1 ^ 2 * S ≤ d1 ^ 2 * (Mc * U + V ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [show V * V = V ^ 2 by ring]) hd1_sq
    have hmain := simplex_diam_alg_d5plus_B_one_side hk hak hbk hp hq hU hV hhpq hT hhp hhq
      hMc_U hV_le
    dsimp only at hmain
    linarith
  · rw [min_eq_right hMc_U, min_eq_right hMc_V] at hS
    have hS' : d1 ^ 2 * S ≤ d1 ^ 2 * (Mc * U + Mc * V) :=
      mul_le_mul_of_nonneg_left hS hd1_sq
    set hU' := U - Mc; set hV' := V - Mc
    have hU'_nn : 0 ≤ hU' := sub_nonneg.mpr hMc_U
    have hV'_nn : 0 ≤ hV' := sub_nonneg.mpr hMc_V
    have hid : 2 * (d1 - (71 / 100 : ℝ) * d1 * m - (1 / 3 : ℝ) * m) ^ 2 -
        ((d1 * p + ak) ^ 2 + (d1 * q + bk) ^ 2 + d1 ^ 2 * (Mc * U + Mc * V) +
          2 * d1 * D * (q - p - D) + (d1 - 1) * D ^ 2) =
        (423379 / 191250) * T + 15 * ak * p + (2787077 / 382500) * ak * hV' + 15 * bk * q +
          (758359 / 382500) * bk * U + (2787077 / 382500) * bk * hU' +
          (501422 / 31875) * p * U + (6775423 / 382500) * q * V +
          (224209 / 95625) * U * hpq + (552487 / 765000) * U * hU' +
          (46159 / 127500) * V * hpq + (7154549 / 1530000) * V * k +
          (552487 / 765000) * V * hV' + (746557 / 63750) * hpq * T +
          (423379 / 191250) * T * hU' + (423379 / 191250) * T * hV' +
          (129 / 25) * k * hU' + (740251 / 1530000) * k * hV' + 8 * ak * p * k +
          8 * bk * q * k + (10885939 / 1020000) * p * U * k +
          (685939 / 1020000) * p * V * k + (685939 / 1020000) * q * U * k +
          (10885939 / 1020000) * q * V * k + 2 * U * k * hU' + 2 * V * k * hV' +
          (3931217 / 765000) * hpq * T * k + (115463 / 612000) * T * k * hU' +
          (115463 / 612000) * T * k * hV' + (843959 / 612000) * ak * bk * k * k +
          (380041 / 1224000) * ak * p * k * k + (380041 / 1224000) * ak * k * k * k +
          (380041 / 1224000) * bk * q * k * k + (380041 / 1224000) * bk * k * k * k +
          (1354061 / 1020000) * p * U * k * k + (903187 / 3060000) * p * T * k * k +
          (2215429 / 6120000) * p * k * k * hU' + (1354061 / 1020000) * q * V * k * k +
          (903187 / 3060000) * q * T * k * k + (2215429 / 6120000) * q * k * k * hV' +
          (81811 / 1224000) * U * T * k * k + (843959 / 1224000) * U * k * k * hU' +
          (81811 / 1224000) * V * T * k * k + (843959 / 1224000) * V * k * k * hV' +
          (60407 / 136000) * hpq * T * k * k := by
      dsimp only [d1, m, D, U, V, Mc, T, hpq, hU', hV']; ring
    have hnn : (0 : ℝ) ≤ 2 * (d1 - (71 / 100 : ℝ) * d1 * m - (1 / 3 : ℝ) * m) ^ 2 -
        ((d1 * p + ak) ^ 2 + (d1 * q + bk) ^ 2 + d1 ^ 2 * (Mc * U + Mc * V) +
          2 * d1 * D * (q - p - D) + (d1 - 1) * D ^ 2) := by
      rw [hid]; positivity
    linarith

/-- Path 1 (`d01`) ridge-crossing upper bound between two facets `F_{i₀}` and `F_{i₁}` (`i₀ ≠ i₁`)
of `regularSimplex d hd` when `0 < p + q`. -/
theorem regularSimplex_d01_dist_le {d : ℕ} (hd : 3 ≤ d)
    {i₀ i₁ : Fin (d + 1)} (hij : i₀ ≠ i₁)
    (x y : BoundaryPoint (regularSimplex d hd))
    (hxF₀ : x.val ∈ (regSimplexFacet d hd i₀).carrier)
    (hyF₁ : y.val ∈ (regSimplexFacet d hd i₁).carrier)
    (hpq_pos : 0 < regBary d i₁ x.val + regBary d i₀ y.val) :
    dist x y ≤ Real.sqrt ((1 / 2 : ℝ) *
      ((regBary d i₁ x.val) ^ 2 + (regBary d i₀ y.val) ^ 2 +
        2 * (((d : ℝ) + 1) / ((d : ℝ) - 1)) * (regBary d i₁ x.val) * (regBary d i₀ y.val) +
        ∑ j ∈ (Finset.univ.erase i₀).erase i₁,
          (regBary d j x.val - regBary d j y.val) ^ 2)) := by
  let P := regularSimplex d hd
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := Nat.cast_le.mpr hd
    linarith
  let α : Fin (d + 1) → ℝ := fun m ↦ regBary d m x.val
  let β : Fin (d + 1) → ℝ := fun m ↦ regBary d m y.val
  obtain ⟨hxP, hα0⟩ := (mem_regSimplexFacet_iff hd i₀ x.val).mp hxF₀
  obtain ⟨hyP, hβ1⟩ := (mem_regSimplexFacet_iff hd i₁ y.val).mp hyF₁
  change α i₀ = 0 at hα0
  change β i₁ = 0 at hβ1
  have hα_nn : ∀ m, 0 ≤ α m := (mem_convexHull_regSimplexVert_iff hd1 x.val).mp hxP
  have hβ_nn : ∀ m, 0 ≤ β m := (mem_convexHull_regSimplexVert_iff hd1 y.val).mp hyP
  have hα_sum1 : ∑ m, α m = 1 := sum_regBary_eq_one hd1 x.val
  have hβ_sum1 : ∑ m, β m = 1 := sum_regBary_eq_one hd1 y.val
  let R_idx : Finset (Fin (d + 1)) := (Finset.univ.erase i₀).erase i₁
  have hi₁_er : i₁ ∈ Finset.univ.erase i₀ :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ i₁⟩
  have hR_card : (R_idx.card : ℝ) = (d : ℝ) - 1 := by
    dsimp only [R_idx]
    rw [Finset.card_erase_of_mem hi₁_er, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, Nat.cast_sub hd1, Nat.cast_one]
  set p : ℝ := α i₁
  set q : ℝ := β i₀
  have hp_nn : 0 ≤ p := hα_nn i₁
  have hq_nn : 0 ≤ q := hβ_nn i₀
  change 0 < p + q at hpq_pos
  have hsum_α_R : ∑ j ∈ R_idx, α j = 1 - p := by
    have htot := hα_sum1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hα0, zero_add,
      ← Finset.add_sum_erase _ _ hi₁_er] at htot
    dsimp only [R_idx, p] at *; linarith
  have hsum_β_R : ∑ j ∈ R_idx, β j = 1 - q := by
    have hij_er : i₀ ∈ Finset.univ.erase i₁ :=
      Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i₀⟩
    have hR_eq : R_idx = (Finset.univ.erase i₁).erase i₀ := by
      ext j; simp [R_idx, and_comm]
    have htot := hβ_sum1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁), hβ1, zero_add,
      ← Finset.add_sum_erase _ _ hij_er, ← hR_eq] at htot
    dsimp only [q] at *; linarith
  set S_all : ℝ := ∑ j ∈ R_idx, (α j - β j) ^ 2
  have hS_all_nn : 0 ≤ S_all := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hd01_sq_nn : 0 ≤ (1 / 2 : ℝ) *
      (p ^ 2 + q ^ 2 + 2 * (((d : ℝ) + 1) / ((d : ℝ) - 1)) * p * q + S_all) := by positivity
  let γ : Fin (d + 1) → ℝ := fun j ↦
    if j ∈ R_idx then
      (q * α j + p * β j + 2 * p * q / ((d : ℝ) - 1)) / (p + q)
    else 0
  have hγ_nn : ∀ j, 0 ≤ γ j := fun j ↦ by
    dsimp only [γ]; split_ifs with hj
    · have := hα_nn j; have := hβ_nn j; exact div_nonneg (by positivity) hpq_pos.le
    · exact le_rfl
  have hγ_sum1 : ∑ j, γ j = 1 := by
    dsimp only [γ]
    rw [← Finset.sum_filter, Finset.filter_univ_mem, ← Finset.sum_div,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum_α_R, hsum_β_R, Finset.sum_const, nsmul_eq_mul, hR_card]
    field_simp [hpq_pos.ne', hd1_pos.ne']; ring
  let z_val : Euc d := ∑ j, γ j • regSimplexVert d j
  have hz_P : z_val ∈ P.carrier :=
    (convex_convexHull ℝ _).sum_mem (fun j _ ↦ hγ_nn j) hγ_sum1
      fun j _ ↦ subset_convexHull ℝ _ ⟨j, rfl⟩
  have hz_bary : ∀ j, regBary d j z_val = γ j := regBary_combination hd1 hγ_sum1
  have hi₀_not : i₀ ∉ R_idx := fun h ↦
    (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
  have hi₁_not : i₁ ∉ R_idx := fun h ↦ (Finset.mem_erase.mp h).1 rfl
  have hz_F₀ : z_val ∈ (regSimplexFacet d hd i₀).carrier :=
    (mem_regSimplexFacet_iff hd i₀ z_val).mpr ⟨hz_P, by rw [hz_bary]; exact ite_eq_right hi₀_not⟩
  have hz_F₁ : z_val ∈ (regSimplexFacet d hd i₁).carrier :=
    (mem_regSimplexFacet_iff hd i₁ z_val).mpr ⟨hz_P, by rw [hz_bary]; exact ite_eq_right hi₁_not⟩
  let z_bp : BoundaryPoint P := ⟨z_val, (regSimplexFacet d hd i₀).subset_frontier hz_F₀⟩
  have htri : dist x y ≤ ‖x.val - z_val‖ + ‖z_val - y.val‖ := by
    calc dist x y ≤ dist x z_bp + dist z_bp y := dist_triangle x z_bp y
      _ = ‖x.val - z_val‖ + ‖z_val - y.val‖ := by
          rw [facet_segment_boundaryDist_eq_norm P hd2 (regSimplexFacet d hd i₀) hxF₀ hz_F₀,
            facet_segment_boundaryDist_eq_norm P hd2 (regSimplexFacet d hd i₁) hz_F₁ hyF₁]
  set D01 := Real.sqrt ((1 / 2 : ℝ) *
    (p ^ 2 + q ^ 2 + 2 * (((d : ℝ) + 1) / ((d : ℝ) - 1)) * p * q + S_all))
  have hxz_sq : ‖x.val - z_val‖ ^ 2 = (p / (p + q)) ^ 2 * D01 ^ 2 := by
    have hdiff : x.val - z_val = ∑ j, (α j - γ j) • regSimplexVert d j := by
      dsimp only [α, z_val]; simp_rw [sub_smul, Finset.sum_sub_distrib, sum_regBary_smul_eq hd1]
    have hs0 : ∑ j, (α j - γ j) = 0 := by
      rw [Finset.sum_sub_distrib, hα_sum1, hγ_sum1, sub_self]
    rw [hdiff, norm_sq_sum_regSimplexVert_of_sum_zero hd1 hs0, Real.sq_sqrt hd01_sq_nn,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ← Finset.add_sum_erase _ _ hi₁_er]
    have h0 : α i₀ - γ i₀ = 0 := by simp [α, hα0, γ, hi₀_not]
    have h1 : α i₁ - γ i₁ = p := by simp [α, p, γ, hi₁_not]
    have hR_term : ∀ j ∈ R_idx,
        (α j - γ j) ^ 2 =
          (p / (p + q)) ^ 2 *
            ((α j - β j) ^ 2 - (4 * q / ((d : ℝ) - 1)) * (α j - β j) +
              4 * q ^ 2 / ((d : ℝ) - 1) ^ 2) := by
      intro j hj; dsimp only [γ]; rw [ite_eq_left hj]; field_simp [hpq_pos.ne', hd1_pos.ne']; ring
    change (1 / 2 : ℝ) * ((α i₀ - γ i₀) ^ 2 + ((α i₁ - γ i₁) ^ 2 +
      ∑ j ∈ R_idx, (α j - γ j) ^ 2)) = _
    rw [h0, h1, Finset.sum_congr rfl hR_term, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hsum_α_R, hsum_β_R, Finset.sum_const, nsmul_eq_mul, hR_card]
    dsimp only [S_all]; field_simp [hpq_pos.ne', hd1_pos.ne']; ring
  have hzy_sq : ‖z_val - y.val‖ ^ 2 = (q / (p + q)) ^ 2 * D01 ^ 2 := by
    have hdiff : z_val - y.val = ∑ j, (γ j - β j) • regSimplexVert d j := by
      dsimp only [β, z_val]; simp_rw [sub_smul, Finset.sum_sub_distrib, sum_regBary_smul_eq hd1]
    have hs0 : ∑ j, (γ j - β j) = 0 := by
      rw [Finset.sum_sub_distrib, hγ_sum1, hβ_sum1, sub_self]
    rw [hdiff, norm_sq_sum_regSimplexVert_of_sum_zero hd1 hs0, Real.sq_sqrt hd01_sq_nn,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), ← Finset.add_sum_erase _ _ hi₁_er]
    have h0 : γ i₀ - β i₀ = -q := by simp [β, q, γ, hi₀_not]
    have h1 : γ i₁ - β i₁ = 0 := by simp [β, hβ1, γ, hi₁_not]
    have hR_term : ∀ j ∈ R_idx,
        (γ j - β j) ^ 2 =
          (q / (p + q)) ^ 2 *
            ((α j - β j) ^ 2 + (4 * p / ((d : ℝ) - 1)) * (α j - β j) +
              4 * p ^ 2 / ((d : ℝ) - 1) ^ 2) := by
      intro j hj; dsimp only [γ]; rw [ite_eq_left hj]; field_simp [hpq_pos.ne', hd1_pos.ne']; ring
    change (1 / 2 : ℝ) * ((γ i₀ - β i₀) ^ 2 + ((γ i₁ - β i₁) ^ 2 +
      ∑ j ∈ R_idx, (γ j - β j) ^ 2)) = _
    rw [h0, h1, Finset.sum_congr rfl hR_term, ← Finset.mul_sum,
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hsum_α_R, hsum_β_R, Finset.sum_const, nsmul_eq_mul, hR_card]
    dsimp only [S_all]; field_simp [hpq_pos.ne', hd1_pos.ne']; ring
  have hxz : ‖x.val - z_val‖ = (p / (p + q)) * D01 :=
    (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (div_nonneg hp_nn hpq_pos.le) (Real.sqrt_nonneg _))).mp
      (by rw [hxz_sq, mul_pow])
  have hzy : ‖z_val - y.val‖ = (q / (p + q)) * D01 :=
    (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (div_nonneg hq_nn hpq_pos.le) (Real.sqrt_nonneg _))).mp
      (by rw [hzy_sq, mul_pow])
  refine htri.trans_eq ?_
  rw [hxz, hzy, ← add_mul, ← add_div, div_self hpq_pos.ne', one_mul]

/-- Path 2 (`dk`) three-facet detour upper bound via an intermediate facet `F_{k_min}`
(`k_min ∉ {i₀, i₁}`) of `regularSimplex d hd`. -/
theorem regularSimplex_dk_dist_le {d : ℕ} (hd : 3 ≤ d)
    {i₀ i₁ k_min : Fin (d + 1)} (hij : i₀ ≠ i₁)
    (hk_mem : k_min ∈ (Finset.univ.erase i₀).erase i₁)
    (x y : BoundaryPoint (regularSimplex d hd))
    (hxF₀ : x.val ∈ (regSimplexFacet d hd i₀).carrier)
    (hyF₁ : y.val ∈ (regSimplexFacet d hd i₁).carrier) :
    let p := regBary d i₁ x.val
    let q := regBary d i₀ y.val
    let ak := regBary d k_min x.val
    let bk := regBary d k_min y.val
    let D := ak - bk
    let S_rem := ∑ j ∈ ((Finset.univ.erase i₀).erase i₁).erase k_min,
      (regBary d j x.val - regBary d j y.val) ^ 2
    let z_sq := (1 / 2 : ℝ) *
      ((p + ak / ((d : ℝ) - 1)) ^ 2 + (q + bk / ((d : ℝ) - 1)) ^ 2 + S_rem +
        2 * (D / ((d : ℝ) - 1)) * (q - p - D) +
        ((d : ℝ) - 2) * (D / ((d : ℝ) - 1)) ^ 2)
    0 ≤ z_sq ∧
      dist x y ≤ Real.sqrt z_sq + (ak + bk) * Real.sqrt ((d : ℝ) / (2 * ((d : ℝ) - 1))) := by
  intro p q ak bk D S_rem z_sq
  let P := regularSimplex d hd
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := Nat.cast_le.mpr hd
    linarith
  let α : Fin (d + 1) → ℝ := fun m ↦ regBary d m x.val
  let β : Fin (d + 1) → ℝ := fun m ↦ regBary d m y.val
  obtain ⟨hxP, hα0⟩ := (mem_regSimplexFacet_iff hd i₀ x.val).mp hxF₀
  obtain ⟨hyP, hβ1⟩ := (mem_regSimplexFacet_iff hd i₁ y.val).mp hyF₁
  change α i₀ = 0 at hα0
  change β i₁ = 0 at hβ1
  have hα_nn : ∀ m, 0 ≤ α m := (mem_convexHull_regSimplexVert_iff hd1 x.val).mp hxP
  have hβ_nn : ∀ m, 0 ≤ β m := (mem_convexHull_regSimplexVert_iff hd1 y.val).mp hyP
  have hα_sum1 : ∑ m, α m = 1 := sum_regBary_eq_one hd1 x.val
  have hβ_sum1 : ∑ m, β m = 1 := sum_regBary_eq_one hd1 y.val
  let R_idx : Finset (Fin (d + 1)) := (Finset.univ.erase i₀).erase i₁
  have hi₁_er : i₁ ∈ Finset.univ.erase i₀ :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ i₁⟩
  have hR_card : R_idx.card = d - 1 := by
    dsimp only [R_idx]
    rw [Finset.card_erase_of_mem hi₁_er, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hak_nn : 0 ≤ ak := hα_nn k_min
  have hbk_nn : 0 ≤ bk := hβ_nn k_min
  have hsum_α_R : ∑ j ∈ R_idx, α j = 1 - p := by
    have htot := hα_sum1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hα0, zero_add,
      ← Finset.add_sum_erase _ _ hi₁_er] at htot
    dsimp only [R_idx, p, α] at htot ⊢; linarith
  have hsum_β_R : ∑ j ∈ R_idx, β j = 1 - q := by
    have hij_er : i₀ ∈ Finset.univ.erase i₁ :=
      Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i₀⟩
    have hR_eq : R_idx = (Finset.univ.erase i₁).erase i₀ := by ext j; simp [R_idx, and_comm]
    have htot := hβ_sum1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁), hβ1, zero_add,
      ← Finset.add_sum_erase _ _ hij_er, ← hR_eq] at htot
    dsimp only [q, β] at htot ⊢; linarith
  have hki₀ : k_min ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk_mem).2).1
  have hki₁ : k_min ≠ i₁ := (Finset.mem_erase.mp hk_mem).1
  let γ₁ : Fin (d + 1) → ℝ := fun j ↦
    if j = i₀ ∨ j = k_min then 0 else α j + ak / ((d : ℝ) - 1)
  let γ₂ : Fin (d + 1) → ℝ := fun j ↦
    if j = i₁ ∨ j = k_min then 0 else β j + bk / ((d : ℝ) - 1)
  have hγ₁_nn : ∀ j, 0 ≤ γ₁ j := fun j ↦ by
    dsimp only [γ₁]; split_ifs
    · exact le_rfl
    · have := hα_nn j; positivity
  have hγ₂_nn : ∀ j, 0 ≤ γ₂ j := fun j ↦ by
    dsimp only [γ₂]; split_ifs
    · exact le_rfl
    · have := hβ_nn j; positivity
  have hR_er_card : ((R_idx.erase k_min).card : ℝ) = (d : ℝ) - 2 := by
    rw [Finset.card_erase_of_mem hk_mem, hR_card, show d - 1 - 1 = d - 2 by omega,
      Nat.cast_sub hd2, Nat.cast_ofNat]
  have hγ₁_sum1 : ∑ j, γ₁ j = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ hi₁_er, ← Finset.add_sum_erase _ _ hk_mem]
    have h0 : γ₁ i₀ = 0 := by simp [γ₁]
    have h1 : γ₁ i₁ = p + ak / ((d : ℝ) - 1) := by
      dsimp only [γ₁, p, α]; exact ite_eq_right (fun h ↦ h.elim hij.symm hki₁.symm)
    have hk0 : γ₁ k_min = 0 := by simp [γ₁]
    have hrest : ∀ j ∈ R_idx.erase k_min, γ₁ j = α j + ak / ((d : ℝ) - 1) := by
      intro j hj
      have hjk : j ≠ k_min := (Finset.mem_erase.mp hj).1
      have hj₀ : j ≠ i₀ :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
      simp [γ₁, hj₀, hjk]
    change γ₁ i₀ + (γ₁ i₁ + (γ₁ k_min + ∑ j ∈ R_idx.erase k_min, γ₁ j)) = 1
    rw [h0, h1, hk0, Finset.sum_congr rfl hrest, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, hR_er_card]
    have hsum_er_α : ∑ j ∈ R_idx.erase k_min, α j = 1 - p - ak := by
      have := Finset.add_sum_erase R_idx α hk_mem
      rw [hsum_α_R] at this; dsimp only [ak, α] at this ⊢; linarith
    rw [hsum_er_α]; field_simp [hd1_pos.ne']; ring
  have hγ₂_sum1 : ∑ j, γ₂ j = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ hi₁_er, ← Finset.add_sum_erase _ _ hk_mem]
    have h0 : γ₂ i₀ = q + bk / ((d : ℝ) - 1) := by
      dsimp only [γ₂, q, β]; exact ite_eq_right (fun h ↦ h.elim hij hki₀.symm)
    have h1 : γ₂ i₁ = 0 := by simp [γ₂]
    have hk0 : γ₂ k_min = 0 := by simp [γ₂]
    have hrest : ∀ j ∈ R_idx.erase k_min, γ₂ j = β j + bk / ((d : ℝ) - 1) := by
      intro j hj
      have hjk : j ≠ k_min := (Finset.mem_erase.mp hj).1
      have hj₁ : j ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [γ₂, hj₁, hjk]
    change γ₂ i₀ + (γ₂ i₁ + (γ₂ k_min + ∑ j ∈ R_idx.erase k_min, γ₂ j)) = 1
    rw [h0, h1, hk0, Finset.sum_congr rfl hrest, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, hR_er_card]
    have hsum_er_β : ∑ j ∈ R_idx.erase k_min, β j = 1 - q - bk := by
      have := Finset.add_sum_erase R_idx β hk_mem
      rw [hsum_β_R] at this; dsimp only [bk, β] at this ⊢; linarith
    rw [hsum_er_β]; field_simp [hd1_pos.ne']; ring
  let z₁ : Euc d := ∑ j, γ₁ j • regSimplexVert d j
  let z₂ : Euc d := ∑ j, γ₂ j • regSimplexVert d j
  have hz₁_P : z₁ ∈ P.carrier :=
    (convex_convexHull ℝ _).sum_mem (fun j _ ↦ hγ₁_nn j) hγ₁_sum1
      fun j _ ↦ subset_convexHull ℝ _ ⟨j, rfl⟩
  have hz₂_P : z₂ ∈ P.carrier :=
    (convex_convexHull ℝ _).sum_mem (fun j _ ↦ hγ₂_nn j) hγ₂_sum1
      fun j _ ↦ subset_convexHull ℝ _ ⟨j, rfl⟩
  have hz₁_F₀ : z₁ ∈ (regSimplexFacet d hd i₀).carrier :=
    (mem_regSimplexFacet_iff hd i₀ z₁).mpr ⟨hz₁_P,
      by rw [regBary_combination hd1 hγ₁_sum1]; exact ite_eq_left (Or.inl rfl)⟩
  have hz₁_Fk : z₁ ∈ (regSimplexFacet d hd k_min).carrier :=
    (mem_regSimplexFacet_iff hd k_min z₁).mpr ⟨hz₁_P,
      by rw [regBary_combination hd1 hγ₁_sum1]; exact ite_eq_left (Or.inr rfl)⟩
  have hz₂_Fk : z₂ ∈ (regSimplexFacet d hd k_min).carrier :=
    (mem_regSimplexFacet_iff hd k_min z₂).mpr ⟨hz₂_P,
      by rw [regBary_combination hd1 hγ₂_sum1]; exact ite_eq_left (Or.inr rfl)⟩
  have hz₂_F₁ : z₂ ∈ (regSimplexFacet d hd i₁).carrier :=
    (mem_regSimplexFacet_iff hd i₁ z₂).mpr ⟨hz₂_P,
      by rw [regBary_combination hd1 hγ₂_sum1]; exact ite_eq_left (Or.inl rfl)⟩
  let z₁_bp : BoundaryPoint P := ⟨z₁, (regSimplexFacet d hd k_min).subset_frontier hz₁_Fk⟩
  let z₂_bp : BoundaryPoint P := ⟨z₂, (regSimplexFacet d hd k_min).subset_frontier hz₂_Fk⟩
  have htri3 : dist x y ≤ ‖x.val - z₁‖ + ‖z₁ - z₂‖ + ‖z₂ - y.val‖ := by
    calc dist x y ≤ dist x z₁_bp + dist z₁_bp z₂_bp + dist z₂_bp y := by
          linarith [dist_triangle x z₁_bp y, dist_triangle z₁_bp z₂_bp y]
      _ = ‖x.val - z₁‖ + ‖z₁ - z₂‖ + ‖z₂ - y.val‖ := by
          rw [facet_segment_boundaryDist_eq_norm P hd2 (regSimplexFacet d hd i₀) hxF₀ hz₁_F₀,
            facet_segment_boundaryDist_eq_norm P hd2 (regSimplexFacet d hd k_min) hz₁_Fk hz₂_Fk,
            facet_segment_boundaryDist_eq_norm P hd2 (regSimplexFacet d hd i₁) hz₂_F₁ hyF₁]
  have hxz₁ : ‖x.val - z₁‖ = ak * Real.sqrt ((d : ℝ) / (2 * ((d : ℝ) - 1))) := by
    have hs0 : ∑ j, (α j - γ₁ j) = 0 := by rw [Finset.sum_sub_distrib, hα_sum1, hγ₁_sum1, sub_self]
    have hnsq : ‖x.val - z₁‖ ^ 2 = ak ^ 2 * ((d : ℝ) / (2 * ((d : ℝ) - 1))) := by
      have hdiff : x.val - z₁ = ∑ j, (α j - γ₁ j) • regSimplexVert d j := by
        dsimp only [α, z₁]; simp_rw [sub_smul, Finset.sum_sub_distrib, sum_regBary_smul_eq hd1]
      rw [hdiff, norm_sq_sum_regSimplexVert_of_sum_zero hd1 hs0,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ hi₁_er, ← Finset.add_sum_erase _ _ hk_mem]
      have h0 : α i₀ - γ₁ i₀ = 0 := by simp [α, hα0, γ₁]
      have h1 : α i₁ - γ₁ i₁ = -ak / ((d : ℝ) - 1) := by
        dsimp only [γ₁, p, α]; rw [ite_eq_right (fun h ↦ h.elim hij.symm hki₁.symm)]; ring
      have hk_t : α k_min - γ₁ k_min = ak := by simp [γ₁, ak, α]
      have hrest : ∀ j ∈ R_idx.erase k_min, (α j - γ₁ j) ^ 2 = (ak / ((d : ℝ) - 1)) ^ 2 := by
        intro j hj
        have hjk : j ≠ k_min := (Finset.mem_erase.mp hj).1
        have hj₀ : j ≠ i₀ :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
        simp only [γ₁, hj₀, hjk, or_self, ↓reduceIte]; ring
      change (1 / 2 : ℝ) * ((α i₀ - γ₁ i₀) ^ 2 + ((α i₁ - γ₁ i₁) ^ 2 +
        ((α k_min - γ₁ k_min) ^ 2 + ∑ j ∈ R_idx.erase k_min, (α j - γ₁ j) ^ 2))) = _
      rw [h0, h1, hk_t, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul, hR_er_card]
      field_simp [hd1_pos.ne']; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
      (by rw [hnsq, mul_pow, Real.sq_sqrt (by positivity)])
  have hz₂y : ‖z₂ - y.val‖ = bk * Real.sqrt ((d : ℝ) / (2 * ((d : ℝ) - 1))) := by
    have hs0 : ∑ j, (γ₂ j - β j) = 0 := by rw [Finset.sum_sub_distrib, hγ₂_sum1, hβ_sum1, sub_self]
    have hnsq : ‖z₂ - y.val‖ ^ 2 = bk ^ 2 * ((d : ℝ) / (2 * ((d : ℝ) - 1))) := by
      have hdiff : z₂ - y.val = ∑ j, (γ₂ j - β j) • regSimplexVert d j := by
        dsimp only [β, z₂]; simp_rw [sub_smul, Finset.sum_sub_distrib, sum_regBary_smul_eq hd1]
      rw [hdiff, norm_sq_sum_regSimplexVert_of_sum_zero hd1 hs0,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ hi₁_er, ← Finset.add_sum_erase _ _ hk_mem]
      have h0 : γ₂ i₀ - β i₀ = bk / ((d : ℝ) - 1) := by
        dsimp only [γ₂, q, β]; rw [ite_eq_right (fun h ↦ h.elim hij hki₀.symm)]; ring
      have h1 : γ₂ i₁ - β i₁ = 0 := by simp [β, hβ1, γ₂]
      have hk_t : γ₂ k_min - β k_min = -bk := by simp [γ₂, bk, β]
      have hrest : ∀ j ∈ R_idx.erase k_min, (γ₂ j - β j) ^ 2 = (bk / ((d : ℝ) - 1)) ^ 2 := by
        intro j hj
        have hjk : j ≠ k_min := (Finset.mem_erase.mp hj).1
        have hj₁ : j ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        simp only [γ₂, hj₁, hjk, or_self, ↓reduceIte]; ring
      change (1 / 2 : ℝ) * ((γ₂ i₀ - β i₀) ^ 2 + ((γ₂ i₁ - β i₁) ^ 2 +
        ((γ₂ k_min - β k_min) ^ 2 + ∑ j ∈ R_idx.erase k_min, (γ₂ j - β j) ^ 2))) = _
      rw [h0, h1, hk_t, Finset.sum_congr rfl hrest, Finset.sum_const, nsmul_eq_mul, hR_er_card]
      field_simp [hd1_pos.ne']; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
      (by rw [hnsq, mul_pow, Real.sq_sqrt (by positivity)])
  have hz₁₂_sq : ‖z₁ - z₂‖ ^ 2 = z_sq := by
    have hs0 : ∑ j, (γ₁ j - γ₂ j) = 0 := by
      rw [Finset.sum_sub_distrib, hγ₁_sum1, hγ₂_sum1, sub_self]
    have hdiff : z₁ - z₂ = ∑ j, (γ₁ j - γ₂ j) • regSimplexVert d j := by
      dsimp only [z₁, z₂]; simp_rw [sub_smul, Finset.sum_sub_distrib]
    rw [hdiff, norm_sq_sum_regSimplexVert_of_sum_zero hd1 hs0,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ hi₁_er, ← Finset.add_sum_erase _ _ hk_mem]
    have h0 : γ₁ i₀ - γ₂ i₀ = -(q + bk / ((d : ℝ) - 1)) := by
      dsimp only [γ₁, γ₂, q, β]
      rw [ite_eq_left (Or.inl rfl), ite_eq_right (fun h ↦ h.elim hij hki₀.symm)]; ring
    have h1 : γ₁ i₁ - γ₂ i₁ = p + ak / ((d : ℝ) - 1) := by
      dsimp only [γ₁, γ₂, p, α]
      rw [ite_eq_right (fun h ↦ h.elim hij.symm hki₁.symm), ite_eq_left (Or.inl rfl)]; ring
    have hk_t : γ₁ k_min - γ₂ k_min = 0 := by simp [γ₁, γ₂]
    have hrest : ∀ j ∈ R_idx.erase k_min,
        (γ₁ j - γ₂ j) ^ 2 =
          (α j - β j) ^ 2 + 2 * (D / ((d : ℝ) - 1)) * (α j - β j) +
            (D / ((d : ℝ) - 1)) ^ 2 := by
      intro j hj
      have hjk : j ≠ k_min := (Finset.mem_erase.mp hj).1
      have hj₁ : j ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hj₀ : j ≠ i₀ :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1
      simp only [γ₁, γ₂, hj₀, hj₁, hjk, or_self, ↓reduceIte, D, ak, bk, α, β]; ring
    change (1 / 2 : ℝ) * ((γ₁ i₀ - γ₂ i₀) ^ 2 + ((γ₁ i₁ - γ₂ i₁) ^ 2 +
      ((γ₁ k_min - γ₂ k_min) ^ 2 + ∑ j ∈ R_idx.erase k_min, (γ₁ j - γ₂ j) ^ 2))) = _
    rw [h0, h1, hk_t, Finset.sum_congr rfl hrest, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hR_er_card]
    have hsum_er_diff : ∑ j ∈ R_idx.erase k_min, (α j - β j) = q - p - D := by
      rw [Finset.sum_sub_distrib]
      have ha := Finset.add_sum_erase R_idx α hk_mem
      have hb := Finset.add_sum_erase R_idx β hk_mem
      rw [hsum_α_R] at ha; rw [hsum_β_R] at hb
      dsimp only [D, ak, bk, p, q, α, β] at ha hb ⊢; linarith
    rw [hsum_er_diff]; dsimp only [z_sq, S_rem, R_idx, α, β]; ring
  refine ⟨by rw [← hz₁₂_sq]; exact sq_nonneg _, htri3.trans ?_⟩
  rw [hxz₁, hz₂y, ← Real.sqrt_sq (norm_nonneg (z₁ - z₂)), hz₁₂_sq]
  linarith

/-- Pure real-algebraic completion of the `d ≥ 5`, `1 < p + q` branch of the regular-simplex
two-facet diameter bound (`dist_xy ≤ 1`). Kept free of `ConvexPolytope` terms so `field_simp` and
`nlinarith` elaborate instantaneously. -/
theorem regularSimplex_two_facet_d5plus {d : ℕ} (hd5 : 5 ≤ d)
    {dist_xy p q ak bk S_rem : ℝ}
    (hp_nn : 0 ≤ p) (hq_nn : 0 ≤ q) (hp_le_q : p ≤ q) (hpq_gt1 : 1 < p + q)
    (hak_nn : 0 ≤ ak) (hbk_nn : 0 ≤ bk)
    (hU_nn : 0 ≤ 1 - p - ak) (hV_nn : 0 ≤ 1 - q - bk)
    (hT_nn : 0 ≤ 2 - p - q - ((d : ℝ) - 1) * (ak + bk))
    (hS_rem_uv : S_rem ≤ (1 - p - ak) ^ 2 + (1 - q - bk) ^ 2)
    (hS_rem_cap : S_rem ≤
      min (1 - p - ak) (2 - p - q - ((d : ℝ) - 2) * (ak + bk)) * (1 - p - ak) +
      min (1 - q - bk) (2 - p - q - ((d : ℝ) - 2) * (ak + bk)) * (1 - q - bk))
    (hd01 : dist_xy ≤ Real.sqrt ((1 / 2 : ℝ) *
      (p ^ 2 + q ^ 2 + 2 * (((d : ℝ) + 1) / ((d : ℝ) - 1)) * p * q +
        ((ak - bk) ^ 2 + S_rem))))
    (hdk : dist_xy ≤ Real.sqrt ((1 / 2 : ℝ) *
      ((p + ak / ((d : ℝ) - 1)) ^ 2 + (q + bk / ((d : ℝ) - 1)) ^ 2 + S_rem +
        2 * ((ak - bk) / ((d : ℝ) - 1)) * (q - p - (ak - bk)) +
        ((d : ℝ) - 2) * ((ak - bk) / ((d : ℝ) - 1)) ^ 2)) +
      (ak + bk) * Real.sqrt ((d : ℝ) / (2 * ((d : ℝ) - 1)))) :
    dist_xy ≤ 1 := by
  set m : ℝ := ak + bk
  set D : ℝ := ak - bk
  set k_dim : ℝ := (d : ℝ) - 5
  have hm_nn : 0 ≤ m := add_nonneg hak_nn hbk_nn
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (5 : ℝ) ≤ d := Nat.cast_le.mpr hd5
    linarith
  have hk_nn : 0 ≤ k_dim := by
    have : (5 : ℝ) ≤ d := Nat.cast_le.mpr hd5
    dsimp [k_dim]; linarith
  have hd2_eq : (d : ℝ) - 2 = 3 + k_dim := by dsimp [k_dim]; ring
  rw [hd2_eq] at hS_rem_cap
  by_cases hpm : p ≤ m
  · rcases eq_or_lt_of_le hd5 with rfl | hd_gt5
    · have hk0 : k_dim = 0 := by dsimp [k_dim]; norm_num
      rw [hk0, add_zero] at hS_rem_cap
      have hT5 : 0 ≤ 2 - p - q - 4 * (ak + bk) := by
        linarith [hT_nn, show (((5 : ℕ) : ℝ) - 1) * (ak + bk) = 4 * (ak + bk) by norm_num]
      have halg := simplex_diam_alg_d5_A hak_nn hbk_nn hp_nn hq_nn hU_nn hV_nn
        (sub_nonneg.mpr hpq_gt1.le) hT5 (sub_nonneg.mpr hpm) hS_rem_cap
      refine hd01.trans ?_
      rw [Real.sqrt_le_one,
        show (((5 : ℕ) + 1 : ℝ) / ((5 : ℕ) - 1 : ℝ)) = 3 / 2 by norm_num]
      linarith
    · have hd6 : 6 ≤ d := Nat.succ_le_of_lt hd_gt5
      set k6 : ℝ := (d : ℝ) - 6
      have hk6_nn : 0 ≤ k6 := by
        have : (6 : ℝ) ≤ d := Nat.cast_le.mpr hd6
        dsimp [k6]; linarith
      have halg := simplex_diam_alg_d6plus_A hk6_nn hak_nn hbk_nn hp_nn hq_nn hU_nn hV_nn
        (by dsimp [k6]; linarith) (sub_nonneg.mpr hpm) hS_rem_uv
      refine hd01.trans ?_
      rw [Real.sqrt_le_one]
      have hd1_eq : (d : ℝ) - 1 = 5 + k6 := by dsimp [k6]; ring
      have hd_add1_eq : (d : ℝ) + 1 = 7 + k6 := by dsimp [k6]; ring
      have h5k_pos : 0 < 5 + k6 := by linarith
      have heq : (5 + k6) *
          ((1 / 2 : ℝ) * (p ^ 2 + q ^ 2 +
            2 * ((7 + k6) / (5 + k6)) * p * q + (D ^ 2 + S_rem))) =
          (1 / 2 : ℝ) * ((5 + k6) * (p ^ 2 + q ^ 2) + 2 * (7 + k6) * p * q +
            (5 + k6) * (D ^ 2 + S_rem)) := by
        field_simp [h5k_pos.ne']
      rw [hd1_eq, hd_add1_eq]
      dsimp only [D] at heq
      have hmul_le : (5 + k6) *
          ((1 / 2 : ℝ) * (p ^ 2 + q ^ 2 +
            2 * ((7 + k6) / (5 + k6)) * p * q + ((ak - bk) ^ 2 + S_rem))) ≤
          (5 + k6) * 1 := by
        rw [heq]; linarith [halg]
      exact le_of_mul_le_mul_left hmul_le h5k_pos
  · push Not at hpm
    have hqm : m ≤ q := hpm.le.trans hp_le_q
    have halg := simplex_diam_alg_d5plus_B hk_nn hak_nn hbk_nn hp_nn hq_nn hU_nn hV_nn
      (sub_nonneg.mpr hpq_gt1.le) (by dsimp [k_dim]; linarith)
      (sub_nonneg.mpr hpm.le) (sub_nonneg.mpr hqm) hS_rem_cap
    dsimp only at halg
    have hh_le : Real.sqrt ((d : ℝ) / (2 * ((d : ℝ) - 1))) ≤
        (71 / 100 : ℝ) + 1 / (3 * ((d : ℝ) - 1)) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hd_eq : (d : ℝ) = 5 + k_dim := by dsimp [k_dim]; ring
      have hd1_eq : (d : ℝ) - 1 = 4 + k_dim := by dsimp [k_dim]; ring
      rw [hd1_eq, hd_eq]
      have h4k_pos : 0 < 4 + k_dim := by linarith
      rw [div_le_iff₀ (by positivity)]
      have h300 : ((71 / 100 : ℝ) + 1 / (3 * (4 + k_dim))) * (300 * (4 + k_dim)) =
          952 + 213 * k_dim := by
        field_simp [h4k_pos.ne']; ring
      have hmul_ineq : (300 : ℝ) ^ 2 * (4 + k_dim) * (5 + k_dim) ≤
          (300 : ℝ) ^ 2 * (4 + k_dim) *
            (((71 / 100 : ℝ) + 1 / (3 * (4 + k_dim))) ^ 2 * (2 * (4 + k_dim))) := by
        have hdiff : (300 : ℝ) ^ 2 * (4 + k_dim) *
            (((71 / 100 : ℝ) + 1 / (3 * (4 + k_dim))) ^ 2 * (2 * (4 + k_dim))) -
            (300 : ℝ) ^ 2 * (4 + k_dim) * (5 + k_dim) =
            2 * ((952 + 213 * k_dim) ^ 2 - 45000 * (4 + k_dim) * (5 + k_dim)) := by
          calc (300 : ℝ) ^ 2 * (4 + k_dim) *
                (((71 / 100 : ℝ) + 1 / (3 * (4 + k_dim))) ^ 2 * (2 * (4 + k_dim))) -
                (300 : ℝ) ^ 2 * (4 + k_dim) * (5 + k_dim)
              = 2 * ((((71 / 100 : ℝ) + 1 / (3 * (4 + k_dim))) * (300 * (4 + k_dim))) ^ 2 -
                  45000 * (4 + k_dim) * (5 + k_dim)) := by ring
            _ = 2 * ((952 + 213 * k_dim) ^ 2 - 45000 * (4 + k_dim) * (5 + k_dim)) := by
                rw [h300]
        have hpoly : (952 + 213 * k_dim) ^ 2 - 45000 * (4 + k_dim) * (5 + k_dim) =
            6304 + 552 * k_dim + 369 * k_dim ^ 2 := by ring
        have hnn : 0 ≤ 6304 + 552 * k_dim + 369 * k_dim ^ 2 := by positivity
        linarith
      exact le_of_mul_le_mul_left hmul_ineq (by positivity)
    have hd1_eq : (d : ℝ) - 1 = 4 + k_dim := by dsimp [k_dim]; ring
    have hm_le_quarter : (4 + k_dim) * m ≤ 1 := by
      rw [← hd1_eq]; linarith [hpq_gt1, hT_nn]
    have hrhs_nn : 0 ≤ 1 - ((71 / 100 : ℝ) + 1 / (3 * ((d : ℝ) - 1))) * m := by
      rw [hd1_eq]
      have h12 : 1 / (3 * (4 + k_dim)) ≤ (1 / 12 : ℝ) :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      have hm_coeff : ((71 / 100 : ℝ) + 1 / (3 * (4 + k_dim))) * m ≤
          ((71 / 100 : ℝ) + 1 / 12) * m :=
        mul_le_mul_of_nonneg_right (by linarith) hm_nn
      have hm_le4 : 4 * m ≤ 1 := by
        have h1 : 4 * m ≤ (4 + k_dim) * m := by
          calc 4 * m ≤ 4 * m + k_dim * m := le_add_of_nonneg_right (mul_nonneg hk_nn hm_nn)
            _ = (4 + k_dim) * m := by ring
        linarith [hm_le_quarter]
      linarith
    set z_sq : ℝ := (1 / 2 : ℝ) *
      ((p + ak / ((d : ℝ) - 1)) ^ 2 + (q + bk / ((d : ℝ) - 1)) ^ 2 + S_rem +
        2 * (D / ((d : ℝ) - 1)) * (q - p - D) +
        ((d : ℝ) - 2) * (D / ((d : ℝ) - 1)) ^ 2)
    have hz_le_sq : z_sq ≤ (1 - ((71 / 100 : ℝ) + 1 / (3 * ((d : ℝ) - 1))) * m) ^ 2 := by
      have h2d1 : 2 * ((d : ℝ) - 1) ^ 2 * z_sq =
          ((4 + k_dim) * p + ak) ^ 2 + ((4 + k_dim) * q + bk) ^ 2 +
            (4 + k_dim) ^ 2 * S_rem +
            2 * (4 + k_dim) * D * (q - p - D) + ((4 + k_dim) - 1) * D ^ 2 := by
        dsimp only [z_sq]
        rw [hd1_eq, show (d : ℝ) - 2 = (4 + k_dim) - 1 by dsimp [k_dim]; ring]
        have h4k : 4 + k_dim ≠ 0 := by linarith
        field_simp [h4k]
      have hrhs_eq : 2 * ((d : ℝ) - 1) ^ 2 *
          (1 - ((71 / 100 : ℝ) + 1 / (3 * ((d : ℝ) - 1))) * m) ^ 2 =
          2 * ((4 + k_dim) - (71 / 100 : ℝ) * (4 + k_dim) * m - (1 / 3 : ℝ) * m) ^ 2 := by
        rw [hd1_eq]
        have h4k : 4 + k_dim ≠ 0 := by linarith
        field_simp [h4k]; ring
      have hpos_2d1 : 0 < 2 * ((d : ℝ) - 1) ^ 2 := by positivity
      dsimp only [m, D] at h2d1 hrhs_eq
      have hmul_le : 2 * ((d : ℝ) - 1) ^ 2 * z_sq ≤
          2 * ((d : ℝ) - 1) ^ 2 *
            (1 - ((71 / 100 : ℝ) + 1 / (3 * ((d : ℝ) - 1))) * (ak + bk)) ^ 2 := by
        rw [h2d1, hrhs_eq]; exact halg
      exact le_of_mul_le_mul_left hmul_le hpos_2d1
    refine hdk.trans ?_
    have hsq_rt := Real.sqrt_le_iff.mpr ⟨hrhs_nn, hz_le_sq⟩
    have hm_h := mul_le_mul_of_nonneg_left hh_le hm_nn
    dsimp only [z_sq, m, D] at hsq_rt hm_h
    linarith

/-- Symmetrized two-facet upper bound `dist x y ≤ max 1 ((d + 1) / √(2 d (d - 1)))` on
`regularSimplex d hd` assuming `regBary d i₁ x ≤ regBary d i₀ y`. -/
theorem regularSimplex_two_facet_dist_le_ord {d : ℕ} (hd : 3 ≤ d)
    {i₀ i₁ : Fin (d + 1)} (hij : i₀ ≠ i₁)
    (x y : BoundaryPoint (regularSimplex d hd))
    (hxF₀ : x.val ∈ (regSimplexFacet d hd i₀).carrier)
    (hyF₁ : y.val ∈ (regSimplexFacet d hd i₁).carrier)
    (hp_le_q : regBary d i₁ x.val ≤ regBary d i₀ y.val) :
    dist x y ≤ max 1 (((d : ℝ) + 1) / Real.sqrt (2 * (d : ℝ) * ((d : ℝ) - 1))) := by
  let P := regularSimplex d hd
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := Nat.cast_le.mpr hd
    linarith
  set R_val : ℝ := max 1 (((d : ℝ) + 1) / Real.sqrt (2 * (d : ℝ) * ((d : ℝ) - 1)))
  have hR_ge1 : 1 ≤ R_val := le_max_left _ _
  let α : Fin (d + 1) → ℝ := fun m ↦ regBary d m x.val
  let β : Fin (d + 1) → ℝ := fun m ↦ regBary d m y.val
  obtain ⟨hxP, hα0⟩ := (mem_regSimplexFacet_iff hd i₀ x.val).mp hxF₀
  obtain ⟨hyP, hβ1⟩ := (mem_regSimplexFacet_iff hd i₁ y.val).mp hyF₁
  change α i₀ = 0 at hα0
  change β i₁ = 0 at hβ1
  have hα_nn : ∀ m, 0 ≤ α m := (mem_convexHull_regSimplexVert_iff hd1 x.val).mp hxP
  have hβ_nn : ∀ m, 0 ≤ β m := (mem_convexHull_regSimplexVert_iff hd1 y.val).mp hyP
  have hα_sum1 : ∑ m, α m = 1 := sum_regBary_eq_one hd1 x.val
  have hβ_sum1 : ∑ m, β m = 1 := sum_regBary_eq_one hd1 y.val
  let R_idx : Finset (Fin (d + 1)) := (Finset.univ.erase i₀).erase i₁
  have hi₁_er : i₁ ∈ Finset.univ.erase i₀ :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ i₁⟩
  have hR_card : R_idx.card = d - 1 := by
    dsimp only [R_idx]
    rw [Finset.card_erase_of_mem hi₁_er, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hR_ne : R_idx.Nonempty := Finset.card_pos.mp (by omega)
  set p : ℝ := α i₁; set q : ℝ := β i₀
  change p ≤ q at hp_le_q
  have hp_nn : 0 ≤ p := hα_nn i₁
  have hq_nn : 0 ≤ q := hβ_nn i₀
  have hsum_α_R : ∑ j ∈ R_idx, α j = 1 - p := by
    have htot := hα_sum1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hα0, zero_add,
      ← Finset.add_sum_erase _ _ hi₁_er] at htot
    dsimp only [R_idx, p] at *; linarith
  have hsum_β_R : ∑ j ∈ R_idx, β j = 1 - q := by
    have hij_er : i₀ ∈ Finset.univ.erase i₁ :=
      Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i₀⟩
    have hR_eq : R_idx = (Finset.univ.erase i₁).erase i₀ := by ext j; simp [R_idx, and_comm]
    have htot := hβ_sum1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₁), hβ1, zero_add,
      ← Finset.add_sum_erase _ _ hij_er, ← hR_eq] at htot
    dsimp only [q] at *; linarith
  by_cases hpq0 : p + q = 0
  · have hp0 : α i₁ = 0 := by linarith
    have hxF₁ : x.val ∈ (regSimplexFacet d hd i₁).carrier :=
      (mem_regSimplexFacet_iff hd i₁ x.val).mpr ⟨hxP, hp0⟩
    rw [facet_segment_boundaryDist_eq_norm P hd2 (regSimplexFacet d hd i₁) hxF₁ hyF₁]
    have hdiff_rec : x.val - y.val = ∑ m, (α m - β m) • regSimplexVert d m := by
      dsimp only [α, β]; simp_rw [sub_smul, Finset.sum_sub_distrib, sum_regBary_smul_eq hd1]
    have hsum0 : ∑ m, (α m - β m) = 0 := by
      rw [Finset.sum_sub_distrib, hα_sum1, hβ_sum1, sub_self]
    have hnsq := norm_sq_sum_regSimplexVert_of_sum_zero hd1 hsum0
    rw [← hdiff_rec] at hnsq
    have hle2 : ∑ m, (α m - β m) ^ 2 ≤ 2 := by
      calc ∑ m, (α m - β m) ^ 2
          ≤ ∑ m, ((α m) ^ 2 + (β m) ^ 2) :=
            Finset.sum_le_sum fun m _ ↦ by nlinarith [hα_nn m, hβ_nn m]
        _ = (∑ m, (α m) ^ 2) + (∑ m, (β m) ^ 2) := Finset.sum_add_distrib
        _ ≤ (∑ m, α m) + (∑ m, β m) := by
            refine add_le_add (Finset.sum_le_sum fun m _ ↦ ?_) (Finset.sum_le_sum fun m _ ↦ ?_)
            · have h1 : α m ≤ 1 := hα_sum1 ▸ Finset.single_le_sum (fun l _ ↦ hα_nn l)
                (Finset.mem_univ m)
              nlinarith [hα_nn m]
            · have h1 : β m ≤ 1 := hβ_sum1 ▸ Finset.single_le_sum (fun l _ ↦ hβ_nn l)
                (Finset.mem_univ m)
              nlinarith [hβ_nn m]
        _ = 2 := by rw [hα_sum1, hβ_sum1]; norm_num
    exact (by nlinarith [norm_nonneg (x.val - y.val)] : ‖x.val - y.val‖ ≤ 1).trans hR_ge1
  have hpq_pos : 0 < p + q := lt_of_le_of_ne (add_nonneg hp_nn hq_nn) (Ne.symm hpq0)
  set S_all : ℝ := ∑ j ∈ R_idx, (α j - β j) ^ 2
  have hdist_le_d01 : dist x y ≤
      Real.sqrt ((1 / 2 : ℝ) *
        (p ^ 2 + q ^ 2 + 2 * (((d : ℝ) + 1) / ((d : ℝ) - 1)) * p * q + S_all)) :=
    regularSimplex_d01_dist_le hd hij x y hxF₀ hyF₁ hpq_pos
  by_cases hpq_le1 : p + q ≤ 1
  · have hS_le : S_all ≤ (1 - p) ^ 2 + (1 - q) ^ 2 := by
      calc S_all ≤ ∑ j ∈ R_idx, ((α j) ^ 2 + (β j) ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ by nlinarith [hα_nn j, hβ_nn j]
        _ = (∑ j ∈ R_idx, (α j) ^ 2) + (∑ j ∈ R_idx, (β j) ^ 2) := Finset.sum_add_distrib
        _ ≤ (∑ j ∈ R_idx, α j) ^ 2 + (∑ j ∈ R_idx, β j) ^ 2 :=
            add_le_add
              (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ hα_nn j)
              (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ hβ_nn j)
        _ = (1 - p) ^ 2 + (1 - q) ^ 2 := by rw [hsum_α_R, hsum_β_R]
    have halg := simplex_diam_alg_p_add_q_le_one (Nat.cast_le.mpr hd) hp_nn hq_nn hpq_le1 hS_le
    have hd01_le1 : Real.sqrt ((1 / 2 : ℝ) *
        (p ^ 2 + q ^ 2 + 2 * (((d : ℝ) + 1) / ((d : ℝ) - 1)) * p * q + S_all)) ≤ 1 := by
      refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
      rw [one_pow]
      have hmul_le : ((d : ℝ) - 1) *
          ((1 / 2 : ℝ) * (p ^ 2 + q ^ 2 + 2 * (((d : ℝ) + 1) / ((d : ℝ) - 1)) * p * q +
            S_all)) ≤ ((d : ℝ) - 1) * 1 := by
        have heq : ((d : ℝ) - 1) *
            ((1 / 2 : ℝ) * (p ^ 2 + q ^ 2 + 2 * (((d : ℝ) + 1) / ((d : ℝ) - 1)) * p * q +
              S_all)) =
          (1 / 2 : ℝ) * (((d : ℝ) - 1) * (p ^ 2 + q ^ 2) + 2 * ((d : ℝ) + 1) * p * q +
            ((d : ℝ) - 1) * S_all) := by
          field_simp [hd1_pos.ne']
        rw [heq]; linarith
      exact le_of_mul_le_mul_left hmul_le hd1_pos
    exact (hdist_le_d01.trans hd01_le1).trans hR_ge1
  push Not at hpq_le1
  obtain ⟨k_min, hk_mem, hk_eq_inf⟩ := Finset.exists_mem_eq_inf' hR_ne (fun j ↦ α j + β j)
  have hk_min_le : ∀ j ∈ R_idx, α k_min + β k_min ≤ α j + β j := fun j hj ↦ by
    rw [← hk_eq_inf]; exact Finset.inf'_le (fun l ↦ α l + β l) hj
  set ak : ℝ := α k_min; set bk : ℝ := β k_min; set m : ℝ := ak + bk; set D : ℝ := ak - bk
  have hak_nn : 0 ≤ ak := hα_nn k_min
  have hbk_nn : 0 ≤ bk := hβ_nn k_min
  have hm_nn : 0 ≤ m := add_nonneg hak_nn hbk_nn
  have hR_card_r : (R_idx.card : ℝ) = (d : ℝ) - 1 := by
    rw [hR_card, Nat.cast_sub hd1, Nat.cast_one]
  have hT_nn : 0 ≤ 2 - p - q - ((d : ℝ) - 1) * m := by
    have hsum_m : ((d : ℝ) - 1) * m ≤ ∑ j ∈ R_idx, (α j + β j) := by
      calc ((d : ℝ) - 1) * m = ∑ _j ∈ R_idx, m := by
            rw [Finset.sum_const, nsmul_eq_mul, hR_card_r]
        _ ≤ ∑ j ∈ R_idx, (α j + β j) := Finset.sum_le_sum hk_min_le
    rw [Finset.sum_add_distrib, hsum_α_R, hsum_β_R] at hsum_m; linarith
  have hU_nn : 0 ≤ 1 - p - ak := by
    have hle : ak ≤ ∑ j ∈ R_idx, α j := Finset.single_le_sum (fun j _ ↦ hα_nn j) hk_mem
    linarith [hsum_α_R]
  have hV_nn : 0 ≤ 1 - q - bk := by
    have hle : bk ≤ ∑ j ∈ R_idx, β j := Finset.single_le_sum (fun j _ ↦ hβ_nn j) hk_mem
    linarith [hsum_β_R]
  set S_rem : ℝ := ∑ j ∈ R_idx.erase k_min, (α j - β j) ^ 2
  have hS_split : S_all = D ^ 2 + S_rem := by
    dsimp only [S_all, S_rem, D, ak, bk]
    exact (Finset.add_sum_erase R_idx (fun j ↦ (α j - β j) ^ 2) hk_mem).symm
  set z_sq : ℝ := (1 / 2 : ℝ) *
    ((p + ak / ((d : ℝ) - 1)) ^ 2 + (q + bk / ((d : ℝ) - 1)) ^ 2 + S_rem +
      2 * (D / ((d : ℝ) - 1)) * (q - p - D) +
      ((d : ℝ) - 2) * (D / ((d : ℝ) - 1)) ^ 2)
  obtain ⟨hz_sq_nn, hdist_le_dk⟩ := regularSimplex_dk_dist_le hd hij hk_mem x y hxF₀ hyF₁
  change 0 ≤ z_sq at hz_sq_nn
  change dist x y ≤ Real.sqrt z_sq + m * Real.sqrt ((d : ℝ) / (2 * ((d : ℝ) - 1))) at hdist_le_dk
  have hS_rem_uv : S_rem ≤ (1 - p - ak) ^ 2 + (1 - q - bk) ^ 2 := by
    have ha := Finset.add_sum_erase R_idx α hk_mem
    have hb := Finset.add_sum_erase R_idx β hk_mem
    rw [hsum_α_R] at ha; rw [hsum_β_R] at hb
    calc S_rem ≤ ∑ j ∈ R_idx.erase k_min, ((α j) ^ 2 + (β j) ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ by nlinarith [hα_nn j, hβ_nn j]
      _ = (∑ j ∈ R_idx.erase k_min, (α j) ^ 2) + (∑ j ∈ R_idx.erase k_min, (β j) ^ 2) :=
          Finset.sum_add_distrib
      _ ≤ (∑ j ∈ R_idx.erase k_min, α j) ^ 2 + (∑ j ∈ R_idx.erase k_min, β j) ^ 2 :=
          add_le_add (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ hα_nn j)
            (Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ hβ_nn j)
      _ = (1 - p - ak) ^ 2 + (1 - q - bk) ^ 2 := by
          dsimp only [ak, bk] at *
          rw [show ∑ j ∈ R_idx.erase k_min, α j = 1 - p - ak by linarith,
            show ∑ j ∈ R_idx.erase k_min, β j = 1 - q - bk by linarith]
  rcases eq_or_lt_of_le hd with rfl | hd_gt3
  · -- `d = 3`:
    have hcard1 : (R_idx.erase k_min).card = 1 := by rw [Finset.card_erase_of_mem hk_mem, hR_card]
    obtain ⟨j₀, hj₀_eq⟩ := Finset.card_eq_one.mp hcard1
    have hS_rem_d3 : S_rem = ((1 - p - ak) - (1 - q - bk)) ^ 2 := by
      have ha := Finset.add_sum_erase R_idx α hk_mem
      have hb := Finset.add_sum_erase R_idx β hk_mem
      rw [hsum_α_R] at ha; rw [hsum_β_R] at hb
      dsimp only [S_rem]; rw [hj₀_eq, Finset.sum_singleton]
      rw [hj₀_eq, Finset.sum_singleton] at ha hb
      dsimp only [ak, bk] at *
      rw [show α j₀ - β j₀ = (1 - p - ak) - (1 - q - bk) by linarith]
    have hR_d3 : (4 : ℝ) / Real.sqrt 12 ≤ R_val := (by norm_num : _ ≤ _).trans (le_max_right _ _)
    have hp_u : 1 - (1 - p - ak) - ak = p := by ring
    have hq_v : 1 - (1 - q - bk) - bk = q := by ring
    have hT_uv : 0 ≤ (1 - p - ak) + (1 - q - bk) - (ak + bk) := by
      linarith [hT_nn,
        show (((3 : ℕ) : ℝ) - 1) * m = 2 * (ak + bk) by dsimp only [m]; norm_num]
    by_cases hpm : p ≤ m
    · have halg := simplex_diam_alg_d3_A hak_nn hbk_nn hU_nn hV_nn
        (hp_u.symm ▸ hp_nn) (hq_v.symm ▸ hq_nn) hT_uv (hp_u.symm ▸ sub_nonneg.mpr hpm)
      dsimp only at halg
      rw [hp_u, hq_v] at halg
      have h1 : (1 / 2 : ℝ) *
          (p ^ 2 + q ^ 2 + 2 * (((3 : ℕ) + 1 : ℝ) / ((3 : ℕ) - 1 : ℝ)) * p * q + S_all) ≤
          ((4 : ℝ) / Real.sqrt 12) ^ 2 := by
        have heq_lhs : (1 / 2 : ℝ) *
            (p ^ 2 + q ^ 2 + 2 * (((3 : ℕ) + 1 : ℝ) / ((3 : ℕ) - 1 : ℝ)) * p * q + S_all) =
            (1 / 2 : ℝ) * (p ^ 2 + q ^ 2 + 4 * p * q + (ak - bk) ^ 2 +
              ((1 - p - ak) - (1 - q - bk)) ^ 2) := by
          rw [hS_split, hS_rem_d3, show (((3 : ℕ) + 1 : ℝ) / ((3 : ℕ) - 1 : ℝ)) = 2 by norm_num]
          dsimp only [D]; ring
        have heq_rhs : ((4 : ℝ) / Real.sqrt 12) ^ 2 = 4 / 3 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        rw [heq_lhs, heq_rhs]; linarith
      exact (hdist_le_d01.trans ((Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩).trans hR_d3))
    · push Not at hpm
      have hqm : m ≤ q := hpm.le.trans hp_le_q
      have halg := simplex_diam_alg_d3_B hak_nn hbk_nn hU_nn hV_nn
        (hp_u.symm ▸ hp_nn) (hq_v.symm ▸ hq_nn) hT_uv
        (hp_u.symm ▸ sub_nonneg.mpr hpm.le) (hq_v.symm ▸ sub_nonneg.mpr hqm)
      dsimp only at halg
      rw [hp_u, hq_v] at halg
      have hm_le : (3 / 2 : ℝ) * m ≤ 2 := by dsimp only [m]; linarith [hT_uv, hpq_le1]
      have h3z : 3 * z_sq ≤ (2 - (3 / 2 : ℝ) * m) ^ 2 := by
        have h3z_eq : 3 * z_sq =
            (3 / 2 : ℝ) * ((p + ak / 2) ^ 2 + (q + bk / 2) ^ 2 +
              ((1 - p - ak) - (1 - q - bk)) ^ 2 + (ak - bk) * (q - p - (ak - bk)) +
              (ak - bk) ^ 2 / 4) := by
          dsimp only [z_sq, D]
          rw [hS_rem_d3, show ((3 : ℕ) : ℝ) - 1 = 2 by norm_num,
            show ((3 : ℕ) : ℝ) - 2 = 1 by norm_num]
          ring
        rw [h3z_eq]; dsimp only [m]; exact halg
      have hsq_rt : Real.sqrt (3 * z_sq) ≤ 2 - (3 / 2 : ℝ) * m :=
        Real.sqrt_le_iff.mpr ⟨by linarith, h3z⟩
      rw [Real.sqrt_mul zero_le_three] at hsq_rt
      have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr three_pos
      have hh_eq : Real.sqrt (((3 : ℕ) : ℝ) / (2 * (((3 : ℕ) : ℝ) - 1))) =
          Real.sqrt 3 / 2 := by
        have h1 : (((3 : ℕ) : ℝ) / (2 * (((3 : ℕ) : ℝ) - 1))) = 3 / 2 ^ 2 := by norm_num
        rw [h1, Real.sqrt_div zero_le_three, Real.sqrt_sq zero_le_two]
      have hR_eq : (4 : ℝ) / Real.sqrt 12 = 2 / Real.sqrt 3 := by
        have h12 : Real.sqrt 12 = 2 * Real.sqrt 3 := by
          rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
            Real.sqrt_sq zero_le_two]
        rw [h12, show (4 : ℝ) = 2 * 2 by norm_num, mul_div_mul_left 2 (Real.sqrt 3) two_ne_zero]
      have hdk_le : Real.sqrt z_sq +
          m * Real.sqrt (((3 : ℕ) : ℝ) / (2 * (((3 : ℕ) : ℝ) - 1))) ≤
          2 / Real.sqrt 3 := by
        rw [hh_eq, le_div_iff₀ hs3_pos]
        have hmul3 : (Real.sqrt z_sq + m * (Real.sqrt 3 / 2)) * Real.sqrt 3 =
            Real.sqrt 3 * Real.sqrt z_sq + (3 / 2) * m := by
          have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt zero_le_three
          calc (Real.sqrt z_sq + m * (Real.sqrt 3 / 2)) * Real.sqrt 3
              = Real.sqrt 3 * Real.sqrt z_sq + (m / 2) * (Real.sqrt 3 * Real.sqrt 3) := by ring
            _ = Real.sqrt 3 * Real.sqrt z_sq + (3 / 2) * m := by rw [hsq3]; ring
        linarith
      exact (hdist_le_dk.trans hdk_le).trans (hR_eq ▸ hR_d3)
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_gt3) with rfl | hd_gt4
    · -- `d = 4`:
      have hcard2 : (R_idx.erase k_min).card = 2 := by rw [Finset.card_erase_of_mem hk_mem, hR_card]
      obtain ⟨j₁, j₂, hj12_ne, hj12_eq⟩ := Finset.card_eq_two.mp hcard2
      have hj₁_R : j₁ ∈ R_idx :=
        Finset.mem_of_mem_erase (hj12_eq ▸ Finset.mem_insert_self j₁ {j₂})
      have hj₂_R : j₂ ∈ R_idx :=
        Finset.mem_of_mem_erase (hj12_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₂))
      set r1 := α j₁; set r2 := α j₂; set s1 := β j₁; set s2 := β j₂
      have hp_eq4 : p = 1 - ak - r1 - r2 := by
        have ha := Finset.add_sum_erase R_idx α hk_mem
        rw [hsum_α_R, hj12_eq, Finset.sum_pair hj12_ne] at ha
        dsimp only [ak, r1, r2] at ha ⊢; linarith
      have hq_eq4 : q = 1 - bk - s1 - s2 := by
        have hb := Finset.add_sum_erase R_idx β hk_mem
        rw [hsum_β_R, hj12_eq, Finset.sum_pair hj12_ne] at hb
        dsimp only [bk, s1, s2] at hb ⊢; linarith
      have hS_rem_d4 : S_rem = (r1 - s1) ^ 2 + (r2 - s2) ^ 2 := by
        dsimp only [S_rem, r1, r2, s1, s2]; rw [hj12_eq, Finset.sum_pair hj12_ne]
      have hh1 : 0 ≤ r1 + s1 - m := sub_nonneg.mpr (hk_min_le j₁ hj₁_R)
      have hh2 : 0 ≤ r2 + s2 - m := sub_nonneg.mpr (hk_min_le j₂ hj₂_R)
      have hR_d4 : (5 : ℝ) / Real.sqrt 24 ≤ R_val := (by norm_num : _ ≤ _).trans (le_max_right _ _)
      by_cases hpm : p ≤ m
      · have halg := simplex_diam_alg_d4_A hak_nn hbk_nn (hα_nn j₁) (hα_nn j₂)
          (hβ_nn j₁) (hβ_nn j₂) (hp_eq4 ▸ hp_nn) (hq_eq4 ▸ hq_nn) hh1 hh2
          (hp_eq4 ▸ sub_nonneg.mpr hpm)
        dsimp only at halg
        have h1 : (1 / 2 : ℝ) *
            (p ^ 2 + q ^ 2 + 2 * (((4 : ℕ) + 1 : ℝ) / ((4 : ℕ) - 1 : ℝ)) * p * q + S_all) ≤
            ((5 : ℝ) / Real.sqrt 24) ^ 2 := by
          have heq_lhs : (1 / 2 : ℝ) *
              (p ^ 2 + q ^ 2 + 2 * (((4 : ℕ) + 1 : ℝ) / ((4 : ℕ) - 1 : ℝ)) * p * q + S_all) =
              (1 / 2 : ℝ) * ((1 - ak - r1 - r2) ^ 2 + (1 - bk - s1 - s2) ^ 2 +
                (10 / 3 : ℝ) * (1 - ak - r1 - r2) * (1 - bk - s1 - s2) +
                (ak - bk) ^ 2 + (r1 - s1) ^ 2 + (r2 - s2) ^ 2) := by
            rw [hS_split, hS_rem_d4, hp_eq4, hq_eq4,
              show (((4 : ℕ) + 1 : ℝ) / ((4 : ℕ) - 1 : ℝ)) = 5 / 3 by norm_num]
            dsimp only [D]; ring
          have heq_rhs : ((5 : ℝ) / Real.sqrt 24) ^ 2 = 25 / 24 := by
            rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
          rw [heq_lhs, heq_rhs]; linarith
        exact (hdist_le_d01.trans ((Real.sqrt_le_iff.mpr ⟨by positivity, h1⟩).trans hR_d4))
      · push Not at hpm
        have hqm : m ≤ q := hpm.le.trans hp_le_q
        have halg := simplex_diam_alg_d4_B hak_nn hbk_nn (hα_nn j₁) (hα_nn j₂)
          (hβ_nn j₁) (hβ_nn j₂) (hp_eq4 ▸ hp_nn) (hq_eq4 ▸ hq_nn) hh1 hh2
          (hp_eq4 ▸ sub_nonneg.mpr hpm.le) (hq_eq4 ▸ sub_nonneg.mpr hqm)
        dsimp only at halg
        have hm_le : 4 * m ≤ 5 := by
          linarith [hpq_le1, hT_nn, show (((4 : ℕ) : ℝ) - 1) * m = 3 * m by norm_num]
        have h24z : 24 * z_sq ≤ (5 - 4 * m) ^ 2 := by
          have h24z_eq : 24 * z_sq =
              12 * (((1 - ak - r1 - r2) + ak / 3) ^ 2 + ((1 - bk - s1 - s2) + bk / 3) ^ 2 +
                ((r1 - s1) ^ 2 + (r2 - s2) ^ 2) +
                (2 / 3 : ℝ) * (ak - bk) *
                  ((1 - bk - s1 - s2) - (1 - ak - r1 - r2) - (ak - bk)) +
                (2 / 9 : ℝ) * (ak - bk) ^ 2) := by
            dsimp only [z_sq, D]
            rw [hS_rem_d4, hp_eq4, hq_eq4, show ((4 : ℕ) : ℝ) - 1 = 3 by norm_num,
              show ((4 : ℕ) : ℝ) - 2 = 2 by norm_num]
            ring
          rw [h24z_eq]; dsimp only [m]; exact halg
        have hsq_rt : Real.sqrt (24 * z_sq) ≤ 5 - 4 * m :=
          Real.sqrt_le_iff.mpr ⟨by linarith, h24z⟩
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 24)] at hsq_rt
        have hs24_pos : 0 < Real.sqrt 24 := Real.sqrt_pos.mpr (by norm_num)
        have hh_eq : Real.sqrt (((4 : ℕ) : ℝ) / (2 * (((4 : ℕ) : ℝ) - 1))) =
            4 / Real.sqrt 24 := by
          have h1 : (((4 : ℕ) : ℝ) / (2 * (((4 : ℕ) : ℝ) - 1))) = (4 / Real.sqrt 24) ^ 2 := by
            rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
          rw [h1, Real.sqrt_sq (by positivity)]
        have hdk_le : Real.sqrt z_sq +
            m * Real.sqrt (((4 : ℕ) : ℝ) / (2 * (((4 : ℕ) : ℝ) - 1))) ≤
            5 / Real.sqrt 24 := by
          rw [hh_eq, le_div_iff₀ hs24_pos]
          have hmul24 : (Real.sqrt z_sq + m * (4 / Real.sqrt 24)) * Real.sqrt 24 =
              Real.sqrt 24 * Real.sqrt z_sq + 4 * m := by
            calc (Real.sqrt z_sq + m * (4 / Real.sqrt 24)) * Real.sqrt 24
                = Real.sqrt 24 * Real.sqrt z_sq + m * (4 / Real.sqrt 24 * Real.sqrt 24) := by ring
              _ = Real.sqrt 24 * Real.sqrt z_sq + 4 * m := by
                  rw [div_mul_cancel₀ 4 hs24_pos.ne']; ring
          linarith
        exact (hdist_le_dk.trans hdk_le).trans hR_d4
    · -- `d ≥ 5`:
      have hd5 : 5 ≤ d := Nat.succ_le_of_lt hd_gt4
      have hS_rem_cap : S_rem ≤
          min (1 - p - ak) (2 - p - q - ((d : ℝ) - 2) * (ak + bk)) * (1 - p - ak) +
          min (1 - q - bk) (2 - p - q - ((d : ℝ) - 2) * (ak + bk)) * (1 - q - bk) := by
        have ha := Finset.add_sum_erase R_idx α hk_mem
        have hb := Finset.add_sum_erase R_idx β hk_mem
        rw [hsum_α_R] at ha; rw [hsum_β_R] at hb
        have hsum_er_α : ∑ j ∈ R_idx.erase k_min, α j = 1 - p - ak := by
          dsimp only [ak] at ha ⊢; linarith only [ha]
        have hsum_er_β : ∑ j ∈ R_idx.erase k_min, β j = 1 - q - bk := by
          dsimp only [bk] at hb ⊢; linarith only [hb]
        have hR_er_card2 : (((R_idx.erase k_min).card - 1 : ℕ) : ℝ) = (d : ℝ) - 3 := by
          rw [Finset.card_erase_of_mem hk_mem, hR_card,
            show d - 1 - 1 - 1 = d - 3 by omega, Nat.cast_sub (by omega : 3 ≤ d)]
          norm_num
        have hcap_each : ∀ j ∈ R_idx.erase k_min,
            α j + β j ≤ 2 - p - q - ((d : ℝ) - 2) * (ak + bk) := by
          intro j hj
          have hrest_ge : ((d : ℝ) - 3) * m ≤
              ∑ l ∈ (R_idx.erase k_min).erase j, (α l + β l) := by
            calc ((d : ℝ) - 3) * m
                = ∑ _l ∈ (R_idx.erase k_min).erase j, m := by
                  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hj, hR_er_card2]
              _ ≤ ∑ l ∈ (R_idx.erase k_min).erase j, (α l + β l) :=
                  Finset.sum_le_sum fun l hl ↦
                    hk_min_le l (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl))
          have htot_er : ∑ l ∈ R_idx.erase k_min, (α l + β l) =
              (1 - p - ak) + (1 - q - bk) := by
            rw [Finset.sum_add_distrib, hsum_er_α, hsum_er_β]
          have hsplit_j := Finset.add_sum_erase (R_idx.erase k_min) (fun l ↦ α l + β l) hj
          rw [htot_er] at hsplit_j
          dsimp only [m] at hrest_ge
          linarith only [hrest_ge, hsplit_j]
        have hα_cap : ∀ j ∈ R_idx.erase k_min,
            α j ≤ min (1 - p - ak) (2 - p - q - ((d : ℝ) - 2) * (ak + bk)) := fun j hj ↦
          le_min (hsum_er_α ▸ Finset.single_le_sum (fun l _ ↦ hα_nn l) hj)
            (by linarith only [hcap_each j hj, hβ_nn j])
        have hβ_cap : ∀ j ∈ R_idx.erase k_min,
            β j ≤ min (1 - q - bk) (2 - p - q - ((d : ℝ) - 2) * (ak + bk)) := fun j hj ↦
          le_min (hsum_er_β ▸ Finset.single_le_sum (fun l _ ↦ hβ_nn l) hj)
            (by linarith only [hcap_each j hj, hα_nn j])
        calc S_rem ≤ ∑ j ∈ R_idx.erase k_min, ((α j) ^ 2 + (β j) ^ 2) :=
              Finset.sum_le_sum fun j _ ↦ by nlinarith only [hα_nn j, hβ_nn j]
          _ = (∑ j ∈ R_idx.erase k_min, α j * α j) +
                (∑ j ∈ R_idx.erase k_min, β j * β j) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ ≤ (∑ j ∈ R_idx.erase k_min,
                min (1 - p - ak) (2 - p - q - ((d : ℝ) - 2) * (ak + bk)) * α j) +
                (∑ j ∈ R_idx.erase k_min,
                  min (1 - q - bk) (2 - p - q - ((d : ℝ) - 2) * (ak + bk)) * β j) :=
              add_le_add
                (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (hα_cap j hj) (hα_nn j))
                (Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (hβ_cap j hj) (hβ_nn j))
          _ = min (1 - p - ak) (2 - p - q - ((d : ℝ) - 2) * (ak + bk)) * (1 - p - ak) +
                min (1 - q - bk) (2 - p - q - ((d : ℝ) - 2) * (ak + bk)) * (1 - q - bk) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum, hsum_er_α, hsum_er_β]
      exact (regularSimplex_two_facet_d5plus hd5 hp_nn hq_nn hp_le_q hpq_le1 hak_nn hbk_nn
        hU_nn hV_nn hT_nn hS_rem_uv hS_rem_cap (hS_split ▸ hdist_le_d01) hdist_le_dk).trans hR_ge1

/-- Lower bound `((d + 1) / √(2 d (d - 1))) ≤ boundaryDiam (regularSimplex d hd)` achieved between
`v₀` and the opposite facet centroid `c₀`. -/
theorem regularSimplex_diam_centroid_ge {d : ℕ} (hd : 3 ≤ d) :
    ((d : ℝ) + 1) / Real.sqrt (2 * (d : ℝ) * ((d : ℝ) - 1)) ≤
      boundaryDiam (regularSimplex d hd) := by
  let P := regularSimplex d hd
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := Nat.cast_le.mpr hd
    linarith
  have hd_add1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  let v₀_bp : BoundaryPoint P := vertexBoundaryPoint P hd1 (regSimplexVertexEquiv d hd 0)
  let c₀_val : Euc d := (-(1 / (d : ℝ))) • regSimplexVert d 0
  have hc₀_F : c₀_val ∈ (regSimplexFacet d hd 0).carrier := by
    rw [mem_regSimplexFacet_iff]
    have hrec : c₀_val = ∑ j ∈ Finset.univ.erase (0 : Fin (d + 1)),
        (1 / (d : ℝ)) • regSimplexVert d j := by
      have htot := sum_regSimplexVert_eq_zero hd1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (d + 1)))] at htot
      have hsum_er : ∑ j ∈ Finset.univ.erase (0 : Fin (d + 1)), regSimplexVert d j =
          -regSimplexVert d 0 := eq_neg_of_add_eq_zero_right htot
      rw [← Finset.smul_sum, hsum_er]
      dsimp only [c₀_val]; module
    refine ⟨?_, ?_⟩
    · rw [hrec]
      refine P.convex.sum_mem (fun _ _ ↦ by positivity) ?_
        fun j _ ↦ subset_convexHull ℝ _ ⟨j, rfl⟩
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, mul_one_div_cancel hd_pos.ne']
    · dsimp only [c₀_val, regBary]
      rw [inner_smul_right, inner_regSimplexVert hd1 0 0, ite_eq_left rfl]
      field_simp [hd_pos.ne', hd_add1_pos.ne']; ring
  let c₀_bp : BoundaryPoint P := ⟨c₀_val, (regSimplexFacet d hd 0).subset_frontier hc₀_F⟩
  refine le_trans ?_ (Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ
    (Set.mem_univ v₀_bp) (Set.mem_univ c₀_bp))
  let S₀ : Set (Euc d) := ⋃ k ∈ (Finset.univ.erase (0 : Fin (d + 1))),
    {z : Euc d | regBary d k z = 0}
  let S₁ : Set (Euc d) := {z : Euc d | regBary d 0 z = 0}
  have hcont_bary : ∀ j : Fin (d + 1), Continuous (regBary d j) := fun j ↦ by
    unfold regBary; fun_prop
  have hS₀_closed : IsClosed S₀ :=
    isClosed_biUnion_finset fun k _ ↦ isClosed_singleton.preimage (hcont_bary k)
  have hS₁_closed : IsClosed S₁ := isClosed_singleton.preimage (hcont_bary 0)
  have hcov : frontier P.carrier ⊆ S₀ ∪ S₁ := by
    intro z hz
    rw [P.frontier_eq_biUnion_facets] at hz
    obtain ⟨F, _, hzF⟩ := Set.mem_iUnion₂.mp hz
    let j := (regSimplexFacetEquiv d hd).symm F
    have hF : F = regSimplexFacet d hd j :=
      ((regSimplexFacetEquiv d hd).apply_symm_apply F).symm
    rw [hF, mem_regSimplexFacet_iff] at hzF
    by_cases hj0 : j = 0
    · rw [hj0] at hzF; exact Or.inr hzF.2
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩,
        hzF.2⟩)
  have hv₀_S₀ : v₀_bp.val ∈ S₀ := by
    let i1 : Fin (d + 1) := ⟨1, by omega⟩
    have hi10 : i1 ≠ 0 := Fin.ne_of_val_ne (by simp [i1])
    refine Set.mem_iUnion₂.mpr ⟨i1, Finset.mem_erase.mpr ⟨hi10, Finset.mem_univ i1⟩, ?_⟩
    show regBary d i1 (regSimplexVert d 0) = 0
    rw [regBary_vert hd1, ite_eq_right hi10]
  have hc₀_S₁ : c₀_bp.val ∈ S₁ := ((mem_regSimplexFacet_iff hd 0 c₀_val).mp hc₀_F).2
  refine boundaryDist_ge_of_closed_cover P hd2 hS₀_closed hS₁_closed hcov hv₀_S₀ hc₀_S₁
    (by positivity) fun z _ hz₀ hz₁ ↦ ?_
  obtain ⟨k, hk_er, hzk0⟩ := Set.mem_iUnion₂.mp hz₀
  have hk_ne0 : k ≠ 0 := (Finset.mem_erase.mp hk_er).1
  change regBary d 0 z = 0 at hz₁
  change regBary d k z = 0 at hzk0
  let R_zk : Finset (Fin (d + 1)) := (Finset.univ.erase 0).erase k
  have hR_zk_card : (R_zk.card : ℝ) = (d : ℝ) - 1 := by
    dsimp only [R_zk]
    rw [Finset.card_erase_of_mem hk_er, Finset.card_erase_of_mem (Finset.mem_univ 0),
      Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, Nat.cast_sub hd1, Nat.cast_one]
  have hsum_R_zk : ∑ j ∈ R_zk, regBary d j z = 1 := by
    have htot := sum_regBary_eq_one hd1 z
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), hz₁, zero_add,
      ← Finset.add_sum_erase _ _ hk_er, hzk0, zero_add] at htot
    exact htot
  have hcs_zk : 1 / ((d : ℝ) - 1) ≤ ∑ j ∈ R_zk, (regBary d j z) ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := R_zk) (f := fun j ↦ regBary d j z)
    rw [hsum_R_zk, one_pow, hR_zk_card] at h1
    exact (div_le_iff₀' hd1_pos).mpr h1
  have hzv₀_ge : Real.sqrt ((d : ℝ) / (2 * ((d : ℝ) - 1))) ≤ ‖z - v₀_bp.val‖ := by
    refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
    let δ₁ : Fin (d + 1) → ℝ := fun j ↦ regBary d j z - (if j = 0 then 1 else 0)
    have hdiff₁ : z - v₀_bp.val = ∑ j, δ₁ j • regSimplexVert d j := by
      simp_rw [δ₁, sub_smul, Finset.sum_sub_distrib, sum_regBary_smul_eq hd1, ite_smul,
        one_smul, zero_smul, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
      rfl
    have hs₁ : ∑ j, δ₁ j = 0 := by
      simp only [δ₁, Finset.sum_sub_distrib, sum_regBary_eq_one hd1, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, sub_self]
    rw [hdiff₁, norm_sq_sum_regSimplexVert_of_sum_zero hd1 hs₁,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), ← Finset.add_sum_erase _ _ hk_er]
    have h0 : δ₁ 0 = -1 := by simp [δ₁, hz₁]
    have hk_v : δ₁ k = 0 := by simp [δ₁, hk_ne0, hzk0]
    have hrest : ∀ j ∈ R_zk, (δ₁ j) ^ 2 = (regBary d j z) ^ 2 := by
      intro j hj
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [δ₁, hj0]
    change _ ≤ (1 / 2 : ℝ) * ((δ₁ 0) ^ 2 + ((δ₁ k) ^ 2 + ∑ j ∈ R_zk, (δ₁ j) ^ 2))
    rw [h0, hk_v, Finset.sum_congr rfl hrest]
    have : (d : ℝ) / (2 * ((d : ℝ) - 1)) = (1 / 2 : ℝ) * (1 + 1 / ((d : ℝ) - 1)) := by
      field_simp [hd1_pos.ne']; ring
    linarith
  have hzc₀_ge : 1 / Real.sqrt (2 * (d : ℝ) * ((d : ℝ) - 1)) ≤ ‖c₀_bp.val - z‖ := by
    rw [one_div, ← Real.sqrt_inv]
    refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
    let δ₂ : Fin (d + 1) → ℝ := fun j ↦
      (if j = 0 then 0 else 1 / (d : ℝ)) - regBary d j z
    have hdiff₂ : c₀_bp.val - z = ∑ j, δ₂ j • regSimplexVert d j := by
      have hc₀_sum : c₀_bp.val = ∑ j,
          (if j = 0 then (0 : ℝ) else 1 / (d : ℝ)) • regSimplexVert d j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (d + 1))), ite_eq_left rfl,
          zero_smul, zero_add]
        have hcongr : ∀ j ∈ Finset.univ.erase (0 : Fin (d + 1)),
            (if j = 0 then (0 : ℝ) else 1 / (d : ℝ)) • regSimplexVert d j =
            (1 / (d : ℝ)) • regSimplexVert d j := fun j hj ↦ by
          rw [ite_eq_right (Finset.mem_erase.mp hj).1]
        rw [Finset.sum_congr rfl hcongr, ← Finset.smul_sum]
        have htot := sum_regSimplexVert_eq_zero hd1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (d + 1)))] at htot
        have hsum_er : ∑ j ∈ Finset.univ.erase (0 : Fin (d + 1)), regSimplexVert d j =
            -regSimplexVert d 0 := eq_neg_of_add_eq_zero_right htot
        rw [hsum_er]
        change (-(1 / (d : ℝ))) • regSimplexVert d 0 = _
        module
      simp_rw [δ₂, sub_smul, Finset.sum_sub_distrib, ← hc₀_sum, sum_regBary_smul_eq hd1]
    have hs₂ : ∑ j, δ₂ j = 0 := by
      simp only [δ₂, Finset.sum_sub_distrib, sum_regBary_eq_one hd1]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), ite_eq_left rfl, zero_add]
      have hcongr : ∀ j ∈ Finset.univ.erase (0 : Fin (d + 1)),
          (if j = 0 then (0 : ℝ) else 1 / (d : ℝ)) = 1 / (d : ℝ) := fun j hj ↦
        ite_eq_right (Finset.mem_erase.mp hj).1
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin,
        Nat.add_sub_cancel, nsmul_eq_mul, mul_one_div_cancel hd_pos.ne', sub_self]
    rw [hdiff₂, norm_sq_sum_regSimplexVert_of_sum_zero hd1 hs₂,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ 0), ← Finset.add_sum_erase _ _ hk_er]
    have h0 : δ₂ 0 = 0 := by simp [δ₂, hz₁]
    have hk_v : δ₂ k = 1 / (d : ℝ) := by simp [δ₂, hk_ne0, hzk0]
    have hrest : ∀ j ∈ R_zk,
        (δ₂ j) ^ 2 = (1 / (d : ℝ)) ^ 2 - (2 / (d : ℝ)) * regBary d j z +
          (regBary d j z) ^ 2 := by
      intro j hj
      have hj0 : j ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp only [δ₂, hj0, ↓reduceIte]; ring
    change _ ≤ (1 / 2 : ℝ) * ((δ₂ 0) ^ 2 + ((δ₂ k) ^ 2 + ∑ j ∈ R_zk, (δ₂ j) ^ 2))
    rw [h0, hk_v, Finset.sum_congr rfl hrest, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hR_zk_card,
      ← Finset.mul_sum, hsum_R_zk, mul_one]
    have hid_c : (1 / 2 : ℝ) * ((1 / (d : ℝ)) ^ 2 +
        (((d : ℝ) - 1) * (1 / (d : ℝ)) ^ 2 - 2 / (d : ℝ) + 1 / ((d : ℝ) - 1))) =
        (2 * (d : ℝ) * ((d : ℝ) - 1))⁻¹ := by
      field_simp [hd_pos.ne', hd1_pos.ne']; ring
    linarith
  have hsum_ident : Real.sqrt ((d : ℝ) / (2 * ((d : ℝ) - 1))) +
      1 / Real.sqrt (2 * (d : ℝ) * ((d : ℝ) - 1)) =
      ((d : ℝ) + 1) / Real.sqrt (2 * (d : ℝ) * ((d : ℝ) - 1)) := by
    have hprod_pos : 0 < 2 * (d : ℝ) * ((d : ℝ) - 1) := by positivity
    have hs_ne : Real.sqrt (2 * (d : ℝ) * ((d : ℝ) - 1)) ≠ 0 :=
      (Real.sqrt_pos.mpr hprod_pos).ne'
    have hmul_rt : Real.sqrt ((d : ℝ) / (2 * ((d : ℝ) - 1))) *
        Real.sqrt (2 * (d : ℝ) * ((d : ℝ) - 1)) = (d : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      have : ((d : ℝ) / (2 * ((d : ℝ) - 1))) * (2 * (d : ℝ) * ((d : ℝ) - 1)) = (d : ℝ) ^ 2 := by
        field_simp [hd1_pos.ne']
      rw [this, Real.sqrt_sq hd_pos.le]
    have h1 : Real.sqrt ((d : ℝ) / (2 * ((d : ℝ) - 1))) =
        (d : ℝ) / Real.sqrt (2 * (d : ℝ) * ((d : ℝ) - 1)) :=
      (eq_div_iff hs_ne).mpr hmul_rt
    rw [h1, ← add_div]
  linarith

/-- **Exact Intrinsic Boundary Diameter of `regularSimplex d hd` (`L2261`)**:
$$D_{\partial T_d} = \max\Bigl\{1,\, \frac{d + 1}{\sqrt{2 d (d - 1)}}\Bigr\}.$$ -/
theorem regularSimplex_boundaryDiam (d : ℕ) (hd : 3 ≤ d) :
    boundaryDiam (regularSimplex d hd) =
      max 1 (((d : ℝ) + 1) / Real.sqrt (2 * (d : ℝ) * ((d : ℝ) - 1))) := by
  set P := regularSimplex d hd
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  set R_val : ℝ := max 1 (((d : ℝ) + 1) / Real.sqrt (2 * (d : ℝ) * ((d : ℝ) - 1)))
  have hR_ge1 : 1 ≤ R_val := le_max_left _ _
  have hR_pos : 0 < R_val := zero_lt_one.trans_le hR_ge1
  refine le_antisymm ?_ ?_
  · unfold boundaryDiam
    refine Metric.diam_le_of_forall_dist_le hR_pos.le fun x _ y _ ↦ ?_
    have hxU : x ∈ ⋃ F ∈ P.facets, facetSet P F := by
      rw [biUnion_facetSet_eq_univ P]; exact mem_univ x
    have hyU : y ∈ ⋃ F ∈ P.facets, facetSet P F := by
      rw [biUnion_facetSet_eq_univ P]; exact mem_univ y
    obtain ⟨F₀, _, hxF₀⟩ := Set.mem_iUnion₂.mp hxU
    obtain ⟨F₁, _, hyF₁⟩ := Set.mem_iUnion₂.mp hyU
    let i₀ := (regSimplexFacetEquiv d hd).symm F₀
    let i₁ := (regSimplexFacetEquiv d hd).symm F₁
    have hF₀ : F₀ = regSimplexFacet d hd i₀ :=
      ((regSimplexFacetEquiv d hd).apply_symm_apply F₀).symm
    have hF₁ : F₁ = regSimplexFacet d hd i₁ :=
      ((regSimplexFacetEquiv d hd).apply_symm_apply F₁).symm
    rw [hF₀] at hxF₀; rw [hF₁] at hyF₁
    by_cases hij : i₀ = i₁
    · rw [hij] at hxF₀
      rw [facet_segment_boundaryDist_eq_norm P hd2 (regSimplexFacet d hd i₁) hxF₀ hyF₁]
      have hxP := (mem_regSimplexFacet_iff hd i₁ x.val).mp hxF₀ |>.1
      have hyP := (mem_regSimplexFacet_iff hd i₁ y.val).mp hyF₁ |>.1
      have hα_nn := (mem_convexHull_regSimplexVert_iff hd1 x.val).mp hxP
      have hβ_nn := (mem_convexHull_regSimplexVert_iff hd1 y.val).mp hyP
      have hdiff_rec : x.val - y.val =
          ∑ m : Fin (d + 1), (regBary d m x.val - regBary d m y.val) • regSimplexVert d m := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, sum_regBary_smul_eq hd1]
      have hsum_zero : ∑ m : Fin (d + 1), (regBary d m x.val - regBary d m y.val) = 0 := by
        rw [Finset.sum_sub_distrib, sum_regBary_eq_one hd1, sum_regBary_eq_one hd1, sub_self]
      have hnsq := norm_sq_sum_regSimplexVert_of_sum_zero hd1 hsum_zero
      rw [← hdiff_rec] at hnsq
      have hle2 : ∑ m : Fin (d + 1), (regBary d m x.val - regBary d m y.val) ^ 2 ≤ 2 := by
        calc ∑ m : Fin (d + 1), (regBary d m x.val - regBary d m y.val) ^ 2
            ≤ ∑ m : Fin (d + 1), ((regBary d m x.val) ^ 2 + (regBary d m y.val) ^ 2) :=
              Finset.sum_le_sum fun m _ ↦ by nlinarith [hα_nn m, hβ_nn m]
          _ = (∑ m, (regBary d m x.val) ^ 2) + (∑ m, (regBary d m y.val) ^ 2) :=
              Finset.sum_add_distrib
          _ ≤ (∑ m, regBary d m x.val) + (∑ m, regBary d m y.val) := by
              refine add_le_add (Finset.sum_le_sum fun m _ ↦ ?_) (Finset.sum_le_sum fun m _ ↦ ?_)
              · have hle1 : regBary d m x.val ≤ 1 := by
                  rw [← sum_regBary_eq_one hd1 x.val]
                  exact Finset.single_le_sum (fun k _ ↦ hα_nn k) (Finset.mem_univ m)
                nlinarith [hα_nn m]
              · have hle1 : regBary d m y.val ≤ 1 := by
                  rw [← sum_regBary_eq_one hd1 y.val]
                  exact Finset.single_le_sum (fun k _ ↦ hβ_nn k) (Finset.mem_univ m)
                nlinarith [hβ_nn m]
          _ = 2 := by rw [sum_regBary_eq_one hd1, sum_regBary_eq_one hd1]; norm_num
      exact (by nlinarith [norm_nonneg (x.val - y.val)] : ‖x.val - y.val‖ ≤ 1).trans hR_ge1
    · by_cases hpq_ord : regBary d i₁ x.val ≤ regBary d i₀ y.val
      · exact regularSimplex_two_facet_dist_le_ord hd hij x y hxF₀ hyF₁ hpq_ord
      · rw [dist_comm]
        exact regularSimplex_two_facet_dist_le_ord hd (Ne.symm hij) y x hyF₁ hxF₀
          (le_of_not_ge hpq_ord)
  · refine max_le ?_ (regularSimplex_diam_centroid_ge hd)
    rw [← (regularSimplex_vertexBoundaryDiam_and_stretch d hd).1]
    exact vertexBoundaryDiam_le_boundaryDiam P hd1

theorem regularSimplex_incV_and_incE {d : ℕ} (hd : 3 ≤ d) :
    (∀ u : (regularSimplex d hd).Vertex,
      ((regularSimplex d hd).facets.filter (fun F ↦ u ∈ F.vertices)).card = d) ∧
    (∀ ⦃u v : (regularSimplex d hd).Vertex⦄, (regularSimplex d hd).oneSkeleton.Adj u v →
      ((regularSimplex d hd).facets.filter (fun F ↦ u ∈ F.vertices ∧ v ∈ F.vertices)).card =
        d - 1) := by
  set P := regularSimplex d hd
  refine ⟨fun u ↦ ?_, fun u v hadj ↦ ?_⟩
  · let i_u := (regSimplexVertexEquiv d hd).symm u
    have hu_eq : regSimplexVertexEquiv d hd i_u = u :=
      (regSimplexVertexEquiv d hd).apply_symm_apply u
    have hcard_eq : (P.facets.filter (fun F ↦ u ∈ F.vertices)).card =
        ((Finset.univ : Finset (Fin (d + 1))).filter
          (fun j ↦ u ∈ (regSimplexFacet d hd j).vertices)).card := by
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun x ↦ ⟨(regSimplexFacetEquiv d hd).symm x.1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by
              have hm := (Finset.mem_filter.mp x.2).2
              change u ∈ (regSimplexFacetEquiv d hd ((regSimplexFacetEquiv d hd).symm x.1)).vertices
              rwa [(regSimplexFacetEquiv d hd).apply_symm_apply x.1]⟩⟩
          invFun := fun y ↦ ⟨regSimplexFacet d hd y.1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp y.2).2⟩⟩
          left_inv := fun x ↦ Subtype.ext ((regSimplexFacetEquiv d hd).apply_symm_apply x.1)
          right_inv := fun y ↦ Subtype.ext ((regSimplexFacetEquiv d hd).symm_apply_apply y.1) }
    rw [hcard_eq]
    have hfilt : ((Finset.univ : Finset (Fin (d + 1))).filter
        (fun j ↦ u ∈ (regSimplexFacet d hd j).vertices)) = Finset.univ.erase i_u := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        regSimplexFacet_vertices, ← hu_eq,
        (regSimplexVertexEquiv d hd).injective.mem_finset_image]
      exact ⟨fun h ↦ ⟨h.1.symm, trivial⟩, fun h ↦ ⟨h.1.symm, trivial⟩⟩
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ i_u), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
  · let i_u := (regSimplexVertexEquiv d hd).symm u
    let i_v := (regSimplexVertexEquiv d hd).symm v
    have hu_eq : regSimplexVertexEquiv d hd i_u = u :=
      (regSimplexVertexEquiv d hd).apply_symm_apply u
    have hv_eq : regSimplexVertexEquiv d hd i_v = v :=
      (regSimplexVertexEquiv d hd).apply_symm_apply v
    have hij : i_u ≠ i_v := fun h ↦ hadj.1 (hu_eq ▸ hv_eq ▸ congrArg _ h)
    have hcard_eq : (P.facets.filter (fun F ↦ u ∈ F.vertices ∧ v ∈ F.vertices)).card =
        ((Finset.univ : Finset (Fin (d + 1))).filter
          (fun j ↦ u ∈ (regSimplexFacet d hd j).vertices ∧
            v ∈ (regSimplexFacet d hd j).vertices)).card := by
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun x ↦ ⟨(regSimplexFacetEquiv d hd).symm x.1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by
              have hm := (Finset.mem_filter.mp x.2).2
              change u ∈
                  (regSimplexFacetEquiv d hd ((regSimplexFacetEquiv d hd).symm x.1)).vertices ∧
                v ∈ (regSimplexFacetEquiv d hd ((regSimplexFacetEquiv d hd).symm x.1)).vertices
              rwa [(regSimplexFacetEquiv d hd).apply_symm_apply x.1]⟩⟩
          invFun := fun y ↦ ⟨regSimplexFacet d hd y.1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp y.2).2⟩⟩
          left_inv := fun x ↦ Subtype.ext ((regSimplexFacetEquiv d hd).apply_symm_apply x.1)
          right_inv := fun y ↦ Subtype.ext ((regSimplexFacetEquiv d hd).symm_apply_apply y.1) }
    rw [hcard_eq]
    have hfilt : ((Finset.univ : Finset (Fin (d + 1))).filter
        (fun j ↦ u ∈ (regSimplexFacet d hd j).vertices ∧
          v ∈ (regSimplexFacet d hd j).vertices)) =
        (Finset.univ.erase i_u).erase i_v := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        regSimplexFacet_vertices, ← hu_eq, ← hv_eq,
        (regSimplexVertexEquiv d hd).injective.mem_finset_image]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.1.symm, h1.1.symm, trivial⟩,
        fun ⟨h2, h1, _⟩ ↦ ⟨⟨h1.symm, trivial⟩, ⟨h2.symm, trivial⟩⟩⟩
    have hiv_er : i_v ∈ Finset.univ.erase i_u :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ i_v⟩
    rw [hfilt, Finset.card_erase_of_mem hiv_er, Finset.card_erase_of_mem (Finset.mem_univ i_u),
      Finset.card_univ, Fintype.card_fin]
    omega

theorem regularSimplex_complete_spectralGap {d : ℕ} (hd : 3 ≤ d) {c₀ : ℝ}
    (hc₀_pos : 0 < c₀) (c_fn : (regularSimplex d hd).Vertex → (regularSimplex d hd).Vertex → ℝ)
    (m_fn : (regularSimplex d hd).Vertex → ℝ)
    (hc_fn : ∀ u v, c_fn u v = if u ≠ v then c₀ else 0)
    (hm_fn : ∀ u, m_fn u = 1 / ((d : ℝ) + 1)) :
    graphSpectralGap (regularSimplex d hd) c_fn m_fn = c₀ * ((d : ℝ) + 1) ^ 2 := by
  let P := regularSimplex d hd
  have hd_add1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  let eV := regSimplexVertexEquiv d hd
  have hnbhd : ∀ u : P.Vertex, P.oneSkeleton.neighborFinset u = Finset.univ.erase u := by
    intro u; ext v
    rw [SimpleGraph.mem_neighborFinset, regularSimplex_adj_iff hd u v, Finset.mem_erase]
    exact ⟨fun h ↦ ⟨h.symm, Finset.mem_univ v⟩, fun h ↦ h.1.symm⟩
  have hform_eq : ∀ f : P.Vertex → ℝ,
      graphDirichletForm P c_fn f = c₀ * ((d : ℝ) + 1) ^ 2 * discreteVar P m_fn f := by
    intro f
    let g : Fin (d + 1) → ℝ := fun i ↦ f (eV i)
    have hdir : graphDirichletForm P c_fn f =
        (c₀ / 2) * ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (g i - g j) ^ 2 := by
      unfold graphDirichletForm
      have hrow : ∀ u : P.Vertex,
          (∑ v ∈ P.oneSkeleton.neighborFinset u, c_fn u v * (f u - f v) ^ 2) =
            c₀ * ∑ v : P.Vertex, (f u - f v) ^ 2 := by
        intro u
        rw [hnbhd u, ← Finset.add_sum_erase _ _ (Finset.mem_univ u), sub_self, sq, mul_zero,
          zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [hc_fn u v, ite_eq_left (Finset.mem_erase.mp hv).1.symm]
      simp_rw [hrow, ← Finset.mul_sum]
      rw [← eV.sum_comp (fun u ↦ ∑ v : P.Vertex, (f u - f v) ^ 2)]
      have hcomp2 : ∀ i : Fin (d + 1),
          (∑ v : P.Vertex, (f (eV i) - f v) ^ 2) = ∑ j : Fin (d + 1), (g i - g j) ^ 2 :=
        fun i ↦ (eV.sum_comp (fun v ↦ (f (eV i) - f v) ^ 2)).symm
      simp_rw [hcomp2]; ring
    have hmean : discreteMean P m_fn f = (∑ j : Fin (d + 1), g j) / ((d : ℝ) + 1) := by
      unfold discreteMean
      simp_rw [hm_fn, ← Finset.sum_mul]
      rw [← eV.sum_comp f]; dsimp only [g]; ring
    have hvar : discreteVar P m_fn f =
        (1 / (2 * ((d : ℝ) + 1) ^ 2)) *
          ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (g i - g j) ^ 2 := by
      unfold discreteVar
      simp_rw [hm_fn, hmean, ← Finset.sum_mul]
      rw [← eV.sum_comp (fun u ↦ (f u - (∑ j : Fin (d + 1), g j) / ((d : ℝ) + 1)) ^ 2)]
      change (∑ i : Fin (d + 1), (g i - (∑ j : Fin (d + 1), g j) / ((d : ℝ) + 1)) ^ 2) *
          (1 / ((d : ℝ) + 1)) =
        (1 / (2 * ((d : ℝ) + 1) ^ 2)) * ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (g i - g j) ^ 2
      have hm_cent := v3_mean_centered_sq_sum_eq (d := d + 1)
        (by positivity : ((d + 1 : ℕ) : ℝ) ≠ 0) g
      push_cast at hm_cent
      rw [hm_cent]
      set S_g := ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (g i - g j) ^ 2
      set D1 := (d : ℝ) + 1
      calc (1 / (2 * D1) * S_g) * (1 / D1)
          = ((1 / (2 * D1)) * (1 / D1)) * S_g := by ring
        _ = (1 / (2 * D1 ^ 2)) * S_g := by
            congr 1
            rw [one_div_mul_one_div_rev]
            congr 1; ring
    rw [hdir, hvar]
    set S_g := ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (g i - g j) ^ 2
    set D1 := (d : ℝ) + 1
    have hD1_cancel : D1 ^ 2 * (1 / (2 * D1 ^ 2)) = 1 / 2 := by
      rw [mul_one_div, div_eq_div_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 hd_add1_pos.ne'))
        two_ne_zero]
      ring
    calc (c₀ / 2) * S_g
        = c₀ * (1 / 2) * S_g := by ring
      _ = c₀ * (D1 ^ 2 * (1 / (2 * D1 ^ 2))) * S_g := by rw [hD1_cancel]
      _ = c₀ * D1 ^ 2 * ((1 / (2 * D1 ^ 2)) * S_g) := by ring
  let u₀ := eV ⟨0, by omega⟩; let u₁ := eV ⟨1, by omega⟩
  have hu01 : u₀ ≠ u₁ := eV.injective.ne (Fin.ne_of_val_ne Nat.zero_ne_one)
  let f₀ : P.Vertex → ℝ := fun w ↦ if w = u₀ then 1 else if w = u₁ then -1 else 0
  have hf₀_mean0 : discreteMean P m_fn f₀ = 0 := by
    unfold discreteMean
    simp_rw [hm_fn, ← Finset.sum_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₀)]
    have hu₁_er : u₁ ∈ Finset.univ.erase u₀ :=
      Finset.mem_erase.mpr ⟨hu01.symm, Finset.mem_univ u₁⟩
    rw [← Finset.add_sum_erase _ _ hu₁_er]
    have h0 : f₀ u₀ = 1 := by dsimp only [f₀]; rw [ite_eq_left rfl]
    have h1 : f₀ u₁ = -1 := by dsimp only [f₀]; rw [ite_eq_right hu01.symm, ite_eq_left rfl]
    have hrest : ∀ w ∈ (Finset.univ.erase u₀).erase u₁, f₀ w = 0 := fun w hw ↦ by
      dsimp only [f₀]
      rw [ite_eq_right (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1,
        ite_eq_right (Finset.mem_erase.mp hw).1]
    rw [h0, h1, Finset.sum_eq_zero hrest]; ring
  have hf₀_var_pos : 0 < discreteVar P m_fn f₀ := by
    unfold discreteVar; rw [hf₀_mean0]
    have hinv_nn : 0 ≤ 1 / ((d : ℝ) + 1) := one_div_nonneg.mpr hd_add1_pos.le
    have hinv_pos : 0 < 1 / ((d : ℝ) + 1) := one_div_pos.mpr hd_add1_pos
    have h0 : f₀ u₀ = 1 := by dsimp only [f₀]; rw [ite_eq_left rfl]
    have hpos0 : 0 < (f₀ u₀ - 0) ^ 2 * m_fn u₀ := by
      rw [hm_fn, h0, sub_zero, one_pow, one_mul]; exact hinv_pos
    exact lt_of_lt_of_le hpos0
      (Finset.single_le_sum (f := fun w : P.Vertex ↦ (f₀ w - 0) ^ 2 * m_fn w)
        (fun w _ ↦ mul_nonneg (sq_nonneg _) (by rw [hm_fn]; exact hinv_nn))
        (Finset.mem_univ u₀))
  unfold graphSpectralGap
  have hmem0 : c₀ * ((d : ℝ) + 1) ^ 2 ∈ graphRayleighSet P c_fn m_fn :=
    ⟨f₀, hf₀_var_pos, by rw [hform_eq f₀, mul_div_cancel_right₀ _ hf₀_var_pos.ne']⟩
  have hbdd : BddBelow (graphRayleighSet P c_fn m_fn) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨f, hvp, rfl⟩
    rw [hform_eq f, mul_div_cancel_right₀ _ hvp.ne']; positivity
  refine le_antisymm (csInf_le hbdd hmem0) (le_csInf ⟨_, hmem0⟩ ?_)
  rintro _ ⟨f, hvp, rfl⟩
  rw [hform_eq f, mul_div_cancel_right₀ _ hvp.ne']

/-- **Exact Spectral & Markov Invariants on `regularSimplex d hd` (`L2263–2264`)**:
for every pulling triangulation `T : PullingTriangulation (regularSimplex d hd)`:
- `T.baryWeight u = 1 / (d + 1)`,
- `routedConductance _ T u v = if u ≠ v then 2 * (d - 1)^2 / (d * (d + 1)) else 0`,
- `maxConductanceDeg _ T = 2 * (d - 1)^2`,
- `graphSpectralGap _ (routedConductance _ T) T.baryWeight = 2 * (d + 1) * (d - 1)^2 / d`,
- `spectralGapStd _ T = (d + 1) / d` and `spectralGapRW (regularSimplex d hd) = (d + 1) / d`. -/
theorem regularSimplex_spectral_invariants (d : ℕ) (hd : 3 ≤ d)
    (T : PullingTriangulation (regularSimplex d hd)) :
    (∀ u : (regularSimplex d hd).Vertex, T.baryWeight u = 1 / ((d : ℝ) + 1)) ∧
    (∀ u v : (regularSimplex d hd).Vertex,
      routedConductance (regularSimplex d hd) T u v =
        if u ≠ v then 2 * ((d : ℝ) - 1) ^ 2 / ((d : ℝ) * ((d : ℝ) + 1)) else 0) ∧
    maxConductanceDeg (regularSimplex d hd) T = 2 * ((d : ℝ) - 1) ^ 2 ∧
    graphSpectralGap (regularSimplex d hd)
        (routedConductance (regularSimplex d hd) T) T.baryWeight =
      2 * ((d : ℝ) + 1) * ((d : ℝ) - 1) ^ 2 / (d : ℝ) ∧
    spectralGapStd (regularSimplex d hd) T = ((d : ℝ) + 1) / (d : ℝ) ∧
    spectralGapRW (regularSimplex d hd) = ((d : ℝ) + 1) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := Nat.cast_le.mpr hd
    linarith
  have hd_add1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  obtain ⟨hIncV, hIncE⟩ := regularSimplex_incV_and_incE hd
  have hEdge1 : ∀ (F : (regularSimplex d hd).Facet),
      ∀ u ∈ F.vertices, ∀ v ∈ F.vertices, u ≠ v → ‖u.1 - v.1‖ = 1 := by
    intro _ u _ v _ hne
    let i := (regSimplexVertexEquiv d hd).symm u
    let j := (regSimplexVertexEquiv d hd).symm v
    have hij : i ≠ j := fun h ↦ hne ((regSimplexVertexEquiv d hd).symm.injective h)
    have hu : u.1 = regSimplexVert d i :=
      congrArg Subtype.val ((regSimplexVertexEquiv d hd).apply_symm_apply u).symm
    have hv : v.1 = regSimplexVert d j :=
      congrArg Subtype.val ((regSimplexVertexEquiv d hd).apply_symm_apply v).symm
    rw [hu, hv]; exact norm_regSimplexVert_sub (by omega) hij
  obtain ⟨hbary_raw, hcond_raw⟩ := equilateral_simplicial_pulling_weights (regularSimplex d hd) hd
    (regularSimplex_isSimplicial d hd) one_pos hEdge1 hIncV hIncE T
  have hbary : ∀ u : (regularSimplex d hd).Vertex, T.baryWeight u = 1 / ((d : ℝ) + 1) := by
    intro u; rw [hbary_raw u, regularSimplex_card_facets d hd]
    push_cast; field_simp [hd_pos.ne', hd_add1_pos.ne']
  have hcond : ∀ u v : (regularSimplex d hd).Vertex,
      routedConductance (regularSimplex d hd) T u v =
        if u ≠ v then 2 * ((d : ℝ) - 1) ^ 2 / ((d : ℝ) * ((d : ℝ) + 1)) else 0 := by
    intro u v
    have hadj_iff := regularSimplex_adj_iff hd u v
    rw [hcond_raw u v, regularSimplex_card_facets d hd]
    by_cases huv : u ≠ v
    · rw [ite_eq_left (hadj_iff.mpr huv), ite_eq_left huv, Nat.cast_sub (by omega : 1 ≤ d)]
      push_cast; field_simp [hd_pos.ne', hd_add1_pos.ne']
    · rw [ite_eq_right (mt hadj_iff.mp huv), ite_eq_right huv]
  have hnbhd : ∀ u : (regularSimplex d hd).Vertex,
      (regularSimplex d hd).oneSkeleton.neighborFinset u = Finset.univ.erase u := by
    intro u; ext v
    rw [SimpleGraph.mem_neighborFinset, regularSimplex_adj_iff hd u v, Finset.mem_erase]
    exact ⟨fun h ↦ ⟨h.symm, Finset.mem_univ v⟩, fun h ↦ h.1.symm⟩
  have hdeg_u : ∀ u : (regularSimplex d hd).Vertex,
      (regularSimplex d hd).oneSkeleton.degree u = d := by
    intro u
    rw [← (regularSimplex d hd).oneSkeleton.card_neighborFinset_eq_degree, hnbhd u,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
      regularSimplex_card_vertex d hd, Nat.add_sub_cancel]
  have hMdeg : maxConductanceDeg (regularSimplex d hd) T = 2 * ((d : ℝ) - 1) ^ 2 := by
    unfold maxConductanceDeg maxConductanceDegOf
    have hconst : ∀ u : (regularSimplex d hd).Vertex,
        (∑ v ∈ (regularSimplex d hd).oneSkeleton.neighborFinset u,
          routedConductance (regularSimplex d hd) T u v) / T.baryWeight u =
          2 * ((d : ℝ) - 1) ^ 2 := by
      intro u; rw [hbary u, hnbhd u]
      have hc_er : ∀ v ∈ Finset.univ.erase u,
          routedConductance (regularSimplex d hd) T u v =
            2 * ((d : ℝ) - 1) ^ 2 / ((d : ℝ) * ((d : ℝ) + 1)) := fun v hv ↦ by
        rw [hcond u v, ite_eq_left (Finset.mem_erase.mp hv).1.symm]
      rw [Finset.sum_congr rfl hc_er, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
        regularSimplex_card_vertex d hd, Nat.add_sub_cancel, nsmul_eq_mul]
      field_simp [hd_pos.ne', hd_add1_pos.ne']
    refine le_antisymm (Finset.sup'_le _ _ fun u _ ↦ (hconst u).le) ?_
    let u₀ := regSimplexVertexEquiv d hd 0
    exact (hconst u₀).symm.trans_le (Finset.le_sup'
      (fun u : (regularSimplex d hd).Vertex ↦
        (∑ v ∈ (regularSimplex d hd).oneSkeleton.neighborFinset u,
          routedConductance (regularSimplex d hd) T u v) / T.baryWeight u)
      (Finset.mem_univ u₀))
  have hgap : graphSpectralGap (regularSimplex d hd)
      (routedConductance (regularSimplex d hd) T) T.baryWeight =
      2 * ((d : ℝ) + 1) * ((d : ℝ) - 1) ^ 2 / (d : ℝ) := by
    rw [regularSimplex_complete_spectralGap hd (by positivity) _ _ hcond hbary]
    field_simp [hd_pos.ne', hd_add1_pos.ne']
  have hstd : spectralGapStd (regularSimplex d hd) T = ((d : ℝ) + 1) / (d : ℝ) := by
    have hM_eq : maxConductanceDegOf (regularSimplex d hd)
        (routedConductance (regularSimplex d hd) T) T.baryWeight =
        2 * ((d : ℝ) - 1) ^ 2 := hMdeg
    unfold spectralGapStd spectralGapStdOf
    rw [hgap, hM_eq]; field_simp [hd_pos.ne', hd1_pos.ne']
  have hrw : spectralGapRW (regularSimplex d hd) = ((d : ℝ) + 1) / (d : ℝ) := by
    unfold spectralGapRW
    have h2E : 2 * ((regularSimplex d hd).oneSkeleton.edgeFinset.card : ℝ) =
        ((d : ℝ) + 1) * (d : ℝ) := by
      have hdeg_sum : ∑ w : (regularSimplex d hd).Vertex,
          ((regularSimplex d hd).oneSkeleton.degree w : ℝ) =
          2 * ((regularSimplex d hd).oneSkeleton.edgeFinset.card : ℝ) := by
        exact_mod_cast (regularSimplex d hd).oneSkeleton.sum_degrees_eq_twice_card_edges
      rw [← hdeg_sum]
      simp_rw [hdeg_u, Finset.sum_const, Finset.card_univ, regularSimplex_card_vertex d hd,
        nsmul_eq_mul]
      push_cast; ring
    have hrw_m : ∀ u : (regularSimplex d hd).Vertex,
        stationaryRW (regularSimplex d hd) u = 1 / ((d : ℝ) + 1) := by
      intro u; unfold stationaryRW
      rw [hdeg_u u, h2E]; field_simp [hd_pos.ne', hd_add1_pos.ne']
    have hrw_c : ∀ u v : (regularSimplex d hd).Vertex,
        conductanceRW (regularSimplex d hd) u v =
          if u ≠ v then 1 / (((d : ℝ) + 1) * (d : ℝ)) else 0 := by
      intro u v; unfold conductanceRW
      have hadj_iff := regularSimplex_adj_iff hd u v
      by_cases huv : u ≠ v
      · rw [ite_eq_left (hadj_iff.mpr huv), ite_eq_left huv, h2E]
      · rw [ite_eq_right (mt hadj_iff.mp huv), ite_eq_right huv]
    rw [regularSimplex_complete_spectralGap hd (by positivity) _ _ hrw_c hrw_m]
    field_simp [hd_pos.ne', hd_add1_pos.ne']
  exact ⟨hbary, hcond, hMdeg, hgap, hstd, hrw⟩

end RegularSimplex


/-! ### Reusable Exposed-Subface & Full-Dimensional Interior Helpers -/

/-- If a continuous linear functional `ℓ` attains a common value `M` on `p '' S` (`S` nonempty) and
is strictly smaller than `M` on all `p i` with `i ∉ S`, then `convexHull ℝ (p '' S)` is an exposed
face of `convexHull ℝ (Set.range p)`. -/
theorem isExposed_convexHull_of_strict_max {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Euc d) (S : Finset ι) (hS : S.Nonempty) (ℓ : Euc d →L[ℝ] ℝ) (M : ℝ)
    (h_eq : ∀ i ∈ S, ℓ (p i) = M) (h_lt : ∀ i, i ∉ S → ℓ (p i) < M) :
    IsExposed ℝ (convexHull ℝ (Set.range p)) (convexHull ℝ (p '' (S : Set ι))) := by
  refine fun _ ↦ ⟨ℓ, ?_⟩
  obtain ⟨i₀, hi₀⟩ := hS
  have hi₀_mem : p i₀ ∈ convexHull ℝ (Set.range p) := subset_convexHull ℝ _ ⟨i₀, rfl⟩
  have h_le_all : ∀ i : ι, ℓ (p i) ≤ M := fun i ↦
    if hi : i ∈ S then (h_eq i hi).le else (h_lt i hi).le
  have hℓ_le_M : ∀ y ∈ convexHull ℝ (Set.range p), ℓ y ≤ M := by
    intro y hy
    rw [convexHull_eq] at hy
    obtain ⟨κ, t, w, q, hw₀, hw₁, hq, hy_cm⟩ := hy
    have hsum : ∑ m ∈ t, w m • q m = y := by
      rwa [Finset.centerMass_eq_of_sum_1 _ _ hw₁] at hy_cm
    rw [← hsum, map_sum]
    simp_rw [map_smul, smul_eq_mul]
    calc ∑ m ∈ t, w m * ℓ (q m)
        ≤ ∑ m ∈ t, w m * M := Finset.sum_le_sum fun m hm ↦ by
          obtain ⟨i, hqi⟩ := hq m hm; rw [← hqi]
          exact mul_le_mul_of_nonneg_left (h_le_all i) (hw₀ m hm)
      _ = M := by rw [← Finset.sum_mul, hw₁, one_mul]
  ext x
  constructor
  · intro hx
    have hx_P : x ∈ convexHull ℝ (Set.range p) :=
      convexHull_mono (Set.image_subset_range _ _) hx
    have hℓ_x : ℓ x = M := by
      rw [convexHull_eq] at hx
      obtain ⟨κ, t, w, q, _, hw₁, hq, hx_cm⟩ := hx
      have hsum : ∑ m ∈ t, w m • q m = x := by
        rwa [Finset.centerMass_eq_of_sum_1 _ _ hw₁] at hx_cm
      rw [← hsum, map_sum]
      simp_rw [map_smul, smul_eq_mul]
      have hcongr : ∀ m ∈ t, w m * ℓ (q m) = w m * M := fun m hm ↦ by
        obtain ⟨i, hiS, hqi⟩ := hq m hm
        rw [← hqi, h_eq i (Finset.mem_coe.mp hiS)]
      rw [Finset.sum_congr rfl hcongr, ← Finset.sum_mul, hw₁, one_mul]
    exact ⟨hx_P, fun y hy ↦ (hℓ_le_M y hy).trans_eq hℓ_x.symm⟩
  · rintro ⟨hx_P, hmax⟩
    have hM_le : M ≤ ℓ x := (h_eq i₀ hi₀).symm.trans_le (hmax (p i₀) hi₀_mem)
    have hℓ_x : ℓ x = M := le_antisymm (hℓ_le_M x hx_P) hM_le
    rw [convexHull_eq] at hx_P
    obtain ⟨κ, t, w, q, hw₀, hw₁, hq, hx_cm⟩ := hx_P
    have hsum : ∑ m ∈ t, w m • q m = x := by
      rwa [Finset.centerMass_eq_of_sum_1 _ _ hw₁] at hx_cm
    have hgap0 : ∑ m ∈ t, w m * (M - ℓ (q m)) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw₁, one_mul, ← smul_eq_mul,
        ← map_smul, ← map_sum, hsum, hℓ_x, sub_self]
    have hterm_nn : ∀ m ∈ t, 0 ≤ w m * (M - ℓ (q m)) := fun m hm ↦ by
      obtain ⟨i, hqi⟩ := hq m hm; rw [← hqi]
      exact mul_nonneg (hw₀ m hm) (sub_nonneg.mpr (h_le_all i))
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hgap0
    let t_pos := t.filter fun m ↦ 0 < w m
    have hsum_pos : ∑ m ∈ t_pos, w m = 1 := by
      rw [← hw₁]
      refine Finset.sum_subset (Finset.filter_subset _ t) fun m hm hnot ↦ ?_
      have hle : w m ≤ 0 := not_lt.mp fun hp ↦ hnot (Finset.mem_filter.mpr ⟨hm, hp⟩)
      exact le_antisymm hle (hw₀ m hm)
    have hcomb_pos : ∑ m ∈ t_pos, w m • q m = x := by
      rw [← hsum]
      refine Finset.sum_subset (Finset.filter_subset _ t) fun m hm hnot ↦ ?_
      have hle : w m ≤ 0 := not_lt.mp fun hp ↦ hnot (Finset.mem_filter.mpr ⟨hm, hp⟩)
      rw [le_antisymm hle (hw₀ m hm), zero_smul]
    rw [← hcomb_pos]
    refine (convex_convexHull ℝ _).sum_mem (fun m hm ↦ (Finset.mem_filter.mp hm).2.le) hsum_pos
      fun m hm ↦ ?_
    obtain ⟨hm_t, hw_pos⟩ := Finset.mem_filter.mp hm
    obtain ⟨i, hqi⟩ := hq m hm_t
    have hM_eq : M - ℓ (q m) = 0 := (mul_eq_zero.mp (hall0 m hm_t)).resolve_left hw_pos.ne'
    have hiS : i ∈ S := by
      by_contra hnotS
      have hlt := h_lt i hnotS
      rw [hqi] at hlt
      linarith
    exact subset_convexHull ℝ _ ⟨i, Finset.mem_coe.mpr hiS, hqi⟩

/-- Any affinely independent `(d + 1)`-tuple in `Euc d` (`1 ≤ d`) spans a `d`-simplex with nonempty
ambient `interior`. -/
theorem interior_convexHull_nonempty_of_affineIndependent {d : ℕ} (hd : 1 ≤ d)
    (p : Fin (d + 1) → Euc d) (haff : AffineIndependent ℝ p) :
    (interior (convexHull ℝ (Set.range p))).Nonempty := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  let e : Fin d → Euc d := fun i ↦ p i.succ - p 0
  have hli_sub := (affineIndependent_iff_linearIndependent_vsub ℝ p 0).mp haff
  have hli : LinearIndependent ℝ e := by
    let emb : Fin d ↪ {j : Fin (d + 1) // j ≠ 0} :=
      ⟨fun i ↦ ⟨i.succ, Fin.succ_ne_zero i⟩, fun i₁ i₂ h ↦ Fin.succ_inj.mp (congrArg Subtype.val h)⟩
    exact hli_sub.comp emb emb.injective
  let L_lin : (Fin d → ℝ) →ₗ[ℝ] Euc d := Fintype.linearCombination ℝ e
  have hinj : Function.Injective L_lin := fun a b hab ↦ funext fun i ↦ sub_eq_zero.mp <|
    Fintype.linearIndependent_iff.mp hli (a - b)
      (by change L_lin (a - b) = 0; rw [map_sub, hab, sub_self]) i
  have hfr_eq : Module.finrank ℝ (Fin d → ℝ) = Module.finrank ℝ (Euc d) := by
    rw [Module.finrank_fin_fun, finrank_euclideanSpace, Fintype.card_fin]
  have hbij : Function.Bijective L_lin :=
    ⟨hinj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr_eq |>.mp hinj⟩
  let L_cle : (Fin d → ℝ) ≃L[ℝ] Euc d :=
    (LinearEquiv.ofBijective L_lin hbij).toContinuousLinearEquiv
  let c₀ : Euc d := p 0 + ∑ i : Fin d, (1 / ((d : ℝ) + 1)) • e i
  let δ : ℝ := 1 / (2 * ((d : ℝ) + 1) * (d : ℝ) * (‖L_cle.symm.toContinuousLinearMap‖ + 1))
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    have hnorm_nn : 0 ≤ ‖L_cle.symm.toContinuousLinearMap‖ := norm_nonneg _
    positivity
  refine ⟨c₀, mem_interior_iff_exists_ball.mpr ⟨δ, hδ_pos, fun x hx ↦ ?_⟩⟩
  let u : Fin d → ℝ := L_cle.symm (x - c₀)
  have hu_bound : ∀ i : Fin d, |u i| < 1 / (2 * ((d : ℝ) + 1) * (d : ℝ)) := by
    intro i
    have hx_lt : ‖x - c₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hnorm_pos : 0 < ‖L_cle.symm.toContinuousLinearMap‖ + 1 := by
      linarith [norm_nonneg L_cle.symm.toContinuousLinearMap]
    calc |u i|
        = ‖u i‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖u‖ := norm_le_pi_norm u i
      _ ≤ ‖L_cle.symm.toContinuousLinearMap‖ * ‖x - c₀‖ :=
          L_cle.symm.toContinuousLinearMap.le_opNorm _
      _ < (‖L_cle.symm.toContinuousLinearMap‖ + 1) * δ := by
          nlinarith [norm_nonneg (x - c₀), norm_nonneg L_cle.symm.toContinuousLinearMap]
      _ = 1 / (2 * ((d : ℝ) + 1) * (d : ℝ)) := by
          dsimp only [δ]
          field_simp [hd_pos.ne', hd1_pos.ne', hnorm_pos.ne']
  let w : Fin (d + 1) → ℝ := Fin.cases
    (1 / ((d : ℝ) + 1) - ∑ i : Fin d, u i)
    (fun i ↦ 1 / ((d : ℝ) + 1) + u i)
  have hw_nn : ∀ j : Fin (d + 1), 0 ≤ w j := by
    refine Fin.cases ?_ (fun i ↦ ?_)
    · simp only [w, Fin.cases_zero]
      have hsum_le : ∑ i : Fin d, u i ≤ (d : ℝ) * (1 / (2 * ((d : ℝ) + 1) * (d : ℝ))) := by
        calc ∑ i : Fin d, u i
            ≤ ∑ i : Fin d, |u i| := Finset.sum_le_sum fun i _ ↦ le_abs_self (u i)
          _ ≤ ∑ _i : Fin d, (1 / (2 * ((d : ℝ) + 1) * (d : ℝ))) :=
              Finset.sum_le_sum fun i _ ↦ (hu_bound i).le
          _ = (d : ℝ) * (1 / (2 * ((d : ℝ) + 1) * (d : ℝ))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsimp : (d : ℝ) * (1 / (2 * ((d : ℝ) + 1) * (d : ℝ))) =
          (1 / 2 : ℝ) * (1 / ((d : ℝ) + 1)) := by
        field_simp [hd_pos.ne', hd1_pos.ne']
      rw [hsimp] at hsum_le
      have hinv_pos : (0 : ℝ) < 1 / ((d : ℝ) + 1) := one_div_pos.mpr hd1_pos
      linarith
    · simp only [w, Fin.cases_succ]
      have hle : |u i| ≤ 1 / ((d : ℝ) + 1) := by
        refine (hu_bound i).le.trans ?_
        rw [div_le_div_iff_of_pos_left one_pos (by positivity) hd1_pos]
        have hd1_le : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
        nlinarith
      linarith [(abs_le.mp hle).1]
  have hw_sum : ∑ j : Fin (d + 1), w j = 1 := by
    rw [Fin.sum_univ_succ]
    simp only [w, Fin.cases_zero, Fin.cases_succ, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd1_pos.ne']
    ring
  have hx_eq : ∑ j : Fin (d + 1), w j • p j = x := by
    have hLu : ∑ i : Fin d, u i • e i = x - c₀ := L_cle.apply_symm_apply (x - c₀)
    rw [Fin.sum_univ_succ]
    simp only [w, Fin.cases_zero, Fin.cases_succ]
    have hcalc : (1 / ((d : ℝ) + 1) - ∑ i : Fin d, u i) • p 0 +
        ∑ i : Fin d, (1 / ((d : ℝ) + 1) + u i) • p i.succ =
        (1 / ((d : ℝ) + 1) + ∑ i : Fin d, (1 / ((d : ℝ) + 1))) • p 0 +
          ∑ i : Fin d, (1 / ((d : ℝ) + 1)) • (p i.succ - p 0) +
          ∑ i : Fin d, u i • (p i.succ - p 0) := by
      simp_rw [sub_smul, add_smul, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_smul]
      abel
    rw [hcalc]
    have h1 : 1 / ((d : ℝ) + 1) + ∑ _i : Fin d, (1 / ((d : ℝ) + 1)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hd1_pos.ne']; ring
    rw [h1, one_smul]
    change c₀ + ∑ i : Fin d, u i • e i = x
    rw [hLu, add_sub_cancel]
  rw [← hx_eq]
  exact (convex_convexHull ℝ _).sum_mem (fun j _ ↦ hw_nn j) hw_sum
    fun j _ ↦ subset_convexHull ℝ _ ⟨j, rfl⟩

/-! ### 2. Regular $d$-Cross-Polytope `crossPolytope d hd` ($\beta_d$, L2266–2270) -/

section CrossPolytope

/-- Sign scalar `+1` (`true`) or `-1` (`false`) for cross-polytope vertices and facets. -/
def crossSign (b : Bool) : ℝ := if b then 1 else -1

-- tier: T0
@[simp]
theorem crossSign_sq (b : Bool) : (crossSign b) ^ 2 = 1 := by
  cases b <;> norm_num [crossSign]

-- tier: T0
@[simp]
theorem abs_crossSign (b : Bool) : |crossSign b| = 1 := by
  cases b <;> norm_num [crossSign]

-- tier: T0
theorem crossSign_mul_self (b : Bool) : crossSign b * crossSign b = 1 := by
  cases b <;> norm_num [crossSign]

-- tier: T0
theorem crossSign_mul_eq_one_iff (a b : Bool) : crossSign a * crossSign b = 1 ↔ a = b := by
  cases a <;> cases b <;> norm_num [crossSign]

/-- Signed basis vertex $\pm e_i \in \mathbb{R}^d$ indexed by `p : Fin d × Bool`. -/
def crossVert (d : ℕ) (p : Fin d × Bool) : Euc d :=
  crossSign p.2 • eucBasis p.1

-- tier: T1
theorem crossVert_apply {d : ℕ} (p : Fin d × Bool) (j : Fin d) :
    crossVert d p j = if j = p.1 then crossSign p.2 else 0 := by
  unfold crossVert
  rw [PiLp.smul_apply, eucBasis_apply, smul_eq_mul]
  split_ifs <;> ring

theorem injective_crossVert (d : ℕ) : Function.Injective (crossVert d) := by
  rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
  have hi : i₁ = i₂ := by
    by_contra hne
    have h1 := congrArg (fun x : Euc d ↦ x i₁) h
    simp only [crossVert_apply, ↓reduceIte, hne, crossSign] at h1
    cases b₁ <;> norm_num at h1
  subst hi
  have hb := congrArg (fun x : Euc d ↦ x i₁) h
  simp only [crossVert_apply, ↓reduceIte, crossSign] at hb
  cases b₁ <;> cases b₂ <;> first | rfl | norm_num at hb

theorem norm_crossVert {d : ℕ} (p : Fin d × Bool) : ‖crossVert d p‖ = 1 := by
  unfold crossVert
  rw [norm_smul, Real.norm_eq_abs, abs_crossSign, one_mul, norm_eucBasis]

theorem norm_crossVert_sub_of_fst_ne {d : ℕ} {p q : Fin d × Bool} (hne : p.1 ≠ q.1) :
    ‖crossVert d p - crossVert d q‖ = Real.sqrt 2 := by
  refine ((Real.sqrt_eq_iff_eq_sq (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _)).mpr ?_).symm
  symm
  rw [norm_sub_sq_real, norm_crossVert, norm_crossVert]
  have hin : ⟪crossVert d p, crossVert d q⟫ = 0 := by
    unfold crossVert
    rw [real_inner_smul_left, inner_smul_right, inner_eucBasis_left,
      eucBasis_apply, ite_eq_right hne]
    ring
  rw [hin]; ring

theorem l1_norm_crossVert {d : ℕ} (p : Fin d × Bool) :
    ∑ j : Fin d, |crossVert d p j| = 1 := by
  simp_rw [crossVert_apply, apply_ite abs, abs_crossSign, abs_zero, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ _)]

/-- Exact $\ell^1$-ball characterization
$\operatorname{conv}\{\pm e_i\} = \{x : \sum_i |x_i| \le 1\}$.
-/
theorem mem_convexHull_crossVert_iff {d : ℕ} (hd : 1 ≤ d) (x : Euc d) :
    x ∈ convexHull ℝ (Set.range (crossVert d)) ↔ ∑ i : Fin d, |x i| ≤ 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  constructor
  · refine fun hx ↦ convexHull_min (s := Set.range (crossVert d))
      (t := {y : Euc d | ∑ i : Fin d, |y i| ≤ 1}) ?_ ?_ hx
    · rintro _ ⟨p, rfl⟩
      exact (l1_norm_crossVert p).le
    · intro y hy z hz a b ha hb hab
      change ∑ i : Fin d, |(a • y + b • z) i| ≤ 1
      calc ∑ i : Fin d, |(a • y + b • z) i|
          ≤ ∑ i : Fin d, (a * |y i| + b * |z i|) := Finset.sum_le_sum fun i _ ↦ by
            simpa [PiLp.add_apply, PiLp.smul_apply, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
              using abs_add_le (a * y i) (b * z i)
        _ = a * (∑ i : Fin d, |y i|) + b * (∑ i : Fin d, |z i|) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hy ha)
            (mul_le_mul_of_nonneg_left hz hb)
        _ = 1 := by linarith
  · intro hx
    set S := ∑ i : Fin d, |x i|
    let w : Fin d × Bool → ℝ := fun p ↦
      (if p.2 then max (x p.1) 0 else max (-x p.1) 0) + (1 - S) / (2 * (d : ℝ))
    have hw_nn : ∀ p : Fin d × Bool, 0 ≤ w p := fun p ↦ by
      dsimp only [w]
      have h1 : 0 ≤ (1 - S) / (2 * (d : ℝ)) := div_nonneg (sub_nonneg.mpr hx) (by positivity)
      cases p.2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> positivity
    have hw_pair_sum : ∀ i : Fin d, w (i, true) + w (i, false) = |x i| + (1 - S) / (d : ℝ) := by
      intro i
      dsimp only [w]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hmax_abs : max (x i) 0 + max (-x i) 0 = |x i| := by
        rcases le_total 0 (x i) with h0 | h0
        · rw [max_eq_left h0, max_eq_right (by linarith), abs_of_nonneg h0, add_zero]
        · rw [max_eq_right h0, max_eq_left (by linarith), abs_of_nonpos h0, zero_add]
      have h2 : (1 - S) / (2 * (d : ℝ)) + (1 - S) / (2 * (d : ℝ)) = (1 - S) / (d : ℝ) := by
        field_simp [hd_pos.ne']; ring
      linarith
    have hw_pair_diff : ∀ i : Fin d, w (i, true) - w (i, false) = x i := by
      intro i
      dsimp only [w]
      simp only [↓reduceIte, Bool.false_eq_true]
      rcases le_total 0 (x i) with h0 | h0
      · have hneg0 : -x i ≤ 0 := by linarith
        rw [max_eq_left h0, max_eq_right hneg0]; ring
      · have hpos0 : 0 ≤ -x i := by linarith
        rw [max_eq_right h0, max_eq_left hpos0]; ring
    have hw_sum : ∑ p : Fin d × Bool, w p = 1 := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ i : Fin d, (∑ b : Bool, w (i, b)) = w (i, true) + w (i, false) := fun i ↦ by
        rw [Fintype.sum_bool]
      simp_rw [hinner, hw_pair_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      change S + (d : ℝ) * ((1 - S) / (d : ℝ)) = 1
      rw [mul_div_cancel₀ _ hd_pos.ne']
      ring
    have hx_rec : ∑ p : Fin d × Bool, w p • crossVert d p = x := by
      ext j
      have hsum_j : (∑ p : Fin d × Bool, w p • crossVert d p) j =
          ∑ p : Fin d × Bool, w p * crossVert d p j := by simp
      rw [hsum_j, Fintype.sum_prod_type]
      have hrow : ∀ i : Fin d,
          (∑ b : Bool, w (i, b) * crossVert d (i, b) j) = if j = i then x i else 0 := by
        intro i
        rw [Fintype.sum_bool, crossVert_apply, crossVert_apply]
        by_cases hji : j = i
        · rw [ite_eq_left hji, ite_eq_left hji]
          change w (i, true) * crossSign true + w (i, false) * crossSign false =
            if j = i then x i else 0
          rw [ite_eq_left hji]
          have h1 : w (i, true) * crossSign true + w (i, false) * crossSign false =
              w (i, true) - w (i, false) := by norm_num [crossSign]; ring
          rw [h1, hw_pair_diff i]
        · simp [hji]
      simp_rw [hrow, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    rw [← hx_rec]
    exact (convex_convexHull ℝ _).sum_mem (fun p _ ↦ hw_nn p) hw_sum
      fun p _ ↦ subset_convexHull ℝ _ ⟨p, rfl⟩

/-- **Regular $d$-Cross-Polytope (`crossPolytope d hd`, $\beta_d \subset \mathbb{R}^d$)** for
`3 ≤ d` (`AlexandrovSpectralPolytopes-2026.tex` L2266–2270). -/
def crossPolytope (d : ℕ) (hd : 3 ≤ d) : ConvexPolytope d where
  carrier := convexHull ℝ (Set.range (crossVert d))
  pts := Finset.univ.image (crossVert d)
  carrier_eq_convexHull := by simp
  interior_nonempty := by
    have hd1 : 1 ≤ d := by omega
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    refine ⟨0, mem_interior_iff_exists_ball.mpr ⟨1 / (2 * (d : ℝ)), by positivity, fun x hx ↦ ?_⟩⟩
    rw [mem_convexHull_crossVert_iff hd1]
    have hx_lt : ‖x‖ < 1 / (2 * (d : ℝ)) := by simpa [Metric.mem_ball] using hx
    calc ∑ i : Fin d, |x i|
        ≤ ∑ _i : Fin d, ‖x‖ := Finset.sum_le_sum fun i _ ↦ by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      _ = (d : ℝ) * ‖x‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (d : ℝ) * (1 / (2 * (d : ℝ))) := mul_le_mul_of_nonneg_left hx_lt.le hd_pos.le
      _ = 1 / 2 := by field_simp [hd_pos.ne']
      _ ≤ 1 := by norm_num

theorem mem_interior_crossPolytope_iff {d : ℕ} (hd : 3 ≤ d) (x : Euc d) :
    x ∈ interior (crossPolytope d hd).carrier ↔ ∑ i : Fin d, |x i| < 1 := by
  have : NeZero d := ⟨by omega⟩
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  constructor
  · intro hx
    obtain ⟨r, hr, hball⟩ := mem_interior_iff_exists_ball.mp hx
    let s : ℝ := if 0 ≤ x 0 then 1 else -1
    let y : Euc d := x + (r / 2) • (s • eucBasis (0 : Fin d))
    have hy_mem : y ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hs1 : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
      have hsub : y - x = (r / 2) • (s • eucBasis (0 : Fin d)) := add_sub_cancel_left _ _
      rw [hsub, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hs1, norm_eucBasis,
        abs_of_pos (half_pos hr)]
      linarith
    have hy_l1 := (mem_convexHull_crossVert_iff hd1 y).mp (hball hy_mem)
    have hy0 : |y 0| = |x 0| + r / 2 := by
      dsimp only [y]
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, eucBasis_apply, ite_eq_left rfl]
      simp only [smul_eq_mul, mul_one]
      dsimp only [s]
      split_ifs with h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (by positivity)]; ring
      · have hneg : x 0 < 0 := not_le.mp h0
        have hneg2 : x 0 + r / 2 * (-1) < 0 := by linarith
        rw [abs_of_neg hneg, abs_of_neg hneg2]; ring
    have hy_rest : ∀ i ∈ Finset.univ.erase (0 : Fin d), |y i| = |x i| := fun i hi ↦ by
      dsimp only [y]
      rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, eucBasis_apply,
        ite_eq_right (Finset.mem_erase.mp hi).1, smul_zero, smul_zero, add_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d)), hy0,
      Finset.sum_congr rfl hy_rest] at hy_l1
    have htot_x : ∑ i : Fin d, |x i| = |x (0 : Fin d)| +
        ∑ i ∈ Finset.univ.erase (0 : Fin d), |x i| :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d))).symm
    linarith
  · intro hlt
    set δ := (1 - ∑ i : Fin d, |x i|) / (d : ℝ)
    have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) hd_pos
    refine mem_interior_iff_exists_ball.mpr ⟨δ, hδ, fun y hy ↦ ?_⟩
    change y ∈ convexHull ℝ (Set.range (crossVert d))
    rw [mem_convexHull_crossVert_iff hd1]
    have hy_lt : ‖y - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    calc ∑ i : Fin d, |y i|
        = ∑ i : Fin d, |(y - x) i + x i| := by simp [sub_add_cancel]
      _ ≤ ∑ i : Fin d, (‖y - x‖ + |x i|) := Finset.sum_le_sum fun i _ ↦
          (abs_add_le _ _).trans (add_le_add_left
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) i) _)
      _ = (d : ℝ) * ‖y - x‖ + ∑ i : Fin d, |x i| := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ ≤ (d : ℝ) * δ + ∑ i : Fin d, |x i| :=
          add_le_add_left (mul_le_mul_of_nonneg_left hy_lt.le hd_pos.le) _
      _ = 1 := by dsimp only [δ]; rw [mul_div_cancel₀ _ hd_pos.ne']; ring

-- tier: T1
theorem mem_frontier_crossPolytope_iff {d : ℕ} (hd : 3 ≤ d) (x : Euc d) :
    x ∈ frontier (crossPolytope d hd).carrier ↔ ∑ i : Fin d, |x i| = 1 := by
  have hd1 : 1 ≤ d := by omega
  rw [frontier, (crossPolytope d hd).isClosed.closure_eq, Set.mem_sdiff,
    mem_interior_crossPolytope_iff hd, not_lt]
  change (x ∈ convexHull ℝ (Set.range (crossVert d)) ∧ 1 ≤ ∑ i : Fin d, |x i|) ↔ _
  rw [mem_convexHull_crossVert_iff hd1]
  exact ⟨fun h ↦ le_antisymm h.1 h.2, fun h ↦ ⟨h.le, h.ge⟩⟩

/-- Canonical bijection `Fin d × Bool ≃ (crossPolytope d hd).Vertex`. -/
def crossVertexEquiv (d : ℕ) (hd : 3 ≤ d) :
    Fin d × Bool ≃ (crossPolytope d hd).Vertex := by
  have hmem : ∀ p : Fin d × Bool, crossVert d p ∈ (crossPolytope d hd).vertices := by
    intro p
    have hexp := isExposed_convexHull_of_strict_max (crossVert d) {p}
      (Finset.singleton_nonempty p) (innerSL ℝ (crossVert d p)) 1
      (fun q hq ↦ by
        rw [Finset.mem_singleton.mp hq]
        change ⟪crossVert d p, crossVert d p⟫ = 1
        rw [real_inner_self_eq_norm_sq, norm_crossVert, one_pow])
      (fun q hqp ↦ by
        have hne : q ≠ p := fun h ↦ hqp (Finset.mem_singleton.mpr h)
        change ⟪crossVert d p, crossVert d q⟫ < 1
        unfold crossVert
        rw [real_inner_smul_left, inner_smul_right, inner_eucBasis_left,
          eucBasis_apply]
        by_cases hi : p.1 = q.1
        · rw [ite_eq_left hi]
          have hb : p.2 ≠ q.2 := fun hb ↦ hne (Prod.ext hi.symm hb.symm)
          rcases p with ⟨i, bp⟩; rcases q with ⟨j, bq⟩
          cases bp <;> cases bq <;> simp_all [crossSign]
        · rw [ite_eq_right hi]; norm_num)
    simp only [Finset.coe_singleton, Set.image_singleton, convexHull_singleton] at hexp
    exact hexp.isExtreme.mem_extremePoints
  refine Equiv.ofBijective (fun p ↦ ⟨crossVert d p, hmem p⟩)
    ⟨fun p q h ↦ injective_crossVert d (congrArg Subtype.val h), fun v ↦ ?_⟩
  obtain ⟨p, hp⟩ := extremePoints_convexHull_subset v.2
  exact ⟨p, Subtype.ext hp⟩

@[simp]
theorem coe_crossVertexEquiv {d : ℕ} (hd : 3 ≤ d) (p : Fin d × Bool) :
    (crossVertexEquiv d hd p).1 = crossVert d p := rfl

theorem crossPolytope_card_vertex (d : ℕ) (hd : 3 ≤ d) :
    Fintype.card (crossPolytope d hd).Vertex = 2 * d := by
  rw [← Fintype.card_congr (crossVertexEquiv d hd), Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, mul_comm]

/-- Adjacency in `(crossPolytope d hd).oneSkeleton` (`K_{2d} \ M_d`): two vertices are adjacent iff
they lie on distinct coordinate axes. -/
theorem crossPolytope_adj_iff {d : ℕ} (hd : 3 ≤ d) (p q : Fin d × Bool) :
    (crossPolytope d hd).oneSkeleton.Adj (crossVertexEquiv d hd p) (crossVertexEquiv d hd q) ↔
      p.1 ≠ q.1 := by
  constructor
  · intro hadj hsame
    have hpq : p ≠ q := fun h ↦ hadj.1 (congrArg _ h)
    have hb : q.2 = !p.2 := by
      rcases p with ⟨i, bp⟩; rcases q with ⟨j, bq⟩
      dsimp only at hsame; subst hsame
      cases bp <;> cases bq <;> simp_all
    have h0_seg : (0 : Euc d) ∈
        segment ℝ (crossVertexEquiv d hd p).1 (crossVertexEquiv d hd q).1 := by
      refine ⟨1 / 2, 1 / 2, by positivity, by positivity, by norm_num, ?_⟩
      ext j
      simp only [coe_crossVertexEquiv, PiLp.add_apply, PiLp.smul_apply, crossVert_apply, hsame, hb]
      split_ifs
      · cases p.2 <;> norm_num [crossSign]
      · norm_num
    let k : Fin d := if p.1 = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hk_ne : k ≠ p.1 := by
      dsimp only [k]
      by_cases hp0 : p.1 = ⟨0, by omega⟩
      · rw [ite_eq_left hp0, hp0]; exact Fin.ne_of_val_ne Nat.one_ne_zero
      · rw [ite_eq_right hp0]; exact Ne.symm hp0
    have h0_open : (0 : Euc d) ∈
        openSegment ℝ (crossVert d (k, true)) (crossVert d (k, false)) := by
      refine ⟨1 / 2, 1 / 2, by positivity, by positivity, by norm_num, ?_⟩
      unfold crossVert crossSign
      simp only [↓reduceIte, Bool.false_eq_true]
      module
    have hk_seg : crossVert d (k, true) ∈
        segment ℝ (crossVertexEquiv d hd p).1 (crossVertexEquiv d hd q).1 :=
      hadj.2.isExtreme.left_mem_of_mem_openSegment
        (subset_convexHull ℝ _ ⟨(k, true), rfl⟩)
        (subset_convexHull ℝ _ ⟨(k, false), rfl⟩)
        h0_seg h0_open
    obtain ⟨a, b, _, _, _, hab_eq⟩ := hk_seg
    have hval := congrArg (fun z : Euc d ↦ z k) hab_eq
    rw [coe_crossVertexEquiv, coe_crossVertexEquiv, PiLp.add_apply, PiLp.smul_apply,
      PiLp.smul_apply, crossVert_apply, crossVert_apply, crossVert_apply, smul_eq_mul,
      smul_eq_mul, ite_eq_right hk_ne, ite_eq_right (hsame ▸ hk_ne), ite_eq_left rfl] at hval
    norm_num [crossSign] at hval
  · intro hne
    have hpq : p ≠ q := fun h ↦ hne (congrArg Prod.fst h)
    refine ⟨(crossVertexEquiv d hd).injective.ne hpq, ?_⟩
    have hexp := isExposed_convexHull_of_strict_max (crossVert d) {p, q}
      ⟨p, Finset.mem_insert_self p {q}⟩ (innerSL ℝ (crossVert d p + crossVert d q)) 1
      (fun r hr ↦ by
        change ⟪crossVert d p + crossVert d q, crossVert d r⟫ = 1
        rw [inner_add_left]
        have hortho : ⟪crossVert d p, crossVert d q⟫ = 0 := by
          unfold crossVert
          rw [real_inner_smul_left, inner_smul_right, inner_eucBasis_left,
            eucBasis_apply, ite_eq_right hne]; ring
        rcases Finset.mem_insert.mp hr with rfl | hrq
        · rw [real_inner_self_eq_norm_sq, norm_crossVert, real_inner_comm, hortho]; ring
        · rw [Finset.mem_singleton.mp hrq]
          rw [hortho, real_inner_self_eq_norm_sq, norm_crossVert]; ring)
      (fun r hnot ↦ by
        have hrp : r ≠ p := fun h ↦ hnot (Finset.mem_insert.mpr (Or.inl h))
        have hrq : r ≠ q := fun h ↦
          hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
        change ⟪crossVert d p + crossVert d q, crossVert d r⟫ < 1
        rw [inner_add_left]
        by_cases h1 : r.1 = p.1
        · have h2 : r.1 ≠ q.1 := h1 ▸ hne
          have hin2 : ⟪crossVert d q, crossVert d r⟫ = 0 := by
            unfold crossVert
            rw [real_inner_smul_left, inner_smul_right, inner_eucBasis_left,
              eucBasis_apply, ite_eq_right h2.symm]; ring
          have hin1 : ⟪crossVert d p, crossVert d r⟫ = -1 := by
            unfold crossVert
            rw [real_inner_smul_left, inner_smul_right, inner_eucBasis_left,
              eucBasis_apply, ite_eq_left h1.symm]
            rcases p with ⟨ip, bp⟩; rcases r with ⟨ir, br⟩
            dsimp only at h1; subst h1
            have hbr : bp ≠ br := fun hb ↦ hrp (Prod.ext rfl hb.symm)
            cases bp <;> cases br <;> simp_all [crossSign]
          linarith
        · have hin1 : ⟪crossVert d p, crossVert d r⟫ = 0 := by
            unfold crossVert
            rw [real_inner_smul_left, inner_smul_right, inner_eucBasis_left,
              eucBasis_apply, ite_eq_right (Ne.symm h1)]; ring
          by_cases h2 : r.1 = q.1
          · have hin2 : ⟪crossVert d q, crossVert d r⟫ = -1 := by
              unfold crossVert
              rw [real_inner_smul_left, inner_smul_right, inner_eucBasis_left,
                eucBasis_apply, ite_eq_left h2.symm]
              rcases q with ⟨iq, bq⟩; rcases r with ⟨ir, br⟩
              dsimp only at h2; subst h2
              have hbr : bq ≠ br := fun hb ↦ hrq (Prod.ext rfl hb.symm)
              cases bq <;> cases br <;> simp_all [crossSign]
            linarith
          · have hin2 : ⟪crossVert d q, crossVert d r⟫ = 0 := by
              unfold crossVert
              rw [real_inner_smul_left, inner_smul_right, inner_eucBasis_left,
                eucBasis_apply, ite_eq_right (Ne.symm h2)]; ring
            linarith)
    have himg : (crossVert d) '' (({p, q} : Finset (Fin d × Bool)) : Set (Fin d × Bool)) =
        {(crossVertexEquiv d hd p).1, (crossVertexEquiv d hd q).1} := by simp
    rwa [himg, convexHull_pair] at hexp

theorem crossPolytope_combDiam (d : ℕ) (hd : 3 ≤ d) :
    (crossPolytope d hd).combDiam = 2 := by
  set P := crossPolytope d hd
  let eV := crossVertexEquiv d hd
  have hediam : P.oneSkeleton.ediam ≠ ⊤ :=
    SimpleGraph.connected_iff_ediam_ne_top.mp P.oneSkeleton_connected
  unfold ConvexPolytope.combDiam
  refine le_antisymm ?_ ?_
  · obtain ⟨u, v, huv_diam⟩ := P.oneSkeleton.exists_dist_eq_diam
    rw [← huv_diam]
    let p := eV.symm u; let q := eV.symm v
    have hu : u = eV p := (eV.apply_symm_apply u).symm
    have hv : v = eV q := (eV.apply_symm_apply v).symm
    rw [hu, hv]
    by_cases hpq : p = q
    · rw [hpq]; simp
    · by_cases h1 : p.1 ≠ q.1
      · rw [P.oneSkeleton.dist_eq_one_iff_adj.mpr ((crossPolytope_adj_iff hd p q).mpr h1)]
        omega
      · push Not at h1
        let k : Fin d := if p.1 = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hk : k ≠ p.1 := by
          dsimp only [k]
          by_cases hp0 : p.1 = ⟨0, by omega⟩
          · rw [ite_eq_left hp0, hp0]; exact Fin.ne_of_val_ne Nat.one_ne_zero
          · rw [ite_eq_right hp0]; exact Ne.symm hp0
        have hadj1 : P.oneSkeleton.Adj (eV p) (eV (k, true)) :=
          (crossPolytope_adj_iff hd p (k, true)).mpr hk.symm
        have hadj2 : P.oneSkeleton.Adj (eV (k, true)) (eV q) :=
          (crossPolytope_adj_iff hd (k, true) q).mpr (h1 ▸ hk)
        exact (P.oneSkeleton.dist_le (hadj1.toWalk.append hadj2.toWalk)).trans (by simp)
  · let i0 : Fin d := ⟨0, by omega⟩
    let u := eV (i0, true); let v := eV (i0, false)
    have huv : u ≠ v := eV.injective.ne (fun h ↦ Bool.noConfusion (congrArg Prod.snd h))
    have hnadj : ¬ P.oneSkeleton.Adj u v := by
      rw [crossPolytope_adj_iff hd (i0, true) (i0, false)]; exact not_not.mpr rfl
    have hpos : 0 < P.oneSkeleton.dist u v :=
      (P.oneSkeleton_connected u v).pos_dist_of_ne huv
    have hne1 : P.oneSkeleton.dist u v ≠ 1 :=
      fun h1 ↦ hnadj (P.oneSkeleton.dist_eq_one_iff_adj.mp h1)
    have h2 : 2 ≤ P.oneSkeleton.dist u v := by omega
    exact h2.trans (SimpleGraph.dist_le_diam hediam)

theorem crossPolytope_edgeLengths (d : ℕ) (hd : 3 ≤ d) :
    minEdgeLength (crossPolytope d hd) = Real.sqrt 2 ∧
      maxEdgeLength (crossPolytope d hd) = Real.sqrt 2 := by
  have hd1 : 1 ≤ d := by omega
  let eV := crossVertexEquiv d hd
  have hall : ∀ ⦃u v : (crossPolytope d hd).Vertex⦄,
      (crossPolytope d hd).oneSkeleton.Adj u v → ‖u.1 - v.1‖ = Real.sqrt 2 := by
    intro u v hadj
    let p := eV.symm u; let q := eV.symm v
    have hu : u = eV p := (eV.apply_symm_apply u).symm
    have hv : v = eV q := (eV.apply_symm_apply v).symm
    rw [hu, hv] at hadj ⊢
    exact norm_crossVert_sub_of_fst_ne ((crossPolytope_adj_iff hd p q).mp hadj)
  obtain ⟨⟨u₀, v₀⟩, hp₀⟩ := polytopeDirectedEdges_nonempty (crossPolytope d hd) hd1
  have hadj₀ := (mem_polytopeDirectedEdges_iff _ _).mp hp₀
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact (minEdgeLength_le_edge _ hadj₀).trans_eq (hall hadj₀)
  · have hne := polytopeDirectedEdges_nonempty (crossPolytope d hd) hd1
    rw [minEdgeLength, dite_eq_left hne]
    exact Finset.le_inf' _ _ fun p hp ↦ (hall ((mem_polytopeDirectedEdges_iff _ p).mp hp)).ge
  · have hne := polytopeDirectedEdges_nonempty (crossPolytope d hd) hd1
    rw [maxEdgeLength, dite_eq_left hne]
    exact Finset.sup'_le _ _ fun p hp ↦ (hall ((mem_polytopeDirectedEdges_iff _ p).mp hp)).le
  · exact (hall hadj₀).symm.trans_le (edge_le_maxEdgeLength _ hadj₀)

/-- Explicit orthant facet $F_\sigma = \operatorname{conv}\{\sigma_i e_i : i \in \mathrm{Fin}\,d\}$
of `crossPolytope d hd` indexed by `σ : Fin d → Bool`. -/
def crossFacet (d : ℕ) (hd : 3 ≤ d) (σ : Fin d → Bool) : (crossPolytope d hd).Facet := by
  have : NeZero d := ⟨by omega⟩
  let S : Finset (Fin d × Bool) := Finset.univ.image fun i : Fin d ↦ (i, σ i)
  let p₀ : Fin d × Bool := (0, σ 0)
  have hp₀ : p₀ ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ 0)
  let u_sep : Euc d := ∑ i : Fin d, crossVert d (i, σ i)
  have hexp : IsExposed ℝ (crossPolytope d hd).carrier
      (convexHull ℝ ((crossVert d) '' (S : Set (Fin d × Bool)))) := by
    refine isExposed_convexHull_of_strict_max (crossVert d) S ⟨p₀, hp₀⟩ (innerSL ℝ u_sep) 1
      (fun q hq ↦ ?_) (fun q hnot ↦ ?_)
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq
      change ⟪u_sep, crossVert d (i, σ i)⟫ = 1
      dsimp only [u_sep]
      rw [sum_inner]
      have hterm : ∀ j : Fin d, ⟪crossVert d (j, σ j), crossVert d (i, σ i)⟫ =
          if j = i then 1 else 0 := fun j ↦ by
        unfold crossVert
        rw [real_inner_smul_left, inner_smul_right, inner_eucBasis_left, eucBasis_apply]
        dsimp only
        by_cases hji : j = i
        · rw [ite_eq_left hji, mul_one, hji, crossSign_mul_self]
        · rw [ite_eq_right hji]; ring
      simp_rw [hterm, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    · have hne_sign : q.2 ≠ σ q.1 := fun hb ↦
        hnot (Finset.mem_image.mpr ⟨q.1, Finset.mem_univ q.1, Prod.ext rfl hb.symm⟩)
      change ⟪u_sep, crossVert d q⟫ < 1
      dsimp only [u_sep]
      rw [sum_inner]
      have hterm : ∀ j : Fin d, ⟪crossVert d (j, σ j), crossVert d q⟫ =
          if j = q.1 then -1 else 0 := fun j ↦ by
        unfold crossVert
        rw [real_inner_smul_left, inner_smul_right, inner_eucBasis_left, eucBasis_apply]
        dsimp only
        by_cases hjq : j = q.1
        · rw [ite_eq_left hjq, mul_one, hjq]
          rcases q with ⟨iq, bq⟩
          cases hσ : σ iq <;> cases bq <;> simp_all [crossSign]
        · rw [ite_eq_right hjq, mul_zero, mul_zero, ite_eq_right hjq]
      simp_rw [hterm, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
      norm_num
  refine
    { carrier := convexHull ℝ ((crossVert d) '' (S : Set (Fin d × Bool)))
      nonempty := ⟨crossVert d p₀, subset_convexHull ℝ _ ⟨p₀, Finset.mem_coe.mpr hp₀, rfl⟩⟩
      isExposed := hexp
      finrank_add_one := ?_ }
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]
  let f_σ : Fin d → Euc d := fun i ↦ crossVert d (i, σ i)
  have himg : (crossVert d) '' (S : Set (Fin d × Bool)) = Set.range f_σ := by
    ext z; simp [S, f_σ]
  rw [himg]
  have haff : AffineIndependent ℝ f_σ := by
    rw [affineIndependent_iff]
    intro s w _ hcomb i hi
    have hval := congrArg (fun z : Euc d ↦ z i) hcomb
    have hs_i : (∑ j ∈ s, w j • f_σ j) i = ∑ j ∈ s, w j * f_σ j i := by simp
    rw [hs_i, PiLp.zero_apply] at hval
    simp_rw [f_σ, crossVert_apply, mul_ite, mul_zero] at hval
    rw [Finset.sum_ite_eq, ite_eq_left hi] at hval
    have hcs : crossSign (σ i) ≠ 0 := by cases σ i <;> norm_num [crossSign]
    exact (mul_eq_zero.mp hval).resolve_right hcs
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ f_σ 0).mp haff
  have hdir : vectorSpan ℝ (Set.range f_σ) =
      Submodule.span ℝ (Set.range fun m : {m : Fin d // m ≠ 0} ↦ f_σ m.1 -ᵥ f_σ 0) := by
    rw [vectorSpan_range_eq_span_range_vsub_right_ne ℝ f_σ 0]
  rw [hdir, finrank_span_eq_card hli, Fintype.card_subtype, Finset.filter_ne',
    Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin d)), Finset.card_univ, Fintype.card_fin]
  omega

theorem mem_crossFacet_iff {d : ℕ} (hd : 3 ≤ d) (σ : Fin d → Bool) (x : Euc d) :
    x ∈ (crossFacet d hd σ).carrier ↔
      (∀ i : Fin d, 0 ≤ crossSign (σ i) * x i) ∧ ∑ i : Fin d, crossSign (σ i) * x i = 1 := by
  let S : Finset (Fin d × Bool) := Finset.univ.image fun i : Fin d ↦ (i, σ i)
  change x ∈ convexHull ℝ ((crossVert d) '' (S : Set (Fin d × Bool))) ↔ _
  constructor
  · intro hx
    rw [convexHull_eq] at hx
    obtain ⟨ι, t, w, q, hw₀, hw₁, hq, hx_cm⟩ := hx
    have hsum : ∑ m ∈ t, w m • q m = x := by
      rwa [Finset.centerMass_eq_of_sum_1 _ _ hw₁] at hx_cm
    have hcoord : ∀ i : Fin d,
        crossSign (σ i) * x i = ∑ m ∈ t, w m * (crossSign (σ i) * q m i) := by
      intro i
      rw [← hsum]
      have hs_i : (∑ m ∈ t, w m • q m) i = ∑ m ∈ t, w m * q m i := by simp
      rw [hs_i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hqm : ∀ m ∈ t, ∃ j : Fin d, q m = crossVert d (j, σ j) := by
      intro m hm
      obtain ⟨p, hpS, hp_eq⟩ := hq m hm
      obtain ⟨j, _, hj_eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hpS)
      exact ⟨j, hp_eq.symm.trans (congrArg (crossVert d) hj_eq.symm)⟩
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [hcoord i]
      refine Finset.sum_nonneg fun m hm ↦ mul_nonneg (hw₀ m hm) ?_
      obtain ⟨j, hqj⟩ := hqm m hm; rw [hqj]
      rw [crossVert_apply]
      by_cases hij : i = j
      · subst hij; rw [ite_eq_left rfl, crossSign_mul_self]; norm_num
      · rw [ite_eq_right hij, mul_zero]
    · simp_rw [hcoord]
      rw [Finset.sum_comm]
      have h1 : ∀ m ∈ t, (∑ i : Fin d, w m * (crossSign (σ i) * q m i)) = w m := by
        intro m hm
        obtain ⟨j, hqj⟩ := hqm m hm; rw [hqj]
        rw [← Finset.mul_sum]
        have hj1 : (∑ i : Fin d, crossSign (σ i) * crossVert d (j, σ j) i) = 1 := by
          simp_rw [crossVert_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
            ite_eq_left (Finset.mem_univ _), crossSign_mul_self]
        rw [hj1, mul_one]
      rw [Finset.sum_congr rfl h1, hw₁]
  · rintro ⟨hnn, hsum1⟩
    let w : Fin d → ℝ := fun i ↦ crossSign (σ i) * x i
    have hx_rec : ∑ i : Fin d, w i • crossVert d (i, σ i) = x := by
      ext j
      have hs_j : (∑ i : Fin d, w i • crossVert d (i, σ i)) j =
          ∑ i : Fin d, w i * crossVert d (i, σ i) j := by simp
      rw [hs_j]
      simp_rw [crossVert_apply, mul_ite, mul_zero, Finset.sum_ite_eq,
        ite_eq_left (Finset.mem_univ _)]
      dsimp only [w]
      rw [mul_comm, ← mul_assoc, crossSign_mul_self, one_mul]
    rw [← hx_rec]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hnn i) hsum1 fun i _ ↦
      subset_convexHull ℝ _
        ⟨(i, σ i), Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)), rfl⟩

/-- Canonical bijection `(Fin d → Bool) ≃ (crossPolytope d hd).Facet`. -/
def crossFacetEquiv (d : ℕ) (hd : 3 ≤ d) :
    (Fin d → Bool) ≃ (crossPolytope d hd).Facet := by
  let eV := crossVertexEquiv d hd
  refine Equiv.ofBijective (crossFacet d hd) ⟨fun σ₁ σ₂ h ↦ ?_, fun F ↦ ?_⟩
  · ext i
    have hmem : crossVert d (i, σ₁ i) ∈ (crossFacet d hd σ₁).carrier := by
      rw [mem_crossFacet_iff]
      refine ⟨fun j ↦ ?_, ?_⟩
      · rw [crossVert_apply]; split_ifs with hji
        · subst hji; rw [crossSign_mul_self]; norm_num
        · rw [mul_zero]
      · simp_rw [crossVert_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
            ite_eq_left (Finset.mem_univ _), crossSign_mul_self]
    rw [h, mem_crossFacet_iff] at hmem
    have hsum := hmem.2
    simp_rw [crossVert_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ _)] at hsum
    exact ((crossSign_mul_eq_one_iff (σ₂ i) (σ₁ i)).mp hsum).symm
  · -- No facet contains both `(i, true)` and `(i, false)` since `0 ∈ interior`:
    have hno_both : ∀ i : Fin d, ¬ (eV (i, true) ∈ F.vertices ∧ eV (i, false) ∈ F.vertices) := by
      rintro i ⟨ht, hf⟩
      have h0_F : (0 : Euc d) ∈ F.carrier := by
        have h0_eq : (1 / 2 : ℝ) • crossVert d (i, true) +
            (1 / 2 : ℝ) • crossVert d (i, false) = 0 := by
          unfold crossVert crossSign
          simp only [↓reduceIte, Bool.false_eq_true]
          module
        rw [← h0_eq]
        exact F.convex ((F.mem_vertices_iff _).mp ht) ((F.mem_vertices_iff _).mp hf)
          (by positivity) (by positivity) (by norm_num)
      have h0_int : (0 : Euc d) ∈ interior (crossPolytope d hd).carrier := by
        rw [mem_interior_crossPolytope_iff hd]; simp
      exact Set.disjoint_left.mp F.disjoint_interior h0_F h0_int
    let σ : Fin d → Bool := fun i ↦ decide (eV (i, true) ∈ F.vertices)
    have hsub : F.carrier ⊆ (crossFacet d hd σ).carrier := by
      rw [F.carrier_eq_convexHull_vertices]
      refine convexHull_min ?_ (crossFacet d hd σ).convex
      rintro _ ⟨v, hvF, rfl⟩
      let p := eV.symm v
      have hv_eq : eV p = v := eV.apply_symm_apply v
      have hp_σ : p.2 = σ p.1 := by
        have hv_mem : eV p ∈ F.vertices := hv_eq.symm ▸ hvF
        rcases p with ⟨i, bp⟩
        cases bp
        · have hnt : eV (i, true) ∉ F.vertices := fun ht ↦ hno_both i ⟨ht, hv_mem⟩
          exact (decide_eq_false hnt).symm
        · exact (decide_eq_true hv_mem).symm
      have hv_val : v.1 = crossVert d (p.1, σ p.1) := by
        rw [← hp_σ]; exact congrArg Subtype.val hv_eq.symm
      rw [hv_val, mem_crossFacet_iff]
      refine ⟨fun j ↦ ?_, ?_⟩
      · rw [crossVert_apply]; split_ifs with hjp
        · subst hjp; rw [crossSign_mul_self]; norm_num
        · rw [mul_zero]
      · simp_rw [crossVert_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
            ite_eq_left (Finset.mem_univ _), crossSign_mul_self]
    refine ⟨σ, ConvexPolytope.Facet.ext ?_⟩
    have haff_le : affineSpan ℝ F.carrier ≤ affineSpan ℝ (crossFacet d hd σ).carrier :=
      affineSpan_mono ℝ hsub
    have hdir_eq : (affineSpan ℝ F.carrier).direction =
        (affineSpan ℝ (crossFacet d hd σ).carrier).direction := by
      refine Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le haff_le) ?_
      rw [direction_affineSpan, direction_affineSpan]
      have h1 := F.finrank_add_one
      have h2 := (crossFacet d hd σ).finrank_add_one
      omega
    obtain ⟨p₀, hp₀⟩ := F.nonempty
    have haff_eq : affineSpan ℝ F.carrier = affineSpan ℝ (crossFacet d hd σ).carrier :=
      AffineSubspace.ext_of_direction_eq hdir_eq
        ⟨p₀, subset_affineSpan ℝ _ hp₀, subset_affineSpan ℝ _ (hsub hp₀)⟩
    refine Subset.antisymm ?_ hsub
    intro x hx
    have hx_aff : x ∈ affineSpan ℝ F.carrier := haff_eq ▸ subset_affineSpan ℝ _ hx
    obtain ⟨ℓ, hℓ⟩ := F.isExposed F.nonempty
    have hp₀_mem : p₀ ∈ {z ∈ (crossPolytope d hd).carrier |
      ∀ w ∈ (crossPolytope d hd).carrier, ℓ w ≤ ℓ z} := hℓ ▸ hp₀
    have hon : Set.EqOn ℓ.toLinearMap.toAffineMap (AffineMap.const ℝ _ (ℓ p₀)) F.carrier :=
      fun y hy ↦ by
        have hy_m : y ∈ {z ∈ (crossPolytope d hd).carrier |
          ∀ w ∈ (crossPolytope d hd).carrier, ℓ w ≤ ℓ z} := hℓ ▸ hy
        exact le_antisymm (hp₀_mem.2 y hy_m.1) (hy_m.2 p₀ hp₀_mem.1)
    have hℓ_x : ℓ x = ℓ p₀ := AffineMap.eqOn_affineSpan hon hx_aff
    rw [hℓ]
    exact ⟨(crossFacet d hd σ).subset_carrier hx,
      fun w hw ↦ (hp₀_mem.2 w hw).trans_eq hℓ_x.symm⟩

theorem crossFacet_vertices {d : ℕ} (hd : 3 ≤ d) (σ : Fin d → Bool) :
    (crossFacet d hd σ).vertices =
      Finset.univ.image (fun i : Fin d ↦ crossVertexEquiv d hd (i, σ i)) := by
  let eV := crossVertexEquiv d hd
  ext v
  rw [(crossFacet d hd σ).mem_vertices_iff, mem_crossFacet_iff]
  let p := eV.symm v
  have hv_eq : eV p = v := eV.apply_symm_apply v
  have hv_val : v.1 = crossVert d p := congrArg Subtype.val hv_eq.symm
  rw [hv_val]
  constructor
  · rintro ⟨_, hsum⟩
    simp_rw [crossVert_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ _)] at hsum
    have hsign := ((crossSign_mul_eq_one_iff (σ p.1) p.2).mp hsum).symm
    refine Finset.mem_image.mpr ⟨p.1, Finset.mem_univ p.1, ?_⟩
    rw [← hsign]; exact hv_eq
  · intro hm
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
    have hp_i : p = (i, σ i) := eV.symm_apply_apply (i, σ i)
    rw [hp_i]
    refine ⟨fun j ↦ ?_, ?_⟩
    · rw [crossVert_apply]; split_ifs with hji
      · subst hji; rw [crossSign_mul_self]; norm_num
      · rw [mul_zero]
    · simp_rw [crossVert_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
            ite_eq_left (Finset.mem_univ _), crossSign_mul_self]

theorem crossPolytope_card_facets (d : ℕ) (hd : 3 ≤ d) :
    (crossPolytope d hd).facets.card = 2 ^ d := by
  rw [← Fintype.card_coe]
  let e : (Fin d → Bool) ≃ ↥(crossPolytope d hd).facets :=
    (crossFacetEquiv d hd).trans
      { toFun := fun F ↦ ⟨F, Finset.mem_univ F⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

theorem crossPolytope_isSimplicial (d : ℕ) (hd : 3 ≤ d) :
    IsSimplicialPolytope (crossPolytope d hd) := by
  let eV := crossVertexEquiv d hd
  intro F
  let σ := (crossFacetEquiv d hd).symm F
  have hF : F = crossFacet d hd σ := ((crossFacetEquiv d hd).apply_symm_apply F).symm
  refine ⟨?_, ?_⟩
  · rw [hF, crossFacet_vertices,
      Finset.card_image_of_injective _ (fun i j h ↦ congrArg Prod.fst (eV.injective h)),
      Finset.card_univ, Fintype.card_fin]
  · intro u hu v hv hne
    rw [hF, crossFacet_vertices] at hu hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    have hij : i ≠ j := fun h ↦ hne (h ▸ rfl)
    exact (crossPolytope_adj_iff hd (i, σ i) (j, σ j)).mpr hij

/-- Exact boundary Voronoi covering radius
$R_{\partial \beta_d}(\beta_d) = \sqrt{\frac{d - 1}{d}}$ (`L2267`). -/
theorem crossPolytope_boundaryVoronoiRadius (d : ℕ) (hd : 3 ≤ d) :
    boundaryVoronoiRadius (crossPolytope d hd) (by omega) =
      Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) := by
  set P := crossPolytope d hd
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  refine le_antisymm ?_ ?_
  · have hj := (lem_jung_voronoi_radius_simplicial P hd2 (crossPolytope_isSimplicial d hd)).1
    rw [(crossPolytope_edgeLengths d hd).2] at hj
    refine hj.trans_eq ?_
    have hd1_nn : (0 : ℝ) ≤ ((d : ℝ) - 1) / (2 * (d : ℝ)) :=
      div_nonneg (by have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd1; linarith) (by positivity)
    rw [← Real.sqrt_mul hd1_nn]
    congr 1; field_simp [hd_pos.ne']
  · -- Lower bound at the all-positive facet centroid `c₀ = (1/d, ..., 1/d)`:
    let c₀_val : Euc d := WithLp.toLp 2 fun _ : Fin d ↦ 1 / (d : ℝ)
    have hc₀_F : c₀_val ∈ (crossFacet d hd (fun _ ↦ true)).carrier := by
      rw [mem_crossFacet_iff]
      simp only [crossSign, ↓reduceIte, one_mul]
      refine ⟨fun _ ↦ div_nonneg zero_le_one hd_pos.le, ?_⟩
      change (∑ _i : Fin d, (1 / (d : ℝ))) = 1
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hd_pos.ne']
    let c₀_bp : BoundaryPoint P := ⟨c₀_val, (crossFacet d hd _).subset_frontier hc₀_F⟩
    have hv_ge : ∀ v : P.Vertex,
        Real.sqrt (((d : ℝ) - 1) / (d : ℝ)) ≤ dist (vertexBoundaryPoint P hd1 v) c₀_bp := by
      intro v
      refine le_trans ?_ (BoundaryPoint.dist_le_boundaryDist _ _)
      let p := (crossVertexEquiv d hd).symm v
      have hv_val : (vertexBoundaryPoint P hd1 v).val = crossVert d p :=
        congrArg Subtype.val ((crossVertexEquiv d hd).apply_symm_apply v).symm
      rw [hv_val]
      refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
      rw [EuclideanSpace.norm_sq_eq]
      simp_rw [Real.norm_eq_abs, sq_abs]
      change _ ≤ ∑ j : Fin d, (crossVert d p j - 1 / (d : ℝ)) ^ 2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.1)]
      have h0 : (crossVert d p p.1 - 1 / (d : ℝ)) ^ 2 ≥ (1 - 1 / (d : ℝ)) ^ 2 := by
        rw [crossVert_apply, ite_eq_left rfl]
        rcases p with ⟨i, bp⟩
        cases bp <;> simp only [crossSign, ↓reduceIte, Bool.false_eq_true]
        · have : (-1 - 1 / (d : ℝ)) ^ 2 - (1 - 1 / (d : ℝ)) ^ 2 = 4 / (d : ℝ) := by ring
          linarith [show (0 : ℝ) ≤ 4 / (d : ℝ) by positivity]
        · exact le_rfl
      have hrest : ∀ j ∈ Finset.univ.erase p.1,
          (crossVert d p j - 1 / (d : ℝ)) ^ 2 = (1 / (d : ℝ)) ^ 2 := fun j hj ↦ by
        rw [crossVert_apply, ite_eq_right (Finset.mem_erase.mp hj).1]; ring
      rw [Finset.sum_congr rfl hrest, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ p.1), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub hd1, Nat.cast_one]
      have hid : (1 - 1 / (d : ℝ)) ^ 2 + ((d : ℝ) - 1) * (1 / (d : ℝ)) ^ 2 =
          ((d : ℝ) - 1) / (d : ℝ) := by
        field_simp [hd_pos.ne']; ring
      linarith
    have hcov : c₀_bp ∈ ⋃ v : P.Vertex, vertexVoronoiCell P hd1 v := by
      rw [iUnion_vertexVoronoiCell P hd1]; exact Set.mem_univ c₀_bp
    obtain ⟨v₀, hv₀⟩ := Set.mem_iUnion.mp hcov
    exact (hv_ge v₀).trans (dist_le_radius_of_mem_vertexVoronoiCell P hd1 hv₀)

/-- Antithetic lower bound `dist (e₀+) (e₀-) ≥ 2 * √(d / (d - 1))` on `BoundaryPoint β_d`. -/
private theorem crossPolytope_antipodal_dist_ge {d : ℕ} (hd : 3 ≤ d) :
    2 * Real.sqrt ((d : ℝ) / ((d : ℝ) - 1)) ≤
      dist (vertexBoundaryPoint (crossPolytope d hd) (by omega)
          (crossVertexEquiv d hd (⟨0, by omega⟩, true)))
        (vertexBoundaryPoint (crossPolytope d hd) (by omega)
          (crossVertexEquiv d hd (⟨0, by omega⟩, false))) := by
  have : NeZero d := ⟨by omega⟩
  set P := crossPolytope d hd
  have hd2 : 2 ≤ d := by omega
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := Nat.cast_le.mpr hd
    linarith
  let x₀ := vertexBoundaryPoint P (by omega) (crossVertexEquiv d hd (0, true))
  let y₀ := vertexBoundaryPoint P (by omega) (crossVertexEquiv d hd (0, false))
  let S₀ : Set (Euc d) := {z : Euc d | 0 ≤ z 0}
  let S₁ : Set (Euc d) := {z : Euc d | z 0 ≤ 0}
  have hcont0 : Continuous (fun z : Euc d ↦ z 0) := PiLp.continuous_apply 2 _ 0
  have hS₀_closed : IsClosed S₀ := isClosed_Ici.preimage hcont0
  have hS₁_closed : IsClosed S₁ := isClosed_Iic.preimage hcont0
  have hcov : frontier P.carrier ⊆ S₀ ∪ S₁ := fun z _ ↦ le_total 0 (z 0)
  have hx₀_S₀ : x₀.val ∈ S₀ := by
    change 0 ≤ crossVert d (0, true) 0
    rw [crossVert_apply, ite_eq_left rfl]; norm_num [crossSign]
  have hy₀_S₁ : y₀.val ∈ S₁ := by
    change crossVert d (0, false) 0 ≤ 0
    rw [crossVert_apply, ite_eq_left rfl]; norm_num [crossSign]
  refine boundaryDist_ge_of_closed_cover P hd2 hS₀_closed hS₁_closed hcov hx₀_S₀ hy₀_S₁
    (by positivity) fun z hz_fr hz₀ hz₁ ↦ ?_
  have hz0_eq : z 0 = 0 := le_antisymm hz₁ hz₀
  have hsum_z := (mem_frontier_crossPolytope_iff hd z).mp hz_fr
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d)), hz0_eq, abs_zero,
    zero_add] at hsum_z
  have hcard_er : ((Finset.univ.erase (0 : Fin d)).card : ℝ) = (d : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega), Nat.cast_one]
  have hcs : 1 / ((d : ℝ) - 1) ≤ ∑ j ∈ Finset.univ.erase (0 : Fin d), (z j) ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase (0 : Fin d)) (f := fun j ↦ |z j|)
    simp_rw [sq_abs] at h1
    rw [hsum_z, one_pow, hcard_er] at h1
    exact (div_le_iff₀' hd1_pos).mpr h1
  have hnorm1 : Real.sqrt ((d : ℝ) / ((d : ℝ) - 1)) ≤ ‖z - x₀.val‖ := by
    refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs]
    change _ ≤ ∑ j : Fin d, (z j - crossVert d (0, true) j) ^ 2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d)), hz0_eq, crossVert_apply,
      ite_eq_left rfl]
    have hrest : ∀ j ∈ Finset.univ.erase (0 : Fin d),
        (z j - crossVert d (0, true) j) ^ 2 = (z j) ^ 2 := fun j hj ↦ by
      rw [crossVert_apply, ite_eq_right (Finset.mem_erase.mp hj).1, sub_zero]
    rw [Finset.sum_congr rfl hrest]
    have h0 : (0 - crossSign true) ^ 2 = 1 := by norm_num [crossSign]
    have hid : (d : ℝ) / ((d : ℝ) - 1) = 1 + 1 / ((d : ℝ) - 1) := by
      field_simp [hd1_pos.ne']; ring
    linarith
  have hnorm2 : Real.sqrt ((d : ℝ) / ((d : ℝ) - 1)) ≤ ‖y₀.val - z‖ := by
    refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs]
    change _ ≤ ∑ j : Fin d, (crossVert d (0, false) j - z j) ^ 2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d)), hz0_eq, crossVert_apply,
      ite_eq_left rfl]
    have hrest : ∀ j ∈ Finset.univ.erase (0 : Fin d),
        (crossVert d (0, false) j - z j) ^ 2 = (z j) ^ 2 := fun j hj ↦ by
      rw [crossVert_apply, ite_eq_right (Finset.mem_erase.mp hj).1]; ring
    rw [Finset.sum_congr rfl hrest]
    have h0 : (crossSign false - 0) ^ 2 = 1 := by norm_num [crossSign]
    have hid : (d : ℝ) / ((d : ℝ) - 1) = 1 + 1 / ((d : ℝ) - 1) := by
      field_simp [hd1_pos.ne']; ring
    linarith
  linarith

/-- Interval-overlap telescoping identity: for `lo ≤ hi` and `u ≤ v`,
`max 0 (min hi v - max lo u) = max lo (min hi v) - max lo (min hi u)`. -/
-- tier: T0
theorem interval_overlap_eq_clamp_sub {lo hi u v : ℝ} (h_lh : lo ≤ hi) (h_uv : u ≤ v) :
    max 0 (min hi v - max lo u) = max lo (min hi v) - max lo (min hi u) := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

/-- **Exact Intrinsic Boundary Diameter of `crossPolytope d hd` (`L2268–2269`)**:
$$D_{\partial \beta_d} = 2\sqrt{\frac{d}{d - 1}}.$$ -/
theorem crossPolytope_boundaryDiam (d : ℕ) (hd : 3 ≤ d) :
    boundaryDiam (crossPolytope d hd) = 2 * Real.sqrt ((d : ℝ) / ((d : ℝ) - 1)) := by
  have : NeZero d := ⟨by omega⟩
  set P := crossPolytope d hd
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := Nat.cast_le.mpr hd
    linarith
  set B_val : ℝ := 2 * Real.sqrt ((d : ℝ) / ((d : ℝ) - 1))
  have hB_pos : 0 < B_val := by dsimp [B_val]; positivity
  have hsqrt2_le_B : Real.sqrt 2 ≤ B_val := by
    dsimp only [B_val]
    have h2 : Real.sqrt 2 ≤ 2 := by
      refine Real.sqrt_le_iff.mpr ⟨zero_le_two, by norm_num⟩
    have h1 : 1 ≤ Real.sqrt ((d : ℝ) / ((d : ℝ) - 1)) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [one_pow, le_div_iff₀ hd1_pos]; linarith
    linarith
  refine le_antisymm ?_ ?_
  · -- UPPER BOUND via Strassen quantile upper-triangular coupling & facet-flip ridge path:
    unfold boundaryDiam
    refine Metric.diam_le_of_forall_dist_le hB_pos.le fun x _ y _ ↦ ?_
    have hx_l1 := (mem_frontier_crossPolytope_iff hd x.val).mp x.mem_frontier
    have hy_l1 := (mem_frontier_crossPolytope_iff hd y.val).mp y.mem_frontier
    let σ₀ : Fin d → Bool := fun i ↦ decide (0 ≤ x.val i)
    let τ₀ : Fin d → Bool := fun i ↦ if y.val i = 0 then σ₀ i else decide (0 ≤ y.val i)
    have hx_σ₀ : ∀ i : Fin d, crossSign (σ₀ i) * x.val i = |x.val i| := fun i ↦ by
      dsimp only [σ₀]
      by_cases h0 : 0 ≤ x.val i
      · simp [h0, crossSign, abs_of_nonneg h0]
      · have hn : x.val i < 0 := not_le.mp h0
        simp [h0, crossSign, abs_of_neg hn]
    have hy_τ₀ : ∀ i : Fin d, crossSign (τ₀ i) * y.val i = |y.val i| := fun i ↦ by
      dsimp only [τ₀]
      by_cases hy0 : y.val i = 0
      · simp [hy0]
      · rw [ite_eq_right hy0]
        by_cases h0 : 0 ≤ y.val i
        · simp [h0, crossSign, abs_of_nonneg h0]
        · have hn : y.val i < 0 := not_le.mp h0
          simp [h0, crossSign, abs_of_neg hn]
    let a : Fin d → ℝ := fun i ↦ |x.val i|
    let b : Fin d → ℝ := fun i ↦ |y.val i|
    have ha_nn : ∀ i, 0 ≤ a i := fun i ↦ abs_nonneg _
    have hb_nn : ∀ i, 0 ≤ b i := fun i ↦ abs_nonneg _
    have ha_le1 : ∀ i, a i ≤ 1 := fun i ↦
      (Finset.single_le_sum (fun j _ ↦ ha_nn j) (Finset.mem_univ i)).trans_eq hx_l1
    have hb_le1 : ∀ i, b i ≤ 1 := fun i ↦
      (Finset.single_le_sum (fun j _ ↦ hb_nn j) (Finset.mem_univ i)).trans_eq hy_l1
    let key : Fin d → ℝ := fun i ↦
      (if σ₀ i = τ₀ i then (if b i ≤ a i then (-10 : ℝ) else 10) else 0) - (a i - b i)
    let π : Equiv.Perm (Fin d) := Tuple.sort key
    have hmono : Monotone (key ∘ π) := Tuple.monotone_sort key
    let a' : Fin d → ℝ := fun r ↦ a (π r)
    let b' : Fin d → ℝ := fun r ↦ b (π r)
    have ha'_sum : ∑ r : Fin d, a' r = 1 := by
      rw [Equiv.sum_comp (π : Fin d ≃ Fin d) a]; exact hx_l1
    have hb'_sum : ∑ r : Fin d, b' r = 1 := by
      rw [Equiv.sum_comp (π : Fin d ≃ Fin d) b]; exact hy_l1
    -- Prefix dominance `∑_{r < k} b' r ≤ ∑_{r < k} a' r` for every `k : ℕ`:
    let A : ℕ → ℝ := fun k ↦ ∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ r.val < k), a' r
    let B : ℕ → ℝ := fun k ↦ ∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ r.val < k), b' r
    have hA_mono : ∀ k : ℕ, A k ≤ A (k + 1) := fun k ↦
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ r, by
          have := (Finset.mem_filter.mp hr).2; omega⟩)
        (fun r _ _ ↦ ha_nn (π r))
    have hB_mono : ∀ k : ℕ, B k ≤ B (k + 1) := fun k ↦
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ r, by
          have := (Finset.mem_filter.mp hr).2; omega⟩)
        (fun r _ _ ↦ hb_nn (π r))
    have hA_step : ∀ r : Fin d, A (r.val + 1) - A r.val = a' r := by
      intro r
      have hfilt : Finset.univ.filter (fun q : Fin d ↦ q.val < r.val + 1) =
          insert r (Finset.univ.filter (fun q : Fin d ↦ q.val < r.val)) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun h ↦ by obtain hlt | heq := Nat.lt_succ_iff_lt_or_eq.mp h
                          · exact Or.inr hlt
                          · exact Or.inl (Fin.ext heq),
               fun h ↦ by rcases h with rfl | hlt <;> omega⟩
      have hnot : r ∉ Finset.univ.filter (fun q : Fin d ↦ q.val < r.val) := by simp
      dsimp only [A]
      rw [hfilt, Finset.sum_insert hnot]; ring
    have hB_step : ∀ r : Fin d, B (r.val + 1) - B r.val = b' r := by
      intro r
      have hfilt : Finset.univ.filter (fun q : Fin d ↦ q.val < r.val + 1) =
          insert r (Finset.univ.filter (fun q : Fin d ↦ q.val < r.val)) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun h ↦ by obtain hlt | heq := Nat.lt_succ_iff_lt_or_eq.mp h
                          · exact Or.inr hlt
                          · exact Or.inl (Fin.ext heq),
               fun h ↦ by rcases h with rfl | hlt <;> omega⟩
      have hnot : r ∉ Finset.univ.filter (fun q : Fin d ↦ q.val < r.val) := by simp
      dsimp only [B]
      rw [hfilt, Finset.sum_insert hnot]; ring
    have hA_zero : A 0 = 0 := by simp [A]
    have hB_zero : B 0 = 0 := by simp [B]
    have hA_d : A d = 1 := by
      have hf : Finset.univ.filter (fun q : Fin d ↦ q.val < d) = Finset.univ :=
        Finset.filter_true_of_mem fun q _ ↦ q.isLt
      dsimp only [A]; rw [hf, ha'_sum]
    have hB_d : B d = 1 := by
      have hf : Finset.univ.filter (fun q : Fin d ↦ q.val < d) = Finset.univ :=
        Finset.filter_true_of_mem fun q _ ↦ q.isLt
      dsimp only [B]; rw [hf, hb'_sum]
    have hB_le_A : ∀ k : ℕ, k ≤ d → B k ≤ A k := by
      intro k hkd
      by_contra hlt
      push Not at hlt
      -- There must be some `r₀ < k` with `a' r₀ < b' r₀`:
      have hex_neg : ∃ r₀ : Fin d, r₀.val < k ∧ a' r₀ < b' r₀ := by
        by_contra hall_ge
        push Not at hall_ge
        have hle : B k ≤ A k := Finset.sum_le_sum fun r hr ↦
          hall_ge r (Finset.mem_filter.mp hr).2
        linarith
      obtain ⟨r₀, hr₀_lt, hr₀_ab⟩ := hex_neg
      -- Every `r` with `k ≤ r.val` satisfies `a' r ≤ b' r`:
      have htail_le : ∀ r : Fin d, k ≤ r.val → a' r ≤ b' r := by
        intro r hr_ge
        have hr₀_le_r : r₀ ≤ r := Fin.le_def.mpr (by omega)
        have hk_le : key (π r₀) ≤ key (π r) := hmono hr₀_le_r
        have hab₀_bd : -2 ≤ a' r₀ - b' r₀ ∧ a' r₀ - b' r₀ ≤ 2 :=
          ⟨by linarith [ha_nn (π r₀), hb_le1 (π r₀)],
           by linarith [ha_le1 (π r₀), hb_nn (π r₀)]⟩
        have hab_bd : -2 ≤ a' r - b' r ∧ a' r - b' r ≤ 2 :=
          ⟨by linarith [ha_nn (π r), hb_le1 (π r)],
           by linarith [ha_le1 (π r), hb_nn (π r)]⟩
        dsimp only [key] at hk_le
        change _ - (a' r₀ - b' r₀) ≤ _ - (a' r - b' r) at hk_le
        by_cases hs₀ : σ₀ (π r₀) = τ₀ (π r₀)
        · rw [ite_eq_left hs₀, ite_eq_right (not_le.mpr hr₀_ab)] at hk_le
          -- `key (π r₀) ≥ 8`, so `σ₀ (π r) = τ₀ (π r)` and `¬ (b' r ≤ a' r)`:
          by_cases hsr : σ₀ (π r) = τ₀ (π r)
          · rw [ite_eq_left hsr] at hk_le
            by_cases hba : b' r ≤ a' r
            · rw [ite_eq_left hba] at hk_le; linarith
            · exact (not_le.mp hba).le
          · rw [ite_eq_right hsr] at hk_le; linarith
        · rw [ite_eq_right hs₀] at hk_le
          -- `key (π r₀) ≥ 0 - (a' r₀ - b' r₀) > 0`, so `r` is either `σ₀ ≠ τ₀` with
          -- `a' r - b' r ≤ a' r₀ - b' r₀ < 0` or `σ₀ = τ₀` with `a' r < b' r`:
          by_cases hsr : σ₀ (π r) = τ₀ (π r)
          · rw [ite_eq_left hsr] at hk_le
            by_cases hba : b' r ≤ a' r
            · rw [ite_eq_left hba] at hk_le; linarith
            · exact (not_le.mp hba).le
          · rw [ite_eq_right hsr] at hk_le; linarith
      -- Summing over `r < k` and `k ≤ r` contradicts `A d = 1 = B d`:
      have hsplit_a : A k + ∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ ¬ r.val < k), a' r = 1 := by
        dsimp only [A]
        rw [Finset.sum_filter_add_sum_filter_not, ha'_sum]
      have hsplit_b : B k + ∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ ¬ r.val < k), b' r = 1 := by
        dsimp only [B]
        rw [Finset.sum_filter_add_sum_filter_not, hb'_sum]
      have htail_sum : ∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ ¬ r.val < k), a' r ≤
          ∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ ¬ r.val < k), b' r :=
        Finset.sum_le_sum fun r hr ↦ htail_le r (not_lt.mp (Finset.mem_filter.mp hr).2)
      linarith
    -- Closed-form upper-triangular quantile coupling `γ : Fin d → Fin d → ℝ`:
    let γ : Fin d → Fin d → ℝ := fun i j ↦
      max 0 (min (A (i.val + 1)) (B (j.val + 1)) - max (A i.val) (B j.val))
    have hγ_nn : ∀ i j, 0 ≤ γ i j := fun i j ↦ le_max_left _ _
    have hγ_ut : ∀ i j : Fin d, ¬ (i ≤ j) → γ i j = 0 := by
      intro i j hnot
      have hji : j.val + 1 ≤ i.val := by
        have : j < i := not_le.mp hnot
        omega
      have hA_mono_nat : Monotone A := monotone_nat_of_le_succ hA_mono
      have hB_le : B (j.val + 1) ≤ A i.val :=
        (hB_le_A (j.val + 1) (by omega)).trans (hA_mono_nat hji)
      dsimp only [γ]
      have hmin : min (A (i.val + 1)) (B (j.val + 1)) ≤ B (j.val + 1) := min_le_right _ _
      have hmax : A i.val ≤ max (A i.val) (B j.val) := le_max_left _ _
      exact max_eq_left (by linarith)
    have hγ_row : ∀ i : Fin d, ∑ j : Fin d, γ i j = a' i := by
      intro i
      have hterm : ∀ j : Fin d,
          γ i j = max (A i.val) (min (A (i.val + 1)) (B (j.val + 1))) -
            max (A i.val) (min (A (i.val + 1)) (B j.val)) := fun j ↦
        interval_overlap_eq_clamp_sub (hA_mono i.val) (hB_mono j.val)
      simp_rw [hterm]
      let f_row : ℕ → ℝ := fun k ↦ max (A i.val) (min (A (i.val + 1)) (B k))
      change (∑ j : Fin d, (f_row (j.val + 1) - f_row j.val)) = a' i
      have htel : ∀ m : ℕ, ∑ k ∈ Finset.range m, (f_row (k + 1) - f_row k) = f_row m - f_row 0 := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; ring
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ f_row (k + 1) - f_row k) d, htel d]
      have hf_d : f_row d = A (i.val + 1) := by
        dsimp only [f_row]
        have hAi_le1 : A (i.val + 1) ≤ 1 := by
          rw [← hA_d]
          exact monotone_nat_of_le_succ hA_mono (by omega)
        rw [hB_d, min_eq_left hAi_le1, max_eq_right (hA_mono i.val)]
      have hf_0 : f_row 0 = A i.val := by
        dsimp only [f_row]
        have hAi0 : 0 ≤ A i.val := Finset.sum_nonneg fun r _ ↦ ha_nn (π r)
        rw [hB_zero, min_eq_right (hAi0.trans (hA_mono i.val)), max_eq_left hAi0]
      rw [hf_d, hf_0, hA_step i]
    have hγ_col : ∀ j : Fin d, ∑ i : Fin d, γ i j = b' j := by
      intro j
      have hterm : ∀ i : Fin d,
          γ i j = max (B j.val) (min (B (j.val + 1)) (A (i.val + 1))) -
            max (B j.val) (min (B (j.val + 1)) (A i.val)) := fun i ↦ by
        dsimp only [γ]
        rw [min_comm, max_comm (A i.val) (B j.val)]
        exact interval_overlap_eq_clamp_sub (hB_mono j.val) (hA_mono i.val)
      simp_rw [hterm]
      let f_col : ℕ → ℝ := fun k ↦ max (B j.val) (min (B (j.val + 1)) (A k))
      change (∑ i : Fin d, (f_col (i.val + 1) - f_col i.val)) = b' j
      have htel : ∀ m : ℕ, ∑ k ∈ Finset.range m, (f_col (k + 1) - f_col k) = f_col m - f_col 0 := by
        intro m; induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; ring
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ f_col (k + 1) - f_col k) d, htel d]
      have hf_d : f_col d = B (j.val + 1) := by
        dsimp only [f_col]
        have hBj_le1 : B (j.val + 1) ≤ 1 := by
          rw [← hB_d]
          exact monotone_nat_of_le_succ hB_mono (by omega)
        rw [hA_d, min_eq_left hBj_le1, max_eq_right (hB_mono j.val)]
      have hf_0 : f_col 0 = B j.val := by
        dsimp only [f_col]
        have hBj0 : 0 ≤ B j.val := Finset.sum_nonneg fun r _ ↦ hb_nn (π r)
        rw [hA_zero, min_eq_right (hBj0.trans (hB_mono j.val)), max_eq_left hBj0]
      rw [hf_d, hf_0, hB_step j]
    have hγ_tot : ∑ i : Fin d, ∑ j : Fin d, γ i j = 1 := by
      simp_rw [hγ_row]; exact ha'_sum
    -- Facet sign sequence `σStep s` (`0 ≤ s ≤ d`) and ridge states `p_state s i j`:
    let σStep : ℕ → Fin d → Bool := fun s k ↦ if (π.symm k).val < s then σ₀ k else τ₀ k
    let p_state : ℕ → Fin d → Fin d → Euc d := fun s i j ↦
      if j.val < s then crossVert d (π i, σ₀ (π i)) else crossVert d (π j, τ₀ (π j))
    have hp_mem_facet : ∀ (s : ℕ) (i j : Fin d), i ≤ j →
        p_state s i j ∈ (crossFacet d hd (σStep s)).carrier := by
      intro s i j hij
      dsimp only [p_state]
      by_cases hjs : j.val < s
      · rw [ite_eq_left hjs]
        have his : (π.symm (π i)).val < s := by
          rw [π.symm_apply_apply]; exact Fin.le_def.mp hij |>.trans_lt hjs
        have hσi : σStep s (π i) = σ₀ (π i) := ite_eq_left his
        rw [← hσi, mem_crossFacet_iff]
        refine ⟨fun k ↦ ?_, ?_⟩
        · rw [crossVert_apply]; split_ifs with hk
          · subst hk; rw [crossSign_mul_self]; norm_num
          · rw [mul_zero]
        · simp_rw [crossVert_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
            ite_eq_left (Finset.mem_univ _), crossSign_mul_self]
      · rw [ite_eq_right hjs]
        have hnj : ¬ ((π.symm (π j)).val < s) := by rw [π.symm_apply_apply]; exact hjs
        have hσj : σStep s (π j) = τ₀ (π j) := ite_eq_right hnj
        rw [← hσj, mem_crossFacet_iff]
        refine ⟨fun k ↦ ?_, ?_⟩
        · rw [crossVert_apply]; split_ifs with hk
          · subst hk; rw [crossSign_mul_self]; norm_num
          · rw [mul_zero]
        · simp_rw [crossVert_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
            ite_eq_left (Finset.mem_univ _), crossSign_mul_self]
    let X_val : ℕ → Euc d := fun s ↦ ∑ i : Fin d, ∑ j : Fin d, γ i j • p_state s i j
    have hX_facet : ∀ s : ℕ, X_val s ∈ (crossFacet d hd (σStep s)).carrier := by
      intro s
      have hflat : X_val s = ∑ q : Fin d × Fin d, γ q.1 q.2 •
          (if q.1 ≤ q.2 then p_state s q.1 q.2 else crossVert d (0, σStep s 0)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hij : i ≤ j
        · rw [ite_eq_left hij]
        · rw [ite_eq_right hij, hγ_ut i j hij, zero_smul, zero_smul]
      rw [hflat]
      refine (crossFacet d hd (σStep s)).convex.sum_mem (fun q _ ↦ hγ_nn q.1 q.2)
        (by rw [Fintype.sum_prod_type]; exact hγ_tot) fun q _ ↦ ?_
      by_cases hq : q.1 ≤ q.2
      · rw [ite_eq_left hq]; exact hp_mem_facet s q.1 q.2 hq
      · rw [ite_eq_right hq, mem_crossFacet_iff]
        refine ⟨fun k ↦ ?_, ?_⟩
        · rw [crossVert_apply]; split_ifs with hk
          · subst hk; rw [crossSign_mul_self]; norm_num
          · rw [mul_zero]
        · simp_rw [crossVert_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
            ite_eq_left (Finset.mem_univ _), crossSign_mul_self]
    let X_bp : ℕ → BoundaryPoint P := fun s ↦
      ⟨X_val s, (crossFacet d hd (σStep s)).subset_frontier (hX_facet s)⟩
    have hX_d : X_bp d = x := by
      apply BoundaryPoint.ext
      change ∑ i : Fin d, ∑ j : Fin d, γ i j • p_state d i j = x.val
      have h1 : ∀ i j : Fin d, p_state d i j = crossVert d (π i, σ₀ (π i)) :=
        fun i j ↦ ite_eq_left j.isLt
      simp_rw [h1, ← Finset.sum_smul, hγ_row]
      rw [Equiv.sum_comp (π : Fin d ≃ Fin d) (fun k ↦ a k • crossVert d (k, σ₀ k))]
      ext k
      have hs_k : (∑ m : Fin d, a m • crossVert d (m, σ₀ m)) k =
          ∑ m : Fin d, a m * crossVert d (m, σ₀ m) k := by simp
      rw [hs_k]
      simp_rw [crossVert_apply, mul_ite, mul_zero, Finset.sum_ite_eq,
        ite_eq_left (Finset.mem_univ _)]
      dsimp only [a]
      rw [← hx_σ₀ k, mul_comm, ← mul_assoc, crossSign_mul_self, one_mul]
    have hX_0 : X_bp 0 = y := by
      apply BoundaryPoint.ext
      change ∑ i : Fin d, ∑ j : Fin d, γ i j • p_state 0 i j = y.val
      have h1 : ∀ i j : Fin d, p_state 0 i j = crossVert d (π j, τ₀ (π j)) :=
        fun i j ↦ ite_eq_right (Nat.not_lt_zero j.val)
      simp_rw [h1]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul, hγ_col]
      rw [Equiv.sum_comp (π : Fin d ≃ Fin d) (fun k ↦ b k • crossVert d (k, τ₀ k))]
      ext k
      have hs_k : (∑ m : Fin d, b m • crossVert d (m, τ₀ m)) k =
          ∑ m : Fin d, b m * crossVert d (m, τ₀ m) k := by simp
      rw [hs_k]
      simp_rw [crossVert_apply, mul_ite, mul_zero, Finset.sum_ite_eq,
        ite_eq_left (Finset.mem_univ _)]
      dsimp only [b]
      rw [← hy_τ₀ k, mul_comm, ← mul_assoc, crossSign_mul_self, one_mul]
    -- Single-step ridge-midpoint bound `dist (X_bp (r.val + 1)) (X_bp r.val) ≤ ∑_i γ i r * B_val`:
    have hstep_dist : ∀ r : Fin d,
        dist (X_bp (r.val + 1)) (X_bp r.val) ≤ (∑ i : Fin d, γ i r) * B_val := by
      intro r
      -- Ridge centroid `c_r ∈ F_{σStep (r+1)} ∩ F_{σStep r}`:
      let c_r : Euc d := (1 / ((d : ℝ) - 1)) •
        ∑ m ∈ Finset.univ.erase r, crossVert d (π m, σStep r.val (π m))
      have hc_r_both : c_r ∈ (crossFacet d hd (σStep (r.val + 1))).carrier ∧
          c_r ∈ (crossFacet d hd (σStep r.val)).carrier := by
        have hcard_er : ∑ _m ∈ Finset.univ.erase r, (1 / ((d : ℝ) - 1)) = 1 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd1, Nat.cast_one,
            mul_one_div_cancel hd1_pos.ne']
        have hsame_m : ∀ m ∈ Finset.univ.erase r,
            σStep (r.val + 1) (π m) = σStep r.val (π m) := fun m hm ↦ by
          have hmr : m.val ≠ r.val := Fin.val_ne_of_ne (Finset.mem_erase.mp hm).1
          dsimp only [σStep]
          rw [π.symm_apply_apply]
          by_cases hlt : m.val < r.val
          · rw [ite_eq_left (by omega), ite_eq_left hlt]
          · rw [ite_eq_right (by omega), ite_eq_right hlt]
        have hmem_v : ∀ (s' : ℕ) (k : Fin d),
            crossVert d (k, σStep s' k) ∈ (crossFacet d hd (σStep s')).carrier := fun s' k ↦ by
          rw [mem_crossFacet_iff]
          refine ⟨fun j ↦ ?_, ?_⟩
          · rw [crossVert_apply]; split_ifs with hjk
            · subst hjk; rw [crossSign_mul_self]; norm_num
            · rw [mul_zero]
          · simp_rw [crossVert_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
            ite_eq_left (Finset.mem_univ _), crossSign_mul_self]
        dsimp only [c_r]
        rw [Finset.smul_sum]
        exact ⟨(crossFacet d hd _).convex.sum_mem (fun _ _ ↦ by positivity) hcard_er
                 fun m hm ↦ hsame_m m hm ▸ hmem_v (r.val + 1) (π m),
               (crossFacet d hd _).convex.sum_mem (fun _ _ ↦ by positivity) hcard_er
                 fun m _ ↦ hmem_v r.val (π m)⟩
      have hnorm_cr : ∀ b_sgn : Bool,
          ‖crossVert d (π r, b_sgn) - c_r‖ = Real.sqrt ((d : ℝ) / ((d : ℝ) - 1)) := by
        intro b_sgn
        refine ((Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _)).mpr ?_).symm
        symm
        rw [EuclideanSpace.norm_sq_eq]
        simp_rw [Real.norm_eq_abs, sq_abs]
        have hcr_coord : ∀ m : Fin d,
            c_r (π m) = if m = r then 0 else crossSign (σStep r.val (π m)) / ((d : ℝ) - 1) := by
          intro m
          dsimp only [c_r]
          have hs_m : ((1 / ((d : ℝ) - 1)) •
              ∑ q ∈ Finset.univ.erase r, crossVert d (π q, σStep r.val (π q))) (π m) =
              (1 / ((d : ℝ) - 1)) *
                ∑ q ∈ Finset.univ.erase r, crossVert d (π q, σStep r.val (π q)) (π m) := by simp
          rw [hs_m]
          simp_rw [crossVert_apply, π.injective.eq_iff]
          by_cases hmr : m = r
          · subst hmr
            have h0 : ∑ q ∈ Finset.univ.erase m,
                (if m = q then crossSign (σStep m.val (π q)) else 0) = 0 :=
              Finset.sum_eq_zero fun q hq ↦ ite_eq_right (Finset.mem_erase.mp hq).1.symm
            rw [ite_eq_left rfl, h0, mul_zero]
          · rw [ite_eq_right hmr, Finset.sum_ite_eq,
              ite_eq_left (Finset.mem_erase.mpr ⟨hmr, Finset.mem_univ m⟩)]
            ring
        rw [← Equiv.sum_comp (π : Fin d ≃ Fin d)
          (fun k ↦ ((crossVert d (π r, b_sgn) - c_r) k) ^ 2)]
        simp_rw [PiLp.sub_apply, hcr_coord, crossVert_apply, π.injective.eq_iff]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), ite_eq_left rfl, ite_eq_left rfl,
          sub_zero,
          crossSign_sq]
        have hrest : ∀ m ∈ Finset.univ.erase r,
            ((if m = r then crossSign b_sgn else 0) -
              (if m = r then 0 else crossSign (σStep r.val (π m)) / ((d : ℝ) - 1))) ^ 2 =
            1 / ((d : ℝ) - 1) ^ 2 := fun m hm ↦ by
          have hmr := (Finset.mem_erase.mp hm).1
          rw [ite_eq_right hmr, ite_eq_right hmr, zero_sub, neg_sq, div_pow, crossSign_sq]
        rw [Finset.sum_congr rfl hrest, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_sub hd1, Nat.cast_one]
        field_simp [hd1_pos.ne']; ring
      -- Define `p_mid i j` in `F_{σStep (r+1)} ∩ F_{σStep r}` for `i ≤ j`:
      let p_mid : Fin d → Fin d → Euc d := fun i j ↦
        if j = r then
          if i < r then crossVert d (π i, σ₀ (π i))
          else if σ₀ (π r) = τ₀ (π r) then crossVert d (π r, σ₀ (π r)) else c_r
        else p_state r.val i j
      have hpmid_both : ∀ i j : Fin d, i ≤ j →
          p_mid i j ∈ (crossFacet d hd (σStep (r.val + 1))).carrier ∧
          p_mid i j ∈ (crossFacet d hd (σStep r.val)).carrier := by
        intro i j hij
        dsimp only [p_mid]
        by_cases hjr : j = r
        · subst hjr; rw [ite_eq_left rfl]
          by_cases hir : i < j
          · rw [ite_eq_left hir]
            have h1 : p_state (j.val + 1) i j = crossVert d (π i, σ₀ (π i)) :=
              ite_eq_left (Nat.lt_succ_self j.val)
            have h2 : p_state j.val i i = crossVert d (π i, σ₀ (π i)) := ite_eq_left hir
            exact ⟨h1 ▸ hp_mem_facet (j.val + 1) i j hij, h2 ▸ hp_mem_facet j.val i i le_rfl⟩
          · rw [ite_eq_right hir]
            have hij_eq : i = j := le_antisymm hij (not_lt.mp hir)
            subst hij_eq
            by_cases hsame_r : σ₀ (π i) = τ₀ (π i)
            · rw [ite_eq_left hsame_r]
              have h1 : p_state (i.val + 1) i i = crossVert d (π i, σ₀ (π i)) :=
                ite_eq_left (Nat.lt_succ_self i.val)
              have h2 : p_state i.val i i = crossVert d (π i, σ₀ (π i)) := by
                dsimp [p_state]; rw [ite_eq_right (Nat.lt_irrefl _), hsame_r]
              exact ⟨h1 ▸ hp_mem_facet (i.val + 1) i i le_rfl,
                     h2 ▸ hp_mem_facet i.val i i le_rfl⟩
            · rw [ite_eq_right hsame_r]; exact hc_r_both
        · rw [ite_eq_right hjr]
          have hstate_eq : p_state (r.val + 1) i j = p_state r.val i j := by
            dsimp only [p_state]
            have hlt_iff : (j.val < r.val + 1) ↔ (j.val < r.val) := by
              have hne_v : j.val ≠ r.val := Fin.val_ne_of_ne hjr
              omega
            by_cases hlt : j.val < r.val
            · rw [ite_eq_left (hlt_iff.mpr hlt), ite_eq_left hlt]
            · rw [ite_eq_right (mt hlt_iff.mp hlt), ite_eq_right hlt]
          exact ⟨hstate_eq ▸ hp_mem_facet (r.val + 1) i j hij, hp_mem_facet r.val i j hij⟩
      let M_val : Euc d := ∑ i : Fin d, ∑ j : Fin d, γ i j • p_mid i j
      have hM_both : M_val ∈ (crossFacet d hd (σStep (r.val + 1))).carrier ∧
          M_val ∈ (crossFacet d hd (σStep r.val)).carrier := by
        have hflat : M_val = ∑ q : Fin d × Fin d, γ q.1 q.2 •
            (if q.1 ≤ q.2 then p_mid q.1 q.2 else c_r) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i ≤ j
          · rw [ite_eq_left hij]
          · rw [ite_eq_right hij, hγ_ut i j hij, zero_smul, zero_smul]
        rw [hflat]
        exact ⟨(crossFacet d hd _).convex.sum_mem (fun q _ ↦ hγ_nn q.1 q.2)
                 (by rw [Fintype.sum_prod_type]; exact hγ_tot) fun q _ ↦ by
                   by_cases hq : q.1 ≤ q.2
                   · rw [ite_eq_left hq]; exact (hpmid_both q.1 q.2 hq).1
                   · rw [ite_eq_right hq]; exact hc_r_both.1,
               (crossFacet d hd _).convex.sum_mem (fun q _ ↦ hγ_nn q.1 q.2)
                 (by rw [Fintype.sum_prod_type]; exact hγ_tot) fun q _ ↦ by
                   by_cases hq : q.1 ≤ q.2
                   · rw [ite_eq_left hq]; exact (hpmid_both q.1 q.2 hq).2
                   · rw [ite_eq_right hq]; exact hc_r_both.2⟩
      let M_bp : BoundaryPoint P :=
        ⟨M_val, (crossFacet d hd (σStep r.val)).subset_frontier hM_both.2⟩
      have hd_left : dist (X_bp (r.val + 1)) M_bp = ‖X_val (r.val + 1) - M_val‖ :=
        facet_segment_boundaryDist_eq_norm P hd2 (crossFacet d hd (σStep (r.val + 1)))
          (hX_facet (r.val + 1)) hM_both.1
      have hd_right : dist M_bp (X_bp r.val) = ‖M_val - X_val r.val‖ :=
        facet_segment_boundaryDist_eq_norm P hd2 (crossFacet d hd (σStep r.val))
          hM_both.2 (hX_facet r.val)
      have hpair_len : ∀ i j : Fin d,
          γ i j * (‖p_state (r.val + 1) i j - p_mid i j‖ + ‖p_mid i j - p_state r.val i j‖) ≤
            if j = r then γ i r * B_val else 0 := by
        intro i j
        by_cases hij : i ≤ j
        · by_cases hjr : j = r
          · subst hjr; rw [ite_eq_left rfl]
            refine mul_le_mul_of_nonneg_left ?_ (hγ_nn i j)
            dsimp only [p_mid]
            rw [ite_eq_left rfl]
            by_cases hir : i < j
            · rw [ite_eq_left hir]
              have hp1 : p_state (j.val + 1) i j = crossVert d (π i, σ₀ (π i)) :=
                ite_eq_left (Nat.lt_succ_self j.val)
              have hp0 : p_state j.val i j = crossVert d (π j, τ₀ (π j)) :=
                ite_eq_right (Nat.lt_irrefl j.val)
              rw [hp1, hp0, sub_self, norm_zero, zero_add,
                norm_crossVert_sub_of_fst_ne (π.injective.ne hir.ne)]
              exact hsqrt2_le_B
            · rw [ite_eq_right hir]
              have hij_eq : i = j := le_antisymm hij (not_lt.mp hir)
              subst hij_eq
              have hp1 : p_state (i.val + 1) i i = crossVert d (π i, σ₀ (π i)) :=
                ite_eq_left (Nat.lt_succ_self i.val)
              have hp0 : p_state i.val i i = crossVert d (π i, τ₀ (π i)) :=
                ite_eq_right (Nat.lt_irrefl i.val)
              rw [hp1, hp0]
              by_cases hsame_r : σ₀ (π i) = τ₀ (π i)
              · rw [ite_eq_left hsame_r, hsame_r, sub_self, norm_zero]; linarith
              · rw [ite_eq_right hsame_r, hnorm_cr, norm_sub_rev, hnorm_cr]
                dsimp only [B_val]; linarith
          · rw [ite_eq_right hjr]
            dsimp only [p_mid]
            rw [ite_eq_right hjr, sub_self, norm_zero, add_zero]
            have hstate_eq : p_state (r.val + 1) i j = p_state r.val i j := by
              dsimp only [p_state]
              have hne_v : j.val ≠ r.val := Fin.val_ne_of_ne hjr
              have hlt_iff : (j.val < r.val + 1) ↔ (j.val < r.val) := by omega
              by_cases hlt : j.val < r.val
              · rw [ite_eq_left (hlt_iff.mpr hlt), ite_eq_left hlt]
              · rw [ite_eq_right (mt hlt_iff.mp hlt), ite_eq_right hlt]
            rw [hstate_eq, sub_self, norm_zero, mul_zero]
        · rw [hγ_ut i j hij, zero_mul]
          split_ifs with hjr
          · subst hjr; rw [hγ_ut i j hij, zero_mul]
          · rfl
      calc dist (X_bp (r.val + 1)) (X_bp r.val)
          ≤ dist (X_bp (r.val + 1)) M_bp + dist M_bp (X_bp r.val) := dist_triangle _ _ _
        _ = ‖X_val (r.val + 1) - M_val‖ + ‖M_val - X_val r.val‖ := by rw [hd_left, hd_right]
        _ ≤ (∑ i : Fin d, ∑ j : Fin d, γ i j * ‖p_state (r.val + 1) i j - p_mid i j‖) +
              (∑ i : Fin d, ∑ j : Fin d, γ i j * ‖p_mid i j - p_state r.val i j‖) := by
            refine add_le_add ?_ ?_
            · dsimp only [X_val, M_val]
              rw [← Finset.sum_sub_distrib]
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
              rw [← Finset.sum_sub_distrib]
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
              rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hγ_nn i j)]
            · dsimp only [X_val, M_val]
              rw [← Finset.sum_sub_distrib]
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
              rw [← Finset.sum_sub_distrib]
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
              rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hγ_nn i j)]
        _ = ∑ i : Fin d, ∑ j : Fin d,
              γ i j * (‖p_state (r.val + 1) i j - p_mid i j‖ +
                ‖p_mid i j - p_state r.val i j‖) := by
            simp_rw [mul_add, Finset.sum_add_distrib]
        _ ≤ ∑ i : Fin d, ∑ j : Fin d, (if j = r then γ i r * B_val else 0) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair_len i j
        _ = (∑ i : Fin d, γ i r) * B_val := by
            simp_rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), ← Finset.sum_mul]
    -- Telescope `dist (X_bp d) (X_bp 0)` over `r = 0, ..., d - 1`:
    have hchain : ∀ m : ℕ, m ≤ d →
        dist (X_bp m) (X_bp 0) ≤
          (∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ r.val < m), ∑ i : Fin d, γ i r) * B_val := by
      intro m hmd
      induction m with
      | zero => simp
      | succ m ih =>
        let rm : Fin d := ⟨m, hmd⟩
        have hfilt : Finset.univ.filter (fun r : Fin d ↦ r.val < m + 1) =
            insert rm (Finset.univ.filter (fun r : Fin d ↦ r.val < m)) := by
          ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          exact ⟨fun h ↦ by obtain hlt | heq := Nat.lt_succ_iff_lt_or_eq.mp h
                            · exact Or.inr hlt
                            · exact Or.inl (Fin.ext heq),
                 fun h ↦ by
                   rcases h with rfl | hlt
                   · simp [rm]
                   · omega⟩
        have hnot : rm ∉ Finset.univ.filter (fun r : Fin d ↦ r.val < m) := by simp [rm]
        rw [hfilt, Finset.sum_insert hnot, add_mul]
        calc dist (X_bp (m + 1)) (X_bp 0)
            ≤ dist (X_bp (m + 1)) (X_bp m) + dist (X_bp m) (X_bp 0) :=
              dist_triangle _ (X_bp m) _
          _ ≤ (∑ i : Fin d, γ i rm) * B_val +
                (∑ r ∈ Finset.univ.filter (fun r : Fin d ↦ r.val < m), ∑ i : Fin d, γ i r) *
                  B_val := add_le_add (hstep_dist rm) (ih (Nat.le_of_succ_le hmd))
    have hfin := hchain d le_rfl
    have hf_all : Finset.univ.filter (fun r : Fin d ↦ r.val < d) = Finset.univ :=
      Finset.filter_true_of_mem fun r _ ↦ r.isLt
    rw [hX_d, hX_0, hf_all, Finset.sum_comm, hγ_tot, one_mul] at hfin
    exact hfin
  · -- LOWER BOUND at `(0, true)` and `(0, false)`:
    exact (crossPolytope_antipodal_dist_ge hd).trans
      (Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ (Set.mem_univ _) (Set.mem_univ _))

/-- Exact vertex boundary diameter $D_V(\beta_d) = 2\sqrt{d/(d - 1)}$ and stretch factor
$\varsigma_{\partial \beta_d} = \sqrt{2(d - 1)/d}$ (`L2269`). -/
theorem crossPolytope_vertexBoundaryDiam_and_stretch (d : ℕ) (hd : 3 ≤ d) :
    vertexBoundaryDiam (crossPolytope d hd) (by omega) =
      2 * Real.sqrt ((d : ℝ) / ((d : ℝ) - 1)) ∧
    boundaryStretchFactor (crossPolytope d hd) =
      Real.sqrt (2 * ((d : ℝ) - 1) / (d : ℝ)) := by
  set P := crossPolytope d hd
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := Nat.cast_le.mpr hd
    linarith
  let eV := crossVertexEquiv d hd
  set B_val : ℝ := 2 * Real.sqrt ((d : ℝ) / ((d : ℝ) - 1))
  have hB_pos : 0 < B_val := by dsimp [B_val]; positivity
  -- Exact pairwise vertex distances and skeleton path distances:
  have hpair : ∀ p q : Fin d × Bool, p ≠ q →
      (p.1 ≠ q.1 →
        dist (vertexBoundaryPoint P hd1 (eV p)) (vertexBoundaryPoint P hd1 (eV q)) = Real.sqrt 2 ∧
        euclideanSkeletonPathDist P (eV p) (eV q) = Real.sqrt 2) ∧
      (p.1 = q.1 →
        dist (vertexBoundaryPoint P hd1 (eV p)) (vertexBoundaryPoint P hd1 (eV q)) = B_val ∧
        euclideanSkeletonPathDist P (eV p) (eV q) = 2 * Real.sqrt 2) := by
    intro p q hpq
    refine ⟨fun hne1 ↦ ?_, fun heq1 ↦ ?_⟩
    · have hadj := (crossPolytope_adj_iff hd p q).mpr hne1
      have hdist : dist (vertexBoundaryPoint P hd1 (eV p)) (vertexBoundaryPoint P hd1 (eV q)) =
          Real.sqrt 2 := by
        rw [edge_intrinsicDist_eq_norm P hd2 hadj]
        exact norm_crossVert_sub_of_fst_ne hne1
      refine ⟨hdist, le_antisymm ?_ ?_⟩
      · refine (euclideanSkeletonPathDist_le_walk P hadj.toWalk).trans_eq ?_
        simp only [euclideanWalkLen]; rw [add_zero]
        exact norm_crossVert_sub_of_fst_ne hne1
      · rw [← hdist]
        exact boundaryDist_le_euclideanSkeletonPathDist P hd2 (eV p) (eV q)
    · -- Antipodal pair `p.1 = q.1`, `p ≠ q`:
      have hdist_le : dist (vertexBoundaryPoint P hd1 (eV p)) (vertexBoundaryPoint P hd1 (eV q)) ≤
          B_val := by
        dsimp only [B_val]; rw [← crossPolytope_boundaryDiam d hd]
        exact Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ (Set.mem_univ _) (Set.mem_univ _)
      have hdist_ge : B_val ≤
          dist (vertexBoundaryPoint P hd1 (eV p)) (vertexBoundaryPoint P hd1 (eV q)) := by
        -- Same closed-cover argument at coordinate `p.1`:
        let sgn_p : ℝ := crossSign p.2
        let S₀ : Set (Euc d) := {z : Euc d | 0 ≤ sgn_p * z p.1}
        let S₁ : Set (Euc d) := {z : Euc d | sgn_p * z p.1 ≤ 0}
        have hcont : Continuous (fun z : Euc d ↦ sgn_p * z p.1) :=
          continuous_const.mul (PiLp.continuous_apply 2 _ p.1)
        have hcov : frontier P.carrier ⊆ S₀ ∪ S₁ := fun z _ ↦ le_total 0 (sgn_p * z p.1)
        have hxp : (vertexBoundaryPoint P hd1 (eV p)).val ∈ S₀ := by
          change 0 ≤ sgn_p * crossVert d p p.1
          rw [crossVert_apply, ite_eq_left rfl, crossSign_mul_self]; norm_num
        have hyq : (vertexBoundaryPoint P hd1 (eV q)).val ∈ S₁ := by
          change sgn_p * crossVert d q p.1 ≤ 0
          rw [crossVert_apply, ite_eq_left heq1]
          rcases p with ⟨ip, bp⟩; rcases q with ⟨iq, bq⟩
          dsimp only at heq1; subst heq1
          cases bp <;> cases bq <;> simp_all [sgn_p, crossSign]
        refine boundaryDist_ge_of_closed_cover P hd2 (isClosed_Ici.preimage hcont)
          (isClosed_Iic.preimage hcont) hcov hxp hyq hB_pos.le fun z hz_fr hz₀ hz₁ ↦ ?_
        have hzp_mul0 : sgn_p * z p.1 = 0 := le_antisymm hz₁ hz₀
        have hsgn_ne : sgn_p ≠ 0 := by dsimp [sgn_p]; cases p.2 <;> norm_num [crossSign]
        have hzp0 : z p.1 = 0 := (mul_eq_zero.mp hzp_mul0).resolve_left hsgn_ne
        have hsum_z := (mem_frontier_crossPolytope_iff hd z).mp hz_fr
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.1), hzp0, abs_zero, zero_add] at hsum_z
        have hcard_er : ((Finset.univ.erase p.1).card : ℝ) = (d : ℝ) - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ p.1), Finset.card_univ, Fintype.card_fin,
            Nat.cast_sub hd1, Nat.cast_one]
        have hcs : 1 / ((d : ℝ) - 1) ≤ ∑ j ∈ Finset.univ.erase p.1, (z j) ^ 2 := by
          have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase p.1) (f := fun j ↦ |z j|)
          simp_rw [sq_abs] at h1
          rw [hsum_z, one_pow, hcard_er] at h1
          exact (div_le_iff₀' hd1_pos).mpr h1
        have hnorm_v : ∀ r : Fin d × Bool, r.1 = p.1 →
            Real.sqrt ((d : ℝ) / ((d : ℝ) - 1)) ≤ ‖z - crossVert d r‖ := by
          intro r hr1
          refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
          rw [EuclideanSpace.norm_sq_eq]
          simp_rw [Real.norm_eq_abs, sq_abs]
          change _ ≤ ∑ j : Fin d, (z j - crossVert d r j) ^ 2
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.1), hzp0, crossVert_apply,
            ite_eq_left hr1.symm, zero_sub, neg_sq, crossSign_sq]
          have hrest : ∀ j ∈ Finset.univ.erase p.1,
              (z j - crossVert d r j) ^ 2 = (z j) ^ 2 := fun j hj ↦ by
            rw [crossVert_apply, ite_eq_right (hr1 ▸ (Finset.mem_erase.mp hj).1), sub_zero]
          rw [Finset.sum_congr rfl hrest]
          have hid : (d : ℝ) / ((d : ℝ) - 1) = 1 + 1 / ((d : ℝ) - 1) := by
            field_simp [hd1_pos.ne']; ring
          linarith
        have hn1 := hnorm_v p rfl
        have hn2 : Real.sqrt ((d : ℝ) / ((d : ℝ) - 1)) ≤ ‖crossVert d q - z‖ := by
          rw [norm_sub_rev]; exact hnorm_v q heq1.symm
        dsimp only [B_val]
        change 2 * Real.sqrt ((d : ℝ) / ((d : ℝ) - 1)) ≤ ‖z - crossVert d p‖ + ‖crossVert d q - z‖
        linarith
      have hdist_eq : dist (vertexBoundaryPoint P hd1 (eV p)) (vertexBoundaryPoint P hd1 (eV q)) =
          B_val := le_antisymm hdist_le hdist_ge
      refine ⟨hdist_eq, le_antisymm ?_ ?_⟩
      · -- 2-edge walk via `k ≠ p.1`:
        let k : Fin d := if p.1 = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hk : k ≠ p.1 := by
          dsimp only [k]
          by_cases hp0 : p.1 = ⟨0, by omega⟩
          · rw [ite_eq_left hp0, hp0]; exact Fin.ne_of_val_ne Nat.one_ne_zero
          · rw [ite_eq_right hp0]; exact Ne.symm hp0
        have hadj1 : P.oneSkeleton.Adj (eV p) (eV (k, true)) :=
          (crossPolytope_adj_iff hd p (k, true)).mpr hk.symm
        have hadj2 : P.oneSkeleton.Adj (eV (k, true)) (eV q) :=
          (crossPolytope_adj_iff hd (k, true) q).mpr (heq1 ▸ hk)
        refine (euclideanSkeletonPathDist_le_walk P (hadj1.toWalk.append hadj2.toWalk)).trans ?_
        change ‖(eV p).1 - (eV (k, true)).1‖ + (‖(eV (k, true)).1 - (eV q).1‖ + 0) ≤ 2 * Real.sqrt 2
        rw [coe_crossVertexEquiv, coe_crossVertexEquiv, coe_crossVertexEquiv,
          norm_crossVert_sub_of_fst_ne hk.symm, norm_crossVert_sub_of_fst_ne (heq1 ▸ hk)]
        linarith
      · -- Every walk between non-adjacent vertices has `≥ 2` edges, each of length `√2`:
        obtain ⟨w, _, hw_eq⟩ := exists_isPath_euclideanWalkLen_eq P (eV p) (eV q)
        rw [← hw_eq]
        have hnadj : ¬ P.oneSkeleton.Adj (eV p) (eV q) := by
          rw [crossPolytope_adj_iff hd p q]; exact not_not.mpr heq1
        suffices hwalk_ge : ∀ (a b : P.Vertex), a ≠ b → ¬ P.oneSkeleton.Adj a b →
            ∀ (w₀ : P.oneSkeleton.Walk a b), 2 * Real.sqrt 2 ≤ euclideanWalkLen P w₀ from
          hwalk_ge (eV p) (eV q) (eV.injective.ne hpq) hnadj w
        intro a b hab hnadj_ab w₀
        cases w₀ with
        | nil => exact absurd rfl hab
        | @cons _ z _ hadj1 w_tail =>
          cases w_tail with
          | nil => exact absurd hadj1 hnadj_ab
          | @cons _ z₂ _ hadj2 w_rest =>
            simp only [euclideanWalkLen]
            have hed_norm : ∀ {u₁ u₂ : P.Vertex}, P.oneSkeleton.Adj u₁ u₂ →
                ‖u₁.1 - u₂.1‖ = Real.sqrt 2 := by
              intro u₁ u₂ hadj_u
              have hadj' : P.oneSkeleton.Adj (eV (eV.symm u₁)) (eV (eV.symm u₂)) := by
                rwa [eV.apply_symm_apply, eV.apply_symm_apply]
              rw [← eV.apply_symm_apply u₁, ← eV.apply_symm_apply u₂]
              exact norm_crossVert_sub_of_fst_ne ((crossPolytope_adj_iff hd _ _).mp hadj')
            have hlen1 := hed_norm hadj1
            have hlen2 := hed_norm hadj2
            have hrest_nn := euclideanWalkLen_nonneg P w_rest
            linarith
  have hDV : vertexBoundaryDiam P hd1 = B_val := by
    unfold vertexBoundaryDiam
    refine le_antisymm ?_ ?_
    · refine Metric.diam_le_of_forall_dist_le hB_pos.le ?_
      rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
      dsimp only [B_val]; rw [← crossPolytope_boundaryDiam d hd]
      exact Metric.dist_le_diam_of_mem BoundedSpace.bounded_univ (Set.mem_univ _) (Set.mem_univ _)
    · let i0 : Fin d := ⟨0, by omega⟩
      have htf : (i0, true) ≠ (i0, false) := fun h ↦ Bool.noConfusion (congrArg Prod.snd h)
      rw [← ((hpair (i0, true) (i0, false) htf).2 rfl).1]
      exact Metric.dist_le_diam_of_mem
        (BoundedSpace.bounded_univ.subset (Set.subset_univ _))
        ⟨eV (i0, true), rfl⟩ ⟨eV (i0, false), rfl⟩
  have hratio_eq : (2 * Real.sqrt 2) / B_val = Real.sqrt (2 * ((d : ℝ) - 1) / (d : ℝ)) := by
    dsimp only [B_val]
    have hs_pos : 0 < Real.sqrt ((d : ℝ) / ((d : ℝ) - 1)) := by positivity
    rw [mul_div_mul_left _ _ two_ne_zero, ← Real.sqrt_div two_pos.le]
    congr 1; field_simp [hd_pos.ne', hd1_pos.ne']
  have h1_le_rat : 1 ≤ Real.sqrt (2 * ((d : ℝ) - 1) / (d : ℝ)) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [one_pow, le_div_iff₀ hd_pos]
    have : (3 : ℝ) ≤ d := Nat.cast_le.mpr hd
    linarith
  let i0 : Fin d := ⟨0, by omega⟩
  have htf_ne : (i0, true) ≠ (i0, false) := fun h ↦ Bool.noConfusion (congrArg Prod.snd h)
  let pairs : Finset (P.Vertex × P.Vertex) := Finset.univ.filter (fun pq ↦ pq.1 ≠ pq.2)
  have hmem0 : (eV (i0, true), eV (i0, false)) ∈ pairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, eV.injective.ne htf_ne⟩
  have hne_pairs : pairs.Nonempty := ⟨_, hmem0⟩
  refine ⟨hDV, le_antisymm ?_ ?_⟩
  · rw [boundaryStretchFactor, dite_eq_left hd2, dite_eq_left hne_pairs]
    refine Finset.sup'_le hne_pairs _ fun ⟨u, v⟩ hp ↦ ?_
    have huv : u ≠ v := (Finset.mem_filter.mp hp).2
    let p := eV.symm u; let q := eV.symm v
    have hu : u = eV p := (eV.apply_symm_apply u).symm
    have hv : v = eV q := (eV.apply_symm_apply v).symm
    have hpq : p ≠ q := fun h ↦ huv (hu ▸ hv ▸ congrArg eV h)
    rw [hu, hv]
    by_cases h1 : p.1 ≠ q.1
    · obtain ⟨hd_uv, he_uv⟩ := (hpair p q hpq).1 h1
      rw [he_uv, hd_uv, div_self (Real.sqrt_pos.mpr two_pos).ne']
      exact h1_le_rat
    · push Not at h1
      obtain ⟨hd_uv, he_uv⟩ := (hpair p q hpq).2 h1
      rw [he_uv, hd_uv, hratio_eq]
  · rw [boundaryStretchFactor, dite_eq_left hd2, dite_eq_left hne_pairs, ← hratio_eq]
    obtain ⟨hd_0, he_0⟩ := (hpair (i0, true) (i0, false) htf_ne).2 rfl
    rw [← hd_0, ← he_0]
    exact Finset.le_sup' (f := fun pq : P.Vertex × P.Vertex ↦
      euclideanSkeletonPathDist P pq.1 pq.2 /
        dist (vertexBoundaryPoint P hd1 pq.1) (vertexBoundaryPoint P hd1 pq.2)) hmem0

theorem crossPolytope_incV_and_incE {d : ℕ} (hd : 3 ≤ d) :
    (∀ u : (crossPolytope d hd).Vertex,
      ((crossPolytope d hd).facets.filter (fun F ↦ u ∈ F.vertices)).card = 2 ^ (d - 1)) ∧
    (∀ ⦃u v : (crossPolytope d hd).Vertex⦄, (crossPolytope d hd).oneSkeleton.Adj u v →
      ((crossPolytope d hd).facets.filter (fun F ↦ u ∈ F.vertices ∧ v ∈ F.vertices)).card =
        2 ^ (d - 2)) := by
  let eV := crossVertexEquiv d hd
  have hmem_F_iff : ∀ (σ : Fin d → Bool) (p : Fin d × Bool),
      eV p ∈ (crossFacet d hd σ).vertices ↔ σ p.1 = p.2 := by
    intro σ p
    rw [crossFacet_vertices]
    constructor
    · intro hm
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
      have hp_eq := eV.injective hi
      have h1 : i = p.1 := congrArg Prod.fst hp_eq
      subst h1; exact congrArg Prod.snd hp_eq
    · intro hσ
      exact Finset.mem_image.mpr ⟨p.1, Finset.mem_univ p.1, by rw [hσ]⟩
  refine ⟨fun u ↦ ?_, fun u v hadj ↦ ?_⟩
  · let p := eV.symm u
    have hcard_eq : ((crossPolytope d hd).facets.filter (fun F ↦ u ∈ F.vertices)).card =
        ((Finset.univ : Finset (Fin d → Bool)).filter (fun σ ↦ σ p.1 = p.2)).card := by
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun x ↦ ⟨(crossFacetEquiv d hd).symm x.1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by
              have hm : eV p ∈
                  (crossFacetEquiv d hd ((crossFacetEquiv d hd).symm x.1)).vertices := by
                rw [eV.apply_symm_apply u, (crossFacetEquiv d hd).apply_symm_apply x.1]
                exact (Finset.mem_filter.mp x.2).2
              exact (hmem_F_iff _ p).mp hm⟩⟩
          invFun := fun y ↦ ⟨crossFacet d hd y.1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by
              rw [← eV.apply_symm_apply u]
              exact (hmem_F_iff _ p).mpr (Finset.mem_filter.mp y.2).2⟩⟩
          left_inv := fun x ↦ Subtype.ext ((crossFacetEquiv d hd).apply_symm_apply x.1)
          right_inv := fun y ↦ Subtype.ext ((crossFacetEquiv d hd).symm_apply_apply y.1) }
    rw [hcard_eq, ← Fintype.card_coe]
    let e_sub : {σ : Fin d → Bool // σ ∈ Finset.univ.filter (fun σ : Fin d → Bool ↦ σ p.1 = p.2)} ≃
        ({j : Fin d // j ≠ p.1} → Bool) :=
      { toFun := fun σ j ↦ σ.1 j.1
        invFun := fun f ↦ ⟨fun j ↦ if hj : j = p.1 then p.2 else f ⟨j, hj⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
        left_inv := fun σ ↦ Subtype.ext <| funext fun j ↦ by
          by_cases hj : j = p.1
          · simp [hj, ((Finset.mem_filter.mp σ.2).2).symm]
          · simp [hj]
        right_inv := fun f ↦ funext fun j ↦ by simp [j.2] }
    rw [Fintype.card_congr e_sub, Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype,
      Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ p.1), Finset.card_univ,
      Fintype.card_fin]
  · let p := eV.symm u; let q := eV.symm v
    have hu : u = eV p := (eV.apply_symm_apply u).symm
    have hv : v = eV q := (eV.apply_symm_apply v).symm
    rw [hu, hv] at hadj
    have hpq1 : p.1 ≠ q.1 := (crossPolytope_adj_iff hd p q).mp hadj
    have hcard_eq :
        ((crossPolytope d hd).facets.filter (fun F ↦ u ∈ F.vertices ∧ v ∈ F.vertices)).card =
        ((Finset.univ : Finset (Fin d → Bool)).filter
          (fun σ ↦ σ p.1 = p.2 ∧ σ q.1 = q.2)).card := by
      rw [← Fintype.card_coe, ← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun x ↦ ⟨(crossFacetEquiv d hd).symm x.1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by
              have hm1 : eV p ∈
                  (crossFacetEquiv d hd ((crossFacetEquiv d hd).symm x.1)).vertices := by
                rw [eV.apply_symm_apply u, (crossFacetEquiv d hd).apply_symm_apply x.1]
                exact (Finset.mem_filter.mp x.2).2.1
              have hm2 : eV q ∈
                  (crossFacetEquiv d hd ((crossFacetEquiv d hd).symm x.1)).vertices := by
                rw [eV.apply_symm_apply v, (crossFacetEquiv d hd).apply_symm_apply x.1]
                exact (Finset.mem_filter.mp x.2).2.2
              exact ⟨(hmem_F_iff _ p).mp hm1, (hmem_F_iff _ q).mp hm2⟩⟩⟩
          invFun := fun y ↦ ⟨crossFacet d hd y.1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by
              have hy := (Finset.mem_filter.mp y.2).2
              rw [← eV.apply_symm_apply u, ← eV.apply_symm_apply v]
              exact ⟨(hmem_F_iff _ p).mpr hy.1, (hmem_F_iff _ q).mpr hy.2⟩⟩⟩
          left_inv := fun x ↦ Subtype.ext ((crossFacetEquiv d hd).apply_symm_apply x.1)
          right_inv := fun y ↦ Subtype.ext ((crossFacetEquiv d hd).symm_apply_apply y.1) }
    rw [hcard_eq, ← Fintype.card_coe]
    let R_rem : Finset (Fin d) := (Finset.univ.erase p.1).erase q.1
    let e_sub : {σ : Fin d → Bool //
          σ ∈ Finset.univ.filter (fun σ : Fin d → Bool ↦ σ p.1 = p.2 ∧ σ q.1 = q.2)} ≃
        (↥R_rem → Bool) :=
      { toFun := fun σ j ↦ σ.1 j.1
        invFun := fun f ↦ ⟨fun j ↦
          if hjp : j = p.1 then p.2
          else if hjq : j = q.1 then q.2
          else f ⟨j, Finset.mem_erase.mpr ⟨hjq, Finset.mem_erase.mpr ⟨hjp, Finset.mem_univ j⟩⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨by simp, by simp [hpq1.symm]⟩⟩⟩
        left_inv := fun σ ↦ Subtype.ext <| funext fun j ↦ by
          dsimp only
          have hσ := (Finset.mem_filter.mp σ.2).2
          by_cases hjp : j = p.1
          · have h1 : σ.1 j = σ.1 p.1 := congrArg σ.1 hjp
            rw [dite_eq_left hjp, h1, hσ.1]
          · rw [dite_eq_right hjp]
            by_cases hjq : j = q.1
            · have h1 : σ.1 j = σ.1 q.1 := congrArg σ.1 hjq
              rw [dite_eq_left hjq, h1, hσ.2]
            · rw [dite_eq_right hjq]
        right_inv := fun f ↦ funext fun ⟨j, hj⟩ ↦ by
          have hjq : j ≠ q.1 := (Finset.mem_erase.mp hj).1
          have hjp : j ≠ p.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          simp [hjp, hjq] }
    have hq_er : q.1 ∈ Finset.univ.erase p.1 :=
      Finset.mem_erase.mpr ⟨hpq1.symm, Finset.mem_univ q.1⟩
    rw [Fintype.card_congr e_sub, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      Finset.card_erase_of_mem hq_er, Finset.card_erase_of_mem (Finset.mem_univ p.1),
      Finset.card_univ, Fintype.card_fin, show d - 1 - 1 = d - 2 by omega]

theorem crossPolytope_K2d_spectralGap {d : ℕ} (hd : 3 ≤ d) {c₀ : ℝ}
    (hc₀_pos : 0 < c₀) (c_fn : (crossPolytope d hd).Vertex → (crossPolytope d hd).Vertex → ℝ)
    (m_fn : (crossPolytope d hd).Vertex → ℝ)
    (hc_fn : ∀ u v, c_fn u v =
      if ((crossVertexEquiv d hd).symm u).1 ≠ ((crossVertexEquiv d hd).symm v).1 then c₀ else 0)
    (hm_fn : ∀ u, m_fn u = 1 / (2 * (d : ℝ))) :
    graphSpectralGap (crossPolytope d hd) c_fn m_fn = 4 * (d : ℝ) * ((d : ℝ) - 1) * c₀ := by
  have : NeZero d := ⟨by omega⟩
  let P := crossPolytope d hd
  let eV := crossVertexEquiv d hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hform_ge_mean0 : ∀ f : P.Vertex → ℝ, discreteMean P m_fn f = 0 →
      4 * (d : ℝ) * ((d : ℝ) - 1) * c₀ * discreteVar P m_fn f ≤
        graphDirichletForm P c_fn f := by
    intro f hmean0
    let g : Fin d × Bool → ℝ := fun p ↦ f (eV p)
    have hg_sum0 : ∑ p : Fin d × Bool, g p = 0 := by
      unfold discreteMean at hmean0
      simp_rw [hm_fn, ← Finset.sum_mul] at hmean0
      rw [← eV.sum_comp f] at hmean0
      exact (mul_eq_zero.mp hmean0).resolve_right (by positivity)
    have hvar_eq : discreteVar P m_fn f = (1 / (2 * (d : ℝ))) * ∑ p : Fin d × Bool, (g p) ^ 2 := by
      unfold discreteVar; rw [hmean0]
      simp_rw [sub_zero, hm_fn, ← Finset.sum_mul]
      rw [← eV.sum_comp (fun u ↦ (f u) ^ 2)]
      dsimp only [g]; ring
    have hdir_eq : graphDirichletForm P c_fn f =
        (c₀ / 2) * (4 * (d : ℝ) * (∑ p : Fin d × Bool, (g p) ^ 2) -
          2 * ∑ i : Fin d, (g (i, true) - g (i, false)) ^ 2) := by
      unfold graphDirichletForm
      have hrow : ∀ u : P.Vertex,
          (∑ v ∈ P.oneSkeleton.neighborFinset u, c_fn u v * (f u - f v) ^ 2) =
            ∑ v : P.Vertex, c_fn u v * (f u - f v) ^ 2 := by
        intro u
        refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv_not ↦ ?_
        have hnadj : ¬ P.oneSkeleton.Adj u v :=
          fun hadj ↦ hv_not ((P.oneSkeleton.mem_neighborFinset u v).mpr hadj)
        have heq1 : (eV.symm u).1 = (eV.symm v).1 := by
          by_contra hne1; apply hnadj
          have h := (crossPolytope_adj_iff hd (eV.symm u) (eV.symm v)).mpr hne1
          rwa [eV.apply_symm_apply u, eV.apply_symm_apply v] at h
        rw [hc_fn u v, ite_eq_right (not_not.mpr heq1), zero_mul]
      simp_rw [hrow]
      rw [← eV.sum_comp]
      have hrow2 : ∀ p : Fin d × Bool,
          (∑ v : P.Vertex, c_fn (eV p) v * (f (eV p) - f v) ^ 2) =
            c₀ * ((∑ q : Fin d × Bool, (g p - g q) ^ 2) -
              (g p - g (p.1, true)) ^ 2 - (g p - g (p.1, false)) ^ 2) := by
        intro p
        rw [← eV.sum_comp]
        dsimp only [eV]
        simp_rw [hc_fn, (crossVertexEquiv d hd).symm_apply_apply]
        dsimp only [g]
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        simp_rw [Fintype.sum_bool]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p.1),
          ← Finset.add_sum_erase (a := p.1) (s := Finset.univ)
              (f := fun j : Fin d ↦ (g p - g (j, true)) ^ 2 + (g p - g (j, false)) ^ 2)
              (Finset.mem_univ p.1)]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, add_zero, zero_add]
        have hrest : ∀ j ∈ Finset.univ.erase p.1,
            (if p.1 ≠ j then c₀ else 0) * (g p - g (j, true)) ^ 2 +
              (if p.1 ≠ j then c₀ else 0) * (g p - g (j, false)) ^ 2 =
            c₀ * ((g p - g (j, true)) ^ 2 + (g p - g (j, false)) ^ 2) := fun j hj ↦ by
          rw [ite_eq_left (Finset.mem_erase.mp hj).1.symm]; ring
        rw [Finset.sum_congr rfl hrest, ← Finset.mul_sum]
        ring
      simp_rw [hrow2, ← Finset.mul_sum]
      have htot_pairs : ∑ p : Fin d × Bool, ∑ q : Fin d × Bool, (g p - g q) ^ 2 =
          4 * (d : ℝ) * ∑ p : Fin d × Bool, (g p) ^ 2 := by
        have hexp : ∀ p : Fin d × Bool,
            (∑ q : Fin d × Bool, (g p - g q) ^ 2) =
              (2 * (d : ℝ)) * (g p) ^ 2 - 2 * g p * (∑ q : Fin d × Bool, g q) +
                ∑ q : Fin d × Bool, (g q) ^ 2 := fun p ↦ by
          have h1 : ∀ q : Fin d × Bool,
              (g p - g q) ^ 2 = (g p) ^ 2 - 2 * g p * g q + (g q) ^ 2 := fun _ ↦ by ring
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
            nsmul_eq_mul, ← Finset.mul_sum]
          push_cast; ring
        simp_rw [hexp, hg_sum0, mul_zero, sub_zero, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul]
        push_cast; ring
      have hdiag_pairs : ∑ p : Fin d × Bool,
            ((g p - g (p.1, true)) ^ 2 + (g p - g (p.1, false)) ^ 2) =
          2 * ∑ i : Fin d, (g (i, true) - g (i, false)) ^ 2 := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_bool]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hsplit_sub : ∑ p : Fin d × Bool,
            ((∑ q : Fin d × Bool, (g p - g q) ^ 2) -
              (g p - g (p.1, true)) ^ 2 - (g p - g (p.1, false)) ^ 2) =
          (∑ p : Fin d × Bool, ∑ q : Fin d × Bool, (g p - g q) ^ 2) -
            ∑ p : Fin d × Bool,
              ((g p - g (p.1, true)) ^ 2 + (g p - g (p.1, false)) ^ 2) := by
        simp_rw [sub_sub, Finset.sum_sub_distrib]
      rw [hsplit_sub, htot_pairs, hdiag_pairs]; ring
    have hpair_le : ∑ i : Fin d, (g (i, true) - g (i, false)) ^ 2 ≤
        2 * ∑ p : Fin d × Bool, (g p) ^ 2 := by
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_bool]; rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (g (i, true) + g (i, false))]
    rw [hdir_eq, hvar_eq]
    have hcoeff : 4 * (d : ℝ) * ((d : ℝ) - 1) * c₀ * ((1 / (2 * (d : ℝ))) *
        ∑ p : Fin d × Bool, (g p) ^ 2) =
        (c₀ / 2) * ((4 * (d : ℝ) - 4) * ∑ p : Fin d × Bool, (g p) ^ 2) := by
      field_simp [hd_pos.ne']
    rw [hcoeff]
    exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hc₀_pos.le zero_le_two)
  have hsum_m1 : ∑ u : P.Vertex, m_fn u = 1 := by
    simp_rw [hm_fn]
    rw [Finset.sum_const, Finset.card_univ, crossPolytope_card_vertex d hd, nsmul_eq_mul]
    push_cast; field_simp [hd_pos.ne']
  have hform_ge : ∀ f : P.Vertex → ℝ,
      4 * (d : ℝ) * ((d : ℝ) - 1) * c₀ * discreteVar P m_fn f ≤
        graphDirichletForm P c_fn f := by
    intro f
    set μ := discreteMean P m_fn f
    let f' : P.Vertex → ℝ := fun u ↦ f u - μ
    have hm0 : discreteMean P m_fn f' = 0 := by
      unfold discreteMean
      simp_rw [f', sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_m1, mul_one]
      exact sub_self μ
    have hvar_eq : discreteVar P m_fn f' = discreteVar P m_fn f := by
      unfold discreteVar
      rw [hm0]; simp_rw [f', sub_zero]
      rfl
    have hdir_eq : graphDirichletForm P c_fn f' = graphDirichletForm P c_fn f := by
      unfold graphDirichletForm
      congr 1; refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp only [f']; ring
    rw [← hvar_eq, ← hdir_eq]
    exact hform_ge_mean0 f' hm0
  let uPos := eV (0, true); let uNeg := eV (0, false)
  have hpm_ne : uPos ≠ uNeg := eV.injective.ne (fun h ↦ Bool.noConfusion (congrArg Prod.snd h))
  let f₀ : P.Vertex → ℝ := fun w ↦ if w = uPos then 1 else if w = uNeg then -1 else 0
  have hf₀_mean0 : discreteMean P m_fn f₀ = 0 := by
    unfold discreteMean
    simp_rw [hm_fn, ← Finset.sum_mul]
    rw [← eV.sum_comp f₀, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d))]
    have h0 : f₀ (eV (0, true)) + f₀ (eV (0, false)) = 0 := by
      dsimp only [f₀, uPos, uNeg]
      rw [ite_eq_left rfl, ite_eq_right hpm_ne.symm, ite_eq_left rfl]; ring
    have hrest : ∀ i ∈ Finset.univ.erase (0 : Fin d),
        f₀ (eV (i, true)) + f₀ (eV (i, false)) = 0 := fun i hi ↦ by
      have hi0 := (Finset.mem_erase.mp hi).1
      have h1 : eV (i, true) ≠ uPos := eV.injective.ne (fun h ↦ hi0 (congrArg Prod.fst h))
      have h2 : eV (i, true) ≠ uNeg := eV.injective.ne (fun h ↦ hi0 (congrArg Prod.fst h))
      have h3 : eV (i, false) ≠ uPos := eV.injective.ne (fun h ↦ hi0 (congrArg Prod.fst h))
      have h4 : eV (i, false) ≠ uNeg := eV.injective.ne (fun h ↦ hi0 (congrArg Prod.fst h))
      dsimp only [f₀]
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, add_zero]
    rw [h0, Finset.sum_eq_zero hrest]; ring
  have hf₀_var : discreteVar P m_fn f₀ = 1 / (d : ℝ) := by
    unfold discreteVar; rw [hf₀_mean0]
    simp_rw [sub_zero, hm_fn, ← Finset.sum_mul]
    rw [← eV.sum_comp (fun u ↦ (f₀ u) ^ 2), Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d))]
    have h0 : (f₀ (eV (0, true))) ^ 2 + (f₀ (eV (0, false))) ^ 2 = 2 := by
      dsimp only [f₀, uPos, uNeg]
      rw [ite_eq_left rfl, ite_eq_right hpm_ne.symm, ite_eq_left rfl]; norm_num
    have hrest : ∀ i ∈ Finset.univ.erase (0 : Fin d),
        (f₀ (eV (i, true))) ^ 2 + (f₀ (eV (i, false))) ^ 2 = 0 := fun i hi ↦ by
      have hi0 := (Finset.mem_erase.mp hi).1
      have h1 : eV (i, true) ≠ uPos := eV.injective.ne (fun h ↦ hi0 (congrArg Prod.fst h))
      have h2 : eV (i, true) ≠ uNeg := eV.injective.ne (fun h ↦ hi0 (congrArg Prod.fst h))
      have h3 : eV (i, false) ≠ uPos := eV.injective.ne (fun h ↦ hi0 (congrArg Prod.fst h))
      have h4 : eV (i, false) ≠ uNeg := eV.injective.ne (fun h ↦ hi0 (congrArg Prod.fst h))
      dsimp only [f₀]
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]; norm_num
    rw [h0, Finset.sum_eq_zero hrest]; field_simp [hd_pos.ne']; ring
  have hf₀_var_pos : 0 < discreteVar P m_fn f₀ := hf₀_var ▸ by positivity
  have hf₀_dir : graphDirichletForm P c_fn f₀ = 4 * ((d : ℝ) - 1) * c₀ := by
    unfold graphDirichletForm
    have hrow : ∀ u : P.Vertex,
        (∑ v ∈ P.oneSkeleton.neighborFinset u, c_fn u v * (f₀ u - f₀ v) ^ 2) =
          ∑ v : P.Vertex, c_fn u v * (f₀ u - f₀ v) ^ 2 := by
      intro u
      refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv_not ↦ ?_
      have hnadj : ¬ P.oneSkeleton.Adj u v :=
        fun hadj ↦ hv_not ((P.oneSkeleton.mem_neighborFinset u v).mpr hadj)
      have heq1 : (eV.symm u).1 = (eV.symm v).1 := by
        by_contra hne1; apply hnadj
        have h := (crossPolytope_adj_iff hd (eV.symm u) (eV.symm v)).mpr hne1
        rwa [eV.apply_symm_apply u, eV.apply_symm_apply v] at h
      rw [hc_fn u v, ite_eq_right (not_not.mpr heq1), zero_mul]
    simp_rw [hrow]
    rw [← eV.sum_comp (fun u ↦ ∑ v : P.Vertex, c_fn u v * (f₀ u - f₀ v) ^ 2)]
    have hcomp_v : ∀ p : Fin d × Bool,
        (∑ v : P.Vertex, c_fn (eV p) v * (f₀ (eV p) - f₀ v) ^ 2) =
          ∑ q : Fin d × Bool, c_fn (eV p) (eV q) * (f₀ (eV p) - f₀ (eV q)) ^ 2 :=
      fun p ↦ (eV.sum_comp (fun v ↦ c_fn (eV p) v * (f₀ (eV p) - f₀ v) ^ 2)).symm
    simp_rw [hcomp_v, hc_fn]
    dsimp only [eV]
    simp_rw [(crossVertexEquiv d hd).symm_apply_apply]
    have hf₀_eval : ∀ p : Fin d × Bool,
        f₀ (crossVertexEquiv d hd p) = if p.1 = 0 then (if p.2 then 1 else -1) else 0 := by
      rintro ⟨i, b⟩
      dsimp only [f₀, uPos, uNeg, eV]
      simp only [(crossVertexEquiv d hd).injective.eq_iff, Prod.mk.injEq]
      by_cases hi0 : i = 0
      · subst hi0; cases b <;> simp
      · simp [hi0]
    simp_rw [hf₀_eval, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    let rowFn : Fin d → ℝ := fun i ↦
      (∑ j : Fin d, ((if i ≠ j then c₀ else 0) *
          ((if i = 0 then (if true then (1 : ℝ) else -1) else 0) -
            if j = 0 then (if true then 1 else -1) else 0) ^ 2 +
        (if i ≠ j then c₀ else 0) *
          ((if i = 0 then (if true then (1 : ℝ) else -1) else 0) -
            if j = 0 then (if false then 1 else -1) else 0) ^ 2)) +
      (∑ j : Fin d, ((if i ≠ j then c₀ else 0) *
          ((if i = 0 then (if false then (1 : ℝ) else -1) else 0) -
            if j = 0 then (if true then 1 else -1) else 0) ^ 2 +
        (if i ≠ j then c₀ else 0) *
          ((if i = 0 then (if false then (1 : ℝ) else -1) else 0) -
            if j = 0 then (if false then 1 else -1) else 0) ^ 2))
    change (1 / 2 : ℝ) * ∑ i : Fin d, rowFn i = 4 * ((d : ℝ) - 1) * c₀
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d))]
    have h0_row : rowFn 0 = 4 * ((d : ℝ) - 1) * c₀ := by
      dsimp only [rowFn]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d)),
        ← Finset.add_sum_erase (s := Finset.univ) (a := (0 : Fin d)) _ (Finset.mem_univ 0)]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_mul, add_zero, zero_add]
      have hc1 : ∀ j ∈ Finset.univ.erase (0 : Fin d),
          (if ¬(0 : Fin d) = j then c₀ else 0) * ((1 : ℝ) - if j = 0 then 1 else 0) ^ 2 +
            (if ¬(0 : Fin d) = j then c₀ else 0) * ((1 : ℝ) - if j = 0 then -1 else 0) ^ 2 =
          2 * c₀ := fun j hj ↦ by
        have hj0 := (Finset.mem_erase.mp hj).1
        rw [ite_eq_left hj0.symm, ite_eq_right hj0, ite_eq_right hj0]; ring
      have hc2 : ∀ j ∈ Finset.univ.erase (0 : Fin d),
          (if ¬(0 : Fin d) = j then c₀ else 0) * ((-1 : ℝ) - if j = 0 then 1 else 0) ^ 2 +
            (if ¬(0 : Fin d) = j then c₀ else 0) * ((-1 : ℝ) - if j = 0 then -1 else 0) ^ 2 =
          2 * c₀ := fun j hj ↦ by
        have hj0 := (Finset.mem_erase.mp hj).1
        rw [ite_eq_left hj0.symm, ite_eq_right hj0, ite_eq_right hj0]; ring
      rw [Finset.sum_congr rfl hc1, Finset.sum_congr rfl hc2, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
      ring
    have hrest_rows : ∀ i ∈ Finset.univ.erase (0 : Fin d), rowFn i = 4 * c₀ := by
      intro i hi
      have hi0 := (Finset.mem_erase.mp hi).1
      dsimp only [rowFn]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d)),
        ← Finset.add_sum_erase (s := Finset.univ) (a := (0 : Fin d)) _ (Finset.mem_univ 0)]
      simp only [hi0, ↓reduceIte, Bool.false_eq_true, ne_eq, not_false_eq_true]
      have hz : ∀ j ∈ Finset.univ.erase (0 : Fin d),
          (if ¬i = j then c₀ else 0) * ((0 : ℝ) - if j = 0 then 1 else 0) ^ 2 +
            (if ¬i = j then c₀ else 0) * ((0 : ℝ) - if j = 0 then -1 else 0) ^ 2 = 0 :=
        fun j hj ↦ by
          have hj0 := (Finset.mem_erase.mp hj).1
          rw [ite_eq_right hj0, ite_eq_right hj0]; ring
      rw [Finset.sum_eq_zero hz]; ring
    rw [h0_row, Finset.sum_congr rfl hrest_rows, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
    ring
  unfold graphSpectralGap
  have hmem0 : 4 * (d : ℝ) * ((d : ℝ) - 1) * c₀ ∈ graphRayleighSet P c_fn m_fn :=
    ⟨f₀, hf₀_var_pos, by rw [hf₀_dir, hf₀_var]; field_simp [hd_pos.ne']⟩
  have hbdd : BddBelow (graphRayleighSet P c_fn m_fn) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨f, hvp, rfl⟩
    refine div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun u _ ↦
      Finset.sum_nonneg fun v _ ↦ mul_nonneg ?_ (sq_nonneg _))) hvp.le
    rw [hc_fn]; split_ifs <;> positivity
  refine le_antisymm (csInf_le hbdd hmem0) (le_csInf ⟨_, hmem0⟩ ?_)
  rintro _ ⟨f, hvp, rfl⟩
  exact (le_div_iff₀ hvp).mpr (hform_ge f)

/-- **Exact Spectral & Markov Invariants on `crossPolytope d hd` (`L2270`)**:
for every pulling triangulation `T : PullingTriangulation (crossPolytope d hd)`:
- `T.baryWeight u = 1 / (2 * d)`,
- `routedConductance _ T u v = if (eV.symm u).1 ≠ (eV.symm v).1 then (d - 1) / (4 * d) else 0`,
- `maxConductanceDeg _ T = (d - 1)^2`,
- `graphSpectralGap _ (routedConductance _ T) T.baryWeight = (d - 1)^2`,
- `spectralGapStd _ T = 1` and `spectralGapRW (crossPolytope d hd) = 1`. -/
theorem crossPolytope_spectral_invariants (d : ℕ) (hd : 3 ≤ d)
    (T : PullingTriangulation (crossPolytope d hd)) :
    (∀ u : (crossPolytope d hd).Vertex, T.baryWeight u = 1 / (2 * (d : ℝ))) ∧
    (∀ u v : (crossPolytope d hd).Vertex,
      routedConductance (crossPolytope d hd) T u v =
        if ((crossVertexEquiv d hd).symm u).1 ≠ ((crossVertexEquiv d hd).symm v).1 then
          ((d : ℝ) - 1) / (4 * (d : ℝ))
        else 0) ∧
    maxConductanceDeg (crossPolytope d hd) T = ((d : ℝ) - 1) ^ 2 ∧
    graphSpectralGap (crossPolytope d hd)
        (routedConductance (crossPolytope d hd) T) T.baryWeight =
      ((d : ℝ) - 1) ^ 2 ∧
    spectralGapStd (crossPolytope d hd) T = 1 ∧
    spectralGapRW (crossPolytope d hd) = 1 := by
  have : NeZero d := ⟨by omega⟩
  let eV := crossVertexEquiv d hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := Nat.cast_le.mpr hd
    linarith
  obtain ⟨hIncV, hIncE⟩ := crossPolytope_incV_and_incE hd
  have hEdge : ∀ (F : (crossPolytope d hd).Facet),
      ∀ u ∈ F.vertices, ∀ v ∈ F.vertices, u ≠ v → ‖u.1 - v.1‖ = Real.sqrt 2 := by
    intro F u hu v hv hne
    have hadj := (crossPolytope_isSimplicial d hd F).2 u hu v hv hne
    let p := eV.symm u; let q := eV.symm v
    have hu_eq : u = eV p := (eV.apply_symm_apply u).symm
    have hv_eq : v = eV q := (eV.apply_symm_apply v).symm
    rw [hu_eq, hv_eq] at hadj ⊢
    exact norm_crossVert_sub_of_fst_ne ((crossPolytope_adj_iff hd p q).mp hadj)
  obtain ⟨hbary_raw, hcond_raw⟩ := equilateral_simplicial_pulling_weights (crossPolytope d hd) hd
    (crossPolytope_isSimplicial d hd) (Real.sqrt_pos.mpr two_pos) hEdge hIncV hIncE T
  have hbary : ∀ u : (crossPolytope d hd).Vertex, T.baryWeight u = 1 / (2 * (d : ℝ)) := by
    intro u
    rw [hbary_raw u, crossPolytope_card_facets d hd]
    have hpow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
      conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
    push_cast; rw [hpow]
    have hp_ne : (2 : ℝ) ^ (d - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
    field_simp [hd_pos.ne', hp_ne]
  have hcond : ∀ u v : (crossPolytope d hd).Vertex,
      routedConductance (crossPolytope d hd) T u v =
        if (eV.symm u).1 ≠ (eV.symm v).1 then ((d : ℝ) - 1) / (4 * (d : ℝ)) else 0 := by
    intro u v
    have hadj_iff : (crossPolytope d hd).oneSkeleton.Adj u v ↔
        (eV.symm u).1 ≠ (eV.symm v).1 := by
      have h := crossPolytope_adj_iff hd (eV.symm u) (eV.symm v)
      rwa [eV.apply_symm_apply u, eV.apply_symm_apply v] at h
    rw [hcond_raw u v, crossPolytope_card_facets d hd, Real.sq_sqrt two_pos.le]
    by_cases h1 : (eV.symm u).1 ≠ (eV.symm v).1
    · rw [ite_eq_left (hadj_iff.mpr h1), ite_eq_left h1]
      have hpow : (2 : ℝ) ^ d = 4 * (2 : ℝ) ^ (d - 2) := by
        conv_lhs => rw [show d = 2 + (d - 2) by omega, pow_add]
        norm_num
      push_cast; rw [hpow]
      have hp_ne : (2 : ℝ) ^ (d - 2) ≠ 0 := pow_ne_zero _ two_ne_zero
      field_simp [hd_pos.ne', hp_ne]
    · rw [ite_eq_right (mt hadj_iff.mp h1), ite_eq_right h1]
  have hnbhd_card : ∀ u : (crossPolytope d hd).Vertex,
      (crossPolytope d hd).oneSkeleton.degree u = 2 * (d - 1) := by
    intro u
    rw [← (crossPolytope d hd).oneSkeleton.card_neighborFinset_eq_degree, ← Fintype.card_coe]
    let p := eV.symm u
    let e_nb : ↥((crossPolytope d hd).oneSkeleton.neighborFinset u) ≃
        ({j : Fin d // j ≠ p.1} × Bool) :=
      { toFun := fun v ↦ ⟨⟨(eV.symm v.1).1, by
          have hadj : (crossPolytope d hd).oneSkeleton.Adj (eV p) (eV (eV.symm v.1)) := by
            rw [eV.apply_symm_apply u, eV.apply_symm_apply v.1]
            exact ((crossPolytope d hd).oneSkeleton.mem_neighborFinset u v.1).mp v.2
          exact ((crossPolytope_adj_iff hd p (eV.symm v.1)).mp hadj).symm⟩, (eV.symm v.1).2⟩
        invFun := fun jb ↦ ⟨eV (jb.1.1, jb.2),
          ((crossPolytope d hd).oneSkeleton.mem_neighborFinset u _).mpr
            (by rw [← eV.apply_symm_apply u]
                exact (crossPolytope_adj_iff hd p (jb.1.1, jb.2)).mpr jb.1.2.symm)⟩
        left_inv := fun v ↦ Subtype.ext (eV.apply_symm_apply v.1)
        right_inv := fun ⟨⟨j, hj⟩, b⟩ ↦ by
          dsimp only
          have hs := eV.symm_apply_apply (j, b)
          have hs1 : (eV.symm (eV (j, b))).1 = j := congrArg Prod.fst hs
          have hs2 : (eV.symm (eV (j, b))).2 = b := congrArg Prod.snd hs
          exact Prod.ext (Subtype.ext hs1) hs2 }
    rw [Fintype.card_congr e_nb, Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype,
      Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ p.1), Finset.card_univ,
      Fintype.card_fin, mul_comm]
  have hMdeg : maxConductanceDeg (crossPolytope d hd) T = ((d : ℝ) - 1) ^ 2 := by
    unfold maxConductanceDeg maxConductanceDegOf
    have hconst : ∀ u : (crossPolytope d hd).Vertex,
        (∑ v ∈ (crossPolytope d hd).oneSkeleton.neighborFinset u,
          routedConductance (crossPolytope d hd) T u v) / T.baryWeight u =
          ((d : ℝ) - 1) ^ 2 := by
      intro u; rw [hbary u]
      have hcongr : ∀ v ∈ (crossPolytope d hd).oneSkeleton.neighborFinset u,
          routedConductance (crossPolytope d hd) T u v = ((d : ℝ) - 1) / (4 * (d : ℝ)) :=
        fun v hv ↦ by
          have hadj : (crossPolytope d hd).oneSkeleton.Adj (eV (eV.symm u)) (eV (eV.symm v)) := by
            rw [eV.apply_symm_apply u, eV.apply_symm_apply v]
            exact ((crossPolytope d hd).oneSkeleton.mem_neighborFinset u v).mp hv
          rw [hcond u v, ite_eq_left ((crossPolytope_adj_iff hd _ _).mp hadj)]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
        (crossPolytope d hd).oneSkeleton.card_neighborFinset_eq_degree,
        hnbhd_card u, nsmul_eq_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d)]
      push_cast; field_simp [hd_pos.ne']; ring
    refine le_antisymm (Finset.sup'_le _ _ fun u _ ↦ (hconst u).le) ?_
    exact (hconst (eV (0, true))).symm.trans_le
      (Finset.le_sup' (fun u : (crossPolytope d hd).Vertex ↦
        (∑ v ∈ (crossPolytope d hd).oneSkeleton.neighborFinset u,
          routedConductance (crossPolytope d hd) T u v) / T.baryWeight u)
        (Finset.mem_univ (eV (0, true))))
  have hgap : graphSpectralGap (crossPolytope d hd)
      (routedConductance (crossPolytope d hd) T) T.baryWeight = ((d : ℝ) - 1) ^ 2 := by
    rw [crossPolytope_K2d_spectralGap hd (by positivity) _ _ hcond hbary]
    field_simp [hd_pos.ne']
  have hstd : spectralGapStd (crossPolytope d hd) T = 1 := by
    have hM_eq : maxConductanceDegOf (crossPolytope d hd)
        (routedConductance (crossPolytope d hd) T) T.baryWeight = ((d : ℝ) - 1) ^ 2 := hMdeg
    unfold spectralGapStd spectralGapStdOf
    rw [hgap, hM_eq]
    exact v3_cross_gap_std_one (pow_ne_zero 2 hd1_pos.ne')
  have hrw : spectralGapRW (crossPolytope d hd) = 1 := by
    unfold spectralGapRW
    have h2E : 2 * ((crossPolytope d hd).oneSkeleton.edgeFinset.card : ℝ) =
        4 * (d : ℝ) * ((d : ℝ) - 1) := by
      have hdeg_sum : ∑ w : (crossPolytope d hd).Vertex,
          ((crossPolytope d hd).oneSkeleton.degree w : ℝ) =
          2 * ((crossPolytope d hd).oneSkeleton.edgeFinset.card : ℝ) := by
        exact_mod_cast (crossPolytope d hd).oneSkeleton.sum_degrees_eq_twice_card_edges
      rw [← hdeg_sum]
      have hdeg_r : ∀ w : (crossPolytope d hd).Vertex,
          ((crossPolytope d hd).oneSkeleton.degree w : ℝ) = 2 * ((d : ℝ) - 1) := fun w ↦ by
        rw [hnbhd_card w, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d)]
        push_cast; ring
      simp_rw [hdeg_r, Finset.sum_const, Finset.card_univ, crossPolytope_card_vertex d hd,
        nsmul_eq_mul]
      push_cast; ring
    have hrw_m : ∀ u : (crossPolytope d hd).Vertex,
        stationaryRW (crossPolytope d hd) u = 1 / (2 * (d : ℝ)) := by
      intro u; unfold stationaryRW
      rw [hnbhd_card u, h2E, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d)]
      push_cast; field_simp [hd_pos.ne', hd1_pos.ne']; ring
    have hrw_c : ∀ u v : (crossPolytope d hd).Vertex,
        conductanceRW (crossPolytope d hd) u v =
          if (eV.symm u).1 ≠ (eV.symm v).1 then 1 / (4 * (d : ℝ) * ((d : ℝ) - 1)) else 0 := by
      intro u v; unfold conductanceRW
      have hadj_iff : (crossPolytope d hd).oneSkeleton.Adj u v ↔
          (eV.symm u).1 ≠ (eV.symm v).1 := by
        have h := crossPolytope_adj_iff hd (eV.symm u) (eV.symm v)
        rwa [eV.apply_symm_apply u, eV.apply_symm_apply v] at h
      by_cases h1 : (eV.symm u).1 ≠ (eV.symm v).1
      · rw [ite_eq_left (hadj_iff.mpr h1), ite_eq_left h1, h2E]
      · rw [ite_eq_right (mt hadj_iff.mp h1), ite_eq_right h1]
    rw [crossPolytope_K2d_spectralGap hd (by positivity) _ _ hrw_c hrw_m]
    field_simp [hd_pos.ne', hd1_pos.ne']
  exact ⟨hbary, hcond, hMdeg, hgap, hstd, hrw⟩

end CrossPolytope

/-! ### 3. Moment-Curve Cyclic Polytope `cyclicPolytope d n hd hn` ($C_d(n)$, L2298–2302) -/

section CyclicPolytope

/-- Moment curve $\gamma_{\mathrm{mom}}(t) := (t, t^2, \dots, t^d) \in \mathbb{R}^d$. -/
def momentCurve (d : ℕ) (t : ℝ) : Euc d :=
  WithLp.toLp 2 fun i : Fin d ↦ t ^ (i.val + 1)

@[simp]
theorem momentCurve_apply {d : ℕ} (t : ℝ) (i : Fin d) :
    momentCurve d t i = t ^ (i.val + 1) := rfl

theorem injective_momentCurve {d : ℕ} (hd : 1 ≤ d) : Function.Injective (momentCurve d) := by
  intro t₁ t₂ h
  have h0 := congrArg (fun x : Euc d ↦ x ⟨0, hd⟩) h
  simpa [momentCurve_apply] using h0

/-- Uniform moment-curve node $t_j := j / (n - 1) \in [0, 1]$ (`j : Fin n`). -/
def cyclicNode (n : ℕ) (j : Fin n) : ℝ :=
  (j.val : ℝ) / ((n - 1 : ℕ) : ℝ)

-- tier: T0
theorem injective_cyclicNode {n : ℕ} (hn : 2 ≤ n) : Function.Injective (cyclicNode n) := by
  intro j₁ j₂ h
  unfold cyclicNode at h
  have hden_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnum := (div_left_inj₀ hden_pos.ne').mp h
  exact Fin.ext (Nat.cast_injective hnum)

-- tier: T0
theorem cyclicNode_mem_Icc {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    cyclicNode n j ∈ Set.Icc (0 : ℝ) 1 := by
  unfold cyclicNode
  have hden_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨by positivity, (div_le_one hden_pos).mpr ?_⟩
  exact_mod_cast (by omega : j.val ≤ n - 1)

/-- Any `(d + 1)` distinct moment-curve points in `Euc d` are affinely independent (Vandermonde). -/
theorem affineIndependent_momentCurve_of_injective {d : ℕ} {t : Fin (d + 1) → ℝ}
    (ht : Function.Injective t) :
    AffineIndependent ℝ (fun k : Fin (d + 1) ↦ momentCurve d (t k)) := by
  rw [affineIndependent_iff]
  intro s w hw0 hcomb k₀ hk₀
  let w' : Fin (d + 1) → ℝ := fun k ↦ if k ∈ s then w k else 0
  have hmul0 : (Matrix.vandermonde t)ᵀ.mulVec w' = 0 := by
    ext m
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct]
    refine Fin.cases ?_ (fun i ↦ ?_) m
    · have h0 : ∀ k : Fin (d + 1), (Matrix.vandermonde t)ᵀ 0 k * w' k = w' k := fun k ↦ by
        rw [Matrix.transpose_apply, Matrix.vandermonde_apply, Fin.val_zero, pow_zero, one_mul]
      simp_rw [h0]
      dsimp only [w']
      rw [← Finset.sum_filter, Finset.filter_univ_mem, hw0]
    · have hcoord := congrArg (fun z : Euc d ↦ z i) hcomb
      have hs_i : (∑ k ∈ s, w k • momentCurve d (t k)) i =
          ∑ k ∈ s, w k * (t k) ^ (i.val + 1) := by simp [momentCurve_apply]
      rw [hs_i, PiLp.zero_apply] at hcoord
      have hm_k : ∀ k : Fin (d + 1),
          (Matrix.vandermonde t)ᵀ i.succ k * w' k =
            if k ∈ s then w k * (t k) ^ (i.val + 1) else 0 := fun k ↦ by
        rw [Matrix.transpose_apply, Matrix.vandermonde_apply, Fin.val_succ]
        dsimp only [w']
        split_ifs <;> ring
      simp_rw [hm_k, ← Finset.sum_filter, Finset.filter_univ_mem]
      exact hcoord
  have hdet_ne : ((Matrix.vandermonde t)ᵀ).det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr ht
  have hw'_zero := Matrix.eq_zero_of_mulVec_eq_zero hdet_ne hmul0
  have hk := congrFun hw'_zero k₀
  simpa [w', hk₀] using hk

/-- **Moment-Curve Cyclic Polytope (`cyclicPolytope d n hd hn`, $C_d(n) \subset [0, 1]^d$)** for
`4 ≤ d` and `d + 1 ≤ n` (`AlexandrovSpectralPolytopes-2026.tex` L2298–2302 & L2485–2493). -/
def cyclicPolytope (d n : ℕ) (hd : 4 ≤ d) (hn : d + 1 ≤ n) : ConvexPolytope d where
  carrier := convexHull ℝ (Set.range fun j : Fin n ↦ momentCurve d (cyclicNode n j))
  pts := Finset.univ.image (fun j : Fin n ↦ momentCurve d (cyclicNode n j))
  carrier_eq_convexHull := by simp
  interior_nonempty := by
    let emb : Fin (d + 1) → Fin n := fun k ↦ ⟨k.val, by omega⟩
    have hemb_inj : Function.Injective emb := fun k₁ k₂ h ↦
      Fin.ext (congrArg (fun z : Fin n ↦ z.val) h)
    have ht_inj : Function.Injective (fun k : Fin (d + 1) ↦ cyclicNode n (emb k)) :=
      (injective_cyclicNode (by omega)).comp hemb_inj
    have haff := affineIndependent_momentCurve_of_injective ht_inj
    obtain ⟨c₀, hc₀⟩ := interior_convexHull_nonempty_of_affineIndependent (by omega) _ haff
    refine ⟨c₀, interior_mono (convexHull_mono ?_) hc₀⟩
    rintro _ ⟨k, rfl⟩
    exact ⟨emb k, rfl⟩

/-- Canonical bijection `Fin n ≃ (cyclicPolytope d n hd hn).Vertex` (`N_V = n`). -/
def cyclicVertexEquiv (d n : ℕ) (hd : 4 ≤ d) (hn : d + 1 ≤ n) :
    Fin n ≃ (cyclicPolytope d n hd hn).Vertex := by
  let p_cyc : Fin n → Euc d := fun j ↦ momentCurve d (cyclicNode n j)
  have hp_inj : Function.Injective p_cyc :=
    (injective_momentCurve (by omega)).comp (injective_cyclicNode (by omega))
  have hmem : ∀ j : Fin n, p_cyc j ∈ (cyclicPolytope d n hd hn).vertices := by
    intro j
    let a := cyclicNode n j
    let i₀ : Fin d := ⟨0, by omega⟩
    let i₁ : Fin d := ⟨1, by omega⟩
    let u_sep : Euc d := (2 * a) • eucBasis i₀ + (-1 : ℝ) • eucBasis i₁
    have hℓ_val : ∀ t : ℝ, (innerSL ℝ u_sep) (momentCurve d t) = a ^ 2 - (t - a) ^ 2 := by
      intro t
      change ⟪u_sep, momentCurve d t⟫ = _
      dsimp only [u_sep, i₀, i₁]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        inner_eucBasis_left, inner_eucBasis_left, momentCurve_apply, momentCurve_apply]
      ring
    have hexp := isExposed_convexHull_of_strict_max p_cyc {j} (Finset.singleton_nonempty j)
      (innerSL ℝ u_sep) (a ^ 2)
      (fun k hk ↦ by
        rw [Finset.mem_singleton.mp hk]
        dsimp only [p_cyc]; rw [hℓ_val a]; ring)
      (fun k hk ↦ by
        have hne_t : cyclicNode n k ≠ a :=
          (injective_cyclicNode (by omega)).ne (fun h ↦ hk (Finset.mem_singleton.mpr h))
        dsimp only [p_cyc]; rw [hℓ_val]
        have hpos : 0 < (cyclicNode n k - a) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne_t)
        linarith)
    simp only [Finset.coe_singleton, Set.image_singleton, convexHull_singleton] at hexp
    exact hexp.isExtreme.mem_extremePoints
  refine Equiv.ofBijective (fun j ↦ ⟨p_cyc j, hmem j⟩)
    ⟨fun j₁ j₂ h ↦ hp_inj (congrArg Subtype.val h), fun v ↦ ?_⟩
  obtain ⟨j, hj⟩ := extremePoints_convexHull_subset v.2
  exact ⟨j, Subtype.ext hj⟩

@[simp]
theorem coe_cyclicVertexEquiv {d n : ℕ} (hd : 4 ≤ d) (hn : d + 1 ≤ n) (j : Fin n) :
    (cyclicVertexEquiv d n hd hn j).1 = momentCurve d (cyclicNode n j) := rfl

theorem cyclicPolytope_card_vertex (d n : ℕ) (hd : 4 ≤ d) (hn : d + 1 ≤ n) :
    Fintype.card (cyclicPolytope d n hd hn).Vertex = n := by
  rw [← Fintype.card_congr (cyclicVertexEquiv d n hd hn), Fintype.card_fin]

/-- **$2$-Neighborliness of `cyclicPolytope d n hd hn` for `4 ≤ d` (`L2299`)**:
every pair of distinct vertices spans an exposed edge (`Adj u v ↔ u ≠ v`). -/
theorem cyclicPolytope_adj_iff (d n : ℕ) (hd : 4 ≤ d) (hn : d + 1 ≤ n)
    (u v : (cyclicPolytope d n hd hn).Vertex) :
    (cyclicPolytope d n hd hn).oneSkeleton.Adj u v ↔ u ≠ v := by
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
  let eV := cyclicVertexEquiv d n hd hn
  let j₁ := eV.symm u; let j₂ := eV.symm v
  have hj_ne : j₁ ≠ j₂ := fun h ↦ hne (eV.symm.injective h)
  have hu : u.1 = momentCurve d (cyclicNode n j₁) :=
    congrArg Subtype.val (eV.apply_symm_apply u).symm
  have hv : v.1 = momentCurve d (cyclicNode n j₂) :=
    congrArg Subtype.val (eV.apply_symm_apply v).symm
  let p_cyc : Fin n → Euc d := fun j ↦ momentCurve d (cyclicNode n j)
  let a := cyclicNode n j₁; let b := cyclicNode n j₂
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  let i₂ : Fin d := ⟨2, by omega⟩
  let i₃ : Fin d := ⟨3, by omega⟩
  let u_sep : Euc d :=
    (2 * a * b * (a + b)) • eucBasis i₀ +
    (-(a ^ 2 + 4 * a * b + b ^ 2)) • eucBasis i₁ +
    (2 * (a + b)) • eucBasis i₂ +
    (-1 : ℝ) • eucBasis i₃
  have hℓ_val : ∀ t : ℝ,
      (innerSL ℝ u_sep) (momentCurve d t) = a ^ 2 * b ^ 2 - (t - a) ^ 2 * (t - b) ^ 2 := by
    intro t
    change ⟪u_sep, momentCurve d t⟫ = _
    dsimp only [u_sep, i₀, i₁, i₂, i₃]
    simp only [inner_add_left, real_inner_smul_left, inner_eucBasis_left, momentCurve_apply]
    ring
  have hexp := isExposed_convexHull_of_strict_max p_cyc {j₁, j₂}
    ⟨j₁, Finset.mem_insert_self j₁ {j₂}⟩ (innerSL ℝ u_sep) (a ^ 2 * b ^ 2)
    (fun k hk ↦ by
      dsimp only [p_cyc]; rw [hℓ_val]
      rcases Finset.mem_insert.mp hk with rfl | hk2
      · dsimp only [a]; ring
      · rw [Finset.mem_singleton.mp hk2]
        dsimp only [b]; ring)
    (fun k hk ↦ by
      have hk1 : cyclicNode n k ≠ a :=
        (injective_cyclicNode (by omega)).ne (fun h ↦ hk (Finset.mem_insert.mpr (Or.inl h)))
      have hk2 : cyclicNode n k ≠ b :=
        (injective_cyclicNode (by omega)).ne
          (fun h ↦ hk (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h))))
      dsimp only [p_cyc]; rw [hℓ_val]
      have hp : 0 < (cyclicNode n k - a) ^ 2 * (cyclicNode n k - b) ^ 2 :=
        mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hk1))
          (sq_pos_of_ne_zero (sub_ne_zero.mpr hk2))
      linarith)
  have himg : p_cyc '' (({j₁, j₂} : Finset (Fin n)) : Set (Fin n)) = {u.1, v.1} := by
    simp [p_cyc, hu, hv]
  rwa [himg, convexHull_pair] at hexp

/-- Combinatorial diameter $\Delta(C_d(n)) = 1$ for `4 ≤ d` (`2`-neighborly). -/
theorem cyclicPolytope_combDiam (d n : ℕ) (hd : 4 ≤ d) (hn : d + 1 ≤ n) :
    (cyclicPolytope d n hd hn).combDiam = 1 := by
  set P := cyclicPolytope d n hd hn
  have hediam : P.oneSkeleton.ediam ≠ ⊤ :=
    SimpleGraph.connected_iff_ediam_ne_top.mp P.oneSkeleton_connected
  unfold ConvexPolytope.combDiam
  refine le_antisymm ?_ ?_
  · obtain ⟨u, v, huv_diam⟩ := P.oneSkeleton.exists_dist_eq_diam
    rw [← huv_diam]
    by_cases huv : u = v
    · subst huv; simp
    · exact (P.oneSkeleton.dist_eq_one_iff_adj.mpr
        ((cyclicPolytope_adj_iff d n hd hn u v).mpr huv)).le
  · let eV := cyclicVertexEquiv d n hd hn
    let u := eV ⟨0, by omega⟩; let v := eV ⟨1, by omega⟩
    have huv : u ≠ v := eV.injective.ne (Fin.ne_of_val_ne Nat.zero_ne_one)
    have hd1 : P.oneSkeleton.dist u v = 1 :=
      P.oneSkeleton.dist_eq_one_iff_adj.mpr ((cyclicPolytope_adj_iff d n hd hn u v).mpr huv)
    rw [← hd1]
    exact SimpleGraph.dist_le_diam hediam

end CyclicPolytope

/-! ### 4. Klee–Minty Cube `kleeMintyCube d ε hd hε0 hε1` ($\mathrm{KM}_d(\varepsilon)$) -/

section KleeMintyCube

/-- Recursive coordinate generator `kmCoord ε τ k hk` of the Klee–Minty corner indexed by
`τ : Fin d → Bool`:
- `k = 0`: `if τ 0 then 1 else 0`,
- `k + 1`: `if τ (k + 1) then 1 - ε * y_k else ε * y_k`. -/
def kmCoord {d : ℕ} (ε : ℝ) (τ : Fin d → Bool) : (k : ℕ) → k < d → ℝ
  | 0, hk => if τ ⟨0, hk⟩ then 1 else 0
  | k + 1, hk =>
      let prev := kmCoord ε τ k (by omega)
      if τ ⟨k + 1, hk⟩ then 1 - ε * prev else ε * prev

/-- Klee–Minty corner map `kmCorner d ε : (Fin d → Bool) → Euc d`. -/
def kmCorner (d : ℕ) (ε : ℝ) (τ : Fin d → Bool) : Euc d :=
  WithLp.toLp 2 fun i : Fin d ↦ kmCoord ε τ i.val i.isLt

@[simp]
theorem kmCorner_apply {d : ℕ} (ε : ℝ) (τ : Fin d → Bool) (i : Fin d) :
    kmCorner d ε τ i = kmCoord ε τ i.val i.isLt := rfl

-- tier: T1
theorem kmCoord_mem_Icc {d : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (τ : Fin d → Bool) : ∀ (k : ℕ) (hk : k < d), kmCoord ε τ k hk ∈ Set.Icc (0 : ℝ) 1
  | 0, hk => by
      dsimp only [kmCoord]
      split_ifs <;> constructor <;> norm_num
  | k + 1, hk => by
      obtain ⟨h0, h1⟩ := kmCoord_mem_Icc hε0 hε1 τ k (by omega)
      dsimp only [kmCoord]
      split_ifs <;> constructor <;> nlinarith

/-- Preceding coordinate helper `kmPrev x i = x_{i-1}` (`0` at `i = 0`). -/
def kmPrev {d : ℕ} (x : Euc d) (i : Fin d) : ℝ :=
  if h : 0 < i.val then x ⟨i.val - 1, by omega⟩ else 0

/-- Lower Klee–Minty slack `kmLo ε i x := x_i - ε x_{i-1}`. -/
def kmLo {d : ℕ} (ε : ℝ) (i : Fin d) (x : Euc d) : ℝ :=
  x i - ε * kmPrev x i

/-- Upper Klee–Minty slack `kmHi ε i x := 1 - ε x_{i-1} - x_i`. -/
def kmHi {d : ℕ} (ε : ℝ) (i : Fin d) (x : Euc d) : ℝ :=
  1 - ε * kmPrev x i - x i

/-- Unified Klee–Minty slack `kmSlack ε i b x` (`kmHi` if `b = true`, `kmLo` if `b = false`). -/
def kmSlack {d : ℕ} (ε : ℝ) (i : Fin d) (b : Bool) (x : Euc d) : ℝ :=
  if b then kmHi ε i x else kmLo ε i x

theorem kmCorner_prev_eq {d : ℕ} (ε : ℝ) (τ : Fin d → Bool) (i : Fin d) :
    kmCorner d ε τ i =
      if τ i then 1 - ε * kmPrev (kmCorner d ε τ) i else ε * kmPrev (kmCorner d ε τ) i := by
  rcases i with ⟨k, hk⟩
  cases k with
  | zero =>
    simp [kmCorner_apply, kmCoord, kmPrev]
  | succ k =>
    simp [kmCorner_apply, kmCoord, kmPrev]

-- tier: T1
theorem kmPrev_corner_mem_Icc {d : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (τ : Fin d → Bool) (i : Fin d) :
    kmPrev (kmCorner d ε τ) i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold kmPrev
  split_ifs with h
  · exact kmCoord_mem_Icc hε0 hε1 τ (i.val - 1) (by omega)
  · exact ⟨le_rfl, zero_le_one⟩

/-- Exact slack of `kmCorner d ε σ` against `(i, b)`: `0` when `σ i = b`, and strictly positive
`1 - 2 ε y_{i-1} ≥ 1 - 2 ε > 0` when `σ i ≠ b`! -/
-- tier: T1
theorem kmSlack_corner_eq {d : ℕ} (ε : ℝ) (σ : Fin d → Bool) (i : Fin d) (b : Bool) :
    kmSlack ε i b (kmCorner d ε σ) =
      if σ i = b then 0 else 1 - 2 * ε * kmPrev (kmCorner d ε σ) i := by
  unfold kmSlack kmHi kmLo
  have hc := kmCorner_prev_eq ε σ i
  cases hσ : σ i <;> cases b <;>
    simp only [hσ, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false] at hc ⊢ <;>
    linarith

-- tier: T1
theorem kmSlack_corner_nonneg {d : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (σ : Fin d → Bool) (i : Fin d) (b : Bool) :
    0 ≤ kmSlack ε i b (kmCorner d ε σ) := by
  rw [kmSlack_corner_eq]
  split_ifs with h
  · exact le_rfl
  · obtain ⟨hp0, hp1⟩ := kmPrev_corner_mem_Icc hε0 hε1 σ i
    have hgap := klee_minty_eps_gap_pos hε1
    nlinarith

-- tier: T1
theorem kmSlack_corner_pos_of_ne {d : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (σ : Fin d → Bool) (i : Fin d) {b : Bool} (hne : σ i ≠ b) :
    0 < kmSlack ε i b (kmCorner d ε σ) := by
  rw [kmSlack_corner_eq, ite_eq_right hne]
  obtain ⟨hp0, hp1⟩ := kmPrev_corner_mem_Icc hε0 hε1 σ i
  have hgap := klee_minty_eps_gap_pos hε1
  nlinarith

theorem injective_kmCorner {d : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Function.Injective (kmCorner d ε) := by
  intro σ₁ σ₂ h
  ext i
  by_contra hne
  have hpos := kmSlack_corner_pos_of_ne hε0 hε1 σ₁ i hne
  rw [h, kmSlack_corner_eq, ite_eq_left rfl] at hpos
  exact lt_irrefl 0 hpos

/-- Explicit Riesz vector representing the homogeneous linear part
`kmSlack ε i b 0 - kmSlack ε i b x`.
-/
def kmSlackVec {d : ℕ} (ε : ℝ) (i : Fin d) (b : Bool) : Euc d :=
  (if b then (1 : ℝ) else (-1 : ℝ)) • eucBasis i +
    if h : 0 < i.val then ε • eucBasis ⟨i.val - 1, by omega⟩ else 0

-- tier: T1
theorem inner_kmSlackVec {d : ℕ} (ε : ℝ) (i : Fin d) (b : Bool) (x : Euc d) :
    ⟪kmSlackVec ε i b, x⟫ = kmSlack ε i b 0 - kmSlack ε i b x := by
  unfold kmSlackVec kmSlack kmHi kmLo kmPrev
  rw [inner_add_left, real_inner_smul_left, inner_eucBasis_left]
  by_cases h : 0 < i.val
  · simp only [h, ↓reduceDIte, real_inner_smul_left, inner_eucBasis_left, PiLp.zero_apply]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring
  · simp only [h, ↓reduceDIte, inner_zero_left, PiLp.zero_apply]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring

/-- Tail-snapped hybrid vector `kmTailCoord ε m σ x k hk`: agrees with `x` for `k < m`, and applies
the corner rule `σ` recursively for `k ≥ m`. -/
def kmTailCoord {d : ℕ} (ε : ℝ) (m : ℕ) (σ : Fin d → Bool) (x : Euc d) :
    (k : ℕ) → k < d → ℝ
  | 0, hk => if 0 < m then x ⟨0, hk⟩ else (if σ ⟨0, hk⟩ then 1 else 0)
  | k + 1, hk =>
      if k + 1 < m then x ⟨k + 1, hk⟩
      else
        let prev := kmTailCoord ε m σ x k (by omega)
        if σ ⟨k + 1, hk⟩ then 1 - ε * prev else ε * prev

def kmTail {d : ℕ} (ε : ℝ) (m : ℕ) (σ : Fin d → Bool) (x : Euc d) : Euc d :=
  WithLp.toLp 2 fun i : Fin d ↦ kmTailCoord ε m σ x i.val i.isLt

-- tier: T1
theorem kmTail_zero {d : ℕ} (ε : ℝ) (σ : Fin d → Bool) (x : Euc d) :
    kmTail ε 0 σ x = kmCorner d ε σ := by
  ext ⟨k, hk⟩
  change kmTailCoord ε 0 σ x k hk = kmCoord ε σ k hk
  induction k with
  | zero => simp [kmTailCoord, kmCoord]
  | succ k ih =>
    simp only [kmTailCoord, Nat.not_lt_zero, ↓reduceIte, kmCoord]
    rw [ih (by omega)]

theorem kmTail_full {d : ℕ} (ε : ℝ) (σ : Fin d → Bool) (x : Euc d) :
    kmTail ε d σ x = x := by
  ext ⟨k, hk⟩
  change kmTailCoord ε d σ x k hk = x ⟨k, hk⟩
  cases k with
  | zero => simp [kmTailCoord, hk]
  | succ k => simp [kmTailCoord, hk]

/-- Exact halfspace characterization of the Klee–Minty convex hull (`L2306`):
`convexHull ℝ (range (kmCorner d ε)) = {x : ∀ i, 0 ≤ kmLo ε i x ∧ 0 ≤ kmHi ε i x}`. -/
theorem mem_convexHull_kmCorner_iff {d : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (x : Euc d) :
    x ∈ convexHull ℝ (Set.range (kmCorner d ε)) ↔
      ∀ i : Fin d, 0 ≤ kmLo ε i x ∧ 0 ≤ kmHi ε i x := by
  constructor
  · refine fun hx ↦ convexHull_min (s := Set.range (kmCorner d ε))
      (t := {y : Euc d | ∀ i : Fin d, 0 ≤ kmLo ε i y ∧ 0 ≤ kmHi ε i y}) ?_ ?_ hx
    · rintro _ ⟨σ, rfl⟩ i
      exact ⟨kmSlack_corner_nonneg hε0 hε1 σ i false, kmSlack_corner_nonneg hε0 hε1 σ i true⟩
    · intro y hy z hz a b ha hb hab i
      have hprev : kmPrev (a • y + b • z) i = a * kmPrev y i + b * kmPrev z i := by
        unfold kmPrev
        split_ifs with h
        · simp [PiLp.add_apply, PiLp.smul_apply]
        · ring
      have hlo : kmLo ε i (a • y + b • z) = a * kmLo ε i y + b * kmLo ε i z := by
        unfold kmLo; rw [hprev, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
        simp only [smul_eq_mul]; ring
      have hhi : kmHi ε i (a • y + b • z) = a * kmHi ε i y + b * kmHi ε i z := by
        unfold kmHi; rw [hprev, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
        simp only [smul_eq_mul]
        calc 1 - ε * (a * kmPrev y i + b * kmPrev z i) - (a * y i + b * z i)
            = (a + b) - ε * (a * kmPrev y i + b * kmPrev z i) - (a * y i + b * z i) := by rw [hab]
          _ = a * (1 - ε * kmPrev y i - y i) + b * (1 - ε * kmPrev z i - z i) := by ring
      exact ⟨hlo ▸ add_nonneg (mul_nonneg ha (hy i).1) (mul_nonneg hb (hz i).1),
             hhi ▸ add_nonneg (mul_nonneg ha (hy i).2) (mul_nonneg hb (hz i).2)⟩
  · intro hx_box
    have hx_Icc : ∀ (k : ℕ) (hk : k < d), x ⟨k, hk⟩ ∈ Set.Icc (0 : ℝ) 1 := by
      intro k
      induction k with
      | zero =>
        intro hk
        obtain ⟨hlo, hhi⟩ := hx_box ⟨0, hk⟩
        unfold kmLo kmPrev at hlo
        unfold kmHi kmPrev at hhi
        simp only [Nat.lt_irrefl, ↓reduceDIte, mul_zero, sub_zero] at hlo hhi
        exact ⟨hlo, by linarith⟩
      | succ k ih =>
        intro hk
        obtain ⟨hp0, hp1⟩ := ih (by omega)
        obtain ⟨hlo, hhi⟩ := hx_box ⟨k + 1, hk⟩
        unfold kmLo kmPrev at hlo
        unfold kmHi kmPrev at hhi
        simp only [Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel] at hlo hhi
        exact ⟨by nlinarith, by nlinarith⟩
    suffices htail_mem : ∀ m : ℕ, m ≤ d → ∀ σ : Fin d → Bool,
        kmTail ε m σ x ∈ convexHull ℝ (Set.range (kmCorner d ε)) by
      simpa [kmTail_full] using htail_mem d le_rfl (fun _ ↦ false)
    intro m
    induction m with
    | zero =>
      intro _ σ
      rw [kmTail_zero]
      exact subset_convexHull ℝ _ ⟨σ, rfl⟩
    | succ m ih =>
      intro hmd σ
      let im : Fin d := ⟨m, hmd⟩
      let σF : Fin d → Bool := Function.update σ im false
      let σT : Fin d → Bool := Function.update σ im true
      let prev_m : ℝ := kmPrev x im
      have hprev_Icc : prev_m ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp only [prev_m, kmPrev]
        split_ifs with hm0
        · exact hx_Icc (m - 1) (by omega)
        · exact ⟨le_rfl, zero_le_one⟩
      have hgap_pos : 0 < 1 - 2 * ε * prev_m := by
        have hg := klee_minty_eps_gap_pos hε1
        nlinarith [hprev_Icc.1, hprev_Icc.2]
      let α : ℝ := (x im - ε * prev_m) / (1 - 2 * ε * prev_m)
      have hα0 : 0 ≤ α := div_nonneg (hx_box im).1 hgap_pos.le
      have h1α : 0 ≤ 1 - α := by
        have hsub : 1 - α = (1 - ε * prev_m - x im) / (1 - 2 * ε * prev_m) := by
          dsimp only [α]
          rw [one_sub_div hgap_pos.ne']
          congr 1; ring
        rw [hsub]
        exact div_nonneg (hx_box im).2 hgap_pos.le
      have hcomb_eq : kmTail ε (m + 1) σ x =
          (1 - α) • kmTail ε m σF x + α • kmTail ε m σT x := by
        have hcoord : ∀ (k : ℕ) (hk : k < d),
            kmTailCoord ε (m + 1) σ x k hk =
              (1 - α) * kmTailCoord ε m σF x k hk + α * kmTailCoord ε m σT x k hk := by
          intro k
          induction k with
          | zero =>
            intro hk
            by_cases hm0 : m = 0
            · subst hm0
              have hF : σF ⟨0, hk⟩ = false := Function.update_self ⟨0, hk⟩ false σ
              have hT : σT ⟨0, hk⟩ = true := Function.update_self ⟨0, hk⟩ true σ
              simp only [kmTailCoord, Nat.zero_lt_succ, ↓reduceIte, Nat.lt_irrefl, hF, hT,
                Bool.false_eq_true]
              dsimp only [α, prev_m, kmPrev, im]
              simp only [Nat.lt_irrefl, ↓reduceDIte, mul_zero, sub_zero, div_one]
              ring
            · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
              simp only [kmTailCoord, Nat.zero_lt_succ, hm_pos, ↓reduceIte]; ring
          | succ k ih_k =>
            intro hk
            by_cases hlt : k + 1 < m
            · simp only [kmTailCoord, hlt, (by omega : k + 1 < m + 1), ↓reduceIte]; ring
            · by_cases heq : k + 1 = m
              · have hlt1 : k + 1 < m + 1 := by omega
                have hnot_m : ¬ (k + 1 < m) := by omega
                have hidx : (⟨k + 1, hk⟩ : Fin d) = im := Fin.ext heq
                have hF : σF im = false := Function.update_self im false σ
                have hT : σT im = true := Function.update_self im true σ
                have hprevF : kmTailCoord ε m σF x k (by omega) = prev_m := by
                  dsimp only [prev_m, kmPrev, im]
                  rw [dite_eq_left (by omega : 0 < m)]
                  have hkm : k < m := by omega
                  have hfin_eq : (⟨m - 1, by omega⟩ : Fin d) = ⟨k, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hfin_eq]
                  cases k with
                  | zero => simp [kmTailCoord, hkm]
                  | succ k' => simp [kmTailCoord, hkm]
                have hprevT : kmTailCoord ε m σT x k (by omega) = prev_m := by
                  dsimp only [prev_m, kmPrev, im]
                  rw [dite_eq_left (by omega : 0 < m)]
                  have hkm : k < m := by omega
                  have hfin_eq : (⟨m - 1, by omega⟩ : Fin d) = ⟨k, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rw [hfin_eq]
                  cases k with
                  | zero => simp [kmTailCoord, hkm]
                  | succ k' => simp [kmTailCoord, hkm]
                simp only [kmTailCoord, hlt1, hnot_m, ↓reduceIte, hprevF, hprevT, hidx, hF, hT,
                  Bool.false_eq_true]
                have hmul : ((1 - α) * (ε * prev_m) + α * (1 - ε * prev_m)) *
                    (1 - 2 * ε * prev_m) = x im * (1 - 2 * ε * prev_m) := by
                  calc ((1 - α) * (ε * prev_m) + α * (1 - ε * prev_m)) * (1 - 2 * ε * prev_m)
                      = (ε * prev_m) * (1 - 2 * ε * prev_m) +
                          (α * (1 - 2 * ε * prev_m)) * (1 - 2 * ε * prev_m) := by ring
                    _ = (ε * prev_m) * (1 - 2 * ε * prev_m) +
                          (x im - ε * prev_m) * (1 - 2 * ε * prev_m) := by
                        dsimp only [α]
                        rw [div_mul_cancel₀ _ hgap_pos.ne']
                    _ = x im * (1 - 2 * ε * prev_m) := by ring
                exact (mul_right_cancel₀ hgap_pos.ne' hmul).symm
              · have hnot1 : ¬ (k + 1 < m + 1) := by omega
                have hnot0 : ¬ (k + 1 < m) := by omega
                have hne_im : (⟨k + 1, hk⟩ : Fin d) ≠ im := Fin.ne_of_val_ne (by dsimp [im]; omega)
                simp only [kmTailCoord, hnot1, hnot0, ↓reduceIte]
                have hF : σF ⟨k + 1, hk⟩ = σ ⟨k + 1, hk⟩ := Function.update_of_ne hne_im false σ
                have hT : σT ⟨k + 1, hk⟩ = σ ⟨k + 1, hk⟩ := Function.update_of_ne hne_im true σ
                rw [hF, hT, ih_k (by omega)]
                cases σ ⟨k + 1, hk⟩ <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring
        ext ⟨k, hk⟩
        simpa [kmTail, PiLp.add_apply, PiLp.smul_apply] using hcoord k hk
      rw [hcomb_eq]
      exact (convex_convexHull ℝ _) (ih (by omega) σF) (ih (by omega) σT) h1α hα0
        (sub_add_cancel 1 α)

/-- **Klee–Minty Cube (`kleeMintyCube d ε hd hε0 hε1`, $\mathrm{KM}_d(\varepsilon) \subset
\mathbb{R}^d$)** for `3 ≤ d` and `0 < ε < 1 / 2` (`AlexandrovSpectralPolytopes-2026.tex`
L2305–2309). -/
def kleeMintyCube (d : ℕ) (ε : ℝ) (_hd : 3 ≤ d) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ConvexPolytope d where
  carrier := convexHull ℝ (Set.range (kmCorner d ε))
  pts := Finset.univ.image (kmCorner d ε)
  carrier_eq_convexHull := by simp
  interior_nonempty := by
    let c_half : Euc d := WithLp.toLp 2 fun _ : Fin d ↦ (1 / 2 : ℝ)
    refine ⟨c_half, mem_interior_iff_exists_ball.mpr ⟨1 / 8, by positivity, fun x hx ↦ ?_⟩⟩
    rw [mem_convexHull_kmCorner_iff hε0 hε1]
    intro i
    have hx_lt : ‖x - c_half‖ < 1 / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hxi_norm : |x i - 1 / 2| ≤ ‖x - c_half‖ := by
      simpa [Real.norm_eq_abs, c_half] using PiLp.norm_apply_le (x - c_half) i
    have hxi : |x i - 1 / 2| ≤ 1 / 8 := hxi_norm.trans hx_lt.le
    have hprev_bd : 0 ≤ kmPrev x i ∧ kmPrev x i ≤ 5 / 8 := by
      unfold kmPrev
      split_ifs with h
      · have hprev_n : |x ⟨i.val - 1, by omega⟩ - 1 / 2| ≤ ‖x - c_half‖ := by
          simpa [Real.norm_eq_abs, c_half] using
            PiLp.norm_apply_le (x - c_half) ⟨i.val - 1, by omega⟩
        obtain ⟨h1, h2⟩ := abs_le.mp (hprev_n.trans hx_lt.le)
        exact ⟨by linarith, by linarith⟩
      · norm_num
    obtain ⟨hx1, hx2⟩ := abs_le.mp hxi
    unfold kmLo kmHi
    exact ⟨by nlinarith [hprev_bd.1, hprev_bd.2], by nlinarith [hprev_bd.1, hprev_bd.2]⟩

/-- Canonical bijection `(Fin d → Bool) ≃ (kleeMintyCube d ε hd hε0 hε1).Vertex` (`N_V = 2^d`). -/
def kmVertexEquiv (d : ℕ) (ε : ℝ) (hd : 3 ≤ d) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (Fin d → Bool) ≃ (kleeMintyCube d ε hd hε0 hε1).Vertex := by
  have hmem : ∀ τ : Fin d → Bool,
      kmCorner d ε τ ∈ (kleeMintyCube d ε hd hε0 hε1).vertices := by
    intro τ
    let u_sep : Euc d := ∑ i : Fin d, kmSlackVec ε i (τ i)
    let M : ℝ := ∑ i : Fin d, kmSlack ε i (τ i) 0
    have hℓ_eq : ∀ x : Euc d,
        (innerSL ℝ u_sep) x = M - ∑ i : Fin d, kmSlack ε i (τ i) x := by
      intro x
      change ⟪u_sep, x⟫ = _
      dsimp only [u_sep, M]
      rw [sum_inner]
      simp_rw [inner_kmSlackVec, Finset.sum_sub_distrib]
    have hexp := isExposed_convexHull_of_strict_max (kmCorner d ε) {τ}
      (Finset.singleton_nonempty τ) (innerSL ℝ u_sep) M
      (fun σ hσ ↦ by
        rw [Finset.mem_singleton.mp hσ]
        rw [hℓ_eq]
        have h0 : ∑ i : Fin d, kmSlack ε i (τ i) (kmCorner d ε τ) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [kmSlack_corner_eq, ite_eq_left rfl]
        linarith)
      (fun σ hnot ↦ by
        have hne : σ ≠ τ := fun h ↦ hnot (Finset.mem_singleton.mpr h)
        have hex_i : ∃ i₀ : Fin d, σ i₀ ≠ τ i₀ := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex_i
        rw [hℓ_eq]
        have hpos : 0 < ∑ i : Fin d, kmSlack ε i (τ i) (kmCorner d ε σ) :=
          lt_of_lt_of_le (kmSlack_corner_pos_of_ne hε0 hε1 σ i₀ hi₀)
            (Finset.single_le_sum (fun i _ ↦ kmSlack_corner_nonneg hε0 hε1 σ i (τ i))
              (Finset.mem_univ i₀))
        linarith)
    simp only [Finset.coe_singleton, Set.image_singleton, convexHull_singleton] at hexp
    exact hexp.isExtreme.mem_extremePoints
  refine Equiv.ofBijective (fun τ ↦ ⟨kmCorner d ε τ, hmem τ⟩)
    ⟨fun τ₁ τ₂ h ↦ injective_kmCorner hε0 hε1 (congrArg Subtype.val h), fun v ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := extremePoints_convexHull_subset v.2
  exact ⟨τ, Subtype.ext hτ⟩

@[simp]
theorem coe_kmVertexEquiv {d : ℕ} {ε : ℝ} (hd : 3 ≤ d) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (τ : Fin d → Bool) :
    (kmVertexEquiv d ε hd hε0 hε1 τ).1 = kmCorner d ε τ := rfl

theorem kleeMintyCube_card_vertex (d : ℕ) (ε : ℝ) (hd : 3 ≤ d) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Fintype.card (kleeMintyCube d ε hd hε0 hε1).Vertex = 2 ^ d := by
  rw [← Fintype.card_congr (kmVertexEquiv d ε hd hε0 hε1), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

/-- Exact Hamming-$1$ edge characterization of `(kleeMintyCube d ε hd hε0 hε1).oneSkeleton`. -/
theorem kleeMintyCube_adj_iff (d : ℕ) (ε : ℝ) (hd : 3 ≤ d) (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (σ₁ σ₂ : Fin d → Bool) :
    (kleeMintyCube d ε hd hε0 hε1).oneSkeleton.Adj
      (kmVertexEquiv d ε hd hε0 hε1 σ₁) (kmVertexEquiv d ε hd hε0 hε1 σ₂) ↔
      (boolDiffFinset σ₁ σ₂).card = 1 := by
  set P := kleeMintyCube d ε hd hε0 hε1
  let eV := kmVertexEquiv d ε hd hε0 hε1
  constructor
  · intro hadj
    have hne_σ : σ₁ ≠ σ₂ := fun h ↦ hadj.1 (congrArg eV h)
    have hne_diff : (boolDiffFinset σ₁ σ₂).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hne_σ; ext i; by_contra hi
      have hm : i ∈ boolDiffFinset σ₁ σ₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hemp] at hm; exact Finset.notMem_empty i hm
    have hpos : 0 < (boolDiffFinset σ₁ σ₂).card := Finset.card_pos.mpr hne_diff
    by_contra hne1
    -- Let `i_max` be the MAXIMUM coordinate where `σ₁` and `σ₂` differ, and `i₀ ≠ i_max` another:
    let i_max : Fin d := (boolDiffFinset σ₁ σ₂).max' hne_diff
    have himax_mem : i_max ∈ boolDiffFinset σ₁ σ₂ := Finset.max'_mem _ hne_diff
    have hdiff_max : σ₁ i_max ≠ σ₂ i_max := (Finset.mem_filter.mp himax_mem).2
    have hgt_same : ∀ j : Fin d, i_max < j → σ₁ j = σ₂ j := by
      intro j hj
      by_contra hnej
      have hmj : j ∈ boolDiffFinset σ₁ σ₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnej⟩
      exact not_le.mpr hj (Finset.le_max' _ j hmj)
    have hex_other : ∃ i₀ ∈ boolDiffFinset σ₁ σ₂, i₀ ≠ i_max := by
      obtain ⟨a, ha, b, hb, hab⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (boolDiffFinset σ₁ σ₂).card)
      by_cases ha_m : a = i_max
      · exact ⟨b, hb, ha_m ▸ hab.symm⟩
      · exact ⟨a, ha, ha_m⟩
    obtain ⟨i₀, hi₀_mem, hi₀_ne⟩ := hex_other
    have hdiff₀ : σ₁ i₀ ≠ σ₂ i₀ := (Finset.mem_filter.mp hi₀_mem).2
    have hi₀_lt : i₀ < i_max := lt_of_le_of_ne (Finset.le_max' _ i₀ hi₀_mem) hi₀_ne
    -- Trapezoid diagonals `[σ₁, σ₂]` and `[τ₁, τ₂]` intersect at `m_α`:
    let τ₁ : Fin d → Bool := Function.update σ₁ i_max (σ₂ i_max)
    let τ₂ : Fin d → Bool := Function.update σ₂ i_max (σ₁ i_max)
    have hlt_eq : ∀ (σ : Fin d → Bool) (b : Bool) (k : ℕ) (hk : k < d),
        k < i_max.val → kmCoord ε (Function.update σ i_max b) k hk = kmCoord ε σ k hk := by
      intro σ b k
      induction k with
      | zero =>
        intro hk hlt
        have hne : (⟨0, hk⟩ : Fin d) ≠ i_max := Fin.ne_of_val_ne (by dsimp; omega)
        simp [kmCoord, Function.update_of_ne hne]
      | succ k ih =>
        intro hk hlt
        have hne : (⟨k + 1, hk⟩ : Fin d) ≠ i_max := Fin.ne_of_val_ne (by dsimp; omega)
        simp only [kmCoord, Function.update_of_ne hne]
        rw [ih (by omega) (by omega)]
    let p₁ : ℝ := kmPrev (kmCorner d ε σ₁) i_max
    let p₂ : ℝ := kmPrev (kmCorner d ε σ₂) i_max
    have hp₁_eq : kmPrev (kmCorner d ε τ₁) i_max = p₁ := by
      dsimp only [p₁, kmPrev]
      split_ifs with h
      · exact hlt_eq σ₁ (σ₂ i_max) (i_max.val - 1) (by omega) (by omega)
      · rfl
    have hp₂_eq : kmPrev (kmCorner d ε τ₂) i_max = p₂ := by
      dsimp only [p₂, kmPrev]
      split_ifs with h
      · exact hlt_eq σ₂ (σ₁ i_max) (i_max.val - 1) (by omega) (by omega)
      · rfl
    let g₁ : ℝ := 1 - 2 * ε * p₁
    let g₂ : ℝ := 1 - 2 * ε * p₂
    have hg₁_pos : 0 < g₁ := by
      obtain ⟨h0, h1⟩ := kmPrev_corner_mem_Icc hε0 hε1 σ₁ i_max
      have hg := klee_minty_eps_gap_pos hε1
      dsimp only [g₁, p₁]; nlinarith
    have hg₂_pos : 0 < g₂ := by
      obtain ⟨h0, h1⟩ := kmPrev_corner_mem_Icc hε0 hε1 σ₂ i_max
      have hg := klee_minty_eps_gap_pos hε1
      dsimp only [g₂, p₂]; nlinarith
    let α : ℝ := g₁ / (g₁ + g₂)
    have hα_pos : 0 < α := div_pos hg₁_pos (add_pos hg₁_pos hg₂_pos)
    have h1α_pos : 0 < 1 - α := by
      have : 1 - α = g₂ / (g₁ + g₂) := by
        dsimp [α]; field_simp [(add_pos hg₁_pos hg₂_pos).ne']; ring
      rw [this]; exact div_pos hg₂_pos (add_pos hg₁_pos hg₂_pos)
    -- Prove `(1 - α) • kmCorner τ₁ + α • kmCorner τ₂ = (1 - α) • kmCorner σ₁ + α • kmCorner σ₂`:
    have hdiag_eq : (1 - α) • kmCorner d ε τ₁ + α • kmCorner d ε τ₂ =
        (1 - α) • kmCorner d ε σ₁ + α • kmCorner d ε σ₂ := by
      have hcoord : ∀ (k : ℕ) (hk : k < d),
          (1 - α) * (kmCoord ε τ₁ k hk - kmCoord ε σ₁ k hk) +
            α * (kmCoord ε τ₂ k hk - kmCoord ε σ₂ k hk) = 0 := by
        intro k
        induction k with
        | zero =>
          intro hk
          by_cases hm0 : i_max.val = 0
          · have himax0 : i_max = ⟨0, hk⟩ := Fin.ext hm0
            have hp₁0 : p₁ = 0 := by simp [p₁, kmPrev, hm0]
            have hp₂0 : p₂ = 0 := by simp [p₂, kmPrev, hm0]
            have hg1_1 : g₁ = 1 := by simp [g₁, hp₁0]
            have hg2_1 : g₂ = 1 := by simp [g₂, hp₂0]
            have hα_half : α = 1 / 2 := by dsimp [α]; rw [hg1_1, hg2_1]; norm_num
            have ht₁0 : τ₁ ⟨0, hk⟩ = σ₂ ⟨0, hk⟩ := himax0 ▸ Function.update_self i_max _ σ₁
            have ht₂0 : τ₂ ⟨0, hk⟩ = σ₁ ⟨0, hk⟩ := himax0 ▸ Function.update_self i_max _ σ₂
            simp only [kmCoord, ht₁0, ht₂0, hα_half]
            cases σ₁ ⟨0, hk⟩ <;> cases σ₂ ⟨0, hk⟩ <;> norm_num
          · have hlt : 0 < i_max.val := Nat.pos_of_ne_zero hm0
            rw [hlt_eq σ₁ _ 0 hk hlt, hlt_eq σ₂ _ 0 hk hlt]; ring
        | succ k ih =>
          intro hk
          by_cases hlt : k + 1 < i_max.val
          · rw [hlt_eq σ₁ _ (k + 1) hk hlt, hlt_eq σ₂ _ (k + 1) hk hlt]; ring
          · by_cases heq : k + 1 = i_max.val
            · have hidx : (⟨k + 1, hk⟩ : Fin d) = i_max := Fin.ext heq
              have hc_σ₁ := kmCorner_prev_eq ε σ₁ i_max
              have hc_σ₂ := kmCorner_prev_eq ε σ₂ i_max
              have hc_τ₁ := kmCorner_prev_eq ε τ₁ i_max
              have hc_τ₂ := kmCorner_prev_eq ε τ₂ i_max
              rw [hp₁_eq] at hc_τ₁; rw [hp₂_eq] at hc_τ₂
              change (1 - α) * (kmCorner d ε τ₁ ⟨k + 1, hk⟩ - kmCorner d ε σ₁ ⟨k + 1, hk⟩) +
                α * (kmCorner d ε τ₂ ⟨k + 1, hk⟩ - kmCorner d ε σ₂ ⟨k + 1, hk⟩) = 0
              rw [hidx, hc_σ₁, hc_σ₂, hc_τ₁, hc_τ₂]
              simp only [τ₁, τ₂, Function.update_self]
              have h1α_eq : 1 - α = g₂ / (g₁ + g₂) := by
                dsimp [α]; field_simp [(add_pos hg₁_pos hg₂_pos).ne']; ring
              rw [h1α_eq]
              dsimp only [α, g₁, g₂, p₁, p₂]
              cases h1 : σ₁ i_max <;> cases h2 : σ₂ i_max
              · exact absurd (h1.trans h2.symm) hdiff_max
              · simp only [Bool.false_eq_true, ↓reduceIte]
                field_simp [(add_pos hg₁_pos hg₂_pos).ne']; ring
              · simp only [Bool.false_eq_true, ↓reduceIte]
                field_simp [(add_pos hg₁_pos hg₂_pos).ne']; ring
              · exact absurd (h1.trans h2.symm) hdiff_max
            · have hgt : i_max < ⟨k + 1, hk⟩ := Fin.lt_def.mpr (by dsimp; omega)
              have hne_im : (⟨k + 1, hk⟩ : Fin d) ≠ i_max := hgt.ne'
              have hs₂ : σ₂ ⟨k + 1, hk⟩ = σ₁ ⟨k + 1, hk⟩ := (hgt_same _ hgt).symm
              have ht₁ : τ₁ ⟨k + 1, hk⟩ = σ₁ ⟨k + 1, hk⟩ := Function.update_of_ne hne_im _ σ₁
              have ht₂ : τ₂ ⟨k + 1, hk⟩ = σ₁ ⟨k + 1, hk⟩ :=
                (Function.update_of_ne hne_im _ σ₂).trans hs₂
              simp only [kmCoord, hs₂, ht₁, ht₂]
              have hprev0 := ih (by omega)
              cases σ₁ ⟨k + 1, hk⟩ <;> simp only [↓reduceIte, Bool.false_eq_true]
              · linear_combination ε * hprev0
              · linear_combination -ε * hprev0
      ext ⟨k, hk⟩
      have hc := hcoord k hk
      simp only [PiLp.add_apply, PiLp.smul_apply, kmCorner_apply, smul_eq_mul]
      linarith
    let m_α : Euc d := (1 - α) • kmCorner d ε σ₁ + α • kmCorner d ε σ₂
    have hm_seg : m_α ∈ segment ℝ (eV σ₁).1 (eV σ₂).1 :=
      ⟨1 - α, α, h1α_pos.le, hα_pos.le, sub_add_cancel 1 α, rfl⟩
    have hm_open : m_α ∈ openSegment ℝ (kmCorner d ε τ₁) (kmCorner d ε τ₂) :=
      ⟨1 - α, α, h1α_pos, hα_pos, sub_add_cancel 1 α, hdiag_eq⟩
    have hτ₁_seg : kmCorner d ε τ₁ ∈ segment ℝ (eV σ₁).1 (eV σ₂).1 :=
      hadj.2.isExtreme.left_mem_of_mem_openSegment
        (eV τ₁).2.1 (eV τ₂).2.1 hm_seg hm_open
    have hτ₁_inter : kmCorner d ε τ₁ ∈ P.vertices ∩ segment ℝ (eV σ₁).1 (eV σ₂).1 :=
      ⟨(eV τ₁).2, hτ₁_seg⟩
    rw [P.vertices_inter_edge hadj] at hτ₁_inter
    rcases hτ₁_inter with h1 | h2
    · have h_eq : τ₁ = σ₁ := injective_kmCorner hε0 hε1 h1
      have := congrArg (· i_max) h_eq
      simp only [τ₁, Function.update_self] at this
      exact hdiff_max this.symm
    · have h_eq : τ₁ = σ₂ := injective_kmCorner hε0 hε1 h2
      have := congrArg (· i₀) h_eq
      simp only [τ₁, Function.update_of_ne hi₀_ne] at this
      exact hdiff₀ this
  · intro hcard1
    obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hcard1
    have hi₀_mem : i₀ ∈ boolDiffFinset σ₁ σ₂ := hi₀_eq ▸ Finset.mem_singleton_self i₀
    have hdiff₀ : σ₁ i₀ ≠ σ₂ i₀ := (Finset.mem_filter.mp hi₀_mem).2
    have hsame : ∀ j : Fin d, j ≠ i₀ → σ₁ j = σ₂ j := by
      intro j hj
      by_contra hnej
      have hm : j ∈ boolDiffFinset σ₁ σ₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnej⟩
      rw [hi₀_eq] at hm
      exact hj (Finset.mem_singleton.mp hm)
    refine ⟨eV.injective.ne (fun h ↦ hdiff₀ (congrArg (· i₀) h)), ?_⟩
    let u_sep : Euc d := ∑ j ∈ Finset.univ.erase i₀, kmSlackVec ε j (σ₁ j)
    let M : ℝ := ∑ j ∈ Finset.univ.erase i₀, kmSlack ε j (σ₁ j) 0
    have hℓ_eq : ∀ x : Euc d,
        (innerSL ℝ u_sep) x = M - ∑ j ∈ Finset.univ.erase i₀, kmSlack ε j (σ₁ j) x := by
      intro x
      change ⟪u_sep, x⟫ = _
      dsimp only [u_sep, M]
      rw [sum_inner]
      simp_rw [inner_kmSlackVec, Finset.sum_sub_distrib]
    have hexp := isExposed_convexHull_of_strict_max (kmCorner d ε) {σ₁, σ₂}
      ⟨σ₁, Finset.mem_insert_self σ₁ {σ₂}⟩ (innerSL ℝ u_sep) M
      (fun σ hσ ↦ by
        rw [hℓ_eq]
        have h0 : ∑ j ∈ Finset.univ.erase i₀, kmSlack ε j (σ₁ j) (kmCorner d ε σ) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj_ne := (Finset.mem_erase.mp hj).1
          rcases Finset.mem_insert.mp hσ with rfl | hσ2
          · rw [kmSlack_corner_eq, ite_eq_left rfl]
          · rw [Finset.mem_singleton.mp hσ2]
            rw [kmSlack_corner_eq, ite_eq_left (hsame j hj_ne).symm]
        linarith)
      (fun σ hnot ↦ by
        have h1 : σ ≠ σ₁ := fun h ↦ hnot (Finset.mem_insert.mpr (Or.inl h))
        have h2 : σ ≠ σ₂ := fun h ↦
          hnot (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
        -- `σ` must differ from `σ₁` at some `j₁ ≠ i₀`:
        have hex_j : ∃ j₁ ∈ Finset.univ.erase i₀, σ j₁ ≠ σ₁ j₁ := by
          by_contra hall; push Not at hall
          have hall' : ∀ j : Fin d, j ≠ i₀ → σ j = σ₁ j :=
            fun j hj ↦ hall j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
          by_cases h0 : σ i₀ = σ₁ i₀
          · exact h1 (funext fun j ↦ if hj : j = i₀ then hj ▸ h0 else hall' j hj)
          · apply h2; ext j
            by_cases hj : j = i₀
            · subst hj
              cases hs : σ j <;> cases hs1 : σ₁ j <;> cases hs2 : σ₂ j <;> simp_all
            · exact (hall' j hj).trans (hsame j hj)
        obtain ⟨j₁, hj₁_er, hj₁_ne⟩ := hex_j
        rw [hℓ_eq]
        have hpos : 0 < ∑ j ∈ Finset.univ.erase i₀, kmSlack ε j (σ₁ j) (kmCorner d ε σ) :=
          lt_of_lt_of_le (kmSlack_corner_pos_of_ne hε0 hε1 σ j₁ hj₁_ne)
            (Finset.single_le_sum (fun j _ ↦ kmSlack_corner_nonneg hε0 hε1 σ j (σ₁ j)) hj₁_er)
        linarith)
    have himg : (kmCorner d ε) '' (({σ₁, σ₂} : Finset (Fin d → Bool)) : Set (Fin d → Bool)) =
        {(eV σ₁).1, (eV σ₂).1} := by simp [eV]
    rwa [himg, convexHull_pair] at hexp

/-- Explicit $1$-skeleton graph isomorphism
`(kleeMintyCube d ε hd hε0 hε1).oneSkeleton ≃g (unitHypercube d hd).oneSkeleton` (`L2306`). -/
def kleeMintyGraphIso (d : ℕ) (ε : ℝ) (hd : 3 ≤ d) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (kleeMintyCube d ε hd hε0 hε1).oneSkeleton ≃g (unitHypercube d hd).oneSkeleton where
  toEquiv := (kmVertexEquiv d ε hd hε0 hε1).symm.trans (unitVertexEquiv d hd)
  map_rel_iff' := by
    intro u v
    let eKM := kmVertexEquiv d ε hd hε0 hε1
    let σ₁ := eKM.symm u; let σ₂ := eKM.symm v
    have hu : u = eKM σ₁ := (eKM.apply_symm_apply u).symm
    have hv : v = eKM σ₂ := (eKM.apply_symm_apply v).symm
    change (unitHypercube d hd).oneSkeleton.Adj
        (unitVertexEquiv d hd σ₁) (unitVertexEquiv d hd σ₂) ↔
      (kleeMintyCube d ε hd hε0 hε1).oneSkeleton.Adj u v
    rw [hu, hv, unitHypercube_adj_iff_card_diff_eq_one d hd,
      kleeMintyCube_adj_iff d ε hd hε0 hε1]

/-- Combinatorial diameter $\Delta(\mathrm{KM}_d(\varepsilon)) = d$ (`L2306`). -/
theorem kleeMintyCube_combDiam (d : ℕ) (ε : ℝ) (hd : 3 ≤ d) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    (kleeMintyCube d ε hd hε0 hε1).combDiam = d := by
  unfold ConvexPolytope.combDiam
  rw [graphIso_diam_eq (kleeMintyGraphIso d ε hd hε0 hε1)]
  exact unitHypercube_combDiam d hd

end KleeMintyCube

end RoughRicciPolytopes

end
